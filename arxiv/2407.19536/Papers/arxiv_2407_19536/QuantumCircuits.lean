module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v2),
   https://arxiv.org/abs/2407.19536v2, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Papers.arxiv_2407_19536.UnitaryProperties
public import Papers.arxiv_2407_19536.QuantumChannelNorms
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Implementation of Unitary Reduction in Quantum Circuits

This module formalizes the optical and quantum-circuit implementations and no-go theorems from
Section 5 of the paper:
1. The stationary coherent beam-splitter loop reduction and its reflection-phase formula.
2. The control-qubit tensor-product decomposition `ℂ² ⊗ S = (|0⟩ ⊗ S) ⊕ (|1⟩ ⊗ S)` and the
   controlled-circuit unitary reduction.
3. The phase-covariance obstruction showing that black-box controlled gates `C(V)` cannot be
   implemented covariantly by circuits.
4. The unphysical self-controlled gate `P₀ ⊗ I + U (P₁ ⊗ I)`, its equivalence with the ambient
   loop decomposition `F₀ + U F₁`, and its non-unitarity / non-invertibility for `U = X ⊗ I`.
5. The multiqubit / time-bin no-go results: orthonormal auxiliary states cannot collapse under
   any injective linear map, partial tracing `∑ u_n ⊗ φ_n` yields an incoherent mixture unequal
   to the coherent sum, and specialization to the polarization-momentum optical setup.

## Source correspondence

* `paper.v2.tex` Section 5 (`sec:4`, lines 2712-2900): Figure 4 (`FIG4.pdf`, `fig:4`, lines
  2716-2756), Figure 5 (`FIG5.pdf`, `fig:5`, lines 2770-2788), `C(V)` phase-covariance
  obstruction (lines 2790-2805), Figure 6 (`FIG6.pdf`, `fig:6`, lines 2813-2838) and equations
  `(2.48)` / `(2.51)` (`eq:1.38a` / `eq:1.40`), Figure 7 (`FIG7.pdf`, `fig:7`, lines 2840-2863),
  and Figure 8 (`FIG8.pdf`, `fig:8`, lines 2865-2900), `arXiv:2407.19536v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped InnerProductSpace TensorProduct

section BeamSplitter

private lemma mul_star_self_c (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  simpa [RCLike.star_def] using Complex.mul_conj' z

private lemma star_mul_self_c (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℂ) := by
  simpa [RCLike.star_def] using Complex.conj_mul' z

/-- Two-mode unitary beam-splitter operator mapping `(ψ₀, ψ₁) ↦ (r ψ₀ + t' ψ₁, t ψ₀ + r' ψ₁)` on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def beamSplitterUnitary (r t t' r' : ℂ) (hcol0 : ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1)
    (hcol1 : ‖t'‖ ^ 2 + ‖r'‖ ^ 2 = 1) (horth : star r * t' + star t * r' = 0) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) := by
  let L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun x ↦ !₂[r * x 0 + t' * x 1, t * x 0 + r' * x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  refine LinearIsometry.toLinearIsometryEquiv ⟨L, fun x ↦ ?_⟩ (by simp)
  have hc0 : star r * r + star t * t = 1 := by
    rw [star_mul_self_c, star_mul_self_c]; exact_mod_cast hcol0
  have hc1 : star t' * t' + star r' * r' = 1 := by
    rw [star_mul_self_c, star_mul_self_c]; exact_mod_cast hcol1
  have horth' : star t' * r + star r' * t = 0 := by
    simpa [star_add, star_mul] using congrArg star horth
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), show ⟪L x, L x⟫_ℂ = ⟪x, x⟫_ℂ from ?_]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, L, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
    ← RCLike.star_def, star_add, star_mul]
  linear_combination (x 0 * star (x 0)) * hc0 + (x 1 * star (x 1)) * hc1 +
    (x 0 * star (x 1)) * horth' + (x 1 * star (x 0)) * horth

@[simp] theorem beamSplitterUnitary_apply_zero (r t t' r' : ℂ) (hcol0 : ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1)
    (hcol1 : ‖t'‖ ^ 2 + ‖r'‖ ^ 2 = 1) (horth : star r * t' + star t * r' = 0)
    (x : EuclideanSpace ℂ (Fin 2)) :
    beamSplitterUnitary r t t' r' hcol0 hcol1 horth x 0 = r * x 0 + t' * x 1 := by rfl

@[simp] theorem beamSplitterUnitary_apply_one (r t t' r' : ℂ) (hcol0 : ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1)
    (hcol1 : ‖t'‖ ^ 2 + ‖r'‖ ^ 2 = 1) (horth : star r * t' + star t * r' = 0)
    (x : EuclideanSpace ℂ (Fin 2)) :
    beamSplitterUnitary r t t' r' hcol0 hcol1 horth x 1 = t * x 0 + r' * x 1 := by rfl

/-- Determinant-phase relations `r' = Δ star r`, `t' = -Δ star t`, and `‖Δ‖ = 1` for a `2 × 2`
beam-splitter unitary, where `Δ = r * r' - t * t'`. -/
theorem beamSplitter_det_relations {r t t' r' : ℂ} (hcol0 : ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1)
    (hcol1 : ‖t'‖ ^ 2 + ‖r'‖ ^ 2 = 1) (horth : star r * t' + star t * r' = 0) :
    let Δ := r * r' - t * t'
    r' = Δ * star r ∧ t' = -Δ * star t ∧ ‖Δ‖ = 1 := by
  intro Δ
  have hc0 : r * star r + t * star t = 1 := by
    rw [mul_star_self_c, mul_star_self_c]; exact_mod_cast hcol0
  have hc0_c : r * (starRingEnd ℂ) r + t * (starRingEnd ℂ) t = 1 := by
    simpa [Complex.star_def] using hc0
  have horth_c : (starRingEnd ℂ) r * t' + (starRingEnd ℂ) t * r' = 0 := by
    simpa [Complex.star_def] using horth
  have hr' : r' = Δ * star r := by
    simp only [Δ, Complex.star_def]; linear_combination -r' * hc0_c + t * horth_c
  have ht' : t' = -Δ * star t := by
    simp only [Δ, Complex.star_def]; linear_combination -t' * hc0_c + r * horth_c
  have hnorm_sq : ‖Δ‖ ^ 2 = 1 := by
    have hmul : ‖Δ‖ ^ 2 * (‖t‖ ^ 2 + ‖r‖ ^ 2) = ‖t'‖ ^ 2 + ‖r'‖ ^ 2 := by
      rw [ht', hr', norm_mul, norm_neg, norm_mul, norm_star, norm_star]; ring
    rw [add_comm (‖t‖ ^ 2) (‖r‖ ^ 2), hcol0, mul_one, hcol1] at hmul; exact hmul
  exact ⟨hr', ht', by nlinarith [norm_nonneg Δ]⟩

/-- Identification of a general `2 × 2` beam-splitter unitary with `ex1Unitary` via the
determinant phase `Δ = r * r' - t * t'`. -/
theorem beamSplitterUnitary_eq_ex1Unitary (r t t' r' : ℂ) (hcol0 : ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1)
    (hcol1 : ‖t'‖ ^ 2 + ‖r'‖ ^ 2 = 1) (horth : star r * t' + star t * r' = 0) :
    beamSplitterUnitary r t t' r' hcol0 hcol1 horth =
      ex1Unitary r t (r * r' - t * t') hcol0
        (beamSplitter_det_relations hcol0 hcol1 horth).2.2 := by
  obtain ⟨hr', ht', _⟩ := beamSplitter_det_relations hcol0 hcol1 horth
  ext x i; fin_cases i
  · change (beamSplitterUnitary r t t' r' hcol0 hcol1 horth x) 0 =
      (ex1Unitary r t (r * r' - t * t') hcol0
        (beamSplitter_det_relations hcol0 hcol1 horth).2.2 x) 0
    rw [beamSplitterUnitary_apply_zero, ex1Unitary_apply_zero]
    conv_lhs => rw [ht']
    ring
  · change (beamSplitterUnitary r t t' r' hcol0 hcol1 horth x) 1 =
      (ex1Unitary r t (r * r' - t * t') hcol0
        (beamSplitter_det_relations hcol0 hcol1 horth).2.2 x) 1
    rw [beamSplitterUnitary_apply_one, ex1Unitary_apply_one]
    conv_lhs => rw [hr']

/-- Equivalence between `ReductionSystem` for `beamSplitterUnitary` and the explicit optical
amplitude equations `ψ₁ = Ω φ₁`, `φ₁ = t ψ₀ + r' ψ₁`, `φ₀ = r ψ₀ + t' ψ₁`. -/
theorem beamSplitterReductionSystem_iff (r t t' r' ωΩ : ℂ) (hcol0 : ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1)
    (hcol1 : ‖t'‖ ^ 2 + ‖r'‖ ^ 2 = 1) (horth : star r * t' + star t * r' = 0)
    (hωΩ : ‖ωΩ‖ = 1) (ψ₀ φ₀ : ↥ex1Subspaceᗮ) (ψ₁ φ₁ : ex1Subspace) :
    ReductionSystem (beamSplitterUnitary r t t' r' hcol0 hcol1 horth)
        (ex1Conn ωΩ hωΩ) ψ₀ ψ₁ φ₀ φ₁ ↔
      (ψ₁ : EuclideanSpace ℂ (Fin 2)) 1 = ωΩ * (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 ∧
      (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 =
        t * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 + r' * (ψ₁ : EuclideanSpace ℂ (Fin 2)) 1 ∧
      (φ₀ : EuclideanSpace ℂ (Fin 2)) 0 =
        r * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 + t' * (ψ₁ : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [reductionSystem_def]
  have hψ0_1 : (ψ₀ : EuclideanSpace ℂ (Fin 2)) 1 = 0 := (mem_ex1Subspace_orthogonal_iff _).mp ψ₀.2
  have hφ0_1 : (φ₀ : EuclideanSpace ℂ (Fin 2)) 1 = 0 := (mem_ex1Subspace_orthogonal_iff _).mp φ₀.2
  have hψ1_0 : (ψ₁ : EuclideanSpace ℂ (Fin 2)) 0 = 0 := (mem_ex1Subspace_iff _).mp ψ₁.2
  have hφ1_0 : (φ₁ : EuclideanSpace ℂ (Fin 2)) 0 = 0 := (mem_ex1Subspace_iff _).mp φ₁.2
  constructor
  · rintro ⟨heq, hψ⟩
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) heq
    simp only [PiLp.add_apply, beamSplitterUnitary_apply_zero, beamSplitterUnitary_apply_one,
      hψ0_1, hφ0_1, hψ1_0, hφ1_0, add_zero, zero_add] at h0 h1
    exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hψ, h1, h0⟩
  · rintro ⟨hψ, h1, h0⟩; refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · simp [hψ0_1, hφ1_0, hψ1_0, h0]
      · simp [hφ0_1, hψ0_1, hψ1_0, h1]
    · ext i; fin_cases i <;> simp [hψ1_0, hφ1_0, hψ]

/-- Norm preservation and exact reflection-phase formulas for the beam-splitter reduction,
covering both the non-resonant (`r' ω_Ω ≠ 1`) and resonant (`r' ω_Ω = 1`) regimes. -/
theorem beamSplitterReduction_phase (r t t' r' ωΩ : ℂ) (hcol0 : ‖r‖ ^ 2 + ‖t‖ ^ 2 = 1)
    (hcol1 : ‖t'‖ ^ 2 + ‖r'‖ ^ 2 = 1) (horth : star r * t' + star t * r' = 0)
    (hωΩ : ‖ωΩ‖ = 1) (ψ₀ : ↥ex1Subspaceᗮ) :
    let U := beamSplitterUnitary r t t' r' hcol0 hcol1 horth
    let Ω := ex1Conn ωΩ hωΩ
    let Δ := r * r' - t * t'
    ‖unitaryReduction U Ω ψ₀‖ = ‖ψ₀‖ ∧
    (r' * ωΩ ≠ 1 → 1 - r' * ωΩ ≠ 0 ∧
      (unitaryReduction U Ω ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 =
        (r + (t' * ωΩ * t) / (1 - r' * ωΩ)) * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 ∧
      (unitaryReduction U Ω ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 =
        -(1 / (Δ * ωΩ)) * ((r - Δ * ωΩ) / star (r - Δ * ωΩ)) *
          (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0) ∧
    (r' * ωΩ = 1 → t = 0 ∧ t' = 0 ∧ r = Δ * ωΩ ∧
      (unitaryReduction U Ω ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 =
        r * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0) := by
  intro U Ω Δ
  obtain ⟨hr', ht', hΔ⟩ := beamSplitter_det_relations hcol0 hcol1 horth
  have hUeq : U = ex1Unitary r t Δ hcol0 hΔ :=
    beamSplitterUnitary_eq_ex1Unitary r t t' r' hcol0 hcol1 horth
  have hωu : ωΩ * star ωΩ = 1 := by rw [mul_star_self_c, hωΩ]; norm_num
  have hΔu : Δ * star Δ = 1 := by rw [mul_star_self_c, hΔ]; norm_num
  refine ⟨(unitaryReduction U Ω).norm_map ψ₀, fun hne ↦ ?_, fun hres ↦ ?_⟩
  · have hd : 1 - r' * ωΩ ≠ 0 := sub_ne_zero.mpr hne.symm
    obtain ⟨ψ₁, φ₁, hsys⟩ := unitaryReduction_spec U Ω ψ₀
    obtain ⟨hψ, h1, h0⟩ := (beamSplitterReductionSystem_iff r t t' r' ωΩ hcol0 hcol1 horth
      hωΩ ψ₀ (unitaryReduction U Ω ψ₀) ψ₁ φ₁).mp hsys
    have hφ1 : (φ₁ : EuclideanSpace ℂ (Fin 2)) 1 =
        (t / (1 - r' * ωΩ)) * (ψ₀ : EuclideanSpace ℂ (Fin 2)) 0 := by
      rw [div_mul_eq_mul_div, eq_div_iff hd]; rw [hψ] at h1; linear_combination h1
    have hrne : r ≠ Δ * ωΩ := fun heq ↦ hne <| by
      calc r' * ωΩ = Δ * star r * ωΩ := by rw [hr']
        _ = (Δ * star Δ) * (ωΩ * star ωΩ) := by rw [heq, star_mul]; ring
        _ = 1 := by rw [hΔu, hωu, mul_one]
    refine ⟨hd, by rw [h0, hψ, hφ1]; ring, ?_⟩
    rw [hUeq]; by_cases ht0 : t = 0
    · have hii := ex1_case_ii hcol0 hΔ hωΩ ht0 hrne ψ₀; exact hii.2.2.2.1.trans hii.2.2.2.2
    · exact (ex1_case_i hcol0 hΔ hωΩ ht0 ψ₀).2.2.2.2
  · have hr'1 : ‖r'‖ = 1 := by
      have hn := congrArg norm hres; rw [norm_mul, hωΩ, mul_one, norm_one] at hn; exact hn
    have ht'0 : t' = 0 := by
      rw [hr'1, one_pow] at hcol1; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hrΔ : r = Δ * ωΩ := star_injective <| by
      have h1 : Δ * star r * ωΩ = 1 := by rw [← hr', hres]
      calc star r = (star Δ * Δ) * star r * (ωΩ * star ωΩ) := by
            rw [mul_comm (star Δ) Δ, hΔu, hωu, one_mul, mul_one]
        _ = star Δ * (Δ * star r * ωΩ) * star ωΩ := by ring
        _ = star (Δ * ωΩ) := by rw [h1, mul_one, star_mul, mul_comm]
    have ht0 : t = 0 := by
      have hrn : ‖r‖ = 1 := by rw [hrΔ, norm_mul, hΔ, hωΩ, mul_one]
      rw [hrn, one_pow] at hcol0; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact ⟨ht0, ht'0, hrΔ, by rw [hUeq]; exact (ex1_case_iii hcol0 hΔ hωΩ hrΔ ψ₀).2.2.2⟩

end BeamSplitter

section ControlQubit

/-- Computational basis ket `|0⟩` of `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def ket0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
/-- Computational basis ket `|1⟩` of `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def ket1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
theorem ket0_def : ket0 = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by rfl
theorem ket1_def : ket1 = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by rfl
@[simp] theorem ket0_apply_zero : ket0 0 = 1 := by simp [ket0_def]
@[simp] theorem ket0_apply_one : ket0 1 = 0 := by simp [ket0_def]
@[simp] theorem ket1_apply_zero : ket1 0 = 0 := by simp [ket1_def]
@[simp] theorem ket1_apply_one : ket1 1 = 1 := by simp [ket1_def]
@[simp] theorem norm_ket0 : ‖ket0‖ = 1 := by simp [ket0_def]
@[simp] theorem norm_ket1 : ‖ket1‖ = 1 := by simp [ket1_def]
theorem inner_ket0_ket0 : ⟪ket0, ket0⟫_ℂ = 1 := by simp [ket0_def]
theorem inner_ket1_ket1 : ⟪ket1, ket1⟫_ℂ = 1 := by simp [ket1_def]
@[simp] theorem inner_ket0_ket1 : ⟪ket0, ket1⟫_ℂ = 0 := by
  simp [ket0_def, EuclideanSpace.inner_single_left]
@[simp] theorem inner_ket1_ket0 : ⟪ket1, ket0⟫_ℂ = 0 := by
  simp [ket1_def, EuclideanSpace.inner_single_left]
theorem euclideanSpace_fin2_eq_smul_ket0_add_smul_ket1 (a : EuclideanSpace ℂ (Fin 2)) :
    a = a 0 • ket0 + a 1 • ket1 := by ext i; fin_cases i <;> simp

/-- Projector `P₀ = |0⟩⟨0|` onto `ℂ ∙ |0⟩`. -/
noncomputable def ketProj0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ ket0 ket0
/-- Projector `P₁ = |1⟩⟨1|` onto `ℂ ∙ |1⟩`. -/
noncomputable def ketProj1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ ket1 ket1
theorem ketProj0_def : ketProj0 = InnerProductSpace.rankOne ℂ ket0 ket0 := by rfl
theorem ketProj1_def : ketProj1 = InnerProductSpace.rankOne ℂ ket1 ket1 := by rfl
@[simp] theorem ketProj0_apply (a : EuclideanSpace ℂ (Fin 2)) : ketProj0 a = a 0 • ket0 := by
  rw [ketProj0_def, InnerProductSpace.rankOne_apply, ket0_def, EuclideanSpace.inner_single_left]
  simp
@[simp] theorem ketProj1_apply (a : EuclideanSpace ℂ (Fin 2)) : ketProj1 a = a 1 • ket1 := by
  rw [ketProj1_def, InnerProductSpace.rankOne_apply, ket1_def, EuclideanSpace.inner_single_left]
  simp
theorem ketProj0_ket0 : ketProj0 ket0 = ket0 := by simp
theorem ketProj0_ket1 : ketProj0 ket1 = 0 := by simp
theorem ketProj1_ket0 : ketProj1 ket0 = 0 := by simp
theorem ketProj1_ket1 : ketProj1 ket1 = ket1 := by simp
@[simp] theorem ketProj0_add_ketProj1 :
    ketProj0 + ketProj1 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext a i; fin_cases i <;> simp
@[simp] theorem ketProj0_comp_ketProj0 : ketProj0 ∘L ketProj0 = ketProj0 := by ext a; simp
@[simp] theorem ketProj1_comp_ketProj1 : ketProj1 ∘L ketProj1 = ketProj1 := by ext a; simp
@[simp] theorem ketProj0_comp_ketProj1 : ketProj0 ∘L ketProj1 = 0 := by ext a; simp
@[simp] theorem ketProj1_comp_ketProj0 : ketProj1 ∘L ketProj0 = 0 := by ext a; simp

section TensorSubspaces

variable (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Isometric embedding `s ↦ |0⟩ ⊗ s` of the target sector `S` into `ℂ² ⊗ S`. -/
noncomputable def controlEmbed0 : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S where
  toFun s := ket0 ⊗ₜ[ℂ] s
  map_add' s₁ s₂ := TensorProduct.tmul_add ket0 s₁ s₂
  map_smul' c s := TensorProduct.tmul_smul c ket0 s
  norm_map' s := by simp

/-- Isometric embedding `s ↦ |1⟩ ⊗ s` of the target sector `S` into `ℂ² ⊗ S`. -/
noncomputable def controlEmbed1 : S →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S where
  toFun s := ket1 ⊗ₜ[ℂ] s
  map_add' s₁ s₂ := TensorProduct.tmul_add ket1 s₁ s₂
  map_smul' c s := TensorProduct.tmul_smul c ket1 s
  norm_map' s := by simp

theorem controlEmbed0_def : controlEmbed0 S = ⟨⟨⟨fun s ↦ ket0 ⊗ₜ[ℂ] s,
    fun s₁ s₂ ↦ TensorProduct.tmul_add ket0 s₁ s₂⟩,
    fun c s ↦ TensorProduct.tmul_smul c ket0 s⟩, fun s ↦ by simp⟩ := by rfl
theorem controlEmbed1_def : controlEmbed1 S = ⟨⟨⟨fun s ↦ ket1 ⊗ₜ[ℂ] s,
    fun s₁ s₂ ↦ TensorProduct.tmul_add ket1 s₁ s₂⟩,
    fun c s ↦ TensorProduct.tmul_smul c ket1 s⟩, fun s ↦ by simp⟩ := by rfl
@[simp] theorem controlEmbed0_apply (s : S) : controlEmbed0 S s = ket0 ⊗ₜ[ℂ] s := by rfl
@[simp] theorem controlEmbed1_apply (s : S) : controlEmbed1 S s = ket1 ⊗ₜ[ℂ] s := by rfl

/-- The control-`0` subspace `|0⟩ ⊗ S ≤ ℂ² ⊗ S`. -/
noncomputable def controlZeroSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :=
  LinearMap.range (controlEmbed0 S).toLinearMap
/-- The control-`1` subspace `|1⟩ ⊗ S ≤ ℂ² ⊗ S`. -/
noncomputable def controlOneSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :=
  LinearMap.range (controlEmbed1 S).toLinearMap
theorem controlZeroSubspace_def :
    controlZeroSubspace S = LinearMap.range (controlEmbed0 S).toLinearMap := by rfl
theorem controlOneSubspace_def :
    controlOneSubspace S = LinearMap.range (controlEmbed1 S).toLinearMap := by rfl
@[simp] theorem mem_controlZeroSubspace_iff (x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :
    x ∈ controlZeroSubspace S ↔ ∃ s : S, ket0 ⊗ₜ[ℂ] s = x := by simp [controlZeroSubspace_def]
@[simp] theorem mem_controlOneSubspace_iff (x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :
    x ∈ controlOneSubspace S ↔ ∃ s : S, ket1 ⊗ₜ[ℂ] s = x := by simp [controlOneSubspace_def]

private noncomputable def controlProj (i : Fin 2) :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S →ₗ[ℂ] S :=
  (TensorProduct.lid ℂ S).toLinearMap.comp
    ((innerSL ℂ (EuclideanSpace.single i (1 : ℂ))).toLinearMap.rTensor S)

@[simp] private lemma controlProj_tmul (i : Fin 2) (a : EuclideanSpace ℂ (Fin 2)) (s : S) :
    controlProj S i (a ⊗ₜ[ℂ] s) = a i • s := by
  change TensorProduct.lid ℂ S (⟪EuclideanSpace.single i (1 : ℂ), a⟫_ℂ ⊗ₜ[ℂ] s) = a i • s
  simp [EuclideanSpace.inner_single_left]

theorem exists_ket_tmul (x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :
    ∃ s₀ s₁ : S, x = ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁ := by
  induction x using TensorProduct.inductionOn with
  | tmul a s =>
    refine ⟨a 0 • s, a 1 • s, ?_⟩
    conv_lhs => rw [euclideanSpace_fin2_eq_smul_ket0_add_smul_ket1 a]
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  | add u v hu hv =>
    obtain ⟨u₀, u₁, rfl⟩ := hu
    obtain ⟨v₀, v₁, rfl⟩ := hv
    exact ⟨u₀ + v₀, u₁ + v₁, by simp only [TensorProduct.tmul_add]; abel⟩

theorem ket0_tmul_add_ket1_tmul_eq_iff {s₀ s₁ t₀ t₁ : S} :
    ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁ = ket0 ⊗ₜ[ℂ] t₀ + ket1 ⊗ₜ[ℂ] t₁ ↔ s₀ = t₀ ∧ s₁ = t₁ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h0 := congrArg (controlProj S 0) h; have h1 := congrArg (controlProj S 1) h
  simp only [map_add, controlProj_tmul, ket0_apply_zero, ket1_apply_zero, ket0_apply_one,
    ket1_apply_one, one_smul, zero_smul, add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

theorem controlOneSubspace_orthogonal : (controlOneSubspace S)ᗮ = controlZeroSubspace S := by
  apply le_antisymm
  · intro x hx; obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x
    have horth : ⟪ket1 ⊗ₜ[ℂ] s₁, ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁⟫_ℂ = 0 :=
      hx (ket1 ⊗ₜ[ℂ] s₁) ((mem_controlOneSubspace_iff S _).mpr ⟨s₁, rfl⟩)
    simp only [inner_add_right, TensorProduct.inner_tmul, inner_ket1_ket0, zero_mul, zero_add,
      inner_ket1_ket1, one_mul, inner_self_eq_zero] at horth
    subst horth; exact (mem_controlZeroSubspace_iff S _).mpr ⟨s₀, by simp⟩
  · rintro _ ⟨s₀, rfl⟩ _ ⟨s₁, rfl⟩
    change ⟪ket1 ⊗ₜ[ℂ] s₁, ket0 ⊗ₜ[ℂ] s₀⟫_ℂ = 0; simp

/-- Canonical linear isometry equivalence `S ≃ₗᵢ[ℂ] (controlOneSubspace S)ᗮ`. -/
noncomputable def controlZeroEquiv : S ≃ₗᵢ[ℂ] ↥(controlOneSubspace S)ᗮ where
  toLinearEquiv :=
    (LinearEquiv.ofInjective (controlEmbed0 S).toLinearMap (controlEmbed0 S).injective).trans
      (LinearEquiv.ofEq (controlZeroSubspace S) (controlOneSubspace S)ᗮ
        (controlOneSubspace_orthogonal S).symm)
  norm_map' s := (controlEmbed0 S).norm_map s

/-- Canonical linear isometry equivalence `S ≃ₗᵢ[ℂ] controlOneSubspace S`. -/
noncomputable def controlOneEquiv : S ≃ₗᵢ[ℂ] controlOneSubspace S where
  toLinearEquiv := LinearEquiv.ofInjective (controlEmbed1 S).toLinearMap (controlEmbed1 S).injective
  norm_map' s := (controlEmbed1 S).norm_map s

@[simp] theorem coe_controlZeroEquiv (s : S) :
    (controlZeroEquiv S s : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) = ket0 ⊗ₜ[ℂ] s := by rfl
@[simp] theorem coe_controlOneEquiv (s : S) :
    (controlOneEquiv S s : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) = ket1 ⊗ₜ[ℂ] s := by rfl
@[simp] theorem controlZeroEquiv_symm_tmul (s : S) :
    (controlZeroEquiv S).symm ⟨ket0 ⊗ₜ[ℂ] s, (controlOneSubspace_orthogonal S).symm ▸
      (mem_controlZeroSubspace_iff S _).mpr ⟨s, rfl⟩⟩ = s :=
  (controlZeroEquiv S).symm_apply_apply s
@[simp] theorem controlOneEquiv_symm_tmul (s : S) :
    (controlOneEquiv S).symm ⟨ket1 ⊗ₜ[ℂ] s, (mem_controlOneSubspace_iff S _).mpr ⟨s, rfl⟩⟩ = s :=
  (controlOneEquiv S).symm_apply_apply s

end TensorSubspaces

section ControlReduction

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

@[simp] theorem starProjection_controlOneSubspace_ket0 (s : S) :
    (controlOneSubspace S).starProjection (ket0 ⊗ₜ[ℂ] s) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, controlOneSubspace_orthogonal]
  exact (mem_controlZeroSubspace_iff S _).mpr ⟨s, rfl⟩
@[simp] theorem starProjection_controlOneSubspace_ket1 (s : S) :
    (controlOneSubspace S).starProjection (ket1 ⊗ₜ[ℂ] s) = ket1 ⊗ₜ[ℂ] s :=
  (controlOneSubspace S).starProjection_eq_self_iff.mpr
    ((mem_controlOneSubspace_iff S _).mpr ⟨s, rfl⟩)
theorem starProjection_controlOneSubspace_orth_ket0 (s : S) :
    (controlOneSubspace S)ᗮ.starProjection (ket0 ⊗ₜ[ℂ] s) = ket0 ⊗ₜ[ℂ] s := by
  refine (controlOneSubspace S)ᗮ.starProjection_eq_self_iff.mpr ?_
  rw [controlOneSubspace_orthogonal]; exact (mem_controlZeroSubspace_iff S _).mpr ⟨s, rfl⟩
theorem starProjection_controlOneSubspace_orth_ket1 (s : S) :
    (controlOneSubspace S)ᗮ.starProjection (ket1 ⊗ₜ[ℂ] s) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  exact (mem_controlOneSubspace_iff S _).mpr ⟨s, rfl⟩
@[simp] theorem orthogonalProjectionOnto_controlOneSubspace_ket0 (s : S) :
    (controlOneSubspace S).orthogonalProjectionOnto (ket0 ⊗ₜ[ℂ] s) = 0 := by
  ext1; simp [← (controlOneSubspace S).starProjection_apply]
@[simp] theorem orthogonalProjectionOnto_controlOneSubspace_ket1 (s : S) :
    (controlOneSubspace S).orthogonalProjectionOnto (ket1 ⊗ₜ[ℂ] s) = controlOneEquiv S s := by
  ext1; simp [← (controlOneSubspace S).starProjection_apply]

/-- Unitary reduction `Ω · U : S ≃ₗᵢ[ℂ] S` in the control-qubit tensor setting on `ℂ² ⊗ S`. -/
noncomputable def controlCircuitReduction
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) : S ≃ₗᵢ[ℂ] S :=
  (controlZeroEquiv S).trans
    ((unitaryReduction U ((controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S)))).trans
      (controlZeroEquiv S).symm)

theorem controlCircuitReduction_def
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) :
    controlCircuitReduction U Ω = (controlZeroEquiv S).trans
      ((unitaryReduction U ((controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S)))).trans
        (controlZeroEquiv S).symm) := by rfl

/-- Defining `ReductionSystem` characterization of `controlCircuitReduction U Ω` on `ℂ² ⊗ S`. -/
theorem controlCircuitReduction_apply_iff
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (Ω : S ≃ₗᵢ[ℂ] S) (ψ₀ φ₀ : S) :
    controlCircuitReduction U Ω ψ₀ = φ₀ ↔
      ∃ φ₁ : S, ket0 ⊗ₜ[ℂ] φ₀ + ket1 ⊗ₜ[ℂ] φ₁ = U (ket0 ⊗ₜ[ℂ] ψ₀ + ket1 ⊗ₜ[ℂ] Ω φ₁) := by
  rw [controlCircuitReduction_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  change (controlZeroEquiv S).symm.toEquiv _ = φ₀ ↔ _
  rw [← (controlZeroEquiv S).symm.toEquiv.eq_symm_apply]
  change unitaryReduction U ((controlOneEquiv S).symm.trans (Ω.trans (controlOneEquiv S)))
    (controlZeroEquiv S ψ₀) = controlZeroEquiv S φ₀ ↔ _
  rw [unitaryReduction_apply_eq_iff]; constructor
  · rintro ⟨ψ₁, φ₁, hsys⟩
    obtain ⟨heq, hψ⟩ := (reductionSystem_def _ _ _ _ _ _).mp hsys
    obtain ⟨s_out, hs_out⟩ := (mem_controlOneSubspace_iff S _).mp φ₁.2
    have hψ₁_val : (ψ₁ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) = ket1 ⊗ₜ[ℂ] Ω s_out := by
      rw [hψ, show φ₁ = controlOneEquiv S s_out from Subtype.ext hs_out.symm]; simp
    exact ⟨s_out, by simpa [← hs_out, hψ₁_val] using heq⟩
  · rintro ⟨φ₁, heq⟩
    exact ⟨controlOneEquiv S (Ω φ₁), controlOneEquiv S φ₁,
      (reductionSystem_def _ _ _ _ _ _).mpr ⟨by simpa using heq, by simp⟩⟩

end ControlReduction

end ControlQubit

section ControlledGateNoGo

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Controlled gate `C(V) = P₀ ⊗ I + P₁ ⊗ V` on `ℂ² ⊗ S`. -/
noncomputable def controlledGate (V : S ≃ₗᵢ[ℂ] S) :
    (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :=
  let toLM (W : S ≃ₗᵢ[ℂ] S) :
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →ₗ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :=
    TensorProduct.map ketProj0.toLinearMap LinearMap.id +
      TensorProduct.map ketProj1.toLinearMap W.toLinearMap
  have hmul : ∀ (W₁ W₂ : S ≃ₗᵢ[ℂ] S) x, toLM W₁ (toLM W₂ x) =
      TensorProduct.map ketProj0.toLinearMap LinearMap.id x +
        TensorProduct.map ketProj1.toLinearMap (W₁.toLinearMap.comp W₂.toLinearMap) x := by
    intro W₁ W₂ x; obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x; simp [toLM]
  { toFun := toLM V, invFun := toLM V.symm
    left_inv := fun x ↦ by rw [hmul]; obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x; simp
    right_inv := fun x ↦ by rw [hmul]; obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x; simp
    map_add' := fun x y ↦ map_add (toLM V) x y
    map_smul' := fun c x ↦ map_smul (toLM V) c x
    norm_map' := fun x ↦ by
      obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x
      have hact : toLM V (ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁) =
          ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] V s₁ := by
        simp only [toLM, LinearMap.add_apply, map_add, TensorProduct.map_tmul,
          ContinuousLinearMap.coe_coe, ketProj0_ket0, ketProj0_ket1, ketProj1_ket0,
          ketProj1_ket1, LinearMap.id_coe, id_eq, TensorProduct.zero_tmul, add_zero, zero_add]
        rfl
      change ‖toLM V (ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁)‖ =
        ‖ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁‖
      rw [hact, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
        norm_sq_eq_re_inner (𝕜 := ℂ)]
      congr 1
      simp only [inner_add_left, inner_add_right, TensorProduct.inner_tmul, inner_ket0_ket0,
        inner_ket0_ket1, inner_ket1_ket0, inner_ket1_ket1, one_mul, zero_mul, add_zero, zero_add,
        V.inner_map_map] }

@[simp] theorem controlledGate_apply_ket0 (V : S ≃ₗᵢ[ℂ] S) (s : S) :
    controlledGate V (ket0 ⊗ₜ[ℂ] s) = ket0 ⊗ₜ[ℂ] s := by
  change TensorProduct.map ketProj0.toLinearMap LinearMap.id (ket0 ⊗ₜ[ℂ] s) +
      TensorProduct.map ketProj1.toLinearMap V.toLinearMap (ket0 ⊗ₜ[ℂ] s) = ket0 ⊗ₜ[ℂ] s; simp

@[simp] theorem controlledGate_apply_ket1 (V : S ≃ₗᵢ[ℂ] S) (s : S) :
    controlledGate V (ket1 ⊗ₜ[ℂ] s) = ket1 ⊗ₜ[ℂ] V s := by
  change TensorProduct.map ketProj0.toLinearMap LinearMap.id (ket1 ⊗ₜ[ℂ] s) +
      TensorProduct.map ketProj1.toLinearMap V.toLinearMap (ket1 ⊗ₜ[ℂ] s) = ket1 ⊗ₜ[ℂ] V s; simp

theorem controlledGate_toContinuousLinearMap_eq (V : S ≃ₗᵢ[ℂ] S) :
    (controlledGate V : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) =
      TensorProduct.mapL ketProj0 (ContinuousLinearMap.id ℂ S) +
        TensorProduct.mapL ketProj1 (V : S →L[ℂ] S) := by
  apply ContinuousLinearMap.ext; intro x; obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x
  change controlledGate V (ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁) =
    (TensorProduct.mapL ketProj0 (ContinuousLinearMap.id ℂ S) +
      TensorProduct.mapL ketProj1 (V : S →L[ℂ] S)) (ket0 ⊗ₜ[ℂ] s₀ + ket1 ⊗ₜ[ℂ] s₁)
  simp [add_apply]

/-- Black-box phase-covariance no-go for `C(V)`: scaling `V ↦ ω V` (`‖ω‖ = 1, ω ≠ 1`) cannot
be compensated by any global phase factor `C(ω V) = ω' C(V)` on nontrivial `S`. -/
theorem controlledGate_not_phaseCovariant [Nontrivial S] (V : S ≃ₗᵢ[ℂ] S) {ω : ℂ}
    (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) :
    ¬ ∃ ω' : ℂ,
      (controlledGate (smulUnitEquiv hω V) :
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) =
      ω' • (controlledGate V :
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) := by
  rintro ⟨ω', hcov⟩; obtain ⟨s, hs0⟩ := exists_ne (0 : S)
  have happ0 := DFunLike.congr_fun hcov (ket0 ⊗ₜ[ℂ] s)
  have happ1 := DFunLike.congr_fun hcov (ket1 ⊗ₜ[ℂ] s)
  rw [smul_apply] at happ0 happ1
  change controlledGate (smulUnitEquiv hω V) (ket0 ⊗ₜ[ℂ] s) =
    ω' • controlledGate V (ket0 ⊗ₜ[ℂ] s) at happ0
  change controlledGate (smulUnitEquiv hω V) (ket1 ⊗ₜ[ℂ] s) =
    ω' • controlledGate V (ket1 ⊗ₜ[ℂ] s) at happ1
  rw [controlledGate_apply_ket0] at happ0
  rw [controlledGate_apply_ket1, controlledGate_apply_ket1, smulUnitEquiv_apply] at happ1
  have hin0 := congrArg (fun z ↦ ⟪ket0 ⊗ₜ[ℂ] s, z⟫_ℂ) happ0
  rw [inner_smul_right, TensorProduct.inner_tmul, inner_ket0_ket0, one_mul] at hin0
  have hω' : ω' = 1 := mul_right_cancel₀ (inner_self_ne_zero.mpr hs0) (by simpa using hin0.symm)
  rw [hω', one_smul] at happ1
  have hin1 := congrArg (fun z ↦ ⟪ket1 ⊗ₜ[ℂ] V s, z⟫_ℂ) happ1
  rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, inner_ket1_ket1, one_mul, one_mul,
    inner_smul_right] at hin1
  have hVs0 : V s ≠ 0 := fun h ↦ hs0 (V.injective (h.trans (map_zero V).symm))
  exact hω1 (mul_right_cancel₀ (inner_self_ne_zero.mpr hVs0) (hin1.trans (one_mul _).symm))

end ControlledGateNoGo

section SelfControlledGate

/-- Self-controlled operator `P₀ ⊗ I + U (P₁ ⊗ I)` acting on `ℂ² ⊗ S`. -/
noncomputable def selfControlledGate {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :
    (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :=
  TensorProduct.mapL ketProj0 (ContinuousLinearMap.id ℂ S) +
    U ∘L TensorProduct.mapL ketProj1 (ContinuousLinearMap.id ℂ S)

theorem selfControlledGate_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :
    selfControlledGate U = TensorProduct.mapL ketProj0 (ContinuousLinearMap.id ℂ S) +
      U ∘L TensorProduct.mapL ketProj1 (ContinuousLinearMap.id ℂ S) := by rfl

@[simp] theorem selfControlledGate_apply_ket0 {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S]
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) (s : S) :
    selfControlledGate U (ket0 ⊗ₜ[ℂ] s) = ket0 ⊗ₜ[ℂ] s := by
  simp [selfControlledGate_def]

@[simp] theorem selfControlledGate_apply_ket1 {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S]
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) (s : S) :
    selfControlledGate U (ket1 ⊗ₜ[ℂ] s) = U (ket1 ⊗ₜ[ℂ] s) := by
  simp [selfControlledGate_def]

/-- Exact identification of `selfControlledGate U` with the ambient loop operator
`F₀ + U F₁` (`(controlOneSubspace S)ᗮ.starProjection + extLoopOp U id`) from `Defs`. -/
theorem selfControlledGate_eq_starProjection_add_extLoopOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :
    selfControlledGate (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) =
      (controlOneSubspace S)ᗮ.starProjection +
        extLoopOp U (LinearIsometryEquiv.refl ℂ (controlOneSubspace S)) := by
  ext1 x; obtain ⟨s₀, s₁, rfl⟩ := exists_ket_tmul S x
  simp only [map_add, selfControlledGate_apply_ket0, selfControlledGate_apply_ket1, add_apply,
    starProjection_controlOneSubspace_orth_ket0, starProjection_controlOneSubspace_orth_ket1,
    extLoopOp_apply, orthogonalProjectionOnto_controlOneSubspace_ket0,
    orthogonalProjectionOnto_controlOneSubspace_ket1, LinearIsometryEquiv.coe_refl,
    Submodule.coe_zero, map_zero, add_zero, zero_add, id_eq, coe_controlOneEquiv]
  rfl

/-- Iterated decomposition `(P₀ ⊗ I + U (P₁ ⊗ I)) ^ n = F₁ (U F₁) ^ n + ∑_{k=0}^n F₀ (U F₁) ^ k`
expressing powers of the self-controlled gate in terms of `extLoopOp`. -/
theorem selfControlledGate_pow_eq {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) (n : ℕ) :
    (selfControlledGate (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))) ^ n =
      (controlOneSubspace S).starProjection ∘L
          (extLoopOp U (LinearIsometryEquiv.refl ℂ (controlOneSubspace S)) ^ n) +
        ∑ k ∈ Finset.range (n + 1), (controlOneSubspace S)ᗮ.starProjection ∘L
          (extLoopOp U (LinearIsometryEquiv.refl ℂ (controlOneSubspace S)) ^ k) := by
  rw [selfControlledGate_eq_starProjection_add_extLoopOp]
  set F₁ := controlOneSubspace S; set P₀ := F₁ᗮ.starProjection; set P₁ := F₁.starProjection
  set X := extLoopOp U (LinearIsometryEquiv.refl ℂ F₁)
  have hP01 : P₀ ∘L P₁ = 0 := by
    ext x; rw [ContinuousLinearMap.comp_apply, zero_apply]
    exact F₁ᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal F₁ (F₁.starProjection_apply_mem x))
  have hP00 : P₀ ∘L P₀ = P₀ := by
    ext x; rw [ContinuousLinearMap.comp_apply]
    exact F₁ᗮ.starProjection_eq_self_iff.mpr (F₁ᗮ.starProjection_apply_mem x)
  have hXP0 : X ∘L P₀ = 0 := by
    ext x; rw [ContinuousLinearMap.comp_apply, zero_apply]
    change extLoopOp U (LinearIsometryEquiv.refl ℂ F₁) (P₀ x) = 0
    rw [extLoopOp_apply, F₁.orthogonalProjectionOnto_eq_zero_iff.mpr
      (F₁ᗮ.starProjection_apply_mem x), map_zero, Submodule.coe_zero, map_zero]
  have hXP1 : X ∘L P₁ = X := by
    ext x; rw [ContinuousLinearMap.comp_apply]
    change extLoopOp U (LinearIsometryEquiv.refl ℂ F₁) (P₁ x) =
      extLoopOp U (LinearIsometryEquiv.refl ℂ F₁) x
    rw [extLoopOp_apply, extLoopOp_apply]
    have hproj : F₁.orthogonalProjectionOnto (P₁ x) = F₁.orthogonalProjectionOnto x := by
      apply Subtype.ext
      rw [← F₁.starProjection_apply, ← F₁.starProjection_apply]
      exact F₁.starProjection_eq_self_iff.mpr (F₁.starProjection_apply_mem x)
    rw [hproj]
  have hsumP : P₀ + P₁ = ContinuousLinearMap.id ℂ _ := by
    ext x; rw [add_apply, ContinuousLinearMap.id_apply, add_comm]
    exact F₁.starProjection_add_starProjection_orthogonal x
  have hcomp_sum (A : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ]
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) (m : ℕ)
      (f : ℕ → (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) :
      A ∘L (∑ k ∈ Finset.range m, f k) = ∑ k ∈ Finset.range m, A ∘L f k := by
    ext x; simp [sum_apply, map_sum]
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    rw [← hsumP, add_comm]
  | succ n ih =>
    rw [pow_succ', ih, ContinuousLinearMap.mul_def, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, hcomp_sum, hcomp_sum]
    rw [show P₀ ∘L (P₁ ∘L (X ^ n)) = 0 by
        rw [← ContinuousLinearMap.comp_assoc, hP01, ContinuousLinearMap.zero_comp],
      show X ∘L (P₁ ∘L (X ^ n)) = X ^ (n + 1) by
        rw [← ContinuousLinearMap.comp_assoc, hXP1, pow_succ', ContinuousLinearMap.mul_def],
      Finset.sum_congr rfl fun k _ ↦ by rw [← ContinuousLinearMap.comp_assoc, hP00],
      show (∑ k ∈ Finset.range (n + 1), X ∘L (P₀ ∘L (X ^ k))) = 0 from
        Finset.sum_eq_zero fun k _ ↦ by
          rw [← ContinuousLinearMap.comp_assoc, hXP0, ContinuousLinearMap.zero_comp],
      zero_add, add_zero]
    conv_lhs =>
      rw [show X ^ (n + 1) = P₀ ∘L (X ^ (n + 1)) + P₁ ∘L (X ^ (n + 1)) by
        rw [← ContinuousLinearMap.add_comp, hsumP, ContinuousLinearMap.id_comp]]
    conv_rhs => rw [Finset.sum_range_succ]
    abel

/-- Pauli-`X` bit-flip unitary on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def pauliX : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
theorem pauliX_def :
    pauliX = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1) := by rfl
@[simp] theorem pauliX_ket0 : pauliX ket0 = ket1 := by simp [pauliX_def, ket0_def, ket1_def]
@[simp] theorem pauliX_ket1 : pauliX ket1 = ket0 := by simp [pauliX_def, ket0_def, ket1_def]

/-- Non-unitarity and non-invertibility of `selfControlledGate (pauliX ⊗ id_S)` on nontrivial
`S`: it annihilates `|0⟩ ⊗ s - |1⟩ ⊗ s ≠ 0`. -/
theorem selfControlledGate_pauliX_not_unitary {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [Nontrivial S] :
    let U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :=
      pauliX.rTensor S
    let G : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) :=
      selfControlledGate (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S))
    (∃ x ≠ 0, G x = 0) ∧ ¬ Function.Injective G ∧ ¬ IsUnit G ∧ ¬ Isometry G ∧
      ¬ ∃ W : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) ≃ₗᵢ[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S),
        (W : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) = G := by
  intro U G; obtain ⟨s, hs0⟩ := exists_ne (0 : S)
  let x : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S := ket0 ⊗ₜ[ℂ] s - ket1 ⊗ₜ[ℂ] s
  have hx0 : x ≠ 0 := fun h ↦ hs0 <| by
    have hin := congrArg (fun z ↦ ⟪ket0 ⊗ₜ[ℂ] s, z⟫_ℂ) h
    simpa [x, inner_sub_right, TensorProduct.inner_tmul] using hin
  have hGx : G x = 0 := by
    simp only [G, x, map_sub, selfControlledGate_apply_ket0, selfControlledGate_apply_ket1]
    have hU1 : (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) (ket1 ⊗ₜ[ℂ] s) = ket0 ⊗ₜ[ℂ] s := by
      change pauliX.rTensor S (ket1 ⊗ₜ[ℂ] s) = ket0 ⊗ₜ[ℂ] s; simp
    rw [hU1, sub_self]
  have hnotInj : ¬ Function.Injective G := fun hinj ↦ hx0 (hinj (hGx.trans (map_zero G).symm))
  have hnotUnit : ¬ IsUnit G := by
    rintro ⟨u, hu⟩
    have hmul : ((↑u⁻¹ : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] S)) ∘L G) x = x := by
      rw [← hu, ← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]
    rw [ContinuousLinearMap.comp_apply, hGx, map_zero] at hmul; exact hx0 hmul.symm
  exact ⟨⟨x, hx0, hGx⟩, hnotInj, hnotUnit, fun hiso ↦ hnotInj hiso.injective,
    fun ⟨W, hW⟩ ↦ hnotInj (hW ▸ W.injective)⟩

end SelfControlledGate

section MultiQubitAndOptical

/-- No injective linear map (in particular, no linear isometry or unitary) can collapse an
orthonormal family indexed by a nontrivial type to a single vector. -/
theorem orthonormal_not_injective_collapse {ι : Type*} [Nontrivial ι] {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (u : ι → K) (hu : Orthonormal ℂ u)
    (v₀ : K) : ¬ ∃ L : K →ₗ[ℂ] K, Function.Injective L ∧ ∀ n, L (u n) = v₀ := by
  rintro ⟨L, hinj, hcol⟩; obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have heq : u i = u j := hinj ((hcol i).trans (hcol j).symm)
  have horth : ⟪u i, u j⟫_ℂ = 0 := hu.2 hij
  have h1 : ⟪u i, u i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu.1 i]; simp
  rw [← heq, h1] at horth; norm_num at horth

theorem orthonormal_not_unitary_collapse {ι : Type*} [Nontrivial ι] {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (u : ι → K) (hu : Orthonormal ℂ u)
    (v₀ : K) : ¬ ∃ U : K ≃ₗᵢ[ℂ] K, ∀ n, U (u n) = v₀ := fun ⟨U, hU⟩ ↦
  orthonormal_not_injective_collapse u hu v₀ ⟨U.toLinearMap, U.injective, hU⟩

theorem orthonormal_nat_not_unitary_collapse {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (u : ℕ → K) (hu : Orthonormal ℂ u) (v₀ : K) :
    ¬ ∃ U : K ≃ₗᵢ[ℂ] K, ∀ n, U (u n) = v₀ :=
  orthonormal_not_unitary_collapse u hu v₀

/-- Left bra contraction `⟨k| ⊗ I : K ⊗ S →L[ℂ] S` mapping `u ⊗ₜ s ↦ ⟪k, u⟫_ℂ • s`. -/
noncomputable def braLeft {K S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] (k : K) : K ⊗[ℂ] S →L[ℂ] S :=
  (TensorProduct.lidIsometry ℂ S).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (innerSL ℂ k).rTensor S

theorem braLeft_def {K S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] (k : K) :
    braLeft (S := S) k =
      (TensorProduct.lidIsometry ℂ S).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (innerSL ℂ k).rTensor S := by rfl

@[simp] theorem braLeft_tmul {K S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] (k u : K) (s : S) :
    braLeft (S := S) k (u ⊗ₜ[ℂ] s) = ⟪k, u⟫_ℂ • s := by
  rw [braLeft_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.rTensor_tmul]
  change (TensorProduct.lidIsometry ℂ S) (⟪k, u⟫_ℂ ⊗ₜ[ℂ] s) = ⟪k, u⟫_ℂ • s; simp

/-- Partial trace over a finite-dimensional auxiliary Hilbert space `K` acting on operators
on `K ⊗ S`. -/
noncomputable def partialTraceLeft {K S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (ρ : (K ⊗[ℂ] S) →L[ℂ] (K ⊗[ℂ] S)) : S →L[ℂ] S :=
  let b := stdOrthonormalBasis ℂ K
  ∑ k, braLeft (S := S) (b k) ∘L ρ ∘L TensorProduct.mkL ℂ K S (b k)

theorem partialTraceLeft_def {K S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (ρ : (K ⊗[ℂ] S) →L[ℂ] (K ⊗[ℂ] S)) :
    partialTraceLeft ρ = ∑ k, braLeft (S := S) (stdOrthonormalBasis ℂ K k) ∘L
      ρ ∘L TensorProduct.mkL ℂ K S (stdOrthonormalBasis ℂ K k) := by rfl

theorem partialTraceLeft_rankOne_sum_tmul {K S : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {m : ℕ} (u : Fin m → K) (hu : Orthonormal ℂ u) (φ : Fin m → S) :
    partialTraceLeft
        (InnerProductSpace.rankOne ℂ (∑ i, u i ⊗ₜ[ℂ] φ i) (∑ i, u i ⊗ₜ[ℂ] φ i)) =
      ∑ i, InnerProductSpace.rankOne ℂ (φ i) (φ i) := by
  let b := stdOrthonormalBasis ℂ K; ext1 s; rw [partialTraceLeft_def]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, TensorProduct.mkL_apply_apply,
    InnerProductSpace.rankOne_apply, map_sum, map_smul, braLeft_tmul, TensorProduct.inner_tmul]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ k, ∑ j, (⟪u j, b k⟫_ℂ * ⟪φ j, s⟫_ℂ) • (⟪b k, u i⟫_ℂ • φ i)
      = ∑ j, (∑ k, ⟪u j, b k⟫_ℂ * ⟪b k, u i⟫_ℂ) • (⟪φ j, s⟫_ℂ • φ i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [smul_smul, ← Finset.sum_smul]
          congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j, (if j = i then (1 : ℂ) else 0) • (⟪φ j, s⟫_ℂ • φ i) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [b.sum_inner_mul_inner (u j) (u i)]
          by_cases hij : j = i
          · subst hij; simp [hu.1 j]
          · simp [hij, hu.2 hij]
    _ = ⟪φ i, s⟫_ℂ • φ i := by simp

/-- Partial tracing an entangled state `∑ i, u_i ⊗ φ_i` with orthonormal `u_i` and nonzero
orthogonal `φ_i` (`m ≥ 2`) gives the incoherent mixture `∑ i, |φ_i⟩⟨φ_i|`, strictly unequal to
the coherent pure state `|∑ i, φ_i⟩⟨∑ i, φ_i|`. -/
theorem incoherent_mixture_ne_coherent_sum {K S : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {m : ℕ} (hm : 2 ≤ m) (u : Fin m → K) (hu : Orthonormal ℂ u)
    (φ : Fin m → S) (hφ_orth : ∀ ⦃i j : Fin m⦄, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0)
    (hφ_ne : ∀ i, φ i ≠ 0) :
    partialTraceLeft
        (InnerProductSpace.rankOne ℂ (∑ i, u i ⊗ₜ[ℂ] φ i) (∑ i, u i ⊗ₜ[ℂ] φ i)) =
        ∑ i, InnerProductSpace.rankOne ℂ (φ i) (φ i) ∧
      partialTraceLeft
        (InnerProductSpace.rankOne ℂ (∑ i, u i ⊗ₜ[ℂ] φ i) (∑ i, u i ⊗ₜ[ℂ] φ i)) ≠
        InnerProductSpace.rankOne ℂ (∑ i, φ i) (∑ i, φ i) := by
  have htr := partialTraceLeft_rankOne_sum_tmul u hu φ
  refine ⟨htr, fun heq ↦ ?_⟩; rw [htr] at heq
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hin := congrArg (fun z ↦ ⟪φ i1, z⟫_ℂ) (DFunLike.congr_fun heq (φ i0))
  simp only [sum_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
    sum_inner] at hin
  have hL : (∑ x : Fin m, ⟪φ x, φ i0⟫_ℂ * ⟪φ i1, φ x⟫_ℂ) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      by_cases hx0 : x = i0
      · subst hx0; rw [hφ_orth h01.symm, mul_zero]
      · rw [hφ_orth hx0, zero_mul]
  have hsum_i0 : (∑ x : Fin m, ⟪φ x, φ i0⟫_ℂ) = ⟪φ i0, φ i0⟫_ℂ :=
    Finset.sum_eq_single i0 (fun x _ hx0 ↦ hφ_orth hx0) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hsum_i1 : (∑ x : Fin m, ⟪φ i1, φ x⟫_ℂ) = ⟪φ i1, φ i1⟫_ℂ :=
    Finset.sum_eq_single i1 (fun x _ hx1 ↦ hφ_orth hx1.symm) (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hL, hsum_i0, hsum_i1] at hin
  rcases mul_eq_zero.mp hin.symm with h | h
  · exact hφ_ne i0 (inner_self_eq_zero.mp h)
  · exact hφ_ne i1 (inner_self_eq_zero.mp h)

/-- Partial trace over a finite-dimensional subspace `W ≤ K` acting on operators on `K ⊗ S`
(valid without assuming `FiniteDimensional ℂ K`). -/
noncomputable def partialTraceLeftSub {K S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] (W : Submodule ℂ K) [FiniteDimensional ℂ W]
    (ρ : (K ⊗[ℂ] S) →L[ℂ] (K ⊗[ℂ] S)) : S →L[ℂ] S :=
  let b := stdOrthonormalBasis ℂ W
  ∑ k, braLeft (S := S) (b k : K) ∘L ρ ∘L TensorProduct.mkL ℂ K S (b k : K)

theorem partialTraceLeftSub_def {K S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] (W : Submodule ℂ K) [FiniteDimensional ℂ W]
    (ρ : (K ⊗[ℂ] S) →L[ℂ] (K ⊗[ℂ] S)) :
    partialTraceLeftSub W ρ = ∑ k, braLeft (S := S) (stdOrthonormalBasis ℂ W k : K) ∘L
      ρ ∘L TensorProduct.mkL ℂ K S (stdOrthonormalBasis ℂ W k : K) := by rfl

theorem partialTraceLeftSub_rankOne_sum_tmul {K S : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (W : Submodule ℂ K) [FiniteDimensional ℂ W] {m : ℕ} (u : Fin m → K) (hu : Orthonormal ℂ u)
    (huW : ∀ i, u i ∈ W) (φ : Fin m → S) :
    partialTraceLeftSub W
        (InnerProductSpace.rankOne ℂ (∑ i, u i ⊗ₜ[ℂ] φ i) (∑ i, u i ⊗ₜ[ℂ] φ i)) =
      ∑ i, InnerProductSpace.rankOne ℂ (φ i) (φ i) := by
  let b := stdOrthonormalBasis ℂ W; ext1 s; rw [partialTraceLeftSub_def]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, TensorProduct.mkL_apply_apply,
    InnerProductSpace.rankOne_apply, map_sum, map_smul, braLeft_tmul, TensorProduct.inner_tmul]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ k, ∑ j, (⟪u j, (b k : K)⟫_ℂ * ⟪φ j, s⟫_ℂ) • (⟪(b k : K), u i⟫_ℂ • φ i)
      = ∑ j, (∑ k, ⟪u j, (b k : K)⟫_ℂ * ⟪(b k : K), u i⟫_ℂ) • (⟪φ j, s⟫_ℂ • φ i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [smul_smul, ← Finset.sum_smul]
          congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j, (if j = i then (1 : ℂ) else 0) • (⟪φ j, s⟫_ℂ • φ i) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsum := b.sum_inner_mul_inner (⟨u j, huW j⟩ : W) (⟨u i, huW i⟩ : W)
          simp only [Submodule.coe_inner] at hsum
          change (∑ k, ⟪u j, (b k : K)⟫_ℂ * ⟪(b k : K), u i⟫_ℂ) = ⟪u j, u i⟫_ℂ at hsum
          rw [hsum]
          by_cases hij : j = i
          · subst hij; simp [hu.1 j]
          · simp [hij, hu.2 hij]
    _ = ⟪φ i, s⟫_ℂ • φ i := by simp

/-- Subspace-traced incoherent-vs-coherent mixture inequality without `[FiniteDimensional ℂ K]`:
tracing over any finite-dimensional `W ≤ K` containing `u 0, …, u (m-1)` yields the incoherent
mixture `∑ i, |φ_i⟩⟨φ_i|`, unequal to `|∑ i, φ_i⟩⟨∑ i, φ_i|`. -/
theorem incoherent_mixture_ne_coherent_sum_sub {K S : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (W : Submodule ℂ K) [FiniteDimensional ℂ W] {m : ℕ} (hm : 2 ≤ m) (u : Fin m → K)
    (hu : Orthonormal ℂ u) (huW : ∀ i, u i ∈ W) (φ : Fin m → S)
    (hφ_orth : ∀ ⦃i j : Fin m⦄, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0) (hφ_ne : ∀ i, φ i ≠ 0) :
    partialTraceLeftSub W
        (InnerProductSpace.rankOne ℂ (∑ i, u i ⊗ₜ[ℂ] φ i) (∑ i, u i ⊗ₜ[ℂ] φ i)) =
        ∑ i, InnerProductSpace.rankOne ℂ (φ i) (φ i) ∧
      partialTraceLeftSub W
        (InnerProductSpace.rankOne ℂ (∑ i, u i ⊗ₜ[ℂ] φ i) (∑ i, u i ⊗ₜ[ℂ] φ i)) ≠
        InnerProductSpace.rankOne ℂ (∑ i, φ i) (∑ i, φ i) := by
  have htr := partialTraceLeftSub_rankOne_sum_tmul W u hu huW φ
  refine ⟨htr, fun heq ↦ ?_⟩; rw [htr] at heq
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hin := congrArg (fun z ↦ ⟪φ i1, z⟫_ℂ) (DFunLike.congr_fun heq (φ i0))
  simp only [sum_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
    sum_inner] at hin
  have hL : (∑ x : Fin m, ⟪φ x, φ i0⟫_ℂ * ⟪φ i1, φ x⟫_ℂ) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      by_cases hx0 : x = i0
      · subst hx0; rw [hφ_orth h01.symm, mul_zero]
      · rw [hφ_orth hx0, zero_mul]
  have hsum_i0 : (∑ x : Fin m, ⟪φ x, φ i0⟫_ℂ) = ⟪φ i0, φ i0⟫_ℂ :=
    Finset.sum_eq_single i0 (fun x _ hx0 ↦ hφ_orth hx0) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hsum_i1 : (∑ x : Fin m, ⟪φ i1, φ x⟫_ℂ) = ⟪φ i1, φ i1⟫_ℂ :=
    Finset.sum_eq_single i1 (fun x _ hx1 ↦ hφ_orth hx1.symm) (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hL, hsum_i0, hsum_i1] at hin
  rcases mul_eq_zero.mp hin.symm with h | h
  · exact hφ_ne i0 (inner_self_eq_zero.mp h)
  · exact hφ_ne i1 (inner_self_eq_zero.mp h)

/-- Horizontal polarization ket `|H⟩ = |0⟩`. -/
noncomputable abbrev ketH : EuclideanSpace ℂ (Fin 2) := ket0
/-- Vertical polarization ket `|V⟩ = |1⟩`. -/
noncomputable abbrev ketV : EuclideanSpace ℂ (Fin 2) := ket1
/-- Right-moving photon momentum ket `|R⟩`. -/
noncomputable def ketR : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
/-- Left-moving photon momentum ket `|L⟩`. -/
noncomputable def ketL : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
theorem ketR_def : ketR = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by rfl
theorem ketL_def : ketL = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by rfl
@[simp] theorem norm_ketR : ‖ketR‖ = 1 := by simp [ketR_def]
@[simp] theorem norm_ketL : ‖ketL‖ = 1 := by simp [ketL_def]
@[simp] theorem inner_ketR_ketL : ⟪ketR, ketL⟫_ℂ = 0 := by
  simp [ketR_def, ketL_def, EuclideanSpace.inner_single_left]
@[simp] theorem inner_ketL_ketR : ⟪ketL, ketR⟫_ℂ = 0 := by
  simp [ketR_def, ketL_def, EuclideanSpace.inner_single_left]

/-- Polarization-controlled optical reduction on `(K_pol ⊗ S_mom)` (`|H⟩, |V⟩` and `|R⟩, |L⟩`)
paired with the infinite-dimensional pulsed time-bin delay obstruction. -/
theorem fig8_optical_implementation
    (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)))
    (ψR ψL : ℂ) {K_bin : Type*} [NormedAddCommGroup K_bin] [InnerProductSpace ℂ K_bin]
    (u : ℕ → K_bin) (hu : Orthonormal ℂ u)
    {cR cL : ℂ} (hcR : cR ≠ 0) (hcL : cL ≠ 0) :
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := ψR • ketR + ψL • ketL
    let φ₀ : EuclideanSpace ℂ (Fin 2) :=
      controlCircuitReduction U (LinearIsometryEquiv.refl ℂ _) ψ₀
    (∃ φ₁ : EuclideanSpace ℂ (Fin 2),
      ketH ⊗ₜ[ℂ] φ₀ + ketV ⊗ₜ[ℂ] φ₁ = U (ketH ⊗ₜ[ℂ] ψ₀ + ketV ⊗ₜ[ℂ] φ₁)) ∧
      φ₀ = φ₀ 0 • ketR + φ₀ 1 • ketL ∧ ‖φ₀‖ = ‖ψ₀‖ ∧
      (∀ v₀ : K_bin, ¬ ∃ L : K_bin ≃ₗᵢ[ℂ] K_bin, ∀ n, L (u n) = v₀) ∧
      (∃ W : Submodule ℂ K_bin, FiniteDimensional ℂ W ∧ u 0 ∈ W ∧ u 1 ∈ W) ∧
      (∀ (W : Submodule ℂ K_bin) [FiniteDimensional ℂ W], u 0 ∈ W → u 1 ∈ W →
        partialTraceLeftSub W (InnerProductSpace.rankOne ℂ
          (u 0 ⊗ₜ[ℂ] (cR • ketR) + u 1 ⊗ₜ[ℂ] (cL • ketL))
          (u 0 ⊗ₜ[ℂ] (cR • ketR) + u 1 ⊗ₜ[ℂ] (cL • ketL))) =
          InnerProductSpace.rankOne ℂ (cR • ketR) (cR • ketR) +
            InnerProductSpace.rankOne ℂ (cL • ketL) (cL • ketL) ∧
        partialTraceLeftSub W (InnerProductSpace.rankOne ℂ
          (u 0 ⊗ₜ[ℂ] (cR • ketR) + u 1 ⊗ₜ[ℂ] (cL • ketL))
          (u 0 ⊗ₜ[ℂ] (cR • ketR) + u 1 ⊗ₜ[ℂ] (cL • ketL))) ≠
          InnerProductSpace.rankOne ℂ (cR • ketR + cL • ketL) (cR • ketR + cL • ketL)) := by
  intro ψ₀ φ₀
  have hred := (controlCircuitReduction_apply_iff U (LinearIsometryEquiv.refl ℂ _) ψ₀ φ₀).mp rfl
  change ∃ φ₁ : EuclideanSpace ℂ (Fin 2),
    ket0 ⊗ₜ[ℂ] φ₀ + ket1 ⊗ₜ[ℂ] φ₁ = U (ket0 ⊗ₜ[ℂ] ψ₀ + ket1 ⊗ₜ[ℂ] φ₁) at hred
  let u₂ : Fin 2 → K_bin := fun i ↦ u i
  have hu₂ : Orthonormal ℂ u₂ := by
    rw [orthonormal_iff_ite]; intro i j; by_cases hij : i = j
    · subst hij
      have hn : ‖u₂ i‖ = 1 := hu.1 ↑i
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inner_self_eq_norm_sq_to_K, hn]; norm_num
    · simpa [u₂, hij] using hu.2 (Fin.val_ne_of_ne hij)
  let φ₂ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ match i with
    | 0 => cR • ketR | 1 => cL • ketL
  have hφ_orth : ∀ ⦃i j : Fin 2⦄, i ≠ j → ⟪φ₂ i, φ₂ j⟫_ℂ = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [φ₂]
  have hφ_ne : ∀ i : Fin 2, φ₂ i ≠ 0 := fun i ↦ by
    fin_cases i <;> exact smul_ne_zero (by assumption) fun h ↦ by
      have := congrArg norm h; simp at this
  let W₀ : Submodule ℂ K_bin := Submodule.span ℂ ({u 0, u 1} : Set K_bin)
  have hW₀_fin : FiniteDimensional ℂ W₀ := FiniteDimensional.span_of_finite ℂ (by simp)
  have hu₀0 : u 0 ∈ W₀ := Submodule.subset_span (by simp)
  have hu₀1 : u 1 ∈ W₀ := Submodule.subset_span (by simp)
  refine ⟨hred, by
      rw [ketR_def, ketL_def, ← ket0_def, ← ket1_def]
      exact euclideanSpace_fin2_eq_smul_ket0_add_smul_ket1 φ₀,
    (controlCircuitReduction U (LinearIsometryEquiv.refl ℂ _)).norm_map ψ₀,
    fun v₀ ↦ orthonormal_nat_not_unitary_collapse u hu v₀, ⟨W₀, hW₀_fin, hu₀0, hu₀1⟩, ?_⟩
  intro W _ hu0W hu1W
  have huW : ∀ i : Fin 2, u₂ i ∈ W := fun i ↦ by fin_cases i <;> assumption
  obtain ⟨htr, hne⟩ :=
    incoherent_mixture_ne_coherent_sum_sub W (le_refl 2) u₂ hu₂ huW φ₂ hφ_orth hφ_ne
  simpa only [Fin.sum_univ_two, u₂, φ₂, Fin.val_zero, Fin.val_one] using And.intro htr hne

/-- Concrete non-vacuity witness for `fig8_optical_implementation` on the infinite-dimensional
separable Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem fig8_optical_implementation_nonvacuous :
    ∃ (K_bin : Type) (_ : NormedAddCommGroup K_bin) (_ : InnerProductSpace ℂ K_bin)
      (u : ℕ → K_bin)
      (U : (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℂ]
        (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)))
      (ψR ψL cR cL : ℂ),
      Orthonormal ℂ u ∧ cR ≠ 0 ∧ cL ≠ 0 ∧
      (let ψ₀ : EuclideanSpace ℂ (Fin 2) := ψR • ketR + ψL • ketL
       let φ₀ : EuclideanSpace ℂ (Fin 2) :=
         controlCircuitReduction U (LinearIsometryEquiv.refl ℂ _) ψ₀
       (∃ φ₁ : EuclideanSpace ℂ (Fin 2),
         ketH ⊗ₜ[ℂ] φ₀ + ketV ⊗ₜ[ℂ] φ₁ = U (ketH ⊗ₜ[ℂ] ψ₀ + ketV ⊗ₜ[ℂ] φ₁)) ∧
         φ₀ = φ₀ 0 • ketR + φ₀ 1 • ketL ∧ ‖φ₀‖ = ‖ψ₀‖ ∧
         (∀ v₀ : K_bin, ¬ ∃ L : K_bin ≃ₗᵢ[ℂ] K_bin, ∀ n, L (u n) = v₀) ∧
         (∃ W : Submodule ℂ K_bin, FiniteDimensional ℂ W ∧ u 0 ∈ W ∧ u 1 ∈ W) ∧
         (∀ (W : Submodule ℂ K_bin) [FiniteDimensional ℂ W], u 0 ∈ W → u 1 ∈ W →
           partialTraceLeftSub W (InnerProductSpace.rankOne ℂ
             (u 0 ⊗ₜ[ℂ] (cR • ketR) + u 1 ⊗ₜ[ℂ] (cL • ketL))
             (u 0 ⊗ₜ[ℂ] (cR • ketR) + u 1 ⊗ₜ[ℂ] (cL • ketL))) =
             InnerProductSpace.rankOne ℂ (cR • ketR) (cR • ketR) +
               InnerProductSpace.rankOne ℂ (cL • ketL) (cL • ketL) ∧
           partialTraceLeftSub W (InnerProductSpace.rankOne ℂ
             (u 0 ⊗ₜ[ℂ] (cR • ketR) + u 1 ⊗ₜ[ℂ] (cL • ketL))
             (u 0 ⊗ₜ[ℂ] (cR • ketR) + u 1 ⊗ₜ[ℂ] (cL • ketL))) ≠
             InnerProductSpace.rankOne ℂ (cR • ketR + cL • ketL) (cR • ketR + cL • ketL))) := by
  let K_bin := ↥(lp (fun _ : ℕ ↦ ℂ) 2)
  let u : ℕ → K_bin := fun n ↦ lp.single 2 n (1 : ℂ)
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro i j; by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_self_eq_norm_sq_to_K,
        lp.norm_single (by norm_num)]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, lp.inner_eq_tsum]
      have hz : ∀ k : ℕ, ⟪u i k, u j k⟫_ℂ = 0 := fun k ↦ by
        simp only [u, lp.single_apply, Pi.single_apply]
        split_ifs with h1 h2 <;> simp_all
      simp_rw [hz]
      exact tsum_zero
  let U := LinearIsometryEquiv.refl ℂ
    (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))
  exact ⟨K_bin, inferInstance, inferInstance, u, U, 1, 0, 1, 1, hu, one_ne_zero, one_ne_zero,
    fig8_optical_implementation U 1 0 u hu one_ne_zero one_ne_zero⟩

end MultiQubitAndOptical

end Papers.arxiv_2407_19536
