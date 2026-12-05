module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Concepción Torres-Guzmán, Alfredo
   Díaz-de-Anda, Jesús Arriaga, "Exact closed forms for the transmittance of electromagnetic
   waves in one-dimensional anisotropic periodic media", arXiv:2403.00150 (v1),
   https://arxiv.org/abs/2403.00150v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00150.Defs
public import Papers.arxiv_2403_00150.BlockSymmetry
public import Papers.arxiv_2403_00150.TransferRecurrence
public import Papers.arxiv_2403_00150.ReflectanceTransmittance

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# Optical Media Examples (Appendix C) and End-to-End Instantiations

Formalization of Appendix C (Eqs. (90)–(111)) and joint Figure 1 / Figure 2 instantiations from
`arXiv:2403.00150v1` under standard Lean axioms: explicit `Tr(Δ) = 0` criteria (Eqs. (90)–(91)),
uniaxial (Eqs. (92)–(98)), Faraday (Eqs. (99)–(104)), anisotropic magnetic (Eqs. (105)–(106)), and
chiral (Eqs. (107)–(111), noting `periodic-optic-rev2.tex:1578` Eq. (107) 1-based `(4, 3)` /
0-based `(3, 2)` prints `\tilde\epsilon\mu_v - \tilde\rho\tilde\rho'` while `chiralDelta` uses
`ε_tilde * μ_v - α_tilde^2` uniformly), plus `fig1_pipeline_instantiation` and
`fig2_pipeline_instantiation`.
-/

public section

namespace Papers.arxiv_2403_00150

open Matrix

/-! ### 1. Explicit `Tr(Δ) = 0` Conditions in terms of `OpticalMatrix` (Eqs. (90)–(91)) -/

/-- Exact diagonal entries of `berremanDeltaOfRatio M q` (Eqs. (90)–(91)). -/
theorem berremanDeltaOfRatio_diag_eq (M : OpticalMatrix) (q : ℂ) :
    (berremanDeltaOfRatio M q) 0 0 =
        M.rhop 1 0 + (q + M.rhop 1 2) * berremanF1 M q + M.mu 1 2 * berremanF5 M q ∧
      (berremanDeltaOfRatio M q) 1 1 =
        M.rho 0 1 + M.eps 0 2 * berremanF4 M q + M.rho 0 2 * berremanF8 M q ∧
      -(berremanDeltaOfRatio M q) 2 2 =
        M.rhop 0 1 + M.rhop 0 2 * berremanF2 M q + M.mu 0 2 * berremanF6 M q ∧
      -(berremanDeltaOfRatio M q) 3 3 =
        M.rho 1 0 + (-q + M.rho 1 2) * berremanF7 M q + M.eps 1 2 * berremanF3 M q := by
  rw [berremanDeltaOfRatio_def]; refine ⟨by rfl, by rfl, ?_, ?_⟩
  · change -(-M.rhop 0 1 - M.rhop 0 2 * berremanF2 M q - M.mu 0 2 * berremanF6 M q) = _; ring
  · change -(-M.rho 1 0 - M.eps 1 2 * berremanF3 M q + (q - M.rho 1 2) * berremanF7 M q) = _; ring

/-- Diagonal entries of `berremanDelta M kx ω` via `q = kx / ω` (Eqs. (90)–(91)). -/
theorem berremanDelta_diag_eq (M : OpticalMatrix) (kx ω : ℂ) :
    (berremanDelta M kx ω) 0 0 = M.rhop 1 0 + (kx / ω + M.rhop 1 2) * berremanF1 M (kx / ω) +
          M.mu 1 2 * berremanF5 M (kx / ω) ∧
      (berremanDelta M kx ω) 1 1 =
        M.rho 0 1 + M.eps 0 2 * berremanF4 M (kx / ω) + M.rho 0 2 * berremanF8 M (kx / ω) ∧
      -(berremanDelta M kx ω) 2 2 =
        M.rhop 0 1 + M.rhop 0 2 * berremanF2 M (kx / ω) + M.mu 0 2 * berremanF6 M (kx / ω) ∧
      -(berremanDelta M kx ω) 3 3 = M.rho 1 0 + (-(kx / ω) + M.rho 1 2) *
          berremanF7 M (kx / ω) + M.eps 1 2 * berremanF3 M (kx / ω) := by
  rw [berremanDelta_def]; exact berremanDeltaOfRatio_diag_eq M (kx / ω)

/-- Vanishing of the four Eq. (90) criteria gives `HasZeroDiag` on `block11`/`block22` and
`Tr(Δ) = 0`. -/
theorem berremanDelta_hasZeroDiag_of_eqs (M : OpticalMatrix) (q : ℂ)
    (h0 : M.rhop 1 0 + (q + M.rhop 1 2) * berremanF1 M q + M.mu 1 2 * berremanF5 M q = 0)
    (h1 : M.rho 0 1 + M.eps 0 2 * berremanF4 M q + M.rho 0 2 * berremanF8 M q = 0)
    (h2 : M.rhop 0 1 + M.rhop 0 2 * berremanF2 M q + M.mu 0 2 * berremanF6 M q = 0)
    (h3 : M.rho 1 0 + (-q + M.rho 1 2) * berremanF7 M q + M.eps 1 2 * berremanF3 M q = 0) :
    HasZeroDiag (block11 (berremanDeltaOfRatio M q)) ∧
      HasZeroDiag (block22 (berremanDeltaOfRatio M q)) ∧
      (berremanDeltaOfRatio M q).trace = 0 := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := berremanDeltaOfRatio_diag_eq M q
  have d0 := hd0.trans h0; have d1 := hd1.trans h1
  have d2 := neg_eq_zero.mp (hd2.trans h2); have d3 := neg_eq_zero.mp (hd3.trans h3)
  refine ⟨(hasZeroDiag_iff _).mpr ⟨by simp [d0], by simp [d1]⟩,
    (hasZeroDiag_iff _).mpr ⟨by simp [d2], by simp [d3]⟩, by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, d0, d1, d2, d3, add_zero]⟩

/-! ### 2. Example 1: Birefringent Uniaxial Medium (Eqs. (92)–(98)) -/

/-- `6 × 6` optical matrix for a birefringent uniaxial medium with optical axis in the
`xy`-plane rotated by angle `ψ` from the `x`-axis (`ρ = ρ' = 0`, `μ = μ_v I`). -/
noncomputable def uniaxialOpticalMatrix (ε_o ε_e μ_v ψ : ℂ) : OpticalMatrix where
  eps := !![ε_e * Complex.cos ψ ^ 2 + ε_o * Complex.sin ψ ^ 2,
      (1 / 2 : ℂ) * (ε_o - ε_e) * Complex.sin (2 * ψ), 0;
    (1 / 2 : ℂ) * (ε_o - ε_e) * Complex.sin (2 * ψ),
      ε_o * Complex.cos ψ ^ 2 + ε_e * Complex.sin ψ ^ 2, 0; 0, 0, ε_o]
  rho := 0; rhop := 0; mu := μ_v • (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem uniaxialOpticalMatrix_def (ε_o ε_e μ_v ψ : ℂ) :
    (uniaxialOpticalMatrix ε_o ε_e μ_v ψ).eps = !![
        ε_e * Complex.cos ψ ^ 2 + ε_o * Complex.sin ψ ^ 2,
          (1 / 2 : ℂ) * (ε_o - ε_e) * Complex.sin (2 * ψ), 0;
        (1 / 2 : ℂ) * (ε_o - ε_e) * Complex.sin (2 * ψ),
          ε_o * Complex.cos ψ ^ 2 + ε_e * Complex.sin ψ ^ 2, 0; 0, 0, ε_o] ∧
      (uniaxialOpticalMatrix ε_o ε_e μ_v ψ).rho = 0 ∧
      (uniaxialOpticalMatrix ε_o ε_e μ_v ψ).rhop = 0 ∧
      (uniaxialOpticalMatrix ε_o ε_e μ_v ψ).mu = μ_v • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
  ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- Explicit `4 × 4` Berreman matrix `Δ` for a rotated uniaxial medium (Eqs. (92)–(93)). -/
noncomputable def uniaxialDelta (ε_o ε_e μ_v ψ kx ω : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let exx := ε_e * Complex.cos ψ ^ 2 + ε_o * Complex.sin ψ ^ 2
  let eyy := ε_o * Complex.cos ψ ^ 2 + ε_e * Complex.sin ψ ^ 2
  let exy := (1 / 2 : ℂ) * (ε_o - ε_e) * Complex.sin (2 * ψ)
  Matrix.of ![![0, μ_v - kx ^ 2 / (ω ^ 2 * ε_o), 0, 0], ![exx, 0, exy, 0],
    ![0, 0, 0, μ_v], ![exy, 0, eyy - kx ^ 2 / (ω ^ 2 * μ_v), 0]]

theorem uniaxialDelta_def (ε_o ε_e μ_v ψ kx ω : ℂ) : uniaxialDelta ε_o ε_e μ_v ψ kx ω =
    let exx := ε_e * Complex.cos ψ ^ 2 + ε_o * Complex.sin ψ ^ 2
    let eyy := ε_o * Complex.cos ψ ^ 2 + ε_e * Complex.sin ψ ^ 2
    let exy := (1 / 2 : ℂ) * (ε_o - ε_e) * Complex.sin (2 * ψ)
    Matrix.of ![![0, μ_v - kx ^ 2 / (ω ^ 2 * ε_o), 0, 0], ![exx, 0, exy, 0],
      ![0, 0, 0, μ_v], ![exy, 0, eyy - kx ^ 2 / (ω ^ 2 * μ_v), 0]] := by rfl

/-- Ordinary propagation factor `J = √(n_o^2 - n₀^2 sin^2 θ₀)` (Eq. (95)). -/
noncomputable def uniaxialJ (n_o n₀ θ₀ : ℂ) : ℂ :=
  Complex.sqrt (n_o ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2)

theorem uniaxialJ_def (n_o n₀ θ₀ : ℂ) :
    uniaxialJ n_o n₀ θ₀ = Complex.sqrt (n_o ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2) := by rfl
theorem uniaxialJ_sq (n_o n₀ θ₀ : ℂ) : uniaxialJ n_o n₀ θ₀ ^ 2 =
    n_o ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2 := by rw [uniaxialJ_def, Complex.sq_sqrt]

/-- Extraordinary propagation factor
`I = √(n_e^2 - n₀^2 sin^2 θ₀ (n_e^2 cos^2 ψ + n_o^2 sin^2 ψ) / n_o^2)` (Eq. (96)). -/
noncomputable def uniaxialI (n_o n_e n₀ θ₀ ψ : ℂ) : ℂ :=
  Complex.sqrt (n_e ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2 *
    ((n_e ^ 2 * Complex.cos ψ ^ 2 + n_o ^ 2 * Complex.sin ψ ^ 2) / n_o ^ 2))

theorem uniaxialI_def (n_o n_e n₀ θ₀ ψ : ℂ) :
    uniaxialI n_o n_e n₀ θ₀ ψ = Complex.sqrt (n_e ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2 *
      ((n_e ^ 2 * Complex.cos ψ ^ 2 + n_o ^ 2 * Complex.sin ψ ^ 2) / n_o ^ 2)) := by rfl
theorem uniaxialI_sq (n_o n_e n₀ θ₀ ψ : ℂ) : uniaxialI n_o n_e n₀ θ₀ ψ ^ 2 =
    n_e ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2 * ((n_e ^ 2 * Complex.cos ψ ^ 2 +
      n_o ^ 2 * Complex.sin ψ ^ 2) / n_o ^ 2) := by rw [uniaxialI_def, Complex.sq_sqrt]

/-- Explicit `4 × 4` eigenvector matrix `V` for the birefringent uniaxial medium (Eq. (97)). -/
noncomputable def uniaxialV (n_o J I Z_v ψ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![Complex.sin ψ, Complex.cos ψ, Complex.sin ψ, Complex.cos ψ],
    ![n_o ^ 2 * Complex.sin ψ / (J * Z_v), n_o ^ 2 * I * Complex.cos ψ / (J ^ 2 * Z_v),
      -(n_o ^ 2 * Complex.sin ψ / (J * Z_v)), -(n_o ^ 2 * I * Complex.cos ψ / (J ^ 2 * Z_v))],
    ![Complex.cos ψ, -(n_o ^ 2 * Complex.sin ψ / J ^ 2),
      Complex.cos ψ, -(n_o ^ 2 * Complex.sin ψ / J ^ 2)],
    ![J * Complex.cos ψ / Z_v, -(n_o ^ 2 * I * Complex.sin ψ / (J ^ 2 * Z_v)),
      -(J * Complex.cos ψ / Z_v), n_o ^ 2 * I * Complex.sin ψ / (J ^ 2 * Z_v)]]

theorem uniaxialV_def (n_o J I Z_v ψ : ℂ) : uniaxialV n_o J I Z_v ψ = Matrix.of ![
    ![Complex.sin ψ, Complex.cos ψ, Complex.sin ψ, Complex.cos ψ],
    ![n_o ^ 2 * Complex.sin ψ / (J * Z_v), n_o ^ 2 * I * Complex.cos ψ / (J ^ 2 * Z_v),
      -(n_o ^ 2 * Complex.sin ψ / (J * Z_v)), -(n_o ^ 2 * I * Complex.cos ψ / (J ^ 2 * Z_v))],
    ![Complex.cos ψ, -(n_o ^ 2 * Complex.sin ψ / J ^ 2),
      Complex.cos ψ, -(n_o ^ 2 * Complex.sin ψ / J ^ 2)],
    ![J * Complex.cos ψ / Z_v, -(n_o ^ 2 * I * Complex.sin ψ / (J ^ 2 * Z_v)),
      -(J * Complex.cos ψ / Z_v), n_o ^ 2 * I * Complex.sin ψ / (J ^ 2 * Z_v)]] := by rfl

/-- Explicit `4 × 4` inverse eigenvector matrix `V⁻¹` for the uniaxial medium (Eq. (98)). -/
noncomputable def uniaxialVInv (n_o J I Z_v ψ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (J ^ 2 * Z_v / (2 * I * (n_o ^ 2 * Complex.sin ψ ^ 2 + J ^ 2 * Complex.cos ψ ^ 2))) •
    Matrix.of ![
      ![n_o ^ 2 * I * Complex.sin ψ / (J ^ 2 * Z_v), I * Complex.sin ψ / J,
        I * Complex.cos ψ / Z_v, I * Complex.cos ψ / J],
      ![I * Complex.cos ψ / Z_v, J ^ 2 * Complex.cos ψ / n_o ^ 2,
        -(I * Complex.sin ψ / Z_v), -Complex.sin ψ],
      ![n_o ^ 2 * I * Complex.sin ψ / (J ^ 2 * Z_v), -(I * Complex.sin ψ / J),
        I * Complex.cos ψ / Z_v, -(I * Complex.cos ψ / J)],
      ![I * Complex.cos ψ / Z_v, -(J ^ 2 * Complex.cos ψ / n_o ^ 2),
        -(I * Complex.sin ψ / Z_v), Complex.sin ψ]]

theorem uniaxialVInv_def (n_o J I Z_v ψ : ℂ) : uniaxialVInv n_o J I Z_v ψ =
    (J ^ 2 * Z_v / (2 * I * (n_o ^ 2 * Complex.sin ψ ^ 2 + J ^ 2 * Complex.cos ψ ^ 2))) •
      Matrix.of ![
        ![n_o ^ 2 * I * Complex.sin ψ / (J ^ 2 * Z_v), I * Complex.sin ψ / J,
          I * Complex.cos ψ / Z_v, I * Complex.cos ψ / J],
        ![I * Complex.cos ψ / Z_v, J ^ 2 * Complex.cos ψ / n_o ^ 2,
          -(I * Complex.sin ψ / Z_v), -Complex.sin ψ],
        ![n_o ^ 2 * I * Complex.sin ψ / (J ^ 2 * Z_v), -(I * Complex.sin ψ / J),
          I * Complex.cos ψ / Z_v, -(I * Complex.cos ψ / J)],
        ![I * Complex.cos ψ / Z_v, -(J ^ 2 * Complex.cos ψ / n_o ^ 2),
          -(I * Complex.sin ψ / Z_v), Complex.sin ψ]] := by rfl

/-- `berremanDelta` of `uniaxialOpticalMatrix` equals `uniaxialDelta` (Eq. (92)). -/
theorem berremanDelta_uniaxialOpticalMatrix (ε_o ε_e μ_v ψ kx ω : ℂ)
    (hεo : ε_o ≠ 0) (hμv : μ_v ≠ 0) (hω : ω ≠ 0) :
    berremanDelta (uniaxialOpticalMatrix ε_o ε_e μ_v ψ) kx ω =
      uniaxialDelta ε_o ε_e μ_v ψ kx ω := by
  have hM := uniaxialOpticalMatrix_def ε_o ε_e μ_v ψ
  have hden : berremanDenom (uniaxialOpticalMatrix ε_o ε_e μ_v ψ) = ε_o * μ_v := by
    rw [berremanDenom_def, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2]; simp
  rw [berremanDelta_def, berremanDeltaOfRatio_def, uniaxialDelta_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [berremanF1_def, berremanF2_def, berremanF3_def, berremanF4_def, berremanF5_def,
      berremanF6_def, berremanF7_def, berremanF8_def, hden, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2] <;>
    field_simp [hεo, hμv, hω] <;> ring

/-- Index-parameterized form of `berremanDelta_uniaxialOpticalMatrix`. -/
theorem berremanDelta_uniaxialOpticalMatrix_of_index (n_o n_e c Z_v ψ n₀ θ₀ ω : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hno : n_o ≠ 0) (hω : ω ≠ 0) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε_o := n_o ^ 2 * ε_v
    let ε_e := n_e ^ 2 * ε_v; let kx := (ω / c) * n₀ * Complex.sin θ₀
    berremanDelta (uniaxialOpticalMatrix ε_o ε_e μ_v ψ) kx ω =
      uniaxialDelta ε_o ε_e μ_v ψ kx ω :=
  berremanDelta_uniaxialOpticalMatrix _ _ _ ψ _ ω (by simp [hno, hc, hZv]) (by simp [hZv, hc]) hω

/-- Every `uniaxialDelta` has Type I block symmetry. -/
theorem isLayerType_uniaxialDelta (ε_o ε_e μ_v ψ kx ω : ℂ) :
    IsLayerType (uniaxialDelta ε_o ε_e μ_v ψ kx ω) .typeI := by
  rw [isLayerType_typeI_iff]; simp [uniaxialDelta_def]

/-- `uniaxialV` has the Appendix A Type I eigenvector block structure (`a = 1`). -/
theorem uniaxialV_block_form (n_o J I Z_v ψ : ℂ) : uniaxialV n_o J I Z_v ψ =
    from2x2Blocks (block11 (uniaxialV n_o J I Z_v ψ))
      (pauliZ ℂ * block11 (uniaxialV n_o J I Z_v ψ)) (block21 (uniaxialV n_o J I Z_v ψ))
      (pauliZ ℂ * block21 (uniaxialV n_o J I Z_v ψ)) := by
  rw [uniaxialV_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [from2x2Blocks_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- `uniaxialV` and `uniaxialVInv` are two-sided matrix inverses under nonzero denominators. -/
theorem uniaxialV_mul_inv (n_o J I Z_v ψ : ℂ) (hno : n_o ≠ 0) (hJ : J ≠ 0) (hI : I ≠ 0)
    (hZv : Z_v ≠ 0) (hden : n_o ^ 2 * Complex.sin ψ ^ 2 + J ^ 2 * Complex.cos ψ ^ 2 ≠ 0) :
    uniaxialV n_o J I Z_v ψ * uniaxialVInv n_o J I Z_v ψ = 1 ∧
      uniaxialVInv n_o J I Z_v ψ * uniaxialV n_o J I Z_v ψ = 1 := by
  have hL : uniaxialVInv n_o J I Z_v ψ * uniaxialV n_o J I Z_v ψ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [uniaxialV_def, uniaxialVInv_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hno, hJ, hI, hZv, hden] <;> ring
  exact ⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp hL, hL⟩

private lemma uniaxialDelta_mul_V_aux (n_o n_e c Z_v ψ n₀ θ₀ ω J I : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hno : n_o ≠ 0) (hω : ω ≠ 0) (hJ : J ≠ 0)
    (hJ2 : J ^ 2 = n_o ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2)
    (hI2 : I ^ 2 = n_e ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2 *
      ((n_e ^ 2 * Complex.cos ψ ^ 2 + n_o ^ 2 * Complex.sin ψ ^ 2) / n_o ^ 2)) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε_o := n_o ^ 2 * ε_v
    let ε_e := n_e ^ 2 * ε_v; let kx := (ω / c) * n₀ * Complex.sin θ₀
    uniaxialDelta ε_o ε_e μ_v ψ kx ω * uniaxialV n_o J I Z_v ψ =
      uniaxialV n_o J I Z_v ψ * diagonal ![J / c, I / c, -(J / c), -(I / c)] := by
  dsimp only
  have hS : n₀ ^ 2 * Complex.sin θ₀ ^ 2 = n_o ^ 2 - J ^ 2 := by rw [hJ2]; ring
  have hkx2 : ((ω / c) * n₀ * Complex.sin θ₀) ^ 2 = (ω / c) ^ 2 * (n_o ^ 2 - J ^ 2) := by
    rw [mul_pow, mul_pow, mul_assoc, hS]
  rw [uniaxialDelta_def, hkx2, uniaxialV_def]
  ext i j; rw [Matrix.mul_diagonal]; fin_cases i
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc, hZv, hno, hω, hJ] <;> ring
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Complex.sin_two_mul] <;>
      field_simp [hc, hZv, hJ] <;>
      [ring_nf; (rw [hI2, hS]; field_simp [hno]); ring_nf; (rw [hI2, hS]; field_simp [hno])] <;>
      simp only [Complex.cos_sq'] <;> ring
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp [hc, hZv, hJ]
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Complex.sin_two_mul] <;>
      field_simp [hc, hZv, hω, hJ] <;>
      [skip; (rw [hI2, hS]; field_simp [hno]); skip; (rw [hI2, hS]; field_simp [hno])] <;>
      simp only [Complex.cos_sq'] <;> ring

/-- Eigenvalue equation `Δ V = V diag(J/c, I/c, -J/c, -I/c)` for the birefringent uniaxial
medium (Eqs. (94)–(97)). -/
theorem uniaxialDelta_mul_V (n_o n_e c Z_v ψ n₀ θ₀ ω : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hno : n_o ≠ 0) (hω : ω ≠ 0)
    (hJ : uniaxialJ n_o n₀ θ₀ ≠ 0) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε_o := n_o ^ 2 * ε_v
    let ε_e := n_e ^ 2 * ε_v; let kx := (ω / c) * n₀ * Complex.sin θ₀
    let J := uniaxialJ n_o n₀ θ₀; let I := uniaxialI n_o n_e n₀ θ₀ ψ
    uniaxialDelta ε_o ε_e μ_v ψ kx ω * uniaxialV n_o J I Z_v ψ =
      uniaxialV n_o J I Z_v ψ * diagonal ![J / c, I / c, -(J / c), -(I / c)] :=
  uniaxialDelta_mul_V_aux n_o n_e c Z_v ψ n₀ θ₀ ω _ _ hc hZv hno hω hJ
    (uniaxialJ_sq n_o n₀ θ₀) (uniaxialI_sq n_o n_e n₀ θ₀ ψ)

/-- Similarity diagonalization `Δ = V diag(J/c, I/c, -J/c, -I/c) V⁻¹` for the birefringent
uniaxial medium. -/
theorem uniaxialDelta_eq_conj_diagonal (n_o n_e c Z_v ψ n₀ θ₀ ω : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hno : n_o ≠ 0) (hω : ω ≠ 0)
    (hJ : uniaxialJ n_o n₀ θ₀ ≠ 0) (hI : uniaxialI n_o n_e n₀ θ₀ ψ ≠ 0)
    (hden : n_o ^ 2 * Complex.sin ψ ^ 2 + uniaxialJ n_o n₀ θ₀ ^ 2 * Complex.cos ψ ^ 2 ≠ 0) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε_o := n_o ^ 2 * ε_v
    let ε_e := n_e ^ 2 * ε_v; let kx := (ω / c) * n₀ * Complex.sin θ₀
    let J := uniaxialJ n_o n₀ θ₀; let I := uniaxialI n_o n_e n₀ θ₀ ψ
    uniaxialDelta ε_o ε_e μ_v ψ kx ω = uniaxialV n_o J I Z_v ψ *
      diagonal ![J / c, I / c, -(J / c), -(I / c)] * uniaxialVInv n_o J I Z_v ψ := by
  dsimp only
  obtain ⟨hVV, _⟩ := uniaxialV_mul_inv n_o (uniaxialJ n_o n₀ θ₀)
    (uniaxialI n_o n_e n₀ θ₀ ψ) Z_v ψ hno hJ hI hZv hden
  rw [← Matrix.mul_one (uniaxialDelta _ _ _ ψ _ ω), ← hVV, ← mul_assoc,
    uniaxialDelta_mul_V n_o n_e c Z_v ψ n₀ θ₀ ω hc hZv hno hω hJ, mul_assoc]

/-- Special case `ψ = 0`: both off-diagonal `2 × 2` blocks of `uniaxialDelta` vanish. -/
theorem uniaxialDelta_psi_zero_blocks (ε_o ε_e μ_v kx ω : ℂ) :
    block12 (uniaxialDelta ε_o ε_e μ_v 0 kx ω) = 0 ∧
      block21 (uniaxialDelta ε_o ε_e μ_v 0 kx ω) = 0 := by
  constructor <;> · ext i j; fin_cases i <;> fin_cases j <;> simp [uniaxialDelta_def]

/-- Special case `ψ = 0` non-degeneracy: when `J ≠ 0` and `n_o ≠ ± n_e`, `((Δ^2).trace)^2 ≠
16 * Δ.det` holds; when additionally `n_e ≠ 0`, `Δ.det ≠ 0`. -/
theorem uniaxialDelta_psi_zero_nondeg (n_o n_e c Z_v n₀ θ₀ ω : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hno : n_o ≠ 0) (hω : ω ≠ 0)
    (hJ : uniaxialJ n_o n₀ θ₀ ≠ 0) (hne1 : n_o ≠ n_e) (hne2 : n_o ≠ -n_e) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε_o := n_o ^ 2 * ε_v
    let ε_e := n_e ^ 2 * ε_v; let kx := (ω / c) * n₀ * Complex.sin θ₀
    let Δ := uniaxialDelta ε_o ε_e μ_v 0 kx ω
    ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det ∧ (n_e ≠ 0 → Δ.det ≠ 0) := by
  dsimp only
  set Δ := uniaxialDelta (n_o ^ 2 * (1 / (c * Z_v))) (n_e ^ 2 * (1 / (c * Z_v))) (Z_v / c) 0
    ((ω / c) * n₀ * Complex.sin θ₀) ω
  have hoff : block12 Δ = 0 ∨ block21 Δ = 0 := Or.inl (uniaxialDelta_psi_zero_blocks _ _ _ _ _).1
  have h11 : (block11 Δ).trace = 0 := by simp [Δ, uniaxialDelta_def, Matrix.trace_fin_two]
  have h22 : (block22 Δ).trace = 0 := by simp [Δ, uniaxialDelta_def, Matrix.trace_fin_two]
  have hb11 : ((block11 Δ) ^ 2).trace =
      2 * uniaxialJ n_o n₀ θ₀ ^ 2 * n_e ^ 2 / (c ^ 2 * n_o ^ 2) := by
    simp [Δ, uniaxialDelta_def, sq, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hc, hZv, hno, hω]
    linear_combination (norm := ring) -2 * n_e ^ 2 * uniaxialJ_sq n_o n₀ θ₀
  have hb22 : ((block22 Δ) ^ 2).trace = 2 * uniaxialJ n_o n₀ θ₀ ^ 2 / c ^ 2 := by
    simp [Δ, uniaxialDelta_def, sq, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hc, hZv, hω]; linear_combination (norm := ring) -2 * uniaxialJ_sq n_o n₀ θ₀
  have hne2' : n_e + n_o ≠ 0 := fun h ↦ hne2 (by linear_combination h)
  refine ⟨?_, fun hne ↦ ?_⟩
  · rw [nondeg_of_offDiagBlock_zero_iff hoff h11 h22, hb11, hb22, ne_eq, ← sub_eq_zero,
      show _ - _ = 2 * uniaxialJ n_o n₀ θ₀ ^ 2 * (n_e - n_o) * (n_e + n_o) /
          (c ^ 2 * n_o ^ 2) by field_simp [hc, hno]; ring]
    simp [hJ, hc, hno, sub_eq_zero, hne1.symm, hne2']
  · rw [det_of_offDiagBlock_zero hoff h11 h22, hb11, hb22]; simp [hJ, hne, hc, hno]

/-! ### 3. Example 2: Faraday Isotropic Medium under `B_z` (Eqs. (99)–(104)) -/

/-- `6 × 6` optical matrix for an isotropic Faraday medium (`ρ = ρ' = 0`, `μ = μ_v I`). -/
def faradayOpticalMatrix (ε γ μ_v : ℂ) : OpticalMatrix where
  eps := !![ε, Complex.I * γ, 0; -(Complex.I * γ), ε, 0; 0, 0, ε]
  rho := 0; rhop := 0; mu := μ_v • (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem faradayOpticalMatrix_def (ε γ μ_v : ℂ) :
    (faradayOpticalMatrix ε γ μ_v).eps =
        !![ε, Complex.I * γ, 0; -(Complex.I * γ), ε, 0; 0, 0, ε] ∧
      (faradayOpticalMatrix ε γ μ_v).rho = 0 ∧ (faradayOpticalMatrix ε γ μ_v).rhop = 0 ∧
      (faradayOpticalMatrix ε γ μ_v).mu = μ_v • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
  ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- Explicit `4 × 4` Berreman matrix `Δ` for a Faraday medium (Eq. (99)). -/
noncomputable def faradayDelta (ε γ μ_v kx ω : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, μ_v - kx ^ 2 / (ω ^ 2 * ε), 0, 0], ![ε, 0, Complex.I * γ, 0],
    ![0, 0, 0, μ_v], ![-(Complex.I * γ), 0, ε - kx ^ 2 / (ω ^ 2 * μ_v), 0]]

theorem faradayDelta_def (ε γ μ_v kx ω : ℂ) : faradayDelta ε γ μ_v kx ω =
    Matrix.of ![![0, μ_v - kx ^ 2 / (ω ^ 2 * ε), 0, 0], ![ε, 0, Complex.I * γ, 0],
      ![0, 0, 0, μ_v], ![-(Complex.I * γ), 0, ε - kx ^ 2 / (ω ^ 2 * μ_v), 0]] := by rfl

/-- Tangential propagation factor `J = √(n^2 - n₀^2 sin^2 θ₀)` for Faraday media (Eq. (102)). -/
noncomputable def faradayJ (n n₀ θ₀ : ℂ) : ℂ := Complex.sqrt (n ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2)

theorem faradayJ_def (n n₀ θ₀ : ℂ) :
    faradayJ n n₀ θ₀ = Complex.sqrt (n ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2) := by rfl
theorem faradayJ_sq (n n₀ θ₀ : ℂ) : faradayJ n n₀ θ₀ ^ 2 =
    n ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2 := by rw [faradayJ_def, Complex.sq_sqrt]

/-- First Faraday eigenvalue factor `p₁ = √(J (J + γ / √(ε ε_v)))` (Eq. (101)). -/
noncomputable def faradayP1 (J γ ε ε_v : ℂ) : ℂ :=
  Complex.sqrt (J * (J + γ / Complex.sqrt (ε * ε_v)))

/-- Second Faraday eigenvalue factor `p₂ = √(J (J - γ / √(ε ε_v)))` (Eq. (101)). -/
noncomputable def faradayP2 (J γ ε ε_v : ℂ) : ℂ :=
  Complex.sqrt (J * (J - γ / Complex.sqrt (ε * ε_v)))

theorem faradayP1_def (J γ ε ε_v : ℂ) :
    faradayP1 J γ ε ε_v = Complex.sqrt (J * (J + γ / Complex.sqrt (ε * ε_v))) := by rfl
theorem faradayP2_def (J γ ε ε_v : ℂ) :
    faradayP2 J γ ε ε_v = Complex.sqrt (J * (J - γ / Complex.sqrt (ε * ε_v))) := by rfl
theorem faradayP1_sq (J γ ε ε_v : ℂ) : faradayP1 J γ ε ε_v ^ 2 =
    J * (J + γ / Complex.sqrt (ε * ε_v)) := by rw [faradayP1_def, Complex.sq_sqrt]
theorem faradayP2_sq (J γ ε ε_v : ℂ) : faradayP2 J γ ε ε_v ^ 2 =
    J * (J - γ / Complex.sqrt (ε * ε_v)) := by rw [faradayP2_def, Complex.sq_sqrt]

/-- Explicit `4 × 4` eigenvector matrix `V` for the Faraday medium (Eq. (103)). -/
noncomputable def faradayV (n J p₁ p₂ Z_v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 1, 1],
    ![n ^ 2 * p₁ / (J ^ 2 * Z_v), n ^ 2 * p₂ / (J ^ 2 * Z_v),
      -(n ^ 2 * p₁ / (J ^ 2 * Z_v)), -(n ^ 2 * p₂ / (J ^ 2 * Z_v))],
    ![-(Complex.I * n / J), Complex.I * n / J, -(Complex.I * n / J), Complex.I * n / J],
    ![-(Complex.I * n * p₁ / (J * Z_v)), Complex.I * n * p₂ / (J * Z_v),
      Complex.I * n * p₁ / (J * Z_v), -(Complex.I * n * p₂ / (J * Z_v))]]

theorem faradayV_def (n J p₁ p₂ Z_v : ℂ) : faradayV n J p₁ p₂ Z_v = Matrix.of ![![1, 1, 1, 1],
    ![n ^ 2 * p₁ / (J ^ 2 * Z_v), n ^ 2 * p₂ / (J ^ 2 * Z_v),
      -(n ^ 2 * p₁ / (J ^ 2 * Z_v)), -(n ^ 2 * p₂ / (J ^ 2 * Z_v))],
    ![-(Complex.I * n / J), Complex.I * n / J, -(Complex.I * n / J), Complex.I * n / J],
    ![-(Complex.I * n * p₁ / (J * Z_v)), Complex.I * n * p₂ / (J * Z_v),
      Complex.I * n * p₁ / (J * Z_v), -(Complex.I * n * p₂ / (J * Z_v))]] := by rfl

/-- Explicit `4 × 4` inverse eigenvector matrix `V⁻¹` for the Faraday medium (Eq. (104)). -/
noncomputable def faradayVInv (n J p₁ p₂ Z_v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 4 : ℂ) • Matrix.of ![
    ![1, J ^ 2 * Z_v / (n ^ 2 * p₁), Complex.I * J / n, Complex.I * J * Z_v / (n * p₁)],
    ![1, J ^ 2 * Z_v / (n ^ 2 * p₂), -(Complex.I * J / n), -(Complex.I * J * Z_v / (n * p₂))],
    ![1, -(J ^ 2 * Z_v / (n ^ 2 * p₁)), Complex.I * J / n, -(Complex.I * J * Z_v / (n * p₁))],
    ![1, -(J ^ 2 * Z_v / (n ^ 2 * p₂)), -(Complex.I * J / n), Complex.I * J * Z_v / (n * p₂)]]

theorem faradayVInv_def (n J p₁ p₂ Z_v : ℂ) : faradayVInv n J p₁ p₂ Z_v = (1 / 4 : ℂ) •
    Matrix.of ![
      ![1, J ^ 2 * Z_v / (n ^ 2 * p₁), Complex.I * J / n, Complex.I * J * Z_v / (n * p₁)],
      ![1, J ^ 2 * Z_v / (n ^ 2 * p₂), -(Complex.I * J / n), -(Complex.I * J * Z_v / (n * p₂))],
      ![1, -(J ^ 2 * Z_v / (n ^ 2 * p₁)), Complex.I * J / n, -(Complex.I * J * Z_v / (n * p₁))],
      ![1, -(J ^ 2 * Z_v / (n ^ 2 * p₂)), -(Complex.I * J / n),
        Complex.I * J * Z_v / (n * p₂)]] := by rfl

/-- `berremanDelta` of `faradayOpticalMatrix` equals `faradayDelta` (Eq. (99)). -/
theorem berremanDelta_faradayOpticalMatrix (ε γ μ_v kx ω : ℂ)
    (hε : ε ≠ 0) (hμv : μ_v ≠ 0) (hω : ω ≠ 0) :
    berremanDelta (faradayOpticalMatrix ε γ μ_v) kx ω = faradayDelta ε γ μ_v kx ω := by
  have hM := faradayOpticalMatrix_def ε γ μ_v
  have hden : berremanDenom (faradayOpticalMatrix ε γ μ_v) = ε * μ_v := by
    rw [berremanDenom_def, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2]; simp
  rw [berremanDelta_def, berremanDeltaOfRatio_def, faradayDelta_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [berremanF1_def, berremanF2_def, berremanF3_def, berremanF4_def, berremanF5_def,
      berremanF6_def, berremanF7_def, berremanF8_def, hden, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2] <;>
    field_simp [hε, hμv, hω] <;> ring

/-- Every `faradayDelta` has Type I block symmetry. -/
theorem isLayerType_faradayDelta (ε γ μ_v kx ω : ℂ) :
    IsLayerType (faradayDelta ε γ μ_v kx ω) .typeI := by
  rw [isLayerType_typeI_iff]; simp [faradayDelta_def]

/-- `faradayV` has the Appendix A Type I eigenvector block structure (`a = 1`). -/
theorem faradayV_block_form (n J p₁ p₂ Z_v : ℂ) : faradayV n J p₁ p₂ Z_v =
    from2x2Blocks (block11 (faradayV n J p₁ p₂ Z_v))
      (pauliZ ℂ * block11 (faradayV n J p₁ p₂ Z_v)) (block21 (faradayV n J p₁ p₂ Z_v))
      (pauliZ ℂ * block21 (faradayV n J p₁ p₂ Z_v)) := by
  rw [faradayV_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [from2x2Blocks_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- `faradayV` and `faradayVInv` are two-sided inverses under nonzero denominator guards. -/
theorem faradayV_mul_inv (n J p₁ p₂ Z_v : ℂ) (hn : n ≠ 0) (hJ : J ≠ 0)
    (hp1 : p₁ ≠ 0) (hp2 : p₂ ≠ 0) (hZv : Z_v ≠ 0) :
    faradayV n J p₁ p₂ Z_v * faradayVInv n J p₁ p₂ Z_v = 1 ∧
      faradayVInv n J p₁ p₂ Z_v * faradayV n J p₁ p₂ Z_v = 1 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hL : faradayVInv n J p₁ p₂ Z_v * faradayV n J p₁ p₂ Z_v = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [faradayV_def, faradayVInv_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hn, hJ, hp1, hp2, hZv] <;> ring_nf <;> simp only [hI2] <;> ring
  exact ⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp hL, hL⟩

private lemma faradayDelta_mul_V_aux (n γ c Z_v n₀ θ₀ ω J p₁ p₂ : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hn : n ≠ 0) (hω : ω ≠ 0) (hJ : J ≠ 0)
    (hJ2 : J ^ 2 = n ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2)
    (hp1 : p₁ ^ 2 = J * (J + γ / (n * (1 / (c * Z_v)))))
    (hp2 : p₂ ^ 2 = J * (J - γ / (n * (1 / (c * Z_v))))) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε := n ^ 2 * ε_v
    let kx := (ω / c) * n₀ * Complex.sin θ₀
    faradayDelta ε γ μ_v kx ω * faradayV n J p₁ p₂ Z_v =
      faradayV n J p₁ p₂ Z_v * diagonal ![p₁ / c, p₂ / c, -(p₁ / c), -(p₂ / c)] := by
  dsimp only
  have hkx2 : ((ω / c) * n₀ * Complex.sin θ₀) ^ 2 = (ω / c) ^ 2 * (n ^ 2 - J ^ 2) := by
    rw [mul_pow, mul_pow, mul_assoc]; linear_combination (ω / c) ^ 2 * hJ2
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hp1' : p₁ ^ 2 = J ^ 2 + J * γ * c * Z_v / n := by rw [hp1]; field_simp [hc, hZv, hn]
  have hp2' : p₂ ^ 2 = J ^ 2 - J * γ * c * Z_v / n := by rw [hp2]; field_simp [hc, hZv, hn]
  rw [faradayDelta_def, hkx2, faradayV_def]
  ext i j; rw [Matrix.mul_diagonal]; fin_cases i
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc, hZv, hn, hω, hJ] <;> ring
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc, hZv, hn, hJ] <;> [rw [hp1']; rw [hp2']; rw [hp1']; rw [hp2']] <;>
      field_simp [hn] <;> ring_nf <;> simp only [hI2] <;> ring
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp [hc, hZv, hn, hJ]
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc, hZv, hn, hω, hJ] <;> [rw [hp1']; rw [hp2']; rw [hp1']; rw [hp2']] <;>
      field_simp [hn] <;> ring

/-- Eigenvalue equation `Δ V = V diag(p₁/c, p₂/c, -p₁/c, -p₂/c)` for the Faraday medium
under `√(ε ε_v) = n ε_v` (Eqs. (100)–(103)). -/
theorem faradayDelta_mul_V (n γ c Z_v n₀ θ₀ ω : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hn : n ≠ 0) (hω : ω ≠ 0)
    (hJ : faradayJ n n₀ θ₀ ≠ 0)
    (hsqrt : Complex.sqrt (n ^ 2 * (1 / (c * Z_v)) * (1 / (c * Z_v))) = n * (1 / (c * Z_v))) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε := n ^ 2 * ε_v
    let kx := (ω / c) * n₀ * Complex.sin θ₀; let J := faradayJ n n₀ θ₀
    let p₁ := faradayP1 J γ ε ε_v; let p₂ := faradayP2 J γ ε ε_v
    faradayDelta ε γ μ_v kx ω * faradayV n J p₁ p₂ Z_v =
      faradayV n J p₁ p₂ Z_v * diagonal ![p₁ / c, p₂ / c, -(p₁ / c), -(p₂ / c)] :=
  faradayDelta_mul_V_aux n γ c Z_v n₀ θ₀ ω _ _ _ hc hZv hn hω hJ
    (faradayJ_sq n n₀ θ₀) (by rw [faradayP1_sq, hsqrt]) (by rw [faradayP2_sq, hsqrt])

private lemma sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  open scoped ComplexOrder in
  simpa [Complex.ofReal_re] using Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hx)

private lemma sqrt_ofReal_sq {x : ℝ} (hx : 0 ≤ x) : Complex.sqrt ((x : ℂ) ^ 2) = (x : ℂ) := by
  rw [← Complex.ofReal_pow, sqrt_ofReal_nonneg (sq_nonneg x), Real.sqrt_sq hx]

private lemma sqrt_ofReal_ne_zero {r : ℝ} (hr : 0 < r) : Complex.sqrt (r : ℂ) ≠ 0 := by
  rw [sqrt_ofReal_nonneg hr.le]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'

/-- Similarity diagonalization `Δ = V diag(p₁/c, p₂/c, -p₁/c, -p₂/c) V⁻¹` for positive real
`n, c, Z_v` (where `√(ε ε_v) = n ε_v` holds automatically). -/
theorem faradayDelta_eq_conj_diagonal_ofReal (n c Z_v : ℝ) (hn : 0 < n) (hc : 0 < c)
    (hZv : 0 < Z_v) (γ n₀ θ₀ ω : ℂ) (hω : ω ≠ 0) (hJ : faradayJ (n : ℂ) n₀ θ₀ ≠ 0)
    (hp1 : faradayP1 (faradayJ (n : ℂ) n₀ θ₀) γ
      ((n : ℂ) ^ 2 * (1 / ((c : ℂ) * Z_v))) (1 / ((c : ℂ) * Z_v)) ≠ 0)
    (hp2 : faradayP2 (faradayJ (n : ℂ) n₀ θ₀) γ
      ((n : ℂ) ^ 2 * (1 / ((c : ℂ) * Z_v))) (1 / ((c : ℂ) * Z_v)) ≠ 0) :
    let ε_v : ℂ := 1 / ((c : ℂ) * Z_v); let μ_v : ℂ := (Z_v : ℂ) / c
    let ε : ℂ := (n : ℂ) ^ 2 * ε_v; let kx : ℂ := (ω / c) * n₀ * Complex.sin θ₀
    let J := faradayJ (n : ℂ) n₀ θ₀
    let p₁ := faradayP1 J γ ε ε_v; let p₂ := faradayP2 J γ ε ε_v
    faradayDelta ε γ μ_v kx ω = faradayV (n : ℂ) J p₁ p₂ (Z_v : ℂ) *
      diagonal ![p₁ / c, p₂ / c, -(p₁ / c), -(p₂ / c)] *
      faradayVInv (n : ℂ) J p₁ p₂ (Z_v : ℂ) := by
  dsimp only
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hZvC : (Z_v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZv.ne'
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hsqrt : Complex.sqrt ((n : ℂ) ^ 2 * (1 / ((c : ℂ) * Z_v)) * (1 / ((c : ℂ) * Z_v))) =
      (n : ℂ) * (1 / ((c : ℂ) * Z_v)) := by
    rw [show (n : ℂ) ^ 2 * (1 / ((c : ℂ) * Z_v)) * (1 / ((c : ℂ) * Z_v)) =
        (((n / (c * Z_v) : ℝ) : ℂ)) ^ 2 by push_cast; ring,
      sqrt_ofReal_sq (div_nonneg hn.le (mul_pos hc hZv).le)]; push_cast; ring
  obtain ⟨hVV, _⟩ := faradayV_mul_inv (n : ℂ) (faradayJ (n : ℂ) n₀ θ₀) _ _ (Z_v : ℂ)
    hnC hJ hp1 hp2 hZvC
  rw [← Matrix.mul_one (faradayDelta _ _ _ _ _), ← hVV, ← mul_assoc,
    faradayDelta_mul_V (n : ℂ) γ (c : ℂ) (Z_v : ℂ) n₀ θ₀ ω hcC hZvC hnC hω hJ hsqrt, mul_assoc]

/-! ### 4. Example 3: Anisotropic Magnetic Medium (Eqs. (105)–(106)) -/

/-- `6 × 6` optical matrix for an anisotropic magnetic medium (Eq. (105)). -/
def magneticOpticalMatrix (ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃ : ℂ) : OpticalMatrix where
  eps := ε_tilde • (1 : Matrix (Fin 3) (Fin 3) ℂ); rho := 0; rhop := 0
  mu := !![μ₁₁, μ₁₂, 0; μ₂₁, μ₂₂, 0; 0, 0, μ₃₃]

theorem magneticOpticalMatrix_def (ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃ : ℂ) :
    (magneticOpticalMatrix ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃).eps =
        ε_tilde • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      (magneticOpticalMatrix ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃).rho = 0 ∧
      (magneticOpticalMatrix ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃).rhop = 0 ∧
      (magneticOpticalMatrix ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃).mu =
        !![μ₁₁, μ₁₂, 0; μ₂₁, μ₂₂, 0; 0, 0, μ₃₃] := ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- Explicit `4 × 4` Berreman matrix `Δ` for the anisotropic magnetic medium (Eq. (106)). -/
noncomputable def magneticDelta (ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃ kx ω : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, μ₂₂ - kx ^ 2 / (ω ^ 2 * ε_tilde), 0, -μ₂₁], ![ε_tilde, 0, 0, 0],
    ![0, -μ₁₂, 0, μ₁₁], ![0, 0, ε_tilde - kx ^ 2 / (ω ^ 2 * μ₃₃), 0]]

theorem magneticDelta_def (ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃ kx ω : ℂ) :
    magneticDelta ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃ kx ω =
      Matrix.of ![![0, μ₂₂ - kx ^ 2 / (ω ^ 2 * ε_tilde), 0, -μ₂₁], ![ε_tilde, 0, 0, 0],
        ![0, -μ₁₂, 0, μ₁₁], ![0, 0, ε_tilde - kx ^ 2 / (ω ^ 2 * μ₃₃), 0]] := by rfl

/-- `berremanDelta` of `magneticOpticalMatrix` equals `magneticDelta` (Eq. (106)). -/
theorem berremanDelta_magneticOpticalMatrix (ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃ kx ω : ℂ)
    (hε : ε_tilde ≠ 0) (hμ : μ₃₃ ≠ 0) (hω : ω ≠ 0) :
    berremanDelta (magneticOpticalMatrix ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃) kx ω =
      magneticDelta ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃ kx ω := by
  have hM := magneticOpticalMatrix_def ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃
  have hden : berremanDenom (magneticOpticalMatrix ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃) =
      ε_tilde * μ₃₃ := by rw [berremanDenom_def, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2]; simp
  rw [berremanDelta_def, berremanDeltaOfRatio_def, magneticDelta_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [berremanF1_def, berremanF2_def, berremanF3_def, berremanF4_def, berremanF5_def,
      berremanF6_def, berremanF7_def, berremanF8_def, hden, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2] <;>
    field_simp [hε, hμ, hω] <;> ring

/-- Every `magneticDelta` has Type I block symmetry. -/
theorem isLayerType_magneticDelta (ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃ kx ω : ℂ) :
    IsLayerType (magneticDelta ε_tilde μ₁₁ μ₁₂ μ₂₁ μ₂₂ μ₃₃ kx ω) .typeI := by
  rw [isLayerType_typeI_iff]; simp [magneticDelta_def]

/-! ### 5. Example 4: Isotropic Optically Active Medium (Eqs. (107)–(111)) -/

/-- `6 × 6` optical matrix for an isotropic chiral medium (`ε = ε_tilde I`, `μ = μ_v I`,
`ρ = i α_tilde I`, `ρ' = -i α_tilde I`). -/
def chiralOpticalMatrix (ε_tilde μ_v α_tilde : ℂ) : OpticalMatrix where
  eps := ε_tilde • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  rho := (Complex.I * α_tilde) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  rhop := (-(Complex.I * α_tilde)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  mu := μ_v • (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem chiralOpticalMatrix_def (ε_tilde μ_v α_tilde : ℂ) :
    (chiralOpticalMatrix ε_tilde μ_v α_tilde).eps = ε_tilde • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      (chiralOpticalMatrix ε_tilde μ_v α_tilde).rho =
        (Complex.I * α_tilde) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      (chiralOpticalMatrix ε_tilde μ_v α_tilde).rhop =
        (-(Complex.I * α_tilde)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      (chiralOpticalMatrix ε_tilde μ_v α_tilde).mu =
        μ_v • (1 : Matrix (Fin 3) (Fin 3) ℂ) := ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- Explicit `4 × 4` Berreman matrix `Δ` for the isotropic chiral medium (Eq. (107)), with
`ε_tilde * μ_v - α_tilde^2` uniformly in all four `k_x^2`-dependent entries. -/
noncomputable def chiralDelta (ε_tilde μ_v α_tilde kx ω : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let G := ε_tilde * μ_v - α_tilde ^ 2
  Matrix.of ![![0, μ_v * (1 - kx ^ 2 / (ω ^ 2 * G)),
      -(Complex.I * α_tilde) * (1 + kx ^ 2 / (ω ^ 2 * G)), 0],
    ![ε_tilde, 0, 0, -(Complex.I * α_tilde)], ![Complex.I * α_tilde, 0, 0, μ_v],
    ![0, Complex.I * α_tilde * (1 + kx ^ 2 / (ω ^ 2 * G)),
      ε_tilde * (1 - kx ^ 2 / (ω ^ 2 * G)), 0]]

theorem chiralDelta_def (ε_tilde μ_v α_tilde kx ω : ℂ) : chiralDelta ε_tilde μ_v α_tilde kx ω =
    let G := ε_tilde * μ_v - α_tilde ^ 2
    Matrix.of ![![0, μ_v * (1 - kx ^ 2 / (ω ^ 2 * G)),
        -(Complex.I * α_tilde) * (1 + kx ^ 2 / (ω ^ 2 * G)), 0],
      ![ε_tilde, 0, 0, -(Complex.I * α_tilde)], ![Complex.I * α_tilde, 0, 0, μ_v],
      ![0, Complex.I * α_tilde * (1 + kx ^ 2 / (ω ^ 2 * G)),
        ε_tilde * (1 - kx ^ 2 / (ω ^ 2 * G)), 0]] := by rfl

/-- First chiral eigenvalue factor `p₁ = √((α_tilde c + n)^2 - n₀^2 sin^2 θ₀)` (Eq. (109)). -/
noncomputable def chiralP1 (n α_tilde c n₀ θ₀ : ℂ) : ℂ :=
  Complex.sqrt ((α_tilde * c + n) ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2)

/-- Second chiral eigenvalue factor `p₂ = √((α_tilde c - n)^2 - n₀^2 sin^2 θ₀)` (Eq. (109)). -/
noncomputable def chiralP2 (n α_tilde c n₀ θ₀ : ℂ) : ℂ :=
  Complex.sqrt ((α_tilde * c - n) ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2)

theorem chiralP1_def (n α_tilde c n₀ θ₀ : ℂ) : chiralP1 n α_tilde c n₀ θ₀ =
    Complex.sqrt ((α_tilde * c + n) ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2) := by rfl
theorem chiralP2_def (n α_tilde c n₀ θ₀ : ℂ) : chiralP2 n α_tilde c n₀ θ₀ =
    Complex.sqrt ((α_tilde * c - n) ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2) := by rfl
theorem chiralP1_sq (n α_tilde c n₀ θ₀ : ℂ) : chiralP1 n α_tilde c n₀ θ₀ ^ 2 =
    (α_tilde * c + n) ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2 := by rw [chiralP1_def, Complex.sq_sqrt]
theorem chiralP2_sq (n α_tilde c n₀ θ₀ : ℂ) : chiralP2 n α_tilde c n₀ θ₀ ^ 2 =
    (α_tilde * c - n) ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2 := by rw [chiralP2_def, Complex.sq_sqrt]

/-- Explicit `4 × 4` eigenvector matrix `V` for the optically active medium (Eq. (110)). -/
noncomputable def chiralV (n α_tilde c p₁ p₂ Z_v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 1, 1],
    ![n * (n + α_tilde * c) / (Z_v * p₁), n * (n - α_tilde * c) / (Z_v * p₂),
      -(n * (n + α_tilde * c) / (Z_v * p₁)), -(n * (n - α_tilde * c) / (Z_v * p₂))],
    ![Complex.I * (n + α_tilde * c) / p₁, Complex.I * (α_tilde * c - n) / p₂,
      -(Complex.I * (n + α_tilde * c) / p₁), -(Complex.I * (α_tilde * c - n) / p₂)],
    ![Complex.I * n / Z_v, -(Complex.I * n / Z_v), Complex.I * n / Z_v, -(Complex.I * n / Z_v)]]

theorem chiralV_def (n α_tilde c p₁ p₂ Z_v : ℂ) : chiralV n α_tilde c p₁ p₂ Z_v =
    Matrix.of ![![1, 1, 1, 1],
      ![n * (n + α_tilde * c) / (Z_v * p₁), n * (n - α_tilde * c) / (Z_v * p₂),
        -(n * (n + α_tilde * c) / (Z_v * p₁)), -(n * (n - α_tilde * c) / (Z_v * p₂))],
      ![Complex.I * (n + α_tilde * c) / p₁, Complex.I * (α_tilde * c - n) / p₂,
        -(Complex.I * (n + α_tilde * c) / p₁), -(Complex.I * (α_tilde * c - n) / p₂)],
      ![Complex.I * n / Z_v, -(Complex.I * n / Z_v),
        Complex.I * n / Z_v, -(Complex.I * n / Z_v)]] := by rfl

/-- Explicit `4 × 4` inverse eigenvector matrix `V⁻¹` for the optically active medium
(Eq. (111)). -/
noncomputable def chiralVInv (n α_tilde c p₁ p₂ Z_v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 4 : ℂ) • Matrix.of ![
    ![1, Z_v * p₁ / (n * (n + α_tilde * c)), -(Complex.I * p₁ / (n + α_tilde * c)),
      -(Complex.I * Z_v / n)],
    ![1, Z_v * p₂ / (n * (n - α_tilde * c)), -(Complex.I * p₂ / (α_tilde * c - n)),
      Complex.I * Z_v / n],
    ![1, -(Z_v * p₁ / (n * (n + α_tilde * c))), Complex.I * p₁ / (n + α_tilde * c),
      -(Complex.I * Z_v / n)],
    ![1, -(Z_v * p₂ / (n * (n - α_tilde * c))), Complex.I * p₂ / (α_tilde * c - n),
      Complex.I * Z_v / n]]

theorem chiralVInv_def (n α_tilde c p₁ p₂ Z_v : ℂ) : chiralVInv n α_tilde c p₁ p₂ Z_v =
    (1 / 4 : ℂ) • Matrix.of ![
      ![1, Z_v * p₁ / (n * (n + α_tilde * c)), -(Complex.I * p₁ / (n + α_tilde * c)),
        -(Complex.I * Z_v / n)],
      ![1, Z_v * p₂ / (n * (n - α_tilde * c)), -(Complex.I * p₂ / (α_tilde * c - n)),
        Complex.I * Z_v / n],
      ![1, -(Z_v * p₁ / (n * (n + α_tilde * c))), Complex.I * p₁ / (n + α_tilde * c),
        -(Complex.I * Z_v / n)],
      ![1, -(Z_v * p₂ / (n * (n - α_tilde * c))), Complex.I * p₂ / (α_tilde * c - n),
        Complex.I * Z_v / n]] := by rfl

/-- `berremanDelta` of `chiralOpticalMatrix` equals `chiralDelta` (Eq. (107)). -/
theorem berremanDelta_chiralOpticalMatrix (ε_tilde μ_v α_tilde kx ω : ℂ)
    (hG : ε_tilde * μ_v - α_tilde ^ 2 ≠ 0) (hω : ω ≠ 0) :
    berremanDelta (chiralOpticalMatrix ε_tilde μ_v α_tilde) kx ω =
      chiralDelta ε_tilde μ_v α_tilde kx ω := by
  have hM := chiralOpticalMatrix_def ε_tilde μ_v α_tilde
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hden : berremanDenom (chiralOpticalMatrix ε_tilde μ_v α_tilde) =
      ε_tilde * μ_v - α_tilde ^ 2 := by
    rw [berremanDenom_def, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2]; simp
    linear_combination (norm := ring) α_tilde ^ 2 * hI2
  rw [berremanDelta_def, berremanDeltaOfRatio_def, chiralDelta_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [berremanF1_def, berremanF2_def, berremanF3_def, berremanF4_def, berremanF5_def,
      berremanF6_def, berremanF7_def, berremanF8_def, hden, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2] <;>
    field_simp [hG, hω] <;> ring

/-- Every `chiralDelta` has Type II block symmetry. -/
theorem isLayerType_chiralDelta (ε_tilde μ_v α_tilde kx ω : ℂ) :
    IsLayerType (chiralDelta ε_tilde μ_v α_tilde kx ω) .typeII := by
  rw [isLayerType_typeII_iff]; simp [chiralDelta_def]

/-- `chiralV` has the Appendix A Type II eigenvector block structure (`a = 1`, `ι = -1`). -/
theorem chiralV_block_form (n α_tilde c p₁ p₂ Z_v : ℂ) : chiralV n α_tilde c p₁ p₂ Z_v =
    from2x2Blocks (block11 (chiralV n α_tilde c p₁ p₂ Z_v))
      (pauliZ ℂ * block11 (chiralV n α_tilde c p₁ p₂ Z_v))
      (block21 (chiralV n α_tilde c p₁ p₂ Z_v))
      (-(pauliZ ℂ * block21 (chiralV n α_tilde c p₁ p₂ Z_v))) := by
  rw [chiralV_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [from2x2Blocks_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- `chiralV` and `chiralVInv` are two-sided inverses under nonzero denominator guards. -/
theorem chiralV_mul_inv (n α_tilde c p₁ p₂ Z_v : ℂ) (hn : n ≠ 0) (hZv : Z_v ≠ 0)
    (hp1 : p₁ ≠ 0) (hp2 : p₂ ≠ 0) (hplus : n + α_tilde * c ≠ 0) (hminus : n - α_tilde * c ≠ 0) :
    chiralV n α_tilde c p₁ p₂ Z_v * chiralVInv n α_tilde c p₁ p₂ Z_v = 1 ∧
      chiralVInv n α_tilde c p₁ p₂ Z_v * chiralV n α_tilde c p₁ p₂ Z_v = 1 := by
  have hminus' : α_tilde * c - n ≠ 0 := fun h ↦ hminus (by linear_combination -h)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hL : chiralVInv n α_tilde c p₁ p₂ Z_v * chiralV n α_tilde c p₁ p₂ Z_v = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [chiralV_def, chiralVInv_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hn, hZv, hp1, hp2, hplus, hminus, hminus'] <;> ring_nf <;>
      simp only [hI2] <;> ring
  exact ⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp hL, hL⟩

private lemma chiralDelta_mul_V_aux (n α_tilde c Z_v n₀ θ₀ ω p₁ p₂ : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hn : n ≠ 0) (hω : ω ≠ 0) (hp1ne : p₁ ≠ 0) (hp2ne : p₂ ≠ 0)
    (hplus : n + α_tilde * c ≠ 0) (hminus : n - α_tilde * c ≠ 0)
    (hp1 : p₁ ^ 2 = (α_tilde * c + n) ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2)
    (hp2 : p₂ ^ 2 = (α_tilde * c - n) ^ 2 - n₀ ^ 2 * Complex.sin θ₀ ^ 2) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε_tilde := n ^ 2 * ε_v
    let kx := (ω / c) * n₀ * Complex.sin θ₀
    chiralDelta ε_tilde μ_v α_tilde kx ω * chiralV n α_tilde c p₁ p₂ Z_v =
      chiralV n α_tilde c p₁ p₂ Z_v * diagonal ![p₁ / c, p₂ / c, -(p₁ / c), -(p₂ / c)] := by
  dsimp only
  have hG : n ^ 2 * (1 / (c * Z_v)) * (Z_v / c) - α_tilde ^ 2 =
      (n + α_tilde * c) * (n - α_tilde * c) / c ^ 2 := by field_simp [hc, hZv]; ring
  have hG0 : n ^ 2 - c ^ 2 * α_tilde ^ 2 ≠ 0 :=
    fun h ↦ mul_ne_zero hplus hminus (by linear_combination h)
  have hkx1 : ((ω / c) * n₀ * Complex.sin θ₀) ^ 2 = (ω / c) ^ 2 * ((α_tilde * c + n) ^ 2 -
      p₁ ^ 2) := by rw [mul_pow, mul_pow, mul_assoc]; linear_combination (ω / c) ^ 2 * hp1
  have hkx2 : ((ω / c) * n₀ * Complex.sin θ₀) ^ 2 = (ω / c) ^ 2 * ((α_tilde * c - n) ^ 2 -
      p₂ ^ 2) := by rw [mul_pow, mul_pow, mul_assoc]; linear_combination (ω / c) ^ 2 * hp2
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [chiralDelta_def, hG, chiralV_def]
  ext i j; rw [Matrix.mul_diagonal]; fin_cases i
  · fin_cases j <;> [rw [hkx1]; rw [hkx2]; rw [hkx1]; rw [hkx2]] <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc, hZv, hn, hω, hp1ne, hp2ne] <;> ring_nf <;> simp only [hI2] <;>
      field_simp [hG0] <;> ring
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc, hZv, hp1ne, hp2ne] <;> ring_nf <;> simp only [hI2] <;> ring
  · fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc, hZv, hp1ne, hp2ne] <;> ring
  · fin_cases j <;> [rw [hkx1]; rw [hkx2]; rw [hkx1]; rw [hkx2]] <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hc, hZv, hn, hω, hp1ne, hp2ne, mul_ne_zero hplus hminus] <;> ring

/-- Eigenvalue equation `Δ V = V diag(p₁/c, p₂/c, -p₁/c, -p₂/c)` for the isotropic
optically active medium (Eqs. (108)–(110)). -/
theorem chiralDelta_mul_V (n α_tilde c Z_v n₀ θ₀ ω : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hn : n ≠ 0) (hω : ω ≠ 0)
    (hp1 : chiralP1 n α_tilde c n₀ θ₀ ≠ 0) (hp2 : chiralP2 n α_tilde c n₀ θ₀ ≠ 0)
    (hplus : n + α_tilde * c ≠ 0) (hminus : n - α_tilde * c ≠ 0) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε_tilde := n ^ 2 * ε_v
    let kx := (ω / c) * n₀ * Complex.sin θ₀
    let p₁ := chiralP1 n α_tilde c n₀ θ₀; let p₂ := chiralP2 n α_tilde c n₀ θ₀
    chiralDelta ε_tilde μ_v α_tilde kx ω * chiralV n α_tilde c p₁ p₂ Z_v =
      chiralV n α_tilde c p₁ p₂ Z_v * diagonal ![p₁ / c, p₂ / c, -(p₁ / c), -(p₂ / c)] :=
  chiralDelta_mul_V_aux n α_tilde c Z_v n₀ θ₀ ω _ _ hc hZv hn hω hp1 hp2 hplus hminus
    (chiralP1_sq n α_tilde c n₀ θ₀) (chiralP2_sq n α_tilde c n₀ θ₀)

/-- Similarity diagonalization `Δ = V diag(p₁/c, p₂/c, -p₁/c, -p₂/c) V⁻¹` for the isotropic
optically active medium. -/
theorem chiralDelta_eq_conj_diagonal (n α_tilde c Z_v n₀ θ₀ ω : ℂ)
    (hc : c ≠ 0) (hZv : Z_v ≠ 0) (hn : n ≠ 0) (hω : ω ≠ 0)
    (hp1 : chiralP1 n α_tilde c n₀ θ₀ ≠ 0) (hp2 : chiralP2 n α_tilde c n₀ θ₀ ≠ 0)
    (hplus : n + α_tilde * c ≠ 0) (hminus : n - α_tilde * c ≠ 0) :
    let ε_v := 1 / (c * Z_v); let μ_v := Z_v / c; let ε_tilde := n ^ 2 * ε_v
    let kx := (ω / c) * n₀ * Complex.sin θ₀
    let p₁ := chiralP1 n α_tilde c n₀ θ₀; let p₂ := chiralP2 n α_tilde c n₀ θ₀
    chiralDelta ε_tilde μ_v α_tilde kx ω = chiralV n α_tilde c p₁ p₂ Z_v *
      diagonal ![p₁ / c, p₂ / c, -(p₁ / c), -(p₂ / c)] * chiralVInv n α_tilde c p₁ p₂ Z_v := by
  dsimp only
  obtain ⟨hVV, _⟩ := chiralV_mul_inv n α_tilde c _ _ Z_v hn hZv hp1 hp2 hplus hminus
  rw [← Matrix.mul_one (chiralDelta _ _ _ _ _), ← hVV, ← mul_assoc,
    chiralDelta_mul_V n α_tilde c Z_v n₀ θ₀ ω hc hZv hn hω hp1 hp2 hplus hminus, mul_assoc]

/-! ### 6. Poynting Flux Conservation and Joint Figure 1 / Figure 2 Pipeline Instantiations -/

section PipelineHelpers

private def poyntingFluxMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  from2x2Blocks !![0, 1; 1, 0] 0 0 !![0, 1; 1, 0]

private lemma poyntingFluxMatrix_sq : poyntingFluxMatrix * poyntingFluxMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [poyntingFluxMatrix, from2x2Blocks_def, Matrix.mul_apply, Fin.sum_univ_four]

private lemma poyntingFluxMatrix_hermitian : poyntingFluxMatrix.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [poyntingFluxMatrix, from2x2Blocks_def]

private lemma det_and_nondeg_of_conj_diagonal {Δ V Vinv : Matrix (Fin 4) (Fin 4) ℂ}
    {p₁ p₂ : ℂ} (hVV : V * Vinv = 1) (hVV' : Vinv * V = 1)
    (hdiag : Δ = V * diagonal ![p₁, p₂, -p₁, -p₂] * Vinv)
    (hp1 : p₁ ≠ 0) (hp2 : p₂ ≠ 0) (hne1 : p₁ ≠ p₂) (hne2 : p₁ ≠ -p₂) :
    Δ.det ≠ 0 ∧ ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det := by
  have hdetV : V.det * Vinv.det = 1 := by rw [← Matrix.det_mul, hVV, Matrix.det_one]
  have hdet : Δ.det = p₁ ^ 2 * p₂ ^ 2 := by
    rw [hdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (p₁ ^ 2 * p₂ ^ 2) * hdetV
  set D := diagonal ![p₁, p₂, -p₁, -p₂]
  have hd : D * D = diagonal ![p₁ ^ 2, p₂ ^ 2, p₁ ^ 2, p₂ ^ 2] := by
    rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp <;> ring
  have hsq : Δ ^ 2 = V * diagonal ![p₁ ^ 2, p₂ ^ 2, p₁ ^ 2, p₂ ^ 2] * Vinv := by
    calc Δ ^ 2 = V * (D * (Vinv * V) * D) * Vinv := by rw [sq, hdiag]; simp only [mul_assoc]
      _ = V * diagonal ![p₁ ^ 2, p₂ ^ 2, p₁ ^ 2, p₂ ^ 2] * Vinv := by rw [hVV', mul_one, hd]
  have htr2 : (Δ ^ 2).trace = 2 * (p₁ ^ 2 + p₂ ^ 2) := by
    rw [hsq, ← Matrix.inv_eq_right_inv hVV, Matrix.trace_conj ⟨⟨V, Vinv, hVV, hVV'⟩, rfl⟩,
      Matrix.trace_diagonal, Fin.sum_univ_four]; simp; ring
  refine ⟨by rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hp1) (pow_ne_zero 2 hp2), ?_⟩
  rw [htr2, hdet, ne_eq, ← sub_eq_zero, show (2 * (p₁ ^ 2 + p₂ ^ 2)) ^ 2 -
      16 * (p₁ ^ 2 * p₂ ^ 2) = 4 * ((p₁ - p₂) * (p₁ + p₂)) ^ 2 by ring]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, hne1, hne2]

private lemma poynting_unitary_layerTransfer (ω ℓ : ℝ) {Δ : Matrix (Fin 4) (Fin 4) ℂ}
    (hK : (poyntingFluxMatrix * Δ).IsHermitian) :
    (layerTransfer (ω : ℂ) Δ (ℓ : ℂ))ᴴ * poyntingFluxMatrix *
      layerTransfer (ω : ℂ) Δ (ℓ : ℂ) = poyntingFluxMatrix := by
  set A : Matrix (Fin 4) (Fin 4) ℂ := (Complex.I * (ω : ℂ) * (ℓ : ℂ)) • Δ
  have hunitK : IsUnit poyntingFluxMatrix :=
    ⟨⟨poyntingFluxMatrix, poyntingFluxMatrix, poyntingFluxMatrix_sq, poyntingFluxMatrix_sq⟩, rfl⟩
  have hΔK : Δᴴ * poyntingFluxMatrix = poyntingFluxMatrix * Δ := by
    have h := (Matrix.conjTranspose_mul poyntingFluxMatrix Δ).symm.trans hK.eq
    rwa [poyntingFluxMatrix_hermitian.eq] at h
  have hAH : Aᴴ = poyntingFluxMatrix * (-A) * poyntingFluxMatrix⁻¹ := by
    rw [Matrix.conjTranspose_smul, show star (Complex.I * (ω : ℂ) * (ℓ : ℂ)) =
        -(Complex.I * (ω : ℂ) * (ℓ : ℂ)) by simp,
      show Δᴴ = poyntingFluxMatrix * Δ * poyntingFluxMatrix by
        rw [← Matrix.mul_one Δᴴ, ← poyntingFluxMatrix_sq, ← mul_assoc, hΔK],
      Matrix.inv_eq_right_inv poyntingFluxMatrix_sq]
    simp only [A, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, neg_smul]
  rw [layerTransfer_def]; change (NormedSpace.exp A)ᴴ * poyntingFluxMatrix * NormedSpace.exp A = _
  rw [← Matrix.exp_conjTranspose A, hAH, Matrix.exp_conj poyntingFluxMatrix (-A) hunitK,
    Matrix.inv_eq_right_inv poyntingFluxMatrix_sq,
    show poyntingFluxMatrix * NormedSpace.exp (-A) * poyntingFluxMatrix * poyntingFluxMatrix *
      NormedSpace.exp A = poyntingFluxMatrix * (NormedSpace.exp (-A) *
      (poyntingFluxMatrix * poyntingFluxMatrix) * NormedSpace.exp A) by simp [mul_assoc],
    poyntingFluxMatrix_sq, Matrix.mul_one, ← Matrix.exp_add_of_commute (-A) A
    (Commute.refl A).neg_left, neg_add_cancel, NormedSpace.exp_zero, Matrix.mul_one]

private lemma poynting_unitary_pow {T : Matrix (Fin 4) (Fin 4) ℂ}
    (hT : Tᴴ * poyntingFluxMatrix * T = poyntingFluxMatrix) (N : ℕ) :
    (T ^ N)ᴴ * poyntingFluxMatrix * (T ^ N) = poyntingFluxMatrix := by
  induction N with
  | zero => simp [pow_zero]
  | succ N ih =>
    rw [pow_succ', Matrix.conjTranspose_mul, show (T ^ N)ᴴ * Tᴴ * poyntingFluxMatrix *
      (T * T ^ N) = (T ^ N)ᴴ * (Tᴴ * poyntingFluxMatrix * T) * T ^ N by simp [mul_assoc], hT, ih]

private lemma poynting_form_quadrivector (sgn : ℝ) (Ep Es : ℂ) (Z cosθ : ℝ) :
    (dotProduct (star (quadrivector ((sgn : ℂ) * Ep * cosθ) (Ep / Z) Es
        ((sgn : ℂ) * Es / Z * cosθ))) (poyntingFluxMatrix *ᵥ quadrivector
        ((sgn : ℂ) * Ep * cosθ) (Ep / Z) Es ((sgn : ℂ) * Es / Z * cosθ))).re =
      2 * sgn * (cosθ / Z) * (Complex.normSq Ep + Complex.normSq Es) := by
  simp only [dotProduct, Fin.sum_univ_four, Pi.star_apply, Matrix.mulVec, poyntingFluxMatrix,
    from2x2Blocks_def, Matrix.of_apply, Matrix.zero_apply, quadrivector_zero, quadrivector_one,
    quadrivector_two, quadrivector_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul,
    one_mul, add_zero, zero_add]
  have hid : star ((sgn : ℂ) * Ep * cosθ) * (Ep / Z) + star (Ep / Z) * ((sgn : ℂ) * Ep * cosθ) +
        star Es * ((sgn : ℂ) * Es / Z * cosθ) + star ((sgn : ℂ) * Es / Z * cosθ) * Es =
      ((sgn * (cosθ / Z) : ℝ) : ℂ) *
        ((star Ep * Ep + star Ep * Ep) + (star Es * Es + star Es * Es)) := by
    simp only [map_mul, map_div₀, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hsq (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hid, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Complex.add_re, hsq]; ring

private lemma reflectionDenom_ne_zero_of_poynting {T : Matrix (Fin 4) (Fin 4) ℂ}
    (hT : Tᴴ * poyntingFluxMatrix * T = poyntingFluxMatrix)
    {Z₀ Z₂ cosθ₀ cosθ₂ : ℝ} (hZ₀ : 0 < Z₀) (hZ₂ : 0 < Z₂) (hc₀ : 0 < cosθ₀) (hc₂ : 0 < cosθ₂) :
    reflectionDenom T (Z₀ : ℂ) (Z₂ : ℂ) (cosθ₀ : ℂ) (cosθ₂ : ℂ) ≠ 0 := by
  intro hdet
  set Prp := auxPp T (Z₀ : ℂ) (Z₂ : ℂ) (cosθ₀ : ℂ) (cosθ₂ : ℂ) (-1)
  set Prs := auxPs T (Z₀ : ℂ) (Z₂ : ℂ) (cosθ₀ : ℂ) (cosθ₂ : ℂ) (-1)
  set Qrp := auxQp T (Z₀ : ℂ) (Z₂ : ℂ) (cosθ₀ : ℂ) (cosθ₂ : ℂ) (-1)
  set Qrs := auxQs T (Z₀ : ℂ) (Z₂ : ℂ) (cosθ₀ : ℂ) (cosθ₂ : ℂ) (-1)
  have hdet' : Prs * Qrp - Prp * Qrs = 0 := by rw [← reflectionDenom_def]; exact hdet
  have hsol : ∃ Erp Ers : ℂ, (Erp ≠ 0 ∨ Ers ≠ 0) ∧
      Prp * Erp + Prs * Ers = 0 ∧ Qrp * Erp + Qrs * Ers = 0 := by
    by_cases h1 : Prp = 0 ∧ Prs = 0
    · by_cases h2 : Qrp = 0 ∧ Qrs = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1.1, h1.2], by simp [h2.1, h2.2]⟩
      · exact ⟨-Qrs, Qrp, by simpa [or_comm] using not_and_or.mp h2, by simp [h1.1, h1.2],
          by ring⟩
    · exact ⟨-Prs, Prp, by simpa [or_comm] using not_and_or.mp h1, by ring,
        by linear_combination -hdet'⟩
  obtain ⟨Erp, Ers, hne, hp, hq⟩ := hsol
  set ψr := reflectedField Erp Ers (Z₀ : ℂ) (cosθ₀ : ℂ)
  set Etp := (Z₂ : ℂ) * (T *ᵥ ψr) 1; set Ets := (T *ᵥ ψr) 2
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := by simpa using hZ₀.ne'
  have hZ₂c : (Z₂ : ℂ) ≠ 0 := by simpa using hZ₂.ne'
  have h01 : (T *ᵥ ψr) 0 - (T *ᵥ ψr) 1 * (Z₂ : ℂ) * (cosθ₂ : ℂ) = 0 := by
    rw [← hp]; simp only [ψr, Prp, Prs, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      reflectedField_zero, reflectedField_one, reflectedField_two, reflectedField_three,
      auxPp_def, auxPs_def]; field_simp [hZ₀c]; ring
  have h23 : (T *ᵥ ψr) 2 * ((cosθ₂ : ℂ) / (Z₂ : ℂ)) - (T *ᵥ ψr) 3 = 0 := by
    rw [← hq]; simp only [ψr, Qrp, Qrs, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      reflectedField_zero, reflectedField_one, reflectedField_two, reflectedField_three,
      auxQp_def, auxQs_def]; field_simp [hZ₀c, hZ₂c]; ring
  have hfilm : transmittedField Etp Ets (Z₂ : ℂ) (cosθ₂ : ℂ) = T *ᵥ ψr := by
    rw [transmittedField_def]; ext i; fin_cases i <;> simp [Etp, Ets]
    · linear_combination -h01
    · field_simp [hZ₂c]
    · linear_combination (norm := ring) h23
  have hre : (dotProduct (star (T *ᵥ ψr)) (poyntingFluxMatrix *ᵥ (T *ᵥ ψr))).re =
      (dotProduct (star ψr) (poyntingFluxMatrix *ᵥ ψr)).re := congrArg Complex.re (by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hT])
  have ht_eq : transmittedField Etp Ets (Z₂ : ℂ) (cosθ₂ : ℂ) = quadrivector
      (((1 : ℝ) : ℂ) * Etp * cosθ₂) (Etp / Z₂) Ets (((1 : ℝ) : ℂ) * Ets / Z₂ * cosθ₂) := by
    rw [transmittedField_def]; congr 1 <;> (push_cast; ring)
  have hr_eq : reflectedField Erp Ers (Z₀ : ℂ) (cosθ₀ : ℂ) = quadrivector
      (((-1 : ℝ) : ℂ) * Erp * cosθ₀) (Erp / Z₀) Ers (((-1 : ℝ) : ℂ) * Ers / Z₀ * cosθ₀) := by
    rw [reflectedField_def]; congr 1 <;> (push_cast; ring)
  dsimp only [ψr] at hre
  rw [← hfilm, ht_eq, poynting_form_quadrivector 1 Etp Ets Z₂ cosθ₂,
    hr_eq, poynting_form_quadrivector (-1) Erp Ers Z₀ cosθ₀] at hre
  have hr_pos : 0 < Complex.normSq Erp + Complex.normSq Ers := hne.elim
    (fun h ↦ add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _))
    (fun h ↦ add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h))
  have hge : 0 ≤ 2 * 1 * (cosθ₂ / Z₂) * (Complex.normSq Etp + Complex.normSq Ets) :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hc₂.le hZ₂.le))
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  linarith [mul_pos (mul_pos two_pos (div_pos hc₀ hZ₀)) hr_pos]

private lemma uniaxialDelta_poynting_hermitian (ε_o ε_e μ_v ψ kx ω : ℝ) : (poyntingFluxMatrix *
    uniaxialDelta (ε_o : ℂ) (ε_e : ℂ) (μ_v : ℂ) (ψ : ℂ) (kx : ℂ) (ω : ℂ)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
    simp [poyntingFluxMatrix, from2x2Blocks_def, uniaxialDelta_def, Matrix.mul_apply,
      Fin.sum_univ_four, ← Complex.cos_conj, ← Complex.sin_conj, map_ofNat]

private lemma faradayDelta_poynting_hermitian (ε γ μ_v kx ω : ℝ) : (poyntingFluxMatrix *
    faradayDelta (ε : ℂ) (γ : ℂ) (μ_v : ℂ) (kx : ℂ) (ω : ℂ)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
    simp [poyntingFluxMatrix, from2x2Blocks_def, faradayDelta_def, Matrix.mul_apply,
      Fin.sum_univ_four]

private lemma lossless_typeI_unitCell_pipeline {Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (ht1 : IsLayerType Δ₁ .typeI) (ht2 : IsLayerType Δ₂ .typeI)
    (hK1 : (poyntingFluxMatrix * Δ₁).IsHermitian)
    (hK2 : (poyntingFluxMatrix * Δ₂).IsHermitian)
    (ω ℓ₁ ℓ₂ : ℝ) {N : ℕ} (hN : 5 ≤ N) (Eip Eis : ℂ) :
    let T_c := unitCellTransfer (ω : ℂ) Δ₁ Δ₂ (ℓ₁ : ℂ) (ℓ₂ : ℂ)
    let η := T_c.quarticEta; let ζ := T_c.quarticZeta; let c := methodACoeffs T_c N
    let r := reflectionMatrix (T_c ^ N) 1 1 1 1; let Er := r *ᵥ ![Eip, Eis]
    let t := transmissionMatrix (T_c ^ N) r 1 1 1; let Et := t *ᵥ ![Eip, Eis]
    T_c.det = 1 ∧ T_c.quarticEta = T_c.quarticTau ∧
      T_c ^ N = c.1 • T_c ^ 3 - c.2.1 • T_c ^ 2 + c.2.2.1 • T_c - c.2.2.2 • 1 ∧
      (dispersionS1 η ζ ≠ dispersionS2 η ζ →
        T_c ^ N = symmTransferFromSeq η ζ (methodBXiDistinct η ζ) T_c N) ∧
      (dispersionS1 η ζ = dispersionS2 η ζ → dispersionS1 η ζ ^ 2 ≠ 4 →
        T_c ^ N = symmTransferFromSeq η ζ (methodBXiDeg η ζ) T_c N) ∧
      (dispersionS1 η ζ = dispersionS2 η ζ → dispersionS1 η ζ ^ 2 = 4 →
        T_c ^ N = symmTransferFromSeq η ζ (methodBXiParabolic η ζ) T_c N) ∧
      reflectionDenom (T_c ^ N) 1 1 1 1 ≠ 0 ∧ transmittedField (Et 0) (Et 1) 1 1 =
        T_c ^ N *ᵥ (incidentField Eip Eis 1 1 + reflectedField (Er 0) (Er 1) 1 1) := by
  dsimp only; set T_c := unitCellTransfer (ω : ℂ) Δ₁ Δ₂ (ℓ₁ : ℂ) (ℓ₂ : ℂ)
  have hdetTc : T_c.det = 1 := same_type_unitCellTransfer_det (ω : ℂ) _ _ ht1 ht2
  have hητ : T_c.quarticEta = T_c.quarticTau := same_type_quarticEta_eq_tau (ω : ℂ) _ _ ht1 ht2
  have hUTc : T_cᴴ * poyntingFluxMatrix * T_c = poyntingFluxMatrix := by
    set L₁ := layerTransfer (ω : ℂ) Δ₁ (ℓ₁ : ℂ); set L₂ := layerTransfer (ω : ℂ) Δ₂ (ℓ₂ : ℂ)
    rw [show T_c = L₂ * L₁ from unitCellTransfer_def _ _ _ _ _, Matrix.conjTranspose_mul,
      show L₁ᴴ * L₂ᴴ * poyntingFluxMatrix * (L₂ * L₁) = L₁ᴴ * (L₂ᴴ * poyntingFluxMatrix * L₂) *
        L₁ by simp [mul_assoc], poynting_unitary_layerTransfer ω ℓ₂ hK2,
      poynting_unitary_layerTransfer ω ℓ₁ hK1]
  have hrefl : reflectionDenom (T_c ^ N) 1 1 1 1 ≠ 0 := by
    simpa using reflectionDenom_ne_zero_of_poynting (poynting_unitary_pow hUTc N)
      one_pos one_pos one_pos one_pos
  refine ⟨hdetTc, hητ, unitCell_pow_methodACoeffs T_c (by omega),
    fun hne ↦ unitCell_pow_methodB_distinct hητ hdetTc hne hN,
    fun heq hsq ↦ unitCell_pow_methodB_deg_nonparabolic hητ hdetTc heq hsq hN,
    fun heq hsq ↦ unitCell_pow_methodB_parabolic hητ hdetTc heq hsq hN, hrefl, ?_⟩
  rw [boundary_eq_iff_reflection_transmission (T_c ^ N) Eip Eis _ _ _ _ 1 1 1 1
    one_ne_zero one_ne_zero hrefl]; constructor <;> (ext i; fin_cases i <;> rfl)

private lemma fig_uniaxial_layer_data (n_o n_e ψ : ℝ) (hno : 0 < n_o) (hne : 0 < n_e)
    (hd : n_o ≠ n_e) (ω : ℝ) (hω : ω ≠ 0) :
    let M := uniaxialOpticalMatrix ((n_o : ℂ) ^ 2) ((n_e : ℂ) ^ 2) 1 (ψ : ℂ)
    let Δ := uniaxialDelta ((n_o : ℂ) ^ 2) ((n_e : ℂ) ^ 2) 1 (ψ : ℂ) 0 1
    let J := uniaxialJ (n_o : ℂ) 1 0; let I := uniaxialI (n_o : ℂ) (n_e : ℂ) 1 0 (ψ : ℂ)
    let V := uniaxialV (n_o : ℂ) J I 1 (ψ : ℂ); let Vinv := uniaxialVInv (n_o : ℂ) J I 1 (ψ : ℂ)
    berremanDelta M 0 (ω : ℂ) = Δ ∧ IsLayerType Δ .typeI ∧ Δ.det ≠ 0 ∧
      ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det ∧ (V * Vinv = 1 ∧ Vinv * V = 1) ∧
      Δ = V * diagonal ![J, I, -J, -I] * Vinv ∧ (poyntingFluxMatrix * Δ).IsHermitian := by
  dsimp only
  set J := uniaxialJ (n_o : ℂ) 1 0; set I := uniaxialI (n_o : ℂ) (n_e : ℂ) 1 0 (ψ : ℂ)
  have hnoc : (n_o : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hno.ne'
  have hJ : J = (n_o : ℂ) := by simpa [J, uniaxialJ_def] using sqrt_ofReal_sq hno.le
  have hI : I = (n_e : ℂ) := by simpa [I, uniaxialI_def] using sqrt_ofReal_sq hne.le
  have hJne : J ≠ 0 := hJ ▸ hnoc
  have hIne : I ≠ 0 := hI ▸ Complex.ofReal_ne_zero.mpr hne.ne'
  have hden : (n_o : ℂ) ^ 2 * Complex.sin (ψ : ℂ) ^ 2 + J ^ 2 * Complex.cos (ψ : ℂ) ^ 2 ≠ 0 := by
    rw [hJ, ← mul_add, Complex.sin_sq_add_cos_sq, mul_one]; exact pow_ne_zero 2 hnoc
  have hb : berremanDelta (uniaxialOpticalMatrix ((n_o : ℂ) ^ 2) ((n_e : ℂ) ^ 2) 1 (ψ : ℂ)) 0
      (ω : ℂ) = uniaxialDelta ((n_o : ℂ) ^ 2) ((n_e : ℂ) ^ 2) 1 (ψ : ℂ) 0 1 := by
    simpa [uniaxialDelta_def] using berremanDelta_uniaxialOpticalMatrix _ _ _ (ψ : ℂ) 0 (ω : ℂ)
      (pow_ne_zero 2 hnoc) one_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hVV := uniaxialV_mul_inv (n_o : ℂ) J I 1 (ψ : ℂ) hnoc hJne hIne one_ne_zero hden
  have hdiag : uniaxialDelta ((n_o : ℂ) ^ 2) ((n_e : ℂ) ^ 2) 1 (ψ : ℂ) 0 1 =
      uniaxialV (n_o : ℂ) J I 1 (ψ : ℂ) * diagonal ![J, I, -J, -I] *
        uniaxialVInv (n_o : ℂ) J I 1 (ψ : ℂ) := by
    simpa [J, I] using uniaxialDelta_eq_conj_diagonal (n_o : ℂ) (n_e : ℂ) 1 1
      (ψ : ℂ) 1 0 1 one_ne_zero one_ne_zero hnoc one_ne_zero hJne hIne hden
  have hnd := det_and_nondeg_of_conj_diagonal hVV.1 hVV.2 hdiag hJne hIne
    (by rw [hJ, hI]; exact fun h ↦ hd (Complex.ofReal_injective h))
    (by rw [hJ, hI]; intro h; linarith [show n_o = -n_e by simpa using congrArg Complex.re h])
  have hK : (poyntingFluxMatrix *
      uniaxialDelta ((n_o : ℂ) ^ 2) ((n_e : ℂ) ^ 2) 1 (ψ : ℂ) 0 1).IsHermitian := by
    have h := uniaxialDelta_poynting_hermitian (n_o ^ 2) (n_e ^ 2) 1 ψ 0 1
    rwa [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_zero] at h
  exact ⟨hb, isLayerType_uniaxialDelta _ _ _ _ _ _, hnd.1, hnd.2, hVV, hdiag, hK⟩

private lemma fig_faraday_layer_data (n γ : ℝ) (hn : 0 < n) (hγ : γ ≠ 0)
    (hp1 : 0 < n ^ 2 + γ) (hp2 : 0 < n ^ 2 - γ) (ω : ℝ) (hω : ω ≠ 0) :
    let M := faradayOpticalMatrix ((n : ℂ) ^ 2) (γ : ℂ) 1
    let Δ := faradayDelta ((n : ℂ) ^ 2) (γ : ℂ) 1 0 1; let J := faradayJ (n : ℂ) 1 0
    let p₁ := faradayP1 J (γ : ℂ) ((n : ℂ) ^ 2) 1; let p₂ := faradayP2 J (γ : ℂ) ((n : ℂ) ^ 2) 1
    let V := faradayV (n : ℂ) J p₁ p₂ 1; let Vinv := faradayVInv (n : ℂ) J p₁ p₂ 1
    berremanDelta M 0 (ω : ℂ) = Δ ∧ IsLayerType Δ .typeI ∧ Δ.det ≠ 0 ∧
      ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det ∧ (V * Vinv = 1 ∧ Vinv * V = 1) ∧
      Δ = V * diagonal ![p₁, p₂, -p₁, -p₂] * Vinv ∧ (poyntingFluxMatrix * Δ).IsHermitian := by
  dsimp only; set J := faradayJ (n : ℂ) 1 0
  set p₁ := faradayP1 J (γ : ℂ) ((n : ℂ) ^ 2) 1; set p₂ := faradayP2 J (γ : ℂ) ((n : ℂ) ^ 2) 1
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hsn : Complex.sqrt ((n : ℂ) ^ 2) = (n : ℂ) := sqrt_ofReal_sq hn.le
  have hJ : J = (n : ℂ) := by simpa [J, faradayJ_def] using hsn
  have hJne : J ≠ 0 := hJ ▸ hnC
  have hp1_eq : p₁ = Complex.sqrt ((n ^ 2 + γ : ℝ) : ℂ) := by
    rw [show p₁ = faradayP1 J (γ : ℂ) ((n : ℂ) ^ 2) 1 from rfl, faradayP1_def, hJ, mul_one, hsn]
    congr 1; push_cast; field_simp [hnC]
  have hp2_eq : p₂ = Complex.sqrt ((n ^ 2 - γ : ℝ) : ℂ) := by
    rw [show p₂ = faradayP2 J (γ : ℂ) ((n : ℂ) ^ 2) 1 from rfl, faradayP2_def, hJ, mul_one, hsn]
    congr 1; push_cast; field_simp [hnC]
  have hp1ne : p₁ ≠ 0 := hp1_eq ▸ sqrt_ofReal_ne_zero hp1
  have hp2ne : p₂ ≠ 0 := hp2_eq ▸ sqrt_ofReal_ne_zero hp2
  have hb : berremanDelta (faradayOpticalMatrix ((n : ℂ) ^ 2) (γ : ℂ) 1) 0 (ω : ℂ) =
      faradayDelta ((n : ℂ) ^ 2) (γ : ℂ) 1 0 1 := by
    simpa [faradayDelta_def] using berremanDelta_faradayOpticalMatrix _ _ _ 0 (ω : ℂ)
      (pow_ne_zero 2 hnC) one_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hVV := faradayV_mul_inv (n : ℂ) J p₁ p₂ 1 hnC hJne hp1ne hp2ne one_ne_zero
  have hdiag : faradayDelta ((n : ℂ) ^ 2) (γ : ℂ) 1 0 1 = faradayV (n : ℂ) J p₁ p₂ 1 *
      diagonal ![p₁, p₂, -p₁, -p₂] * faradayVInv (n : ℂ) J p₁ p₂ 1 := by
    simpa [J, p₁, p₂] using faradayDelta_eq_conj_diagonal_ofReal n 1 1 hn one_pos one_pos
      (γ : ℂ) 1 0 1 one_ne_zero hJne (by simpa using hp1ne) (by simpa using hp2ne)
  have hne1 : p₁ ≠ p₂ := fun h ↦ hγ <| by
    have hsq := congrArg (· ^ 2) h; rw [hp1_eq, hp2_eq, Complex.sq_sqrt, Complex.sq_sqrt] at hsq
    have hre := congrArg Complex.re hsq; simp at hre; linarith
  have hne2 : p₁ ≠ -p₂ := by
    rw [hp1_eq, hp2_eq, sqrt_ofReal_nonneg hp1.le, sqrt_ofReal_nonneg hp2.le]
    intro h; linarith [Real.sqrt_pos.mpr hp1, Real.sqrt_pos.mpr hp2,
      show Real.sqrt (n ^ 2 + γ) = -Real.sqrt (n ^ 2 - γ) by simpa using congrArg Complex.re h]
  have hnd := det_and_nondeg_of_conj_diagonal hVV.1 hVV.2 hdiag hp1ne hp2ne hne1 hne2
  have hK : (poyntingFluxMatrix * faradayDelta ((n : ℂ) ^ 2) (γ : ℂ) 1 0 1).IsHermitian := by
    have h := faradayDelta_poynting_hermitian (n ^ 2) γ 1 0 1
    rwa [Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_zero] at h
  exact ⟨hb, isLayerType_faradayDelta _ _ _ _ _, hnd.1, hnd.2, hVV, hdiag, hK⟩

end PipelineHelpers

/-- First Figure 1 layer `OpticalMatrix`: uniaxial crystal (`n_o = 1.6, n_e = 1.9, ψ = 0`). -/
noncomputable def fig1OpticalMatrix1 : OpticalMatrix :=
  uniaxialOpticalMatrix ((8 / 5 : ℂ) ^ 2) ((19 / 10 : ℂ) ^ 2) 1 0
theorem fig1OpticalMatrix1_def :
    fig1OpticalMatrix1 = uniaxialOpticalMatrix ((8 / 5 : ℂ) ^ 2) ((19 / 10 : ℂ) ^ 2) 1 0 := by rfl
/-- Second Figure 1 layer `OpticalMatrix`: uniaxial (`n_o = 1.1, n_e = 1.4, ψ = π/4`). -/
noncomputable def fig1OpticalMatrix2 : OpticalMatrix :=
  uniaxialOpticalMatrix ((11 / 10 : ℂ) ^ 2) ((7 / 5 : ℂ) ^ 2) 1 ((Real.pi : ℂ) / 4)
theorem fig1OpticalMatrix2_def : fig1OpticalMatrix2 =
    uniaxialOpticalMatrix ((11 / 10 : ℂ) ^ 2) ((7 / 5 : ℂ) ^ 2) 1 ((Real.pi : ℂ) / 4) := by rfl
/-- First Figure 1 Berreman matrix `Δ₁` (`n_o = 1.6`, `n_e = 1.9`, `ψ = 0`, normal incidence). -/
noncomputable def fig1Delta1 : Matrix (Fin 4) (Fin 4) ℂ :=
  uniaxialDelta ((8 / 5 : ℂ) ^ 2) ((19 / 10 : ℂ) ^ 2) 1 0 0 1
theorem fig1Delta1_def :
    fig1Delta1 = uniaxialDelta ((8 / 5 : ℂ) ^ 2) ((19 / 10 : ℂ) ^ 2) 1 0 0 1 := by rfl
/-- Second Figure 1 Berreman matrix `Δ₂` (`n_o = 1.1`, `n_e = 1.4`, `ψ = π/4`). -/
noncomputable def fig1Delta2 : Matrix (Fin 4) (Fin 4) ℂ :=
  uniaxialDelta ((11 / 10 : ℂ) ^ 2) ((7 / 5 : ℂ) ^ 2) 1 ((Real.pi : ℂ) / 4) 0 1
theorem fig1Delta2_def : fig1Delta2 =
    uniaxialDelta ((11 / 10 : ℂ) ^ 2) ((7 / 5 : ℂ) ^ 2) 1 ((Real.pi : ℂ) / 4) 0 1 := by rfl

/-- First Figure 2 layer `OpticalMatrix`: Faraday medium (`n = 1.47, γ / ε_v = 0.36`). -/
noncomputable def fig2OpticalMatrix1 : OpticalMatrix :=
  faradayOpticalMatrix ((147 / 100 : ℂ) ^ 2) (9 / 25 : ℂ) 1
theorem fig2OpticalMatrix1_def :
    fig2OpticalMatrix1 = faradayOpticalMatrix ((147 / 100 : ℂ) ^ 2) (9 / 25 : ℂ) 1 := by rfl
/-- Second Figure 2 layer `OpticalMatrix`: Faraday medium (`n = 1.7, γ / ε_v = 0.001`). -/
noncomputable def fig2OpticalMatrix2 : OpticalMatrix :=
  faradayOpticalMatrix ((17 / 10 : ℂ) ^ 2) (1 / 1000 : ℂ) 1
theorem fig2OpticalMatrix2_def :
    fig2OpticalMatrix2 = faradayOpticalMatrix ((17 / 10 : ℂ) ^ 2) (1 / 1000 : ℂ) 1 := by rfl
/-- First Figure 2 Berreman matrix `Δ₁` (`n = 1.47`, `γ = 0.36`, normal incidence). -/
noncomputable def fig2Delta1 : Matrix (Fin 4) (Fin 4) ℂ :=
  faradayDelta ((147 / 100 : ℂ) ^ 2) (9 / 25 : ℂ) 1 0 1
theorem fig2Delta1_def :
    fig2Delta1 = faradayDelta ((147 / 100 : ℂ) ^ 2) (9 / 25 : ℂ) 1 0 1 := by rfl
/-- Second Figure 2 Berreman matrix `Δ₂` (`n = 1.7`, `γ = 0.001`, normal incidence). -/
noncomputable def fig2Delta2 : Matrix (Fin 4) (Fin 4) ℂ :=
  faradayDelta ((17 / 10 : ℂ) ^ 2) (1 / 1000 : ℂ) 1 0 1
theorem fig2Delta2_def :
    fig2Delta2 = faradayDelta ((17 / 10 : ℂ) ^ 2) (1 / 1000 : ℂ) 1 0 1 := by rfl

/-- **End-to-end joint pipeline instantiation for Figure 1** (`n_o^(1) = 1.6, n_e^(1) = 1.9,
ψ₁ = 0`, `n_o^(2) = 1.1, n_e^(2) = 1.4, ψ₂ = π/4`, `f₁ = 0.4, f₂ = 0.6`, normal incidence). -/
theorem fig1_pipeline_instantiation (ω : ℝ) (hω : ω ≠ 0) {N : ℕ} (hN : 5 ≤ N) (Eip Eis : ℂ) :
    let Δ₁ := fig1Delta1; let Δ₂ := fig1Delta2; let J₁ := uniaxialJ (8 / 5) 1 0
    let I₁ := uniaxialI (8 / 5) (19 / 10) 1 0 0; let V₁ := uniaxialV (8 / 5) J₁ I₁ 1 0
    let V₁inv := uniaxialVInv (8 / 5) J₁ I₁ 1 0; let J₂ := uniaxialJ (11 / 10) 1 0
    let I₂ := uniaxialI (11 / 10) (7 / 5) 1 0 ((Real.pi : ℂ) / 4)
    let V₂ := uniaxialV (11 / 10) J₂ I₂ 1 ((Real.pi : ℂ) / 4)
    let V₂inv := uniaxialVInv (11 / 10) J₂ I₂ 1 ((Real.pi : ℂ) / 4)
    let T_c := unitCellTransfer (ω : ℂ) Δ₁ Δ₂ (2 / 5 : ℂ) (3 / 5 : ℂ)
    let η := T_c.quarticEta; let ζ := T_c.quarticZeta; let c := methodACoeffs T_c N
    let r := reflectionMatrix (T_c ^ N) 1 1 1 1; let Er := r *ᵥ ![Eip, Eis]
    let t := transmissionMatrix (T_c ^ N) r 1 1 1; let Et := t *ᵥ ![Eip, Eis]
    berremanDelta fig1OpticalMatrix1 0 (ω : ℂ) = Δ₁ ∧
      berremanDelta fig1OpticalMatrix2 0 (ω : ℂ) = Δ₂ ∧ IsLayerType Δ₁ .typeI ∧
      IsLayerType Δ₂ .typeI ∧ Δ₁.det ≠ 0 ∧ ((Δ₁ ^ 2).trace) ^ 2 ≠ 16 * Δ₁.det ∧
      Δ₂.det ≠ 0 ∧ ((Δ₂ ^ 2).trace) ^ 2 ≠ 16 * Δ₂.det ∧ (V₁ * V₁inv = 1 ∧ V₁inv * V₁ = 1) ∧
      (V₂ * V₂inv = 1 ∧ V₂inv * V₂ = 1) ∧ Δ₁ = V₁ * diagonal ![J₁, I₁, -J₁, -I₁] * V₁inv ∧
      Δ₂ = V₂ * diagonal ![J₂, I₂, -J₂, -I₂] * V₂inv ∧ T_c.det = 1 ∧
      T_c.quarticEta = T_c.quarticTau ∧
      T_c ^ N = c.1 • T_c ^ 3 - c.2.1 • T_c ^ 2 + c.2.2.1 • T_c - c.2.2.2 • 1 ∧
      T_c ^ N = symmTransferFromSeq η ζ (if dispersionS1 η ζ ≠ dispersionS2 η ζ then
        methodBXiDistinct η ζ else if dispersionS1 η ζ ^ 2 ≠ 4 then methodBXiDeg η ζ
        else methodBXiParabolic η ζ) T_c N ∧
      reflectionDenom (T_c ^ N) 1 1 1 1 ≠ 0 ∧ transmittedField (Et 0) (Et 1) 1 1 =
        T_c ^ N *ᵥ (incidentField Eip Eis 1 1 + reflectedField (Er 0) (Er 1) 1 1) := by
  dsimp only
  have hL1 := fig_uniaxial_layer_data (8 / 5) (19 / 10) 0 (by norm_num) (by norm_num)
    (by norm_num) ω hω
  have hL2 := fig_uniaxial_layer_data (11 / 10) (7 / 5) (Real.pi / 4) (by norm_num) (by norm_num)
    (by norm_num) ω hω
  push_cast at hL1 hL2; rw [← fig1OpticalMatrix1_def, ← fig1Delta1_def] at hL1
  rw [← fig1OpticalMatrix2_def, ← fig1Delta2_def] at hL2
  obtain ⟨hb1, ht1, hdet1, hnd1, hVV1, hdiag1, hK1⟩ := hL1
  obtain ⟨hb2, ht2, hdet2, hnd2, hVV2, hdiag2, hK2⟩ := hL2
  obtain ⟨hdet, hητ, hmA, hmB1, hmB2, hmB3, hrefl, hbd⟩ :=
    lossless_typeI_unitCell_pipeline ht1 ht2 hK1 hK2 ω (2 / 5) (3 / 5) hN Eip Eis
  push_cast at hdet hητ hmA hmB1 hmB2 hmB3 hrefl hbd
  refine ⟨hb1, hb2, ht1, ht2, hdet1, hnd1, hdet2, hnd2, hVV1, hVV2, hdiag1, hdiag2,
    hdet, hητ, hmA, ?_, hrefl, hbd⟩
  split_ifs with hne hsq <;> [exact hmB1 hne; exact hmB2 (not_ne_iff.mp hne) hsq;
    exact hmB3 (not_ne_iff.mp hne) (not_ne_iff.mp hsq)]

/-- **End-to-end joint pipeline instantiation for Figure 2** (`n₁ = 1.47, γ₁/ε_v = 0.36`,
`n₂ = 1.7, γ₂/ε_v = 0.001`, `f₁ = 0.4, f₂ = 0.6`, normal incidence). -/
theorem fig2_pipeline_instantiation (ω : ℝ) (hω : ω ≠ 0) {N : ℕ} (hN : 5 ≤ N) (Eip Eis : ℂ) :
    let Δ₁ := fig2Delta1; let Δ₂ := fig2Delta2; let J₁ := faradayJ (147 / 100) 1 0
    let p₁₁ := faradayP1 J₁ (9 / 25) ((147 / 100 : ℂ) ^ 2) 1
    let p₁₂ := faradayP2 J₁ (9 / 25) ((147 / 100 : ℂ) ^ 2) 1
    let V₁ := faradayV (147 / 100) J₁ p₁₁ p₁₂ 1; let V₁inv := faradayVInv (147 / 100) J₁ p₁₁ p₁₂ 1
    let J₂ := faradayJ (17 / 10) 1 0; let p₂₁ := faradayP1 J₂ (1 / 1000) ((17 / 10 : ℂ) ^ 2) 1
    let p₂₂ := faradayP2 J₂ (1 / 1000) ((17 / 10 : ℂ) ^ 2) 1
    let V₂ := faradayV (17 / 10) J₂ p₂₁ p₂₂ 1; let V₂inv := faradayVInv (17 / 10) J₂ p₂₁ p₂₂ 1
    let T_c := unitCellTransfer (ω : ℂ) Δ₁ Δ₂ (2 / 5 : ℂ) (3 / 5 : ℂ)
    let η := T_c.quarticEta; let ζ := T_c.quarticZeta; let c := methodACoeffs T_c N
    let r := reflectionMatrix (T_c ^ N) 1 1 1 1; let Er := r *ᵥ ![Eip, Eis]
    let t := transmissionMatrix (T_c ^ N) r 1 1 1; let Et := t *ᵥ ![Eip, Eis]
    berremanDelta fig2OpticalMatrix1 0 (ω : ℂ) = Δ₁ ∧
      berremanDelta fig2OpticalMatrix2 0 (ω : ℂ) = Δ₂ ∧ IsLayerType Δ₁ .typeI ∧
      IsLayerType Δ₂ .typeI ∧ Δ₁.det ≠ 0 ∧ ((Δ₁ ^ 2).trace) ^ 2 ≠ 16 * Δ₁.det ∧
      Δ₂.det ≠ 0 ∧ ((Δ₂ ^ 2).trace) ^ 2 ≠ 16 * Δ₂.det ∧ (V₁ * V₁inv = 1 ∧ V₁inv * V₁ = 1) ∧
      (V₂ * V₂inv = 1 ∧ V₂inv * V₂ = 1) ∧ Δ₁ = V₁ * diagonal ![p₁₁, p₁₂, -p₁₁, -p₁₂] * V₁inv ∧
      Δ₂ = V₂ * diagonal ![p₂₁, p₂₂, -p₂₁, -p₂₂] * V₂inv ∧ T_c.det = 1 ∧
      T_c.quarticEta = T_c.quarticTau ∧
      T_c ^ N = c.1 • T_c ^ 3 - c.2.1 • T_c ^ 2 + c.2.2.1 • T_c - c.2.2.2 • 1 ∧
      T_c ^ N = symmTransferFromSeq η ζ (if dispersionS1 η ζ ≠ dispersionS2 η ζ then
        methodBXiDistinct η ζ else if dispersionS1 η ζ ^ 2 ≠ 4 then methodBXiDeg η ζ
        else methodBXiParabolic η ζ) T_c N ∧
      reflectionDenom (T_c ^ N) 1 1 1 1 ≠ 0 ∧ transmittedField (Et 0) (Et 1) 1 1 =
        T_c ^ N *ᵥ (incidentField Eip Eis 1 1 + reflectedField (Er 0) (Er 1) 1 1) := by
  dsimp only
  have hL1 := fig_faraday_layer_data (147 / 100) (9 / 25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ω hω
  have hL2 := fig_faraday_layer_data (17 / 10) (1 / 1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ω hω
  push_cast at hL1 hL2; rw [← fig2OpticalMatrix1_def, ← fig2Delta1_def] at hL1
  rw [← fig2OpticalMatrix2_def, ← fig2Delta2_def] at hL2
  obtain ⟨hb1, ht1, hdet1, hnd1, hVV1, hdiag1, hK1⟩ := hL1
  obtain ⟨hb2, ht2, hdet2, hnd2, hVV2, hdiag2, hK2⟩ := hL2
  obtain ⟨hdet, hητ, hmA, hmB1, hmB2, hmB3, hrefl, hbd⟩ :=
    lossless_typeI_unitCell_pipeline ht1 ht2 hK1 hK2 ω (2 / 5) (3 / 5) hN Eip Eis
  push_cast at hdet hητ hmA hmB1 hmB2 hmB3 hrefl hbd
  refine ⟨hb1, hb2, ht1, ht2, hdet1, hnd1, hdet2, hnd2, hVV1, hVV2, hdiag1, hdiag2,
    hdet, hητ, hmA, ?_, hrefl, hbd⟩
  split_ifs with hne hsq <;> [exact hmB1 hne; exact hmB2 (not_ne_iff.mp hne) hsq;
    exact hmB3 (not_ne_iff.mp hne) (not_ne_iff.mp hsq)]

end Papers.arxiv_2403_00150
