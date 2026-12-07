module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Hélène Barucq,
   "Numerical investigation of stabilization in the Hybridizable Discontinuous Galerkin method
   for linear anisotropic elastic equation", arXiv:2403.02862 (v2),
   https://arxiv.org/abs/2403.02862v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02862.AnisotropicDispersion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tilted Transverse Isotropy, Absorbing Boundaries, Right-Side RH Jumps, and Source Discrepancies

Sections 5.2 and 6 (and errata counterexamples and sharp repairs across Sections 2, 5, and 6) of
Ha Pham, Florian Faucher, and Hélène Barucq (`arXiv:2403.02862v2`), formalized under standard Lean
axioms.

## Main declarations
- Tilted transverse isotropy: `ttiTiltMatrix`,
  `ttiTiltMatrix_orthogonal`, `applyMatrix_rotateFourthOrderTensor`,
  `isHookePosDef_rotateFourthOrderTensor`, `kelvinChristoffel_rotateFourthOrderTensor`,
  `ttiFromThomsen`.
- First-order absorbing boundary condition: `isoAbsorbingBC`,
  `isoAbsorbingBC_identities`, `posDef_isoAbsorbingBC`, `absorbingBC_residual_combined`.
- Right-side Rankine–Hugoniot positive-speed jump elimination: `rh_right_jumps_traction_jump`.
- Three-distinct-speed VTI witness:
  `vtiObliqueStiffnessTensor`, `vtiObliqueDir`, `vtiOblique_three_distinct_speeds`,
  `vtiOblique_godunov_matches_anisoPlaneWaves`.
- Source discrepancy counterexamples and sharp repairs:
  `errata1_iso_eigenvalue_and_benchmark_lame`, `errata2_vti_kelvinChristoffel_offdiag`,
  `errata4_vti_qP_polarization_repair`, `errata5_rh_positive_jumps_counterexample`.

## Source correspondence
- `sections/05-godunov_flux.tex`: `\label{3s::asump}`, `\label{star_minus_traction::ani}`.
- `sections/06-numerics_merged.tex`: `\label{benchmark02}`,
  `\label{subsection:TTI-2D-helio}`.

## Formalization Notes
- `arXiv:2403.02862v2`: longitudinal eigenvalue $\lambda + 2\mu$ vs $\lambda + \mu$ and benchmark
  modulus $\lambda = 6.23 \times 10^{-6}$ (`02-gennotation.tex:372`, `06-numerics_merged.tex:192`);
  transposed VTI off-diagonal entries (`02-gennotation.tex:399-400`); meridian $\mathrm{qP}$
  polarization radicands and missing square in denominator (`06-numerics_merged.tex:491-498`);
  reversed strict inequalities in `\label{3s::asump_rep}` (`05-godunov_flux.tex:195`) and repeated
  $c_{q\mathrm{S}1}^+$ (omitting $c_{q\mathrm{S}2}^+$ and printing $c_{q\mathrm{S}}^+$) in the
  right-cell Rankine–Hugoniot jump system `\label{ran_hug_jump_ani_strain}`
  (`05-godunov_flux.tex:363-367`).
-/

public section

namespace Papers.arxiv_2403_02862

open Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Tilted Transverse Isotropy and Rotated Fourth-Order Stiffness -/

/-- Two-dimensional $(x, z)$-plane symmetry-axis tilt matrix $R(\theta)$ by angle $\theta$. -/
noncomputable def ttiTiltMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos θ, 0, Real.sin θ], ![0, 1, 0], ![-Real.sin θ, 0, Real.cos θ]]

theorem ttiTiltMatrix_def (θ : ℝ) :
    ttiTiltMatrix θ =
      Matrix.of ![![Real.cos θ, 0, Real.sin θ], ![0, 1, 0], ![-Real.sin θ, 0, Real.cos θ]] := by
  rfl

/-- Special orthogonality $R(\theta) R(\theta)^t = R(\theta)^t R(\theta) = \mathbb{Id}$ and
$\det R(\theta) = 1$ of `ttiTiltMatrix θ`. -/
theorem ttiTiltMatrix_orthogonal (θ : ℝ) :
    ttiTiltMatrix θ * (ttiTiltMatrix θ)ᵀ = 1 ∧ (ttiTiltMatrix θ)ᵀ * ttiTiltMatrix θ = 1 ∧
      (ttiTiltMatrix θ).det = 1 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ttiTiltMatrix_def,
        Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Fin.reduceEq, ↓reduceIte]
      <;> first | ring1 | linear_combination hcs
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ttiTiltMatrix_def,
        Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Fin.reduceEq, ↓reduceIte]
      <;> first | ring1 | linear_combination hcs
  · simp only [ttiTiltMatrix_def, det_fin_three, of_apply, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons]
    linear_combination hcs

private theorem sum_comm_2_4 (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ a, ∑ b, ∑ p, ∑ q, ∑ r, ∑ s, f a b p q r s) =
      ∑ p, ∑ q, ∑ r, ∑ s, ∑ a, ∑ b, f a b p q r s := by
  have h1 : ∀ g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∑ b, ∑ p, ∑ q, ∑ r, ∑ s, g b p q r s) = ∑ p, ∑ q, ∑ r, ∑ s, ∑ b, g b p q r s := fun g ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact (Finset.sum_congr rfl fun a _ ↦ h1 (f a)).trans (h1 _)

/-- Equivariance of fourth-order tensor action under `Elasticity.rotateFourthOrderTensor`:
$(\mathbf{C}_R \mathbf{E}) = R (\mathbf{C} (R^t \mathbf{E} R)) R^t$. -/
theorem applyMatrix_rotateFourthOrderTensor (R : Matrix (Fin 3) (Fin 3) ℝ)
    (C : FourthOrderTensor (Fin 3)) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    applyMatrix (rotateFourthOrderTensor R C) E = R * applyMatrix C (Rᵀ * E * R) * Rᵀ := by
  set E' : Matrix (Fin 3) (Fin 3) ℝ := Rᵀ * E * R
  have hpull : ∀ r s : Fin 3, E' r s = ∑ k : Fin 3, ∑ l : Fin 3, R k r * R l s * E k l :=
    fun r s ↦ by dsimp [E']; simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]; ring
  ext i j; rw [applyMatrix_apply]
  calc (∑ k : Fin 3, ∑ l : Fin 3, rotateFourthOrderTensor R C i j k l * E k l)
      = ∑ k, ∑ l, ∑ p, ∑ q, ∑ r, ∑ s, (R i p * R j q * C p q r s) * (R k r * R l s * E k l) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [rotateFourthOrderTensor_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ p, ∑ q, ∑ r, ∑ s, (R i p * R j q * C p q r s) * E' r s := by
        rw [sum_comm_2_4]; simp only [← Finset.mul_sum, ← hpull]
    _ = (R * applyMatrix C E' * Rᵀ) i j := by
        simp only [Matrix.mul_apply, transpose_apply, applyMatrix_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Preservation of Hooke symmetry (`IsHookeTensor`) and strict positive definiteness
(`IsHookePosDef`) under fourth-order rotation by any orthogonal matrix $R R^t = \mathbb{Id}$. -/
theorem isHookePosDef_rotateFourthOrderTensor {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * Rᵀ = 1)
    {C : FourthOrderTensor (Fin 3)} (hC : IsHookePosDef C) :
    IsHookeTensor (rotateFourthOrderTensor R C) ∧ IsHookePosDef (rotateFourthOrderTensor R C) := by
  obtain ⟨hC_sym, hC_pos⟩ := isHookePosDef_def C ▸ hC
  have hsym : IsHookeTensor (rotateFourthOrderTensor R C) :=
    isHookeTensor_rotateFourthOrderTensor R hC_sym
  refine ⟨hsym, (isHookePosDef_def _).mpr ⟨hsym, fun E hEsym hEne ↦ ?_⟩⟩
  let E' : Matrix (Fin 3) (Fin 3) ℝ := Rᵀ * E * R
  have hE'sym : E'.IsSymm := by
    dsimp only [E']
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hEsym.eq, Matrix.mul_assoc]
  have hE'ne : E' ≠ 0 := fun h0 ↦ hEne <| by
    calc E = 1 * E * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (R * Rᵀ) * E * (R * Rᵀ) := by rw [hR]
      _ = R * E' * Rᵀ := by dsimp only [E']; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hinner : ⟪applyMatrix (rotateFourthOrderTensor R C) E, E⟫_ℝ = ⟪applyMatrix C E', E'⟫_ℝ := by
    rw [applyMatrix_rotateFourthOrderTensor, ← matContract_real_eq_frobenius,
      matContract_eq_trace_transpose_mul, ← matContract_real_eq_frobenius,
      matContract_eq_trace_transpose_mul]
    have htr : (R * applyMatrix C E' * Rᵀ)ᵀ * E = R * ((applyMatrix C E')ᵀ * (Rᵀ * E)) := by
      rw [transpose_mul, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [htr, Matrix.trace_mul_comm R]; dsimp only [E']; simp only [Matrix.mul_assoc]
  rw [hinner]; exact hC_pos E' hE'sym hE'ne

/-- Exact Kelvin–Christoffel covariance under fourth-order tensor rotation:
$\boldsymbol{\Gamma}(\mathbf{C}_R)(\boldsymbol{\nu}) =
R \, \boldsymbol{\Gamma}(\mathbf{C})(R^t \boldsymbol{\nu}) \, R^t$. -/
theorem kelvinChristoffel_rotateFourthOrderTensor (R : Matrix (Fin 3) (Fin 3) ℝ)
    (C : FourthOrderTensor (Fin 3)) (ν : Fin 3 → ℝ) :
    kelvinChristoffel (rotateFourthOrderTensor R C) ν =
      R * kelvinChristoffel C (Rᵀ *ᵥ ν) * Rᵀ := by
  set ν' : Fin 3 → ℝ := Rᵀ *ᵥ ν
  have htv : ∀ p : Fin 3, (∑ i : Fin 3, R i p * ν i) = ν' p := fun p ↦ by
    dsimp [ν']; simp [mulVec, dotProduct, transpose_apply]
  ext j k; rw [kelvinChristoffel_apply]
  calc (∑ i : Fin 3, ∑ l : Fin 3, ν i * rotateFourthOrderTensor R C i j k l * ν l)
      = ∑ i, ∑ l, ∑ p, ∑ q, ∑ r, ∑ s,
          (R j q * R k r * C p q r s) * ((R i p * ν i) * (R l s * ν l)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [rotateFourthOrderTensor_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ p, ∑ q, ∑ r, ∑ s, (R j q * R k r * C p q r s) * (ν' p * ν' s) := by
        rw [sum_comm_2_4]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
            simp only [← Finset.mul_sum, ← Finset.sum_mul, htv]
    _ = (R * kelvinChristoffel C ν' * Rᵀ) j k := by
        simp only [Matrix.mul_apply, transpose_apply, kelvinChristoffel_apply, Finset.mul_sum,
          Finset.sum_mul]
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Rotated tilted transverse isotropic (TTI) fourth-order stiffness tensor obtained from Thomsen
parameters $(\lambda^{\mathrm{TI}}, \mu^{\mathrm{TI}}, \epsilon, \delta, \gamma)$ tilted by angle
$\theta$ in the $(x, z)$-plane. -/
noncomputable def ttiFromThomsen (lamTI muTI eps delta gamma θ : ℝ) : FourthOrderTensor (Fin 3) :=
  rotateFourthOrderTensor (ttiTiltMatrix θ) (vtiFromThomsen lamTI muTI eps delta gamma)

theorem ttiFromThomsen_def (lamTI muTI eps delta gamma θ : ℝ) :
    ttiFromThomsen lamTI muTI eps delta gamma θ =
      rotateFourthOrderTensor (ttiTiltMatrix θ) (vtiFromThomsen lamTI muTI eps delta gamma) := by
  rfl

/-! ### 2. First-Order Absorbing Boundary Condition -/

/-- Isotropic first-order absorbing boundary operator $\mathcal{Z}(\boldsymbol{\nu}) =
\rho(c_{\mathrm{P}}(\boldsymbol{\nu}\otimes\boldsymbol{\nu}) + c_{\mathrm{S}}(\mathbb{Id} -
\boldsymbol{\nu}\otimes\boldsymbol{\nu}))$. -/
def isoAbsorbingBC (ρ cp cs : ℝ) (ν : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ρ • (cp • vecMulVec ν ν + cs • (1 - vecMulVec ν ν))

theorem isoAbsorbingBC_def (ρ cp cs : ℝ) (ν : Fin 3 → ℝ) :
    isoAbsorbingBC ρ cp cs ν = ρ • (cp • vecMulVec ν ν + cs • (1 - vecMulVec ν ν)) := by rfl

/-- Exact equality of `isoAbsorbingBC` with `godunovMatIso` and its Lamé square-root form. -/
theorem isoAbsorbingBC_identities {lam mu ρ cp cs : ℝ} (hρ : 0 ≤ ρ) (hcp : 0 ≤ cp) (hcs : 0 ≤ cs)
    (hcp_eq : lam + 2 * mu = ρ * cp ^ 2) (hcs_eq : mu = ρ * cs ^ 2) (ν : Fin 3 → ℝ) :
    isoAbsorbingBC ρ cp cs ν = godunovMatIso ρ cp cs ν ∧
      isoAbsorbingBC ρ cp cs ν = Real.sqrt ((lam + 2 * mu) * ρ) • vecMulVec ν ν +
        Real.sqrt (mu * ρ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - vecMulVec ν ν) := by
  refine ⟨by ext i j; simp only [isoAbsorbingBC_def, godunovMatIso_def, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring, ?_⟩
  rw [hcp_eq, show ρ * cp ^ 2 * ρ = (ρ * cp) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hρ hcp),
    hcs_eq, show ρ * cs ^ 2 * ρ = (ρ * cs) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hρ hcs),
    isoAbsorbingBC_def]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- Positive definiteness of `isoAbsorbingBC` on unit normals when $\rho, c_{\mathrm{P}},
c_{\mathrm{S}} > 0$. -/
theorem posDef_isoAbsorbingBC {ρ cp cs : ℝ} (hρ : 0 < ρ) (hcp : 0 < cp) (hcs : 0 < cs)
    {ν : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1) : (isoAbsorbingBC ρ cp cs ν).PosDef := by
  have heq : isoAbsorbingBC ρ cp cs ν = godunovMatIso ρ cp cs ν := by
    ext i j; simp only [isoAbsorbingBC_def, godunovMatIso_def, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, smul_eq_mul]; ring
  rw [heq]; exact posDef_godunovMatIso hρ hcp hcs hν

/-- Exact zero absorbing boundary residual for normally incident $\mathrm{P}$- and
$\mathrm{S}$-planewaves and their superpositions. -/
theorem absorbingBC_residual_combined {lam mu ρ cp cs : ℝ} {ν dPerp : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1)
    (hdPerp : dPerp ⬝ᵥ dPerp = 1) (horth : ν ⬝ᵥ dPerp = 0) (hcp_eq : lam + 2 * mu = ρ * cp ^ 2)
    (hcs_eq : mu = ρ * cs ^ 2) (hcp : cp ≠ 0) (hcs : cs ≠ 0) (A₀ B₀ : ℂ) (ω : ℝ) (x : Space3) :
    pwStress (isoStiffnessTensor lam mu) (isoPlaneWaveP A₀ ν ω cp + isoPlaneWaveS B₀ dPerp ν ω cs)
        x *ᵥ (fun j ↦ (ν j : ℂ)) -
      (Complex.I * (ω : ℂ)) • ((isoAbsorbingBC ρ cp cs ν).map Complex.ofReal *ᵥ
        (isoPlaneWaveP A₀ ν ω cp x + isoPlaneWaveS B₀ dPerp ν ω cs x)) = 0 := by
  have heq : isoAbsorbingBC ρ cp cs ν = godunovMatIso ρ cp cs ν := by
    ext i j; simp only [isoAbsorbingBC_def, godunovMatIso_def, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, smul_eq_mul]; ring
  have hgod := tauUGodunovUnit_matches_combined_isoPlaneWaves hν hdPerp horth hcp_eq hcs_eq hcp
    hcs A₀ B₀ ω x
  rw [tauUGodunovUnit_def, tauUGodunovScaled_def, Complex.ofReal_one, mul_one, neg_smul,
    neg_mulVec, neg_inj, ← heq] at hgod
  rw [← smul_mulVec, ← hgod, sub_self]

/-! ### 3. Right-Side Rankine–Hugoniot Positive-Speed Jump Elimination -/

private theorem fluxMatB_neg_jump {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) (ν : Fin 3 → K) (c : K) {u v : FluxIdx → K}
    (h : fluxMatB rho C ν *ᵥ (u - v) = c • (u - v)) :
    fluxMatB rho C (-ν) *ᵥ (v - u) = (-c) • (v - u) := by
  rw [fluxMatB_neg, show v - u = -(u - v) by abel, neg_mulVec, mulVec_neg, neg_neg, h, neg_smul,
    smul_neg, neg_neg]

/-- Repaired right-cell ($K^+$, outward normal $\boldsymbol{\nu}^+ = -\boldsymbol{\nu}$)
Rankine–Hugoniot elimination: when the three jumps across positive wave speeds
$(c_{q\mathrm{S}2}, c_{q\mathrm{S}1}, c_{q\mathrm{P}})$ along $\boldsymbol{\nu}$ satisfy
$\mathfrak{B}(\boldsymbol{\nu})(\mathbf{q}^{b+} - \mathbf{q}^{\star+}) =
c_{q\mathrm{S}2}(\mathbf{q}^{b+} - \mathbf{q}^{\star+})$,
$\mathfrak{B}(\boldsymbol{\nu})(\mathbf{q}^{a+} - \mathbf{q}^{b+}) =
c_{q\mathrm{S}1}(\mathbf{q}^{a+} - \mathbf{q}^{b+})$, and
$\mathfrak{B}(\boldsymbol{\nu})(\mathbf{q}^+ - \mathbf{q}^{a+}) =
c_{q\mathrm{P}}(\mathbf{q}^+ - \mathbf{q}^{a+})$, both the cubic annihilation identity on
$\mathfrak{B}(-\boldsymbol{\nu})$ and the outward- and common-normal right-cell traction–velocity
jump relations hold. -/
theorem rh_right_jumps_traction_jump {K : Type*} [Field K] [Invertible (2 : K)] {rho : K}
    (hrho : rho ≠ 0) {C : FourthOrderGen K} (hC : IsElasticSymm C) (ν : Fin 3 → K)
    {cp cs1 cs2 : K} (hp1 : waveElemSymm1 cp cs1 cs2 ≠ 0)
    (hD : IsUnit (rho⁻¹ • kelvinChristoffel C ν + waveElemSymm2 cp cs1 cs2 • 1))
    {εp εstar : Matrix (Fin 3) (Fin 3) K} (hεp : εp.IsSymm) (hεstar : εstar.IsSymm)
    {vp vstar : Fin 3 → K} {qa qb : FluxIdx → K}
    (hcs2 : fluxMatB rho C ν *ᵥ (qb - elasticStateVec rho εstar vstar) =
      cs2 • (qb - elasticStateVec rho εstar vstar))
    (hcs1 : fluxMatB rho C ν *ᵥ (qa - qb) = cs1 • (qa - qb))
    (hcp : fluxMatB rho C ν *ᵥ (elasticStateVec rho εp vp - qa) =
      cp • (elasticStateVec rho εp vp - qa)) :
    ((fluxMatB rho C (-ν)) ^ 3 + waveElemSymm1 cp cs1 cs2 • (fluxMatB rho C (-ν)) ^ 2 +
        waveElemSymm2 cp cs1 cs2 • fluxMatB rho C (-ν) + waveElemSymm3 cp cs1 cs2 • 1) *ᵥ
      (elasticStateVec rho εstar vstar - elasticStateVec rho εp vp) = 0 ∧
    tensorAct C εstar *ᵥ (-ν) - tensorAct C εp *ᵥ (-ν) =
      godunovMatAniso rho C (-ν) cp cs1 cs2 *ᵥ (vstar - vp) ∧
    tensorAct C εstar *ᵥ ν - tensorAct C εp *ᵥ ν =
      -(godunovMatAniso rho C ν cp cs1 cs2 *ᵥ (vstar - vp)) := by
  have hcub := rh_step2a_cubic_of_jumps (fluxMatB_neg_jump rho C ν cp hcp)
    (fluxMatB_neg_jump rho C ν cs1 hcs1) (fluxMatB_neg_jump rho C ν cs2 hcs2)
  exact ⟨hcub, rh_step2b_traction_jump_right hrho hC ν hp1 hD hεp hεstar hcub⟩

/-! ### 4. Concrete Three-Distinct-Speed VTI Witness and Anisotropic Superposition Instance -/

/-- Concrete 3D VTI stiffness tensor ($C_{11}=14, C_{13}=1, C_{33}=4, C_{44}=4, C_{66}=3$). -/
def vtiObliqueStiffnessTensor : FourthOrderTensor (Fin 3) := vtiStiffnessTensor 14 1 4 4 3

theorem vtiObliqueStiffnessTensor_def :
    vtiObliqueStiffnessTensor = vtiStiffnessTensor 14 1 4 4 3 := by rfl

/-- Oblique unit propagation vector $\boldsymbol{\nu} = (3/5, 0, 4/5)$. -/
noncomputable def vtiObliqueDir : Fin 3 → ℝ := ![3 / 5, 0, 4 / 5]

theorem vtiObliqueDir_def : vtiObliqueDir = ![3 / 5, 0, 4 / 5] := by rfl

/-- Intended-domain VTI example with positive Hooke energy, unit normal, rational squared speeds
$14/5 < 91/25 < 44/5$, strict three-speed separation, and orthogonal eigenvectors. -/
theorem vtiOblique_three_distinct_speeds :
    let d := vtiObliqueDir; let Γ := kelvinChristoffel vtiObliqueStiffnessTensor d
    (0 : ℝ) < 1 ∧ IsHookePosDef vtiObliqueStiffnessTensor ∧ d ⬝ᵥ d = 1 ∧
      vtiSVSpeedSq 14 1 4 4 1 d = 14 / 5 ∧ vtiSHSpeedSq 4 3 1 d = 91 / 25 ∧
      vtiQPSpeedSq 14 1 4 4 1 d = 44 / 5 ∧
      (0 < vtiSVSpeed 14 1 4 4 1 d ∧ vtiSVSpeed 14 1 4 4 1 d < vtiSHSpeed 4 3 1 d ∧
        vtiSHSpeed 4 3 1 d < vtiQPSpeed 14 1 4 4 1 d) ∧
      Γ *ᵥ ![-1, 0, 2] = (14 / 5 : ℝ) • (![-1, 0, 2] : Fin 3 → ℝ) ∧
      Γ *ᵥ ![0, 1, 0] = (91 / 25 : ℝ) • (![0, 1, 0] : Fin 3 → ℝ) ∧
      Γ *ᵥ ![2, 0, 1] = (44 / 5 : ℝ) • (![2, 0, 1] : Fin 3 → ℝ) := by
  intro d Γ
  have hdisc : Real.sqrt (vtiDiscriminant 14 1 4 4 d) = 6 := by
    rw [show vtiDiscriminant 14 1 4 4 d = 6 ^ 2 by
      norm_num [vtiDiscriminant_def, d, vtiObliqueDir_def], Real.sqrt_sq (by norm_num)]
  have hsv_sq : vtiSVSpeedSq 14 1 4 4 1 d = 14 / 5 := by
    rw [vtiSVSpeedSq_def, hdisc]; norm_num [d, vtiObliqueDir_def]
  have hsh_sq : vtiSHSpeedSq 4 3 1 d = 91 / 25 := by
    norm_num [vtiSHSpeedSq_def, d, vtiObliqueDir_def]
  have hqp_sq : vtiQPSpeedSq 14 1 4 4 1 d = 44 / 5 := by
    rw [vtiQPSpeedSq_def, hdisc]; norm_num [d, vtiObliqueDir_def]
  refine ⟨zero_lt_one,
    isHookePosDef_vtiStiffnessTensor (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by norm_num [d, vtiObliqueDir_def, dotProduct, Fin.sum_univ_three], hsv_sq, hsh_sq, hqp_sq,
    by rw [vtiSVSpeed_def, vtiSHSpeed_def, vtiQPSpeed_def, hsv_sq, hsh_sq, hqp_sq]
       exact ⟨Real.sqrt_pos.mpr (by norm_num), Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
         Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩, ?_, ?_, ?_⟩ <;>
    (dsimp [Γ, d]
     rw [vtiObliqueStiffnessTensor_def, kelvinChristoffel_vti_explicit, vtiObliqueDir_def]
     ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three])

/-- Concrete instantiation of `tauUGodunovUnit_matches_anisoPlaneWaves` and `posDef_godunovMatAniso`
on `vtiObliqueStiffnessTensor` at `vtiObliqueDir`, establishing joint non-vacuity of all hypotheses
on a three-distinct-speed anisotropic medium. -/
theorem vtiOblique_godunov_matches_anisoPlaneWaves (A : Fin 3 → ℂ) (ω : ℝ) (x : Space3) :
    let d := vtiObliqueDir
    let c : Fin 3 → ℝ :=
      ![vtiQPSpeed 14 1 4 4 1 d, vtiSHSpeed 4 3 1 d, vtiSVSpeed 14 1 4 4 1 d]
    let p : Fin 3 → Fin 3 → ℝ := ![![2, 0, 1], ![0, 1, 0], ![-1, 0, 2]]
    (godunovMatAniso 1 vtiObliqueStiffnessTensor d (c 0) (c 1) (c 2)).PosDef ∧
      tauUGodunovUnit ω (godunovMatAniso 1 vtiObliqueStiffnessTensor d (c 0) (c 1) (c 2)) *ᵥ
          ((∑ k : Fin 3, planeWave (A k) (fun i ↦ (p k i : ℂ)) d ω (c k)) x) =
        -(pwStress vtiObliqueStiffnessTensor
            (∑ k : Fin 3, planeWave (A k) (fun i ↦ (p k i : ℂ)) d ω (c k)) x *ᵥ
          (fun j ↦ (d j : ℂ))) := by
  dsimp only
  set c : Fin 3 → ℝ := ![vtiQPSpeed 14 1 4 4 1 vtiObliqueDir, vtiSHSpeed 4 3 1 vtiObliqueDir,
    vtiSVSpeed 14 1 4 4 1 vtiObliqueDir]
  set p : Fin 3 → Fin 3 → ℝ := ![![2, 0, 1], ![0, 1, 0], ![-1, 0, 2]]
  obtain ⟨_, hpd, hunit, hsv_sq, hsh_sq, hqp_sq, ⟨hsv_pos, hsv_sh, hsh_qp⟩,
    heig_sv, heig_sh, heig_qp⟩ := vtiOblique_three_distinct_speeds
  have hsh_pos : 0 < vtiSHSpeed 4 3 1 vtiObliqueDir := hsv_pos.trans hsv_sh
  have hqp_pos : 0 < vtiQPSpeed 14 1 4 4 1 vtiObliqueDir := hsh_pos.trans hsh_qp
  have hd_ne : vtiObliqueDir ≠ 0 := fun h0 ↦ by simp [h0] at hunit
  have hc0 : 0 < c 0 := hqp_pos; have hc1 : 0 < c 1 := hsh_pos; have hc2 : 0 < c 2 := hsv_pos
  have hc_ne : ∀ k : Fin 3, c k ≠ 0 := fun k ↦ by
    fin_cases k <;> [exact hc0.ne'; exact hc1.ne'; exact hc2.ne']
  have hp1 : 0 < waveElemSymm1 (c 0) (c 1) (c 2) := by rw [waveElemSymm1_def]; linarith
  have hp2 : 0 < waveElemSymm2 (c 0) (c 1) (c 2) := by rw [waveElemSymm2_def]; positivity
  have hD : IsUnit ((1 : ℝ)⁻¹ • kelvinChristoffel vtiObliqueStiffnessTensor vtiObliqueDir +
      waveElemSymm2 (c 0) (c 1) (c 2) • 1) :=
    (posDef_kelvinChristoffel_shift zero_lt_one hp2.le hpd hd_ne).isUnit
  have hp_eig : ∀ k : Fin 3, kelvinChristoffel vtiObliqueStiffnessTensor vtiObliqueDir *ᵥ p k =
      (1 * (c k) ^ 2) • p k := fun k ↦ by
    fin_cases k
    · change kelvinChristoffel vtiObliqueStiffnessTensor vtiObliqueDir *ᵥ ![2, 0, 1] =
        (1 * vtiQPSpeed 14 1 4 4 1 vtiObliqueDir ^ 2) • ![2, 0, 1]
      rw [one_mul, vtiQPSpeed_def, Real.sq_sqrt (by rw [hqp_sq]; norm_num), hqp_sq]; exact heig_qp
    · change kelvinChristoffel vtiObliqueStiffnessTensor vtiObliqueDir *ᵥ ![0, 1, 0] =
        (1 * vtiSHSpeed 4 3 1 vtiObliqueDir ^ 2) • ![0, 1, 0]
      rw [one_mul, vtiSHSpeed_def, Real.sq_sqrt (by rw [hsh_sq]; norm_num), hsh_sq]; exact heig_sh
    · change kelvinChristoffel vtiObliqueStiffnessTensor vtiObliqueDir *ᵥ ![-1, 0, 2] =
        (1 * vtiSVSpeed 14 1 4 4 1 vtiObliqueDir ^ 2) • ![-1, 0, 2]
      rw [one_mul, vtiSVSpeed_def, Real.sq_sqrt (by rw [hsv_sq]; norm_num), hsv_sq]; exact heig_sv
  have hHooke : IsHookeTensor vtiObliqueStiffnessTensor := (isHookePosDef_def _ ▸ hpd).1
  exact ⟨posDef_godunovMatAniso zero_lt_one hc0 hc1 hc2 hpd hd_ne,
    tauUGodunovUnit_matches_anisoPlaneWaves hHooke one_ne_zero hc_ne hp1.ne' hD hp_eig A ω x⟩

/-! ### 5. Source Discrepancy Counterexamples and Sharp Repairs -/

/-- Counterexample and repair for the longitudinal eigenvalue $\lambda + 2\mu$ (vs $\lambda + \mu$)
and benchmark modulus $\lambda = 6.23 \times 10^{-6}$ (vs $\lambda = 6.24 \times 10^{-6}$). -/
theorem errata1_iso_eigenvalue_and_benchmark_lame {ω : ℝ} (hω : ω ≠ 0) :
    let e₁ : Fin 3 → ℝ := ![1, 0, 0]; let d : Fin 3 → ℝ := ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]
    IsHookePosDef (isoStiffnessTensor 1 1) ∧ e₁ ⬝ᵥ e₁ = 1 ∧
      kelvinChristoffel (isoStiffnessTensor 1 1) e₁ *ᵥ e₁ = (3 : ℝ) • e₁ ∧
      kelvinChristoffel (isoStiffnessTensor 1 1) e₁ *ᵥ e₁ ≠ ((1 : ℝ) + 1) • e₁ ∧
      IsHookePosDef (isoStiffnessTensor 6.24e-6 1e-8) ∧
      IsHookePosDef (isoStiffnessTensor 6.23e-6 1e-8) ∧ d ⬝ᵥ d = 1 ∧
      (6.24e-6 : ℝ) + 1e-8 = 1 * (2.5e-3 : ℝ) ^ 2 ∧
      (6.24e-6 : ℝ) + 2 * 1e-8 ≠ 1 * (2.5e-3 : ℝ) ^ 2 ∧
      pwResidual (isoStiffnessTensor 6.24e-6 1e-8) 1 ω
        (isoPlaneWaveP (Real.sqrt 2 : ℂ) d ω 2.5e-3) 0 ≠ 0 ∧
      ((6.23e-6 : ℝ) + 2 * 1e-8 = 1 * (2.5e-3 : ℝ) ^ 2 ∧
        ∀ x : Space3, pwResidual (isoStiffnessTensor 6.23e-6 1e-8) 1 ω
          (isoPlaneWaveP (Real.sqrt 2 : ℂ) d ω 2.5e-3) x = 0) := by
  intro e₁ d; have he₁ : e₁ ⬝ᵥ e₁ = 1 := by norm_num [e₁, dotProduct, Fin.sum_univ_three]
  have heig₁ : kelvinChristoffel (isoStiffnessTensor 1 1) e₁ *ᵥ e₁ = (3 : ℝ) • e₁ := by
    rw [kelvinChristoffel_iso_mulVec_parallel 1 1 he₁]; norm_num
  have hne₁ : kelvinChristoffel (isoStiffnessTensor 1 1) e₁ *ᵥ e₁ ≠ ((1 : ℝ) + 1) • e₁ := by
    rw [heig₁]; intro hbad; have h0 := congr_fun hbad 0; norm_num [e₁] at h0
  have hd : d ⬝ᵥ d = 1 := by
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [d, one_div, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
      cons_val_two, tail_cons, head_cons, mul_zero, add_zero, hsq]; norm_num
  have hres_bad : pwResidual (isoStiffnessTensor 6.24e-6 1e-8) 1 ω
      (isoPlaneWaveP (Real.sqrt 2 : ℂ) d ω 2.5e-3) 0 ≠ 0 := by
    intro hzero; have h0 := congr_fun hzero 0
    rw [isoPlaneWaveP_def, (planeWave_eigenpair_identities
      (isHookeTensor_isoStiffnessTensor 6.24e-6 1e-8)
      (kelvinChristoffel_iso_mulVec_parallel 6.24e-6 1e-8 hd) 1 ω 2.5e-3 (Real.sqrt 2 : ℂ)
      0).1] at h0
    have hpw0 : planeWave (Real.sqrt 2 : ℂ) (fun i ↦ (d i : ℂ)) d ω 2.5e-3 0 0 = 1 := by
      have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [planeWave_apply, show spatialPhase d 0 = 0 by simp [spatialPhase_def],
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, d, cons_val_zero,
        Complex.ofReal_div, Complex.ofReal_one]
      field_simp [hs2]
    simp only [Pi.smul_apply, Pi.zero_apply, hpw0, smul_eq_mul, mul_one, Complex.ofReal_eq_zero]
      at h0
    linarith [h0, sq_pos_of_ne_zero hω, show (ω / 2.5e-3) ^ 2 * (6.24e-6 + 2 * 1e-8) - ω ^ 2 =
      (4 / 2500 : ℝ) * ω ^ 2 by ring]
  exact ⟨isHookePosDef_isoStiffnessTensor zero_lt_one (by norm_num), he₁, heig₁, hne₁,
    isHookePosDef_isoStiffnessTensor (by norm_num) (by norm_num),
    isHookePosDef_isoStiffnessTensor (by norm_num) (by norm_num), hd, by norm_num, by norm_num,
    hres_bad, by norm_num, fun x ↦
      (elastodynamicResidual_isoPlaneWaveP hd (by norm_num) (by norm_num) _ ω x).2.1⟩

/-- Counterexample refuting the transposed $(1, 2)$ and $(2, 3)$ entries of the displayed VTI
Kelvin–Christoffel matrix on `vtiObliqueStiffnessTensor` at unit normal $(3/13, 4/13, 12/13)$. -/
theorem errata2_vti_kelvinChristoffel_offdiag :
    let ν : Fin 3 → ℝ := ![3 / 13, 4 / 13, 12 / 13]
    IsHookePosDef vtiObliqueStiffnessTensor ∧ ν ⬝ᵥ ν = 1 ∧
      kelvinChristoffel vtiObliqueStiffnessTensor ν 0 1 = (14 - 3) * ν 0 * ν 1 ∧
      kelvinChristoffel vtiObliqueStiffnessTensor ν 0 1 ≠ (1 + 4) * ν 1 * ν 2 ∧
      kelvinChristoffel vtiObliqueStiffnessTensor ν 1 2 = (1 + 4) * ν 1 * ν 2 ∧
      kelvinChristoffel vtiObliqueStiffnessTensor ν 1 2 ≠ (14 - 3) * ν 0 * ν 1 := by
  intro ν; refine ⟨vtiOblique_three_distinct_speeds.2.1,
    by norm_num [ν, dotProduct, Fin.sum_univ_three], ?_, ?_, ?_, ?_⟩ <;>
    (rw [vtiObliqueStiffnessTensor_def, kelvinChristoffel_vti_explicit]; norm_num [ν])

/-- Counterexample and sharp repair for the VTI $\mathrm{qP}$ polarization radicands, the missing
square and reversed sign in the normalization denominator, and exact PDE satisfaction on
`vtiObliqueStiffnessTensor` ($\rho = 1$) at `vtiObliqueDir = (3/5, 0, 4/5)`. -/
theorem errata4_vti_qP_polarization_repair (A₀ : ℂ) (ω : ℝ) (x : Space3) :
    let d := vtiObliqueDir; let A := 14 * d 0 ^ 2 + 4 * d 2 ^ 2
    let D := 4 * d 0 ^ 2 + 4 * d 2 ^ 2; let p := vtiQPPol 14 1 4 4 1 d
    IsHookePosDef vtiObliqueStiffnessTensor ∧ d ⬝ᵥ d = 1 ∧
      D - 1 * vtiQPSpeedSq 14 1 4 4 1 d < 0 ∧ A - 1 * vtiQPSpeedSq 14 1 4 4 1 d < 0 ∧
      (A + D) - 2 * 1 * vtiQPSpeed 14 1 4 4 1 d ≠
        2 * 1 * vtiQPSpeedSq 14 1 4 4 1 d - (A + D) ∧
      p ⬝ᵥ p = 1 ∧
      kelvinChristoffel vtiObliqueStiffnessTensor d *ᵥ p =
        (1 * vtiQPSpeedSq 14 1 4 4 1 d) • p ∧
      pwResidual vtiObliqueStiffnessTensor 1 ω
        (planeWave A₀ (fun i ↦ (p i : ℂ)) d ω (vtiQPSpeed 14 1 4 4 1 d)) x = 0 := by
  intro d A D p; obtain ⟨_, hpd, hunit, _, _, hqp_sq, _⟩ := vtiOblique_three_distinct_speeds
  have hDneg : D - 1 * vtiQPSpeedSq 14 1 4 4 1 d < 0 := by
    dsimp [D, d]; rw [hqp_sq]; norm_num [vtiObliqueDir_def]
  have hAneg : A - 1 * vtiQPSpeedSq 14 1 4 4 1 d < 0 := by
    dsimp [A, d]; rw [hqp_sq]; norm_num [vtiObliqueDir_def]
  have hden_ne : (A + D) - 2 * 1 * vtiQPSpeed 14 1 4 4 1 d ≠
      2 * 1 * vtiQPSpeedSq 14 1 4 4 1 d - (A + D) := by
    intro hbad
    have hAD : A + D = 58 / 5 := by dsimp [A, D, d]; norm_num [vtiObliqueDir_def]
    rw [hAD, vtiQPSpeed_def, hqp_sq] at hbad
    have hsqrt : Real.sqrt (44 / 5) = 14 / 5 := by linarith
    have hsq := congrArg (· ^ 2) hsqrt
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hqp_pos : 0 < vtiQPSpeedSq 14 1 4 4 1 d := by dsimp [d]; rw [hqp_sq]; norm_num
  obtain ⟨hp_unit, hp_eig, hp_pde⟩ := elastodynamicResidual_vti_qP (c66 := 3)
    (by norm_num [d, vtiObliqueDir_def]) zero_lt_one (by norm_num [d, vtiObliqueDir_def])
    hqp_pos A₀ ω x
  exact ⟨hpd, hunit, hDneg, hAneg, hden_ne, hp_unit,
    by rwa [vtiObliqueStiffnessTensor_def], by rwa [vtiObliqueStiffnessTensor_def]⟩

private theorem no_repeated_cs1_jumps {B : Matrix FluxIdx FluxIdx ℝ} {cs1 c3 : ℝ}
    {q qstar qb qa : FluxIdx → ℝ} (hqstar : qstar = 0)
    (h1 : B *ᵥ (qb - qstar) = cs1 • (qb - qstar))
    (h2 : B *ᵥ (qb - qa) = cs1 • (qb - qa))
    (h3 : B *ᵥ (qa - q) = c3 • (qa - q)) :
    B *ᵥ (B *ᵥ q - c3 • q) = cs1 • (B *ᵥ q - c3 • q) := by
  rw [hqstar, sub_zero] at h1
  have hqa : B *ᵥ qa = cs1 • qa := by
    have hsub : B *ᵥ (qb - (qb - qa)) = cs1 • qb - cs1 • (qb - qa) := by
      rw [mulVec_sub, h1, h2]
    simpa [sub_sub_cancel, smul_sub] using hsub
  have hdiff : B *ᵥ q - c3 • q = (cs1 - c3) • qa := by
    have hsub : B *ᵥ (qa - (qa - q)) = cs1 • qa - c3 • (qa - q) := by
      rw [mulVec_sub, hqa, h3]
    ext a
    have ha := congr_fun hsub a
    simp only [sub_sub_cancel, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
    linarith
  rw [hdiff, mulVec_smul, hqa, smul_comm]

/-- Counterexample on `vtiObliqueStiffnessTensor` ($\rho = 1$) at `vtiObliqueDir = (3/5, 0, 4/5)`
confirming the descending squared-speed ordering $\rho c_{q\mathrm{S}2}^2 < \rho c_{q\mathrm{S}1}^2
< \rho c_{q\mathrm{P}}^2$ (refuting the reversed `<` signs) and proving that while the repaired
$(c_{q\mathrm{S}2}, c_{q\mathrm{S}1}, c_{q\mathrm{P}})$ right-cell jump system admits intermediate
states $(\mathbf{q}^{b+}, \mathbf{q}^{a+})$ for the physical $+c_{q\mathrm{S}2}$ eigenstate
$\mathbf{q}^+$, the printed jump system with repeated $c_{q\mathrm{S}1}$ admits no intermediate
states $(\mathbf{q}^{b+}, \mathbf{q}^{a+})$ (both for $c_{q\mathrm{P}}$ on $\mathbf{q}^+$ and for
every scalar speed $c_3 \in \mathbb{R}$ on the physical superposition $\mathbf{q}^+ +
\mathbf{q}^+_{\mathrm{qP}}$). -/
theorem errata5_rh_positive_jumps_counterexample :
    let d := vtiObliqueDir
    let cs2 := vtiSVSpeed 14 1 4 4 1 d
    let cs1 := vtiSHSpeed 4 3 1 d
    let cp := vtiQPSpeed 14 1 4 4 1 d
    let B := fluxMatB 1 vtiObliqueStiffnessTensor d
    let εp : Matrix (Fin 3) (Fin 3) ℝ := -(cs2⁻¹ • symOuterProd d ![-1, 0, 2])
    let εpP : Matrix (Fin 3) (Fin 3) ℝ := -(cp⁻¹ • symOuterProd d ![2, 0, 1])
    let qp : FluxIdx → ℝ := elasticStateVec 1 εp ![-1, 0, 2]
    let qpP : FluxIdx → ℝ := elasticStateVec 1 εpP ![2, 0, 1]
    let qstar : FluxIdx → ℝ := elasticStateVec 1 0 0
    IsHookePosDef vtiObliqueStiffnessTensor ∧ d ⬝ᵥ d = 1 ∧
      (1 * cs2 ^ 2 < 1 * cs1 ^ 2 ∧ 1 * cs1 ^ 2 < 1 * cp ^ 2 ∧
        ¬ (1 * cp ^ 2 < 1 * cs1 ^ 2 ∧ 1 * cs1 ^ 2 < 1 * cs2 ^ 2)) ∧
      εp.IsSymm ∧ B *ᵥ qp = cs2 • qp ∧
      (∃ qb qa : FluxIdx → ℝ,
        B *ᵥ (qb - qstar) = cs2 • (qb - qstar) ∧
        B *ᵥ (qa - qb) = cs1 • (qa - qb) ∧
        B *ᵥ (qp - qa) = cp • (qp - qa)) ∧
      (¬ ∃ qb qa : FluxIdx → ℝ,
        B *ᵥ (qb - qstar) = cs1 • (qb - qstar) ∧
        B *ᵥ (qb - qa) = cs1 • (qb - qa) ∧
        B *ᵥ (qa - qp) = cp • (qa - qp)) ∧
      (∀ c3 : ℝ, ¬ ∃ qb qa : FluxIdx → ℝ,
        B *ᵥ (qb - qstar) = cs1 • (qb - qstar) ∧
        B *ᵥ (qb - qa) = cs1 • (qb - qa) ∧
        B *ᵥ (qa - (qp + qpP)) = c3 • (qa - (qp + qpP))) := by
  intro d cs2 cs1 cp B εp εpP qp qpP qstar
  obtain ⟨_, hpd, hunit, hsv_sq, hsh_sq, hqp_sq, ⟨hsv_pos, hsv_sh, hsh_qp⟩,
    heig_sv, _, heig_qp⟩ := vtiOblique_three_distinct_speeds
  have hcp_pos : 0 < cp := (hsv_pos.trans hsv_sh).trans hsh_qp
  have hcs2_sq : 1 * cs2 ^ 2 = 14 / 5 := by
    dsimp [cs2, d]; rw [one_mul, vtiSVSpeed_def, Real.sq_sqrt (by rw [hsv_sq]; norm_num), hsv_sq]
  have hcs1_sq : 1 * cs1 ^ 2 = 91 / 25 := by
    dsimp [cs1, d]; rw [one_mul, vtiSHSpeed_def, Real.sq_sqrt (by rw [hsh_sq]; norm_num), hsh_sq]
  have hcp_sq : 1 * cp ^ 2 = 44 / 5 := by
    dsimp [cp, d]; rw [one_mul, vtiQPSpeed_def, Real.sq_sqrt (by rw [hqp_sq]; norm_num), hqp_sq]
  have hsymC : IsElasticSymm vtiObliqueStiffnessTensor :=
    isElasticSymm_real_iff.mpr (isHookePosDef_def _ ▸ hpd).1
  have hqstar : qstar = 0 := by ext (J | i) <;> simp [qstar, elasticStateVec_def]
  have hqp_eq : qp = Sum.elim (-(1 * cs2)⁻¹ • ((voigtMatA d)ᵀ *ᵥ ![-1, 0, 2])) ![-1, 0, 2] := by
    ext (J | i)
    · simp [qp, εp, elasticStateVec_def, voigtMatA_transpose_mulVec]
    · simp [qp, elasticStateVec_def]
  have hqpP_eq : qpP = Sum.elim (-(1 * cp)⁻¹ • ((voigtMatA d)ᵀ *ᵥ ![2, 0, 1])) ![2, 0, 1] := by
    ext (J | i)
    · simp [qpP, εpP, elasticStateVec_def, voigtMatA_transpose_mulVec]
    · simp [qpP, elasticStateVec_def]
  have hB_qp : B *ᵥ qp = cs2 • qp := by
    rw [hqp_eq]
    exact (fluxMatB_mulVec_eq_smul_iff one_ne_zero hsymC d hsv_pos.ne' _ _).mpr
      ⟨rfl, by rw [hcs2_sq]; exact heig_sv⟩
  have hB_qpP : B *ᵥ qpP = cp • qpP := by
    rw [hqpP_eq]
    exact (fluxMatB_mulVec_eq_smul_iff one_ne_zero hsymC d hcp_pos.ne' _ _).mpr
      ⟨rfl, by rw [hcp_sq]; exact heig_qp⟩
  refine ⟨hpd, hunit, ⟨by linarith, by linarith, fun hbad ↦ by linarith [hbad.1]⟩,
    ((isSymm_symOuterProd d ![-1, 0, 2]).smul cs2⁻¹).neg, hB_qp,
    ⟨qp, qp, by rw [hqstar, sub_zero]; exact hB_qp, by simp, by simp⟩, ?_, ?_⟩
  · rintro ⟨qb, qa, h1, h2, h3⟩
    have hann := no_repeated_cs1_jumps hqstar h1 h2 h3
    rw [hB_qp, ← sub_smul, mulVec_smul, hB_qp, smul_smul, smul_smul] at hann
    have hi := congr_fun hann (Sum.inr 2)
    simp only [qp, elasticStateVec_inr, Pi.smul_apply, smul_eq_mul, one_mul, cons_val_two,
      head_cons, tail_cons] at hi
    nlinarith [hsv_sh, hsh_qp]
  · intro c3
    rintro ⟨qb, qa, h1, h2, h3⟩
    have hann := no_repeated_cs1_jumps hqstar h1 h2 h3
    have hcomb : B *ᵥ (qp + qpP) - c3 • (qp + qpP) = (cs2 - c3) • qp + (cp - c3) • qpP := by
      rw [mulVec_add, hB_qp, hB_qpP, smul_add]
      ext a; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomb, mulVec_add, mulVec_smul, mulVec_smul, hB_qp, hB_qpP, smul_add, smul_smul,
      smul_smul, smul_smul, smul_smul] at hann
    have h0 := congr_fun hann (Sum.inr 0)
    have h2' := congr_fun hann (Sum.inr 2)
    simp only [qp, qpP, elasticStateVec_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
      cons_val_zero, cons_val_two, head_cons, tail_cons] at h0 h2'
    have hc3_cs2 : c3 = cs2 := by
      have hk : (cs2 - c3) * (cs2 - cs1) = 0 := by linarith
      rcases mul_eq_zero.mp hk with h | h <;> linarith [hsv_sh]
    have hc3_cp : c3 = cp := by
      have hk : (cp - c3) * (cp - cs1) = 0 := by linarith
      rcases mul_eq_zero.mp hk with h | h <;> linarith [hsh_qp]
    linarith [hsv_sh, hsh_qp]

end Papers.arxiv_2403_02862
