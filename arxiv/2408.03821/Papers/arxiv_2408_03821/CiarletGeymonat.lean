module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.IncompressibleKinematics
public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Compressible Neo-Hooke-Ciarlet-Geymonat Energy and Biot Stress-Stretch Relation

Formalization of the compressible Neo-Hooke-Ciarlet-Geymonat hyperelastic model, its normalized
one-parameter energy density, first Piola-Kirchhoff and Biot stress tensors, principal Biot stress
map and Jacobian matrix, critical radial stretch $\lambda^*(M)$, failure of global diffeomorphic
invertibility of the Biot stress-stretch relation, and leading principal minor analysis
establishing failure of monotonicity.

## Main declarations

- Volumetric & stored-energy potentials: `Papers.«arxiv-2408.03821».hCG`,
  `Papers.«arxiv-2408.03821».hCGNormalized`, `Papers.«arxiv-2408.03821».hCGNormalized_eq_div`,
  `Papers.«arxiv-2408.03821».hasDerivAt_hCGNormalized`,
  `Papers.«arxiv-2408.03821».deriv_hCGNormalized`,
  `Papers.«arxiv-2408.03821».strictConvexOn_hCGNormalized`,
  `Papers.«arxiv-2408.03821».convexOn_hCGNormalized`, `Papers.«arxiv-2408.03821».cgEnergy`,
  `Papers.«arxiv-2408.03821».cgPrincipalEnergy`,
  `Papers.«arxiv-2408.03821».cgEnergy_eq_cgPrincipalEnergy_of_pos`.
- Stress tensors & principal Biot stresses: `Papers.«arxiv-2408.03821».cgPiolaStress`,
  `Papers.«arxiv-2408.03821».cgBiotStress`, `Papers.«arxiv-2408.03821».hasDerivAt_cgEnergy`,
  `Papers.«arxiv-2408.03821».cgBiotStress_isSymm`,
  `Papers.«arxiv-2408.03821».cgBiotStress_conj_orthogonal`,
  `Papers.«arxiv-2408.03821».cgBiotStress_one`,
  `Papers.«arxiv-2408.03821».cgBiotStress_diagonal_eq`,
  `Papers.«arxiv-2408.03821».cgPrincipalBiot`, `Papers.«arxiv-2408.03821».cgPrincipalBiot_permSymm`,
  `Papers.«arxiv-2408.03821».hasFDerivAt_cgPrincipalEnergy`,
  `Papers.«arxiv-2408.03821».cgPrincipalBiot_one`.
- Principal Biot Jacobian: `Papers.«arxiv-2408.03821».cgPrincipalBiotJac`,
  `Papers.«arxiv-2408.03821».cgPrincipalBiotJac_isSymm`,
  `Papers.«arxiv-2408.03821».hasFDerivAt_cgPrincipalBiot`,
  `Papers.«arxiv-2408.03821».det_cgPrincipalBiotJac_one`,
  `Papers.«arxiv-2408.03821».det_cgPrincipalBiotJac_radial`.
- Critical stretch & non-invertibility: `Papers.«arxiv-2408.03821».critPoly`,
  `Papers.«arxiv-2408.03821».existsUnique_pos_critPoly_eq_zero`,
  `Papers.«arxiv-2408.03821».critRadialStretch`, `Papers.«arxiv-2408.03821».critRadialStretch_pos`,
  `Papers.«arxiv-2408.03821».one_lt_critRadialStretch`,
  `Papers.«arxiv-2408.03821».critPoly_critRadialStretch_sq`,
  `Papers.«arxiv-2408.03821».critRadialStretch_eq_iff`,
  `Papers.«arxiv-2408.03821».critPoly_sq_eq_zero_iff`,
  `Papers.«arxiv-2408.03821».critPoly_sq_pos_iff`,
  `Papers.«arxiv-2408.03821».critPoly_sq_neg_iff`,
  `Papers.«arxiv-2408.03821».det_cgPrincipalBiotJac_radial_eq_zero_iff`,
  `Papers.«arxiv-2408.03821».exists_radial_det_cgPrincipalBiotJac_eq_zero`,
  `Papers.«arxiv-2408.03821».not_isInvertible_fderiv_cgPrincipalBiot_at_crit`,
  `Papers.«arxiv-2408.03821».not_diffeomorph_cgBiotStress`.
- Principal minors & non-monotonicity: `Papers.«arxiv-2408.03821».biotMinor1`,
  `Papers.«arxiv-2408.03821».biotMinor2`, `Papers.«arxiv-2408.03821».biotMinor3`,
  `Papers.«arxiv-2408.03821».biotMinor1_radial`, `Papers.«arxiv-2408.03821».biotMinor2_radial`,
  `Papers.«arxiv-2408.03821».biotMinor3_radial`,
  `Papers.«arxiv-2408.03821».biotMinors_radial_signs`,
  `Papers.«arxiv-2408.03821».posDef_cgPrincipalBiotJac_radial_iff`,
  `Papers.«arxiv-2408.03821».posSemidef_cgPrincipalBiotJac_radial_iff`,
  `Papers.«arxiv-2408.03821».not_posSemidef_cgPrincipalBiotJac_of_gt`,
  `Papers.«arxiv-2408.03821».not_monotone_cgPrincipalBiot`,
  `Papers.«arxiv-2408.03821».not_hilbertMonotone_cgBiotStress`.

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`), equations `\eqref{hcg}`,
  `\eqref{CGMe}`, `\eqref{pbs}`, `\eqref{losti}`, and Propositions `\label{notinv}` and
  `\label{thmon}` (Section 4).

## Formalization notes

- In `arXiv:2408.03821v1`, line 1616 (proof of Proposition `\label{thmon}`), the narrative prose
  states $(2 - 3M)\lambda_1^6 + 6\lambda_1^2 + 4 + 3M < 0$ for $\lambda_1 < \lambda^*$ and $> 0$
  for $\lambda_1 > \lambda^*$; the inequalities are reversed (`critPoly M (λ ^ 2) > 0` for
  `0 < λ < critRadialStretch M` and `< 0` for `λ > critRadialStretch M`), matching the sign table
  immediately following and the proposition's conclusion.
-/

public section

namespace Papers.arxiv_2408_03821

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section VolumetricAndEnergy

/-- Compressible Neo-Hooke-Ciarlet-Geymonat volumetric function
`h_CG(x) = -μ log x + (lam / 4) (x ^ 2 - 2 log x - 1)`. -/
noncomputable def hCG (μ lam x : ℝ) : ℝ :=
  -μ * Real.log x + (lam / 4) * (x ^ 2 - 2 * Real.log x - 1)
theorem hCG_def (μ lam x : ℝ) :
    hCG μ lam x = -μ * Real.log x + (lam / 4) * (x ^ 2 - 2 * Real.log x - 1) := by rfl

/-- Normalized one-parameter volumetric function
`h_CG^M(x) = -log x + (M / 4 - 1 / 6) (x ^ 2 - 2 log x - 1)`, with `M = (lam + 2 μ / 3) / μ`. -/
noncomputable def hCGNormalized (M x : ℝ) : ℝ :=
  -Real.log x + (M / 4 - 1 / 6) * (x ^ 2 - 2 * Real.log x - 1)
theorem hCGNormalized_def (M x : ℝ) :
    hCGNormalized M x = -Real.log x + (M / 4 - 1 / 6) * (x ^ 2 - 2 * Real.log x - 1) := by rfl
@[simp, grind =] theorem hCGNormalized_one (M : ℝ) : hCGNormalized M 1 = 0 := by
  simp [hCGNormalized_def]

/-- When `μ ≠ 0` and `M = (lam + 2 * μ / 3) / μ`, `hCGNormalized M x = hCG μ lam x / μ`. -/
theorem hCGNormalized_eq_div {μ lam M : ℝ} (hμ : μ ≠ 0) (hM : M = (lam + 2 * μ / 3) / μ) (x : ℝ) :
    hCGNormalized M x = hCG μ lam x / μ := by
  rw [hCGNormalized_def, hCG_def, hM]; field_simp [hμ]; ring

/-- Derivative of `hCGNormalized M` at any `x > 0`. -/
theorem hasDerivAt_hCGNormalized (M : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hCGNormalized M) ((M / 2 - 1 / 3) * (x - 1 / x) - 1 / x) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne
  have hinner := (((hasDerivAt_pow 2 x).sub (hlog.const_mul 2)).sub
    (hasDerivAt_const x 1)).const_mul (M / 4 - 1 / 6)
  exact ((hlog.neg.add hinner).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (hCGNormalized_def M t).symm)).congr_deriv
    (by norm_num; field_simp [hxne]; ring)

/-- Formula for `deriv (hCGNormalized M) x` at any `x > 0`. -/
theorem deriv_hCGNormalized (M : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (hCGNormalized M) x = (M / 2 - 1 / 3) * (x - 1 / x) - 1 / x :=
  (hasDerivAt_hCGNormalized M hx).deriv

/-- Second derivative of `hCGNormalized M` at any `x > 0`. -/
theorem hasDerivAt_deriv_hCGNormalized (M : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (hCGNormalized M)) ((M / 2 - 1 / 3) * (1 + 1 / x ^ 2) + 1 / x ^ 2) x := by
  have hev : deriv (hCGNormalized M) =ᶠ[nhds x]
      fun t : ℝ ↦ (M / 2 - 1 / 3) * (t - 1 / t) - 1 / t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using deriv_hCGNormalized M ht
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / x ^ 2)) x :=
    ((hasDerivAt_inv hx.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t : ℝ ↦ one_div t)).congr_deriv (by rw [one_div])
  exact (((((hasDerivAt_id' x).sub hinv).const_mul (M / 2 - 1 / 3)).sub hinv
    ).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- For `M > 2 / 3`, `hCGNormalized M` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_hCGNormalized {M : ℝ} (hM : 2 / 3 < M) :
    StrictConvexOn ℝ (Set.Ioi 0) (hCGNormalized M) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_hCGNormalized M hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (hasDerivAt_deriv_hCGNormalized M hx).deriv]
  have hM' : 0 < M / 2 - 1 / 3 := by linarith
  have hxpos : 0 < x := hx
  positivity

/-- For `M > 2 / 3`, `hCGNormalized M` is convex on `(0, ∞)`. -/
theorem convexOn_hCGNormalized {M : ℝ} (hM : 2 / 3 < M) :
    ConvexOn ℝ (Set.Ioi 0) (hCGNormalized M) := (strictConvexOn_hCGNormalized hM).convexOn

/-- Normalized one-parameter Neo-Hooke-Ciarlet-Geymonat stored-energy density
`W_CG^M(F) = (1 / 2) * ‖F‖_F ^ 2 + h_CG^M(det F)`. -/
noncomputable def cgEnergy (M : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖F‖ ^ 2 + hCGNormalized M F.det
theorem cgEnergy_def (M : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    cgEnergy M F = (1 / 2 : ℝ) * ‖F‖ ^ 2 + hCGNormalized M F.det := by rfl

/-- Singular-value (principal-stretch) representation `g(λ₁, λ₂, λ₃)` of `cgEnergy M`. -/
noncomputable def cgPrincipalEnergy (M : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 / 6 : ℝ) * (3 * M - 2) *
      (v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2 - 2 * Real.log (v 0 * v 1 * v 2) - 1) -
    2 * Real.log (v 0 * v 1 * v 2) + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
theorem cgPrincipalEnergy_def (M : ℝ) (v : Fin 3 → ℝ) :
    cgPrincipalEnergy M v = (1 / 2 : ℝ) * ((1 / 6 : ℝ) * (3 * M - 2) *
        (v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2 - 2 * Real.log (v 0 * v 1 * v 2) - 1) -
      2 * Real.log (v 0 * v 1 * v 2) + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by rfl

private lemma orth_mul_right {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ

private lemma orth_mul_left {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hQ

private lemma det_conj_orthogonal (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (Qᵀ * A * Q).det = A.det := by
  calc (Qᵀ * A * Q).det = (Qᵀ * Q).det * A.det := by rw [det_mul, det_mul, det_mul]; ring
    _ = A.det := by rw [orth_mul_left hQ, det_one, one_mul]

/-- For positive principal stretches `v` and `Q ∈ O(3)`,
`cgEnergy M (Qᵀ * diagonal v * Q) = cgPrincipalEnergy M v`. -/
theorem cgEnergy_eq_cgPrincipalEnergy_of_pos (M : ℝ) {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    cgEnergy M (Qᵀ * Matrix.diagonal v * Q) = cgPrincipalEnergy M v := by
  have hQmul := orth_mul_right hQ
  have hnorm : ‖Qᵀ * Matrix.diagonal v * Q‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
    have hprod : (Qᵀ * Matrix.diagonal v * Q)ᵀ * (Qᵀ * Matrix.diagonal v * Q) =
        Qᵀ * ((Matrix.diagonal v)ᵀ * Matrix.diagonal v) * Q := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ, hQmul, Matrix.one_mul]
    rw [hprod, trace_mul_cycle, hQmul, Matrix.one_mul, ← conjTranspose_eq_transpose_of_trivial,
      ← frobenius_inner_eq_trace_conjTranspose_mul, frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_three, diagonal_apply]; norm_num; ring
  have hlog' : Real.log (v 0 * v 1 * v 2) = Real.log (v 0) + Real.log (v 1) + Real.log (v 2) := by
    rw [Real.log_mul (mul_pos (hv 0) (hv 1)).ne' (hv 2).ne', Real.log_mul (hv 0).ne' (hv 1).ne']
  rw [cgEnergy_def, cgPrincipalEnergy_def, hCGNormalized_def, hnorm, det_conj_orthogonal Q hQ,
    det_diagonal, Fin.prod_univ_three, hlog']; ring

end VolumetricAndEnergy

section StressTensors

/-- First Piola-Kirchhoff stress tensor `S_1(F) = D W_CG^M(F)` of `cgEnergy M`. -/
noncomputable def cgPiolaStress (M : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  F + ((M / 2 - 1 / 3) * (F.det - 1 / F.det) - 1 / F.det) • F.cofactor
theorem cgPiolaStress_def (M : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    cgPiolaStress M F =
      F + ((M / 2 - 1 / 3) * (F.det - 1 / F.det) - 1 / F.det) • F.cofactor := by rfl

/-- Biot stress tensor `T_Biot(U) = D_U W_CG^M(U)` of `cgEnergy M`. -/
noncomputable def cgBiotStress (M : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  U + (((M / 2 - 1 / 3) * (U.det - 1 / U.det) - 1 / U.det) * U.det) • U⁻¹
theorem cgBiotStress_def (M : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) :
    cgBiotStress M U =
      U + (((M / 2 - 1 / 3) * (U.det - 1 / U.det) - 1 / U.det) * U.det) • U⁻¹ := by rfl

/-- First variation of `cgEnergy M` at any `F` with `0 < F.det`:
`d/ds|_{s=0} cgEnergy M (F + s • V) = ⟪cgPiolaStress M F, V⟫_ℝ`. -/
theorem hasDerivAt_cgEnergy (M : ℝ) {F : Matrix (Fin 3) (Fin 3) ℝ} (hdet : 0 < F.det)
    (V : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ cgEnergy M (F + s • V)) ⟪cgPiolaStress M F, V⟫_ℝ 0 := by
  have hnh : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖F + s • V‖ ^ 2) ⟪F, V⟫_ℝ 0 := by
    simpa only [Elasticity.neoHookeanEnergy_def] using Elasticity.hasDerivAt_neoHookeanEnergy F V
  have hh_d : HasDerivAt (hCGNormalized M)
      ((M / 2 - 1 / 3) * (F.det - 1 / F.det) - 1 / F.det) ((F + (0 : ℝ) • V).det) := by
    simpa only [zero_smul, add_zero] using hasDerivAt_hCGNormalized M hdet
  refine ((hnh.add (hh_d.comp 0 (Elasticity.hasDerivAt_det_add_smul_fin3 F V))
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      (cgEnergy_def M (F + s • V)).symm)).congr_deriv ?_
  rw [cgPiolaStress_def, inner_add_left, frobenius_inner_smul_left, RCLike.conj_to_real,
    frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    Matrix.cofactor_transpose_eq_adjugate]

/-- For symmetric positive definite `U`, `cgPiolaStress M U = cgBiotStress M U`. -/
theorem cgPiolaStress_eq_cgBiotStress_of_posDef (M : ℝ) {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U.PosDef) : cgPiolaStress M U = cgBiotStress M U := by
  have hsym : U.IsSymm := Matrix.isHermitian_iff_isSymm.mp hU.isHermitian
  have hadj : U.adjugate = U.det • U⁻¹ := adjugate_eq_det_smul_of_mul_eq_one
    (mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU.det_pos.ne'))
  rw [cgPiolaStress_def, cgBiotStress_def, Matrix.cofactor_def, hadj, transpose_smul,
    transpose_nonsing_inv, hsym.eq, smul_smul]

/-- For positive definite `U`, `cgBiotStress M U` is symmetric. -/
theorem cgBiotStress_isSymm (M : ℝ) {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U.PosDef) :
    (cgBiotStress M U).IsSymm := by
  have hsym : U.IsSymm := Matrix.isHermitian_iff_isSymm.mp hU.isHermitian
  have hinv_sym : U⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hsym.eq]
  rw [cgBiotStress_def]; exact hsym.add (hinv_sym.smul _)

/-- Isotropy (orthogonal equivariance) of `cgBiotStress M` for `Q ∈ O(3)` and `U.PosDef`. -/
theorem cgBiotStress_conj_orthogonal (M : ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U.PosDef) :
    cgBiotStress M (Qᵀ * U * Q) = Qᵀ * cgBiotStress M U * Q := by
  have hUinv : U * U⁻¹ = 1 := mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU.det_pos.ne')
  have hinv_conj : (Qᵀ * U * Q)⁻¹ = Qᵀ * U⁻¹ * Q := inv_eq_right_inv (by
    calc (Qᵀ * U * Q) * (Qᵀ * U⁻¹ * Q)
        = Qᵀ * (U * ((Q * Qᵀ) * (U⁻¹ * Q))) := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * ((U * U⁻¹) * Q) := by rw [orth_mul_right hQ, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUinv, Matrix.one_mul, orth_mul_left hQ])
  rw [cgBiotStress_def, cgBiotStress_def, det_conj_orthogonal Q hQ, hinv_conj]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The reference configuration `1` is stress-free: `cgBiotStress M 1 = 0`. -/
@[simp, grind =] theorem cgBiotStress_one (M : ℝ) : cgBiotStress M 1 = 0 := by
  rw [cgBiotStress_def, det_one, inv_one,
    show (((M / 2 - 1 / 3) * (1 - 1 / 1) - 1 / 1) * 1 : ℝ) = -1 by ring,
    neg_one_smul, add_neg_cancel]

/-- Principal Biot stress vector `T̂(λ₁, λ₂, λ₃)` of `cgEnergy M`. -/
noncomputable def cgPrincipalBiot (M : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ v i - 1 / v i + (M / 2 - 1 / 3) * (v i * (∏ j ∈ Finset.univ.erase i, v j ^ 2) - 1 / v i)

@[simp, grind =] theorem cgPrincipalBiot_apply_zero (M : ℝ) (v : Fin 3 → ℝ) :
    cgPrincipalBiot M v 0 =
      v 0 - 1 / v 0 + (M / 2 - 1 / 3) * (v 0 * v 1 ^ 2 * v 2 ^ 2 - 1 / v 0) := by
  dsimp [cgPrincipalBiot]; have h : ({1, 2} : Finset (Fin 3)) = Finset.univ.erase 0 := by decide
  rw [← h, Finset.prod_pair (by decide)]; ring

@[simp, grind =] theorem cgPrincipalBiot_apply_one (M : ℝ) (v : Fin 3 → ℝ) :
    cgPrincipalBiot M v 1 =
      v 1 - 1 / v 1 + (M / 2 - 1 / 3) * (v 0 ^ 2 * v 1 * v 2 ^ 2 - 1 / v 1) := by
  dsimp [cgPrincipalBiot]; have h : ({0, 2} : Finset (Fin 3)) = Finset.univ.erase 1 := by decide
  rw [← h, Finset.prod_pair (by decide)]; ring

@[simp, grind =] theorem cgPrincipalBiot_apply_two (M : ℝ) (v : Fin 3 → ℝ) :
    cgPrincipalBiot M v 2 =
      v 2 - 1 / v 2 + (M / 2 - 1 / 3) * (v 0 ^ 2 * v 1 ^ 2 * v 2 - 1 / v 2) := by
  change v 2 - 1 / v 2 + (M / 2 - 1 / 3) * (v 2 * (∏ j ∈ Finset.univ.erase 2, v j ^ 2) - 1 / v 2) =
    _
  have h : ({0, 1} : Finset (Fin 3)) = Finset.univ.erase 2 := by decide
  rw [← h, Finset.prod_pair (by decide)]; ring

theorem cgPrincipalBiot_def (M : ℝ) (v : Fin 3 → ℝ) :
    cgPrincipalBiot M v =
      ![v 0 - 1 / v 0 + (M / 2 - 1 / 3) * (v 0 * v 1 ^ 2 * v 2 ^ 2 - 1 / v 0),
        v 1 - 1 / v 1 + (M / 2 - 1 / 3) * (v 0 ^ 2 * v 1 * v 2 ^ 2 - 1 / v 1),
        v 2 - 1 / v 2 + (M / 2 - 1 / 3) * (v 0 ^ 2 * v 1 ^ 2 * v 2 - 1 / v 2)] := by
  ext i; fin_cases i <;> simp

/-- On a positive diagonal stretch `diagonal v`, `cgBiotStress M (diagonal v)` equals
`diagonal (cgPrincipalBiot M v)`. -/
theorem cgBiotStress_diagonal_eq (M : ℝ) {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) :
    cgBiotStress M (Matrix.diagonal v) = Matrix.diagonal (cgPrincipalBiot M v) := by
  have hv0 := (hv 0).ne'; have hv1 := (hv 1).ne'; have hv2 := (hv 2).ne'
  have hinv : (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i ↦ (v i)⁻¹) := inv_eq_right_inv (by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [(hv i).ne']
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij])
  rw [cgBiotStress_def, det_diagonal, Fin.prod_univ_three, hinv]
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i
    · simp only [Fin.zero_eta, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul, cgPrincipalBiot_apply_zero]; field_simp [hv0, hv1, hv2]; ring
    · simp only [Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul, cgPrincipalBiot_apply_one]; field_simp [hv0, hv1, hv2]; ring
    · simp only [Fin.reduceFinMk, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul, cgPrincipalBiot_apply_two]; field_simp [hv0, hv1, hv2]; ring
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Permutation equivariance (symmetry) of `cgPrincipalBiot M`. -/
theorem cgPrincipalBiot_permSymm (M : ℝ) (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    cgPrincipalBiot M (v ∘ σ) = cgPrincipalBiot M v ∘ σ := by
  ext i; dsimp [cgPrincipalBiot]
  have hprod : ∏ j ∈ Finset.univ.erase i, v (σ j) ^ 2 =
      ∏ k ∈ Finset.univ.erase (σ i), v k ^ 2 := by
    refine Finset.prod_bij (fun j _ ↦ σ j) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_ (fun _ _ ↦ rfl)
    · intro j hj; rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun h ↦ hj.1 (σ.injective h), Finset.mem_univ _⟩
    · intro k hk; rw [Finset.mem_erase] at hk
      refine ⟨σ.symm k, Finset.mem_erase.mpr ⟨fun h ↦ hk.1 ?_, Finset.mem_univ _⟩,
        σ.apply_symm_apply k⟩
      rw [← h, σ.apply_symm_apply]
  rw [hprod]

/-- At unit principal stretches `![1, 1, 1]`, the principal Biot stress vanishes. -/
@[simp, grind =] theorem cgPrincipalBiot_one (M : ℝ) : cgPrincipalBiot M ![1, 1, 1] = 0 := by
  ext i; fin_cases i <;> simp

private lemma hasFDerivAt_inv_proj_fin3 (i : Fin 3) {v : Fin 3 → ℝ} (hv : v i ≠ 0) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ 1 / x i)
      (-(v i ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) i) v := by
  have h0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x i)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(v i ^ 2)⁻¹)).comp
        (ContinuousLinearMap.proj (R := ℝ) i)) v :=
    (hasFDerivAt_inv hv).comp v (hasFDerivAt_apply i v)
  refine (h0.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ : Fin 3 → ℝ ↦ one_div _)).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Gradient relation `D g(λ) = T̂(λ)` for strictly positive stretches `v`. -/
theorem hasFDerivAt_cgPrincipalEnergy (M : ℝ) {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) :
    HasFDerivAt (cgPrincipalEnergy M)
      ((LinearMap.toContinuousLinearMap
        (LinearMap.mk₂ ℝ (fun a b : Fin 3 → ℝ ↦ a ⬝ᵥ b)
          (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
          (fun _ _ _ ↦ dotProduct_add _ _ _) (fun _ _ _ ↦ dotProduct_smul _ _ _)
          (cgPrincipalBiot M v)))) v := by
  have hv0 := (hv 0).ne'; have hv1 := (hv 1).ne'; have hv2 := (hv 2).ne'
  have hp0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0) (ContinuousLinearMap.proj (R := ℝ) 0) v :=
    hasFDerivAt_apply 0 v
  have hp1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1) (ContinuousLinearMap.proj (R := ℝ) 1) v :=
    hasFDerivAt_apply 1 v
  have hp2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2) (ContinuousLinearMap.proj (R := ℝ) 2) v :=
    hasFDerivAt_apply 2 v
  have hsq0 := hp0.pow 2; have hsq1 := hp1.pow 2; have hsq2 := hp2.pow 2
  have hlog := ((hp0.mul hp1).mul hp2).log (mul_ne_zero (mul_ne_zero hv0 hv1) hv2)
  have h1 := ((((hsq0.mul hsq1).mul hsq2).sub (hlog.const_mul 2)).sub
    (hasFDerivAt_const (1 : ℝ) v)).const_mul ((1 / 6 : ℝ) * (3 * M - 2))
  refine (((((((h1.sub (hlog.const_mul 2)).add hsq0).add hsq1).add hsq2).const_mul
    (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (cgPrincipalEnergy_def M x).symm))).congr_fderiv ?_
  ext h; simp only [Pi.mul_apply, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sub,
    FunLike.coe_zero, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.mk₂_apply,
    dotProduct, Fin.sum_univ_three, smul_eq_mul, cgPrincipalBiot_apply_zero,
    cgPrincipalBiot_apply_one, cgPrincipalBiot_apply_two]
  norm_num; field_simp [hv0, hv1, hv2]; ring

end StressTensors

section PrincipalJacobian

/-- Explicit `3 × 3` Jacobian matrix `D T̂(λ₁, λ₂, λ₃)` of `cgPrincipalBiot M`. -/
noncomputable def cgPrincipalBiotJac (M : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      1 / v i ^ 2 + 1 + (M / 2 - 1 / 3) * (1 / v i ^ 2 + ∏ k ∈ Finset.univ.erase i, v k ^ 2)
    else 2 * (M / 2 - 1 / 3) * (v 0 * v 1 * v 2) * v (3 - i - j)

theorem cgPrincipalBiotJac_def (M : ℝ) (v : Fin 3 → ℝ) :
    cgPrincipalBiotJac M v = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / v 0 ^ 2 + 1 + (M / 2 - 1 / 3) * (1 / v 0 ^ 2 + v 1 ^ 2 * v 2 ^ 2)
      | 0, 1 => 2 * (M / 2 - 1 / 3) * v 0 * v 1 * v 2 ^ 2
      | 0, 2 => 2 * (M / 2 - 1 / 3) * v 0 * v 1 ^ 2 * v 2
      | 1, 0 => 2 * (M / 2 - 1 / 3) * v 0 * v 1 * v 2 ^ 2
      | 1, 1 => 1 / v 1 ^ 2 + 1 + (M / 2 - 1 / 3) * (v 0 ^ 2 * v 2 ^ 2 + 1 / v 1 ^ 2)
      | 1, 2 => 2 * (M / 2 - 1 / 3) * v 0 ^ 2 * v 1 * v 2
      | 2, 0 => 2 * (M / 2 - 1 / 3) * v 0 * v 1 ^ 2 * v 2
      | 2, 1 => 2 * (M / 2 - 1 / 3) * v 0 ^ 2 * v 1 * v 2
      | 2, 2 => 1 / v 2 ^ 2 + 1 + (M / 2 - 1 / 3) * (v 0 ^ 2 * v 1 ^ 2 + 1 / v 2 ^ 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> dsimp [cgPrincipalBiotJac]
  · have h : ({1, 2} : Finset (Fin 3)) = Finset.univ.erase 0 := by decide
    rw [← h, Finset.prod_pair (by decide)]
  · ring
  · ring
  · ring
  · have h : ({0, 2} : Finset (Fin 3)) = Finset.univ.erase 1 := by decide
    rw [← h, Finset.prod_pair (by decide)]; ring
  · ring
  · ring
  · ring
  · change 1 / v 2 ^ 2 + 1 +
      (M / 2 - 1 / 3) * (1 / v 2 ^ 2 + ∏ k ∈ Finset.univ.erase 2, v k ^ 2) = _
    have h : ({0, 1} : Finset (Fin 3)) = Finset.univ.erase 2 := by decide
    rw [← h, Finset.prod_pair (by decide)]; ring

/-- The Jacobian matrix `cgPrincipalBiotJac M v` is symmetric for every `M` and `v`. -/
theorem cgPrincipalBiotJac_isSymm (M : ℝ) (v : Fin 3 → ℝ) :
    (cgPrincipalBiotJac M v).IsSymm := by
  rw [cgPrincipalBiotJac_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma cgPrincipalBiotJac_clm_eq (M : ℝ) (v : Fin 3 → ℝ)
    (i : Fin 3) {L : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hL : ∀ w, L w = (cgPrincipalBiotJac M v *ᵥ w) i) :
    (ContinuousLinearMap.proj i).comp
      (LinearMap.toContinuousLinearMap (cgPrincipalBiotJac M v).mulVecLin) = L := by
  ext w; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, hL]

/-- Fréchet derivative of `cgPrincipalBiot M` at any strictly positive stretch vector `v`:
`D T̂(v)(h) = cgPrincipalBiotJac M v *ᵥ h`. -/
theorem hasFDerivAt_cgPrincipalBiot (M : ℝ) {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) :
    HasFDerivAt (cgPrincipalBiot M)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (cgPrincipalBiotJac M v))) v := by
  have hv0 := (hv 0).ne'; have hv1 := (hv 1).ne'; have hv2 := (hv 2).ne'
  have hp0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0) (ContinuousLinearMap.proj (R := ℝ) 0) v :=
    hasFDerivAt_apply 0 v
  have hp1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1) (ContinuousLinearMap.proj (R := ℝ) 1) v :=
    hasFDerivAt_apply 1 v
  have hp2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2) (ContinuousLinearMap.proj (R := ℝ) 2) v :=
    hasFDerivAt_apply 2 v
  have hinv0 := hasFDerivAt_inv_proj_fin3 0 hv0
  have hinv1 := hasFDerivAt_inv_proj_fin3 1 hv1
  have hinv2 := hasFDerivAt_inv_proj_fin3 2 hv2
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · dsimp only; rw [Fin.zero_eta]
    refine (((hp0.sub hinv0).add (((hp0.mul (hp1.pow 2)).mul (hp2.pow 2) |>.sub hinv0).const_mul
      (M / 2 - 1 / 3))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ cgPrincipalBiot_apply_zero M x)).congr_fderiv
      (cgPrincipalBiotJac_clm_eq M v 0 fun w ↦ ?_).symm
    simp only [Pi.mul_apply, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, mulVec, dotProduct,
      Fin.sum_univ_three, smul_eq_mul, cgPrincipalBiotJac_def, Matrix.of_apply]
    norm_num; field_simp [hv0, hv1, hv2]; ring
  · dsimp only; rw [Fin.mk_one]
    refine (((hp1.sub hinv1).add (((((hp0.pow 2).mul hp1).mul (hp2.pow 2)).sub hinv1).const_mul
      (M / 2 - 1 / 3))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ cgPrincipalBiot_apply_one M x)).congr_fderiv
      (cgPrincipalBiotJac_clm_eq M v 1 fun w ↦ ?_).symm
    simp only [Pi.mul_apply, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, mulVec, dotProduct,
      Fin.sum_univ_three, smul_eq_mul, cgPrincipalBiotJac_def, Matrix.of_apply]
    norm_num; field_simp [hv0, hv1, hv2]; ring
  · change HasFDerivAt (fun x ↦ cgPrincipalBiot M x 2)
      ((ContinuousLinearMap.proj 2).comp
        (LinearMap.toContinuousLinearMap (cgPrincipalBiotJac M v).mulVecLin)) v
    refine (((hp2.sub hinv2).add (((((hp0.pow 2).mul (hp1.pow 2)).mul hp2).sub hinv2).const_mul
      (M / 2 - 1 / 3))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ cgPrincipalBiot_apply_two M x)).congr_fderiv
      (cgPrincipalBiotJac_clm_eq M v 2 fun w ↦ ?_).symm
    simp only [Pi.mul_apply, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, mulVec, dotProduct,
      Fin.sum_univ_three, smul_eq_mul, cgPrincipalBiotJac_def, Matrix.of_apply]
    norm_num; field_simp [hv0, hv1, hv2]; ring

/-- Determinant of `cgPrincipalBiotJac M` at `![1, 1, 1]` equals `12 * M`. -/
@[simp, grind =] theorem det_cgPrincipalBiotJac_one (M : ℝ) :
    (cgPrincipalBiotJac M ![1, 1, 1]).det = 12 * M := by
  rw [det_fin_three]
  simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Explicit radial determinant formula for `cgPrincipalBiotJac M ![lam, lam, lam]` when `lam ≠ 0`.
-/
theorem det_cgPrincipalBiotJac_radial (M : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (cgPrincipalBiotJac M ![lam, lam, lam]).det =
      ((2 - 3 * M) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M) ^ 2 *
        (5 * (3 * M - 2) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M) / (216 * lam ^ 6) := by
  rw [det_fin_three]
  simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [hlam]; ring

end PrincipalJacobian

section CriticalStretchAndNonInvertibility

/-- Cubic polynomial `s(x) = (2 - 3 M) x^3 + 6 x + 3 M + 4` governing the radial ray `U = λ I`. -/
def critPoly (M x : ℝ) : ℝ := (2 - 3 * M) * x ^ 3 + 6 * x + 3 * M + 4
theorem critPoly_def (M x : ℝ) : critPoly M x = (2 - 3 * M) * x ^ 3 + 6 * x + 3 * M + 4 := by rfl
@[simp, grind =] theorem critPoly_zero (M : ℝ) : critPoly M 0 = 3 * M + 4 := by
  rw [critPoly_def]; ring
@[simp, grind =] theorem critPoly_one (M : ℝ) : critPoly M 1 = 12 := by rw [critPoly_def]; ring

private lemma hasDerivAt_critPoly (M x : ℝ) :
    HasDerivAt (critPoly M) (3 * (2 - 3 * M) * x ^ 2 + 6) x :=
  ((((((hasDerivAt_pow 3 x).const_mul (2 - 3 * M)).add ((hasDerivAt_id x).const_mul 6)).add
    (hasDerivAt_const x (3 * M))).add (hasDerivAt_const x 4)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (critPoly_def M t).symm)).congr_deriv (by norm_num; ring)

private lemma critPoly_pos_on_Icc_zero_peak {M : ℝ} (hM : 2 / 3 < M) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ Real.sqrt (2 / (3 * M - 2))) : 0 < critPoly M x := by
  have h3M : 0 < 3 * M - 2 := by linarith
  have hsq : x ^ 2 ≤ 2 / (3 * M - 2) := by
    have h1 := mul_self_le_mul_self hx0 hx1; rwa [← sq, Real.mul_self_sqrt (by positivity)] at h1
  have hmul : (3 * M - 2) * x ^ 2 ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hsq h3M.le; rwa [mul_div_cancel₀ _ h3M.ne'] at this
  have := mul_le_mul_of_nonneg_right hmul hx0
  rw [critPoly_def]; linarith [show (3 * M - 2) * x ^ 2 * x = (3 * M - 2) * x ^ 3 by ring]

private lemma strictAntiOn_critPoly_Ici_peak {M : ℝ} (hM : 2 / 3 < M) :
    StrictAntiOn (critPoly M) (Set.Ici (Real.sqrt (2 / (3 * M - 2)))) := by
  have h3M : 0 < 3 * M - 2 := by linarith
  set x₀ := Real.sqrt (2 / (3 * M - 2))
  have hx₀_nonneg : 0 ≤ x₀ := Real.sqrt_nonneg _
  refine strictAntiOn_of_deriv_neg (convex_Ici x₀)
    (fun x _ ↦ (hasDerivAt_critPoly M x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx; have hxlt : x₀ < x := hx
  rw [(hasDerivAt_critPoly M x).deriv]
  have hlt : x₀ ^ 2 < x ^ 2 := by nlinarith
  rw [Real.sq_sqrt (by positivity)] at hlt
  have := mul_lt_mul_of_pos_left hlt h3M; rw [mul_div_cancel₀ _ h3M.ne'] at this; linarith

/-- For every `M > 2 / 3`, `critPoly M` has a unique strictly positive root. -/
theorem existsUnique_pos_critPoly_eq_zero {M : ℝ} (hM : 2 / 3 < M) :
    ∃! x : ℝ, 0 < x ∧ critPoly M x = 0 := by
  have h3M : 0 < 3 * M - 2 := by linarith
  set x₀ := Real.sqrt (2 / (3 * M - 2))
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (by positivity)
  have hpeak : 0 < critPoly M x₀ := critPoly_pos_on_Icc_zero_peak hM hx₀_pos.le le_rfl
  set B := max (x₀ + 1) ((6 + 3 * M + 4) / (3 * M - 2) + 1)
  have hx₀B : x₀ ≤ B := le_trans (by linarith) (le_max_left _ _)
  have hB_ge_one : 1 ≤ B := le_trans
    (by linarith [show 0 < (6 + 3 * M + 4) / (3 * M - 2) by positivity]) (le_max_right _ _)
  have hB_gt : (6 + 3 * M + 4) / (3 * M - 2) < B :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hB_neg : critPoly M B < 0 := by
    have hmul : 6 + 3 * M + 4 < (3 * M - 2) * B := by
      have := mul_lt_mul_of_pos_left hB_gt h3M; rwa [mul_div_cancel₀ _ h3M.ne'] at this
    rw [critPoly_def]; nlinarith [show B ≤ B ^ 2 by nlinarith, show B ^ 2 ≤ B ^ 3 by nlinarith]
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc' hx₀B
    (fun x _ ↦ (hasDerivAt_critPoly M x).continuousAt.continuousWithinAt) ⟨hB_neg.le, hpeak.le⟩
  refine ⟨r, ⟨lt_of_lt_of_le hx₀_pos hrIcc.1, hr0⟩, fun y ⟨hy_pos, hy0⟩ ↦ ?_⟩
  have hy_ge : x₀ ≤ y := by
    by_contra hlt; push Not at hlt
    linarith [critPoly_pos_on_Icc_zero_peak hM hy_pos.le hlt.le]
  exact (strictAntiOn_critPoly_Ici_peak hM).injOn hy_ge hrIcc.1 (hy0.trans hr0.symm)

/-- Critical radial stretch `λ*(M)`: for `M > 2 / 3`, the positive square root of the unique
positive root of `critPoly M`; defaulted to `1` for `M ≤ 2 / 3`. -/
noncomputable def critRadialStretch (M : ℝ) : ℝ :=
  if hM : 2 / 3 < M then Real.sqrt (existsUnique_pos_critPoly_eq_zero hM).exists.choose else 1
theorem critRadialStretch_def (M : ℝ) :
    critRadialStretch M =
      if hM : 2 / 3 < M then Real.sqrt (existsUnique_pos_critPoly_eq_zero hM).exists.choose
      else 1 := by rfl

/-- For every `M > 2 / 3`, `critPoly M (critRadialStretch M ^ 2) = 0`. -/
theorem critPoly_critRadialStretch_sq {M : ℝ} (hM : 2 / 3 < M) :
    critPoly M (critRadialStretch M ^ 2) = 0 := by
  rw [critRadialStretch_def]; simp only [hM, ↓reduceDIte]
  have hspec := (existsUnique_pos_critPoly_eq_zero hM).exists.choose_spec
  rw [Real.sq_sqrt hspec.1.le]; exact hspec.2

/-- `critRadialStretch M` is strictly positive for all `M`. -/
theorem critRadialStretch_pos (M : ℝ) : 0 < critRadialStretch M := by
  rw [critRadialStretch_def]; split_ifs with hM
  · exact Real.sqrt_pos.mpr (existsUnique_pos_critPoly_eq_zero hM).exists.choose_spec.1
  · exact zero_lt_one

private lemma peak_le_critRadialStretch_sq {M : ℝ} (hM : 2 / 3 < M) :
    Real.sqrt (2 / (3 * M - 2)) ≤ critRadialStretch M ^ 2 := by
  by_contra hlt; push Not at hlt
  linarith [critPoly_pos_on_Icc_zero_peak hM (sq_nonneg _) hlt.le,
    critPoly_critRadialStretch_sq hM]

/-- For every `M > 2 / 3`, `critPoly M x > 0` for `0 < x < critRadialStretch M ^ 2`. -/
theorem critPoly_pos_of_lt_sq {M : ℝ} (hM : 2 / 3 < M) {x : ℝ} (hx0 : 0 < x)
    (hx : x < critRadialStretch M ^ 2) : 0 < critPoly M x := by
  by_cases hle : x ≤ Real.sqrt (2 / (3 * M - 2))
  · exact critPoly_pos_on_Icc_zero_peak hM hx0.le hle
  · push Not at hle; rw [← critPoly_critRadialStretch_sq hM]
    exact strictAntiOn_critPoly_Ici_peak hM hle.le (peak_le_critRadialStretch_sq hM) hx

/-- For every `M > 2 / 3`, `critPoly M x < 0` for `critRadialStretch M ^ 2 < x`. -/
theorem critPoly_neg_of_gt_sq {M : ℝ} (hM : 2 / 3 < M) {x : ℝ}
    (hx : critRadialStretch M ^ 2 < x) : critPoly M x < 0 := by
  rw [← critPoly_critRadialStretch_sq hM]
  exact strictAntiOn_critPoly_Ici_peak hM (peak_le_critRadialStretch_sq hM)
    (le_trans (peak_le_critRadialStretch_sq hM) hx.le) hx

/-- For every `M > 2 / 3`, `1 < critRadialStretch M`. -/
theorem one_lt_critRadialStretch {M : ℝ} (hM : 2 / 3 < M) : 1 < critRadialStretch M := by
  have hpos := critRadialStretch_pos M; have h1 : critPoly M 1 = 12 := critPoly_one M
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le (show critRadialStretch M ^ 2 ≤ 1 by nlinarith) with heq | hlt
  · have := critPoly_critRadialStretch_sq hM; rw [heq, h1] at this; norm_num at this
  · linarith [critPoly_neg_of_gt_sq hM hlt, h1]

/-- Characterization of equality `lam = critRadialStretch M` for `lam > 0` via `critPoly`. -/
theorem critRadialStretch_eq_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    lam = critRadialStretch M ↔ critPoly M (lam ^ 2) = 0 := by
  refine ⟨fun h ↦ h ▸ critPoly_critRadialStretch_sq hM, fun h0 ↦ ?_⟩
  have hsq := (existsUnique_pos_critPoly_eq_zero hM).unique ⟨sq_pos_of_pos hlam, h0⟩
    ⟨sq_pos_of_pos (critRadialStretch_pos M), critPoly_critRadialStretch_sq hM⟩
  nlinarith [critRadialStretch_pos M]

/-- For `M > 2 / 3` and `lam > 0`, `critPoly M (lam ^ 2) = 0` iff `lam = critRadialStretch M`. -/
theorem critPoly_sq_eq_zero_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    critPoly M (lam ^ 2) = 0 ↔ lam = critRadialStretch M := (critRadialStretch_eq_iff hM hlam).symm

/-- For `M > 2 / 3` and `lam > 0`, `0 < critPoly M (lam ^ 2)` iff `lam < critRadialStretch M`. -/
theorem critPoly_sq_pos_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    0 < critPoly M (lam ^ 2) ↔ lam < critRadialStretch M := by
  have hpos := critRadialStretch_pos M
  refine ⟨fun hp ↦ ?_, fun hlt ↦ critPoly_pos_of_lt_sq hM (sq_pos_of_pos hlam) (by nlinarith)⟩
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hlt
  · linarith [critPoly_critRadialStretch_sq hM]
  · linarith [critPoly_neg_of_gt_sq hM (show critRadialStretch M ^ 2 < lam ^ 2 by nlinarith)]

/-- For `M > 2 / 3` and `lam > 0`, `critPoly M (lam ^ 2) < 0` iff `critRadialStretch M < lam`. -/
theorem critPoly_sq_neg_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    critPoly M (lam ^ 2) < 0 ↔ critRadialStretch M < lam := by
  have hpos := critRadialStretch_pos M
  refine ⟨fun hn ↦ ?_, fun hlt ↦ critPoly_neg_of_gt_sq hM (by nlinarith)⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith [critPoly_critRadialStretch_sq hM]
  · linarith [(critPoly_sq_pos_iff hM hlam).mpr hlt]

private lemma critPoly_sq_eq_six (M lam : ℝ) :
    critPoly M (lam ^ 2) = (2 - 3 * M) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M := by
  rw [critPoly_def]; ring

private lemma cgPrincipalBiotJac_crit_mulVec_shear {M : ℝ} (hM : 2 / 3 < M) :
    cgPrincipalBiotJac M ![critRadialStretch M, critRadialStretch M, critRadialStretch M] *ᵥ
      ![1, -1, 0] = 0 := by
  set r := critRadialStretch M; have hr : 0 < r := critRadialStretch_pos M
  have hcrit : (2 - 3 * M) * r ^ 6 + 6 * r ^ 2 + 4 + 3 * M = 0 := by
    rw [← critPoly_sq_eq_six]; exact critPoly_critRadialStretch_sq hM
  ext i; fin_cases i <;>
    simp only [mulVec, dotProduct, Fin.sum_univ_three, cgPrincipalBiotJac_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply]
  · field_simp [hr.ne']; linarith
  · field_simp [hr.ne']; linarith
  · ring

/-- Along `lam > 0`, `det (D T̂(lam, lam, lam)) = 0` iff `lam = critRadialStretch M`. -/
theorem det_cgPrincipalBiotJac_radial_eq_zero_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ}
    (hlam : 0 < lam) :
    (cgPrincipalBiotJac M ![lam, lam, lam]).det = 0 ↔ lam = critRadialStretch M := by
  rw [det_cgPrincipalBiotJac_radial M hlam.ne', ← critPoly_sq_eq_six]
  have h3M : 0 < 3 * M - 2 := by linarith
  have hMpos : 0 < M := by linarith
  have hden : 216 * lam ^ 6 ≠ 0 := by positivity
  have hfac : 5 * (3 * M - 2) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M ≠ 0 := by positivity
  rw [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
  simp only [hden, hfac, or_false]; exact critPoly_sq_eq_zero_iff hM hlam

/-- For every `M > 2 / 3`, there exists `lam > 0` with `det (D T̂(lam, lam, lam)) = 0`. -/
theorem exists_radial_det_cgPrincipalBiotJac_eq_zero {M : ℝ} (hM : 2 / 3 < M) :
    ∃ lam : ℝ, 0 < lam ∧ (cgPrincipalBiotJac M ![lam, lam, lam]).det = 0 :=
  ⟨critRadialStretch M, critRadialStretch_pos M,
    (det_cgPrincipalBiotJac_radial_eq_zero_iff hM (critRadialStretch_pos M)).mpr rfl⟩

/-- The Fréchet derivative of `cgPrincipalBiot M` at the critical radial stretch is not
invertible (its kernel contains `![1, -1, 0]`). -/
theorem not_isInvertible_fderiv_cgPrincipalBiot_at_crit {M : ℝ} (hM : 2 / 3 < M) :
    ¬ Function.Bijective
      (fderiv ℝ (cgPrincipalBiot M)
        ![critRadialStretch M, critRadialStretch M, critRadialStretch M]) := by
  have hv : ∀ i : Fin 3,
      0 < (![critRadialStretch M, critRadialStretch M, critRadialStretch M] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> exact critRadialStretch_pos M
  rw [(hasFDerivAt_cgPrincipalBiot M hv).fderiv]; intro hbij
  have hker := cgPrincipalBiotJac_crit_mulVec_shear hM
  let L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin
    (cgPrincipalBiotJac M ![critRadialStretch M, critRadialStretch M, critRadialStretch M]))
  have h0 : L ![1, -1, 0] = L 0 := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, hker, mulVec_zero]
  have h00 := congrFun (hbij.1 h0) 0; norm_num at h00

private lemma posDef_diagonal_fin3_of_pos {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) :
    (Matrix.diagonal v).PosDef := by
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff]
  refine ⟨Matrix.isSymm_diagonal v, by simpa using hv 0, ?_, ?_⟩
  · simp only [diagonal_apply]; norm_num; exact mul_pos (hv 0) (hv 1)
  · rw [det_diagonal, Fin.prod_univ_three]; exact mul_pos (mul_pos (hv 0) (hv 1)) (hv 2)

/-- **Non-invertibility of the Biot stress-stretch relation**: for every `M > 2 / 3`, there is no
map `G` differentiable at `cgBiotStress M (critRadialStretch M • 1)` satisfying
`G (cgBiotStress M U) = U` for all positive definite `U`. -/
theorem not_diffeomorph_cgBiotStress {M : ℝ} (hM : 2 / 3 < M) :
    ¬ ∃ G : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      DifferentiableAt ℝ G
        (cgBiotStress M (critRadialStretch M • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∧
        ∀ U : Matrix (Fin 3) (Fin 3) ℝ, U.PosDef → G (cgBiotStress M U) = U := by
  rintro ⟨G, hGdiff, hGinv⟩
  set r := critRadialStretch M; have hr : 0 < r := critRadialStretch_pos M
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ ![r + t, r - t, r]
  let U : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ Matrix.diagonal (γ t)
  have hγ0 : γ 0 = ![r, r, r] := by ext i; fin_cases i <;> simp [γ]
  have hU0 : U 0 = r • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, γ]
  have hv0 : ∀ i : Fin 3, 0 < (γ 0) i := by rw [hγ0]; intro i; fin_cases i <;> exact hr
  have hdiag_clm : HasDerivAt (fun t : ℝ ↦ Matrix.diagonal (cgPrincipalBiot M (γ t))) 0 0 := by
    have hγd : HasDerivAt γ ![1, -1, 0] 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact ((hasDerivAt_id' (0 : ℝ)).const_add r).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      · exact (((hasDerivAt_const (0 : ℝ) r).sub (hasDerivAt_id' (0 : ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      · exact (hasDerivAt_const (0 : ℝ) r).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hT := (hasFDerivAt_cgPrincipalBiot M hv0).comp_hasDerivAt 0 hγd
    have hT0 : LinearMap.toContinuousLinearMap (Matrix.mulVecLin (cgPrincipalBiotJac M (γ 0)))
        ![1, -1, 0] = 0 := by rw [hγ0]; exact cgPrincipalBiotJac_crit_mulVec_shear hM
    rw [hT0] at hT
    let diagLM : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
      { toFun := Matrix.diagonal, map_add' := fun x y ↦ (Matrix.diagonal_add x y).symm
        map_smul' := fun c x ↦ by simp [Matrix.diagonal_smul] }
    exact (((LinearMap.toContinuousLinearMap diagLM).hasFDerivAt.comp_hasDerivAt 0 hT
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (map_zero _)
  have hcomp_eq : (fun t : ℝ ↦ G (Matrix.diagonal (cgPrincipalBiot M (γ t)))) =ᶠ[nhds 0] U := by
    filter_upwards [Ioo_mem_nhds (show -r < 0 by linarith) hr] with t ht
    have hpos : ∀ i : Fin 3, 0 < (γ t) i := fun i ↦ by
      fin_cases i
      · change 0 < r + t; linarith [ht.1]
      · change 0 < r - t; linarith [ht.2]
      · exact hr
    rw [← cgBiotStress_diagonal_eq M hpos]; exact hGinv (U t) (posDef_diagonal_fin3_of_pos hpos)
  have hG0 : DifferentiableAt ℝ G (Matrix.diagonal (cgPrincipalBiot M (γ 0))) := by
    rw [← cgBiotStress_diagonal_eq M hv0]; simpa only [U, hU0] using hGdiff
  have hU_deriv_zero : HasDerivAt U 0 0 :=
    (((hG0.hasFDerivAt.comp_hasDerivAt 0 hdiag_clm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (map_zero _)).congr_of_eventuallyEq
      hcomp_eq.symm
  let e00 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hproj00 : HasDerivAt (fun t : ℝ ↦ U t 0 0) 0 0 :=
    ((e00.hasFDerivAt.comp_hasDerivAt 0 hU_deriv_zero).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (map_zero e00)
  have hproj00_one : HasDerivAt (fun t : ℝ ↦ U t 0 0) 1 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (by simp [U, γ] : U t 0 0 = r + t))
  have h01 : (0 : ℝ) = 1 := hproj00.unique hproj00_one; norm_num at h01

end CriticalStretchAndNonInvertibility

section PrincipalMinorsAndNonMonotonicity

/-- First leading principal minor `m_1^Biot(λ) = (D T̂(λ))_{0,0}`. -/
noncomputable def biotMinor1 (M : ℝ) (v : Fin 3 → ℝ) : ℝ := cgPrincipalBiotJac M v 0 0
theorem biotMinor1_def (M : ℝ) (v : Fin 3 → ℝ) :
    biotMinor1 M v = cgPrincipalBiotJac M v 0 0 := by rfl

/-- Second leading principal minor
`m_2^Biot(λ) = (D T̂)_{0,0} (D T̂)_{1,1} - (D T̂)_{0,1} (D T̂)_{1,0}`. -/
noncomputable def biotMinor2 (M : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  cgPrincipalBiotJac M v 0 0 * cgPrincipalBiotJac M v 1 1 -
    cgPrincipalBiotJac M v 0 1 * cgPrincipalBiotJac M v 1 0
theorem biotMinor2_def (M : ℝ) (v : Fin 3 → ℝ) :
    biotMinor2 M v = cgPrincipalBiotJac M v 0 0 * cgPrincipalBiotJac M v 1 1 -
      cgPrincipalBiotJac M v 0 1 * cgPrincipalBiotJac M v 1 0 := by rfl

/-- Third leading principal minor `m_3^Biot(λ) = det (D T̂(λ))`. -/
noncomputable def biotMinor3 (M : ℝ) (v : Fin 3 → ℝ) : ℝ := (cgPrincipalBiotJac M v).det
theorem biotMinor3_def (M : ℝ) (v : Fin 3 → ℝ) :
    biotMinor3 M v = (cgPrincipalBiotJac M v).det := by rfl

/-- Explicit radial formula for `biotMinor1` when `lam ≠ 0`. -/
theorem biotMinor1_radial (M : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    biotMinor1 M ![lam, lam, lam] =
      ((1 / 6 : ℝ) * (3 * M - 2) * (lam ^ 6 + 1) + lam ^ 2 + 1) / lam ^ 2 := by
  rw [biotMinor1_def]
  simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [hlam]; ring

/-- Explicit radial formula for `biotMinor2` when `lam ≠ 0`. -/
theorem biotMinor2_radial (M : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    biotMinor2 M ![lam, lam, lam] =
      (3 * (3 * M - 2) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M) *
        ((2 - 3 * M) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M) / (36 * lam ^ 4) := by
  rw [biotMinor2_def]
  simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [hlam]; ring

/-- Explicit radial formula for `biotMinor3` when `lam ≠ 0`. -/
theorem biotMinor3_radial (M : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    biotMinor3 M ![lam, lam, lam] =
      ((2 - 3 * M) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M) ^ 2 *
        (5 * (3 * M - 2) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M) / (216 * lam ^ 6) :=
  det_cgPrincipalBiotJac_radial M hlam

/-- For `M > 2 / 3` and `lam > 0`, `0 < biotMinor1 M ![lam, lam, lam]`. -/
theorem biotMinor1_radial_pos {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    0 < biotMinor1 M ![lam, lam, lam] := by
  rw [biotMinor1_radial M hlam.ne']; have h3M : 0 < 3 * M - 2 := by linarith
  positivity

/-- For `M > 2 / 3` and `lam > 0`, `0 < biotMinor2 M ![lam, lam, lam] ↔ lam < critRadialStretch M`.
-/
theorem biotMinor2_radial_pos_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    0 < biotMinor2 M ![lam, lam, lam] ↔ lam < critRadialStretch M := by
  rw [biotMinor2_radial M hlam.ne', ← critPoly_sq_eq_six]
  have h3M : 0 < 3 * M - 2 := by linarith
  have hMpos : 0 < M := by linarith
  rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (by positivity)]
  exact critPoly_sq_pos_iff hM hlam

/-- For `M > 2 / 3` and `lam > 0`, `biotMinor2 M ![lam, lam, lam] = 0 ↔ lam = critRadialStretch M`.
-/
theorem biotMinor2_radial_eq_zero_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    biotMinor2 M ![lam, lam, lam] = 0 ↔ lam = critRadialStretch M := by
  rw [biotMinor2_radial M hlam.ne', ← critPoly_sq_eq_six]
  have h3M : 0 < 3 * M - 2 := by linarith
  have hMpos : 0 < M := by linarith
  have hfac : 3 * (3 * M - 2) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M ≠ 0 := by positivity
  have hden : 36 * lam ^ 4 ≠ 0 := by positivity
  rw [div_eq_zero_iff, mul_eq_zero]; simp only [hden, or_false, hfac, false_or]
  exact critPoly_sq_eq_zero_iff hM hlam

/-- For `M > 2 / 3` and `lam > 0`, `biotMinor2 M ![lam, lam, lam] < 0 ↔ critRadialStretch M < lam`.
-/
theorem biotMinor2_radial_neg_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    biotMinor2 M ![lam, lam, lam] < 0 ↔ critRadialStretch M < lam := by
  rw [biotMinor2_radial M hlam.ne', ← critPoly_sq_eq_six]
  have h3M : 0 < 3 * M - 2 := by linarith
  have hMpos : 0 < M := by linarith
  have hfac : 0 < 3 * (3 * M - 2) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M := by positivity
  have hden : 0 < 36 * lam ^ 4 := by positivity
  rw [div_neg_iff]
  refine ⟨?_, fun hlt ↦ Or.inr ⟨mul_neg_of_pos_of_neg hfac ((critPoly_sq_neg_iff hM hlam).mpr hlt),
    hden⟩⟩
  rintro (⟨_, hneg_den⟩ | ⟨hneg_num, _⟩)
  · linarith
  · exact (critPoly_sq_neg_iff hM hlam).mp (by nlinarith)

/-- For `M > 2 / 3` and `lam > 0`, `0 < biotMinor3 M ![lam, lam, lam] ↔ lam ≠ critRadialStretch M`.
-/
theorem biotMinor3_radial_pos_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    0 < biotMinor3 M ![lam, lam, lam] ↔ lam ≠ critRadialStretch M := by
  rw [biotMinor3_radial M hlam.ne', ← critPoly_sq_eq_six]
  have h3M : 0 < 3 * M - 2 := by linarith
  have hMpos : 0 < M := by linarith
  rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_right (by positivity),
    sq_pos_iff]
  exact (critPoly_sq_eq_zero_iff hM hlam).not

/-- For `M > 2 / 3` and `lam > 0`, `biotMinor3 M ![lam, lam, lam] = 0 ↔ lam = critRadialStretch M`.
-/
theorem biotMinor3_radial_eq_zero_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    biotMinor3 M ![lam, lam, lam] = 0 ↔ lam = critRadialStretch M :=
  det_cgPrincipalBiotJac_radial_eq_zero_iff hM hlam

/-- Sign table for the three leading principal minors along the radial ray `lam > 0`. -/
theorem biotMinors_radial_signs {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    (lam < critRadialStretch M → 0 < biotMinor1 M ![lam, lam, lam] ∧
      0 < biotMinor2 M ![lam, lam, lam] ∧ 0 < biotMinor3 M ![lam, lam, lam]) ∧
    (lam = critRadialStretch M → 0 < biotMinor1 M ![lam, lam, lam] ∧
      biotMinor2 M ![lam, lam, lam] = 0 ∧ biotMinor3 M ![lam, lam, lam] = 0) ∧
    (critRadialStretch M < lam → 0 < biotMinor1 M ![lam, lam, lam] ∧
      biotMinor2 M ![lam, lam, lam] < 0 ∧ 0 < biotMinor3 M ![lam, lam, lam]) :=
  ⟨fun hlt ↦ ⟨biotMinor1_radial_pos hM hlam, (biotMinor2_radial_pos_iff hM hlam).mpr hlt,
      (biotMinor3_radial_pos_iff hM hlam).mpr hlt.ne⟩,
    fun heq ↦ ⟨biotMinor1_radial_pos hM hlam, (biotMinor2_radial_eq_zero_iff hM hlam).mpr heq,
      (biotMinor3_radial_eq_zero_iff hM hlam).mpr heq⟩,
    fun hgt ↦ ⟨biotMinor1_radial_pos hM hlam, (biotMinor2_radial_neg_iff hM hlam).mpr hgt,
      (biotMinor3_radial_pos_iff hM hlam).mpr hgt.ne'⟩⟩

/-- Sylvester characterization of positive definiteness of `D T̂(lam, lam, lam)` along `lam > 0`. -/
theorem posDef_cgPrincipalBiotJac_radial_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ} (hlam : 0 < lam) :
    (cgPrincipalBiotJac M ![lam, lam, lam]).PosDef ↔ lam < critRadialStretch M := by
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff]
  exact ⟨fun ⟨_, _, h2, _⟩ ↦ (biotMinor2_radial_pos_iff hM hlam).mp
      (by simpa only [biotMinor2_def] using h2),
    fun hlt ↦ ⟨cgPrincipalBiotJac_isSymm M _, biotMinor1_radial_pos hM hlam,
      (biotMinor2_radial_pos_iff hM hlam).mpr hlt,
      (biotMinor3_radial_pos_iff hM hlam).mpr hlt.ne⟩⟩

private lemma quadForm_cgPrincipalBiotJac_radial (M : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (cgPrincipalBiotJac M ![lam, lam, lam] *ᵥ x) =
      (critPoly M (lam ^ 2) / (6 * lam ^ 2)) *
          ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) / 3 +
        ((5 * (3 * M - 2) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M) / (18 * lam ^ 2)) *
          (x 0 + x 1 + x 2) ^ 2 := by
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, cgPrincipalBiotJac_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, critPoly_def]; field_simp [hlam]; ring

private lemma quadForm_cgPrincipalBiotJac_radial_shear (M : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    star (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ (cgPrincipalBiotJac M ![lam, lam, lam] *ᵥ ![1, -1, 0]) =
      critPoly M (lam ^ 2) / (3 * lam ^ 2) := by
  rw [quadForm_cgPrincipalBiotJac_radial M hlam]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

/-- Along `lam > 0`, `D T̂(lam, lam, lam)` is positive semidefinite iff `lam ≤ critRadialStretch M`.
-/
theorem posSemidef_cgPrincipalBiotJac_radial_iff {M : ℝ} (hM : 2 / 3 < M) {lam : ℝ}
    (hlam : 0 < lam) :
    (cgPrincipalBiotJac M ![lam, lam, lam]).PosSemidef ↔ lam ≤ critRadialStretch M := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hquad⟩; by_contra hgt; push Not at hgt
    have hq := hquad ![1, -1, 0]
    rw [quadForm_cgPrincipalBiotJac_radial_shear M hlam.ne'] at hq
    linarith [div_neg_of_neg_of_pos ((critPoly_sq_neg_iff hM hlam).mpr hgt)
      (show 0 < 3 * lam ^ 2 by positivity)]
  · intro hle
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (cgPrincipalBiotJac_isSymm M _), fun x ↦ ?_⟩
    rw [quadForm_cgPrincipalBiotJac_radial M hlam.ne']
    have h3M : 0 < 3 * M - 2 := by linarith
    have hMpos : 0 < M := by linarith
    have hcp : 0 ≤ critPoly M (lam ^ 2) := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact (critPoly_critRadialStretch_sq hM).ge
      · exact ((critPoly_sq_pos_iff hM hlam).mpr hlt).le
    have hfac : 0 ≤ 5 * (3 * M - 2) * lam ^ 6 + 6 * lam ^ 2 + 4 + 3 * M := by positivity
    positivity

/-- For `M > 2 / 3` and any `lam > critRadialStretch M`, `cgPrincipalBiotJac M ![lam, lam, lam]`
has strictly negative quadratic form along `![1, -1, 0]` and is not positive semidefinite. -/
theorem not_posSemidef_cgPrincipalBiotJac_of_gt {M : ℝ} (hM : 2 / 3 < M) (lam : ℝ)
    (hlam : critRadialStretch M < lam) :
    star (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ (cgPrincipalBiotJac M ![lam, lam, lam] *ᵥ ![1, -1, 0]) < 0 ∧
      ¬ (cgPrincipalBiotJac M ![lam, lam, lam]).PosSemidef := by
  have hpos : 0 < lam := lt_trans (critRadialStretch_pos M) hlam
  have hneg : star (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ
      (cgPrincipalBiotJac M ![lam, lam, lam] *ᵥ ![1, -1, 0]) < 0 := by
    rw [quadForm_cgPrincipalBiotJac_radial_shear M hpos.ne']
    exact div_neg_of_neg_of_pos ((critPoly_sq_neg_iff hM hpos).mpr hlam) (by positivity)
  exact ⟨hneg, fun hpsd ↦ not_le_of_gt hneg
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![1, -1, 0])⟩

/-- **Non-monotonicity of the principal Biot stress map**: for every `M > 2 / 3`, there exist
strictly positive stretch vectors `x, y ∈ ℝ₊³` such that
`(cgPrincipalBiot M x - cgPrincipalBiot M y) ⬝ᵥ (x - y) < 0`. -/
theorem not_monotone_cgPrincipalBiot {M : ℝ} (hM : 2 / 3 < M) :
    ∃ x y : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      (cgPrincipalBiot M x - cgPrincipalBiot M y) ⬝ᵥ (x - y) < 0 := by
  set r := critRadialStretch M + 1
  have hr_gt : critRadialStretch M < r := by linarith
  have hr_pos : 0 < r := lt_trans (critRadialStretch_pos M) hr_gt
  let g : ℝ → ℝ := fun t ↦
    1 + (3 * M + 4) / (6 * (r ^ 2 - t ^ 2)) - (3 * M - 2) * r ^ 2 * (r ^ 2 - t ^ 2) / 6
  have hg0_neg : g 0 < 0 := by
    rw [show g 0 = critPoly M (r ^ 2) / (6 * r ^ 2) by
      simp only [g, critPoly_def]; field_simp [hr_pos.ne']; ring]
    exact div_neg_of_neg_of_pos ((critPoly_sq_neg_iff hM hr_pos).mpr hr_gt) (by positivity)
  have hg_cont : ContinuousAt g 0 := by
    have hden : (6 : ℝ) * (r ^ 2 - (0 : ℝ) ^ 2) ≠ 0 := by
      have hpos6 : 0 < 6 * r ^ 2 := by positivity
      linarith [show (6 : ℝ) * (r ^ 2 - (0 : ℝ) ^ 2) = 6 * r ^ 2 by ring]
    fun_prop (disch := assumption)
  have hev_ball : ∀ᶠ t in nhds (0 : ℝ), |t| < r := by
    have hmem : Set.Iio r ∈ nhds (|(0 : ℝ)|) := by rw [abs_zero]; exact Iio_mem_nhds hr_pos
    exact continuous_abs.continuousAt.eventually hmem
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hg_cont.eventually (gt_mem_nhds hg0_neg)).and hev_ball)
  let t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδpos
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδpos
  obtain ⟨hgt, htab⟩ := hδ hdist
  have hrt1 : 0 < r + t := by linarith [abs_lt.mp htab]
  have hrt2 : 0 < r - t := by linarith [abs_lt.mp htab]
  refine ⟨![r + t, r - t, r], ![r, r, r],
    fun i ↦ by fin_cases i <;> first | exact hrt1 | exact hrt2 | exact hr_pos,
    fun i ↦ by fin_cases i <;> exact hr_pos, ?_⟩
  have hf_eq : (cgPrincipalBiot M ![r + t, r - t, r] - cgPrincipalBiot M ![r, r, r]) ⬝ᵥ
      (![r + t, r - t, r] - ![r, r, r]) = 2 * t ^ 2 * g t := by
    simp only [g, dotProduct, Pi.sub_apply, Fin.sum_univ_three, cgPrincipalBiot_apply_zero,
      cgPrincipalBiot_apply_one, cgPrincipalBiot_apply_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hne : r ^ 2 - t ^ 2 ≠ 0 := by
      rw [show r ^ 2 - t ^ 2 = (r + t) * (r - t) by ring]; exact mul_ne_zero hrt1.ne' hrt2.ne'
    field_simp [hrt1.ne', hrt2.ne', hne, hr_pos.ne']; ring
  rw [hf_eq]; exact mul_neg_of_pos_of_neg (by positivity) hgt

/-- **Non-monotonicity of the Biot stress-stretch relation**: for every `M > 2 / 3`, there exist
symmetric positive definite tensors `U, V` such that
`⟪cgBiotStress M U - cgBiotStress M V, U - V⟫_ℝ < 0`. -/
theorem not_hilbertMonotone_cgBiotStress {M : ℝ} (hM : 2 / 3 < M) :
    ∃ U V : Matrix (Fin 3) (Fin 3) ℝ, U.PosDef ∧ V.PosDef ∧
      ⟪cgBiotStress M U - cgBiotStress M V, U - V⟫_ℝ < 0 := by
  obtain ⟨x, y, hx, hy, hneg⟩ := not_monotone_cgPrincipalBiot hM
  refine ⟨Matrix.diagonal x, Matrix.diagonal y,
    posDef_diagonal_fin3_of_pos hx, posDef_diagonal_fin3_of_pos hy, ?_⟩
  rw [cgBiotStress_diagonal_eq M hx, cgBiotStress_diagonal_eq M hy,
    frobenius_real_inner_eq_sum_mul]
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3,
      (Matrix.diagonal (cgPrincipalBiot M x) - Matrix.diagonal (cgPrincipalBiot M y)) i j *
        (Matrix.diagonal x - Matrix.diagonal y) i j =
      (cgPrincipalBiot M x - cgPrincipalBiot M y) ⬝ᵥ (x - y) := by
    simp only [Fin.sum_univ_three, Matrix.sub_apply, diagonal_apply, dotProduct, Pi.sub_apply]
    norm_num
  rwa [hsum]

end PrincipalMinorsAndNonMonotonicity

end Papers.arxiv_2408_03821
