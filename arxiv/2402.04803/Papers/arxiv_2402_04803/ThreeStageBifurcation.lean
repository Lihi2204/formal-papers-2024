module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Sanz, Rafael Bravo de la Parra, Marcos
   Marvá, Eva Sánchez, "Non-linear population discrete models with two time scales: re-scaling
   of part of the slow process", arXiv:2402.04803, https://arxiv.org/abs/2402.04803, DOI:
   https://doi.org/10.1186/s13662-019-2303-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2402_04803.ThreeStageDefs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Stability and Uniform Persistence of Three-Stage Reduced Systems

Formalization of Proposition 1 (`\label{pr1}`, lines 1113–1127) from Section 4
of Sanz, Bravo de la Parra, Marvá, and Sánchez, *Non-linear population discrete models with two time
scales: re-scaling of part of the slow process* (`arXiv:2402.04803v1`, DOI
`10.1186/s13662-019-2303-1`), for both the slow-survival reduced system `\eqref{mod41a}`
(`slowReducedMap`) and the fast-survival reduced system `\eqref{mod42a}` (`fastReducedMap`). All
theorems are proved unconditionally under standard Lean axioms. (Proposition 2 `\label{pr2}` is
formalized in `Papers.arxiv_2402_04803.ThreeStageSyncBifurcation`.)

## Main declarations

- `Papers.arxiv_2402_04803.nonnegCone3`, `IsUniformlyPersistentAtZero`: nonnegative cone
  `\mathbf{R}_+^3` and uniform persistence with respect to the extinction equilibrium `0`.
- `Papers.arxiv_2402_04803.slowReducedMap_zero`,
  `Papers.arxiv_2402_04803.fastReducedMap_zero`: extinction equilibrium fixed points.
- `Papers.arxiv_2402_04803.slowReducedMap_isDiscreteLocallyAsymptoticallyStable_zero`,
  `Papers.arxiv_2402_04803.fastReducedMap_isDiscreteLocallyAsymptoticallyStable_zero`,
  `Papers.arxiv_2402_04803.slowReducedMap_not_isDiscreteLyapunovStable_zero`,
  `Papers.arxiv_2402_04803.fastReducedMap_not_isDiscreteLyapunovStable_zero`,
  `Papers.arxiv_2402_04803.slowReducedMap_isUniformlyPersistentAtZero`,
  `Papers.arxiv_2402_04803.fastReducedMap_isUniformlyPersistentAtZero`,
  `Papers.arxiv_2402_04803.slowReducedMap_prop1`,
  `Papers.arxiv_2402_04803.fastReducedMap_prop1`: Proposition 1 for
  `\eqref{mod41a}` and `\eqref{mod42a}`.

## Source correspondence

Corresponds to `ADE2019.tex`, Section 4 (`\label{sec4}`,
lines 1038–1127): Proposition 1 (`\label{pr1}`, lines 1116–1127).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_04803

open Filter Matrix Polynomial
open scoped Topology

/-! ### 1. Two-term Beverton-Holt density dependence and rational Taylor bounds -/

private def twoTermBH (α₀ β₀ α₁ β₁ y : ℝ) : ℝ :=
  α₀ / (1 + β₀ * y) + α₁ / (1 + β₁ * y)

private def twoTermBHDeriv (α₀ β₀ α₁ β₁ y : ℝ) : ℝ :=
  -(α₀ * β₀ / (1 + β₀ * y) ^ 2 + α₁ * β₁ / (1 + β₁ * y) ^ 2)

private lemma twoTermBH_zero {α₀ β₀ α₁ β₁ : ℝ} (hsum : α₀ + α₁ = 1) :
    twoTermBH α₀ β₀ α₁ β₁ 0 = 1 := by
  simp [twoTermBH, hsum]

private lemma twoTermBH_pos {α₀ β₀ α₁ β₁ y : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hy : 0 ≤ y) :
    0 < twoTermBH α₀ β₀ α₁ β₁ y :=
  add_pos (div_pos hα₀ (by nlinarith)) (div_pos hα₁ (by nlinarith))

private lemma twoTermBH_le_one {α₀ β₀ α₁ β₁ y : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hsum : α₀ + α₁ = 1) (hy : 0 ≤ y) :
    twoTermBH α₀ β₀ α₁ β₁ y ≤ 1 := by
  have hd₀ : 1 ≤ 1 + β₀ * y := by nlinarith
  have hd₁ : 1 ≤ 1 + β₁ * y := by nlinarith
  have h0 : α₀ / (1 + β₀ * y) ≤ α₀ := div_le_self hα₀.le hd₀
  have h1 : α₁ / (1 + β₁ * y) ≤ α₁ := div_le_self hα₁.le hd₁
  dsimp only [twoTermBH]; linarith

private lemma mul_twoTermBH_le {α₀ β₀ α₁ β₁ y : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hy : 0 ≤ y) :
    y * twoTermBH α₀ β₀ α₁ β₁ y ≤ α₀ / β₀ + α₁ / β₁ := by
  have hd₀ : 0 < 1 + β₀ * y := by nlinarith
  have hd₁ : 0 < 1 + β₁ * y := by nlinarith
  have h0 : y * (α₀ / (1 + β₀ * y)) ≤ α₀ / β₀ := by
    rw [← mul_div_assoc, div_le_div_iff₀ hd₀ hβ₀]
    nlinarith
  have h1 : y * (α₁ / (1 + β₁ * y)) ≤ α₁ / β₁ := by
    rw [← mul_div_assoc, div_le_div_iff₀ hd₁ hβ₁]
    nlinarith
  dsimp only [twoTermBH]; linarith

private lemma hasDerivAt_twoTermBH {α₀ β₀ α₁ β₁ y : ℝ}
    (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) (hy : 0 ≤ y) :
    HasDerivAt (twoTermBH α₀ β₀ α₁ β₁) (twoTermBHDeriv α₀ β₀ α₁ β₁ y) y := by
  have hd₀ : 1 + β₀ * y ≠ 0 := by nlinarith
  have hd₁ : 1 + β₁ * y ≠ 0 := by nlinarith
  have hl₀ : HasDerivAt (fun t : ℝ => 1 + β₀ * t) β₀ y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_add ((hasDerivAt_id y).const_mul β₀)
  have hl₁ : HasDerivAt (fun t : ℝ => 1 + β₁ * t) β₁ y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_add ((hasDerivAt_id y).const_mul β₁)
  have hq₀ := (hasDerivAt_const y α₀).fun_div hl₀ hd₀
  have hq₁ := (hasDerivAt_const y α₁).fun_div hl₁ hd₁
  refine (hq₀.fun_add hq₁).congr_deriv ?_
  dsimp only [twoTermBHDeriv]; ring

private lemma twoTermBH_quadratic_bound {α₀ β₀ α₁ β₁ y : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hsum : α₀ + α₁ = 1) (hy : 0 ≤ y) :
    0 ≤ twoTermBH α₀ β₀ α₁ β₁ y - (1 + twoTermBHDeriv α₀ β₀ α₁ β₁ 0 * y) ∧
      twoTermBH α₀ β₀ α₁ β₁ y - (1 + twoTermBHDeriv α₀ β₀ α₁ β₁ 0 * y) ≤
        (α₀ * β₀ ^ 2 + α₁ * β₁ ^ 2) * y ^ 2 := by
  have hd₀ : 0 < 1 + β₀ * y := by nlinarith
  have hd₁ : 0 < 1 + β₁ * y := by nlinarith
  have hid :
      twoTermBH α₀ β₀ α₁ β₁ y - (1 + twoTermBHDeriv α₀ β₀ α₁ β₁ 0 * y) =
        (α₀ * β₀ ^ 2 / (1 + β₀ * y) + α₁ * β₁ ^ 2 / (1 + β₁ * y)) * y ^ 2 := by
    have ht₀ : α₀ / (1 + β₀ * y) - (α₀ - α₀ * β₀ * y) =
        α₀ * β₀ ^ 2 / (1 + β₀ * y) * y ^ 2 := by
      field_simp [hd₀.ne']; ring
    have ht₁ : α₁ / (1 + β₁ * y) - (α₁ - α₁ * β₁ * y) =
        α₁ * β₁ ^ 2 / (1 + β₁ * y) * y ^ 2 := by
      field_simp [hd₁.ne']; ring
    dsimp only [twoTermBH, twoTermBHDeriv]
    simp only [mul_zero, add_zero, one_pow, div_one]
    linarith [ht₀, ht₁, hsum]
  rw [hid]
  refine ⟨mul_nonneg (add_nonneg (div_nonneg (by positivity) hd₀.le)
    (div_nonneg (by positivity) hd₁.le)) (sq_nonneg y), ?_⟩
  have h0 : α₀ * β₀ ^ 2 / (1 + β₀ * y) ≤ α₀ * β₀ ^ 2 :=
    div_le_self (by positivity) (by nlinarith)
  have h1 : α₁ * β₁ ^ 2 / (1 + β₁ * y) ≤ α₁ * β₁ ^ 2 :=
    div_le_self (by positivity) (by nlinarith)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)

private lemma twoTermBHDeriv_linear_bound {α₀ β₀ α₁ β₁ y : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hy : 0 ≤ y) :
    0 ≤ twoTermBHDeriv α₀ β₀ α₁ β₁ y - twoTermBHDeriv α₀ β₀ α₁ β₁ 0 ∧
      twoTermBHDeriv α₀ β₀ α₁ β₁ y - twoTermBHDeriv α₀ β₀ α₁ β₁ 0 ≤
        2 * (α₀ * β₀ ^ 2 + α₁ * β₁ ^ 2) * y := by
  have hd₀ : 0 < 1 + β₀ * y := by nlinarith
  have hd₁ : 0 < 1 + β₁ * y := by nlinarith
  have hid :
      twoTermBHDeriv α₀ β₀ α₁ β₁ y - twoTermBHDeriv α₀ β₀ α₁ β₁ 0 =
        (α₀ * β₀ ^ 2 * (2 + β₀ * y) / (1 + β₀ * y) ^ 2 +
          α₁ * β₁ ^ 2 * (2 + β₁ * y) / (1 + β₁ * y) ^ 2) * y := by
    dsimp only [twoTermBHDeriv]
    field_simp [hd₀.ne', hd₁.ne']
    ring
  rw [hid]
  refine ⟨mul_nonneg (add_nonneg (div_nonneg (by positivity) (sq_nonneg _))
    (div_nonneg (by positivity) (sq_nonneg _))) hy, ?_⟩
  have h0 : α₀ * β₀ ^ 2 * (2 + β₀ * y) / (1 + β₀ * y) ^ 2 ≤ 2 * (α₀ * β₀ ^ 2) := by
    rw [div_le_iff₀ (sq_pos_of_pos hd₀)]
    have hnn1 : 0 ≤ α₀ * β₀ ^ 3 * y := by positivity
    have hnn2 : 0 ≤ α₀ * β₀ ^ 4 * y ^ 2 := by positivity
    linarith [show 2 * (α₀ * β₀ ^ 2) * (1 + β₀ * y) ^ 2 =
      α₀ * β₀ ^ 2 * (2 + β₀ * y) + 3 * (α₀ * β₀ ^ 3 * y) + 2 * (α₀ * β₀ ^ 4 * y ^ 2) by ring]
  have h1 : α₁ * β₁ ^ 2 * (2 + β₁ * y) / (1 + β₁ * y) ^ 2 ≤ 2 * (α₁ * β₁ ^ 2) := by
    rw [div_le_iff₀ (sq_pos_of_pos hd₁)]
    have hnn1 : 0 ≤ α₁ * β₁ ^ 3 * y := by positivity
    have hnn2 : 0 ≤ α₁ * β₁ ^ 4 * y ^ 2 := by positivity
    linarith [show 2 * (α₁ * β₁ ^ 2) * (1 + β₁ * y) ^ 2 =
      α₁ * β₁ ^ 2 * (2 + β₁ * y) + 3 * (α₁ * β₁ ^ 3 * y) + 2 * (α₁ * β₁ ^ 4 * y ^ 2) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) hy

/-! ### 2. 3D spectral, cubic polynomial, and eigenvalue-cone lemmas -/

private lemma monic_cubic_eq_prod_of_roots {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hr₁ : P.eval r₁ = 0) (hr₂ : P.eval r₂ = 0) (hr₃ : P.eval r₃ = 0) :
    P = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  let Q : ℝ[X] := (X - C r₁) * (X - C r₂) * (X - C r₃)
  have hQmon : Q.Monic :=
    ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).mul (monic_X_sub_C r₃)
  have hQdeg : Q.natDegree = 3 := by
    dsimp only [Q]
    rw [natDegree_mul ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).ne_zero
      (monic_X_sub_C r₃).ne_zero,
      natDegree_mul (monic_X_sub_C r₁).ne_zero (monic_X_sub_C r₂).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hcoeff3 : (P - Q).coeff 3 = 0 := by
    rw [coeff_sub, ← hdeg, hmon.coeff_natDegree, hdeg, ← hQdeg, hQmon.coeff_natDegree, sub_self]
  have hsub_deg_le : (P - Q).natDegree ≤ 3 :=
    (natDegree_sub_le P Q).trans (by rw [hdeg, hQdeg]; exact le_of_eq (max_self 3))
  have hsub_deg_lt : (P - Q).natDegree < 3 := by
    refine lt_of_le_of_ne hsub_deg_le fun h3 => ?_
    have hlc := leadingCoeff_ne_zero.mpr hsub_ne
    rw [leadingCoeff, h3, hcoeff3] at hlc
    exact hlc rfl
  have hroots_sub : ∀ r ∈ ({r₁, r₂, r₃} : Finset ℝ), (P - Q).eval r = 0 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> simp [Q, hr₁, hr₂, hr₃]
  have hcard : ({r₁, r₂, r₃} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hle := card_le_degree_of_subset_roots (p := P - Q) (Z := ({r₁, r₂, r₃} : Finset ℝ))
    (fun r hr => (mem_roots hsub_ne).mpr (IsRoot.def.mpr (hroots_sub r hr)))
  omega

private lemma isSchurStable_of_charpoly_eq_prod {J : Matrix (Fin 3) (Fin 3) ℝ}
    {r₁ r₂ r₃ : ℝ} (hr₁ : |r₁| < 1) (hr₂ : |r₂| < 1) (hr₃ : |r₃| < 1)
    (hcp : J.charpoly = (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    J.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let JC : Matrix (Fin 3) (Fin 3) ℂ := J.map Complex.ofRealHom
  have hcpC : JC.charpoly =
      (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) * (X - C (r₃ : ℂ)) := by
    have hmap := Matrix.charpoly_map J Complex.ofRealHom
    rw [hmap, hcp]
    simp [Polynomial.map_mul, Polynomial.map_sub]
  have haeval_zero : Polynomial.aeval JC JC.charpoly = 0 := Matrix.aeval_self_charpoly JC
  rw [hcpC] at haeval_zero
  simp only [map_mul, map_sub, aeval_X, aeval_C] at haeval_zero
  have hv_prod :
      ((JC - Matrix.scalar (Fin 3) (r₁ : ℂ)) *
        (JC - Matrix.scalar (Fin 3) (r₂ : ℂ)) *
        (JC - Matrix.scalar (Fin 3) (r₃ : ℂ))) *ᵥ v = 0 := by
    have h0 : (0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v = 0 := Matrix.zero_mulVec v
    rw [← haeval_zero] at h0
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal] using h0
  have hstep : ∀ (r : ℝ) (w : Fin 3 → ℂ), JC *ᵥ w = μ • w →
      (JC - Matrix.scalar (Fin 3) (r : ℂ)) *ᵥ w = (μ - (r : ℂ)) • w := by
    intro r w hw
    ext i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hwi : (JC *ᵥ w) i = μ * w i := congr_fun hw i
    rw [hwi]; ring
  have hv3 := hstep r₃ v hv_eig
  have hv23 : ((JC - Matrix.scalar (Fin 3) (r₂ : ℂ)) *
      (JC - Matrix.scalar (Fin 3) (r₃ : ℂ))) *ᵥ v =
      ((μ - (r₂ : ℂ)) * (μ - (r₃ : ℂ))) • v := by
    rw [← Matrix.mulVec_mulVec, hv3, Matrix.mulVec_smul, hstep r₂ v hv_eig, smul_smul,
      mul_comm (μ - (r₃ : ℂ))]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv23, Matrix.mulVec_smul, hstep r₁ v hv_eig,
    smul_smul] at hv_prod
  have hscalar_zero : (μ - (r₁ : ℂ)) * (μ - (r₂ : ℂ)) * (μ - (r₃ : ℂ)) = 0 := by
    by_contra hnz
    apply hv_ne
    ext i
    have hi := congr_fun hv_prod i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by intro h; apply hnz; linear_combination h)
  rcases mul_eq_zero.mp hscalar_zero with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hμ1 : μ = (r₁ : ℂ) := sub_eq_zero.mp h1
      rw [hμ1, Complex.norm_real, Real.norm_eq_abs]; exact hr₁
    · have hμ2 : μ = (r₂ : ℂ) := sub_eq_zero.mp h2
      rw [hμ2, Complex.norm_real, Real.norm_eq_abs]; exact hr₂
  · have hμ3 : μ = (r₃ : ℂ) := sub_eq_zero.mp h3
    rw [hμ3, Complex.norm_real, Real.norm_eq_abs]; exact hr₃

private lemma not_isDiscreteLyapunovStable_of_three_real_eigenvalues
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {xstar : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    {lam₁ lam₂ lam₃ : ℝ} (h12 : lam₁ ≠ lam₂) (h13 : lam₁ ≠ lam₃) (h23 : lam₂ ≠ lam₃)
    (hlam₁ : 1 < |lam₁|) (hlam₂ : |lam₂| ≤ 1) (hlam₃ : |lam₃| ≤ 1)
    {v₁ v₂ v₃ : Fin 3 → ℝ} (hv₁_ne : v₁ ≠ 0) (hv₂_ne : v₂ ≠ 0) (hv₃_ne : v₃ ≠ 0)
    (heig₁ : J *ᵥ v₁ = lam₁ • v₁) (heig₂ : J *ᵥ v₂ = lam₂ • v₂)
    (heig₃ : J *ᵥ v₃ = lam₃ • v₃) :
    ¬ Dynamics.IsDiscreteLyapunovStable f xstar := by
  have hlin : LinearIndependent ℝ ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • v₁ + g 1 • v₂ + g 2 • v₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hJg : J *ᵥ (g 0 • v₁ + g 1 • v₂ + g 2 • v₃) = 0 := by rw [hsum, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, heig₁, heig₂, heig₃] at hJg
    have hstep1 : (g 0 * (lam₁ - lam₃)) • v₁ + (g 1 * (lam₂ - lam₃)) • v₂ = 0 := by
      ext i
      have hi1 := congr_fun hsum i
      have hi2 := congr_fun hJg i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
      linear_combination hi2 - lam₃ * hi1
    have hJstep1 : J *ᵥ ((g 0 * (lam₁ - lam₃)) • v₁ + (g 1 * (lam₂ - lam₃)) • v₂) = 0 := by
      rw [hstep1, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heig₁, heig₂] at hJstep1
    have hstep2 : (g 0 * (lam₁ - lam₃) * (lam₁ - lam₂)) • v₁ = 0 := by
      ext i
      have hi1 := congr_fun hstep1 i
      have hi2 := congr_fun hJstep1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
      linear_combination hi2 - lam₂ * hi1
    have hg0 : g 0 = 0 := by
      rcases smul_eq_zero.mp hstep2 with hc | hv0
      · have hne1 : lam₁ - lam₃ ≠ 0 := sub_ne_zero.mpr h13
        have hne2 : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr h12
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hne2)).resolve_right hne1
      · exact absurd hv0 hv₁_ne
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_mul, zero_smul, zero_add] at hstep1
      rcases smul_eq_zero.mp hstep1 with hc | hv0
      · exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr h23)
      · exact absurd hv0 hv₂_ne
    have hg2 : g 2 = 0 := by
      rw [hg0, hg1, zero_smul, zero_smul, zero_add, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hv₃_ne
    intro i; fin_cases i <;> assumption
  have hfinrank : Fintype.card (Fin 3) = Module.finrank ℝ (Fin 3 → ℝ) := by simp
  let b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hlin hfinrank
  have hb0 : b 0 = v₁ := by simp [b]
  have hb1 : b 1 = v₂ := by simp [b]
  have hb2 : b 2 = v₃ := by simp [b]
  let c₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := (b.coord 0).toContinuousLinearMap
  let c₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := (b.coord 1).toContinuousLinearMap
  let c₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := (b.coord 2).toContinuousLinearMap
  have hdecomp : ∀ z : Fin 3 → ℝ, z = c₀ z • v₁ + c₁ z • v₂ + c₂ z • v₃ := by
    intro z
    have hsum := b.sum_repr z
    rw [Fin.sum_univ_three, hb0, hb1, hb2] at hsum
    simpa [c₀, c₁, c₂, add_assoc] using hsum.symm
  have hc_v1 : c₀ v₁ = 1 ∧ c₁ v₁ = 0 ∧ c₂ v₁ = 0 := by
    rw [← hb0]; simp [c₀, c₁, c₂, Module.Basis.coord_apply]
  have hc_v2 : c₀ v₂ = 0 ∧ c₁ v₂ = 1 ∧ c₂ v₂ = 0 := by
    rw [← hb1]; simp [c₀, c₁, c₂, Module.Basis.coord_apply]
  have hc_v3 : c₀ v₃ = 0 ∧ c₁ v₃ = 0 ∧ c₂ v₃ = 1 := by
    rw [← hb2]; simp [c₀, c₁, c₂, Module.Basis.coord_apply]
  have hc_J : ∀ z : Fin 3 → ℝ,
      c₀ (J *ᵥ z) = lam₁ * c₀ z ∧ c₁ (J *ᵥ z) = lam₂ * c₁ z ∧ c₂ (J *ᵥ z) = lam₃ * c₂ z := by
    intro z
    have hJz : J *ᵥ z = (lam₁ * c₀ z) • v₁ + (lam₂ * c₁ z) • v₂ + (lam₃ * c₂ z) • v₃ := by
      nth_rw 1 [hdecomp z]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, heig₁, heig₂, heig₃, smul_smul, smul_smul, smul_smul,
        mul_comm (c₀ z), mul_comm (c₁ z), mul_comm (c₂ z)]
    refine ⟨?_, ?_, ?_⟩
    · rw [hJz, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, hc_v1.1, hc_v2.1, hc_v3.1]; ring
    · rw [hJz, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, hc_v1.2.1, hc_v2.2.1, hc_v3.2.1]; ring
    · rw [hJz, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, hc_v1.2.2, hc_v2.2.2, hc_v3.2.2]; ring
  let B : ℝ := max (max ‖c₀‖ ‖c₁‖) ‖c₂‖ + 1
  have hB_pos : 0 < B := by positivity
  have hcB : ∀ z : Fin 3 → ℝ, |c₀ z| ≤ B * ‖z‖ ∧ |c₁ z| ≤ B * ‖z‖ ∧ |c₂ z| ≤ B * ‖z‖ := by
    intro z
    have h0 : |c₀ z| ≤ ‖c₀‖ * ‖z‖ := by simpa [Real.norm_eq_abs] using c₀.le_opNorm z
    have h1 : |c₁ z| ≤ ‖c₁‖ * ‖z‖ := by simpa [Real.norm_eq_abs] using c₁.le_opNorm z
    have h2 : |c₂ z| ≤ ‖c₂‖ * ‖z‖ := by simpa [Real.norm_eq_abs] using c₂.le_opNorm z
    have hb0' : ‖c₀‖ ≤ B := by
      dsimp only [B]; linarith [le_max_left ‖c₀‖ ‖c₁‖, le_max_left (max ‖c₀‖ ‖c₁‖) ‖c₂‖]
    have hb1' : ‖c₁‖ ≤ B := by
      dsimp only [B]; linarith [le_max_right ‖c₀‖ ‖c₁‖, le_max_left (max ‖c₀‖ ‖c₁‖) ‖c₂‖]
    have hb2' : ‖c₂‖ ≤ B := by
      dsimp only [B]; linarith [le_max_right (max ‖c₀‖ ‖c₁‖) ‖c₂‖]
    exact ⟨h0.trans (mul_le_mul_of_nonneg_right hb0' (norm_nonneg z)),
      h1.trans (mul_le_mul_of_nonneg_right hb1' (norm_nonneg z)),
      h2.trans (mul_le_mul_of_nonneg_right hb2' (norm_nonneg z))⟩
  let A : ℝ := ‖v₁‖ + ‖v₂‖ + ‖v₃‖ + 1
  have hA_pos : 0 < A := by positivity
  let η : ℝ := (|lam₁| - 1) / (3 * B * A)
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨ε₀, hε₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hη_pos)
  let γ : ℝ := 1 + 2 * (|lam₁| - 1) / 3
  have hγ_gt_one : 1 < γ := by dsimp only [γ]; linarith
  have hcone_step : ∀ z : Fin 3 → ℝ, ‖z‖ < ε₀ → |c₁ z| ≤ |c₀ z| → |c₂ z| ≤ |c₀ z| →
      γ * |c₀ z| ≤ |c₀ (f (xstar + z) - xstar)| ∧
        |c₁ (f (xstar + z) - xstar)| ≤ |c₀ (f (xstar + z) - xstar)| ∧
        |c₂ (f (xstar + z) - xstar)| ≤ |c₀ (f (xstar + z) - xstar)| := by
    intro z hz hc10 hc20
    let r : Fin 3 → ℝ := f (xstar + z) - f xstar - J *ᵥ z
    have hfz : f (xstar + z) - xstar = J *ᵥ z + r := by
      dsimp only [r]; rw [hfix]; abel
    have hz_norm_le : ‖z‖ ≤ A * |c₀ z| := by
      calc ‖z‖ = ‖c₀ z • v₁ + c₁ z • v₂ + c₂ z • v₃‖ := congr_arg norm (hdecomp z)
        _ ≤ ‖c₀ z • v₁ + c₁ z • v₂‖ + ‖c₂ z • v₃‖ := norm_add_le _ _
        _ ≤ ‖c₀ z • v₁‖ + ‖c₁ z • v₂‖ + ‖c₂ z • v₃‖ := by
            linarith [norm_add_le (c₀ z • v₁) (c₁ z • v₂)]
        _ = |c₀ z| * ‖v₁‖ + |c₁ z| * ‖v₂‖ + |c₂ z| * ‖v₃‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ |c₀ z| * ‖v₁‖ + |c₀ z| * ‖v₂‖ + |c₀ z| * ‖v₃‖ := by
            nlinarith [norm_nonneg v₂, norm_nonneg v₃]
        _ ≤ A * |c₀ z| := by dsimp only [A]; nlinarith [abs_nonneg (c₀ z)]
    have hr_norm : ‖r‖ ≤ η * ‖z‖ := by
      have hdist : dist (xstar + z) xstar < ε₀ := by simpa [dist_eq_norm] using hz
      simpa [r] using hrem hdist
    have hBr : B * ‖r‖ ≤ (|lam₁| - 1) / 3 * |c₀ z| := by
      calc B * ‖r‖ ≤ B * (η * ‖z‖) := mul_le_mul_of_nonneg_left hr_norm hB_pos.le
        _ ≤ B * (η * (A * |c₀ z|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_norm_le hη_pos.le) hB_pos.le
        _ = (B * A * η) * |c₀ z| := by ring
        _ = (|lam₁| - 1) / 3 * |c₀ z| := by
            congr 1; dsimp only [η]; field_simp [hB_pos.ne', hA_pos.ne']
    have hr0 : |c₀ r| ≤ (|lam₁| - 1) / 3 * |c₀ z| := (hcB r).1.trans hBr
    have hr1 : |c₁ r| ≤ (|lam₁| - 1) / 3 * |c₀ z| := (hcB r).2.1.trans hBr
    have hr2 : |c₂ r| ≤ (|lam₁| - 1) / 3 * |c₀ z| := (hcB r).2.2.trans hBr
    have h0_ge : γ * |c₀ z| ≤ |c₀ (f (xstar + z) - xstar)| := by
      rw [hfz, map_add, (hc_J z).1]
      have htri : |lam₁ * c₀ z| - |c₀ r| ≤ |lam₁ * c₀ z + c₀ r| := by
        simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub (lam₁ * c₀ z) (-c₀ r)
      rw [abs_mul] at htri
      dsimp only [γ]; linarith
    have h1_le : |c₁ (f (xstar + z) - xstar)| ≤ γ * |c₀ z| := by
      rw [hfz, map_add, (hc_J z).2.1]
      have htri : |lam₂ * c₁ z + c₁ r| ≤ |lam₂| * |c₁ z| + |c₁ r| := by
        rw [← abs_mul]; exact abs_add_le _ _
      have hlam2_le : |lam₂| * |c₁ z| ≤ 1 * |c₀ z| :=
        mul_le_mul hlam₂ hc10 (abs_nonneg _) zero_le_one
      have hgap_nn : 0 ≤ (|lam₁| - 1) / 3 * |c₀ z| := by positivity
      dsimp only [γ]; linarith
    have h2_le : |c₂ (f (xstar + z) - xstar)| ≤ γ * |c₀ z| := by
      rw [hfz, map_add, (hc_J z).2.2]
      have htri : |lam₃ * c₂ z + c₂ r| ≤ |lam₃| * |c₂ z| + |c₂ r| := by
        rw [← abs_mul]; exact abs_add_le _ _
      have hlam3_le : |lam₃| * |c₂ z| ≤ 1 * |c₀ z| :=
        mul_le_mul hlam₃ hc20 (abs_nonneg _) zero_le_one
      have hgap_nn : 0 ≤ (|lam₁| - 1) / 3 * |c₀ z| := by positivity
      dsimp only [γ]; linarith
    exact ⟨h0_ge, h1_le.trans h0_ge, h2_le.trans h0_ge⟩
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm]
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε₀ hε₀_pos
  have hv₁_norm_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
  let t : ℝ := min δ ε₀ / (2 * ‖v₁‖)
  have ht_pos : 0 < t := div_pos (lt_min hδ_pos hε₀_pos) (by positivity)
  let x₀ : Fin 3 → ℝ := xstar + t • v₁
  have hx₀_dist : ‖x₀ - xstar‖ < δ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖v₁‖ = min δ ε₀ / 2 := by dsimp only [t]; field_simp [hv₁_norm_pos.ne']
    rw [hmul]; linarith [min_le_left δ ε₀]
  have horbit_lt : ∀ n : ℕ, ‖f^[n] x₀ - xstar‖ < ε₀ := fun n => hδ x₀ hx₀_dist n
  have horbit_cone : ∀ n : ℕ,
      γ ^ n * t ≤ |c₀ (f^[n] x₀ - xstar)| ∧
        |c₁ (f^[n] x₀ - xstar)| ≤ |c₀ (f^[n] x₀ - xstar)| ∧
        |c₂ (f^[n] x₀ - xstar)| ≤ |c₀ (f^[n] x₀ - xstar)| := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, x₀, add_sub_cancel_left,
        map_smul, smul_eq_mul, hc_v1.1, hc_v1.2.1, hc_v1.2.2, mul_one, mul_zero, abs_zero]
      rw [abs_of_pos ht_pos]
      exact ⟨le_rfl, ht_pos.le, ht_pos.le⟩
    | succ n ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      let zn : Fin 3 → ℝ := f^[n] x₀ - xstar
      have hfn1 : f^[n + 1] x₀ - xstar = f (xstar + zn) - xstar := by
        rw [Function.iterate_succ_apply']; simp [zn]
      rw [hfn1]
      obtain ⟨hs0, hs1, hs2⟩ := hcone_step zn (horbit_lt n) ih1 ih2
      refine ⟨?_, hs1, hs2⟩
      calc γ ^ (n + 1) * t = γ * (γ ^ n * t) := by rw [pow_succ']; ring
        _ ≤ γ * |c₀ zn| := mul_le_mul_of_nonneg_left ih0 (by linarith)
        _ ≤ |c₀ (f (xstar + zn) - xstar)| := hs0
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt_one).eventually_gt_atTop (B * ε₀ / t)).exists
  have hgt : B * ε₀ < |c₀ (f^[N] x₀ - xstar)| := by
    calc B * ε₀ < γ ^ N * t := (div_lt_iff₀ ht_pos).mp hN
      _ ≤ |c₀ (f^[N] x₀ - xstar)| := (horbit_cone N).1
  have hle : |c₀ (f^[N] x₀ - xstar)| < B * ε₀ :=
    (hcB (f^[N] x₀ - xstar)).1.trans_lt (mul_lt_mul_of_pos_left (horbit_lt N) hB_pos)
  linarith

/-! ### 3. Unified 3-stage reduced-system analysis and Proposition 1 -/

/-- Nonnegative orthant `\mathbf{R}_+^3` on `Fin 3 → ℝ`. -/
def nonnegCone3 : Set (Fin 3 → ℝ) :=
  {Y | ∀ i, 0 ≤ Y i}

/-- Definitional characterization of `nonnegCone3`. -/
theorem nonnegCone3_def : nonnegCone3 = {Y : Fin 3 → ℝ | ∀ i, 0 ≤ Y i} := by rfl

@[simp] theorem mem_nonnegCone3_iff {Y : Fin 3 → ℝ} :
    Y ∈ nonnegCone3 ↔ ∀ i, 0 ≤ Y i := Iff.rfl

/-- Uniform persistence of a 3-stage population map `F` with respect to the extinction
equilibrium `0`: there exists `\eta > 0` such that every nonzero nonnegative initial state
eventually satisfies `\eta \le \|F^{[t]}(Y_0)\|`. -/
def IsUniformlyPersistentAtZero (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ η > 0, ∀ Y₀ ∈ nonnegCone3, Y₀ ≠ 0 → ∃ T₀ : ℕ, ∀ t ≥ T₀, η ≤ ‖F^[t] Y₀‖

/-- Definitional characterization of `IsUniformlyPersistentAtZero`. -/
theorem isUniformlyPersistentAtZero_def (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsUniformlyPersistentAtZero F =
      (∃ η > 0, ∀ Y₀ ∈ nonnegCone3, Y₀ ≠ 0 → ∃ T₀ : ℕ, ∀ t ≥ T₀, η ≤ ‖F^[t] Y₀‖) := by rfl

private def reducedThreeStageJacobian (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (h₁' h₂' : ℝ → ℝ)
    (Y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => b * (h₁ (Y 1) + h₁' (Y 1) * Y 1)
    | 1, 0 => s₁
    | 1, 1 => s₃ * h₂' (Y 1) * Y 2
    | 1, 2 => s₃ * h₂ (Y 1)
    | 2, 1 => s₂ - s₃ * h₂' (Y 1) * Y 2
    | 2, 2 => s₃ * (1 - h₂ (Y 1))
    | _, _ => 0

private lemma hasFDerivAt_reducedThreeStageMap (b s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ)
    (Y : Fin 3 → ℝ) {h₁' h₂' : ℝ}
    (hh₁ : HasDerivAt h₁ h₁' (Y 1)) (hh₂ : HasDerivAt h₂ h₂' (Y 1)) :
    HasFDerivAt (reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂)
      (Matrix.mulVecLin
        (reducedThreeStageJacobian b s₁ s₂ s₃ h₁ h₂ (fun _ => h₁') (fun _ => h₂') Y)
      ).toContinuousLinearMap Y := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have hp0 : HasFDerivAt (fun X : Fin 3 → ℝ => X 0) p0 Y := hasFDerivAt_apply 0 Y
  have hp1 : HasFDerivAt (fun X : Fin 3 → ℝ => X 1) p1 Y := hasFDerivAt_apply 1 Y
  have hp2 : HasFDerivAt (fun X : Fin 3 → ℝ => X 2) p2 Y := hasFDerivAt_apply 2 Y
  have hh₁c : HasFDerivAt (fun X : Fin 3 → ℝ => h₁ (X 1)) (h₁' • p1) Y :=
    hh₁.comp_hasFDerivAt Y hp1
  have hh₂c : HasFDerivAt (fun X : Fin 3 → ℝ => h₂ (X 1)) (h₂' • p1) Y :=
    hh₂.comp_hasFDerivAt Y hp1
  have hf0 : HasFDerivAt (fun X : Fin 3 → ℝ => reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ X 0)
      ((b * h₁ (Y 1)) • p1 + (Y 1) • (b • (h₁' • p1))) Y := by
    have hmul := (hh₁c.const_mul b).mul hp1
    convert hmul using 1
    ext X; simp [reducedThreeStageMap_zero]
  have hf1 : HasFDerivAt (fun X : Fin 3 → ℝ => reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ X 1)
      (s₁ • p0 + ((s₃ * h₂ (Y 1)) • p2 + (Y 2) • (s₃ • (h₂' • p1)))) Y := by
    have hmul := (hh₂c.const_mul s₃).mul hp2
    convert (hp0.const_mul s₁).add hmul using 1
    ext X; simp [reducedThreeStageMap_one]
  have hf2 : HasFDerivAt (fun X : Fin 3 → ℝ => reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ X 2)
      (s₂ • p1 + ((s₃ * (1 - h₂ (Y 1))) • p2 + (Y 2) • (s₃ • (-(h₂' • p1))))) Y := by
    have hsub : HasFDerivAt (fun X : Fin 3 → ℝ => 1 - h₂ (X 1)) (-(h₂' • p1)) Y := by
      simpa using (hasFDerivAt_const (1 : ℝ) Y).fun_sub hh₂c
    have hmul := (hsub.const_mul s₃).mul hp2
    convert (hp1.const_mul s₂).add hmul using 1
    ext X; simp [reducedThreeStageMap_two]
  have hpi : HasFDerivAt (reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂)
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        match i with
        | 0 => (b * h₁ (Y 1)) • p1 + (Y 1) • (b • (h₁' • p1))
        | 1 => s₁ • p0 + ((s₃ * h₂ (Y 1)) • p2 + (Y 2) • (s₃ • (h₂' • p1)))
        | 2 => s₂ • p1 + ((s₃ * (1 - h₂ (Y 1))) • p2 + (Y 2) • (s₃ • (-(h₂' • p1))))) Y :=
    hasFDerivAt_pi.mpr fun i : Fin 3 => by fin_cases i <;> assumption
  convert hpi using 1
  ext v i
  fin_cases i <;>
    simp [reducedThreeStageJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three, p0, p1, p2] <;>
    ring

private lemma isIrreducible_reducedThreeStageMatrix_zero {b s₁ s₂ s₃ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hb : 0 < b) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃)
    (hh₁0 : h₁ 0 = 1) (hh₂0 : h₂ 0 = 1) :
    (reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ 0).IsIrreducible := by
  let J₀ := reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ 0
  have hnn : ∀ i j : Fin 3, 0 ≤ J₀ i j := fun i j => by
    have hfin : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k => by fin_cases k <;> simp
    rcases hfin i with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
      simp only [J₀, reducedThreeStageMatrix_apply, hh₁0, hh₂0, mul_one, sub_self, mul_zero] <;>
      positivity
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  have h01 : Matrix.HasAccess J₀ 0 1 :=
    Matrix.hasAccess_of_pos
      (by simp only [J₀, reducedThreeStageMatrix_apply, hh₁0, mul_one]; positivity)
  have h10 : Matrix.HasAccess J₀ 1 0 :=
    Matrix.hasAccess_of_pos (by simp only [J₀, reducedThreeStageMatrix_apply]; positivity)
  have h12 : Matrix.HasAccess J₀ 1 2 :=
    Matrix.hasAccess_of_pos
      (by simp only [J₀, reducedThreeStageMatrix_apply, hh₂0, mul_one]; positivity)
  have h21 : Matrix.HasAccess J₀ 2 1 :=
    Matrix.hasAccess_of_pos (by simp only [J₀, reducedThreeStageMatrix_apply]; positivity)
  intro i j
  fin_cases i <;> fin_cases j
  · exact h01.trans hnn h10
  · exact h01
  · exact h01.trans hnn h12
  · exact h10
  · exact h10.trans hnn h01
  · exact h12
  · exact h21.trans hnn h10
  · exact h21
  · exact h21.trans hnn h12

private lemma perronRoot_reducedThreeStageMatrix_zero {b s₁ s₂ s₃ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hb : 0 < b) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃)
    (hh₁0 : h₁ 0 = 1) (hh₂0 : h₂ 0 = 1) :
    Matrix.perronRoot (reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ 0) = √(b * s₁ + s₂ * s₃) := by
  let J₀ := reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ 0
  have hirred := isIrreducible_reducedThreeStageMatrix_zero hb hs₁ hs₂ hs₃ hh₁0 hh₂0
  let r : ℝ := √(b * s₁ + s₂ * s₃)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let u : Fin 3 → ℝ := ![b, r, s₂]
  have hu0 : u 0 = b := rfl
  have hu1 : u 1 = r := rfl
  have hu2 : u 2 = s₂ := rfl
  have hu_pos : ∀ i : Fin 3, 0 < u i := fun i => by fin_cases i <;> simp [u, hb, hr_pos, hs₂]
  have hJu : J₀ *ᵥ u = r • u := by
    ext i
    have hfin : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hfin with rfl | rfl | rfl
    · simp [J₀, hu1, hu0, reducedThreeStageMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hh₁0, mul_comm]
    · simp only [J₀, hu0, hu1, hu2, reducedThreeStageMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hh₂0, mul_one, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul]
      have hsq : r * r = b * s₁ + s₂ * s₃ := Real.mul_self_sqrt (by positivity)
      linarith [show s₁ * b + s₃ * s₂ = b * s₁ + s₂ * s₃ by ring]
    · simp [J₀, hu1, hu2, reducedThreeStageMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hh₂0, mul_comm]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirred hr_pos.le hu_pos hJu

private lemma reducedThreeStageMap_isDiscreteLocallyAsymptoticallyStable_zero
    {b s₁ s₂ s₃ h₁' h₂' : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hb : 0 < b) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₂_lt : s₂ < 1) (hs₃ : 0 < s₃) (hs₃_lt : s₃ < 1)
    (hh₁0 : h₁ 0 = 1) (hh₂0 : h₂ 0 = 1)
    (hh₁ : HasDerivAt h₁ h₁' 0) (hh₂ : HasDerivAt h₂ h₂' 0)
    (hR : b * s₁ / (1 - s₂ * s₃) < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂) 0 := by
  have hf0 : reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ 0 = 0 := by
    ext i; fin_cases i <;> simp
  have hjac := hasFDerivAt_reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ 0 hh₁ hh₂
  have hJ_eq : reducedThreeStageJacobian b s₁ s₂ s₃ h₁ h₂ (fun _ => h₁') (fun _ => h₂') 0 =
      reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [reducedThreeStageJacobian,
      reducedThreeStageMatrix_apply]
  rw [hJ_eq] at hjac
  have hρ := perronRoot_reducedThreeStageMatrix_zero hb hs₁ hs₂ hs₃ hh₁0 hh₂0
  have hden : 0 < 1 - s₂ * s₃ := by nlinarith
  have hsum_lt : b * s₁ + s₂ * s₃ < 1 := by
    have hmul := (div_lt_one hden).mp hR
    linarith
  have hρ_lt : Matrix.perronRoot (reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ 0) < 1 := by
    rw [hρ]
    calc √(b * s₁ + s₂ * s₃) < √1 := Real.sqrt_lt_sqrt (by positivity) hsum_lt
      _ = 1 := Real.sqrt_one
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_perronRoot_lt_one hf0 hjac hρ_lt

private lemma reducedThreeStageMap_not_isDiscreteLyapunovStable_zero
    {b s₁ s₂ s₃ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hb : 0 < b) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₂_lt : s₂ < 1) (hs₃ : 0 < s₃) (hs₃_lt : s₃ < 1)
    (hh₁0 : h₁ 0 = 1) (hh₂0 : h₂ 0 = 1)
    (hc₁ : ContinuousAt h₁ 0) (hc₂ : ContinuousAt h₂ 0)
    (hh₁_pos : ∀ y, 0 ≤ y → 0 < h₁ y)
    (hh₂_pos : ∀ y, 0 ≤ y → 0 < h₂ y) (hh₂_le : ∀ y, 0 ≤ y → h₂ y ≤ 1)
    (hR : 1 < b * s₁ / (1 - s₂ * s₃)) :
    ¬ Dynamics.IsDiscreteLyapunovStable (reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂) 0 := by
  let P : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun Y =>
    reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ (Y 1)
  have hcont : ContinuousAt P 0 := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have hy1 : Tendsto (fun Y : Fin 3 → ℝ => Y 1) (𝓝 (0 : Fin 3 → ℝ)) (𝓝 (0 : ℝ)) :=
      (continuous_apply (1 : Fin 3)).continuousAt.tendsto.trans_eq (by simp)
    have hc₁0 : ContinuousAt (fun Y : Fin 3 → ℝ => h₁ (Y 1)) (0 : Fin 3 → ℝ) := hc₁.tendsto.comp hy1
    have hc₂0 : ContinuousAt (fun Y : Fin 3 → ℝ => h₂ (Y 1)) (0 : Fin 3 → ℝ) := hc₂.tendsto.comp hy1
    fin_cases i <;> fin_cases j <;> simp only [P, reducedThreeStageMatrix_apply]
    · exact continuousAt_const
    · exact continuousAt_const.mul hc₁0
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const.mul hc₂0
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const.mul (continuousAt_const.sub hc₂0)
  have hirred : (P 0).IsIrreducible :=
    isIrreducible_reducedThreeStageMatrix_zero hb hs₁ hs₂ hs₃ hh₁0 hh₂0
  have hρ := perronRoot_reducedThreeStageMatrix_zero hb hs₁ hs₂ hs₃ hh₁0 hh₂0
  have hden : 0 < 1 - s₂ * s₃ := by nlinarith
  have hsum_gt : 1 < b * s₁ + s₂ * s₃ := by
    have hmul := (one_lt_div hden).mp hR
    linarith
  have hρ_gt : 1 < Matrix.perronRoot (P 0) := by
    change 1 < Matrix.perronRoot (reducedThreeStageMatrix b s₁ s₂ s₃ h₁ h₂ 0)
    rw [hρ]
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √(b * s₁ + s₂ * s₃) := Real.sqrt_lt_sqrt zero_le_one hsum_gt
  have hP_nn : ∀ Y : Fin 3 → ℝ, (∀ k, 0 ≤ Y k) → ∀ i j, 0 ≤ P Y i j := by
    intro Y hY i j
    have hy1 := hY 1
    have h1p := (hh₁_pos (Y 1) hy1).le
    have h2p := (hh₂_pos (Y 1) hy1).le
    have h2l := hh₂_le (Y 1) hy1
    fin_cases i <;> fin_cases j <;> simp [P, reducedThreeStageMatrix_apply] <;> nlinarith
  have hmap : reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ = fun Y => P Y *ᵥ Y :=
    funext fun Y => reducedThreeStageMap_def b s₁ s₂ s₃ h₁ h₂ Y
  rw [hmap]
  exact Dynamics.not_isDiscreteLyapunovStable_mulVec_of_continuousAt hcont hirred hρ_gt hP_nn

private lemma reducedThreeStageMap_eventually_in_box
    {b s₁ s₂ s₃ M₁ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hb : 0 < b) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₂_lt : s₂ < 1) (hs₃ : 0 < s₃) (hs₃_lt : s₃ < 1)
    (hh₁_pos : ∀ y, 0 ≤ y → 0 < h₁ y) (_hM₁ : 0 < M₁)
    (hyh₁ : ∀ y, 0 ≤ y → y * h₁ y ≤ M₁)
    (hh₂_pos : ∀ y, 0 ≤ y → 0 < h₂ y) (hh₂_le : ∀ y, 0 ≤ y → h₂ y ≤ 1) :
    let F := reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂
    let B₀ := b * M₁
    let B₁₂ := s₁ * B₀ / (1 - max s₂ s₃) + 1
    let box : Set (Fin 3 → ℝ) := {Y ∈ nonnegCone3 | Y 0 ≤ B₀ ∧ Y 1 + Y 2 ≤ B₁₂}
    (∀ Y ∈ nonnegCone3, F Y ∈ nonnegCone3) ∧
      (∀ Y ∈ box, F Y ∈ box) ∧
      (∀ Y₀ ∈ nonnegCone3, ∃ T₁ ≥ 1, F^[T₁] Y₀ ∈ box) := by
  intro F B₀ B₁₂ box
  have hF_nn : ∀ Y ∈ nonnegCone3, F Y ∈ nonnegCone3 := by
    intro Y hY i
    have hy0 := hY 0; have hy1 := hY 1; have hy2 := hY 2
    have h1p := (hh₁_pos (Y 1) hy1).le
    have h2p := (hh₂_pos (Y 1) hy1).le
    have h2sub : 0 ≤ 1 - h₂ (Y 1) := sub_nonneg.mpr (hh₂_le (Y 1) hy1)
    fin_cases i
    · change 0 ≤ reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ Y 0
      rw [reducedThreeStageMap_zero]; positivity
    · change 0 ≤ reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ Y 1
      rw [reducedThreeStageMap_one]; positivity
    · change 0 ≤ reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂ Y 2
      rw [reducedThreeStageMap_two]; positivity
  have hF_iter_nn : ∀ (t : ℕ) {Y₀ : Fin 3 → ℝ}, Y₀ ∈ nonnegCone3 → F^[t] Y₀ ∈ nonnegCone3 := by
    intro t Y₀ hY₀
    induction t with
    | zero => simpa using hY₀
    | succ t ih => rw [Function.iterate_succ_apply']; exact hF_nn _ ih
  let σ : ℝ := max s₂ s₃
  have hσ_pos : 0 < σ := lt_max_of_lt_left hs₂
  have hσ_lt_one : σ < 1 := max_lt hs₂_lt hs₃_lt
  have hF0_le : ∀ Y ∈ nonnegCone3, F Y 0 ≤ B₀ := by
    intro Y hY
    simp only [F, reducedThreeStageMap_zero, B₀]
    calc b * h₁ (Y 1) * Y 1 = b * (Y 1 * h₁ (Y 1)) := by ring
      _ ≤ b * M₁ := mul_le_mul_of_nonneg_left (hyh₁ (Y 1) (hY 1)) hb.le
  have hF12_le : ∀ Y ∈ nonnegCone3, Y 0 ≤ B₀ →
      F Y 1 + F Y 2 - B₁₂ ≤ σ * max (Y 1 + Y 2 - B₁₂) 0 - (1 - σ) := by
    intro Y hY hY0
    have hy1 := hY 1; have hy2 := hY 2
    have hsum_eq : F Y 1 + F Y 2 = s₁ * Y 0 + s₂ * Y 1 + s₃ * Y 2 := by
      simp only [F, reducedThreeStageMap_one, reducedThreeStageMap_two]; ring
    have hs₂_le : s₂ * Y 1 ≤ σ * Y 1 := mul_le_mul_of_nonneg_right (le_max_left s₂ s₃) hy1
    have hs₃_le : s₃ * Y 2 ≤ σ * Y 2 := mul_le_mul_of_nonneg_right (le_max_right s₂ s₃) hy2
    have hs₁_le : s₁ * Y 0 ≤ s₁ * B₀ := mul_le_mul_of_nonneg_left hY0 hs₁.le
    have hB₁₂_eq : s₁ * B₀ + σ * B₁₂ = B₁₂ - (1 - σ) := by
      have hσ_ne : 1 - σ ≠ 0 := (sub_pos.mpr hσ_lt_one).ne'
      dsimp only [B₁₂, σ] at hσ_ne ⊢
      field_simp [hσ_ne]
      ring
    have hle1 : F Y 1 + F Y 2 ≤ s₁ * B₀ + σ * (Y 1 + Y 2) := by linarith
    have hle2 : F Y 1 + F Y 2 - B₁₂ ≤ σ * (Y 1 + Y 2 - B₁₂) - (1 - σ) := by linarith
    have hle3 : σ * (Y 1 + Y 2 - B₁₂) ≤ σ * max (Y 1 + Y 2 - B₁₂) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left (Y 1 + Y 2 - B₁₂) 0) hσ_pos.le
    linarith
  have hbox_inv : ∀ Y ∈ box, F Y ∈ box := by
    rintro Y ⟨hY, hY0, hY12⟩
    refine ⟨hF_nn Y hY, hF0_le Y hY, ?_⟩
    have hstep := hF12_le Y hY hY0
    have hmax0 : max (Y 1 + Y 2 - B₁₂) 0 = 0 := max_eq_right (by linarith)
    rw [hmax0, mul_zero] at hstep
    linarith
  refine ⟨hF_nn, hbox_inv, fun Y₀ hY₀ => ?_⟩
  let Y₁ := F^[1] Y₀
  have hY₁_nn : Y₁ ∈ nonnegCone3 := hF_iter_nn 1 hY₀
  have hY₁_0 : Y₁ 0 ≤ B₀ := by simpa [Y₁] using hF0_le Y₀ hY₀
  let d₀ : ℝ := max (Y₁ 1 + Y₁ 2 - B₁₂) 0
  have hd₀_nn : 0 ≤ d₀ := le_max_right _ _
  have hdecay : ∀ k : ℕ, (F^[k] Y₁) 0 ≤ B₀ ∧
      max ((F^[k] Y₁) 1 + (F^[k] Y₁) 2 - B₁₂) 0 ≤ σ ^ k * d₀ := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact ⟨hY₁_0, le_rfl⟩
    | succ k ih =>
      have hfk_nn : F^[k] Y₁ ∈ nonnegCone3 := hF_iter_nn k hY₁_nn
      rw [Function.iterate_succ_apply']
      refine ⟨hF0_le _ hfk_nn, ?_⟩
      have hstep := hF12_le _ hfk_nn ih.1
      rw [pow_succ']
      refine max_le ?_ (mul_nonneg (mul_nonneg hσ_pos.le (pow_nonneg hσ_pos.le k)) hd₀_nn)
      have hsub_nn : 0 ≤ 1 - σ := sub_nonneg.mpr hσ_lt_one.le
      calc F (F^[k] Y₁) 1 + F (F^[k] Y₁) 2 - B₁₂
          ≤ σ * max ((F^[k] Y₁) 1 + (F^[k] Y₁) 2 - B₁₂) 0 - (1 - σ) := hstep
        _ ≤ σ * (σ ^ k * d₀) - 0 := sub_le_sub (mul_le_mul_of_nonneg_left ih.2 hσ_pos.le) hsub_nn
        _ = σ * σ ^ k * d₀ := by ring
  obtain ⟨K, hK⟩ := Filter.Eventually.exists
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hσ_pos.le hσ_lt_one).const_mul d₀).eventually
      (Iio_mem_nhds (by simpa using sub_pos.mpr hσ_lt_one : d₀ * 0 < 1 - σ)))
  refine ⟨1 + (K + 1), by omega, ?_⟩
  have hiter_eq : F^[1 + K] Y₀ = F^[K] Y₁ := by
    rw [add_comm, Function.iterate_add_apply]
  have hiter1 : F^[1 + (K + 1)] Y₀ = F (F^[K] Y₁) := by
    rw [← add_assoc, Function.iterate_succ_apply', hiter_eq]
  rw [hiter1]
  have hfk_nn : F^[K] Y₁ ∈ nonnegCone3 := hF_iter_nn K hY₁_nn
  have hmax_le : max ((F^[K] Y₁) 1 + (F^[K] Y₁) 2 - B₁₂) 0 ≤ 1 - σ := by
    have hlt : σ ^ K * d₀ < 1 - σ := by simpa [mul_comm] using hK
    exact (hdecay K).2.trans hlt.le
  have hstepK := hF12_le (F^[K] Y₁) hfk_nn (hdecay K).1
  have hle_next : F (F^[K] Y₁) 1 + F (F^[K] Y₁) 2 - B₁₂ ≤ 0 := by
    have h1 : σ * max ((F^[K] Y₁) 1 + (F^[K] Y₁) 2 - B₁₂) 0 ≤ σ * (1 - σ) :=
      mul_le_mul_of_nonneg_left hmax_le hσ_pos.le
    nlinarith
  exact ⟨hF_nn _ hfk_nn, hF0_le _ hfk_nn, by linarith⟩

private lemma reducedThreeStageMap_isUniformlyPersistentAtZero
    {b s₁ s₂ s₃ M₁ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hb : 0 < b) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₂_lt : s₂ < 1) (hs₃ : 0 < s₃) (hs₃_lt : s₃ < 1)
    (hh₁0 : h₁ 0 = 1) (hh₂0 : h₂ 0 = 1)
    (hc₁ : ContinuousAt h₁ 0) (hc₂ : ContinuousAt h₂ 0)
    (hh₁_pos : ∀ y, 0 ≤ y → 0 < h₁ y) (hM₁ : 0 < M₁)
    (hyh₁ : ∀ y, 0 ≤ y → y * h₁ y ≤ M₁)
    (hh₂_pos : ∀ y, 0 ≤ y → 0 < h₂ y) (hh₂_le : ∀ y, 0 ≤ y → h₂ y ≤ 1)
    (hh₁_bdd_below : ∀ B > 0, ∃ m₁ > 0, ∀ y ∈ Set.Icc (0 : ℝ) B, m₁ ≤ h₁ y)
    (hh₂_bdd_below : ∀ B > 0, ∃ m₂ > 0, ∀ y ∈ Set.Icc (0 : ℝ) B, m₂ ≤ h₂ y)
    (hR : 1 < b * s₁ / (1 - s₂ * s₃)) :
    IsUniformlyPersistentAtZero (reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂) := by
  let F := reducedThreeStageMap b s₁ s₂ s₃ h₁ h₂
  let B₀ := b * M₁
  let B₁₂ := s₁ * B₀ / (1 - max s₂ s₃) + 1
  let box : Set (Fin 3 → ℝ) := {Y ∈ nonnegCone3 | Y 0 ≤ B₀ ∧ Y 1 + Y 2 ≤ B₁₂}
  obtain ⟨hF_nn, hbox_inv, heventually_box⟩ :=
    reducedThreeStageMap_eventually_in_box hb hs₁ hs₂ hs₂_lt hs₃ hs₃_lt
      hh₁_pos hM₁ hyh₁ hh₂_pos hh₂_le
  have hF_iter_nn : ∀ (t : ℕ) {Y₀ : Fin 3 → ℝ}, Y₀ ∈ nonnegCone3 → F^[t] Y₀ ∈ nonnegCone3 := by
    intro t Y₀ hY₀
    induction t with
    | zero => simpa using hY₀
    | succ t ih => rw [Function.iterate_succ_apply']; exact hF_nn _ ih
  have hbox_iter : ∀ (k : ℕ) {Y : Fin 3 → ℝ}, Y ∈ box → F^[k] Y ∈ box := by
    intro k Y hY
    induction k with
    | zero => simpa using hY
    | succ k ih => rw [Function.iterate_succ_apply']; exact hbox_inv _ ih
  have hσ_lt_one : max s₂ s₃ < 1 := max_lt hs₂_lt hs₃_lt
  have hB₁₂_pos : 0 < B₁₂ := by
    dsimp only [B₁₂, B₀]
    have h1 : 0 < 1 - max s₂ s₃ := sub_pos.mpr hσ_lt_one
    positivity
  let r : ℝ := √(b * s₁ + s₂ * s₃)
  have hden : 0 < 1 - s₂ * s₃ := by nlinarith
  have hsum_gt : 1 < b * s₁ + s₂ * s₃ := by
    have hmul := (one_lt_div hden).mp hR
    linarith
  have hr_gt_one : 1 < r := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √(b * s₁ + s₂ * s₃) := Real.sqrt_lt_sqrt zero_le_one hsum_gt
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have hr_sq : r * r = b * s₁ + s₂ * s₃ := Real.mul_self_sqrt (by positivity)
  let V : (Fin 3 → ℝ) → ℝ := fun Y => s₁ * Y 0 + r * Y 1 + s₃ * Y 2
  have hV_formula : ∀ Y : Fin 3 → ℝ,
      V (F Y) = r * s₁ * Y 0 + (s₁ * b * h₁ (Y 1) + s₃ * s₂) * Y 1 +
        s₃ * (r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1))) * Y 2 := by
    intro Y
    simp only [V, F, reducedThreeStageMap_zero, reducedThreeStageMap_one, reducedThreeStageMap_two]
    ring
  have hV_pos_of_ne_zero : ∀ Y ∈ nonnegCone3, Y ≠ 0 → 0 < V (F Y) := by
    intro Y hY hne
    have hnz : ∃ i : Fin 3, Y i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hnz
    have hy0 := hY 0; have hy1 := hY 1; have hy2 := hY 2
    have h1p := hh₁_pos (Y 1) hy1
    have h2p := hh₂_pos (Y 1) hy1
    have h2sub : 0 ≤ 1 - h₂ (Y 1) := sub_nonneg.mpr (hh₂_le (Y 1) hy1)
    have h0nn : 0 ≤ r * s₁ * Y 0 := by positivity
    have h1nn : 0 ≤ (s₁ * b * h₁ (Y 1) + s₃ * s₂) * Y 1 := by positivity
    have h2nn : 0 ≤ s₃ * (r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1))) * Y 2 := by positivity
    rw [hV_formula]
    fin_cases i
    · have hy0_pos : 0 < Y 0 := lt_of_le_of_ne hy0 (Ne.symm hi)
      have : 0 < r * s₁ * Y 0 := by positivity
      linarith
    · have hy1_pos : 0 < Y 1 := lt_of_le_of_ne hy1 (Ne.symm hi)
      have : 0 < (s₁ * b * h₁ (Y 1) + s₃ * s₂) * Y 1 := by positivity
      linarith
    · have hy2_pos : 0 < Y 2 := lt_of_le_of_ne hy2 (Ne.symm hi)
      have : 0 < s₃ * (r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1))) * Y 2 := by positivity
      linarith
  have hV_pos_step : ∀ Y ∈ nonnegCone3, 0 < V Y → 0 < V (F Y) := by
    intro Y hY hVY
    apply hV_pos_of_ne_zero Y hY
    intro h0
    simp [V, h0] at hVY
  let γ : ℝ := (1 + r) / 2
  have hγ_gt_one : 1 < γ := by dsimp only [γ]; linarith
  have hγ_lt_r : γ < r := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt_one
  have hc_lim1 : Tendsto (fun y => s₁ * b * h₁ y + s₃ * s₂) (𝓝 0) (𝓝 (r * r)) := by
    have hlim : Tendsto (fun y => s₁ * b * h₁ y + s₃ * s₂) (𝓝 0)
        (𝓝 (s₁ * b * h₁ 0 + s₃ * s₂)) :=
      (tendsto_const_nhds.mul hc₁).add tendsto_const_nhds
    have heq : s₁ * b * h₁ 0 + s₃ * s₂ = r * r := by rw [hh₁0]; linarith
    rwa [heq] at hlim
  have hc_lim2 : Tendsto (fun y => r * h₂ y + s₃ * (1 - h₂ y)) (𝓝 0) (𝓝 r) := by
    have hlim : Tendsto (fun y => r * h₂ y + s₃ * (1 - h₂ y)) (𝓝 0)
        (𝓝 (r * h₂ 0 + s₃ * (1 - h₂ 0))) :=
      (tendsto_const_nhds.mul hc₂).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hc₂))
    have heq : r * h₂ 0 + s₃ * (1 - h₂ 0) = r := by rw [hh₂0]; ring
    rwa [heq] at hlim
  have hev1 : ∀ᶠ y in 𝓝 (0 : ℝ), γ * r < s₁ * b * h₁ y + s₃ * s₂ :=
    hc_lim1.eventually (Ioi_mem_nhds (mul_lt_mul_of_pos_right hγ_lt_r hr_pos))
  have hev2 : ∀ᶠ y in 𝓝 (0 : ℝ), γ < r * h₂ y + s₃ * (1 - h₂ y) :=
    hc_lim2.eventually (Ioi_mem_nhds hγ_lt_r)
  obtain ⟨y_star, hy_star_pos, hy_star_ball⟩ :=
    Metric.eventually_nhds_iff.mp (hev1.and hev2)
  let δ : ℝ := r * y_star
  have hδ_pos : 0 < δ := mul_pos hr_pos hy_star_pos
  have hV_grow : ∀ Y ∈ nonnegCone3, V Y < δ → γ * V Y ≤ V (F Y) := by
    intro Y hY hVlt
    have hy0 := hY 0; have hy1 := hY 1; have hy2 := hY 2
    have hy1_lt : Y 1 < y_star := by
      have h1 : r * Y 1 ≤ V Y := by dsimp only [V]; nlinarith
      exact lt_of_mul_lt_mul_left (h1.trans_lt hVlt) hr_pos.le
    have hdist : dist (Y 1) 0 < y_star := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy1]; exact hy1_lt
    obtain ⟨hc1_gt, hc2_gt⟩ := hy_star_ball hdist
    rw [hV_formula]
    have hterm0 : γ * (s₁ * Y 0) ≤ r * s₁ * Y 0 := by
      calc γ * (s₁ * Y 0) = (γ * s₁) * Y 0 := by ring
        _ ≤ (r * s₁) * Y 0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_lt_r.le hs₁.le) hy0
        _ = r * s₁ * Y 0 := by ring
    have hterm1 : γ * (r * Y 1) ≤ (s₁ * b * h₁ (Y 1) + s₃ * s₂) * Y 1 := by
      calc γ * (r * Y 1) = (γ * r) * Y 1 := by ring
        _ ≤ (s₁ * b * h₁ (Y 1) + s₃ * s₂) * Y 1 :=
            mul_le_mul_of_nonneg_right hc1_gt.le hy1
    have hterm2 : γ * (s₃ * Y 2) ≤ s₃ * (r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1))) * Y 2 := by
      calc γ * (s₃ * Y 2) = (s₃ * γ) * Y 2 := by ring
        _ ≤ (s₃ * (r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1)))) * Y 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2_gt.le hs₃.le) hy2
        _ = s₃ * (r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1))) * Y 2 := by ring
    dsimp only [V]; linarith
  obtain ⟨m₁, hm₁_pos, hm₁⟩ := hh₁_bdd_below B₁₂ hB₁₂_pos
  obtain ⟨m₂, hm₂_pos, hm₂⟩ := hh₂_bdd_below B₁₂ hB₁₂_pos
  let θ : ℝ := min 1 (min ((s₁ * b * m₁ + s₃ * s₂) / r) (r * m₂ + s₃ * (1 - m₂)))
  have hθ_pos : 0 < θ := by
    refine lt_min zero_lt_one (lt_min (div_pos (by positivity) hr_pos) ?_)
    have hm₂_le : m₂ ≤ 1 := (hm₂ 0 ⟨le_rfl, hB₁₂_pos.le⟩).trans (by rw [hh₂0])
    have : 0 ≤ 1 - m₂ := sub_nonneg.mpr hm₂_le
    positivity
  have hV_box_ge : ∀ Y ∈ box, θ * V Y ≤ V (F Y) := by
    rintro Y ⟨hY, _, hY12⟩
    have hy0 := hY 0; have hy1 := hY 1; have hy2 := hY 2
    have hy1_mem : Y 1 ∈ Set.Icc (0 : ℝ) B₁₂ := ⟨hy1, by linarith⟩
    have h1m := hm₁ (Y 1) hy1_mem
    have h2m := hm₂ (Y 1) hy1_mem
    have hθ1 : θ ≤ 1 := min_le_left _ _
    have hθ2 : θ ≤ (s₁ * b * m₁ + s₃ * s₂) / r :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hθ3 : θ ≤ r * m₂ + s₃ * (1 - m₂) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [hV_formula]
    have ht0 : θ * (s₁ * Y 0) ≤ r * s₁ * Y 0 := by
      calc θ * (s₁ * Y 0) = (θ * s₁) * Y 0 := by ring
        _ ≤ (r * s₁) * Y 0 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hθ1.trans hr_gt_one.le) hs₁.le) hy0
        _ = r * s₁ * Y 0 := by ring
    have ht1 : θ * (r * Y 1) ≤ (s₁ * b * h₁ (Y 1) + s₃ * s₂) * Y 1 := by
      have hmul : θ * r ≤ s₁ * b * m₁ + s₃ * s₂ := (le_div_iff₀ hr_pos).mp hθ2
      calc θ * (r * Y 1) = (θ * r) * Y 1 := by ring
        _ ≤ (s₁ * b * h₁ (Y 1) + s₃ * s₂) * Y 1 :=
            mul_le_mul_of_nonneg_right (by nlinarith) hy1
    have ht2 : θ * (s₃ * Y 2) ≤ s₃ * (r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1))) * Y 2 := by
      have hlin : r * m₂ + s₃ * (1 - m₂) ≤ r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1)) := by nlinarith
      calc θ * (s₃ * Y 2) = (s₃ * θ) * Y 2 := by ring
        _ ≤ (s₃ * (r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1)))) * Y 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hθ3.trans hlin) hs₃.le) hy2
        _ = s₃ * (r * h₂ (Y 1) + s₃ * (1 - h₂ (Y 1))) * Y 2 := by ring
    dsimp only [V]; linarith
  let δ₀ : ℝ := min δ (θ * δ)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (mul_pos hθ_pos hδ_pos)
  have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
  let invSet : Set (Fin 3 → ℝ) := {Y ∈ box | δ₀ ≤ V Y}
  have hinvSet_inv : ∀ Y ∈ invSet, F Y ∈ invSet := by
    rintro Y ⟨hYbox, hVY⟩
    refine ⟨hbox_inv Y hYbox, ?_⟩
    by_cases hlt : V Y < δ
    · have hg := hV_grow Y hYbox.1 hlt
      exact hVY.trans ((le_mul_of_one_le_left (hδ₀_pos.le.trans hVY) hγ_gt_one.le).trans hg)
    · push Not at hlt
      have hb := hV_box_ge Y hYbox
      have hθδ : δ₀ ≤ θ * δ := min_le_right _ _
      exact hθδ.trans ((mul_le_mul_of_nonneg_left hlt hθ_pos.le).trans hb)
  have hinvSet_iter : ∀ (k : ℕ) {Y : Fin 3 → ℝ}, Y ∈ invSet → F^[k] Y ∈ invSet := by
    intro k Y hY
    induction k with
    | zero => simpa using hY
    | succ k ih => rw [Function.iterate_succ_apply']; exact hinvSet_inv _ ih
  let W : ℝ := s₁ + r + s₃
  have hW_pos : 0 < W := by positivity
  refine ⟨δ₀ / W, div_pos hδ₀_pos hW_pos, fun Y₀ hY₀ hY₀_ne => ?_⟩
  obtain ⟨T₁, hT₁_ge, hT₁_box⟩ := heventually_box Y₀ hY₀
  have hVT₁_pos : 0 < V (F^[T₁] Y₀) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT₁_ge
    clear hT₁_ge hT₁_box
    induction m with
    | zero =>
      have h1 : F^[1] Y₀ = F Y₀ := by simp
      rw [h1]; exact hV_pos_of_ne_zero Y₀ hY₀ hY₀_ne
    | succ m ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact hV_pos_step _ (hF_iter_nn (1 + m) hY₀) ih
  let v₀ : ℝ := V (F^[T₁] Y₀)
  obtain ⟨K, hK⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt_one).eventually_gt_atTop (δ₀ / v₀)).exists
  have hex_hit : ∃ k ≤ K, F^[T₁ + k] Y₀ ∈ invSet := by
    by_contra hno
    push Not at hno
    have hlt_all : ∀ k ≤ K, V (F^[T₁ + k] Y₀) < δ₀ := fun k hk => by
      have hboxk : F^[T₁ + k] Y₀ ∈ box := by
        rw [add_comm, Function.iterate_add_apply]; exact hbox_iter k hT₁_box
      have hnot_inv := hno k hk
      by_contra hge
      exact hnot_inv ⟨hboxk, not_lt.mp hge⟩
    have hgrow_k : ∀ k ≤ K, γ ^ k * v₀ ≤ V (F^[T₁ + k] Y₀) := by
      intro k hk
      induction k with
      | zero => simp [v₀]
      | succ k ih =>
        have hk_le : k ≤ K := Nat.le_of_succ_le hk
        have hlt_k : V (F^[T₁ + k] Y₀) < δ := (hlt_all k hk_le).trans_le hδ₀_le
        have hstep := hV_grow _ (hF_iter_nn (T₁ + k) hY₀) hlt_k
        rw [← add_assoc, Function.iterate_succ_apply', pow_succ']
        calc γ * γ ^ k * v₀ = γ * (γ ^ k * v₀) := by ring
          _ ≤ γ * V (F^[T₁ + k] Y₀) := mul_le_mul_of_nonneg_left (ih hk_le) hγ_pos.le
          _ ≤ V (F (F^[T₁ + k] Y₀)) := hstep
    have hK_ge : δ₀ < V (F^[T₁ + K] Y₀) := by
      calc δ₀ < γ ^ K * v₀ := (div_lt_iff₀ hVT₁_pos).mp hK
        _ ≤ V (F^[T₁ + K] Y₀) := hgrow_k K le_rfl
    linarith [hlt_all K le_rfl]
  obtain ⟨k₀, _, hk₀_inv⟩ := hex_hit
  refine ⟨T₁ + k₀, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hm_inv : F^[T₁ + k₀ + m] Y₀ ∈ invSet := by
    rw [add_comm (T₁ + k₀) m, Function.iterate_add_apply]
    exact hinvSet_iter m hk₀_inv
  have hVm_ge : δ₀ ≤ V (F^[T₁ + k₀ + m] Y₀) := hm_inv.2
  have hVm_le : V (F^[T₁ + k₀ + m] Y₀) ≤ ‖F^[T₁ + k₀ + m] Y₀‖ * W := by
    let Y := F^[T₁ + k₀ + m] Y₀
    have h0 : Y 0 ≤ ‖Y‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Y (0 : Fin 3))
    have h1 : Y 1 ≤ ‖Y‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Y (1 : Fin 3))
    have h2 : Y 2 ≤ ‖Y‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Y (2 : Fin 3))
    dsimp only [V, W]; nlinarith
  exact (div_le_iff₀ hW_pos).mpr (hVm_ge.trans hVm_le)

private lemma h1Bar_eq_twoTermBH (p : ThreeStageTwoPatchRates) :
    h1Bar p = twoTermBH (p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p) (p.c 0 * p.v 1 0)
      (p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p) (p.c 1 * p.v 1 1) := by
  ext y; simp [h1Bar_def, twoTermBH]

private lemma h2Bar_eq_twoTermBH (p : ThreeStageTwoPatchRates) :
    h2Bar p = twoTermBH (p.s 2 0 * p.v 2 0 / sBar p 2) (p.d 0 * p.v 1 0)
      (p.s 2 1 * p.v 2 1 / sBar p 2) (p.d 1 * p.v 1 1) := by
  ext y; simp [h2Bar_def, twoTermBH]

private lemma h1Tilde_eq_twoTermBH (p : ThreeStageTwoPatchRates) :
    h1Tilde p = twoTermBH (p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p)
      (p.c 0 * sTilde p 1 * p.v 1 0)
      (p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p)
      (p.c 1 * sTilde p 1 * p.v 1 1) := by
  ext y; simp [h1Tilde_def, twoTermBH]

private lemma h2Tilde_eq_twoTermBH (p : ThreeStageTwoPatchRates) :
    h2Tilde p = twoTermBH (p.v 2 0) (p.d 0 * sTilde p 1 * p.v 1 0)
      (p.v 2 1) (p.d 1 * sTilde p 1 * p.v 1 1) := by
  ext y; simp [h2Tilde_def, twoTermBH]

private lemma slowReducedMap_eq_reducedThreeStageMap (p : ThreeStageTwoPatchRates) :
    slowReducedMap p =
      reducedThreeStageMap (bBar p) (sBar p 0) (sBar p 1) (sBar p 2) (h1Bar p) (h2Bar p) :=
  funext (slowReducedMap_def p)

private lemma fastReducedMap_eq_reducedThreeStageMap (p : ThreeStageTwoPatchRates) :
    fastReducedMap p =
      reducedThreeStageMap (bTilde p) (sTilde p 0) (sTilde p 1) (sTilde p 2)
        (h1Tilde p) (h2Tilde p) :=
  funext (fastReducedMap_def p)

/-- The extinction equilibrium `0` is a fixed point of the slow-scale reduced system
`\eqref{mod41a}`. -/
theorem slowReducedMap_zero (p : ThreeStageTwoPatchRates) : slowReducedMap p 0 = 0 := by
  ext i; fin_cases i <;> simp [slowReducedMap_def]

/-- The extinction equilibrium `0` is a fixed point of the fast-scale reduced system
`\eqref{mod42a}`. -/
theorem fastReducedMap_zero (p : ThreeStageTwoPatchRates) : fastReducedMap p 0 = 0 := by
  ext i; fin_cases i <;> simp [fastReducedMap_def]

/-- Proposition 1 (`\label{pr1}`, local asymptotic stability) for `\eqref{mod41a}`: when
`\bar{R}_0 < 1`, the extinction equilibrium `0` is locally asymptotically stable. -/
theorem slowReducedMap_isDiscreteLocallyAsymptoticallyStable_zero
    (p : ThreeStageTwoPatchRates) (hR : slowR0 p < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (slowReducedMap p) 0 := by
  rw [slowR0_def] at hR
  rw [slowReducedMap_eq_reducedThreeStageMap]
  exact reducedThreeStageMap_isDiscreteLocallyAsymptoticallyStable_zero
    (bBar_pos p) (sBar_pos p 0) (sBar_pos p 1) (sBar_lt_one p 1)
    (sBar_pos p 2) (sBar_lt_one p 2) (h1Bar_zero p) (h2Bar_zero p)
    (hasDerivAt_h1Bar_zero p) (hasDerivAt_h2Bar_zero p) hR

/-- Proposition 1 (`\label{pr1}`, local asymptotic stability) for `\eqref{mod42a}`: when
`\tilde{R}_0 < 1`, the extinction equilibrium `0` is locally asymptotically stable. -/
theorem fastReducedMap_isDiscreteLocallyAsymptoticallyStable_zero
    (p : ThreeStageTwoPatchRates) (hR : fastR0 p < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (fastReducedMap p) 0 := by
  rw [fastR0_def] at hR
  rw [fastReducedMap_eq_reducedThreeStageMap]
  exact reducedThreeStageMap_isDiscreteLocallyAsymptoticallyStable_zero
    (bTilde_pos p) (sTilde_pos p 0) (sTilde_pos p 1) (sTilde_lt_one p 1)
    (sTilde_pos p 2) (sTilde_lt_one p 2) (h1Tilde_zero p) (h2Tilde_zero p)
    (hasDerivAt_h1Tilde_zero p) (hasDerivAt_h2Tilde_zero p) hR

/-- Proposition 1 (`\label{pr1}`, instability) for `\eqref{mod41a}`: when `\bar{R}_0 > 1`, the
extinction equilibrium `0` is unstable. -/
theorem slowReducedMap_not_isDiscreteLyapunovStable_zero
    (p : ThreeStageTwoPatchRates) (hR : 1 < slowR0 p) :
    ¬ Dynamics.IsDiscreteLyapunovStable (slowReducedMap p) 0 := by
  rw [slowR0_def] at hR
  have h1 := h1Bar_eq_twoTermBH p
  have h2 := h2Bar_eq_twoTermBH p
  have hα10 : 0 < p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p :=
    div_pos (mul_pos (mul_pos (p.hphi_pos 0) (p.hs_pos 1 0)) (p.hv_pos 1 0)) (bBar_pos p)
  have hα11 : 0 < p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p :=
    div_pos (mul_pos (mul_pos (p.hphi_pos 1) (p.hs_pos 1 1)) (p.hv_pos 1 1)) (bBar_pos p)
  have hβ10 : 0 < p.c 0 * p.v 1 0 := mul_pos (p.hc_pos 0) (p.hv_pos 1 0)
  have hβ11 : 0 < p.c 1 * p.v 1 1 := mul_pos (p.hc_pos 1) (p.hv_pos 1 1)
  have hα20 : 0 < p.s 2 0 * p.v 2 0 / sBar p 2 :=
    div_pos (mul_pos (p.hs_pos 2 0) (p.hv_pos 2 0)) (sBar_pos p 2)
  have hα21 : 0 < p.s 2 1 * p.v 2 1 / sBar p 2 :=
    div_pos (mul_pos (p.hs_pos 2 1) (p.hv_pos 2 1)) (sBar_pos p 2)
  have hβ20 : 0 < p.d 0 * p.v 1 0 := mul_pos (p.hd_pos 0) (p.hv_pos 1 0)
  have hβ21 : 0 < p.d 1 * p.v 1 1 := mul_pos (p.hd_pos 1) (p.hv_pos 1 1)
  have hsum2 : p.s 2 0 * p.v 2 0 / sBar p 2 + p.s 2 1 * p.v 2 1 / sBar p 2 = 1 := by
    rw [← add_div, ← sBar_def, div_self (sBar_pos p 2).ne']
  rw [slowReducedMap_eq_reducedThreeStageMap]
  exact reducedThreeStageMap_not_isDiscreteLyapunovStable_zero
    (bBar_pos p) (sBar_pos p 0) (sBar_pos p 1) (sBar_lt_one p 1)
    (sBar_pos p 2) (sBar_lt_one p 2) (h1Bar_zero p) (h2Bar_zero p)
    (hasDerivAt_h1Bar_zero p).continuousAt (hasDerivAt_h2Bar_zero p).continuousAt
    (fun y hy => by rw [h1]; exact twoTermBH_pos hα10 hβ10 hα11 hβ11 hy)
    (fun y hy => by rw [h2]; exact twoTermBH_pos hα20 hβ20 hα21 hβ21 hy)
    (fun y hy => by rw [h2]; exact twoTermBH_le_one hα20 hβ20 hα21 hβ21 hsum2 hy) hR

/-- Proposition 1 (`\label{pr1}`, instability) for `\eqref{mod42a}`: when `\tilde{R}_0 > 1`, the
extinction equilibrium `0` is unstable. -/
theorem fastReducedMap_not_isDiscreteLyapunovStable_zero
    (p : ThreeStageTwoPatchRates) (hR : 1 < fastR0 p) :
    ¬ Dynamics.IsDiscreteLyapunovStable (fastReducedMap p) 0 := by
  rw [fastR0_def] at hR
  have h1 := h1Tilde_eq_twoTermBH p
  have h2 := h2Tilde_eq_twoTermBH p
  have hs1 := sTilde_pos p 1
  have hα10 : 0 < p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p :=
    div_pos (mul_pos (mul_pos (p.hphi_pos 0) hs1) (p.hv_pos 1 0)) (bTilde_pos p)
  have hα11 : 0 < p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p :=
    div_pos (mul_pos (mul_pos (p.hphi_pos 1) hs1) (p.hv_pos 1 1)) (bTilde_pos p)
  have hβ10 : 0 < p.c 0 * sTilde p 1 * p.v 1 0 :=
    mul_pos (mul_pos (p.hc_pos 0) hs1) (p.hv_pos 1 0)
  have hβ11 : 0 < p.c 1 * sTilde p 1 * p.v 1 1 :=
    mul_pos (mul_pos (p.hc_pos 1) hs1) (p.hv_pos 1 1)
  have hβ20 : 0 < p.d 0 * sTilde p 1 * p.v 1 0 :=
    mul_pos (mul_pos (p.hd_pos 0) hs1) (p.hv_pos 1 0)
  have hβ21 : 0 < p.d 1 * sTilde p 1 * p.v 1 1 :=
    mul_pos (mul_pos (p.hd_pos 1) hs1) (p.hv_pos 1 1)
  rw [fastReducedMap_eq_reducedThreeStageMap]
  exact reducedThreeStageMap_not_isDiscreteLyapunovStable_zero
    (bTilde_pos p) (sTilde_pos p 0) (sTilde_pos p 1) (sTilde_lt_one p 1)
    (sTilde_pos p 2) (sTilde_lt_one p 2) (h1Tilde_zero p) (h2Tilde_zero p)
    (hasDerivAt_h1Tilde_zero p).continuousAt (hasDerivAt_h2Tilde_zero p).continuousAt
    (fun y hy => by rw [h1]; exact twoTermBH_pos hα10 hβ10 hα11 hβ11 hy)
    (fun y hy => by rw [h2]; exact twoTermBH_pos (p.hv_pos 2 0) hβ20 (p.hv_pos 2 1) hβ21 hy)
    (fun y hy => by
      rw [h2]; exact twoTermBH_le_one (p.hv_pos 2 0) hβ20 (p.hv_pos 2 1) hβ21 (p.hv_sum 2) hy)
    hR

/-- Proposition 1 (`\label{pr1}`, uniform persistence) for `\eqref{mod41a}`: when `\bar{R}_0 > 1`,
the slow-survival reduced system is uniformly persistent with respect to `0`. -/
theorem slowReducedMap_isUniformlyPersistentAtZero
    (p : ThreeStageTwoPatchRates) (hR : 1 < slowR0 p) :
    IsUniformlyPersistentAtZero (slowReducedMap p) := by
  rw [slowR0_def] at hR
  have h1 := h1Bar_eq_twoTermBH p
  have h2 := h2Bar_eq_twoTermBH p
  have hα10 : 0 < p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p :=
    div_pos (mul_pos (mul_pos (p.hphi_pos 0) (p.hs_pos 1 0)) (p.hv_pos 1 0)) (bBar_pos p)
  have hα11 : 0 < p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p :=
    div_pos (mul_pos (mul_pos (p.hphi_pos 1) (p.hs_pos 1 1)) (p.hv_pos 1 1)) (bBar_pos p)
  have hβ10 : 0 < p.c 0 * p.v 1 0 := mul_pos (p.hc_pos 0) (p.hv_pos 1 0)
  have hβ11 : 0 < p.c 1 * p.v 1 1 := mul_pos (p.hc_pos 1) (p.hv_pos 1 1)
  have hα20 : 0 < p.s 2 0 * p.v 2 0 / sBar p 2 :=
    div_pos (mul_pos (p.hs_pos 2 0) (p.hv_pos 2 0)) (sBar_pos p 2)
  have hα21 : 0 < p.s 2 1 * p.v 2 1 / sBar p 2 :=
    div_pos (mul_pos (p.hs_pos 2 1) (p.hv_pos 2 1)) (sBar_pos p 2)
  have hβ20 : 0 < p.d 0 * p.v 1 0 := mul_pos (p.hd_pos 0) (p.hv_pos 1 0)
  have hβ21 : 0 < p.d 1 * p.v 1 1 := mul_pos (p.hd_pos 1) (p.hv_pos 1 1)
  have hsum2 : p.s 2 0 * p.v 2 0 / sBar p 2 + p.s 2 1 * p.v 2 1 / sBar p 2 = 1 := by
    rw [← add_div, ← sBar_def, div_self (sBar_pos p 2).ne']
  rw [slowReducedMap_eq_reducedThreeStageMap]
  exact reducedThreeStageMap_isUniformlyPersistentAtZero
    (M₁ := p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p / (p.c 0 * p.v 1 0) +
      p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p / (p.c 1 * p.v 1 1))
    (bBar_pos p) (sBar_pos p 0) (sBar_pos p 1) (sBar_lt_one p 1)
    (sBar_pos p 2) (sBar_lt_one p 2) (h1Bar_zero p) (h2Bar_zero p)
    (hasDerivAt_h1Bar_zero p).continuousAt (hasDerivAt_h2Bar_zero p).continuousAt
    (fun y hy => by rw [h1]; exact twoTermBH_pos hα10 hβ10 hα11 hβ11 hy)
    (by positivity)
    (fun y hy => by rw [h1]; exact mul_twoTermBH_le hα10 hβ10 hα11 hβ11 hy)
    (fun y hy => by rw [h2]; exact twoTermBH_pos hα20 hβ20 hα21 hβ21 hy)
    (fun y hy => by rw [h2]; exact twoTermBH_le_one hα20 hβ20 hα21 hβ21 hsum2 hy)
    (fun B hB => ⟨twoTermBH (p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p) (p.c 0 * p.v 1 0)
      (p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p) (p.c 1 * p.v 1 1) B,
      twoTermBH_pos hα10 hβ10 hα11 hβ11 hB.le,
      fun y hy => by
        rw [h1]; dsimp only [twoTermBH]
        exact add_le_add
          (div_le_div_of_nonneg_left hα10.le (by nlinarith [hy.1]) (by nlinarith [hy.2]))
          (div_le_div_of_nonneg_left hα11.le (by nlinarith [hy.1]) (by nlinarith [hy.2]))⟩)
    (fun B hB => ⟨twoTermBH (p.s 2 0 * p.v 2 0 / sBar p 2) (p.d 0 * p.v 1 0)
      (p.s 2 1 * p.v 2 1 / sBar p 2) (p.d 1 * p.v 1 1) B,
      twoTermBH_pos hα20 hβ20 hα21 hβ21 hB.le,
      fun y hy => by
        rw [h2]; dsimp only [twoTermBH]
        exact add_le_add
          (div_le_div_of_nonneg_left hα20.le (by nlinarith [hy.1]) (by nlinarith [hy.2]))
          (div_le_div_of_nonneg_left hα21.le (by nlinarith [hy.1]) (by nlinarith [hy.2]))⟩)
    hR

/-- Proposition 1 (`\label{pr1}`, uniform persistence) for `\eqref{mod42a}`: when `\tilde{R}_0 > 1`,
the fast-survival reduced system is uniformly persistent with respect to `0`. -/
theorem fastReducedMap_isUniformlyPersistentAtZero
    (p : ThreeStageTwoPatchRates) (hR : 1 < fastR0 p) :
    IsUniformlyPersistentAtZero (fastReducedMap p) := by
  rw [fastR0_def] at hR
  have h1 := h1Tilde_eq_twoTermBH p
  have h2 := h2Tilde_eq_twoTermBH p
  have hs1 := sTilde_pos p 1
  have hα10 : 0 < p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p :=
    div_pos (mul_pos (mul_pos (p.hphi_pos 0) hs1) (p.hv_pos 1 0)) (bTilde_pos p)
  have hα11 : 0 < p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p :=
    div_pos (mul_pos (mul_pos (p.hphi_pos 1) hs1) (p.hv_pos 1 1)) (bTilde_pos p)
  have hβ10 : 0 < p.c 0 * sTilde p 1 * p.v 1 0 :=
    mul_pos (mul_pos (p.hc_pos 0) hs1) (p.hv_pos 1 0)
  have hβ11 : 0 < p.c 1 * sTilde p 1 * p.v 1 1 :=
    mul_pos (mul_pos (p.hc_pos 1) hs1) (p.hv_pos 1 1)
  have hβ20 : 0 < p.d 0 * sTilde p 1 * p.v 1 0 :=
    mul_pos (mul_pos (p.hd_pos 0) hs1) (p.hv_pos 1 0)
  have hβ21 : 0 < p.d 1 * sTilde p 1 * p.v 1 1 :=
    mul_pos (mul_pos (p.hd_pos 1) hs1) (p.hv_pos 1 1)
  rw [fastReducedMap_eq_reducedThreeStageMap]
  exact reducedThreeStageMap_isUniformlyPersistentAtZero
    (M₁ := p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p / (p.c 0 * sTilde p 1 * p.v 1 0) +
      p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p / (p.c 1 * sTilde p 1 * p.v 1 1))
    (bTilde_pos p) (sTilde_pos p 0) (sTilde_pos p 1) (sTilde_lt_one p 1)
    (sTilde_pos p 2) (sTilde_lt_one p 2) (h1Tilde_zero p) (h2Tilde_zero p)
    (hasDerivAt_h1Tilde_zero p).continuousAt (hasDerivAt_h2Tilde_zero p).continuousAt
    (fun y hy => by rw [h1]; exact twoTermBH_pos hα10 hβ10 hα11 hβ11 hy)
    (by positivity)
    (fun y hy => by rw [h1]; exact mul_twoTermBH_le hα10 hβ10 hα11 hβ11 hy)
    (fun y hy => by rw [h2]; exact twoTermBH_pos (p.hv_pos 2 0) hβ20 (p.hv_pos 2 1) hβ21 hy)
    (fun y hy => by
      rw [h2]; exact twoTermBH_le_one (p.hv_pos 2 0) hβ20 (p.hv_pos 2 1) hβ21 (p.hv_sum 2) hy)
    (fun B hB => ⟨twoTermBH (p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p)
      (p.c 0 * sTilde p 1 * p.v 1 0)
      (p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p)
      (p.c 1 * sTilde p 1 * p.v 1 1) B,
      twoTermBH_pos hα10 hβ10 hα11 hβ11 hB.le,
      fun y hy => by
        rw [h1]; dsimp only [twoTermBH]
        exact add_le_add
          (div_le_div_of_nonneg_left hα10.le (by nlinarith [hy.1]) (by nlinarith [hy.2]))
          (div_le_div_of_nonneg_left hα11.le (by nlinarith [hy.1]) (by nlinarith [hy.2]))⟩)
    (fun B hB => ⟨twoTermBH (p.v 2 0) (p.d 0 * sTilde p 1 * p.v 1 0)
      (p.v 2 1) (p.d 1 * sTilde p 1 * p.v 1 1) B,
      twoTermBH_pos (p.hv_pos 2 0) hβ20 (p.hv_pos 2 1) hβ21 hB.le,
      fun y hy => by
        rw [h2]; dsimp only [twoTermBH]
        exact add_le_add
          (div_le_div_of_nonneg_left (p.hv_pos 2 0).le (by nlinarith [hy.1])
            (by nlinarith [hy.2]))
          (div_le_div_of_nonneg_left (p.hv_pos 2 1).le (by nlinarith [hy.1])
            (by nlinarith [hy.2]))⟩)
    hR

/-- Complete Proposition 1 for the slow-survival reduced system `\eqref{mod41a}`.
-/
theorem slowReducedMap_prop1 (p : ThreeStageTwoPatchRates) :
    slowReducedMap p 0 = 0 ∧
      (slowR0 p < 1 → Dynamics.IsDiscreteLocallyAsymptoticallyStable (slowReducedMap p) 0) ∧
      (1 < slowR0 p → ¬ Dynamics.IsDiscreteLyapunovStable (slowReducedMap p) 0) ∧
      (1 < slowR0 p → IsUniformlyPersistentAtZero (slowReducedMap p)) :=
  ⟨slowReducedMap_zero p,
    slowReducedMap_isDiscreteLocallyAsymptoticallyStable_zero p,
    slowReducedMap_not_isDiscreteLyapunovStable_zero p,
    slowReducedMap_isUniformlyPersistentAtZero p⟩

/-- Complete Proposition 1 for the fast-survival reduced system `\eqref{mod42a}`.
-/
theorem fastReducedMap_prop1 (p : ThreeStageTwoPatchRates) :
    fastReducedMap p 0 = 0 ∧
      (fastR0 p < 1 → Dynamics.IsDiscreteLocallyAsymptoticallyStable (fastReducedMap p) 0) ∧
      (1 < fastR0 p → ¬ Dynamics.IsDiscreteLyapunovStable (fastReducedMap p) 0) ∧
      (1 < fastR0 p → IsUniformlyPersistentAtZero (fastReducedMap p)) :=
  ⟨fastReducedMap_zero p,
    fastReducedMap_isDiscreteLocallyAsymptoticallyStable_zero p,
    fastReducedMap_not_isDiscreteLyapunovStable_zero p,
    fastReducedMap_isUniformlyPersistentAtZero p⟩

end Papers.arxiv_2402_04803

