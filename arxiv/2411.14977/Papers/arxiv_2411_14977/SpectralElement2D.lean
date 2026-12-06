module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski,
   Spencer J. Sherwin, and Allan P. Engsig-Karup, "A p-Multigrid Accelerated Nodal Spectral
   Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water
   Waves", arXiv:2411.14977 (2024-11-22), https://arxiv.org/abs/2411.14977v1. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and derivations translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14977.PMultigrid
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# 2D Nodal Spectral Element Construction

Formalization of Subsection 4.3 (`sn-article.tex`, lines 484–546)
of Anders Melander, Wojciech Laskowski, Spencer J. Sherwin, and Allan P. Engsig-Karup,
*A $p$-Multigrid Accelerated Nodal Spectral Element Method for Free-Surface Incompressible
Navier-Stokes Model of Nonlinear Water Waves* (`arXiv:2411.14977`, 2024-11-22). Exponential
cutoff spectral filtering (Subsection 4.4) and compiled-source discrepancy witnesses for Subsections
4.3–4.4 are formalized in `Papers.arxiv_2411_14977.SpectralFiltering`.

## Main declarations (in `Papers.arxiv_2411_14977`)

- **Basis & recurrence**: `orthonormalLegendrePoly`,
  `orthonormalLegendrePoly_eq_normalized_legendre`, `orthonormalLegendrePoly_zero_eq`,
  `orthonormalLegendrePoly_one_eq`, `integral_orthonormalLegendrePoly_mul`, `legendreRecCoeff`,
  `legendreRecCoeff_eq_orthonormalJacobiRecA`, `orthonormalLegendrePoly_recurrence_zero`,
  `orthonormalLegendrePoly_recurrence`, `tensorLegendre2D`, `integral_tensorLegendre2D_mul`.
- **GLL nodes, Vandermonde & Lagrange**: `gllNodesSymm`, `tensorGllNode2D`,
  `evalInterval_gaussLobattoUnitRule_symm`, `legendreVandermonde1D`,
  `isUnit_legendreVandermonde1D`, `tensorLegendreVandermonde2D`,
  `tensorLegendreVandermonde2D_eq_kronecker`, `isUnit_tensorLegendreVandermonde2D`,
  `legendreDerivVandermonde1D`, `tensorVandermondeDr`, `tensorVandermondeDs`, `lagrangeBasis1D`,
  `lagrangeBasis1D_eq_lagrangeBasis`, `lagrangeBasis1D_gll_affine`, `deriv_lagrangeBasis1D`,
  `deriv_lagrangeBasis1D_gll_affine`, `tensorLagrangeBasis2D`, `tensorLagrangeBasis2D_eq_mul`,
  `deriv_r_tensorLagrangeBasis2D`, `deriv_s_tensorLagrangeBasis2D`.
- **Mass, differentiation & element operators**: `semMassMatrix`, `isSymm_semMassMatrix`,
  `posDef_semMassMatrix`, `semMassMatrix_1D_eq_integral`, `semMassMatrix_2D_eq_integral`,
  `semRefDiffMatrix`, `semPhysDiffMatrix`, `deriv_r_tensorLagrangeBasis2D_node`,
  `deriv_s_tensorLagrangeBasis2D_node`, `semElemMassMatrix`, `semElemAdvectMatrix`,
  `semElemAdvectMatrix_1D_eq_integral`, `semElemAdvectMatrix_dr_eq_integral`,
  `semElemAdvectMatrix_ds_eq_integral`, `semElemStiffMatrix`, `isSymm_semElemStiffMatrix`,
  `posSemidef_semElemStiffMatrix`, `semElemStiffMatrix_1D_eq_integral`,
  `semElemStiffMatrix_dr_eq_integral`, `semElemStiffMatrix_ds_eq_integral`.

## Source correspondence

Anchored to `sn-article.tex`, Subsection 4.3 (lines 484–546):
- Eq. (52) (`line 487`): `tensorLegendre2D`, `integral_tensorLegendre2D_mul`.
- Eqs. (53a–b), (54) (`lines 492–498`): `orthonormalLegendrePoly`, `legendreRecCoeff`,
  `orthonormalLegendrePoly_recurrence_zero`, `orthonormalLegendrePoly_recurrence`,
  `orthonormalLegendrePoly_zero_eq`, `orthonormalLegendrePoly_one_eq`.
- Eqs. (55)–(57) (`lines 502–511`): `legendreVandermonde1D`, `tensorLegendreVandermonde2D`,
  `legendreDerivVandermonde1D`, `tensorVandermondeDr`, `tensorVandermondeDs`.
- Eqs. (58a–c) (`lines 516–519`): `lagrangeBasis1D`, `tensorLagrangeBasis2D`,
  `deriv_r_tensorLagrangeBasis2D`, `deriv_s_tensorLagrangeBasis2D`.
- Eqs. (59)–(60) (`lines 524–534`): `semMassMatrix`, `semRefDiffMatrix`, `semPhysDiffMatrix`.
- Eqs. (61a–c) (`lines 539–541`): `semElemMassMatrix`, `semElemAdvectMatrix`, `semElemStiffMatrix`.
-/

public section

namespace Papers.arxiv_2411_14977

open MeasureTheory PaperLib
open scoped Matrix Kronecker Polynomial

private lemma integral_2D_sep (f₁ g₁ f₂ g₂ : ℝ → ℝ) :
    (∫ r' in (-1 : ℝ)..1, ∫ s' in (-1 : ℝ)..1, (f₁ r' * f₂ s') * (g₁ r' * g₂ s')) =
      (∫ r' in (-1 : ℝ)..1, f₁ r' * g₁ r') * (∫ s' in (-1 : ℝ)..1, f₂ s' * g₂ s') := by
  have hinner : ∀ r' : ℝ,
      (∫ s' in (-1 : ℝ)..1, (f₁ r' * f₂ s') * (g₁ r' * g₂ s')) =
        (f₁ r' * g₁ r') * ∫ s' in (-1 : ℝ)..1, f₂ s' * g₂ s' := fun r' ↦ by
    have hfun : (fun s' : ℝ ↦ (f₁ r' * f₂ s') * (g₁ r' * g₂ s')) =
        fun s' : ℝ ↦ (f₁ r' * g₁ r') * (f₂ s' * g₂ s') := funext fun _ ↦ by ring
    rw [hfun, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const]

private lemma integral_1D_sum_mul {P : ℕ} (c : Fin (P + 1) → Fin (P + 1) → ℝ)
    (f : Fin (P + 1) → ℝ → ℝ) (hf : ∀ k, Continuous (f k)) :
    (∫ x in (-1 : ℝ)..1, ∑ k : Fin (P + 1), ∑ l : Fin (P + 1), c k l * (f k x * f l x)) =
      ∑ k : Fin (P + 1), ∑ l : Fin (P + 1), c k l * ∫ x in (-1 : ℝ)..1, f k x * f l x := by
  have hint_prod : ∀ k l : Fin (P + 1),
      IntervalIntegrable (fun x : ℝ ↦ c k l * (f k x * f l x)) volume (-1) 1 :=
    fun k l ↦ (continuous_const.mul ((hf k).mul (hf l))).intervalIntegrable _ _
  have hint_in : ∀ k : Fin (P + 1),
      IntervalIntegrable (fun x : ℝ ↦ ∑ l : Fin (P + 1), c k l * (f k x * f l x)) volume (-1) 1 :=
    fun k ↦ by
      have hs := IntervalIntegrable.sum (Finset.univ : Finset (Fin (P + 1))) fun l _ ↦
        hint_prod k l
      exact hs.congr (fun x _ ↦ by simp)
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint_in k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ hint_prod k l]
  exact Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _

/-! ### 1. Orthonormal Legendre Polynomials, Bonnet Recurrence, and 2D Tensor Basis -/

section OrthonormalLegendre

/-- Orthonormal Legendre polynomial of degree `k` on `[-1, 1]`. -/
noncomputable def orthonormalLegendrePoly (k : ℕ) : ℝ[X] :=
  Polynomial.orthonormalJacobiPoly 0 0 k

theorem orthonormalLegendrePoly_def (k : ℕ) :
    orthonormalLegendrePoly k = Polynomial.orthonormalJacobiPoly 0 0 k := by rfl

@[simp, grind =]
theorem natDegree_orthonormalLegendrePoly (k : ℕ) : (orthonormalLegendrePoly k).natDegree = k :=
  Polynomial.natDegree_orthonormalJacobiPoly (by norm_num) (by norm_num) k

theorem orthonormalLegendrePoly_ne_zero (k : ℕ) : orthonormalLegendrePoly k ≠ 0 :=
  Polynomial.orthonormalJacobiPoly_ne_zero (by norm_num) (by norm_num) k

theorem orthonormalLegendrePoly_eq_normalized_legendre (k : ℕ) :
    orthonormalLegendrePoly k =
      Polynomial.C (Real.sqrt (2 / (2 * (k : ℝ) + 1)))⁻¹ *
        (Polynomial.legendre k).map (algebraMap ℚ ℝ) := by
  rw [orthonormalLegendrePoly_def, Polynomial.orthonormalJacobiPoly_def,
    Polynomial.jacobiNormSq_zero_zero k, Polynomial.legendre_map_eq_jacobiPoly]

theorem orthonormalLegendrePoly_zero_eq :
    orthonormalLegendrePoly 0 = Polynomial.C (1 / Real.sqrt 2) := by
  rw [orthonormalLegendrePoly_eq_normalized_legendre 0]; norm_num [one_div]

theorem orthonormalLegendrePoly_one_eq :
    orthonormalLegendrePoly 1 = Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X := by
  rw [orthonormalLegendrePoly_eq_normalized_legendre 1, Polynomial.legendre_one]
  simp only [Polynomial.map_X, Nat.cast_one]
  rw [show 2 / (2 * (1 : ℝ) + 1) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, inv_inv]

theorem integral_orthonormalLegendrePoly_mul (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (orthonormalLegendrePoly m).eval x * (orthonormalLegendrePoly n).eval x =
      if m = n then 1 else 0 := by
  have h := Polynomial.integral_orthonormalJacobiPoly_mul_intervalIntegral
    (α := 0) (β := 0) (by norm_num) (by norm_num) m n
  have hfun : (fun x : ℝ ↦ Polynomial.jacobiWeight 0 0 x *
        (Polynomial.orthonormalJacobiPoly 0 0 m).eval x *
        (Polynomial.orthonormalJacobiPoly 0 0 n).eval x) =
      fun x : ℝ ↦ (orthonormalLegendrePoly m).eval x * (orthonormalLegendrePoly n).eval x := by
    ext x; simp [Polynomial.jacobiWeight_def, orthonormalLegendrePoly_def]
  rwa [hfun] at h

theorem poly_eq_sum_orthonormalLegendrePoly (P : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ P) :
    ∃ c : Fin (P + 1) → ℝ,
      p = ∑ k : Fin (P + 1), Polynomial.C (c k) * orthonormalLegendrePoly k := by
  have hdeg : p.degree < ((P + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  refine ⟨fun k ↦ ∫ x, p.eval x * (orthonormalLegendrePoly k).eval x
    ∂(Polynomial.jacobiMeasure 0 0), ?_⟩
  rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦
    Polynomial.C (∫ x, p.eval x * (orthonormalLegendrePoly k).eval x
      ∂(Polynomial.jacobiMeasure 0 0)) * orthonormalLegendrePoly k)]
  exact Polynomial.poly_eq_sum_orthonormalJacobiPoly (α := 0) (β := 0)
    (by norm_num) (by norm_num) (P + 1) hdeg

/-- Symmetric three-term Legendre recurrence coefficient `a_k = √(k² / ((2k + 1)(2k - 1)))`. -/
noncomputable def legendreRecCoeff (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) ^ 2 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) - 1)))

theorem legendreRecCoeff_def (k : ℕ) :
    legendreRecCoeff k = Real.sqrt ((k : ℝ) ^ 2 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) - 1))) := by rfl

@[simp, grind =]
theorem legendreRecCoeff_zero : legendreRecCoeff 0 = 0 := by simp [legendreRecCoeff_def]

theorem legendreRecCoeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < legendreRecCoeff k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [legendreRecCoeff_def]
  exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos (by linarith))
    (mul_pos (by linarith) (by linarith)))

theorem legendreRecCoeff_eq_orthonormalJacobiRecA {k : ℕ} (hk : 1 ≤ k) :
    legendreRecCoeff k = Polynomial.orthonormalJacobiRecA 0 0 k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [legendreRecCoeff_def, Polynomial.orthonormalJacobiRecA_one (by norm_num) (by norm_num)]
    norm_num
  · rw [legendreRecCoeff_def,
      Polynomial.orthonormalJacobiRecA_eq (by norm_num) (by norm_num) hk (Or.inl hk2)]
    simp only [add_zero]
    have hk_pos : (0 : ℝ) < k := by linarith
    have hden1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have hden2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
    have h2div : 2 / (2 * (k : ℝ)) = Real.sqrt ((1 / (k : ℝ)) ^ 2) := by
      rw [Real.sqrt_sq (by positivity)]; field_simp [hk_pos.ne']
    rw [h2div, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hk_pos.ne', hden1.ne', hden2.ne']

theorem orthonormalLegendrePoly_recurrence_zero :
    Polynomial.C (legendreRecCoeff 1) * orthonormalLegendrePoly 1 =
      Polynomial.X * orthonormalLegendrePoly 0 := by
  have hrec :=
    Polynomial.X_mul_orthonormalJacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) 0
  rw [Polynomial.orthonormalJacobiRecB_zero (by norm_num) (by norm_num)] at hrec
  simp only [sub_self, zero_div, map_zero, zero_mul, add_zero, ↓reduceIte, zero_add] at hrec
  rw [legendreRecCoeff_eq_orthonormalJacobiRecA le_rfl]; exact hrec.symm

theorem orthonormalLegendrePoly_recurrence {k : ℕ} (hk : 1 ≤ k) :
    Polynomial.C (legendreRecCoeff (k + 1)) * orthonormalLegendrePoly (k + 1) =
      Polynomial.X * orthonormalLegendrePoly k -
        Polynomial.C (legendreRecCoeff k) * orthonormalLegendrePoly (k - 1) := by
  have hk0 : k ≠ 0 := by omega
  have hrec :=
    Polynomial.X_mul_orthonormalJacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) k
  rw [Polynomial.orthonormalJacobiRecB_eq (by norm_num) (by norm_num) hk] at hrec
  simp only [sq, mul_zero, sub_self, zero_div, map_zero, zero_mul, add_zero, hk0,
    ↓reduceIte] at hrec
  rw [legendreRecCoeff_eq_orthonormalJacobiRecA hk,
    legendreRecCoeff_eq_orthonormalJacobiRecA (by omega : 1 ≤ k + 1)]
  exact eq_sub_of_add_eq hrec.symm

theorem orthonormalLegendrePoly_recurrence_sub {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.C (legendreRecCoeff k) * orthonormalLegendrePoly k =
      Polynomial.X * orthonormalLegendrePoly (k - 1) -
        Polynomial.C (legendreRecCoeff (k - 1)) * orthonormalLegendrePoly (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using orthonormalLegendrePoly_recurrence (by omega : 1 ≤ m)

/-- Tensor-product 2D orthonormal Legendre basis
`\psi_{nm}(r, s) = \tilde{P}_n(r)\tilde{P}_m(s)`. -/
noncomputable def tensorLegendre2D (n m : ℕ) (r s : ℝ) : ℝ :=
  (orthonormalLegendrePoly n).eval r * (orthonormalLegendrePoly m).eval s

theorem tensorLegendre2D_def (n m : ℕ) (r s : ℝ) :
    tensorLegendre2D n m r s =
      (orthonormalLegendrePoly n).eval r * (orthonormalLegendrePoly m).eval s := by rfl

@[simp, grind =]
theorem tensorLegendre2D_zero_zero (r s : ℝ) : tensorLegendre2D 0 0 r s = 1 / 2 := by
  simp only [tensorLegendre2D_def, orthonormalLegendrePoly_zero_eq, Polynomial.eval_C]
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [h2.ne']; rw [Real.sq_sqrt (by norm_num)]

theorem integral_tensorLegendre2D_mul (n₁ m₁ n₂ m₂ : ℕ) :
    ∫ r in (-1 : ℝ)..1, ∫ s in (-1 : ℝ)..1,
        tensorLegendre2D n₁ m₁ r s * tensorLegendre2D n₂ m₂ r s =
      if n₁ = n₂ ∧ m₁ = m₂ then 1 else 0 := by
  simp_rw [tensorLegendre2D_def]
  rw [integral_2D_sep, integral_orthonormalLegendrePoly_mul n₁ n₂,
    integral_orthonormalLegendrePoly_mul m₁ m₂]
  by_cases hn : n₁ = n₂ <;> by_cases hm : m₁ = m₂ <;> simp [hn, hm]

end OrthonormalLegendre

/-! ### 2. GLL Nodes on `[-1, 1]`, Vandermonde Matrices, and Lagrange Nodal Bases -/

section GllNodesAndVandermonde

/-- Gauss–Lobatto–Legendre (GLL) nodes mapped onto `[-1, 1]`. -/
noncomputable def gllNodesSymm (P : ℕ) (i : Fin (P + 1)) : ℝ :=
  2 * Quadrature.gaussLobattoUnitNodes P i - 1

theorem gllNodesSymm_def (P : ℕ) (i : Fin (P + 1)) :
    gllNodesSymm P i = 2 * Quadrature.gaussLobattoUnitNodes P i - 1 := by rfl

theorem gllNodesSymm_mem_Icc (P : ℕ) (i : Fin (P + 1)) :
    gllNodesSymm P i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hmem := Quadrature.gaussLobattoUnitNodes_mem_Icc P i
  rw [Set.mem_Icc] at hmem ⊢
  rw [gllNodesSymm_def]; constructor <;> linarith

@[simp, grind =]
theorem gllNodesSymm_zero (P : ℕ) : gllNodesSymm P 0 = -1 := by
  rw [gllNodesSymm_def, Quadrature.gaussLobattoUnitNodes_zero]; norm_num

theorem gllNodesSymm_last {P : ℕ} (hP : 1 ≤ P) : gllNodesSymm P (Fin.last P) = 1 := by
  rw [gllNodesSymm_def, Quadrature.gaussLobattoUnitNodes_last hP]; norm_num

@[simp, grind =]
theorem gllNodesSymm_one_one : gllNodesSymm 1 1 = 1 := gllNodesSymm_last (P := 1) le_rfl

theorem strictMono_gllNodesSymm {P : ℕ} (hP : 1 ≤ P) : StrictMono (gllNodesSymm P) :=
  fun _ _ hij ↦ by
    rw [gllNodesSymm_def, gllNodesSymm_def]
    linarith [Quadrature.strictMono_gaussLobattoUnitNodes hP hij]

theorem injective_gllNodesSymm (P : ℕ) : Function.Injective (gllNodesSymm P) := fun _ _ hij ↦ by
  rw [gllNodesSymm_def, gllNodesSymm_def] at hij
  exact Quadrature.injective_gaussLobattoUnitNodes P (by linarith)

/-- 2D tensor-product GLL collocation node on `[-1, 1]²`. -/
noncomputable def tensorGllNode2D (P_r P_s : ℕ) (ij : Fin (P_r + 1) × Fin (P_s + 1)) : ℝ × ℝ :=
  (gllNodesSymm P_r ij.1, gllNodesSymm P_s ij.2)

theorem tensorGllNode2D_def (P_r P_s : ℕ) (ij : Fin (P_r + 1) × Fin (P_s + 1)) :
    tensorGllNode2D P_r P_s ij = (gllNodesSymm P_r ij.1, gllNodesSymm P_s ij.2) := by rfl

theorem injective_tensorGllNode2D (P_r P_s : ℕ) :
    Function.Injective (tensorGllNode2D P_r P_s) := fun _ _ hij ↦
  Prod.ext (injective_gllNodesSymm P_r (congrArg Prod.fst hij))
    (injective_gllNodesSymm P_s (congrArg Prod.snd hij))

theorem tensorGllNode2D_mem_Icc (P_r P_s : ℕ) (ij : Fin (P_r + 1) × Fin (P_s + 1)) :
    (tensorGllNode2D P_r P_s ij).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      (tensorGllNode2D P_r P_s ij).2 ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨gllNodesSymm_mem_Icc P_r ij.1, gllNodesSymm_mem_Icc P_s ij.2⟩

theorem evalInterval_gaussLobattoUnitRule_symm {P : ℕ} (hP : 1 ≤ P) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * P - 1) :
    ∑ j : Fin (P + 1),
        (2 * (Quadrature.gaussLobattoUnitRule P).weights j) * p.eval (gllNodesSymm P j) =
      ∫ x in (-1 : ℝ)..1, p.eval x := by
  have hex := (Quadrature.isExactOfDegree_gaussLobattoUnitRule hP).evalInterval_poly (-1) 2 hp
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at hex
  rw [← hex, Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Quadrature.gaussLobattoUnitRule_nodes, smul_eq_mul,
    show (-1 : ℝ) + 2 * Quadrature.gaussLobattoUnitNodes P j = gllNodesSymm P j by
      rw [gllNodesSymm_def]; ring]
  ring

theorem gllSymmWeights_pos {P : ℕ} (hP : 1 ≤ P) (j : Fin (P + 1)) :
    0 < 2 * (Quadrature.gaussLobattoUnitRule P).weights j :=
  mul_pos two_pos (Quadrature.isPositive_gaussLobattoUnitRule hP j)

/-- 1D modal Legendre Vandermonde matrix `V_{i j} = \tilde{P}_j(r_i)`. -/
noncomputable def legendreVandermonde1D (P : ℕ) (r : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  modalVandermonde (fun (j : Fin (P + 1)) x ↦ (orthonormalLegendrePoly j).eval x) r

theorem legendreVandermonde1D_def (P : ℕ) (r : Fin (P + 1) → ℝ) :
    legendreVandermonde1D P r =
      modalVandermonde (fun (j : Fin (P + 1)) x ↦ (orthonormalLegendrePoly j).eval x) r := by rfl

@[simp, grind =]
theorem legendreVandermonde1D_apply (P : ℕ) (r : Fin (P + 1) → ℝ) (i j : Fin (P + 1)) :
    legendreVandermonde1D P r i j = (orthonormalLegendrePoly j).eval (r i) := by rfl

theorem isUnit_legendreVandermonde1D {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r) :
    IsUnit (legendreVandermonde1D P r) := by
  let J : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
    Matrix.of fun i k ↦ (Polynomial.jacobiPoly ℝ 0 0 k).eval (r i)
  let D : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
    Matrix.diagonal fun k ↦ (Real.sqrt (Polynomial.jacobiNormSq 0 0 k))⁻¹
  have hfac : legendreVandermonde1D P r = J * D := by
    ext i k
    simp only [legendreVandermonde1D_apply, orthonormalLegendrePoly_def,
      Polynomial.orthonormalJacobiPoly_def, Polynomial.eval_mul, Polynomial.eval_C, J, D,
      Matrix.mul_diagonal, Matrix.of_apply, mul_comm]
  have hJ : IsUnit J := Polynomial.isUnit_jacobiEvalMatrix (by norm_num) (by norm_num) hr
  have hD : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ inv_ne_zero ?_
    exact (Real.sqrt_pos.mpr (Polynomial.jacobiNormSq_pos (by norm_num) (by norm_num) k)).ne'
  rw [hfac]; exact hJ.mul hD

theorem isUnit_legendreVandermonde1D_gll (P : ℕ) :
    IsUnit (legendreVandermonde1D P (gllNodesSymm P)) :=
  isUnit_legendreVandermonde1D (injective_gllNodesSymm P)

/-- 2D tensor-product modal Legendre Vandermonde matrix. -/
noncomputable def tensorLegendreVandermonde2D (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ) :
    Matrix (Fin (P_r + 1) × Fin (P_s + 1)) (Fin (P_r + 1) × Fin (P_s + 1)) ℝ :=
  modalVandermonde
    (fun (nm : Fin (P_r + 1) × Fin (P_s + 1)) rs ↦ tensorLegendre2D nm.1 nm.2 rs.1 rs.2)
    (fun ij ↦ (r ij.1, s ij.2))

theorem tensorLegendreVandermonde2D_def (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ) :
    tensorLegendreVandermonde2D P_r P_s r s = modalVandermonde
      (fun (nm : Fin (P_r + 1) × Fin (P_s + 1)) rs ↦ tensorLegendre2D nm.1 nm.2 rs.1 rs.2)
      (fun ij ↦ (r ij.1, s ij.2)) := by rfl

@[simp, grind =]
theorem tensorLegendreVandermonde2D_apply (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ)
    (ij nm : Fin (P_r + 1) × Fin (P_s + 1)) :
    tensorLegendreVandermonde2D P_r P_s r s ij nm =
      tensorLegendre2D nm.1 nm.2 (r ij.1) (s ij.2) := by rfl

theorem tensorLegendreVandermonde2D_eq_kronecker (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ) :
    tensorLegendreVandermonde2D P_r P_s r s =
      legendreVandermonde1D P_r r ⊗ₖ legendreVandermonde1D P_s s := by
  ext ⟨i₁, i₂⟩ ⟨n, m⟩
  simp [tensorLegendreVandermonde2D_apply, tensorLegendre2D_def, legendreVandermonde1D_apply]

theorem isUnit_tensorLegendreVandermonde2D {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s) :
    IsUnit (tensorLegendreVandermonde2D P_r P_s r s) := by
  rw [tensorLegendreVandermonde2D_eq_kronecker, Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
  have h1 := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_legendreVandermonde1D hr)
  have h2 := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_legendreVandermonde1D hs)
  exact (h1.pow _).mul (h2.pow _)

theorem isUnit_tensorLegendreVandermonde2D_gll (P_r P_s : ℕ) :
    IsUnit (tensorLegendreVandermonde2D P_r P_s (gllNodesSymm P_r) (gllNodesSymm P_s)) :=
  isUnit_tensorLegendreVandermonde2D (injective_gllNodesSymm P_r) (injective_gllNodesSymm P_s)

/-- 1D derivative Legendre Vandermonde matrix `(V_r)_{i j} = \tilde{P}_j'(r_i)`. -/
noncomputable def legendreDerivVandermonde1D (P : ℕ) (r : Fin (P + 1) → ℝ) :
    Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  modalVandermonde (fun (j : Fin (P + 1)) x ↦ (orthonormalLegendrePoly j).derivative.eval x) r

theorem legendreDerivVandermonde1D_def (P : ℕ) (r : Fin (P + 1) → ℝ) :
    legendreDerivVandermonde1D P r = modalVandermonde
      (fun (j : Fin (P + 1)) x ↦ (orthonormalLegendrePoly j).derivative.eval x) r := by rfl

@[simp, grind =]
theorem legendreDerivVandermonde1D_apply (P : ℕ) (r : Fin (P + 1) → ℝ) (i j : Fin (P + 1)) :
    legendreDerivVandermonde1D P r i j = (orthonormalLegendrePoly j).derivative.eval (r i) := by rfl

/-- 2D `r`-derivative Vandermonde matrix
`(\mathcal{V}_r)_{ij, nm} = \partial_r \psi_{nm}(r_i, s_j)`. -/
noncomputable def tensorVandermondeDr (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ) :
    Matrix (Fin (P_r + 1) × Fin (P_s + 1)) (Fin (P_r + 1) × Fin (P_s + 1)) ℝ :=
  modalVandermonde (fun (nm : Fin (P_r + 1) × Fin (P_s + 1)) rs ↦
    (orthonormalLegendrePoly nm.1).derivative.eval rs.1 * (orthonormalLegendrePoly nm.2).eval rs.2)
    (fun ij ↦ (r ij.1, s ij.2))

theorem tensorVandermondeDr_def (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ) :
    tensorVandermondeDr P_r P_s r s = modalVandermonde
      (fun (nm : Fin (P_r + 1) × Fin (P_s + 1)) rs ↦
        (orthonormalLegendrePoly nm.1).derivative.eval rs.1 *
          (orthonormalLegendrePoly nm.2).eval rs.2)
      (fun ij ↦ (r ij.1, s ij.2)) := by rfl

@[simp, grind =]
theorem tensorVandermondeDr_apply (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ)
    (ij nm : Fin (P_r + 1) × Fin (P_s + 1)) :
    tensorVandermondeDr P_r P_s r s ij nm =
      (orthonormalLegendrePoly nm.1).derivative.eval (r ij.1) *
        (orthonormalLegendrePoly nm.2).eval (s ij.2) := by rfl

theorem tensorVandermondeDr_eq_kronecker (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ) :
    tensorVandermondeDr P_r P_s r s =
      legendreDerivVandermonde1D P_r r ⊗ₖ legendreVandermonde1D P_s s := by
  ext ⟨i₁, i₂⟩ ⟨n, m⟩
  simp [tensorVandermondeDr_apply, legendreDerivVandermonde1D_apply, legendreVandermonde1D_apply]

/-- 2D `s`-derivative Vandermonde matrix
`(\mathcal{V}_s)_{ij, nm} = \partial_s \psi_{nm}(r_i, s_j)`. -/
noncomputable def tensorVandermondeDs (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ) :
    Matrix (Fin (P_r + 1) × Fin (P_s + 1)) (Fin (P_r + 1) × Fin (P_s + 1)) ℝ :=
  modalVandermonde (fun (nm : Fin (P_r + 1) × Fin (P_s + 1)) rs ↦
    (orthonormalLegendrePoly nm.1).eval rs.1 * (orthonormalLegendrePoly nm.2).derivative.eval rs.2)
    (fun ij ↦ (r ij.1, s ij.2))

theorem tensorVandermondeDs_def (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ) :
    tensorVandermondeDs P_r P_s r s = modalVandermonde
      (fun (nm : Fin (P_r + 1) × Fin (P_s + 1)) rs ↦
        (orthonormalLegendrePoly nm.1).eval rs.1 *
          (orthonormalLegendrePoly nm.2).derivative.eval rs.2)
      (fun ij ↦ (r ij.1, s ij.2)) := by rfl

@[simp, grind =]
theorem tensorVandermondeDs_apply (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ)
    (ij nm : Fin (P_r + 1) × Fin (P_s + 1)) :
    tensorVandermondeDs P_r P_s r s ij nm =
      (orthonormalLegendrePoly nm.1).eval (r ij.1) *
        (orthonormalLegendrePoly nm.2).derivative.eval (s ij.2) := by rfl

theorem tensorVandermondeDs_eq_kronecker (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ) :
    tensorVandermondeDs P_r P_s r s =
      legendreVandermonde1D P_r r ⊗ₖ legendreDerivVandermonde1D P_s s := by
  ext ⟨i₁, i₂⟩ ⟨n, m⟩
  simp [tensorVandermondeDs_apply, legendreVandermonde1D_apply, legendreDerivVandermonde1D_apply]

/-- 1D nodal Lagrange basis polynomial constructed from `legendreVandermonde1D`. -/
noncomputable def lagrangeBasis1D (P : ℕ) (r : Fin (P + 1) → ℝ) (j : Fin (P + 1)) (x : ℝ) : ℝ :=
  lagrangeNodalBasis (fun (k : Fin (P + 1)) t ↦ (orthonormalLegendrePoly k).eval t)
    (legendreVandermonde1D P r) j x

theorem lagrangeBasis1D_def (P : ℕ) (r : Fin (P + 1) → ℝ) (j : Fin (P + 1)) (x : ℝ) :
    lagrangeBasis1D P r j x =
      lagrangeNodalBasis (fun (k : Fin (P + 1)) t ↦ (orthonormalLegendrePoly k).eval t)
        (legendreVandermonde1D P r) j x := by rfl

theorem lagrangeBasis1D_cardinal {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (i j : Fin (P + 1)) : lagrangeBasis1D P r j (r i) = if i = j then 1 else 0 :=
  lagrangeNodalBasis_cardinal (fun (k : Fin (P + 1)) t ↦ (orthonormalLegendrePoly k).eval t) r
    (isUnit_legendreVandermonde1D hr) i j

/-- Polynomial form of `lagrangeBasis1D P r j` of degree `≤ P`. -/
noncomputable def lagrangeBasis1DPoly (P : ℕ) (r : Fin (P + 1) → ℝ) (j : Fin (P + 1)) : ℝ[X] :=
  ∑ k : Fin (P + 1), Polynomial.C ((legendreVandermonde1D P r)ᵀ⁻¹ j k) * orthonormalLegendrePoly k

theorem lagrangeBasis1DPoly_eval (P : ℕ) (r : Fin (P + 1) → ℝ) (j : Fin (P + 1)) (x : ℝ) :
    (lagrangeBasis1DPoly P r j).eval x = lagrangeBasis1D P r j x := by
  rw [lagrangeBasis1D_def, lagrangeNodalBasis_def, lagrangeBasis1DPoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

theorem natDegree_lagrangeBasis1DPoly_le (P : ℕ) (r : Fin (P + 1) → ℝ) (j : Fin (P + 1)) :
    (lagrangeBasis1DPoly P r j).natDegree ≤ P := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_orthonormalLegendrePoly]; exact Nat.lt_succ_iff.mp k.isLt

theorem lagrangeBasis1D_eq_lagrangeBasis {P : ℕ} {r : Fin (P + 1) → ℝ}
    (hr : Function.Injective r) (j : Fin (P + 1)) (x : ℝ) :
    lagrangeBasis1D P r j x = (Lagrange.basis Finset.univ r j).eval x := by
  rw [← lagrangeBasis1DPoly_eval]
  have hinterp := Lagrange.nodalReconstruct_eval_poly hr (natDegree_lagrangeBasis1DPoly_le P r j) x
  rw [← hinterp, Lagrange.nodalReconstruct_apply]
  have hvals : ∀ i : Fin (P + 1),
      (lagrangeBasis1DPoly P r j).eval (r i) = if i = j then 1 else 0 := fun i ↦ by
    rw [lagrangeBasis1DPoly_eval, lagrangeBasis1D_cardinal hr]
  simp_rw [hvals, smul_eq_mul, mul_ite, mul_one, mul_zero]; simp

theorem lagrangeBasis1D_gll_affine (P : ℕ) (j : Fin (P + 1)) (τ : ℝ) :
    lagrangeBasis1D P (gllNodesSymm P) j (2 * τ - 1) =
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes P) j).eval τ := by
  rw [lagrangeBasis1D_eq_lagrangeBasis (injective_gllNodesSymm P)]
  have hgll : gllNodesSymm P = fun k ↦ (-1 : ℝ) + 2 * Quadrature.gaussLobattoUnitNodes P k := by
    ext k; rw [gllNodesSymm_def]; ring
  rw [hgll, show (2 * τ - 1 : ℝ) = -1 + 2 * τ by ring]
  exact Lagrange.eval_basis_affine (by norm_num : (2 : ℝ) ≠ 0) j τ

theorem continuous_lagrangeBasis1D (P : ℕ) (r : Fin (P + 1) → ℝ) (j : Fin (P + 1)) :
    Continuous (lagrangeBasis1D P r j) := by
  rw [show lagrangeBasis1D P r j = fun x ↦ (lagrangeBasis1DPoly P r j).eval x from
    funext fun x ↦ (lagrangeBasis1DPoly_eval P r j x).symm]
  exact (lagrangeBasis1DPoly P r j).continuous

theorem deriv_lagrangeBasis1D (P : ℕ) (r : Fin (P + 1) → ℝ) (j : Fin (P + 1)) (x : ℝ) :
    deriv (lagrangeBasis1D P r j) x =
      ∑ k : Fin (P + 1),
        (legendreVandermonde1D P r)ᵀ⁻¹ j k * (orthonormalLegendrePoly k).derivative.eval x := by
  rw [show lagrangeBasis1D P r j = fun t ↦ (lagrangeBasis1DPoly P r j).eval t from
    funext fun t ↦ (lagrangeBasis1DPoly_eval P r j t).symm,
    ((lagrangeBasis1DPoly P r j).hasDerivAt x).deriv]
  simp [lagrangeBasis1DPoly, Polynomial.eval_finsetSum]

theorem deriv_lagrangeBasis1D_gll_affine (P : ℕ) (j : Fin (P + 1)) (τ : ℝ) :
    deriv (lagrangeBasis1D P (gllNodesSymm P) j) (2 * τ - 1) =
      (2 : ℝ)⁻¹ *
        (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes P) j).derivative.eval τ := by
  rw [show lagrangeBasis1D P (gllNodesSymm P) j =
      fun t ↦ (Lagrange.basis Finset.univ (gllNodesSymm P) j).eval t from
    funext fun t ↦ lagrangeBasis1D_eq_lagrangeBasis (injective_gllNodesSymm P) j t,
    ((Lagrange.basis Finset.univ (gllNodesSymm P) j).hasDerivAt _).deriv]
  have hgll : gllNodesSymm P = fun k ↦ (-1 : ℝ) + 2 * Quadrature.gaussLobattoUnitNodes P k := by
    ext k; rw [gllNodesSymm_def]; ring
  rw [hgll, show (2 * τ - 1 : ℝ) = -1 + 2 * τ by ring]
  exact Lagrange.eval_derivative_basis_affine (by norm_num : (2 : ℝ) ≠ 0) j τ

theorem sum_lagrangeBasis1D {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r) (x : ℝ) :
    ∑ j : Fin (P + 1), lagrangeBasis1D P r j x = 1 := by
  simp_rw [lagrangeBasis1D_eq_lagrangeBasis hr, ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis hr.injOn Finset.univ_nonempty, Polynomial.eval_one]

theorem sum_deriv_lagrangeBasis1D {P : ℕ} {r : Fin (P + 1) → ℝ}
    (hr : Function.Injective r) (x : ℝ) :
    ∑ j : Fin (P + 1), deriv (lagrangeBasis1D P r j) x = 0 := by
  have hhd : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin (P + 1), lagrangeBasis1D P r j t)
      (∑ j : Fin (P + 1), deriv (lagrangeBasis1D P r j) x) x :=
    HasDerivAt.fun_sum fun j _ ↦ by
      rw [show lagrangeBasis1D P r j = fun t ↦ (lagrangeBasis1DPoly P r j).eval t from
        funext fun t ↦ (lagrangeBasis1DPoly_eval P r j t).symm,
        ((lagrangeBasis1DPoly P r j).hasDerivAt x).deriv]
      exact (lagrangeBasis1DPoly P r j).hasDerivAt x
  rw [show (fun t : ℝ ↦ ∑ j : Fin (P + 1), lagrangeBasis1D P r j t) = fun _ ↦ (1 : ℝ) from
    funext (sum_lagrangeBasis1D hr)] at hhd
  exact hhd.unique (hasDerivAt_const x 1)

/-- 2D tensor-product nodal Lagrange basis function. -/
noncomputable def tensorLagrangeBasis2D (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ)
    (j : Fin (P_r + 1) × Fin (P_s + 1)) (rs : ℝ × ℝ) : ℝ :=
  lagrangeNodalBasis
    (fun (nm : Fin (P_r + 1) × Fin (P_s + 1)) (rs' : ℝ × ℝ) ↦
      tensorLegendre2D nm.1 nm.2 rs'.1 rs'.2)
    (tensorLegendreVandermonde2D P_r P_s r s) j rs

theorem tensorLagrangeBasis2D_def (P_r P_s : ℕ)
    (r : Fin (P_r + 1) → ℝ) (s : Fin (P_s + 1) → ℝ)
    (j : Fin (P_r + 1) × Fin (P_s + 1)) (rs : ℝ × ℝ) :
    tensorLagrangeBasis2D P_r P_s r s j rs = lagrangeNodalBasis
      (fun (nm : Fin (P_r + 1) × Fin (P_s + 1)) (rs' : ℝ × ℝ) ↦
        tensorLegendre2D nm.1 nm.2 rs'.1 rs'.2)
      (tensorLegendreVandermonde2D P_r P_s r s) j rs := by rfl

theorem tensorLagrangeBasis2D_cardinal {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (i j : Fin (P_r + 1) × Fin (P_s + 1)) :
    tensorLagrangeBasis2D P_r P_s r s j (r i.1, s i.2) = if i = j then 1 else 0 :=
  lagrangeNodalBasis_cardinal
    (fun (nm : Fin (P_r + 1) × Fin (P_s + 1)) (rs' : ℝ × ℝ) ↦
      tensorLegendre2D nm.1 nm.2 rs'.1 rs'.2)
    (fun k ↦ (r k.1, s k.2)) (isUnit_tensorLegendreVandermonde2D hr hs) i j

theorem inv_kronecker_eq {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] {A : Matrix I₁ I₁ ℝ} {B : Matrix I₂ I₂ ℝ}
    (hA : IsUnit A) (hB : IsUnit B) : (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB), Matrix.one_kronecker_one]

private lemma inv_transpose_kronecker_eq {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] {A : Matrix I₁ I₁ ℝ} {B : Matrix I₂ I₂ ℝ}
    (hA : IsUnit A) (hB : IsUnit B) : (A ⊗ₖ B)ᵀ⁻¹ = Aᵀ⁻¹ ⊗ₖ Bᵀ⁻¹ := by
  have hAT : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hA)
  have hBT : IsUnit Bᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hB)
  rw [← Matrix.kroneckerMap_transpose, inv_kronecker_eq hAT hBT]

theorem tensorLagrangeBasis2D_eq_mul {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (j : Fin (P_r + 1) × Fin (P_s + 1)) (rs : ℝ × ℝ) :
    tensorLagrangeBasis2D P_r P_s r s j rs =
      lagrangeBasis1D P_r r j.1 rs.1 * lagrangeBasis1D P_s s j.2 rs.2 := by
  rcases j with ⟨j₁, j₂⟩
  rw [tensorLagrangeBasis2D_def, lagrangeNodalBasis_def, tensorLegendreVandermonde2D_eq_kronecker,
    inv_transpose_kronecker_eq (isUnit_legendreVandermonde1D hr) (isUnit_legendreVandermonde1D hs),
    lagrangeBasis1D_def, lagrangeBasis1D_def, lagrangeNodalBasis_def, lagrangeNodalBasis_def,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  simp only [Matrix.kronecker_apply, tensorLegendre2D_def]; ring

/-- Repaired `r`-partial derivative formula for the 2D Lagrange nodal basis. -/
theorem deriv_r_tensorLagrangeBasis2D {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (j : Fin (P_r + 1) × Fin (P_s + 1)) (r₀ s₀ : ℝ) :
    deriv (fun r' ↦ tensorLagrangeBasis2D P_r P_s r s j (r', s₀)) r₀ =
      ∑ a : Fin (P_r + 1) × Fin (P_s + 1),
        (tensorLegendreVandermonde2D P_r P_s r s)ᵀ⁻¹ j a *
          ((orthonormalLegendrePoly a.1).derivative.eval r₀ *
            (orthonormalLegendrePoly a.2).eval s₀) := by
  rcases j with ⟨j₁, j₂⟩
  rw [show (fun r' ↦ tensorLagrangeBasis2D P_r P_s r s (j₁, j₂) (r', s₀)) =
      fun r' ↦ lagrangeBasis1D P_r r j₁ r' * lagrangeBasis1D P_s s j₂ s₀ from
    funext fun r' ↦ tensorLagrangeBasis2D_eq_mul hr hs (j₁, j₂) (r', s₀),
    deriv_mul_const_field, deriv_lagrangeBasis1D, tensorLegendreVandermonde2D_eq_kronecker,
    inv_transpose_kronecker_eq (isUnit_legendreVandermonde1D hr) (isUnit_legendreVandermonde1D hs),
    Fintype.sum_prod_type, lagrangeBasis1D_def, lagrangeNodalBasis_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_; simp only [Matrix.kronecker_apply]; ring

/-- Repaired `s`-partial derivative formula for the 2D Lagrange nodal basis. -/
theorem deriv_s_tensorLagrangeBasis2D {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (j : Fin (P_r + 1) × Fin (P_s + 1)) (r₀ s₀ : ℝ) :
    deriv (fun s' ↦ tensorLagrangeBasis2D P_r P_s r s j (r₀, s')) s₀ =
      ∑ a : Fin (P_r + 1) × Fin (P_s + 1),
        (tensorLegendreVandermonde2D P_r P_s r s)ᵀ⁻¹ j a *
          ((orthonormalLegendrePoly a.1).eval r₀ *
            (orthonormalLegendrePoly a.2).derivative.eval s₀) := by
  rcases j with ⟨j₁, j₂⟩
  rw [show (fun s' ↦ tensorLagrangeBasis2D P_r P_s r s (j₁, j₂) (r₀, s')) =
      fun s' ↦ lagrangeBasis1D P_r r j₁ r₀ * lagrangeBasis1D P_s s j₂ s' from
    funext fun s' ↦ tensorLagrangeBasis2D_eq_mul hr hs (j₁, j₂) (r₀, s'),
    deriv_const_mul_field, deriv_lagrangeBasis1D, tensorLegendreVandermonde2D_eq_kronecker,
    inv_transpose_kronecker_eq (isUnit_legendreVandermonde1D hr) (isUnit_legendreVandermonde1D hs),
    Fintype.sum_prod_type, lagrangeBasis1D_def, lagrangeNodalBasis_def,
    Finset.sum_mul (s := (Finset.univ : Finset (Fin (P_r + 1))))]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin (P_s + 1))))]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_; simp only [Matrix.kronecker_apply]; ring

end GllNodesAndVandermonde

/-! ### 3. Reference Mass, Differentiation, and Element Matrices -/

section MassDiffElementMatrices

section ElemMatrixScale

variable {I : Type*}

/-- Local element mass matrix `|\mathcal{J}^n| \mathcal{M}`. -/
def semElemMassMatrix (absJ : ℝ) (M : Matrix I I ℝ) : Matrix I I ℝ := absJ • M

theorem semElemMassMatrix_def (absJ : ℝ) (M : Matrix I I ℝ) :
    semElemMassMatrix absJ M = absJ • M := by rfl

theorem isSymm_semElemMassMatrix (absJ : ℝ) {M : Matrix I I ℝ} (hM : M.IsSymm) :
    (semElemMassMatrix absJ M).IsSymm := by
  rw [Matrix.IsSymm, semElemMassMatrix_def, Matrix.transpose_smul, hM.eq]

theorem posDef_semElemMassMatrix {absJ : ℝ} (hJ : 0 < absJ) {M : Matrix I I ℝ} (hM : M.PosDef) :
    (semElemMassMatrix absJ M).PosDef := hM.smul hJ

end ElemMatrixScale

section ElemOperators

variable {I : Type*} [Fintype I]

/-- Repaired local element advection matrix `|\mathcal{J}^n| \mathcal{M}_b \mathcal{D}`. -/
def semElemAdvectMatrix (absJ : ℝ) (D M_b : Matrix I I ℝ) : Matrix I I ℝ := absJ • (M_b * D)

theorem semElemAdvectMatrix_def (absJ : ℝ) (D M_b : Matrix I I ℝ) :
    semElemAdvectMatrix absJ D M_b = absJ • (M_b * D) := by rfl

/-- Repaired local element stiffness matrix
`|\mathcal{J}^n| \mathcal{D}^T \mathcal{M}_b \mathcal{D}`. -/
def semElemStiffMatrix (absJ : ℝ) (D M_b : Matrix I I ℝ) : Matrix I I ℝ := absJ • (Dᵀ * M_b * D)

theorem semElemStiffMatrix_def (absJ : ℝ) (D M_b : Matrix I I ℝ) :
    semElemStiffMatrix absJ D M_b = absJ • (Dᵀ * M_b * D) := by rfl

theorem semElemStiffMatrix_eq_amgCoarseMatrix (absJ : ℝ) (D M_b : Matrix I I ℝ) :
    semElemStiffMatrix absJ D M_b =
      absJ • Matrix.amgCoarseMatrix (transposeRestriction D) M_b D := by
  simp only [semElemStiffMatrix_def, Matrix.amgCoarseMatrix_def, transposeRestriction_def]

theorem isSymm_semElemStiffMatrix (absJ : ℝ) (D : Matrix I I ℝ) {M_b : Matrix I I ℝ}
    (hM : M_b.IsSymm) : (semElemStiffMatrix absJ D M_b).IsSymm := by
  rw [semElemStiffMatrix_eq_amgCoarseMatrix, Matrix.IsSymm, Matrix.transpose_smul,
    (isSymm_amgCoarseMatrix_transposeRestriction hM D).eq]

theorem posSemidef_semElemStiffMatrix {absJ : ℝ} (hJ : 0 ≤ absJ) (D : Matrix I I ℝ)
    {M_b : Matrix I I ℝ} (hM : M_b.PosSemidef) :
    (semElemStiffMatrix absJ D M_b).PosSemidef := by
  rw [semElemStiffMatrix_def]
  have h1 : (Dᵀ * M_b * D).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same D
  exact h1.smul hJ

theorem posSemidef_semElemStiffMatrix_of_posDef {absJ : ℝ} (hJ : 0 ≤ absJ) (D : Matrix I I ℝ)
    {M_b : Matrix I I ℝ} (hM : M_b.PosDef) : (semElemStiffMatrix absJ D M_b).PosSemidef :=
  posSemidef_semElemStiffMatrix hJ D hM.posSemidef

end ElemOperators

section MatrixDefs

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Reference element mass matrix `\mathcal{M} = (\mathcal{V}\mathcal{V}^T)^{-1}`. -/
noncomputable def semMassMatrix (V : Matrix I I ℝ) : Matrix I I ℝ := (V * Vᵀ)⁻¹

theorem semMassMatrix_def (V : Matrix I I ℝ) : semMassMatrix V = (V * Vᵀ)⁻¹ := by rfl

theorem isSymm_semMassMatrix (V : Matrix I I ℝ) : (semMassMatrix V).IsSymm := by
  rw [Matrix.IsSymm, semMassMatrix_def, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem semMassMatrix_eq_transpose_inv_mul_inv {V : Matrix I I ℝ} (hV : IsUnit V) :
    semMassMatrix V = Vᵀ⁻¹ * V⁻¹ := by
  have hVT : IsUnit Vᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hV)
  rw [semMassMatrix_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ,
    Matrix.mul_nonsing_inv Vᵀ (Vᵀ.isUnit_iff_isUnit_det.mp hVT),
    Matrix.one_mul, Matrix.mul_nonsing_inv V (V.isUnit_iff_isUnit_det.mp hV)]

theorem posDef_semMassMatrix {V : Matrix I I ℝ} (hV : IsUnit V) : (semMassMatrix V).PosDef := by
  have hVT : Function.Injective V.vecMul := Matrix.vecMul_injective_iff_isUnit.mpr hV
  have hVVT : (V * Vᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self V hVT
  rw [semMassMatrix_def]; exact hVVT.inv

theorem isUnit_semMassMatrix {V : Matrix I I ℝ} (hV : IsUnit V) : IsUnit (semMassMatrix V) :=
  (posDef_semMassMatrix hV).isUnit

/-- Reference differentiation matrix `\mathcal{D} = \mathcal{V}_d \mathcal{V}^{-1}`. -/
noncomputable def semRefDiffMatrix (V_d V : Matrix I I ℝ) : Matrix I I ℝ := V_d * V⁻¹

theorem semRefDiffMatrix_def (V_d V : Matrix I I ℝ) : semRefDiffMatrix V_d V = V_d * V⁻¹ := by rfl

theorem semRefDiffMatrix_eq_polyProlongation (V_d V : Matrix I I ℝ) :
    semRefDiffMatrix V_d V = polyProlongation V_d V := by rfl

theorem semRefDiffMatrix_mulVec_modal (V_d : Matrix I I ℝ) {V : Matrix I I ℝ} (hV : IsUnit V)
    (u_hat : I → ℝ) : semRefDiffMatrix V_d V *ᵥ (V *ᵥ u_hat) = V_d *ᵥ u_hat :=
  polyProlongation_mulVec_modal hV u_hat

/-- Physical-space differentiation matrix `R_d * \mathcal{D}_{\mathrm{ref}}`. -/
noncomputable def semPhysDiffMatrix (diagScale : I → ℝ) (D_ref : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.diagonal diagScale * D_ref

theorem semPhysDiffMatrix_def (diagScale : I → ℝ) (D_ref : Matrix I I ℝ) :
    semPhysDiffMatrix diagScale D_ref = Matrix.diagonal diagScale * D_ref := by rfl

@[simp, grind =]
theorem semPhysDiffMatrix_apply (diagScale : I → ℝ) (D_ref : Matrix I I ℝ) (i j : I) :
    semPhysDiffMatrix diagScale D_ref i j = diagScale i * D_ref i j := by
  simp [semPhysDiffMatrix_def]

end MatrixDefs

theorem semMassMatrix_kronecker {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] {V₁ : Matrix I₁ I₁ ℝ} {V₂ : Matrix I₂ I₂ ℝ}
    (h1 : IsUnit V₁) (h2 : IsUnit V₂) :
    semMassMatrix (V₁ ⊗ₖ V₂) = semMassMatrix V₁ ⊗ₖ semMassMatrix V₂ := by
  have hV : IsUnit (V₁ ⊗ₖ V₂) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp h1).pow _).mul
      (((Matrix.isUnit_iff_isUnit_det _).mp h2).pow _)
  rw [semMassMatrix_eq_transpose_inv_mul_inv hV, semMassMatrix_eq_transpose_inv_mul_inv h1,
    semMassMatrix_eq_transpose_inv_mul_inv h2, inv_transpose_kronecker_eq h1 h2,
    inv_kronecker_eq h1 h2, ← Matrix.mul_kronecker_mul]

theorem semRefDiffMatrix_dr_eq_kronecker {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s) :
    semRefDiffMatrix (tensorVandermondeDr P_r P_s r s) (tensorLegendreVandermonde2D P_r P_s r s) =
      semRefDiffMatrix (legendreDerivVandermonde1D P_r r) (legendreVandermonde1D P_r r) ⊗ₖ
        (1 : Matrix (Fin (P_s + 1)) (Fin (P_s + 1)) ℝ) := by
  have hVs := isUnit_legendreVandermonde1D hs
  rw [semRefDiffMatrix_def, tensorVandermondeDr_eq_kronecker,
    tensorLegendreVandermonde2D_eq_kronecker,
    inv_kronecker_eq (isUnit_legendreVandermonde1D hr) hVs, ← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hVs), semRefDiffMatrix_def]

theorem semRefDiffMatrix_ds_eq_kronecker {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s) :
    semRefDiffMatrix (tensorVandermondeDs P_r P_s r s) (tensorLegendreVandermonde2D P_r P_s r s) =
      (1 : Matrix (Fin (P_r + 1)) (Fin (P_r + 1)) ℝ) ⊗ₖ
        semRefDiffMatrix (legendreDerivVandermonde1D P_s s) (legendreVandermonde1D P_s s) := by
  have hVr := isUnit_legendreVandermonde1D hr
  rw [semRefDiffMatrix_def, tensorVandermondeDs_eq_kronecker,
    tensorLegendreVandermonde2D_eq_kronecker,
    inv_kronecker_eq hVr (isUnit_legendreVandermonde1D hs), ← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hVr), semRefDiffMatrix_def]

theorem semMassMatrix_1D_eq_integral {P : ℕ} {r : Fin (P + 1) → ℝ}
    (hr : Function.Injective r) (i j : Fin (P + 1)) :
    semMassMatrix (legendreVandermonde1D P r) i j =
      ∫ x in (-1 : ℝ)..1, lagrangeBasis1D P r i x * lagrangeBasis1D P r j x := by
  let c : Fin (P + 1) → Fin (P + 1) → ℝ :=
    fun a b ↦ (legendreVandermonde1D P r)ᵀ⁻¹ i a * (legendreVandermonde1D P r)ᵀ⁻¹ j b
  have hfun : (fun x : ℝ ↦ lagrangeBasis1D P r i x * lagrangeBasis1D P r j x) =
      fun x : ℝ ↦ ∑ a : Fin (P + 1), ∑ b : Fin (P + 1), c a b *
        ((orthonormalLegendrePoly a).eval x * (orthonormalLegendrePoly b).eval x) := by
    ext x; simp only [lagrangeBasis1D_def, lagrangeNodalBasis_def, Finset.sum_mul_sum, c]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hfun, integral_1D_sum_mul c _ fun k ↦ (orthonormalLegendrePoly k).continuous]
  have hsum : ∑ a : Fin (P + 1), ∑ b : Fin (P + 1), c a b *
      (∫ x in (-1 : ℝ)..1, (orthonormalLegendrePoly a).eval x *
        (orthonormalLegendrePoly b).eval x) =
      ∑ a : Fin (P + 1), c a a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [integral_orthonormalLegendrePoly_mul, Fin.val_inj]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsum, semMassMatrix_eq_transpose_inv_mul_inv (isUnit_legendreVandermonde1D hr),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [c, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]

theorem semMassMatrix_2D_eq_integral {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (i j : Fin (P_r + 1) × Fin (P_s + 1)) :
    semMassMatrix (tensorLegendreVandermonde2D P_r P_s r s) i j =
      ∫ r' in (-1 : ℝ)..1, ∫ s' in (-1 : ℝ)..1,
        tensorLagrangeBasis2D P_r P_s r s i (r', s') *
          tensorLagrangeBasis2D P_r P_s r s j (r', s') := by
  simp_rw [tensorLagrangeBasis2D_eq_mul hr hs]
  rw [integral_2D_sep, ← semMassMatrix_1D_eq_integral hr i.1 j.1,
    ← semMassMatrix_1D_eq_integral hs i.2 j.2, tensorLegendreVandermonde2D_eq_kronecker,
    semMassMatrix_kronecker (isUnit_legendreVandermonde1D hr) (isUnit_legendreVandermonde1D hs),
    Matrix.kronecker_apply]

theorem modal_expansion_eq_sum_lagrangeNodalBasis {I X : Type*} [Fintype I] [DecidableEq I]
    {ψ : I → X → ℝ} {x : I → X} (hV : IsUnit (modalVandermonde ψ x)) (c : I → ℝ) (y : X) :
    ∑ a : I, c a * ψ a y =
      ∑ k : I, (∑ a : I, modalVandermonde ψ x k a * c a) *
        lagrangeNodalBasis ψ (modalVandermonde ψ x) k y := by
  let V := modalVandermonde ψ x
  have hinvV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hV)
  symm
  calc ∑ k : I, (∑ a : I, V k a * c a) * lagrangeNodalBasis ψ V k y
      = ∑ k : I, (∑ a : I, V k a * c a) * (∑ b : I, Vᵀ⁻¹ k b * ψ b y) := by rfl
    _ = ∑ a : I, c a * ∑ b : I, (∑ k : I, V⁻¹ b k * V k a) * ψ b y := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]; ring
    _ = ∑ a : I, c a * ψ a y := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hcol : ∀ b : I, ∑ k : I, V⁻¹ b k * V k a = if b = a then 1 else 0 := fun b ↦ by
          simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hinvV b) a
        simp_rw [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem deriv_lagrangeBasis1D_eq_sum {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (j : Fin (P + 1)) (x : ℝ) :
    deriv (lagrangeBasis1D P r j) x =
      ∑ k : Fin (P + 1),
        semRefDiffMatrix (legendreDerivVandermonde1D P r) (legendreVandermonde1D P r) k j *
          lagrangeBasis1D P r k x := by
  have hdeg : (lagrangeBasis1DPoly P r j).derivative.natDegree ≤ P :=
    (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans (natDegree_lagrangeBasis1DPoly_le P r j))
  obtain ⟨c, hc⟩ := poly_eq_sum_orthonormalLegendrePoly P hdeg
  have hc_eval : ∀ t : ℝ, deriv (lagrangeBasis1D P r j) t =
      ∑ a : Fin (P + 1), c a * (orthonormalLegendrePoly a).eval t := fun t ↦ by
    rw [show lagrangeBasis1D P r j = fun u ↦ (lagrangeBasis1DPoly P r j).eval u from
        funext fun u ↦ (lagrangeBasis1DPoly_eval P r j u).symm,
      ((lagrangeBasis1DPoly P r j).hasDerivAt t).deriv]
    simpa [Polynomial.eval_finsetSum] using congrArg (Polynomial.eval t) hc
  have hnodal : ∀ k : Fin (P + 1),
      (∑ a : Fin (P + 1), legendreVandermonde1D P r k a * c a) =
        semRefDiffMatrix (legendreDerivVandermonde1D P r) (legendreVandermonde1D P r) k j :=
    fun k ↦ by
      have hsum1 : ∑ a : Fin (P + 1), legendreVandermonde1D P r k a * c a =
          deriv (lagrangeBasis1D P r j) (r k) := by
        rw [hc_eval (r k)]; exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
      rw [hsum1, deriv_lagrangeBasis1D, semRefDiffMatrix_def, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply,
        legendreDerivVandermonde1D_apply, mul_comm]
  rw [hc_eval x, modal_expansion_eq_sum_lagrangeNodalBasis (isUnit_legendreVandermonde1D hr) c x]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← legendreVandermonde1D_def, hnodal k, lagrangeBasis1D_def]

theorem deriv_lagrangeBasis1D_node {P : ℕ} {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (i j : Fin (P + 1)) :
    deriv (lagrangeBasis1D P r j) (r i) =
      semRefDiffMatrix (legendreDerivVandermonde1D P r) (legendreVandermonde1D P r) i j := by
  rw [deriv_lagrangeBasis1D_eq_sum hr j (r i)]
  simp_rw [lagrangeBasis1D_cardinal hr i, mul_ite, mul_one, mul_zero]; simp

theorem deriv_r_tensorLagrangeBasis2D_node {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (i j : Fin (P_r + 1) × Fin (P_s + 1)) :
    deriv (fun r' ↦ tensorLagrangeBasis2D P_r P_s r s j (r', s i.2)) (r i.1) =
      semRefDiffMatrix (tensorVandermondeDr P_r P_s r s)
        (tensorLegendreVandermonde2D P_r P_s r s) i j := by
  rw [show (fun r' ↦ tensorLagrangeBasis2D P_r P_s r s j (r', s i.2)) =
      fun r' ↦ lagrangeBasis1D P_r r j.1 r' * lagrangeBasis1D P_s s j.2 (s i.2) from
    funext fun r' ↦ tensorLagrangeBasis2D_eq_mul hr hs j (r', s i.2),
    deriv_mul_const_field, deriv_lagrangeBasis1D_node hr i.1 j.1,
    lagrangeBasis1D_cardinal hs i.2 j.2, semRefDiffMatrix_dr_eq_kronecker hr hs,
    Matrix.kronecker_apply, Matrix.one_apply]

theorem deriv_s_tensorLagrangeBasis2D_node {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (i j : Fin (P_r + 1) × Fin (P_s + 1)) :
    deriv (fun s' ↦ tensorLagrangeBasis2D P_r P_s r s j (r i.1, s')) (s i.2) =
      semRefDiffMatrix (tensorVandermondeDs P_r P_s r s)
        (tensorLegendreVandermonde2D P_r P_s r s) i j := by
  rw [show (fun s' ↦ tensorLagrangeBasis2D P_r P_s r s j (r i.1, s')) =
      fun s' ↦ lagrangeBasis1D P_r r j.1 (r i.1) * lagrangeBasis1D P_s s j.2 s' from
    funext fun s' ↦ tensorLagrangeBasis2D_eq_mul hr hs j (r i.1, s'),
    deriv_const_mul_field, deriv_lagrangeBasis1D_node hs i.2 j.2,
    lagrangeBasis1D_cardinal hr i.1 j.1, semRefDiffMatrix_ds_eq_kronecker hr hs,
    Matrix.kronecker_apply, Matrix.one_apply]

theorem semRefDiffMatrix_1D_mulVec_one {P : ℕ} {r : Fin (P + 1) → ℝ}
    (hr : Function.Injective r) :
    semRefDiffMatrix (legendreDerivVandermonde1D P r) (legendreVandermonde1D P r) *ᵥ
      (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one]
  simp_rw [← deriv_lagrangeBasis1D_node hr i]; exact sum_deriv_lagrangeBasis1D hr (r i)

theorem semRefDiffMatrix_dr_mulVec_one {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s) :
    semRefDiffMatrix (tensorVandermondeDr P_r P_s r s) (tensorLegendreVandermonde2D P_r P_s r s) *ᵥ
      (fun _ ↦ (1 : ℝ)) = 0 := by
  ext ⟨i₁, i₂⟩; rw [semRefDiffMatrix_dr_eq_kronecker hr hs]
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simpa [Matrix.mulVec, dotProduct] using congr_fun (semRefDiffMatrix_1D_mulVec_one hr) i₁

theorem semRefDiffMatrix_ds_mulVec_one {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s) :
    semRefDiffMatrix (tensorVandermondeDs P_r P_s r s) (tensorLegendreVandermonde2D P_r P_s r s) *ᵥ
      (fun _ ↦ (1 : ℝ)) = 0 := by
  ext ⟨i₁, i₂⟩; rw [semRefDiffMatrix_ds_eq_kronecker hr hs]
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, zero_mul]
  rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simpa [Matrix.mulVec, dotProduct] using congr_fun (semRefDiffMatrix_1D_mulVec_one hs) i₂

theorem semElemAdvectMatrix_1D_eq_integral {P : ℕ} {r : Fin (P + 1) → ℝ}
    (hr : Function.Injective r) (i j : Fin (P + 1)) :
    let V := legendreVandermonde1D P r
    let V_d := legendreDerivVandermonde1D P r
    semElemAdvectMatrix 1 (semRefDiffMatrix V_d V) (semMassMatrix V) i j =
      ∫ x in (-1 : ℝ)..1, lagrangeBasis1D P r i x * deriv (lagrangeBasis1D P r j) x := by
  intro V V_d
  have hfun : (fun x : ℝ ↦ lagrangeBasis1D P r i x * deriv (lagrangeBasis1D P r j) x) =
      fun x : ℝ ↦ ∑ k : Fin (P + 1),
        semRefDiffMatrix V_d V k j * (lagrangeBasis1D P r i x * lagrangeBasis1D P r k x) := by
    ext x; rw [deriv_lagrangeBasis1D_eq_sum hr j x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ k : Fin (P + 1), IntervalIntegrable (fun x : ℝ ↦
      semRefDiffMatrix V_d V k j * (lagrangeBasis1D P r i x * lagrangeBasis1D P r k x))
      volume (-1) 1 :=
    fun k ↦ (continuous_const.mul ((continuous_lagrangeBasis1D P r i).mul
      (continuous_lagrangeBasis1D P r k))).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_finsetSum fun k _ ↦ hint k,
    semElemAdvectMatrix_def, one_smul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← semMassMatrix_1D_eq_integral hr i k, mul_comm]

theorem semElemAdvectMatrix_dr_eq_integral {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (i j : Fin (P_r + 1) × Fin (P_s + 1)) :
    let V := tensorLegendreVandermonde2D P_r P_s r s
    let V_dr := tensorVandermondeDr P_r P_s r s
    semElemAdvectMatrix 1 (semRefDiffMatrix V_dr V) (semMassMatrix V) i j =
      ∫ r' in (-1 : ℝ)..1, ∫ s' in (-1 : ℝ)..1,
        tensorLagrangeBasis2D P_r P_s r s i (r', s') *
          deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s j (t, s')) r' := by
  intro V V_dr
  have hder : ∀ r' s' : ℝ,
      deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s j (t, s')) r' =
        deriv (lagrangeBasis1D P_r r j.1) r' * lagrangeBasis1D P_s s j.2 s' := fun r' s' ↦ by
    rw [show (fun t ↦ tensorLagrangeBasis2D P_r P_s r s j (t, s')) =
        fun t ↦ lagrangeBasis1D P_r r j.1 t * lagrangeBasis1D P_s s j.2 s' from
      funext fun t ↦ tensorLagrangeBasis2D_eq_mul hr hs j (t, s'), deriv_mul_const_field]
  simp_rw [tensorLagrangeBasis2D_eq_mul hr hs i, hder]
  rw [integral_2D_sep (lagrangeBasis1D P_r r i.1) (deriv (lagrangeBasis1D P_r r j.1))
      (lagrangeBasis1D P_s s i.2) (lagrangeBasis1D P_s s j.2),
    ← semElemAdvectMatrix_1D_eq_integral hr i.1 j.1, ← semMassMatrix_1D_eq_integral hs i.2 j.2]
  dsimp only [V, V_dr]
  rw [semElemAdvectMatrix_def, semElemAdvectMatrix_def, one_smul, one_smul,
    semRefDiffMatrix_dr_eq_kronecker hr hs, tensorLegendreVandermonde2D_eq_kronecker,
    semMassMatrix_kronecker (isUnit_legendreVandermonde1D hr) (isUnit_legendreVandermonde1D hs),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.kronecker_apply]

theorem semElemAdvectMatrix_ds_eq_integral {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (i j : Fin (P_r + 1) × Fin (P_s + 1)) :
    let V := tensorLegendreVandermonde2D P_r P_s r s
    let V_ds := tensorVandermondeDs P_r P_s r s
    semElemAdvectMatrix 1 (semRefDiffMatrix V_ds V) (semMassMatrix V) i j =
      ∫ r' in (-1 : ℝ)..1, ∫ s' in (-1 : ℝ)..1,
        tensorLagrangeBasis2D P_r P_s r s i (r', s') *
          deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s j (r', t)) s' := by
  intro V V_ds
  have hder : ∀ r' s' : ℝ,
      deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s j (r', t)) s' =
        lagrangeBasis1D P_r r j.1 r' * deriv (lagrangeBasis1D P_s s j.2) s' := fun r' s' ↦ by
    rw [show (fun t ↦ tensorLagrangeBasis2D P_r P_s r s j (r', t)) =
        fun t ↦ lagrangeBasis1D P_r r j.1 r' * lagrangeBasis1D P_s s j.2 t from
      funext fun t ↦ tensorLagrangeBasis2D_eq_mul hr hs j (r', t), deriv_const_mul_field]
  simp_rw [tensorLagrangeBasis2D_eq_mul hr hs i, hder]
  rw [integral_2D_sep (lagrangeBasis1D P_r r i.1) (lagrangeBasis1D P_r r j.1)
      (lagrangeBasis1D P_s s i.2) (deriv (lagrangeBasis1D P_s s j.2)),
    ← semMassMatrix_1D_eq_integral hr i.1 j.1, ← semElemAdvectMatrix_1D_eq_integral hs i.2 j.2]
  dsimp only [V, V_ds]
  rw [semElemAdvectMatrix_def, semElemAdvectMatrix_def, one_smul, one_smul,
    semRefDiffMatrix_ds_eq_kronecker hr hs, tensorLegendreVandermonde2D_eq_kronecker,
    semMassMatrix_kronecker (isUnit_legendreVandermonde1D hr) (isUnit_legendreVandermonde1D hs),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.kronecker_apply]

theorem semElemStiffMatrix_1D_eq_integral {P : ℕ} {r : Fin (P + 1) → ℝ}
    (hr : Function.Injective r) (i j : Fin (P + 1)) :
    let V := legendreVandermonde1D P r
    let V_d := legendreDerivVandermonde1D P r
    let M := semMassMatrix V
    let D := semRefDiffMatrix V_d V
    semElemStiffMatrix 1 D M i j =
      ∫ x in (-1 : ℝ)..1, deriv (lagrangeBasis1D P r i) x * deriv (lagrangeBasis1D P r j) x := by
  intro V V_d M D
  have hfun : (fun x : ℝ ↦ deriv (lagrangeBasis1D P r i) x * deriv (lagrangeBasis1D P r j) x) =
      fun x : ℝ ↦ ∑ k : Fin (P + 1), ∑ l : Fin (P + 1),
        (D k i * D l j) * (lagrangeBasis1D P r k x * lagrangeBasis1D P r l x) := by
    ext x
    rw [deriv_lagrangeBasis1D_eq_sum hr i x, deriv_lagrangeBasis1D_eq_sum hr j x,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfun, integral_1D_sum_mul _ _ (continuous_lagrangeBasis1D P r)]
  simp_rw [← semMassMatrix_1D_eq_integral hr, semElemStiffMatrix_def, one_smul, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem semElemStiffMatrix_dr_eq_integral {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (i j : Fin (P_r + 1) × Fin (P_s + 1)) :
    let V := tensorLegendreVandermonde2D P_r P_s r s
    let V_dr := tensorVandermondeDr P_r P_s r s
    semElemStiffMatrix 1 (semRefDiffMatrix V_dr V) (semMassMatrix V) i j =
      ∫ r' in (-1 : ℝ)..1, ∫ s' in (-1 : ℝ)..1,
        deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s i (t, s')) r' *
          deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s j (t, s')) r' := by
  intro V V_dr
  have hder : ∀ (k : Fin (P_r + 1) × Fin (P_s + 1)) (r' s' : ℝ),
      deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s k (t, s')) r' =
        deriv (lagrangeBasis1D P_r r k.1) r' * lagrangeBasis1D P_s s k.2 s' := fun k r' s' ↦ by
    rw [show (fun t ↦ tensorLagrangeBasis2D P_r P_s r s k (t, s')) =
        fun t ↦ lagrangeBasis1D P_r r k.1 t * lagrangeBasis1D P_s s k.2 s' from
      funext fun t ↦ tensorLagrangeBasis2D_eq_mul hr hs k (t, s'), deriv_mul_const_field]
  simp_rw [hder i, hder j]
  rw [integral_2D_sep (deriv (lagrangeBasis1D P_r r i.1)) (deriv (lagrangeBasis1D P_r r j.1))
      (lagrangeBasis1D P_s s i.2) (lagrangeBasis1D P_s s j.2),
    ← semElemStiffMatrix_1D_eq_integral hr i.1 j.1, ← semMassMatrix_1D_eq_integral hs i.2 j.2]
  dsimp only [V, V_dr]
  rw [semElemStiffMatrix_def, semElemStiffMatrix_def, one_smul, one_smul,
    semRefDiffMatrix_dr_eq_kronecker hr hs, tensorLegendreVandermonde2D_eq_kronecker,
    semMassMatrix_kronecker (isUnit_legendreVandermonde1D hr) (isUnit_legendreVandermonde1D hs),
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.kronecker_apply]

theorem semElemStiffMatrix_ds_eq_integral {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (i j : Fin (P_r + 1) × Fin (P_s + 1)) :
    let V := tensorLegendreVandermonde2D P_r P_s r s
    let V_ds := tensorVandermondeDs P_r P_s r s
    semElemStiffMatrix 1 (semRefDiffMatrix V_ds V) (semMassMatrix V) i j =
      ∫ r' in (-1 : ℝ)..1, ∫ s' in (-1 : ℝ)..1,
        deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s i (r', t)) s' *
          deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s j (r', t)) s' := by
  intro V V_ds
  have hder : ∀ (k : Fin (P_r + 1) × Fin (P_s + 1)) (r' s' : ℝ),
      deriv (fun t ↦ tensorLagrangeBasis2D P_r P_s r s k (r', t)) s' =
        lagrangeBasis1D P_r r k.1 r' * deriv (lagrangeBasis1D P_s s k.2) s' := fun k r' s' ↦ by
    rw [show (fun t ↦ tensorLagrangeBasis2D P_r P_s r s k (r', t)) =
        fun t ↦ lagrangeBasis1D P_r r k.1 r' * lagrangeBasis1D P_s s k.2 t from
      funext fun t ↦ tensorLagrangeBasis2D_eq_mul hr hs k (r', t), deriv_const_mul_field]
  simp_rw [hder i, hder j]
  rw [integral_2D_sep (lagrangeBasis1D P_r r i.1) (lagrangeBasis1D P_r r j.1)
      (deriv (lagrangeBasis1D P_s s i.2)) (deriv (lagrangeBasis1D P_s s j.2)),
    ← semMassMatrix_1D_eq_integral hr i.1 j.1, ← semElemStiffMatrix_1D_eq_integral hs i.2 j.2]
  dsimp only [V, V_ds]
  rw [semElemStiffMatrix_def, semElemStiffMatrix_def, one_smul, one_smul,
    semRefDiffMatrix_ds_eq_kronecker hr hs, tensorLegendreVandermonde2D_eq_kronecker,
    semMassMatrix_kronecker (isUnit_legendreVandermonde1D hr) (isUnit_legendreVandermonde1D hs),
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.kronecker_apply]

theorem semElemStiffMatrix_1D_mulVec_one {P : ℕ} {r : Fin (P + 1) → ℝ}
    (hr : Function.Injective r) (absJ : ℝ) (M_b : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ) :
    semElemStiffMatrix absJ
        (semRefDiffMatrix (legendreDerivVandermonde1D P r) (legendreVandermonde1D P r)) M_b *ᵥ
      (fun _ ↦ (1 : ℝ)) = 0 := by
  simp only [semElemStiffMatrix_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    semRefDiffMatrix_1D_mulVec_one hr, Matrix.mulVec_zero, smul_zero]

theorem semElemStiffMatrix_dr_mulVec_one {P_r P_s : ℕ}
    {r : Fin (P_r + 1) → ℝ} {s : Fin (P_s + 1) → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s) (absJ : ℝ)
    (M_b : Matrix (Fin (P_r + 1) × Fin (P_s + 1)) (Fin (P_r + 1) × Fin (P_s + 1)) ℝ) :
    semElemStiffMatrix absJ
        (semRefDiffMatrix (tensorVandermondeDr P_r P_s r s)
          (tensorLegendreVandermonde2D P_r P_s r s)) M_b *ᵥ
      (fun _ ↦ (1 : ℝ)) = 0 := by
  simp only [semElemStiffMatrix_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    semRefDiffMatrix_dr_mulVec_one hr hs, Matrix.mulVec_zero, smul_zero]

end MassDiffElementMatrices

end Papers.arxiv_2411_14977
