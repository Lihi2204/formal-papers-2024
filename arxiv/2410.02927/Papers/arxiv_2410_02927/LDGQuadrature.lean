module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02927.LDGSpace

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gauss–Legendre Nodal Basis, Quadrature Collapse, and LDG Non-Vacuity Witnesses

Continuation of `Papers.«arxiv-2410.02927».LDGSpace` formalizing the Gauss–Legendre nodal basis,
exact quadrature collapse for the reaction form, `L²`-orthogonality, and concrete non-vacuity
witnesses on a `2 × 2` uniform mesh from Section 2.1 (`\label{subsec:LDG}`, lines 208–217) of
González-Tabernero, López-Salas, Castro-Díaz, and García-Rodríguez (`arXiv:2410.02927`).

## Main declarations

* `glNode`, `glWeight`, `strictMono_glNode`, `injective_glNode`, `glNode_mem_Ioo`,
  `glWeight_pos`, `sum_glWeight`, `glQuadrature_exact_poly`.
* `cellMapX`, `cellMapY`, `cellInvMapX`, `cellInvMapY`, `glPhysNodeX`, `glPhysNodeY`,
  `glNodalBasis`, `glNodalBasis_node`, `glNodalBasisPoly`, `rectInner_eq_ref_integral`,
  `ldgH_eq_ref_integral`, `ldgH_glQuadrature_eq`, `rectInner_glNodalBasis`.
* `witnessMesh`, `witnessQuadPoly`, `witnessLDG`, `witness_dx_pos`, `witness_ldgEval_sw`,
  `witness_ldgEval_ne`, `witness_glNodalBasis_self`, `witness_glNodalBasis_ne`,
  `witness_globalInner_pos`.

## Source correspondence

* `main.tex` (`\label{subsec:LDG}`, lines 208–217).

## Formalization notes

None.
-/

@[expose] public section

open NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial

namespace Papers.arxiv_2410_02927

private lemma integrableOn_uIoc_quad {xa xb ya yb : ℝ} (φ : ℝ → ℝ → ℝ)
    (hφ : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2)) :
    MeasureTheory.IntegrableOn (Function.uncurry φ) (Set.uIoc xa xb ×ˢ Set.uIoc ya yb) :=
  ((hφ.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private lemma intervalIntegrable_inner_y_quad {xa xb ya yb : ℝ} (φ : ℝ → ℝ → ℝ)
    (hφ : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2)) :
    IntervalIntegrable (fun a ↦ ∫ b in ya..yb, φ a b) MeasureTheory.volume xa xb := by
  have hint := integrableOn_uIoc_quad (xa := xa) (xb := xb) (ya := ya) (yb := yb) φ hφ
  change MeasureTheory.Integrable _ (MeasureTheory.volume.restrict _) at hint
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict] at hint
  rw [intervalIntegrable_iff]; simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact hint.integral_prod_left.smul (if ya ≤ yb then (1 : ℝ) else -1)

/-! ### Gauss–Legendre Nodal Basis and Exact Reaction Quadrature -/

section GaussLegendreNodal

/-- Reference `(k + 1)`-point Gauss–Legendre nodes on `[-1, 1]`. -/
noncomputable def glNode (k : ℕ) (m : Fin (k + 1)) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes k m - 1
theorem glNode_def (k : ℕ) : glNode k = fun m ↦ 2 * Quadrature.gaussLegendreUnitNodes k m - 1 := rfl
@[simp, grind =] theorem glNode_apply (k : ℕ) (m : Fin (k + 1)) :
    glNode k m = 2 * Quadrature.gaussLegendreUnitNodes k m - 1 := rfl
/-- Reference `(k + 1)`-point Gauss–Legendre quadrature weights on `[-1, 1]`. -/
noncomputable def glWeight (k : ℕ) (m : Fin (k + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule k).weights m
theorem glWeight_def (k : ℕ) :
    glWeight k = fun m ↦ 2 * (Quadrature.gaussLegendreUnitRule k).weights m := rfl
@[simp, grind =] theorem glWeight_apply (k : ℕ) (m : Fin (k + 1)) :
    glWeight k m = 2 * (Quadrature.gaussLegendreUnitRule k).weights m := rfl
theorem strictMono_glNode (k : ℕ) : StrictMono (glNode k) := fun _ _ hm ↦ by
  simp only [glNode_apply]; linarith [Quadrature.strictMono_gaussLegendreUnitNodes k hm]
theorem injective_glNode (k : ℕ) : Function.Injective (glNode k) := (strictMono_glNode k).injective
theorem glNode_mem_Ioo (k : ℕ) (m : Fin (k + 1)) : glNode k m ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo k m
  simp only [glNode_apply, Set.mem_Ioo] at hmem ⊢
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
theorem glWeight_pos (k : ℕ) (m : Fin (k + 1)) : 0 < glWeight k m :=
  mul_pos two_pos (Quadrature.isPositive_gaussLegendreUnitRule k m)
theorem sum_glWeight (k : ℕ) : ∑ m : Fin (k + 1), glWeight k m = 2 := by
  simp_rw [glWeight_apply, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule k).sum_weights, mul_one]
/-- Exactness of `(k + 1)`-point Gauss–Legendre quadrature on `[-1, 1]` for degree `≤ 2k + 1`. -/
theorem glQuadrature_exact_poly (k : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k + 1) :
    ∑ m : Fin (k + 1), glWeight k m * p.eval (glNode k m) = ∫ ξ in (-1 : ℝ)..1, p.eval ξ := by
  let q : ℝ[X] := p.comp (Polynomial.C 2 * Polynomial.X - Polynomial.C 1)
  have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X - Polynomial.C 1).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hq_deg : q.natDegree ≤ 2 * k + 1 :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left p.natDegree hlin)).trans
      (by rw [mul_one]; exact hp)
  have hex := Quadrature.isExactOfDegree_gaussLegendreUnitRule k q hq_deg
  rw [Quadrature.UnitRule.eval_apply] at hex
  simp only [Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul,
    show ∀ t : ℝ, q.eval t = p.eval (2 * t - 1) from fun t ↦ by simp [q, Polynomial.eval_comp]]
    at hex
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun ξ ↦ p.eval ξ) (by norm_num : (2 : ℝ) ≠ 0) 1
  simp only [mul_zero, zero_sub, mul_one, smul_eq_mul] at hsub; norm_num at hsub
  rw [show ∑ m : Fin (k + 1), glWeight k m * p.eval (glNode k m) =
      2 * ∑ m : Fin (k + 1), (Quadrature.gaussLegendreUnitRule k).weights m *
        p.eval (2 * Quadrature.gaussLegendreUnitNodes k m - 1) by
      simp_rw [glWeight_apply, glNode_apply, Finset.mul_sum, mul_assoc], hex, hsub]; ring

section CellMapsAndBasis
variable {N M : ℕ} (mesh : RectMesh N M)

/-- Affine bijection `T_i^x : [-1, 1] → [x_i, x_{i+1}]`. -/
noncomputable def cellMapX (i : Fin N) (ξ : ℝ) : ℝ :=
  affineFromRef (mesh.x i.castSucc) (mesh.x i.succ) ξ
theorem cellMapX_def (i : Fin N) :
    cellMapX mesh i = fun ξ ↦ affineFromRef (mesh.x i.castSucc) (mesh.x i.succ) ξ := rfl
@[grind =] theorem cellMapX_apply (i : Fin N) (ξ : ℝ) :
    cellMapX mesh i ξ = affineFromRef (mesh.x i.castSucc) (mesh.x i.succ) ξ := rfl
/-- Affine bijection `T_j^y : [-1, 1] → [y_j, y_{j+1}]`. -/
noncomputable def cellMapY (j : Fin M) (η : ℝ) : ℝ :=
  affineFromRef (mesh.y j.castSucc) (mesh.y j.succ) η
theorem cellMapY_def (j : Fin M) :
    cellMapY mesh j = fun η ↦ affineFromRef (mesh.y j.castSucc) (mesh.y j.succ) η := rfl
@[grind =] theorem cellMapY_apply (j : Fin M) (η : ℝ) :
    cellMapY mesh j η = affineFromRef (mesh.y j.castSucc) (mesh.y j.succ) η := rfl
/-- Inverse affine map `(T_i^x)^{-1} : ℝ → ℝ`. -/
noncomputable def cellInvMapX (i : Fin N) (a : ℝ) : ℝ :=
  2 * (a - mesh.x i.castSucc) / mesh.dx i - 1
theorem cellInvMapX_def (i : Fin N) :
    cellInvMapX mesh i = fun a ↦ 2 * (a - mesh.x i.castSucc) / mesh.dx i - 1 := rfl
@[grind =] theorem cellInvMapX_apply (i : Fin N) (a : ℝ) :
    cellInvMapX mesh i a = 2 * (a - mesh.x i.castSucc) / mesh.dx i - 1 := rfl
/-- Inverse affine map `(T_j^y)^{-1} : ℝ → ℝ`. -/
noncomputable def cellInvMapY (j : Fin M) (b : ℝ) : ℝ :=
  2 * (b - mesh.y j.castSucc) / mesh.dy j - 1
theorem cellInvMapY_def (j : Fin M) :
    cellInvMapY mesh j = fun b ↦ 2 * (b - mesh.y j.castSucc) / mesh.dy j - 1 := rfl
@[grind =] theorem cellInvMapY_apply (j : Fin M) (b : ℝ) :
    cellInvMapY mesh j b = 2 * (b - mesh.y j.castSucc) / mesh.dy j - 1 := rfl
theorem cellMapX_eq_midpoint_add (i : Fin N) (ξ : ℝ) :
    cellMapX mesh i ξ = (mesh.x i.succ + mesh.x i.castSucc) / 2 + (mesh.dx i / 2) * ξ := by
  simp only [cellMapX_apply, affineFromRef_apply, RectMesh.dx_apply]; ring
theorem cellMapY_eq_midpoint_add (j : Fin M) (η : ℝ) :
    cellMapY mesh j η = (mesh.y j.succ + mesh.y j.castSucc) / 2 + (mesh.dy j / 2) * η := by
  simp only [cellMapY_apply, affineFromRef_apply, RectMesh.dy_apply]; ring
@[simp, grind =] theorem cellInvMapX_cellMapX (i : Fin N) (ξ : ℝ) :
    cellInvMapX mesh i (cellMapX mesh i ξ) = ξ := by
  have hdx := mesh.dx_ne_zero i
  simp only [cellInvMapX_apply, cellMapX_apply, affineFromRef_apply, RectMesh.dx_apply] at hdx ⊢
  field_simp [hdx]; ring
@[simp, grind =] theorem cellInvMapY_cellMapY (j : Fin M) (η : ℝ) :
    cellInvMapY mesh j (cellMapY mesh j η) = η := by
  have hdy := mesh.dy_ne_zero j
  simp only [cellInvMapY_apply, cellMapY_apply, affineFromRef_apply, RectMesh.dy_apply] at hdy ⊢
  field_simp [hdy]; ring
@[simp, grind =] theorem cellMapX_cellInvMapX (i : Fin N) (a : ℝ) :
    cellMapX mesh i (cellInvMapX mesh i a) = a := by
  have hdx := mesh.dx_ne_zero i
  simp only [cellInvMapX_apply, cellMapX_apply, affineFromRef_apply, RectMesh.dx_apply] at hdx ⊢
  field_simp [hdx]; ring
@[simp, grind =] theorem cellMapY_cellInvMapY (j : Fin M) (b : ℝ) :
    cellMapY mesh j (cellInvMapY mesh j b) = b := by
  have hdy := mesh.dy_ne_zero j
  simp only [cellInvMapY_apply, cellMapY_apply, affineFromRef_apply, RectMesh.dy_apply] at hdy ⊢
  field_simp [hdy]; ring
/-- Physical `x`-direction Gauss–Legendre node `T_i^x(ξ_m)`. -/
noncomputable def glPhysNodeX (i : Fin N) (k : ℕ) (m : Fin (k + 1)) : ℝ :=
  cellMapX mesh i (glNode k m)
theorem glPhysNodeX_def (i : Fin N) (k : ℕ) :
    glPhysNodeX mesh i k = fun m ↦ cellMapX mesh i (glNode k m) := rfl
@[simp, grind =] theorem glPhysNodeX_apply (i : Fin N) (k : ℕ) (m : Fin (k + 1)) :
    glPhysNodeX mesh i k m = cellMapX mesh i (glNode k m) := rfl
/-- Physical `y`-direction Gauss–Legendre node `T_j^y(ξ_m)`. -/
noncomputable def glPhysNodeY (j : Fin M) (k : ℕ) (m : Fin (k + 1)) : ℝ :=
  cellMapY mesh j (glNode k m)
theorem glPhysNodeY_def (j : Fin M) (k : ℕ) :
    glPhysNodeY mesh j k = fun m ↦ cellMapY mesh j (glNode k m) := rfl
@[simp, grind =] theorem glPhysNodeY_apply (j : Fin M) (k : ℕ) (m : Fin (k + 1)) :
    glPhysNodeY mesh j k m = cellMapY mesh j (glNode k m) := rfl
/-- Tensor-product Gauss–Legendre nodal basis function `Φ_{ij}^{k₁, k₂}(a, b)` on cell `(i, j)`. -/
noncomputable def glNodalBasis (i : Fin N) (j : Fin M) {k : ℕ} (k₁ k₂ : Fin (k + 1))
    (a b : ℝ) : ℝ :=
  tensorLagrange2D (glNode k) (glNode k) (k₁, k₂) (cellInvMapX mesh i a) (cellInvMapY mesh j b)
theorem glNodalBasis_def (i : Fin N) (j : Fin M) {k : ℕ} (k₁ k₂ : Fin (k + 1)) :
    glNodalBasis mesh i j k₁ k₂ = fun a b ↦
      tensorLagrange2D (glNode k) (glNode k) (k₁, k₂)
        (cellInvMapX mesh i a) (cellInvMapY mesh j b) := rfl
@[simp, grind =] theorem glNodalBasis_apply (i : Fin N) (j : Fin M) {k : ℕ}
    (k₁ k₂ : Fin (k + 1)) (a b : ℝ) : glNodalBasis mesh i j k₁ k₂ a b =
      tensorLagrange2D (glNode k) (glNode k) (k₁, k₂)
        (cellInvMapX mesh i a) (cellInvMapY mesh j b) := rfl
/-- **Kronecker delta property of `glNodalBasis`** at physical Gauss–Legendre nodes. -/
theorem glNodalBasis_node (i : Fin N) (j : Fin M) {k : ℕ} (k₁ k₂ m₁ m₂ : Fin (k + 1)) :
    glNodalBasis mesh i j k₁ k₂ (glPhysNodeX mesh i k m₁) (glPhysNodeY mesh j k m₂) =
      if (k₁, k₂) = (m₁, m₂) then 1 else 0 := by
  rw [glNodalBasis_apply, glPhysNodeX_apply, glPhysNodeY_apply, cellInvMapX_cellMapX,
    cellInvMapY_cellMapY]
  exact tensorLagrange2D_node (injective_glNode k) (injective_glNode k) (k₁, k₂) (m₁, m₂)
theorem glNodalBasis_eq_phys (i : Fin N) (j : Fin M) {k : ℕ} (k₁ k₂ : Fin (k + 1)) (a b : ℝ) :
    glNodalBasis mesh i j k₁ k₂ a b =
      tensorLagrange2D (glPhysNodeX mesh i k) (glPhysNodeY mesh j k) (k₁, k₂) a b := by
  have haff := tensorLagrange2D_affine (glNode k) (glNode k)
    (x₀ := (mesh.x i.succ + mesh.x i.castSucc) / 2)
    (y₀ := (mesh.y j.succ + mesh.y j.castSucc) / 2)
    (div_ne_zero (mesh.dx_ne_zero i) two_ne_zero) (div_ne_zero (mesh.dy_ne_zero j) two_ne_zero)
    (k₁, k₂) (cellInvMapX mesh i a) (cellInvMapY mesh j b)
  rw [show (fun m ↦ (mesh.x i.succ + mesh.x i.castSucc) / 2 + (mesh.dx i / 2) * glNode k m) =
      glPhysNodeX mesh i k by ext m; exact (cellMapX_eq_midpoint_add mesh i _).symm,
    show (fun m ↦ (mesh.y j.succ + mesh.y j.castSucc) / 2 + (mesh.dy j / 2) * glNode k m) =
      glPhysNodeY mesh j k by ext m; exact (cellMapY_eq_midpoint_add mesh j _).symm,
    show (mesh.x i.succ + mesh.x i.castSucc) / 2 + (mesh.dx i / 2) * cellInvMapX mesh i a = a by
      rw [← cellMapX_eq_midpoint_add, cellMapX_cellInvMapX],
    show (mesh.y j.succ + mesh.y j.castSucc) / 2 + (mesh.dy j / 2) * cellInvMapY mesh j b = b by
      rw [← cellMapY_eq_midpoint_add, cellMapY_cellInvMapY]] at haff
  rw [glNodalBasis_apply, ← haff]
private lemma degreeOf_eval₂_X_le (p : ℝ[X]) {i j : Fin 2} (hij : i ≠ j) :
    (p.eval₂ MvPolynomial.C (MvPolynomial.X i) : MvPolynomial (Fin 2) ℝ).degreeOf i ≤
      p.natDegree ∧
      (p.eval₂ MvPolynomial.C (MvPolynomial.X i) : MvPolynomial (Fin 2) ℝ).degreeOf j ≤ 0 := by
  rw [show p.eval₂ MvPolynomial.C (MvPolynomial.X i) = ∑ n ∈ Finset.range (p.natDegree + 1),
      MvPolynomial.C (p.coeff n) * (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ n by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]; rw [← Polynomial.coe_eval₂RingHom, map_sum]; simp]
  refine ⟨(MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun n hn ↦ ?_),
    (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun n _ ↦ ?_)⟩
  · refine (MvPolynomial.degreeOf_C_mul_le _ i _).trans ?_
    rw [MvPolynomial.degreeOf_X_self_pow]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  · refine (MvPolynomial.degreeOf_C_mul_le _ j _).trans ?_
    rw [MvPolynomial.degreeOf_X_pow_of_ne n hij.symm]
/-- Bundled element of `TensorPoly2D k` representing `glNodalBasis mesh i j k₁ k₂`. -/
noncomputable def glNodalBasisPoly (i : Fin N) (j : Fin M) {k : ℕ} (k₁ k₂ : Fin (k + 1)) :
    TensorPoly2D k :=
  let p₁ := Lagrange.basis Finset.univ (glPhysNodeX mesh i k) k₁
  let p₂ := Lagrange.basis Finset.univ (glPhysNodeY mesh j k) k₂
  ⟨p₁.eval₂ MvPolynomial.C (MvPolynomial.X 0) * p₂.eval₂ MvPolynomial.C (MvPolynomial.X 1), by
    have hinjX : Function.Injective (glPhysNodeX mesh i k) := fun m₁ m₂ hm ↦ injective_glNode k
      (by have h1 := congrArg (cellInvMapX mesh i) hm
          rwa [glPhysNodeX_apply, glPhysNodeX_apply, cellInvMapX_cellMapX, cellInvMapX_cellMapX]
            at h1)
    have hinjY : Function.Injective (glPhysNodeY mesh j k) := fun m₁ m₂ hm ↦ injective_glNode k
      (by have h1 := congrArg (cellInvMapY mesh j) hm
          rwa [glPhysNodeY_apply, glPhysNodeY_apply, cellInvMapY_cellMapY, cellInvMapY_cellMapY]
            at h1)
    have hdeg1 := (Lagrange.natDegree_basis hinjX.injOn (Finset.mem_univ k₁)).le
    have hdeg2 := (Lagrange.natDegree_basis hinjY.injOn (Finset.mem_univ k₂)).le
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hdeg1 hdeg2
    have hx := degreeOf_eval₂_X_le p₁ (by decide : (0 : Fin 2) ≠ 1)
    have hy := degreeOf_eval₂_X_le p₂ (by decide : (1 : Fin 2) ≠ 0)
    refine ⟨(MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_,
      (MvPolynomial.degreeOf_mul_le 1 _ _).trans ?_⟩
    · have := hx.1.trans hdeg1; have := hy.2; omega
    · have := hx.2; have := hy.1.trans hdeg2; omega⟩
@[simp, grind =] theorem evalTensorPoly_glNodalBasisPoly (i : Fin N) (j : Fin M) {k : ℕ}
    (k₁ k₂ : Fin (k + 1)) (a b : ℝ) :
    evalTensorPoly (glNodalBasisPoly mesh i j k₁ k₂) a b = glNodalBasis mesh i j k₁ k₂ a b := by
  rw [glNodalBasis_eq_phys, tensorLagrange2D_apply, evalTensorPoly_apply]
  change MvPolynomial.eval ![a, b] (_ * _) = _
  rw [map_mul]
  have hid : (MvPolynomial.eval ![a, b]).comp MvPolynomial.C = RingHom.id ℝ := by ext r; simp
  congr 1 <;> [rw [Polynomial.hom_eval₂, hid, MvPolynomial.eval_X];
               rw [Polynomial.hom_eval₂, hid, MvPolynomial.eval_X]] <;> rfl
/-- Exact change of variables of `rectInner` to `[-1, 1] × [-1, 1]`. -/
theorem rectInner_eq_ref_integral (i : Fin N) (j : Fin M) (f g : ℝ → ℝ → ℝ) :
    rectInner mesh i j f g = (mesh.dx i / 2) * (mesh.dy j / 2) *
      ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
        f (cellMapX mesh i ξ) (cellMapY mesh j η) * g (cellMapX mesh i ξ) (cellMapY mesh j η) := by
  have hinner : ∀ a : ℝ, (mesh.dy j / 2) * ∫ η in (-1 : ℝ)..1,
        f a (cellMapY mesh j η) * g a (cellMapY mesh j η) =
      ∫ b in mesh.y j.castSucc..mesh.y j.succ, f a b * g a b := fun a ↦ by
    have hsub := intervalIntegral.smul_integral_comp_add_mul (a := (-1 : ℝ)) (b := 1)
      (f := fun b ↦ f a b * g a b) (mesh.dy j / 2) ((mesh.y j.succ + mesh.y j.castSucc) / 2)
    rw [show (mesh.y j.succ + mesh.y j.castSucc) / 2 + (mesh.dy j / 2) * (-1) = mesh.y j.castSucc
        by simp [RectMesh.dy_apply]; ring,
      show (mesh.y j.succ + mesh.y j.castSucc) / 2 + (mesh.dy j / 2) * 1 = mesh.y j.succ
        by simp [RectMesh.dy_apply]; ring, smul_eq_mul] at hsub
    simp_rw [cellMapY_eq_midpoint_add]; exact hsub
  rw [rectInner_apply]
  have houter := intervalIntegral.smul_integral_comp_add_mul (a := (-1 : ℝ)) (b := 1)
    (f := fun a ↦ ∫ b in mesh.y j.castSucc..mesh.y j.succ, f a b * g a b)
    (mesh.dx i / 2) ((mesh.x i.succ + mesh.x i.castSucc) / 2)
  rw [show (mesh.x i.succ + mesh.x i.castSucc) / 2 + (mesh.dx i / 2) * (-1) = mesh.x i.castSucc
      by simp [RectMesh.dx_apply]; ring,
    show (mesh.x i.succ + mesh.x i.castSucc) / 2 + (mesh.dx i / 2) * 1 = mesh.x i.succ
      by simp [RectMesh.dx_apply]; ring, smul_eq_mul] at houter
  rw [← houter]; simp_rw [← cellMapX_eq_midpoint_add, ← hinner, intervalIntegral.integral_const_mul]
  ring
/-- Exact change of variables of `H_{□_{ij}}(u, v)` to `[-1, 1] × [-1, 1]` (line 213). -/
theorem ldgH_eq_ref_integral {k : ℕ} (h : ℝ → ℝ) (u v : LDGSpace N M k) (i : Fin N) (j : Fin M) :
    ldgH mesh h u v i j = (mesh.dx i / 2) * (mesh.dy j / 2) *
      ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
        h (evalTensorPoly (u i j) (cellMapX mesh i ξ) (cellMapY mesh j η)) *
          evalTensorPoly (v i j) (cellMapX mesh i ξ) (cellMapY mesh j η) :=
  rectInner_eq_ref_integral mesh i j _ _
/-- **Gauss–Legendre nodal quadrature collapse for `H_{□_{ij}}`** (lines 214–215 of `main.tex`). -/
theorem ldgH_glQuadrature_eq {k : ℕ} (h : ℝ → ℝ) (u : LDGSpace N M k) (i : Fin N) (j : Fin M)
    (k₁ k₂ : Fin (k + 1)) :
    (mesh.dx i / 2) * (mesh.dy j / 2) *
        ∑ m₁ : Fin (k + 1), ∑ m₂ : Fin (k + 1),
          glWeight k m₁ * glWeight k m₂ *
            h (evalTensorPoly (u i j) (glPhysNodeX mesh i k m₁) (glPhysNodeY mesh j k m₂)) *
            glNodalBasis mesh i j k₁ k₂
              (glPhysNodeX mesh i k m₁) (glPhysNodeY mesh j k m₂) =
      (mesh.dx i / 2) * (mesh.dy j / 2) * glWeight k k₁ * glWeight k k₂ *
        h (evalTensorPoly (u i j) (glPhysNodeX mesh i k k₁) (glPhysNodeY mesh j k k₂)) := by
  simp_rw [glNodalBasis_node, mul_ite, mul_one, mul_zero]; rw [Finset.sum_eq_single k₁]
  · rw [Finset.sum_eq_single k₂]
    · simp only [↓reduceIte]; ring
    · intro m₂ _ hm₂; simp [hm₂.symm]
    · intro hk₂; exact absurd (Finset.mem_univ k₂) hk₂
  · intro m₁ _ hm₁; refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
    simp [show (k₁, k₂) ≠ (m₁, m₂) from fun heq ↦ hm₁ (congrArg Prod.fst heq).symm]
  · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
private lemma integral_glBasis_mul (k : ℕ) (r₁ r₂ : Fin (k + 1)) :
    (∫ ξ in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (glNode k) r₁ *
        Lagrange.basis Finset.univ (glNode k) r₂).eval ξ) =
      if r₁ = r₂ then glWeight k r₁ else 0 := by
  have hdeg : ∀ r : Fin (k + 1),
      (Lagrange.basis Finset.univ (glNode k) r).natDegree ≤ k := fun r ↦ by
    have hd := Lagrange.natDegree_basis (injective_glNode k).injOn (Finset.mem_univ r)
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd; exact hd.le
  rw [← glQuadrature_exact_poly k (Polynomial.natDegree_mul_le.trans
    (Nat.le_trans (Nat.add_le_add (hdeg r₁) (hdeg r₂)) (by omega)))]
  simp_rw [Polynomial.eval_mul]; by_cases heq : r₁ = r₂
  · subst heq; simp only [↓reduceIte]; rw [Finset.sum_eq_single r₁]
    · simp only [Lagrange.eval_basis_self (injective_glNode k).injOn (Finset.mem_univ r₁), mul_one]
    · intro n _ hn; simp only [Lagrange.eval_basis_of_ne hn.symm (Finset.mem_univ n), mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r₁) hr
  · simp only [heq, ↓reduceIte]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases hnr : n = r₁
    · subst hnr; simp only [Lagrange.eval_basis_of_ne (Ne.symm heq) (Finset.mem_univ n), mul_zero]
    · simp only [Lagrange.eval_basis_of_ne (Ne.symm hnr) (Finset.mem_univ n), zero_mul, mul_zero]
/-- **`L²`-orthogonality of the Gauss–Legendre nodal basis** on cell `(i, j)`. -/
theorem rectInner_glNodalBasis {k : ℕ} (i : Fin N) (j : Fin M) (k₁ k₂ m₁ m₂ : Fin (k + 1)) :
    rectInner mesh i j (glNodalBasis mesh i j k₁ k₂) (glNodalBasis mesh i j m₁ m₂) =
      if (k₁, k₂) = (m₁, m₂) then
        (mesh.dx i / 2) * (mesh.dy j / 2) * glWeight k k₁ * glWeight k k₂
      else 0 := by
  let φ₁ := Lagrange.basis Finset.univ (glNode k) k₁
  let φ₂ := Lagrange.basis Finset.univ (glNode k) k₂
  let ψ₁ := Lagrange.basis Finset.univ (glNode k) m₁
  let ψ₂ := Lagrange.basis Finset.univ (glNode k) m₂
  rw [rectInner_eq_ref_integral]
  simp_rw [show ∀ ξ η : ℝ, glNodalBasis mesh i j k₁ k₂ (cellMapX mesh i ξ) (cellMapY mesh j η) *
        glNodalBasis mesh i j m₁ m₂ (cellMapX mesh i ξ) (cellMapY mesh j η) =
      (φ₁ * ψ₁).eval ξ * (φ₂ * ψ₂).eval η from fun ξ η ↦ by
    simp only [glNodalBasis_apply, tensorLagrange2D_apply, cellInvMapX_cellMapX,
      cellInvMapY_cellMapY, Polynomial.eval_mul]; dsimp only [φ₁, φ₂, ψ₁, ψ₂]; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [show (mesh.dx i / 2) * (mesh.dy j / 2) *
        ((∫ ξ in (-1 : ℝ)..1, (φ₁ * ψ₁).eval ξ) * ∫ η in (-1 : ℝ)..1, (φ₂ * ψ₂).eval η) =
      (mesh.dx i / 2) * (mesh.dy j / 2) *
        (∫ ξ in (-1 : ℝ)..1, (φ₁ * ψ₁).eval ξ) * (∫ η in (-1 : ℝ)..1, (φ₂ * ψ₂).eval η) by ring,
    integral_glBasis_mul k k₁ m₁, integral_glBasis_mul k k₂ m₂]
  by_cases h1 : k₁ = m₁ <;> by_cases h2 : k₂ = m₂ <;> simp [h1, h2]
end CellMapsAndBasis
end GaussLegendreNodal

/-! ### Non-Vacuity Witness -/

section Witnesses
/-- Concrete `2 × 2` uniform rectangular mesh on `[-1, 1] × [-1, 1]`. -/
noncomputable def witnessMesh : RectMesh 2 2 :=
  RectMesh.uniform (-1) 1 (-1) 1 (by norm_num) (by norm_num) 2 2 (by decide) (by decide)
/-- Concrete nonzero quadratic (`k = 2`) bivariate polynomial `x² + y² + 1`. -/
noncomputable def witnessQuadPoly : TensorPoly2D 2 :=
  ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1, by
    refine ⟨(MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le
      ((MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le (by simp) ?_)) (by simp)),
      (MvPolynomial.degreeOf_add_le 1 _ _).trans (max_le
        ((MvPolynomial.degreeOf_add_le 1 _ _).trans (max_le ?_ (by simp))) (by simp))⟩
    · rw [MvPolynomial.degreeOf_X_pow_of_ne 2 (by decide : (0 : Fin 2) ≠ 1)]; exact Nat.zero_le _
    · rw [MvPolynomial.degreeOf_X_pow_of_ne 2 (by decide : (1 : Fin 2) ≠ 0)]; exact Nat.zero_le _⟩
/-- Concrete discontinuous quadratic `LDGSpace 2 2 2` element: `(i + 1) * (x² + y² + 1)`. -/
noncomputable def witnessLDG : LDGSpace 2 2 2 := fun i _ ↦ ((i.val + 1 : ℕ) : ℝ) • witnessQuadPoly
theorem witness_dx_pos (i : Fin 2) : 0 < witnessMesh.dx i := witnessMesh.dx_pos i
theorem witness_ldgEval_sw : ldgEval witnessMesh witnessLDG (-1 / 2) (-1 / 2) = 3 / 2 := by
  rw [ldgEval_eq_cell witnessMesh witnessLDG 0 0 (by simp [witnessMesh]; norm_num)
    (by simp [witnessMesh]; norm_num)]
  simp [witnessLDG, witnessQuadPoly, evalTensorPoly_apply]; norm_num
theorem witness_ldgEval_ne : ldgEval witnessMesh witnessLDG (1 / 2) (1 / 2) = 3 := by
  rw [ldgEval_eq_cell witnessMesh witnessLDG 1 1 (by simp [witnessMesh]; norm_num)
    (by simp [witnessMesh]; norm_num)]
  simp [witnessLDG, witnessQuadPoly, evalTensorPoly_apply]; norm_num
theorem witness_glNodalBasis_self : glNodalBasis witnessMesh 0 0 (k := 2) 1 1
    (glPhysNodeX witnessMesh 0 2 1) (glPhysNodeY witnessMesh 0 2 1) = 1 := by
  rw [glNodalBasis_node]; simp
theorem witness_glNodalBasis_ne : glNodalBasis witnessMesh 0 0 (k := 2) 1 2
    (glPhysNodeX witnessMesh 0 2 1) (glPhysNodeY witnessMesh 0 2 0) = 0 := by
  rw [glNodalBasis_node]; simp
theorem witness_globalInner_pos : 0 < globalInner witnessMesh
    (ldgEval witnessMesh witnessLDG) (ldgEval witnessMesh witnessLDG) := by
  rw [globalInner_apply]
  refine Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
    Finset.univ_nonempty
  rw [rectInner_ldgEval_eq, rectInner_apply]
  have hcont : Continuous (fun q : ℝ × ℝ ↦
      evalTensorPoly (witnessLDG i j) q.1 q.2 * evalTensorPoly (witnessLDG i j) q.1 q.2) :=
    (continuous_evalTensorPoly _).mul (continuous_evalTensorPoly _)
  have hpos_pt : ∀ a b : ℝ,
      1 ≤ evalTensorPoly (witnessLDG i j) a b * evalTensorPoly (witnessLDG i j) a b := fun a b ↦ by
    have hval : 1 ≤ evalTensorPoly (witnessLDG i j) a b := by
      rw [witnessLDG, evalTensorPoly_smul, witnessQuadPoly, evalTensorPoly_apply]
      simp only [map_add, map_pow, MvPolynomial.eval_X, map_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hi1 : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
      nlinarith [sq_nonneg a, sq_nonneg b]
    nlinarith
  have hinner_ge : ∀ a : ℝ, witnessMesh.dy j ≤
      ∫ b in witnessMesh.y j.castSucc..witnessMesh.y j.succ,
        evalTensorPoly (witnessLDG i j) a b * evalTensorPoly (witnessLDG i j) a b := fun a ↦ by
    rw [show witnessMesh.dy j = ∫ _ in witnessMesh.y j.castSucc..witnessMesh.y j.succ, (1 : ℝ) by
      simp [RectMesh.dy_apply]]
    exact intervalIntegral.integral_mono_on (witnessMesh.hy.apply_castSucc_lt_succ j).le
      intervalIntegrable_const ((hcont.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) fun b _ ↦ hpos_pt a b
  have hconst : witnessMesh.dx i * witnessMesh.dy j =
      ∫ _ in witnessMesh.x i.castSucc..witnessMesh.x i.succ, witnessMesh.dy j := by
    simp [RectMesh.dx_apply]; ring
  have houter_ge : witnessMesh.dx i * witnessMesh.dy j ≤
      ∫ a in witnessMesh.x i.castSucc..witnessMesh.x i.succ,
        ∫ b in witnessMesh.y j.castSucc..witnessMesh.y j.succ,
          evalTensorPoly (witnessLDG i j) a b * evalTensorPoly (witnessLDG i j) a b := by
    rw [hconst]
    exact intervalIntegral.integral_mono_on (witnessMesh.hx.apply_castSucc_lt_succ i).le
      intervalIntegrable_const (intervalIntegrable_inner_y_quad _ hcont) fun a _ ↦ hinner_ge a
  exact lt_of_lt_of_le (mul_pos (witnessMesh.dx_pos i) (witnessMesh.dy_pos j)) houter_ge
end Witnesses
end Papers.arxiv_2410_02927
