module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Eddargani, Carla Manni, Hendrik
   Speleers, "Quadrature rules for splines of high smoothness on uniformly refined triangles",
   arXiv:2412.06678, https://arxiv.org/abs/2412.06678, DOI: https://doi.org/10.1090/mcom/4058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06678.CloughTocherSplines

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Clough--Tocher Simplex Spline Basis and Symmetric Quadrature Exactness

This module completes Section 3 (`\label{sec:CT-split}`, lines 534--647) of Eddargani, Manni, and
Speleers (`arXiv:2412.06678`) under standard Lean axioms:

1. **Directional derivative jump operator and Lemma 3.2**:
   `ctEdgeNormal`, `ctEdgeJump`, `ctEdgeJump_eq_zero_of_mem_ctSplineSpace`,
   `not_mem_polyOnTriangle_ctCentralSpline`, `ctEdgeJump_ctCentralSplines_skew_and_ne_zero`, and
   `ct_linear_comb_mem_polyOnTriangle_iff`.
2. **Normalized simplex spline basis for $\mathbb{S}^{2r-1}_{3r}(\Delta_{\mathrm{CT}})$**:
   `ctBasisIndices`, `ctBasisOnTriangle`, `linearIndependent_ctBasisOnTriangle`, `ctSplineBasis`,
   and `ctBasisSet_isBasis`.
3. **Symmetric quadrature exactness and Hammer--Stroud sharpness**:
   `isExactOn_ctSplineFunSet_of_isSymmetric`, `symOrbitQuadRule_isExactOn_ctSplineFunSet`,
   `hammerStroudCubic_isExactOn_ctSplineFunSet` (Example 3.5), `ctSharpnessSpline_properties`, and
   `hammerStroudCubic_not_isExactOn_ctSplineFunSet_zero` (Remark 3.6).

## Source correspondence

- `EMS_MCOM_final.tex`, Lemma 3.2 (`\label{lem:CT-jump}`,
  lines 535--567), Proposition 3.3 (`\label{prop:CT-basis}`, lines 571--611),
  Theorem 3.4 (`\label{thm:CT-quad}`, lines 614--631), Example 3.5 (`\label{eq:HS-cubic}`,
  lines 633--639), and Remark 3.6 (lines 641--646).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset MeasureTheory Set WithLp
open scoped Polynomial

/-! ### 1. Directional Derivative Jump Operator and Lemma 3.2 -/

section JumpAndIndependence

private noncomputable def linePoly (P : MvPolynomial (Fin 2) ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) : ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) P

private lemma linePoly_eval (P : MvPolynomial (Fin 2) ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (linePoly P x v).eval t = SimplexSpline.polyEval2 P (x + t • v) := by
  rw [SimplexSpline.polyEval2_apply]
  have hcomp : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X)) =
      MvPolynomial.eval (fun i ↦ (x + t • v) i) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ ?_)
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, MvPolynomial.eval₂Hom_X',
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      MvPolynomial.eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact congrArg (fun ψ : MvPolynomial (Fin 2) ℝ →+* ℝ ↦ ψ P) hcomp

private lemma iter_deriv_poly_eval (R : ℝ[X]) :
    ∀ k : ℕ, deriv^[k] (fun t : ℝ ↦ R.eval t) = fun t ↦ (Polynomial.derivative^[k] R).eval t
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_deriv_poly_eval R k]
      ext t
      exact (Polynomial.derivative^[k] R).hasDerivAt t |>.deriv

private lemma iter_deriv_polyEval2_zero (P : MvPolynomial (Fin 2) ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    deriv^[k] (fun t : ℝ ↦ SimplexSpline.polyEval2 P (x + t • v)) 0 =
      (k.factorial : ℝ) * (linePoly P x v).coeff k := by
  have hfun : (fun t : ℝ ↦ SimplexSpline.polyEval2 P (x + t • v)) =
      fun t : ℝ ↦ (linePoly P x v).eval t := funext (linePoly_eval P x v) |>.symm
  rw [hfun, iter_deriv_poly_eval]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

private lemma linePoly_affineToMvPoly_of_eq_zero {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ℓ x = 0) (v : EuclideanSpace ℝ (Fin 2)) :
    linePoly (SimplexSpline.affineToMvPoly ℓ) x v = Polynomial.C (ℓ.linear v) * Polynomial.X := by
  apply Polynomial.funext
  intro t
  rw [linePoly_eval, SimplexSpline.polyEval2_affineToMvPoly, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  have hv := ℓ.map_vadd x (t • v)
  simp only [vadd_eq_add, add_comm (t • v) x, hx, map_smul, smul_eq_mul, add_zero] at hv
  linarith

/-- Euclidean normal vector to the $m$-th interior Clough--Tocher micro-edge
$\langle p_m, p_c \rangle$, obtained by rotating $p_m - p_c$ by $\pi / 2$. -/
noncomputable def ctEdgeNormal (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  let w := T.points m - Quadrature.type0Point T
  toLp 2 ![-w 1, w 0]

theorem ctEdgeNormal_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : Fin 3) :
    ctEdgeNormal T m =
      let w := T.points m - Quadrature.type0Point T
      toLp 2 ![-w 1, w 0] := by rfl

/-- `ctEdgeNormal T m` is orthogonal to the micro-edge vector `T.points m - type0Point T`. -/
theorem inner_ctEdgeNormal_sub_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : Fin 3) :
    inner ℝ (ctEdgeNormal T m) (T.points m - Quadrature.type0Point T) = 0 := by
  rw [ctEdgeNormal_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- `ctEdgeNormal T m` has non-zero linear pairing with `medianLine T m` (it points strictly across
the $m$-th interior micro-edge). -/
theorem medianLine_linear_ctEdgeNormal_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : Fin 3) :
    (medianLine T m).linear (ctEdgeNormal T m) ≠ 0 := by
  intro h0
  set w := T.points m - Quadrature.type0Point T
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hb := congrArg (baryCoord T m) h
    rw [baryCoord_points, baryCoord_type0Point] at hb
    norm_num at hb
  have hw_norm : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := fun hsq ↦ hw_ne <| by
    have h0' : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1' : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    ext i; fin_cases i <;> simp [h0', h1']
  have hw_lin : (medianLine T m).linear w = 0 := by
    have hv := (medianLine T m).map_vadd (Quadrature.type0Point T) w
    simp only [w, vadd_eq_add, sub_add_cancel, medianLine_point_self, medianLine_type0Point,
      add_zero] at hv
    exact hv.symm
  apply medianLine_linear_ne_zero T m
  ext z
  have hz : z = ((z 0 * w 0 + z 1 * w 1) / (w 0 ^ 2 + w 1 ^ 2)) • w +
      ((z 1 * w 0 - z 0 * w 1) / (w 0 ^ 2 + w 1 ^ 2)) • ctEdgeNormal T m := by
    ext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, ctEdgeNormal_def, Fin.isValue, PiLp.add_apply,
        PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
       field_simp [hw_norm]; ring)
  rw [hz, map_add, map_smul, map_smul, hw_lin, h0]
  simp

/-- Directional derivative jump $J^k_{\mathbf{u}, \mathbf{v}} s(x) := D_{\mathbf{v}}^{k,+} s(x) -
D_{\mathbf{v}}^{k,-} s(x)$ of a Clough--Tocher spline `s ∈ ctSplineSpace T 0 d` in direction `v` of
order `k` across the $m$-th interior micro-edge $\langle p_m, p_c \rangle$ (shared by
`cloughTocherSplit T m` and `cloughTocherSplit T (m + 2)`). -/
noncomputable def ctEdgeJump (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (m : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (s : ctSplineSpace T 0 d)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let s' : splineSpace T (cloughTocherSplit T) 0 d := ⟨s.1, ctSplineSpace_def T 0 d ▸ s.2⟩
  let P := piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) 0 d
  deriv^[k] (fun t : ℝ ↦ SimplexSpline.polyEval2 (P m s').1 (x + t • v)) 0 -
    deriv^[k] (fun t : ℝ ↦ SimplexSpline.polyEval2 (P (m + 2) s').1 (x + t • v)) 0

theorem ctEdgeJump_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (m : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (s : ctSplineSpace T 0 d)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ctEdgeJump T m v k s x =
      let s' : splineSpace T (cloughTocherSplit T) 0 d := ⟨s.1, ctSplineSpace_def T 0 d ▸ s.2⟩
      let P := piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) 0 d
      deriv^[k] (fun t : ℝ ↦ SimplexSpline.polyEval2 (P m s').1 (x + t • v)) 0 -
        deriv^[k] (fun t : ℝ ↦ SimplexSpline.polyEval2 (P (m + 2) s').1 (x + t • v)) 0 := by rfl

private lemma ctEdgeJump_eq_coeff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (m : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (s : ctSplineSpace T 0 d)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let s' : splineSpace T (cloughTocherSplit T) 0 d := ⟨s.1, ctSplineSpace_def T 0 d ▸ s.2⟩
    let P := piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) 0 d
    ctEdgeJump T m v k s x =
      (k.factorial : ℝ) * (linePoly ((P m s').1 - (P (m + 2) s').1) x v).coeff k := by
  intro s' P
  rw [ctEdgeJump_def]; dsimp only
  rw [iter_deriv_polyEval2_zero, iter_deriv_polyEval2_zero]
  dsimp only [linePoly]
  rw [map_sub, Polynomial.coeff_sub]
  ring

/-- Additivity of `ctEdgeJump` in the spline argument `s`. -/
theorem ctEdgeJump_add (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (m : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (s₁ s₂ : ctSplineSpace T 0 d)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ctEdgeJump T m v k (s₁ + s₂) x = ctEdgeJump T m v k s₁ x + ctEdgeJump T m v k s₂ x := by
  rw [ctEdgeJump_eq_coeff, ctEdgeJump_eq_coeff, ctEdgeJump_eq_coeff]
  let P := piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) 0 d
  let s₁' : splineSpace T (cloughTocherSplit T) 0 d := ⟨s₁.1, ctSplineSpace_def T 0 d ▸ s₁.2⟩
  let s₂' : splineSpace T (cloughTocherSplit T) 0 d := ⟨s₂.1, ctSplineSpace_def T 0 d ▸ s₂.2⟩
  have h1 : P m (s₁' + s₂') = P m s₁' + P m s₂' := map_add (P m) s₁' s₂'
  have h2 : P (m + 2) (s₁' + s₂') = P (m + 2) s₁' + P (m + 2) s₂' := map_add (P (m + 2)) s₁' s₂'
  change (k.factorial : ℝ) * (linePoly ((P m (s₁' + s₂')).1 - (P (m + 2) (s₁' + s₂')).1) x v).coeff
      k = _
  rw [h1, h2, Submodule.coe_add, Submodule.coe_add,
    show (P m s₁').1 + (P m s₂').1 - ((P (m + 2) s₁').1 + (P (m + 2) s₂').1) =
      ((P m s₁').1 - (P (m + 2) s₁').1) + ((P m s₂').1 - (P (m + 2) s₂').1) by ring]
  dsimp only [linePoly]
  rw [map_add, Polynomial.coeff_add]
  ring

/-- Scalar homogeneity of `ctEdgeJump` in the spline argument `s`. -/
theorem ctEdgeJump_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (m : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (c : ℝ) (s : ctSplineSpace T 0 d)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ctEdgeJump T m v k (c • s) x = c * ctEdgeJump T m v k s x := by
  rw [ctEdgeJump_eq_coeff, ctEdgeJump_eq_coeff]
  let P := piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) 0 d
  let s' : splineSpace T (cloughTocherSplit T) 0 d := ⟨s.1, ctSplineSpace_def T 0 d ▸ s.2⟩
  have h1 : P m (c • s') = c • P m s' := map_smul (P m) c s'
  have h2 : P (m + 2) (c • s') = c • P (m + 2) s' := map_smul (P (m + 2)) c s'
  change (k.factorial : ℝ) * (linePoly ((P m (c • s')).1 - (P (m + 2) (c • s')).1) x v).coeff k = _
  rw [h1, h2, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, ← mul_sub]
  dsimp only [linePoly]
  rw [map_mul, MvPolynomial.eval₂Hom_C, Polynomial.coeff_C_mul]
  ring

private lemma medianLine_eq_zero_of_mem_segment (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (m : Fin 3) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ segment ℝ (T.points m) (Quadrature.type0Point T)) :
    medianLine T m x = 0 := by
  rcases hx with ⟨a, b, _, _, hab, rfl⟩
  rw [show a • T.points m + b • Quadrature.type0Point T =
      AffineMap.lineMap (Quadrature.type0Point T) (T.points m) a by
    rw [AffineMap.lineMap_apply_module, show 1 - a = b by linarith, add_comm]]
  rw [AffineMap.apply_lineMap, medianLine_type0Point, medianLine_point_self]
  simp

private lemma ctEdgeJump_eq_zero_of_dvd (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (m : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (s : ctSplineSpace T 0 d)
    (hdvd : (SimplexSpline.affineToMvPoly (medianLine T m)) ^ (k + 1) ∣
      (piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) 0 d m
        ⟨s.1, ctSplineSpace_def T 0 d ▸ s.2⟩).1 -
      (piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) 0 d (m + 2)
        ⟨s.1, ctSplineSpace_def T 0 d ▸ s.2⟩).1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : medianLine T m x = 0) :
    ctEdgeJump T m v k s x = 0 := by
  rw [ctEdgeJump_eq_coeff]
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ]
  have hlp : linePoly (SimplexSpline.affineToMvPoly (medianLine T m) ^ (k + 1) * Q) x v =
      (linePoly Q x v * Polynomial.C ((medianLine T m).linear v ^ (k + 1))) *
        Polynomial.X ^ (k + 1) := by
    have hmul : linePoly (SimplexSpline.affineToMvPoly (medianLine T m) ^ (k + 1) * Q) x v =
        linePoly (SimplexSpline.affineToMvPoly (medianLine T m)) x v ^ (k + 1) *
          linePoly Q x v := by
      dsimp only [linePoly]; rw [map_mul, map_pow]
    rw [hmul, linePoly_affineToMvPoly_of_eq_zero hx v, mul_pow, ← map_pow]
    ring
  rw [hlp, Polynomial.coeff_mul_X_pow']
  simp

/-- For any spline `s` of global smoothness `C^k` (`s.1 ∈ ctSplineSpace T k d`), its $k$-th
directional derivative jump `ctEdgeJump T m v k s x` vanishes along the entire micro-edge
`segment ℝ (T.points m) (Quadrature.type0Point T)`. -/
theorem ctEdgeJump_eq_zero_of_mem_ctSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d : ℕ} (m : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (s : ctSplineSpace T 0 d)
    (hsk : s.1 ∈ ctSplineSpace T k d)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ segment ℝ (T.points m) (Quadrature.type0Point T)) :
    ctEdgeJump T m v k s x = 0 := by
  let s₀ : splineSpace T (cloughTocherSplit T) 0 d := ⟨s.1, ctSplineSpace_def T 0 d ▸ s.2⟩
  let P₀ := piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) 0 d
  refine ctEdgeJump_eq_zero_of_dvd T m v k s ?_ (medianLine_eq_zero_of_mem_segment T m hx)
  by_cases hkd : k < d
  · let sk' : splineSpace T (cloughTocherSplit T) k d := ⟨s.1, ctSplineSpace_def T k d ▸ hsk⟩
    let Pk := piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) k d
    have hpeq : ∀ j : Fin 3, (P₀ j s₀).1 = (Pk j sk').1 := fun j ↦ by
      refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
        (isOpen_openSimplex_triangle (cloughTocherSplit T j))
        (openSimplex_nonempty_triangle (cloughTocherSplit T j)) fun y hy ↦ ?_
      have hyc := (cloughTocherSplit T j).openSimplex_subset_closedSimplex hy
      have e1 := piecePolyMap_eval T (cloughTocherSplit T)
        (cloughTocherSplit_subset_closedSimplex T) s₀ j hyc
      have e2 := piecePolyMap_eval T (cloughTocherSplit T)
        (cloughTocherSplit_subset_closedSimplex T) sk' j hyc
      rw [map_sub, Pi.sub_apply, ← e1, e2, sub_self]
    rw [hpeq m, hpeq (m + 2)]
    obtain ⟨F, hFs, hFr, _⟩ := (mem_splineSpace_iff T).mp sk'.2
    let W : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | 0 < baryCoord T (m + 1) y ∧ 0 < baryCoord T (m + 2) y ∧
        baryCoord T (m + 1) y < baryCoord T m y ∧ baryCoord T (m + 2) y < baryCoord T m y}
    have hW : IsOpen W :=
      (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
        (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
          (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
            (SimplexSpline.contDiff_affineMap _).continuous).inter
          (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
            (SimplexSpline.contDiff_affineMap _).continuous)
    let w : Fin 3 → ℝ := fun a ↦ if a = m then (2 / 3 : ℝ) else 1 / 6
    have hw : ∑ a : Fin 3, w a = 1 := by fin_cases m <;> norm_num [w, Fin.sum_univ_three]
    have hx₀W : Quadrature.triPoint T w ∈ W ∧ medianLine T m (Quadrature.triPoint T w) = 0 := by
      refine ⟨?_, ?_⟩
      · change 0 < baryCoord T (m + 1) _ ∧ 0 < baryCoord T (m + 2) _ ∧
          baryCoord T (m + 1) _ < baryCoord T m _ ∧ baryCoord T (m + 2) _ < baryCoord T m _
        simp only [baryCoord_triPoint T hw]; fin_cases m <;> norm_num [w]
      · simp only [medianLine_apply, baryCoord_triPoint T hw]; fin_cases m <;> norm_num [w]
    have hW_sub : W ⊆ T.closedSimplex := fun y ⟨h1, h2, h3, _⟩ ↦ by
      rw [mem_closedSimplex_iff_baryCoord_nonneg]; intro j
      fin_cases m <;> fin_cases j <;> dsimp only at h1 h2 h3 ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
          at h1 h2 h3 ⊢ <;> linarith
    refine SimplexSpline.dvd_pow_of_contDiffOn_piecewise_line (medianLine_linear_ne_zero T m) hW
      ⟨Quadrature.triPoint T w, hx₀W.1, hx₀W.2⟩ ?_
    refine ((hFr.mono hW_sub).sub
      ((SimplexSpline.contDiff_polyEval2 (Pk (m + 2) sk').1).of_le le_top).contDiffOn).congr
      fun y hy ↦ ?_
    have hyT := hW_sub hy
    by_cases hm : 0 ≤ medianLine T m y
    · have hp : sk'.1 ⟨y, hyT⟩ = SimplexSpline.polyEval2 (Pk m sk').1 y :=
        piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T)
          sk' m ((mem_cloughTocherSplit_closedSimplex_iff T m).mpr <| by
            obtain ⟨_, h2, _, h4⟩ := hy; rw [medianLine_apply] at hm
            exact ⟨h2.le, h4.le, by linarith⟩)
      simp only [hm, ↓reduceIte, hFs ⟨y, hyT⟩, hp, map_sub, Pi.sub_apply]
    · have hn : sk'.1 ⟨y, hyT⟩ = SimplexSpline.polyEval2 (Pk (m + 2) sk').1 y :=
        piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T)
          sk' (m + 2) ((mem_cloughTocherSplit_closedSimplex_iff T (m + 2)).mpr <| by
            obtain ⟨h1, _, h3, _⟩ := hy; have hlt := not_le.mp hm; rw [medianLine_apply] at hlt
            fin_cases m <;> dsimp only at h1 h3 hlt ⊢ <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
                at h1 h3 hlt ⊢ <;> exact ⟨h1.le, by linarith, h3.le⟩)
      simp only [hm, ↓reduceIte, hFs ⟨y, hyT⟩, hn, sub_self]
  · have hpoly : s.1 ∈ polyOnTriangle T d := by
      rwa [ctSplineSpace_eq_polyOnTriangle_of_le T (not_lt.mp hkd)] at hsk
    obtain ⟨p, hp, hps⟩ := (mem_polyOnTriangle_iff T).mp hpoly
    obtain ⟨R, hR, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hp
    have hpeq : ∀ j : Fin 3, (P₀ j s₀).1 = R := fun j ↦ by
      refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
        (isOpen_openSimplex_triangle (cloughTocherSplit T j))
        (openSimplex_nonempty_triangle (cloughTocherSplit T j)) fun y hy ↦ ?_
      have hyc := (cloughTocherSplit T j).openSimplex_subset_closedSimplex hy
      have e1 := piecePolyMap_eval T (cloughTocherSplit T)
        (cloughTocherSplit_subset_closedSimplex T) s₀ j hyc
      have e2 : s₀.1 ⟨y, cloughTocherSplit_subset_closedSimplex T j hyc⟩ =
          SimplexSpline.polyEval2 R y := by
        simpa [s₀] using (congrFun hps ⟨y, cloughTocherSplit_subset_closedSimplex T j hyc⟩).symm
      rw [map_sub, Pi.sub_apply, ← e1, e2, sub_self]
    rw [hpeq m, hpeq (m + 2), sub_self]
    exact dvd_zero _

private lemma ctPiecePolyOf_ctSplineOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ d : ℕ} (hd : i + j + k + ℓ = d + 3)
    (hi : i + ℓ ≤ d + 1) (hj : j + ℓ ≤ d + 1) (hk : k + ℓ ≤ d + 1) (m : Fin 3) :
    (piecePolyMap T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T) 0 d m
      ⟨ctSplineOnTriangle T i j k ℓ, ctSplineSpace_def T 0 d ▸
        (ctSplineOnTriangle_mem_ctSplineSpace T (ρ := 0) hd
          (by omega) (by omega) (by omega)).1⟩).1 = (ctPiecePoly T i j k ℓ m).1 := by
  obtain ⟨hs, hev⟩ := ctSplineOnTriangle_mem_ctSplineSpace T (ρ := 0) hd
    (by omega) (by omega) (by omega)
  let s' : splineSpace T (cloughTocherSplit T) 0 d :=
    ⟨ctSplineOnTriangle T i j k ℓ, ctSplineSpace_def T 0 d ▸ hs⟩
  refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
    (isOpen_openSimplex_triangle (cloughTocherSplit T m))
    (openSimplex_nonempty_triangle (cloughTocherSplit T m)) fun x hx ↦ ?_
  have hxc := (cloughTocherSplit T m).openSimplex_subset_closedSimplex hx
  have e1 := piecePolyMap_eval T (cloughTocherSplit T) (cloughTocherSplit_subset_closedSimplex T)
    s' m hxc
  dsimp only [s'] at e1
  rw [map_sub, Pi.sub_apply, ← e1, hev m x hxc, sub_self]

private lemma knotCountOnLine_ctKnots_baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ : ℕ} (h3 : 3 ≤ i + j + k + ℓ) (a : Fin 3) :
    SimplexSpline.knotCountOnLine (ctKnots T i j k ℓ) (baryCoord T a) =
      match a with | 0 => j + k | 1 => i + k | 2 => i + j := by
  classical
  have h0c : T.points 0 ≠ Quadrature.type0Point T := fun h ↦ by
    have := congrArg (baryCoord T 0) h; simp at this
  have h1c : T.points 1 ≠ Quadrature.type0Point T := fun h ↦ by
    have := congrArg (baryCoord T 1) h; simp at this
  have h2c : T.points 2 ≠ Quadrature.type0Point T := fun h ↦ by
    have := congrArg (baryCoord T 2) h; simp at this
  have h01 : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
  have h02 : T.points 0 ≠ T.points 2 := T.independent.injective.ne (by decide)
  have h12 : T.points 1 ≠ T.points 2 := T.independent.injective.ne (by decide)
  have hmem : ∀ r, ctKnots T i j k ℓ r = T.points 0 ∨ ctKnots T i j k ℓ r = T.points 1 ∨
      ctKnots T i j k ℓ r = T.points 2 ∨ ctKnots T i j k ℓ r = Quadrature.type0Point T := by
    intro r; rw [ctKnots_def]; split_ifs <;> tauto
  obtain ⟨ci, cj, ck, _, _⟩ := card_filter_ctKnots T (i := i) (j := j) (k := k) (ℓ := ℓ) h3
  rw [SimplexSpline.knotCountOnLine_def]
  dsimp only
  rw [Finset.filter_congr_decidable Finset.univ
    (fun r ↦ baryCoord T a (ctKnots T i j k ℓ r) = 0) _]
  have hdisj : Disjoint
      (Finset.univ.filter fun r ↦ ctKnots T i j k ℓ r = T.points (a + 1))
      (Finset.univ.filter fun r ↦ ctKnots T i j k ℓ r = T.points (a + 2)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      T.independent.injective.ne (by fin_cases a <;> decide) (h1 ▸ h2)
  have hfilt : (Finset.univ.filter fun r ↦ baryCoord T a (ctKnots T i j k ℓ r) = 0) =
      (Finset.univ.filter fun r ↦ ctKnots T i j k ℓ r = T.points (a + 1)) ∪
        (Finset.univ.filter fun r ↦ ctKnots T i j k ℓ r = T.points (a + 2)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases hmem r with hr | hr | hr | hr <;> rw [hr] <;> fin_cases a <;>
      simp [h01, h01.symm, h02, h02.symm, h12, h12.symm, h0c.symm, h1c.symm, h2c.symm]
  rw [hfilt, Finset.card_union_of_disjoint hdisj]
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Fin.reduceAdd, zero_add] <;> [rw [cj, ck]; (rw [ck, ci]; omega); rw [ci, cj]]

private lemma dvd_ctPiecePoly_baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k ℓ ρ : ℕ} (h3 : 3 ≤ i + j + k + ℓ) (a : Fin 3)
    (hmult : (match a with | 0 => j + k | 1 => i + k | 2 => i + j) + ρ ≤ (i + j + k + ℓ - 3) + 1) :
    (SimplexSpline.affineToMvPoly (baryCoord T a)) ^ (ρ + 1) ∣
      (ctPiecePoly T i j k ℓ (a + 1)).1 := by
  let W : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | baryCoord T a x < baryCoord T (a + 1) x ∧ baryCoord T a x < baryCoord T (a + 2) x ∧
      0 < baryCoord T (a + 1) x ∧ 0 < baryCoord T (a + 2) x}
  have hW : IsOpen W :=
    (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
      (SimplexSpline.contDiff_affineMap _).continuous).inter <|
      (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
        (SimplexSpline.contDiff_affineMap _).continuous).inter <|
        (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter
        (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous)
  let w : Fin 3 → ℝ := match a with
    | 0 => ![0, 1 / 4, 3 / 4]
    | 1 => ![3 / 4, 0, 1 / 4]
    | 2 => ![1 / 4, 3 / 4, 0]
  have hw : ∑ s : Fin 3, w s = 1 := by fin_cases a <;> norm_num [w, Fin.sum_univ_three]
  let x₀ := Quadrature.triPoint T w
  have hx₀W : x₀ ∈ W := by
    change baryCoord T a x₀ < baryCoord T (a + 1) x₀ ∧
      baryCoord T a x₀ < baryCoord T (a + 2) x₀ ∧
      0 < baryCoord T (a + 1) x₀ ∧ 0 < baryCoord T (a + 2) x₀
    simp only [x₀, baryCoord_triPoint T hw]
    fin_cases a <;> norm_num [w]
  have hx₀_zero : baryCoord T a x₀ = 0 := by
    simp only [x₀, baryCoord_triPoint T hw]
    fin_cases a <;> norm_num [w]
  have hother : ∀ r₁ r₂, ctKnots T i j k ℓ r₁ ≠ ctKnots T i j k ℓ r₂ →
      ¬ (baryCoord T a (ctKnots T i j k ℓ r₁) = 0 ∧
        baryCoord T a (ctKnots T i j k ℓ r₂) = 0) →
      SimplexSpline.signedArea (ctKnots T i j k ℓ r₁) (ctKnots T i j k ℓ r₂) x₀ ≠ 0 := by
    intro r₁ r₂ hne hnot
    have hD := signedArea_points_ne_zero T
    have ep0 : T.points 0 = Quadrature.triPoint T ![1, 0, 0] := by
      simp [Quadrature.triPoint_def, Fin.sum_univ_three]
    have ep1 : T.points 1 = Quadrature.triPoint T ![0, 1, 0] := by
      simp [Quadrature.triPoint_def, Fin.sum_univ_three]
    have ep2 : T.points 2 = Quadrature.triPoint T ![0, 0, 1] := by
      simp [Quadrature.triPoint_def, Fin.sum_univ_three]
    have epc : Quadrature.type0Point T = Quadrature.triPoint T ![1 / 3, 1 / 3, 1 / 3] := by
      rw [Quadrature.type0Point_def]; congr 1; ext s; fin_cases s <;> rfl
    have hs100 : ∑ s : Fin 3, (![1, 0, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
    have hs010 : ∑ s : Fin 3, (![0, 1, (0 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
    have hs001 : ∑ s : Fin 3, (![0, 0, (1 : ℝ)] s) = 1 := by norm_num [Fin.sum_univ_three]
    have hs13 : ∑ s : Fin 3, (![1 / 3, 1 / 3, (1 / 3 : ℝ)] s) = 1 := by
      norm_num [Fin.sum_univ_three]
    have hmem : ∀ r, ctKnots T i j k ℓ r = T.points 0 ∨ ctKnots T i j k ℓ r = T.points 1 ∨
        ctKnots T i j k ℓ r = T.points 2 ∨ ctKnots T i j k ℓ r = Quadrature.type0Point T := by
      intro r; rw [ctKnots_def]; split_ifs <;> tauto
    have hsa_pt : ∀ u v : EuclideanSpace ℝ (Fin 2),
        (u = T.points 0 ∨ u = T.points 1 ∨ u = T.points 2 ∨ u = Quadrature.type0Point T) →
        (v = T.points 0 ∨ v = T.points 1 ∨ v = T.points 2 ∨ v = Quadrature.type0Point T) →
        u ≠ v → ¬ (baryCoord T a u = 0 ∧ baryCoord T a v = 0) →
        SimplexSpline.signedArea u v x₀ ≠ 0 := by
      intro u v hu hv huv hnv
      rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv
      all_goals
        fin_cases a <;>
        first
        | exact absurd (hu.trans hv.symm) huv
        | (exfalso; apply hnv; rw [hu, hv]; simp; done)
        | (have eu := hu.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact epc);
           have ev := hv.trans (by first | exact ep0 | exact ep1 | exact ep2 | exact epc);
           rw [eu, ev, show x₀ = Quadrature.triPoint T w from rfl,
             signedArea_triPoint T _ _ _ (by assumption) (by assumption) hw];
           exact mul_ne_zero (by norm_num [w]) hD)
    exact hsa_pt _ _ (hmem r₁) (hmem r₂) hne hnot
  have hdvd := dvd_pow_of_normAreaSpline_across_line T (ctKnots T i j k ℓ)
    (baryCoord_linear_ne_zero T a) hW hx₀W hx₀_zero hother
    (by rwa [knotCountOnLine_ctKnots_baryCoord T h3 a])
    (Ppos := (ctPiecePoly T i j k ℓ (a + 1)).1) (Pneg := 0)
    (fun x hxW hpos ↦ by
      rw [← ctRawSpline_def]
      refine ctPiecePoly_eval T h3 (a + 1)
        ((mem_cloughTocherSplit_openSimplex_iff T (a + 1)).mpr ?_)
      obtain ⟨h1, h2, _, _⟩ := hxW
      fin_cases a <;> dsimp only at h1 h2 hpos ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
          at h1 h2 hpos ⊢ <;>
        exact ⟨hpos, h1, h2⟩)
    (fun x _ hneg ↦ by
      rw [map_zero, Pi.zero_apply]
      refine normAreaSpline_eq_zero_of_range_subset_closedSimplex T T
        (by rintro _ ⟨r, rfl⟩; exact ctKnots_mem_closedSimplex T i j k ℓ r)
        fun hxT ↦ hneg.not_ge ((mem_closedSimplex_iff_baryCoord_nonneg T).mp hxT a))
  simpa using hdvd

/-- The central Clough--Tocher simplex spline $\mathcal{N}(r+1, r, r+1, 1)$ is not a global
polynomial on `T` for any `r ≥ 1`. -/
theorem not_mem_polyOnTriangle_ctCentralSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    ctSplineOnTriangle T (r + 1) r (r + 1) 1 ∉ polyOnTriangle T (3 * r) := by
  intro hmem
  obtain ⟨p, hp, hps⟩ := (mem_polyOnTriangle_iff T).mp hmem
  obtain ⟨P, hPdeg, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hp
  have h3 : 3 ≤ (r + 1) + r + (r + 1) + 1 := by omega
  obtain ⟨_, hev⟩ := ctSplineOnTriangle_mem_ctSplineSpace T (i := r + 1) (j := r) (k := r + 1)
    (ℓ := 1) (ρ := 0) (d := 3 * r) (by omega) (by omega) (by omega) (by omega)
  have hP_eq : ∀ m : Fin 3, (ctPiecePoly T (r + 1) r (r + 1) 1 m).1 = P := fun m ↦ by
    refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (cloughTocherSplit T m))
      (openSimplex_nonempty_triangle (cloughTocherSplit T m)) fun x hx ↦ ?_
    have hxc := (cloughTocherSplit T m).openSimplex_subset_closedSimplex hx
    have e1 := hev m x hxc
    have e2 : ctSplineOnTriangle T (r + 1) r (r + 1) 1
        ⟨x, cloughTocherSplit_subset_closedSimplex T m hxc⟩ = SimplexSpline.polyEval2 P x := by
      simpa using (congrFun hps ⟨x, cloughTocherSplit_subset_closedSimplex T m hxc⟩).symm
    rw [map_sub, Pi.sub_apply, ← e1, e2, sub_self]
  have hd0 := dvd_ctPiecePoly_baryCoord T (i := r + 1) (j := r) (k := r + 1) (ℓ := 1) (ρ := r)
    h3 0 (by dsimp only; omega)
  have hd1 := dvd_ctPiecePoly_baryCoord T (i := r + 1) (j := r) (k := r + 1) (ℓ := 1) (ρ := r - 1)
    h3 1 (by dsimp only; omega)
  have hd2 := dvd_ctPiecePoly_baryCoord T (i := r + 1) (j := r) (k := r + 1) (ℓ := 1) (ρ := r)
    h3 2 (by dsimp only; omega)
  simp only [Fin.isValue, Fin.reduceAdd, hP_eq] at hd0 hd1 hd2
  have hP0 : P = 0 := eq_zero_of_baryCoord_pow_dvd T (by omega) hPdeg hd0 hd1 hd2
  have hs0 : ctSplineOnTriangle T (r + 1) r (r + 1) 1 = 0 := by
    rw [← hps, hP0, map_zero]; ext x; simp
  have hint := (setIntegral_ctCentralSplines T hr).2.1
  rw [ctSplineFun_def, hs0, map_zero] at hint
  simp only [Pi.zero_apply, MeasureTheory.integral_zero] at hint
  have hpos : (0 : ℝ) < triAreaOf T / ((3 * r + 2).choose 2 : ℝ) :=
    div_pos (triAreaOf_pos T) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  linarith

/-- **Skew-symmetry and non-vanishing of the $2r$-th normal derivative jump**
(proof of Lemma 3.2, lines 557--565): across the interior micro-edge $\mathbf{u} = \langle p_0,
p_c \rangle$ in normal direction $\mathbf{n} = \mathrm{ctEdgeNormal}\ T\ 0$, the $2r$-th jump of
$\mathcal{N}(r+1, r, r+1, 1)$ equals minus that of $\mathcal{N}(r+1, r+1, r, 1)$ at every point of
$\mathbf{u}$, and is non-zero on $\mathbf{u}$. -/
theorem ctEdgeJump_ctCentralSplines_skew_and_ne_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {r : ℕ} (hr : 1 ≤ r) :
    let s₁ : ctSplineSpace T 0 (3 * r) := ⟨ctSplineOnTriangle T (r + 1) r (r + 1) 1,
      (ctSplineOnTriangle_mem_ctSplineSpace T (by omega) (by omega) (by omega) (by omega)).1⟩
    let s₂ : ctSplineSpace T 0 (3 * r) := ⟨ctSplineOnTriangle T (r + 1) (r + 1) r 1,
      (ctSplineOnTriangle_mem_ctSplineSpace T (by omega) (by omega) (by omega) (by omega)).1⟩
    (∀ x ∈ segment ℝ (T.points 0) (Quadrature.type0Point T),
      ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₁ x =
        -ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₂ x) ∧
    (∃ x ∈ segment ℝ (T.points 0) (Quadrature.type0Point T),
      ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₁ x ≠ 0) := by
  intro s₁ s₂
  let s₀ : ctSplineSpace T 0 (3 * r) := ⟨ctSplineOnTriangle T r (r + 1) (r + 1) 1,
    (ctSplineOnTriangle_mem_ctSplineSpace T (by omega) (by omega) (by omega) (by omega)).1⟩
  let b₀ : ctSplineSpace T 0 (3 * r) := ⟨ctSplineOnTriangle T (r + 1) (r + 1) (r + 1) 0,
    (ctSplineOnTriangle_mem_ctSplineSpace T (by omega) (by omega) (by omega) (by omega)).1⟩
  have hcen_sub : s₀ + s₁ + s₂ = (3 : ℝ) • b₀ := by
    ext1
    have hc := ctSplineOnTriangle_bernstein_central T hr
    change (ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
      ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
      ctSplineOnTriangle T (r + 1) (r + 1) r 1) =
      (3 : ℝ) • ctSplineOnTriangle T (r + 1) (r + 1) (r + 1) 0
    rw [hc, smul_smul]; norm_num
  have hs₀_zero : ∀ x ∈ segment ℝ (T.points 0) (Quadrature.type0Point T),
      ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₀ x = 0 := fun x hx ↦ by
    refine ctEdgeJump_eq_zero_of_dvd T 0 (ctEdgeNormal T 0) (2 * r) s₀ ?_
      (medianLine_eq_zero_of_mem_segment T 0 hx)
    rw [ctPiecePolyOf_ctSplineOnTriangle T (by omega) (by omega) (by omega) (by omega) 0,
      ctPiecePolyOf_ctSplineOnTriangle T (by omega) (by omega) (by omega) (by omega) (0 + 2)]
    exact dvd_ctPiecePoly_across_median T (by omega) 0 (by dsimp only; omega)
  have hb₀_zero : ∀ x ∈ segment ℝ (T.points 0) (Quadrature.type0Point T),
      ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) b₀ x = 0 := fun x hx ↦ by
    refine ctEdgeJump_eq_zero_of_mem_ctSplineSpace T 0 (ctEdgeNormal T 0) (2 * r) b₀ ?_ hx
    have hbt : (r + 1, r + 1, r + 1) ∈ bernsteinTriples (3 * r) :=
      mem_bernsteinTriples_iff.mpr
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    change ctSplineOnTriangle T (r + 1) (r + 1) (r + 1) 0 ∈ ctSplineSpace T (2 * r) (3 * r)
    rw [ctSplineOnTriangle_bernstein T hbt, ctSplineSpace_def]
    exact polyOnTriangle_le_splineSpace T (cloughTocherSplit T) (2 * r) (3 * r)
      (bernsteinOnTriangle_mem_polyOnTriangle T hbt)
  have hskew : ∀ x ∈ segment ℝ (T.points 0) (Quadrature.type0Point T),
      ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₁ x =
        -ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₂ x := fun x hx ↦ by
    have hsum := congrArg (fun u ↦ ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) u x) hcen_sub
    rw [ctEdgeJump_add, ctEdgeJump_add, ctEdgeJump_smul, hs₀_zero x hx, hb₀_zero x hx] at hsum
    linarith
  refine ⟨hskew, ?_⟩
  by_contra! hall0
  obtain ⟨Q₀, hQ₀⟩ : (SimplexSpline.affineToMvPoly (medianLine T 0)) ^ (2 * r) ∣
      (ctPiecePoly T (r + 1) r (r + 1) 1 0).1 - (ctPiecePoly T (r + 1) r (r + 1) 1 2).1 := by
    have hd := dvd_ctPiecePoly_across_median T (i := r + 1) (j := r) (k := r + 1) (ℓ := 1)
      (ρ := 2 * r - 1) (by omega) 0 (by dsimp only; omega)
    rwa [show 2 * r - 1 + 1 = 2 * r by omega] at hd
  have hQ₀_seg : ∀ x ∈ segment ℝ (T.points 0) (Quadrature.type0Point T),
      SimplexSpline.polyEval2 Q₀ x = 0 := fun x hx ↦ by
    have hj := hall0 x hx
    rw [ctEdgeJump_eq_coeff] at hj
    have hp0 := ctPiecePolyOf_ctSplineOnTriangle T (i := r + 1) (j := r) (k := r + 1) (ℓ := 1)
      (d := 3 * r) (by omega) (by omega) (by omega) (by omega) 0
    have hp2 := ctPiecePolyOf_ctSplineOnTriangle T (i := r + 1) (j := r) (k := r + 1) (ℓ := 1)
      (d := 3 * r) (by omega) (by omega) (by omega) (by omega) (0 + 2)
    change ((2 * r).factorial : ℝ) * (linePoly (_ - _) x (ctEdgeNormal T 0)).coeff (2 * r) = 0 at hj
    rw [hp0, hp2, show (0 + 2 : Fin 3) = 2 by decide, hQ₀] at hj
    have hmed0 := medianLine_eq_zero_of_mem_segment T 0 hx
    have hlp : linePoly (SimplexSpline.affineToMvPoly (medianLine T 0) ^ (2 * r) * Q₀) x
        (ctEdgeNormal T 0) =
        (linePoly Q₀ x (ctEdgeNormal T 0) *
          Polynomial.C ((medianLine T 0).linear (ctEdgeNormal T 0) ^ (2 * r))) *
          Polynomial.X ^ (2 * r) := by
      have hm : linePoly (SimplexSpline.affineToMvPoly (medianLine T 0) ^ (2 * r) * Q₀) x
          (ctEdgeNormal T 0) =
          linePoly (SimplexSpline.affineToMvPoly (medianLine T 0)) x (ctEdgeNormal T 0) ^ (2 * r) *
            linePoly Q₀ x (ctEdgeNormal T 0) := by
        dsimp only [linePoly]; rw [map_mul, map_pow]
      rw [hm, linePoly_affineToMvPoly_of_eq_zero hmed0, mul_pow, ← map_pow]; ring
    rw [hlp, Polynomial.coeff_mul_X_pow'] at hj
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_mul, Polynomial.eval_C] at hj
    have hev0 := linePoly_eval Q₀ x (ctEdgeNormal T 0) 0
    simp only [zero_smul, add_zero] at hev0
    rw [hev0] at hj
    have hfac_ne : (((2 * r).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn_ne : (medianLine T 0).linear (ctEdgeNormal T 0) ^ (2 * r) ≠ 0 :=
      pow_ne_zero (2 * r) (medianLine_linear_ctEdgeNormal_ne_zero T 0)
    have hprod_ne : (((2 * r).factorial : ℝ) *
        (medianLine T 0).linear (ctEdgeNormal T 0) ^ (2 * r)) ≠ 0 := mul_ne_zero hfac_ne hn_ne
    exact (mul_eq_zero.mp (by linear_combination hj :
      (((2 * r).factorial : ℝ) * (medianLine T 0).linear (ctEdgeNormal T 0) ^ (2 * r)) *
        SimplexSpline.polyEval2 Q₀ x = 0)).resolve_left hprod_ne
  have hdvd_Q₀ : SimplexSpline.affineToMvPoly (medianLine T 0) ∣ Q₀ := by
    let W : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | 0 < baryCoord T 1 y ∧ 0 < baryCoord T 2 y ∧
        baryCoord T 1 y < baryCoord T 0 y ∧ baryCoord T 2 y < baryCoord T 0 y}
    have hW : IsOpen W :=
      (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
        (isOpen_lt continuous_const (SimplexSpline.contDiff_affineMap _).continuous).inter <|
          (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
            (SimplexSpline.contDiff_affineMap _).continuous).inter
          (isOpen_lt (SimplexSpline.contDiff_affineMap _).continuous
            (SimplexSpline.contDiff_affineMap _).continuous)
    have hw : ∑ a : Fin 3, (![2 / 3, 1 / 6, (1 / 6 : ℝ)] a) = 1 := by
      norm_num [Fin.sum_univ_three]
    let x₀ := Quadrature.triPoint T ![2 / 3, 1 / 6, 1 / 6]
    have hx₀W : x₀ ∈ W := by
      change 0 < baryCoord T 1 x₀ ∧ 0 < baryCoord T 2 x₀ ∧
        baryCoord T 1 x₀ < baryCoord T 0 x₀ ∧ baryCoord T 2 x₀ < baryCoord T 0 x₀
      simp only [x₀, baryCoord_triPoint T hw]; norm_num
    have hx₀_med : medianLine T 0 x₀ = 0 := by
      simp only [x₀, medianLine_apply, baryCoord_triPoint T hw]; norm_num
    let B : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![(cloughTocherSplit T 0).closedSimplex, (cloughTocherSplit T 2).closedSimplex]
    let gB : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![SimplexSpline.polyEval2 Q₀, 0]
    let fpiece : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      if 0 ≤ medianLine T 0 y then SimplexSpline.polyEval2 Q₀ y else 0
    have hB_inter : B 0 ∩ B 1 = segment ℝ (T.points 0) (Quadrature.type0Point T) :=
      cloughTocherSplit_inter_prev T 0
    have hagree : ∀ j : Fin 2, ∀ y ∈ B j, fpiece y = gB j y := by
      intro j y hy
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hy ⊢
      · dsimp only [B, Matrix.cons_val_zero] at hy
        obtain ⟨_, _, hc⟩ := (mem_cloughTocherSplit_closedSimplex_iff T 0).mp hy
        have hm : 0 ≤ medianLine T 0 y := by
          rw [medianLine_apply]; simp only [Fin.isValue, Fin.reduceAdd] at hc ⊢; linarith
        simp only [fpiece, gB, hm, ↓reduceIte, Matrix.cons_val_zero]
      · dsimp only [B, Matrix.cons_val_one, Matrix.cons_val_zero] at hy
        by_cases hm : 0 ≤ medianLine T 0 y
        · obtain ⟨ha, hb, hc⟩ := (mem_cloughTocherSplit_closedSimplex_iff T 2).mp hy
          have hy0 : y ∈ (cloughTocherSplit T 0).closedSimplex := by
            rw [mem_cloughTocherSplit_closedSimplex_iff]; rw [medianLine_apply] at hm
            simp only [Fin.isValue, Fin.reduceAdd] at ha hb hc hm ⊢
            exact ⟨by linarith, by linarith, by linarith⟩
          have hseg : y ∈ segment ℝ (T.points 0) (Quadrature.type0Point T) :=
            hB_inter ▸ ⟨hy0, hy⟩
          simp only [fpiece, gB, hm, ↓reduceIte, hQ₀_seg y hseg, Matrix.cons_val_one,
            Matrix.cons_val_zero, Pi.zero_apply]
        · simp only [fpiece, gB, hm, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero,
            Pi.zero_apply]
    have hinterB : ∀ j₁ j₂ : Fin 2, ∀ k ≤ 0, ∀ y ∈ B j₁ ∩ B j₂,
        iteratedFDeriv ℝ k (gB j₁) y = iteratedFDeriv ℝ k (gB j₂) y := by
      intro j₁ j₂ k hk y hy
      have hk0 : k = 0 := by omega
      subst hk0
      ext e
      simp only [iteratedFDeriv_zero_apply]
      rw [← hagree j₁ y hy.1, ← hagree j₂ y hy.2]
    have hcd_union : ContDiffOn ℝ 0 fpiece (⋃ j, B j) :=
      contDiffOn_of_piecewise_closed B
        (fun j ↦ by fin_cases j <;> exact Affine.Simplex.isClosed_closedSimplex _) 0 fpiece gB
        (fun j ↦ by
          fin_cases j
          · exact (SimplexSpline.contDiff_polyEval2 Q₀).of_le le_top
          · exact contDiff_const) hagree hinterB
    have hW_sub : W ⊆ ⋃ j, B j := fun y ⟨h1, h2, h3, h4⟩ ↦ by
      rw [Set.mem_iUnion]
      by_cases h12 : baryCoord T 2 y ≤ baryCoord T 1 y
      · refine ⟨0, (mem_cloughTocherSplit_closedSimplex_iff T 0).mpr ?_⟩
        simp only [Fin.isValue, Fin.reduceAdd]; exact ⟨h2.le, h4.le, h12⟩
      · refine ⟨1, (mem_cloughTocherSplit_closedSimplex_iff T 2).mpr ?_⟩
        simp only [Fin.isValue, Fin.reduceAdd]; exact ⟨h1.le, by linarith, h3.le⟩
    have hd1 := SimplexSpline.dvd_pow_of_contDiffOn_piecewise_line (P := Q₀) (r := 0)
      (medianLine_linear_ne_zero T 0) hW ⟨x₀, hx₀W, hx₀_med⟩ (hcd_union.mono hW_sub)
    simpa using hd1
  have hdvd0 : (SimplexSpline.affineToMvPoly (medianLine T 0)) ^ (2 * r + 1) ∣
      (ctPiecePoly T (r + 1) r (r + 1) 1 0).1 - (ctPiecePoly T (r + 1) r (r + 1) 1 2).1 := by
    obtain ⟨R, hR⟩ := hdvd_Q₀
    exact ⟨R, by rw [hQ₀, hR, pow_succ]; ring⟩
  have hdvd1 : (SimplexSpline.affineToMvPoly (medianLine T 1)) ^ (2 * r + 1) ∣
      (ctPiecePoly T (r + 1) r (r + 1) 1 1).1 - (ctPiecePoly T (r + 1) r (r + 1) 1 0).1 :=
    dvd_ctPiecePoly_across_median T (by omega) 1 (by dsimp only; omega)
  have hdvd2 : (SimplexSpline.affineToMvPoly (medianLine T 2)) ^ (2 * r + 1) ∣
      (ctPiecePoly T (r + 1) r (r + 1) 1 2).1 - (ctPiecePoly T (r + 1) r (r + 1) 1 1).1 := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have hσ : σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0 := by decide
    have hperm_s : permOnTriangle T σ (ctSplineOnTriangle T (r + 1) r (r + 1) 1) =
        ctSplineOnTriangle T (r + 1) r (r + 1) 1 := by
      have h := permOnTriangle_ctSplineOnTriangle T σ ![r + 1, r, r + 1] (ℓ := 1) (d := 3 * r)
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      simpa [hσ.1, hσ.2.1, hσ.2.2] using h
    obtain ⟨_, hev⟩ := ctSplineOnTriangle_mem_ctSplineSpace T (i := r + 1) (j := r) (k := r + 1)
      (ℓ := 1) (ρ := 0) (d := 3 * r) (by omega) (by omega) (by omega) (by omega)
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := fun k ↦
      SimplexSpline.affineToMvPoly ((EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap.toAffineMap.comp
        (Quadrature.triPermEquiv T σ).toAffineMap)
    let ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval f
    have hψ_eval : ∀ (Q : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        SimplexSpline.polyEval2 (ψ Q) x =
          SimplexSpline.polyEval2 Q (Quadrature.triPermEquiv T σ x) := fun Q x ↦ by
      rw [SimplexSpline.polyEval2_apply, SimplexSpline.polyEval2_apply]
      have hcomp : (MvPolynomial.eval (fun i ↦ x i)).comp ψ.toRingHom =
          MvPolynomial.eval (fun k ↦ Quadrature.triPermEquiv T σ x k) := by
        refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun k ↦ ?_)
        dsimp only [ψ, f]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, MvPolynomial.eval_X]
        rw [← SimplexSpline.polyEval2_apply]
        exact SimplexSpline.polyEval2_affineToMvPoly _ x
      exact congrArg (fun ρ : MvPolynomial (Fin 2) ℝ →+* ℝ ↦ ρ Q) hcomp
    have hψ_med : ψ (SimplexSpline.affineToMvPoly (medianLine T 0)) =
        -SimplexSpline.affineToMvPoly (medianLine T 2) := by
      apply SimplexSpline.polyEval2_injective; ext x
      rw [hψ_eval, map_neg, Pi.neg_apply, SimplexSpline.polyEval2_affineToMvPoly,
        SimplexSpline.polyEval2_affineToMvPoly, medianLine_apply, medianLine_apply,
        baryCoord_triPermEquiv, baryCoord_triPermEquiv]
      have hs1 : σ.symm (0 + 1) = 1 := by decide
      have hs2 : σ.symm (0 + 2) = 0 := by decide
      have ht1 : (2 + 1 : Fin 3) = 0 := by decide
      have ht2 : (2 + 2 : Fin 3) = 1 := by decide
      rw [hs1, hs2, ht1, ht2]; ring
    have hψ_p0 : ψ (ctPiecePoly T (r + 1) r (r + 1) 1 0).1 =
        (ctPiecePoly T (r + 1) r (r + 1) 1 1).1 := by
      refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
        (isOpen_openSimplex_triangle (cloughTocherSplit T 1))
        (openSimplex_nonempty_triangle (cloughTocherSplit T 1)) fun x hx ↦ ?_
      have hx0 : Quadrature.triPermEquiv T σ x ∈ (cloughTocherSplit T 0).closedSimplex := by
        obtain ⟨ha, hb, hc⟩ := (mem_cloughTocherSplit_openSimplex_iff T 1).mp hx
        rw [mem_cloughTocherSplit_closedSimplex_iff, baryCoord_triPermEquiv,
          baryCoord_triPermEquiv, baryCoord_triPermEquiv]
        have e0 : σ.symm 0 = 2 := by decide
        have e1 : σ.symm (0 + 1) = 1 := by decide
        have e2 : σ.symm (0 + 2) = 0 := by decide
        rw [e0, e1, e2]; simp only [Fin.isValue, Fin.reduceAdd] at ha hb hc
        exact ⟨ha.le, hc.le, hb.le⟩
      have hxc := (cloughTocherSplit T 1).openSimplex_subset_closedSimplex hx
      have heq_pt := congrFun hperm_s ⟨x, cloughTocherSplit_subset_closedSimplex T 1 hxc⟩
      rw [permOnTriangle_apply, hev 0 _ hx0, hev 1 x hxc] at heq_pt
      rw [map_sub, Pi.sub_apply, hψ_eval, ← heq_pt, sub_self]
    have hψ_p2 : ψ (ctPiecePoly T (r + 1) r (r + 1) 1 2).1 =
        (ctPiecePoly T (r + 1) r (r + 1) 1 2).1 := by
      refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
        (isOpen_openSimplex_triangle (cloughTocherSplit T 2))
        (openSimplex_nonempty_triangle (cloughTocherSplit T 2)) fun x hx ↦ ?_
      have hx2 : Quadrature.triPermEquiv T σ x ∈ (cloughTocherSplit T 2).closedSimplex := by
        obtain ⟨ha, hb, hc⟩ := (mem_cloughTocherSplit_openSimplex_iff T 2).mp hx
        rw [mem_cloughTocherSplit_closedSimplex_iff, baryCoord_triPermEquiv,
          baryCoord_triPermEquiv, baryCoord_triPermEquiv]
        have e0 : σ.symm 2 = 0 := by decide
        have e1 : σ.symm (2 + 1) = 2 := by decide
        have e2 : σ.symm (2 + 2) = 1 := by decide
        rw [e0, e1, e2]; simp only [Fin.isValue, Fin.reduceAdd] at ha hb hc
        exact ⟨ha.le, hc.le, hb.le⟩
      have hxc := (cloughTocherSplit T 2).openSimplex_subset_closedSimplex hx
      have heq_pt := congrFun hperm_s ⟨x, cloughTocherSplit_subset_closedSimplex T 2 hxc⟩
      rw [permOnTriangle_apply, hev 2 _ hx2, hev 2 x hxc] at heq_pt
      rw [map_sub, Pi.sub_apply, hψ_eval, ← heq_pt, sub_self]
    obtain ⟨U, hU⟩ := hdvd0
    have hmap := congrArg ψ hU
    rw [map_sub, map_mul, map_pow, hψ_med, hψ_p0, hψ_p2] at hmap
    refine ⟨-((-1 : MvPolynomial (Fin 2) ℝ) ^ (2 * r + 1) * ψ U), ?_⟩
    rw [neg_pow (SimplexSpline.affineToMvPoly (medianLine T 2)) (2 * r + 1)] at hmap
    linear_combination -hmap
  have hs₁_smooth : ctSplineOnTriangle T (r + 1) r (r + 1) 1 ∈ ctSplineSpace T (2 * r) (3 * r) :=
    (mem_ctSplineSpace_of_dvd_median T (d := 3 * r) (by omega) fun m ↦ by
      fin_cases m
      · exact hdvd0
      · exact hdvd1
      · exact hdvd2).1
  rw [ctSplineSpace_eq_polyOnTriangle T r] at hs₁_smooth
  exact not_mem_polyOnTriangle_ctCentralSpline T hr hs₁_smooth

/-- **Lemma 3.2**: for any integer `r ≥ 1` and
`c₁, c₂, c₃ ∈ ℝ`, the linear combination
$c_1 \mathcal{N}(r, r+1, r+1, 1) + c_2 \mathcal{N}(r+1, r, r+1, 1) +
c_3 \mathcal{N}(r+1, r+1, r, 1)$ lies in $\mathbb{P}_{3r}(T)$ if and only if $c_1 = c_2 = c_3$. -/
theorem ct_linear_comb_mem_polyOnTriangle_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) (c₁ c₂ c₃ : ℝ) :
    (c₁ • ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
      c₂ • ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
      c₃ • ctSplineOnTriangle T (r + 1) (r + 1) r 1) ∈ polyOnTriangle T (3 * r) ↔
      c₁ = c₂ ∧ c₂ = c₃ := by
  refine ⟨fun hp ↦ ?_, fun ⟨h12, h23⟩ ↦ ?_⟩
  · have h23_of_poly : ∀ (a₁ a₂ a₃ : ℝ),
        (a₁ • ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
          a₂ • ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
          a₃ • ctSplineOnTriangle T (r + 1) (r + 1) r 1) ∈ polyOnTriangle T (3 * r) →
        a₂ = a₃ := fun a₁ a₂ a₃ ha ↦ by
      let s₀ : ctSplineSpace T 0 (3 * r) := ⟨ctSplineOnTriangle T r (r + 1) (r + 1) 1,
        (ctSplineOnTriangle_mem_ctSplineSpace T (by omega) (by omega) (by omega) (by omega)).1⟩
      let s₁ : ctSplineSpace T 0 (3 * r) := ⟨ctSplineOnTriangle T (r + 1) r (r + 1) 1,
        (ctSplineOnTriangle_mem_ctSplineSpace T (by omega) (by omega) (by omega) (by omega)).1⟩
      let s₂ : ctSplineSpace T 0 (3 * r) := ⟨ctSplineOnTriangle T (r + 1) (r + 1) r 1,
        (ctSplineOnTriangle_mem_ctSplineSpace T (by omega) (by omega) (by omega) (by omega)).1⟩
      obtain ⟨hskew, ⟨x, hx, hne⟩⟩ := ctEdgeJump_ctCentralSplines_skew_and_ne_zero T hr
      have hs₀_zero : ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₀ x = 0 := by
        refine ctEdgeJump_eq_zero_of_dvd T 0 (ctEdgeNormal T 0) (2 * r) s₀ ?_
          (medianLine_eq_zero_of_mem_segment T 0 hx)
        rw [ctPiecePolyOf_ctSplineOnTriangle T (by omega) (by omega) (by omega) (by omega) 0,
          ctPiecePolyOf_ctSplineOnTriangle T (by omega) (by omega) (by omega) (by omega) (0 + 2)]
        exact dvd_ctPiecePoly_across_median T (by omega) 0 (by dsimp only; omega)
      have hp_jump : ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r)
          (a₁ • s₀ + a₂ • s₁ + a₃ • s₂) x = 0 := by
        refine ctEdgeJump_eq_zero_of_mem_ctSplineSpace T 0 (ctEdgeNormal T 0) (2 * r) _ ?_ hx
        rw [ctSplineSpace_def]
        exact polyOnTriangle_le_splineSpace T (cloughTocherSplit T) (2 * r) (3 * r) ha
      rw [ctEdgeJump_add, ctEdgeJump_add, ctEdgeJump_smul, ctEdgeJump_smul, ctEdgeJump_smul,
        hs₀_zero, mul_zero, zero_add] at hp_jump
      have hskew_x := hskew x hx
      change ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₁ x =
        -ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₂ x at hskew_x
      have hdiff : (a₂ - a₃) * ctEdgeJump T 0 (ctEdgeNormal T 0) (2 * r) s₁ x = 0 := by
        linear_combination hp_jump - a₃ * hskew_x
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
    have h23 := h23_of_poly c₁ c₂ c₃ hp
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hσ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 := by decide
    have hp_perm : permOnTriangle T σ
        (c₁ • ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
          c₂ • ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
          c₃ • ctSplineOnTriangle T (r + 1) (r + 1) r 1) ∈ polyOnTriangle T (3 * r) := by
      obtain ⟨q, hq, hqp⟩ := (mem_polyOnTriangle_iff T).mp hp
      refine (mem_polyOnTriangle_iff T).mpr ⟨q ∘ (Quadrature.triPermEquiv T σ).toAffineMap,
        comp_affineMap_mem_polyFun2 (Quadrature.triPermEquiv T σ).toAffineMap hq, ?_⟩
      ext ⟨x, hx⟩
      rw [restrictTriangle_apply, permOnTriangle_apply, ← hqp, restrictTriangle_apply]
      rfl
    have heq_perm : permOnTriangle T σ
        (c₁ • ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
          c₂ • ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
          c₃ • ctSplineOnTriangle T (r + 1) (r + 1) r 1) =
        c₂ • ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
          c₁ • ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
          c₃ • ctSplineOnTriangle T (r + 1) (r + 1) r 1 := by
      have p0 : permOnTriangle T σ (ctSplineOnTriangle T r (r + 1) (r + 1) 1) =
          ctSplineOnTriangle T (r + 1) r (r + 1) 1 := by
        have h := permOnTriangle_ctSplineOnTriangle T σ ![r, r + 1, r + 1] (ℓ := 1)
          (d := 3 * r) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        simpa [hσ.1, hσ.2.1, hσ.2.2] using h
      have p1 : permOnTriangle T σ (ctSplineOnTriangle T (r + 1) r (r + 1) 1) =
          ctSplineOnTriangle T r (r + 1) (r + 1) 1 := by
        have h := permOnTriangle_ctSplineOnTriangle T σ ![r + 1, r, r + 1] (ℓ := 1)
          (d := 3 * r) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        simpa [hσ.1, hσ.2.1, hσ.2.2] using h
      have p2 : permOnTriangle T σ (ctSplineOnTriangle T (r + 1) (r + 1) r 1) =
          ctSplineOnTriangle T (r + 1) (r + 1) r 1 := by
        have h := permOnTriangle_ctSplineOnTriangle T σ ![r + 1, r + 1, r] (ℓ := 1)
          (d := 3 * r) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        simpa [hσ.1, hσ.2.1, hσ.2.2] using h
      have hlin : permOnTriangle T σ
          (c₁ • ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
            c₂ • ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
            c₃ • ctSplineOnTriangle T (r + 1) (r + 1) r 1) =
          c₁ • permOnTriangle T σ (ctSplineOnTriangle T r (r + 1) (r + 1) 1) +
            c₂ • permOnTriangle T σ (ctSplineOnTriangle T (r + 1) r (r + 1) 1) +
            c₃ • permOnTriangle T σ (ctSplineOnTriangle T (r + 1) (r + 1) r 1) := by
        ext x; simp [permOnTriangle_apply]
      rw [hlin, p0, p1, p2]
      abel
    rw [heq_perm] at hp_perm
    have h13 := h23_of_poly c₂ c₁ c₃ hp_perm
    exact ⟨h13.trans h23.symm, h23⟩
  · subst h12; subst h23
    have hbt : (r + 1, r + 1, r + 1) ∈ bernsteinTriples (3 * r) :=
      mem_bernsteinTriples_iff.mpr
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    have hcen := ctSplineOnTriangle_bernstein_central T hr
    have hsum : c₁ • ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
        c₁ • ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
        c₁ • ctSplineOnTriangle T (r + 1) (r + 1) r 1 =
        (3 * c₁) • bernsteinOnTriangle T (r + 1) (r + 1) (r + 1) := by
      rw [← ctSplineOnTriangle_bernstein T hbt, hcen, smul_smul]
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum]
    exact Submodule.smul_mem _ _ (bernsteinOnTriangle_mem_polyOnTriangle T hbt)

end JumpAndIndependence

/-! ### 2. Normalized Simplex Spline Basis for $\mathbb{S}^{2r-1}_{3r}(\Delta_{\mathrm{CT}})$ -/

section CloughTocherBasis

/-- Embedding $(i, j, k) \mapsto (i, j, k, 0)$ of pure-vertex Bernstein triples into
Clough--Tocher quadruples. -/
def ctEmbedTriple : (ℕ × ℕ × ℕ) ↪ (ℕ × ℕ × ℕ × ℕ) :=
  ⟨fun p ↦ (p.1, p.2.1, p.2.2, 0),
   fun a b h ↦ by
     simp only [Prod.mk.injEq] at h
     ext <;> [exact h.1; exact h.2.1; exact h.2.2.1]⟩

@[simp]
theorem ctEmbedTriple_apply (p : ℕ × ℕ × ℕ) :
    ctEmbedTriple p = (p.1, p.2.1, p.2.2, 0) := by rfl

/-- Multiplicity index set $\mathcal{M}_r^{\mathrm{CT}} \subset \mathbb{N}^4$ of the Clough--Tocher
basis splines (`\label{eq:CT-basis}`, line 590): non-central degree-$3r$ Bernstein quadruples
$(i, j, k, 0)$ together with $(r, r+1, r+1, 1)$, $(r+1, r, r+1, 1)$, and $(r+1, r+1, r, 1)$. -/
def ctBasisIndices (r : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (((bernsteinTriples (3 * r)).erase (r + 1, r + 1, r + 1)).map ctEmbedTriple) ∪
    {(r, r + 1, r + 1, 1), (r + 1, r, r + 1, 1), (r + 1, r + 1, r, 1)}

theorem ctBasisIndices_def (r : ℕ) :
    ctBasisIndices r =
      (((bernsteinTriples (3 * r)).erase (r + 1, r + 1, r + 1)).map ctEmbedTriple) ∪
        {(r, r + 1, r + 1, 1), (r + 1, r, r + 1, 1), (r + 1, r + 1, r, 1)} := by rfl

/-- Exact cardinality `|ctBasisIndices r| = (3 * r + 2).choose 2 + 2` for `r ≥ 1`. -/
theorem card_ctBasisIndices {r : ℕ} (hr : 1 ≤ r) :
    (ctBasisIndices r).card = (3 * r + 2).choose 2 + 2 := by
  rw [ctBasisIndices_def]
  have hdisj : Disjoint
      (((bernsteinTriples (3 * r)).erase (r + 1, r + 1, r + 1)).map ctEmbedTriple)
      {(r, r + 1, r + 1, 1), (r + 1, r, r + 1, 1), (r + 1, r + 1, r, 1)} := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hq1
    simp at hq2
  have hbt : (r + 1, r + 1, r + 1) ∈ bernsteinTriples (3 * r) :=
    mem_bernsteinTriples_iff.mpr
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  have herase := Finset.card_erase_add_one hbt
  rw [card_bernsteinTriples] at herase
  have hcard3 : ({(r, r + 1, r + 1, 1), (r + 1, r, r + 1, 1), (r + 1, r + 1, r, 1)} :
      Finset (ℕ × ℕ × ℕ × ℕ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hpos : 1 ≤ (3 * r + 2).choose 2 := Nat.choose_pos (by omega)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hcard3]
  omega

/-- Basis spline family indexed by `ctBasisIndices r` on `T.closedSimplex`. -/
noncomputable def ctBasisOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (q : ctBasisIndices r) : T.closedSimplex → ℝ :=
  ctSplineOnTriangle T q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2

theorem ctBasisOnTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (q : ctBasisIndices r) :
    ctBasisOnTriangle T q = ctSplineOnTriangle T q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 := by rfl

/-- Every element of `ctBasisOnTriangle T` belongs to `ctSplineSpace T (2 * r - 1) (3 * r)` for
`r ≥ 1`. -/
theorem ctBasisOnTriangle_mem_ctSplineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) (q : ctBasisIndices r) :
    ctBasisOnTriangle T q ∈ ctSplineSpace T (2 * r - 1) (3 * r) := by
  rcases q with ⟨⟨i, j, k, ℓ⟩, hq⟩
  rw [ctBasisIndices_def, Finset.mem_union] at hq
  rw [ctBasisOnTriangle_def]; dsimp only
  rcases hq with hq0 | hq1
  · obtain ⟨⟨a, b, c⟩, habc, heq⟩ := Finset.mem_map.mp hq0
    simp only [ctEmbedTriple_apply, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    have hbt := Finset.mem_of_mem_erase habc
    rw [ctSplineOnTriangle_bernstein T hbt, ctSplineSpace_def]
    exact polyOnTriangle_le_splineSpace T (cloughTocherSplit T) (2 * r - 1) (3 * r)
      (bernsteinOnTriangle_mem_polyOnTriangle T hbt)
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq1
    rcases hq1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact (ctSplineOnTriangle_mem_ctSplineSpace T (by omega) (by omega) (by omega) (by omega)).1

/-- **Linear independence of the Clough--Tocher simplex spline basis**
(proof of Proposition 3.3, lines 588--610). -/
theorem linearIndependent_ctBasisOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    LinearIndependent ℝ (ctBasisOnTriangle T (r := r)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hbt_c : (r + 1, r + 1, r + 1) ∈ bernsteinTriples (3 * r) :=
    mem_bernsteinTriples_iff.mpr
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  let q₁ : ctBasisIndices r := ⟨(r, r + 1, r + 1, 1), by rw [ctBasisIndices_def]; simp⟩
  let q₂ : ctBasisIndices r := ⟨(r + 1, r, r + 1, 1), by rw [ctBasisIndices_def]; simp⟩
  let q₃ : ctBasisIndices r := ⟨(r + 1, r + 1, r, 1), by rw [ctBasisIndices_def]; simp⟩
  let S₀ : Finset (ctBasisIndices r) := Finset.univ.filter fun q ↦ q.1.2.2.2 = 0
  let S₁ : Finset (ctBasisIndices r) := Finset.univ.filter fun q ↦ q.1.2.2.2 ≠ 0
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ h1 h0
  have huniv : S₀ ∪ S₁ = Finset.univ := by
    ext q; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hS₁_eq : S₁ = {q₁, q₂, q₃} := by
    ext ⟨⟨i, j, k, ℓ⟩, hq⟩
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, q₁, q₂, q₃]
    refine ⟨fun hne ↦ ?_, fun h ↦ by rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ <;> decide⟩
    rw [ctBasisIndices_def, Finset.mem_union] at hq
    rcases hq with h0 | h1
    · obtain ⟨p, _, heq⟩ := Finset.mem_map.mp h0
      simp only [ctEmbedTriple_apply, Prod.mk.injEq] at heq
      exact absurd heq.2.2.2.symm hne
    · simpa [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using h1
  rw [← huniv, Finset.sum_union hdisj, hS₁_eq,
    Finset.sum_insert (by simp [q₁, q₂, q₃]),
    Finset.sum_insert (by simp [q₂, q₃]),
    Finset.sum_singleton] at hw
  have hpoly_lhs : ∑ q ∈ S₀, w q • ctBasisOnTriangle T q ∈ polyOnTriangle T (3 * r) := by
    refine Submodule.sum_mem _ fun q hq ↦ Submodule.smul_mem _ _ ?_
    rcases q with ⟨⟨i, j, k, ℓ⟩, hqm⟩
    have hℓ0 : ℓ = 0 := (Finset.mem_filter.mp hq).2
    subst hℓ0
    rw [ctBasisIndices_def, Finset.mem_union] at hqm
    rcases hqm with hm0 | hm1
    · obtain ⟨p, hp, heq⟩ := Finset.mem_map.mp hm0
      simp only [ctEmbedTriple_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, -⟩
      have hbt := Finset.mem_of_mem_erase hp
      rw [ctBasisOnTriangle_def, ctSplineOnTriangle_bernstein T hbt]
      exact bernsteinOnTriangle_mem_polyOnTriangle T hbt
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1
      rcases hm1 with ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ <;> exact absurd h1 (by decide)
  have hneg_eq : (-w q₁) • ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
      (-w q₂) • ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
      (-w q₃) • ctSplineOnTriangle T (r + 1) (r + 1) r 1 =
      ∑ q ∈ S₀, w q • ctBasisOnTriangle T q := by
    ext x
    have hx := congrFun hw x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, ctBasisOnTriangle_def, q₁, q₂, q₃,
      smul_eq_mul] at hx ⊢
    linarith
  have hpoly_rhs : (-w q₁) • ctSplineOnTriangle T r (r + 1) (r + 1) 1 +
      (-w q₂) • ctSplineOnTriangle T (r + 1) r (r + 1) 1 +
      (-w q₃) • ctSplineOnTriangle T (r + 1) (r + 1) r 1 ∈ polyOnTriangle T (3 * r) :=
    hneg_eq ▸ hpoly_lhs
  obtain ⟨heq12, heq23⟩ := (ct_linear_comb_mem_polyOnTriangle_iff T hr (-w q₁) (-w q₂) (-w q₃)).mp
    hpoly_rhs
  have hw12 : w q₁ = w q₂ := neg_inj.mp heq12
  have hw23 : w q₂ = w q₃ := neg_inj.mp heq23
  let coeffB : bernsteinTriples (3 * r) → ℝ := fun p ↦
    if hp : p.1 = (r + 1, r + 1, r + 1) then 3 * w q₁
    else w ⟨ctEmbedTriple p.1, by
      rw [ctBasisIndices_def, Finset.mem_union]
      exact Or.inl (Finset.mem_map.mpr ⟨p.1, Finset.mem_erase.mpr ⟨hp, p.2⟩, rfl⟩)⟩
  have hB_sum : ∑ p : bernsteinTriples (3 * r),
      coeffB p • bernsteinOnTriangle T p.1.1 p.1.2.1 p.1.2.2 = 0 := by
    let pc : bernsteinTriples (3 * r) := ⟨(r + 1, r + 1, r + 1), hbt_c⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pc)]
    have hpc_val : coeffB pc • bernsteinOnTriangle T pc.1.1 pc.1.2.1 pc.1.2.2 =
        w q₁ • ctBasisOnTriangle T q₁ +
          (w q₂ • ctBasisOnTriangle T q₂ + w q₃ • ctBasisOnTriangle T q₃) := by
      have hpc_c : coeffB pc = 3 * w q₁ := by simp [coeffB, pc]
      rw [hpc_c, hw12, hw23, ctBasisOnTriangle_def, ctBasisOnTriangle_def, ctBasisOnTriangle_def]
      dsimp only [pc, q₁, q₂, q₃]
      rw [← ctSplineOnTriangle_bernstein T hbt_c, ctSplineOnTriangle_bernstein_central T hr]
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have herase_eq : ∑ p ∈ Finset.univ.erase pc,
        coeffB p • bernsteinOnTriangle T p.1.1 p.1.2.1 p.1.2.2 =
        ∑ q ∈ S₀, w q • ctBasisOnTriangle T q := by
      refine Finset.sum_bij (fun p hp ↦ ⟨ctEmbedTriple p.1, by
          have hne : p.1 ≠ (r + 1, r + 1, r + 1) := fun h ↦
            (Finset.mem_erase.mp hp).1 (Subtype.ext h)
          rw [ctBasisIndices_def, Finset.mem_union]
          exact Or.inl (Finset.mem_map.mpr ⟨p.1, Finset.mem_erase.mpr ⟨hne, p.2⟩, rfl⟩)⟩)
        (fun p _ ↦ by simp [S₀])
        (fun p₁ _ p₂ _ h ↦ Subtype.ext (ctEmbedTriple.injective (congrArg Subtype.val h)))
        (fun q hq ↦ ?_)
        (fun p hp ↦ ?_)
      · rcases q with ⟨⟨i, j, k, ℓ⟩, hqm⟩
        have hℓ0 : ℓ = 0 := (Finset.mem_filter.mp hq).2
        subst hℓ0
        rw [ctBasisIndices_def, Finset.mem_union] at hqm
        rcases hqm with hm0 | hm1
        · obtain ⟨p', hp', heq⟩ := Finset.mem_map.mp hm0
          have heq' := heq; simp only [ctEmbedTriple_apply, Prod.mk.injEq] at heq'
          rcases heq' with ⟨rfl, rfl, rfl, -⟩
          refine ⟨⟨p', Finset.mem_of_mem_erase hp'⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hp').1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1
          rcases hm1 with ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ <;>
            exact absurd h1 (by decide)
      · have hne : p.1 ≠ (r + 1, r + 1, r + 1) := fun h ↦
          (Finset.mem_erase.mp hp).1 (Subtype.ext h)
        simp only [coeffB, hne, ↓reduceDIte, ctBasisOnTriangle_def, ctEmbedTriple_apply,
          ctSplineOnTriangle_bernstein T p.2]
    rw [hpc_val, herase_eq, add_comm, hw]
  have hB_zero := Fintype.linearIndependent_iff.mp (linearIndependent_bernsteinOnTriangle T (3 * r))
    coeffB hB_sum
  have hw_q1 : w q₁ = 0 := by
    have hc := hB_zero ⟨(r + 1, r + 1, r + 1), hbt_c⟩
    simp only [coeffB, ↓reduceDIte] at hc
    linarith
  intro q
  by_cases hq0 : q ∈ S₀
  · rcases q with ⟨⟨i, j, k, ℓ⟩, hqm⟩
    have hℓ0 : ℓ = 0 := (Finset.mem_filter.mp hq0).2
    subst hℓ0
    rw [ctBasisIndices_def, Finset.mem_union] at hqm
    rcases hqm with hm0 | hm1
    · obtain ⟨p, hp, heq⟩ := Finset.mem_map.mp hm0
      have heq' := heq; simp only [ctEmbedTriple_apply, Prod.mk.injEq] at heq'
      rcases heq' with ⟨rfl, rfl, rfl, -⟩
      have hne : p ≠ (r + 1, r + 1, r + 1) := (Finset.mem_erase.mp hp).1
      have hc := hB_zero ⟨p, Finset.mem_of_mem_erase hp⟩
      simpa [coeffB, hne] using hc
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1
      rcases hm1 with ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ <;> exact absurd h1 (by decide)
  · have hq1_mem : q ∈ S₁ := by
      have hu : q ∈ S₀ ∪ S₁ := huniv ▸ Finset.mem_univ q
      exact (Finset.mem_union.mp hu).resolve_left hq0
    rw [hS₁_eq] at hq1_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_mem
    rcases hq1_mem with rfl | rfl | rfl
    · exact hw_q1
    · linarith [hw_q1, hw12]
    · linarith [hw_q1, hw12, hw23]

/-- `ctBasisOnTriangle T` is injective on `ctBasisIndices r` (`r ≥ 1`). -/
theorem ctBasisOnTriangle_injective (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (ctBasisOnTriangle T (r := r)) :=
  (linearIndependent_ctBasisOnTriangle T hr).injective

/-- **Proposition 3.3**: bundled `Module.Basis` of
`ctSplineSpace T (2 * r - 1) (3 * r)` (`r ≥ 1`) formed by the normalized Clough--Tocher simplex
splines indexed by `ctBasisIndices r`. -/
noncomputable def ctSplineBasis (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    Module.Basis (ctBasisIndices r) ℝ (ctSplineSpace T (2 * r - 1) (3 * r)) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (Set.codRestrict (ctBasisOnTriangle T (r := r)) (ctSplineSpace T (2 * r - 1) (3 * r))
      (ctBasisOnTriangle_mem_ctSplineSpace T hr))
    ((linearIndependent_ctBasisOnTriangle T hr).codRestrict
      (ctSplineSpace T (2 * r - 1) (3 * r)) (ctBasisOnTriangle_mem_ctSplineSpace T hr))
    (by rw [Fintype.card_coe, card_ctBasisIndices hr, finrank_ctSplineSpace_maxSmooth T hr,
          finrank_polyOnTriangle])

/-- The Clough--Tocher basis splines span `ctSplineSpace T (2 * r - 1) (3 * r)` (`r ≥ 1`). -/
theorem span_ctBasisOnTriangle_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    Submodule.span ℝ (Set.range (ctBasisOnTriangle T (r := r))) =
      ctSplineSpace T (2 * r - 1) (3 * r) := by
  refine le_antisymm
    (Submodule.span_le.mpr <| by
      rintro _ ⟨q, rfl⟩; exact ctBasisOnTriangle_mem_ctSplineSpace T hr q)
    fun s hs ↦ ?_
  have hmem := (ctSplineBasis T hr).mem_span ⟨s, hs⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  have hval := congrArg Subtype.val hc
  simpa [ctSplineBasis, Submodule.coe_sum, Submodule.coe_smul] using hval

/-- Finite set $\mathcal{B}_r^{\mathrm{CT}}$ of normalized Clough--Tocher
simplex splines on `T.closedSimplex`. -/
noncomputable def ctBasisSet (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (r : ℕ) :
    Finset (T.closedSimplex → ℝ) := by
  classical
  exact Finset.univ.image (ctBasisOnTriangle T (r := r))

/-- Set-level basis properties of `ctBasisSet T r`: exact cardinality
`(3 * r + 2).choose 2 + 2`, linear independence, and span equal to
`ctSplineSpace T (2 * r - 1) (3 * r)`. -/
theorem ctBasisSet_isBasis (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (hr : 1 ≤ r) :
    (ctBasisSet T r).card = (3 * r + 2).choose 2 + 2 ∧
    LinearIndependent ℝ (Subtype.val : ↥(ctBasisSet T r : Set (T.closedSimplex → ℝ)) →
      T.closedSimplex → ℝ) ∧
    Submodule.span ℝ (ctBasisSet T r : Set (T.closedSimplex → ℝ)) =
      ctSplineSpace T (2 * r - 1) (3 * r) := by
  classical
  have hcoe : (ctBasisSet T r : Set (T.closedSimplex → ℝ)) =
      Set.range (ctBasisOnTriangle T (r := r)) := by
    simp [ctBasisSet]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ctBasisSet]
    rw [Finset.card_image_of_injective _ (ctBasisOnTriangle_injective T hr),
      Finset.card_univ, Fintype.card_coe, card_ctBasisIndices hr]
  · rw [hcoe]
    let e := Equiv.ofInjective _ (ctBasisOnTriangle_injective T hr)
    have hcomp : ctBasisOnTriangle T (r := r) ∘ e.symm = Subtype.val :=
      funext fun x ↦ congrArg Subtype.val (e.apply_symm_apply x)
    exact hcomp ▸ (linearIndependent_ctBasisOnTriangle T hr).comp e.symm e.symm.injective
  · rw [hcoe]
    exact span_ctBasisOnTriangle_eq T hr

end CloughTocherBasis

/-! ### 3. Symmetric Quadrature Exactness and Hammer--Stroud Sharpness -/

section CloughTocherQuadrature

/-- **Theorem 3.4 (`\label{thm:CT-quad}` — general $\mathfrak{S}_3$-symmetric quadrature rules)**:
for every integer `r ≥ 1`, any $\mathfrak{S}_3$-symmetric quadrature rule `Q` on `T` that is exact
on `SimplexSpline.polyFun2 (3 * r)` remains exact on `ctSplineFunSet T (2 * r - 1) (3 * r)`. -/
theorem isExactOn_ctSplineFunSet_of_isSymmetric
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {r : ℕ} (hr : 1 ≤ r)
    (Q : Quadrature.TriangleQuadRule T) (hsym : Q.IsSymmetric)
    (hex : Q.IsExactOn (SimplexSpline.polyFun2 (3 * r) : Set (EuclideanSpace ℝ (Fin 2) → ℝ))) :
    Q.IsExactOn (ctSplineFunSet T (2 * r - 1) (3 * r)) := by
  rw [ctSplineFunSet_def]
  refine isExactOn_splineFunSet_of_basis Q (ctBasisOnTriangle T (r := r))
    (fun q ↦ by rw [← ctSplineSpace_def]; exact ctBasisOnTriangle_mem_ctSplineSpace T hr q)
    (by rw [← ctSplineSpace_def, span_ctBasisOnTriangle_eq T hr])
    fun q ↦ ?_
  have hbern_exact : ∀ {i j k : ℕ}, (i, j, k) ∈ bernsteinTriples (3 * r) →
      Q.eval (ctSplineFun T i j k 0) =
        ∫ x in T.closedSimplex, ctSplineFun T i j k 0 x := fun {i j k} hbt ↦ by
    rw [ctSplineFun_def, ctSplineOnTriangle_bernstein T hbt, bernsteinOnTriangle_def,
      quad_eval_extendZero_restrict, setIntegral_extendZero_restrict]
    exact hex _ (bernsteinFun_mem_polyFun2 T hbt)
  have hbt_c : (r + 1, r + 1, r + 1) ∈ bernsteinTriples (3 * r) :=
    mem_bernsteinTriples_iff.mpr
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  have hsw01 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 2 := by decide
  have hsw02 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  have hQ_eq1 : Q.eval (ctSplineFun T (r + 1) r (r + 1) 1) =
      Q.eval (ctSplineFun T r (r + 1) (r + 1) 1) := by
    have hp : permOnTriangle T (Equiv.swap 0 1) (ctSplineOnTriangle T r (r + 1) (r + 1) 1) =
        ctSplineOnTriangle T (r + 1) r (r + 1) 1 := by
      have h := permOnTriangle_ctSplineOnTriangle T (Equiv.swap 0 1) ![r, r + 1, r + 1]
        (ℓ := 1) (d := 3 * r) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      simpa [hsw01.1, hsw01.2.1, hsw01.2.2] using h
    rw [ctSplineFun_def, ← hp, extendZeroLinear_permOnTriangle,
      (Q.isSymmetric_iff).mp hsym (Equiv.swap 0 1), ← ctSplineFun_def]
  have hQ_eq2 : Q.eval (ctSplineFun T (r + 1) (r + 1) r 1) =
      Q.eval (ctSplineFun T r (r + 1) (r + 1) 1) := by
    have hp : permOnTriangle T (Equiv.swap 0 2) (ctSplineOnTriangle T r (r + 1) (r + 1) 1) =
        ctSplineOnTriangle T (r + 1) (r + 1) r 1 := by
      have h := permOnTriangle_ctSplineOnTriangle T (Equiv.swap 0 2) ![r, r + 1, r + 1]
        (ℓ := 1) (d := 3 * r) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      simpa [hsw02.1, hsw02.2.1, hsw02.2.2] using h
    rw [ctSplineFun_def, ← hp, extendZeroLinear_permOnTriangle,
      (Q.isSymmetric_iff).mp hsym (Equiv.swap 0 2), ← ctSplineFun_def]
  have hQ_cen : Q.eval (ctSplineFun T r (r + 1) (r + 1) 1) =
      triAreaOf T / ((3 * r + 2).choose 2 : ℝ) := by
    have hcen := congrArg (fun s ↦ Q.eval (extendZeroLinear T s))
      (ctSplineOnTriangle_bernstein_central T hr)
    simp only [map_smul, map_add, ← ctSplineFun_def, Q.eval_smul, Q.eval_add, hQ_eq1, hQ_eq2]
      at hcen
    have hB : Q.eval (ctSplineFun T (r + 1) (r + 1) (r + 1) 0) =
        triAreaOf T / ((3 * r + 2).choose 2 : ℝ) := by
      rw [hbern_exact hbt_c, ctSplineFun_def, ctSplineOnTriangle_bernstein T hbt_c,
        bernsteinOnTriangle_def, setIntegral_extendZero_restrict, setIntegral_bernsteinFun T hbt_c]
    linarith
  obtain ⟨hi0, hi1, hi2⟩ := setIntegral_ctCentralSplines T hr
  rcases q with ⟨⟨i, j, k, ℓ⟩, hq⟩
  rw [ctBasisOnTriangle_def]; dsimp only; rw [← ctSplineFun_def]
  rw [ctBasisIndices_def, Finset.mem_union] at hq
  rcases hq with hq0 | hq1
  · obtain ⟨⟨a, b, c⟩, habc, heq⟩ := Finset.mem_map.mp hq0
    simp only [ctEmbedTriple_apply, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    exact hbern_exact (Finset.mem_of_mem_erase habc)
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq1
    rcases hq1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [hQ_cen, hi0]
    · rw [hQ_eq1, hQ_cen, hi1]
    · rw [hQ_eq2, hQ_cen, hi2]

/-- **Theorem 3.4 (`\label{thm:CT-quad}` — orbit-decomposed rules $\mathcal{Q}_{[n_0, n_1, n_2],
\mathbb{P}_{3r}}$)**: for every integer `r ≥ 1`, any symmetric orbit quadrature rule `S` of type
`[n₀, n₁, n₂]` exact on `SimplexSpline.polyFun2 (3 * r)` is exact on
`ctSplineFunSet T (2 * r - 1) (3 * r)`. -/
theorem symOrbitQuadRule_isExactOn_ctSplineFunSet
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {r n₀ n₁ n₂ : ℕ} (hr : 1 ≤ r)
    (S : Quadrature.SymOrbitQuadRule T n₀ n₁ n₂)
    (hex : S.toTriangleQuadRule.IsExactOn
      (SimplexSpline.polyFun2 (3 * r) : Set (EuclideanSpace ℝ (Fin 2) → ℝ))) :
    S.toTriangleQuadRule.IsExactOn (ctSplineFunSet T (2 * r - 1) (3 * r)) :=
  isExactOn_ctSplineFunSet_of_isSymmetric T hr S.toTriangleQuadRule
    S.toTriangleQuadRule_isSymmetric hex

/-- **Example 3.5 (`\label{eq:HS-cubic}`, lines 633--639)**: the 4-node Hammer--Stroud cubic rule
$\mathcal{Q}_{\mathbb{P}_3}^{\mathrm{HS}}$ of type $[1, 1, 0]$ is exact on the $C^1$ cubic
Clough--Tocher spline space $\mathbb{S}^1_3(\Delta_{\mathrm{CT}})$. -/
theorem hammerStroudCubic_isExactOn_ctSplineFunSet
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (Quadrature.hammerStroudCubic T).toTriangleQuadRule.IsExactOn (ctSplineFunSet T 1 3) :=
  symOrbitQuadRule_isExactOn_ctSplineFunSet T (r := 1) le_rfl (Quadrature.hammerStroudCubic T)
    (Quadrature.hammerStroudCubic_isExactOn_polyFun2 T)

/-- **Remark 3.6 (lines 641--646) — properties of $\mathcal{N}(3, 2, 0, 1)$**:
it belongs to $\mathbb{S}^0_3(\Delta_{\mathrm{CT}})$, is globally non-negative on $\mathbb{R}^2$,
evaluates to `0` under `Quadrature.hammerStroudCubic T`, and has strictly positive integral
$|T| / 10$ over `T.closedSimplex`. -/
theorem ctSharpnessSpline_properties (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ctSplineFun T 3 2 0 1 ∈ ctSplineFunSet T 0 3 ∧
    (∀ x, 0 ≤ ctSplineFun T 3 2 0 1 x) ∧
    (Quadrature.hammerStroudCubic T).eval (ctSplineFun T 3 2 0 1) = 0 ∧
    (∫ x in T.closedSimplex, ctSplineFun T 3 2 0 1 x) = triAreaOf T / 10 := by
  obtain ⟨hmem, hev⟩ := ctSplineOnTriangle_mem_ctSplineSpace T (i := 3) (j := 2) (k := 0) (ℓ := 1)
    (ρ := 0) (d := 3) (by omega) (by omega) (by omega) (by omega)
  have hfun_mem : ctSplineFun T 3 2 0 1 ∈ ctSplineFunSet T 0 3 := by
    rw [ctSplineFunSet_def, mem_splineFunSet_iff, ctSplineFun_def,
      restrictTriangle_extendZeroLinear, ← ctSplineSpace_def]
    exact hmem
  have hbt321 : (3, 2, 1) ∈ bernsteinTriples 3 :=
    mem_bernsteinTriples_iff.mpr ⟨by decide, by decide, by decide, by decide⟩
  have hp0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      SimplexSpline.polyEval2 (ctPiecePoly T 3 2 0 1 0).1 x =
        3 * bernsteinFun (cloughTocherSplit T 0) 3 2 1 x := by
    classical
    obtain ⟨ci, cj, _, cℓ, _⟩ := card_filter_ctKnots T (i := 3) (j := 2) (k := 0) (ℓ := 1)
      (by omega)
    obtain ⟨Q, hQ, hQev⟩ := SimplexSpline.mem_polyFun2_iff.mp
      (Submodule.smul_mem _ (3 : ℝ) (bernsteinFun_mem_polyFun2 (cloughTocherSplit T 0) hbt321))
    have hPQ : (ctPiecePoly T 3 2 0 1 0).1 = Q := by
      refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
        (isOpen_openSimplex_triangle (cloughTocherSplit T 0))
        (openSimplex_nonempty_triangle (cloughTocherSplit T 0)) fun y hy ↦ ?_
      have e1 := ctPiecePoly_eval T (i := 3) (j := 2) (k := 0) (ℓ := 1) (by omega) 0 hy
      have e2 := normAreaSpline_vertexKnots_eq_bernsteinFun T (cloughTocherSplit T 0)
        hbt321 (ctKnots T 3 2 0 1)
        (by rw [cloughTocherSplit_points_zero]; exact ci)
        (by rw [cloughTocherSplit_points_one]; exact cj)
        (by rw [cloughTocherSplit_points_two]; exact cℓ) hy
      rw [triAreaOf_cloughTocherSplit, div_div_eq_mul_div,
        mul_div_cancel_left₀ _ (triAreaOf_pos T).ne'] at e2
      have hQy := congrFun hQev y
      simp only [Pi.smul_apply, smul_eq_mul] at hQy
      rw [map_sub, Pi.sub_apply, ← e1, ctRawSpline_def, e2, ← hQy, sub_self]
    intro x
    rw [hPQ]
    exact congrFun hQev x
  have hp_other : ∀ m : Fin 3, m ≠ 0 → (ctPiecePoly T 3 2 0 1 m).1 = 0 := fun m hm0 ↦ by
    refine sub_eq_zero.mp <| SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (isOpen_openSimplex_triangle (cloughTocherSplit T m))
      (openSimplex_nonempty_triangle (cloughTocherSplit T m)) fun y hy ↦ ?_
    have e1 := ctPiecePoly_eval T (i := 3) (j := 2) (k := 0) (ℓ := 1) (by omega) m hy
    have hz : ctRawSpline T 3 2 0 1 y = 0 := by
      rw [ctRawSpline_def]
      refine normAreaSpline_eq_zero_of_range_subset_closedSimplex T (cloughTocherSplit T 0) ?_
        (notMem_closedSimplex_of_mem_openSimplex_of_disjoint
          (SimplexSpline.openSimplex_disjoint_of_ne
            (isConformalTriangulation_cloughTocherSplit T) hm0) hy)
      rintro _ ⟨s, rfl⟩
      rw [ctKnots_def]
      split_ifs with h1 h2
      · simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 0
      · simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 1
      · simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 2
    rw [map_sub, Pi.sub_apply, map_zero, Pi.zero_apply, ← e1, hz, sub_self]
  have hp1 : (ctPiecePoly T 3 2 0 1 1).1 = 0 := hp_other 1 (by decide)
  have hp2 : (ctPiecePoly T 3 2 0 1 2).1 = 0 := hp_other 2 (by decide)
  have hnonneg : ∀ x, 0 ≤ ctSplineFun T 3 2 0 1 x := fun x ↦ by
    by_cases hxT : x ∈ T.closedSimplex
    · rw [ctSplineFun_def, extendZeroLinear_apply_of_mem T _ hxT]
      have hx' := hxT
      rw [← triDomain_cloughTocherSplit T, SimplexSpline.mem_triDomain_iff] at hx'
      obtain ⟨m, hm⟩ := hx'
      rw [show (⟨x, hxT⟩ : T.closedSimplex) = ⟨x, cloughTocherSplit_subset_closedSimplex T m hm⟩
        from rfl, hev m x hm]
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm ⊢
      · rw [hp0, bernsteinFun_apply]
        have hb := (mem_closedSimplex_iff_baryCoord_nonneg (cloughTocherSplit T 0)).mp hm
        exact mul_nonneg (by norm_num)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num [Nat.factorial])
            (pow_nonneg (hb 0) _)) (pow_nonneg (hb 1) _)) (pow_nonneg (hb 2) _))
      · rw [hp1, map_zero, Pi.zero_apply]
      · rw [hp2, map_zero, Pi.zero_apply]
    · rw [ctSplineFun_def, extendZeroLinear_apply_of_notMem T _ hxT]
  have hHS : (Quadrature.hammerStroudCubic T).eval (ctSplineFun T 3 2 0 1) = 0 := by
    rw [Quadrature.hammerStroudCubic_eval]
    have hval_c : ctSplineFun T 3 2 0 1 (Quadrature.type0Point T) = 0 := by
      have hc0 : Quadrature.type0Point T ∈ (cloughTocherSplit T 0).closedSimplex := by
        simpa using (cloughTocherSplit T 0).point_mem_closedSimplex 2
      have hcT := cloughTocherSplit_subset_closedSimplex T 0 hc0
      rw [ctSplineFun_def, extendZeroLinear_apply_of_mem T _ hcT, hev 0 _ hc0, hp0,
        bernsteinFun_apply, (baryCoord_cloughTocherSplit T 0 _).1, baryCoord_type0Point,
        baryCoord_type0Point]
      norm_num
    have hval_1 : ctSplineFun T 3 2 0 1 (Quadrature.triPoint T ![1 / 5, 1 / 5, 3 / 5]) = 0 := by
      let y := Quadrature.triPoint T ![1 / 5, 1 / 5, 3 / 5]
      have hw : ∑ j : Fin 3, (![1 / 5, 1 / 5, (3 / 5 : ℝ)] j) = 1 := by
        norm_num [Fin.sum_univ_three]
      have hy1 : y ∈ (cloughTocherSplit T 1).closedSimplex := by
        rw [mem_cloughTocherSplit_closedSimplex_iff]
        simp only [y, Fin.isValue, Fin.reduceAdd, baryCoord_triPoint T hw]; norm_num
      rw [ctSplineFun_def,
        extendZeroLinear_apply_of_mem T _ (cloughTocherSplit_subset_closedSimplex T 1 hy1),
        hev 1 y hy1, hp1, map_zero, Pi.zero_apply]
    have hval_2 : ctSplineFun T 3 2 0 1 (Quadrature.triPoint T ![1 / 5, 3 / 5, 1 / 5]) = 0 := by
      let y := Quadrature.triPoint T ![1 / 5, 3 / 5, 1 / 5]
      have hw : ∑ j : Fin 3, (![1 / 5, 3 / 5, (1 / 5 : ℝ)] j) = 1 := by
        norm_num [Fin.sum_univ_three]
      have hy0 : y ∈ (cloughTocherSplit T 0).closedSimplex := by
        rw [mem_cloughTocherSplit_closedSimplex_iff]
        simp only [y, Fin.isValue, Fin.reduceAdd, baryCoord_triPoint T hw]; norm_num
      rw [ctSplineFun_def,
        extendZeroLinear_apply_of_mem T _ (cloughTocherSplit_subset_closedSimplex T 0 hy0),
        hev 0 y hy0, hp0, bernsteinFun_apply, (baryCoord_cloughTocherSplit T 0 y).1]
      simp only [y, Fin.isValue, Fin.reduceAdd, baryCoord_triPoint T hw]; norm_num
    have hval_3 : ctSplineFun T 3 2 0 1 (Quadrature.triPoint T ![3 / 5, 1 / 5, 1 / 5]) = 0 := by
      let y := Quadrature.triPoint T ![3 / 5, 1 / 5, 1 / 5]
      have hw : ∑ j : Fin 3, (![3 / 5, 1 / 5, (1 / 5 : ℝ)] j) = 1 := by
        norm_num [Fin.sum_univ_three]
      have hy0 : y ∈ (cloughTocherSplit T 0).closedSimplex := by
        rw [mem_cloughTocherSplit_closedSimplex_iff]
        simp only [y, Fin.isValue, Fin.reduceAdd, baryCoord_triPoint T hw]; norm_num
      rw [ctSplineFun_def,
        extendZeroLinear_apply_of_mem T _ (cloughTocherSplit_subset_closedSimplex T 0 hy0),
        hev 0 y hy0, hp0, bernsteinFun_apply, (baryCoord_cloughTocherSplit T 0 y).2.1]
      simp only [y, Fin.isValue, Fin.reduceAdd, baryCoord_triPoint T hw]; norm_num
    rw [hval_c, hval_1, hval_2, hval_3]
    ring
  have hint : (∫ x in T.closedSimplex, ctSplineFun T 3 2 0 1 x) = triAreaOf T / 10 := by
    have hint_on : IntegrableOn (ctSplineFun T 3 2 0 1) T.closedSimplex := by
      rw [ctSplineFun_def]
      rw [ctSplineSpace_def] at hmem
      exact integrableOn_extendZero_of_mem_splineSpace hmem
    rw [setIntegral_conformal_sum T (isConformalTriangulation_cloughTocherSplit T)
      (triDomain_cloughTocherSplit T) hint_on, Fin.sum_univ_three]
    have hi0 : (∫ x in (cloughTocherSplit T 0).closedSimplex, ctSplineFun T 3 2 0 1 x) =
        triAreaOf T / 10 := by
      have hcongr : ∀ x ∈ (cloughTocherSplit T 0).closedSimplex,
          ctSplineFun T 3 2 0 1 x = 3 * bernsteinFun (cloughTocherSplit T 0) 3 2 1 x :=
        fun x hx ↦ by
          rw [ctSplineFun_def,
            extendZeroLinear_apply_of_mem T _ (cloughTocherSplit_subset_closedSimplex T 0 hx),
            hev 0 x hx, hp0]
      rw [MeasureTheory.setIntegral_congr_fun (cloughTocherSplit T 0).measurableSet_closedSimplex
        hcongr, integral_const_mul,
        setIntegral_bernsteinFun (cloughTocherSplit T 0) hbt321,
        triAreaOf_cloughTocherSplit, show Nat.choose (3 + 2) 2 = 10 by decide]
      push_cast; ring
    have hi_other : ∀ m : Fin 3, m ≠ 0 →
        (∫ x in (cloughTocherSplit T m).closedSimplex, ctSplineFun T 3 2 0 1 x) = 0 :=
      fun m hm0 ↦ by
        have hcongr : ∀ x ∈ (cloughTocherSplit T m).closedSimplex, ctSplineFun T 3 2 0 1 x = 0 :=
          fun x hx ↦ by
            rw [ctSplineFun_def,
              extendZeroLinear_apply_of_mem T _ (cloughTocherSplit_subset_closedSimplex T m hx),
              hev m x hx, hp_other m hm0, map_zero, Pi.zero_apply]
        rw [MeasureTheory.setIntegral_congr_fun (cloughTocherSplit T m).measurableSet_closedSimplex
          hcongr, MeasureTheory.integral_zero]
    rw [hi0, hi_other 1 (by decide), hi_other 2 (by decide)]; ring
  exact ⟨hfun_mem, hnonneg, hHS, hint⟩

/-- **Remark 3.6 (smoothness sharpness on $\Delta_{\mathrm{CT}}$, line 645)**: the 4-node
Hammer--Stroud cubic rule fails to achieve exactness on $\mathbb{S}^0_3(\Delta_{\mathrm{CT}})$. -/
theorem hammerStroudCubic_not_isExactOn_ctSplineFunSet_zero
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ¬ (Quadrature.hammerStroudCubic T).toTriangleQuadRule.IsExactOn (ctSplineFunSet T 0 3) := by
  intro hex
  obtain ⟨hmem, _, hHS, hint⟩ := ctSharpnessSpline_properties T
  have heq := hex _ hmem
  rw [(Quadrature.hammerStroudCubic T).toTriangleQuadRule_eval, hHS, hint] at heq
  linarith [triAreaOf_pos T]

end CloughTocherQuadrature

end Papers.arxiv_2412_06678
