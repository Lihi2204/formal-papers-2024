module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, "Comparative study on higher order compact
RBF-FD formulas with Gaussian and Multiquadric radial functions", arXiv:2412.10036 (v1),
https://arxiv.org/abs/2412.10036v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_10036.Taylor2D
public import Papers.arxiv_2412_10036.ExpSeries

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_10036.GaussianKernel

/-!
# Section 5 (Orders 2 and 4): 2D-Laplacian Collocation Reduction and Low-Order Formulas

This module formalizes the generic orbit-symmetric 2D Laplacian Gaussian collocation reduction,
standard 2D stencil orbits, and rows 1–2 of Table 3 of Yadav,
Satyanarayana, and Sreedhar (`arXiv:2412.10036v1`):

1. **Generic 2D Laplacian saddle-point reduction**: `fullLap2DSystem_iff_reduced` proves exact
   equivalence between the augmented symmetric $(n_S + n_M + 2) \times (n_S + n_M + 2)$ 2D
   Gaussian collocation system and `mkLap2DMatrix`.
2. **Order 2 RBF-FD formula** (Table 3, row 1): exact `weightsLap2`, `O(t^4)` expansion,
   flat-limit convergence to `1` ($h^2 \alpha_0 \to -4$), `O(h^4)` LTE `lteLap2_isBigO`, and
   `paper_table3_lap2_weights_discrepancy` / `paper_table3_lap2_lte_discrepancy`.
3. **Order 4 RBF-HFD formula** (Subsection 5.1, Table 3 row 2): exact `weightsLap4`, `O(t^4)`
   expansion matching Table 3 identically, flat-limit convergence to `(1, 1/4, -1/8)`
   ($h^2 \alpha_0 \to -5$), `O(h^6)` LTE `lteLap4_isBigO`, and
   `paper_table3_lap4_rhs_lte_scale_discrepancy`.

## Main declarations

* `Papers.arxiv_2412_10036.mkLap2DMatrix`, `Papers.arxiv_2412_10036.mkLap2DRhs`,
  `Papers.arxiv_2412_10036.fullLap2DSystem_iff_reduced`
* `Papers.arxiv_2412_10036.orbAxis1`, `Papers.arxiv_2412_10036.orbDiag1`,
  `Papers.arxiv_2412_10036.orbAxis2`, `Papers.arxiv_2412_10036.orbEight`
* `Papers.arxiv_2412_10036.weightsLap2`,
  `Papers.arxiv_2412_10036.weightsLap2_spec`,
  `Papers.arxiv_2412_10036.weightsLap2_isBigO`,
  `Papers.arxiv_2412_10036.weightsLap2_flat_limit`,
  `Papers.arxiv_2412_10036.lteLap2_isBigO`,
  `Papers.arxiv_2412_10036.paper_table3_lap2_weights_discrepancy`,
  `Papers.arxiv_2412_10036.paper_table3_lap2_lte_discrepancy`
* `Papers.arxiv_2412_10036.weightsLap4`,
  `Papers.arxiv_2412_10036.weightsLap4_spec`,
  `Papers.arxiv_2412_10036.weightsLap4_isBigO`,
  `Papers.arxiv_2412_10036.weightsLap4_flat_limit`,
  `Papers.arxiv_2412_10036.lteLap4_isBigO`,
  `Papers.arxiv_2412_10036.paper_table3_lap4_rhs_lte_scale_discrepancy`

## Source correspondence

* Section 5, Subsection 5.1 (lines
  565–586), and Table 3 rows 1–2 (lines 683–726) of `main.tex`
  (`arXiv:2412.10036v1`).

## Formalization Notes

* Table 3, Order 2 (lines 688, 693): prints $+115/24$ and $-115/96$ on $\varepsilon^6 h^4$ instead
  of $+7/24$ and $-7/96$; prints $\tau_0 = \frac{h^2}{12}(u^{(4,0)} + u^{(0,4)}) +
  9\varepsilon^2(u^{(2,0)} + u^{(0,2)})$ instead of $+\frac{3}{4}\varepsilon^2 h^2$ (missing
  $h^2$ and wrong factor $9$); right column prints $-\frac{h^2}{12}$ instead of $+\frac{h^2}{12}$.
* Table 3, Order 4 (line 725): right column omits the $-1/8$ factor relative to $\tau_0$ at
  $\varepsilon = 0$.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics Matrix

namespace Papers.arxiv_2412_10036

/-! ### 1. Generic 2D Laplacian Gaussian Collocation System & Saddle-Point Reduction -/

/-- Exact `ExpPoly` entry $\phi(\|d\|_2 h) = e^{-(d_1^2 + d_2^2) t}$ for grid offset
$d \in \mathbb{Z}^2$. -/
def phi2DExp (d : ℤ × ℤ) : ExpPoly :=
  [⟨1, 0, -(d.1 * d.1 + d.2 * d.2)⟩]

/-- Exact `ExpPoly` entry $h^2 \Delta \phi(x - y)|_{x - y = d h} =
(-4 t + 4(d_1^2 + d_2^2) t^2) e^{-(d_1^2 + d_2^2) t}$. -/
def lapPhi2DExp (d : ℤ × ℤ) : ExpPoly :=
  [⟨-4, 1, -(d.1 * d.1 + d.2 * d.2)⟩,
   ⟨4 * (d.1 * d.1 + d.2 * d.2), 2, -(d.1 * d.1 + d.2 * d.2)⟩]

/-- Exact `ExpPoly` entry $h^4 \Delta^2 \phi(x - y)|_{x - y = d h} =
(32 t^2 - 64 r^2 t^3 + 16 r^4 t^4) e^{-r^2 t}$ with $r^2 = d_1^2 + d_2^2$. -/
def bihPhi2DExp (d : ℤ × ℤ) : ExpPoly :=
  let r2 := d.1 * d.1 + d.2 * d.2
  [⟨32, 2, -r2⟩, ⟨-64 * r2, 3, -r2⟩, ⟨16 * r2 * r2, 4, -r2⟩]

private theorem phi2DExp_eval (d : ℤ × ℤ) (ε h : ℝ) :
    (phi2DExp d).eval (ε ^ 2 * h ^ 2) = gaussian2D ε ((d.1 : ℝ) * h, (d.2 : ℝ) * h) (0, 0) := by
  rw [gaussian2D_def]
  dsimp only [phi2DExp]
  simp only [ExpPoly.eval_cons, ExpPoly.eval_nil, ExpTerm.eval_def, sub_zero, pow_zero, mul_one,
    one_mul, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_mul, add_zero]
  congr 1
  ring

private theorem lapPhi2DExp_eval (d : ℤ × ℤ) (ε h : ℝ) :
    (lapPhi2DExp d).eval (ε ^ 2 * h ^ 2) =
      h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0)) ((d.1 : ℝ) * h, (d.2 : ℝ) * h) := by
  rw [laplacian2D_gaussian2D, gaussian2D_def]
  dsimp only [lapPhi2DExp]
  simp only [ExpPoly.eval_cons, ExpPoly.eval_nil, ExpTerm.eval_def, sub_zero,
    Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hexp : Real.exp (-((d.1 : ℝ) * d.1 + d.2 * d.2) * (ε ^ 2 * h ^ 2)) =
      Real.exp (-(ε ^ 2 * ((d.1 * h) ^ 2 + (d.2 * h) ^ 2))) := by
    congr 1; ring
  rw [hexp]
  ring

private theorem bihPhi2DExp_eval (d : ℤ × ℤ) (ε h : ℝ) :
    (bihPhi2DExp d).eval (ε ^ 2 * h ^ 2) =
      h ^ 4 * laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' (0, 0)) p')
        ((d.1 : ℝ) * h, (d.2 : ℝ) * h) := by
  rw [biharmonic2D_gaussian2D, gaussian2D_def]
  dsimp only [bihPhi2DExp]
  simp only [ExpPoly.eval_cons, ExpPoly.eval_nil, ExpTerm.eval_def, sub_zero,
    Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hexp : Real.exp (-((d.1 : ℝ) * d.1 + d.2 * d.2) * (ε ^ 2 * h ^ 2)) =
      Real.exp (-(ε ^ 2 * ((d.1 * h) ^ 2 + (d.2 * h) ^ 2))) := by
    congr 1; ring
  rw [hexp]
  ring

private theorem eval_flatMap {α : Type*} (l : List α) (f : α → ExpPoly) (t : ℝ) :
    ExpPoly.eval (l.flatMap f) t = (l.map fun x ↦ ExpPoly.eval (f x) t).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_cons, ExpPoly.eval_append, ih]

/-- Build the exact $(n_S + n_M) \times (n_S + n_M)$ orbit-reduced 2D Laplacian Gaussian
collocation matrix in dimensionless variable $t = \varepsilon^2 h^2$, eliminating
$\alpha_0 = -\sum_i |S_i| \alpha_i$ and subtracting the center-node equation $(0,0)$. -/
def mkLap2DMatrix {nS nM : ℕ} (sOrbs : Fin nS → List (ℤ × ℤ)) (mOrbs : Fin nM → List (ℤ × ℤ))
    (sReps : Fin nS → ℤ × ℤ) (mReps : Fin nM → ℤ × ℤ) :
    Matrix (Fin (nS + nM)) (Fin (nS + nM)) ExpPoly :=
  Matrix.of fun r c ↦
    Fin.addCases
      (fun rS ↦
        let p := sReps rS
        Fin.addCases
          (fun cS ↦
            let orb := sOrbs cS
            (orb.flatMap fun q ↦ phi2DExp (p.1 - q.1, p.2 - q.2)) ++
            ExpPoly.neg (orb.flatMap fun q ↦ phi2DExp (-q.1, -q.2)) ++
            (phi2DExp p).scale (-(orb.length : ℤ)) ++
            [⟨(orb.length : ℤ), 0, 0⟩])
          (fun cM ↦
            let morb := mOrbs cM
            (morb.flatMap fun q ↦ lapPhi2DExp (p.1 - q.1, p.2 - q.2)) ++
            ExpPoly.neg (morb.flatMap fun q ↦ lapPhi2DExp (-q.1, -q.2))) c)
      (fun rM ↦
        let p := mReps rM
        Fin.addCases
          (fun cS ↦
            let orb := sOrbs cS
            (orb.flatMap fun q ↦ lapPhi2DExp (p.1 - q.1, p.2 - q.2)) ++
            (lapPhi2DExp p).scale (-(orb.length : ℤ)))
          (fun cM ↦
            let morb := mOrbs cM
            morb.flatMap fun q ↦ bihPhi2DExp (p.1 - q.1, p.2 - q.2)) c) r

/-- Build the exact right-hand side vector for `mkLap2DMatrix`. -/
def mkLap2DRhs {nS nM : ℕ} (sReps : Fin nS → ℤ × ℤ) (mReps : Fin nM → ℤ × ℤ) :
    Fin (nS + nM) → ExpPoly :=
  Fin.addCases (motive := fun _ ↦ ExpPoly)
    (fun rS ↦ lapPhi2DExp (sReps rS) ++ (lapPhi2DExp (0, 0)).neg)
    (fun rM ↦ bihPhi2DExp (mReps rM))



/-- **Generic equivalence between the orbit-symmetric 2D Laplacian RBF-HFD saddle-point
system** (in unknowns `(α, α₀, β, γ)` with center equation `(0,0)`, orbit representative
equations `sReps`, Hermite Laplacian equations `mReps`, and constant exactness
`α₀ + ∑ |Sⱼ| αⱼ = 0`) **and the reduced dimensionless system** `mkLap2DMatrix`. -/
theorem fullLap2DSystem_iff_reduced {nS nM : ℕ}
    (sOrbs : Fin nS → List (ℤ × ℤ)) (mOrbs : Fin nM → List (ℤ × ℤ))
    (sReps : Fin nS → ℤ × ℤ) (mReps : Fin nM → ℤ × ℤ)
    {ε h : ℝ} (hh : h ≠ 0) (α : Fin nS → ℝ) (α₀ : ℝ) (β : Fin nM → ℝ) (γ : ℝ) :
    ((α₀ + ∑ j, ((sOrbs j).length : ℝ) * α j = 0) ∧
      (α₀ + ∑ j, ((sOrbs j).map fun q ↦
          gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum * α j +
        ∑ k, ((mOrbs k).map fun q ↦
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum * β k + γ =
        laplacian2D (fun p ↦ gaussian2D ε p (0, 0)) (0, 0)) ∧
      (∀ i : Fin nS,
        gaussian2D ε ((sReps i).1 * h, (sReps i).2 * h) (0, 0) * α₀ +
          ∑ j, ((sOrbs j).map fun q ↦
            gaussian2D ε (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
              ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h) (0, 0)).sum * α j +
          ∑ k, ((mOrbs k).map fun q ↦
            laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * β k + γ =
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((sReps i).1 : ℝ) * h, ((sReps i).2 : ℝ) * h)) ∧
      (∀ r : Fin nM,
        laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((mReps r).1 : ℝ) * h, ((mReps r).2 : ℝ) * h) * α₀ +
          ∑ j, ((sOrbs j).map fun q ↦
            laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * α j +
          ∑ k, ((mOrbs k).map fun q ↦
            laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' (0, 0)) p')
              (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * β k =
          laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' (0, 0)) p')
            (((mReps r).1 : ℝ) * h, ((mReps r).2 : ℝ) * h))) ↔
      (α₀ = -∑ j, ((sOrbs j).length : ℝ) * α j ∧
       γ = laplacian2D (fun p ↦ gaussian2D ε p (0, 0)) (0, 0) - α₀ -
         ∑ j, ((sOrbs j).map fun q ↦
           gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum * α j -
         ∑ k, ((mOrbs k).map fun q ↦
           laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
             ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum * β k ∧
       evalMatrix (mkLap2DMatrix sOrbs mOrbs sReps mReps) (ε ^ 2 * h ^ 2) *ᵥ
           Fin.addCases (fun j ↦ h ^ 2 * α j) β =
         evalVec (mkLap2DRhs sReps mReps) (ε ^ 2 * h ^ 2)) := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hh4 : h ^ 4 ≠ 0 := pow_ne_zero 4 hh
  have hrowS_eq : ∀ i : Fin nS,
      (evalMatrix (mkLap2DMatrix sOrbs mOrbs sReps mReps) (ε ^ 2 * h ^ 2) *ᵥ
          Fin.addCases (fun j ↦ h ^ 2 * α j) β) (Fin.castAdd nM i) =
        evalVec (mkLap2DRhs sReps mReps) (ε ^ 2 * h ^ 2) (Fin.castAdd nM i) ↔
      h ^ 2 * ((gaussian2D ε ((sReps i).1 * h, (sReps i).2 * h) (0, 0) *
          (-∑ j, ((sOrbs j).length : ℝ) * α j) +
          ∑ j, ((sOrbs j).map fun q ↦
            gaussian2D ε (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
              ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h) (0, 0)).sum * α j +
          ∑ k, ((mOrbs k).map fun q ↦
            laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * β k) -
        (-∑ j, ((sOrbs j).length : ℝ) * α j +
          ∑ j, ((sOrbs j).map fun q ↦
            gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum * α j +
          ∑ k, ((mOrbs k).map fun q ↦
            laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum * β k)) =
      h ^ 2 * (laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
          (((sReps i).1 : ℝ) * h, ((sReps i).2 : ℝ) * h) -
        laplacian2D (fun p ↦ gaussian2D ε p (0, 0)) (0, 0)) := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp only [evalMatrix_apply, evalVec_apply, mkLap2DMatrix, mkLap2DRhs, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right]
    simp only [ExpPoly.eval_append, ExpPoly.eval_neg, ExpPoly.eval_scale, ExpPoly.eval_cons,
      ExpPoly.eval_nil, ExpTerm.eval_def, eval_flatMap, phi2DExp_eval, lapPhi2DExp_eval]
    simp only [pow_zero, mul_one, zero_mul, Real.exp_zero, Int.cast_zero, Int.cast_neg,
      Int.cast_natCast, add_zero]
    have hs1 : ∀ j : Fin nS,
        ((sOrbs j).map fun q ↦
          gaussian2D ε (((sReps i).1 - q.1 : ℤ) * h, ((sReps i).2 - q.2 : ℤ) * h) (0, 0)).sum =
        ((sOrbs j).map fun q ↦
          gaussian2D ε (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
            ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h) (0, 0)).sum := by
      intro j; congr 1; ext q; simp only [Int.cast_sub, sub_mul]
    have hs2 : ∀ j : Fin nS,
        ((sOrbs j).map fun q ↦
          gaussian2D ε (-(q.1 : ℝ) * h, -(q.2 : ℝ) * h) (0, 0)).sum =
        ((sOrbs j).map fun q ↦
          gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum := by
      intro j; congr 1; ext q; simp only [neg_mul, zero_sub]
    have hm1 : ∀ k : Fin nM,
        ((mOrbs k).map fun q ↦ h ^ 2 *
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((sReps i).1 - q.1 : ℤ) * h, ((sReps i).2 - q.2 : ℤ) * h)).sum =
        h ^ 2 * ((mOrbs k).map fun q ↦
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
             ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h)).sum := by
      intro k
      rw [← List.sum_map_mul_left]
      congr 1; ext q; simp only [Int.cast_sub, sub_mul]
    have hm2 : ∀ k : Fin nM,
        ((mOrbs k).map fun q ↦ h ^ 2 *
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (-(q.1 : ℝ) * h, -(q.2 : ℝ) * h)).sum =
        h ^ 2 * ((mOrbs k).map fun q ↦
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum := by
      intro k
      rw [← List.sum_map_mul_left]
      congr 1; ext q; simp only [neg_mul, zero_sub]
    have hcongr_lhs :
        (∑ x : Fin nS,
          (((sOrbs x).map fun q ↦
              gaussian2D ε (((sReps i).1 - q.1 : ℤ) * h, ((sReps i).2 - q.2 : ℤ) * h) (0, 0)).sum +
            -((sOrbs x).map fun q ↦
              gaussian2D ε (-(q.1 : ℝ) * h, -(q.2 : ℝ) * h) (0, 0)).sum +
            -(↑(sOrbs x).length) * gaussian2D ε ((sReps i).1 * h, (sReps i).2 * h) (0, 0) +
            ↑(sOrbs x).length) * (h ^ 2 * α x)) +
        (∑ x : Fin nM,
          (((mOrbs x).map fun q ↦ h ^ 2 *
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                (((sReps i).1 - q.1 : ℤ) * h, ((sReps i).2 - q.2 : ℤ) * h)).sum +
            -((mOrbs x).map fun q ↦ h ^ 2 *
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                (-(q.1 : ℝ) * h, -(q.2 : ℝ) * h)).sum) * β x) =
        (∑ x : Fin nS,
          (((sOrbs x).map fun q ↦
              gaussian2D ε (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h) (0, 0)).sum +
            -((sOrbs x).map fun q ↦
              gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum +
            -(↑(sOrbs x).length) * gaussian2D ε ((sReps i).1 * h, (sReps i).2 * h) (0, 0) +
            ↑(sOrbs x).length) * (h ^ 2 * α x)) +
        (∑ x : Fin nM,
          (h ^ 2 * ((mOrbs x).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                  ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h)).sum +
            -(h ^ 2 * ((mOrbs x).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum)) * β x) := by
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · rw [hs1 j, hs2 j]
      · rw [hm1 j, hm2 j]
    rw [hcongr_lhs]
    have hnormL :
        (∑ x : Fin nS,
          (((sOrbs x).map fun q ↦
              gaussian2D ε (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h) (0, 0)).sum +
            -((sOrbs x).map fun q ↦
              gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum +
            -(↑(sOrbs x).length) * gaussian2D ε ((sReps i).1 * h, (sReps i).2 * h) (0, 0) +
            ↑(sOrbs x).length) * (h ^ 2 * α x)) +
        (∑ x : Fin nM,
          (h ^ 2 * ((mOrbs x).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                  ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h)).sum +
            -(h ^ 2 * ((mOrbs x).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum)) * β x) =
        h ^ 2 * ((gaussian2D ε ((sReps i).1 * h, (sReps i).2 * h) (0, 0) *
            (-∑ j, ((sOrbs j).length : ℝ) * α j) +
            ∑ j, ((sOrbs j).map fun q ↦
              gaussian2D ε (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h) (0, 0)).sum * α j +
            ∑ k, ((mOrbs k).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                  ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * β k) -
          (-∑ j, ((sOrbs j).length : ℝ) * α j +
            ∑ j, ((sOrbs j).map fun q ↦
              gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum * α j +
            ∑ k, ((mOrbs k).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum * β k)) := by
      have hS :
          (∑ x : Fin nS,
            (((sOrbs x).map fun q ↦
                gaussian2D ε (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                  ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h) (0, 0)).sum +
              -((sOrbs x).map fun q ↦
                gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum +
              -(↑(sOrbs x).length) * gaussian2D ε ((sReps i).1 * h, (sReps i).2 * h) (0, 0) +
              ↑(sOrbs x).length) * (h ^ 2 * α x)) =
          h ^ 2 * (gaussian2D ε ((sReps i).1 * h, (sReps i).2 * h) (0, 0) *
              (-∑ j, ((sOrbs j).length : ℝ) * α j) +
            ∑ j, ((sOrbs j).map fun q ↦
              gaussian2D ε (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h) (0, 0)).sum * α j +
            ∑ j, ((sOrbs j).length : ℝ) * α j -
            ∑ j, ((sOrbs j).map fun q ↦
              gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum * α j) := by
        simp only [mul_add, mul_sub, mul_neg]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hM :
          (∑ x : Fin nM,
            (h ^ 2 * ((mOrbs x).map fun q ↦
                laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                  (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                    ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h)).sum +
              -(h ^ 2 * ((mOrbs x).map fun q ↦
                laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                  ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum)) * β x) =
          h ^ 2 * (∑ k, ((mOrbs k).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                  ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * β k -
            ∑ k, ((mOrbs k).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum * β k) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hS, hM]
      ring
    have hnormR :
        h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0)) ((sReps i).1 * h, (sReps i).2 * h) +
          -(h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0)) (0, 0)) =
        h ^ 2 * (laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((sReps i).1 : ℝ) * h, ((sReps i).2 : ℝ) * h) -
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0)) (0, 0)) := by
      ring
    rw [hnormL, hnormR]
  have hrowM_eq : ∀ r : Fin nM,
      (evalMatrix (mkLap2DMatrix sOrbs mOrbs sReps mReps) (ε ^ 2 * h ^ 2) *ᵥ
          Fin.addCases (fun j ↦ h ^ 2 * α j) β) (Fin.natAdd nS r) =
        evalVec (mkLap2DRhs sReps mReps) (ε ^ 2 * h ^ 2) (Fin.natAdd nS r) ↔
      h ^ 4 * (laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((mReps r).1 : ℝ) * h, ((mReps r).2 : ℝ) * h) *
            (-∑ j, ((sOrbs j).length : ℝ) * α j) +
          ∑ j, ((sOrbs j).map fun q ↦
            laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * α j +
          ∑ k, ((mOrbs k).map fun q ↦
            laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' (0, 0)) p')
              (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * β k) =
      h ^ 4 * laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' (0, 0)) p')
        (((mReps r).1 : ℝ) * h, ((mReps r).2 : ℝ) * h) := by
    intro r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp only [evalMatrix_apply, evalVec_apply, mkLap2DMatrix, mkLap2DRhs, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right]
    simp only [ExpPoly.eval_append, ExpPoly.eval_scale, eval_flatMap, lapPhi2DExp_eval,
      bihPhi2DExp_eval]
    simp only [Int.cast_neg, Int.cast_natCast]
    have hs_sum :
        (∑ x : Fin nS,
          (((sOrbs x).map fun q ↦
              h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                (((mReps r).1 - q.1 : ℤ) * h, ((mReps r).2 - q.2 : ℤ) * h)).sum +
            -(↑(sOrbs x).length) * (h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              ((mReps r).1 * h, (mReps r).2 * h))) * (h ^ 2 * α x)) =
        h ^ 4 * (laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((mReps r).1 : ℝ) * h, ((mReps r).2 : ℝ) * h) *
            (-∑ j, ((sOrbs j).length : ℝ) * α j) +
          ∑ j, ((sOrbs j).map fun q ↦
            laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * α j) := by
      have hm_eq : ∀ j : Fin nS,
          ((sOrbs j).map fun q ↦ h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              (((mReps r).1 - q.1 : ℤ) * h, ((mReps r).2 - q.2 : ℤ) * h)).sum =
          h ^ 2 * ((sOrbs j).map fun q ↦ laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum := by
        intro j
        rw [← List.sum_map_mul_left]
        congr 1; ext q; simp only [Int.cast_sub, sub_mul]
      have hcongr_m :
          (∑ x : Fin nS,
            (((sOrbs x).map fun q ↦
                h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                  (((mReps r).1 - q.1 : ℤ) * h, ((mReps r).2 - q.2 : ℤ) * h)).sum +
              -(↑(sOrbs x).length) * (h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                ((mReps r).1 * h, (mReps r).2 * h))) * (h ^ 2 * α x)) =
          (∑ x : Fin nS,
            h ^ 2 * ((sOrbs x).map fun q ↦ laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
                  ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * (h ^ 2 * α x)) +
          (∑ x : Fin nS,
            -(↑(sOrbs x).length) * (h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              ((mReps r).1 * h, (mReps r).2 * h)) * (h ^ 2 * α x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hm_eq j]; ring
      rw [hcongr_m]
      have h1 : (∑ x : Fin nS, h ^ 2 * ((sOrbs x).map fun q ↦
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
             ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * (h ^ 2 * α x)) =
          h ^ 4 * ∑ j, ((sOrbs j).map fun q ↦
            laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
              (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * α j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have h2 : (∑ x : Fin nS, -((sOrbs x).length : ℝ) *
          (h ^ 2 * laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            ((mReps r).1 * h, (mReps r).2 * h)) * (h ^ 2 * α x)) =
          -(h ^ 4 * (laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((mReps r).1 : ℝ) * h, ((mReps r).2 : ℝ) * h) *
            ∑ j, ((sOrbs j).length : ℝ) * α j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [h1, h2]; ring
    have hm_sum :
        (∑ x : Fin nM,
          ((mOrbs x).map fun q ↦ h ^ 4 *
            laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' (0, 0)) p')
              (((mReps r).1 - q.1 : ℤ) * h, ((mReps r).2 - q.2 : ℤ) * h)).sum * β x) =
        h ^ 4 * ∑ k, ((mOrbs k).map fun q ↦
          laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' (0, 0)) p')
            (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
             ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * β k := by
      have hm_eq : ∀ k : Fin nM,
          ((mOrbs k).map fun q ↦ h ^ 4 *
            laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' (0, 0)) p')
              (((mReps r).1 - q.1 : ℤ) * h, ((mReps r).2 - q.2 : ℤ) * h)).sum =
          h ^ 4 * ((mOrbs k).map fun q ↦
            laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' (0, 0)) p')
              (((mReps r).1 : ℝ) * h - (q.1 : ℝ) * h,
               ((mReps r).2 : ℝ) * h - (q.2 : ℝ) * h)).sum := by
        intro k
        rw [← List.sum_map_mul_left]
        congr 1; ext q; simp only [Int.cast_sub, sub_mul]
      simp_rw [hm_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [hs_sum, hm_sum, ← mul_add]
  constructor
  · rintro ⟨hc, h0, hS, hM⟩
    have hα₀ : α₀ = -∑ j, ((sOrbs j).length : ℝ) * α j := by linarith
    have hγ : γ = laplacian2D (fun p ↦ gaussian2D ε p (0, 0)) (0, 0) - α₀ -
        ∑ j, ((sOrbs j).map fun q ↦
          gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum * α j -
        ∑ k, ((mOrbs k).map fun q ↦
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum * β k := by
      linarith
    refine ⟨hα₀, hγ, ?_⟩
    ext idx
    induction idx using Fin.addCases with
    | left i =>
      rw [hrowS_eq i]
      have hSi := hS i
      rw [hα₀] at hSi
      have hsub :
          (gaussian2D ε ((sReps i).1 * h, (sReps i).2 * h) (0, 0) *
              (-∑ j, ((sOrbs j).length : ℝ) * α j) +
            ∑ j, ((sOrbs j).map fun q ↦
              gaussian2D ε (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h) (0, 0)).sum * α j +
            ∑ k, ((mOrbs k).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                (((sReps i).1 : ℝ) * h - (q.1 : ℝ) * h,
                  ((sReps i).2 : ℝ) * h - (q.2 : ℝ) * h)).sum * β k) -
          (-∑ j, ((sOrbs j).length : ℝ) * α j +
            ∑ j, ((sOrbs j).map fun q ↦
              gaussian2D ε ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h) (0, 0)).sum * α j +
            ∑ k, ((mOrbs k).map fun q ↦
              laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
                ((0 : ℝ) - (q.1 : ℝ) * h, 0 - (q.2 : ℝ) * h)).sum * β k) =
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0))
            (((sReps i).1 : ℝ) * h, ((sReps i).2 : ℝ) * h) -
          laplacian2D (fun p ↦ gaussian2D ε p (0, 0)) (0, 0) := by linarith
      rw [hsub]
    | right r =>
      rw [hrowM_eq r]
      have hMr := hM r
      rw [hα₀] at hMr
      rw [hMr]
  · rintro ⟨hα₀, hγ, hred⟩
    refine ⟨by linarith, by linarith, fun i ↦ ?_, fun r ↦ ?_⟩
    · have hi := (hrowS_eq i).mp (congrFun hred (Fin.castAdd nM i))
      have hsc := mul_left_cancel₀ hh2 hi
      rw [hα₀]
      linarith
    · have hr := (hrowM_eq r).mp (congrFun hred (Fin.natAdd nS r))
      have hsc := mul_left_cancel₀ hh4 hr
      rw [hα₀]
      exact hsc


/-! ### 2. Standard 2D Stencil Orbits -/

/-- Axis-neighbor orbit `((1, 0), (-1, 0), (0, 1), (0, -1))` around `(0,0)`. -/
def orbAxis1 : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1)]
theorem orbAxis1_def : orbAxis1 = [(1, 0), (-1, 0), (0, 1), (0, -1)] := rfl

/-- Diagonal-neighbor orbit `((1, 1), (-1, 1), (-1, -1), (1, -1))` around `(0,0)`. -/
def orbDiag1 : List (ℤ × ℤ) := [(1, 1), (-1, 1), (-1, -1), (1, -1)]
theorem orbDiag1_def : orbDiag1 = [(1, 1), (-1, 1), (-1, -1), (1, -1)] := rfl

/-- Distance-2 axis orbit `((2, 0), (-2, 0), (0, 2), (0, -2))` around `(0,0)`. -/
def orbAxis2 : List (ℤ × ℤ) := [(2, 0), (-2, 0), (0, 2), (0, -2)]
theorem orbAxis2_def : orbAxis2 = [(2, 0), (-2, 0), (0, 2), (0, -2)] := rfl

/-- Combined 8-neighbor ring `orbAxis1 ++ orbDiag1` for Order-6 4-weight 2D Laplacian. -/
def orbEight : List (ℤ × ℤ) := orbAxis1 ++ orbDiag1
theorem orbEight_def : orbEight = orbAxis1 ++ orbDiag1 := rfl



/-! ### 3. Order 2 2D-Laplacian RBF-FD Formula (Table 3, Row 1) -/

private def qLap2 : Matrix (Fin 1) (Fin 1) IntPoly :=
  Matrix.of ![
    ![
      [1]
    ]
  ]

private def dLap2 : Fin 1 → ℕ := ![2]

private def scLap2 : Fin 1 → ℤ :=
  ![16]

/-- Exact integer numerator polynomial (over `denomLap2 = 96`) of `h² α₁` for the Order-2
2D Laplacian Gaussian RBF-FD formula up to `t ^ 3`. -/
def polyLap2 : Fin 1 → IntPoly :=
  ![
    [96, 72, 0, -7]
  ]

/-- Common integer denominator `96` for `polyLap2`. -/
def denomLap2 : ℤ := 96

/-- Exact dimensionless Order-2 2D-Laplacian Gaussian RBF-FD weight vector `![h² α₁]` as a
function of $t = \varepsilon^2 h^2$ (with $\alpha_0 = -4 \alpha_1$). -/
noncomputable def weightsLap2 (t : ℝ) : Fin 1 → ℝ :=
  collocationSol (mkLap2DMatrix ![orbAxis1] ![] ![(1, 0)] ![])
    (mkLap2DRhs ![(1, 0)] ![]) polyLap2 denomLap2 t

private theorem preLap2_ok :
    checkPrecondFast (mkLap2DMatrix ![orbAxis1] ![] ![(1, 0)] ![])
      qLap2 dLap2 scLap2 = true := by decide

private theorem resLap2_ok :
    checkResidualFast (mkLap2DMatrix ![orbAxis1] ![] ![(1, 0)] ![])
      (mkLap2DRhs ![(1, 0)] ![]) qLap2 dLap2 polyLap2 denomLap2 4 = true := by decide

/-- `weightsLap2` uniquely solves the Order-2 2D-Laplacian collocation system near $t = 0$. -/
theorem weightsLap2_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkLap2DMatrix ![orbAxis1] ![] ![(1, 0)] ![]) t *ᵥ weightsLap2 t =
        evalVec (mkLap2DRhs ![(1, 0)] ![]) t ∧
      ∀ v : Fin 1 → ℝ, evalMatrix (mkLap2DMatrix ![orbAxis1] ![] ![(1, 0)] ![]) t *ᵥ v =
        evalVec (mkLap2DRhs ![(1, 0)] ![]) t → v = weightsLap2 t :=
  eventually_collocationSol_spec _ _ _ preLap2_ok

/-- **Order-2 2D-Laplacian weight Taylor expansion** (repaired Table 3, row 1):
$h^2 \alpha_1 = 1 + \frac{3}{4} t - \frac{7}{96} t^3 + O(t^4)$
and $h^2 \alpha_0 = -4 h^2 \alpha_1 = -4 - 3 t + \frac{7}{24} t^3 + O(t^4)$. -/
theorem weightsLap2_isBigO (i : Fin 1) :
    (fun t : ℝ ↦ weightsLap2 t i - IntPoly.eval (polyLap2 i) t / (denomLap2 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 :=
  isBigO_collocationSol_sub_nhds preLap2_ok resLap2_ok (by decide) i

/-- **Order-2 flat-limit convergence**: $h^2 \alpha_1 \to 1$ ($h^2 \alpha_0 \to -4$), matching
the standard 5-point Laplacian FD stencil. -/
theorem weightsLap2_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsLap2 t 0) (𝓝 0) (𝓝 (1 : ℝ)) := by
  have h0 := (continuousAt_collocationSol_zero preLap2_ok resLap2_ok (by decide) 0).tendsto
  have hv0 : collocationSol (mkLap2DMatrix ![orbAxis1] ![] ![(1, 0)] ![])
      (mkLap2DRhs ![(1, 0)] ![]) polyLap2 denomLap2 0 0 = 1 := by
    rw [collocationSol_zero]; norm_num [polyLap2, denomLap2]
  rwa [hv0] at h0

/-- **Order-2 2D-Laplacian Local Truncation Error** (repaired Table 3, row 1):
$$\tau_0 = \frac{h^2}{12}\bigl(u^{(4,0)}(p_0) + u^{(0,4)}(p_0)\bigr) +
  \frac{3}{4} \varepsilon^2 h^2 \bigl(u^{(2,0)}(p_0) + u^{(0,2)}(p_0)\bigr) + O(h^4)$$
for every `ContDiff ℝ 6 u`, every $p_0 \in \mathbb{R}^2$, and every $\varepsilon \in \mathbb{R}$. -/
theorem lteLap2_isBigO {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ((6 : ℕ) : ℕ∞) u)
    (x₀ : ℝ × ℝ) (ε : ℝ) :
    (fun h : ℝ ↦ lap2DLTE ![orbAxis1] ![]
        (fun i ↦ weightsLap2 (ε ^ 2 * h ^ 2) i) Fin.elim0 u x₀ h -
      ((h ^ 2 / 12) * (partialDeriv2D 4 0 u x₀ + partialDeriv2D 0 4 u x₀) +
       (3 / 4) * ε ^ 2 * h ^ 2 * (partialDeriv2D 2 0 u x₀ + partialDeriv2D 0 2 u x₀))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 4 := by
  have hpow24 : (fun t : ℝ ↦ t ^ 4) =O[𝓝 0] fun t : ℝ ↦ t ^ 2 := by
    have hc : (fun t : ℝ ↦ t ^ 2) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).isBigO_one ℝ
    exact (hc.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0))).congr'
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
      (Filter.Eventually.of_forall fun t ↦ one_mul _)
  have ha : ∀ i : Fin 1, (fun t : ℝ ↦ weightsLap2 t i -
      IntPoly.eval (polyLap2 i) t / (denomLap2 : ℝ)) =O[𝓝 0] fun t : ℝ ↦ t ^ 2 :=
    fun i ↦ (weightsLap2_isBigO i).trans hpow24
  have h1 := lap2DLTE_sub_polyTau_isBigO ![orbAxis1] ![] (fun _ ↦ by simp [orbAxis1_def])
    (fun t i ↦ weightsLap2 t i) (fun _ ↦ Fin.elim0) (fun i ↦ polyLap2 i) Fin.elim0
    denomLap2 1 ha (fun k ↦ Fin.elim0 k) hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (1 / 16 : ℝ) * ε ^ 2 * partialDeriv2D 0 4 u x₀ +
      (1 / 16 : ℝ) * ε ^ 2 * partialDeriv2D 4 0 u x₀ +
      (-7 / 96 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 0 2 u x₀ +
      (-7 / 96 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 2 0 u x₀ +
      (-7 / 1152 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 0 4 u x₀ +
      (-7 / 1152 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 4 0 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ lap2DPolyTau ![orbAxis1] ![]
      (fun i ↦ polyLap2 i) Fin.elim0 denomLap2 1 u x₀ ε h -
      ((h ^ 2 / 12) * (partialDeriv2D 4 0 u x₀ + partialDeriv2D 0 4 u x₀) +
       (3 / 4) * ε ^ 2 * h ^ 2 * (partialDeriv2D 2 0 u x₀ + partialDeriv2D 0 2 u x₀))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 4 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 4) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [rem, polyLap2, denomLap2]
    rw [lap2DPolyTau_def, laplacian2D_def, orbAxis1_def, Fin.sum_univ_one]
    simp only [Finset.sum_empty, Fin.sum_univ_zero, Finset.sum_range_succ, Finset.range_zero,
      Fin.isValue, Matrix.cons_val_zero, Nat.factorial, Nat.choose, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg, Int.cast_zero, IntPoly.eval_cons,
      IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

private theorem not_isBigO_const_mul_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ¬ ((fun t : ℝ ↦ c * t ^ k) =O[𝓝 0] fun t : ℝ ↦ t ^ (k + 1)) := by
  intro hO
  rcases hO.bound with ⟨C, hC⟩
  rw [Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨δ, hδ, hball⟩
  set t : ℝ := min (δ / 2) (c / (2 * (|C| + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos hc (by positivity))
  have ht_lt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hle := hball ht_lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hc (pow_pos ht_pos k)),
    abs_of_pos (pow_pos ht_pos (k + 1)), pow_succ'] at hle
  have hC_le : C * (t * t ^ k) ≤ |C| * (t * t ^ k) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have ht_le : t * (2 * (|C| + 1)) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h1 : |C| * t < c := by nlinarith [abs_nonneg C, ht_pos]
  have h2 := mul_lt_mul_of_pos_right h1 (pow_pos ht_pos k)
  have hassoc : |C| * (t * t ^ k) = |C| * t * t ^ k := by ring
  linarith

/-- **Refutation of the Order-2 $t^3$ weight coefficients in Table 3** (line 688):
from `weightsLap2_isBigO 0`, $h^2 \alpha_1(t) = 1 + \frac{3}{4} t - \frac{7}{96} t^3 + O(t^4)$
(and $h^2 \alpha_0 = -4 h^2 \alpha_1$ has $t^3$ coefficient $+7/24$), whereas Table 3 prints
$-115/96$ and $+115/24$. -/
theorem paper_table3_lap2_weights_discrepancy :
    ((fun t : ℝ ↦ weightsLap2 t 0 - (1 + 3 / 4 * t - 7 / 96 * t ^ 3)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4) ∧
    ¬ ((fun t : ℝ ↦ weightsLap2 t 0 - (1 + 3 / 4 * t - 115 / 96 * t ^ 3)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4) ∧
    ((-4 : ℝ) * (-7 / 96) = 7 / 24) ∧
    ((-7 / 96 : ℝ) ≠ -115 / 96) ∧
    ((7 / 24 : ℝ) ≠ 115 / 24) := by
  have htrue : (fun t : ℝ ↦ weightsLap2 t 0 - (1 + 3 / 4 * t - 7 / 96 * t ^ 3)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 := by
    refine (weightsLap2_isBigO 0).congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [polyLap2, denomLap2]
    simp only [Matrix.cons_val_zero, Fin.isValue, IntPoly.eval_cons, IntPoly.eval_nil,
      Int.cast_ofNat, Int.cast_zero, Int.cast_neg]
    norm_num
    ring
  refine ⟨htrue, ?_, by norm_num, by norm_num, by norm_num⟩
  intro hfalse
  have hdiff : (fun t : ℝ ↦ (9 / 8 : ℝ) * t ^ 3) =O[𝓝 0] fun t : ℝ ↦ t ^ 4 :=
    (hfalse.sub htrue).congr' (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
      EventuallyEq.rfl
  exact not_isBigO_const_mul_pow (by norm_num : (0 : ℝ) < 9 / 8) 3 hdiff

/-- **Counterexample to the Order-2 2D-Laplacian LTE printed in Table 3** (line 693):
at the limiting weights $(\varepsilon = 0)$ on $u(x, y) = x^4 / 24$ at $(0, 0), h = 1$,
`lap2DLTE = +1/12`, whereas the right column prints $-1/12$; and on $u(x, y) = x^2 / 2$ at
$(0, 0)$, `lteLap2_isBigO` proves $\tau_0 = \frac{3}{4} \varepsilon^2 h^2 + O(h^4)$, showing the
$\varepsilon^2 h^2$ coefficient is $3/4$ rather than $9$. -/
theorem paper_table3_lap2_lte_discrepancy (ε : ℝ) :
    lap2DLTE ![orbAxis1] ![] ![(1 : ℝ)] Fin.elim0 (fun p ↦ p.1 ^ 4 / 24) (0, 0) 1 = 1 / 12 ∧
    ((1 / 12 : ℝ) ≠ -1 / 12) ∧
    ((fun h : ℝ ↦ lap2DLTE ![orbAxis1] ![]
        (fun i ↦ weightsLap2 (ε ^ 2 * h ^ 2) i) Fin.elim0
        (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) (0, 0) h -
      (3 / 4) * ε ^ 2 * h ^ 2) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 4) ∧
    ((3 / 4 : ℝ) ≠ 9) := by
  have hlap0 : laplacian2D (fun p : ℝ × ℝ ↦ p.1 ^ 4 / 24) (0, 0) = 0 := by
    rw [laplacian2D_def, partialDeriv2D_def, partialDeriv2D_def]
    simp only [iteratedDeriv_zero]
    have hx : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 4 / 24) 0 = 0 := by
      have hfun : (fun x : ℝ ↦ x ^ 4 / 24) = fun x ↦ (1 / 24 : ℝ) * x ^ 4 := by ext x; ring
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      norm_num
    have hy : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ) ^ 4 / 24) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const']
    rw [hx, hy, add_zero]
  have h0 : lap2DLTE ![orbAxis1] ![] ![(1 : ℝ)] Fin.elim0 (fun p ↦ p.1 ^ 4 / 24) (0, 0) 1 =
      1 / 12 := by
    rw [lap2DLTE_def, lap2DApprox_def, orbAxis1_def, Fin.sum_univ_one, Fin.sum_univ_zero, hlap0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Matrix.cons_val_zero, Fin.isValue]
    norm_num
  have hu2 : ContDiff ℝ ((6 : ℕ) : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) :=
    (contDiff_fst.pow 2).div_const 2
  have hd40 : partialDeriv2D 4 0 (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) (0, 0) = 0 := by
    rw [partialDeriv2D_def]
    simp only [iteratedDeriv_zero]
    have hfun : (fun x : ℝ ↦ x ^ 2 / 2) = fun x ↦ (1 / 2 : ℝ) * x ^ 2 := by ext x; ring
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num
  have hd04 : partialDeriv2D 0 4 (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) (0, 0) = 0 := by
    rw [partialDeriv2D_def]
    simp only [iteratedDeriv_zero, iteratedDeriv_const]
    norm_num
  have hd20 : partialDeriv2D 2 0 (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) (0, 0) = 1 := by
    rw [partialDeriv2D_def]
    simp only [iteratedDeriv_zero]
    have hfun : (fun x : ℝ ↦ x ^ 2 / 2) = fun x ↦ (1 / 2 : ℝ) * x ^ 2 := by ext x; ring
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num
  have hd02 : partialDeriv2D 0 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) (0, 0) = 0 := by
    rw [partialDeriv2D_def]
    simp only [iteratedDeriv_zero, iteratedDeriv_const]
    norm_num
  have hquad : (fun h : ℝ ↦ lap2DLTE ![orbAxis1] ![]
      (fun i ↦ weightsLap2 (ε ^ 2 * h ^ 2) i) Fin.elim0
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) (0, 0) h -
      (3 / 4) * ε ^ 2 * h ^ 2) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 4 := by
    refine (lteLap2_isBigO hu2 (0, 0) ε).congr'
      (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [hd40, hd04, hd20, hd02]
    ring
  exact ⟨h0, by norm_num, hquad, by norm_num⟩

/-! ### 4. Order 4 2D-Laplacian RBF-HFD Formula (Subsection 5.1, Table 3 Row 2) -/

private def qLap4 : Matrix (Fin 3) (Fin 3) IntPoly :=
  Matrix.of ![
    ![
      [10560, 32240, 95912],
      [-6000, -29860, -73878],
      [360, 5430, 16381]
    ],
    ![
      [-24000, -119440, -295512],
      [19920, 96380, 228058],
      [-3960, -19770, -47531]
    ],
    ![
      [2880, 43440, 131048],
      [-7920, -39540, -95062],
      [3240, 13230, 26829]
    ]
  ]

private def dLap4 : Fin 3 → ℕ := ![4, 4, 4]

private def scLap4 : Fin 3 → ℤ :=
  ![1105920, 4423680, 8847360]

/-- Exact integer numerator polynomials (over `denomLap4 = 69120`) of `(h² α₁, h² α₂, β₁)` for
the Order-4 2D Laplacian Gaussian RBF-HFD formula up to `t ^ 3`. -/
def polyLap4 : Fin 3 → IntPoly :=
  ![
    [69120, -37440, -109104, -35672],
    [17280, 51120, 60276, 16090],
    [-8640, -16200, -11502, 3357]
  ]

/-- Common integer denominator `69120` for `polyLap4`. -/
def denomLap4 : ℤ := 69120

/-- Exact dimensionless Order-4 2D-Laplacian Gaussian RBF-HFD weight vector `![h² α₁, h² α₂, β₁]`
as a function of $t = \varepsilon^2 h^2$ (with $\alpha_0 = -4 \alpha_1 - 4 \alpha_2$). -/
noncomputable def weightsLap4 (t : ℝ) : Fin 3 → ℝ :=
  collocationSol (mkLap2DMatrix ![orbAxis1, orbDiag1] ![orbAxis1] ![(1, 0), (1, 1)] ![(1, 0)])
    (mkLap2DRhs ![(1, 0), (1, 1)] ![(1, 0)]) polyLap4 denomLap4 t

private theorem preLap4_ok :
    checkPrecondFast
      (mkLap2DMatrix ![orbAxis1, orbDiag1] ![orbAxis1] ![(1, 0), (1, 1)] ![(1, 0)])
      qLap4 dLap4 scLap4 = true := by decide

private theorem resLap4_ok :
    checkResidualFast
      (mkLap2DMatrix ![orbAxis1, orbDiag1] ![orbAxis1] ![(1, 0), (1, 1)] ![(1, 0)])
      (mkLap2DRhs ![(1, 0), (1, 1)] ![(1, 0)]) qLap4 dLap4 polyLap4 denomLap4 4 = true := by
  decide

/-- `weightsLap4` uniquely solves the Order-4 2D-Laplacian collocation system near $t = 0$. -/
theorem weightsLap4_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkLap2DMatrix ![orbAxis1, orbDiag1] ![orbAxis1] ![(1, 0), (1, 1)] ![(1, 0)]) t *ᵥ
          weightsLap4 t =
        evalVec (mkLap2DRhs ![(1, 0), (1, 1)] ![(1, 0)]) t ∧
      ∀ v : Fin 3 → ℝ,
        evalMatrix
            (mkLap2DMatrix ![orbAxis1, orbDiag1] ![orbAxis1] ![(1, 0), (1, 1)] ![(1, 0)]) t *ᵥ v =
          evalVec (mkLap2DRhs ![(1, 0), (1, 1)] ![(1, 0)]) t → v = weightsLap4 t :=
  eventually_collocationSol_spec _ _ _ preLap4_ok

/-- **Order-4 2D-Laplacian weight Taylor expansions** (Table 3, row 2):
* $h^2 \alpha_1 = 1 - \frac{13}{24} t - \frac{2273}{1440} t^2 -
  \frac{4459}{8640} t^3 + O(t^4)$,
* $h^2 \alpha_2 = \frac{1}{4} + \frac{71}{96} t + \frac{5023}{5760} t^2 +
  \frac{1609}{6912} t^3 + O(t^4)$,
* $\beta_1 = -\frac{1}{8} - \frac{15}{64} t - \frac{213}{1280} t^2 +
  \frac{373}{7680} t^3 + O(t^4)$,
with $h^2 \alpha_0 = -4 h^2 (\alpha_1 + \alpha_2) = -5 - \frac{19}{24} t +
\frac{4069}{1440} t^2 + \frac{9791}{8640} t^3 + O(t^4)$. -/
theorem weightsLap4_isBigO (i : Fin 3) :
    (fun t : ℝ ↦ weightsLap4 t i - IntPoly.eval (polyLap4 i) t / (denomLap4 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 :=
  isBigO_collocationSol_sub_nhds preLap4_ok resLap4_ok (by decide) i

/-- **Order-4 2D-Laplacian flat-limit convergence**:
$(h^2 \alpha_1, h^2 \alpha_2, \beta_1) \to (1, 1/4, -1/8)$ ($h^2 \alpha_0 \to -5$), matching
Collatz Table 6. -/
theorem weightsLap4_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsLap4 t 0) (𝓝 0) (𝓝 (1 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsLap4 t 1) (𝓝 0) (𝓝 (1 / 4 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsLap4 t 2) (𝓝 0) (𝓝 (-1 / 8 : ℝ)) := by
  have h0 := (continuousAt_collocationSol_zero preLap4_ok resLap4_ok (by decide) 0).tendsto
  have h1 := (continuousAt_collocationSol_zero preLap4_ok resLap4_ok (by decide) 1).tendsto
  have h2 := (continuousAt_collocationSol_zero preLap4_ok resLap4_ok (by decide) 2).tendsto
  have hv0 : collocationSol
      (mkLap2DMatrix ![orbAxis1, orbDiag1] ![orbAxis1] ![(1, 0), (1, 1)] ![(1, 0)])
      (mkLap2DRhs ![(1, 0), (1, 1)] ![(1, 0)]) polyLap4 denomLap4 0 0 = 1 := by
    rw [collocationSol_zero]; norm_num [polyLap4, denomLap4]
  have hv1 : collocationSol
      (mkLap2DMatrix ![orbAxis1, orbDiag1] ![orbAxis1] ![(1, 0), (1, 1)] ![(1, 0)])
      (mkLap2DRhs ![(1, 0), (1, 1)] ![(1, 0)]) polyLap4 denomLap4 0 1 = 1 / 4 := by
    rw [collocationSol_zero]; norm_num [polyLap4, denomLap4]
  have hv2 : collocationSol
      (mkLap2DMatrix ![orbAxis1, orbDiag1] ![orbAxis1] ![(1, 0), (1, 1)] ![(1, 0)])
      (mkLap2DRhs ![(1, 0), (1, 1)] ![(1, 0)]) polyLap4 denomLap4 0 2 = -1 / 8 := by
    rw [collocationSol_zero]; norm_num [polyLap4, denomLap4]
  rw [hv0] at h0; rw [hv1] at h1; rw [hv2] at h2
  exact ⟨h0, h1, h2⟩

/-- **Order-4 2D-Laplacian Local Truncation Error** (Table 3, row 2):
$$\tau_0 = \frac{h^4}{480}\bigl(-240 \varepsilon^4 (u^{(2,0)} + u^{(0,2)}) -
  75 \varepsilon^2 (u^{(4,0)} + u^{(0,4)}) + 130 \varepsilon^2 u^{(2,2)} -
  3 (u^{(6,0)} + u^{(0,6)}) + 5 (u^{(2,4)} + u^{(4,2)})\bigr) + O(h^6)$$
for every `ContDiff ℝ 8 u`, every $x_0 \in \mathbb{R}^2$, and every $\varepsilon \in \mathbb{R}$. -/
theorem lteLap4_isBigO {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ((8 : ℕ) : ℕ∞) u)
    (x₀ : ℝ × ℝ) (ε : ℝ) :
    (fun h : ℝ ↦ lap2DLTE ![orbAxis1, orbDiag1] ![orbAxis1]
        (fun i ↦ weightsLap4 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsLap4 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) u x₀ h -
      (h ^ 4 / 480) * (-240 * ε ^ 4 * (partialDeriv2D 2 0 u x₀ + partialDeriv2D 0 2 u x₀) -
        75 * ε ^ 2 * (partialDeriv2D 4 0 u x₀ + partialDeriv2D 0 4 u x₀) +
        130 * ε ^ 2 * partialDeriv2D 2 2 u x₀ -
        3 * (partialDeriv2D 6 0 u x₀ + partialDeriv2D 0 6 u x₀) +
        5 * (partialDeriv2D 2 4 u x₀ + partialDeriv2D 4 2 u x₀))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 6 := by
  have hpow34 : (fun t : ℝ ↦ t ^ 4) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
    have hc : (fun t : ℝ ↦ t) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
      (continuous_id.continuousAt (x := (0 : ℝ))).isBigO_one ℝ
    exact (hc.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0))).congr'
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
      (Filter.Eventually.of_forall fun t ↦ one_mul _)
  have ha : ∀ i : Fin 2, (fun t : ℝ ↦ weightsLap4 t (Fin.castAdd 1 i) -
      IntPoly.eval (polyLap4 (Fin.castAdd 1 i)) t / (denomLap4 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 :=
    fun i ↦ (weightsLap4_isBigO (Fin.castAdd 1 i)).trans hpow34
  have hb : ∀ k : Fin 1, (fun t : ℝ ↦ weightsLap4 t (Fin.natAdd 2 k) -
      IntPoly.eval (polyLap4 (Fin.natAdd 2 k)) t / (denomLap4 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 :=
    fun k ↦ (weightsLap4_isBigO (Fin.natAdd 2 k)).trans hpow34
  have h1 := lap2DLTE_sub_polyTau_isBigO ![orbAxis1, orbDiag1] ![orbAxis1]
    (fun i ↦ by fin_cases i <;> simp [orbAxis1_def, orbDiag1_def])
    (fun t i ↦ weightsLap4 t (Fin.castAdd 1 i))
    (fun t k ↦ weightsLap4 t (Fin.natAdd 2 k))
    (fun i ↦ polyLap4 (Fin.castAdd 1 i))
    (fun k ↦ polyLap4 (Fin.natAdd 2 k)) denomLap4 2 ha hb hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (-13 / 768 : ℝ) * ε ^ 2 * partialDeriv2D 0 6 u x₀ +
      (97 / 2304 : ℝ) * ε ^ 2 * partialDeriv2D 2 4 u x₀ +
      (97 / 2304 : ℝ) * ε ^ 2 * partialDeriv2D 4 2 u x₀ +
      (-13 / 768 : ℝ) * ε ^ 2 * partialDeriv2D 6 0 u x₀ +
      (-293 / 1920 : ℝ) * ε ^ 4 * partialDeriv2D 0 4 u x₀ +
      (1553 / 2880 : ℝ) * ε ^ 4 * partialDeriv2D 2 2 u x₀ +
      (-293 / 1920 : ℝ) * ε ^ 4 * partialDeriv2D 4 0 u x₀ +
      (-3089 / 230400 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 0 6 u x₀ +
      (8129 / 138240 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 2 4 u x₀ +
      (8129 / 138240 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 4 2 u x₀ +
      (-3089 / 230400 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 6 0 u x₀ +
      (23 / 160 : ℝ) * ε ^ 6 * partialDeriv2D 0 2 u x₀ +
      (23 / 160 : ℝ) * ε ^ 6 * partialDeriv2D 2 0 u x₀ +
      (511 / 11520 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 0 4 u x₀ +
      (5701 / 17280 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 2 2 u x₀ +
      (511 / 11520 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 4 0 u x₀ +
      (5401 / 1382400 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 0 6 u x₀ +
      (19447 / 829440 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 2 4 u x₀ +
      (19447 / 829440 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 4 2 u x₀ +
      (5401 / 1382400 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 6 0 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ lap2DPolyTau ![orbAxis1, orbDiag1] ![orbAxis1]
      (fun i ↦ polyLap4 (Fin.castAdd 1 i)) (fun k ↦ polyLap4 (Fin.natAdd 2 k))
      denomLap4 2 u x₀ ε h -
      (h ^ 4 / 480) * (-240 * ε ^ 4 * (partialDeriv2D 2 0 u x₀ + partialDeriv2D 0 2 u x₀) -
        75 * ε ^ 2 * (partialDeriv2D 4 0 u x₀ + partialDeriv2D 0 4 u x₀) +
        130 * ε ^ 2 * partialDeriv2D 2 2 u x₀ -
        3 * (partialDeriv2D 6 0 u x₀ + partialDeriv2D 0 6 u x₀) +
        5 * (partialDeriv2D 2 4 u x₀ + partialDeriv2D 4 2 u x₀))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 6 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 6) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [rem, polyLap4, denomLap4]
    rw [lap2DPolyTau_def, laplacian2D_def, orbAxis1_def, orbDiag1_def,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.isValue,
      Fin.castAdd, Fin.castLE, Fin.natAdd, Nat.add_zero, Fin.val_zero, Fin.val_one, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial, Nat.choose,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
      Int.cast_zero, IntPoly.eval_cons, IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

/-- **Counterexample to the Order-4 compact-FD LTE scaling in Table 3 right column** (line 725):
at the limiting weights $(\varepsilon = 0)$ on $u(x, y) = x^6 / 720$ at $(0, 0), h = 1$,
`lap2DLTE = -1/160 = -3/480`, whereas the right column prints $+3/60 = +1/20$ (off by $-8$). -/
theorem paper_table3_lap4_rhs_lte_scale_discrepancy :
    lap2DLTE ![orbAxis1, orbDiag1] ![orbAxis1] ![(1 : ℝ), (1 / 4 : ℝ)] ![(-1 / 8 : ℝ)]
      (fun p ↦ p.1 ^ 6 / 720) (0, 0) 1 = -1 / 160 ∧
    ((-1 / 160 : ℝ) ≠ 3 / 60) := by
  have hlap : ∀ x y : ℝ,
      laplacian2D (fun p : ℝ × ℝ ↦ p.1 ^ 6 / 720) (x, y) = x ^ 4 / 24 := by
    intro x y
    rw [laplacian2D_def, partialDeriv2D_def, partialDeriv2D_def]
    simp only [iteratedDeriv_zero]
    have hx : iteratedDeriv 2 (fun z : ℝ ↦ z ^ 6 / 720) x = x ^ 4 / 24 := by
      have hfun : (fun z : ℝ ↦ z ^ 6 / 720) = fun z ↦ (1 / 720 : ℝ) * z ^ 6 := by ext z; ring
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      norm_num; ring
    have hy : iteratedDeriv 2 (fun _ : ℝ ↦ x ^ 6 / 720) y = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const']
    rw [hx, hy, add_zero]
  refine ⟨?_, by norm_num⟩
  rw [lap2DLTE_def, lap2DApprox_def, orbAxis1_def, orbDiag1_def, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  simp only [zero_add, mul_one, add_zero, hlap]
  norm_num

end Papers.arxiv_2412_10036
