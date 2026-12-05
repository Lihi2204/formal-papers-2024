module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grošelj, Hendrik Speleers, "Using
   Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell-Sabin Splines",
   arXiv:2411.05170 (v1), https://arxiv.org/abs/2411.05170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SimplexSpline.MacroElement
public import PaperLib.NumericalAnalysis.SimplexSpline.SmoothingCofactor
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.LocallyFinite
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Cubic Blossoming, Bernstein--Bézier Tensors, and Edge Smoothness

This module formalizes the polar form (blossom) of bivariate cubic polynomials on
$\mathbb{R}^2$, its Bernstein--Bézier representation on planar triangles, derivative-blossom
identities, and a finite closed-cover $C^m$ gluing theorem on planar triangulations.

## Main declarations

* `Papers.arxiv_2411_05170.cubicBlossom`: linear map sending $P \in \mathbb{P}_3$ to its
  symmetric, multi-affine polar form $\mathcal{B}[P] : (\mathbb{R}^2)^3 \to \mathbb{R}$, with
  symmetry (`cubicBlossom_perm`, `cubicBlossom_comm12`, `cubicBlossom_comm23`,
  `cubicBlossom_comm13`, `cubicBlossom_rot`), multi-affinity (`cubicBlossom_affine_fst`,
  `cubicBlossom_sum_smul_fst`, etc.), diagonal identity (`cubicBlossom_diag`), uniqueness
  (`eq_cubicBlossom_of_symm_affine_diag`), and explicit formulas on constants (`constCubic`) and
  coordinate projections (`coordCubic`).
* `Papers.arxiv_2411_05170.baryCoord`, `Papers.arxiv_2411_05170.cubicOfBezier`: global affine
  barycentric coordinates on a planar `Affine.Triangle`, Bernstein--Bézier expansion
  (`polyFun2_eq_sum_baryCoord_cubicBlossom`), construction from symmetric 3-tensors, unisolvency
  (`polyFun2_eq_iff_cubicBlossom_points`), and nonnegativity on `T.closedSimplex`.
* `Papers.arxiv_2411_05170.cubicBlossom_two_same_eq_fderiv`,
  `Papers.arxiv_2411_05170.cubicBlossom_one_same_eq_iteratedFDeriv_two`: first- and
  second-derivative blossom identities.
* `Papers.arxiv_2411_05170.uniqueDiffOn_iUnion_closedSimplex`,
  `Papers.arxiv_2411_05170.contDiffOn_iUnion_closedSimplex_iff`: finite closed-cover $C^m$
  gluing equivalence on planar triangles.

## Source correspondence

Corresponds to `ps3_symmetries.tex` (arXiv:2411.05170v1):
* Section 2.2 (lines 129--149): `cubicBlossom`, symmetry, multi-affinity, `cubicBlossom_diag`,
  and `eq_cubicBlossom_of_symm_affine_diag`.
* Section 5.3 (lines 854--869): `constCubic`, `coordCubic`, `cubicBlossom_constCubic`, and
  `cubicBlossom_coordCubic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_05170

open Filter Set
open scoped Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev Mv2 := MvPolynomial (Fin 2) ℝ

/-! ### 1. Cubic Polynomial Space and Polar Form (Blossom) -/

section CubicBlossom

/-- Monomial polar form evaluated on three planar points. -/
noncomputable def polarMono (s : Fin 2 →₀ ℕ) (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h : s 0 + s 1 ≤ 3 then
    (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3),
      ∏ j : Fin (s 0 + s 1),
        p (σ ⟨j.1, lt_of_lt_of_le j.isLt h⟩) (if j.1 < s 0 then 0 else 1)
  else 0

private lemma polarMono_perm (s : Fin 2 →₀ ℕ) (π : Equiv.Perm (Fin 3)) (p : Fin 3 → E2) :
    polarMono s (fun i ↦ p (π i)) = polarMono s p := by
  dsimp only [polarMono]
  split_ifs with h
  · congr 1
    exact Equiv.sum_comp (Equiv.mulLeft π) fun σ ↦
      ∏ j : Fin (s 0 + s 1), p (σ ⟨j.1, lt_of_lt_of_le j.isLt h⟩) (if j.1 < s 0 then 0 else 1)
  · rfl

private lemma prod_affine_fst {k : ℕ} (g : Fin k → Fin 3) (hg : Function.Injective g)
    (idx : Fin k → Fin 2) (p q p₂ p₃ : E2) (α : ℝ) :
    ∏ j : Fin k, (![(1 - α) • p + α • q, p₂, p₃] (g j)) (idx j) =
      (1 - α) * (∏ j : Fin k, (![p, p₂, p₃] (g j)) (idx j)) +
        α * (∏ j : Fin k, (![q, p₂, p₃] (g j)) (idx j)) := by
  by_cases hex : ∃ j₀ : Fin k, g j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hex
    have hrest : ∀ (x : E2),
        ∏ j ∈ Finset.univ.erase j₀, (![x, p₂, p₃] (g j)) (idx j) =
          ∏ j ∈ Finset.univ.erase j₀, (![0, p₂, p₃] (g j)) (idx j) := fun x ↦
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : g j ≠ 0 := hj₀ ▸ hg.ne (Finset.ne_of_mem_erase hj)
        match hgj : g j with
        | 0 => exact absurd hgj hne
        | 1 => rfl
        | 2 => rfl
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      hrest ((1 - α) • p + α • q), hrest p, hrest q, hj₀]
    simp only [Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · push Not at hex
    have hconst : ∀ x : E2,
        ∏ j : Fin k, (![x, p₂, p₃] (g j)) (idx j) =
          ∏ j : Fin k, (![0, p₂, p₃] (g j)) (idx j) := fun x ↦
      Finset.prod_congr rfl fun j _ ↦ by
        have hne := hex j
        match hgj : g j with
        | 0 => exact absurd hgj hne
        | 1 => rfl
        | 2 => rfl
    rw [hconst ((1 - α) • p + α • q), hconst p, hconst q]
    ring

private lemma polarMono_affine_fst (s : Fin 2 →₀ ℕ) (p q p₂ p₃ : E2) (α : ℝ) :
    polarMono s ![((1 - α) • p + α • q), p₂, p₃] =
      (1 - α) * polarMono s ![p, p₂, p₃] + α * polarMono s ![q, p₂, p₃] := by
  dsimp only [polarMono]
  split_ifs with h
  · have hterm : ∀ σ : Equiv.Perm (Fin 3),
        (∏ j : Fin (s 0 + s 1),
            (![(1 - α) • p + α • q, p₂, p₃] (σ ⟨j.1, lt_of_lt_of_le j.isLt h⟩))
              (if j.1 < s 0 then 0 else 1)) =
          (1 - α) * (∏ j : Fin (s 0 + s 1),
              (![p, p₂, p₃] (σ ⟨j.1, lt_of_lt_of_le j.isLt h⟩))
                (if j.1 < s 0 then 0 else 1)) +
            α * (∏ j : Fin (s 0 + s 1),
              (![q, p₂, p₃] (σ ⟨j.1, lt_of_lt_of_le j.isLt h⟩))
                (if j.1 < s 0 then 0 else 1)) := fun σ ↦
      prod_affine_fst (fun j : Fin (s 0 + s 1) ↦ σ ⟨j.1, lt_of_lt_of_le j.isLt h⟩)
        (fun j₁ j₂ heq ↦ by
          have hinj : (⟨j₁.1, lt_of_lt_of_le j₁.isLt h⟩ : Fin 3) =
              ⟨j₂.1, lt_of_lt_of_le j₂.isLt h⟩ := σ.injective heq
          exact Fin.ext (Fin.mk.inj hinj))
        (fun j ↦ if j.1 < s 0 then 0 else 1) p q p₂ p₃ α
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · ring

private lemma polarMono_diag (s : Fin 2 →₀ ℕ) (hs : s 0 + s 1 ≤ 3) (x : E2) :
    polarMono s ![x, x, x] = x 0 ^ s 0 * x 1 ^ s 1 := by
  rw [polarMono, dite_eq_left hs]
  have hterm : ∀ σ : Equiv.Perm (Fin 3),
      (∏ j : Fin (s 0 + s 1),
          (![x, x, x] (σ ⟨j.1, lt_of_lt_of_le j.isLt hs⟩)) (if j.1 < s 0 then 0 else 1)) =
        x 0 ^ s 0 * x 1 ^ s 1 := fun σ ↦ by
    have hvec : ∀ i : Fin 3, ![x, x, x] i = x := fun i ↦ by fin_cases i <;> rfl
    simp_rw [hvec, Fin.prod_univ_add]
    congr 1
    · simp [Fin.is_lt]
    · simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

/-- Helper evaluating a multivariate polynomial via `polarMono`. -/
noncomputable def evalPolarMono (Q : MvPolynomial (Fin 2) ℝ)
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Q.support.sum fun s ↦ Q.coeff s * polarMono s ![p₁, p₂, p₃]

private lemma evalPolarMono_add (Q₁ Q₂ : Mv2) (p₁ p₂ p₃ : E2) :
    evalPolarMono (Q₁ + Q₂) p₁ p₂ p₃ =
      evalPolarMono Q₁ p₁ p₂ p₃ + evalPolarMono Q₂ p₁ p₂ p₃ := by
  dsimp only [evalPolarMono]
  have h12 : (Q₁ + Q₂).support.sum (fun s ↦ (Q₁ + Q₂).coeff s * polarMono s ![p₁, p₂, p₃]) =
      (Q₁.support ∪ Q₂.support).sum
        (fun s ↦ (Q₁ + Q₂).coeff s * polarMono s ![p₁, p₂, p₃]) :=
    Finset.sum_subset MvPolynomial.support_add fun s _ hs ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
  have hQ1 : Q₁.support.sum (fun s ↦ Q₁.coeff s * polarMono s ![p₁, p₂, p₃]) =
      (Q₁.support ∪ Q₂.support).sum (fun s ↦ Q₁.coeff s * polarMono s ![p₁, p₂, p₃]) :=
    Finset.sum_subset Finset.subset_union_left fun s _ hs ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
  have hQ2 : Q₂.support.sum (fun s ↦ Q₂.coeff s * polarMono s ![p₁, p₂, p₃]) =
      (Q₁.support ∪ Q₂.support).sum (fun s ↦ Q₂.coeff s * polarMono s ![p₁, p₂, p₃]) :=
    Finset.sum_subset Finset.subset_union_right fun s _ hs ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
  rw [h12, hQ1, hQ2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hc : (Q₁ + Q₂).coeff s = Q₁.coeff s + Q₂.coeff s := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  rw [hc]; ring

private lemma evalPolarMono_smul (r : ℝ) (Q : Mv2) (p₁ p₂ p₃ : E2) :
    evalPolarMono (r • Q) p₁ p₂ p₃ = r * evalPolarMono Q p₁ p₂ p₃ := by
  dsimp only [evalPolarMono]
  rw [Finset.mul_sum]
  refine (Finset.sum_subset MvPolynomial.support_smul fun s _ hs ↦ ?_).trans ?_
  · rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

/-- The cubic blossom linear map $\mathcal{B} : \mathbb{P}_3 \to ((\mathbb{R}^2)^3 \to \mathbb{R})$
sending a bivariate cubic polynomial to its unique symmetric tri-affine polar form. -/
noncomputable def cubicBlossom :
    SimplexSpline.polyFun2 3 →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) where
  toFun P p₁ p₂ p₃ := evalPolarMono ((SimplexSpline.polyEval2Equiv 3).symm P).1 p₁ p₂ p₃
  map_add' P₁ P₂ := by
    ext p₁ p₂ p₃
    simp only [Pi.add_apply]
    have hadd : ((SimplexSpline.polyEval2Equiv 3).symm (P₁ + P₂)).1 =
        ((SimplexSpline.polyEval2Equiv 3).symm P₁).1 +
          ((SimplexSpline.polyEval2Equiv 3).symm P₂).1 := by
      rw [LinearEquiv.map_add]; rfl
    rw [hadd]
    exact evalPolarMono_add _ _ p₁ p₂ p₃
  map_smul' r P := by
    ext p₁ p₂ p₃
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    have hsm : ((SimplexSpline.polyEval2Equiv 3).symm (r • P)).1 =
        r • ((SimplexSpline.polyEval2Equiv 3).symm P).1 := by
      rw [LinearEquiv.map_smul]; rfl
    rw [hsm]
    exact evalPolarMono_smul r _ p₁ p₂ p₃

/-- Definitional unfolding of `cubicBlossom` via `polyEval2Equiv 3`. -/
theorem cubicBlossom_def (P : SimplexSpline.polyFun2 3) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P p₁ p₂ p₃ =
      (((SimplexSpline.polyEval2Equiv 3).symm P).1 : MvPolynomial (Fin 2) ℝ).support.sum
        fun s ↦ ((SimplexSpline.polyEval2Equiv 3).symm P).1.coeff s * polarMono s ![p₁, p₂, p₃] :=
  rfl

/-- Full $\mathfrak{S}_3$ permutation symmetry of `cubicBlossom`. -/
theorem cubicBlossom_perm (P : SimplexSpline.polyFun2 3) (π : Equiv.Perm (Fin 3))
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P (p 0) (p 1) (p 2) = cubicBlossom P (p (π 0)) (p (π 1)) (p (π 2)) := by
  simp only [cubicBlossom_def]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (_ * ·) ?_
  have hp : ![p (π 0), p (π 1), p (π 2)] = fun i ↦ ![p 0, p 1, p 2] (π i) := by
    funext i
    fin_cases i
    · have h0 : ![p (π 0), p (π 1), p (π 2)] 0 = p (π 0) := rfl
      have h1 : ![p 0, p 1, p 2] (π 0) = p (π 0) := by
        generalize π 0 = y
        fin_cases y <;> rfl
      exact h0.trans h1.symm
    · have h0 : ![p (π 0), p (π 1), p (π 2)] 1 = p (π 1) := rfl
      have h1 : ![p 0, p 1, p 2] (π 1) = p (π 1) := by
        generalize π 1 = y
        fin_cases y <;> rfl
      exact h0.trans h1.symm
    · have h0 : ![p (π 0), p (π 1), p (π 2)] 2 = p (π 2) := rfl
      have h1 : ![p 0, p 1, p 2] (π 2) = p (π 2) := by
        generalize π 2 = y
        fin_cases y <;> rfl
      exact h0.trans h1.symm
  rw [hp, polarMono_perm]

/-- Swapping the first two arguments of `cubicBlossom`. -/
theorem cubicBlossom_comm12 (P : SimplexSpline.polyFun2 3)
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P p₁ p₂ p₃ = cubicBlossom P p₂ p₁ p₃ := by
  simpa [Equiv.swap_apply_def] using cubicBlossom_perm P (Equiv.swap 0 1) ![p₁, p₂, p₃]

/-- Swapping the last two arguments of `cubicBlossom`. -/
theorem cubicBlossom_comm23 (P : SimplexSpline.polyFun2 3)
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P p₁ p₂ p₃ = cubicBlossom P p₁ p₃ p₂ := by
  simpa [Equiv.swap_apply_def] using cubicBlossom_perm P (Equiv.swap 1 2) ![p₁, p₂, p₃]

/-- Swapping the first and third arguments of `cubicBlossom`. -/
theorem cubicBlossom_comm13 (P : SimplexSpline.polyFun2 3)
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P p₁ p₂ p₃ = cubicBlossom P p₃ p₂ p₁ := by
  simpa [Equiv.swap_apply_def] using cubicBlossom_perm P (Equiv.swap 0 2) ![p₁, p₂, p₃]

/-- Cyclic rotation of the three arguments of `cubicBlossom`. -/
theorem cubicBlossom_rot (P : SimplexSpline.polyFun2 3)
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P p₁ p₂ p₃ = cubicBlossom P p₂ p₃ p₁ := by
  rw [cubicBlossom_comm12, cubicBlossom_comm23]

/-- Affinity of `cubicBlossom P` in its first argument. -/
theorem cubicBlossom_affine_fst (P : SimplexSpline.polyFun2 3)
    (p q p₂ p₃ : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    cubicBlossom P ((1 - α) • p + α • q) p₂ p₃ =
      (1 - α) * cubicBlossom P p p₂ p₃ + α * cubicBlossom P q p₂ p₃ := by
  rw [cubicBlossom_def, cubicBlossom_def, cubicBlossom_def]
  have hterm : ∀ s : Fin 2 →₀ ℕ,
      ((SimplexSpline.polyEval2Equiv 3).symm P).1.coeff s *
          polarMono s ![(1 - α) • p + α • q, p₂, p₃] =
        (1 - α) * (((SimplexSpline.polyEval2Equiv 3).symm P).1.coeff s *
            polarMono s ![p, p₂, p₃]) +
          α * (((SimplexSpline.polyEval2Equiv 3).symm P).1.coeff s *
            polarMono s ![q, p₂, p₃]) := fun s ↦ by
    rw [polarMono_affine_fst]; ring
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- Affinity of `cubicBlossom P` in its second argument. -/
theorem cubicBlossom_affine_snd (P : SimplexSpline.polyFun2 3)
    (p₁ p q p₃ : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    cubicBlossom P p₁ ((1 - α) • p + α • q) p₃ =
      (1 - α) * cubicBlossom P p₁ p p₃ + α * cubicBlossom P p₁ q p₃ := by
  rw [cubicBlossom_comm12, cubicBlossom_affine_fst, cubicBlossom_comm12 P p p₁ p₃,
    cubicBlossom_comm12 P q p₁ p₃]

/-- Affinity of `cubicBlossom P` in its third argument. -/
theorem cubicBlossom_affine_thd (P : SimplexSpline.polyFun2 3)
    (p₁ p₂ p q : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    cubicBlossom P p₁ p₂ ((1 - α) • p + α • q) =
      (1 - α) * cubicBlossom P p₁ p₂ p + α * cubicBlossom P p₁ p₂ q := by
  rw [cubicBlossom_comm13, cubicBlossom_affine_fst, cubicBlossom_comm13 P p p₂ p₁,
    cubicBlossom_comm13 P q p₂ p₁]

/-- The affine map `x ↦ cubicBlossom P x p₂ p₃`. -/
noncomputable def cubicBlossomAffineFst (P : SimplexSpline.polyFun2 3)
    (p₂ p₃ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := cubicBlossom P x p₂ p₃
  linear :=
    { toFun := fun v ↦ cubicBlossom P v p₂ p₃ - cubicBlossom P 0 p₂ p₃
      map_add' := fun u v ↦ by
        have huv : u + v = (1 - (1 / 2 : ℝ)) • ((2 : ℝ) • u) + (1 / 2 : ℝ) • ((2 : ℝ) • v) := by
          ext i; simp; ring
        have hu : (2 : ℝ) • u = (1 - (2 : ℝ)) • (0 : E2) + (2 : ℝ) • u := by simp
        have hv : (2 : ℝ) • v = (1 - (2 : ℝ)) • (0 : E2) + (2 : ℝ) • v := by simp
        rw [huv, cubicBlossom_affine_fst, hu, cubicBlossom_affine_fst P 0 u _ _ 2, hv,
          cubicBlossom_affine_fst P 0 v _ _ 2]
        ring
      map_smul' := fun r v ↦ by
        have hrv : r • v = (1 - r) • (0 : E2) + r • v := by simp
        rw [hrv, cubicBlossom_affine_fst P 0 v _ _ r, RingHom.id_apply, smul_eq_mul]
        ring }
  map_vadd' p v := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add]
    have hpv : v + p = (1 - (1 / 2 : ℝ)) • ((2 : ℝ) • p) + (1 / 2 : ℝ) • ((2 : ℝ) • v) := by
      ext i; simp; ring
    have hp : (2 : ℝ) • p = (1 - (2 : ℝ)) • (0 : E2) + (2 : ℝ) • p := by simp
    have hv : (2 : ℝ) • v = (1 - (2 : ℝ)) • (0 : E2) + (2 : ℝ) • v := by simp
    rw [hpv, cubicBlossom_affine_fst, hp, cubicBlossom_affine_fst P 0 p _ _ 2, hv,
      cubicBlossom_affine_fst P 0 v _ _ 2]
    ring

@[simp, grind =]
theorem cubicBlossomAffineFst_apply (P : SimplexSpline.polyFun2 3)
    (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossomAffineFst P p₂ p₃ p₁ = cubicBlossom P p₁ p₂ p₃ := rfl

lemma affineMap_sum_smul {ι : Type*} (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (s : Finset ι)
    (w : ι → ℝ) (q : ι → EuclideanSpace ℝ (Fin 2)) (hw : ∑ i ∈ s, w i = 1) :
    ℓ (∑ i ∈ s, w i • q i) = ∑ i ∈ s, w i * ℓ (q i) := by
  have hlin : ∀ x : E2, ℓ x = ℓ.linear x + ℓ 0 := fun x ↦ by
    simpa [vadd_eq_add] using ℓ.map_vadd (0 : E2) x
  rw [hlin (∑ i ∈ s, w i • q i), map_sum]
  simp_rw [map_smul, smul_eq_mul, hlin (q _), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    hw, one_mul]

/-- Finite affine-combination rule in the first argument of `cubicBlossom`. -/
theorem cubicBlossom_sum_smul_fst {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (q : ι → EuclideanSpace ℝ (Fin 2)) (hw : ∑ i ∈ s, w i = 1)
    (P : SimplexSpline.polyFun2 3) (p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P (∑ i ∈ s, w i • q i) p₂ p₃ = ∑ i ∈ s, w i * cubicBlossom P (q i) p₂ p₃ :=
  affineMap_sum_smul (cubicBlossomAffineFst P p₂ p₃) s w q hw

/-- Finite affine-combination rule in the second argument of `cubicBlossom`. -/
theorem cubicBlossom_sum_smul_snd {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (q : ι → EuclideanSpace ℝ (Fin 2)) (hw : ∑ i ∈ s, w i = 1)
    (P : SimplexSpline.polyFun2 3) (p₁ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P p₁ (∑ i ∈ s, w i • q i) p₃ = ∑ i ∈ s, w i * cubicBlossom P p₁ (q i) p₃ := by
  rw [cubicBlossom_comm12, cubicBlossom_sum_smul_fst s w q hw]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [cubicBlossom_comm12]

/-- Finite affine-combination rule in the third argument of `cubicBlossom`. -/
theorem cubicBlossom_sum_smul_thd {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (q : ι → EuclideanSpace ℝ (Fin 2)) (hw : ∑ i ∈ s, w i = 1)
    (P : SimplexSpline.polyFun2 3) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P p₁ p₂ (∑ i ∈ s, w i • q i) = ∑ i ∈ s, w i * cubicBlossom P p₁ p₂ (q i) := by
  rw [cubicBlossom_comm13, cubicBlossom_sum_smul_fst s w q hw]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [cubicBlossom_comm13]

/-- Diagonal identity: $\mathcal{B}[P](p, p, p) = P(p)$. -/
@[simp, grind =]
theorem cubicBlossom_diag (P : SimplexSpline.polyFun2 3) (p : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P p p p = P.1 p := by
  let Q := (SimplexSpline.polyEval2Equiv 3).symm P
  have hQ : Q.1 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 := Q.2
  rw [MvPolynomial.mem_restrictTotalDegree] at hQ
  have h1 : cubicBlossom P p p p = SimplexSpline.polyEval2 Q.1 p := by
    rw [cubicBlossom_def, SimplexSpline.polyEval2_apply]
    conv_rhs => rw [Q.1.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs3 : s 0 + s 1 ≤ 3 := by
      have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
        rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl),
          Fin.sum_univ_two]
      exact hsum ▸ (MvPolynomial.le_totalDegree hs).trans hQ
    rw [polarMono_diag s hs3 p, MvPolynomial.eval_monomial]
    have hprod : s.prod (fun n e ↦ p n ^ e) = p 0 ^ s 0 * p 1 ^ s 1 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
        Fin.prod_univ_two]
    rw [hprod]
  have h2 : SimplexSpline.polyEval2 Q.1 p = P.1 p := by
    have heq := congrArg (fun f : SimplexSpline.polyFun2 3 ↦ f.1 p)
      ((SimplexSpline.polyEval2Equiv 3).apply_symm_apply P)
    exact heq
  exact h1.trans h2

lemma tri_affine_diag_expand (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ)
    (h1 : ∀ p q p₂ p₃ α, F ((1 - α) • p + α • q) p₂ p₃ = (1 - α) * F p p₂ p₃ + α * F q p₂ p₃)
    (h2 : ∀ p₁ p q p₃ α, F p₁ ((1 - α) • p + α • q) p₃ = (1 - α) * F p₁ p p₃ + α * F p₁ q p₃)
    (h3 : ∀ p₁ p₂ p q α, F p₁ p₂ ((1 - α) • p + α • q) = (1 - α) * F p₁ p₂ p + α * F p₁ p₂ q)
    (h12 : ∀ a b c, F a b c = F b a c) (h23 : ∀ a b c, F a b c = F a c b)
    (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    F ((1 - t) • x + t • y) ((1 - t) • x + t • y) ((1 - t) • x + t • y) =
      (1 - t) ^ 3 * F x x x + 3 * (1 - t) ^ 2 * t * F x x y +
        3 * (1 - t) * t ^ 2 * F x y y + t ^ 3 * F y y y := by
  rw [h1, h2, h2, h3, h3, h3, h3]
  have hxyx : F x y x = F x x y := h23 x y x
  have hyxx : F y x x = F x x y := by rw [h12 y x x, h23 x y x]
  have hyxy : F y x y = F x y y := h12 y x y
  have hyyx : F y y x = F x y y := by rw [h23 y y x, h12 y x y]
  rw [hxyx, hyxx, hyxy, hyyx]
  ring

/-- **Blossoming principle (uniqueness)**: any symmetric tri-affine function on $(\mathbb{R}^2)^3$
agreeing with $P \in \mathbb{P}_3$ on the diagonal coincides with `cubicBlossom P`. -/
theorem eq_cubicBlossom_of_symm_affine_diag (P : SimplexSpline.polyFun2 3)
    (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hsymm : ∀ (π : Equiv.Perm (Fin 3)) (p : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      B (p 0) (p 1) (p 2) = B (p (π 0)) (p (π 1)) (p (π 2)))
    (haff : ∀ p q p₂ p₃ α, B ((1 - α) • p + α • q) p₂ p₃ =
      (1 - α) * B p p₂ p₃ + α * B q p₂ p₃)
    (hdiag : ∀ p, B p p p = P.1 p) : B = cubicBlossom P := by
  let D : E2 → E2 → E2 → ℝ := fun a b c ↦ B a b c - cubicBlossom P a b c
  have hB12 : ∀ a b c, B a b c = B b a c := fun a b c ↦ by
    simpa [Equiv.swap_apply_def] using hsymm (Equiv.swap 0 1) ![a, b, c]
  have hB23 : ∀ a b c, B a b c = B a c b := fun a b c ↦ by
    simpa [Equiv.swap_apply_def] using hsymm (Equiv.swap 1 2) ![a, b, c]
  have hD12 : ∀ a b c, D a b c = D b a c := fun a b c ↦ by
    simp only [D, hB12, cubicBlossom_comm12]
  have hD23 : ∀ a b c, D a b c = D a c b := fun a b c ↦ by
    simp only [D, hB23, cubicBlossom_comm23]
  have hD1 : ∀ p q p₂ p₃ α,
      D ((1 - α) • p + α • q) p₂ p₃ = (1 - α) * D p p₂ p₃ + α * D q p₂ p₃ :=
    fun p q p₂ p₃ α ↦ by
      simp only [D, haff, cubicBlossom_affine_fst]; ring
  have hD2 : ∀ p₁ p q p₃ α,
      D p₁ ((1 - α) • p + α • q) p₃ = (1 - α) * D p₁ p p₃ + α * D p₁ q p₃ :=
    fun p₁ p q p₃ α ↦ by
      rw [hD12, hD1, hD12 p p₁ p₃, hD12 q p₁ p₃]
  have hD3 : ∀ p₁ p₂ p q α,
      D p₁ p₂ ((1 - α) • p + α • q) = (1 - α) * D p₁ p₂ p + α * D p₁ p₂ q :=
    fun p₁ p₂ p q α ↦ by
      rw [hD23, hD2, hD23 p₁ p p₂, hD23 p₁ q p₂]
  have hDdiag : ∀ p, D p p p = 0 := fun p ↦ by simp [D, hdiag]
  have hDxxy : ∀ x y, D x x y = 0 := fun x y ↦ by
    have e1 := tri_affine_diag_expand D hD1 hD2 hD3 hD12 hD23 x y (1 / 3)
    have e2 := tri_affine_diag_expand D hD1 hD2 hD3 hD12 hD23 x y (2 / 3)
    rw [hDdiag, hDdiag x, hDdiag y] at e1 e2
    linarith
  have hDxyz : ∀ x y z, D x y z = 0 := fun x y z ↦ by
    have em : D ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y)
        ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) z = 0 := hDxxy _ z
    rw [hD1, hD2, hD2, hDxxy x z, hDxxy y z, hD12 y x z] at em
    linarith
  ext a b c
  exact sub_eq_zero.mp (hDxyz a b c)

/-- The constant cubic polynomial function `x ↦ c`. -/
noncomputable def constCubic (c : ℝ) : SimplexSpline.polyFun2 3 :=
  ⟨fun _ ↦ c, SimplexSpline.mem_polyFun2_iff.mpr ⟨MvPolynomial.C c,
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 _).mpr (by simp),
    funext fun _ ↦ by simp⟩⟩

theorem constCubic_def (c : ℝ) :
    (constCubic c).1 = fun _ ↦ c := rfl

@[simp, grind =]
theorem constCubic_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (constCubic c).1 x = c := rfl

/-- The blossom of a constant polynomial equals the constant. -/
@[simp, grind =]
theorem cubicBlossom_constCubic (c : ℝ) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom (constCubic c) p₁ p₂ p₃ = c := by
  have heq : (fun _ _ _ : E2 ↦ c) = cubicBlossom (constCubic c) :=
    eq_cubicBlossom_of_symm_affine_diag (constCubic c) (fun _ _ _ ↦ c)
      (fun _ _ ↦ rfl) (fun _ _ _ _ α ↦ by ring) (fun _ ↦ rfl)
  exact congrArg (fun f : E2 → E2 → E2 → ℝ ↦ f p₁ p₂ p₃) heq.symm

/-- The coordinate linear function `x ↦ x m` viewed in $\mathbb{P}_3$. -/
noncomputable def coordCubic (m : Fin 2) : SimplexSpline.polyFun2 3 :=
  ⟨fun x ↦ x m, SimplexSpline.mem_polyFun2_iff.mpr ⟨MvPolynomial.X m,
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 _).mpr
      ((MvPolynomial.totalDegree_X (R := ℝ) m).trans_le (by decide)),
    funext fun _ ↦ by simp⟩⟩

theorem coordCubic_def (m : Fin 2) :
    (coordCubic m).1 = fun x ↦ x m := rfl

@[simp, grind =]
theorem coordCubic_apply (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (coordCubic m).1 x = x m := rfl

/-- The blossom of the `m`-th coordinate function is the arithmetic mean `(p₁ m + p₂ m + p₃ m) / 3`.
-/
@[simp, grind =]
theorem cubicBlossom_coordCubic (m : Fin 2) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom (coordCubic m) p₁ p₂ p₃ = (p₁ m + p₂ m + p₃ m) / 3 := by
  let B : E2 → E2 → E2 → ℝ := fun a b c ↦ (a m + b m + c m) / 3
  have hsymm : ∀ (π : Equiv.Perm (Fin 3)) (p : Fin 3 → E2),
      B (p 0) (p 1) (p 2) = B (p (π 0)) (p (π 1)) (p (π 2)) := fun π p ↦ by
    dsimp [B]
    have hsum : ∑ i : Fin 3, p (π i) m = ∑ i : Fin 3, p i m :=
      Equiv.sum_comp π (fun i ↦ p i m)
    simp only [Fin.sum_univ_three] at hsum
    linarith
  have heq : B = cubicBlossom (coordCubic m) :=
    eq_cubicBlossom_of_symm_affine_diag (coordCubic m) B hsymm
      (fun p q a b α ↦ by simp [B]; ring) (fun p ↦ by simp [B]; ring)
  exact congrArg (fun f : E2 → E2 → E2 → ℝ ↦ f p₁ p₂ p₃) heq.symm

end CubicBlossom

/-! ### 2. Barycentric Coordinates and Bernstein--Bézier Tensor Representation -/

section BernsteinBezier

/-- The canonical `AffineBasis (Fin 3) ℝ` associated with a planar affine triangle. -/
noncomputable def triangleAffineBasis (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨T.points, T.independent,
    (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one T.independent).mpr (by simp)⟩

theorem triangleAffineBasis_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triangleAffineBasis T =
      ⟨T.points, T.independent,
        (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one T.independent).mpr
          (by simp)⟩ := rfl

@[simp, grind =]
theorem triangleAffineBasis_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    triangleAffineBasis T i = T.points i := rfl

/-- The `i`-th global affine barycentric coordinate map `EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ`
associated with a planar triangle `T`. -/
noncomputable def baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  (triangleAffineBasis T).coord i

theorem baryCoord_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    baryCoord T i = (triangleAffineBasis T).coord i := rfl

@[simp, grind =]
theorem baryCoord_apply_point (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    baryCoord T i (T.points j) = if i = j then 1 else 0 := by
  simpa [baryCoord_def] using (triangleAffineBasis T).coord_apply i j

@[simp]
theorem sum_baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, baryCoord T i x = 1 :=
  (triangleAffineBasis T).sum_coord_apply_eq_one x

@[simp]
theorem sum_baryCoord_smul (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, baryCoord T i x • T.points i = x := by
  simpa [baryCoord_def] using (triangleAffineBasis T).linear_combination_coord_eq_self x

/-- A point lies in `T.closedSimplex` iff all three barycentric coordinates are nonnegative. -/
theorem mem_closedSimplex_iff_baryCoord_nonneg
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ T.closedSimplex ↔ ∀ i : Fin 3, 0 ≤ baryCoord T i x := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, hw0, hw1, hwx⟩ := (T.mem_closedSimplex_iff).mp hx
    have hEq := T.barycentric_coords_injective hw1 (sum_baryCoord T x)
      (hwx.trans (sum_baryCoord_smul T x).symm)
    intro i
    rw [← congrFun hEq i]
    exact hw0 i
  · exact (T.mem_closedSimplex_iff).mpr
      ⟨fun i ↦ baryCoord T i x, h, sum_baryCoord T x, sum_baryCoord_smul T x⟩

/-- Any barycentric coordinate map `baryCoord T k` vanishes on the affine span of the opposite
two vertices. -/
theorem baryCoord_eq_zero_of_mem_affineSpan_pair
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {i j k : Fin 3}
    (hki : k ≠ i) (hkj : k ≠ j) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ affineSpan ℝ ({T.points i, T.points j} : Set (EuclideanSpace ℝ (Fin 2)))) :
    baryCoord T k x = 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [← ht, AffineMap.apply_lineMap, baryCoord_apply_point, baryCoord_apply_point,
    ite_eq_right hki, ite_eq_right hkj]
  simp

/-- **Cubic Bernstein--Bézier tensor expansion** of `P ∈ polyFun2 3` on a planar triangle `T`. -/
theorem polyFun2_eq_sum_baryCoord_cubicBlossom
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (P : SimplexSpline.polyFun2 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    P.1 x = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      baryCoord T a x * baryCoord T b x * baryCoord T c x *
        cubicBlossom P (T.points a) (T.points b) (T.points c) := by
  conv_lhs =>
    rw [← cubicBlossom_diag P x, ← sum_baryCoord_smul T x]
  rw [cubicBlossom_sum_smul_fst Finset.univ (fun a ↦ baryCoord T a x) T.points (sum_baryCoord T x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cubicBlossom_sum_smul_snd Finset.univ (fun b ↦ baryCoord T b x) T.points (sum_baryCoord T x),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [cubicBlossom_sum_smul_thd Finset.univ (fun c ↦ baryCoord T c x) T.points (sum_baryCoord T x),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ by
    ring

lemma bezier_sum_mem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
      SimplexSpline.affineToMvPoly (baryCoord T a) *
        SimplexSpline.affineToMvPoly (baryCoord T b) *
        SimplexSpline.affineToMvPoly (baryCoord T d) *
        MvPolynomial.C (c a b d)) ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 := by
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.sum_mem _ fun d _ ↦ ?_
  rw [MvPolynomial.mem_restrictTotalDegree]
  have hdeg := fun i ↦ SimplexSpline.totalDegree_affineToMvPoly_le (baryCoord T i)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  exact (add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
    (add_le_add (hdeg a) (hdeg b))) (hdeg d)).trans (by norm_num)

/-- Construct a cubic polynomial in `SimplexSpline.polyFun2 3` from its Bernstein--Bézier
tensor `c : Fin 3 → Fin 3 → Fin 3 → ℝ` on triangle `T`. -/
noncomputable def cubicOfBezier (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : Fin 3 → Fin 3 → Fin 3 → ℝ) : SimplexSpline.polyFun2 3 :=
  ⟨SimplexSpline.polyEval2
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
        SimplexSpline.affineToMvPoly (baryCoord T a) *
          SimplexSpline.affineToMvPoly (baryCoord T b) *
          SimplexSpline.affineToMvPoly (baryCoord T d) *
          MvPolynomial.C (c a b d)),
    SimplexSpline.mem_polyFun2_iff.mpr ⟨_, bezier_sum_mem T c, rfl⟩⟩

theorem cubicOfBezier_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (cubicOfBezier T c).1 = SimplexSpline.polyEval2
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
        SimplexSpline.affineToMvPoly (baryCoord T a) *
          SimplexSpline.affineToMvPoly (baryCoord T b) *
          SimplexSpline.affineToMvPoly (baryCoord T d) *
          MvPolynomial.C (c a b d)) := rfl

@[simp, grind =]
theorem cubicOfBezier_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (cubicOfBezier T c).1 x = ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
      baryCoord T a x * baryCoord T b x * baryCoord T d x * c a b d := by
  rw [cubicOfBezier_def]
  simp only [map_sum, Finset.sum_apply, SimplexSpline.polyEval2_mul,
    SimplexSpline.polyEval2_affineToMvPoly]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  rw [SimplexSpline.polyEval2_apply, MvPolynomial.eval_C]

private lemma perm_fin3_eq_pt {α : Sort*} (f : E2 → E2 → E2 → α)
    (hcyc : ∀ a b c, f b c a = f a b c) (hsw : ∀ a b c, f a c b = f a b c)
    (K : Fin 3 → E2) (σ : Equiv.Perm (Fin 3)) :
    f (K (σ 0)) (K (σ 1)) (K (σ 2)) = f (K 0) (K 1) (K 2) := by
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  generalize σ 0 = x at h01 h02; generalize σ 1 = y at h01 h12; generalize σ 2 = z at h02 h12
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h01 h02 h12 ⊢ <;>
    (first
      | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
      | exact hsw _ _ _ | exact hcyc _ _ _ | exact (hcyc _ _ _).symm
      | exact (hsw _ _ _).trans (hcyc _ _ _) | exact (hsw _ _ _).trans (hcyc _ _ _).symm)

/-- Evaluating `cubicBlossom` of `cubicOfBezier T c` at vertices `(a, b, d)` recovers `c a b d`
for any symmetric 3-tensor `c`. -/
theorem cubicBlossom_cubicOfBezier (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (hc : ∀ a b d, c a b d = c b a d ∧ c a b d = c a d b)
    (a b d : Fin 3) :
    cubicBlossom (cubicOfBezier T c) (T.points a) (T.points b) (T.points d) = c a b d := by
  let B : E2 → E2 → E2 → ℝ := fun p₁ p₂ p₃ ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    baryCoord T i p₁ * baryCoord T j p₂ * baryCoord T k p₃ * c i j k
  have h12 : ∀ p₁ p₂ p₃, B p₁ p₂ p₃ = B p₂ p₁ p₃ := fun p₁ p₂ p₃ ↦ by
    dsimp only [B]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hc i j k).1]; ring
  have h23 : ∀ p₁ p₂ p₃, B p₁ p₂ p₃ = B p₁ p₃ p₂ := fun p₁ p₂ p₃ ↦ by
    dsimp only [B]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hc i j k).2]; ring
  have hcyc : ∀ p₁ p₂ p₃, B p₂ p₃ p₁ = B p₁ p₂ p₃ := fun p₁ p₂ p₃ ↦ by
    rw [← h23 p₂ p₁ p₃, ← h12 p₁ p₂ p₃]
  have hsymm : ∀ (π : Equiv.Perm (Fin 3)) (p : Fin 3 → E2),
      B (p 0) (p 1) (p 2) = B (p (π 0)) (p (π 1)) (p (π 2)) := fun π p ↦
    (perm_fin3_eq_pt B hcyc (fun x y z ↦ (h23 x y z).symm) p π).symm
  have haff : ∀ p q p₂ p₃ α, B ((1 - α) • p + α • q) p₂ p₃ =
      (1 - α) * B p p₂ p₃ + α * B q p₂ p₃ := fun p q p₂ p₃ α ↦ by
    dsimp only [B]
    have hline : ∀ i : Fin 3,
        baryCoord T i ((1 - α) • p + α • q) =
          (1 - α) * baryCoord T i p + α * baryCoord T i q := fun i ↦ by
      simpa [AffineMap.lineMap_apply_module] using
        (baryCoord T i).apply_lineMap p q α
    simp_rw [hline]
    have hterm : ∀ i j k : Fin 3,
        ((1 - α) * baryCoord T i p + α * baryCoord T i q) * baryCoord T j p₂ *
            baryCoord T k p₃ * c i j k =
          (1 - α) * (baryCoord T i p * baryCoord T j p₂ * baryCoord T k p₃ * c i j k) +
            α * (baryCoord T i q * baryCoord T j p₂ * baryCoord T k p₃ * c i j k) :=
      fun _ _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB : B = cubicBlossom (cubicOfBezier T c) :=
    eq_cubicBlossom_of_symm_affine_diag (cubicOfBezier T c) B hsymm haff
      (fun p ↦ (cubicOfBezier_apply T c p).symm)
  rw [← hB]
  dsimp only [B]
  simp only [baryCoord_apply_point, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp

/-- **Cubic blossom unisolvency**: two cubic polynomials in `SimplexSpline.polyFun2 3` coincide iff
their blossoms agree on all 27 ordered triples of vertices of `T`. -/
theorem polyFun2_eq_iff_cubicBlossom_points
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P Q : SimplexSpline.polyFun2 3} :
    P = Q ↔ ∀ a b d : Fin 3,
      cubicBlossom P (T.points a) (T.points b) (T.points d) =
        cubicBlossom Q (T.points a) (T.points b) (T.points d) := by
  refine ⟨fun h a b d ↦ by rw [h], fun h ↦ Subtype.ext <| funext fun x ↦ ?_⟩
  rw [polyFun2_eq_sum_baryCoord_cubicBlossom T P x, polyFun2_eq_sum_baryCoord_cubicBlossom T Q x]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun d _ ↦ by rw [h a b d]

/-- **Bernstein--Bézier nonnegativity**: if all 27 blossom values of `P` at vertices of `T` are
nonnegative, then `P.1 x ≥ 0` on `T.closedSimplex`. -/
theorem polyFun2_nonneg_on_closedSimplex_of_cubicBlossom_nonneg
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {P : SimplexSpline.polyFun2 3}
    (hnonneg : ∀ a b d : Fin 3, 0 ≤ cubicBlossom P (T.points a) (T.points b) (T.points d)) :
    ∀ x ∈ T.closedSimplex, 0 ≤ P.1 x := fun x hx ↦ by
  have hb := (mem_closedSimplex_iff_baryCoord_nonneg T).mp hx
  rw [polyFun2_eq_sum_baryCoord_cubicBlossom T P x]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun d _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hb a) (hb b)) (hb d)) (hnonneg a b d)

end BernsteinBezier

/-! ### 3. Derivative--Blossom Identities and Finite Closed-Cover $C^m$ Gluing -/

section DerivativesAndGluing

lemma blossom_line_cubic (P : SimplexSpline.polyFun2 3)
    (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    P.1 (x + t • (y - x)) =
      P.1 x + 3 * (cubicBlossom P x x y - P.1 x) * t +
        3 * (P.1 x - 2 * cubicBlossom P x x y + cubicBlossom P x y y) * t ^ 2 +
        (P.1 y - 3 * cubicBlossom P x y y + 3 * cubicBlossom P x x y - P.1 x) * t ^ 3 := by
  have hpt : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hpt, ← cubicBlossom_diag P]
  have hexp := tri_affine_diag_expand (cubicBlossom P)
    (fun p q p₂ p₃ α ↦ cubicBlossom_affine_fst P p q p₂ p₃ α)
    (fun p₁ p q p₃ α ↦ cubicBlossom_affine_snd P p₁ p q p₃ α)
    (fun p₁ p₂ p q α ↦ cubicBlossom_affine_thd P p₁ p₂ p q α)
    (fun a b c ↦ cubicBlossom_comm12 P a b c)
    (fun a b c ↦ cubicBlossom_comm23 P a b c) x y t
  rw [hexp, cubicBlossom_diag, cubicBlossom_diag]
  ring

/-- First-derivative blossom identity:
$\mathcal{B}[P](x, x, y) = P(x) + \frac{1}{3} DP(x)(y - x)$. -/
theorem cubicBlossom_two_same_eq_fderiv (P : SimplexSpline.polyFun2 3)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P x x y = P.1 x + (1 / 3 : ℝ) * fderiv ℝ P.1 x (y - x) := by
  let v := y - x
  let φ : ℝ → E2 := fun t ↦ x + t • v
  let g : ℝ → ℝ := fun t ↦ P.1 (φ t)
  have hφ : HasDerivAt φ v 0 := by
    change HasDerivAt (fun t : ℝ ↦ x + t • v) v 0
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg1 : HasDerivAt g (fderiv ℝ P.1 x v) 0 := by
    have hd := ((SimplexSpline.contDiff_of_mem_polyFun2 P.2).differentiable (by simp) x).hasFDerivAt
    have h0 : φ 0 = x := by simp [φ]
    have hd0 : HasFDerivAt P.1 (fderiv ℝ P.1 x) (φ 0) := h0 ▸ hd
    exact hd0.comp_hasDerivAt 0 hφ
  have hg2 : HasDerivAt g (3 * (cubicBlossom P x x y - P.1 x)) 0 := by
    have hfun : g = fun t ↦ P.1 x + 3 * (cubicBlossom P x x y - P.1 x) * t +
        3 * (P.1 x - 2 * cubicBlossom P x x y + cubicBlossom P x y y) * t ^ 2 +
        (P.1 y - 3 * cubicBlossom P x y y + 3 * cubicBlossom P x x y - P.1 x) * t ^ 3 :=
      funext fun t ↦ blossom_line_cubic P x y t
    rw [hfun]
    have d0 := hasDerivAt_const (0 : ℝ) (P.1 x)
    have d1 := (hasDerivAt_id (0 : ℝ)).const_mul (3 * (cubicBlossom P x x y - P.1 x))
    have d2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul
      (3 * (P.1 x - 2 * cubicBlossom P x x y + cubicBlossom P x y y))
    have d3 := (hasDerivAt_pow 3 (0 : ℝ)).const_mul
      (P.1 y - 3 * cubicBlossom P x y y + 3 * cubicBlossom P x x y - P.1 x)
    have h123 : HasDerivAt (fun t : ℝ ↦ P.1 x + 3 * (cubicBlossom P x x y - P.1 x) * t +
        3 * (P.1 x - 2 * cubicBlossom P x x y + cubicBlossom P x y y) * t ^ 2 +
        (P.1 y - 3 * cubicBlossom P x y y + 3 * cubicBlossom P x x y - P.1 x) * t ^ 3)
        (0 + 3 * (cubicBlossom P x x y - P.1 x) * 1 +
          3 * (P.1 x - 2 * cubicBlossom P x x y + cubicBlossom P x y y) * (2 * (0 : ℝ) ^ 1) +
          (P.1 y - 3 * cubicBlossom P x y y + 3 * cubicBlossom P x x y - P.1 x) *
            (3 * (0 : ℝ) ^ 2)) 0 :=
      (d0.fun_add d1).fun_add d2 |>.fun_add d3
    simpa using h123
  have heq := hg1.unique hg2
  linarith

/-- Scaled first-derivative blossom identity used by vertex functionals:
$\mathcal{B}[P](v, v, v + 3(q - v)) = P(v) + DP(v)(q - v)$. -/
theorem cubicBlossom_two_same_three_smul (P : SimplexSpline.polyFun2 3)
    (v q : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P v v (v + (3 : ℝ) • (q - v)) = P.1 v + fderiv ℝ P.1 v (q - v) := by
  rw [cubicBlossom_two_same_eq_fderiv, add_sub_cancel_left, map_smul, smul_eq_mul]
  ring

private lemma six_mul_blossom_diag_eq_iteratedFDeriv_two (P : SimplexSpline.polyFun2 3)
    {x : E2} (hx0 : P.1 x = 0) (hx1 : fderiv ℝ P.1 x = 0) (y : E2) :
    6 * cubicBlossom P x y y = iteratedFDeriv ℝ 2 P.1 x ![y - x, y - x] := by
  let v := y - x
  let φ : ℝ → E2 := fun t ↦ x + t • v
  let g : ℝ → ℝ := fun t ↦ P.1 (φ t)
  have hxy0 : cubicBlossom P x x y = 0 := by
    rw [cubicBlossom_two_same_eq_fderiv, hx0, hx1]; simp
  have hgfun : g = fun t ↦ 3 * cubicBlossom P x y y * t ^ 2 +
      (P.1 y - 3 * cubicBlossom P x y y) * t ^ 3 := funext fun t ↦ by
    have h := blossom_line_cubic P x y t
    rw [hx0, hxy0] at h
    simpa [g, φ, v] using h.trans (by ring)
  have hderiv_g : deriv g = fun t ↦ 6 * cubicBlossom P x y y * t +
      3 * (P.1 y - 3 * cubicBlossom P x y y) * t ^ 2 := funext fun t ↦ by
    rw [hgfun]
    have d2 := (hasDerivAt_pow 2 t).const_mul (3 * cubicBlossom P x y y)
    have d3 := (hasDerivAt_pow 3 t).const_mul (P.1 y - 3 * cubicBlossom P x y y)
    have hd : HasDerivAt (fun s : ℝ ↦ 3 * cubicBlossom P x y y * s ^ 2 +
        (P.1 y - 3 * cubicBlossom P x y y) * s ^ 3)
        (6 * cubicBlossom P x y y * t + 3 * (P.1 y - 3 * cubicBlossom P x y y) * t ^ 2) t := by
      convert d2.fun_add d3 using 1; ring
    exact hd.deriv
  have hd_g0 : HasDerivAt (deriv g) (6 * cubicBlossom P x y y) 0 := by
    rw [hderiv_g]
    have d1 := (hasDerivAt_id (0 : ℝ)).const_mul (6 * cubicBlossom P x y y)
    have d2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * (P.1 y - 3 * cubicBlossom P x y y))
    have hd := d1.fun_add d2
    simpa using hd
  have hderiv_fderiv : deriv g = fun t ↦ fderiv ℝ P.1 (φ t) v := funext fun t ↦ by
    have hφt : HasDerivAt φ v t := by
      change HasDerivAt (fun s : ℝ ↦ x + s • v) v t
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hPt := ((SimplexSpline.contDiff_of_mem_polyFun2 P.2).differentiable (by simp)
      (φ t)).hasFDerivAt
    exact (hPt.comp_hasDerivAt t hφt).deriv
  have hd_fderiv0 : HasDerivAt (deriv g) (iteratedFDeriv ℝ 2 P.1 x ![v, v]) 0 := by
    rw [hderiv_fderiv]
    have hCd : ContDiff ℝ 2 P.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P.2).of_le le_top
    have hF' : DifferentiableAt ℝ (fderiv ℝ P.1) x :=
      ((hCd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        one_ne_zero) x
    have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ P.1 z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ P.1) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hF'.hasFDerivAt
    have hφ0 : HasDerivAt φ v 0 := by
      change HasDerivAt (fun s : ℝ ↦ x + s • v) v 0
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h0 : φ 0 = x := by simp [φ]
    have hcomp0 : HasFDerivAt (fun z ↦ fderiv ℝ P.1 z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ P.1) x)) (φ 0) := h0 ▸ hcomp
    have hder := hcomp0.comp_hasDerivAt 0 hφ0
    have heq : (fun z ↦ fderiv ℝ P.1 z v) ∘ φ = fun t ↦ fderiv ℝ P.1 (φ t) v := rfl
    rw [heq] at hder
    have hval : fderiv ℝ (fderiv ℝ P.1) x v v = iteratedFDeriv ℝ 2 P.1 x ![v, v] := by
      simp [iteratedFDeriv_two_apply]
    simpa [hval] using hder
  exact hd_g0.unique hd_fderiv0

/-- Second-derivative blossom identity when $P(x) = 0$ and $DP(x) = 0$:
$\mathcal{B}[P](x, y_1, y_2) = \frac{1}{6} D^2 P(x)(y_1 - x, y_2 - x)$. -/
theorem cubicBlossom_one_same_eq_iteratedFDeriv_two (P : SimplexSpline.polyFun2 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : P.1 x = 0) (hx1 : fderiv ℝ P.1 x = 0)
    (y₁ y₂ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom P x y₁ y₂ = (1 / 6 : ℝ) * iteratedFDeriv ℝ 2 P.1 x ![y₁ - x, y₂ - x] := by
  let v₁ := y₁ - x
  let v₂ := y₂ - x
  let L : E2 → E2 → ℝ := fun u w ↦ cubicBlossom P x (x + u) (x + w)
  have hL_add1 : ∀ u₁ u₂ w, L (u₁ + u₂) w = L u₁ w + L u₂ w := fun u₁ u₂ w ↦ by
    have h : x + (u₁ + u₂) =
        (1 - (1 / 2 : ℝ)) • (x + (2 : ℝ) • u₁) + (1 / 2 : ℝ) • (x + (2 : ℝ) • u₂) := by
      ext i; simp; ring
    have h1 : x + (2 : ℝ) • u₁ = (1 - (2 : ℝ)) • x + (2 : ℝ) • (x + u₁) := by
      rw [sub_smul, one_smul, smul_add]; abel
    have h2 : x + (2 : ℝ) • u₂ = (1 - (2 : ℝ)) • x + (2 : ℝ) • (x + u₂) := by
      rw [sub_smul, one_smul, smul_add]; abel
    dsimp only [L]
    rw [h, cubicBlossom_affine_snd, h1, cubicBlossom_affine_snd, h2, cubicBlossom_affine_snd]
    have hxz : cubicBlossom P x x (x + w) = 0 := by
      rw [cubicBlossom_two_same_eq_fderiv, hx0, hx1]; simp
    rw [hxz]
    ring
  have hL_symm : ∀ u w, L u w = L w u := fun u w ↦ cubicBlossom_comm23 P x (x + u) (x + w)
  have hL_add2 : ∀ u w₁ w₂, L u (w₁ + w₂) = L u w₁ + L u w₂ := fun u w₁ w₂ ↦ by
    rw [hL_symm, hL_add1, hL_symm w₁ u, hL_symm w₂ u]
  have hB_exp : L (v₁ + v₂) (v₁ + v₂) = L v₁ v₁ + 2 * L v₁ v₂ + L v₂ v₂ := by
    rw [hL_add1, hL_add2, hL_add2, hL_symm v₂ v₁]; ring
  have hdiag : ∀ u, 6 * L u u = iteratedFDeriv ℝ 2 P.1 x ![u, u] := fun u ↦ by
    simpa [L, v₁, v₂] using six_mul_blossom_diag_eq_iteratedFDeriv_two P hx0 hx1 (x + u)
  let M := iteratedFDeriv ℝ 2 P.1 x
  have hM_symm : M ![v₂, v₁] = M ![v₁, v₂] :=
    (((SimplexSpline.contDiff_of_mem_polyFun2 P.2).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt.isSymmSndFDerivAt
      (by simp)).iteratedFDeriv_cons
  have hM_exp : M ![v₁ + v₂, v₁ + v₂] = M ![v₁, v₁] + 2 * M ![v₁, v₂] + M ![v₂, v₂] := by
    have h0 : ∀ a, (![v₁ + v₂, a] : Fin 2 → E2) = Function.update ![v₁, a] 0 (v₁ + v₂) :=
      fun a ↦ by ext i; fin_cases i <;> rfl
    have h01 : ∀ a, Function.update ![v₁, a] 0 v₁ = ![v₁, a] := fun a ↦ by
      ext i; fin_cases i <;> rfl
    have h02 : ∀ a, Function.update ![v₁, a] 0 v₂ = ![v₂, a] := fun a ↦ by
      ext i; fin_cases i <;> rfl
    have h1 : ∀ a, (![a, v₁ + v₂] : Fin 2 → E2) = Function.update ![a, v₁] 1 (v₁ + v₂) :=
      fun a ↦ by ext i; fin_cases i <;> rfl
    have h11 : ∀ a, Function.update ![a, v₁] 1 v₁ = ![a, v₁] := fun a ↦ by
      ext i; fin_cases i <;> rfl
    have h12 : ∀ a, Function.update ![a, v₁] 1 v₂ = ![a, v₂] := fun a ↦ by
      ext i; fin_cases i <;> rfl
    rw [h0, M.map_update_add, h01, h02, h1, h1, M.map_update_add, M.map_update_add,
      h11, h12, h11, h12, hM_symm]
    ring
  have hpol : 6 * L v₁ v₂ = M ![v₁, v₂] := by
    have e1 := hdiag (v₁ + v₂)
    have e2 := hdiag v₁
    have e3 := hdiag v₂
    rw [hB_exp, hM_exp] at e1
    linarith
  have hv1 : x + v₁ = y₁ := by simp [v₁]
  have hv2 : x + v₂ = y₂ := by simp [v₂]
  have hLval : L v₁ v₂ = cubicBlossom P x y₁ y₂ := by simp [L, hv1, hv2]
  linarith

/-- Any union of closed planar triangles satisfies `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_iUnion_closedSimplex {κ : Type*}
    (G : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    UniqueDiffOn ℝ (⋃ k : κ, (G k).closedSimplex) := by
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  have hud : UniqueDiffOn ℝ (G k).closedSimplex :=
    uniqueDiffOn_convex (G k).convex_closedSimplex (G k).openSimplex_nonempty
  exact (hud x hk).mono (Set.subset_iUnion (fun j ↦ (G j).closedSimplex) k)

private lemma hasFDerivWithinAt_finset_biUnion {κ : Type*} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : Finset κ)
    (A : κ → Set E2) (f : E2 → F) (L : E2 →L[ℝ] F) (x : E2)
    (h : ∀ k ∈ T, HasFDerivWithinAt f L (A k) x) :
    HasFDerivWithinAt f L (⋃ k ∈ T, A k) x := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hset : (⋃ k ∈ insert a s, A k) = A a ∪ ⋃ k ∈ s, A k := by
      ext y; simp [Finset.mem_insert]
    rw [hset]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma contDiffOn_iUnion_closedSimplex_vec {κ : Type*} [Finite κ]
    (G : κ → Affine.Triangle ℝ E2) :
    ∀ (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : E2 → F} {P : κ → E2 → F},
      (∀ k, ContDiff ℝ m (P k)) →
      (∀ k, ∀ x ∈ (G k).closedSimplex, f x = P k x) →
      (∀ k₁ k₂, ∀ n ≤ m, ∀ x ∈ (G k₁).closedSimplex ∩ (G k₂).closedSimplex,
        iteratedFDeriv ℝ n (P k₁) x = iteratedFDeriv ℝ n (P k₂) x) →
      ContDiffOn ℝ m f (⋃ k : κ, (G k).closedSimplex)
  | 0, F, _, _, f, P, hP, hf, _ => by
    cases nonempty_fintype κ
    rw [Nat.cast_zero, contDiffOn_zero]
    have hlf : LocallyFinite fun k : κ ↦ (G k).closedSimplex := fun x ↦
      ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
    exact hlf.continuousOn_iUnion (fun k ↦ (G k).isClosed_closedSimplex)
      fun k ↦ (hP k).continuous.continuousOn.congr (hf k)
  | m + 1, F, _, _, f, P, hP, hf, hedge => by
    classical
    cases nonempty_fintype κ
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
    rw [hcast, contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_iUnion_closedSimplex G)]
    let S : Set E2 := ⋃ k : κ, (G k).closedSimplex
    let g : E2 → E2 →L[ℝ] F := fun x ↦
      if hx : x ∈ S then fderiv ℝ (P (Classical.choose (Set.mem_iUnion.mp hx))) x else 0
    have hg_eq : ∀ (k : κ) {x : E2}, x ∈ (G k).closedSimplex → fderiv ℝ (P k) x = g x :=
      fun k x hx ↦ by
        have hxS : x ∈ S := Set.mem_iUnion.mpr ⟨k, hx⟩
        simp only [g, dite_eq_left hxS]
        have h1 := hedge k (Classical.choose (Set.mem_iUnion.mp hxS)) 1 (by omega) x
          ⟨hx, Classical.choose_spec (Set.mem_iUnion.mp hxS)⟩
        ext v
        simpa [iteratedFDeriv_one_apply] using congrArg (fun M ↦ M ![v]) h1
    have hhas : ∀ x ∈ S, HasFDerivWithinAt f (g x) S x := fun x hxS ↦ by
      let J : Finset κ := Finset.univ.filter fun k ↦ x ∉ (G k).closedSimplex
      let K : Finset κ := Finset.univ.filter fun k ↦ x ∈ (G k).closedSimplex
      let U : Set E2 := (⋃ k ∈ J, (G k).closedSimplex)ᶜ
      have hU_open : IsOpen U :=
        (J.finite_toSet.isClosed_biUnion fun k _ ↦ (G k).isClosed_closedSimplex).isOpen_compl
      have hxU : x ∈ U := by
        simp only [U, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and, J,
          Finset.mem_filter, Finset.mem_univ, true_and]
        intro k hk
        exact hk
      have hK_has : ∀ k ∈ K, HasFDerivWithinAt f (g x) (G k).closedSimplex x := fun k hk ↦ by
        have hxk : x ∈ (G k).closedSimplex := (Finset.mem_filter.mp hk).2
        have hd : HasFDerivWithinAt (P k) (g x) (G k).closedSimplex x := by
          rw [← hg_eq k hxk]
          exact ((hP k).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
        exact hd.congr (fun y hy ↦ hf k y hy) (hf k x hxk)
      have hUnion : HasFDerivWithinAt f (g x) (⋃ k ∈ K, (G k).closedSimplex) x :=
        hasFDerivWithinAt_finset_biUnion K (fun k ↦ (G k).closedSimplex) f (g x) x hK_has
      have hsub : S ∩ U ⊆ ⋃ k ∈ K, (G k).closedSimplex := fun y ⟨hyS, hyU⟩ ↦ by
        obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp hyS
        have hkJ : k ∉ J := fun hk ↦ hyU (Set.mem_iUnion₂.mpr ⟨k, hk, hyk⟩)
        have hxk : x ∈ (G k).closedSimplex := by
          by_contra hnot
          exact hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩)
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩, hyk⟩
      exact (hasFDerivWithinAt_inter (hU_open.mem_nhds hxU)).mp (hUnion.mono hsub)
    refine ⟨fun x hx ↦ (hhas x hx).differentiableWithinAt, fun hω ↦ absurd hω (by simp), ?_⟩
    have hfd : ∀ k, ∀ x ∈ (G k).closedSimplex,
        fderivWithin ℝ f S x = fderiv ℝ (P k) x := fun k x hx ↦ by
      have hxS : x ∈ S := Set.mem_iUnion.mpr ⟨k, hx⟩
      rw [(hhas x hxS).fderivWithin (uniqueDiffOn_iUnion_closedSimplex G x hxS), hg_eq k hx]
    exact contDiffOn_iUnion_closedSimplex_vec G m
      (fun k ↦ (hP k).fderiv_right (by norm_cast : (m : WithTop ℕ∞) + 1 ≤ m + 1)) hfd
      fun k₁ k₂ n hn x hx ↦ (continuousMultilinearCurryRightEquiv' ℝ n E2 F).symm.injective <| by
        simpa [iteratedFDeriv_succ_eq_comp_right] using hedge k₁ k₂ (n + 1) (by omega) x hx

/-- **Finite closed-cover $C^m$ gluing equivalence** on planar triangles: a function agreeing
with $C^m$ functions $P_k$ on each `(G k).closedSimplex` is `ContDiffOn ℝ m` on
`⋃ k, (G k).closedSimplex` iff all iterated derivatives up to order `m` match on pairwise
triangle intersections. -/
theorem contDiffOn_iUnion_closedSimplex_iff {κ : Type*} [Finite κ]
    (G : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {P : κ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hP : ∀ k, ContDiff ℝ m (P k)) (hf : ∀ k, ∀ x ∈ (G k).closedSimplex, f x = P k x) :
    ContDiffOn ℝ m f (⋃ k : κ, (G k).closedSimplex) ↔
      ∀ k₁ k₂, ∀ n ≤ m, ∀ x ∈ (G k₁).closedSimplex ∩ (G k₂).closedSimplex,
        iteratedFDeriv ℝ n (P k₁) x = iteratedFDeriv ℝ n (P k₂) x := by
  refine ⟨fun hcd k₁ k₂ n hn x ⟨hx₁, hx₂⟩ ↦ ?_,
    fun hedge ↦ contDiffOn_iUnion_closedSimplex_vec G m hP hf hedge⟩
  have hud : ∀ k, UniqueDiffOn ℝ (G k).closedSimplex := fun k ↦
    uniqueDiffOn_convex (G k).convex_closedSimplex (G k).openSimplex_nonempty
  have hsub : ∀ k, (G k).closedSimplex ⊆ ⋃ j : κ, (G j).closedSimplex := fun k ↦
    Set.subset_iUnion (fun j ↦ (G j).closedSimplex) k
  have hcd_le : ContDiffOn ℝ n f (⋃ j : κ, (G j).closedSimplex) :=
    hcd.of_le (by exact_mod_cast hn)
  have hside : ∀ k, x ∈ (G k).closedSimplex →
      iteratedFDeriv ℝ n (P k) x =
        iteratedFDerivWithin ℝ n f (⋃ j : κ, (G j).closedSimplex) x := fun k hx ↦ by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv (hud k)
          (((hP k).of_le (by exact_mod_cast hn)).contDiffAt) hx,
      ← iteratedFDerivWithin_congr (fun y hy ↦ hf k y hy) hx,
      iteratedFDerivWithin_subset (hsub k) (hud k) (uniqueDiffOn_iUnion_closedSimplex G)
        hcd_le hx]
  exact (hside k₁ hx₁).trans (hside k₂ hx₂).symm

end DerivativesAndGluing

end Papers.arxiv_2411_05170
