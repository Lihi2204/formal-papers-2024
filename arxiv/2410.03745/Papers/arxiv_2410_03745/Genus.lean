module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini
public import Papers.arxiv_2410_03745.AbelGamma
public import TauCeti.FieldTheory.FunctionField.Different.PlaneCurve
public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison
public import TauCeti.FieldTheory.FunctionField.Differential.Dimension

import PaperLib.AlgebraicGeometry.Toric.NormalSeparated
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalDegree
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.LaurentSeries.Level.FiniteExtensionValuation
import TauCeti.RingTheory.LaurentSeries.Puiseux.FiniteExtension

/-!
# Relation of $\gamma$ to the Genus and Holomorphic Differentials

Formalization of Section 5.3 (Theorem 5.8) and Section 5.4
(`\label{HoloDiff}`, eq. (5.12) `\label{AbelHoloform}`) of David A. Cox, *Notes on Three Formulas
of Abel* (`arXiv:2410.03745v1`). Function-field holomorphicity, dimension equality, and
initial-form distinctness of Puiseux highest terms (including principal $A$-determinant face
nondegeneracy) are proved under standard Lean axioms; generic toric genus and
holomorphic-differential results additionally use the published external theorem
`PaperLib.AlgebraicGeometry.khovanskii_toricPolygonCurve_bertini`.

## Main declarations
- `curveFacetPolyhedron_eq`, `abel_gamma_eq_genus_generic`: facet polyhedron presentation of
  $P(\chi_0)$ and generic equality $g = \gamma$ with Abel's formula (1.6) on $X_P$ (Theorem 5.8).
- `abelWeilDifferential`, `abelWeilDifferentialSpace`, `placeInftyToPuiseux`,
  `abelWeilDifferentialSpace_le_holomorphic`, `abelWeilDifferentialSpace_eq_holomorphic`: Abel's
  differentials (5.12), Puiseux place embeddings at $\infty$, holomorphicity, and $g = \gamma$
  equality with $\Omega_F(0)$.
- `hasDistinctHighestTerms_of_toricInitialForm`, `abel_holomorphic_differentials_generic`:
  Khovanskii face smoothness implies distinct Puiseux highest terms and generic equality with
  $\Omega_F(0)$.

## Source correspondence
- Theorem 5.8 (`\label{gammagenus}`, `main.tex:1545-1555`): `abel_gamma_eq_genus_generic`.
- Section 5.4 (`\label{HoloDiff}`, `\eqref{AbelHoloform}`, `main.tex:1557-1570`):
  `abelWeilDifferential`, `abelWeilDifferentialSpace`, `placeInftyToPuiseux`,
  `abelWeilDifferentialSpace_le_holomorphic`, `abelWeilDifferentialSpace_eq_holomorphic`,
  `hasDistinctHighestTerms_of_toricInitialForm`, `abel_holomorphic_differentials_generic`.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745

open CategoryTheory Multiplicative Polynomial MvPolynomial Set TauCeti TauCeti.Toric
open scoped Polynomial.Bivariate LaurentSeries IntermediateField WithZero

/-! ### Section 1: Facet Polyhedron of $P(\chi_0)$ and Theorem 5.8 -/

section ToricGenus
open AlgebraicGeometry PaperLib.AlgebraicGeometry
variable {K : Type*} [Field K]

/-- Finite set $L = P(\chi_0) \cap \mathbb{Z}^2$ of lattice points in $P(\chi_0)$. -/
def curveFacetLatticePoints (χ₀ : MvPolynomial (Fin 2) K) : Finset (Fin 2 → ℤ) :=
  let M := (bivarPoly χ₀).support.sup fun j ↦ ((bivarPoly χ₀).coeff j).natDegree
  @Finset.filter _ (fun m ↦ intCastVec m ∈ curveNewtonPolygon χ₀)
    (fun _ ↦ Classical.propDecidable _)
    ((Finset.range (M + 1) ×ˢ Finset.range ((bivarPoly χ₀).natDegree + 1)).image
      fun p : ℕ × ℕ ↦ ![(p.1 : ℤ), (p.2 : ℤ)])

theorem curveFacetLatticePoints_def (χ₀ : MvPolynomial (Fin 2) K) :
    curveFacetLatticePoints χ₀ =
      let M := (bivarPoly χ₀).support.sup fun j ↦ ((bivarPoly χ₀).coeff j).natDegree
      @Finset.filter _ (fun m ↦ intCastVec m ∈ curveNewtonPolygon χ₀)
        (fun _ ↦ Classical.propDecidable _)
        ((Finset.range (M + 1) ×ˢ Finset.range ((bivarPoly χ₀).natDegree + 1)).image
          fun p : ℕ × ℕ ↦ ![(p.1 : ℤ), (p.2 : ℤ)]) := (rfl)

private lemma fst_le_sup {χ₀ : MvPolynomial (Fin 2) K} {p : Fin 2 → ℝ}
    (hp : p ∈ curveNewtonPolygon χ₀) :
    p 0 ≤ (((bivarPoly χ₀).support.sup fun j ↦ ((bivarPoly χ₀).coeff j).natDegree : ℕ) : ℝ) := by
  set M := (bivarPoly χ₀).support.sup fun j ↦ ((bivarPoly χ₀).coeff j).natDegree
  rw [curveNewtonPolygon_def, newtonPolygonHull_def] at hp
  refine Set.mem_ofPred.mp (convexHull_min (t := {q : Fin 2 → ℝ | q 0 ≤ (M : ℝ)})
    (fun q hq ↦ Set.mem_ofPred.mpr ?_) (fun x hx y hy a b ha hb hab ↦ Set.mem_ofPred.mpr ?_) hp)
  · obtain ⟨z, hz, rfl⟩ := (Set.mem_image _ _ _).mp hq
    obtain ⟨s, hs, rfl⟩ := (mem_curveSupport_iff χ₀ z).mp hz
    have hcs := (coeff_bivarPoly_coeff χ₀ s).symm ▸ MvPolynomial.mem_support_iff.mp hs
    simpa using Nat.cast_le (α := ℝ).mpr ((Polynomial.le_natDegree_of_ne_zero hcs).trans
      (Finset.le_sup (f := fun j ↦ ((bivarPoly χ₀).coeff j).natDegree)
        (Polynomial.mem_support_iff.mpr fun hz' ↦ hcs (by simp [hz']))))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [Set.mem_ofPred.mp hx, Set.mem_ofPred.mp hy]

/-- `curveFacetLatticePoints χ₀` consists of all lattice points in `curveNewtonPolygon χ₀`. -/
theorem mem_curveFacetLatticePoints_iff {χ₀ : MvPolynomial (Fin 2) K} (hmon : (bivarPoly χ₀).Monic)
    (h0 : χ₀.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ₀).natDegree) (m : Fin 2 → ℤ) :
    m ∈ curveFacetLatticePoints χ₀ ↔ intCastVec m ∈ curveNewtonPolygon χ₀ := by
  classical simp only [curveFacetLatticePoints, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]; intro hm
  obtain ⟨h0r, h1r, h1le, _⟩ := (mem_curveNewtonPolygon_iff_le hmon h0 hn _).mp hm
  have h0le := fst_le_sup hm; simp only [intCastVec_apply] at h0r h1r h1le h0le
  have hm0 : 0 ≤ m 0 := (by exact_mod_cast h0r); have hm1 : 0 ≤ m 1 := (by exact_mod_cast h1r)
  have hm0_le : m 0 ≤ ((bivarPoly χ₀).support.sup fun j ↦
      ((bivarPoly χ₀).coeff j).natDegree : ℕ) := (by exact_mod_cast h0le)
  have hm1_le : m 1 ≤ (bivarPoly χ₀).natDegree := (by exact_mod_cast h1le)
  exact ⟨((m 0).toNat, (m 1).toNat), ⟨by omega, by omega⟩, by ext i; fin_cases i <;> simp <;> omega⟩

/-- The monic $y^n$ vertex $(0, n)$ inside `curveFacetLatticePoints χ₀`. -/
def curveFacetTopVertex {χ₀ : MvPolynomial (Fin 2) K} (hmon : (bivarPoly χ₀).Monic) :
    curveFacetLatticePoints χ₀ := ⟨![0, ((bivarPoly χ₀).natDegree : ℤ)], by
  classical simp only [curveFacetLatticePoints, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product, Finset.mem_range]
  exact ⟨⟨(0, (bivarPoly χ₀).natDegree), ⟨Nat.zero_lt_succ _, Nat.lt_succ_self _⟩, rfl⟩,
    curveNewtonPolygon_def χ₀ ▸ subset_newtonPolygonHull _ ⟨_, top_mem_curveSupport hmon, rfl⟩⟩⟩

theorem curveFacetTopVertex_def {χ₀ : MvPolynomial (Fin 2) K} (hmon : (bivarPoly χ₀).Monic) :
    (curveFacetTopVertex hmon : Fin 2 → ℤ) = ![0, ((bivarPoly χ₀).natDegree : ℤ)] := (rfl)

/-- Integral inward facet-normal vectors of $P(\chi_0)$. -/
def curveFacetNormal (χ₀ : MvPolynomial (Fin 2) K) :
    (Fin 3 ⊕ Fin (bivarPoly χ₀).natDegree) → Fin 2 → ℤ
  | Sum.inl 0 => ![1, 0] | Sum.inl 1 => ![0, 1] | Sum.inl 2 => ![0, -1]
  | Sum.inr ℓ => ![-(curveSlopes χ₀ ℓ).den, -(curveSlopes χ₀ ℓ).num]

theorem curveFacetNormal_def (χ₀ : MvPolynomial (Fin 2) K)
    (j : Fin 3 ⊕ Fin (bivarPoly χ₀).natDegree) : curveFacetNormal χ₀ j = match j with
      | Sum.inl 0 => ![1, 0] | Sum.inl 1 => ![0, 1] | Sum.inl 2 => ![0, -1]
      | Sum.inr ℓ => ![-(curveSlopes χ₀ ℓ).den, -(curveSlopes χ₀ ℓ).num] := by
  cases j with | inl i => fin_cases i <;> rfl | inr _ => rfl

/-- Facet lower-bound constants $b_j \in \mathbb{R}$ for $P(\chi_0)$. -/
def curveFacetBound (χ₀ : MvPolynomial (Fin 2) K) : (Fin 3 ⊕ Fin (bivarPoly χ₀).natDegree) → ℝ
  | Sum.inl 0 => 0 | Sum.inl 1 => 0 | Sum.inl 2 => -((bivarPoly χ₀).natDegree : ℝ)
  | Sum.inr ℓ => -((curveSlopes χ₀ ℓ).den : ℝ) *
      (curveBoundaryVertex χ₀ ℓ.val 0 + curveBoundaryVertex χ₀ ℓ.val 1 * (curveSlopes χ₀ ℓ : ℝ))

theorem curveFacetBound_def (χ₀ : MvPolynomial (Fin 2) K)
    (j : Fin 3 ⊕ Fin (bivarPoly χ₀).natDegree) : curveFacetBound χ₀ j = match j with
      | Sum.inl 0 => 0 | Sum.inl 1 => 0 | Sum.inl 2 => -((bivarPoly χ₀).natDegree : ℝ)
      | Sum.inr ℓ => -((curveSlopes χ₀ ℓ).den : ℝ) * (curveBoundaryVertex χ₀ ℓ.val 0 +
          curveBoundaryVertex χ₀ ℓ.val 1 * (curveSlopes χ₀ ℓ : ℝ)) := by
  cases j with | inl i => fin_cases i <;> rfl | inr _ => rfl

private lemma inr_pair (χ₀ : MvPolynomial (Fin 2) K) (p : Fin 2 → ℝ)
    (ℓ : Fin (bivarPoly χ₀).natDegree) :
    planarEuclideanDual p (((Int.castAddHom ℝ).compLeft (Fin 2))
        (curveFacetNormal χ₀ (Sum.inr ℓ))) - curveFacetBound χ₀ (Sum.inr ℓ) =
      -((curveSlopes χ₀ ℓ).den : ℝ) * ((p 0 - curveBoundaryVertex χ₀ ℓ.val 0) +
        (p 1 - curveBoundaryVertex χ₀ ℓ.val 1) * (curveSlopes χ₀ ℓ : ℝ)) := by
  set q := curveSlopes χ₀ ℓ; have hq : ((q.den : ℝ)) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]
  simp only [planarEuclideanDual_apply, curveFacetNormal, curveFacetBound]
  change p 0 * ((-(q.den : ℤ) : ℤ) : ℝ) + p 1 * ((-q.num : ℤ) : ℝ) -
    -(q.den : ℝ) * (curveBoundaryVertex χ₀ ℓ.val 0 + curveBoundaryVertex χ₀ ℓ.val 1 * (q : ℝ)) = _
  push_cast; linear_combination p 1 * hq

/-- Under `planarEuclideanDual`, $P(\chi_0)$ equals the `facetPolyhedron` of `curveFacetNormal`. -/
theorem curveFacetPolyhedron_eq {χ₀ : MvPolynomial (Fin 2) K} (hmon : (bivarPoly χ₀).Monic)
    (h0 : χ₀.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ₀).natDegree) :
    planarEuclideanDual '' newtonPolygonHull (curveSupport χ₀) = facetPolyhedron
      ((Int.castAddHom ℝ).compLeft (Fin 2)) (curveFacetNormal χ₀) (curveFacetBound χ₀) := by
  ext φ; have himg : φ ∈ planarEuclideanDual '' curveNewtonPolygon χ₀ ↔
      planarEuclideanDual.symm φ ∈ curveNewtonPolygon χ₀ :=
    ⟨fun ⟨q, hq, hqφ⟩ ↦ by rwa [← hqφ, planarEuclideanDual.symm_apply_apply],
     fun h ↦ ⟨_, h, planarEuclideanDual.apply_symm_apply φ⟩⟩
  rw [← curveNewtonPolygon_def, himg, mem_curveNewtonPolygon_iff_le hmon h0 hn, mem_facetPolyhedron]
  set p : Fin 2 → ℝ := planarEuclideanDual.symm φ
  have hpφ : planarEuclideanDual p = φ := planarEuclideanDual.apply_symm_apply φ
  rw [← hpφ]; refine ⟨fun ⟨h0p, h1p, hnp, hall⟩ j ↦ ?_, fun hj ↦ ⟨?_, ?_, ?_, fun ℓ ↦ ?_⟩⟩
  · cases j with
    | inl i =>
      fin_cases i; exacts [by simpa [curveFacetBound, curveFacetNormal] using h0p,
        by simpa [curveFacetBound, curveFacetNormal] using h1p,
        by simpa [curveFacetBound, curveFacetNormal] using neg_le_neg hnp]
    | inr ℓ => nlinarith [Nat.cast_pos (α := ℝ).mpr (curveSlopes χ₀ ℓ).pos, inr_pair χ₀ p ℓ, hall ℓ]
  · simpa [curveFacetBound, curveFacetNormal] using hj (Sum.inl 0)
  · simpa [curveFacetBound, curveFacetNormal] using hj (Sum.inl 1)
  · linarith [show -((bivarPoly χ₀).natDegree : ℝ) ≤ -p 1 by
      simpa [curveFacetBound, curveFacetNormal] using hj (Sum.inl 2)]
  · nlinarith [Nat.cast_pos (α := ℝ).mpr (curveSlopes χ₀ ℓ).pos, inr_pair χ₀ p ℓ, hj (Sum.inr ℓ)]

/-- The facet polyhedron of $P(\chi_0)$ is bounded in `StrongDual ℝ (Fin 2 → ℝ)`. -/
theorem curveFacetPolyhedron_isBounded {χ₀ : MvPolynomial (Fin 2) K} (hmon : (bivarPoly χ₀).Monic)
    (h0 : χ₀.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ₀).natDegree) :
    Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2))
      (curveFacetNormal χ₀) (curveFacetBound χ₀)) := by
  rw [← curveFacetPolyhedron_eq hmon h0 hn, newtonPolygonHull_def]
  exact ((((curveSupport χ₀).finite_toSet.image _).isCompact_convexHull ℝ).image
    planarEuclideanDual.continuous).isBounded

private lemma exists_int_pt {χ₀ : MvPolynomial (Fin 2) K} (hmon : (bivarPoly χ₀).Monic)
    (h0 : χ₀.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ₀).natDegree) (hx : ∃ s ∈ χ₀.support, 0 < s 0) :
    ∃ p ∈ interior (curveNewtonPolygon χ₀), activeSet (facetPairing
      ((Int.castAddHom ℝ).compLeft (Fin 2)) (curveFacetNormal χ₀)) (curveFacetBound χ₀)
      (planarEuclideanDual p) = ∅ := by
  obtain ⟨s, hs, hs0⟩ := hx; set n := (bivarPoly χ₀).natDegree
  have hcs := (coeff_bivarPoly_coeff χ₀ s).symm ▸ MvPolynomial.mem_support_iff.mp hs
  have hs1_lt : s 1 < n := lt_of_le_of_ne
    (Polynomial.le_natDegree_of_ne_zero fun hz ↦ hcs (by simp [hz])) fun heq ↦ by
      have := Polynomial.le_natDegree_of_ne_zero hcs
      rw [heq, hmon.coeff_natDegree, Polynomial.natDegree_one] at this; omega
  let p : Fin 2 → ℝ := ![(s 0 : ℝ) / 3, ((n : ℝ) + (s 1 : ℝ)) / 3]
  have hmem {z : Fin 2 → ℤ} (hz : z ∈ curveSupport χ₀) : intCastVec z ∈ curveNewtonPolygon χ₀ :=
    curveNewtonPolygon_def χ₀ ▸ subset_newtonPolygonHull _ ⟨z, hz, rfl⟩
  have hineq (ℓ : Fin n) : (p 0 - curveBoundaryVertex χ₀ ℓ.val 0) +
      (p 1 - curveBoundaryVertex χ₀ ℓ.val 1) * (curveSlopes χ₀ ℓ : ℝ) < 0 := by
    let hi {z} (hz : z ∈ curveSupport χ₀) :=
      ((mem_curveNewtonPolygon_iff_le hmon h0 hn _).mp (hmem hz)).2.2.2 ℓ
    have i1 := hi (origin_mem_curveSupport h0); have i2 := hi (top_mem_curveSupport hmon)
    have i3 := hi ((mem_curveSupport_iff χ₀ _).mpr ⟨s, hs, rfl⟩)
    simp only [intCastVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
      Int.cast_natCast, p] at i1 i2 i3 ⊢
    have hs0_one : (1 : ℝ) ≤ (s 0 : ℝ) := Nat.one_le_cast.mpr hs0; by_contra hge; push Not at hge
    have h10 : 0 - curveBoundaryVertex χ₀ ℓ.val 0 +
        (0 - curveBoundaryVertex χ₀ ℓ.val 1) * (curveSlopes χ₀ ℓ : ℝ) = 0 := by linarith
    have hmul0 : (n : ℝ) * (curveSlopes χ₀ ℓ : ℝ) = 0 := by linarith
    rw [(mul_eq_zero.mp hmul0).resolve_left (by positivity)] at h10 i3; linarith
  have hp0 : 0 < p 0 := (by dsimp [p]; positivity); have hp1 : 0 < p 1 := (by dsimp [p]; positivity)
  have hpn : p 1 < (n : ℝ) := by
    dsimp [p]; linarith [show (s 1 : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast hs1_lt]
  refine ⟨p, (mem_interior_curveNewtonPolygon_iff hmon h0 hn p).mpr ⟨hp0, hp1, hpn, hineq⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_⟩
  rw [mem_activeSet, facetPairing_apply] at hj; cases j with
  | inl i =>
    fin_cases i
    exacts [by linarith [show p 0 = 0 by simpa [curveFacetBound, curveFacetNormal] using hj],
      by linarith [show p 1 = 0 by simpa [curveFacetBound, curveFacetNormal] using hj],
      by linarith [show -p 1 = -(n : ℝ) by simpa [curveFacetBound, curveFacetNormal] using hj]]
  | inr ℓ =>
    have hdiff := inr_pair χ₀ p ℓ; rw [hj, sub_self] at hdiff
    nlinarith [Nat.cast_pos (α := ℝ).mpr (curveSlopes χ₀ ℓ).pos, hineq ℓ]

/-- Nontrivial $x$-dependence yields a strict interior point with empty active facet set. -/
theorem curveFacetPolyhedron_exists_activeSet_empty {χ₀ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ₀).Monic) (h0 : χ₀.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ₀).natDegree)
    (hx : ∃ s ∈ χ₀.support, 0 < s 0) :
    ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2))
        (curveFacetNormal χ₀) (curveFacetBound χ₀),
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2))
        (curveFacetNormal χ₀)) (curveFacetBound χ₀) x₀ = ∅ := by
  obtain ⟨p, hp_int, hact⟩ := exists_int_pt hmon h0 hn hx; exact ⟨planarEuclideanDual p, by
    rw [← curveFacetPolyhedron_eq hmon h0 hn, ← curveNewtonPolygon_def]
    exact ⟨p, interior_subset hp_int, rfl⟩, hact⟩

/-- Coefficient assignment on `curveFacetLatticePoints χ₀` fixing $c(v_0) = 1$. -/
def curveFacetSliceCoeff {χ₀ : MvPolynomial (Fin 2) ℂ} (v₀ : curveFacetLatticePoints χ₀)
    (c' : {m : curveFacetLatticePoints χ₀ // m ≠ v₀} → ℂ) (m : curveFacetLatticePoints χ₀) : ℂ :=
  if h : m = v₀ then 1 else c' ⟨m, h⟩

theorem curveFacetSliceCoeff_def {χ₀ : MvPolynomial (Fin 2) ℂ} (v₀ : curveFacetLatticePoints χ₀)
    (c' : {m : curveFacetLatticePoints χ₀ // m ≠ v₀} → ℂ) (m : curveFacetLatticePoints χ₀) :
    curveFacetSliceCoeff v₀ c' m = if h : m = v₀ then 1 else c' ⟨m, h⟩ := (rfl)

/-- Bivariate polynomial $\chi_c \in \mathbb{C}[x, y]$ supported in $L$ with $c(v_0) = 1$. -/
def curveFacetSlicePoly {χ₀ : MvPolynomial (Fin 2) ℂ} (v₀ : curveFacetLatticePoints χ₀)
    (c' : {m : curveFacetLatticePoints χ₀ // m ≠ v₀} → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m : curveFacetLatticePoints χ₀, MvPolynomial.monomial
    (Finsupp.single 0 (m.1 0).toNat + Finsupp.single 1 (m.1 1).toNat) (curveFacetSliceCoeff v₀ c' m)

theorem curveFacetSlicePoly_def {χ₀ : MvPolynomial (Fin 2) ℂ} (v₀ : curveFacetLatticePoints χ₀)
    (c' : {m : curveFacetLatticePoints χ₀ // m ≠ v₀} → ℂ) :
    curveFacetSlicePoly v₀ c' = ∑ m : curveFacetLatticePoints χ₀, MvPolynomial.monomial
      (Finsupp.single 0 (m.1 0).toNat + Finsupp.single 1 (m.1 1).toNat)
      (curveFacetSliceCoeff v₀ c' m) := (rfl)

private lemma facet_pts_nn {χ₀ : MvPolynomial (Fin 2) K} {m : Fin 2 → ℤ}
    (hm : m ∈ curveFacetLatticePoints χ₀) :
    0 ≤ m 0 ∧ 0 ≤ m 1 ∧ m 1 ≤ (bivarPoly χ₀).natDegree := by
  classical rw [curveFacetLatticePoints_def, Finset.mem_filter, Finset.mem_image] at hm
  obtain ⟨⟨p, hp, rfl⟩, _⟩ := hm; obtain ⟨_, hp2⟩ := Finset.mem_product.mp hp
  rw [Finset.mem_range] at hp2; exact ⟨by simp, by simp, by simp; omega⟩

/-- `mvPolyToLaurent` identifies `curveFacetSlicePoly` with `toricLaurentPoly`. -/
theorem mvPolyToLaurent_curveFacetSlicePoly {χ₀ : MvPolynomial (Fin 2) ℂ}
    (v₀ : curveFacetLatticePoints χ₀) (c' : {m : curveFacetLatticePoints χ₀ // m ≠ v₀} → ℂ) :
    mvPolyToLaurent (curveFacetSlicePoly v₀ c') =
      toricLaurentPoly (curveFacetLatticePoints χ₀) (curveFacetSliceCoeff v₀ c') := by
  rw [curveFacetSlicePoly_def, map_sum, toricLaurentPoly_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mvPolyToLaurent_monomial]
  obtain ⟨_, _, _⟩ := facet_pts_nn m.2; congr 1; ext i; fin_cases i <;> simp <;> omega

private lemma slice_monic_deg {χ₀ : MvPolynomial (Fin 2) ℂ} (hmon : (bivarPoly χ₀).Monic)
    (h0 : χ₀.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ₀).natDegree)
    (c' : {m : curveFacetLatticePoints χ₀ // m ≠ curveFacetTopVertex hmon} → ℂ) :
    (bivarPoly (curveFacetSlicePoly (curveFacetTopVertex hmon) c')).Monic ∧
      (bivarPoly (curveFacetSlicePoly (curveFacetTopVertex hmon) c')).natDegree =
        (bivarPoly χ₀).natDegree := by
  let L := curveFacetLatticePoints χ₀; let v₀ := curveFacetTopVertex hmon
  set n := (bivarPoly χ₀).natDegree; set χ_c := curveFacetSlicePoly v₀ c'
  have hc_ij (j i : ℕ) : ((bivarPoly χ_c).coeff j).coeff i =
      (toricLaurentPoly L (curveFacetSliceCoeff v₀ c')).coeff ![(i : ℤ), (j : ℤ)] := by
    have hb := coeff_bivarPoly_coeff χ_c (Finsupp.single 0 i + Finsupp.single 1 j)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at hb
    rw [hb, ← mvPolyToLaurent_coeff_natCast, mvPolyToLaurent_curveFacetSlicePoly]
  have hgt : ∀ j > n, (bivarPoly χ_c).coeff j = 0 := fun j hj ↦ by
    ext i
    rw [Polynomial.coeff_zero, hc_ij, toricLaurentPoly_coeff]; split_ifs with hm
    · exfalso; have := (facet_pts_nn hm).2.2
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this; omega
    · rfl
  have htop : (bivarPoly χ_c).coeff n = 1 := by
    ext i
    rw [hc_ij, toricLaurentPoly_coeff]; by_cases hi : i = 0
    · subst hi; have hm : (![0, (n : ℤ)] : Fin 2 → ℤ) ∈ L := v₀.2
      have hv : (⟨![0, (n : ℤ)], hm⟩ : L) = v₀ := Subtype.ext rfl
      simp [hm, hv, curveFacetSliceCoeff]
    · split_ifs with hm
      · have hℓ := ((mem_curveNewtonPolygon_iff_le hmon h0 hn _).mp
          ((mem_curveFacetLatticePoints_iff hmon h0 hn _).mp hm)).2.2.2 ⟨0, hn⟩
        rw [curveBoundaryVertex_zero] at hℓ; simp only [intCastVec_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Int.cast_natCast, sub_zero] at hℓ
        linarith [Nat.one_le_cast (α := ℝ).mpr (Nat.pos_of_ne_zero hi)]
      · simp [Polynomial.coeff_one, hi]
  have hdeg := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
    (Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

/-- Outside the zero locus of a nonzero $\Delta_{\mathrm{slice}}$,
$\chi_c = 0$ cuts out a smooth curve in $\mathbb{A}^2$ and a smooth projective curve
$C \subseteq X_P$ whose genus equals $\gamma$ and satisfies the Newton-polygon edge formula. -/
theorem abel_gamma_eq_genus_generic {χ₀ : MvPolynomial (Fin 2) ℂ} (hmon : (bivarPoly χ₀).Monic)
    (h0 : χ₀.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ₀).natDegree) (hx : ∃ s ∈ χ₀.support, 0 < s 0) :
    ∃ Δs : MvPolynomial {m : curveFacetLatticePoints χ₀ // m ≠ curveFacetTopVertex hmon} ℂ,
      Δs ≠ 0 ∧ ∀ c' : {m : curveFacetLatticePoints χ₀ // m ≠ curveFacetTopVertex hmon} → ℂ,
        MvPolynomial.aeval c' Δs ≠ 0 →
          let χ_c := curveFacetSlicePoly (curveFacetTopVertex hmon) c'
          (bivarPoly χ_c).Monic ∧ (bivarPoly χ_c).natDegree = (bivarPoly χ₀).natDegree ∧
          curveNewtonPolygon χ_c = curveNewtonPolygon χ₀ ∧ χ_c.coeff 0 ≠ 0 ∧ Irreducible χ_c ∧
          Ideal.span {χ_c, pderiv 0 χ_c, pderiv 1 χ_c} = ⊤ ∧
          (∀ n : Fin 2 → ℤ,
            let F_n := toricInitialForm (curveFacetLatticePoints χ₀)
              (curveFacetSliceCoeff (curveFacetTopVertex hmon) c') n
            Ideal.span {F_n, toricEulerDeriv 0 F_n, toricEulerDeriv 1 F_n} = ⊤) ∧
          ∃ (C : TauCeti.AlgebraicGeometry.RegularProjectiveCurveCat ℂ)
              (e : C.toScheme ≅ (toricHypersurfaceIdealSheaf
                (normalFan (isIntegralLattice_intCast 2) (curveFacetPolyhedron_isBounded hmon h0 hn)
                  (curveFacetPolyhedron_exists_activeSet_empty hmon h0 hn hx))
                (nonempty_normalFan_cones (isIntegralLattice_intCast 2)
                  (curveFacetPolyhedron_isBounded hmon h0 hn)
                  (curveFacetPolyhedron_exists_activeSet_empty hmon h0 hn hx))
                (mvPolyToLaurent χ_c)).subscheme),
            e.hom.IsOver (Spec (.of ℂ)) ∧
            genus ℂ C.toScheme.functionField = (abelOmegaMonomials χ_c).card ∧
            genus ℂ C.toScheme.functionField = Module.finrank ℂ (abelOmegaPolySpace χ_c) ∧
            (genus ℂ C.toScheme.functionField : ℝ) =
              (∑ i : Fin (edgeCount χ_c), ((edgeN χ_c i * edgeMu χ_c i : ℕ) : ℝ) *
                ((∑ j ∈ Finset.Iio i, ((edgeN χ_c j : ℤ) * edgeM χ_c j : ℝ)) +
                  ((edgeN χ_c i : ℤ) * edgeM χ_c i - 1 : ℝ) / 2)) -
              (∑ i : Fin (edgeCount χ_c), ((edgeN χ_c i : ℤ) * (edgeM χ_c i + 1) : ℝ) / 2) + 1 := by
  let L := curveFacetLatticePoints χ₀; let v₀ := curveFacetTopVertex hmon
  obtain ⟨p_int, hp_int, _⟩ := exists_int_pt hmon h0 hn hx
  have hL (m : Fin 2 → ℤ) : m ∈ L ↔ intCastVec m ∈ newtonPolygonHull (curveSupport χ₀) := by
    rw [← curveNewtonPolygon_def]; exact mem_curveFacetLatticePoints_iff hmon h0 hn m
  obtain ⟨Δs, hΔ_ne, hΔ⟩ := khovanskii_toricPolygonCurve_bertini_monicSlice (curveSupport χ₀)
    ⟨p_int, by rwa [← curveNewtonPolygon_def]⟩ L hL (curveFacetNormal χ₀) (curveFacetBound χ₀)
    (curveFacetPolyhedron_isBounded hmon h0 hn)
    (curveFacetPolyhedron_exists_activeSet_empty hmon h0 hn hx) (curveFacetPolyhedron_eq hmon h0 hn)
    v₀
  refine ⟨Δs, hΔ_ne, fun c' hc' ↦ ?_⟩; set χ_c := curveFacetSlicePoly v₀ c'
  obtain ⟨_, hhull, hirr_L, hinit, C, hCe⟩ := hΔ c' hc'
  have hmv : mvPolyToLaurent χ_c =
      toricLaurentPoly L (fun m ↦ if h : m = v₀ then 1 else c' ⟨m, h⟩) :=
    mvPolyToLaurent_curveFacetSlicePoly v₀ c'
  rw [← hmv] at hCe; obtain ⟨e, he_over, hgenus⟩ := hCe
  obtain ⟨hmon_c, hdeg_c⟩ := slice_monic_deg hmon h0 hn c'
  have hsupp_eq : laurentSupport (mvPolyToLaurent χ_c) = curveSupport χ_c := by
    ext z; simp [laurentSupport_mvPolyToLaurent, mem_curveSupport_iff]
  have hP_eq : curveNewtonPolygon χ_c = curveNewtonPolygon χ₀ := by
    rw [curveNewtonPolygon_def, curveNewtonPolygon_def, ← hsupp_eq, hmv]; exact hhull
  have h0_c : χ_c.coeff 0 ≠ 0 := fun h0z ↦ by
    have hge1 (q : Fin 2 → ℝ) (hq : q ∈ curveNewtonPolygon χ_c) : 1 ≤ q 0 + q 1 := by
      rw [curveNewtonPolygon_def, newtonPolygonHull_def] at hq
      refine Set.mem_ofPred.mp (convexHull_min (t := {r : Fin 2 → ℝ | 1 ≤ r 0 + r 1})
        (fun r hr ↦ Set.mem_ofPred.mpr ?_)
        (fun x hx1 y hy1 a b ha hb hab ↦ Set.mem_ofPred.mpr ?_) hq)
      · obtain ⟨z, hz, rfl⟩ := (Set.mem_image _ _ _).mp hr
        obtain ⟨s, hs, rfl⟩ := (mem_curveSupport_iff χ_c z).mp hz
        have hs_ne : s ≠ 0 := fun hs0 ↦ MvPolynomial.mem_support_iff.mp hs (hs0 ▸ h0z)
        have hpos : 1 ≤ s 0 + s 1 := by
          by_contra h00; apply hs_ne; ext i; fin_cases i <;> simp <;> omega
        simp only [intCastVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
        exact_mod_cast hpos
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [Set.mem_ofPred.mp hx1, Set.mem_ofPred.mp hy1]
    have h00_mem : (![0, 0] : Fin 2 → ℝ) ∈ curveNewtonPolygon χ_c := by
      rw [hP_eq, curveNewtonPolygon_def]; exact subset_newtonPolygonHull _
        ⟨![0, 0], origin_mem_curveSupport h0, by ext i; fin_cases i <;> simp⟩
    have := hge1 ![0, 0] h00_mem; norm_num at this
  have h0L : (0 : Fin 2 → ℤ) ∈ L := by
    rw [hL, show (0 : Fin 2 → ℤ) = ![0, 0] by ext i; fin_cases i <;> rfl]
    exact subset_newtonPolygonHull _ ⟨![0, 0], origin_mem_curveSupport h0, rfl⟩
  obtain ⟨hirr_c, hjac_c⟩ := irreducible_and_jacobian_eq_top_of_mvPolyToLaurent
    (fun m hm ↦ ⟨(facet_pts_nn hm).1, (facet_pts_nn hm).2.1⟩) h0L hmv h0_c hirr_L hinit
  obtain ⟨hfin_c, _, hncard_c⟩ := newton_corollary_dim hmon_c h0_c (hdeg_c ▸ hn)
  have hset_eq : {m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull (curveSupport χ₀))} =
      Polygon.latticePoints ((EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        interior (curveNewtonPolygon χ_c)) := by
    ext m; rw [Set.mem_ofPred, ← curveNewtonPolygon_def, ← hP_eq, Polygon.mem_latticePoints]
    refine ⟨fun hm ↦ ⟨intCastVec m, hm, by ext i; fin_cases i <;> simp [intToEuclidean_apply]⟩,
      fun ⟨q, hq, hqm⟩ ↦ ?_⟩
    convert hq using 1; ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hqm
    rw [intToEuclidean_apply] at hi; fin_cases i <;> simpa using hi.symm
  have hg_card : genus ℂ C.toScheme.functionField = (abelOmegaMonomials χ_c).card := by
    rw [hgenus, hset_eq, ← hncard_c]
  have hform := abel_gamma_formula_of_irreducible (Kbar := ℂ) hmon_c h0_c
    (by simpa [Algebra.algebraMap_self, MvPolynomial.map_id] using hirr_c)
  exact ⟨hmon_c, hdeg_c, hP_eq, h0_c, hirr_c, hjac_c, fun n ↦ hinit n,
    ⟨C, e, he_over, hg_card, hg_card.trans hfin_c.symm, by rw [hg_card, hform]⟩⟩

end ToricGenus

/-! ### Section 2: Abel's Differentials and Holomorphic Weil Differentials -/

section HolomorphicDifferentials

section Defs
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [Algebra.IsSeparable (RatFunc k) F]

/-- Abel's Weil differential $(f_1(x, y) / \chi_y(x, y))\,dx$ (eq. (5.12)).
-/
def abelWeilDifferential (hF : IsFunctionField k F) (χ : MvPolynomial (Fin 2) k) (y_F : F)
    (f₁ : MvPolynomial (Fin 2) k) : Module.Dual k ↥(repartitionSpace k F) :=
  repartitionDualMul hF
    (MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y_F] f₁ /
      MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y_F] (pderiv 1 χ))
    (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
      ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩)

theorem abelWeilDifferential_def (hF : IsFunctionField k F) (χ : MvPolynomial (Fin 2) k) (y_F : F)
    (f₁ : MvPolynomial (Fin 2) k) : abelWeilDifferential hF χ y_F f₁ = repartitionDualMul hF
      (MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y_F] f₁ /
        MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y_F] (pderiv 1 χ))
      (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
        ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩) := (rfl)

/-- The $k$-linear map sending $f_1 \in k[x, y]$ to $(f_1(x, y) / \chi_y(x, y))\,dx$. -/
def abelWeilDifferentialLinearMap (hF : IsFunctionField k F) (χ : MvPolynomial (Fin 2) k)
    (y_F : F) : MvPolynomial (Fin 2) k →ₗ[k] Module.Dual k ↥(repartitionSpace k F) where
  toFun := abelWeilDifferential hF χ y_F
  map_add' _ _ := by simp only [abelWeilDifferential_def, map_add, add_div, LinearMap.add_apply]
  map_smul' _ _ := by simp only [abelWeilDifferential_def, AlgHom.map_smul_of_tower, smul_div_assoc,
    LinearMap.smul_apply, RingHom.id_apply]

@[simp] theorem abelWeilDifferentialLinearMap_apply (hF : IsFunctionField k F)
    (χ : MvPolynomial (Fin 2) k) (y_F : F) (f₁ : MvPolynomial (Fin 2) k) :
    abelWeilDifferentialLinearMap hF χ y_F f₁ = abelWeilDifferential hF χ y_F f₁ := (rfl)

/-- Subspace of Weil differentials spanned by $(f_1(x, y) / \chi_y(x, y))\,dx$ for $f_1 \in \Omega$.
-/
def abelWeilDifferentialSpace (hF : IsFunctionField k F) (χ : MvPolynomial (Fin 2) k) (y_F : F) :
    Submodule k (Module.Dual k ↥(repartitionSpace k F)) :=
  (abelOmegaPolySpace χ).map (abelWeilDifferentialLinearMap hF χ y_F)

theorem abelWeilDifferentialSpace_def (hF : IsFunctionField k F) (χ : MvPolynomial (Fin 2) k)
    (y_F : F) : abelWeilDifferentialSpace hF χ y_F =
      (abelOmegaPolySpace χ).map (abelWeilDifferentialLinearMap hF χ y_F) := (rfl)

end Defs

private def infCompEquiv (k : Type*) [Field k] : (Place.infty k).Completion ≃ₐ[k] k⸨X⸩ :=
  (Place.infty k).completionEquivLaurentSeries (Place.degree_infty k) Place.ord_infty_inv_X

section PuiseuxBridge
variable {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]

@[instance_reducible]
private def compLaurAlg {P : Place k F} (hP : P.restrict k (RatFunc k) = Place.infty k) :
    Algebra k⸨X⸩ P.Completion :=
  (((Place.infty k).completionExtension P hP).comp (infCompEquiv k).symm.toRingHom).toAlgebra

omit [CharZero k] in
private lemma finrank_compLaur (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.infty k) :
    let _ : Algebra k⸨X⸩ P.Completion := compLaurAlg hP
    Module.finrank k⸨X⸩ P.Completion = Place.ramificationIdx (RatFunc k) P := by
  intro _
  let P_inf := Place.infty k
  let _ : Algebra P_inf.Completion P.Completion := P_inf.completionExtensionAlgebra P hP
  let _ : Algebra k⸨X⸩ P_inf.Completion := (infCompEquiv k).symm.toRingHom.toAlgebra
  have : IsScalarTower k⸨X⸩ P_inf.Completion P.Completion := .of_algebraMap_eq fun x ↦ by
    change P_inf.completionExtension P hP ((infCompEquiv k).symm x) =
      algebraMap P_inf.Completion P.Completion ((infCompEquiv k).symm x)
    rw [Place.algebraMap_completionExtensionAlgebra]
  have : FiniteDimensional P_inf.Completion P.Completion := P_inf.finiteDimensional_completion P hP
  have e_lin : k⸨X⸩ ≃ₗ[k⸨X⸩] P_inf.Completion :=
    { toFun := (infCompEquiv k).symm, map_add' := map_add _, invFun := infCompEquiv k
      map_smul' := fun r x ↦ map_mul (infCompEquiv k).symm r x
      left_inv := (infCompEquiv k).apply_symm_apply
      right_inv := (infCompEquiv k).symm_apply_apply }
  have hfin_base := e_lin.finrank_eq.symm.trans (Module.finrank_self k⸨X⸩)
  have : Module.Finite k⸨X⸩ P_inf.Completion := Module.Finite.equiv e_lin
  have hrel : Place.relativeDegree k (RatFunc k) P = 1 := by
    have hdeg :=
      P.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict (k := k) (F := RatFunc k)
    rw [Module.finrank_self, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, hP,
      Place.degree_infty] at hdeg; omega
  rw [← Module.finrank_mul_finrank k⸨X⸩ P_inf.Completion P.Completion, hfin_base, one_mul,
    P_inf.finrank_completion P hP, hrel, mul_one]

/-- Canonical $k$-algebra embedding $F \hookrightarrow \mathrm{puiseuxField}\,k$ at $P \mid \infty$.
-/
def placeInftyToPuiseux (hF : IsFunctionField k F) (P : Place k F)
    (hP : P.restrict k (RatFunc k) = Place.infty k) : F →ₐ[k] puiseuxField k :=
  let _ : Algebra k⸨X⸩ P.Completion := compLaurAlg hP
  let e : ℕ+ := ⟨Place.ramificationIdx (RatFunc k) P, Place.ramificationIdx_pos (RatFunc k) P⟩
  let ψ := LaurentSeries.Level.algEquivOfFinrankEq (finrank_compLaur hF hP)
  let toP := LaurentSeries.Level.toPuiseux k e
  { ((toP.toRingHom.comp ψ.toRingHom).comp P.completionEmbedding.toRingHom) with
    commutes' := fun c ↦ by
      change toP (ψ (P.completionEmbedding (algebraMap k F c))) = algebraMap k (puiseuxField k) c
      have hc : algebraMap k P.Completion c =
          algebraMap k⸨X⸩ P.Completion (algebraMap k k⸨X⸩ c) := by
        change algebraMap k P.Completion c = (Place.infty k).completionExtension P hP
          ((infCompEquiv k).symm (algebraMap k k⸨X⸩ c))
        rw [(infCompEquiv k).symm.commutes, (Place.infty k).completionExtension_algebraMap P hP,
          Algebra.algebraMap_self, RingHom.id_apply]
      rw [P.completionEmbedding.commutes, hc, ψ.commutes, toP.commutes,
        ← IsScalarTower.algebraMap_apply k k⸨X⸩ (puiseuxField k)] }

/-- `placeInftyToPuiseux` maps the rational coordinate $x \in F$ to `puiseuxX k` ($= u^{-1}$). -/
@[simp] theorem placeInftyToPuiseux_X (hF : IsFunctionField k F) (P : Place k F)
    (hP : P.restrict k (RatFunc k) = Place.infty k) :
    placeInftyToPuiseux hF P hP (algebraMap (RatFunc k) F RatFunc.X) = puiseuxX k := by
  let _ : Algebra k⸨X⸩ P.Completion := compLaurAlg hP
  let e : ℕ+ := ⟨Place.ramificationIdx (RatFunc k) P, Place.ramificationIdx_pos (RatFunc k) P⟩
  let hfin : Module.finrank k⸨X⸩ P.Completion = e := finrank_compLaur hF hP
  have he_inv : infCompEquiv k ((Place.infty k).completionEmbedding (RatFunc.X : RatFunc k)⁻¹) =
      HahnSeries.single 1 1 := by
    rw [infCompEquiv, Place.completionEquivLaurentSeries_uniformizer]; exact PowerSeries.coe_X
  have he_X : (Place.infty k).completionEmbedding (RatFunc.X : RatFunc k) =
      (infCompEquiv k).symm (laurentX k) := (infCompEquiv k).injective (by
    rw [AlgEquiv.apply_symm_apply, ← inv_inv (RatFunc.X : RatFunc k), map_inv₀, map_inv₀, he_inv,
      laurentX_def, HahnSeries.inv_single, inv_one])
  have hcomp : P.completionEmbedding (algebraMap (RatFunc k) F RatFunc.X) =
      algebraMap k⸨X⸩ P.Completion (laurentX k) := by
    rw [← (Place.infty k).completionExtension_completionEmbedding P hP, he_X]; rfl
  change LaurentSeries.Level.toPuiseux k e (LaurentSeries.Level.algEquivOfFinrankEq hfin
    (P.completionEmbedding (algebraMap (RatFunc k) F RatFunc.X))) = puiseuxX k
  rw [hcomp, (LaurentSeries.Level.algEquivOfFinrankEq hfin).commutes,
    (LaurentSeries.Level.toPuiseux k e).commutes]
  exact Subtype.ext (by
    change (puiseuxField.levelEmbedding k 1 (laurentX k) : HahnSeries ℚ k) = _
    rw [puiseuxField.coe_levelEmbedding, puiseuxX_def, puiseuxField.coe_single, laurentX_def,
      LaurentSeries.ramifiedEmbedding_single]; simp)

/-- For nonzero $z \in F$, `placeInftyToPuiseux` rescales $v_P(z)$ to $-v_P(z) / e(P \mid \infty)$.
-/
theorem puiseuxHighestExp_placeInftyToPuiseux (hF : IsFunctionField k F) (P : Place k F)
    (hP : P.restrict k (RatFunc k) = Place.infty k) {z : F} (hz : z ≠ 0) :
    puiseuxHighestExp (placeInftyToPuiseux hF P hP z) =
      ((-(P.ord z : ℚ) / (Place.ramificationIdx (RatFunc k) P : ℚ) : ℚ) : WithBot ℚ) := by
  let P_inf := Place.infty k; let _ : Algebra k⸨X⸩ P.Completion := compLaurAlg hP
  let e : ℕ+ := ⟨Place.ramificationIdx (RatFunc k) P, Place.ramificationIdx_pos (RatFunc k) P⟩
  let hfin : Module.finrank k⸨X⸩ P.Completion = e := finrank_compLaur hF hP
  let ψ := LaurentSeries.Level.algEquivOfFinrankEq hfin
  let Q : Place k P.Completion :=
    { valuation := LaurentSeries.Level.valuationOfFinrankEq hfin
      valuation_surjective := LaurentSeries.Level.valuationOfFinrankEq_surjective hfin
      isTrivialOn := ⟨fun c hc ↦ by
        have hc_eq : algebraMap k P.Completion c =
            algebraMap k⸨X⸩ P.Completion (algebraMap k k⸨X⸩ c) := by
          change algebraMap k P.Completion c =
            P_inf.completionExtension P hP ((infCompEquiv k).symm (algebraMap k k⸨X⸩ c))
          rw [(infCompEquiv k).symm.commutes, P_inf.completionExtension_algebraMap P hP,
            Algebra.algebraMap_self, RingHom.id_apply]
        rw [hc_eq, LaurentSeries.Level.valuationOfFinrankEq_algebraMap,
          ← (infCompEquiv k).commutes c, infCompEquiv, Place.valuation_completionEquivLaurentSeries,
          Valuation.IsTrivialOn.eq_one c hc, one_pow]⟩ }
  have hPQ : P.completionPlace = Q := by
    apply Place.eq_of_integers_le; intro x hx
    set R_inf := P_inf.completionPlace.integers; set R_P := P.completionPlace.integers
    let _ : Algebra R_inf R_P := P_inf.completionIntegersExtensionAlgebra P hP
    let _ : Algebra R_inf P.Completion := (R_P.subtype.comp (algebraMap R_inf R_P)).toAlgebra
    have : IsScalarTower R_inf R_P P.Completion := .of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite R_inf R_P := P_inf.moduleFinite_completionIntegers P hP
    have hint : IsIntegral R_inf x := by
      simpa using (Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : R_P)).map
        (IsScalarTower.toAlgHom R_inf R_P P.Completion)
    refine Q.mem_integers_of_isIntegral (fun r ↦ ?_) hint; rw [Q.mem_integers_iff]
    have hr_eq : algebraMap R_inf P.Completion r =
        algebraMap k⸨X⸩ P.Completion (infCompEquiv k r.1) := by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        Place.algebraMap_completionIntegersExtensionAlgebra]
      change (P_inf.completionIntegersExtension P hP r : P.Completion) =
        P_inf.completionExtension P hP ((infCompEquiv k).symm (infCompEquiv k r.1))
      rw [P_inf.coe_completionIntegersExtension P hP r, AlgEquiv.symm_apply_apply]
    rw [hr_eq]; change LaurentSeries.Level.valuationOfFinrankEq hfin _ ≤ 1
    rw [LaurentSeries.Level.valuationOfFinrankEq_algebraMap]; refine pow_le_one' ?_ _
    rw [infCompEquiv, Place.valuation_completionEquivLaurentSeries]
    exact P_inf.completionPlace.mem_integers_iff.mp r.2
  set g : k⸨X⸩ := LaurentSeries.Level.ringEquivLaurentSeries k e (ψ (P.completionEmbedding z))
  have hg_ne : g ≠ 0 := by simp [g, hz]
  have hval_eq : P.valuation z = Valued.v g := by
    rw [← P.valuation_completionEmbedding z, ← P.completionPlace_valuation, hPQ]
    change LaurentSeries.Level.valuationOfFinrankEq hfin (P.completionEmbedding z) = _
    rw [LaurentSeries.Level.valuationOfFinrankEq_apply hfin ψ, LaurentSeries.Level.valuation_apply]
  rw [P.valuation_eq_exp_neg_ord hz, LaurentSeries.valuation_eq_exp_neg_order hg_ne,
    WithZero.exp_inj, neg_inj] at hval_eq
  have himg : placeInftyToPuiseux hF P hP z = puiseuxField.levelEmbedding k e g :=
    LaurentSeries.Level.toPuiseux_apply k e _
  rw [himg, puiseuxHighestExp_def, puiseuxField.addVal_levelEmbedding,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne, WithTop.map_coe, ← hval_eq]; simp [e, neg_div]

end PuiseuxBridge

section MainHolomorphic
open TauCeti.AlgebraicGeometry
variable {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]

omit [CharZero k] [IsAlgClosed k] in
private lemma bivar_eval_eq {A : Type*} [CommRing A] [Algebra k A] (χ : MvPolynomial (Fin 2) k)
    (x₀ y₀ : A) :
    ((bivarPoly χ).map (Polynomial.aeval x₀).toRingHom).eval y₀ = MvPolynomial.aeval ![x₀, y₀] χ ∧
    ((bivarPoly χ).map (Polynomial.aeval x₀).toRingHom).derivative.eval y₀ =
      MvPolynomial.aeval ![x₀, y₀] (pderiv 1 χ) := by
  let _ : Algebra k[X] A := (Polynomial.aeval x₀).toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun _ ↦ by simp [RingHom.algebraMap_toAlgebra]
  have hx₀ : algebraMap k[X] A Polynomial.X = x₀ := Polynomial.aeval_X x₀; refine ⟨?_, ?_⟩
  · change Polynomial.aeval y₀ ((bivarPoly χ).map (algebraMap k[X] A)) = _
    rw [Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial (K := A) (F := A),
      Algebra.algebraMap_self, RingHom.id_apply, hx₀, bivarPoly_def, AlgEquiv.apply_symm_apply]
  · rw [Polynomial.derivative_map]
    change Polynomial.aeval y₀ (((bivarPoly χ).derivative).map (algebraMap k[X] A)) = _
    rw [Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial (K := A) (F := A),
      Algebra.algebraMap_self, RingHom.id_apply, hx₀,
      ← Polynomial.Bivariate.pderiv_one_equivMvPolynomial, bivarPoly_def, AlgEquiv.apply_symm_apply]

/-- **Abel's Differentials Are Holomorphic**:
On $F = k(x)(y)$ cut out by an irreducible monic curve $\chi(x, y) = 0$ smooth in $\mathbb{A}^2_k$
with distinct Puiseux highest terms at $\infty$, `abelWeilDifferentialSpace ≤ Ω_F(0)` and
$\dim_k \Omega_{\mathrm{Abel}} = \gamma \le g$. -/
theorem abelWeilDifferentialSpace_le_holomorphic (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {χ : MvPolynomial (Fin 2) k} (hirr : Irreducible χ)
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0)
    (hsm : Ideal.span {χ, pderiv 0 χ, pderiv 1 χ} = ⊤) {y_F : F} (hgen : (RatFunc k)⟮y_F⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y_F] χ = 0)
    (y_inf : Fin (bivarPoly χ).natDegree → puiseuxField k)
    (hprod : (bivarPoly χ).map (Polynomial.aeval (puiseuxX k)).toRingHom =
      ∏ ℓ, (Polynomial.X - Polynomial.C (y_inf ℓ))) (hy_dist : HasDistinctHighestTerms y_inf)
    (hslopes : ∀ ℓ, puiseuxExp (hy_dist.ne_zero ℓ) = curveSlopes χ ℓ) :
    have : CharZero (RatFunc k) := IsFractionRing.charZero_of_isFractionRing k[X]
    abelWeilDifferentialSpace hF χ y_F ≤ weilDifferentialFiltration (0 : Divisor k F) ∧
    Module.finrank k ↥(abelWeilDifferentialSpace hF χ y_F) = (abelOmegaMonomials χ).card ∧
    (abelOmegaMonomials χ).card ≤ genus k F := by
  have : CharZero (RatFunc k) := IsFractionRing.charZero_of_isFractionRing k[X]
  let hRF := IsFunctionField.ratFunc k
  have hmon' : ((Polynomial.Bivariate.equivMvPolynomial k).symm χ).Monic := bivarPoly_def χ ▸ hmon
  obtain ⟨hn, _⟩ := irreducible_over_algClosed_imp_nondeg (Kbar := k) hmon
    (by simpa [Algebra.algebraMap_self, MvPolynomial.map_id] using hirr)
  set x_F := algebraMap (RatFunc k) F RatFunc.X
  let ev : MvPolynomial (Fin 2) k →ₐ[k] F := MvPolynomial.aeval ![x_F, y_F]
  set χ_y := ev (pderiv 1 χ)
  have hχ_y_ne : χ_y ≠ 0 := aeval_pderiv_one_ne_zero_of_aeval_eq_zero hirr hmon' hy
  set dx := weilDifferentialCotrace k F hRF hF
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
  have hdx_ne : (dx : Module.Dual k ↥(repartitionSpace k F)) ≠ 0 :=
    weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF
  let x_u : Fˣ := Units.map (algebraMap (RatFunc k) F : RatFunc k →* F)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have hle : abelWeilDifferentialSpace hF χ y_F ≤ weilDifferentialFiltration (0 : Divisor k F) := by
    rw [abelWeilDifferentialSpace_def, Submodule.map_le_iff_le_comap]; intro f₁ hf₁
    simp only [Submodule.mem_comap, abelWeilDifferentialLinearMap_apply, abelWeilDifferential_def]
    by_cases hf₁_ev : ev f₁ = 0
    · change repartitionDualMul hF (ev f₁ / χ_y) _ ∈ _
      rw [hf₁_ev, zero_div, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    · let z : Fˣ := Units.mk0 (ev f₁ / χ_y) (div_ne_zero hf₁_ev hχ_y_ne)
      have hmem_sp := repartitionDualMul_mem_weilDifferentialSpace hF (z : F) dx.2
      have hne_ω := repartitionDualMul_ne_zero hF (Units.ne_zero z) hdx_ne
      change repartitionDualMul hF (z : F) (dx : _) ∈ _
      rw [mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex hmem_sp hne_ω,
        weilDifferentialDivisor_repartitionDualMul hF hex dx.2 hdx_ne z,
        weilDifferentialDivisor_weilDifferentialCotrace_ratFuncWeilDifferential hF hex,
        WeilDivisor.le_iff]
      intro P; simp only [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        Divisor.coeff_principal]
      by_cases hxP : x_F ∈ P.integers
      · have hp0 := (Divisor.coeff_poles_eq_zero_iff hF x_u P).mpr hxP
        have hyP := Place.mem_integers_of_aeval_eq_zero P hmon' hy hxP
        have haev_int (g : MvPolynomial (Fin 2) k) : ev g ∈ P.integers := by
          induction g using MvPolynomial.induction_on with
          | C c => rw [MvPolynomial.aeval_C]; exact P.algebraMap_mem_integers c
          | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
          | mul_X _ i ih =>
            rw [map_mul, MvPolynomial.aeval_X]
            fin_cases i <;> [exact mul_mem ih hxP; exact mul_mem ih hyP]
        have hdiff : (Divisor.different k F hRF).coeff P = P.ord χ_y := by
          rw [Divisor.coeff_different]
          exact Place.differentExponent_eq_ord_aeval_pderiv_one RatFunc.transcendental_X
            RatFunc.adjoin_X hsm hmon'
            (finrank_ratFunc_eq_natDegree_of_aeval_eq_zero hirr hmon' hgen hy).symm hgen hy P hxP
        have hord_f₁ := P.mem_integers_iff_ord_nonneg.mp (haev_int f₁)
        have hord_z : P.ord (z : F) = P.ord (ev f₁) - P.ord χ_y := P.ord_div hf₁_ev hχ_y_ne
        rw [hp0, hdiff, hord_z]; omega
      · have hX_not : (RatFunc.X : RatFunc k) ∉ (P.restrict k (RatFunc k)).integers := fun hm ↦ by
          apply hxP; let xi : (P.restrict k (RatFunc k)).integers := ⟨RatFunc.X, hm⟩
          have hcoe := P.coe_algebraMap_integers (k := k) (F := RatFunc k) xi
          change algebraMap (RatFunc k) F xi.1 ∈ P.integers; rw [← hcoe]
          exact (algebraMap (P.restrict k (RatFunc k)).integers P.integers xi).2
        have hP := Place.X_notMem_integers_iff_eq_infty.mp hX_not
        set er := Place.ramificationIdx (RatFunc k) P
        have hp_pole : (Divisor.poles hF x_u).coeff P = (er : ℤ) := by
          rw [← Divisor.conorm_poles k F hRF hF, Divisor.poles_X, Divisor.coeff_conorm, hP]
          simp [er]
        have hdiff : (Divisor.different k F hRF).coeff P = (er : ℤ) - 1 := by
          have := (Divisor.coeff_different_add_one_eq_ramificationIdx_iff hRF P).mpr
            (Place.isTame_of_charZero k (RatFunc k) P); omega
        let ι_P := placeInftyToPuiseux hF P hP
        have haeval_ι (g : MvPolynomial (Fin 2) k) :
            ι_P (ev g) = MvPolynomial.aeval ![puiseuxX k, ι_P y_F] g :=
          DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ by
            fin_cases i <;> [simp [ev, ι_P, x_F]; simp [ev]] :
            ι_P.comp ev = MvPolynomial.aeval ![puiseuxX k, ι_P y_F]) g
        have hroot : (∏ j, (Polynomial.X - Polynomial.C (y_inf j))).eval (ι_P y_F) = 0 := by
          rw [← hprod, (bivar_eval_eq χ (puiseuxX k) (ι_P y_F)).1, ← haeval_ι, hy, map_zero]
        rw [Polynomial.eval_prod] at hroot; obtain ⟨ℓ, _, hℓ_eq⟩ := Finset.prod_eq_zero_iff.mp hroot
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hℓ_eq
        have hz_ι : ι_P (z : F) = MvPolynomial.aeval ![puiseuxX k, y_inf ℓ] f₁ /
            ∏ j ∈ Finset.univ.erase ℓ, (y_inf ℓ - y_inf j) := by
          change ι_P (ev f₁ / χ_y) = _
          rw [map_div₀, haeval_ι, hℓ_eq, haeval_ι, hℓ_eq,
            ← (bivar_eval_eq χ (puiseuxX k) (y_inf ℓ)).2, hprod, eval_derivative_prod_X_sub_C]
        have hexp_lt := newton_corollary_abel_minus_one hmon h0 hn y_inf hy_dist hslopes hf₁ ℓ
        rw [← hz_ι, puiseuxHighestExp_placeInftyToPuiseux hF P hP (Units.ne_zero z),
          WithBot.coe_lt_coe] at hexp_lt
        have he_q : (0 : ℚ) < (er : ℚ) := Nat.cast_pos.mpr (Place.ramificationIdx_pos _ P)
        have hord_int : (er : ℤ) < P.ord (z : F) := by
          exact_mod_cast (by linarith [(div_lt_iff₀ he_q).mp hexp_lt] : (er : ℚ) < P.ord (z : F))
        rw [hp_pole, hdiff]; omega
  have hinj : Function.Injective
      ((abelWeilDifferentialLinearMap hF χ y_F).domRestrict (abelOmegaPolySpace χ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨f₁, hf₁⟩ hker; apply Subtype.ext
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, abelWeilDifferentialLinearMap_apply,
      abelWeilDifferential_def] at hker
    have hmul0 : ev f₁ / χ_y = 0 := repartitionDualMulRight_injective hF hdx_ne
      (by simpa [repartitionDualMulRight_apply] using hker)
    have hf₁0 := (div_eq_zero_iff.mp hmul0).resolve_right hχ_y_ne; by_contra hne
    have hq_ne : bivarPoly f₁ ≠ 0 := fun h0q ↦ hne (by
      rw [bivarPoly_def] at h0q
      exact (Polynomial.Bivariate.equivMvPolynomial k).symm.injective (by simpa using h0q))
    have hdeg_le : (bivarPoly f₁).natDegree ≤ (bivarPoly χ).natDegree - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
        ext i
        have hb := coeff_bivarPoly_coeff f₁ (Finsupp.single 0 i + Finsupp.single 1 j)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at hb
        rw [Polynomial.coeff_zero, hb]; by_contra hcs
        have hmem := (mem_abelOmegaMonomials_iff hmon h0 hn).mp
          (mem_abelOmegaPolySpace_iff_support.mp hf₁ _ (MvPolynomial.mem_support_iff.mpr hcs))
        have hint := ((mem_interior_curveNewtonPolygon_iff hmon h0 hn _).mp hmem).2.2.1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Finsupp.add_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          zero_add, Nat.cast_add] at hint
        have : j + 1 < (bivarPoly χ).natDegree := (by exact_mod_cast hint); omega
    set q_rat : (RatFunc k)[X] := (bivarPoly f₁).map (algebraMap k[X] (RatFunc k))
    have hq_rat_ne :=
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective k[X] (RatFunc k))).mpr hq_ne
    have haev_q : Polynomial.aeval y_F q_rat = 0 := by
      rwa [Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X,
        bivarPoly_def, AlgEquiv.apply_symm_apply]
    have hmin_deg : (minpoly (RatFunc k) y_F).natDegree = (bivarPoly χ).natDegree := by
      rw [minpoly_ratFunc_eq_map_of_aeval_eq_zero hirr hmon' hy, ← bivarPoly_def]
      exact hmon.natDegree_map _
    have := (Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc k) y_F haev_q)
      hq_rat_ne).trans Polynomial.natDegree_map_le; omega
  have hfin_eq : Module.finrank k ↥(abelWeilDifferentialSpace hF χ y_F) =
      (abelOmegaMonomials χ).card := by
    rw [abelWeilDifferentialSpace_def, ← LinearMap.range_domRestrict,
      (LinearEquiv.ofInjective _ hinj).finrank_eq.symm, (newton_corollary_dim hmon h0 hn).1]
  have : FiniteDimensional k ↥(weilDifferentialFiltration (0 : Divisor k F)) :=
    finiteDimensional_weilDifferentialFiltration hF 0
  refine ⟨hle, hfin_eq, ?_⟩
  rw [← hfin_eq, ← finrank_weilDifferentialFiltration_zero hF hex]; exact Submodule.finrank_mono hle

/-- **Equality of Abel's Differentials and Holomorphic Weil Differentials**:
Under the hypotheses of `abelWeilDifferentialSpace_le_holomorphic`, whenever $g = \gamma$, Abel's
differentials equal $\Omega_F(0)$. -/
theorem abelWeilDifferentialSpace_eq_holomorphic (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {χ : MvPolynomial (Fin 2) k} (hirr : Irreducible χ)
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0)
    (hsm : Ideal.span {χ, pderiv 0 χ, pderiv 1 χ} = ⊤) {y_F : F} (hgen : (RatFunc k)⟮y_F⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc k) F RatFunc.X, y_F] χ = 0)
    (y_inf : Fin (bivarPoly χ).natDegree → puiseuxField k)
    (hprod : (bivarPoly χ).map (Polynomial.aeval (puiseuxX k)).toRingHom =
      ∏ ℓ, (Polynomial.X - Polynomial.C (y_inf ℓ))) (hy_dist : HasDistinctHighestTerms y_inf)
    (hslopes : ∀ ℓ, puiseuxExp (hy_dist.ne_zero ℓ) = curveSlopes χ ℓ)
    (hgenus : genus k F = (abelOmegaMonomials χ).card) :
    have : CharZero (RatFunc k) := IsFractionRing.charZero_of_isFractionRing k[X]
    abelWeilDifferentialSpace hF χ y_F = weilDifferentialFiltration (0 : Divisor k F) := by
  have : CharZero (RatFunc k) := IsFractionRing.charZero_of_isFractionRing k[X]
  obtain ⟨hle, hfin_eq, _⟩ := abelWeilDifferentialSpace_le_holomorphic hF hex hirr hmon h0 hsm
    hgen hy y_inf hprod hy_dist hslopes
  have : FiniteDimensional k ↥(weilDifferentialFiltration (0 : Divisor k F)) :=
    finiteDimensional_weilDifferentialFiltration hF 0
  exact Submodule.eq_of_le_of_finrank_eq hle
    (hfin_eq.trans (hgenus.symm.trans (finrank_weilDifferentialFiltration_zero hF hex).symm))

end MainHolomorphic

/-! ### Section 3: Initial-Form Smoothness and Generic Holomorphic Differentials -/

section GenericHolomorphic
open AlgebraicGeometry PaperLib.AlgebraicGeometry

private lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra ℂ (Fin 2 → ℤ))
    (m : Fin 2 → ℤ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical induction s using Finset.induction_on with
  | empty => rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

/-- **Khovanskii Initial-Form Smoothness Implies Distinct Puiseux Highest Terms**:
If $\chi \in \mathbb{C}[x, y]$ with $\chi(0, 0) \neq 0$ has Laurent polynomial $f_c = \sum_{m \in L}
c(m)\chi^m$ whose initial forms $\mathrm{in}_n(f_c)$ are smooth on $(\mathbb{C}^\times)^2$ for all
$n \in \mathbb{Z}^2$, every Puiseux root tuple of $\chi(x, Y)$ has `HasDistinctHighestTerms`. -/
theorem hasDistinctHighestTerms_of_toricInitialForm {χ : MvPolynomial (Fin 2) ℂ}
    {L : Finset (Fin 2 → ℤ)} {c : L → ℂ} (h0 : χ.coeff 0 ≠ 0)
    (hmv : mvPolyToLaurent χ = toricLaurentPoly L c)
    (hinit : ∀ n : Fin 2 → ℤ, Ideal.span {toricInitialForm L c n,
      toricEulerDeriv 0 (toricInitialForm L c n), toricEulerDeriv 1 (toricInitialForm L c n)} = ⊤)
    (y_inf : Fin (bivarPoly χ).natDegree → puiseuxField ℂ)
    (hprod : (bivarPoly χ).map (Polynomial.aeval (puiseuxX ℂ)).toRingHom =
      ∏ ℓ, (Polynomial.X - Polynomial.C (y_inf ℓ))) : HasDistinctHighestTerms y_inf := by
  classical
  let ev (z : puiseuxField ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] puiseuxField ℂ :=
    MvPolynomial.aeval ![puiseuxX ℂ, z]
  have hy0 (ℓ : Fin (bivarPoly χ).natDegree) : y_inf ℓ ≠ 0 := fun hℓ0 ↦ by
    have hev0 : ((bivarPoly χ).map (Polynomial.aeval (puiseuxX ℂ)).toRingHom).eval 0 = 0 := by
      rw [hprod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ0])
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hev0
    have hexp := puiseuxHighestExp_aeval_puiseuxX (K := ℂ) (p := (bivarPoly χ).coeff 0)
      (fun hz ↦ h0 (by simpa [hz] using (coeff_bivarPoly_coeff χ 0).symm))
    change puiseuxHighestExp (((Polynomial.aeval (puiseuxX ℂ)).toRingHom) _) = _ at hexp
    rw [hev0, puiseuxHighestExp_zero] at hexp; exact WithBot.bot_ne_coe hexp
  rw [hasDistinctHighestTerms_def]; refine ⟨hy0, fun ℓ k hne heq hlc ↦ ?_⟩
  set q : ℚ := puiseuxExp (hy0 ℓ)
  have ho_ℓ : (y_inf ℓ).1.order = -q := by simp [q, puiseuxExp_def]
  have ho_k : (y_inf k).1.order = -q := by
    rw [puiseuxHighestExp_of_ne_zero (hy0 ℓ), puiseuxHighestExp_of_ne_zero (hy0 k),
      WithBot.coe_eq_coe, puiseuxExp_def, puiseuxExp_def] at heq; linarith
  set a : ℂ := (y_inf ℓ).1.coeff (-q)
  have ha : a ≠ 0 := by
    rw [show a = (y_inf ℓ).1.leadingCoeff by rw [HahnSeries.leadingCoeff_eq, ho_ℓ]]
    exact HahnSeries.leadingCoeff_ne_zero.mpr (ZeroMemClass.coe_eq_zero.not.mpr (hy0 ℓ))
  have hk_a : (y_inf k).1.coeff (-q) = a := by
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ho_ℓ, ho_k] at hlc; exact hlc.symm
  have hmv_s (g : MvPolynomial (Fin 2) ℂ) (s : Fin 2 →₀ ℕ) :
      (mvPolyToLaurent g).coeff ![↑(s 0), ↑(s 1)] = g.coeff s := by
    rw [mvPolyToLaurent_coeff_natCast]; congr 1; ext i; fin_cases i <;> simp
  have h00_L : (![0, 0] : Fin 2 → ℤ) ∈ L := by
    by_contra hnot; apply h0; rw [← hmv_s χ 0]; simp [hmv, hnot]
  set N : ℕ := q.den; set M : ℤ := q.num; set nv : Fin 2 → ℤ := ![-(N : ℤ), -M]
  have hN_q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr q.pos
  set dm : ℤ := (L.image fun m ↦ planarDot m nv).min' ⟨_, Finset.mem_image_of_mem _ h00_L⟩
  set rm : ℚ := (dm : ℚ) / (N : ℚ)
  have hD_le (m : Fin 2 → ℤ) (hm : m ∈ L) : dm ≤ planarDot m nv :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)
  obtain ⟨m₀, hm₀, hm₀_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (L.image fun m ↦ planarDot m nv) _)
  have hD_iff (m : Fin 2 → ℤ) (hm : m ∈ L) :
      (∀ m' ∈ L, planarDot m nv ≤ planarDot m' nv) ↔ planarDot m nv = dm :=
    ⟨fun hle ↦ le_antisymm ((hle m₀ hm₀).trans_eq hm₀_eq) (hD_le m hm),
     fun heqm m' hm' ↦ heqm ▸ hD_le m' hm'⟩
  have hexp_s (s : Fin 2 →₀ ℕ) :
      -(s 0 : ℚ) + (s 1 : ℚ) * (-q) = (planarDot ![↑(s 0), ↑(s 1)] nv : ℚ) / (N : ℚ) := by
    have hqN : q * (N : ℚ) = (M : ℚ) := by rw [← q.num_div_den]; exact div_mul_cancel₀ _ hN_q
    rw [eq_div_iff hN_q]; simp only [planarDot_def, nv, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; linear_combination -(s 1 : ℚ) * hqN
  have hlc_pow (x : HahnSeries ℚ ℂ) (m : ℕ) : (x ^ m).leadingCoeff = x.leadingCoeff ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]
  have haev {g : MvPolynomial (Fin 2) ℂ} (hgL : ∀ s ∈ g.support, ![↑(s 0), ↑(s 1)] ∈ L)
      {z : puiseuxField ℂ} (hzo : z.1.order = -q) :
      (∀ r < rm, (ev z g).1.coeff r = 0) ∧ (ev z g).1.coeff rm =
        ∑ s ∈ g.support with planarDot ![↑(s 0), ↑(s 1)] nv = dm,
          g.coeff s * z.1.coeff (-q) ^ (s 1) := by
    have htm (s : Fin 2 →₀ ℕ) (r : ℚ) :
        (ev z (monomial s (g.coeff s))).1.coeff r =
          g.coeff s * (z.1 ^ (s 1)).coeff (r - -(s 0 : ℚ)) := by
      rw [aeval_monomial_fin_two, ← mul_assoc, MulMemClass.coe_mul, IntermediateField.coe_pow,
        puiseuxX_def, puiseuxField.single_pow, puiseuxField.algebraMap_mul_single,
        puiseuxField.coe_single, one_pow, mul_one, mul_neg, mul_one, HahnSeries.coeff_single_mul]
    have hop (m : ℕ) : (z.1 ^ m).order = (m : ℚ) * (-q) := by
      rw [HahnSeries.order_pow, hzo, nsmul_eq_mul]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · conv_lhs => rw [g.as_sum, map_sum, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [htm, HahnSeries.coeff_eq_zero_of_lt_order, mul_zero]; rw [hop]
      have hle_s : rm ≤ (planarDot ![↑(s 0), ↑(s 1)] nv : ℚ) / (N : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hD_le _ (hgL s hs)) hN_pos.le
      linarith [hexp_s s]
    · conv_lhs => rw [g.as_sum, map_sum, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [htm]; split_ifs with hds
      · have heq_r : rm - -(s 0 : ℚ) = (z.1 ^ (s 1)).order := by
          rw [hop]; have := hexp_s s; rw [hds] at this; linarith
        rw [heq_r, ← HahnSeries.leadingCoeff_eq, hlc_pow, HahnSeries.leadingCoeff_eq, hzo]
      · have hgt := lt_of_le_of_ne (hD_le _ (hgL s hs)) (Ne.symm hds)
        have hlt_r : rm < (planarDot ![↑(s 0), ↑(s 1)] nv : ℚ) / (N : ℚ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hgt) hN_pos
        rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hop]; linarith [hexp_s s]), mul_zero]
  have hχL (s : Fin 2 →₀ ℕ) (hs : s ∈ χ.support) : ![↑(s 0), ↑(s 1)] ∈ L := by
    by_contra hnot; exact MvPolynomial.mem_support_iff.mp hs
      (by rw [← hmv_s χ s, hmv, toricLaurentPoly_coeff, dite_eq_right hnot])
  set g₁ : MvPolynomial (Fin 2) ℂ := X 1 * pderiv 1 χ
  have hg₁L (s : Fin 2 →₀ ℕ) (hs : s ∈ g₁.support) : ![↑(s 0), ↑(s 1)] ∈ L := by
    by_contra hnot; apply MvPolynomial.mem_support_iff.mp hs
    rw [← hmv_s g₁ s, ← toricEulerDeriv_mvPolyToLaurent, hmv, toricEulerDeriv_coeff,
      toricLaurentPoly_coeff, dite_eq_right hnot, mul_zero]
  have hp_ord (s : Finset (Fin (bivarPoly χ).natDegree))
      (f : Fin (bivarPoly χ).natDegree → HahnSeries ℚ ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
      ∏ i ∈ s, f i ≠ 0 ∧ (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
    induction s using Finset.induction_on with
    | empty => simp [HahnSeries.order_one]
    | insert b s hbs ih =>
      obtain ⟨hp_nz, hpo⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hb := hf b (Finset.mem_insert_self b s)
      rw [Finset.prod_insert hbs, Finset.sum_insert hbs]
      exact ⟨mul_ne_zero hb hp_nz, (HahnSeries.order_mul hb hp_nz).trans (by rw [hpo])⟩
  have _ : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset
    (insert (0 : ℂ) (Finset.univ.image fun j ↦ (y_inf j).1.coeff (-q)))
  have ht0 : t ≠ 0 := fun h ↦ ht_not (h ▸ Finset.mem_insert_self _ _)
  have htj (j : Fin _) : t ≠ (y_inf j).1.coeff (-q) :=
    fun h ↦ ht_not (Finset.mem_insert_of_mem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let z_t : puiseuxField ℂ := puiseuxField.single ℂ (-q) t
  have hzto : z_t.1.order = -q := by rw [puiseuxField.coe_single]; exact HahnSeries.order_single ht0
  have hzts (j : Fin _) : (z_t - y_inf j).1 ≠ 0 ∧
      (z_t - y_inf j).1.order = min (-q) (y_inf j).1.order := by
    set oj := (y_inf j).1.order
    have hcm : (z_t - y_inf j).1.coeff (min (-q) oj) ≠ 0 := by
      rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, puiseuxField.coe_single]
      rcases le_or_gt (-q) oj with hle | hgt
      · rw [min_eq_left hle, HahnSeries.coeff_single_same, sub_ne_zero]; exact htj j
      · rw [min_eq_right hgt.le, HahnSeries.coeff_single_of_ne hgt.ne, zero_sub, neg_ne_zero,
          ← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr (ZeroMemClass.coe_eq_zero.not.mpr (hy0 j))
    have hnz : (z_t - y_inf j).1 ≠ 0 := fun h0 ↦ hcm (by simp [h0])
    refine ⟨hnz, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hcm)
      ((HahnSeries.le_order_iff_forall hnz).mpr fun r hr ↦ ?_)⟩
    obtain ⟨hr1, hr2⟩ := lt_min_iff.mp hr
    rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, puiseuxField.coe_single,
      HahnSeries.coeff_single_of_ne hr1.ne, HahnSeries.coeff_eq_zero_of_lt_order hr2, sub_zero]
  have hr_le : rm ≤ ∑ j, min (-q) (y_inf j).1.order := by
    have haev_zt : (ev z_t χ).1 = ∏ j, (z_t - y_inf j).1 := by
      have hp : ev z_t χ = ∏ j, (z_t - y_inf j) := by
        rw [← (bivar_eval_eq χ (puiseuxX ℂ) z_t).1, hprod, Polynomial.eval_prod]; simp
      rw [hp]; exact map_prod (puiseuxField ℂ).val _ _
    obtain ⟨hp_nz, hpo⟩ := hp_ord Finset.univ (fun j ↦ (z_t - y_inf j).1) fun j _ ↦ (hzts j).1
    have hle := (HahnSeries.le_order_iff_forall (haev_zt ▸ hp_nz)).mpr (haev hχL hzto).1
    rw [haev_zt, hpo] at hle; exact hle.trans_eq (Finset.sum_congr rfl fun j _ ↦ (hzts j).2)
  have hg₁0 : (ev (y_inf ℓ) g₁).1.coeff rm = 0 := by
    have hg₁_eq : ev (y_inf ℓ) g₁ = y_inf ℓ * ∏ j ∈ Finset.univ.erase ℓ, (y_inf ℓ - y_inf j) := by
      rw [show g₁ = X 1 * pderiv 1 χ from rfl, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, ← (bivar_eval_eq χ (puiseuxX ℂ) (y_inf ℓ)).2, hprod,
        eval_derivative_prod_X_sub_C]
    by_cases hw0 : ev (y_inf ℓ) g₁ = 0; · simp [hw0]
    have hfac (j : Fin _) (hj : j ∈ Finset.univ.erase ℓ) : (y_inf ℓ - y_inf j).1 ≠ 0 :=
      ZeroMemClass.coe_eq_zero.not.mpr fun h0 ↦ hw0 (by
        rw [hg₁_eq, Finset.prod_eq_zero hj h0, mul_zero])
    have hk_mem : k ∈ Finset.univ.erase ℓ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩
    have hge_j (j : Fin _) (hj : j ∈ Finset.univ.erase ℓ) :
        min (-q) (y_inf j).1.order ≤ (y_inf ℓ - y_inf j).1.order :=
      (HahnSeries.le_order_iff_forall (hfac j hj)).mpr fun r hr ↦ by
        obtain ⟨hr1, hr2⟩ := lt_min_iff.mp hr
        rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub,
          HahnSeries.coeff_eq_zero_of_lt_order (ho_ℓ ▸ hr1),
          HahnSeries.coeff_eq_zero_of_lt_order hr2, sub_zero]
    have hgt_k : min (-q) (y_inf k).1.order < (y_inf ℓ - y_inf k).1.order := by
      refine lt_of_le_of_ne (hge_j k hk_mem) fun heqk ↦ ?_; rw [ho_k, min_self] at heqk
      have hc0 : (y_inf ℓ - y_inf k).1.coeff (-q) = 0 := by
        rw [AddSubgroupClass.coe_sub, HahnSeries.coeff_sub, hk_a, sub_self]
      exact HahnSeries.leadingCoeff_ne_zero.mpr (hfac k hk_mem)
        (by rw [HahnSeries.leadingCoeff_eq, ← heqk, hc0])
    obtain ⟨hp_nz, hpo⟩ := hp_ord (Finset.univ.erase ℓ) (fun j ↦ (y_inf ℓ - y_inf j).1) hfac
    have hw_coe : (ev (y_inf ℓ) g₁).1 =
        (y_inf ℓ).1 * ∏ j ∈ Finset.univ.erase ℓ, (y_inf ℓ - y_inf j).1 := by
      rw [hg₁_eq, MulMemClass.coe_mul]; congr 1; exact map_prod (puiseuxField ℂ).val _ _
    have hw_ord : (ev (y_inf ℓ) g₁).1.order =
        -q + ∑ j ∈ Finset.univ.erase ℓ, (y_inf ℓ - y_inf j).1.order := by
      rw [hw_coe, HahnSeries.order_mul (ZeroMemClass.coe_eq_zero.not.mpr (hy0 ℓ)) hp_nz, ho_ℓ, hpo]
    have huniv := (Finset.add_sum_erase Finset.univ
      (fun j ↦ min (-q) (y_inf j).1.order) (Finset.mem_univ ℓ)).symm
    rw [ho_ℓ, min_self] at huniv
    exact HahnSeries.coeff_eq_zero_of_lt_order
      (by linarith [Finset.sum_lt_sum hge_j ⟨k, hk_mem, hgt_k⟩])
  let u_a : ℂˣ := Units.mk0 a ha
  let φ_a : AddMonoidAlgebra ℂ (Fin 2 → ℤ) →+* ℂ := AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    { toFun := fun m : Multiplicative (Fin 2 → ℤ) ↦ ((u_a ^ m.toAdd 1 : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul] }
    fun _ _ ↦ Commute.all _ _
  have hφs (m : Fin 2 → ℤ) (d : ℂ) : φ_a (AddMonoidAlgebra.single m d) = d * a ^ (m 1) := by
    simp [φ_a, u_a]
  have hφm (r : ℂ) (x : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) : φ_a (r • x) = r * φ_a x := by
    rw [Algebra.smul_def, map_mul, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, hφs, Pi.zero_apply, zpow_zero, mul_one]
  set Ff := toricInitialForm L c nv
  have hFc (m : Fin 2 → ℤ) :
      Ff.coeff m = if planarDot m nv = dm then (mvPolyToLaurent χ).coeff m else 0 := by
    rw [toricInitialForm_coeff, hmv, toricLaurentPoly_coeff]
    by_cases hm : m ∈ L <;> simp [hm, hD_iff]
  have hφ_eq {H : AddMonoidAlgebra ℂ (Fin 2 → ℤ)} {g : MvPolynomial (Fin 2) ℂ}
      (hHc : ∀ m, H.coeff m = if planarDot m nv = dm then (mvPolyToLaurent g).coeff m else 0) :
      φ_a H = ∑ s ∈ g.support with planarDot ![↑(s 0), ↑(s 1)] nv = dm, g.coeff s * a ^ (s 1) := by
    have hH_sum : H = ∑ s ∈ g.support with planarDot ![↑(s 0), ↑(s 1)] nv = dm,
        AddMonoidAlgebra.single ![↑(s 0), ↑(s 1)] (g.coeff s) := by
      ext m; rw [hHc m, sum_coeff, Finset.sum_filter]; conv_lhs => rw [g.as_sum, map_sum, sum_coeff]
      split_ifs with hdm
      · refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [mvPolyToLaurent_monomial]; split_ifs with hds
        · rfl
        · simp [show (![(s 0 : ℤ), (s 1 : ℤ)] : Fin 2 → ℤ) ≠ m from fun h ↦ hds (h ▸ hdm)]
      · symm; refine Finset.sum_eq_zero fun s _ ↦ ?_; split_ifs with hds
        · simp [show (![(s 0 : ℤ), (s 1 : ℤ)] : Fin 2 → ℤ) ≠ m from fun h ↦ hdm (h ▸ hds)]
        · rfl
    rw [hH_sum, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hφs]; simp
  have hφF : φ_a Ff = 0 := by
    rw [hφ_eq hFc, ← (haev hχL ho_ℓ).2]
    have hroot : ev (y_inf ℓ) χ = 0 := by
      rw [← (bivar_eval_eq χ (puiseuxX ℂ) (y_inf ℓ)).1, hprod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp)
    simp [hroot]
  have hφD1 : φ_a (toricEulerDeriv 1 Ff) = 0 := by
    rw [hφ_eq (g := g₁) fun m ↦ by rw [toricEulerDeriv_coeff, hFc, mul_ite, mul_zero,
      ← toricEulerDeriv_mvPolyToLaurent, toricEulerDeriv_coeff]]
    exact (haev hg₁L ho_ℓ).2.symm.trans hg₁0
  have heuler : (-(N : ℂ)) • toricEulerDeriv 0 Ff + (-(M : ℂ)) • toricEulerDeriv 1 Ff =
      (dm : ℂ) • Ff := by
    ext m; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, toricEulerDeriv_coeff, hFc]; split_ifs with hdm
    · simp only [planarDot_def, nv, Matrix.cons_val_zero, Matrix.cons_val_one] at hdm
      have hdm_c : ((m 0 * -(N : ℤ) + m 1 * -M : ℤ) : ℂ) = (dm : ℂ) := by exact_mod_cast hdm
      push_cast at hdm_c; linear_combination hdm_c * (mvPolyToLaurent χ).coeff m
    · ring
  have hφ_e := congrArg φ_a heuler; simp only [map_add, hφm, hφF, hφD1, mul_zero, add_zero] at hφ_e
  have hφD0 : φ_a (toricEulerDeriv 0 Ff) = 0 :=
    (mul_eq_zero.mp hφ_e).resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr q.den_nz))
  have hker : Ideal.span {Ff, toricEulerDeriv 0 Ff, toricEulerDeriv 1 Ff} ≤ RingHom.ker φ_a := by
    rw [Ideal.span_le]; rintro y (rfl | rfl | rfl); exacts [hφF, hφD0, hφD1]
  exact one_ne_zero ((map_one φ_a).symm.trans (hker (by rw [hinit nv]; trivial)))

private abbrev curveRatPoly (χ : MvPolynomial (Fin 2) ℂ) : (RatFunc ℂ)[X] :=
  (bivarPoly χ).map (algebraMap ℂ[X] (RatFunc ℂ))

private lemma irreducible_curveRatPoly {χ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible χ)
    (hmon : (bivarPoly χ).Monic) : Irreducible (curveRatPoly χ) :=
  hmon.irreducible_iff_irreducible_map_fraction_map.mp (bivarPoly_def χ ▸
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).symm.toMulEquiv).mpr hirr)

private lemma adjoinRoot_curveRatPoly_algEquiv.{u} {χ : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible χ) (hmon : (bivarPoly χ).Monic)
    {F : Type u} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ (RatFunc ℂ) F] [FiniteDimensional (RatFunc ℂ) F] {y_F : F}
    (hgen : (RatFunc ℂ)⟮y_F⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc ℂ) F RatFunc.X, y_F] χ = 0) :
    have : Fact (Irreducible (curveRatPoly χ)) := ⟨irreducible_curveRatPoly hirr hmon⟩
    Nonempty (AdjoinRoot (curveRatPoly χ) ≃ₐ[ℂ] F) := by
  let _ : Fact (Irreducible (curveRatPoly χ)) := ⟨irreducible_curveRatPoly hirr hmon⟩
  let e_top : ↥(RatFunc ℂ)⟮y_F⟯ ≃ₐ[RatFunc ℂ] F :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  let pb : PowerBasis (RatFunc ℂ) F :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral y_F)).map e_top
  have hpb_gen : pb.gen = y_F := by simp [pb, e_top, IntermediateField.adjoin.powerBasis_gen]
  have h₂ : Polynomial.aeval pb.gen (curveRatPoly χ) = 0 := by
    rw [hpb_gen, curveRatPoly, Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial,
      RatFunc.algebraMap_X, bivarPoly_def, AlgEquiv.apply_symm_apply, hy]
  have h₁ :
      Polynomial.aeval (AdjoinRoot.root (curveRatPoly χ)) (minpoly (RatFunc ℂ) pb.gen) = 0 := by
    rw [hpb_gen, minpoly_ratFunc_eq_map_of_aeval_eq_zero hirr (bivarPoly_def χ ▸ hmon) hy,
      ← bivarPoly_def]
    exact AdjoinRoot.eval₂_root (curveRatPoly χ)
  exact ⟨(AdjoinRoot.equiv' (curveRatPoly χ) pb h₁ h₂).restrictScalars ℂ⟩

private lemma adjoinRoot_curveRatPoly_props {χ : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible χ) (hmon : (bivarPoly χ).Monic) :
    have : Fact (Irreducible (curveRatPoly χ)) := ⟨irreducible_curveRatPoly hirr hmon⟩
    FiniteDimensional (RatFunc ℂ) (AdjoinRoot (curveRatPoly χ)) ∧
    IsFunctionField ℂ (AdjoinRoot (curveRatPoly χ)) ∧
    (RatFunc ℂ)⟮AdjoinRoot.root (curveRatPoly χ)⟯ = ⊤ ∧
    MvPolynomial.aeval ![algebraMap (RatFunc ℂ) (AdjoinRoot (curveRatPoly χ)) RatFunc.X,
      AdjoinRoot.root (curveRatPoly χ)] χ = 0 := by
  have hirr_p := irreducible_curveRatPoly hirr hmon
  let _ : Fact (Irreducible (curveRatPoly χ)) := ⟨hirr_p⟩
  have hfd : FiniteDimensional (RatFunc ℂ) (AdjoinRoot (curveRatPoly χ)) :=
    (AdjoinRoot.powerBasis hirr_p.ne_zero).finite
  have hgen : (RatFunc ℂ)⟮AdjoinRoot.root (curveRatPoly χ)⟯ = ⊤ := by
    rw [eq_top_iff]; rintro z -
    induction z using AdjoinRoot.induction_on with | ih q =>
      rw [← AdjoinRoot.aeval_eq]
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X]
        exact mul_mem (IntermediateField.algebraMap_mem _ c)
          (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) n)
  have hy : MvPolynomial.aeval ![algebraMap (RatFunc ℂ) (AdjoinRoot (curveRatPoly χ)) RatFunc.X,
      AdjoinRoot.root (curveRatPoly χ)] χ = 0 := by
    have hmap : curveRatPoly χ = (bivarPoly χ).map (algebraMap ℂ[X] (RatFunc ℂ)) := rfl
    have hroot : Polynomial.aeval (AdjoinRoot.root (curveRatPoly χ))
        ((bivarPoly χ).map (algebraMap ℂ[X] (RatFunc ℂ))) = 0 := by
      rw [← hmap, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rwa [Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X,
      bivarPoly_def, AlgEquiv.apply_symm_apply] at hroot
  exact ⟨hfd, (IsFunctionField.ratFunc ℂ).finite_extension, hgen, hy⟩

private lemma toricCurve_isFractionRing_adjoinRoot {R_T : Type} [CommRing R_T] [Algebra ℂ R_T]
    (equiv_T : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ≃ₐ[ℂ] R_T)
    {χ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible χ) (hmon : (bivarPoly χ).Monic)
    (h0 : χ.coeff 0 ≠ 0) :
    have : Fact (Irreducible (curveRatPoly χ)) := ⟨irreducible_curveRatPoly hirr hmon⟩
    ∃ ψbar : (R_T ⧸ Ideal.span {equiv_T (mvPolyToLaurent χ)}) →ₐ[ℂ] AdjoinRoot (curveRatPoly χ),
      let _ : Algebra (R_T ⧸ Ideal.span {equiv_T (mvPolyToLaurent χ)})
        (AdjoinRoot (curveRatPoly χ)) := ψbar.toRingHom.toAlgebra
      IsFractionRing (R_T ⧸ Ideal.span {equiv_T (mvPolyToLaurent χ)})
        (AdjoinRoot (curveRatPoly χ)) := by
  classical
  let _ : Fact (Irreducible (curveRatPoly χ)) := ⟨irreducible_curveRatPoly hirr hmon⟩
  let F_χ := AdjoinRoot (curveRatPoly χ)
  obtain ⟨_, _, _, hy₀⟩ := adjoinRoot_curveRatPoly_props hirr hmon
  let x₀ : F_χ := algebraMap (RatFunc ℂ) F_χ RatFunc.X
  let y₀ : F_χ := AdjoinRoot.root (curveRatPoly χ)
  have hx₀_ne : x₀ ≠ 0 := by
    simpa [x₀] using (algebraMap (RatFunc ℂ) F_χ).injective.ne RatFunc.X_ne_zero
  have hy₀_ne : y₀ ≠ 0 := fun hy0 ↦ by
    have hev0 : MvPolynomial.aeval ![x₀, (0 : F_χ)] χ = 0 := hy0 ▸ hy₀
    rw [← (bivar_eval_eq χ x₀ 0).1, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      at hev0
    have hcomp : Polynomial.aeval (R := ℂ) x₀ = (IsScalarTower.toAlgHom ℂ (RatFunc ℂ) F_χ).comp
        (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)) :=
      Polynomial.algHom_ext (by simp [x₀, RatFunc.algebraMap_X])
    have hp0 : (bivarPoly χ).coeff 0 = 0 := (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
      ((algebraMap (RatFunc ℂ) F_χ).injective (by simpa [hcomp] using hev0))
    exact h0 (by simpa [hp0] using (coeff_bivarPoly_coeff χ 0).symm)
  let u_x : F_χˣ := Units.mk0 x₀ hx₀_ne; let u_y : F_χˣ := Units.mk0 y₀ hy₀_ne
  let ψ : AddMonoidAlgebra ℂ (Fin 2 → ℤ) →ₐ[ℂ] F_χ :=
    AddMonoidAlgebra.lift ℂ F_χ (Fin 2 → ℤ)
      { toFun := fun m : Multiplicative (Fin 2 → ℤ) ↦ ((u_x ^ m.toAdd 0 * u_y ^ m.toAdd 1 : F_χˣ))
        map_one' := by simp
        map_mul' := fun _ _ ↦ by
          simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul]; ring }
  have hψ_single (m : Fin 2 → ℤ) (c : ℂ) :
      ψ (AddMonoidAlgebra.single m c) = algebraMap ℂ F_χ c * x₀ ^ m 0 * y₀ ^ m 1 := by
    simp [ψ, u_x, u_y, Algebra.smul_def, mul_assoc]
  have hψ_comp : ψ.comp mvPolyToLaurent = MvPolynomial.aeval ![x₀, y₀] :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [mvPolyToLaurent_def, hψ_single]
  have hker_ψ : RingHom.ker ψ.toRingHom = Ideal.span {mvPolyToLaurent χ} := by
    refine le_antisymm (fun h hh ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · set M : ℕ := h.coeff.support.sup fun m ↦ (-m 0).toNat + (-m 1).toNat
      have hM_nn {m : Fin 2 → ℤ} (hm : m ∈ h.coeff.support) :
          0 ≤ (M : ℤ) + m 0 ∧ 0 ≤ (M : ℤ) + m 1 := by
        have := Finset.le_sup (f := fun m : Fin 2 → ℤ ↦ (-m 0).toNat + (-m 1).toNat) hm; omega
      let g : MvPolynomial (Fin 2) ℂ := ∑ m ∈ h.coeff.support, MvPolynomial.monomial
        (Finsupp.single 0 ((M : ℤ) + m 0).toNat + Finsupp.single 1 ((M : ℤ) + m 1).toNat)
        (h.coeff m)
      have hmv_g : mvPolyToLaurent g = h * AddMonoidAlgebra.single ![(M : ℤ), (M : ℤ)] 1 := by
        ext v; rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one]; dsimp only [g]
        rw [map_sum, sum_coeff]; by_cases hv : v - ![(M : ℤ), (M : ℤ)] ∈ h.coeff.support
        · rw [Finset.sum_eq_single (v - ![(M : ℤ), (M : ℤ)])]
          · obtain ⟨hn0, hn1⟩ := hM_nn hv
            let s₀ := Finsupp.single (0 : Fin 2) ((M : ℤ) + (v - ![(M : ℤ), (M : ℤ)]) 0).toNat +
              Finsupp.single 1 ((M : ℤ) + (v - ![(M : ℤ), (M : ℤ)]) 1).toNat
            have heq : (![(s₀ 0 : ℤ), (s₀ 1 : ℤ)] : Fin 2 → ℤ) = v := by
              ext i; fin_cases i <;> simp [s₀] at hn0 hn1 ⊢ <;> omega
            rw [mvPolyToLaurent_monomial, heq, AddMonoidAlgebra.coeff_single,
              Finsupp.single_eq_same, sub_eq_add_neg]
          · intro m hm hne; obtain ⟨hn0, hn1⟩ := hM_nn hm
            rw [mvPolyToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            split_ifs with heq
            · exfalso; apply hne; have h0v := congrFun heq 0; have h1v := congrFun heq 1
              ext i; fin_cases i <;> simp at hn0 hn1 h0v h1v ⊢ <;> omega
            · rfl
          · intro hnot; exact absurd hv hnot
        · refine (Finset.sum_eq_zero fun m hm ↦ ?_).trans (Finsupp.notMem_support_iff.mp hv).symm
          obtain ⟨hn0, hn1⟩ := hM_nn hm
          rw [mvPolyToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          split_ifs with heq
          · exfalso; apply hv
            have hsub : v - ![(M : ℤ), (M : ℤ)] = m := by
              have h0v := congrFun heq 0; have h1v := congrFun heq 1
              ext i; fin_cases i <;> simp at hn0 hn1 h0v h1v ⊢ <;> omega
            rwa [hsub]
          · rfl
      have haev_g : MvPolynomial.aeval ![x₀, y₀] g = 0 := by
        rw [← hψ_comp, AlgHom.comp_apply, hmv_g, map_mul]
        change ψ.toRingHom h * ψ _ = 0; rw [RingHom.mem_ker.mp hh, zero_mul]
      have hdvd_rat : curveRatPoly χ ∣ (bivarPoly g).map (algebraMap ℂ[X] (RatFunc ℂ)) := by
        rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq,
          Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X,
          bivarPoly_def, AlgEquiv.apply_symm_apply]; exact haev_g
      have hmod0 : (bivarPoly g) %ₘ (bivarPoly χ) = 0 :=
        (Polynomial.map_eq_zero_iff (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mp
          (by rw [Polynomial.map_modByMonic _ hmon]; exact
            (Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map _)).mpr hdvd_rat)
      obtain ⟨q_biv, hq_biv⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hmod0
      have hg_eq : g = χ * Polynomial.Bivariate.equivMvPolynomial ℂ q_biv :=
        (Polynomial.Bivariate.equivMvPolynomial ℂ).symm.injective
          (by simpa [bivarPoly_def, map_mul] using hq_biv)
      have hinv : AddMonoidAlgebra.single ![(M : ℤ), (M : ℤ)] (1 : ℂ) *
          AddMonoidAlgebra.single ![-(M : ℤ), -(M : ℤ)] 1 = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        have hz : (![(M : ℤ), (M : ℤ)] + ![-(M : ℤ), -(M : ℤ)] : Fin 2 → ℤ) = 0 := by
          ext i; fin_cases i <;> simp
        rw [hz]; rfl
      refine Ideal.mem_span_singleton.mpr ⟨mvPolyToLaurent
        (Polynomial.Bivariate.equivMvPolynomial ℂ q_biv) *
        AddMonoidAlgebra.single ![-(M : ℤ), -(M : ℤ)] 1, ?_⟩
      calc h = (h * AddMonoidAlgebra.single ![(M : ℤ), (M : ℤ)] 1) *
              AddMonoidAlgebra.single ![-(M : ℤ), -(M : ℤ)] 1 := by rw [mul_assoc, hinv, mul_one]
        _ = (mvPolyToLaurent χ *
              mvPolyToLaurent (Polynomial.Bivariate.equivMvPolynomial ℂ q_biv)) *
              AddMonoidAlgebra.single ![-(M : ℤ), -(M : ℤ)] 1 := by rw [← hmv_g, hg_eq, map_mul]
        _ = _ := by ring
    · change ψ (mvPolyToLaurent χ) = 0; rw [← AlgHom.comp_apply, hψ_comp]; exact hy₀
  let f_T : R_T := equiv_T (mvPolyToLaurent χ); let A_T := R_T ⧸ Ideal.span {f_T}
  let ψ_T : R_T →ₐ[ℂ] F_χ := ψ.comp equiv_T.symm.toAlgHom
  have hker_T : RingHom.ker ψ_T.toRingHom = Ideal.span {f_T} := by
    ext r; rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change ψ.toRingHom (equiv_T.symm r) = 0 ↔ _
    rw [← RingHom.mem_ker, hker_ψ, Ideal.mem_span_singleton]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨equiv_T q, by simpa [f_T, map_mul] using congrArg equiv_T hq⟩,
      fun ⟨q, hq⟩ ↦ ⟨equiv_T.symm q, by simpa [f_T, map_mul] using congrArg equiv_T.symm hq⟩⟩
  let ψbar : A_T →ₐ[ℂ] F_χ := Ideal.Quotient.liftₐ (Ideal.span {f_T}) ψ_T
    (fun r hr ↦ RingHom.mem_ker.mp (hker_T.symm ▸ hr))
  have hinj : Function.Injective ψbar := (injective_iff_map_eq_zero ψbar).mpr fun z hz ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_T ▸ RingHom.mem_ker.mpr hz)
  let _ : IsDomain A_T := Function.Injective.isDomain ψbar.toRingHom hinj
  let _ : Algebra A_T F_χ := ψbar.toRingHom.toAlgebra
  let E : Subfield F_χ :=
    { carrier := {z | ∃ a b : A_T, b ≠ 0 ∧ z * ψbar b = ψbar a}
      mul_mem' := fun ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ ↦
        ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by rw [map_mul, map_mul, ← h₁, ← h₂]; ring⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := fun ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ ↦
        ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨a, b, hb, h⟩ ↦ ⟨-a, b, hb, by rw [map_neg, neg_mul, h]⟩
      inv_mem' := fun {z} ⟨a, b, hb, h⟩ ↦ by
        by_cases ha : a = 0
        · have hz0 : z = 0 := (mul_eq_zero.mp (by rw [h, ha, map_zero])).resolve_right
            ((map_eq_zero_iff ψbar hinj).not.mpr hb)
          exact ⟨0, 1, one_ne_zero, by simp [hz0]⟩
        · have hz_ne : z ≠ 0 := fun hz0 ↦
            ha ((map_eq_zero_iff ψbar hinj).mp (by simpa [hz0] using h.symm))
          exact ⟨b, a, ha, by rw [← h, inv_mul_cancel_left₀ hz_ne]⟩ }
  have hrange_E (a : A_T) : ψbar a ∈ E := ⟨a, 1, one_ne_zero, by simp⟩
  have hψ_E (u : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) : ψ u ∈ E := by
    have h := hrange_E (Ideal.Quotient.mk (Ideal.span {f_T}) (equiv_T u))
    have heq : ψbar (Ideal.Quotient.mk (Ideal.span {f_T}) (equiv_T u)) = ψ u := by
      change ψ_T (equiv_T u) = ψ u; simp [ψ_T]
    rwa [heq] at h
  have hx₀_E : x₀ ∈ E := by simpa [hψ_single] using hψ_E (AddMonoidAlgebra.single ![1, 0] 1)
  have hy₀_E : y₀ ∈ E := by simpa [hψ_single] using hψ_E (AddMonoidAlgebra.single ![0, 1] 1)
  have hpoly_E (P : ℂ[X]) : algebraMap (RatFunc ℂ) F_χ (algebraMap ℂ[X] (RatFunc ℂ) P) ∈ E := by
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add]; exact E.add_mem hp₁ hp₂
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) F_χ]
      exact E.mul_mem (by simpa [AlgHom.commutes] using hrange_E (algebraMap ℂ A_T c))
        (E.pow_mem hx₀_E n)
  have hrf_E (r : RatFunc ℂ) : algebraMap (RatFunc ℂ) F_χ r ∈ E := by
    rw [← RatFunc.num_div_denom r, map_div₀]; exact E.div_mem (hpoly_E r.num) (hpoly_E r.denom)
  have hall_E (z : F_χ) : z ∈ E := by
    induction z using AdjoinRoot.induction_on with | ih Q =>
      rw [← AdjoinRoot.aeval_eq]
      induction Q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => rw [map_add]; exact E.add_mem hq₁ hq₂
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X]
        exact E.mul_mem (hrf_E r) (E.pow_mem hy₀_E n)
  refine ⟨ψbar, (isLocalization_iff (nonZeroDivisors A_T) F_χ).mpr
    ⟨fun y ↦ IsUnit.mk0 _ ((map_eq_zero_iff ψbar hinj).not.mpr (nonZeroDivisors.ne_zero y.2)),
      fun z ↦ ?_, fun h ↦ ⟨1, by simp [hinj h]⟩⟩⟩
  obtain ⟨a, b, hb, hz⟩ := hall_E z
  exact ⟨(a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩), hz⟩

private lemma nonempty_toricCurve_functionField_algEquiv_adjoinRoot
    (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) (hne : Nonempty Φ.cones)
    {χ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible χ) (hmon : (bivarPoly χ).Monic)
    (h0 : χ.coeff 0 ≠ 0) (C : TauCeti.AlgebraicGeometry.RegularProjectiveCurveCat ℂ)
    (e : C.toScheme ≅ (toricHypersurfaceIdealSheaf Φ hne (mvPolyToLaurent χ)).subscheme)
    (he_over : e.hom.IsOver (Spec (.of ℂ))) :
    have : Fact (Irreducible (curveRatPoly χ)) := ⟨irreducible_curveRatPoly hirr hmon⟩
    Nonempty (C.toScheme.functionField ≃ₐ[ℂ] AdjoinRoot (curveRatPoly χ)) := by
  let _ : Fact (Irreducible (curveRatPoly χ)) := ⟨irreducible_curveRatPoly hirr hmon⟩
  let R_T := affineCoordinateRing Φ.lattice ⊥
  let equiv_T : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ≃ₐ[ℂ] R_T :=
    (AddMonoidAlgebra.domCongr ℂ ℂ planarCharacterEquiv).trans
      ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ ((Fin 2 → ℤ) →+ ℤ)).trans
        (denseTorusCoordinateRingEquiv Φ.lattice).symm)
  let f_T : R_T := equiv_T (mvPolyToLaurent χ); let A_T := R_T ⧸ Ideal.span {f_T}
  obtain ⟨ψbar, hFrac⟩ := toricCurve_isFractionRing_adjoinRoot equiv_T hirr hmon h0
  let _ : Algebra A_T (AdjoinRoot (curveRatPoly χ)) := ψbar.toRingHom.toAlgebra
  have : IsScalarTower ℂ A_T (AdjoinRoot (curveRatPoly χ)) :=
    .of_algebraMap_eq fun c ↦ (ψbar.commutes c).symm
  let q_hom : CommRingCat.of R_T ⟶ CommRingCat.of A_T :=
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f_T}))
  let π : Spec (.of A_T) ⟶ Φ.denseTorus := Spec.map q_hom
  have : IsClosedImmersion π :=
    IsClosedImmersion.spec_of_surjective q_hom Ideal.Quotient.mk_surjective
  let I₀ : Φ.denseTorus.IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {laurentToDenseTorusSection Φ (mvPolyToLaurent χ)})
  have hπ_ker : π.ker = I₀ := by
    dsimp only [π, I₀]; rw [Scheme.Hom.ker_Spec_map q_hom]
    have hker_q : RingHom.ker q_hom.hom = Ideal.span {f_T} := Ideal.mk_ker
    rw [hker_q, Ideal.map_span, Set.image_singleton, laurentToDenseTorusSection_def]; rfl
  let j : Φ.denseTorus ⟶ Φ.algebraicRealization := Φ.denseTorusι hne
  have hbot : (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ∈ Φ.cones := Φ.bot_mem hne.some.2
  have hj_struct : j ≫ Φ.algebraicRealizationStructureMap =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R_T)) := by
    dsimp only [j]; rw [Φ.denseTorusι_eq_affineToricChartι hne hbot]
    exact Φ.affineToricChartι_comp_algebraicRealizationStructureMap ⟨⊥, hbot⟩
  have hqc_comp : QuasiCompact (j ≫ Φ.algebraicRealizationStructureMap) := by
    rw [hj_struct]; infer_instance
  have : QuasiCompact j := QuasiCompact.of_comp j Φ.algebraicRealizationStructureMap
  let J := toricHypersurfaceIdealSheaf Φ hne (mvPolyToLaurent χ)
  have hcomap : J.comap j = I₀ := by
    dsimp only [J]; rw [toricHypersurfaceIdealSheaf_def]; exact I₀.comap_map_of_isOpenImmersion j
  let e_aff : Spec (.of A_T) ⟶ I₀.subscheme :=
    IsClosedImmersion.lift I₀.subschemeι π (by rw [I₀.ker_subschemeι, hπ_ker])
  have : IsIso e_aff :=
    IsClosedImmersion.isIso_lift I₀.subschemeι π (by rw [I₀.ker_subschemeι, hπ_ker])
  let u : I₀.subscheme ⟶ J.subscheme :=
    Scheme.IdealSheafData.subschemeMap I₀ J j (by rw [← hcomap]; exact J.le_map_comap j)
  have hPB : IsPullback I₀.subschemeι u j J.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _
      (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm
      (by rw [I₀.ker_subschemeι, J.ker_subschemeι, hcomap])
  have : IsOpenImmersion u := by rw [← IsPullback.isoPullback_hom_fst hPB.flip]; infer_instance
  let ι : Spec (.of A_T) ⟶ C.toScheme := e_aff ≫ u ≫ e.inv
  have hι_over : ι ≫ (C.toScheme ↘ Spec (.of ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A_T)) := by
    have he_inv : e.inv ≫ (C.toScheme ↘ Spec (.of ℂ)) = J.subscheme ↘ Spec (.of ℂ) :=
      (Iso.inv_comp_eq e).mpr he_over.comp_over.symm
    dsimp only [ι]
    rw [Category.assoc, Category.assoc, he_inv, J.over_eq_subschemeι_comp,
      Fan.algebraicRealization_over, ← Category.assoc u,
      Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc I₀.subschemeι, hj_struct,
      ← Category.assoc e_aff, IsClosedImmersion.lift_fac]
    dsimp only [π]; rw [← Spec.map_comp]; rfl
  exact Scheme.Hom.nonempty_functionField_algEquiv_of_isOpenImmersion ι hι_over
    (AdjoinRoot (curveRatPoly χ))

private lemma abel_holomorphic_model_props.{v} {χ : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible χ) (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0)
    (hjac : Ideal.span {χ, pderiv 0 χ, pderiv 1 χ} = ⊤)
    (y_inf : Fin (bivarPoly χ).natDegree → puiseuxField ℂ)
    (hprod : (bivarPoly χ).map (Polynomial.aeval (puiseuxX ℂ)).toRingHom =
      ∏ ℓ, (Polynomial.X - Polynomial.C (y_inf ℓ))) (hy_dist : HasDistinctHighestTerms y_inf)
    (hslopes : ∀ ℓ, puiseuxExp (hy_dist.ne_zero ℓ) = curveSlopes χ ℓ)
    {C : TauCeti.AlgebraicGeometry.RegularProjectiveCurveCat ℂ}
    (hg_card : genus ℂ C.toScheme.functionField = (abelOmegaMonomials χ).card)
    (he_C : have : Fact (Irreducible (curveRatPoly χ)) := ⟨irreducible_curveRatPoly hirr hmon⟩
      Nonempty (C.toScheme.functionField ≃ₐ[ℂ] AdjoinRoot (curveRatPoly χ)))
    {F : Type v} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ (RatFunc ℂ) F] [FiniteDimensional (RatFunc ℂ) F]
    (hF : IsFunctionField ℂ F) {y_F : F} (hgen : (RatFunc ℂ)⟮y_F⟯ = ⊤)
    (hy : MvPolynomial.aeval ![algebraMap (RatFunc ℂ) F RatFunc.X, y_F] χ = 0) :
    have : CharZero (RatFunc ℂ) := IsFractionRing.charZero_of_isFractionRing ℂ[X]
    IsIntegrallyClosedIn ℂ F ∧ genus ℂ F = (abelOmegaMonomials χ).card ∧
    abelWeilDifferentialSpace hF χ y_F = weilDifferentialFiltration (0 : Divisor ℂ F) := by
  let _ : Fact (Irreducible (curveRatPoly χ)) := ⟨irreducible_curveRatPoly hirr hmon⟩
  obtain ⟨e_C⟩ := he_C; obtain ⟨e_F⟩ := adjoinRoot_curveRatPoly_algEquiv hirr hmon hgen hy
  have hex : IsIntegrallyClosedIn ℂ F := isIntegrallyClosedIn_of_isAlgClosed
  let e_CF : C.toScheme.functionField ≃ₐ[ℂ] F := e_C.trans e_F
  have hgenus : genus ℂ F = (abelOmegaMonomials χ).card :=
    (genus_eq_of_ringEquiv (RingEquiv.refl ℂ) e_CF.toRingEquiv
      (fun c ↦ by simpa using e_CF.commutes c)).trans hg_card
  exact ⟨hex, hgenus, abelWeilDifferentialSpace_eq_holomorphic hF hex hirr hmon h0 hjac
    hgen hy y_inf hprod hy_dist hslopes hgenus⟩

/-- **Generic Equality of Abel's Differentials and Holomorphic Differentials**:
Outside the zero locus of the slice polynomial $\Delta_{\mathrm{slice}}$, $\chi_c$ has distinct
Puiseux highest terms at $\infty$, its plane equation $\chi_c(x, y) = 0$ cuts out a concrete
function field isomorphic over $\mathbb{C}$ to the function field of a smooth projective toric
curve $C \subseteq X_P$, and on *every* function-field model $F = \mathbb{C}(x)(y)$ of
$\chi_c(x, y) = 0$ one has $g(F) = \gamma$ and Abel's differentials coincide with the holomorphic
Weil differentials $\Omega_F(0)$. -/
theorem abel_holomorphic_differentials_generic.{u} {χ₀ : MvPolynomial (Fin 2) ℂ}
    (hmon : (bivarPoly χ₀).Monic) (h0 : χ₀.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ₀).natDegree)
    (hx : ∃ s ∈ χ₀.support, 0 < s 0) :
    ∃ Δs : MvPolynomial {m : curveFacetLatticePoints χ₀ // m ≠ curveFacetTopVertex hmon} ℂ,
      Δs ≠ 0 ∧ ∀ c' : {m : curveFacetLatticePoints χ₀ // m ≠ curveFacetTopVertex hmon} → ℂ,
        MvPolynomial.aeval c' Δs ≠ 0 →
          let χ_c := curveFacetSlicePoly (curveFacetTopVertex hmon) c'
          (∃ (y_inf : Fin (bivarPoly χ_c).natDegree → puiseuxField ℂ)
              (hy_dist : HasDistinctHighestTerms y_inf),
            (bivarPoly χ_c).map (Polynomial.aeval (puiseuxX ℂ)).toRingHom =
              ∏ ℓ, (Polynomial.X - Polynomial.C (y_inf ℓ)) ∧
            ∀ ℓ, puiseuxExp (hy_dist.ne_zero ℓ) = curveSlopes χ_c ℓ) ∧
          (∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra ℂ F₀) (_ : Algebra (RatFunc ℂ) F₀)
              (_ : IsScalarTower ℂ (RatFunc ℂ) F₀) (_ : FiniteDimensional (RatFunc ℂ) F₀)
              (hF₀ : IsFunctionField ℂ F₀) (y₀ : F₀),
            (RatFunc ℂ)⟮y₀⟯ = ⊤ ∧
            MvPolynomial.aeval ![algebraMap (RatFunc ℂ) F₀ RatFunc.X, y₀] χ_c = 0 ∧
            have : CharZero (RatFunc ℂ) := IsFractionRing.charZero_of_isFractionRing ℂ[X]
            abelWeilDifferentialSpace hF₀ χ_c y₀ =
              weilDifferentialFiltration (0 : Divisor ℂ F₀)) ∧
          ∀ {F : Type u} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
            [IsScalarTower ℂ (RatFunc ℂ) F] [FiniteDimensional (RatFunc ℂ) F]
            (hF : IsFunctionField ℂ F) {y_F : F},
            (RatFunc ℂ)⟮y_F⟯ = ⊤ →
            MvPolynomial.aeval ![algebraMap (RatFunc ℂ) F RatFunc.X, y_F] χ_c = 0 →
            have : CharZero (RatFunc ℂ) := IsFractionRing.charZero_of_isFractionRing ℂ[X]
            IsIntegrallyClosedIn ℂ F ∧ genus ℂ F = (abelOmegaMonomials χ_c).card ∧
            abelWeilDifferentialSpace hF χ_c y_F =
              weilDifferentialFiltration (0 : Divisor ℂ F) := by
  obtain ⟨Δs, hΔ_ne, hΔ⟩ := abel_gamma_eq_genus_generic hmon h0 hn hx
  refine ⟨Δs, hΔ_ne, fun c' hc' ↦ ?_⟩
  let χ_c := curveFacetSlicePoly (curveFacetTopVertex hmon) c'
  obtain ⟨hmon_c, _, _, h0_c, hirr_c, hjac_c, hinit_c, C, e, he_over, hg_card, _, _⟩ := hΔ c' hc'
  obtain ⟨y_inf, hprod, _, hslopes⟩ := exists_puiseux_roots hmon_c h0_c
  have hy_dist := hasDistinctHighestTerms_of_toricInitialForm h0_c
    (mvPolyToLaurent_curveFacetSlicePoly _ _) hinit_c y_inf hprod
  let _ : Fact (Irreducible (curveRatPoly χ_c)) := ⟨irreducible_curveRatPoly hirr_c hmon_c⟩
  have he_C := nonempty_toricCurve_functionField_algEquiv_adjoinRoot
    (normalFan (isIntegralLattice_intCast 2) (curveFacetPolyhedron_isBounded hmon h0 hn)
      (curveFacetPolyhedron_exists_activeSet_empty hmon h0 hn hx))
    (nonempty_normalFan_cones (isIntegralLattice_intCast 2)
      (curveFacetPolyhedron_isBounded hmon h0 hn)
      (curveFacetPolyhedron_exists_activeSet_empty hmon h0 hn hx))
    hirr_c hmon_c h0_c C e he_over
  obtain ⟨hfd₀, hF₀, hgen₀, hy₀⟩ := adjoinRoot_curveRatPoly_props hirr_c hmon_c
  refine ⟨⟨y_inf, hy_dist, hprod, hslopes⟩,
    ⟨AdjoinRoot (curveRatPoly χ_c), inferInstance, inferInstance, inferInstance, inferInstance,
      hfd₀, hF₀, AdjoinRoot.root (curveRatPoly χ_c), hgen₀, hy₀,
      (abel_holomorphic_model_props hirr_c hmon_c h0_c hjac_c y_inf hprod hy_dist hslopes hg_card
        he_C hF₀ hgen₀ hy₀).2.2⟩, ?_⟩
  intro F _ _ _ _ _ hF y_F hgen hy
  exact abel_holomorphic_model_props hirr_c hmon_c h0_c hjac_c y_inf hprod hy_dist hslopes hg_card
    he_C hF hgen hy

end GenericHolomorphic

end HolomorphicDifferentials

end Papers.arxiv_2410_03745
