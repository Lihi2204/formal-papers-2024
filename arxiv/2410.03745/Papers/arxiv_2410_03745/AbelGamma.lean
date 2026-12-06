module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03745.PolygonArea
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Abel's Formula for $\gamma$, the Degree-13 Example, and the Riemann--Roch Genus Link

Formalization of Theorem 5.6 (`\label{Abelgamma}`, Abel's formula (62) for the interior
lattice-point count $\gamma$), Example 5.1 (`\label{AbelBaker}`, Abel and Baker's degree-13 curve
with $\gamma = 38$), and Section 6.2 (`main.tex:1650-1664`, the high-degree Riemann--Roch identity
$\mu - \alpha = g$) of David A. Cox, *Notes on Three Formulas of Abel* (`arXiv:2410.03745v1`),
verified under standard Lean axioms.

## Main declarations

- `irreducible_over_algClosed_imp_nondeg`: geometric irreducibility of a monic curve polynomial
  $\chi(x, y)$ over an algebraically closed extension implies $n \ge 1$ and nontrivial
  $x$-dependence whenever $n \ge 2$.
- `abel_gamma_formula`, `abel_gamma_formula_of_irreducible`: Abel's closed formula for
  $\gamma = \#(\mathrm{interior}(P(\chi)) \cap \mathbb{Z}^2)$ in terms of the first-quadrant edge
  invariants $(n_i, m_i, \mu_i)$, deduced via Pick's theorem, together with its specialization
  under geometric irreducibility.
- `abelBakerDegs`, `abel_baker_family`, `abelBakerPoly`, `abel_baker_example`: complete slope,
  first-quadrant edge, and $\gamma = 38$ calculation for the degree-13 curve family and concrete
  witness polynomial.
- `riemann_roch_mu_sub_alpha_eq_genus`: vanishing of the index of specialty and the identity
  $\mu - \alpha = g$ for divisors of degree $\mu \ge 2g - 1$ on an algebraic function field.

## Source correspondence

- Theorem 5.6 (`\label{Abelgamma}`, `\eqref{Abel62}`, `main.tex:1510-1527`):
  `irreducible_over_algClosed_imp_nondeg`, `abel_gamma_formula`,
  `abel_gamma_formula_of_irreducible`.
- Example 5.1 (`\label{AbelBaker}`, `Figure \ref{NewtonPolygonFig}`, `main.tex:1277-1342`):
  `abelBakerDegs`, `abel_baker_family`, `abelBakerPoly`, `abel_baker_example`.
- Section 6.2 (`main.tex:1650-1664`): `riemann_roch_mu_sub_alpha_eq_genus`.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_03745

open Polynomial MvPolynomial Set TauCeti
open scoped Polynomial.Bivariate LaurentSeries EuclideanGeometry

/-! ### Section 1: Geometric Irreducibility and Abel's Formula for $\gamma$ (Theorem 5.6) -/

section AbelGammaFormula

variable {K : Type*} [Field K]

/-- An irreducible polynomial $\chi(x, y)$ of $y$-degree $n \ge 2$ over an algebraically closed
field depends nontrivially on $x$. -/
theorem exists_pos_x_of_irreducible [IsAlgClosed K] {χ : MvPolynomial (Fin 2) K}
    (hirr : Irreducible χ) (hn2 : 2 ≤ (bivarPoly χ).natDegree) :
    ∃ s ∈ χ.support, 0 < s 0 := by
  by_contra hno; push Not at hno
  have hconst : ∀ j, ((bivarPoly χ).coeff j).natDegree = 0 := fun j ↦
    Nat.eq_zero_of_le_zero (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      by_contra hne
      have hne' : χ.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
        rw [← coeff_bivarPoly_coeff]; simpa using hne
      have := hno _ (MvPolynomial.mem_support_iff.mpr hne'); simp at this; omega)
  let q : K[X] := (bivarPoly χ).map (Polynomial.evalRingHom 0)
  have hq_map : q.map Polynomial.C = bivarPoly χ := by
    ext j i
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.eq_C_of_natDegree_eq_zero (hconst j)]
  have hq_deg : q.natDegree = (bivarPoly χ).natDegree := by
    rw [← hq_map, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hq_deg; omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (by
    rw [Polynomial.degree_eq_natDegree hq_ne]; exact_mod_cast (by omega : q.natDegree ≠ 0))
  obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hfac : bivarPoly χ =
      (Polynomial.X - Polynomial.C (Polynomial.C r)) * (q'.map Polynomial.C) := by
    rw [← hq_map, hq', Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hirr_biv : Irreducible (bivarPoly χ) := by
    rw [bivarPoly_def]
    exact (MulEquiv.irreducible_iff
      (Polynomial.Bivariate.equivMvPolynomial K).symm.toMulEquiv).mpr hirr
  rcases hirr_biv.isUnit_or_isUnit hfac with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at this; omega
  · have hq'_ne : q' ≠ 0 := fun h0 ↦ hq_ne (by rw [hq', h0, mul_zero])
    have hd := congrArg Polynomial.natDegree hq'
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq'_ne,
      Polynomial.natDegree_X_sub_C, hq_deg] at hd
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective] at this; omega

/-- If $\chi \in K[x, y]$ is monic in $y$ and irreducible over an algebraically closed extension
$\overline{K}/K$, then $\chi$ has $y$-degree $n \ge 1$ and either $n = 1$ or $\chi$ depends
nontrivially on $x$. -/
theorem irreducible_over_algClosed_imp_nondeg {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar]
    [Algebra K Kbar] {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (hirr : Irreducible (MvPolynomial.map (algebraMap K Kbar) χ)) :
    1 ≤ (bivarPoly χ).natDegree ∧
      ((bivarPoly χ).natDegree = 1 ∨ ∃ s ∈ χ.support, 0 < s 0) := by
  set χ' := MvPolynomial.map (algebraMap K Kbar) χ
  have hbiv : bivarPoly χ' = (bivarPoly χ).map (Polynomial.mapRingHom (algebraMap K Kbar)) := by
    ext j i
    have h1 := coeff_bivarPoly_coeff χ' (Finsupp.single 0 i + Finsupp.single 1 j)
    have h2 := coeff_bivarPoly_coeff χ (Finsupp.single 0 i + Finsupp.single 1 j)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne
      (by decide : (0 : Fin 2) ≠ 1), Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      add_zero, zero_add] at h1 h2
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, h1, h2,
      MvPolynomial.coeff_map]
  have hdeg : (bivarPoly χ').natDegree = (bivarPoly χ).natDegree := by
    rw [hbiv]; exact hmon.natDegree_map _
  have hn1 : 1 ≤ (bivarPoly χ).natDegree := by
    by_contra h0deg; push Not at h0deg
    have hb1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (by omega)
    have hχ'1 : χ' = 1 := (Polynomial.Bivariate.equivMvPolynomial Kbar).symm.injective
      (by rw [← bivarPoly_def, hbiv, hb1, Polynomial.map_one, map_one])
    exact hirr.not_isUnit (hχ'1 ▸ isUnit_one)
  refine ⟨hn1, ?_⟩
  rcases eq_or_lt_of_le hn1 with heq | hgt
  · exact Or.inl heq.symm
  · obtain ⟨s, hs, hs0⟩ := exists_pos_x_of_irreducible hirr (by omega)
    refine Or.inr ⟨s, MvPolynomial.mem_support_iff.mpr fun hc ↦ ?_, hs0⟩
    exact MvPolynomial.mem_support_iff.mp hs (by simp [χ', MvPolynomial.coeff_map, hc])

/-- Abel's formula for the number $\gamma$ of interior lattice points of $P(\chi)$ when $\chi(x, y)$
is monic of degree $n \ge 1$ with $\chi(0, 0) \neq 0$ and either $n = 1$ or $\chi$ depends
nontrivially on $x$:
$$\gamma = \sum_{i=1}^\varepsilon n_i \mu_i \Big(\sum_{j < i} n_j m_j +
    \frac{n_i m_i - 1}{2}\Big) - \sum_{i=1}^\varepsilon \frac{n_i (m_i + 1)}{2} + 1.$$ -/
theorem abel_gamma_formula {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0) (hn : 1 ≤ (bivarPoly χ).natDegree)
    (hnondeg : (bivarPoly χ).natDegree = 1 ∨ ∃ s ∈ χ.support, 0 < s 0) :
    ((abelOmegaMonomials χ).card : ℝ) =
      (∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
        ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
          ((edgeN χ i : ℤ) * edgeM χ i - 1 : ℝ) / 2)) -
      (∑ i : Fin (edgeCount χ), ((edgeN χ i : ℤ) * (edgeM χ i + 1) : ℝ) / 2) + 1 := by
  by_cases hx : ∃ s ∈ χ.support, 0 < s 0
  · obtain ⟨nv, z, poly, hz, hspc, hhull, _, _⟩ :=
      exists_strictlyPosConvex_latticePolygon hmon h0 hn hx
    have hpick := hspc.pick_theorem_interior (Polygon.isLatticePolygon_iff.mpr fun i ↦ ⟨z i, hz i⟩)
    have hint : interior (poly.hull ℝ) = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        interior (curveNewtonPolygon χ) := by
      rw [hhull]
      exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.image_interior _).symm
    have hfr : frontier (poly.hull ℝ) = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        frontier (curveNewtonPolygon χ) := by
      rw [hhull]
      exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.image_frontier _).symm
    rw [hhull, volume_real_euclidean_image, ← hhull, hint, hfr,
      ← (newton_corollary_dim hmon h0 hn).2.2] at hpick
    have hbdyR : ((Polygon.latticePoints ((EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        frontier (curveNewtonPolygon χ))).ncard : ℝ) =
        (∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℝ)) +
        (∑ i : Fin (edgeCount χ), ((edgeN χ i : ℤ) * (edgeM χ i + 1) : ℝ)) := by
      exact_mod_cast boundary_latticePoints_newtonPolygon hmon h0 hn hx
    have hsub : (∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
          ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
            ((edgeN χ i : ℤ) * edgeM χ i : ℝ) / 2)) -
        (∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) / 2) =
        ∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
          ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
            ((edgeN χ i : ℤ) * edgeM χ i - 1 : ℝ) / 2) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have harea := area_newtonPolygon hmon h0 hn
    rw [harea, hbdyR, add_div, Finset.sum_div, Finset.sum_div] at hpick
    linarith
  · have hn1 : (bivarPoly χ).natDegree = 1 := hnondeg.resolve_right hx
    push Not at hx
    have hcard0 : (abelOmegaMonomials χ).card = 0 := Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hint := (mem_interior_curveNewtonPolygon_iff hmon h0 hn _).mp
          ((mem_abelOmegaMonomials_iff hmon h0 hn).mp hp)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hn1, Nat.cast_one] at hint
        linarith [hint.2.2.1, (Nat.cast_nonneg (α := ℝ) p.2)])
    have hε1 : edgeCount χ = 1 := by
      rw [edgeCount_def, curveSlopeSet_def]
      exact le_antisymm
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin, hn1]))
        (Finset.card_pos.mpr ⟨curveSlopes χ ⟨0, hn⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    have hc0 : ((bivarPoly χ).coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        by_contra hne
        have hne' : χ.coeff (Finsupp.single 0 i) ≠ 0 := by
          rw [← coeff_bivarPoly_coeff]; simpa using hne
        have := hx _ (MvPolynomial.mem_support_iff.mpr hne'); simp at this; omega)
    have hsumMu := sum_edgeN_mul_edgeMu hmon h0; have hsumM := sum_edgeN_mul_edgeM hmon h0
    rw [hn1] at hsumMu; rw [hc0, Nat.cast_zero] at hsumM
    let i0 : Fin (edgeCount χ) := ⟨0, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (edgeCount χ))) = {i0} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      dsimp [i0]; omega
    rw [huniv, Finset.sum_singleton] at hsumMu hsumM
    have hN1 : edgeN χ i0 = 1 := by
      have := (edgeN_mul_edgeMu hmon h0 i0).2; have := edgeMu_pos χ i0; nlinarith
    have hM0 : edgeM χ i0 = 0 := by rw [hN1] at hsumM; simpa using hsumM
    have hIio0 : Finset.Iio i0 = ∅ := by
      ext j; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def, i0]
      exact Nat.not_lt_zero j.val
    rw [hcard0, Nat.cast_zero, huniv, Finset.sum_singleton, Finset.sum_singleton, hsumMu, hN1, hM0,
      hIio0, Finset.sum_empty]
    norm_num

/-- Under geometric irreducibility over an algebraically closed extension $\overline{K}/K$, every
monic polynomial $\chi(x, y)$ with $\chi(0, 0) \neq 0$ satisfies Abel's formula for $\gamma$. -/
theorem abel_gamma_formula_of_irreducible {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar]
    [Algebra K Kbar] {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (h0 : χ.coeff 0 ≠ 0)
    (hirr : Irreducible (MvPolynomial.map (algebraMap K Kbar) χ)) :
    ((abelOmegaMonomials χ).card : ℝ) =
      (∑ i : Fin (edgeCount χ), ((edgeN χ i * edgeMu χ i : ℕ) : ℝ) *
        ((∑ j ∈ Finset.Iio i, ((edgeN χ j : ℤ) * edgeM χ j : ℝ)) +
          ((edgeN χ i : ℤ) * edgeM χ i - 1 : ℝ) / 2)) -
      (∑ i : Fin (edgeCount χ), ((edgeN χ i : ℤ) * (edgeM χ i + 1) : ℝ) / 2) + 1 := by
  obtain ⟨hn, hnondeg⟩ := irreducible_over_algClosed_imp_nondeg hmon hirr
  exact abel_gamma_formula hmon h0 hn hnondeg

end AbelGammaFormula

/-! ### Section 2: Example 5.1 — Abel and Baker's Degree-13 Curve ($\gamma = 38$) -/

section AbelBakerExample

variable {K : Type*} [Field K]

/-- Coefficient $x$-degrees $[2, 3, 2, 3, 4, 5, 3, 4, 2, 3, 4, 1, 1]$ of $p_0(x), \dots, p_{12}(x)$
for Abel and Baker's degree-13 curve. -/
def abelBakerDegs : Fin 13 → ℕ := ![2, 3, 2, 3, 4, 5, 3, 4, 2, 3, 4, 1, 1]

theorem abelBakerDegs_def :
    abelBakerDegs = ![2, 3, 2, 3, 4, 5, 3, 4, 2, 3, 4, 1, 1] := (rfl)

private def abelBakerHullVal (j : ℕ) : ℝ :=
  if j ≤ 1 then -2 - (j : ℝ)
  else if j ≤ 5 then -5 / 2 - (j : ℝ) / 2
  else if j ≤ 10 then -6 + (j : ℝ) / 5
  else -52 / 3 + 4 * (j : ℝ) / 3

private def abelBakerHull (n : ℕ) : WithTop ℝ :=
  if n ∈ Set.Iic 13 then (abelBakerHullVal n : WithTop ℝ) else ⊤

private lemma abel_baker_newtonPolygon {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (hdeg13 : (bivarPoly χ).natDegree = 13)
    (hp : ∀ j : Fin 13,
      (bivarPoly χ).coeff j.val ≠ 0 ∧ ((bivarPoly χ).coeff j.val).natDegree = abelBakerDegs j) :
    (laurentEvalPoly χ).newtonPolygon (LaurentSeries.realAddVal K) = abelBakerHull := by
  have hH_conv : IsConvexSeq abelBakerHull := by
    refine TauCeti.isConvexSeq_ite Set.ordConnected_Iic fun a ha b hb hab ↦ ?_
    let dH : ℕ → ℝ := fun n ↦
      if n = 0 then -1 else if n ≤ 4 then -1 / 2 else if n ≤ 9 then 1 / 5 else 4 / 3
    have hdH : ∀ n ≤ 12, abelBakerHullVal (n + 1) - abelBakerHullVal n = dH n := fun n hn ↦ by
      interval_cases n <;> simp [abelBakerHullVal, dH] <;> norm_num
    have hmono : dH a ≤ dH b := by dsimp only [dH]; split_ifs <;> norm_num <;> omega
    have ha12 : a ≤ 12 := by simp only [Set.mem_ofPred_eq, Set.mem_Iic] at ha; omega
    have hb12 : b ≤ 12 := by simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hb; omega
    dsimp only; rw [hdH a ha12, hdH b hb12]; exact hmono
  set f := laurentEvalPoly χ; set v := LaurentSeries.realAddVal K
  let aval : Fin 13 → ℝ := fun j ↦ -(abelBakerDegs j : ℝ)
  have ha_val : ∀ j : ℕ, v (f.coeff j) =
      if hj : j < 13 then (aval ⟨j, hj⟩ : WithTop ℝ)
      else if j = 13 then ((0 : ℝ) : WithTop ℝ) else ⊤ := fun j ↦ by
    have hfc : f.coeff j = Polynomial.aeval (laurentX K) ((bivarPoly χ).coeff j) := by
      simp [f, laurentEvalPoly_def]
    rw [hfc]
    by_cases hj : j < 13
    · rw [dite_eq_left hj, realAddVal_aeval_laurentX (hp ⟨j, hj⟩).1, (hp ⟨j, hj⟩).2]
      simp [aval]
    · rw [dite_eq_right hj]
      by_cases h13 : j = 13
      · subst h13
        have hlead : (bivarPoly χ).coeff 13 = 1 := by simpa [hdeg13] using hmon.coeff_natDegree
        simp [hlead]
      · have hgt : (bivarPoly χ).natDegree < j := by omega
        simp [h13, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hH_le : abelBakerHull ≤ fun j ↦ v (f.coeff j) := fun j ↦ by
    dsimp only; rw [ha_val j]
    by_cases hj : j < 13
    · rw [dite_eq_left hj, show abelBakerHull j = (abelBakerHullVal j : WithTop ℝ) by
        simp [abelBakerHull]; omega, WithTop.coe_le_coe]
      interval_cases j <;> simp [abelBakerHullVal, aval, abelBakerDegs_def] <;> norm_num
    · rw [dite_eq_right hj]
      by_cases h13 : j = 13
      · subst h13
        rw [ite_eq_left rfl, show abelBakerHull 13 = (abelBakerHullVal 13 : WithTop ℝ) by
          simp [abelBakerHull], WithTop.coe_le_coe]
        simp [abelBakerHullVal]; norm_num
      · rw [ite_eq_right h13]; exact le_top
  have hH_max : ∀ g : ℕ → WithTop ℝ, IsConvexSeq g → g ≤ (fun j ↦ v (f.coeff j)) →
      g ≤ abelBakerHull := by
    intro g hg hga j
    by_cases hj : j ≤ 13
    · have hpt : ∀ m ∈ ({0, 1, 5, 10, 13} : Finset ℕ), g m ≤ abelBakerHull m := fun m hm ↦ by
        refine (hga m).trans ?_
        dsimp only; rw [ha_val m]
        rcases Finset.mem_insert.mp hm with rfl | hm
        · rw [dite_eq_left (by decide), show abelBakerHull 0 = (abelBakerHullVal 0 : WithTop ℝ) by
            simp [abelBakerHull], WithTop.coe_le_coe]
          simp [aval, abelBakerHullVal, abelBakerDegs_def]
        rcases Finset.mem_insert.mp hm with rfl | hm
        · rw [dite_eq_left (by decide), show abelBakerHull 1 = (abelBakerHullVal 1 : WithTop ℝ) by
            simp [abelBakerHull], WithTop.coe_le_coe]
          simp [aval, abelBakerHullVal, abelBakerDegs_def]; norm_num
        rcases Finset.mem_insert.mp hm with rfl | hm
        · rw [dite_eq_left (by decide), show abelBakerHull 5 = (abelBakerHullVal 5 : WithTop ℝ) by
            simp [abelBakerHull], WithTop.coe_le_coe]
          simp [aval, abelBakerHullVal, abelBakerDegs_def]; norm_num
        rcases Finset.mem_insert.mp hm with rfl | hm
        · rw [dite_eq_left (by decide), show abelBakerHull 10 = (abelBakerHullVal 10 : WithTop ℝ) by
            simp [abelBakerHull], WithTop.coe_le_coe]
          simp [aval, abelBakerHullVal, abelBakerDegs_def]; norm_num
        rcases Finset.mem_singleton.mp hm with rfl
        rw [dite_eq_right (by decide), ite_eq_left rfl,
          show abelBakerHull 13 = (abelBakerHullVal 13 : WithTop ℝ) by simp [abelBakerHull],
          WithTop.coe_le_coe]
        simp [abelBakerHullVal]; norm_num
      have hseg : ∀ a b : ℕ, a ≤ j → j ≤ b → a ∈ ({0, 1, 5, 10, 13} : Finset ℕ) →
          b ∈ ({0, 1, 5, 10, 13} : Finset ℕ) →
          ((b : ℝ) - a) * abelBakerHullVal j =
            ((b : ℝ) - j) * abelBakerHullVal a + ((j : ℝ) - a) * abelBakerHullVal b →
          g j ≤ abelBakerHull j := fun a b haj hjb ha hb hlin ↦ by
        rcases eq_or_lt_of_le haj with rfl | ha_lt
        · exact hpt _ ha
        rcases eq_or_lt_of_le hjb with rfl | hb_lt
        · exact hpt _ hb
        have ha13 : a ≤ 13 := by simp at ha; omega
        have hb13 : b ≤ 13 := by simp at hb; omega
        by_cases hga_top : g a = ⊤
        · exfalso; have := hpt a ha; rw [hga_top] at this; simp [abelBakerHull, ha13] at this
        by_cases hgb_top : g b = ⊤
        · exfalso; have := hpt b hb; rw [hgb_top] at this; simp [abelBakerHull, hb13] at this
        have hgj_ne : g j ≠ ⊤ := hg.ne_top_of_le_of_le hga_top hgb_top haj hjb
        have hchord := hg.chord_inequality hga_top hgb_top haj hjb
        have ha_le : (g a).untop₀ ≤ abelBakerHullVal a := by
          have := hpt a ha
          rw [← WithTop.coe_untop₀_of_ne_top hga_top, show abelBakerHull a =
            (abelBakerHullVal a : WithTop ℝ) by simp [abelBakerHull, ha13],
            WithTop.coe_le_coe] at this
          exact this
        have hb_le : (g b).untop₀ ≤ abelBakerHullVal b := by
          have := hpt b hb
          rw [← WithTop.coe_untop₀_of_ne_top hgb_top, show abelBakerHull b =
            (abelBakerHullVal b : WithTop ℝ) by simp [abelBakerHull, hb13],
            WithTop.coe_le_coe] at this
          exact this
        rw [← WithTop.coe_untop₀_of_ne_top hgj_ne, show abelBakerHull j =
          (abelBakerHullVal j : WithTop ℝ) by simp [abelBakerHull, hj], WithTop.coe_le_coe]
        have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr (ha_lt.trans hb_lt))
        have hja : (0 : ℝ) ≤ (j : ℝ) - a := sub_nonneg.mpr (Nat.cast_le.mpr haj)
        have hbj : (0 : ℝ) ≤ (b : ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr hjb)
        nlinarith
      by_cases hj1 : j ≤ 1
      · exact hseg 0 1 (Nat.zero_le _) hj1 (by simp) (by simp)
          (by interval_cases j <;> simp [abelBakerHullVal])
      · by_cases hj5 : j ≤ 5
        · exact hseg 1 5 (by omega) hj5 (by simp) (by simp)
            (by interval_cases j <;> simp [abelBakerHullVal] <;> norm_num)
        · by_cases hj10 : j ≤ 10
          · exact hseg 5 10 (by omega) hj10 (by simp) (by simp)
              (by interval_cases j <;> simp [abelBakerHullVal] <;> norm_num)
          · exact hseg 10 13 (by omega) hj (by simp) (by simp)
              (by interval_cases j <;> simp [abelBakerHullVal] <;> norm_num)
    · simp [abelBakerHull, hj]
  exact (f.isLowerConvexEnvelope_newtonPolygon v).unique ⟨hH_conv, hH_le, hH_max⟩

/-- For any monic polynomial $\chi(x, y) = \sum_{j=0}^{12} p_j(x) y^j + y^{13}$ over $K$ with
$\chi(0, 0) \neq 0$ whose coefficient polynomials $p_0, \dots, p_{12}$ are nonzero of degrees
`abelBakerDegs`, the ordered Puiseux slopes are $4/3$ ($\times 3$), $1/5$ ($\times 5$),
$-1/2$ ($\times 4$), $-1$ ($\times 1$), the first-quadrant edge triples are
$(1, 4, 3), (1, 1, 5), (2, -1, 2), (1, -1, 1)$, and $\gamma = 38$. -/
theorem abel_baker_family {χ : MvPolynomial (Fin 2) K}
    (hmon : (bivarPoly χ).Monic) (hdeg13 : (bivarPoly χ).natDegree = 13) (h0 : χ.coeff 0 ≠ 0)
    (hp : ∀ j : Fin 13,
      (bivarPoly χ).coeff j.val ≠ 0 ∧ ((bivarPoly χ).coeff j.val).natDegree = abelBakerDegs j) :
    (∀ ℓ : Fin (bivarPoly χ).natDegree,
      curveSlopes χ ℓ =
        if ℓ.val < 3 then 4 / 3
        else if ℓ.val < 8 then 1 / 5
        else if ℓ.val < 12 then -1 / 2
        else -1) ∧
    (∃ hε : edgeCount χ = 4,
      ∀ i : Fin 4,
        (edgeN χ (i.cast hε.symm), edgeM χ (i.cast hε.symm), edgeMu χ (i.cast hε.symm)) =
          (![(1, 4, 3), (1, 1, 5), (2, -1, 2), (1, -1, 1)] : Fin 4 → ℕ × ℤ × ℕ) i) ∧
    (abelOmegaMonomials χ).card = 38 := by
  have hx : ∃ s ∈ χ.support, 0 < s 0 := by
    obtain ⟨hc0_ne, hc0_deg⟩ := hp 0
    have hlead : ((bivarPoly χ).coeff 0).coeff 2 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hc0_ne
      rwa [Polynomial.leadingCoeff, hc0_deg, show abelBakerDegs 0 = 2 from rfl] at this
    refine ⟨Finsupp.single 0 2, MvPolynomial.mem_support_iff.mpr ?_, by simp⟩
    rw [← coeff_bivarPoly_coeff]; simpa using hlead
  have hnp_eq := abel_baker_newtonPolygon hmon hdeg13 hp
  have hslopes : ∀ ℓ : Fin (bivarPoly χ).natDegree,
      curveSlopes χ ℓ =
        if ℓ.val < 3 then 4 / 3
        else if ℓ.val < 8 then 1 / 5
        else if ℓ.val < 12 then -1 / 2
        else -1 := fun ℓ ↦ by
    apply Rat.cast_injective (α := ℝ)
    rw [curveSlopes_cast hmon h0 ℓ]
    have hus : ∀ k ≤ 12,
        unitSlope abelBakerHull k = abelBakerHullVal (k + 1) - abelBakerHullVal k := fun k hk ↦ by
      rw [unitSlope_def,
        show abelBakerHull (k + 1) = (abelBakerHullVal (k + 1) : WithTop ℝ) by
          simp [abelBakerHull]; omega,
        show abelBakerHull k = (abelBakerHullVal k : WithTop ℝ) by
          simp [abelBakerHull]; omega,
        WithTop.untop₀_coe, WithTop.untop₀_coe]
    have hlt : ℓ.val < 13 := by have := ℓ.isLt; omega
    have hk : (bivarPoly χ).natDegree - 1 - ℓ.val = 12 - ℓ.val := by omega
    rw [hnp_eq, hk, hus (12 - ℓ.val) (by omega)]
    interval_cases ℓ.val <;> simp [abelBakerHullVal] <;> norm_num
  have hset : curveSlopeSet χ = {4 / 3, 1 / 5, -1 / 2, -1} := by
    ext q; simp only [curveSlopeSet_def, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ℓ, rfl⟩; rw [hslopes ℓ]; split_ifs <;> tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, by rw [hslopes]; norm_num⟩
      · exact ⟨⟨3, by omega⟩, by rw [hslopes]; norm_num⟩
      · exact ⟨⟨8, by omega⟩, by rw [hslopes]; norm_num⟩
      · exact ⟨⟨12, by omega⟩, by rw [hslopes]; norm_num⟩
  have hε4 : edgeCount χ = 4 := by
    rw [edgeCount_def, hset, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hedgeSlope : ∀ i : Fin 4, edgeSlope χ (i.cast hε4.symm) =
      (![4 / 3, 1 / 5, -1 / 2, -1] : Fin 4 → ℚ) i := by
    let g : Fin 4 → ℚ := fun i ↦ edgeSlope χ (i.cast hε4.symm)
    have hg_anti : StrictAnti g := fun _ _ hab ↦ edgeSlope_strictAnti χ (Fin.lt_def.mpr hab)
    have hg_mem : ∀ i : Fin 4, g i ∈ ({4 / 3, 1 / 5, -1 / 2, -1} : Finset ℚ) := fun i ↦ by
      rw [← hset]; dsimp only [g]; rw [edgeSlope_def]
      exact ((curveSlopeSet χ).orderIsoOfFin (edgeCount_def χ).symm _).2
    have h0' : g 0 = 4 / 3 ∧ g 1 = 1 / 5 ∧ g 2 = -1 / 2 ∧ g 3 = -1 := by
      have hm0 := hg_mem 0; have hm1 := hg_mem 1; have hm2 := hg_mem 2; have hm3 := hg_mem 3
      have h01 : g 1 < g 0 := hg_anti (by decide : (0 : Fin 4) < 1)
      have h12 : g 2 < g 1 := hg_anti (by decide : (1 : Fin 4) < 2)
      have h23 : g 3 < g 2 := hg_anti (by decide : (2 : Fin 4) < 3)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2 hm3
      rcases hm0 with h | h | h | h <;> rcases hm1 with h' | h' | h' | h' <;>
        rcases hm2 with h'' | h'' | h'' | h'' <;> rcases hm3 with h''' | h''' | h''' | h''' <;>
        first | (exact ⟨h, h', h'', h'''⟩) | linarith
    intro i; fin_cases i
    · exact h0'.1
    · exact h0'.2.1
    · exact h0'.2.2.1
    · exact h0'.2.2.2
  let sl13 : Fin 13 → ℚ := fun ℓ ↦
    if ℓ.val < 3 then 4 / 3 else if ℓ.val < 8 then 1 / 5 else if ℓ.val < 12 then -1 / 2 else -1
  have hfib_card : ∀ q : ℚ,
      (Finset.univ.filter fun ℓ : Fin (bivarPoly χ).natDegree ↦ curveSlopes χ ℓ = q).card =
      (Finset.univ.filter fun ℓ : Fin 13 ↦ sl13 ℓ = q).card := fun q ↦
    Finset.card_bij (fun ℓ _ ↦ ℓ.cast hdeg13)
      (fun ℓ hℓ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sl13, Fin.val_cast] at hℓ ⊢
        rwa [← hslopes ℓ])
      (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
      (fun ℓ hℓ ↦ ⟨ℓ.cast hdeg13.symm, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sl13] at hℓ ⊢
        rwa [hslopes, Fin.val_cast], Fin.ext rfl⟩)
  have hc0 : (Finset.univ.filter fun ℓ : Fin 13 ↦ sl13 ℓ = 4 / 3).card = 3 := by
    rw [show (Finset.univ.filter fun ℓ : Fin 13 ↦ sl13 ℓ = 4 / 3) =
      Finset.univ.filter fun ℓ : Fin 13 ↦ ℓ.val < 3 by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sl13]
        split_ifs <;> norm_num <;> omega]; decide
  have hc1 : (Finset.univ.filter fun ℓ : Fin 13 ↦ sl13 ℓ = 1 / 5).card = 5 := by
    rw [show (Finset.univ.filter fun ℓ : Fin 13 ↦ sl13 ℓ = 1 / 5) =
      Finset.univ.filter fun ℓ : Fin 13 ↦ ¬ℓ.val < 3 ∧ ℓ.val < 8 by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sl13]
        split_ifs <;> norm_num <;> omega]; decide
  have hc2 : (Finset.univ.filter fun ℓ : Fin 13 ↦ sl13 ℓ = -1 / 2).card = 4 := by
    rw [show (Finset.univ.filter fun ℓ : Fin 13 ↦ sl13 ℓ = -1 / 2) =
      Finset.univ.filter fun ℓ : Fin 13 ↦ ¬ℓ.val < 8 ∧ ℓ.val < 12 by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sl13]
        split_ifs <;> norm_num <;> omega]; decide
  have hc3 : (Finset.univ.filter fun ℓ : Fin 13 ↦ sl13 ℓ = -1).card = 1 := by
    rw [show (Finset.univ.filter fun ℓ : Fin 13 ↦ sl13 ℓ = -1) =
      Finset.univ.filter fun ℓ : Fin 13 ↦ ¬ℓ.val < 12 by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sl13]
        split_ifs <;> norm_num <;> omega]; decide
  have htriples : ∀ i : Fin 4,
      (edgeN χ (i.cast hε4.symm), edgeM χ (i.cast hε4.symm), edgeMu χ (i.cast hε4.symm)) =
      (![(1, 4, 3), (1, 1, 5), (2, -1, 2), (1, -1, 1)] : Fin 4 → ℕ × ℤ × ℕ) i := fun i ↦ by
    rw [edgeN_def, edgeM_def, edgeMu_def, hedgeSlope i, hfib_card]
    fin_cases i
    · change (_ / _, _, _) = (1, 4, 3)
      have hv : (![4 / 3, 1 / 5, -1 / 2, -1] : Fin 4 → ℚ) ⟨0, by decide⟩ = 4 / 3 := rfl
      rw [hv, hc0]; norm_num
    · change (_ / _, _, _) = (1, 1, 5)
      have hv : (![4 / 3, 1 / 5, -1 / 2, -1] : Fin 4 → ℚ) ⟨1, by decide⟩ = 1 / 5 := rfl
      rw [hv, hc1]; norm_num
    · change (_ / _, _, _) = (2, -1, 2)
      have hv : (![4 / 3, 1 / 5, -1 / 2, -1] : Fin 4 → ℚ) ⟨2, by decide⟩ = -1 / 2 := rfl
      rw [hv, hc2]; norm_num
    · change (_ / _, _, _) = (1, -1, 1)
      have hv : (![4 / 3, 1 / 5, -1 / 2, -1] : Fin 4 → ℚ) ⟨3, by decide⟩ = -1 := rfl
      rw [hv, hc3]; norm_num
  have hgamma : (abelOmegaMonomials χ).card = 38 := by
    have hform := abel_gamma_formula hmon h0 (by omega) (Or.inr hx)
    have heq : ∀ φ : Fin (edgeCount χ) → ℝ,
        ∑ i : Fin (edgeCount χ), φ i = ∑ i : Fin 4, φ (i.cast hε4.symm) := fun φ ↦
      Finset.sum_bij (fun i _ ↦ i.cast hε4) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
        (fun i _ ↦ ⟨i.cast hε4.symm, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ ↦ congrArg φ (Fin.ext rfl))
    have hIio : ∀ i : Fin 4,
        ∑ j ∈ Finset.Iio (i.cast hε4.symm), ((edgeN χ j : ℤ) * edgeM χ j : ℝ) =
        ∑ j ∈ Finset.Iio i,
          ((edgeN χ (j.cast hε4.symm) : ℤ) * edgeM χ (j.cast hε4.symm) : ℝ) := fun i ↦
      Finset.sum_bij (fun j _ ↦ j.cast hε4)
        (fun j hj ↦ by
          have hlt : j.val < i.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
          exact Finset.mem_Iio.mpr (Fin.lt_def.mpr hlt))
        (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
        (fun j hj ↦ ⟨j.cast hε4.symm, by
          have hlt : j.val < i.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
          exact Finset.mem_Iio.mpr (Fin.lt_def.mpr hlt), Fin.ext rfl⟩)
        (fun j _ ↦ by
          have hj_eq : (j.cast hε4).cast hε4.symm = j := Fin.ext rfl
          rw [hj_eq])
    rw [heq, heq] at hform
    simp_rw [hIio] at hform
    have ht0 : _ = ((1 : ℕ), (4 : ℤ), (3 : ℕ)) := htriples 0
    have ht1 : _ = ((1 : ℕ), (1 : ℤ), (5 : ℕ)) := htriples 1
    have ht2 : _ = ((2 : ℕ), (-1 : ℤ), (2 : ℕ)) := htriples 2
    have ht3 : _ = ((1 : ℕ), (-1 : ℤ), (1 : ℕ)) := htriples 3
    simp only [Prod.mk.injEq] at ht0 ht1 ht2 ht3
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hform
    have hIio0 : Finset.Iio (0 : Fin 4) = ∅ := by decide
    have hIio1 : Finset.Iio (1 : Fin 4) = {0} := by decide
    have hIio2 : Finset.Iio (2 : Fin 4) = {0, 1} := by decide
    have hIio3 : Finset.Iio (3 : Fin 4) = {0, 1, 2} := by decide
    simp only [hIio0, hIio1, hIio2, hIio3, Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_insert, Finset.mem_singleton, Finset.mem_insert,
      show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      show (1 : Fin 4) ≠ 2 by decide, or_self, not_false_eq_true] at hform
    rw [ht0.1, ht0.2.1, ht0.2.2, ht1.1, ht1.2.1, ht1.2.2,
      ht2.1, ht2.2.1, ht2.2.2, ht3.1, ht3.2.1, ht3.2.2] at hform
    norm_num at hform
    exact_mod_cast hform
  exact ⟨hslopes, ⟨hε4, htriples⟩, hgamma⟩

/-- Concrete monic degree-13 polynomial $\chi_{\mathrm{AB}}(x, y) = y^{13} + 1 +
\sum_{j=0}^{12} x^{d_j} y^j$ with $\chi_{\mathrm{AB}}(0, 0) = 1 \neq 0$ and coefficient degrees
`abelBakerDegs`. -/
def abelBakerPoly (F : Type*) [Field F] : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 1 ^ 13 + 1 +
    ∑ j : Fin 13, MvPolynomial.X 0 ^ (abelBakerDegs j) * MvPolynomial.X 1 ^ j.val

theorem abelBakerPoly_def (F : Type*) [Field F] :
    abelBakerPoly F =
      MvPolynomial.X 1 ^ 13 + 1 +
        ∑ j : Fin 13, MvPolynomial.X 0 ^ (abelBakerDegs j) * MvPolynomial.X 1 ^ j.val := (rfl)

private lemma bivarPoly_abelBakerPoly :
    bivarPoly (abelBakerPoly K) =
      Polynomial.X ^ 13 + Polynomial.C 1 +
        ∑ j : Fin 13, Polynomial.C (Polynomial.X ^ abelBakerDegs j) * Polynomial.X ^ j.val := by
  simp only [abelBakerPoly_def, bivarPoly_def, map_add, map_pow, map_one, map_sum, map_mul]
  have hX0 : (Polynomial.Bivariate.equivMvPolynomial K).symm (MvPolynomial.X 0) =
      Polynomial.C Polynomial.X := by
    change (Polynomial.Bivariate.equivMvPolynomial K).symm
      (MvPolynomial.monomial (Finsupp.single 0 1) 1) = _
    rw [Polynomial.Bivariate.equivMvPolynomial_symm_monomial]; simp
  have hX1 : (Polynomial.Bivariate.equivMvPolynomial K).symm (MvPolynomial.X 1) = Polynomial.X :=
    by
      change (Polynomial.Bivariate.equivMvPolynomial K).symm
        (MvPolynomial.monomial (Finsupp.single 1 1) 1) = _
      rw [Polynomial.Bivariate.equivMvPolynomial_symm_monomial]; simp
  simp [hX0, hX1, ← map_pow]

/-- Concrete instantiation of the degree-13 curve calculation on `abelBakerPoly K`: it is monic of
$y$-degree $13$ with nonzero constant term, four first-quadrant edges of invariants
$(1, 4, 3), (1, 1, 5), (2, -1, 2), (1, -1, 1)$, and $\gamma = 38$ interior lattice points. -/
theorem abel_baker_example :
    (bivarPoly (abelBakerPoly K)).Monic ∧
    (bivarPoly (abelBakerPoly K)).natDegree = 13 ∧
    (abelBakerPoly K).coeff 0 ≠ 0 ∧
    (∃ hε : edgeCount (abelBakerPoly K) = 4,
      ∀ i : Fin 4,
        (edgeN (abelBakerPoly K) (i.cast hε.symm),
         edgeM (abelBakerPoly K) (i.cast hε.symm),
         edgeMu (abelBakerPoly K) (i.cast hε.symm)) =
        (![(1, 4, 3), (1, 1, 5), (2, -1, 2), (1, -1, 1)] : Fin 4 → ℕ × ℤ × ℕ) i) ∧
    (abelOmegaMonomials (abelBakerPoly K)).card = 38 := by
  have hcoeff_lt : ∀ j : Fin 13, (bivarPoly (abelBakerPoly K)).coeff j.val =
      (if j.val = 0 then (1 : K[X]) else 0) + Polynomial.X ^ abelBakerDegs j := fun j ↦ by
    rw [bivarPoly_abelBakerPoly, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, ite_eq_right (by omega : j.val ≠ 13), zero_add,
      Polynomial.coeff_C, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro b _ hbj
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Fin.ext_iff.not.mp hbj.symm)]
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  have hcoeff_ge : ∀ m, 13 ≤ m → (bivarPoly (abelBakerPoly K)).coeff m =
      if m = 13 then 1 else 0 := fun m hm ↦ by
    rw [bivarPoly_abelBakerPoly, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, ite_eq_right (by omega : m ≠ 0), add_zero,
      Polynomial.finsetSum_coeff, Finset.sum_eq_zero (fun b _ ↦ by
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega : m ≠ b.val)]), add_zero]
  have hdeg13 : (bivarPoly (abelBakerPoly K)).natDegree = 13 :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [hcoeff_ge m (by omega), ite_eq_right (by omega)])
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_ge 13 le_rfl]; simp))
  have hmon : (bivarPoly (abelBakerPoly K)).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg13, hcoeff_ge 13 le_rfl]; simp
  have h0 : (abelBakerPoly K).coeff 0 ≠ 0 := by
    rw [← coeff_bivarPoly_coeff]
    change ((bivarPoly (abelBakerPoly K)).coeff (0 : Fin 13).val).coeff 0 ≠ 0
    rw [hcoeff_lt 0]; simp [abelBakerDegs_def]
  have hp : ∀ j : Fin 13, (bivarPoly (abelBakerPoly K)).coeff j.val ≠ 0 ∧
      ((bivarPoly (abelBakerPoly K)).coeff j.val).natDegree = abelBakerDegs j := fun j ↦ by
    rw [hcoeff_lt j]
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj; subst hj0
      simp only [Fin.val_zero, ↓reduceIte, abelBakerDegs_def, Matrix.cons_val_zero]
      have hd : (1 + Polynomial.X ^ 2 : K[X]).natDegree = 2 := by
        rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp),
          Polynomial.natDegree_X_pow]
      exact ⟨fun hz ↦ by simp [hz] at hd, hd⟩
    · simp only [ite_eq_right hj, zero_add]
      exact ⟨pow_ne_zero _ Polynomial.X_ne_zero, Polynomial.natDegree_X_pow _⟩
  obtain ⟨_, htriples, hgamma⟩ := abel_baker_family hmon hdeg13 h0 hp
  exact ⟨hmon, hdeg13, h0, htriples, hgamma⟩

end AbelBakerExample

/-! ### Section 3: Section 6.2 — High-Degree Riemann--Roch Identity ($\mu - \alpha = g$) -/

section RiemannRochLink

/-- For an algebraic function field $F/k$ of genus $g = \mathrm{TauCeti.genus}\,k\,F$ and a divisor
$D$ of degree $\mu = D.\mathrm{degree} \ge 2g - 1$ with $\ell(D) = 1 + \alpha$, the index of
specialty vanishes ($\ell(W - D) = 0$ for every Riemann--Roch canonical divisor $W$) and
$\mu - \alpha = g$. -/
theorem riemann_roch_mu_sub_alpha_eq_genus {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (D : Divisor k F) (α : ℕ)
    (hdeg : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D)
    (hdim : Divisor.dim D = 1 + α) :
    Divisor.indexOfSpecialty D = 0 ∧
      (∀ W : Divisor k F, W.IsRiemannRochDivisor (genus k F) → Divisor.dim (W - D) = 0) ∧
      Divisor.degree D - (α : ℤ) = (genus k F : ℤ) := by
  have hisp := Divisor.indexOfSpecialty_eq_zero_of_two_mul_genus_sub_one_le_degree hF hex hdeg
  have hrr := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hdeg
  refine ⟨hisp, fun W hW ↦ ?_, by omega⟩
  have h1 := (Divisor.isRiemannRochDivisor_iff.mp hW) D
  omega

end RiemannRochLink

end Papers.arxiv_2410_03745
