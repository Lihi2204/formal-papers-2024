module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Niño, María Camila Ramírez, and Armando Reyes, "A first approach to the Burchnall-Chaundy
theory for quadratic algebras having PBW bases", arXiv:2401.10023 (v1),
https://arxiv.org/abs/2401.10023. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.10023/README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2401_10023.Basic

/-!
# Central Indeterminate Extension $Q_{R[s, t]}(a, b, c)$ and Right Evaluation

This module constructs the central two-variable polynomial base-change algebra
`StPoly R a b c := Q_{R[s, t]}(a, b, c)` obtained by adjoining two central degree-zero
indeterminates $s$ and $t$ to $Q(a, b, c)$, proves persistence of the PBW basis over $R[s, t]$,
and defines the right-evaluation linear map `evalSt` substituting a commuting pair
$(f, g) \in Q(a, b, c)^2$ for $(s, t)$.

## Main declarations

- `QuadraticSkewAlgebra.StPoly`: the central indeterminate extension $Q_{R[s, t]}(a, b, c)$.
- `QuadraticSkewAlgebra.varS`, `QuadraticSkewAlgebra.varT`: the central indeterminates
  $s, t \in R[s, t]$.
- `QuadraticSkewAlgebra.stEmbed`, `QuadraticSkewAlgebra.stEmbed_xAlgHom`,
  `QuadraticSkewAlgebra.stAlgebraMap_commute`: canonical `R`-algebra embedding
  $Q(a, b, c) \hookrightarrow Q_{R[s, t]}(a, b, c)$ and centrality of $R[s, t]$.
- `QuadraticSkewAlgebra.hasPBWBasis_stPoly`, `QuadraticSkewAlgebra.gamma_stEmbed`,
  `QuadraticSkewAlgebra.yCoeff_stEmbed`, `QuadraticSkewAlgebra.yDeg_stEmbed`: persistence of the
  PBW basis and compatibility of PBW coordinates, $y$-coefficients, and $y$-degrees under
  `stEmbed`.
- `QuadraticSkewAlgebra.evalBivar`, `QuadraticSkewAlgebra.commute_evalBivar_left`,
  `QuadraticSkewAlgebra.commute_evalBivar_right`: bivariate evaluation homomorphism
  $R[s, t] \to Q(a, b, c)$ on a commuting pair $(f, g)$.
- `QuadraticSkewAlgebra.evalSt`, `QuadraticSkewAlgebra.evalSt_stEmbed_mul`,
  `QuadraticSkewAlgebra.evalSt_mul_stEmbed_comm`, `QuadraticSkewAlgebra.evalSt_mul_sub_varS`,
  `QuadraticSkewAlgebra.evalSt_mul_sub_varT`: right-evaluation linear map
  $Q_{R[s, t]}(a, b, c) \to Q(a, b, c)$ annihilating left multiples of $f - s$ and $g - t$.

## Source correspondence

- Section 4 (Theorem 4.7): adjoining central
  degree-zero indeterminates $s, t$, unambiguous evaluation of $F(s, t)$ at commuting $(f, g)$,
  and vanishing on $F_1(f - s) + F_2(g - t)$.
- Section 5 (Examples 5.2 and 5.8): right
  evaluation of bivariate resultant and subresultant expressions with coefficients in $Q(a, b, c)$.
-/

public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2401_10023

namespace QuadraticSkewAlgebra

/-! ### Central indeterminate extension $Q_{R[s, t]}(a, b, c)$ -/

section Extension

/-- Base-change extension $Q_{R[s, t]}(a, b, c)$ obtained by adjoining two central indeterminates
$s$ and $t$ to $Q(a, b, c)$. -/
abbrev StPoly (R : Type*) [CommRing R] (a b c : R) : Type _ :=
  QuadraticSkewAlgebra (MvPolynomial (Fin 2) R)
    (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)

/-- The first central indeterminate $s = X_0 \in R[s, t]$. -/
@[expose]
def varS (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0

theorem varS_def (R : Type*) [CommRing R] : varS R = MvPolynomial.X 0 :=
  rfl

/-- The second central indeterminate $t = X_1 \in R[s, t]$. -/
@[expose]
def varT (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 1

theorem varT_def (R : Type*) [CommRing R] : varT R = MvPolynomial.X 1 :=
  rfl

variable (R : Type*) [CommRing R] (a b c : R)

/-- Canonical `R`-algebra embedding of $Q(a, b, c)$ into $Q_{R[s, t]}(a, b, c)$ preserving the
generators $x$ and $y$. -/
def stEmbed : QuadraticSkewAlgebra R a b c →ₐ[R] StPoly R a b c :=
  lift R a b c
    ⟨(x (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c),
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)), by
      rw [isQuadPair_iff]
      have h := y_mul_x (MvPolynomial (Fin 2) R)
        (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)
      rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, algebraMap_smul] at h
      exact h⟩

variable {R a b c}

@[simp, grind =]
theorem stEmbed_x :
    stEmbed R a b c (x R a b c) =
      x (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) :=
  lift_x _

@[simp, grind =]
theorem stEmbed_y :
    stEmbed R a b c (y R a b c) =
      y (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) :=
  lift_y _

/-- `stEmbed` maps each PBW monomial $x^m y^n$ in $Q(a, b, c)$ to the corresponding PBW monomial in
`StPoly R a b c`. -/
theorem stEmbed_pbwMonomial (mn : ℕ × ℕ) :
    stEmbed R a b c (pbwMonomial R a b c mn) =
      pbwMonomial (MvPolynomial (Fin 2) R)
        (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) mn := by
  rcases mn with ⟨m, n⟩
  rw [pbwMonomial_apply, pbwMonomial_apply, map_mul, map_pow, map_pow, stEmbed_x, stEmbed_y]

/-- Compatibility of `stEmbed` with the polynomial subalgebra embedding `xAlgHom`. -/
theorem stEmbed_xAlgHom (p : R[X]) :
    stEmbed R a b c (xAlgHom R a b c p) =
      xAlgHom (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)
        (p.map MvPolynomial.C) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, hp₁, hp₂, Polynomial.map_add, map_add]
  | monomial m r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, xAlgHom_C, xAlgHom_X_pow,
      AlgHom.commutes, map_pow, stEmbed_x, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, xAlgHom_C, xAlgHom_X_pow,
      IsScalarTower.algebraMap_apply R (MvPolynomial (Fin 2) R) (StPoly R a b c)]
    rfl

/-- Every polynomial in $R[s, t]$ embedded via `algebraMap` commutes with all elements of
`StPoly R a b c`. -/
theorem stAlgebraMap_commute (p : MvPolynomial (Fin 2) R) (P : StPoly R a b c) :
    Commute (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) p) P :=
  Algebra.commutes p P

end Extension

/-! ### Persistence of PBW bases over $R[s, t]$ -/

section PBWPersistence

private def stMapAlgHom (R : Type*) [CommRing R] (a b c : R) :
    MvPolynomial (Fin 2) R →ₐ[R]
      AddMonoidAlgebra (QuadraticSkewAlgebra R a b c) (Fin 2 →₀ ℕ) :=
  AddMonoidAlgebra.mapAlgHom (Fin 2 →₀ ℕ) (Algebra.ofId R (QuadraticSkewAlgebra R a b c))

private theorem stMapAlgHom_monomial {R : Type*} [CommRing R] {a b c : R}
    (d : Fin 2 →₀ ℕ) (r : R) :
    stMapAlgHom R a b c (MvPolynomial.monomial d r) =
      AddMonoidAlgebra.single d (algebraMap R (QuadraticSkewAlgebra R a b c) r) := by
  rw [stMapAlgHom, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.mapAlgHom_single,
    Algebra.ofId_apply]

private theorem stMapAlgHom_commute (R : Type*) [CommRing R] (a b c : R)
    (p : MvPolynomial (Fin 2) R)
    (z : AddMonoidAlgebra (QuadraticSkewAlgebra R a b c) (Fin 2 →₀ ℕ)) :
    stMapAlgHom R a b c p * z = z * stMapAlgHom R a b c p := by
  change Commute (stMapAlgHom R a b c p) z
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [stMapAlgHom_monomial]
    exact AddMonoidAlgebra.single_commute (AddCommute.all d) (Algebra.commutes r) z
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add]
    exact hp₁.add_left hp₂

private instance instAlgebraMvPolyAddMonoidAlg (R : Type*) [CommRing R] (a b c : R) :
    Algebra (MvPolynomial (Fin 2) R)
      (AddMonoidAlgebra (QuadraticSkewAlgebra R a b c) (Fin 2 →₀ ℕ)) :=
  RingHom.toAlgebra' (stMapAlgHom R a b c).toRingHom (stMapAlgHom_commute R a b c)

private theorem mvPoly_C_smul_single_zero {R : Type*} [CommRing R] {a b c : R}
    (r : R) (q : QuadraticSkewAlgebra R a b c) :
    (MvPolynomial.C r : MvPolynomial (Fin 2) R) •
        (AddMonoidAlgebra.single (0 : Fin 2 →₀ ℕ) q) =
      AddMonoidAlgebra.single 0 (r • q) := by
  change stMapAlgHom R a b c (MvPolynomial.C r) * AddMonoidAlgebra.single 0 q = _
  rw [MvPolynomial.C_apply, stMapAlgHom_monomial, AddMonoidAlgebra.single_mul_single,
    zero_add, Algebra.smul_def]

private def toBivarAddMonoidAlg (R : Type*) [CommRing R] (a b c : R) :
    StPoly R a b c →ₐ[MvPolynomial (Fin 2) R]
      AddMonoidAlgebra (QuadraticSkewAlgebra R a b c) (Fin 2 →₀ ℕ) :=
  lift (MvPolynomial (Fin 2) R) (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)
    ⟨(AddMonoidAlgebra.single 0 (x R a b c), AddMonoidAlgebra.single 0 (y R a b c)), by
      rw [isQuadPair_iff, sq, sq, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, zero_add, mvPoly_C_smul_single_zero,
        mvPoly_C_smul_single_zero, mvPoly_C_smul_single_zero, ← AddMonoidAlgebra.single_add,
        ← AddMonoidAlgebra.single_add, ← sq, ← sq, ← y_mul_x]⟩

private theorem single_zero_pow {R : Type*} [CommRing R] {a b c : R}
    (q : QuadraticSkewAlgebra R a b c) (n : ℕ) :
    (AddMonoidAlgebra.single (0 : Fin 2 →₀ ℕ) q) ^ n =
      AddMonoidAlgebra.single 0 (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, zero_add, ← pow_succ]

private theorem coeff_toBivarAddMonoidAlg_smul_pbwMonomial
    {R : Type*} [CommRing R] {a b c : R}
    (p : MvPolynomial (Fin 2) R) (mn : ℕ × ℕ) (d : Fin 2 →₀ ℕ) :
    (toBivarAddMonoidAlg R a b c
      (p • pbwMonomial (MvPolynomial (Fin 2) R)
        (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) mn)).coeff d =
      (p.coeff d) • pbwMonomial R a b c mn := by
  rcases mn with ⟨m, n⟩
  have hmon :
      toBivarAddMonoidAlg R a b c
        (pbwMonomial (MvPolynomial (Fin 2) R)
          (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) (m, n)) =
        AddMonoidAlgebra.single 0 (pbwMonomial R a b c (m, n)) := by
    rw [pbwMonomial_apply, pbwMonomial_apply, map_mul, map_pow, map_pow, toBivarAddMonoidAlg,
      lift_x, lift_y, single_zero_pow, single_zero_pow, AddMonoidAlgebra.single_mul_single,
      zero_add]
  rw [map_smul, hmon]
  change (stMapAlgHom R a b c p * AddMonoidAlgebra.single 0 (pbwMonomial R a b c (m, n))).coeff d =
    _
  rw [AddMonoidAlgebra.coeff_mul_single_zero, stMapAlgHom, AddMonoidAlgebra.coeff_mapAlgHom,
    Algebra.ofId_apply, Algebra.smul_def]

/-- If $Q(a, b, c)$ admits the PBW basis $\{x^m y^n\}$ over $R$, then $Q_{R[s, t]}(a, b, c)$
admits the PBW basis $\{x^m y^n\}$ over $R[s, t]$. -/
theorem hasPBWBasis_stPoly {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) :
    HasPBWBasis (MvPolynomial (Fin 2) R)
      (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) := by
  rw [hasPBWBasis_iff]
  have hpbw' := (hasPBWBasis_iff R a b c).mp hpbw
  constructor
  · rw [linearIndependent_iff']
    intro s g hg mn hmn
    apply AddMonoidAlgebra.ext
    ext d
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hcoeff :
        ∑ ij ∈ s, ((g ij).coeff d) • pbwMonomial R a b c ij = 0 := by
      have hmap := congrArg
        (fun P ↦ Finsupp.lapply (R := R) d (toBivarAddMonoidAlg R a b c P).coeff) hg
      rw [map_zero, AddMonoidAlgebra.coeff_zero, map_zero, map_sum,
        AddMonoidAlgebra.coeff_sum, map_sum] at hmap
      simpa only [Finsupp.lapply_apply, coeff_toBivarAddMonoidAlg_smul_pbwMonomial] using hmap
    exact linearIndependent_iff'.mp hpbw'.1 s (fun ij ↦ (g ij).coeff d) hcoeff mn hmn
  · let S : Submodule (MvPolynomial (Fin 2) R) (StPoly R a b c) :=
      Submodule.span (MvPolynomial (Fin 2) R)
        (Set.range (pbwMonomial (MvPolynomial (Fin 2) R)
          (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c)))
    let T : Submodule (MvPolynomial (Fin 2) R) (StPoly R a b c) :=
      Submodule.span (MvPolynomial (Fin 2) R) (Set.range (stEmbed R a b c))
    have hrange_le : Set.range (stEmbed R a b c) ⊆ (S : Set (StPoly R a b c)) := by
      rintro _ ⟨q, rfl⟩
      rw [← repr_sum_eq hpbw q, map_sum]
      refine S.sum_mem fun ⟨m, n⟩ _ ↦ ?_
      rw [map_smul, pbwBasis_apply, ← pbwMonomial_apply, stEmbed_pbwMonomial,
        ← algebraMap_smul (MvPolynomial (Fin 2) R)]
      exact S.smul_mem _ (Submodule.subset_span ⟨(m, n), rfl⟩)
    have hT_le_S : T ≤ S := Submodule.span_le.mpr hrange_le
    have hT_mul : ∀ {u v : StPoly R a b c}, u ∈ T → v ∈ T → u * v ∈ T := by
      intro u v hu hv
      induction hu using Submodule.span_induction with
      | mem u hu_mem =>
        rcases hu_mem with ⟨q₁, rfl⟩
        induction hv using Submodule.span_induction with
        | mem v hv_mem =>
          rcases hv_mem with ⟨q₂, rfl⟩
          rw [← map_mul]
          exact Submodule.subset_span ⟨q₁ * q₂, rfl⟩
        | zero =>
          rw [mul_zero]
          exact T.zero_mem
        | add v₁ v₂ _ _ ih₁ ih₂ =>
          rw [mul_add]
          exact T.add_mem ih₁ ih₂
        | smul p v _ ih =>
          rw [mul_smul_comm]
          exact T.smul_mem p ih
      | zero =>
        rw [zero_mul]
        exact T.zero_mem
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        rw [add_mul]
        exact T.add_mem ih₁ ih₂
      | smul p u _ ih =>
        rw [smul_mul_assoc]
        exact T.smul_mem p ih
    rw [eq_top_iff]
    rintro P -
    apply hT_le_S
    induction P using induction_on with
    | algebraMap_case p =>
      rw [Algebra.algebraMap_eq_smul_one, ← map_one (stEmbed R a b c)]
      exact T.smul_mem p (Submodule.subset_span ⟨1, rfl⟩)
    | x_case =>
      rw [← stEmbed_x]
      exact Submodule.subset_span ⟨x R a b c, rfl⟩
    | y_case =>
      rw [← stEmbed_y]
      exact Submodule.subset_span ⟨y R a b c, rfl⟩
    | add_case _ _ hu hv =>
      exact T.add_mem hu hv
    | mul_case _ _ hu hv =>
      exact hT_mul hu hv

section Coordinates

variable {R : Type*} [CommRing R] {a b c : R}

/-- PBW coordinates of an embedded element `stEmbed R a b c u` equal the constant-polynomial images
of the PBW coordinates of `u`. -/
theorem gamma_stEmbed (hpbw : HasPBWBasis R a b c) (i j : ℕ)
    (u : QuadraticSkewAlgebra R a b c) :
    gamma (hasPBWBasis_stPoly hpbw) i j (stEmbed R a b c u) =
      MvPolynomial.C (gamma hpbw i j u) := by
  conv_lhs => rw [← repr_sum_eq hpbw u]
  conv_rhs => rw [← repr_sum_eq hpbw u]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  rw [map_smul, pbwBasis_apply, map_mul, map_pow, map_pow, stEmbed_x, stEmbed_y,
    ← algebraMap_smul (MvPolynomial (Fin 2) R), MvPolynomial.algebraMap_eq, map_smul,
    gamma_pbwMonomial, map_smul, gamma_pbwMonomial]
  split_ifs <;> simp

/-- Left $y$-coefficients of an embedded element `stEmbed R a b c u` are mapped by
`Polynomial.map MvPolynomial.C`. -/
theorem yCoeff_stEmbed (hpbw : HasPBWBasis R a b c) (j : ℕ)
    (u : QuadraticSkewAlgebra R a b c) :
    yCoeff (hasPBWBasis_stPoly hpbw) j (stEmbed R a b c u) =
      (yCoeff hpbw j u).map MvPolynomial.C := by
  ext i
  rw [coeff_yCoeff, Polynomial.coeff_map, coeff_yCoeff, gamma_stEmbed]

/-- Left $y$-coefficients of a central scalar in $R[s, t]$. -/
theorem yCoeff_stAlgebraMap (hpbw : HasPBWBasis R a b c) (j : ℕ)
    (p : MvPolynomial (Fin 2) R) :
    yCoeff (hasPBWBasis_stPoly hpbw) j
        (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) p) =
      if j = 0 then Polynomial.C p else 0 := by
  rw [← xAlgHom_C, yCoeff_xAlgHom]

/-- Embedding an element of $Q(a, b, c)$ into `StPoly R a b c` preserves its $y$-degree. -/
@[grind =]
theorem yDeg_stEmbed (hpbw : HasPBWBasis R a b c) (u : QuadraticSkewAlgebra R a b c) :
    yDeg (hasPBWBasis_stPoly hpbw) (stEmbed R a b c u) = yDeg hpbw u := by
  apply le_antisymm
  · refine yDeg_le_of_yCoeff_eq_zero (hasPBWBasis_stPoly hpbw) fun j hj ↦ ?_
    rw [yCoeff_stEmbed hpbw, yCoeff_eq_zero_of_yDeg_lt hpbw hj, Polynomial.map_zero]
  · refine yDeg_le_of_yCoeff_eq_zero hpbw fun j hj ↦ ?_
    have h0 := yCoeff_eq_zero_of_yDeg_lt (hasPBWBasis_stPoly hpbw) hj
    rw [yCoeff_stEmbed hpbw] at h0
    exact Polynomial.map_injective MvPolynomial.C (MvPolynomial.C_injective _ _)
      (h0.trans (Polynomial.map_zero _).symm)

end Coordinates

end PBWPersistence

/-! ### Bivariate evaluation on commuting pairs in $Q(a, b, c)$ -/

section EvalBivar

variable {R : Type*} [CommRing R] {a b c : R}

private def evalBivarMonoidHom (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) :
    Multiplicative (Fin 2 →₀ ℕ) →* QuadraticSkewAlgebra R a b c where
  toFun d := f ^ (Multiplicative.toAdd d) 0 * g ^ (Multiplicative.toAdd d) 1
  map_one' := by simp
  map_mul' d₁ d₂ := by
    let u := Multiplicative.toAdd d₁
    let v := Multiplicative.toAdd d₂
    change f ^ (u 0 + v 0) * g ^ (u 1 + v 1) = (f ^ u 0 * g ^ u 1) * (f ^ v 0 * g ^ v 1)
    have hcomm : g ^ u 1 * f ^ v 0 = f ^ v 0 * g ^ u 1 :=
      ((hfg.symm.pow_left (u 1)).pow_right (v 0)).eq
    rw [pow_add, pow_add, mul_assoc (f ^ u 0) (f ^ v 0),
      ← mul_assoc (f ^ v 0) (g ^ u 1) (g ^ v 1), ← hcomm, mul_assoc, mul_assoc]

/-- The `R`-algebra homomorphism $R[s, t] \to Q(a, b, c)$ evaluating $s \mapsto f$ and
$t \mapsto g$ for a commuting pair $(f, g)$ in $Q(a, b, c)$. -/
def evalBivar (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) :
    MvPolynomial (Fin 2) R →ₐ[R] QuadraticSkewAlgebra R a b c :=
  AddMonoidAlgebra.lift R (QuadraticSkewAlgebra R a b c) (Fin 2 →₀ ℕ)
    (evalBivarMonoidHom f g hfg)

/-- Evaluation of a bivariate monomial $r s^{d_0} t^{d_1}$ at a commuting pair $(f, g)$ equals
$r \cdot f^{d_0} g^{d_1}$. -/
theorem evalBivar_monomial (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (d : Fin 2 →₀ ℕ) (r : R) :
    evalBivar f g hfg (MvPolynomial.monomial d r) = r • (f ^ d 0 * g ^ d 1) := by
  rw [evalBivar, ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.lift_single]
  rfl

@[simp, grind =]
theorem evalBivar_varS (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) :
    evalBivar f g hfg (varS R) = f := by
  rw [varS_def, MvPolynomial.X, evalBivar_monomial, one_smul, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide), pow_one, pow_zero, mul_one]

@[simp, grind =]
theorem evalBivar_varT (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) :
    evalBivar f g hfg (varT R) = g := by
  rw [varT_def, MvPolynomial.X, evalBivar_monomial, one_smul,
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, pow_zero, pow_one, one_mul]

/-- Scalar constants $r \in R \subseteq R[s, t]$ evaluate to `algebraMap R Q r`. -/
theorem evalBivar_C (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) (r : R) :
    evalBivar f g hfg (MvPolynomial.C r) = algebraMap R (QuadraticSkewAlgebra R a b c) r := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

/-- Every bivariate polynomial evaluated at $(f, g)$ commutes with $f$. -/
theorem commute_evalBivar_left (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (p : MvPolynomial (Fin 2) R) :
    Commute (evalBivar f g hfg p) f := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [evalBivar_monomial]
    exact ((Commute.pow_self f (d 0)).mul_left (hfg.symm.pow_left (d 1))).smul_left r
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add]
    exact hp₁.add_left hp₂

/-- Every bivariate polynomial evaluated at $(f, g)$ commutes with $g$. -/
theorem commute_evalBivar_right (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (p : MvPolynomial (Fin 2) R) :
    Commute (evalBivar f g hfg p) g := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [evalBivar_monomial]
    exact ((hfg.pow_left (d 0)).mul_left (Commute.pow_self g (d 1))).smul_left r
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add]
    exact hp₁.add_left hp₂

end EvalBivar

/-! ### Right evaluation $Q_{R[s, t]}(a, b, c) \to Q(a, b, c)$ -/

section EvalSt

variable {R : Type*} [CommRing R] {a b c : R}

/-- Right-evaluation `R`-linear map $Q_{R[s, t]}(a, b, c) \to Q(a, b, c)$ expanding elements in the
PBW basis $\{x^m y^n\}$ over $R[s, t]$ and evaluating each $R[s, t]$-coefficient at $(f, g)$ on the
right of $x^m y^n$. -/
def evalSt (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) :
    StPoly R a b c →ₗ[R] QuadraticSkewAlgebra R a b c where
  toFun P :=
    ((pbwBasis (hasPBWBasis_stPoly hpbw)).repr P).sum fun mn p ↦
      (x R a b c ^ mn.1 * y R a b c ^ mn.2) * evalBivar f g hfg p
  map_add' P₁ P₂ := by
    rw [map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, mul_add])
  map_smul' r P := by
    dsimp
    have hrepr :
        (pbwBasis (hasPBWBasis_stPoly hpbw)).repr (r • P) =
          r • (pbwBasis (hasPBWBasis_stPoly hpbw)).repr P := by
      rw [← algebraMap_smul (MvPolynomial (Fin 2) R), map_smul, algebraMap_smul]
    rw [hrepr, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum, Finsupp.sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun mn _ ↦ ?_
    rw [map_smul, mul_smul_comm]

theorem evalSt_apply (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g) (P : StPoly R a b c) :
    evalSt hpbw f g hfg P =
      ((pbwBasis (hasPBWBasis_stPoly hpbw)).repr P).sum fun mn p ↦
        (x R a b c ^ mn.1 * y R a b c ^ mn.2) * evalBivar f g hfg p := by
  rfl

@[simp, grind =]
theorem evalSt_smul_x_pow_mul_y_pow (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (p : MvPolynomial (Fin 2) R) (m n : ℕ) :
    evalSt hpbw f g hfg
        (p • (x (MvPolynomial (Fin 2) R)
            (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ m *
          y (MvPolynomial (Fin 2) R)
            (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) ^ n)) =
      (x R a b c ^ m * y R a b c ^ n) * evalBivar f g hfg p := by
  rw [← pbwBasis_apply (hasPBWBasis_stPoly hpbw) m n, evalSt_apply, map_smul,
    Module.Basis.repr_self, Finsupp.smul_single', mul_one,
    Finsupp.sum_single_index (by simp)]

@[simp, grind =]
theorem evalSt_smul_pbwMonomial (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (p : MvPolynomial (Fin 2) R) (mn : ℕ × ℕ) :
    evalSt hpbw f g hfg
        (p • pbwMonomial (MvPolynomial (Fin 2) R)
          (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.C c) mn) =
      (x R a b c ^ mn.1 * y R a b c ^ mn.2) * evalBivar f g hfg p := by
  rcases mn with ⟨m, n⟩
  rw [pbwMonomial_apply, evalSt_smul_x_pow_mul_y_pow]

/-- Right evaluation of a central scalar multiple `p • stEmbed R a b c u` places
`evalBivar f g hfg p` on the right of `u`. -/
theorem evalSt_smul_stEmbed (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (p : MvPolynomial (Fin 2) R) (u : QuadraticSkewAlgebra R a b c) :
    evalSt hpbw f g hfg (p • stEmbed R a b c u) = u * evalBivar f g hfg p := by
  conv_lhs => rw [← repr_sum_eq hpbw u]
  conv_rhs => rw [← repr_sum_eq hpbw u]
  rw [map_sum, Finset.smul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  rw [map_smul (stEmbed R a b c), pbwBasis_apply, map_mul, map_pow, map_pow, stEmbed_x,
    stEmbed_y, ← algebraMap_smul (MvPolynomial (Fin 2) R) ((pbwBasis hpbw).repr u (m, n)),
    MvPolynomial.algebraMap_eq, smul_smul, mul_comm p, evalSt_smul_x_pow_mul_y_pow, map_mul,
    evalBivar_C, ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def]

@[simp, grind =]
theorem evalSt_algebraMap (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (p : MvPolynomial (Fin 2) R) :
    evalSt hpbw f g hfg (algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) p) =
      evalBivar f g hfg p := by
  rw [Algebra.algebraMap_eq_smul_one, ← map_one (stEmbed R a b c), evalSt_smul_stEmbed, one_mul]

@[simp, grind =]
theorem evalSt_stEmbed (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (u : QuadraticSkewAlgebra R a b c) :
    evalSt hpbw f g hfg (stEmbed R a b c u) = u := by
  rw [← one_smul (MvPolynomial (Fin 2) R) (stEmbed R a b c u), evalSt_smul_stEmbed, map_one,
    mul_one]

/-- Left multiplication by an embedded element of $Q(a, b, c)$ commutes with `evalSt`. -/
theorem evalSt_stEmbed_mul (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (u : QuadraticSkewAlgebra R a b c) (P : StPoly R a b c) :
    evalSt hpbw f g hfg (stEmbed R a b c u * P) =
      u * evalSt hpbw f g hfg P := by
  conv_lhs => rw [← repr_sum_eq (hasPBWBasis_stPoly hpbw) P]
  conv_rhs => rw [← repr_sum_eq (hasPBWBasis_stPoly hpbw) P]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  rw [pbwBasis_apply, ← pbwMonomial_apply, ← stEmbed_pbwMonomial, mul_smul_comm, ← map_mul,
    evalSt_smul_stEmbed, evalSt_smul_stEmbed, mul_assoc]

/-- Right multiplication by a central scalar in $R[s, t]$ multiplies `evalSt P` on the right by
`evalBivar f g hfg p`. -/
theorem evalSt_mul_algebraMap (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (P : StPoly R a b c) (p : MvPolynomial (Fin 2) R) :
    evalSt hpbw f g hfg (P * algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) p) =
      evalSt hpbw f g hfg P * evalBivar f g hfg p := by
  rw [← (stAlgebraMap_commute p P).eq, ← Algebra.smul_def]
  conv_lhs => rw [← repr_sum_eq (hasPBWBasis_stPoly hpbw) P]
  conv_rhs => rw [← repr_sum_eq (hasPBWBasis_stPoly hpbw) P]
  rw [Finset.smul_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  rw [pbwBasis_apply, ← pbwMonomial_apply, ← stEmbed_pbwMonomial, smul_smul, mul_comm p,
    evalSt_smul_stEmbed, evalSt_smul_stEmbed, map_mul, mul_assoc]

/-- Right multiplication by `stEmbed R a b c u` factors out on the right of `evalSt` whenever `u`
commutes with the image of `evalBivar f g hfg`. -/
theorem evalSt_mul_stEmbed_comm (hpbw : HasPBWBasis R a b c)
    {f g : QuadraticSkewAlgebra R a b c} {hfg : Commute f g}
    {u : QuadraticSkewAlgebra R a b c} (P : StPoly R a b c)
    (hu : ∀ p : MvPolynomial (Fin 2) R, Commute (evalBivar f g hfg p) u) :
    evalSt hpbw f g hfg (P * stEmbed R a b c u) =
      evalSt hpbw f g hfg P * u := by
  conv_lhs => rw [← repr_sum_eq (hasPBWBasis_stPoly hpbw) P]
  conv_rhs => rw [← repr_sum_eq (hasPBWBasis_stPoly hpbw) P]
  rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  rw [pbwBasis_apply, ← pbwMonomial_apply, ← stEmbed_pbwMonomial, smul_mul_assoc, ← map_mul,
    evalSt_smul_stEmbed, evalSt_smul_stEmbed, mul_assoc, ← (hu _).eq, mul_assoc]

/-- Right evaluation at a commuting pair $(f, g)$ annihilates any left multiple of $f - s$. -/
@[simp]
theorem evalSt_mul_sub_varS (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (P : StPoly R a b c) :
    evalSt hpbw f g hfg
        (P * (stEmbed R a b c f - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varS R))) =
      0 := by
  rw [mul_sub, map_sub, evalSt_mul_stEmbed_comm hpbw P (commute_evalBivar_left f g hfg),
    evalSt_mul_algebraMap, evalBivar_varS, sub_self]

/-- Right evaluation at a commuting pair $(f, g)$ annihilates any left multiple of $g - t$. -/
@[simp]
theorem evalSt_mul_sub_varT (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (hfg : Commute f g)
    (P : StPoly R a b c) :
    evalSt hpbw f g hfg
        (P * (stEmbed R a b c g - algebraMap (MvPolynomial (Fin 2) R) (StPoly R a b c) (varT R))) =
      0 := by
  rw [mul_sub, map_sub, evalSt_mul_stEmbed_comm hpbw P (commute_evalBivar_right f g hfg),
    evalSt_mul_algebraMap, evalBivar_varT, sub_self]

end EvalSt

end QuadraticSkewAlgebra

end Papers.arxiv_2401_10023
