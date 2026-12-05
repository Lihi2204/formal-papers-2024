module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erlend Grong, Sylvie Vega-Molino,
   "Controllability on landmark manifolds for shapes and neural ODEs", arXiv:2403.08090,
   https://arxiv.org/abs/2403.08090, DOI: https://doi.org/10.1007/s00498-026-00435-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2403_08090.Landmark

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Low-Dimensional Landmark Controllability (`d = 1` and `d = 2`)

This module formalizes Section 3 of Grong–Vega-Molino (`arXiv:2403.08090`), establishing complete
controllability on `n`-landmark manifolds in dimensions one and two using two vector fields chosen
independently of `n`.

## Main declarations

- **Section 3.1 (Dimension one)**: `vfOneMonomial`, `vfOneX₀`, `vfOneX₃`,
  `contMDiff_vfOneMonomial`, `mlieBracket_vfOneMonomial`, `inBracketClosure_vfOneMonomial`,
  `isBracketGeneratingFamily_dimOne`, `isBracketGeneratingFamily_dimOne_ordered`,
  `controllability_dimOne_ordered`, `flowOrbit_dimOne_ordered`,
  `controllability_dimOne_sameRelativeOrder`, `alternatingFlow_dimOne_sameRelativeOrder`,
  `vfOneTanh`, `isBracketGeneratingFamily_dimOne_tanh_ordered`,
  `controllability_dimOne_tanh_ordered`.
- **Section 3.2 (Dimension two)**: `planeToComplex`, `scrF`, `holoBracket`, `scrF_mlieBracket`,
  `vfTwoX0`, `vfTwoX1`, `polyTwoX00`, `polyTwoX13`, `vfTwoX0_zero_eq_evalPolyVF`,
  `vfTwoX1_three_eq_evalPolyVF`, `isHomogeneous_polyTwoX13`, `holoBracket_iz_iz3`,
  `inBracketClosure_vfTwoX0`, `inBracketClosure_vfTwoX1`, `complexMatToRealBlock`,
  `isBracketGeneratingFamily_dimTwo`, `controllability_dimTwo`, `flowOrbit_dimTwo`,
  `alternatingFlow_dimTwo`.

## Source correspondence

- `main.tex` (`arXiv:2403.08090`, Section 3):
  - Theorem 3.1 (`\label{th:main1}`, lines 305–336): `isBracketGeneratingFamily_dimOne_ordered`,
    `controllability_dimOne_ordered`, `flowOrbit_dimOne_ordered`,
    `controllability_dimOne_sameRelativeOrder`, `alternatingFlow_dimOne_sameRelativeOrder`.
  - Remark 3.2 (bounded generators, lines 338–340): `vfOneTanh`, `abs_vfOneTanh_lt_one`,
    `isBracketGeneratingFamily_dimOne_tanh_ordered`, `controllability_dimOne_tanh_ordered`.
  - Theorem 3.3 (`\label{th:main2}`, lines 345–399): `vfTwoX0`, `vfTwoX1`, `polyTwoX00`,
    `polyTwoX13`, `complexMatToRealBlock`, `isBracketGeneratingFamily_dimTwo`,
    `controllability_dimTwo`, `flowOrbit_dimTwo`, `alternatingFlow_dimTwo`.
  - Lemma 3.4 (unlabelled lemma on `\scrF`, lines 356–374): `scrF`, `holoBracket`,
    `scrF_mlieBracket`.

## Formalization Notes

In the proof of Theorem 3.3 (`main.tex`, line 383), the intermediate bracket identity is written as
`[iz ∂, iz^3 ∂] = -z^3 ∂`, whereas the exact coefficient is `-2` (`holoBracket_iz_iz3`). The
statement of Theorem 3.3 is unaffected, and the proof closes after scaling by `-1 / 2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_08090

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix

section Helpers

/-- Shared algebraic identity for monomial Lie brackets in dimensions one and two:
`x^α (β x^{β - 1}) - x^β (α x^{α - 1}) = (β - α) x^{α + β - 1}`. -/
private lemma pow_bracket_alg {R : Type*} [CommRing R] (α β : ℕ) (x : R) :
    x ^ α * ((β : R) * x ^ (β - 1)) - x ^ β * ((α : R) * x ^ (α - 1)) =
      ((β : R) - (α : R)) * x ^ (α + β - 1) := by
  cases α with
  | zero => cases β <;> simp
  | succ a =>
    cases β with
    | zero => simp; ring
    | succ b =>
      have h1 : x ^ (a + 1) * x ^ b = x ^ (a + 1 + (b + 1) - 1) := by rw [← pow_add]; congr 1
      have h2 : x ^ (b + 1) * x ^ a = x ^ (a + 1 + (b + 1) - 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        x ^ (a + 1) * (((b + 1 : ℕ) : R) * x ^ (b + 1 - 1)) -
            x ^ (b + 1) * (((a + 1 : ℕ) : R) * x ^ (a + 1 - 1))
          = ((b + 1 : ℕ) : R) * (x ^ (a + 1) * x ^ b) -
              ((a + 1 : ℕ) : R) * (x ^ (b + 1) * x ^ a) := by
            simp only [Nat.add_sub_cancel]; ring
        _ = (((b + 1 : ℕ) : R) - ((a + 1 : ℕ) : R)) * x ^ (a + 1 + (b + 1) - 1) := by
            rw [h1, h2]; ring

/-- On any open submanifold `U ⊆ (Fin n → E)` (`E` finite-dimensional), a smooth pair `{X, Y}`
whose diagonal lift is bracket-generating has flow orbit and horizontal orbit both equal to
`connectedComponent q`. -/
private lemma lift_orbits_eq_connectedComponent {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (U : TopologicalSpace.Opens (Fin n → E))
    {X Y : Π x : E, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% Y))
    (hgen : Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → E)
      {liftVectorFieldOn U X, liftVectorFieldOn U Y})
    (q : ↥U) :
    Manifold.flowOrbit 𝓘(ℝ, Fin n → E) {liftVectorFieldOn U X, liftVectorFieldOn U Y} q =
      connectedComponent q ∧
    Manifold.horizontalOrbit 𝓘(ℝ, Fin n → E) (liftDistributionOn U {X, Y}) q =
      connectedComponent q := by
  have hsmooth : ∀ W ∈ ({liftVectorFieldOn U X, liftVectorFieldOn U Y} :
      Set (Π p : ↥U, TangentSpace 𝓘(ℝ, Fin n → E) p)),
      ContMDiff 𝓘(ℝ, Fin n → E) 𝓘(ℝ, Fin n → E).tangent ∞ (T% W) := by
    rintro _ (rfl | rfl)
    · exact contMDiff_liftVectorFieldOn U hX
    · exact contMDiff_liftVectorFieldOn U hY
  have hflow := Manifold.flowOrbit_eq_connectedComponent hsmooth hgen q
  have hspan : ∀ p : ↥U,
      Submodule.span ℝ {v | ∃ W ∈ ({liftVectorFieldOn U X, liftVectorFieldOn U Y} :
        Set (Π p : ↥U, TangentSpace 𝓘(ℝ, Fin n → E) p)), W p = v} =
        liftDistributionOn U {X, Y} p := by
    intro p; congr 1; ext v
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨W, hW | hW, rfl⟩
      · exact ⟨X, Or.inl rfl, by rw [hW]⟩
      · exact ⟨Y, Or.inr rfl, by rw [hW]⟩
    · rintro ⟨Z, hZ | hZ, rfl⟩
      · exact ⟨liftVectorFieldOn U X, Or.inl rfl, by rw [hZ]⟩
      · exact ⟨liftVectorFieldOn U Y, Or.inr rfl, by rw [hZ]⟩
  refine ⟨hflow, ?_⟩
  rw [Manifold.horizontalOrbit_eq_flowOrbit_of_span hsmooth hspan hgen q, hflow]

end Helpers

section DimensionOne

/-- One-dimensional monomial vector field `X_α(x) = x^α ∂` on `ℝ`. -/
def vfOneMonomial (α : ℕ) : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ x ^ α

/-- Pointwise evaluation of `vfOneMonomial`. -/
@[simp]
lemma vfOneMonomial_apply (α : ℕ) (x : ℝ) : vfOneMonomial α x = x ^ α := rfl

/-- Constant vector field `X_0(x) = ∂` on `ℝ`. -/
def vfOneX₀ : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := vfOneMonomial 0

/-- Definitional unfolding of `vfOneX₀`. -/
lemma vfOneX₀_def : vfOneX₀ = vfOneMonomial 0 := rfl

/-- Pointwise evaluation of `vfOneX₀`. -/
@[simp]
lemma vfOneX₀_apply (x : ℝ) : vfOneX₀ x = 1 := pow_zero x

/-- Cubic monomial vector field `X_3(x) = x^3 ∂` on `ℝ`. -/
def vfOneX₃ : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := vfOneMonomial 3

/-- Definitional unfolding of `vfOneX₃`. -/
lemma vfOneX₃_def : vfOneX₃ = vfOneMonomial 3 := rfl

/-- Pointwise evaluation of `vfOneX₃`. -/
@[simp]
lemma vfOneX₃_apply (x : ℝ) : vfOneX₃ x = x ^ 3 := rfl

/-- Every monomial vector field `X_α(x) = x^α ∂` on `ℝ` is globally smooth (`C^∞`). -/
lemma contMDiff_vfOneMonomial (α : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% (vfOneMonomial α)) :=
  (contMDiff_vectorSpace_iff_contDiff (V := vfOneMonomial α)).mpr (contDiff_id.pow α)

/-- Lie bracket of two differentiable 1D vector fields `X, Y` on `ℝ` equals `X Y' - Y X'`. -/
private lemma mlieBracket_real_of_hasDerivAt {X Y X' Y' : ℝ → ℝ}
    (hX : ∀ x, HasDerivAt X (X' x) x) (hY : ∀ x, HasDerivAt Y (Y' x) x) (x : ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ)
      (show Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t from X)
      (show Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t from Y) x = X x * Y' x - Y x * X' x := by
  rw [VectorField.mlieBracket_eq_lieBracket]
  change fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) = _
  rw [(hY x).hasFDerivAt.fderiv, (hX x).hasFDerivAt.fderiv]
  simp

/-- Exact 1D monomial Lie bracket identity `[X_α, X_β] = (β - α) X_{α + β - 1}`. -/
theorem mlieBracket_vfOneMonomial (α β : ℕ) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ) (vfOneMonomial α) (vfOneMonomial β) =
      ((β : ℝ) - (α : ℝ)) • vfOneMonomial (α + β - 1) := by
  funext x
  exact (mlieBracket_real_of_hasDerivAt (fun t ↦ hasDerivAt_pow α t)
    (fun t ↦ hasDerivAt_pow β t) x).trans (pow_bracket_alg α β x)

/-- Every monomial vector field `X_α(x) = x^α ∂` lies in the Lie bracket closure of
`{X_0, X_3} = {∂, x^3 ∂}`. -/
theorem inBracketClosure_vfOneMonomial (α : ℕ) :
    Manifold.InBracketClosure 𝓘(ℝ, ℝ) {vfOneX₀, vfOneX₃} (vfOneMonomial α) := by
  let ℱ : Set (Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x) := {vfOneX₀, vfOneX₃}
  have h0 : Manifold.InBracketClosure 𝓘(ℝ, ℝ) ℱ (vfOneMonomial 0) := .of_mem (mem_insert _ _)
  have h3 : Manifold.InBracketClosure 𝓘(ℝ, ℝ) ℱ (vfOneMonomial 3) :=
    .of_mem (mem_insert_of_mem _ (mem_singleton _))
  have h2 : Manifold.InBracketClosure 𝓘(ℝ, ℝ) ℱ (vfOneMonomial 2) := by
    convert (h0.bracket h3).smul (1 / 3 : ℝ) using 1
    rw [mlieBracket_vfOneMonomial, smul_smul]; norm_num
  have h1 : Manifold.InBracketClosure 𝓘(ℝ, ℝ) ℱ (vfOneMonomial 1) := by
    convert (h0.bracket h2).smul (1 / 2 : ℝ) using 1
    rw [mlieBracket_vfOneMonomial, smul_smul]; norm_num
  match α with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | k + 4 =>
    have ih := inBracketClosure_vfOneMonomial (k + 3)
    have hne : (((k + 3 : ℕ) : ℝ) - (2 : ℕ)) ≠ 0 := by push_cast; linarith
    convert (h2.bracket ih).smul ((((k + 3 : ℕ) : ℝ) - (2 : ℕ))⁻¹) using 1
    rw [mlieBracket_vfOneMonomial, smul_smul, inv_mul_cancel₀ hne, one_smul]
    congr 1; omega

/-- Vandermonde spanning criterion on any open submanifold `U ⊆ LandmarkManifold n ℝ`: if every
power `g(x)^α ∂` of an injective `g : ℝ → ℝ` lies in the bracket closure of a smooth pair
`{X, Y}`, then `{ℓ X, ℓ Y}` is bracket-generating on `U`. -/
private lemma isBracketGeneratingFamily_dimOne_of_vandermonde {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (hU : U ≤ LandmarkManifold n ℝ)
    {X Y : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x}
    (hX : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% Y))
    {g : ℝ → ℝ} (hg : Function.Injective g)
    (hpow : ∀ α : ℕ, Manifold.InBracketClosure 𝓘(ℝ, ℝ) {X, Y}
      (fun x : ℝ ↦ (g x ^ α : TangentSpace 𝓘(ℝ, ℝ) x))) :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → ℝ)
      {liftVectorFieldOn U X, liftVectorFieldOn U Y} := by
  let G (α : ℕ) : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ g x ^ α
  have hℱ : ∀ Z ∈ ({X, Y} : Set (Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x)),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% Z) := by
    rintro _ (rfl | rfl) <;> assumption
  have hlifted (α : ℕ) : Manifold.InBracketClosure 𝓘(ℝ, Fin n → ℝ)
      {liftVectorFieldOn U X, liftVectorFieldOn U Y} (liftVectorFieldOn U (G α)) := by
    have hmem := inBracketClosure_liftVectorFieldOn U hℱ (hpow α)
    rwa [Set.image_pair] at hmem
  intro p; rw [eq_top_iff]; intro v _
  let v0 : Fin n → ℝ := v
  let w : Fin n → ℝ := fun i ↦ g (p.1 i)
  have hdet : (Matrix.vandermonde w).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr
      (hg.comp (PaperLib.Sym.mem_orderedConfigSet.mp (hU p.2)))
  let c : Fin n → ℝ := (Matrix.vandermonde w)⁻¹ *ᵥ v0
  have hVc : Matrix.vandermonde w *ᵥ c = v0 := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  let f (j : Fin n) : Fin n → ℝ := liftVectorFieldOn U (G (j : ℕ)) p
  have hv_eq : v = ∑ j : Fin n, c j • liftVectorFieldOn U (G (j : ℕ)) p := by
    change v0 = ∑ j : Fin n, c j • f j
    funext i; rw [← hVc, Finset.sum_apply]
    change ∑ j : Fin n, w i ^ (j : ℕ) * c j = ∑ j : Fin n, c j * g (p.1 i) ^ (j : ℕ)
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring
  rw [hv_eq]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hlifted (j : ℕ), rfl⟩)

/-- The lifted pair `{ℓ X_0, ℓ X_3}` is bracket-generating on `LandmarkManifold n ℝ`. -/
theorem isBracketGeneratingFamily_dimOne (n : ℕ) :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → ℝ)
      {liftVectorField n vfOneX₀, liftVectorField n vfOneX₃} :=
  isBracketGeneratingFamily_dimOne_of_vandermonde (LandmarkManifold n ℝ) le_rfl
    (contMDiff_vfOneMonomial 0) (contMDiff_vfOneMonomial 3) Function.injective_id
    inBracketClosure_vfOneMonomial

/-- The lifted pair `{ℓ X_0, ℓ X_3}` is bracket-generating on `orderedLandmarkManifold n`. -/
theorem isBracketGeneratingFamily_dimOne_ordered (n : ℕ) :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → ℝ)
      {liftVectorFieldOn (orderedLandmarkManifold n) vfOneX₀,
       liftVectorFieldOn (orderedLandmarkManifold n) vfOneX₃} :=
  isBracketGeneratingFamily_dimOne_of_vandermonde (orderedLandmarkManifold n)
    (orderedLandmarkManifold_le n) (contMDiff_vfOneMonomial 0) (contMDiff_vfOneMonomial 3)
    Function.injective_id inBracketClosure_vfOneMonomial

/-- **Horizontal Controllability on `LM_<` (`d = 1`)**:
On `orderedLandmarkManifold n`, the horizontal orbit of `span {ℓ ∂, ℓ (x^3 ∂)}` is the entire
chamber, independent of `n`. -/
theorem controllability_dimOne_ordered (n : ℕ) (q : ↥(orderedLandmarkManifold n)) :
    Manifold.horizontalOrbit 𝓘(ℝ, Fin n → ℝ)
      (liftDistributionOn (orderedLandmarkManifold n) {vfOneX₀, vfOneX₃}) q = Set.univ := by
  have : ConnectedSpace ↥(orderedLandmarkManifold n) := connectedSpace_orderedLandmarkManifold n
  exact (lift_orbits_eq_connectedComponent (orderedLandmarkManifold n)
    (contMDiff_vfOneMonomial 0) (contMDiff_vfOneMonomial 3)
    (isBracketGeneratingFamily_dimOne_ordered n) q).2.trans
    (PreconnectedSpace.connectedComponent_eq_univ q)

/-- **Flow-Orbit Accessibility on `LM_<` (`d = 1`)**:
On `orderedLandmarkManifold n`, the flow orbit of `{ℓ ∂, ℓ (x^3 ∂)}` is the entire chamber,
independent of `n`. -/
theorem flowOrbit_dimOne_ordered (n : ℕ) (q : ↥(orderedLandmarkManifold n)) :
    Manifold.flowOrbit 𝓘(ℝ, Fin n → ℝ)
      {liftVectorFieldOn (orderedLandmarkManifold n) vfOneX₀,
       liftVectorFieldOn (orderedLandmarkManifold n) vfOneX₃} q = Set.univ := by
  have : ConnectedSpace ↥(orderedLandmarkManifold n) := connectedSpace_orderedLandmarkManifold n
  exact (lift_orbits_eq_connectedComponent (orderedLandmarkManifold n)
    (contMDiff_vfOneMonomial 0) (contMDiff_vfOneMonomial 3)
    (isBracketGeneratingFamily_dimOne_ordered n) q).1.trans
    (PreconnectedSpace.connectedComponent_eq_univ q)

/-- **Componentwise 1D Controllability**:
Any two configurations in `LandmarkManifold n ℝ` with the same relative order belong to the same
horizontal orbit and the same flow orbit of `{ℓ ∂, ℓ (x^3 ∂)}`. -/
theorem controllability_dimOne_sameRelativeOrder {n : ℕ} {x y : ↥(LandmarkManifold n ℝ)}
    (hord : SameRelativeOrder x.1 y.1) :
    y ∈ Manifold.horizontalOrbit 𝓘(ℝ, Fin n → ℝ)
      (liftDistribution n {vfOneX₀, vfOneX₃}) x ∧
    y ∈ Manifold.flowOrbit 𝓘(ℝ, Fin n → ℝ)
      {liftVectorField n vfOneX₀, liftVectorField n vfOneX₃} x := by
  obtain ⟨hflow, hhor⟩ := lift_orbits_eq_connectedComponent (LandmarkManifold n ℝ)
    (contMDiff_vfOneMonomial 0) (contMDiff_vfOneMonomial 3) (isBracketGeneratingFamily_dimOne n) x
  have hmem : y ∈ connectedComponent x := mem_connectedComponent_landmarkManifold_real_iff.mpr hord
  exact ⟨hhor.symm ▸ hmem, hflow.symm ▸ hmem⟩

/-- **Simultaneous 1D Alternating-Flow Steering**:
Any two injective `n`-tuples `x, y : Fin n → ℝ` with the same relative order are steered
simultaneously by a valid nonempty alternating composition of flows of `∂` and `x^3 ∂`. -/
theorem alternatingFlow_dimOne_sameRelativeOrder {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hord : SameRelativeOrder x y) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin n,
      PaperAlternatingFlowValid 𝓘(ℝ, ℝ) vfOneX₀ vfOneX₃ s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, ℝ) vfOneX₀ vfOneX₃ s t (x i) = y i := by
  let px : ↥(LandmarkManifold n ℝ) := ⟨x, mem_landmarkManifold.mpr hx⟩
  let py : ↥(LandmarkManifold n ℝ) := ⟨y, mem_landmarkManifold.mpr hy⟩
  have hreach : Manifold.FlowReachable 𝓘(ℝ, Fin n → ℝ)
      {liftVectorFieldOn (LandmarkManifold n ℝ) vfOneX₀,
       liftVectorFieldOn (LandmarkManifold n ℝ) vfOneX₃} px py :=
    (controllability_dimOne_sameRelativeOrder (x := px) (y := py) hord).2
  exact exists_paperAlternatingFlow_of_flowReachable (LandmarkManifold n ℝ)
    ((contMDiff_vfOneMonomial 0).of_le (by simp))
    ((contMDiff_vfOneMonomial 3).of_le (by simp)) hreach

/-- Bounded hyperbolic-tangent vector field `Y(x) = tanh(x) ∂` on `ℝ`. -/
def vfOneTanh : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ Real.tanh x

/-- Pointwise evaluation of `vfOneTanh`. -/
@[simp]
lemma vfOneTanh_apply (x : ℝ) : vfOneTanh x = Real.tanh x := rfl

/-- Uniform boundedness of `vfOneTanh`: `|tanh(x)| < 1` at every `x : ℝ`. -/
lemma abs_vfOneTanh_lt_one (x : ℝ) : |tangentSpaceCastModel 𝓘(ℝ, ℝ) x (vfOneTanh x)| < 1 := by
  have hsq : Real.tanh x ^ 2 < 1 := by
    have hpos : 0 < 1 / Real.cosh x ^ 2 := by positivity
    linarith [Real.one_sub_tanh_sq x]
  change |Real.tanh x| < 1
  have habs : |Real.tanh x| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (Real.tanh x)]

/-- Smoothness (`C^∞`) of `vfOneTanh`. -/
lemma contMDiff_vfOneTanh : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% vfOneTanh) :=
  (contMDiff_vectorSpace_iff_contDiff (V := vfOneTanh)).mpr Real.contDiff_tanh

/-- Power vector field `tanh(x)^α ∂` on `ℝ`. -/
private def vfOneTanhPow (α : ℕ) : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ Real.tanh x ^ α

/-- Lie bracket `[∂, tanh(x)^{k + 1} ∂] = (k + 1) (tanh(x)^k - tanh(x)^{k + 2}) ∂`. -/
private lemma mlieBracket_vfOneX₀_tanhPow (k : ℕ) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ) vfOneX₀ (vfOneTanhPow (k + 1)) =
      ((k + 1 : ℕ) : ℝ) • (vfOneTanhPow k - vfOneTanhPow (k + 2)) := by
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.tanh y ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * Real.tanh t ^ k * (1 / Real.cosh t ^ 2)) t := by
    simpa [Function.comp_def, Nat.add_sub_cancel] using
      (hasDerivAt_pow (k + 1) (Real.tanh t)).comp t (Real.hasDerivAt_tanh t)
  funext x
  have hbr := mlieBracket_real_of_hasDerivAt (X := fun _ ↦ (1 : ℝ))
    (fun t ↦ hasDerivAt_const t (1 : ℝ)) hd x
  have h1 : vfOneX₀ = fun t : ℝ ↦ ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) := funext fun t ↦ pow_zero t
  rw [h1]
  refine hbr.trans ?_
  change 1 * (((k + 1 : ℕ) : ℝ) * Real.tanh x ^ k * (1 / Real.cosh x ^ 2)) -
      Real.tanh x ^ (k + 1) * 0 =
    ((k + 1 : ℕ) : ℝ) * (Real.tanh x ^ k - Real.tanh x ^ (k + 2))
  rw [← Real.one_sub_tanh_sq x]; ring

/-- Every power `tanh(x)^α ∂` lies in the Lie bracket closure of `{∂, tanh(x) ∂}`. -/
private lemma inBracketClosure_tanhPow (α : ℕ) :
    Manifold.InBracketClosure 𝓘(ℝ, ℝ) {vfOneX₀, vfOneTanh} (vfOneTanhPow α) := by
  match α with
  | 0 =>
    have heq : vfOneTanhPow 0 = vfOneX₀ := funext fun x ↦ pow_zero (Real.tanh x)
    rw [heq]; exact .of_mem (mem_insert _ _)
  | 1 =>
    have heq : vfOneTanhPow 1 = vfOneTanh := funext fun x ↦ pow_one (Real.tanh x)
    rw [heq]; exact .of_mem (mem_insert_of_mem _ (mem_singleton _))
  | k + 2 =>
    have h0 : Manifold.InBracketClosure 𝓘(ℝ, ℝ) {vfOneX₀, vfOneTanh} vfOneX₀ :=
      .of_mem (mem_insert _ _)
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    convert (inBracketClosure_tanhPow k).sub
      ((h0.bracket (inBracketClosure_tanhPow (k + 1))).smul (((k + 1 : ℕ) : ℝ))⁻¹) using 1
    rw [mlieBracket_vfOneX₀_tanhPow k, smul_smul, inv_mul_cancel₀ hne, one_smul]
    funext x
    change Real.tanh x ^ (k + 2) = Real.tanh x ^ k - (Real.tanh x ^ k - Real.tanh x ^ (k + 2))
    ring

/-- **Bounded 1D Generators (Bracket Generation)**: The lifted pair `{ℓ ∂, ℓ (tanh(x) ∂)}` is
bracket-generating on `orderedLandmarkManifold n`. -/
theorem isBracketGeneratingFamily_dimOne_tanh_ordered (n : ℕ) :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → ℝ)
      {liftVectorFieldOn (orderedLandmarkManifold n) vfOneX₀,
       liftVectorFieldOn (orderedLandmarkManifold n) vfOneTanh} :=
  isBracketGeneratingFamily_dimOne_of_vandermonde (orderedLandmarkManifold n)
    (orderedLandmarkManifold_le n) (contMDiff_vfOneMonomial 0) contMDiff_vfOneTanh
    Real.tanh_strictMono.injective inBracketClosure_tanhPow

/-- **Bounded 1D Generators (Controllability)**: Complete horizontal controllability on
`orderedLandmarkManifold n` holds for the uniformly bounded generator pair `{∂, tanh(x) ∂}`. -/
theorem controllability_dimOne_tanh_ordered (n : ℕ) (q : ↥(orderedLandmarkManifold n)) :
    Manifold.horizontalOrbit 𝓘(ℝ, Fin n → ℝ)
      (liftDistributionOn (orderedLandmarkManifold n) {vfOneX₀, vfOneTanh}) q = Set.univ := by
  have : ConnectedSpace ↥(orderedLandmarkManifold n) := connectedSpace_orderedLandmarkManifold n
  exact (lift_orbits_eq_connectedComponent (orderedLandmarkManifold n)
    (contMDiff_vfOneMonomial 0) contMDiff_vfOneTanh
    (isBracketGeneratingFamily_dimOne_tanh_ordered n) q).2.trans
    (PreconnectedSpace.connectedComponent_eq_univ q)

end DimensionOne

section DimensionTwo

/-- Canonical real-linear homeomorphism `EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ` identifying
`(x, y)` with `x + i y`. -/
def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ where
  toFun p := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' p q := by
    change ((p 0 + q 0 : ℝ) : ℂ) + ((p 1 + q 1 : ℝ) : ℂ) * Complex.I = _
    push_cast; ring
  map_smul' c p := by
    change ((c * p 0 : ℝ) : ℂ) + ((c * p 1 : ℝ) : ℂ) * Complex.I =
      c • ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)
    rw [Complex.real_smul]; push_cast; ring
  left_inv p := by apply PiLp.ext; intro i; fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun :=
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
      ((Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mul continuous_const)
  continuous_invFun := by
    have hpi : Continuous (fun z : ℂ ↦ (![z.re, z.im] : Fin 2 → ℝ)) := by
      refine continuous_pi fun i ↦ ?_; fin_cases i
      · exact Complex.continuous_re
      · exact Complex.continuous_im
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

/-- Evaluation of `planeToComplex`. -/
@[simp]
lemma planeToComplex_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := rfl

/-- Real part of `planeToComplex p` is `p 0`. -/
lemma planeToComplex_re (p : EuclideanSpace ℝ (Fin 2)) : (planeToComplex p).re = p 0 := by simp

/-- Imaginary part of `planeToComplex p` is `p 1`. -/
lemma planeToComplex_im (p : EuclideanSpace ℝ (Fin 2)) : (planeToComplex p).im = p 1 := by simp

/-- Zero-th coordinate of `planeToComplex.symm z` is `z.re`. -/
@[simp]
lemma planeToComplex_symm_apply_zero (z : ℂ) : planeToComplex.symm z 0 = z.re := rfl

/-- First coordinate of `planeToComplex.symm z` is `z.im`. -/
@[simp]
lemma planeToComplex_symm_apply_one (z : ℂ) : planeToComplex.symm z 1 = z.im := rfl

/-- Real-linear isomorphism `\scrF : Γ(T ℝ²) ≃ₗ[ℝ] (ℂ → ℂ)` sending
`f^x ∂_x + f^y ∂_y` to `(f^x + i f^y) ∂`, with inverse `(Re f^z) ∂_x + (Im f^z) ∂_y`. -/
def scrF :
    (Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) ≃ₗ[ℝ]
      (ℂ → ℂ) where
  toFun X z := planeToComplex (X (planeToComplex.symm z))
  invFun f p := planeToComplex.symm (f (planeToComplex p))
  map_add' X Y := funext fun z ↦ map_add planeToComplex _ _
  map_smul' c X := funext fun z ↦ map_smul planeToComplex c _
  left_inv X := funext fun p ↦ by
    dsimp only
    rw [planeToComplex.symm_apply_apply]
    exact planeToComplex.symm_apply_apply (X p)
  right_inv f := funext fun z ↦ by
    dsimp only
    rw [planeToComplex.apply_symm_apply, planeToComplex.apply_symm_apply]

/-- Pointwise evaluation of `scrF`. -/
@[simp]
lemma scrF_apply
    (X : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (z : ℂ) :
    scrF X z = planeToComplex (X (planeToComplex.symm z)) := rfl

/-- Pointwise evaluation of `scrF.symm`. -/
@[simp]
lemma scrF_symm_apply (f : ℂ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    scrF.symm f p = planeToComplex.symm (f (planeToComplex p)) := rfl

/-- Holomorphic Lie bracket `[f ∂, g ∂] = (f g' - g f') ∂` on `ℂ → ℂ`. -/
def holoBracket (f g : ℂ → ℂ) : ℂ → ℂ := fun z ↦ f z * deriv g z - g z * deriv f z

/-- Pointwise evaluation of `holoBracket`. -/
@[simp]
lemma holoBracket_apply (f g : ℂ → ℂ) (z : ℂ) :
    holoBracket f g z = f z * deriv g z - g z * deriv f z := rfl

/-- **Holomorphic Lie-Bracket Compatibility**:
If `X` and `Y` are real vector fields on `ℝ²` whose complexifications `scrF X` and `scrF Y` are
holomorphic (`Differentiable ℂ`), then `[scrF X, scrF Y] = scrF [X, Y]`. -/
theorem scrF_mlieBracket
    {X Y : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (hX : Differentiable ℂ (scrF X)) (hY : Differentiable ℂ (scrF Y)) :
    holoBracket (scrF X) (scrF Y) =
      scrF (VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X Y) := by
  have hfd (Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hZ : Differentiable ℂ (scrF Z)) (p v : EuclideanSpace ℝ (Fin 2)) :
      planeToComplex (fderiv ℝ Z p v) =
        planeToComplex v * deriv (scrF Z) (planeToComplex p) := by
    have hZc := (hZ (planeToComplex p)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hcomp := planeToComplex.symm.hasFDerivAt.comp p (hZc.comp p planeToComplex.hasFDerivAt)
    have hZeq : (⇑planeToComplex.symm ∘ scrF Z ∘ ⇑planeToComplex) = Z := funext fun q ↦ by
      change planeToComplex.symm (planeToComplex (Z (planeToComplex.symm (planeToComplex q)))) = Z q
      rw [planeToComplex.symm_apply_apply, planeToComplex.symm_apply_apply]
    rw [hZeq] at hcomp
    rw [hcomp.fderiv]
    change planeToComplex
      (planeToComplex.symm (planeToComplex v • deriv (scrF Z) (planeToComplex p))) = _
    rw [planeToComplex.apply_symm_apply, smul_eq_mul]
  let X' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := X
  let Y' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Y
  funext z
  rw [holoBracket_apply, scrF_apply, VectorField.mlieBracket_eq_lieBracket]
  change scrF X z * deriv (scrF Y) z - scrF Y z * deriv (scrF X) z =
    planeToComplex (fderiv ℝ Y' (planeToComplex.symm z) (X' (planeToComplex.symm z)) -
      fderiv ℝ X' (planeToComplex.symm z) (Y' (planeToComplex.symm z)))
  rw [map_sub, hfd Y' hY, hfd X' hX, planeToComplex.apply_symm_apply]
  rfl

/-- Transporting `holoBracket` back through `scrF.symm` gives the manifold Lie bracket. -/
private lemma mlieBracket_scrF_symm {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (scrF.symm f) (scrF.symm g) =
      scrF.symm (holoBracket f g) := by
  apply scrF.injective; rw [scrF.apply_symm_apply]
  have hf' : Differentiable ℂ (scrF (scrF.symm f)) := by rwa [scrF.apply_symm_apply]
  have hg' : Differentiable ℂ (scrF (scrF.symm g)) := by rwa [scrF.apply_symm_apply]
  have h := (scrF_mlieBracket hf' hg').symm
  rwa [scrF.apply_symm_apply, scrF.apply_symm_apply] at h

/-- Holomorphic monomial vector field `X_{0, α} = \scrF^{-1}(z^α ∂)` on `ℝ²`. -/
def vfTwoX0 (α : ℕ) :
    Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  scrF.symm (fun z ↦ z ^ α)

/-- Definitional unfolding of `vfTwoX0`. -/
lemma vfTwoX0_def (α : ℕ) : vfTwoX0 α = scrF.symm (fun z ↦ z ^ α) := rfl

/-- Holomorphic imaginary monomial vector field `X_{1, α} = \scrF^{-1}(i z^α ∂)` on `ℝ²`. -/
def vfTwoX1 (α : ℕ) :
    Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  scrF.symm (fun z ↦ Complex.I * z ^ α)

/-- Definitional unfolding of `vfTwoX1`. -/
lemma vfTwoX1_def (α : ℕ) : vfTwoX1 α = scrF.symm (fun z ↦ Complex.I * z ^ α) := rfl

/-- Smoothness (`C^∞`) of `vfTwoX0 α`. -/
lemma contMDiff_vfTwoX0 (α : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (T% (vfTwoX0 α)) := by
  rw [contMDiff_vectorSpace_iff_contDiff]
  have hc : ContDiff ℝ ∞ (fun z : ℂ ↦ z ^ α) :=
    ((contDiff_id (𝕜 := ℂ)).pow α).restrict_scalars ℝ
  exact planeToComplex.symm.contDiff.comp (hc.comp planeToComplex.contDiff)

/-- Smoothness (`C^∞`) of `vfTwoX1 α`. -/
lemma contMDiff_vfTwoX1 (α : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (T% (vfTwoX1 α)) := by
  rw [contMDiff_vectorSpace_iff_contDiff]
  have hc : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.I * z ^ α) :=
    (contDiff_const.mul ((contDiff_id (𝕜 := ℂ)).pow α)).restrict_scalars ℝ
  exact planeToComplex.symm.contDiff.comp (hc.comp planeToComplex.contDiff)

/-- Polynomial representation of `X_{0,0} = ∂_x` on `ℝ²`. -/
def polyTwoX00 : Fin 2 → MvPolynomial (Fin 2) ℝ := ![1, 0]

/-- Definitional unfolding of `polyTwoX00`. -/
lemma polyTwoX00_def : polyTwoX00 = ![1, 0] := rfl

/-- Coordinate evaluation of `polyTwoX00`. -/
@[simp]
lemma polyTwoX00_apply (k : Fin 2) : polyTwoX00 k = if k = 0 then 1 else 0 := by
  fin_cases k <;> rfl

/-- Polynomial representation of `X_{1,3} = -y(3x^2 - y^2) ∂_x + x(x^2 - 3y^2) ∂_y` on `ℝ²`. -/
def polyTwoX13 : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![-MvPolynomial.X 1 * (3 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2),
    MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 - 3 * MvPolynomial.X 1 ^ 2)]

/-- `vfTwoX0 0` coincides with the constant polynomial vector field `evalPolyVF 2 polyTwoX00`. -/
theorem vfTwoX0_zero_eq_evalPolyVF : vfTwoX0 0 = evalPolyVF 2 polyTwoX00 := by
  funext p; apply PiLp.ext; intro k; fin_cases k <;> simp [vfTwoX0, polyTwoX00]

/-- `vfTwoX1 3` coincides with the cubic polynomial vector field `evalPolyVF 2 polyTwoX13`. -/
theorem vfTwoX1_three_eq_evalPolyVF : vfTwoX1 3 = evalPolyVF 2 polyTwoX13 := by
  funext p; apply PiLp.ext; intro k; fin_cases k
  · change (Complex.I * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) ^ 3).re =
      MvPolynomial.eval (fun r ↦ p r) (polyTwoX13 0)
    simp [polyTwoX13, pow_succ]; ring
  · change (Complex.I * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) ^ 3).im =
      MvPolynomial.eval (fun r ↦ p r) (polyTwoX13 1)
    simp [polyTwoX13, pow_succ]; ring

/-- Every component of `polyTwoX13` is a homogeneous polynomial of degree `3`. -/
theorem isHomogeneous_polyTwoX13 (k : Fin 2) : (polyTwoX13 k).IsHomogeneous 3 := by
  have h3 : (3 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 3 := (map_ofNat MvPolynomial.C 3).symm
  fin_cases k
  · dsimp only [polyTwoX13, Matrix.cons_val_zero]; rw [h3]
    exact (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).neg.mul
      (((MvPolynomial.isHomogeneous_X_pow 0 2).C_mul 3).sub
        (MvPolynomial.isHomogeneous_X_pow 1 2))
  · dsimp only [polyTwoX13, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [h3]
    exact (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).mul
      ((MvPolynomial.isHomogeneous_X_pow 0 2).sub
        ((MvPolynomial.isHomogeneous_X_pow 1 2).C_mul 3))

/-- Exact holomorphic bracket `[iz ∂, iz^3 ∂] = -2 z^3 ∂`. -/
theorem holoBracket_iz_iz3 :
    holoBracket (fun z ↦ Complex.I * z) (fun z ↦ Complex.I * z ^ 3) = fun z ↦ -2 * z ^ 3 := by
  funext z
  have hd1 : deriv (fun w : ℂ ↦ Complex.I * w) z = Complex.I := by simp
  have hd3 : deriv (fun w : ℂ ↦ Complex.I * w ^ 3) z = Complex.I * (3 * z ^ 2) := by simp
  rw [holoBracket_apply, hd1, hd3]
  calc
    Complex.I * z * (Complex.I * (3 * z ^ 2)) - Complex.I * z ^ 3 * Complex.I
      = (Complex.I * Complex.I) * (3 * z ^ 3 - z ^ 3) := by ring
    _ = -2 * z ^ 3 := by rw [Complex.I_mul_I]; ring

/-- Holomorphic monomial bracket `[z^α ∂, z^β ∂] = (β - α) z^{α + β - 1} ∂`. -/
private lemma holoBracket_pow_pow (α β : ℕ) :
    holoBracket (fun z : ℂ ↦ z ^ α) (fun z : ℂ ↦ z ^ β) =
      fun z ↦ (((β : ℝ) - (α : ℝ) : ℝ) : ℂ) * z ^ (α + β - 1) := by
  funext z
  rw [holoBracket_apply, (hasDerivAt_pow α z).deriv, (hasDerivAt_pow β z).deriv,
    pow_bracket_alg α β z]
  push_cast; rfl

/-- Holomorphic mixed bracket `[z^α ∂, i z^β ∂] = (β - α) (i z^{α + β - 1}) ∂`. -/
private lemma holoBracket_pow_I_pow (α β : ℕ) :
    holoBracket (fun z : ℂ ↦ z ^ α) (fun z : ℂ ↦ Complex.I * z ^ β) =
      fun z ↦ (((β : ℝ) - (α : ℝ) : ℝ) : ℂ) * (Complex.I * z ^ (α + β - 1)) := by
  funext z
  have hd : deriv (fun w : ℂ ↦ Complex.I * w ^ β) z = Complex.I * ((β : ℂ) * z ^ (β - 1)) :=
    ((hasDerivAt_pow β z).const_mul Complex.I).deriv
  rw [holoBracket_apply, (hasDerivAt_pow α z).deriv, hd]
  calc
    z ^ α * (Complex.I * ((β : ℂ) * z ^ (β - 1))) - Complex.I * z ^ β * ((α : ℂ) * z ^ (α - 1))
      = Complex.I * (z ^ α * ((β : ℂ) * z ^ (β - 1)) - z ^ β * ((α : ℂ) * z ^ (α - 1))) := by ring
    _ = Complex.I * (((β : ℂ) - (α : ℂ)) * z ^ (α + β - 1)) := by rw [pow_bracket_alg]
    _ = (((β : ℝ) - (α : ℝ) : ℝ) : ℂ) * (Complex.I * z ^ (α + β - 1)) := by push_cast; ring

/-- Real scalar multiplication commutes with `scrF.symm`. -/
private lemma scrF_symm_real_mul (c : ℝ) (f : ℂ → ℂ) :
    scrF.symm (fun z ↦ (c : ℂ) * f z) = c • scrF.symm f := by
  funext p
  change planeToComplex.symm ((c : ℂ) * f (planeToComplex p)) =
    c • planeToComplex.symm (f (planeToComplex p))
  rw [← Complex.real_smul, map_smul]

/-- Simultaneous bracket-closure of `vfTwoX0 α` and `vfTwoX1 α` for every `α : ℕ`. -/
private lemma inBracketClosure_vfTwo_pair (α : ℕ) :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      {vfTwoX0 0, vfTwoX1 3} (vfTwoX0 α) ∧
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      {vfTwoX0 0, vfTwoX1 3} (vfTwoX1 α) := by
  let ℱ : Set (Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
    {vfTwoX0 0, vfTwoX1 3}
  have hd0 (a : ℕ) : Differentiable ℂ (fun z : ℂ ↦ z ^ a) :=
    fun z ↦ (hasDerivAt_pow a z).differentiableAt
  have hd1 (a : ℕ) : Differentiable ℂ (fun z : ℂ ↦ Complex.I * z ^ a) :=
    fun z ↦ ((hasDerivAt_pow a z).const_mul Complex.I).differentiableAt
  have h00 : Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℱ (vfTwoX0 0) :=
    .of_mem (mem_insert _ _)
  have h13 : Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℱ (vfTwoX1 3) :=
    .of_mem (mem_insert_of_mem _ (mem_singleton _))
  have hbr00 (a b : ℕ) :
      VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (vfTwoX0 a) (vfTwoX0 b) =
        ((b : ℝ) - (a : ℝ)) • vfTwoX0 (a + b - 1) := by
    rw [vfTwoX0, vfTwoX0, mlieBracket_scrF_symm (hd0 a) (hd0 b), holoBracket_pow_pow,
      scrF_symm_real_mul]; rfl
  have hbr01 (a b : ℕ) :
      VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (vfTwoX0 a) (vfTwoX1 b) =
        ((b : ℝ) - (a : ℝ)) • vfTwoX1 (a + b - 1) := by
    rw [vfTwoX0, vfTwoX1, mlieBracket_scrF_symm (hd0 a) (hd1 b), holoBracket_pow_I_pow,
      scrF_symm_real_mul]; rfl
  have h12 : Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℱ (vfTwoX1 2) := by
    convert (h00.bracket h13).smul (1 / 3 : ℝ) using 1
    rw [hbr01 0 3, smul_smul]; norm_num
  have h11 : Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℱ (vfTwoX1 1) := by
    convert (h00.bracket h12).smul (1 / 2 : ℝ) using 1
    rw [hbr01 0 2, smul_smul]; norm_num
  have h10 : Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℱ (vfTwoX1 0) := by
    convert h00.bracket h11 using 1
    rw [hbr01 0 1]; norm_num
  have h02 : Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℱ (vfTwoX0 2) := by
    have hbr : VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (vfTwoX1 0) (vfTwoX1 3) =
        (-3 : ℝ) • vfTwoX0 2 := by
      rw [vfTwoX1, vfTwoX1, vfTwoX0, mlieBracket_scrF_symm (hd1 0) (hd1 3), ← scrF_symm_real_mul]
      congr 1; funext z
      have h0d : deriv (fun w : ℂ ↦ Complex.I * w ^ 0) z = 0 := by simp
      have h3d : deriv (fun w : ℂ ↦ Complex.I * w ^ 3) z = Complex.I * (3 * z ^ 2) := by simp
      rw [holoBracket_apply, h0d, h3d]
      calc
        Complex.I * z ^ 0 * (Complex.I * (3 * z ^ 2)) - Complex.I * z ^ 3 * 0
          = (Complex.I * Complex.I) * (3 * z ^ 2) := by ring
        _ = ((-3 : ℝ) : ℂ) * z ^ 2 := by rw [Complex.I_mul_I]; push_cast; ring
    convert (h10.bracket h13).smul (-1 / 3 : ℝ) using 1
    rw [hbr, smul_smul]; norm_num
  have h01 : Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℱ (vfTwoX0 1) := by
    convert (h00.bracket h02).smul (1 / 2 : ℝ) using 1
    rw [hbr00 0 2, smul_smul]; norm_num
  have h03 : Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℱ (vfTwoX0 3) := by
    have hbr : VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (vfTwoX1 1) (vfTwoX1 3) =
        (-2 : ℝ) • vfTwoX0 3 := by
      have hf1 : (fun z : ℂ ↦ Complex.I * z ^ 1) = fun z ↦ Complex.I * z := funext fun z ↦ by simp
      have h1d : Differentiable ℂ (fun z : ℂ ↦ Complex.I * z) := hf1 ▸ hd1 1
      rw [vfTwoX1, vfTwoX1, vfTwoX0, hf1, mlieBracket_scrF_symm h1d (hd1 3), holoBracket_iz_iz3,
        ← scrF_symm_real_mul]
      congr 1; funext z; push_cast; rfl
    convert (h11.bracket h13).smul (-1 / 2 : ℝ) using 1
    rw [hbr, smul_smul]; norm_num
  match α with
  | 0 => exact ⟨h00, h10⟩
  | 1 => exact ⟨h01, h11⟩
  | 2 => exact ⟨h02, h12⟩
  | 3 => exact ⟨h03, h13⟩
  | k + 4 =>
    obtain ⟨ih0, ih1⟩ := inBracketClosure_vfTwo_pair (k + 3)
    have hne : (((k + 3 : ℕ) : ℝ) - (2 : ℕ)) ≠ 0 := by push_cast; linarith
    refine ⟨?_, ?_⟩
    · convert (h02.bracket ih0).smul ((((k + 3 : ℕ) : ℝ) - (2 : ℕ))⁻¹) using 1
      rw [hbr00 2 (k + 3), smul_smul, inv_mul_cancel₀ hne, one_smul]; congr 1; omega
    · convert (h02.bracket ih1).smul ((((k + 3 : ℕ) : ℝ) - (2 : ℕ))⁻¹) using 1
      rw [hbr01 2 (k + 3), smul_smul, inv_mul_cancel₀ hne, one_smul]; congr 1; omega

/-- Every holomorphic monomial vector field `X_{0, α} = \scrF^{-1}(z^α ∂)` lies in the Lie bracket
closure of `{X_{0,0}, X_{1,3}}`. -/
theorem inBracketClosure_vfTwoX0 (α : ℕ) :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) {vfTwoX0 0, vfTwoX1 3} (vfTwoX0 α) :=
  (inBracketClosure_vfTwo_pair α).1

/-- Every holomorphic imaginary monomial vector field `X_{1, α} = \scrF^{-1}(i z^α ∂)` lies in the
Lie bracket closure of `{X_{0,0}, X_{1,3}}`. -/
theorem inBracketClosure_vfTwoX1 (α : ℕ) :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) {vfTwoX0 0, vfTwoX1 3} (vfTwoX1 α) :=
  (inBracketClosure_vfTwo_pair α).2

/-- Realification ring homomorphism `Mat_n(ℂ) →+* Mat_{2n}(ℝ)` sending each complex entry `a_{jk}`
to the `2 × 2` real block `[[Re a_{jk}, Im a_{jk}], [-Im a_{jk}, Re a_{jk}]]`. -/
def complexMatToRealBlock {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ where
  toFun A := Matrix.of fun p q ↦
    ![![(A p.1 q.1).re, (A p.1 q.1).im], ![-(A p.1 q.1).im, (A p.1 q.1).re]] p.2 q.2
  map_one' := by
    ext ⟨j, r⟩ ⟨k, s⟩
    simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hjk : j = k
    · subst hjk; fin_cases r <;> fin_cases s <;> simp
    · fin_cases r <;> fin_cases s <;> simp [hjk]
  map_mul' A B := by
    ext ⟨j, r⟩ ⟨l, t⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases r <;> fin_cases t
    · simp only [Fin.mk_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.re_sum,
        Complex.mul_re]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.im_sum, Complex.mul_im]
    · simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.im_sum, Complex.mul_im, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.re_sum,
        Complex.mul_re]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  map_zero' := by ext ⟨j, r⟩ ⟨k, s⟩; fin_cases r <;> fin_cases s <;> simp
  map_add' A B := by ext ⟨j, r⟩ ⟨k, s⟩; fin_cases r <;> fin_cases s <;> simp [add_comm]

/-- Entry evaluation of `complexMatToRealBlock`. -/
@[simp]
lemma complexMatToRealBlock_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n × Fin 2) :
    complexMatToRealBlock A p q =
      ![![(A p.1 q.1).re, (A p.1 q.1).im], ![-(A p.1 q.1).im, (A p.1 q.1).re]] p.2 q.2 := rfl

/-- The lifted pair `{ℓ X_{0,0}, ℓ X_{1,3}}` is bracket-generating on
`LandmarkManifold n (EuclideanSpace ℝ (Fin 2))`. -/
theorem isBracketGeneratingFamily_dimTwo (n : ℕ) :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 2))
      {liftVectorField n (vfTwoX0 0), liftVectorField n (vfTwoX1 3)} := by
  have hℱ : ∀ Z ∈ ({vfTwoX0 0, vfTwoX1 3} :
      Set (Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞ (T% Z) := by
    rintro _ (rfl | rfl)
    · exact contMDiff_vfTwoX0 0
    · exact contMDiff_vfTwoX1 3
  have hlifted0 (α : ℕ) : Manifold.InBracketClosure 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 2))
      {liftVectorField n (vfTwoX0 0), liftVectorField n (vfTwoX1 3)}
      (liftVectorField n (vfTwoX0 α)) := by
    have hmem := inBracketClosure_liftVectorFieldOn
      (LandmarkManifold n (EuclideanSpace ℝ (Fin 2))) hℱ (inBracketClosure_vfTwoX0 α)
    rwa [Set.image_pair] at hmem
  have hlifted1 (α : ℕ) : Manifold.InBracketClosure 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 2))
      {liftVectorField n (vfTwoX0 0), liftVectorField n (vfTwoX1 3)}
      (liftVectorField n (vfTwoX1 α)) := by
    have hmem := inBracketClosure_liftVectorFieldOn
      (LandmarkManifold n (EuclideanSpace ℝ (Fin 2))) hℱ (inBracketClosure_vfTwoX1 α)
    rwa [Set.image_pair] at hmem
  intro p; rw [eq_top_iff]; intro v _
  let v0 : Fin n → EuclideanSpace ℝ (Fin 2) := v
  let z : Fin n → ℂ := fun i ↦ planeToComplex (p.1 i)
  let W : Matrix (Fin n) (Fin n) ℂ := (Matrix.vandermonde z)ᵀ
  have hdet : W.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr
      (planeToComplex.injective.comp (landmarkManifold_injective p))
  have hMinvM : complexMatToRealBlock W⁻¹ * complexMatToRealBlock W = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hdet), map_one]
  let v' : Fin n × Fin 2 → ℝ := fun q ↦ v0 q.1 q.2
  let c : Fin n × Fin 2 → ℝ := v' ᵥ* complexMatToRealBlock W⁻¹
  have hcM : c ᵥ* complexMatToRealBlock W = v' := by
    dsimp only [c]; rw [Matrix.vecMul_vecMul, hMinvM, Matrix.vecMul_one]
  let f0 (α : Fin n) : Fin n → EuclideanSpace ℝ (Fin 2) := liftVectorField n (vfTwoX0 (α : ℕ)) p
  let f1 (α : Fin n) : Fin n → EuclideanSpace ℝ (Fin 2) := liftVectorField n (vfTwoX1 (α : ℕ)) p
  have hv_eq :
      v = ∑ α : Fin n,
        (c (α, 0) • liftVectorField n (vfTwoX0 (α : ℕ)) p +
         c (α, 1) • liftVectorField n (vfTwoX1 (α : ℕ)) p) := by
    change v0 = ∑ α : Fin n, (c (α, 0) • f0 α + c (α, 1) • f1 α)
    funext i; apply PiLp.ext; intro s
    have hcoord : v0 i s = (c ᵥ* complexMatToRealBlock W) (i, s) := (congrFun hcM (i, s)).symm
    rw [hcoord, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    change ∑ q : Fin n × Fin 2, c q * complexMatToRealBlock W q (i, s) =
      ∑ α : Fin n, (c (α, 0) * f0 α i s + c (α, 1) * f1 α i s)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fin.sum_univ_two]
    fin_cases s <;> simp [W, z, f0, f1, vfTwoX0, vfTwoX1]
  rw [hv_eq]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hlifted0 (α : ℕ), rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hlifted1 (α : ℕ), rfl⟩))

/-- **Horizontal Controllability in Dimension Two**:
On `LandmarkManifold n (EuclideanSpace ℝ (Fin 2))`, the horizontal orbit of
`span {ℓ X_{0,0}, ℓ X_{1,3}}` is the entire landmark manifold, independent of `n`. -/
theorem controllability_dimTwo (n : ℕ) (q : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin 2)))) :
    Manifold.horizontalOrbit 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 2))
      (liftDistribution n {vfTwoX0 0, vfTwoX1 3}) q = Set.univ := by
  have : ConnectedSpace ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin 2))) :=
    connectedSpace_landmarkManifold (by simp)
  exact (lift_orbits_eq_connectedComponent (LandmarkManifold n (EuclideanSpace ℝ (Fin 2)))
    (contMDiff_vfTwoX0 0) (contMDiff_vfTwoX1 3) (isBracketGeneratingFamily_dimTwo n) q).2.trans
    (PreconnectedSpace.connectedComponent_eq_univ q)

/-- **Flow-Orbit Accessibility in Dimension Two**:
On `LandmarkManifold n (EuclideanSpace ℝ (Fin 2))`, the flow orbit of `{ℓ X_{0,0}, ℓ X_{1,3}}` is
the entire landmark manifold, independent of `n`. -/
theorem flowOrbit_dimTwo (n : ℕ) (q : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin 2)))) :
    Manifold.flowOrbit 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 2))
      {liftVectorField n (vfTwoX0 0), liftVectorField n (vfTwoX1 3)} q = Set.univ := by
  have : ConnectedSpace ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin 2))) :=
    connectedSpace_landmarkManifold (by simp)
  exact (lift_orbits_eq_connectedComponent (LandmarkManifold n (EuclideanSpace ℝ (Fin 2)))
    (contMDiff_vfTwoX0 0) (contMDiff_vfTwoX1 3) (isBracketGeneratingFamily_dimTwo n) q).1.trans
    (PreconnectedSpace.connectedComponent_eq_univ q)

/-- **Simultaneous Alternating-Flow Steering in Dimension Two**:
Any two injective `n`-tuples `x, y : Fin n → EuclideanSpace ℝ (Fin 2)` are steered simultaneously
by a valid nonempty alternating composition of flows of `X_{0,0} = ∂_x` and
`X_{1,3} = -y(3x^2 - y^2) ∂_x + x(x^2 - 3y^2) ∂_y`. -/
theorem alternatingFlow_dimTwo {n : ℕ} {x y : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ s t : Fin l → ℝ, ∀ i : Fin n,
      PaperAlternatingFlowValid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (vfTwoX0 0) (vfTwoX1 3)
        s t (x i) ∧
      evalPaperAlternatingFlow 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (vfTwoX0 0) (vfTwoX1 3)
        s t (x i) = y i := by
  let px : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin 2))) := ⟨x, mem_landmarkManifold.mpr hx⟩
  let py : ↥(LandmarkManifold n (EuclideanSpace ℝ (Fin 2))) := ⟨y, mem_landmarkManifold.mpr hy⟩
  have hreach : Manifold.FlowReachable 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 2))
      {liftVectorFieldOn (LandmarkManifold n (EuclideanSpace ℝ (Fin 2))) (vfTwoX0 0),
       liftVectorFieldOn (LandmarkManifold n (EuclideanSpace ℝ (Fin 2))) (vfTwoX1 3)} px py := by
    rw [← Manifold.mem_flowOrbit]
    change py ∈ Manifold.flowOrbit 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 2))
      {liftVectorField n (vfTwoX0 0), liftVectorField n (vfTwoX1 3)} px
    rw [flowOrbit_dimTwo n px]
    exact mem_univ py
  exact exists_paperAlternatingFlow_of_flowReachable
    (LandmarkManifold n (EuclideanSpace ℝ (Fin 2)))
    ((contMDiff_vfTwoX0 0).of_le (by simp))
    ((contMDiff_vfTwoX1 3).of_le (by simp)) hreach

end DimensionTwo

end Papers.arxiv_2403_08090
