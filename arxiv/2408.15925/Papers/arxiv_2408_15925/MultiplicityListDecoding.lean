module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeyuan Chen, Zihan Zhang, "Explicit Folded
   Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds",
   arXiv:2408.15925 (v3), https://arxiv.org/abs/2408.15925v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.HasseWronskianChar
public import PaperLib.InformationTheory.Coding.AverageRadius
public import PaperLib.InformationTheory.Coding.ListRecovery
public import PaperLib.InformationTheory.Coding.MultiplicityCode
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_15925.AffineHypergraph
public import Papers.arxiv_2408_15925.LossBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Polynomial.Roots

/-!
# List-Decodability of Univariate Multiplicity Codes

This module formalizes Appendix A and Section 1.1 (`thm:main_mul`, `cor:main_mul`, and
`cor:exact_mult`) of Chen and Zhang (`arXiv:2408.15925v3`), establishing that univariate
multiplicity codes achieve the relaxed generalized Singleton bound and list-decoding capacity in
characteristic zero or when the degree bound `k` is at most the field characteristic (including
over prime fields `ZMod p` with `k ≤ p`).

## Main declarations

* `pro_hasse`, `clm_two_derivative_dvd`, `clm_two_derivative`: Hasse derivative identities and
  root-multiplicity transfer across derivatives.
* `lem_classical_wrons_ind`, `lem_classical_wrons_ind_zmod`: classical Hasse Wronskian criterion
  for linear independence of polynomials of degree `< k`.
* `multGeometricPolyOfSubspace`, `multGeometricPoly`, `lem_classical_geometric_poly`: geometric
  polynomials built from monic normalizations of Hasse Wronskians, basis invariance, and degree
  bounds.
* `thm_mult_lower_bound_root_dvd`, `thm_mult_lower_bound_root`: root multiplicity and degree lower
  bounds on `multGeometricPoly` from the multiplicity agreement hypergraph.
* `lem_mult_non_distinct`, `isAverageRadiusListDecodable_mult_of_char`, `thm_main_mul`,
  `thm_main_mul_repaired`, `cor_exact_mult`, `cor_main_mul`: relaxed generalized Singleton bound
  and capacity-achieving corollaries.
-/

namespace Papers.arxiv_2408_15925

public section

open InformationTheory Polynomial

/-! ### Properties of Hasse derivatives (`pro:hasse`, `clm:two_derivative`) -/

section HasseProperties

/-- Additivity of the `i`-th Hasse derivative (`pro:hasse`, item 1). -/
theorem hasseDeriv_add_eq {F : Type*} [CommRing F] (i : ℕ) (f g : F[X]) :
    hasseDeriv i (f + g) = hasseDeriv i f + hasseDeriv i g :=
  map_add (hasseDeriv i) f g

/-- Scalar homogeneity of the `i`-th Hasse derivative (`pro:hasse`, item 2). -/
theorem hasseDeriv_smul_eq {F : Type*} [CommRing F] (i : ℕ) (a : F) (f : F[X]) :
    hasseDeriv i (a • f) = a • hasseDeriv i f :=
  map_smul (hasseDeriv i) a f

/-- Iterated Hasse derivative composition formula (`pro:hasse`, item 3). -/
theorem hasseDeriv_iterated_eq {F : Type*} [CommRing F] (i j : ℕ) (f : F[X]) :
    hasseDeriv j (hasseDeriv i f) = (i + j).choose i • hasseDeriv (i + j) f := by
  have hcomp := DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R := F) j i) f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
  rw [hcomp, add_comm j i, Nat.choose_symm_add]

/-- Leibniz rule for Hasse derivatives in explicit range form (`pro:hasse`, item 4). -/
theorem hasseDeriv_mul_range_eq {F : Type*} [CommRing F] (i : ℕ) (f g : F[X]) :
    hasseDeriv i (f * g) =
      ∑ t ∈ Finset.range (i + 1), hasseDeriv t f * hasseDeriv (i - t) g := by
  rw [Polynomial.hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ hasseDeriv x f * hasseDeriv y g) i]

/-- Combined statement of the four basic Hasse derivative identities (`pro:hasse`). -/
theorem pro_hasse {F : Type*} [Field F] (i j : ℕ) (a : F) (f g : F[X]) :
    hasseDeriv i (f + g) = hasseDeriv i f + hasseDeriv i g ∧
      hasseDeriv i (a • f) = a • hasseDeriv i f ∧
      hasseDeriv j (hasseDeriv i f) = (i + j).choose i • hasseDeriv (i + j) f ∧
      hasseDeriv i (f * g) =
        ∑ t ∈ Finset.range (i + 1), hasseDeriv t f * hasseDeriv (i - t) g :=
  ⟨hasseDeriv_add_eq i f g, hasseDeriv_smul_eq i a f,
    hasseDeriv_iterated_eq i j f, hasseDeriv_mul_range_eq i f g⟩

/-- Divisibility form of `clm:two_derivative`: if the first `s` Hasse derivatives of `f` vanish
at `α`, then `(X - C α) ^ (s - j)` divides `hasseDeriv j f` for every `j`. -/
theorem clm_two_derivative_dvd {F : Type*} [Field F] {f : F[X]} {α : F} {s j : ℕ}
    (hf : ∀ i < s, (hasseDeriv i f).eval α = 0) :
    (X - C α) ^ (s - j) ∣ hasseDeriv j f :=
  pow_X_sub_C_dvd_hasseDeriv hf j

/-- Root-multiplicity form of `clm:two_derivative`: if `hasseDeriv j f ≠ 0` and the first `s`
Hasse derivatives of `f` vanish at `α`, then `α` is a root of `hasseDeriv j f` of multiplicity at
least `s - j` (in particular, `s - j` whenever `j < s`). -/
theorem clm_two_derivative {F : Type*} [Field F] {f : F[X]} {α : F} {s j : ℕ}
    (hjf : hasseDeriv j f ≠ 0) (hf : ∀ i < s, (hasseDeriv i f).eval α = 0) :
    s - j ≤ (hasseDeriv j f).rootMultiplicity α :=
  le_rootMultiplicity_hasseDeriv hjf hf

end HasseProperties

/-! ### Multiplicity agreement hypergraphs and Wronskian criterion (`lem:classical_wrons_ind`) -/

section AgreementAndWronskian

/-- Membership characterization for a hyperedge of the multiplicity geometric agreement
hypergraph (`def:mult_agr_graph`). -/
theorem mem_multAgreementEdge {ι F : Type*} [Field F] [DecidableEq F]
    {s k : ℕ} {α : ι → F} {y : ι → Fin s → F} {S : Finset (Polynomial.degreeLT F k)}
    {i : ι} {f : Polynomial.degreeLT F k} :
    f ∈ agreementEdge (multEvalLinearMap s α k) y S i ↔
      f ∈ S ∧ ∀ j : Fin s, (hasseDeriv (j : ℕ) f.1).eval (α i) = y i j := by
  rw [mem_agreementEdge, and_congr_right_iff]
  intro _
  simp only [funext_iff, multEvalLinearMap_apply]

/-- Differences of two polynomials in the same multiplicity agreement hyperedge have vanishing
first `s` Hasse derivatives at `α i`. -/
theorem eval_hasseDeriv_sub_eq_zero_of_mem_agreementEdge {ι F : Type*} [Field F] [DecidableEq F]
    {s k : ℕ} {α : ι → F} {y : ι → Fin s → F} {S : Finset (Polynomial.degreeLT F k)} {i : ι}
    {g g₀ : Polynomial.degreeLT F k}
    (hg : g ∈ agreementEdge (multEvalLinearMap s α k) y S i)
    (hg₀ : g₀ ∈ agreementEdge (multEvalLinearMap s α k) y S i) :
    ∀ m < s, (hasseDeriv m ((g - g₀ : Polynomial.degreeLT F k) : F[X])).eval (α i) = 0 := by
  intro m hm
  have h1 := (mem_multAgreementEdge.mp hg).2 ⟨m, hm⟩
  have h0 := (mem_multAgreementEdge.mp hg₀).2 ⟨m, hm⟩
  change (hasseDeriv m (g.1 - g₀.1)).eval (α i) = 0
  rw [map_sub, eval_sub, h1, h0, sub_self]

/-- Classical Hasse Wronskian criterion for linear independence (`lem:classical_wrons_ind`),
valid whenever `ringChar F = 0 ∨ k ≤ ringChar F`. -/
theorem lem_classical_wrons_ind {F : Type*} [Field F] {k m : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F) (g : Fin m → Polynomial.degreeLT F k) :
    LinearIndependent F (fun j ↦ (g j : F[X])) ↔
      Polynomial.hasseWronskian (fun j ↦ (g j : F[X])) ≠ 0 :=
  Polynomial.linearIndependent_iff_hasseWronskian_ne_zero_of_degreeLT hchar

/-- Prime-field `ZMod p` specialization of `lem_classical_wrons_ind` for `k ≤ p`. -/
theorem lem_classical_wrons_ind_zmod {p k m : ℕ} [Fact p.Prime] (hk : k ≤ p)
    (g : Fin m → Polynomial.degreeLT (ZMod p) k) :
    LinearIndependent (ZMod p) (fun j ↦ (g j : (ZMod p)[X])) ↔
      Polynomial.hasseWronskian (fun j ↦ (g j : (ZMod p)[X])) ≠ 0 :=
  Polynomial.linearIndependent_iff_hasseWronskian_ne_zero_zmod hk

end AgreementAndWronskian

/-! ### Geometric polynomials based on classical Wronskians (`lem:classical_geometric_poly`) -/

section GeometricPolynomial

private lemma finite_degreeLT (F : Type*) [Field F] (k : ℕ) :
    Module.Finite F (Polynomial.degreeLT F k) :=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv F k).toLinearMap
    (Polynomial.degreeLTEquiv F k).injective

/-- The geometric polynomial of a subspace `V ≤ Polynomial.degreeLT F k`, defined as the monic
normalization of the Hasse Wronskian of a basis of `V` (and `1` if degenerate). -/
noncomputable def multGeometricPolyOfSubspace {F : Type*} [Field F] {k : ℕ}
    (V : Submodule F (Polynomial.degreeLT F k)) : F[X] := by
  classical
  have : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT F k
  have : Module.Finite F V := inferInstance
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let w : F[X] := Polynomial.hasseWronskian fun j ↦ ((b j : Polynomial.degreeLT F k) : F[X])
  exact if w = 0 then 1 else C w.leadingCoeff⁻¹ * w

/-- The geometric polynomial of a finite subset `S ⊆ Polynomial.degreeLT F k`, defined via its
linear span `Submodule.span F (S : Set _)`. -/
noncomputable def multGeometricPoly {F : Type*} [Field F] {k : ℕ}
    (S : Finset (Polynomial.degreeLT F k)) : F[X] :=
  multGeometricPolyOfSubspace (Submodule.span F (S : Set (Polynomial.degreeLT F k)))

/-- Defining equation for `multGeometricPoly`. -/
theorem multGeometricPoly_def {F : Type*} [Field F] {k : ℕ}
    (S : Finset (Polynomial.degreeLT F k)) :
    multGeometricPoly S =
      multGeometricPolyOfSubspace (Submodule.span F (S : Set (Polynomial.degreeLT F k))) := by
  rw [multGeometricPoly]

/-- `multGeometricPolyOfSubspace V` is always monic. -/
theorem multGeometricPolyOfSubspace_monic {F : Type*} [Field F] {k : ℕ}
    (V : Submodule F (Polynomial.degreeLT F k)) :
    (multGeometricPolyOfSubspace V).Monic := by
  classical
  rw [multGeometricPolyOfSubspace]
  split_ifs with hw
  · exact Polynomial.monic_one
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hw))

/-- `multGeometricPolyOfSubspace V` is always nonzero. -/
theorem multGeometricPolyOfSubspace_ne_zero {F : Type*} [Field F] {k : ℕ}
    (V : Submodule F (Polynomial.degreeLT F k)) :
    multGeometricPolyOfSubspace V ≠ 0 :=
  (multGeometricPolyOfSubspace_monic V).ne_zero

/-- `multGeometricPoly S` is always monic. -/
theorem multGeometricPoly_monic {F : Type*} [Field F] {k : ℕ}
    (S : Finset (Polynomial.degreeLT F k)) :
    (multGeometricPoly S).Monic :=
  multGeometricPolyOfSubspace_monic _

/-- `multGeometricPoly S` is always nonzero. -/
theorem multGeometricPoly_ne_zero {F : Type*} [Field F] {k : ℕ}
    (S : Finset (Polynomial.degreeLT F k)) :
    multGeometricPoly S ≠ 0 :=
  (multGeometricPoly_monic S).ne_zero

private theorem basis_hasseWronskian_ne_zero {F : Type*} [Field F] {k m : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    {V : Submodule F (Polynomial.degreeLT F k)} (u : Module.Basis (Fin m) F V) :
    Polynomial.hasseWronskian (fun j ↦ ((u j : Polynomial.degreeLT F k) : F[X])) ≠ 0 := by
  have huLI :
      LinearIndependent F fun j : Fin m ↦ ((u j : Polynomial.degreeLT F k) : F[X]) := by
    have hsub : LinearIndependent F fun j : Fin m ↦ (u j : Polynomial.degreeLT F k) :=
      u.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    exact hsub.map' (Submodule.subtype (Polynomial.degreeLT F k)) (Submodule.ker_subtype _)
  exact (lem_classical_wrons_ind hchar _).mp huLI

private theorem basis_transition_det_ne_zero {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {ℓ : ℕ} (b u : Module.Basis (Fin ℓ) F W) :
    ∃ A : Matrix (Fin ℓ) (Fin ℓ) F, (∀ r, u r = ∑ q, A q r • b q) ∧ A.det ≠ 0 := by
  let A : Matrix (Fin ℓ) (Fin ℓ) F := Matrix.of fun q r ↦ b.repr (u r) q
  let B : Matrix (Fin ℓ) (Fin ℓ) F := Matrix.of fun p q ↦ u.repr (b q) p
  have hu_lin : ∀ r, u r = ∑ q, A q r • b q := by
    intro r
    simp [A]
  have hBA : B * A = 1 := by
    ext p r
    rw [Matrix.mul_apply, Matrix.one_apply]
    let φ : W →ₗ[F] F := (Finsupp.lapply p).comp u.repr.toLinearMap
    have hcongr : ∑ q : Fin ℓ, B p q * A q r = φ (∑ q : Fin ℓ, A q r • b q) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [φ, B, mul_comm]
    rw [hcongr, ← hu_lin r]
    simp [φ, Finsupp.single_apply, eq_comm]
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hdet : (B * A).det = (1 : Matrix (Fin ℓ) (Fin ℓ) F).det := congrArg Matrix.det hBA
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at hdet
    exact zero_ne_one hdet
  exact ⟨A, hu_lin, hAdet⟩

/-- Any `Fin m`-basis `u` of `V` has Hasse Wronskian equal to a nonzero scalar multiple of
`multGeometricPolyOfSubspace V`. -/
theorem hasseWronskian_basis_eq_C_mul_multGeometricPolyOfSubspace {F : Type*} [Field F] {k m : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    {V : Submodule F (Polynomial.degreeLT F k)} (u : Module.Basis (Fin m) F V) :
    ∃ c : F, c ≠ 0 ∧
      Polynomial.hasseWronskian (fun j ↦ ((u j : Polynomial.degreeLT F k) : F[X])) =
        C c * multGeometricPolyOfSubspace V := by
  classical
  have : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT F k
  have : Module.Finite F V := inferInstance
  have hm : m = Module.finrank F V := by
    rw [Module.finrank_eq_card_basis u, Fintype.card_fin]
  subst hm
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let wb : F[X] := Polynomial.hasseWronskian fun j ↦ ((b j : Polynomial.degreeLT F k) : F[X])
  have hwb0 : wb ≠ 0 := basis_hasseWronskian_ne_zero hchar b
  have hP : multGeometricPolyOfSubspace V = C wb.leadingCoeff⁻¹ * wb := by
    rw [multGeometricPolyOfSubspace]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hwb0
  obtain ⟨A, hu_lin, hAdet⟩ := basis_transition_det_ne_zero b u
  have hwu :
      Polynomial.hasseWronskian (fun j ↦ ((u j : Polynomial.degreeLT F k) : F[X])) =
        C A.det * wb := by
    have heq :
        (fun r ↦ ((u r : Polynomial.degreeLT F k) : F[X])) =
          fun r ↦ ∑ q, A q r • ((b q : Polynomial.degreeLT F k) : F[X]) := by
      ext1 r
      have harg := congrArg (fun x : V ↦ ((x : Polynomial.degreeLT F k) : F[X])) (hu_lin r)
      simpa [map_sum, map_smul] using harg
    rw [heq, Polynomial.hasseWronskian_linearComb]
  refine ⟨A.det * wb.leadingCoeff, mul_ne_zero hAdet (Polynomial.leadingCoeff_ne_zero.mpr hwb0),
    ?_⟩
  rw [hwu, hP, map_mul, mul_assoc, ← mul_assoc (C wb.leadingCoeff), ← map_mul,
    mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hwb0), map_one, one_mul]

/-- Basis invariance of `multGeometricPolyOfSubspace V` (`lem:classical_geometric_poly`): the monic
normalization of the Hasse Wronskian of any basis `u` of `V` equals `multGeometricPolyOfSubspace V`.
-/
theorem monic_normalize_hasseWronskian_eq_multGeometricPolyOfSubspace {F : Type*} [Field F]
    {k m : ℕ} (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    {V : Submodule F (Polynomial.degreeLT F k)} (u : Module.Basis (Fin m) F V) :
    let w : F[X] := Polynomial.hasseWronskian fun j ↦ ((u j : Polynomial.degreeLT F k) : F[X])
    C w.leadingCoeff⁻¹ * w = multGeometricPolyOfSubspace V := by
  dsimp only
  obtain ⟨c, hc0, hw⟩ := hasseWronskian_basis_eq_C_mul_multGeometricPolyOfSubspace hchar u
  have hlc :
      (Polynomial.hasseWronskian fun j ↦ ((u j : Polynomial.degreeLT F k) : F[X])).leadingCoeff =
        c := by
    rw [hw, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (multGeometricPolyOfSubspace_monic V).leadingCoeff, mul_one]
  rw [hlc, hw, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]

/-- Degree bound for `multGeometricPolyOfSubspace V`. -/
theorem natDegree_multGeometricPolyOfSubspace_le {F : Type*} [Field F] {k : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (V : Submodule F (Polynomial.degreeLT F k)) :
    (multGeometricPolyOfSubspace V).natDegree ≤ Module.finrank F V * (k - 1) := by
  classical
  have : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT F k
  have : Module.Finite F V := inferInstance
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let wb : F[X] := Polynomial.hasseWronskian fun j ↦ ((b j : Polynomial.degreeLT F k) : F[X])
  have hwb0 : wb ≠ 0 := basis_hasseWronskian_ne_zero hchar b
  have hP : multGeometricPolyOfSubspace V = C wb.leadingCoeff⁻¹ * wb := by
    rw [multGeometricPolyOfSubspace]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hwb0
  rw [hP, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hwb0))]
  exact Polynomial.natDegree_hasseWronskian_le_of_degreeLT fun j ↦ (b j : Polynomial.degreeLT F k)

/-- Degree bound for `multGeometricPoly S`. -/
theorem natDegree_multGeometricPoly_le {F : Type*} [Field F] {k : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (S : Finset (Polynomial.degreeLT F k)) :
    (multGeometricPoly S).natDegree ≤
      Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k))) * (k - 1) :=
  natDegree_multGeometricPolyOfSubspace_le hchar _

/-- Well-definedness and core properties of `multGeometricPoly S` (`lem:classical_geometric_poly`):
monicity, nonvanishing, basis invariance, and the degree bound `≤ dim (span S) * (k - 1)`. -/
theorem lem_classical_geometric_poly {F : Type*} [Field F] {k : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (S : Finset (Polynomial.degreeLT F k)) :
    (multGeometricPoly S).Monic ∧
      multGeometricPoly S ≠ 0 ∧
      (multGeometricPoly S).natDegree ≤
        Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k))) * (k - 1) ∧
      ∀ {m : ℕ} (u : Module.Basis (Fin m) F (Submodule.span F (S : Set (Polynomial.degreeLT F k)))),
        let w : F[X] :=
          Polynomial.hasseWronskian fun j ↦ ((u j : Polynomial.degreeLT F k) : F[X])
        C w.leadingCoeff⁻¹ * w = multGeometricPoly S :=
  ⟨multGeometricPoly_monic S, multGeometricPoly_ne_zero S,
    natDegree_multGeometricPoly_le hchar S,
    fun u ↦ monic_normalize_hasseWronskian_eq_multGeometricPolyOfSubspace hchar u⟩

end GeometricPolynomial

/-! ### Lower bound on roots from multiplicity agreement (`thm:mult_lower_bound_root`) -/

section RootLowerBound

private theorem exists_basis_extending_linearIndependent_fin {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    {ℓ t : ℕ} (hV : Module.finrank F V = ℓ)
    {hvec : Fin t → V} (hli : LinearIndependent F hvec) :
    ∃ (v : Module.Basis (Fin ℓ) F V) (s₀ : Finset (Fin ℓ)),
      s₀.card = t ∧ ∀ r ∈ s₀, ∃ a : Fin t, v r = hvec a := by
  let U : Submodule F V := Submodule.span F (Set.range hvec)
  let bU : Module.Basis (Fin t) F U := Module.Basis.span hli
  have hUdim : Module.finrank F U = t := by
    rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
  have htℓ : t ≤ ℓ := by
    rw [← hUdim, ← hV]
    exact Submodule.finrank_le U
  obtain ⟨U', hUU'⟩ := Submodule.exists_isCompl U
  let eProd : (U × U') ≃ₗ[F] V := Submodule.prodEquivOfIsCompl U U' hUU'
  have hU'dim : Module.finrank F U' = ℓ - t := by
    have hsum : Module.finrank F U + Module.finrank F U' = ℓ := by
      rw [← hV, ← eProd.finrank_eq, Module.finrank_prod]
    omega
  let bU' : Module.Basis (Fin (ℓ - t)) F U' := Module.finBasisOfFinrankEq F U' hU'dim
  let bSum : Module.Basis (Fin t ⊕ Fin (ℓ - t)) F V := (bU.prod bU').map eProd
  let eFin : Fin t ⊕ Fin (ℓ - t) ≃ Fin ℓ := finSumFinEquiv.trans (finCongr (by omega))
  let v : Module.Basis (Fin ℓ) F V := bSum.reindex eFin
  let s₀ : Finset (Fin ℓ) := Finset.univ.image (eFin ∘ Sum.inl)
  refine ⟨v, s₀, ?_, ?_⟩
  · dsimp only [s₀]
    rw [Finset.card_image_of_injective _ (eFin.injective.comp Sum.inl_injective),
      Finset.card_univ, Fintype.card_fin]
  · intro r hr
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨a, ?_⟩
    have hv_eq : v (eFin (Sum.inl a)) = (bU a : V) := by
      have h1 : bSum (Sum.inl a) = eProd (bU a, (0 : U')) := by simp [bSum]
      have h2 : (eProd (bU a, (0 : U')) : V) = (bU a : V) := by simp [eProd]
      simpa [v] using h1.trans h2
    dsimp only [Function.comp_apply]
    rw [hv_eq, Module.Basis.span_apply]

/-- Divisibility bound in `thm:mult_lower_bound_root`: for each coordinate `i : ι`,
`(X - C (α i)) ^ ((s + 1 - ℓ) * affineDim F (E i))` divides `multGeometricPoly S`. -/
theorem thm_mult_lower_bound_root_dvd {ι F : Type*} [Field F] [DecidableEq F]
    {s k : ℕ} {α : ι → F} (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (S : Finset (Polynomial.degreeLT F k)) (y : ι → Fin s → F)
    (hℓ : Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k))) ≤ s)
    (i : ι) :
    (X - C (α i)) ^
        ((s + 1 - Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k)))) *
          affineDim F (agreementEdge (multEvalLinearMap s α k) y (insert 0 S) i)) ∣
      multGeometricPoly S := by
  classical
  set V : Submodule F (Polynomial.degreeLT F k) := Submodule.span F (S : Set _)
  set ℓ : ℕ := Module.finrank F V
  set E_i : Finset (Polynomial.degreeLT F k) :=
    agreementEdge (multEvalLinearMap s α k) y (insert 0 S) i
  set t : ℕ := affineDim F E_i
  rcases E_i.eq_empty_or_nonempty with hEe | hEne
  · simp [t, hEe]
  obtain ⟨g₀, hg₀, g, hg, hli⟩ := exists_linearIndependent_sub_of_affineDim F hEne (t := t) rfl
  have hg₀V : g₀ ∈ V := by
    have hmem := (mem_multAgreementEdge.mp hg₀).1
    rcases Finset.mem_insert.mp hmem with rfl | hS
    · exact V.zero_mem
    · exact Submodule.subset_span hS
  have hmemV : ∀ a : Fin t, g a - g₀ ∈ V := fun a ↦ by
    have hmem := (mem_multAgreementEdge.mp (hg a)).1
    have hgaV : g a ∈ V := by
      rcases Finset.mem_insert.mp hmem with h0 | hS
      · rw [h0]; exact V.zero_mem
      · exact Submodule.subset_span hS
    exact V.sub_mem hgaV hg₀V
  let hvec : Fin t → V := fun a ↦ ⟨g a - g₀, hmemV a⟩
  have hliV : LinearIndependent F hvec := hli.of_comp V.subtype
  have : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT F k
  have : Module.Finite F V := inferInstance
  obtain ⟨v, s₀, hs₀card, hvs₀⟩ := exists_basis_extending_linearIndependent_fin rfl hliV
  have hdvd_v :
      (X - C (α i)) ^ ((s + 1 - ℓ) * s₀.card) ∣
        Polynomial.hasseWronskian (fun r ↦ ((v r : Polynomial.degreeLT F k) : F[X])) := by
    refine Polynomial.pow_X_sub_C_dvd_hasseWronskian ?_
    intro r hr row
    obtain ⟨a, ha⟩ := hvs₀ r hr
    have hvan : ∀ m < s,
        (hasseDeriv m ((v r : Polynomial.degreeLT F k) : F[X])).eval (α i) = 0 := by
      intro m hm
      have hvr : (v r : Polynomial.degreeLT F k) = g a - g₀ := congrArg Subtype.val ha
      rw [hvr]
      exact eval_hasseDeriv_sub_eq_zero_of_mem_agreementEdge (hg a) hg₀ m hm
    have hdiv := pow_X_sub_C_dvd_hasseDeriv hvan (row : ℕ)
    have hpow : s + 1 - ℓ ≤ s - (row : ℕ) := by
      have := row.isLt
      omega
    exact (pow_dvd_pow (X - C (α i)) hpow).trans hdiv
  obtain ⟨c, hc0, hw_eq⟩ :=
    hasseWronskian_basis_eq_C_mul_multGeometricPolyOfSubspace hchar v
  rw [hs₀card, hw_eq] at hdvd_v
  exact (IsUnit.dvd_mul_left (isUnit_C.mpr (Ne.isUnit hc0))).mp hdvd_v

/-- Degree lower bound in `thm:mult_lower_bound_root`:
`(s + 1 - ℓ) * ∑ i, affineDim F (E i) ≤ (multGeometricPoly S).natDegree`. -/
theorem mul_sum_affineDim_le_natDegree_multGeometricPoly {ι F : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {s k : ℕ} {α : ι → F} (hα : Function.Injective α)
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (S : Finset (Polynomial.degreeLT F k)) (y : ι → Fin s → F)
    (hℓ : Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k))) ≤ s) :
    (s + 1 - Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k)))) *
        ∑ i : ι, affineDim F (agreementEdge (multEvalLinearMap s α k) y (insert 0 S) i) ≤
      (multGeometricPoly S).natDegree := by
  set ℓ : ℕ := Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k)))
  set E : ι → Finset (Polynomial.degreeLT F k) :=
    agreementEdge (multEvalLinearMap s α k) y (insert 0 S)
  let Q : ι → F[X] := fun i ↦ (X - C (α i)) ^ ((s + 1 - ℓ) * affineDim F (E i))
  have hQ_coprime : Pairwise fun i₁ i₂ : ι ↦ IsCoprime (Q i₁) (Q i₂) :=
    fun i₁ i₂ hne ↦ (Polynomial.pairwise_coprime_X_sub_C hα hne).pow
  have hprod_dvd : (∏ i ∈ (Finset.univ : Finset ι), Q i) ∣ multGeometricPoly S :=
    Finset.prod_dvd_of_coprime (fun i₁ _ i₂ _ h ↦ hQ_coprime h)
      fun i _ ↦ thm_mult_lower_bound_root_dvd hchar S y hℓ i
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd (multGeometricPoly_ne_zero S)
  have hprod_deg :
      (∏ i ∈ (Finset.univ : Finset ι), Q i).natDegree =
        (s + 1 - ℓ) * ∑ i : ι, affineDim F (E i) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow _]
    have hterm : ∀ i : ι, (Q i).natDegree = (s + 1 - ℓ) * affineDim F (E i) := fun i ↦ by
      dsimp only [Q]
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp_rw [hterm, ← Finset.mul_sum]
  rwa [hprod_deg] at hdeg_le

/-- Full root-multiplicity statement of `thm:mult_lower_bound_root`:
`(s + 1 - ℓ) * ∑ i, affineDim F (E i) ≤ ∑ i, rootMultiplicity (α i) (multGeometricPoly S) ≤
(multGeometricPoly S).natDegree`. -/
theorem thm_mult_lower_bound_root {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {s k : ℕ} {α : ι → F} (hα : Function.Injective α)
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (S : Finset (Polynomial.degreeLT F k)) (y : ι → Fin s → F)
    (hℓ : Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k))) ≤ s) :
    let ℓ : ℕ := Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k)))
    let E := agreementEdge (multEvalLinearMap s α k) y (insert 0 S)
    (s + 1 - ℓ) * ∑ i : ι, affineDim F (E i) ≤
        ∑ i : ι, (multGeometricPoly S).rootMultiplicity (α i) ∧
      ∑ i : ι, (multGeometricPoly S).rootMultiplicity (α i) ≤ (multGeometricPoly S).natDegree := by
  classical
  dsimp only
  set ℓ : ℕ := Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k)))
  set E := agreementEdge (multEvalLinearMap s α k) y (insert 0 S)
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (Polynomial.le_rootMultiplicity_iff (multGeometricPoly_ne_zero S)).mpr
      (thm_mult_lower_bound_root_dvd hchar S y hℓ i)
  · have himg :
        ∑ i : ι, (multGeometricPoly S).rootMultiplicity (α i) =
          ∑ a ∈ Finset.univ.image α, (multGeometricPoly S).rootMultiplicity a := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ hα hxy)]
    rw [himg]
    exact Polynomial.sum_rootMultiplicity_le_natDegree (multGeometricPoly S) _

end RootLowerBound

/-! ### Non-distinctness lemma and main list-decoding theorems (`thm:main_mul`, `cor:exact_mult`) -/

section MainResults

/-- Multiplicity counterpart of `lem:non_distinct`: a geometric agreement hypergraph of size
`2 ≤ S.card ≤ s + 1` on distinct polynomials of degree `< k` cannot have hypergraph weight at
least `(S.card - 1) * k / (s + 2 - S.card)` when `ringChar F = 0 ∨ k ≤ ringChar F`. -/
theorem lem_mult_non_distinct {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {s k : ℕ} {α : ι → F} (hα : Function.Injective α)
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    {y : ι → Fin s → F} {S : Finset (Polynomial.degreeLT F k)}
    (hS2 : 2 ≤ S.card) (hSs : S.card ≤ s + 1)
    (hheavy : ((S.card - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - S.card : ℕ) : ℝ) ≤
      (hypergraphWeight (agreementEdge (multEvalLinearMap s α k) y S) : ℝ)) :
    False := by
  classical
  obtain ⟨S₀, _, hS₀2, hS₀heavy, hS₀proper⟩ :=
    exists_minimal_heavy_subset S hS2 s (k : ℝ)
      (agreementEdge (multEvalLinearMap s α k) y S) (agreementEdge_subset _ _ _) hheavy
  have hS₀s : S₀.card ≤ s + 1 := (Finset.card_le_card ‹S₀ ⊆ S›).trans hSs
  have hS₀_restrict :
      restrictEdges (agreementEdge (multEvalLinearMap s α k) y S) S₀ =
        agreementEdge (multEvalLinearMap s α k) y S₀ := by
    funext i
    exact restrictEdges_agreementEdge _ _ ‹S₀ ⊆ S› i
  rw [hS₀_restrict] at hS₀heavy
  have hS₀proper' : ∀ H : Finset (Polynomial.degreeLT F k), H ⊂ S₀ → 2 ≤ H.card →
      (hypergraphWeight (restrictEdges (agreementEdge (multEvalLinearMap s α k) y S₀) H) : ℝ) <
        ((H.card - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - H.card : ℕ) : ℝ) := by
    intro H hHS₀ hH2
    have hreq :
        restrictEdges (agreementEdge (multEvalLinearMap s α k) y S₀) H =
          restrictEdges (agreementEdge (multEvalLinearMap s α k) y S) H := by
      funext i
      rw [restrictEdges_agreementEdge _ _ hHS₀.subset i,
        restrictEdges_agreementEdge _ _ (hHS₀.subset.trans ‹S₀ ⊆ S›) i]
    rw [hreq]
    exact hS₀proper H hHS₀ hH2
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  have hshift := minimal_heavy_shift_sub hv₀ s (k : ℝ)
    (agreementEdge_subset (multEvalLinearMap s α k) y S₀) hS₀heavy hS₀proper'
  dsimp only at hshift
  obtain ⟨h0F, hFcard, hins, hE'sub, hFheavy, hFproper⟩ := hshift
  set F_set : Finset (Polynomial.degreeLT F k) := (S₀.erase v₀).image (· - v₀)
  set E' : ι → Finset (Polynomial.degreeLT F k) :=
    fun i ↦ (agreementEdge (multEvalLinearMap s α k) y S₀ i).image (· - v₀)
  set y' : ι → Fin s → F := y - multEvalLinearMap s α k v₀
  have hE'_eq : E' = agreementEdge (multEvalLinearMap s α k) y' (insert 0 F_set) := by
    funext i
    rw [hins]
    exact (agreementEdge_image_sub (multEvalLinearMap s α k) y S₀ v₀ i).symm
  have hL1 : 1 ≤ F_set.card := by omega
  have hLs : F_set.card ≤ s := by omega
  have hden_eq : s + 1 - F_set.card = s - F_set.card + 1 := by omega
  rw [hden_eq] at hFheavy
  have hbound := mul_sum_affineDim_ge_of_minimal_heavy F F_set h0F hL1 hLs
    (Nat.cast_nonneg k) E' hE'sub hFheavy hFproper
  set ℓ : ℕ := Module.finrank F (Submodule.span F (F_set : Set (Polynomial.degreeLT F k)))
  have hℓpos : 1 ≤ ℓ := by
    obtain ⟨v, hvF⟩ := Finset.card_pos.mp (by omega : 0 < F_set.card)
    have hvne : v ≠ 0 := h0F v hvF
    have hle : (F ∙ v) ≤ Submodule.span F (F_set : Set (Polynomial.degreeLT F k)) :=
      (Submodule.span_singleton_le_iff_mem v _).mpr (Submodule.subset_span hvF)
    have : Module.Finite F (Submodule.span F (F_set : Set (Polynomial.degreeLT F k))) :=
      Module.Finite.span_of_finite F F_set.finite_toSet
    have h1 := finrank_le_of_le_of_finite hle
    rwa [finrank_span_singleton hvne] at h1
  have hℓle : ℓ ≤ F_set.card := finrank_span_finset_le_card F_set
  have hℓs : ℓ ≤ s := hℓle.trans hLs
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hkzero : k = 0 := by omega
    subst hkzero
    obtain ⟨v, hvF⟩ := Finset.card_pos.mp (by omega : 0 < F_set.card)
    have hv0 : v = 0 := by
      ext1
      have hdeg := Polynomial.mem_degreeLT.mp v.2
      rw [Nat.cast_zero] at hdeg
      exact Polynomial.degree_eq_bot.mp (WithBot.lt_coe_iff.mp hdeg |> fun h ↦ by
        cases hd : (v : F[X]).degree with
        | bot => rfl
        | coe d =>
          rw [hd] at hdeg
          exact absurd hdeg (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
    exact h0F v hvF hv0
  have hbound_nat : ℓ * k ≤ (s - ℓ + 1) * ∑ i : ι, affineDim F (E' i) := by
    exact_mod_cast hbound
  have hroot := mul_sum_affineDim_le_natDegree_multGeometricPoly hα hchar F_set y' hℓs
  rw [← hE'_eq] at hroot
  have hsub_eq : s + 1 - ℓ = s - ℓ + 1 := by omega
  rw [hsub_eq] at hroot
  have hdeg := natDegree_multGeometricPoly_le hchar F_set
  have hcontra : ℓ * k ≤ ℓ * (k - 1) := hbound_nat.trans (hroot.trans hdeg)
  have hlt : ℓ * (k - 1) < ℓ * k := Nat.mul_lt_mul_of_pos_left (by omega) hℓpos
  omega

/-- General average-radius list-decodability of univariate multiplicity codes over any field `F`
satisfying `ringChar F = 0 ∨ k ≤ ringChar F`. -/
theorem isAverageRadiusListDecodable_mult_of_char {ι F : Type*} [Field F] [Fintype ι] [Nonempty ι]
    [DecidableEq F] {s k L : ℕ} {α : ι → F} (hα : Function.Injective α)
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (hL1 : 1 ≤ L) (hLs : L ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsAverageRadiusListDecodable
      (multiplicityCode s α k : Set (ι → Fin s → F))
      ((L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) L := by
  classical
  dsimp only
  set n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hs_pos : 0 < s := by omega
  set R : ℝ := (k : ℝ) / ((s * n : ℕ) : ℝ)
  set ρ : ℝ := (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
  rw [isAverageRadiusListDecodable_iff_sum_agreement_lt]
  intro y T hTC hTcard
  by_contra hnotlt
  push Not at hnotlt
  let e := multEncodingEquiv hα hk
  let S : Finset (Polynomial.degreeLT F k) :=
    T.attach.image fun x ↦ e.symm ⟨x.1, hTC x.2⟩
  have hSinj : Function.Injective (fun x : {x // x ∈ T} ↦ e.symm ⟨x.1, hTC x.2⟩) := by
    intro x₁ x₂ heq
    exact Subtype.ext
      (congrArg (fun z : multiplicityCode s α k ↦ (z : ι → Fin s → F)) (e.symm.injective heq))
  have hScard : S.card = L + 1 := by
    rw [Finset.card_image_of_injective _ hSinj, Finset.card_attach, hTcard]
  have hsum_eq :
      ∑ f ∈ S, (Finset.univ.filter fun i ↦ multEvalLinearMap s α k f i = y i).card =
        ∑ x ∈ T, (agreementFinset x (fun i ↦ {y i})).card := by
    dsimp only [S]
    rw [Finset.sum_image (fun x₁ _ x₂ _ heq ↦ hSinj heq), ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [e]
    rw [multEvalLinearMap_multEncodingEquiv_symm]
    congr 1
    ext i
    simp [agreementFinset_def]
  have hagree := sum_card_agreement_le_hypergraphWeight_add (multEvalLinearMap s α k) y S
  rw [hsum_eq] at hagree
  have hagreeR :
      (∑ x ∈ T, ((agreementFinset x (fun i ↦ {y i})).card : ℝ)) ≤
        (hypergraphWeight (agreementEdge (multEvalLinearMap s α k) y S) : ℝ) + (n : ℝ) := by
    exact_mod_cast hagree
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hL1_ne : (L : ℝ) + 1 ≠ 0 := by positivity
  have hsL_ne : ((s - L + 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : s - L + 1 ≠ 0)
  have hsR : (s : ℝ) * R = (k : ℝ) / (n : ℝ) := by
    dsimp only [R]
    rw [Nat.cast_mul]
    field_simp [hs_ne, hn_ne]
  have hcalc :
      (L + 1 : ℝ) * (1 - ρ) * (n : ℝ) =
        (n : ℝ) + (L : ℝ) * (k : ℝ) / ((s - L + 1 : ℕ) : ℝ) := by
    dsimp only [ρ]
    rw [hsR]
    field_simp [hL1_ne, hsL_ne, hn_ne]
    ring
  have hheavy_L :
      (L : ℝ) * (k : ℝ) / ((s - L + 1 : ℕ) : ℝ) ≤
        (hypergraphWeight (agreementEdge (multEvalLinearMap s α k) y S) : ℝ) := by
    linarith
  have hS_sub : S.card - 1 = L := by omega
  have hS_den : s + 2 - S.card = s - L + 1 := by omega
  have hheavy :
      ((S.card - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - S.card : ℕ) : ℝ) ≤
        (hypergraphWeight (agreementEdge (multEvalLinearMap s α k) y S) : ℝ) := by
    rwa [hS_sub, hS_den]
  exact lem_mult_non_distinct hα hchar (by omega) (by omega) hheavy

/-- List-decodability of univariate multiplicity codes in `ringChar F = 0 ∨ k ≤ ringChar F`. -/
theorem isListDecodable_mult_of_char {ι F : Type*} [Field F] [Fintype ι] [Nonempty ι]
    [DecidableEq F] {s k L : ℕ} {α : ι → F} (hα : Function.Injective α)
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (hL1 : 1 ≤ L) (hLs : L ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsListDecodable
      (multiplicityCode s α k : Set (ι → Fin s → F))
      ((L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) L :=
  (isAverageRadiusListDecodable_mult_of_char hα hchar hL1 hLs hk1 hk).isListDecodable

/-- Main theorem for univariate multiplicity codes over `ZMod p` (`thm:main_mul`, Section 1.1):
when `1 ≤ L ≤ s`, `1 ≤ k ≤ Fintype.card ι`, and `α : ι → ZMod p` is injective (which
automatically enforces `k ≤ n ≤ p`), `multiplicityCode s α k` achieves the relaxed generalized
Singleton bound in both average-radius and ordinary list-decodability. -/
theorem thm_main_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {p s k L : ℕ} [Fact p.Prime] {α : ι → ZMod p} (hα : Function.Injective α)
    (hL1 : 1 ≤ L) (hLs : L ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    let ρ : ℝ := (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
    IsAverageRadiusListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p)) ρ L ∧
      IsListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p)) ρ L := by
  have hnp : Fintype.card ι ≤ p := by
    simpa [ZMod.card] using Fintype.card_le_of_injective α hα
  have hkp : k ≤ ringChar (ZMod p) := by
    simpa [ZMod.ringChar_zmod_n] using hk.trans hnp
  have hksn : k ≤ s * Fintype.card ι := by
    have hs1 : 1 ≤ s := by omega
    calc
      k ≤ 1 * Fintype.card ι := by simpa using hk
      _ ≤ s * Fintype.card ι := Nat.mul_le_mul_right _ hs1
  have havg := isAverageRadiusListDecodable_mult_of_char hα (Or.inr hkp) hL1 hLs hk1 hksn
  exact ⟨havg, havg.isListDecodable⟩

/-- Repaired Appendix A form of `thm:main_mul` (`k ≤ s * Fintype.card ι`) with explicit sharp
hypotheses `k ≤ p` and `L ≤ s`. -/
theorem thm_main_mul_repaired {ι : Type*} [Fintype ι] [Nonempty ι]
    {p s k L : ℕ} [Fact p.Prime] {α : ι → ZMod p} (hα : Function.Injective α)
    (hL1 : 1 ≤ L) (hLs : L ≤ s) (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι) (hkp : k ≤ p) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    let ρ : ℝ := (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
    IsAverageRadiusListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p)) ρ L ∧
      IsListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p)) ρ L := by
  have hkchar : k ≤ ringChar (ZMod p) := by
    simpa [ZMod.ringChar_zmod_n] using hkp
  have havg := isAverageRadiusListDecodable_mult_of_char hα (Or.inr hkchar) hL1 hLs hk1 hk
  exact ⟨havg, havg.isListDecodable⟩

/-- Exact capacity-achieving corollary for univariate multiplicity codes (`cor:exact_mult`,
`cor:main_mul`): for `N > k ≥ 1`, prime `p > k`, `s ∣ N`, `n = N / s`, `1 ≤ L`,
`L > (1 - R - ε) / ε`, and `s > L(L - 1)R / (ε L - (1 - R - ε)) + L - 1`, `multiplicityCode s α k`
is `(1 - R - ε, L)`-(average-radius) list-decodable. -/
theorem cor_exact_mult {ι : Type*} [Fintype ι]
    {p N k s L : ℕ} [Fact p.Prime] {ε : ℝ} (hε : 0 < ε)
    (hk1 : 1 ≤ k) (hkN : k < N) (hkp : k < p) (hsN : s ∣ N) (hn : Fintype.card ι = N / s)
    {α : ι → ZMod p} (hα : Function.Injective α)
    (hL1 : 1 ≤ L)
    (hLgt : (1 - (k : ℝ) / (N : ℝ) - ε) / ε < (L : ℝ))
    (hsgt : (L : ℝ) * ((L : ℝ) - 1) * ((k : ℝ) / (N : ℝ)) /
      (ε * (L : ℝ) - (1 - (k : ℝ) / (N : ℝ) - ε)) + ((L : ℝ) - 1) < (s : ℝ)) :
    let R : ℝ := (k : ℝ) / (N : ℝ)
    IsAverageRadiusListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p))
        (1 - R - ε) L ∧
      IsListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p)) (1 - R - ε) L := by
  dsimp only
  set R : ℝ := (k : ℝ) / (N : ℝ)
  have hNpos : 0 < N := by omega
  have hspos : 0 < s := by
    by_contra hs0
    have hsz : s = 0 := by omega
    rw [hsz, zero_dvd_iff] at hsN
    omega
  have hsleN : s ≤ N := Nat.le_of_dvd hNpos hsN
  have hcard_pos : 0 < Fintype.card ι := by
    rw [hn]
    exact Nat.div_pos hsleN hspos
  have : Nonempty ι := Fintype.card_pos_iff.mp hcard_pos
  have hsn : s * Fintype.card ι = N := by
    rw [hn]
    exact Nat.mul_div_cancel' hsN
  have hk_sn : k ≤ s * Fintype.card ι := by omega
  have hdenom : 0 < ε * (L : ℝ) - (1 - R - ε) := by
    have h1 := (div_lt_iff₀ hε).mp hLgt
    linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (by omega : 0 < L)
  have hLsub_nonneg : (0 : ℝ) ≤ (L : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  have hR_nonneg : 0 ≤ R := by positivity
  have hfrac_nonneg :
      0 ≤ (L : ℝ) * ((L : ℝ) - 1) * R / (ε * (L : ℝ) - (1 - R - ε)) := by
    positivity
  have hLsR : (L : ℝ) - 1 < (s : ℝ) := lt_of_le_of_lt (by linarith) hsgt
  have hLs : L ≤ s := by
    have hLlt : (L : ℝ) < (s : ℝ) + 1 := by linarith
    have hLltN : L < s + 1 := by exact_mod_cast hLlt
    omega
  have hbase := thm_main_mul_repaired hα hL1 hLs hk1 hk_sn hkp.le
  set ρ : ℝ :=
    (L : ℝ) / ((L : ℝ) + 1) *
      (1 - (s : ℝ) * ((k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)) / ((s - L + 1 : ℕ) : ℝ))
  have hR_eq : (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ) = R := by
    rw [hsn]
  have hsL_eq : ((s - L + 1 : ℕ) : ℝ) = (s : ℝ) - (L : ℝ) + 1 := by
    have hNat : ((s - L + 1 : ℕ) : ℝ) = ((s - L : ℕ) : ℝ) + 1 := by push_cast; rfl
    rw [hNat, Nat.cast_sub hLs]
  have hsL_pos : 0 < (s : ℝ) - (L : ℝ) + 1 := by linarith
  have hstep1 :
      (L : ℝ) * ((L : ℝ) - 1) * R <
        ((s : ℝ) - (L : ℝ) + 1) * (ε * (L : ℝ) - (1 - R - ε)) := by
    have h1 :
        (L : ℝ) * ((L : ℝ) - 1) * R / (ε * (L : ℝ) - (1 - R - ε)) <
          (s : ℝ) - (L : ℝ) + 1 := by
      linarith
    exact (div_lt_iff₀ hdenom).mp h1
  have hrho_ge : 1 - R - ε ≤ ρ := by
    dsimp only [ρ]
    rw [hR_eq, hsL_eq]
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hdiff :
        (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s : ℝ) - (L : ℝ) + 1)) -
          (1 - R - ε) =
          (((s : ℝ) - (L : ℝ) + 1) * (ε * (L : ℝ) - (1 - R - ε)) -
            (L : ℝ) * ((L : ℝ) - 1) * R) /
            (((L : ℝ) + 1) * ((s : ℝ) - (L : ℝ) + 1)) := by
      field_simp [hL1_pos.ne', hsL_pos.ne']
      ring
    have hnonneg :
        0 ≤ (L : ℝ) / ((L : ℝ) + 1) * (1 - (s : ℝ) * R / ((s : ℝ) - (L : ℝ) + 1)) -
          (1 - R - ε) := by
      rw [hdiff]
      exact div_nonneg (by linarith) (mul_nonneg hL1_pos.le hsL_pos.le)
    linarith
  have havg := hbase.1.mono_radius hrho_ge
  exact ⟨havg, havg.isListDecodable⟩

private lemma nonempty_of_dvd_card_eq {ι : Type*} [Fintype ι] {N k s : ℕ}
    (hkN : k < N) (hsN : s ∣ N) (hn : Fintype.card ι = N / s) : Nonempty ι := by
  have hNpos : 0 < N := by omega
  have hspos : 0 < s := by
    by_contra hs0
    have hsz : s = 0 := by omega
    rw [hsz, zero_dvd_iff] at hsN
    omega
  exact Fintype.card_pos_iff.mp (hn ▸ Nat.div_pos (Nat.le_of_dvd hNpos hsN) hspos)

private lemma mult_listDecodable_of_neg {ι : Type*} [Fintype ι] {p N k s L : ℕ} [Fact p.Prime]
    (hkN : k < N) (hsN : s ∣ N) (hn : Fintype.card ι = N / s) (α : ι → ZMod p) {ε : ℝ}
    (hneg : 1 - (k : ℝ) / (N : ℝ) - ε < 0) :
    IsAverageRadiusListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p))
        (1 - (k : ℝ) / (N : ℝ) - ε) L ∧
      IsListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p))
        (1 - (k : ℝ) / (N : ℝ) - ε) L := by
  have : Nonempty ι := nonempty_of_dvd_card_eq hkN hsN hn
  have havg := isAverageRadiusListDecodable_of_neg
    (C := (multiplicityCode s α k : Set (ι → Fin s → ZMod p))) hneg L
  exact ⟨havg, havg.isListDecodable⟩

private lemma rate_pos_and_lt_one {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    0 < (k : ℝ) / (N : ℝ) ∧ (k : ℝ) / (N : ℝ) < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact ⟨div_pos hk_pos hN_pos, (div_lt_one hN_pos).mpr (by exact_mod_cast hkN)⟩

/-- Capacity-achieving summary theorem (`cor:main_mul`): for every `ε > 0`, choosing
`L = ⌈1 / ε⌉` and `s ≥ ⌈3 / ε ^ 2⌉` gives `(1 - R - ε, L)`-(average-radius) list-decodability
with `L = O(1 / ε)` and `s = O(1 / ε ^ 2)`. -/
theorem cor_main_mul {ι : Type*} [Fintype ι]
    {p N k s : ℕ} [Fact p.Prime] {ε : ℝ} (hε : 0 < ε)
    (hk1 : 1 ≤ k) (hkN : k < N) (hkp : k < p) (hsN : s ∣ N) (hn : Fintype.card ι = N / s)
    {α : ι → ZMod p} (hα : Function.Injective α)
    (hsge : Nat.ceil (3 / ε ^ 2) ≤ s) :
    let R : ℝ := (k : ℝ) / (N : ℝ)
    let L : ℕ := Nat.ceil (1 / ε)
    IsAverageRadiusListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p))
        (1 - R - ε) L ∧
      IsListDecodable (multiplicityCode s α k : Set (ι → Fin s → ZMod p)) (1 - R - ε) L := by
  dsimp only
  set R : ℝ := (k : ℝ) / (N : ℝ)
  set L : ℕ := Nat.ceil (1 / ε)
  by_cases hneg : 1 - R - ε < 0
  · exact mult_listDecodable_of_neg hkN hsN hn α hneg
  push Not at hneg
  have hR_pos : 0 < R := (rate_pos_and_lt_one hk1 hkN).1
  have hε_lt : ε < 1 := by linarith
  have hdiv_pos : 0 < 1 / ε := by positivity
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (Nat.cast_pos.mp (hdiv_pos.trans_le (Nat.le_ceil _)))
  have hdiv_le : 1 / ε ≤ (L : ℝ) := Nat.le_ceil _
  have hLgt : (1 - R - ε) / ε < (L : ℝ) := by
    have hlt : 1 - R - ε < 1 := by linarith
    have h1 : (1 - R - ε) / ε < 1 / ε := div_lt_div_of_pos_right hlt hε
    exact h1.trans_le hdiv_le
  have hLlt : (L : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one hdiv_pos.le
  have hLsub_lt : (L : ℝ) - 1 < 1 / ε := by linarith
  have hL_lt2 : (L : ℝ) < 2 / ε := by
    have h1 : (1 : ℝ) < 1 / ε := (one_lt_div hε).mpr hε_lt
    have hsum : 1 / ε + 1 / ε = 2 / ε := by ring
    linarith
  have hdenom : R + ε ≤ ε * (L : ℝ) - (1 - R - ε) := by
    have h1 : 1 ≤ (L : ℝ) * ε := (div_le_iff₀ hε).mp hdiv_le
    linarith
  have hR_le_denom : R ≤ ε * (L : ℝ) - (1 - R - ε) := by linarith
  have hden_pos : 0 < ε * (L : ℝ) - (1 - R - ε) := lt_of_lt_of_le hR_pos hR_le_denom
  have hRdiv_le : R / (ε * (L : ℝ) - (1 - R - ε)) ≤ 1 :=
    (div_le_one hden_pos).mpr hR_le_denom
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLsub_nonneg : 0 ≤ (L : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  have hterm1 :
      (L : ℝ) * ((L : ℝ) - 1) * R / (ε * (L : ℝ) - (1 - R - ε)) < 2 / ε ^ 2 := by
    have h1 :
        (L : ℝ) * ((L : ℝ) - 1) * R / (ε * (L : ℝ) - (1 - R - ε)) =
          (L : ℝ) * ((L : ℝ) - 1) * (R / (ε * (L : ℝ) - (1 - R - ε))) := by ring
    rw [h1]
    have h2 :
        (L : ℝ) * ((L : ℝ) - 1) * (R / (ε * (L : ℝ) - (1 - R - ε))) ≤
          (L : ℝ) * ((L : ℝ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left hRdiv_le (mul_nonneg hL_pos.le hLsub_nonneg)
    have h3 : (L : ℝ) * ((L : ℝ) - 1) * 1 < (2 / ε) * (1 / ε) := by
      have h4 : (L : ℝ) * ((L : ℝ) - 1) ≤ (L : ℝ) * (1 / ε) :=
        mul_le_mul_of_nonneg_left hLsub_lt.le hL_pos.le
      have h5 : (L : ℝ) * (1 / ε) < (2 / ε) * (1 / ε) :=
        mul_lt_mul_of_pos_right hL_lt2 (by positivity)
      linarith
    have heq : (2 / ε) * (1 / ε) = 2 / ε ^ 2 := by ring
    linarith
  have hterm2 : (L : ℝ) - 1 < 1 / ε ^ 2 := by
    have hε2_pos : 0 < ε ^ 2 := by positivity
    have h1 : 1 / ε < 1 / ε ^ 2 := by
      rw [div_lt_div_iff₀ hε hε2_pos]
      nlinarith
    exact hLsub_lt.trans h1
  have hsgt :
      (L : ℝ) * ((L : ℝ) - 1) * R / (ε * (L : ℝ) - (1 - R - ε)) + ((L : ℝ) - 1) < (s : ℝ) := by
    have hceil : 3 / ε ^ 2 ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hsge)
    have hsum : 2 / ε ^ 2 + 1 / ε ^ 2 = 3 / ε ^ 2 := by ring
    linarith
  exact cor_exact_mult hε hk1 hkN hkp hsN hn hα hL1 hLgt hsgt

end MainResults

end

end Papers.arxiv_2408_15925
