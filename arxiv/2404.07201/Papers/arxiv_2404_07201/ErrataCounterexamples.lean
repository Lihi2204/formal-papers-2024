module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Gretchen L. Matthews,
   Welington Santos, "Fractional decoding of algebraic geometry codes over extension fields",
   arXiv:2404.07201 (v1), https://arxiv.org/abs/2404.07201. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07201.LinearizedKummerVP
public import Papers.arxiv_2404_07201.DirectDecoding
public import Papers.arxiv_2404_07201.InterleavedProbabilistic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ZetaSchmidt
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Hermitian.Existence
import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Genuine-Carrier Counterexamples to Source Discrepancies in `arXiv:2404.07201v1`

Concrete, genuine-carrier counterexamples (over `RatFunc` and Hermitian curves
`TauCeti.IsHermitianCoordinates`, with constant field extensions built via
`TauCeti.finiteField_exists_constantCompositum_finrank_eq`) showing falsity of the unrepaired
statements in `FDONTC.tex` (`arXiv:2404.07201v1`) under all
standing hypotheses, using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07201».erratum_subcode_minus_counterexample`: `\label{P:subcode}`.
- `Papers.«arxiv-2404.07201».erratum_recover_pointwise_counterexample`: `\label{T:recover1}` /
  `\label{C:recover2}`.
- `Papers.«arxiv-2404.07201».erratum_kummer_corollary_q_pow_counterexample`,
  `Papers.«arxiv-2404.07201».erratum_kummer_corollary_q2_beta_lt_n_counterexample`: Corollary to
  `\label{T:alt}` part (1).
- `Papers.«arxiv-2404.07201».erratum_main_decoding_radius_counterexample`:
  `\label{T:main_decoding}` (`\label{e_value}`) and Corollary.
- `Papers.«arxiv-2404.07201».erratum_interleaved_deterministic_l_vs_m_counterexample`,
  `Papers.«arxiv-2404.07201».erratum_interleaved_minus_one_counterexample`:
  `\label{P:interleaved}`.

## Source correspondence & errata

See `FDONTC.tex` (`arXiv:2404.07201v1`) and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_07201

open scoped IntermediateField
open Polynomial TauCeti TauCeti.AlgebraicGeometry

section SharedHelpers

private theorem exists_constantExt_traceDualPair (B K : Type) [Field B] [Finite B] [Field K]
    [Algebra B K] (hK : IsFunctionField B K) {l : ℕ} (hl : 0 < l) :
    ∃ (F K_l : Type) (_ : Field F) (_ : Field K_l) (_ : Algebra B F) (_ : Algebra F K_l)
      (_ : Algebra B K_l) (_ : Algebra K K_l) (_ : IsScalarTower B F K_l)
      (_ : IsScalarTower B K K_l) (_ : Algebra.IsIntegral K K_l) (_ : Algebra.IsSeparable B F)
      (_ : ∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P})
      (_ : Finite F) (_ : FiniteDimensional B F),
      constantCompositum K F K_l = ⊤ ∧ Module.finrank B F = l ∧
      ∃ ζ ν : Fin l → F, IsTraceDualPair B ζ ν := by
  obtain ⟨K_l, F, hfin, _, hcc, hrank⟩ :=
    TauCeti.finiteField_exists_constantCompositum_finrank_eq (k := B) (F := K) hl
  have _ := hfin; have _ := finiteDimensional_of_constantCompositum_eq_top (k := B) hcc
  obtain ⟨ζ₀, ν₀, hDual₀⟩ := exists_isTraceDualPair B F
  let e : Fin l ≃ Fin (Module.finrank B F) := finCongr hrank.symm
  refine ⟨F, K_l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Algebra.IsIntegral.of_finite K K_l,
    Algebra.IsAlgebraic.isSeparable_of_perfectField,
    fun P ↦ (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK hcc P).to_subtype,
    Module.finite_of_finite B, hfin, hcc, hrank, ζ₀ ∘ e, ν₀ ∘ e,
    IsTraceDualPair.of_finrank_eq hrank fun s j ↦ ?_⟩
  dsimp; rw [hDual₀.trace_mul_eq (e s) (e j)]; simp [e.injective.eq_iff]

private theorem dual_basis_ne_zero {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν) (k : Fin l) : ν k ≠ 0 :=
  fun h0 ↦ zero_ne_one (α := B) (by simpa [h0] using hDual.trace_mul_eq k k)

private theorem evalAtRational_eq_of_eq {B K : Type*} [Field B] [Field K] [Algebra B K]
    {P : Place B K} (hP : P.degree = 1) {x y : K} (hxy : x = y) (hx : x ∈ P.integers)
    (hy : y ∈ P.integers) : P.evalAtRational hP ⟨x, hx⟩ = P.evalAtRational hP ⟨y, hy⟩ :=
  congrArg (P.evalAtRational hP) (Subtype.ext hxy)

private theorem evalAtRational_eq_zero_of_eq {B K : Type*} [Field B] [Field K] [Algebra B K]
    {P : Place B K} (hP : P.degree = 1) {x : K} (hx0 : x = 0) (hx : x ∈ P.integers) :
    P.evalAtRational hP ⟨x, hx⟩ = 0 :=
  (congrArg (P.evalAtRational hP) (Subtype.ext hx0)).trans (map_zero _)

section ConormHelpers

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l] [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

private theorem smul_mem_conorm_riemannRochSpace (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {G : Divisor B K} (c : F) {u : K} (hu : u ∈ riemannRochSpace G) :
    c • algebraMap K K_l u ∈ riemannRochSpace (Divisor.conorm F K_l G) :=
  Submodule.smul_mem _ c (liftRiemannRochSection hK hcc G ⟨u, hu⟩).2

private theorem sProj_dual_smul_liftRiemannRochSection (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K) {G : Divisor B K}
    {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν) (s k : Fin l)
    (u : riemannRochSpace G) :
    sProj hexK hcc hK ζ s ⟨ν k • algebraMap K K_l u.1,
      smul_mem_conorm_riemannRochSpace hcc hK (ν k) u.2⟩ = if s = k then u else 0 := by
  classical
  have _ := finiteDimensional_riemannRochSpace hK G
  let bG := Module.Basis.ofVectorSpace B (riemannRochSpace G)
  have _ := Module.Finite.finite_basis bG
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex B (riemannRochSpace G))
  let bGl := riemannRochSpaceConormBasis hexK hcc hK G bG
  let f : riemannRochSpace (Divisor.conorm F K_l G) :=
    ⟨ν k • algebraMap K K_l u.1, smul_mem_conorm_riemannRochSpace hcc hK (ν k) u.2⟩
  have hu : u = ∑ i, bG.repr u i • bG i :=
    (bG.linearCombination_repr u).symm.trans (Finsupp.sum_fintype _ _ fun _ ↦ zero_smul _ _)
  have hf : f = ∑ i, (ν k * algebraMap B F (bG.repr u i)) • bGl i := Subtype.ext (by
    change ν k • algebraMap K K_l u.1 = _; conv_lhs => rw [hu]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, bGl, Algebra.smul_def,
      riemannRochSpaceConormBasis_apply, map_mul, Finset.mul_sum, ← mul_assoc,
      ← IsScalarTower.algebraMap_apply B K K_l, ← IsScalarTower.algebraMap_apply B F K_l])
  rw [show (if s = k then u else 0) = Algebra.trace B F (ζ s * ν k) • u by
    rw [hDual.trace_mul_eq s k]; split_ifs <;> simp, sProj_def, sProjWithBasis_def]
  conv_rhs => rw [hu, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrepr : bGl.repr f i = ν k * algebraMap B F (bG.repr u i) := by
    rw [hf, map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_boole]
    rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true })
  rw [hrepr, smul_smul]; congr 1
  rw [show ζ s * (ν k * algebraMap B F (bG.repr u i)) = bG.repr u i • (ζ s * ν k) by
    rw [Algebra.smul_def]; ring, map_smul, smul_eq_mul, mul_comm]

private theorem evalAtRational_lift_smul_rr (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K) {G : Divisor B K}
    {Pj : Place B K} (hPj : Pj.degree = 1) (hG : G.coeff Pj = 0) (c : F)
    (u : riemannRochSpace G) :
    (liftRationalPlace hK hcc hPj).evalAtRational (degree_liftRationalPlace hK hexK hcc hPj)
      ⟨c • algebraMap K K_l u.1, Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_conorm_liftRationalPlace hK hcc hPj hG)
        (smul_mem_conorm_riemannRochSpace hcc hK c u.2)⟩ =
      c * algebraMap B F (Pj.evalAtRational hPj
        ⟨u.1, Divisor.mem_integers_of_mem_riemannRochSpace hG u.2⟩) := by
  let uInt : Pj.integers := ⟨u.1, Divisor.mem_integers_of_mem_riemannRochSpace hG u.2⟩
  rw [show (⟨c • algebraMap K K_l u.1, _⟩ : (liftRationalPlace hK hcc hPj).integers) =
      c • ⟨algebraMap K K_l uInt.1, algebraMap_mem_integers_liftRationalPlace hK hcc hPj uInt.2⟩
    from Subtype.ext (by simp [uInt, Algebra.smul_def])]
  exact evalAtRational_liftRationalPlace_smul hK hexK hcc hPj c uInt

private theorem virtualProjFun_zero (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K) {G : Divisor B K}
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m) :
    virtualProjFun hexK hcc hK hm ζ p t (0 : riemannRochSpace (Divisor.conorm F K_l G)) = 0 := by
  rw [← zero_smul B (0 : _), virtualProjFun_smul, zero_smul]

private theorem evalAtRational_virtualProjFun_zero (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K) {G : Divisor B K}
    {Pj : Place B K} (hPj : Pj.degree = 1) {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (t : Fin m) (hmem : virtualProjFun hexK hcc hK hm ζ p t
      (0 : riemannRochSpace (Divisor.conorm F K_l G)) ∈ Pj.integers) :
    Pj.evalAtRational hPj ⟨virtualProjFun hexK hcc hK hm ζ p t
      (0 : riemannRochSpace (Divisor.conorm F K_l G)), hmem⟩ = 0 :=
  evalAtRational_eq_zero_of_eq hPj (virtualProjFun_zero hexK hcc hK hm ζ p t) hmem

private theorem virtualProjFun_dual1_two_one (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K) {G : Divisor B K}
    {ζ ν : Fin 2 → F} (hDual : IsTraceDualPair B ζ ν) (p : Fin 1 → K) (u : riemannRochSpace G) :
    virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ p 0
      ⟨ν 1 • algebraMap K K_l u.1, smul_mem_conorm_riemannRochSpace hcc hK (ν 1) u.2⟩ =
      (u : K) * p 0 := by
  rw [virtualProjFun_def, Fin.sum_univ_one]
  change (sProj hexK hcc hK ζ ⟨1, by decide⟩ _ : K) * p 0 ^ 1 +
    (sProj hexK hcc hK ζ ⟨0, by decide⟩ _ : K) * p 0 ^ 0 = (u : K) * p 0
  rw [sProj_dual_smul_liftRiemannRochSection hexK hcc hK hDual ⟨1, by decide⟩ 1 u,
    sProj_dual_smul_liftRiemannRochSection hexK hcc hK hDual ⟨0, by decide⟩ 1 u]; simp

end ConormHelpers

private theorem ratFunc_poly_mem_riemannRochSpace {B : Type*} [Field B] (p : B[X]) {d : ℕ}
    (hp : p.natDegree ≤ d) : algebraMap B[X] (RatFunc B) p ∈
      riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint (Place.infty B)) := by
  classical
  rw [mem_riemannRochSpace_zsmul_ofPoint_infty_iff]; refine ⟨p, ?_, rfl⟩
  by_cases hp0 : p = 0 <;>
    [simp [hp0]; exact Polynomial.degree_le_natDegree.trans (by exact_mod_cast hp)]

private theorem ratFunc_poly_mem_rrGenus {B : Type*} [Field B] (p : B[X]) {d : ℕ}
    (hp : p.natDegree ≤ d) : algebraMap B[X] (RatFunc B) p ∈ riemannRochSpace
      (((genus B (RatFunc B) + d : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty B)) := by
  rw [TauCeti.genus_ratFunc, zero_add]; exact ratFunc_poly_mem_riemannRochSpace p hp

private theorem evalAtRational_ratFunc_poly_eq {B : Type*} [Field B] (a : B) (p : B[X])
    {P : Place B (RatFunc B)} (hPa : P = Place.adicOfIrreducible (irreducible_X_sub_C a))
    (hP : P.degree = 1) {x : RatFunc B} (hx : x = algebraMap B[X] (RatFunc B) p)
    (hmem : x ∈ P.integers) : P.evalAtRational hP ⟨x, hmem⟩ = p.eval a := by
  subst hPa hx; exact Place.evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C a p

private theorem ratFunc_algebraMap_ne_zero {B : Type*} [Field B] {p : B[X]} (hp : p ≠ 0) :
    algebraMap B[X] (RatFunc B) p ≠ 0 :=
  fun h ↦ hp (RatFunc.algebraMap_injective B (h.trans (map_zero _).symm))

private theorem evalAtRational_ratFunc_finPlace {B : Type*} [Field B] {n : ℕ}
    {P : Fin n → Place B (RatFunc B)}
    (hP_eq : ∀ j, P j = Place.adicOfIrreducible (irreducible_X_sub_C (j.1 : B)))
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ Place.infty B) (q : B[X]) {d : ℕ}
    (hq : q.natDegree ≤ d) (j : Fin n) :
    (P j).evalAtRational (hP j) ⟨algebraMap B[X] (RatFunc B) q,
      Divisor.mem_integers_of_mem_riemannRochSpace (by rw [WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero]) (ratFunc_poly_mem_rrGenus q hq)⟩ =
      q.eval (j.1 : B) :=
  evalAtRational_ratFunc_poly_eq (j.1 : B) q (hP_eq j) (hP j) rfl _

private theorem ratFunc_poly_mem_integers_adic {B : Type*} [Field B] (a : B) (p : B[X]) :
    algebraMap B[X] (RatFunc B) p ∈ (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers :=
  (Place.adicOfIrreducible (irreducible_X_sub_C a)).algebraMap_polynomial_mem_integers
    (Place.X_mem_integers_adicOfIrreducible (irreducible_X_sub_C a)) RatFunc.algebraMap_X.symm p

private theorem poleDivisor_ratFunc_X (B : Type*) [Field B] :
    poleDivisor (IsFunctionField.ratFunc B) (RatFunc.X : RatFunc B) =
      (1 : ℤ) • WeilDivisor.ofPoint (Place.infty B) := by
  simpa using poleDivisor_sub_algebraMap_of_ord_infty (IsFunctionField.ratFunc B)
    (by decide : 0 < 1) (by rw [Place.ord_infty, RatFunc.intDegree_X]; rfl) (fun Q hQ ↦
      Q.mem_integers_iff_ord_nonneg.mp
        (by_contra fun h ↦ hQ (Place.X_notMem_integers_iff_eq_infty.mp h))) 0

private theorem isInformationSet_ratFunc_zero {B : Type*} [Field B] {n : ℕ}
    (hn : 0 < n) {P : Fin n → Place B (RatFunc B)} (hP : ∀ j, (P j).degree = 1)
    (hG0 : ∀ j, (0 : Divisor B (RatFunc B)).coeff (P j) = 0) :
    IsInformationSet (Divisor.goppaEvalCode hP hG0) ({⟨0, hn⟩} : Set (Fin n)) := by
  let u1 : riemannRochSpace (0 : Divisor B (RatFunc B)) :=
    ⟨1, one_mem_riemannRochSpace_iff.mpr le_rfl⟩
  have hconst : ∀ c : Divisor.goppaEvalCode hP hG0, ∃ a : B, ∀ j, (c : Fin n → B) j = a := by
    rintro ⟨v, hv⟩; obtain ⟨g, hg⟩ := Divisor.mem_goppaEvalCode_iff.mp hv
    obtain ⟨q, hqd, hqe⟩ := mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mp
      ((zero_smul ℤ (WeilDivisor.ofPoint (Place.infty B))).symm ▸ g.2 :
        (g : RatFunc B) ∈ riemannRochSpace ((0 : ℤ) • WeilDivisor.ofPoint (Place.infty B)))
    refine ⟨q.coeff 0, fun j ↦ ?_⟩; change v j = q.coeff 0
    rw [← hg, Divisor.goppaEvalLinearMap_apply, show (⟨(g : RatFunc B),
      Divisor.mem_integers_of_mem_riemannRochSpace (hG0 j) g.2⟩ : (P j).integers) =
      algebraMap B (P j).integers (q.coeff 0) from Subtype.ext (by
        rw [← hqe, eq_C_of_degree_le_zero hqd]; simp [RatFunc.algebraMap_C]),
      AlgHom.commutes]; rfl
  rw [isInformationSet_def]
  refine ⟨fun c₁ c₂ h ↦ Subtype.ext (funext fun j ↦ ?_), fun w ↦ ⟨⟨Divisor.goppaEvalLinearMap
      hP hG0 (w ⟨⟨0, hn⟩, rfl⟩ • u1), Divisor.mem_goppaEvalCode_iff.mpr ⟨_, rfl⟩⟩,
      funext fun j ↦ ?_⟩⟩
  · obtain ⟨a₁, ha₁⟩ := hconst c₁; obtain ⟨a₂, ha₂⟩ := hconst c₂
    rw [ha₁ j, ha₂ j, ← ha₁ ⟨0, hn⟩, ← ha₂ ⟨0, hn⟩]; exact congrFun h ⟨⟨0, hn⟩, rfl⟩
  · dsimp; rw [map_smul, Pi.smul_apply, smul_eq_mul, Divisor.goppaEvalLinearMap_apply,
      show (⟨(u1 : RatFunc B), _⟩ : (P j.1).integers) = 1 from rfl, map_one, mul_one]
    exact congrArg w (Subtype.ext (Fin.ext (by simp [Set.mem_singleton_iff.mp j.2]))).symm

private theorem hammingNorm_single_ne_zero {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Zero α] [DecidableEq α] (i : ι) {v : α} (hv : v ≠ 0) :
    hammingNorm (Pi.single (M := fun _ ↦ α) i v) = 1 := by
  classical
  rw [hammingNorm, show Finset.univ.filter (fun j ↦ Pi.single (M := fun _ ↦ α) i v j ≠ 0) =
    {i} from by ext j; by_cases hj : j = i <;> simp [hj, hv], Finset.card_singleton]

private theorem fin_natCast_zmod_inj {p n : ℕ} (hnp : n ≤ p) :
    Function.Injective (fun j : Fin n ↦ (j.1 : ZMod p)) := fun i j hij ↦ Fin.ext (by
  have hv := congrArg ZMod.val hij
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hnp),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le j.2 hnp)] at hv)

private theorem ratFunc_finPlace_specs (p n : ℕ) [Fact (Nat.Prime p)] (hn : n ≤ p) :
    let P : Fin n → Place (ZMod p) (RatFunc (ZMod p)) :=
      fun j ↦ Place.adicOfIrreducible (irreducible_X_sub_C (j.1 : ZMod p))
    Function.Injective P ∧ (∀ j, (P j).degree = 1) ∧ (∀ j, P j ≠ Place.infty (ZMod p)) :=
  ⟨Place.adicOfIrreducible_X_sub_C_injective.comp (fin_natCast_zmod_inj hn),
    fun _ ↦ Place.degree_adicOfIrreducible_X_sub_C _, fun _ ↦ Place.adicOfIrreducible_ne_infty _⟩

end SharedHelpers

section Erratum1SubcodeMinus

/-- Counterexample to Proposition `\label{P:subcode}` (`FDONTC.tex` line 177):
on `B = ZMod 2`, `K = RatFunc B`, `l = 2, m = 1`, `G = 0`, `p 0 = RatFunc.X`,
`f = ν 1 • 1 ∈ L_2(0)`, the virtual projection `T_0(f) = RatFunc.X` does NOT lie in
`L(G - (l - m)(p_t)_∞) = L(-P_∞) = ⊥` and `ev(T_0(f))` does NOT lie in
`C(D, G - (l - m)(p_0)_∞) = ⊥`. -/
theorem erratum_subcode_minus_counterexample :
    let B : Type := ZMod 2
    let K : Type := RatFunc B
    let hK : IsFunctionField B K := IsFunctionField.ratFunc B
    let P : Fin 2 → Place B K :=
      ![Place.adicOfIrreducible (irreducible_X_sub_C (0 : B)),
        Place.adicOfIrreducible (irreducible_X_sub_C (1 : B))]
    let G : Divisor B K := 0
    let p : Fin 1 → K := ![RatFunc.X]
    ∃ (F K_l : Type) (_ : Field F) (_ : Field K_l) (_ : Algebra B F) (_ : Algebra F K_l)
      (_ : Algebra B K_l) (_ : Algebra K K_l) (_ : IsScalarTower B F K_l)
      (_ : IsScalarTower B K K_l) (_ : Algebra.IsIntegral K K_l) (_ : Algebra.IsSeparable B F)
      (_ : ∀ Q : Place B K, Finite {Q' : Place F K_l // Q'.restrict B K = Q})
      (hcc : constantCompositum K F K_l = ⊤) (ζ ν : Fin 2 → F),
      IsTraceDualPair B ζ ν ∧
      ∃ (hexK : IsIntegrallyClosedIn B K)
        (hP : ∀ j, (P j).degree = 1) (hG : ∀ j, G.coeff (P j) = 0)
        (hpP : ∀ j, p 0 ∈ (P j).integers)
        (hG_minus : ∀ j, (G - ((2 - 1 : ℕ) : ℤ) • poleDivisor hK (p 0)).coeff (P j) = 0)
        (f : riemannRochSpace (Divisor.conorm F K_l G)),
        virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ p 0 f = RatFunc.X ∧
        virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ p 0 f ∉
          riemannRochSpace (G - ((2 - 1 : ℕ) : ℤ) • poleDivisor hK (p 0)) ∧
        virtualProjEvalLinearMap hexK hcc hK hP hG (by decide : 1 ≤ 2) ζ p 0 hpP f ∉
          Divisor.goppaEvalCode (G := G - ((2 - 1 : ℕ) : ℤ) • poleDivisor hK (p 0))
            hP hG_minus := by
  intro B K hK P G p
  obtain ⟨F, K_l, _, _, _, _, _, _, _, _, hint, hsep, hplace, _, _, hcc, _, ζ, ν, hDual⟩ :=
    exists_constantExt_traceDualPair B K hK (by decide : 0 < 2)
  have hexK : IsIntegrallyClosedIn B K := isIntegrallyClosedIn_ratFunc
  have hP (j : Fin 2) : (P j).degree = 1 := by
    fin_cases j <;> exact Place.degree_adicOfIrreducible_X_sub_C _
  have hPne (j : Fin 2) : P j ≠ Place.infty B := by
    fin_cases j <;> exact Place.adicOfIrreducible_ne_infty _
  have hpP (j : Fin 2) : p 0 ∈ (P j).integers := by
    fin_cases j <;> exact Place.X_mem_integers_adicOfIrreducible _
  have hG_minus_eq : G - ((2 - 1 : ℕ) : ℤ) • poleDivisor hK (p 0) =
      -WeilDivisor.ofPoint (Place.infty B) := by
    rw [show p 0 = RatFunc.X from rfl, poleDivisor_ratFunc_X B]; simp [G]
  have hbot : riemannRochSpace (G - ((2 - 1 : ℕ) : ℤ) • poleDivisor hK (p 0)) = ⊥ :=
    riemannRochSpace_eq_bot_of_degree_neg hK
      (by rw [hG_minus_eq, map_neg, Divisor.degree_ofPoint, Place.degree_infty]; decide)
  let u1 : riemannRochSpace G := ⟨1, one_mem_riemannRochSpace_iff.mpr le_rfl⟩
  let f : riemannRochSpace (Divisor.conorm F K_l G) :=
    ⟨ν 1 • algebraMap K K_l u1.1, smul_mem_conorm_riemannRochSpace hcc hK (ν 1) u1.2⟩
  have hG (j : Fin 2) : G.coeff (P j) = 0 := by simp [G]
  have hTf : virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ p 0 f = RatFunc.X := by
    rw [virtualProjFun_dual1_two_one hexK hcc hK hDual p u1]; simp [u1, p]
  refine ⟨F, K_l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hint, hsep, hplace, hcc, ζ, ν, hDual, hexK, hP,
    hG, hpP, fun j ↦ by rw [hG_minus_eq, WeilDivisor.coeff_neg,
      WeilDivisor.coeff_ofPoint_of_ne (hPne j), neg_zero], f, hTf,
    by rw [hTf, hbot, Submodule.mem_bot]; exact RatFunc.X_ne_zero, fun hmem ↦ by
      obtain ⟨g, hg⟩ := Divisor.mem_goppaEvalCode_iff.mp hmem; have h1 := congrFun hg 1
      rw [show g = 0 from Subtype.ext ((Submodule.mem_bot B).mp (hbot ▸ g.2)), map_zero,
        Pi.zero_apply, virtualProjEvalLinearMap_apply, evalAtRational_eq_of_eq (hP 1) hTf _
          (hpP 1), show (P 1).evalAtRational (hP 1) ⟨RatFunc.X, hpP 1⟩ = 1 from
            Place.evalAtRational_X_adicOfIrreducible_X_sub_C _] at h1
      exact zero_ne_one h1⟩

end Erratum1SubcodeMinus

section Erratum2RecoverPointwise

/-- Counterexample to pointwise Theorem `\label{T:recover1}` and Corollary `\label{C:recover2}`
(`FDONTC.tex` lines 222–226, 261–264): on `B = ZMod 2`, `K = RatFunc B`, `l = 3, m = 2`,
`G = P_∞`, `I = Set.univ = {0} ∪ {1}` is an information set of `C_3(P_∞, P_0 + P_1)` with
`|I| ≥ deg G` and `(P_0 + P_1) - G` non-principal, yet `f = 0` and `f' = ν 1 • (x - 1)` in
`L_3(P_∞)` satisfy `f ≠ f'` and `ev(f) ≠ ev(f')` while `(T_t(f))(P_j) = (T_t(f'))(P_j)` for all
`t : Fin 2` and `j : Fin 2`. -/
theorem erratum_recover_pointwise_counterexample :
    let B : Type := ZMod 2
    let K : Type := RatFunc B
    let hK : IsFunctionField B K := IsFunctionField.ratFunc B
    let P_inf : Place B K := Place.infty B
    let P : Fin 2 → Place B K :=
      ![Place.adicOfIrreducible (irreducible_X_sub_C (0 : B)),
        Place.adicOfIrreducible (irreducible_X_sub_C (1 : B))]
    let G : Divisor B K := WeilDivisor.ofPoint P_inf
    let A : Fin 2 → Set (Fin 2) := ![{0}, {1}]
    let p : Fin 2 → K := ![RatFunc.X, RatFunc.X - 1]
    let I : Set (Fin 2) := Set.univ
    ∃ (F K_l : Type) (_ : Field F) (_ : Field K_l) (_ : Algebra B F) (_ : Algebra F K_l)
      (_ : Algebra B K_l) (_ : Algebra K K_l) (_ : IsScalarTower B F K_l)
      (_ : IsScalarTower B K K_l) (_ : Algebra.IsIntegral K K_l) (_ : Algebra.IsSeparable B F)
      (_ : ∀ Q : Place B K, Finite {Q' : Place F K_l // Q'.restrict B K = Q})
      (hcc : constantCompositum K F K_l = ⊤) (ζ ν : Fin 3 → F),
      IsTraceDualPair B ζ ν ∧
      ∃ (hexK : IsIntegrallyClosedIn B K)
        (hP : ∀ j, (P j).degree = 1) (hG : ∀ j, G.coeff (P j) = 0)
        (hpP : ∀ t j, p t ∈ (P j).integers),
        (I ⊆ ⋃ t : Fin 2, A t) ∧
        (∀ t j, j ∈ A t → (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0) ∧
        IsInformationSet (extensionAGCode hK hexK hcc hP hG) I ∧
        Divisor.degree G ≤ (Finset.univ : Finset (Fin 2)).card ∧
        ¬ (Place.orderSystem hK).LinearlyEquivalent
          (∑ j : Fin 2, WeilDivisor.ofPoint (P j)) G ∧
        ∃ f f' : riemannRochSpace (Divisor.conorm F K_l G),
          f ≠ f' ∧
          Divisor.goppaEvalLinearMap
            (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
            (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f ≠
          Divisor.goppaEvalLinearMap
            (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
            (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' ∧
          ∀ t j : Fin 2,
            (P j).evalAtRational (hP j)
              ⟨virtualProjFun hexK hcc hK (by decide : 2 ≤ 3) ζ p t f,
                virtualProjFun_mem_integers hexK hcc hK (by decide : 2 ≤ 3) ζ p t f
                  (hG j) (hpP t j)⟩ =
            (P j).evalAtRational (hP j)
              ⟨virtualProjFun hexK hcc hK (by decide : 2 ≤ 3) ζ p t f',
                virtualProjFun_mem_integers hexK hcc hK (by decide : 2 ≤ 3) ζ p t f'
                  (hG j) (hpP t j)⟩ := by
  intro B K hK P_inf P G A p I
  obtain ⟨F, K_l, _, _, _, _, _, _, _, _, hint, hsep, hplace, _, _, hcc, _, ζ, ν, hDual⟩ :=
    exists_constantExt_traceDualPair B K hK (by decide : 0 < 3)
  have hexK : IsIntegrallyClosedIn B K := isIntegrallyClosedIn_ratFunc
  have hP (j : Fin 2) : (P j).degree = 1 := by
    fin_cases j <;> exact Place.degree_adicOfIrreducible_X_sub_C _
  have hPne (j : Fin 2) : P j ≠ P_inf := by
    fin_cases j <;> exact Place.adicOfIrreducible_ne_infty _
  have hG (j : Fin 2) : G.coeff (P j) = 0 := WeilDivisor.coeff_ofPoint_of_ne (hPne j)
  have hx1_alg : (RatFunc.X - 1 : K) = algebraMap B[X] (RatFunc B) (X - 1) := by
    rw [map_sub, map_one, RatFunc.algebraMap_X]
  have hp_poly (t : Fin 2) : p t = algebraMap B[X] (RatFunc B) (![X, X - 1] t) := by
    fin_cases t <;> [exact RatFunc.algebraMap_X.symm; exact hx1_alg]
  have hpP (t j : Fin 2) : p t ∈ (P j).integers := by
    rw [hp_poly t]; fin_cases j <;> exact ratFunc_poly_mem_integers_adic _ (![X, X - 1] t)
  have hAnn (t j : Fin 2) (hj : j ∈ A t) : (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0 := by
    fin_cases t <;> fin_cases j <;> dsimp at * <;> simp [A] at hj
    · exact (evalAtRational_ratFunc_poly_eq 0 X rfl (hP 0) (hp_poly 0) _).trans (by simp)
    · exact (evalAtRational_ratFunc_poly_eq 1 (X - 1) rfl (hP 1) (hp_poly 1) _).trans (by simp)
  have hG1 : G = ((1 : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf := by simp [G]
  have hx1mem : RatFunc.X - 1 ∈ riemannRochSpace G := hG1 ▸ hx1_alg ▸
    ratFunc_poly_mem_riemannRochSpace (X - 1) (by simpa using natDegree_X_sub_C_le (1 : B))
  have hcode_top : Divisor.goppaEvalCode hP hG = ⊤ := Submodule.eq_top_iff'.mpr fun v ↦ by
    have hc1 : (fun _ : Fin 2 ↦ (1 : B)) ∈ Divisor.goppaEvalCode hP hG :=
      Divisor.mem_goppaEvalCode_iff.mpr ⟨⟨1, one_mem_riemannRochSpace_iff.mpr
        (WeilDivisor.ofPoint_nonneg P_inf)⟩, funext fun j ↦ by
        rw [Divisor.goppaEvalLinearMap_apply]; exact map_one _⟩
    have hcX : ![0, (1 : B)] ∈ Divisor.goppaEvalCode hP hG :=
      Divisor.mem_goppaEvalCode_iff.mpr ⟨⟨RatFunc.X, hG1 ▸ (RatFunc.algebraMap_X.symm :
          (RatFunc.X : K) = algebraMap B[X] K X) ▸ ratFunc_poly_mem_riemannRochSpace X
            (by simp)⟩, funext fun j ↦ by
        rw [Divisor.goppaEvalLinearMap_apply]
        fin_cases j <;> exact Place.evalAtRational_X_adicOfIrreducible_X_sub_C _⟩
    exact (show v = v 0 • (fun _ : Fin 2 ↦ (1 : B)) + (v 1 - v 0) • ![0, (1 : B)] by
      ext j; fin_cases j <;> simp) ▸ add_mem (Submodule.smul_mem _ _ hc1)
        (Submodule.smul_mem _ _ hcX)
  have hInfo : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I := by
    rw [isInformationSet_extensionAGCode_iff, isInformationSet_def]
    exact ⟨fun x y hxy ↦ Subtype.ext (funext fun j ↦ congrFun hxy ⟨j, trivial⟩),
      fun w ↦ ⟨⟨fun j ↦ w ⟨j, trivial⟩, hcode_top ▸ Submodule.mem_top⟩, funext fun _ ↦ rfl⟩⟩
  have hnp : ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j : Fin 2, WeilDivisor.ofPoint (P j)) G := fun hlin ↦ by
    have hdeq := Divisor.degree_eq_of_linearlyEquivalent hK hlin
    rw [map_sum, Fin.sum_univ_two, Divisor.degree_ofPoint, Divisor.degree_ofPoint, hP 0, hP 1,
      show G = WeilDivisor.ofPoint P_inf from rfl, Divisor.degree_ofPoint,
      show P_inf = Place.infty B from rfl, Place.degree_infty] at hdeq; norm_num at hdeq
  let u : riemannRochSpace G := ⟨RatFunc.X - 1, hx1mem⟩
  let f' : riemannRochSpace (Divisor.conorm F K_l G) :=
    ⟨ν 1 • algebraMap K K_l u.1, smul_mem_conorm_riemannRochSpace hcc hK (ν 1) u.2⟩
  have hf_ne : (0 : riemannRochSpace (Divisor.conorm F K_l G)) ≠ f' := fun heq ↦ by
    have hcoe : (0 : K_l) = ν 1 • algebraMap K K_l (RatFunc.X - 1) := congrArg Subtype.val heq
    rw [Algebra.smul_def, eq_comm, mul_eq_zero] at hcoe
    exact hcoe.elim (fun h ↦ dual_basis_ne_zero hDual 1 ((algebraMap F K_l).injective
        (h.trans (map_zero _).symm)))
      (fun h ↦ (by simpa using RatFunc.X_sub_C_ne_zero (1 : B) : (RatFunc.X - 1 : K) ≠ 0)
        ((algebraMap K K_l).injective (h.trans (map_zero _).symm)))
  have hev_ne : Divisor.goppaEvalLinearMap (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
      (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) 0 ≠
      Divisor.goppaEvalLinearMap (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' := fun heq ↦ by
    have h0 := congrFun heq 0; rw [map_zero, Pi.zero_apply,
      Divisor.goppaEvalLinearMap_apply] at h0
    change 0 = (liftRationalPlace hK hcc (hP 0)).evalAtRational _ _ at h0; dsimp only [f'] at h0
    have hu0 : (P 0).evalAtRational (hP 0)
        ⟨u.1, Divisor.mem_integers_of_mem_riemannRochSpace (hG 0) u.2⟩ = -1 :=
      (evalAtRational_ratFunc_poly_eq 0 (X - 1) rfl (hP 0) hx1_alg _).trans (by simp)
    rw [evalAtRational_lift_smul_rr hexK hcc hK (hP 0) (hG 0) (ν 1) u, hu0,
      map_neg, map_one, mul_neg, mul_one] at h0
    exact dual_basis_ne_zero hDual 1 (neg_eq_zero.mp h0.symm)
  have hTf' (t : Fin 2) : virtualProjFun hexK hcc hK (by decide : 2 ≤ 3) ζ p t f' =
      if t = 0 then (RatFunc.X - 1) * RatFunc.X else 0 := by
    rw [virtualProjFun_def, Fin.sum_univ_one]
    change (sProj hexK hcc hK ζ ⟨3 - 2 + t.1, _⟩ ⟨ν 1 • algebraMap K K_l u.1, _⟩ : K) * p t ^ 1 +
      (sProj hexK hcc hK ζ ⟨0, by decide⟩ ⟨ν 1 • algebraMap K K_l u.1, _⟩ : K) * p t ^ 0 = _
    rw [sProj_dual_smul_liftRiemannRochSection hexK hcc hK hDual _ 1 u,
      sProj_dual_smul_liftRiemannRochSection hexK hcc hK hDual _ 1 u]
    fin_cases t <;> simp [Fin.ext_iff, u, p]
  refine ⟨F, K_l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hint, hsep, hplace, hcc, ζ, ν, hDual, hexK, hP,
    hG, hpP, fun j _ ↦ Set.mem_iUnion.mpr ⟨j, by fin_cases j <;> simp [A]⟩, hAnn, hInfo,
    by rw [Divisor.degree_ofPoint, Place.degree_infty]; decide, hnp, 0, f', hf_ne, hev_ne,
    fun t j ↦ ?_⟩
  rw [evalAtRational_virtualProjFun_zero hexK hcc hK (hP j) _ ζ p t, eq_comm]
  fin_cases t <;> dsimp
  · have ht0 : virtualProjFun hexK hcc hK (by decide : 2 ≤ 3) ζ p 0 f' =
        algebraMap B[X] (RatFunc B) ((X - 1) * X) := by
      simp [hTf' 0, map_mul, RatFunc.algebraMap_X]
    fin_cases j
    · exact (evalAtRational_ratFunc_poly_eq 0 ((X - 1) * X) rfl (hP 0) ht0 _).trans (by simp)
    · exact (evalAtRational_ratFunc_poly_eq 1 ((X - 1) * X) rfl (hP 1) ht0 _).trans (by simp)
  · exact evalAtRational_eq_zero_of_eq (hP j) ((hTf' 1).trans (by simp)) _

end Erratum2RecoverPointwise

section Erratum3KummerCorollary

private theorem f9_exists_prim :
    ∃ ω : GaloisField 3 2, ω ≠ 0 ∧ ω ^ 2 ≠ 1 ∧ ω ^ 2 ≠ -1 ∧ ω ^ 2 ≠ ω ∧ ω ^ 2 ≠ -ω ^ 2 ∧
      ω ^ 4 = -1 ∧ ω ^ 3 + ω = 1 := by
  classical
  let F9 := GaloisField 3 2; let _ := Fintype.ofFinite F9
  have hchar : (3 : F9) = 0 := CharP.cast_eq_zero F9 3
  have hm1_ne1 : (-1 : F9) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination hchar + h)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := F9ˣ)
  have hord : orderOf g = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; decide
  have hg4 : (g : F9) ^ 4 = -1 := (sq_eq_one_iff.mp (by
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, show 4 * 2 = 8 from rfl, ← hord,
      pow_orderOf_eq_one, Units.val_one])).resolve_left fun h ↦ pow_ne_one_of_lt_orderOf (n := 4)
    (by decide) (by rw [hord]; decide) (Units.ext (by rw [Units.val_pow_eq_pow_val, h]; rfl))
  have hsum_sq : ((g : F9) ^ 3 + g) ^ 2 = 1 := by
    linear_combination ((g : F9) ^ 2 + 2) * hg4 - hchar
  obtain ⟨ω, hω4, hω3⟩ : ∃ ω : F9, ω ^ 4 = -1 ∧ ω ^ 3 + ω = 1 := (sq_eq_one_iff.mp hsum_sq).elim
    (fun h ↦ ⟨g, hg4, h⟩)
    (fun h ↦ ⟨-(g : F9), by linear_combination hg4, by linear_combination -h⟩)
  have hω0 : ω ≠ 0 := fun h ↦
    hm1_ne1 (by rw [h, zero_pow (by decide)] at hω4; linear_combination -2 * hω4)
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h ↦ hm1_ne1 (by linear_combination -hω4 + (ω ^ 2 + 1) * h)
  exact ⟨ω, hω0, hω2_ne1, fun h ↦ hm1_ne1 (by linear_combination -hω4 + (ω ^ 2 - 1) * h),
    fun h ↦ hω2_ne1 (by rw [h]; exact mul_right_cancel₀ hω0 (by linear_combination h)),
    fun h ↦ pow_ne_zero 2 hω0 (by linear_combination hchar * ω ^ 2 - h), hω4, hω3⟩

private theorem hermitianQ3_fiber_x0_pt {K : Type} [Field K] [Algebra (GaloisField 3 2) K]
    {x y : K} (hHerm : IsHermitianCoordinates (GaloisField 3 2) 3 x y) :
    let F9 := GaloisField 3 2; let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
    ∃ P00 : Place F9 K,
      (Place.adicOfIrreducible (irreducible_X_sub_C (0 : F9))).ord
        (RatFunc.X ^ 3 + RatFunc.X) = 1 ∧
      Module.finrank (RatFunc F9) K = 4 ∧ P00.degree = 1 ∧ P00.ord x = 1 ∧ P00.ord y = 4 := by
  let F9 := GaloisField 3 2; let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have hy_alg : y = algebraMap (RatFunc F9) K RatFunc.X :=
    (algebraMap_ratFuncAlgebraOfTranscendental_X hHerm.transcendental_y).symm
  let u_rat : RatFunc F9 := RatFunc.X ^ 3 + RatFunc.X
  have hu_eq : x ^ 4 = algebraMap (RatFunc F9) K u_rat := by
    rw [map_add, map_pow, ← hy_alg]; exact hHerm.equation.symm
  let Q0 : Place F9 (RatFunc F9) := Place.adicOfIrreducible (irreducible_X_sub_C (0 : F9))
  have hX21_alg : (RatFunc.X ^ 2 + 1 : RatFunc F9) = algebraMap F9[X] _ (X ^ 2 + 1) := by
    rw [map_add, map_pow, map_one, RatFunc.algebraMap_X]
  have hX21_ne : (RatFunc.X ^ 2 + 1 : RatFunc F9) ≠ 0 := hX21_alg ▸
    ratFunc_algebraMap_ne_zero fun h ↦ by simpa using congrArg (eval (0 : F9)) h
  have hX21_ord : Q0.ord (RatFunc.X ^ 2 + 1 : RatFunc F9) = 0 := by
    rw [hX21_alg, Place.ord_adicOfIrreducible_algebraMap,
      multiplicity_eq_zero_of_not_dvd (dvd_iff_isRoot.not.mpr (by simp))]; rfl
  have hX_ord : Q0.ord (RatFunc.X : RatFunc F9) = 1 :=
    (by simp : (RatFunc.X : RatFunc F9) = RatFunc.X - RatFunc.C 0) ▸
      Place.ord_adicOfIrreducible_X_sub_C_self 0
  have hQ0_ord : Q0.ord u_rat = 1 := by
    rw [show u_rat = RatFunc.X * (RatFunc.X ^ 2 + 1) by dsimp [u_rat]; ring,
      Q0.ord_mul RatFunc.X_ne_zero hX21_ne, hX_ord, hX21_ord, add_zero]
  have hfr : Module.finrank (RatFunc F9) K = 4 :=
    Q0.valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one
      (adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hHerm.transcendental_y hHerm.adjoin_eq_top)
      hu_eq (by rw [Place.ord_valuation, hQ0_ord]; simp)
  have _ : FiniteDimensional (RatFunc F9) K :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; decide)
  obtain ⟨P00, hres⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc F9) hHerm.isFunctionField Q0
  change P00.restrict F9 (RatFunc F9) = Q0 at hres
  have htot := Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one F9 (RatFunc F9) hfr hu_eq
    (by decide) (by rw [hres, hQ0_ord]; simp)
  refine ⟨P00, hQ0_ord, hfr, ?_,
    by rw [Place.ord_eq_of_pow_eq_of_gcd_ord_eq_one F9 (RatFunc F9) hfr hu_eq (by decide)
        (by rw [hres, hQ0_ord]; simp), hres, hQ0_ord],
    by rw [hy_alg, Place.ord_algebraMap_restrict F9 (RatFunc F9) P00, hres,
        (Place.isTotallyRamified_iff (RatFunc F9)).mp htot, hfr, hX_ord]; norm_num⟩
  have hm := Place.degree_eq_degree_restrict_mul_relativeDegree F9 (RatFunc F9) P00
  rwa [Place.relativeDegree_eq_one_of_isTotallyRamified F9 (RatFunc F9) htot, mul_one, hres,
    Place.degree_adicOfIrreducible_X_sub_C] at hm

private theorem hermitianQ3_fiber_y {K : Type} [Field K] [Algebra (GaloisField 3 2) K]
    {x y : K} (hHerm : IsHermitianCoordinates (GaloisField 3 2) 3 x y)
    (hQ0_ord : (Place.adicOfIrreducible (irreducible_X_sub_C (0 : GaloisField 3 2))).ord
      (RatFunc.X ^ 3 + RatFunc.X) = 1)
    (hfr : let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
      Module.finrank (RatFunc (GaloisField 3 2)) K = 4)
    {u : Fin 4 → GaloisField 3 2} (hu_inj : Function.Injective u) (hu4 : ∀ i, u i ^ 4 = 1)
    (hu0 : u 0 = 1) {a b : GaloisField 3 2} (ha0 : a ≠ 0) (hb : b ^ 3 + b = a ^ 4) :
    ∃ Pab : Place (GaloisField 3 2) K, Pab.degree = 1 ∧
      1 ≤ Pab.ord (x - algebraMap (GaloisField 3 2) K a) ∧
      Pab.ord (y - algebraMap (GaloisField 3 2) K b) = 1 := by
  let F9 := GaloisField 3 2; let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have _ : FiniteDimensional (RatFunc F9) K :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; decide)
  have hy_alg : y = algebraMap (RatFunc F9) K RatFunc.X :=
    (algebraMap_ratFuncAlgebraOfTranscendental_X hHerm.transcendental_y).symm
  let u_rat : RatFunc F9 := RatFunc.X ^ 3 + RatFunc.X
  have hu_eq : x ^ 4 = algebraMap (RatFunc F9) K u_rat := by
    rw [map_add, map_pow, ← hy_alg]; exact hHerm.equation.symm
  let Qb : Place F9 (RatFunc F9) := Place.adicOfIrreducible (irreducible_X_sub_C b)
  let y_int : Qb.integers := ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible _⟩
  let φb : Qb.integers[X] := X ^ 4 - C (y_int ^ 3 + y_int)
  have hmin_b : φb.map (algebraMap Qb.integers (RatFunc F9)) = minpoly (RatFunc F9) x := by
    let Q0 : Place F9 (RatFunc F9) := Place.adicOfIrreducible (irreducible_X_sub_C (0 : F9))
    have hirr := Q0.valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one (n := 4) (by decide)
      (by rw [Place.ord_valuation, hQ0_ord]; simp)
    rw [show φb.map (algebraMap Qb.integers (RatFunc F9)) = X ^ 4 - C u_rat by
      simp [φb, u_rat, y_int]]
    exact minpoly.eq_of_irreducible_of_monic hirr
      (by rw [map_sub, aeval_X_pow, aeval_C, hu_eq, sub_self])
      (monic_X_pow_sub_C u_rat (by decide))
  let res := IsLocalRing.residue Qb.integers
  have hφ_res : φb.map res = X ^ 4 - C (algebraMap F9 Qb.ResidueField (a ^ 4)) := by
    simp only [φb, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [map_add, map_pow, Place.residue_X_adicOfIrreducible_X_sub_C b, ← map_pow, ← map_add, hb]
  let r : Fin 4 → F9 := fun i ↦ u i * a
  have hpt (i : Fin 4) : ∃ Pi : Place F9 K, Pi.restrict F9 (RatFunc F9) = Qb ∧
      Pi.valuation (x - algebraMap F9 K (r i)) < 1 := by
    let gi : Qb.integers[X] := X - C (algebraMap F9 Qb.integers (r i))
    have hgi_map : gi.map res = X - C (algebraMap F9 Qb.ResidueField (r i)) := by
      simp [gi, res, IsScalarTower.algebraMap_apply F9 Qb.integers Qb.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq]
    have hroot : (φb.map res).IsRoot (algebraMap F9 Qb.ResidueField (r i)) := by
      rw [hφ_res, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, ← map_pow, mul_pow, hu4 i,
        one_mul, sub_self]
    obtain ⟨Pi, hPi_res, hPi_val, -⟩ := Place.exists_restrict_eq_of_irreducible_map_residue
      (k' := F9) (IsFunctionField.ratFunc F9) Qb x hmin_b
      (hgi_map ▸ irreducible_X_sub_C _) (hgi_map ▸ dvd_iff_isRoot.mpr hroot)
    exact ⟨Pi, hPi_res,
      by rwa [map_sub, Place.integersEval_X, Place.integersEval_algebraMap] at hPi_val⟩
  choose P' hP'_res hP'_val using hpt
  have hP'_inj : Function.Injective P' := fun i j hij ↦ hu_inj (mul_right_cancel₀ ha0
    (Place.eq_of_valuation_sub_lt_one (P' j) (hij ▸ hP'_val i) (hP'_val j)))
  classical
  let S4 : Finset (Place F9 K) := Finset.univ.image P'
  have hpos (Q : Place F9 K) :
      1 ≤ Place.ramificationIdx (RatFunc F9) Q * Place.relativeDegree F9 (RatFunc F9) Q :=
    Nat.mul_pos (Place.ramificationIdx_pos _ Q) (Place.one_le_relativeDegree F9 _ Q)
  have hmul1 : Place.ramificationIdx (RatFunc F9) (P' 0) *
      Place.relativeDegree F9 (RatFunc F9) (P' 0) = 1 := by
    have hS4 := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F9 (RatFunc F9) Qb S4
      fun Q hQ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ; exact hP'_res i
    have hcard : S4.card = 4 := (Finset.card_image_of_injective _ hP'_inj).trans (by simp)
    have hsum_eq := le_antisymm
      (hS4.trans (by rw [hfr, ← mul_one 4, ← hcard, ← smul_eq_mul, ← Finset.sum_const]))
      (Finset.sum_le_sum fun Q _ ↦ hpos Q)
    exact ((Finset.sum_eq_sum_iff_of_le fun Q _ ↦ hpos Q).mp hsum_eq.symm
      (P' 0) (Finset.mem_image_of_mem _ (Finset.mem_univ 0))).symm
  refine ⟨P' 0, ?_, ?_, ?_⟩
  · have hm := Place.degree_eq_degree_restrict_mul_relativeDegree F9 (RatFunc F9) (P' 0)
    rwa [hP'_res 0, Place.degree_adicOfIrreducible_X_sub_C b,
      Nat.eq_one_of_mul_eq_one_left hmul1, mul_one] at hm
  · have hne0 : x - algebraMap F9 K a ≠ 0 :=
      fun h0 ↦ hHerm.transcendental_x ((sub_eq_zero.mp h0) ▸ isAlgebraic_algebraMap a)
    have := ((P' 0).valuation_lt_one_iff_ord_pos hne0).mp
      ((by simp [r, hu0] : r 0 = a) ▸ hP'_val 0)
    change 1 ≤ (P' 0).ord (x - algebraMap F9 K a); omega
  · have hyb : y - algebraMap F9 K b = algebraMap (RatFunc F9) K (RatFunc.X - RatFunc.C b) := by
      rw [map_sub, ← hy_alg, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply F9 (RatFunc F9) K]
    rw [hyb, Place.ord_algebraMap_restrict F9 (RatFunc F9) (P' 0), hP'_res 0,
      Nat.eq_one_of_mul_eq_one_right hmul1, Nat.cast_one, one_mul]
    exact Place.ord_adicOfIrreducible_X_sub_C_self b

private theorem finrank_rr_zsmul_ofPoint_eq {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K) {P_inf : Place B K}
    (hPinf : P_inf.degree = 1) {d : ℕ} (hd : 2 * genus B K - 1 ≤ (d : ℤ)) :
    let _ := finiteDimensional_riemannRochSpace hK ((d : ℤ) • WeilDivisor.ofPoint P_inf)
    Module.finrank B (riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P_inf)) =
      Int.toNat ((d : ℤ) + 1 - genus B K) := by
  have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hexK
    (D := (d : ℤ) • WeilDivisor.ofPoint P_inf)
    (by rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hPinf]; simpa using hd)
  rw [Divisor.dim_def, Divisor.degree_zsmul, Divisor.degree_ofPoint, hPinf] at hdim
  simp only [Nat.cast_one, mul_one] at hdim; omega

/-- Counterexample to Corollary to Theorem `\label{T:alt}` part (1) (`FDONTC.tex` lines 332–340):
on `B = GaloisField 3 2`, `y^3 + y = x^4` (`q = 3, r = 1, u = 4`), `l = 2, m = 1`, `β = 4`,
`n = 3 < β` with `P = ![P_{0,0}, P_{1,-1}, P_{ω,-ω}]`, `A' 0 = {0}`, `p 0 = x`, and
`f = ν 1 • x ∈ L_2(4 P_∞)`: the claimed bound `β + q^{r-1} |A'_0| (l - m) = 5` fails because
`T_0(f) = x^2 ∉ L(5 P_∞)` AND `ev_D(T_0(f)) ∉ C(D, 5 P_∞)` (since `dim L(5 P_∞) = 3` and
`L(5 P_∞) = span{1, x, y}`). -/
theorem erratum_kummer_corollary_q_pow_counterexample :
    let B : Type := GaloisField 3 2
    ∃ (K : Type) (_ : Field K) (_ : Algebra B K) (x y : K)
      (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K)
      (P_inf : Place B K) (P : Fin 3 → Place B K),
      IsHermitianCoordinates B 3 x y ∧
      IsLinearizedKummerCoordinates B 3 1 4 ![1, 1] x y ∧
      Function.Injective P ∧
      (3 : ℤ) < (4 : ℤ) ∧
      (4 : ℤ) + ((3 ^ (1 - 1) * ({(0 : B)} : Finset B).card * (2 - 1) : ℕ) : ℤ) = 5 ∧
      ∃ (F K_l : Type) (_ : Field F) (_ : Field K_l) (_ : Algebra B F) (_ : Algebra F K_l)
        (_ : Algebra B K_l) (_ : Algebra K K_l) (_ : IsScalarTower B F K_l)
        (_ : IsScalarTower B K K_l) (_ : Algebra.IsIntegral K K_l) (_ : Algebra.IsSeparable B F)
        (_ : ∀ Q : Place B K, Finite {Q' : Place F K_l // Q'.restrict B K = Q})
        (hcc : constantCompositum K F K_l = ⊤) (ζ ν : Fin 2 → F),
        IsTraceDualPair B ζ ν ∧
        ∃ (hP : ∀ j, (P j).degree = 1)
          (hG4 : ∀ j, ((4 : ℤ) • WeilDivisor.ofPoint P_inf).coeff (P j) = 0)
          (hG5 : ∀ j, ((5 : ℤ) • WeilDivisor.ofPoint P_inf).coeff (P j) = 0)
          (hpP : ∀ j, linearAnnihilator x id ({(0 : B)} : Finset B) ∈ (P j).integers)
          (f : riemannRochSpace
            (Divisor.conorm F K_l ((4 : ℤ) • WeilDivisor.ofPoint P_inf))),
          virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ
              (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : B)} : Finset B)) 0 f = x ^ 2 ∧
          virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ
              (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : B)} : Finset B)) 0 f ∉
            riemannRochSpace ((5 : ℤ) • WeilDivisor.ofPoint P_inf) ∧
          virtualProjEvalLinearMap hexK hcc hK hP hG4 (by decide : 1 ≤ 2) ζ
              (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : B)} : Finset B)) 0 hpP f ∉
            Divisor.goppaEvalCode (G := (5 : ℤ) • WeilDivisor.ofPoint P_inf) hP hG5 := by
  intro B; have hchar : (3 : B) = 0 := CharP.cast_eq_zero B 3
  have hm1_ne1 : (-1 : B) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination hchar + h)
  obtain ⟨ω, hω0, hω2_ne1, hω2_nem1, hω2_ne_ω, hω2_neg, hω4, hω3⟩ := f9_exists_prim
  let u : Fin 4 → B := ![1, -1, ω ^ 2, -(ω ^ 2)]
  have hu_inj : Function.Injective u := fun i j h ↦ by
    have hω2_sq : (ω ^ 2) ^ 2 = -1 := by rw [← pow_mul]; exact hω4
    have hsq := congrArg (· ^ 2) h
    fin_cases i <;> fin_cases j <;> dsimp [u] at h hsq <;>
      simp only [neg_sq, one_pow, hω2_sq] at h hsq <;> first
      | rfl | exact absurd h hm1_ne1 | exact absurd h.symm hm1_ne1
      | exact absurd h hω2_neg | exact absurd h.symm hω2_neg
      | exact absurd hsq hm1_ne1 | exact absurd hsq.symm hm1_ne1
  have hu4 (i : Fin 4) : u i ^ 4 = 1 := by
    have h8 : (ω ^ 2) ^ 4 = 1 := by
      rw [← pow_mul, show 2 * 4 = 4 * 2 by rfl, pow_mul, hω4]; norm_num
    fin_cases i <;> dsimp [u] <;> simp [Even.neg_pow (by decide : Even 4), h8]
  obtain ⟨K, _, _, x, y, hHerm⟩ := TauCeti.exists_isHermitianCoordinates B (q := 3) (by decide)
  have hLK := IsHermitianCoordinates.toLinearizedKummer (by decide : 1 < 3) hHerm
  have hK := hHerm.isFunctionField
  have hexK := hHerm.isIntegrallyClosedIn (by decide : 1 < 3) hchar
  have hgenus : genus B K = 3 := by
    have := hHerm.two_mul_genus_eq (by decide : 1 < 3) hchar; omega
  obtain ⟨P_inf, hP_inf_deg, hP_inf_ordy, hP_inf_ordx, hreg_all, _⟩ :=
    hLK.exists_inftyPlace (by decide : Nat.Coprime 4 3)
  dsimp at hP_inf_ordx
  obtain ⟨P00, hQ0_ord, hfr, hP00_deg, hP00_ordx, hP00_ordy⟩ := hermitianQ3_fiber_x0_pt hHerm
  obtain ⟨P1m1, hP1m1_deg, hP1m1_ordx, hP1m1_ordy⟩ := hermitianQ3_fiber_y hHerm hQ0_ord hfr
    hu_inj hu4 rfl (a := 1) (b := -1) one_ne_zero (by linear_combination -hchar)
  obtain ⟨Pωmω, hPωmω_deg, hPωmω_ordx, hPωmω_ordy⟩ := hermitianQ3_fiber_y hHerm hQ0_ord hfr
    hu_inj hu4 rfl (a := ω) (b := -ω) hω0
    (by rw [show (-ω) ^ 3 + (-ω) = -(ω ^ 3 + ω) by ring, hω3, hω4])
  let P : Fin 3 → Place B K := ![P00, P1m1, Pωmω]
  have hP (j : Fin 3) : (P j).degree = 1 := by
    fin_cases j <;> simp [P, hP00_deg, hP1m1_deg, hPωmω_deg]
  have hPne (j : Fin 3) : P j ≠ P_inf := fun heq ↦ by
    have ⟨c, hc⟩ : ∃ c : B, 1 ≤ (P j).ord (x - algebraMap B K c) := by
      fin_cases j <;> [exact ⟨0, by dsimp [P]; rw [map_zero, sub_zero, hP00_ordx]⟩;
        exact ⟨1, hP1m1_ordx⟩; exact ⟨ω, hPωmω_ordx⟩]
    have := P_inf.mem_integers_iff_ord_nonneg.mp (sub_add_cancel x (algebraMap B K c) ▸
      add_mem (P_inf.mem_integers_iff_ord_nonneg.mpr (by rw [← heq]; omega))
        (P_inf.algebraMap_mem_integers c))
    omega
  have hGc (c : ℤ) (j : Fin 3) : (c • WeilDivisor.ofPoint P_inf).coeff (P j) = 0 := by
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero]
  have hxP (j : Fin 3) := (P j).mem_integers_iff_ord_nonneg.mpr (hreg_all (P j) (hPne j)).1
  have hyP (j : Fin 3) := (P j).mem_integers_iff_ord_nonneg.mpr (hreg_all (P j) (hPne j)).2
  have hp_eq : linearAnnihilator x id ({(0 : B)} : Finset B) = x := by
    simp [linearAnnihilator_singleton]
  have hpP (j : Fin 3) : linearAnnihilator x id ({(0 : B)} : Finset B) ∈ (P j).integers := by
    rw [hp_eq]; exact hxP j
  have hev_of (j : Fin 3) {z : K} (hz : z ∈ (P j).integers) (c : B)
      (hord : 1 ≤ (P j).ord (z - algebraMap B K c)) :
      (P j).evalAtRational (hP j) ⟨z, hz⟩ = c := by
    rw [Place.evalAtRational_eq_iff_valuation_sub_lt_one]
    by_cases h0 : z - algebraMap B K c = 0
    · rw [h0, map_zero]; exact zero_lt_one
    · exact ((P j).valuation_lt_one_iff_ord_pos h0).mpr (by omega)
  have hevx (j : Fin 3) : (P j).evalAtRational (hP j) ⟨x, hxP j⟩ = ![0, 1, ω] j := by
    fin_cases j <;> [exact hev_of 0 (hxP 0) 0 (by dsimp [P]; rw [map_zero, sub_zero, hP00_ordx]);
      exact hev_of 1 (hxP 1) 1 hP1m1_ordx; exact hev_of 2 (hxP 2) ω hPωmω_ordx]
  have hω1 : ω ≠ 1 := fun h ↦ hω2_ne1 (by linear_combination (ω + 1) * h)
  have hPinj : Function.Injective P := fun i j hij ↦ by
    have heq_fn : ∀ Q₁ Q₂ : Place B K, Q₁ = Q₂ → ∀ (h₁ : Q₁.degree = 1) (h₂ : Q₂.degree = 1)
        (m₁ : x ∈ Q₁.integers) (m₂ : x ∈ Q₂.integers),
        Q₁.evalAtRational h₁ ⟨x, m₁⟩ = Q₂.evalAtRational h₂ ⟨x, m₂⟩ := by
      rintro Q _ rfl _ _ _ _; rfl
    have hval := (hevx i).symm.trans ((heq_fn (P i) (P j) hij _ _ _ _).trans (hevx j))
    fin_cases i <;> fin_cases j <;> dsimp at hval <;>
      first | rfl | exact absurd hval zero_ne_one | exact absurd hval.symm zero_ne_one |
        exact absurd hval hω0.symm | exact absurd hval hω0 | exact absurd hval hω1.symm |
        exact absurd hval hω1
  have hevy (j : Fin 3) : (P j).evalAtRational (hP j) ⟨y, hyP j⟩ = ![0, -1, -ω] j := by
    fin_cases j <;>
      [exact hev_of 0 (hyP 0) 0 (by dsimp [P]; rw [map_zero, sub_zero, hP00_ordy]; decide);
      exact hev_of 1 (hyP 1) (-1) (by dsimp [P]; rw [hP1m1_ordy]);
      exact hev_of 2 (hyP 2) (-ω) (by dsimp [P]; rw [hPωmω_ordy])]
  obtain ⟨F, K_l, _, _, _, _, _, _, _, _, hint, hsep, hplace, _, _, hcc, _, ζ, ν, hDual⟩ :=
    exists_constantExt_traceDualPair B K hK (by decide : 0 < 2)
  have hx0 := hHerm.transcendental_x.ne_zero; have hy0 := hHerm.transcendental_y.ne_zero
  have hx_mem (d : ℕ) (hd : 4 ≤ d) :
      x ∈ riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P_inf) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff hx0).mpr
      ⟨by rw [hP_inf_ordx]; omega, fun Q hQ ↦ (hreg_all Q hQ).1⟩
  let ux4 : riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P_inf) := ⟨x, hx_mem 4 le_rfl⟩
  let f : riemannRochSpace (Divisor.conorm F K_l ((4 : ℤ) • WeilDivisor.ofPoint P_inf)) :=
    ⟨ν 1 • algebraMap K K_l ux4.1, smul_mem_conorm_riemannRochSpace hcc hK (ν 1) ux4.2⟩
  have hTf : virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ
      (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : B)} : Finset B)) 0 f = x ^ 2 := by
    rw [virtualProjFun_dual1_two_one hexK hcc hK hDual _ ux4, hp_eq]; dsimp [ux4]; ring
  refine ⟨K, inferInstance, inferInstance, x, y, hK, hexK, P_inf, P, hHerm, hLK, hPinj, by decide,
    by simp, F, K_l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hint, hsep, hplace, hcc, ζ, ν, hDual, hP,
    hGc 4, hGc 5, hpP, f, hTf, fun hmem ↦ by
      rw [hTf, mem_riemannRochSpace_zsmul_ofPoint_iff (pow_ne_zero 2 hx0)] at hmem
      have := hmem.1; rw [P_inf.ord_pow, hP_inf_ordx] at this; omega, fun hmem ↦ by
      obtain ⟨g, hg⟩ := Divisor.mem_goppaEvalCode_iff.mp hmem
      have _ := finiteDimensional_riemannRochSpace hK ((5 : ℤ) • WeilDivisor.ofPoint P_inf)
      have hdim5 :
          Module.finrank B (riemannRochSpace ((5 : ℤ) • WeilDivisor.ofPoint P_inf)) = 3 :=
        (finrank_rr_zsmul_ofPoint_eq hK hexK hP_inf_deg (d := 5)
          (by rw [hgenus]; decide)).trans (by rw [hgenus]; decide)
      let u1 : riemannRochSpace ((5 : ℤ) • WeilDivisor.ofPoint P_inf) := ⟨1,
        one_mem_riemannRochSpace_iff.mpr (smul_nonneg (by decide) (WeilDivisor.ofPoint_nonneg _))⟩
      let ux : riemannRochSpace ((5 : ℤ) • WeilDivisor.ofPoint P_inf) := ⟨x, hx_mem 5 (by decide)⟩
      let uy : riemannRochSpace ((5 : ℤ) • WeilDivisor.ofPoint P_inf) := ⟨y,
        (mem_riemannRochSpace_zsmul_ofPoint_iff hy0).mpr
          ⟨by rw [hP_inf_ordy]; decide, fun Q hQ ↦ (hreg_all Q hQ).2⟩⟩
      have hliK : LinearIndependent B (![1, x, y] : Fin 3 → K) :=
        Place.linearIndependent_of_injective_ord (P := P_inf) (fun i ↦ by
          fin_cases i <;> simp [one_ne_zero, hx0, hy0]) fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> dsimp at hij <;>
            simp only [Place.ord_one, hP_inf_ordx, hP_inf_ordy] at hij <;> first | rfl | omega
      have hli : LinearIndependent B ![u1, ux, uy] := Fintype.linearIndependent_iff.mpr fun c hc ↦
        Fintype.linearIndependent_iff.mp hliK c (by
          have := congrArg Subtype.val hc; simpa [Fin.sum_univ_three, u1, ux, uy] using this)
      have hspan : Submodule.span B (Set.range ![u1, ux, uy]) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp [hdim5]))
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hspan ▸ Submodule.mem_top : g ∈ Submodule.span B (Set.range ![u1, ux, uy]))
      have hc' := (Finsupp.sum_fintype c (fun i a ↦ a • ![u1, ux, uy] i)
        (fun _ ↦ zero_smul _ _)).symm.trans hc
      rw [Fin.sum_univ_three] at hc'
      have hev_x2 (j : Fin 3) : virtualProjEvalLinearMap hexK hcc hK hP (hGc 4)
          (by decide : 1 ≤ 2) ζ (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : B)} : Finset B))
          0 hpP f j = (![0, 1, ω] j) ^ 2 := by
        have hx2P : x ^ 2 ∈ (P j).integers := pow_mem (hxP j) 2
        rw [virtualProjEvalLinearMap_apply, evalAtRational_eq_of_eq (hP j) hTf _ hx2P,
          show (⟨x ^ 2, hx2P⟩ : (P j).integers) = ⟨x, hxP j⟩ ^ 2 from rfl, map_pow, hevx j]
      have hev_g (j : Fin 3) : Divisor.goppaEvalLinearMap hP (hGc 5) g j =
          c 0 + c 1 * (![0, 1, ω] j) + c 2 * (![0, -1, -ω] j) := by
        rw [← hc', map_add, map_add, map_smul, map_smul, map_smul, Pi.add_apply, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        simp only [Divisor.goppaEvalLinearMap_apply]
        change c 0 * (P j).evalAtRational (hP j) 1 + c 1 * (P j).evalAtRational (hP j)
          ⟨x, hxP j⟩ + c 2 * (P j).evalAtRational (hP j) ⟨y, hyP j⟩ = _
        rw [map_one, mul_one, hevx j, hevy j]
      have h0 := congrFun hg 0; have h1 := congrFun hg 1; have h2 := congrFun hg 2
      rw [hev_g 0, hev_x2 0] at h0; rw [hev_g 1, hev_x2 1] at h1; rw [hev_g 2, hev_x2 2] at h2
      dsimp at h0 h1 h2; exact hω2_ne_ω (by linear_combination -h2 + h0 + ω * h1 - ω * h0)⟩

/-- Counterexample to Corollary to Theorem `\label{T:alt}` part (1) (`FDONTC.tex` lines 332–340)
on `q = 2` Hermitian curve `x^3 = y^2 + y` over `𝔽_4` (`hermitianQ2_section23_partitions`):
with `β = 0 < n = 8`, `l = 2, m = 1`, `A' 0 = {0}`, `p 0 = x`, and `f = ν 1 • 1 ∈ L_2(0)`,
the claimed `q^{r-1}` bound `(0 + 2^{1-1} * 1 * 1) P_∞ = 1 P_∞` fails because
`T_0(f) = x ∉ L(1 P_∞)` AND `ev_D(T_0(f)) ∉ C(D, 1 P_∞)` (since `dim L(1 P_∞) = 1` gives
only constant codewords). -/
theorem erratum_kummer_corollary_q2_beta_lt_n_counterexample :
    let F4 : Type := GaloisField 2 2
    ∃ (K : Type) (_ : Field K) (_ : Algebra F4 K) (x y : K)
      (hK : IsFunctionField F4 K) (hexK : IsIntegrallyClosedIn F4 K)
      (P_inf : Place F4 K) (P : Fin 8 → Place F4 K),
      IsHermitianCoordinates F4 2 x y ∧
      IsLinearizedKummerCoordinates F4 2 1 3 ![1, 1] x y ∧
      Function.Injective P ∧
      (0 : ℤ) < (8 : ℤ) ∧
      (0 : ℤ) + ((2 ^ (1 - 1) * ({(0 : F4)} : Finset F4).card * (2 - 1) : ℕ) : ℤ) = 1 ∧
      ∃ (F K_l : Type) (_ : Field F) (_ : Field K_l) (_ : Algebra F4 F) (_ : Algebra F K_l)
        (_ : Algebra F4 K_l) (_ : Algebra K K_l) (_ : IsScalarTower F4 F K_l)
        (_ : IsScalarTower F4 K K_l) (_ : Algebra.IsIntegral K K_l) (_ : Algebra.IsSeparable F4 F)
        (_ : ∀ Q : Place F4 K, Finite {Q' : Place F K_l // Q'.restrict F4 K = Q})
        (hcc : constantCompositum K F K_l = ⊤) (ζ ν : Fin 2 → F),
        IsTraceDualPair F4 ζ ν ∧
        ∃ (hP : ∀ j, (P j).degree = 1)
          (hG0 : ∀ j, ((0 : ℤ) • WeilDivisor.ofPoint P_inf).coeff (P j) = 0)
          (hG1 : ∀ j, ((1 : ℤ) • WeilDivisor.ofPoint P_inf).coeff (P j) = 0)
          (hpP : ∀ j, linearAnnihilator x id ({(0 : F4)} : Finset F4) ∈ (P j).integers)
          (f : riemannRochSpace
            (Divisor.conorm F K_l ((0 : ℤ) • WeilDivisor.ofPoint P_inf))),
          virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ
              (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : F4)} : Finset F4)) 0 f = x ∧
          virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ
              (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : F4)} : Finset F4)) 0 f ∉
            riemannRochSpace ((1 : ℤ) • WeilDivisor.ofPoint P_inf) ∧
          virtualProjEvalLinearMap hexK hcc hK hP hG0 (by decide : 1 ≤ 2) ζ
              (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : F4)} : Finset F4)) 0 hpP f ∉
            Divisor.goppaEvalCode (G := (1 : ℤ) • WeilDivisor.ofPoint P_inf) hP hG1 := by
  intro F4
  obtain ⟨K, _, _, x, y, hK, hexK, P_inf, α, P, hHerm, _, _, _, _, hPinf_deg, hPinf_ordx, _,
    hreg_all, hPinj, hP, hPne, heval_coords, _⟩ := hermitianQ2_section23_partitions
  have hLK := IsHermitianCoordinates.toLinearizedKummer (by decide : 1 < 2) hHerm
  have hgenus : genus (GaloisField 2 2) K = 1 := by
    have := hHerm.two_mul_genus_eq (by decide : 1 < 2) (CharP.cast_eq_zero F4 2); omega
  have hG0 (j) : ((0 : ℤ) • WeilDivisor.ofPoint P_inf).coeff (P j) = 0 := by simp
  have hG1 (j) : ((1 : ℤ) • WeilDivisor.ofPoint P_inf).coeff (P j) = 0 := by
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero]
  have hxP (j) := (P j).mem_integers_iff_ord_nonneg.mpr (hreg_all (P j) (hPne j)).1
  have hyP (j) := (P j).mem_integers_iff_ord_nonneg.mpr (hreg_all (P j) (hPne j)).2
  obtain ⟨hevx, -⟩ := heval_coords hP hxP hyP
  have hp_eq : linearAnnihilator x id ({(0 : F4)} : Finset F4) = x := by
    simp [linearAnnihilator_singleton]
  have hpP (j) : linearAnnihilator x id ({(0 : F4)} : Finset F4) ∈ (P j).integers := by
    rw [hp_eq]; exact hxP j
  obtain ⟨F, K_l, _, _, _, _, _, _, _, _, hint, hsep, hplace, _, _, hcc, _, ζ, ν, hDual⟩ :=
    exists_constantExt_traceDualPair F4 K hK (by decide : 0 < 2)
  let u1 : riemannRochSpace ((0 : ℤ) • WeilDivisor.ofPoint P_inf) :=
    ⟨1, one_mem_riemannRochSpace_iff.mpr (by rw [zero_smul])⟩
  let f : riemannRochSpace (Divisor.conorm F K_l ((0 : ℤ) • WeilDivisor.ofPoint P_inf)) :=
    ⟨ν 1 • algebraMap K K_l u1.1, smul_mem_conorm_riemannRochSpace hcc hK (ν 1) u1.2⟩
  have hTf : virtualProjFun hexK hcc hK (by decide : 1 ≤ 2) ζ
      (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : F4)} : Finset F4)) 0 f = x := by
    rw [virtualProjFun_dual1_two_one hexK hcc hK hDual _ u1, hp_eq]; dsimp [u1]; simp
  refine ⟨K, inferInstance, inferInstance, x, y, hK, hexK, P_inf, P, hHerm, hLK, hPinj, by decide,
    by simp, F, K_l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hint, hsep, hplace, hcc, ζ, ν, hDual,
    hP, hG0, hG1, hpP, f, hTf, fun hmem ↦ by
      rw [hTf, mem_riemannRochSpace_zsmul_ofPoint_iff hHerm.transcendental_x.ne_zero] at hmem
      have := hmem.1; rw [hPinf_ordx] at this; omega, fun hmem ↦ by
      obtain ⟨g, hg⟩ := Divisor.mem_goppaEvalCode_iff.mp hmem
      have _ := finiteDimensional_riemannRochSpace hK ((1 : ℤ) • WeilDivisor.ofPoint P_inf)
      have hdim1 :
          Module.finrank F4 (riemannRochSpace ((1 : ℤ) • WeilDivisor.ofPoint P_inf)) = 1 :=
        (finrank_rr_zsmul_ofPoint_eq hK hexK hPinf_deg (d := 1)
          (by rw [hgenus]; decide)).trans (by rw [hgenus]; decide)
      let u1' : riemannRochSpace ((1 : ℤ) • WeilDivisor.ofPoint P_inf) :=
        ⟨1, one_mem_riemannRochSpace_iff.mpr (by simp [WeilDivisor.ofPoint_nonneg])⟩
      have hspan1 : F4 ∙ u1' = ⊤ := Submodule.eq_top_of_finrank_eq
        ((finrank_span_singleton fun h ↦ one_ne_zero (congrArg Subtype.val h)).trans hdim1.symm)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (hspan1 ▸ Submodule.mem_top : g ∈ F4 ∙ u1')
      have hev_g (j : Fin 8) : Divisor.goppaEvalLinearMap hP hG1 g j = c := by
        rw [← hc, map_smul, Pi.smul_apply, smul_eq_mul, Divisor.goppaEvalLinearMap_apply,
          show (⟨(u1' : K), _⟩ : (P j).integers) = 1 from rfl, map_one, mul_one]
      have hev_f (j : Fin 8) : virtualProjEvalLinearMap hexK hcc hK hP hG0 (by decide : 1 ≤ 2) ζ
          (fun _ : Fin 1 ↦ linearAnnihilator x id ({(0 : F4)} : Finset F4)) 0 hpP f j =
          ![0, 0, 1, 1, α, α, α + 1, α + 1] j := by
        rw [virtualProjEvalLinearMap_apply, evalAtRational_eq_of_eq (hP j) hTf _ (hxP j), hevx j]
      have h0 := congrFun hg 0; have h2 := congrFun hg 2
      rw [hev_g 0, hev_f 0] at h0; rw [hev_g 2, hev_f 2] at h2
      exact zero_ne_one (h0.symm.trans h2)⟩

end Erratum3KummerCorollary

section Erratum4MainDecoding

/-- Counterexample to Theorem `\label{T:main_decoding}` (`\label{e_value}`) and its Corollary
(`FDONTC.tex` lines 423–432, 466–473): on `B = ZMod 3`, `K = RatFunc B`, `l = 2, m = 1`, `n = 3`,
`G = 0`, `A 0 = {0}`, `p 0 = RatFunc.X`, `I = {0}`, the claimed radius without `- 1` is
`(3 - (0 + 1 * 1)) / 2 = 1` (repaired `fractionalDirectDecodeRadius = 0`), yet `f = 0`,
`f' = ν 1 • 1`, `e = Pi.single 1 (ν 1)`, `e' = Pi.single 2 (-(ν 1))` have `wt(e) = wt(e') = 1`
and `ev(f) ≠ ev(f')` while `π(ev(f) + e) = π(ev(f') + e')` and `fractionalDirectDecode` returns
`0` on both received words. -/
theorem erratum_main_decoding_radius_counterexample :
    let B : Type := ZMod 3
    let K : Type := RatFunc B
    let hK : IsFunctionField B K := IsFunctionField.ratFunc B
    let P : Fin 3 → Place B K := fun j ↦ Place.adicOfIrreducible (irreducible_X_sub_C (j.1 : B))
    let G : Divisor B K := 0
    let A : Fin 1 → Set (Fin 3) := ![{0}]
    let p : Fin 1 → K := ![RatFunc.X]
    let I : Set (Fin 3) := {0}
    ∃ (F K_l : Type) (_ : Field F) (_ : DecidableEq F) (_ : Field K_l) (_ : Algebra B F)
      (_ : Algebra F K_l) (_ : Algebra B K_l) (_ : Algebra K K_l) (_ : IsScalarTower B F K_l)
      (_ : IsScalarTower B K K_l) (_ : Algebra.IsIntegral K K_l)
      (_ : Algebra.IsSeparable B F)
      (_ : ∀ Q : Place B K, Finite {Q' : Place F K_l // Q'.restrict B K = Q})
      (hcc : constantCompositum K F K_l = ⊤) (ζ ν : Fin 2 → F),
      IsTraceDualPair B ζ ν ∧
      ∃ (hexK : IsIntegrallyClosedIn B K)
        (hP : ∀ j, (P j).degree = 1) (hG : ∀ j, G.coeff (P j) = 0)
        (hpP : ∀ t j, p t ∈ (P j).integers),
        (I ⊆ ⋃ t : Fin 1, A t) ∧
        (∀ t j, j ∈ A t → (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0) ∧
        IsInformationSet (extensionAGCode hK hexK hcc hP hG) I ∧
        Divisor.degree G ≤ ({0} : Finset (Fin 3)).card ∧
        ¬ (Place.orderSystem hK).LinearlyEquivalent
          (∑ j ∈ ({0} : Finset (Fin 3)), WeilDivisor.ofPoint (P j)) G ∧
        ((3 : ℤ) - (Divisor.degree G +
          ((2 - 1 : ℕ) : ℤ) * maxPoleDegree hK (by decide : 0 < 1) p)) / 2 = 1 ∧
        fractionalDirectDecodeRadius 2 1 3 (Divisor.degree G)
          (maxPoleDegree hK (by decide : 0 < 1) p) = 0 ∧
        ∃ (f f' : riemannRochSpace (Divisor.conorm F K_l G)) (e e' : Fin 3 → F),
          (hammingNorm e : ℤ) = 1 ∧ (hammingNorm e' : ℤ) = 1 ∧
          Divisor.goppaEvalLinearMap
            (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
            (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f ≠
          Divisor.goppaEvalLinearMap
            (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
            (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' ∧
          (let pVal : Fin 1 → Fin 3 → B := fun t j ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩
          let w := Divisor.goppaEvalLinearMap
            (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
            (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f + e
          let w' := Divisor.goppaEvalLinearMap
            (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
            (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' + e'
          directDownloadArray (by decide : 1 ≤ 2) ζ pVal w =
            directDownloadArray (by decide : 1 ≤ 2) ζ pVal w' ∧
          fractionalDirectDecode hexK hcc hK hP hG (by decide : 1 ≤ 2) ζ p hpP w = 0 ∧
          fractionalDirectDecode hexK hcc hK hP hG (by decide : 1 ≤ 2) ζ p hpP w' = 0) := by
  intro B K hK P G A p I
  classical
  obtain ⟨F, K_l, _, _, _, _, _, _, _, _, hint, hsep, hplace, _, _, hcc, _, ζ, ν, hDual⟩ :=
    exists_constantExt_traceDualPair B K hK (by decide : 0 < 2)
  have hexK := isIntegrallyClosedIn_ratFunc (k := B)
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hPinj, hP, _⟩ := ratFunc_finPlace_specs 3 3 (by decide)
  have hG (j : Fin 3) : G.coeff (P j) = 0 := rfl
  have hpP (t : Fin 1) (j : Fin 3) : p t ∈ (P j).integers :=
    Fin.eq_zero t ▸ Place.X_mem_integers_adicOfIrreducible _
  have hpVal (j : Fin 3) : (P j).evalAtRational (hP j) ⟨p 0, hpP 0 j⟩ = (j.1 : B) :=
    Place.evalAtRational_X_adicOfIrreducible_X_sub_C _
  have hAnnA (t : Fin 1) (j : Fin 3) (hj : j ∈ A t) :
      (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0 := by
    obtain rfl : t = 0 := Fin.eq_zero t; rw [Set.mem_singleton_iff.mp hj]; exact hpVal 0
  have hInfo : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I :=
    (isInformationSet_extensionAGCode_iff hK hexK hcc hP hG I).mpr
      (isInformationSet_ratFunc_zero (by decide : 0 < 3) hP hG)
  have hnp : ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j ∈ ({0} : Finset (Fin 3)), WeilDivisor.ofPoint (P j)) G := fun hlin ↦ by
    have h := Divisor.degree_eq_of_linearlyEquivalent hK hlin
    rw [map_sum, Finset.sum_singleton, Divisor.degree_ofPoint, hP 0, show G = 0 from rfl,
      map_zero] at h
    exact one_ne_zero h
  have hpole_X : poleDivisor hK (p 0) = (1 : ℤ) • WeilDivisor.ofPoint (Place.infty B) :=
    poleDivisor_ratFunc_X B
  have hmax : maxPoleDegree hK (by decide : 0 < 1) p = 1 := by
    have h0 (t : Fin 1) : Divisor.degree (poleDivisor hK (p t)) = 1 := by
      rw [Fin.eq_zero t, hpole_X, Divisor.degree_zsmul, Divisor.degree_ofPoint,
        Place.degree_infty]; norm_num
    rw [maxPoleDegree_def]; exact le_antisymm (Finset.sup'_le _ _ fun t _ ↦ (h0 t).le)
      ((h0 0).symm.le.trans (Finset.le_sup' (f := fun t ↦ Divisor.degree (poleDivisor hK (p t)))
        (Finset.mem_univ 0)))
  have hdegG : Divisor.degree G = 0 := map_zero _
  let u1 : riemannRochSpace G := ⟨1, one_mem_riemannRochSpace_iff.mpr le_rfl⟩
  let f : riemannRochSpace (Divisor.conorm F K_l G) := 0
  let f' : riemannRochSpace (Divisor.conorm F K_l G) :=
    ⟨ν 1 • algebraMap K K_l u1.1, smul_mem_conorm_riemannRochSpace hcc hK (ν 1) u1.2⟩
  let e : Fin 3 → F := Pi.single 1 (ν 1); let e' : Fin 3 → F := Pi.single 2 (-(ν 1))
  have hv1 : ν 1 ≠ 0 := dual_basis_ne_zero hDual 1
  let evalF := Divisor.goppaEvalLinearMap (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
    (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j))
  have hev_f' (j : Fin 3) : evalF f' j = ν 1 := by
    rw [Divisor.goppaEvalLinearMap_apply]; dsimp only [f']
    rw [evalAtRational_lift_smul_rr hexK hcc hK (hP j) (hG j) (ν 1) u1,
      show (P j).evalAtRational (hP j) ⟨u1.1, _⟩ = 1 from map_one _, map_one, mul_one]
  let pVal : Fin 1 → Fin 3 → B := fun t j ↦ (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩
  let w := evalF f + e; let w' := evalF f' + e'; let y0 : Fin 3 → B := ![0, 1, 0]
  have hd_entry (j : Fin 3) (v : F) : directDownloadEntry (by decide : 1 ≤ 2) ζ
      (fun s ↦ pVal s j) v 0 =
      Algebra.trace B F (ζ 1 * v) * (j.1 : B) + Algebra.trace B F (ζ 0 * v) := by
    rw [directDownloadEntry_def, Fin.sum_univ_one]
    change Algebra.trace B F (ζ ⟨1, by decide⟩ * v) * pVal 0 j ^ 1 +
      Algebra.trace B F (ζ ⟨0, by decide⟩ * v) * pVal 0 j ^ 0 = _
    dsimp only [pVal]; rw [pow_one, pow_zero, mul_one, hpVal j]; rfl
  have harr_w : directDownloadArray (by decide : 1 ≤ 2) ζ pVal w = fun _ ↦ y0 := by
    ext t j; obtain rfl := Fin.eq_zero t
    rw [directDownloadArray_apply, hd_entry, show w j = e j by simp [w, show evalF f = 0 from
      map_zero _]]; fin_cases j <;> simp [e, y0, hDual.trace_mul_eq]
  have harr_w' : directDownloadArray (by decide : 1 ≤ 2) ζ pVal w' = fun _ ↦ y0 := by
    ext t j; obtain rfl := Fin.eq_zero t
    rw [directDownloadArray_apply, hd_entry, show w' j = ν 1 + e' j by simp [w', hev_f' j]]
    fin_cases j <;> simp [e', y0, hDual.trace_mul_eq]
  have hdec0 : fractionalDirectDecodeFromArray hexK hcc hK hP hG (by decide : 1 ≤ 2) ζ p hpP
      (fun _ ↦ y0) = 0 := by
    have hVeq : virtualProjDivisor hK G 2 1 (p 0) =
        (1 : ℤ) • WeilDivisor.ofPoint (Place.infty B) := by
      rw [virtualProjDivisor_def, hpole_X]; simp [G]
    let hGt : ∀ j : Fin 3, (virtualProjDivisor hK G 2 1 (p 0)).coeff (P j) = 0 :=
      fun j ↦ coeff_virtualProjDivisor_eq_zero hK (hG j) (hpP 0 j)
    let C := Divisor.goppaEvalCode (G := virtualProjDivisor hK G 2 1 (p 0)) hP hGt
    have hX_in : (![0, 1, 2] : Fin 3 → B) ∈ C := Divisor.mem_goppaEvalCode_iff.mpr
      ⟨⟨RatFunc.X, by rw [hVeq, ← RatFunc.algebraMap_X]
                      exact ratFunc_poly_mem_riemannRochSpace X (by simp)⟩,
        funext fun j ↦ by
          rw [Divisor.goppaEvalLinearMap_apply]
          have hs := Place.evalAtRational_X_adicOfIrreducible_X_sub_C (j.1 : B)
          fin_cases j <;> simp [hs]⟩
    have hmin_le : Set.hammingMinDist (C : Set (Fin 3 → B)) ≤ 2 :=
      (Set.hammingMinDist_le C.zero_mem hX_in fun h ↦ one_ne_zero (congrFun h 1).symm).trans
        ((Finset.card_le_card (t := ({1, 2} : Finset (Fin 3))) fun j hj ↦ by
          fin_cases j <;> simp at hj ⊢).trans (by decide))
    have hy0_not : y0 ∉ C := fun hy0C ↦ by
      obtain ⟨g, hg⟩ := Divisor.mem_goppaEvalCode_iff.mp hy0C
      obtain ⟨q, hqd, hqe⟩ := mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mp
        (hVeq ▸ g.2 : (g : K) ∈ riemannRochSpace ((1 : ℤ) • WeilDivisor.ofPoint (Place.infty B)))
      have hev_g (j : Fin 3) :
          Divisor.goppaEvalLinearMap hP hGt g j = q.coeff 0 + q.coeff 1 * (j.1 : B) := by
        rw [Divisor.goppaEvalLinearMap_apply, evalAtRational_ratFunc_poly_eq (j.1 : B) q rfl
          (hP j) hqe.symm, eval_eq_sum_range' (lt_of_le_of_lt (natDegree_le_of_degree_le hqd)
          (by decide : 1 < 2)), Finset.sum_range_succ, Finset.sum_range_one]; simp [mul_comm]
      have h0 := congrFun hg 0; have h1 := congrFun hg 1; have h2 := congrFun hg 2
      rw [hev_g 0] at h0; rw [hev_g 1] at h1; rw [hev_g 2] at h2; dsimp [y0] at h0 h1 h2
      exact absurd (congrArg ZMod.val (by linear_combination h2 + h0 - 2 * h1 : (2 : B) = 0))
        (by change 2 ≠ 0; omega)
    have huniq0 : uniqueDecode C y0 = 0 := by
      rw [uniqueDecode_def]; split_ifs with h
      · obtain ⟨c, hcC, _⟩ := h
        exact absurd (hammingDist_eq_zero.mp (by omega : hammingDist c y0 = 0) ▸ hcC) hy0_not
      · rfl
    have hrow0 : decodeVirtualProjRow hK hP hG 2 p hpP 0 y0 = 0 :=
      Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hPinj hP hGt
        (by rw [hVeq, Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty,
          Fintype.card_fin]; norm_num)
        (by rw [goppaEvalLinearMap_decodeVirtualProjRow, huniq0, map_zero])
    have hinjG := Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hPinj hP hG
      (by rw [hdegG, Fintype.card_fin]; decide)
    have hsol0 : fractionalDirectDecodeSectionFromArray hexK hcc hK hP hG (by decide : 1 ≤ 2)
        ζ p hpP (fun _ ↦ y0) = 0 := by
      rw [fractionalDirectDecodeSectionFromArray_def,
        fractionalDirectDecodeSectionFromColArray_def]
      exact solveFromVirtualProj_eq hexK hcc hK hP hG hinjG (by decide : 0 < 1)
        (by decide : 1 ≤ 2) hDual p (fun t ↦ Fin.eq_zero t ▸ RatFunc.X_ne_zero) hpP A hAnnA
        (fun j hj ↦ Set.mem_iUnion.mpr ⟨0, hj⟩) hInfo 0 _ fun t ↦ by
          obtain rfl := Fin.eq_zero t; rw [hrow0, ZeroMemClass.coe_zero, virtualProjFun_zero]
    rw [fractionalDirectDecodeFromArray_def, fractionalDirectDecodeFromColArray_def,
      ← fractionalDirectDecodeSectionFromArray_def, hsol0, map_zero]
  refine ⟨F, K_l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hint, hsep, hplace, hcc, ζ, ν,
    hDual, hexK, hP, hG, hpP, fun j hj ↦ Set.mem_iUnion.mpr ⟨0, hj⟩, hAnnA, hInfo,
    by rw [hdegG]; decide, hnp, by rw [hdegG, hmax]; decide,
    by rw [fractionalDirectDecodeRadius_def, hdegG, hmax]; decide, f, f', e, e',
    by exact_mod_cast hammingNorm_single_ne_zero (1 : Fin 3) hv1,
    by exact_mod_cast hammingNorm_single_ne_zero (2 : Fin 3) (neg_ne_zero.mpr hv1),
    fun heq ↦ hv1 (by have h0 := congrFun heq 0; rwa [show evalF f = 0 from map_zero _,
      Pi.zero_apply, hev_f' 0, eq_comm] at h0), harr_w.trans harr_w'.symm,
    by rw [fractionalDirectDecode_def, harr_w]; exact hdec0,
    by rw [fractionalDirectDecode_def, harr_w']; exact hdec0⟩

end Erratum4MainDecoding

end Papers.arxiv_2404_07201
