module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi Zhang, Yingpu Deng, "An Explicit
   Construction of Orthogonal Basis in $p$-adic Fields", arXiv:2410.17982v1,
   https://arxiv.org/abs/2410.17982v1, DOI: https://doi.org/10.4208/cmr.2025-0025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree
public import Papers.arxiv_2410_17982.RootsOfUnity
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Worked Examples: `ℚ_3(i)`, `ℚ_3(√3 + i) = ℚ_3(√3, i)`, and Section 5 Algorithm Witnesses

This module formalizes the concrete worked examples in Chi Zhang and Yingpu Deng, *An Explicit
Construction of Orthogonal Basis in $p$-adic Fields* (`arXiv:2410.17982`):

* Example 5.2 (`TriadicGaussian`, `example_5_2` — p. 5, line 324): `K = ℚ_3(i)` (`i^2 = -1`) is an
  unramified quadratic extension of `ℚ_3` because `X^2 + 1` is irreducible modulo `3`, and `{1, i}`
  is an orthogonal basis of `K` over `ℚ_3` (generating a full-rank `3`-adic lattice and orthogonal
  line decomposition).
* Example 4.8 (`TriadicBiquadratic`, `example_4_8` — p. 5, line 290):
  `K = ℚ_3(√3 + i) = ℚ_3(√3, i)` (`i^2 = -1`) has degree `n = 4`, residue degree `f = 2`, and
  ramification index `e = 2` over `ℚ_3`, with `√3` a uniformizer of `K` and `{1, i, √3, √3 i}` an
  orthogonal basis of `K` over `ℚ_3`.
* Concrete Section 5 Algorithm witnesses (`example_algorithmInput_p3_q5`,
  `example_algorithmInput_p2_q5`, `example_algorithm_p2_q5_exists`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_17982

open scoped NNReal ValuativeRel IntermediateField
open Polynomial

local instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance factPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### Example 5.2: `K = ℚ_3(i)` and Orthogonal Basis `{1, i}` -/

/-- `X^2 + 1` is irreducible over `𝔽_3 = ZMod 3`. -/
theorem irreducible_X_sq_add_one_zmod_three : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by monicity!
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots hmonic.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hr
  revert r hr
  decide

/-- `X^2 + 1` is irreducible over `ℚ_3`. -/
theorem irreducible_X_sq_add_one_padic_three : Irreducible (X ^ 2 + 1 : ℚ_[3][X]) := by
  have hdeg : (X ^ 2 + 1 : ℚ_[3][X]).natDegree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + 1 : ℚ_[3][X]).Monic := by monicity!
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots hmonic.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hr
  have hnot_sq : ¬ IsSquare (-1 : ℚ_[3]) := by
    have h := Padic.not_isSquare_intCast_of_not_isSquare_zmod (p := 3) (a := -1) (k := 1)
      (by
        rintro ⟨x, hx⟩
        revert x hx
        decide)
    simpa using h
  exact hnot_sq ⟨r, by linear_combination -hr⟩

/-- The quadratic local field `ℚ_3(i) = ℚ_3[X] / (X^2 + 1)` from Example 5.2. -/
def TriadicGaussian : Type := AdjoinRoot (X ^ 2 + 1 : ℚ_[3][X])

namespace TriadicGaussian

local instance : Fact (Irreducible (X ^ 2 + 1 : ℚ_[3][X])) :=
  ⟨irreducible_X_sq_add_one_padic_three⟩

instance : Field TriadicGaussian :=
  inferInstanceAs (Field (AdjoinRoot (X ^ 2 + 1 : ℚ_[3][X])))

instance : Algebra ℚ_[3] TriadicGaussian :=
  inferInstanceAs (Algebra ℚ_[3] (AdjoinRoot (X ^ 2 + 1 : ℚ_[3][X])))

private def powerBasis : PowerBasis ℚ_[3] TriadicGaussian :=
  AdjoinRoot.powerBasis irreducible_X_sq_add_one_padic_three.ne_zero

instance : FiniteDimensional ℚ_[3] TriadicGaussian := powerBasis.finite

instance : Algebra.IsAlgebraic ℚ_[3] TriadicGaussian :=
  Algebra.IsAlgebraic.of_finite ℚ_[3] TriadicGaussian

instance : NormedField TriadicGaussian :=
  TauCeti.algebraicExtensionNormedField ℚ_[3] TriadicGaussian

instance : ValuativeRel TriadicGaussian :=
  TauCeti.algebraicExtensionValuativeRel ℚ_[3] TriadicGaussian

instance : ValuativeExtension ℚ_[3] TriadicGaussian :=
  TauCeti.algebraicExtension_valuativeExtension ℚ_[3] TriadicGaussian

instance : IsNonarchimedeanLocalField TriadicGaussian :=
  TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[3] TriadicGaussian

instance : NormedAlgebra ℚ_[3] TriadicGaussian :=
  ⟨fun a x => by
    rw [Algebra.smul_def, norm_mul, TauCeti.algebraicExtensionNormedField_norm_algebraMap]
    have hnav : ((TauCeti.normalizedAbsoluteValue ℚ_[3] a : ℝ≥0) : ℝ) = ‖a‖ :=
      (congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm 3 a)).trans (coe_nnNorm a)
    refine le_of_eq ?_
    rw [← hnav]
    rfl⟩

/-- The distinguished square root `i` of `-1` in `ℚ_3(i)`. -/
def i : TriadicGaussian := AdjoinRoot.root (X ^ 2 + 1 : ℚ_[3][X])

@[simp]
theorem i_sq : i ^ 2 = -1 := by
  have h0 := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℚ_[3][X])
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h0
  exact eq_neg_of_add_eq_zero_left h0

theorem i_pow_four : i ^ 4 = 1 := by
  calc
    i ^ 4 = (i ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [i_sq]
    _ = 1 := by ring

theorem adjoin_i_eq_top : ℚ_[3]⟮i⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top _

@[simp]
theorem finrank_eq_two : Module.finrank ℚ_[3] TriadicGaussian = 2 := by
  have hdeg : (X ^ 2 + 1 : ℚ_[3][X]).natDegree = 2 := by compute_degree!
  rw [powerBasis.finrank, powerBasis, AdjoinRoot.powerBasis_dim, hdeg]

end TriadicGaussian

/-- Example 5.2 (p. 5, line 324): in `K = ℚ_3(i)` (`i^2 = -1`), `X^2 + 1` is irreducible modulo `3`,
`K/ℚ_3` is unramified of degree `2`, and `![1, i]` is an orthogonal basis of `K` over `ℚ_3`. -/
theorem example_5_2 :
    TriadicGaussian.i ^ 2 = -1 ∧
      Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) ∧
      Module.finrank ℚ_[3] TriadicGaussian = 2 ∧
      TauCeti.IsUnramified ℚ_[3] TriadicGaussian ∧
      IsOrthogonalBasis 3 ![1, TriadicGaussian.i] := by
  have hcop : (4 : ℕ).Coprime 3 := by decide
  obtain ⟨hunram, _, horth⟩ :=
    theorem_5_1 3 hcop TriadicGaussian.adjoin_i_eq_top TriadicGaussian.finrank_eq_two
      TriadicGaussian.i_pow_four
  have hvec_eq : (fun k : Fin 2 => TriadicGaussian.i ^ (k : ℕ)) = ![1, TriadicGaussian.i] := by
    ext k
    fin_cases k
    · simp
    · simp
  rw [hvec_eq] at horth
  exact ⟨TriadicGaussian.i_sq, irreducible_X_sq_add_one_zmod_three, TriadicGaussian.finrank_eq_two,
    hunram, horth⟩

/-- In `ℚ_3(i)`, `{1, i}` is an orthogonal family, generates a full-rank `3`-adic lattice
containing `1 + i`, and splits `ℚ_3(i)` into orthogonal `ℚ_3`-lines `ℚ_3 ∙ 1` and `ℚ_3 ∙ i`. -/
theorem example_5_2_structures :
    IsOrthogonalFamily 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian) ∧
      IsFullRankLattice 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian) ∧
      (1 + TriadicGaussian.i) ∈
        padicLattice 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian) ∧
      IsOrthogonalSubspaceFamily 3
        (fun k : Fin 2 => Submodule.span ℚ_[3] {(![1, TriadicGaussian.i] k : TriadicGaussian)}) ∧
      IsOrthogonalSubspaces 3
        (Submodule.span ℚ_[3] {(1 : TriadicGaussian)})
        (Submodule.span ℚ_[3] {TriadicGaussian.i}) := by
  have horth : IsOrthogonalBasis 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian) :=
    example_5_2.2.2.2.2
  have hfam : IsOrthogonalFamily 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian) :=
    ⟨horth.1, horth.2.2⟩
  have hlat : IsFullRankLattice 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian) :=
    horth.isFullRankLattice 3
  have hmem_lat : (1 + TriadicGaussian.i) ∈
      padicLattice 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian) :=
    (padicLattice 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian)).add_mem
      (mem_padicLattice_self 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian) 0)
      (mem_padicLattice_self 3 (![1, TriadicGaussian.i] : Fin 2 → TriadicGaussian) 1)
  have hsubfam : IsOrthogonalSubspaceFamily 3
      (fun k : Fin 2 => Submodule.span ℚ_[3] {(![1, TriadicGaussian.i] k : TriadicGaussian)}) :=
    ((isOrthogonalBasis_iff_directSum_lines 3 ![1, TriadicGaussian.i]).mp horth).2.1
  have hsub2 : IsOrthogonalSubspaces 3
      (Submodule.span ℚ_[3] {(1 : TriadicGaussian)})
      (Submodule.span ℚ_[3] {TriadicGaussian.i}) := by
    refine isOrthogonalSubspaces_of_norm_add_eq_max 3 fun u hu w hw => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hsum : a • (1 : TriadicGaussian) + b • TriadicGaussian.i =
        ∑ k : Fin 2, ![a, b] k • (![1, TriadicGaussian.i] k : TriadicGaussian) := by
      simp [Fin.sum_univ_two]
    have hsup : ((Finset.univ.sup
          (fun k : Fin 2 => ‖![a, b] k • (![1, TriadicGaussian.i] k : TriadicGaussian)‖₊) : ℝ≥0) :
          ℝ) = max ‖a • (1 : TriadicGaussian)‖ ‖b • TriadicGaussian.i‖ := by
      rw [coe_sup_nnnorm_eq_sup']
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      simp [huniv]
    rw [hsum, horth.2.2 ![a, b], hsup]
  exact ⟨hfam, hlat, hmem_lat, hsubfam, hsub2⟩

/-! ### Example 4.8: `K = ℚ_3(√3 + i) = ℚ_3(√3, i)` and Orthogonal Basis `{1, i, √3, √3 i}` -/

/-- `X^2 + 1` remains irreducible over `ℚ_3(√3)` because the residue field of `ℚ_3(√3)` has
cardinality `3 ≡ 3 (mod 4)`. -/
theorem irreducible_X_sq_add_one_triadicSqrtThree :
    Irreducible (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X]) := by
  have hdeg : (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X]).natDegree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X]).Monic := by monicity!
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots hmonic.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hr
  have hr_mem : r ∈ 𝒪[TauCeti.TriadicSqrtThree] := by
    rw [TauCeti.integerRing_eq_integralClosure ℚ_[3] TauCeti.TriadicSqrtThree]
    refine ⟨X ^ 2 + 1, by monicity!, ?_⟩
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, hr]
  let rO : 𝒪[TauCeti.TriadicSqrtThree] := ⟨r, hr_mem⟩
  have hrO_sq : rO * rO = -1 := by
    apply Subtype.ext
    change r * r = -1
    linear_combination hr
  have hsq_res : IsSquare (-1 : 𝓀[TauCeti.TriadicSqrtThree]) :=
    ⟨IsLocalRing.residue 𝒪[TauCeti.TriadicSqrtThree] rO, by
      rw [← map_mul, hrO_sq, map_neg, map_one]⟩
  let _ : Fintype 𝓀[TauCeti.TriadicSqrtThree] := Fintype.ofFinite _
  have hcard : Fintype.card 𝓀[TauCeti.TriadicSqrtThree] = 3 := by
    simpa only [Nat.card_eq_fintype_card] using TauCeti.TriadicSqrtThree.natCard_residueField
  have hmod : Fintype.card 𝓀[TauCeti.TriadicSqrtThree] % 4 ≠ 3 :=
    FiniteField.isSquare_neg_one_iff.mp hsq_res
  rw [hcard] at hmod
  exact hmod rfl

/-- The degree-`4` local field `K = ℚ_3(√3, i)` from Example 4.8, constructed by adjoining a root
`i` of `X^2 + 1` to `TauCeti.TriadicSqrtThree = ℚ_3(√3)`. -/
def TriadicBiquadratic : Type := AdjoinRoot (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X])

namespace TriadicBiquadratic

local instance : Fact (Irreducible (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X])) :=
  ⟨irreducible_X_sq_add_one_triadicSqrtThree⟩

instance : Field TriadicBiquadratic :=
  inferInstanceAs (Field (AdjoinRoot (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X])))

instance : Algebra ℚ_[3] TriadicBiquadratic :=
  inferInstanceAs (Algebra ℚ_[3] (AdjoinRoot (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X])))

instance : Algebra TauCeti.TriadicSqrtThree TriadicBiquadratic :=
  inferInstanceAs
    (Algebra TauCeti.TriadicSqrtThree (AdjoinRoot (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X])))

instance : IsScalarTower ℚ_[3] TauCeti.TriadicSqrtThree TriadicBiquadratic :=
  inferInstanceAs
    (IsScalarTower ℚ_[3] TauCeti.TriadicSqrtThree
      (AdjoinRoot (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X])))

private def topPowerBasis : PowerBasis TauCeti.TriadicSqrtThree TriadicBiquadratic :=
  AdjoinRoot.powerBasis irreducible_X_sq_add_one_triadicSqrtThree.ne_zero

instance : FiniteDimensional TauCeti.TriadicSqrtThree TriadicBiquadratic :=
  topPowerBasis.finite

instance : FiniteDimensional ℚ_[3] TriadicBiquadratic :=
  Module.Finite.trans TauCeti.TriadicSqrtThree TriadicBiquadratic

instance : CharZero TriadicBiquadratic :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[3] TriadicBiquadratic).injective

instance : Algebra.IsAlgebraic ℚ_[3] TriadicBiquadratic :=
  Algebra.IsAlgebraic.of_finite ℚ_[3] TriadicBiquadratic

instance : NormedField TriadicBiquadratic :=
  TauCeti.algebraicExtensionNormedField ℚ_[3] TriadicBiquadratic

instance : ValuativeRel TriadicBiquadratic :=
  TauCeti.algebraicExtensionValuativeRel ℚ_[3] TriadicBiquadratic

instance : ValuativeExtension ℚ_[3] TriadicBiquadratic :=
  TauCeti.algebraicExtension_valuativeExtension ℚ_[3] TriadicBiquadratic

instance : IsNonarchimedeanLocalField TriadicBiquadratic :=
  TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[3] TriadicBiquadratic

instance : NormedAlgebra ℚ_[3] TriadicBiquadratic :=
  ⟨fun a x => by
    rw [Algebra.smul_def, norm_mul, TauCeti.algebraicExtensionNormedField_norm_algebraMap]
    have hnav : ((TauCeti.normalizedAbsoluteValue ℚ_[3] a : ℝ≥0) : ℝ) = ‖a‖ :=
      (congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm 3 a)).trans (coe_nnNorm a)
    refine le_of_eq ?_
    rw [← hnav]
    rfl⟩

/-- The image `√3` of `TauCeti.TriadicSqrtThree.sqrtThree` in `ℚ_3(√3, i)`. -/
def sqrt3 : TriadicBiquadratic :=
  algebraMap TauCeti.TriadicSqrtThree TriadicBiquadratic TauCeti.TriadicSqrtThree.sqrtThree

/-- The square root `i` of `-1` in `ℚ_3(√3, i)`. -/
def i : TriadicBiquadratic :=
  AdjoinRoot.root (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X])

@[simp]
theorem sqrt3_sq : sqrt3 ^ 2 = 3 := by
  dsimp only [sqrt3]
  rw [← map_pow, TauCeti.TriadicSqrtThree.sqrtThree_sq, map_ofNat]

@[simp]
theorem i_sq : i ^ 2 = -1 := by
  have h0 := AdjoinRoot.eval₂_root (X ^ 2 + 1 : (TauCeti.TriadicSqrtThree)[X])
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h0
  exact eq_neg_of_add_eq_zero_left h0

theorem i_pow_four : i ^ 4 = 1 := by
  calc
    i ^ 4 = (i ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [i_sq]
    _ = 1 := by ring

/-- `ℚ_3(√3, i) = ⊤` inside `TriadicBiquadratic`. -/
theorem adjoin_sqrt3_i_eq_top : ℚ_[3]⟮sqrt3, i⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  set F : IntermediateField ℚ_[3] TriadicBiquadratic := ℚ_[3]⟮sqrt3, i⟯
  let ι : TauCeti.TriadicSqrtThree →ₐ[ℚ_[3]] TriadicBiquadratic :=
    IsScalarTower.toAlgHom ℚ_[3] TauCeti.TriadicSqrtThree TriadicBiquadratic
  have hcomap_top : F.comap ι = ⊤ := by
    rw [eq_top_iff, ← TauCeti.TriadicSqrtThree.adjoin_sqrtThree_eq_top,
      IntermediateField.adjoin_simple_le_iff]
    change ι TauCeti.TriadicSqrtThree.sqrtThree ∈ F
    exact IntermediateField.subset_adjoin _ _ (by simp [ι, sqrt3])
  have hsub_base : ∀ z : TauCeti.TriadicSqrtThree,
      algebraMap TauCeti.TriadicSqrtThree TriadicBiquadratic z ∈ F := by
    intro z
    have hz : z ∈ F.comap ι := by
      rw [hcomap_top]
      trivial
    exact hz
  let F_top : IntermediateField TauCeti.TriadicSqrtThree TriadicBiquadratic :=
    { F.toSubfield with algebraMap_mem' := hsub_base }
  have hi_top : (TauCeti.TriadicSqrtThree)⟮i⟯ ≤ F_top := by
    rw [IntermediateField.adjoin_simple_le_iff]
    change i ∈ F
    exact IntermediateField.subset_adjoin _ _ (by simp)
  have hx_mem : x ∈ (TauCeti.TriadicSqrtThree)⟮i⟯ := by
    have htop : (TauCeti.TriadicSqrtThree)⟮i⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
    rw [htop]
    trivial
  exact hi_top hx_mem

theorem adjoin_i_sqrt3_eq_top : ℚ_[3]⟮i, sqrt3⟯ = ⊤ := by
  have hset : ({i, sqrt3} : Set TriadicBiquadratic) = {sqrt3, i} := Set.pair_comm i sqrt3
  rw [hset]
  exact adjoin_sqrt3_i_eq_top

/-- `ζ = √3 + i` generates `ℚ_3(√3, i)` over `ℚ_3`, proving `ℚ_3(√3 + i) = ℚ_3(√3, i)`. -/
theorem adjoin_sqrt3_add_i_eq_top : ℚ_[3]⟮sqrt3 + i⟯ = ⊤ := by
  rw [← adjoin_sqrt3_i_eq_top]
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact add_mem (IntermediateField.subset_adjoin _ _ (by simp))
      (IntermediateField.subset_adjoin _ _ (by simp))
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    set ζ : TriadicBiquadratic := sqrt3 + i
    have hζ_mem : ζ ∈ ℚ_[3]⟮ζ⟯ := IntermediateField.mem_adjoin_simple_self ℚ_[3] ζ
    have h2ζ_ne : 2 * ζ ≠ 0 := by
      intro h0
      have hζ0 : ζ = 0 := (mul_eq_zero.mp h0).resolve_left two_ne_zero
      have hsq_eq : sqrt3 ^ 2 = (-i) ^ 2 := by
        have h : sqrt3 = -i := eq_neg_of_add_eq_zero_left hζ0
        rw [h]
      rw [sqrt3_sq, neg_sq, i_sq] at hsq_eq
      have h4 : (4 : TriadicBiquadratic) = 0 := by linear_combination hsq_eq
      exact (by norm_num : (4 : TriadicBiquadratic) ≠ 0) h4
    have hid : 2 * ζ * sqrt3 = ζ ^ 2 + 4 := by
      dsimp only [ζ]
      linear_combination 2 * sqrt3_sq + (-1) * (sqrt3_sq + i_sq)
    have hsqrt3_eq : sqrt3 = (ζ ^ 2 + 4) / (2 * ζ) :=
      (eq_div_iff h2ζ_ne).mpr (by linear_combination hid)
    have hsqrt3_mem : sqrt3 ∈ ℚ_[3]⟮ζ⟯ := by
      rw [hsqrt3_eq]
      exact div_mem (add_mem (pow_mem hζ_mem 2) (ofNat_mem _ 4))
        (mul_mem (ofNat_mem _ 2) hζ_mem)
    rcases hx with hxeq | hxeq
    · rw [hxeq]
      exact hsqrt3_mem
    · rw [hxeq]
      have hi_eq : i = ζ - sqrt3 := by
        dsimp only [ζ]
        ring
      rw [hi_eq]
      exact sub_mem hζ_mem hsqrt3_mem

end TriadicBiquadratic

/-- Explicit reindexing `(0, 1, 2, 3) ↦ ((0, 0), (1, 0), (0, 1), (1, 1))` identifying
`![1, i, √3, √3 * i]` with `(i ^ a * √3 ^ b)_{(a, b) : Fin 2 × Fin 2}`. -/
private def finFourEquivFinTwoProd : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun k := (⟨k.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 2, by omega⟩)
  invFun ab := ⟨ab.1.val + 2 * ab.2.val, by omega⟩
  left_inv k := by
    ext
    dsimp only
    omega
  right_inv ab := by
    ext
    · dsimp only
      omega
    · dsimp only
      omega

/-- Example 4.8 (p. 5, line 290): let `K = ℚ_3(√3 + i) = ℚ_3(√3, i)` (`i^2 = -1`). Then `K` has
degree `n = 4`, residue degree `f = 2`, and ramification index `e = 2` over `ℚ_3`; `√3` is a
uniformizer of `K`; and `![1, i, √3, √3 * i]` is an orthogonal basis of `K` over `ℚ_3`. -/
theorem example_4_8 :
    ℚ_[3]⟮TriadicBiquadratic.sqrt3 + TriadicBiquadratic.i⟯ =
        ℚ_[3]⟮TriadicBiquadratic.sqrt3, TriadicBiquadratic.i⟯ ∧
      ℚ_[3]⟮TriadicBiquadratic.sqrt3 + TriadicBiquadratic.i⟯ = ⊤ ∧
      Module.finrank ℚ_[3] TriadicBiquadratic = 4 ∧
      TauCeti.inertiaDegree ℚ_[3] TriadicBiquadratic = 2 ∧
      TauCeti.ramificationIndex ℚ_[3] TriadicBiquadratic = 2 ∧
      (∃ hne : TriadicBiquadratic.sqrt3 ≠ 0,
        TauCeti.IsUniformizer (K := TriadicBiquadratic)
          (Units.mk0 TriadicBiquadratic.sqrt3 hne)) ∧
      IsOrthogonalBasis 3
        ![1, TriadicBiquadratic.i, TriadicBiquadratic.sqrt3,
          TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i] := by
  set iv := TriadicBiquadratic.i
  set sv := TriadicBiquadratic.sqrt3
  have hiv_norm : ‖iv‖ = 1 := by
    have hpow : ‖iv‖ ^ 4 = 1 := by
      rw [← norm_pow, TriadicBiquadratic.i_pow_four, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg iv) (by decide : 4 ≠ 0)).mp hpow
  have hmp_iv : minpoly ℚ_[3] iv = X ^ 2 + 1 := by
    have hint_iv : IsIntegral ℚ_[3] iv := IsIntegral.of_finite ℚ_[3] iv
    have hm2 : (X ^ 2 + 1 : ℚ_[3][X]).Monic := by monicity!
    have haev : aeval iv (X ^ 2 + 1 : ℚ_[3][X]) = 0 := by
      rw [map_add, map_pow, aeval_X, map_one, TriadicBiquadratic.i_sq, neg_add_cancel]
    have hdvd : minpoly ℚ_[3] iv ∣ (X ^ 2 + 1 : ℚ_[3][X]) := minpoly.dvd ℚ_[3] iv haev
    have hdvd_rev : (X ^ 2 + 1 : ℚ_[3][X]) ∣ minpoly ℚ_[3] iv :=
      (minpoly.irreducible hint_iv).dvd_symm irreducible_X_sq_add_one_padic_three hdvd
    exact eq_of_monic_of_dvd_of_natDegree_le hm2 (minpoly.monic hint_iv) hdvd_rev
      (Polynomial.natDegree_le_of_dvd hdvd hm2.ne_zero)
  have hdeg_iv : (minpoly ℚ_[3] iv).natDegree = 2 := by
    rw [hmp_iv]
    compute_degree!
  set ivO : 𝒪[TriadicBiquadratic] :=
    ⟨iv, (mem_integerRing_iff_norm_le_one (p := 3) iv).mpr hiv_norm.le⟩
  let _ := residueFieldAlgebraZMod 3 TriadicBiquadratic
  obtain ⟨hint_bar, hdvd_mod⟩ := residue_isIntegral_and_minpoly_dvd 3 hiv_norm.le
  set ivbar : 𝓀[TriadicBiquadratic] := IsLocalRing.residue 𝒪[TriadicBiquadratic] ivO
  have haev_bar : aeval ivbar (X ^ 2 + 1 : (ZMod 3)[X]) = 0 := by
    rw [map_add, map_pow, aeval_X, map_one]
    have hivO_sq : ivO ^ 2 + 1 = 0 := by
      apply Subtype.ext
      change iv ^ 2 + 1 = 0
      rw [TriadicBiquadratic.i_sq, neg_add_cancel]
    have hres0 := congrArg (IsLocalRing.residue 𝒪[TriadicBiquadratic]) hivO_sq
    simpa only [map_add, map_pow, map_one, map_zero] using hres0
  have hdvd_bar : (X ^ 2 + 1 : (ZMod 3)[X]) ∣ minpoly (ZMod 3) ivbar :=
    (minpoly.irreducible hint_bar).dvd_symm irreducible_X_sq_add_one_zmod_three
      (minpoly.dvd (ZMod 3) ivbar haev_bar)
  have hbar_deg_ge : 2 ≤ (minpoly (ZMod 3) ivbar).natDegree := by
    have hd2 : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    rw [← hd2]
    exact Polynomial.natDegree_le_of_dvd hdvd_bar (minpoly.ne_zero hint_bar)
  have hmod_deg : (minpolyModP (p := 3) iv).natDegree = 2 := by
    rw [minpolyModP_natDegree (p := 3) hiv_norm.le, hdeg_iv]
  have hmod_eq : minpolyModP (p := 3) iv = minpoly (ZMod 3) ivbar :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_bar)
      (minpolyModP_monic (p := 3) hiv_norm.le) hdvd_mod (by omega)
  have hirr_mod : Irreducible (minpolyModP (p := 3) iv) := by
    rw [hmod_eq]
    exact minpoly.irreducible hint_bar
  let G : 𝒪[ℚ_[3]][X] := X ^ 2 - C 3
  have hG_monic : G.Monic := monic_X_pow_sub_C (3 : 𝒪[ℚ_[3]]) two_ne_zero
  have hG_deg : G.natDegree = 2 := by
    dsimp only [G]
    rw [natDegree_X_pow_sub_C]
  have hG_eis : G.IsEisensteinAt 𝓂[ℚ_[3]] :=
    TauCeti.TriadicSqrtThree.isEisensteinAt_X_sq_sub_three
  have hsv_root : aeval sv G = 0 := by
    dsimp only [G]
    rw [map_sub, map_pow, aeval_X, aeval_C, TriadicBiquadratic.sqrt3_sq]
    have h3 : algebraMap 𝒪[ℚ_[3]] TriadicBiquadratic (3 : 𝒪[ℚ_[3]]) = 3 := map_ofNat _ 3
    rw [h3, sub_self]
  obtain ⟨hfin, hf, he, hunif, horth_prod⟩ :=
    theorem_4_10_of_eisenstein 3 TriadicBiquadratic.adjoin_i_sqrt3_eq_top hiv_norm hirr_mod
      hG_monic hG_eis hsv_root
  rw [hdeg_iv, hG_deg] at hfin
  rw [hdeg_iv] at hf
  rw [hG_deg] at he
  let eqv_prod : Fin 4 ≃ Fin (minpoly ℚ_[3] iv).natDegree × Fin G.natDegree :=
    finFourEquivFinTwoProd.trans ((finCongr hdeg_iv.symm).prodCongr (finCongr hG_deg.symm))
  have horth4 := IsOrthogonalBasis.comp_equiv 3 horth_prod eqv_prod
  have hvec4 : ((fun ij : Fin (minpoly ℚ_[3] iv).natDegree × Fin G.natDegree =>
        iv ^ (ij.1 : ℕ) * sv ^ (ij.2 : ℕ)) ∘ eqv_prod) =
      ![1, iv, sv, sv * iv] := by
    ext k
    fin_cases k
    · simp [eqv_prod, finFourEquivFinTwoProd]
    · simp [eqv_prod, finFourEquivFinTwoProd]
    · simp [eqv_prod, finFourEquivFinTwoProd]
    · simp [eqv_prod, finFourEquivFinTwoProd, mul_comm]
  rw [hvec4] at horth4
  exact ⟨TriadicBiquadratic.adjoin_sqrt3_add_i_eq_top.trans
      TriadicBiquadratic.adjoin_sqrt3_i_eq_top.symm,
    TriadicBiquadratic.adjoin_sqrt3_add_i_eq_top, hfin, hf, he, hunif, horth4⟩

/-- Orthogonal subspace, family, and full-rank lattice structures on `ℚ_3(√3, i)` from Example 4.8,
including the orthogonal direct-sum decomposition `ℚ_3(√3, i) = V_0 ⊕ V_1` into
`V_0 = span {1, i}` and `V_1 = span {√3, √3 i}`. -/
theorem example_4_8_structures :
    IsOrthogonalFamily 3
      ![1, TriadicBiquadratic.i, TriadicBiquadratic.sqrt3,
        TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i] ∧
      IsFullRankLattice 3
        ![1, TriadicBiquadratic.i, TriadicBiquadratic.sqrt3,
          TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i] ∧
      IsOrthogonalSubspaceFamily 3
        (fun k : Fin 4 =>
          Submodule.span ℚ_[3]
            {(![1, TriadicBiquadratic.i, TriadicBiquadratic.sqrt3,
                TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i] k : TriadicBiquadratic)}) ∧
      IsOrthogonalSubspaces 3
        (Submodule.span ℚ_[3] {(1 : TriadicBiquadratic), TriadicBiquadratic.i})
        (Submodule.span ℚ_[3]
          {TriadicBiquadratic.sqrt3, TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i}) := by
  set b : Fin 4 → TriadicBiquadratic :=
    ![1, TriadicBiquadratic.i, TriadicBiquadratic.sqrt3,
      TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i]
  have horth : IsOrthogonalBasis 3 b := example_4_8.2.2.2.2.2.2
  refine ⟨⟨horth.1, horth.2.2⟩, horth.isFullRankLattice 3,
    ((isOrthogonalBasis_iff_directSum_lines 3 b).mp horth).2.1, ?_⟩
  refine isOrthogonalSubspaces_of_norm_add_eq_max 3 fun u hu w hw => ?_
  rw [Submodule.mem_span_pair] at hu hw
  rcases hu with ⟨c₀, c₁, rfl⟩
  rcases hw with ⟨c₂, c₃, rfl⟩
  set c : Fin 4 → ℚ_[3] := ![c₀, c₁, c₂, c₃]
  have hsum_all : (c₀ • (1 : TriadicBiquadratic) + c₁ • TriadicBiquadratic.i) +
      (c₂ • TriadicBiquadratic.sqrt3 +
        c₃ • (TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i)) = ∑ k : Fin 4, c k • b k := by
    simp [Fin.sum_univ_four, c, b, add_assoc]
  have hu_norm : ‖c₀ • (1 : TriadicBiquadratic) + c₁ • TriadicBiquadratic.i‖ =
      max ‖c₀ • (1 : TriadicBiquadratic)‖ ‖c₁ • TriadicBiquadratic.i‖ := by
    have h1 := horth.2.2 ![c₀, c₁, 0, 0]
    have hsum1 : (∑ k : Fin 4, (![c₀, c₁, 0, 0] : Fin 4 → ℚ_[3]) k • b k) =
        c₀ • (1 : TriadicBiquadratic) + c₁ • TriadicBiquadratic.i := by
      simp [Fin.sum_univ_four, b]
    have hsup1 : ((Finset.univ.sup
          (fun k : Fin 4 => ‖(![c₀, c₁, 0, 0] : Fin 4 → ℚ_[3]) k • b k‖₊) : ℝ≥0) : ℝ) =
        max ‖c₀ • (1 : TriadicBiquadratic)‖ ‖c₁ • TriadicBiquadratic.i‖ := by
      rw [coe_sup_nnnorm_eq_sup']
      have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      simp [huniv, b]
    rw [hsum1, hsup1] at h1
    exact h1
  have hw_norm : ‖c₂ • TriadicBiquadratic.sqrt3 +
        c₃ • (TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i)‖ =
      max ‖c₂ • TriadicBiquadratic.sqrt3‖
        ‖c₃ • (TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i)‖ := by
    have h2 := horth.2.2 ![0, 0, c₂, c₃]
    have hsum2 : (∑ k : Fin 4, (![0, 0, c₂, c₃] : Fin 4 → ℚ_[3]) k • b k) =
        c₂ • TriadicBiquadratic.sqrt3 +
          c₃ • (TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i) := by
      simp [Fin.sum_univ_four, b]
    have hsup2 : ((Finset.univ.sup
          (fun k : Fin 4 => ‖(![0, 0, c₂, c₃] : Fin 4 → ℚ_[3]) k • b k‖₊) : ℝ≥0) : ℝ) =
        max ‖c₂ • TriadicBiquadratic.sqrt3‖
          ‖c₃ • (TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i)‖ := by
      rw [coe_sup_nnnorm_eq_sup']
      have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
      simp [huniv, b]
    rw [hsum2, hsup2] at h2
    exact h2
  have hall_sup : ((Finset.univ.sup (fun k : Fin 4 => ‖c k • b k‖₊) : ℝ≥0) : ℝ) =
      max (max ‖c₀ • (1 : TriadicBiquadratic)‖ ‖c₁ • TriadicBiquadratic.i‖)
        (max ‖c₂ • TriadicBiquadratic.sqrt3‖
          ‖c₃ • (TriadicBiquadratic.sqrt3 * TriadicBiquadratic.i)‖) := by
    rw [coe_sup_nnnorm_eq_sup']
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    simp [huniv, c, b, max_assoc]
  rw [hsum_all, horth.2.2 c, hall_sup, ← hu_norm, ← hw_norm]

/-! ### Concrete Section 5 Algorithm Input & Output Witnesses -/

/-- Concrete `AlgorithmInput` witness `(q = 5, q₀ = 2, p = 3, e = 2)`: `5 = 2 * 2 + 1` with `2` a
Sophie Germain prime, `3 ≢ -1 (mod 5)`, and `3` is a quadratic nonresidue modulo `5`, yielding a
degree-`8` extension of `ℚ_3` (`f = 4`, `e = 2`). -/
def example_algorithmInput_p3_q5 : AlgorithmInput where
  q := 5
  q₀ := 2
  p := 3
  e := 2
  hq := by decide
  hq₀ := by decide
  hSG := by decide
  hp := by decide
  hp_ne_neg_one := by decide
  hp_not_sq := by
    rintro ⟨x, hx⟩
    revert x hx
    decide
  he_pos := by decide

/-- Concrete `AlgorithmInput` witness `(q = 5, q₀ = 2, p = 2, e = 3)` (matching the `p = 2, q = 5,
e = 3` degree-`12` parameters in the paper's source): `5 = 2 * 2 + 1`, `2 ≢ -1 (mod 5)`, and `2`
is a quadratic nonresidue modulo `5`. -/
def example_algorithmInput_p2_q5 : AlgorithmInput where
  q := 5
  q₀ := 2
  p := 2
  e := 3
  hq := by decide
  hq₀ := by decide
  hSG := by decide
  hp := by decide
  hp_ne_neg_one := by decide
  hp_not_sq := by
    rintro ⟨x, hx⟩
    revert x hx
    decide
  he_pos := by decide

/-- End-to-end instantiation of `section_5_algorithm_exists_output` on
`example_algorithmInput_p2_q5`, producing a concrete degree-`12` extension `K/ℚ_2` generated by a
primitive `5`-th root of unity `θ` and a cube root `π` of `2` with orthogonal basis
`(θ^i * π^j)_{0 ≤ i < 4, 0 ≤ j < 3}`. -/
theorem example_algorithm_p2_q5_exists :
    ∃ (K : Type) (_ : NormedField K) (_ : NormedAlgebra ℚ_[2] K)
      (_ : FiniteDimensional ℚ_[2] K) (_ : ValuativeRel K)
      (_ : ValuativeExtension ℚ_[2] K) (_ : IsNonarchimedeanLocalField K)
      (θ π : K),
      ℚ_[2]⟮θ, π⟯ = ⊤ ∧
      IsPrimitiveRoot θ 5 ∧
      aeval π (X ^ 3 - C (2 : 𝒪[ℚ_[2]]) : 𝒪[ℚ_[2]][X]) = 0 ∧
      Module.finrank ℚ_[2] K = 12 ∧
      IsOrthogonalBasis 2
        (fun ij : Fin 4 × Fin 3 => θ ^ (ij.1 : ℕ) * π ^ (ij.2 : ℕ)) :=
  @section_5_algorithm_exists_output example_algorithmInput_p2_q5 factPrimeTwo

end Papers.arxiv_2410_17982
