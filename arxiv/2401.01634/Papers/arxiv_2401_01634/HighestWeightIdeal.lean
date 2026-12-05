module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v1), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Lie.HighestWeight.Verma
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.HighestWeight.Multiplicity
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.Algebra.Lie.Submodule.LocallyFinite
import TauCeti.Algebra.Lie.Weights.Integrable
import TauCeti.Algebra.Lie.Weights.Reflection
import TauCeti.LinearAlgebra.RootSystem.DominantCone

/-!
# Highest Weight Defining Ideals, Humphreys' Presentation, and PBW Degeneration

Representation-theoretic foundation for finite-dimensional irreducible highest weight modules
`TauCeti.irreducibleQuotient b lam` of a finite-dimensional Killing Lie algebra `L` over a
characteristic-zero field `K` with splitting Cartan subalgebra `H`, under standard Lean axioms.

## Main declarations

* `definingIdeal`, `quotientDefiningIdealEquiv`, `pow_ι_mem_definingIdeal_of_mem_posRoots`,
  `definingIdeal_eq_span_humphreys`, `definingIdeal_eq_span_humphreysSimpleGenerators`,
  `definingIdeal_eq_span_humphreysPosRootGenerators`: defining ideal $I_\lambda$ and Humphreys'
  generators.
* `evalNeg`, `negIdeal`, `pbwModuleFiltration`, `pbwDegenerateIdeal`,
  `one_notMem_pbwDegenerateIdeal`, `basisQuotientPbwDegenerate`,
  `basisIrreducibleQuotientOfPbwDegenerate`, `basis_irreducibleQuotient_of_pbwDegenerate`,
  `exists_injective_cartanComponent`: PBW filtration $V(\lambda)_d$, PBW-degenerate ideal
  $I^a(\lambda)$, monomial basis lifting to $V^a(\lambda)$ and $V(\lambda)$, and Cartan component.

## Source correspondence

Sections 2--3 of Ghislain Fourier and León van Eß, *A minimal Gröbner basis for simple
$\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules*, `arXiv:2401.01634v1`.
-/

public section

namespace Papers.arxiv_2401_01634

open scoped TensorProduct
open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open MvPolynomial (monomial homogeneousComponent IsHomogeneous lcoeff
  homogeneousComponent_isHomogeneous homogeneousComponent_eq_self homogeneousComponent_of_mem
  isHomogeneous_monomial)
open TauCeti (irreducibleQuotient irreducibleQuotientGenerator IsDominantIntegral
  positiveNilradical negativeNilradical posRoots support_subset_posRoots)
open TauCeti.UniversalEnvelopingAlgebra (representation pbwFiltration pbwFiltrationPrevious
  asModule isScalarTower_asModule asModule_smul_def asModule_ι_smul asLieRingModule asLieModule
  asLieRingModule_bracket pbwFiltration_mono pbwFiltrationPrevious_le mul_mem_pbwFiltration
  mul_mem_pbwFiltrationPrevious_left mul_mem_pbwFiltrationPrevious_right map_representation)

universe u v w

/-! ### Part 1: Defining Left Ideal $I_\lambda$ and Humphreys' Presentation -/

section DefiningIdeal

variable {K : Type u} {L : Type v} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

local notation "U" => _root_.UniversalEnvelopingAlgebra K L

private theorem exists_smul_eq_of_mem_rootSpace {α : Weight K H L} (hα : α.IsNonZero)
    {x₀ x : L} (hx₀_ne : x₀ ≠ 0) (hx₀ : x₀ ∈ rootSpace H (α : H → K))
    (hx : x ∈ rootSpace H (α : H → K)) : ∃ c : K, c • x₀ = x := by
  rwa [← LieSubmodule.mem_toSubmodule, IsKilling.toSubmodule_rootSpace_eq_span α hα x₀ hx₀_ne hx₀,
    Submodule.mem_span_singleton] at hx

private theorem isIrreducible_of_finiteDimensional_of_isHighestWeightVector
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}
    (hv : TauCeti.IsHighestWeightVector b lam v) (hgen : LieSubmodule.lieSpan K L {v} = ⊤) :
    LieModule.IsIrreducible K L M := by
  have hmax :=
    TauCeti.isGreatest_maximalSubmodule_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen
  obtain ⟨W, hW⟩ := TauCeti.exists_isCompl_of_isKilling (TauCeti.maximalSubmodule H M lam)
  have hWtop : W = ⊤ := by_contra fun hne ↦
    hmax.1 ((sup_eq_left.mpr (hmax.2 hne)).symm.trans hW.sup_eq_top)
  have hbot : TauCeti.maximalSubmodule H M lam = ⊥ := disjoint_top.mp (hWtop ▸ hW.disjoint)
  have : Nontrivial M := ⟨v, 0, hv.ne_zero⟩
  exact LieModule.IsIrreducible.mk fun N hN ↦
    by_contra fun hne ↦ hN (le_bot_iff.mp (hbot ▸ hmax.2 hne))

private theorem finiteDimensional_of_isHighestWeightVector_of_locallyFinite
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}
    (hv : TauCeti.IsHighestWeightVector b lam v) (hgen : LieSubmodule.lieSpan K L {v} = ⊤)
    (hlf : ∀ i ∈ b.support, ∃ (h₀ e₀ f₀ : L) (t : IsSl2Triple h₀ e₀ f₀),
      e₀ ∈ rootSpace H (i : Weight K H L) ∧ f₀ ∈ rootSpace H (-(i : Weight K H L)) ∧
      TauCeti.locallyFiniteSubmodule K M (t.toLieSubalgebra K : Set L) = ⊤) :
    FiniteDimensional K M := by
  open TauCeti in
  have hSfin : {chi : Dual K H | genWeightSpace M (chi : H → K) ≠ ⊥}.Finite := by
    refine finite_of_forall_reflection_mem_of_sub_mem_posRootCone (lam := lam) b (fun chi hchi ↦
      sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
        hv hgen hchi) (fun chi hchi i hi ↦ ?_) (fun chi hchi i hi ↦ ?_)
    · obtain ⟨_, _, _, t, he₀, hf₀, hlfeq⟩ := hlf i hi
      obtain ⟨m, hm⟩ := exists_int_apply_coroot_of_genWeightSpace_ne_bot
        (H.isNonZero_coe_root i) t he₀ hf₀ hlfeq hchi
      exact ⟨m, by rw [rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, hm]⟩
    · obtain ⟨_, _, _, t, he₀, hf₀, hlfeq⟩ := hlf i hi
      rw [Set.mem_ofPred_eq, coe_rootSystem_reflection_apply]
      exact genWeightSpace_sub_apply_coroot_smul_ne_bot
        (H.isNonZero_coe_root i) t he₀ hf₀ hlfeq hchi
  have hWfin :
      {chi : H → K | (genWeightSpace M chi : LieSubmodule K H M).toSubmodule ≠ ⊥}.Finite :=
    Set.Finite.subset (hSfin.image fun psi : Dual K H ↦ (psi : H → K)) fun chi hchi ↦ by
      obtain ⟨nu, -, heq⟩ :=
        TauCeti.exists_sub_eq_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
          hv hgen (by simpa using hchi)
      exact ⟨lam - nu, by rw [Set.mem_ofPred_eq, heq]; simpa using hchi, heq⟩
  let _ : Fintype {chi : H → K |
      (genWeightSpace M chi : LieSubmodule K H M).toSubmodule ≠ ⊥} := hWfin.fintype
  have htop_wt :
      (⨆ chi : {chi : H → K | (genWeightSpace M chi : LieSubmodule K H M).toSubmodule ≠ ⊥},
        (genWeightSpace M (chi : H → K) : LieSubmodule K H M).toSubmodule) = ⊤ := by
    refine (iSup_ne_bot_subtype
      (f := fun chi : H → K ↦ (genWeightSpace M chi : LieSubmodule K H M).toSubmodule)).trans
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr (eq_top_iff.mpr ?_))
    open TauCeti in
    rw [← iSup_genWeightSpace_sub_posRootCone_eq_top_of_isHighestWeightVector_of_lieSpan_eq_top
      hv hgen]
    exact iSup₂_le fun nu _ ↦
      le_iSup (fun chi : H → K ↦ genWeightSpace M chi) ((lam - nu : Dual K H) : H → K)
  apply Module.Finite.of_fg_top; rw [← htop_wt]
  exact Submodule.fg_iSup _ fun chi ↦ (Submodule.fg_iff_finiteDimensional _).mpr
    (TauCeti.finiteDimensional_genWeightSpace_of_isHighestWeightVector_of_lieSpan_eq_top
      hv hgen (chi : H → K))

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
private theorem pow_toEnd_eq_pow_ι_smul {M : Type*} [AddCommGroup M] [Module K M]
    [Module U M] [LieRingModule L M] [LieModule K L M]
    (hcompat : ∀ (x : L) (m : M), (ι K x : U) • m = ⁅x, m⁆) (x : L) (n : ℕ) (m : M) :
    ((toEnd K L M x) ^ n) m = ((ι K x : U) ^ n) • m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_smul, toEnd_apply_apply, ← hcompat]

section WithBase
variable (b : (IsKilling.rootSystem H).Base)

/-- The defining left ideal $I_\lambda \subseteq U(\mathfrak{g})$ of `irreducibleQuotient b lam`. -/
noncomputable def definingIdeal (lam : Dual K H) : Submodule U U where
  carrier := {u | representation K L (irreducibleQuotient b lam) u
    (irreducibleQuotientGenerator b lam) = 0}
  add_mem' ha hc := by
    simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at ha hc ⊢; rw [ha, hc, add_zero]
  zero_mem' := by simp
  smul_mem' u x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_apply_eq_comp] at hx ⊢
    rw [hx, map_zero]

@[simp] theorem mem_definingIdeal_iff (lam : Dual K H) {u : U} : u ∈ definingIdeal b lam ↔
    representation K L (irreducibleQuotient b lam) u (irreducibleQuotientGenerator b lam) = 0 :=
  Iff.rfl

/-- The defining left ideal `definingIdeal b lam` is proper. -/
@[simp] theorem definingIdeal_ne_top (lam : Dual K H) : definingIdeal b lam ≠ ⊤ := fun htop ↦ by
  have h1 : (1 : U) ∈ definingIdeal b lam := htop ▸ Submodule.mem_top
  rw [mem_definingIdeal_iff, map_one, one_apply_eq_self] at h1
  exact (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b lam).ne_zero h1

/-- Canonical `L`-action on `U(L) ⧸ definingIdeal b lam`. -/
noncomputable instance instLieRingModuleQuotientDefiningIdeal (lam : Dual K H) :
    LieRingModule L (U ⧸ definingIdeal b lam) := asLieRingModule K L (U ⧸ definingIdeal b lam)

/-- Canonical `K`-Lie-module structure on `U(L) ⧸ definingIdeal b lam`. -/
noncomputable instance instLieModuleQuotientDefiningIdeal (lam : Dual K H) :
    LieModule K L (U ⧸ definingIdeal b lam) := asLieModule K L (U ⧸ definingIdeal b lam)

private noncomputable def quotientDefiningIdealLinearEquiv (lam : Dual K H) :
    let _ : Module U (irreducibleQuotient b lam) := asModule K L (irreducibleQuotient b lam)
    (U ⧸ definingIdeal b lam) ≃ₗ[U] irreducibleQuotient b lam := by
  let _ : Module U (irreducibleQuotient b lam) := asModule K L (irreducibleQuotient b lam)
  let f := LinearMap.toSpanSingleton U (irreducibleQuotient b lam)
    (irreducibleQuotientGenerator b lam)
  have hf : ∀ u : U, f u =
      representation K L (irreducibleQuotient b lam) u (irreducibleQuotientGenerator b lam) :=
    fun u ↦ asModule_smul_def K L _ u _
  have hker : definingIdeal b lam = LinearMap.ker f := by
    ext u; rw [mem_definingIdeal_iff, LinearMap.mem_ker, hf]
  refine (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective fun m ↦ ?_)
  obtain ⟨u, hu⟩ :=
    TauCeti.UniversalEnvelopingAlgebra.exists_representation_apply_eq_of_lieSpan_eq_top
      (TauCeti.lieSpan_irreducibleQuotientGenerator_eq_top b lam) m
  exact ⟨u, (hf u).trans hu⟩

/-- The canonical Lie-module isomorphism $U(\mathfrak{g}) / I_\lambda \simeq V(\lambda)$. -/
noncomputable def quotientDefiningIdealEquiv (lam : Dual K H) :
    (U ⧸ definingIdeal b lam) ≃ₗ⁅K,L⁆ irreducibleQuotient b lam :=
  let _ : Module U (irreducibleQuotient b lam) := asModule K L (irreducibleQuotient b lam)
  have _ : IsScalarTower K U (irreducibleQuotient b lam) := isScalarTower_asModule K L _
  (TauCeti.UniversalEnvelopingAlgebra.lieModuleEquivEquivLinearEquiv
    (fun x q ↦ (asLieRingModule_bracket K L _ x q).symm) (asModule_ι_smul K L _)).symm
    (quotientDefiningIdealLinearEquiv b lam)

@[simp] theorem quotientDefiningIdealEquiv_mk (lam : Dual K H) (u : U) :
    quotientDefiningIdealEquiv b lam (Submodule.Quotient.mk u) =
      representation K L (irreducibleQuotient b lam) u (irreducibleQuotientGenerator b lam) := by
  let _ : Module U (irreducibleQuotient b lam) := asModule K L (irreducibleQuotient b lam)
  have _ : IsScalarTower K U (irreducibleQuotient b lam) := isScalarTower_asModule K L _
  unfold quotientDefiningIdealEquiv
  rw [TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleEquivEquivLinearEquiv_symm]
  exact asModule_smul_def K L _ u _

/-- `quotientDefiningIdealEquiv` sends the class of `1` to `irreducibleQuotientGenerator`. -/
theorem quotientDefiningIdealEquiv_mk_one (lam : Dual K H) :
    quotientDefiningIdealEquiv b lam (Submodule.Quotient.mk 1) =
      irreducibleQuotientGenerator b lam := by simp

/-- The Verma ideal `TauCeti.vermaIdeal b lam` is contained in `definingIdeal b lam`. -/
theorem vermaIdeal_le_definingIdeal (lam : Dual K H) :
    TauCeti.vermaIdeal b lam ≤ definingIdeal b lam := fun u hu ↦ by
  rw [mem_definingIdeal_iff, ← TauCeti.irreducibleQuotientMk_vermaGenerator, ← map_representation,
    TauCeti.representation_vermaModule_apply, TauCeti.smul_vermaGenerator,
    (TauCeti.vermaMk_eq_zero_iff b lam).mpr hu, map_zero]

/-- Every element of the positive nilradical lies in `definingIdeal b lam`. -/
theorem ι_mem_definingIdeal_of_mem_positiveNilradical (lam : Dual K H) {e : L}
    (he : e ∈ positiveNilradical H b) : (ι K e : U) ∈ definingIdeal b lam := by
  rw [mem_definingIdeal_iff, TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
  exact (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator
    b lam).lie_eq_zero_of_mem_positiveNilradical he

/-- For every Cartan element `h : H`, `ι K h - lam h` lies in `definingIdeal b lam`. -/
theorem ι_sub_algebraMap_mem_definingIdeal (lam : Dual K H) (h : H) :
    (ι K (h : L) : U) - algebraMap K U (lam h) ∈ definingIdeal b lam := by
  rw [mem_definingIdeal_iff, map_sub, LinearMap.sub_apply,
    TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, AlgHom.commutes,
    Module.algebraMap_end_apply,
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b lam).lie_eq_smul h, sub_self]

/-- Left commutators with elements of the positive nilradical preserve `definingIdeal b lam`. -/
theorem commutator_mem_definingIdeal_of_mem_positiveNilradical (lam : Dual K H) {e : L}
    (he : e ∈ positiveNilradical H b) {u : U} (hu : u ∈ definingIdeal b lam) :
    (ι K e : U) * u - u * (ι K e : U) ∈ definingIdeal b lam :=
  sub_mem ((definingIdeal b lam).smul_mem (ι K e : U) hu)
    ((definingIdeal b lam).smul_mem u (ι_mem_definingIdeal_of_mem_positiveNilradical b lam he))

/-- For dominant integral `lam`, `α ∈ R^+`, and `f ∈ L_{-α}`, `(ι K f)^(lam(α^∨)+1) ∈ I_lam`. -/
theorem pow_ι_mem_definingIdeal_of_mem_posRoots {lam : Dual K H} (hlam : IsDominantIntegral b lam)
    {α : H.root} (hα : α ∈ posRoots (IsKilling.rootSystem H) b)
    {f : L} (hf : f ∈ rootSpace H ((-(α : Weight K H L) : Weight K H L) : H → K))
    {k : ℕ} (hk : lam ((IsKilling.rootSystem H).coroot α) = (k : K)) :
    (ι K f : U) ^ (k + 1) ∈ definingIdeal b lam := by
  have _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  have hα0 : (α : Weight K H L).IsNonZero := H.isNonZero_coe_root α
  obtain ⟨h₀, e₀, f₀, ht, he₀, hf₀⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα0
  have hv := TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b lam
  have hP : ht.HasPrimitiveVectorWith (irreducibleQuotientGenerator b lam) (k : K) := ⟨hv.ne_zero,
    by rw [ht.h_eq_coroot hα0 he₀ hf₀, ← hk, IsKilling.rootSystem_coroot_apply]
       exact hv.lie_eq_smul _, hv.lie_eq_zero_of_mem_rootSpace hα he₀⟩
  obtain ⟨d, rfl⟩ := exists_smul_eq_of_mem_rootSpace hα0.neg ht.f_ne_zero hf₀ hf
  rw [mem_definingIdeal_iff, map_pow, TauCeti.UniversalEnvelopingAlgebra.representation_ι,
    map_smul, smul_pow, LinearMap.smul_apply, hP.pow_toEnd_f_eq_zero_of_eq_nat rfl, smul_zero]

/-- Humphreys generating set for $I_\lambda$: Verma relations plus `(ι K f) ^ (k + 1)` on `b`. -/
noncomputable def humphreysGenerators (lam : Dual K H) : Set U :=
  Set.range (fun x : H ↦ (ι K (x : L) : U) - algebraMap K U (lam x)) ∪
    (fun x : L ↦ (ι K x : U)) '' (positiveNilradical H b : Set L) ∪
    {u | ∃ (i : H.root) (_ : i ∈ b.support) (k : ℕ) (f : L),
      lam ((IsKilling.rootSystem H).coroot i) = (k : K) ∧
      f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K) ∧ u = (ι K f : U) ^ (k + 1)}

theorem mem_humphreysGenerators_iff (lam : Dual K H) {u : U} : u ∈ humphreysGenerators b lam ↔
    (∃ x : H, (ι K (x : L) : U) - algebraMap K U (lam x) = u) ∨
    (∃ e ∈ positiveNilradical H b, (ι K e : U) = u) ∨
    ∃ (i : H.root) (_ : i ∈ b.support) (k : ℕ) (f : L),
      lam ((IsKilling.rootSystem H).coroot i) = (k : K) ∧
      f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K) ∧
      u = (ι K f : U) ^ (k + 1) := by
  simp only [humphreysGenerators, Set.mem_union, Set.mem_range, Set.mem_image, SetLike.mem_coe,
    Set.mem_ofPred_eq, or_assoc]

/-- Humphreys generating set using one chosen simple lowering vector `f i` per `i ∈ b.support`. -/
noncomputable def humphreysSimpleGenerators (lam : Dual K H) (f : H.root → L) : Set U :=
  Set.range (fun x : H ↦ (ι K (x : L) : U) - algebraMap K U (lam x)) ∪
    (fun x : L ↦ (ι K x : U)) '' (positiveNilradical H b : Set L) ∪
    {u | ∃ (i : H.root) (_ : i ∈ b.support) (k : ℕ),
      lam ((IsKilling.rootSystem H).coroot i) = (k : K) ∧ u = (ι K (f i) : U) ^ (k + 1)}

theorem mem_humphreysSimpleGenerators_iff (lam : Dual K H) (f : H.root → L) {u : U} :
    u ∈ humphreysSimpleGenerators b lam f ↔
      (∃ x : H, (ι K (x : L) : U) - algebraMap K U (lam x) = u) ∨
      (∃ e ∈ positiveNilradical H b, (ι K e : U) = u) ∨
      ∃ (i : H.root) (_ : i ∈ b.support) (k : ℕ),
        lam ((IsKilling.rootSystem H).coroot i) = (k : K) ∧ u = (ι K (f i) : U) ^ (k + 1) := by
  simp only [humphreysSimpleGenerators, Set.mem_union, Set.mem_range, Set.mem_image,
    SetLike.mem_coe, Set.mem_ofPred_eq, or_assoc]

/-- Positive-root generating set $\{e_\alpha, h_\alpha - \lambda(h_\alpha),
f_\alpha^{\lambda(h_\alpha)+1} \mid \alpha \in R^+\}$ for chosen root vectors `e` and `f`. -/
noncomputable def humphreysPosRootGenerators (lam : Dual K H) (e f : H.root → L) : Set U :=
  {u | ∃ α ∈ posRoots (IsKilling.rootSystem H) b, u = (ι K (e α) : U)} ∪
    {u | ∃ α ∈ posRoots (IsKilling.rootSystem H) b,
      u = (ι K ((IsKilling.rootSystem H).coroot α : L) : U) -
        algebraMap K U (lam ((IsKilling.rootSystem H).coroot α))} ∪
    {u | ∃ (α : H.root) (_ : α ∈ posRoots (IsKilling.rootSystem H) b) (k : ℕ),
      lam ((IsKilling.rootSystem H).coroot α) = (k : K) ∧ u = (ι K (f α) : U) ^ (k + 1)}

theorem mem_humphreysPosRootGenerators_iff (lam : Dual K H) (e f : H.root → L) {u : U} :
    u ∈ humphreysPosRootGenerators b lam e f ↔
      (∃ α ∈ posRoots (IsKilling.rootSystem H) b, u = (ι K (e α) : U)) ∨
      (∃ α ∈ posRoots (IsKilling.rootSystem H) b,
        u = (ι K ((IsKilling.rootSystem H).coroot α : L) : U) -
          algebraMap K U (lam ((IsKilling.rootSystem H).coroot α))) ∨
      ∃ (α : H.root) (_ : α ∈ posRoots (IsKilling.rootSystem H) b) (k : ℕ),
        lam ((IsKilling.rootSystem H).coroot α) = (k : K) ∧ u = (ι K (f α) : U) ^ (k + 1) := by
  simp only [humphreysPosRootGenerators, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- **Humphreys' presentation of the defining left ideal**: for a dominant integral weight `lam`,
`definingIdeal b lam` is generated as a left ideal of `U(L)` by `humphreysGenerators b lam`. -/
theorem definingIdeal_eq_span_humphreys {lam : Dual K H} (hlam : IsDominantIntegral b lam) :
    definingIdeal b lam = Submodule.span U (humphreysGenerators b lam) := by
  set J : Submodule U U := Submodule.span U (humphreysGenerators b lam)
  have hJle : J ≤ definingIdeal b lam := Submodule.span_le.mpr fun u hu ↦ by
    rcases (mem_humphreysGenerators_iff b lam).mp hu with
      ⟨x, rfl⟩ | ⟨e, he, rfl⟩ | ⟨i, hi, k, f, hk, hf, rfl⟩
    · exact ι_sub_algebraMap_mem_definingIdeal b lam x
    · exact ι_mem_definingIdeal_of_mem_positiveNilradical b lam he
    · exact pow_ι_mem_definingIdeal_of_mem_posRoots b hlam
        (support_subset_posRoots (IsKilling.rootSystem H) b hi) hf hk
  let M := U ⧸ J; let _ := asLieRingModule K L M; have _ := asLieModule K L M
  have hcompat : ∀ (x : L) (m : M), (ι K x : U) • m = ⁅x, m⁆ := fun x m ↦
    (asLieRingModule_bracket K L M x m).symm
  let v : M := Submodule.Quotient.mk 1
  have hsmul_v : ∀ u : U, u • v = Submodule.Quotient.mk u := fun u ↦ by
    change u • Submodule.Quotient.mk (p := J) 1 = Submodule.Quotient.mk u
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hv_ne : v ≠ 0 := fun h0 ↦ definingIdeal_ne_top b lam (eq_top_iff.mpr fun u _ ↦ by
    rw [← mul_one u]; exact (definingIdeal b lam).smul_mem u
      (hJle ((Submodule.Quotient.mk_eq_zero J).mp h0)))
  have hv : TauCeti.IsHighestWeightVector b lam v := TauCeti.isHighestWeightVector_iff.mpr
    ⟨hv_ne, fun x ↦ by
      rw [← hcompat, ← sub_eq_zero, ← algebraMap_smul U (lam x) v, ← sub_smul, hsmul_v,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ((mem_humphreysGenerators_iff b lam).mpr (Or.inl ⟨x, rfl⟩)),
      fun e he ↦ by
        rw [← hcompat, hsmul_v, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span
          ((mem_humphreysGenerators_iff b lam).mpr (Or.inr (Or.inl ⟨e, he, rfl⟩)))⟩
  have hgen : LieSubmodule.lieSpan K L {v} = ⊤ :=
    (TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso hcompat).injective <| by
      rw [TauCeti.UniversalEnvelopingAlgebra.lieSubmoduleOrderIso_lieSpan, OrderIso.map_top,
        eq_top_iff]; intro m _; obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective J m
      rw [← hsmul_v u]; exact Submodule.smul_mem _ u (Submodule.subset_span rfl)
  have hlf : ∀ i ∈ b.support, ∃ (h₀ e₀ f₀ : L) (t : IsSl2Triple h₀ e₀ f₀),
      e₀ ∈ rootSpace H (i : Weight K H L) ∧ f₀ ∈ rootSpace H (-(i : Weight K H L)) ∧
      TauCeti.locallyFiniteSubmodule K M (t.toLieSubalgebra K : Set L) = ⊤ := fun i hi ↦ by
    obtain ⟨k, hk⟩ := TauCeti.isDominantIntegral_iff.mp hlam i hi
    have hα : (i : Weight K H L).IsNonZero := H.isNonZero_coe_root i
    obtain ⟨h₀, e₀, f₀, t, he₀, hf₀⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    have hP : t.HasPrimitiveVectorWith v (k : K) := ⟨hv.ne_zero, by
      rw [t.h_eq_coroot hα he₀ hf₀, ← hk, IsKilling.rootSystem_coroot_apply]
      exact hv.lie_eq_smul _,
      hv.lie_eq_zero_of_mem_rootSpace (support_subset_posRoots (IsKilling.rootSystem H) b hi) he₀⟩
    have hzero : ((toEnd K L M f₀) ^ (k + 1)) v = 0 := by
      rw [pow_toEnd_eq_pow_ι_smul hcompat, hsmul_v, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span
        ((mem_humphreysGenerators_iff b lam).mpr (Or.inr (Or.inr ⟨i, hi, k, f₀, hk, hf₀, rfl⟩)))
    set N₀ : Submodule K M := (TauCeti.weightStringSubmodule hP).toSubmodule
    have hspanN₀ : N₀ = Submodule.span K
        (Set.range fun j : Fin (k + 1) ↦ ((toEnd K L M f₀) ^ (j : ℕ)) v) := by
      rw [show N₀ = _ from TauCeti.weightStringSubmodule_toSubmodule hP]
      refine le_antisymm (Submodule.span_le.mpr ?_)
        (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Submodule.subset_span ⟨(j : ℕ), rfl⟩)
      rintro _ ⟨j, rfl⟩; by_cases hj : j < k + 1
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · dsimp only; rw [Module.End.pow_map_zero_of_le (Nat.le_of_not_gt hj) hzero]
        exact Submodule.zero_mem _
    have hv_mem : v ∈ TauCeti.locallyFiniteSubmodule K M (t.toLieSubalgebra K : Set L) :=
      TauCeti.mem_locallyFiniteSubmodule.mpr
        ⟨N₀, hspanN₀.symm ▸ Submodule.fg_span (Set.finite_range _),
          fun x hx w hw ↦ (TauCeti.weightStringSubmodule hP).lie_mem (x := ⟨x, hx⟩) hw,
          TauCeti.mem_weightStringSubmodule hP⟩
    exact ⟨h₀, e₀, f₀, t, he₀, hf₀, eq_top_iff.mpr <|
      hgen ▸ LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hv_mem)⟩
  have _ := finiteDimensional_of_isHighestWeightVector_of_locallyFinite hv hgen hlf
  have _ := isIrreducible_of_finiteDimensional_of_isHighestWeightVector hv hgen
  let ψ : M →ₗ⁅K,L⁆ (U ⧸ definingIdeal b lam) :=
    (TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv hcompat
      (fun x q ↦ (asLieRingModule_bracket K L _ x q).symm)).symm (Submodule.factor hJle)
  have hψ_mk : ∀ u : U, ψ (Submodule.Quotient.mk u) = Submodule.Quotient.mk u := fun u ↦ by
    dsimp only [ψ]; rw [TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv_symm]; rfl
  have hker_bot : ψ.ker = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top ψ.ker).resolve_right fun htop ↦
    definingIdeal_ne_top b lam (eq_top_iff.mpr fun u _ ↦ by
      have hv0 : ψ v = 0 := LieModuleHom.mem_ker.mp (htop ▸ LieSubmodule.mem_top v)
      rw [hψ_mk 1, Submodule.Quotient.mk_eq_zero] at hv0
      rw [← mul_one u]; exact (definingIdeal b lam).smul_mem u hv0)
  refine le_antisymm (fun u hu ↦ (Submodule.Quotient.mk_eq_zero J).mp ?_) hJle
  have hmk : Submodule.Quotient.mk (p := J) u ∈ ψ.ker := by
    rw [LieModuleHom.mem_ker, hψ_mk, Submodule.Quotient.mk_eq_zero]; exact hu
  rwa [hker_bot, LieSubmodule.mem_bot] at hmk

/-- Fixed-root-vector version of Humphreys' presentation for simple lowering vectors `f i`. -/
theorem definingIdeal_eq_span_humphreysSimpleGenerators {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) (f : H.root → L)
    (hf_mem : ∀ i ∈ b.support, f i ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K))
    (hf_ne : ∀ i ∈ b.support, f i ≠ 0) :
    definingIdeal b lam = Submodule.span U (humphreysSimpleGenerators b lam f) := by
  rw [definingIdeal_eq_span_humphreys b hlam]
  refine le_antisymm (Submodule.span_le.mpr fun u hu ↦ ?_) (Submodule.span_le.mpr fun u hu ↦ ?_)
  · rcases (mem_humphreysGenerators_iff b lam).mp hu with
      ⟨x, rfl⟩ | ⟨e, he, rfl⟩ | ⟨i, hi, k, g, hk, hg, rfl⟩
    · exact Submodule.subset_span ((mem_humphreysSimpleGenerators_iff b lam f).mpr (.inl ⟨x, rfl⟩))
    · exact Submodule.subset_span
        ((mem_humphreysSimpleGenerators_iff b lam f).mpr (.inr (.inl ⟨e, he, rfl⟩)))
    · obtain ⟨d, rfl⟩ := exists_smul_eq_of_mem_rootSpace
        (H.isNonZero_coe_root i).neg (hf_ne i hi) (hf_mem i hi) hg
      rw [show (ι K (d • f i) : U) ^ (k + 1) =
          (algebraMap K U (d ^ (k + 1))) • ((ι K (f i) : U) ^ (k + 1)) by
        rw [map_smul, smul_pow, algebraMap_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ((mem_humphreysSimpleGenerators_iff b lam f).mpr (.inr (.inr ⟨i, hi, k, hk, rfl⟩))))
  · rcases (mem_humphreysSimpleGenerators_iff b lam f).mp hu with
      ⟨x, rfl⟩ | ⟨e, he, rfl⟩ | ⟨i, hi, k, hk, rfl⟩
    · exact Submodule.subset_span ((mem_humphreysGenerators_iff b lam).mpr (.inl ⟨x, rfl⟩))
    · exact Submodule.subset_span
        ((mem_humphreysGenerators_iff b lam).mpr (.inr (.inl ⟨e, he, rfl⟩)))
    · exact Submodule.subset_span ((mem_humphreysGenerators_iff b lam).mpr
        (.inr (.inr ⟨i, hi, k, f i, hk, hf_mem i hi, rfl⟩)))

/-- Positive-root version of Humphreys' presentation matching the generating set
$\{e_\alpha, h_\alpha - \lambda(h_\alpha), f_\alpha^{\lambda(h_\alpha)+1} \mid \alpha \in R^+\}$. -/
theorem definingIdeal_eq_span_humphreysPosRootGenerators {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) (e f : H.root → L)
    (he_mem : ∀ α ∈ posRoots (IsKilling.rootSystem H) b,
      e α ∈ rootSpace H ((α : Weight K H L) : H → K))
    (he_ne : ∀ α ∈ posRoots (IsKilling.rootSystem H) b, e α ≠ 0)
    (hf_mem : ∀ α ∈ posRoots (IsKilling.rootSystem H) b,
      f α ∈ rootSpace H ((-(α : Weight K H L) : Weight K H L) : H → K))
    (hf_ne : ∀ α ∈ posRoots (IsKilling.rootSystem H) b, f α ≠ 0) :
    definingIdeal b lam = Submodule.span U (humphreysPosRootGenerators b lam e f) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun u hu ↦ ?_)
  · rw [definingIdeal_eq_span_humphreysSimpleGenerators b hlam f
      (fun i hi ↦ hf_mem i (support_subset_posRoots (IsKilling.rootSystem H) b hi))
      (fun i hi ↦ hf_ne i (support_subset_posRoots (IsKilling.rootSystem H) b hi)),
      Submodule.span_le]
    intro u hu; rcases (mem_humphreysSimpleGenerators_iff b lam f).mp hu with
      ⟨x, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨i, hi, k, hk, rfl⟩
    · clear hu
      have hx : x ∈ Submodule.span K ((IsKilling.rootSystem H).coroot '' b.support) := by
        rw [← Submodule.span_span_of_tower (R := ℤ), b.span_int_coroot_support,
          Submodule.span_span_of_tower, RootPairing.IsRootSystem.span_coroot_eq_top]; trivial
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        exact Submodule.subset_span ((mem_humphreysPosRootGenerators_iff b lam e f).mpr
          (.inr (.inl ⟨i, support_subset_posRoots (IsKilling.rootSystem H) b hi, rfl⟩)))
      | zero => simp
      | add y z _ _ hy hz =>
        rw [show (ι K ((y + z : H) : L) : U) - algebraMap K U (lam (y + z)) =
            ((ι K (y : L) : U) - algebraMap K U (lam y)) +
            ((ι K (z : L) : U) - algebraMap K U (lam z)) by
          change (ι K ((y : L) + (z : L)) : U) - algebraMap K U (lam (y + z)) = _
          rw [map_add, map_add, map_add]; abel]
        exact Submodule.add_mem _ hy hz
      | smul c y _ hy =>
        rw [show (ι K ((c • y : H) : L) : U) - algebraMap K U (lam (c • y)) =
            (algebraMap K U c) • ((ι K (y : L) : U) - algebraMap K U (lam y)) by
          change (ι K (c • (y : L)) : U) - algebraMap K U (lam (c • y)) = _
          rw [map_smul, map_smul, smul_eq_mul, map_mul, smul_sub, algebraMap_smul,
            smul_eq_mul, ← Algebra.smul_def]]
        exact Submodule.smul_mem _ _ hy
    · rw [TauCeti.mem_positiveNilradical, TauCeti.rootSpaceSpan_eq_iSup] at hn
      refine LieSubmodule.iSup_induction _
        (motive := fun z ↦ (ι K z : U) ∈ Submodule.span U (humphreysPosRootGenerators b lam e f))
        hn (fun α _ hz ↦ ?_) (by simp) (fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz)
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root α.1)
        (he_ne α.1 α.2) (he_mem α.1 α.2) (by simpa only [Weight.coe_coe] using hz)
      rw [map_smul, ← algebraMap_smul U c]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ((mem_humphreysPosRootGenerators_iff b lam e f).mpr (.inl ⟨α.1, α.2, rfl⟩)))
    · exact Submodule.subset_span ((mem_humphreysPosRootGenerators_iff b lam e f).mpr
        (.inr (.inr ⟨i, support_subset_posRoots (IsKilling.rootSystem H) b hi, k, hk, rfl⟩)))
  · rcases (mem_humphreysPosRootGenerators_iff b lam e f).mp hu with
      ⟨α, hα, rfl⟩ | ⟨α, _, rfl⟩ | ⟨α, hα, k, hk, rfl⟩
    · exact ι_mem_definingIdeal_of_mem_positiveNilradical b lam
        (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hα (he_mem α hα))
    · exact ι_sub_algebraMap_mem_definingIdeal b lam ((IsKilling.rootSystem H).coroot α)
    · exact pow_ι_mem_definingIdeal_of_mem_posRoots b hlam hα (hf_mem α hα) hk

end WithBase
end DefiningIdeal

/-! ### Part 2: PBW Filtration on $V(\lambda)$ and PBW-Degenerate Ideal $I^a(\lambda)$ -/

section PBWHelpers

variable {K : Type u} {L₀ : Type v} {κ : Type w}
  [Field K] [LieRing L₀] [LieAlgebra K L₀] [LinearOrder κ]

local notation "U₀" => _root_.UniversalEnvelopingAlgebra K L₀

/-- Expand `p : MvPolynomial σ K` as a `K`-linear combination of monic monomials. -/
theorem as_sum_smul_monomial {σ : Type*} (p : MvPolynomial σ K) :
    p = ∑ s ∈ p.support, p.coeff s • monomial s (1 : K) := by
  conv_lhs => rw [p.as_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Coefficient of `b₀.pbwEquiv y` at `s` agrees with `b₀.pbwBasis.repr y s`. -/
theorem coeff_pbwEquiv_eq_repr (b₀ : Basis κ K L₀) (y : U₀) (s : κ →₀ ℕ) :
    (b₀.pbwEquiv y).coeff s = b₀.pbwBasis.repr y s := by
  have hy : y = ∑ t ∈ (b₀.pbwBasis.repr y).support, (b₀.pbwBasis.repr y t) • b₀.pbwBasis t := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      (b₀.pbwBasis.linearCombination_repr y).symm
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, Module.Basis.pbwEquiv_apply, Module.Basis.pbwEval_pbwBasis,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h <;> [rfl; exact (Finsupp.notMem_support_iff.mp h).symm]

/-- `y ∈ pbwFiltration K L₀ d` iff every exponent in `(b₀.pbwEquiv y).support` has degree `≤ d`. -/
theorem mem_pbwFiltration_pbwEquiv_iff (b₀ : Basis κ K L₀) {d : ℕ} {y : U₀} :
    y ∈ pbwFiltration K L₀ d ↔ ∀ s ∈ (b₀.pbwEquiv y).support, s.degree ≤ d := by
  rw [b₀.mem_pbwFiltration_iff_pbwBasis_repr]
  exact forall_congr' fun s ↦ by
    simp only [MvPolynomial.mem_support_iff, Finsupp.mem_support_iff, coeff_pbwEquiv_eq_repr]

/-- `y ∈ pbwFiltrationPrevious K L₀ d` iff all `(b₀.pbwEquiv y).support` degrees are `< d`. -/
theorem mem_pbwFiltrationPrevious_pbwEquiv_iff (b₀ : Basis κ K L₀) {d : ℕ} {y : U₀} :
    y ∈ pbwFiltrationPrevious K L₀ d ↔ ∀ s ∈ (b₀.pbwEquiv y).support, s.degree < d := by
  cases d with
  | zero =>
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero, Submodule.mem_bot]
    refine ⟨by rintro rfl s hs; simp at hs, fun h ↦ b₀.pbwEquiv.injective ?_⟩
    rw [map_zero]; ext s; by_contra hne
    exact Nat.not_lt_zero _ (h s (MvPolynomial.mem_support_iff.mpr (by simpa using hne)))
  | succ d =>
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ,
      mem_pbwFiltration_pbwEquiv_iff b₀]
    exact forall_congr' fun s ↦ imp_congr_right fun _ ↦ Nat.lt_succ_iff.symm

/-- Every PBW basis element of degree `≤ d` lies in `pbwFiltration K L₀ d`. -/
theorem pbwBasis_mem_pbwFiltration (b₀ : Basis κ K L₀) {d : ℕ} {s : κ →₀ ℕ} (hs : s.degree ≤ d) :
    b₀.pbwBasis s ∈ pbwFiltration K L₀ d := by
  rw [mem_pbwFiltration_pbwEquiv_iff b₀, Module.Basis.pbwEquiv_apply, Module.Basis.pbwEval_pbwBasis]
  exact fun a ha ↦ Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha) ▸ hs

/-- Every PBW basis element of degree `< d` lies in `pbwFiltrationPrevious K L₀ d`. -/
theorem pbwBasis_mem_pbwFiltrationPrevious (b₀ : Basis κ K L₀) {d : ℕ} {s : κ →₀ ℕ}
    (hs : s.degree < d) : b₀.pbwBasis s ∈ pbwFiltrationPrevious K L₀ d := by
  rw [mem_pbwFiltrationPrevious_pbwEquiv_iff b₀, Module.Basis.pbwEquiv_apply,
    Module.Basis.pbwEval_pbwBasis]
  exact fun a ha ↦ Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha) ▸ hs

/-- `b₀.pbwEquiv.symm` maps degree-`d` homogeneous components into `pbwFiltration K L₀ d`. -/
theorem pbwEquiv_symm_homogeneousComponent_mem_pbwFiltration (b₀ : Basis κ K L₀) (d : ℕ)
    (p : MvPolynomial κ K) :
    b₀.pbwEquiv.symm (homogeneousComponent d p) ∈ pbwFiltration K L₀ d := by
  rw [mem_pbwFiltration_pbwEquiv_iff b₀, LinearEquiv.apply_symm_apply]; intro s hs
  rw [MvPolynomial.support_homogeneousComponent] at hs; exact (Finset.mem_filter.mp hs).2.le

/-- Within `pbwFiltration K L₀ d`, `y ∈ pbwFiltrationPrevious K L₀ d` iff top symbol vanishes. -/
theorem mem_pbwFiltrationPrevious_iff_homogeneousComponent_eq_zero (b₀ : Basis κ K L₀)
    {d : ℕ} {y : U₀} (hy : y ∈ pbwFiltration K L₀ d) :
    y ∈ pbwFiltrationPrevious K L₀ d ↔ homogeneousComponent d (b₀.pbwEquiv y) = 0 := by
  rw [mem_pbwFiltrationPrevious_pbwEquiv_iff b₀]
  have hle := (mem_pbwFiltration_pbwEquiv_iff b₀).mp hy
  refine ⟨fun hlt ↦ MvPolynomial.homogeneousComponent_eq_zero' d _ fun s hs ↦ ne_of_lt (hlt s hs),
    fun hzero s hs ↦ lt_of_le_of_ne (hle s hs) fun heq ↦ ?_⟩
  have hcoeff := congrArg (lcoeff K s) hzero
  simp only [map_zero, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_homogeneousComponent, heq,
    ↓reduceIte] at hcoeff; exact MvPolynomial.mem_support_iff.mp hs hcoeff

/-- Multiplicativity of top homogeneous PBW symbols across filtration degrees `e` and `d`. -/
theorem homogeneousComponent_pbwEquiv_mul (b₀ : Basis κ K L₀) {e d : ℕ} {x y : U₀}
    (hx : x ∈ pbwFiltration K L₀ e) (hy : y ∈ pbwFiltration K L₀ d) :
    homogeneousComponent (e + d) (b₀.pbwEquiv (x * y)) =
      homogeneousComponent e (b₀.pbwEquiv x) * homogeneousComponent d (b₀.pbwEquiv y) := by
  set px := homogeneousComponent e (b₀.pbwEquiv x); set py := homogeneousComponent d (b₀.pbwEquiv y)
  have hx₀ := pbwEquiv_symm_homogeneousComponent_mem_pbwFiltration b₀ e (b₀.pbwEquiv x)
  have hy₀ := pbwEquiv_symm_homogeneousComponent_mem_pbwFiltration b₀ d (b₀.pbwEquiv y)
  have hrem : ∀ {k z}, z ∈ pbwFiltration K L₀ k →
      z - b₀.pbwEquiv.symm (homogeneousComponent k (b₀.pbwEquiv z)) ∈
        pbwFiltrationPrevious K L₀ k := fun {k z} hz ↦ by
    rw [mem_pbwFiltrationPrevious_iff_homogeneousComponent_eq_zero b₀
        (sub_mem hz (pbwEquiv_symm_homogeneousComponent_mem_pbwFiltration b₀ k _)),
      map_sub, map_sub, LinearEquiv.apply_symm_apply,
      homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous k _), sub_self]
  have hdiff : x * y - b₀.pbwEquiv.symm px * b₀.pbwEquiv.symm py ∈
      pbwFiltrationPrevious K L₀ (e + d) := by
    rw [show x * y - b₀.pbwEquiv.symm px * b₀.pbwEquiv.symm py =
        (x - b₀.pbwEquiv.symm px) * y + b₀.pbwEquiv.symm px * (y - b₀.pbwEquiv.symm py) by
      rw [sub_mul, mul_sub]; abel]
    exact add_mem (mul_mem_pbwFiltrationPrevious_left K L₀ (hrem hx) hy)
      (mul_mem_pbwFiltrationPrevious_right K L₀ hx₀ (hrem hy))
  have hdiff0 := (mem_pbwFiltrationPrevious_iff_homogeneousComponent_eq_zero b₀
    (sub_mem (mul_mem_pbwFiltration K L₀ hx hy) (mul_mem_pbwFiltration K L₀ hx₀ hy₀))).mp hdiff
  rw [map_sub, map_sub, sub_eq_zero] at hdiff0; rw [hdiff0]
  have hsum : ∀ p : MvPolynomial κ K,
      b₀.pbwEquiv.symm p = ∑ s ∈ p.support, p.coeff s • b₀.pbwBasis s := fun p ↦ by
    conv_lhs => rw [as_sum_smul_monomial p]
    simp only [map_sum, map_smul, Module.Basis.pbwEquiv_symm_monomial]
  change homogeneousComponent (e + d) (b₀.pbwEquiv (b₀.pbwEquiv.symm px * b₀.pbwEquiv.symm py)) =
    px * py
  rw [hsum px, hsum py, Finset.sum_mul_sum]
  conv_rhs => rw [as_sum_smul_monomial px, as_sum_smul_monomial py, Finset.sum_mul_sum]
  simp only [map_sum, smul_mul_smul_comm, map_smul]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  have hs_deg : s.degree = e := by_contra fun hne ↦
    MvPolynomial.mem_support_iff.mp hs ((homogeneousComponent_isHomogeneous e _).coeff_eq_zero hne)
  have ht_deg : t.degree = d := by_contra fun hne ↦
    MvPolynomial.mem_support_iff.mp ht ((homogeneousComponent_isHomogeneous d _).coeff_eq_zero hne)
  congr 1
  have hsub : b₀.pbwBasis s * b₀.pbwBasis t - b₀.pbwBasis (s + t) ∈
      pbwFiltrationPrevious K L₀ (e + d) := by
    rw [b₀.pbwBasis_apply s, b₀.pbwBasis_apply t, b₀.pbwBasis_apply (s + t),
      ← TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_append]
    have hperm : (s.toMultiset.sort (· ≤ ·) ++ t.toMultiset.sort (· ≤ ·)).Perm
        ((s + t).toMultiset.sort (· ≤ ·)) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
        Multiset.sort_eq, Finsupp.toMultiset_add]
    have hlen : (s.toMultiset.sort (· ≤ ·) ++ t.toMultiset.sort (· ≤ ·)).length = e + d := by
      rw [List.length_append, Multiset.length_sort, Multiset.length_sort,
        Finsupp.card_toMultiset_eq_degree, Finsupp.card_toMultiset_eq_degree, hs_deg, ht_deg]
    open TauCeti.UniversalEnvelopingAlgebra in
    simpa only [hlen] using pbwMonomial_sub_pbwMonomial_mem_pbwFiltrationPrevious_of_perm
      K L₀ b₀ hperm
  have h0 := (mem_pbwFiltrationPrevious_iff_homogeneousComponent_eq_zero b₀
    (sub_mem (mul_mem_pbwFiltration K L₀ (pbwBasis_mem_pbwFiltration b₀ hs_deg.le)
        (pbwBasis_mem_pbwFiltration b₀ ht_deg.le))
      (pbwBasis_mem_pbwFiltration b₀ (by rw [map_add, hs_deg, ht_deg])))).mp hsub
  rw [map_sub, map_sub, sub_eq_zero] at h0
  rw [h0, Module.Basis.pbwEquiv_apply, Module.Basis.pbwEval_pbwBasis,
    MvPolynomial.monomial_mul_monomial, one_mul,
    homogeneousComponent_eq_self (isHomogeneous_monomial (1 : K) (by rw [map_add, hs_deg, ht_deg]))]

private theorem homogeneousComponent_mul_eq_sum {σ : Type*} (d : ℕ) (r p : MvPolynomial σ K) :
    homogeneousComponent d (r * p) =
      ∑ kl ∈ Finset.antidiagonal d, homogeneousComponent kl.1 r * homogeneousComponent kl.2 p := by
  classical
  ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  by_cases hs : s.degree = d
  · simp only [hs, ↓reduceIte]; rw [MvPolynomial.coeff_mul]
    have hterm : ∀ kl ∈ Finset.antidiagonal d,
        (homogeneousComponent kl.1 r * homogeneousComponent kl.2 p).coeff s =
          ∑ x ∈ Finset.antidiagonal s with x.1.degree = kl.1 ∧ x.2.degree = kl.2,
            r.coeff x.1 * p.coeff x.2 := fun kl _ ↦ by
      rw [MvPolynomial.coeff_mul, Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to
      (g := fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ (x.1.degree, x.2.degree)) (t := Finset.antidiagonal d)]
    · exact Finset.sum_congr rfl fun kl _ ↦
        Finset.sum_congr (by ext x; simp [Prod.ext_iff]) fun _ _ ↦ rfl
    · intro x hx; rw [Finset.mem_antidiagonal] at hx ⊢; rw [← map_add, hx, hs]
  · simp only [hs, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun kl hkl ↦ ((Finset.mem_antidiagonal.mp hkl ▸
      (homogeneousComponent_isHomogeneous kl.1 r).mul (homogeneousComponent_isHomogeneous kl.2 p)) :
        IsHomogeneous _ d).coeff_eq_zero hs

/-- If `u - b₀.pbwBasis s ∈ pbwFiltrationPrevious K L₀ s.degree` and `s.degree ≤ d`, then `u`
lies in `pbwFiltration K L₀ d`. -/
theorem mem_pbwFiltration_of_sub_mem_pbwFiltrationPrevious (b₀ : Basis κ K L₀)
    {d : ℕ} {s : κ →₀ ℕ} {u : U₀} (hs : s.degree ≤ d)
    (hu : u - b₀.pbwBasis s ∈ pbwFiltrationPrevious K L₀ s.degree) :
    u ∈ pbwFiltration K L₀ d := by
  rw [show u = b₀.pbwBasis s + (u - b₀.pbwBasis s) by abel]
  exact pbwFiltration_mono K L₀ hs
    (add_mem (pbwBasis_mem_pbwFiltration b₀ le_rfl) (pbwFiltrationPrevious_le K L₀ _ hu))

/-- If `u - b₀.pbwBasis s ∈ pbwFiltrationPrevious K L₀ s.degree` and `s.degree ≤ d`, then the
degree-`d` homogeneous component of `b₀.pbwEquiv u` is `monomial s 1` if `d = s.degree` else `0`. -/
theorem homogeneousComponent_pbwEquiv_of_sub_mem_pbwFiltrationPrevious
    (b₀ : Basis κ K L₀) (d : ℕ) {s : κ →₀ ℕ} {u : U₀} (hs : s.degree ≤ d)
    (hu : u - b₀.pbwBasis s ∈ pbwFiltrationPrevious K L₀ s.degree) :
    homogeneousComponent d (b₀.pbwEquiv u) =
      if d = s.degree then monomial s (1 : K) else 0 := by
  have hrem : homogeneousComponent d (b₀.pbwEquiv (u - b₀.pbwBasis s)) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero' d _ fun a ha ↦
      ne_of_lt (lt_of_lt_of_le ((mem_pbwFiltrationPrevious_pbwEquiv_iff b₀).mp hu a ha) hs)
  have heq : homogeneousComponent d (b₀.pbwEquiv u) = homogeneousComponent d (monomial s 1) := by
    rw [← b₀.pbwEval_pbwBasis s, ← b₀.pbwEquiv_apply, ← sub_eq_zero, ← map_sub, ← map_sub, hrem]
  exact heq.trans (homogeneousComponent_of_mem (isHomogeneous_monomial (1 : K) rfl))

end PBWHelpers

section PBWDegenerate

variable {K : Type u} {L : Type v} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

local notation "Un" => _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)

/-- The evaluation map $U(\mathfrak{n}^-) \to V(\lambda)$ sending `y` to `y · v_lam`. -/
noncomputable def evalNeg (lam : Dual K H) : Un →ₗ[K] irreducibleQuotient b lam :=
  (LinearMap.applyₗ (irreducibleQuotientGenerator b lam)).comp
    ((representation K L (irreducibleQuotient b lam)).toLinearMap.comp
      (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl).toLinearMap)

theorem evalNeg_apply (lam : Dual K H) (y : Un) : evalNeg b lam y =
    representation K L (irreducibleQuotient b lam)
      (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl y)
      (irreducibleQuotientGenerator b lam) := (rfl)

@[simp] theorem evalNeg_one (lam : Dual K H) :
    evalNeg b lam 1 = irreducibleQuotientGenerator b lam := by simp [evalNeg_apply]

theorem evalNeg_mul (lam : Dual K H) (x y : Un) : evalNeg b lam (x * y) =
    representation K L (irreducibleQuotient b lam)
      (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl x)
      (evalNeg b lam y) := by simp [evalNeg_apply, map_mul]

/-- The evaluation map $U(\mathfrak{n}^-) \to V(\lambda)$ is surjective. -/
theorem evalNeg_surjective (lam : Dual K H) : Function.Surjective (evalNeg b lam) := fun m ↦ by
  obtain ⟨w, rfl⟩ := TauCeti.irreducibleQuotientMk_surjective b lam m
  refine ⟨(TauCeti.universalEnvelopingEquivVermaModule b lam).symm w, ?_⟩
  rw [evalNeg_apply, ← TauCeti.irreducibleQuotientMk_vermaGenerator, ← map_representation,
    TauCeti.representation_vermaModule_apply,
    ← TauCeti.universalEnvelopingEquivVermaModule_apply, LinearEquiv.apply_symm_apply]

/-- The negative-part defining ideal $I_\lambda \cap U(\mathfrak{n}^-) = \ker(\mathrm{evalNeg})$. -/
noncomputable def negIdeal (lam : Dual K H) : Submodule K Un := LinearMap.ker (evalNeg b lam)

theorem negIdeal_def (lam : Dual K H) : negIdeal b lam = LinearMap.ker (evalNeg b lam) := (rfl)

@[simp] theorem mem_negIdeal_iff (lam : Dual K H) {y : Un} :
    y ∈ negIdeal b lam ↔ evalNeg b lam y = 0 := Iff.rfl

/-- `y ∈ negIdeal b lam` iff its image in `U(L)` lies in `definingIdeal b lam`. -/
theorem mem_negIdeal_iff_map_mem_definingIdeal (lam : Dual K H) {y : Un} : y ∈ negIdeal b lam ↔
    TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl y ∈
      definingIdeal b lam := Iff.rfl

/-- `negIdeal b lam` is closed under left multiplication by $U(\mathfrak{n}^-)$. -/
theorem mul_mem_negIdeal (lam : Dual K H) (x : Un) {y : Un} (hy : y ∈ negIdeal b lam) :
    x * y ∈ negIdeal b lam := by
  rw [mem_negIdeal_iff, evalNeg_mul, (mem_negIdeal_iff b lam).mp hy, map_zero]

/-- The PBW filtration $V(\lambda)_d = U(\mathfrak{n}^-)_d \cdot v_\lambda$ on $V(\lambda)$. -/
noncomputable def pbwModuleFiltration (lam : Dual K H) (d : ℕ) :
    Submodule K (irreducibleQuotient b lam) :=
  Submodule.map (evalNeg b lam) (pbwFiltration K (negativeNilradical H b) d)

theorem pbwModuleFiltration_def (lam : Dual K H) (d : ℕ) : pbwModuleFiltration b lam d =
    Submodule.map (evalNeg b lam) (pbwFiltration K (negativeNilradical H b) d) := (rfl)

theorem mem_pbwModuleFiltration_iff (lam : Dual K H) {d : ℕ} {v : irreducibleQuotient b lam} :
    v ∈ pbwModuleFiltration b lam d ↔
      ∃ y ∈ pbwFiltration K (negativeNilradical H b) d, evalNeg b lam y = v := Iff.rfl

theorem pbwModuleFiltration_mono (lam : Dual K H) : Monotone (pbwModuleFiltration b lam) :=
  fun _ _ hle ↦ Submodule.map_mono (pbwFiltration_mono K _ hle)

theorem iSup_pbwModuleFiltration_eq_top (lam : Dual K H) :
    ⨆ d, pbwModuleFiltration b lam d = ⊤ := by
  simp only [pbwModuleFiltration_def, ← Submodule.map_iSup,
    TauCeti.UniversalEnvelopingAlgebra.iSup_pbwFiltration_eq_top,
    Submodule.map_top, LinearMap.range_eq_top.mpr (evalNeg_surjective b lam)]

/-- The preceding PBW filtration step on $V(\lambda)$. -/
noncomputable def pbwModuleFiltrationPrevious (lam : Dual K H) (d : ℕ) :
    Submodule K (irreducibleQuotient b lam) :=
  Submodule.map (evalNeg b lam) (pbwFiltrationPrevious K (negativeNilradical H b) d)

theorem pbwModuleFiltrationPrevious_def (lam : Dual K H) (d : ℕ) :
    pbwModuleFiltrationPrevious b lam d =
      Submodule.map (evalNeg b lam) (pbwFiltrationPrevious K (negativeNilradical H b) d) := (rfl)

theorem mem_pbwModuleFiltrationPrevious_iff (lam : Dual K H) {d : ℕ}
    {v : irreducibleQuotient b lam} : v ∈ pbwModuleFiltrationPrevious b lam d ↔
      ∃ y ∈ pbwFiltrationPrevious K (negativeNilradical H b) d, evalNeg b lam y = v := Iff.rfl

@[simp] theorem pbwModuleFiltrationPrevious_zero (lam : Dual K H) :
    pbwModuleFiltrationPrevious b lam 0 = ⊥ := by simp [pbwModuleFiltrationPrevious_def]

@[simp] theorem pbwModuleFiltrationPrevious_succ (lam : Dual K H) (d : ℕ) :
    pbwModuleFiltrationPrevious b lam (d + 1) = pbwModuleFiltration b lam d := by
  simp [pbwModuleFiltrationPrevious_def, pbwModuleFiltration_def]

section WithNegBasis

variable {ιNeg : Type w} [LinearOrder ιNeg] (bNeg : Basis ιNeg K (negativeNilradical H b))

/-- The PBW-degenerate ideal $I^a(\lambda) \subseteq S(\mathfrak{n}^-)$. -/
noncomputable def pbwDegenerateIdeal (lam : Dual K H) : Ideal (MvPolynomial ιNeg K) where
  carrier := {p | ∀ d : ℕ, ∃ y, y ∈ negIdeal b lam ∧
    y ∈ pbwFiltration K (negativeNilradical H b) d ∧
    homogeneousComponent d (bNeg.pbwEquiv y) = homogeneousComponent d p}
  add_mem' {p q} hp hq d := by
    obtain ⟨yp, hyp_id, hyp_filt, hyp_eq⟩ := hp d; obtain ⟨yq, hyq_id, hyq_filt, hyq_eq⟩ := hq d
    exact ⟨yp + yq, add_mem hyp_id hyq_id, add_mem hyp_filt hyq_filt, by
      rw [map_add, map_add, map_add, hyp_eq, hyq_eq]⟩
  zero_mem' d := ⟨0, zero_mem _, zero_mem _, by simp⟩
  smul_mem' r {p} hp d := by
    classical
    choose y hy_id hy_filt hy_eq using hp
    refine ⟨∑ kl ∈ Finset.antidiagonal d,
        bNeg.pbwEquiv.symm (homogeneousComponent kl.1 r) * y kl.2,
      Submodule.sum_mem _ fun kl _ ↦ mul_mem_negIdeal b lam _ (hy_id kl.2),
      Submodule.sum_mem _ fun kl hkl ↦ Finset.mem_antidiagonal.mp hkl ▸ mul_mem_pbwFiltration K _
        (pbwEquiv_symm_homogeneousComponent_mem_pbwFiltration bNeg kl.1 r) (hy_filt kl.2), ?_⟩
    rw [smul_eq_mul, homogeneousComponent_mul_eq_sum d r p, map_sum, map_sum]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl, homogeneousComponent_pbwEquiv_mul bNeg
      (pbwEquiv_symm_homogeneousComponent_mem_pbwFiltration bNeg kl.1 r) (hy_filt kl.2),
      LinearEquiv.apply_symm_apply,
      homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous kl.1 r), hy_eq kl.2]

theorem mem_pbwDegenerateIdeal_iff (lam : Dual K H) {p : MvPolynomial ιNeg K} :
    p ∈ pbwDegenerateIdeal b bNeg lam ↔ ∀ d : ℕ, ∃ y, y ∈ negIdeal b lam ∧
      y ∈ pbwFiltration K (negativeNilradical H b) d ∧
      homogeneousComponent d (bNeg.pbwEquiv y) = homogeneousComponent d p := Iff.rfl

/-- Membership of a degree-`d` homogeneous polynomial in `pbwDegenerateIdeal`. -/
theorem mem_pbwDegenerateIdeal_of_isHomogeneous (lam : Dual K H) {d : ℕ} {p : MvPolynomial ιNeg K}
    (hp : p.IsHomogeneous d) : p ∈ pbwDegenerateIdeal b bNeg lam ↔
      ∃ y, y ∈ negIdeal b lam ∧ y ∈ pbwFiltration K (negativeNilradical H b) d ∧
        homogeneousComponent d (bNeg.pbwEquiv y) = p := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy_id, hy_filt, hy_eq⟩ d' ↦ ?_⟩
  · obtain ⟨y, hy_id, hy_filt, hy_eq⟩ := (mem_pbwDegenerateIdeal_iff b bNeg lam).mp h d
    exact ⟨y, hy_id, hy_filt, hy_eq.trans (homogeneousComponent_eq_self hp)⟩
  · by_cases h : d' = d
    · subst h; exact ⟨y, hy_id, hy_filt, hy_eq.trans (homogeneousComponent_eq_self hp).symm⟩
    · exact ⟨0, zero_mem _, zero_mem _, by simp [homogeneousComponent_of_mem hp, h]⟩

/-- `pbwDegenerateIdeal` is a homogeneous ideal. -/
theorem mem_pbwDegenerateIdeal_iff_homogeneousComponent (lam : Dual K H)
    {p : MvPolynomial ιNeg K} : p ∈ pbwDegenerateIdeal b bNeg lam ↔
      ∀ d : ℕ, homogeneousComponent d p ∈ pbwDegenerateIdeal b bNeg lam :=
  forall_congr' fun d ↦ (mem_pbwDegenerateIdeal_of_isHomogeneous b bNeg lam
    (homogeneousComponent_isHomogeneous d p)).symm

/-- `pbwDegenerateIdeal b bNeg lam` is generated by leading homogeneous parts from `negIdeal`. -/
theorem pbwDegenerateIdeal_eq_span (lam : Dual K H) :
    pbwDegenerateIdeal b bNeg lam = Ideal.span {p | ∃ (d : ℕ) (y : _),
      y ∈ negIdeal b lam ∧ y ∈ pbwFiltration K (negativeNilradical H b) d ∧
      homogeneousComponent d (bNeg.pbwEquiv y) = p} := by
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Ideal.sum_mem _ fun d _ ↦ Ideal.subset_span ?_
    obtain ⟨y, hy_id, hy_filt, hy_eq⟩ := (mem_pbwDegenerateIdeal_iff b bNeg lam).mp hp d
    exact ⟨d, y, hy_id, hy_filt, hy_eq⟩
  · rintro p ⟨d, y, hy_id, hy_filt, rfl⟩
    rw [SetLike.mem_coe,
      mem_pbwDegenerateIdeal_of_isHomogeneous b bNeg lam (homogeneousComponent_isHomogeneous d _)]
    exact ⟨y, hy_id, hy_filt, rfl⟩

/-- `pbwDegenerateIdeal b bNeg lam` contains no unit (`1 ∉ I^a(lam)`), including at `lam = 0`. -/
theorem one_notMem_pbwDegenerateIdeal (lam : Dual K H) :
    (1 : MvPolynomial ιNeg K) ∉ pbwDegenerateIdeal b bNeg lam := fun h1 ↦ by
  obtain ⟨y, hy_id, hy_filt, hy_eq⟩ := (mem_pbwDegenerateIdeal_of_isHomogeneous b bNeg lam
    (MvPolynomial.isHomogeneous_one ιNeg K)).mp h1
  have hy_pbw : bNeg.pbwEquiv y = 1 := by
    ext s; by_cases hs : s = 0
    · subst hs; simpa [MvPolynomial.coeff_homogeneousComponent] using
        congrArg (lcoeff K (0 : ιNeg →₀ ℕ)) hy_eq
    · have hs_not : s ∉ (bNeg.pbwEquiv y).support := fun hmem ↦ hs <| by
        have hdeg0 := Nat.eq_zero_of_le_zero
          ((mem_pbwFiltration_pbwEquiv_iff bNeg).mp hy_filt s hmem)
        ext i; by_contra hi
        exact hi ((Finset.sum_eq_zero_iff.mp hdeg0) i (Finsupp.mem_support_iff.mpr hi))
      rw [MvPolynomial.notMem_support_iff.mp hs_not, ← MvPolynomial.C_1, MvPolynomial.coeff_C]
      simp [Ne.symm hs]
  have hy1 : y = 1 := bNeg.pbwEquiv.injective <| hy_pbw.trans <| by
    rw [← bNeg.pbwBasis_zero, Module.Basis.pbwEquiv_apply, Module.Basis.pbwEval_pbwBasis,
      MvPolynomial.monomial_zero', map_one]
  exact (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b lam).ne_zero
    (evalNeg_one b lam ▸ (mem_negIdeal_iff b lam).mp (hy1 ▸ hy_id))

/-- `pbwDegenerateIdeal b bNeg lam` contains no nonzero constant polynomial (and hence at
`lam = 0`, any `p ∈ pbwDegenerateIdeal b bNeg 0` supported on `{0}` vanishes). -/
theorem eq_zero_of_mem_pbwDegenerateIdeal_of_support_eq_zero (lam : Dual K H)
    {p : MvPolynomial ιNeg K} (hp : p ∈ pbwDegenerateIdeal b bNeg lam)
    (hsupp : ∀ α ∈ p.support, α = 0) : p = 0 := by
  by_contra hp0; obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hp0
  set c := p.coeff 0
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.mp (hsupp α hα ▸ hα)
  have hpC : p = MvPolynomial.C c := by
    ext s; rw [MvPolynomial.coeff_C]; by_cases hs : s = 0
    · subst hs; rfl
    · simp only [Ne.symm hs, ↓reduceIte]
      by_contra hne; exact hs (hsupp s (MvPolynomial.mem_support_iff.mpr hne))
  refine one_notMem_pbwDegenerateIdeal b bNeg lam ?_
  have hmul := (pbwDegenerateIdeal b bNeg lam).mul_mem_left (MvPolynomial.C c⁻¹) hp
  rwa [hpC, ← map_mul, inv_mul_cancel₀ hc0, map_one] at hmul

end WithNegBasis

/-! ### Part 3: Cartan Component in Tensor Products -/

omit [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] [IsTriangularizable K H L] in
private theorem tmul_ne_zero_of_ne_zero {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    v₁ ⊗ₜ[K] v₂ ≠ 0 := fun h0 ↦ by
  obtain ⟨f₁, _, hf₁⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule K V₁) →ₗ[K] K)
    (by simpa using hv₁ : v₁ ∉ (⊥ : Submodule K V₁)) 1
  obtain ⟨f₂, _, hf₂⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule K V₂) →ₗ[K] K)
    (by simpa using hv₂ : v₂ ∉ (⊥ : Submodule K V₂)) 1
  have h1 := congrArg (fun z ↦ TensorProduct.lid K K (TensorProduct.map f₁ f₂ z)) h0
  simp [hf₁, hf₂] at h1

/-- Any highest weight vector `w` of weight `lam` in a finite-dimensional `L`-module `W` induces an
injective Lie-module homomorphism `V(lam) →ₗ⁅K,L⁆ W` sending `v_lam` to `w`. -/
theorem exists_injective_lieModuleHom_of_isHighestWeightVector
    {W : Type*} [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
    [FiniteDimensional K W] {lam : Dual K H} {w : W}
    (hw : TauCeti.IsHighestWeightVector b lam w) :
    ∃ φ : irreducibleQuotient b lam →ₗ⁅K,L⁆ W,
      Function.Injective φ ∧ φ (irreducibleQuotientGenerator b lam) = w := by
  let R := LieSubmodule.lieSpan K L ({w} : Set W)
  let w' : R := ⟨w, LieSubmodule.subset_lieSpan rfl⟩
  have hw' : TauCeti.IsHighestWeightVector b lam w' :=
    TauCeti.isHighestWeightVector_coe_iff.mp hw
  have hgen' : LieSubmodule.lieSpan K L {w'} = ⊤ := eq_top_iff.mpr fun r _ ↦ by
    obtain ⟨r', hr', heq⟩ := (LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
      ⟨w', LieSubmodule.subset_lieSpan rfl, rfl⟩) :
        R ≤ LieSubmodule.map R.incl (LieSubmodule.lieSpan K L {w'})) r.2
    exact (Subtype.ext heq : r' = r) ▸ hr'
  have _ : FiniteDimensional K R := Submodule.finiteDimensional_of_le (le_top : R.toSubmodule ≤ ⊤)
  have _ := isIrreducible_of_finiteDimensional_of_isHighestWeightVector hw' hgen'
  let e := TauCeti.lieModuleEquivOfIsHighestWeightVector
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b lam) hw'
  exact ⟨R.incl.comp e.toLieModuleHom, Subtype.val_injective.comp e.injective, by
    change (e (irreducibleQuotientGenerator b lam) : W) = w
    dsimp only [e]; rw [TauCeti.lieModuleEquivOfIsHighestWeightVector_apply]⟩

/-- **Cartan component embedding**: for dominant integral `lam` and `mu`, there exists an
injective Lie-module homomorphism `V(lam + mu) → V(lam) ⊗ V(mu)` sending `v_{lam + mu}` to
`v_lam ⊗ₜ v_mu`. -/
theorem exists_injective_cartanComponent {lam mu : Dual K H} (hlam : IsDominantIntegral b lam)
    (hmu : IsDominantIntegral b mu) :
    ∃ φ : irreducibleQuotient b (lam + mu) →ₗ⁅K,L⁆
      (irreducibleQuotient b lam ⊗[K] irreducibleQuotient b mu), Function.Injective φ ∧
      φ (irreducibleQuotientGenerator b (lam + mu)) =
        irreducibleQuotientGenerator b lam ⊗ₜ[K] irreducibleQuotientGenerator b mu := by
  have _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  have _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hmu
  have hv₁ := TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b lam
  have hv₂ := TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b mu
  exact exists_injective_lieModuleHom_of_isHighestWeightVector b <|
    TauCeti.isHighestWeightVector_iff.mpr
      ⟨tmul_ne_zero_of_ne_zero hv₁.ne_zero hv₂.ne_zero, fun x ↦ by
        rw [TensorProduct.LieModule.lie_tmul_right, hv₁.lie_eq_smul x,
          hv₂.lie_eq_smul x, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]; rfl,
      fun x hx ↦ by
        rw [TensorProduct.LieModule.lie_tmul_right, hv₁.lie_eq_zero_of_mem_positiveNilradical hx,
          hv₂.lie_eq_zero_of_mem_positiveNilradical hx, TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, add_zero]⟩

end PBWDegenerate
end Papers.arxiv_2401_01634
