module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v2), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SpecialLinear.KillingRootSystem
public import Papers.arxiv_2401_01634.DegenerateGroebner
public import Papers.arxiv_2401_01634.DyckPathsTypeA
public import Papers.arxiv_2401_01634.StraighteningHelpers

/-!
# Type $A_n$ ($\mathfrak{sl}_{n+1}$) Triangular Lie Data and Straightening Operators

Instantiates `TriangularLieData` on `LieAlgebra.SpecialLinear.sl (Fin (n + 1)) K` with respect to
`TauCeti.specialLinearDiagonalCartan n K` and
`LieAlgebra.SpecialLinear.specialLinearKillingBase n K`,
defines the differential operators $\partial_{\mathbf{s}}$ (`main.tex:119`), and proves the leading
monomial straightening law (`main.tex:120-124`) for every good root ordering `g : GoodOrderTypeA n`.

## Main declarations

* `Papers.«arxiv-2401.01634».typeATriangularLieData`: adapted triangular root-vector data for
  $\mathfrak{sl}_{n+1}(K)$.
* `Papers.«arxiv-2401.01634».typeAStartRoot` / `typeADiffOps`: starting root $\alpha_{\ell,k}$ and
  raising-operator list $\partial_{\mathbf{s}}$ (`main.tex:119`).
* `Papers.«arxiv-2401.01634».typeA_straightening_leading`: nonvanishing and `degRevLex` leading
  monomial $\mathbf{s}$ of $\partial_{\mathbf{s}} X_{\ell,k}^{\deg \mathbf{s}}$ for every minimal
  violation $\mathbf{s}$ and every `g : GoodOrderTypeA n`.

## Source correspondence

* Section 2.1 (`main.tex:105-126`) and Section 2.2 (`\label{defn-gb}`) of `arXiv:2401.01634v2`,
  verified under standard Lean axioms.

## Formalization notes

* For $\lambda_i = \sum_{r=i}^n m_r$ (`main.tex:108`), the Type $A_n$ minimal-violation degree bound
  is $\lambda_i - \lambda_{j+1} + 1 = m_i + \dots + m_j + 1$ (`typeADyckBound_eq_partition_sub`),
  repairing the typographical $|\lambda_j - \lambda_i| + 1$ in `main.tex:165-166`.
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open LieAlgebra.SpecialLinear
open MvPolynomial (monomial)
open TauCeti (specialLinearDiagonalCartan specialLinearEpsilon specialLinearDiagonalCartanBasis
  specialLinearCorootBasis specialLinearFundamentalWeight positiveNilradical negativeNilradical
  borelSubalgebra posRoots)
open TauCeti.UniversalEnvelopingAlgebra (representation map_representation)
open scoped LieAlgebra.SpecialLinear Matrix MonomialOrder

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Part 1: Type $A_n$ Triangular Lie Data & Coroot Pairings -/

section TypeALieData

/-- Positive matrix-entry pair `(i, j + 1)` in `Fin (n + 1)` attached to `α : TypeAPosRoot n`. -/
def typeAPosPair {n : ℕ} (α : TypeAPosRoot n) : { p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2 } :=
  ⟨(α.1.1.castSucc, α.1.2.succ), (Fin.lt_def.mpr (Nat.lt_succ_of_le α.2)).ne⟩

theorem typeAPosPair_def {n : ℕ} (α : TypeAPosRoot n) :
    typeAPosPair α = ⟨(α.1.1.castSucc, α.1.2.succ),
      (show α.1.1.castSucc < α.1.2.succ from Fin.lt_def.mpr (Nat.lt_succ_of_le α.2)).ne⟩ := id rfl

@[simp] theorem typeAPosPair_fst {n : ℕ} (α : TypeAPosRoot n) :
    (typeAPosPair α).1.1 = α.1.1.castSucc := id rfl
@[simp] theorem typeAPosPair_snd {n : ℕ} (α : TypeAPosRoot n) :
    (typeAPosPair α).1.2 = α.1.2.succ := id rfl

/-- Raising root vector $e_{i,j} = E_{i, j+1} \in \mathfrak{sl}_{n+1}(K)$. -/
def typeARootVecE (n : ℕ) (K : Type*) [CommRing K] (α : TypeAPosRoot n) : sl (Fin (n + 1)) K :=
  single α.1.1.castSucc α.1.2.succ (Fin.lt_def.mpr (Nat.lt_succ_of_le α.2)).ne 1

/-- Lowering root vector $f_{i,j} = E_{j+1, i} \in \mathfrak{sl}_{n+1}(K)$. -/
def typeARootVecF (n : ℕ) (K : Type*) [CommRing K] (α : TypeAPosRoot n) : sl (Fin (n + 1)) K :=
  single α.1.2.succ α.1.1.castSucc (Fin.lt_def.mpr (Nat.lt_succ_of_le α.2)).ne' 1

@[simp] theorem val_typeARootVecE (n : ℕ) (K : Type*) [CommRing K] (α : TypeAPosRoot n) :
    (typeARootVecE n K α).val = Matrix.single α.1.1.castSucc α.1.2.succ (1 : K) := id rfl
@[simp] theorem val_typeARootVecF (n : ℕ) (K : Type*) [CommRing K] (α : TypeAPosRoot n) :
    (typeARootVecF n K α).val = Matrix.single α.1.2.succ α.1.1.castSucc (1 : K) := id rfl

private def typeAPosRootEquivPosPairs (n : ℕ) :
    TypeAPosRoot n ≃ { p : { q : Fin (n + 1) × Fin (n + 1) // q.1 ≠ q.2 } // p.1.1 < p.1.2 } where
  toFun α := ⟨typeAPosPair α, Fin.lt_def.mpr (Nat.lt_succ_of_le α.2)⟩
  invFun p :=
    ⟨(⟨p.1.1.1.1, Nat.lt_of_lt_of_le p.2 (Nat.lt_succ_iff.mp p.1.1.2.isLt)⟩,
      ⟨p.1.1.2.1 - 1, by have := p.1.1.2.isLt; have := Fin.lt_def.mp p.2; omega⟩),
     by change p.1.1.1.1 ≤ p.1.1.2.1 - 1; have := Fin.lt_def.mp p.2; omega⟩
  left_inv α := Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  right_inv p := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact Fin.ext rfl
    · exact Fin.ext (by change (p.1.1.2.1 - 1) + 1 = p.1.1.2.1; have := Fin.lt_def.mp p.2; omega)

/-- Bijection between `TypeAPosRoot n` and the positive Killing roots of `sl (Fin (n + 1)) K`. -/
noncomputable def typeAPosRootEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    TypeAPosRoot n ≃
      posRoots (IsKilling.rootSystem (specialLinearDiagonalCartan n K))
        (specialLinearKillingBase n K) :=
  (typeAPosRootEquivPosPairs n).trans <|
    Equiv.subtypeEquiv (specialLinearRootEquivPairs n K) fun p ↦ by
      rw [TauCeti.mem_posRoots, isPos_specialLinearRootEquivPairs_iff]

private theorem specialLinearSimplePairMap_injective (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Function.Injective (fun i : Fin n ↦
      specialLinearRootEquivPairs n K (typeAPosPair (typeASimpleRoot i))) := by
  intro i j h
  have hp := congrArg (fun q ↦ q.1.1) ((specialLinearRootEquivPairs n K).injective h)
  simp only [typeAPosPair_fst, typeASimpleRoot_fst] at hp
  exact Fin.castSucc_injective n hp

private theorem support_specialLinearKillingBase_eq_map
    (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (specialLinearKillingBase n K).support =
      Finset.univ.map ⟨fun i : Fin n ↦
        specialLinearRootEquivPairs n K (typeAPosPair (typeASimpleRoot i)),
        specialLinearSimplePairMap_injective n K⟩ := by
  classical
  let b := specialLinearKillingBase n K
  let P := IsKilling.rootSystem (specialLinearDiagonalCartan n K)
  refine Finset.eq_of_subset_of_card_le (fun γ hγ ↦ ?_) ?_
  · have hsum : P.root γ = ∑ x ∈ b.support, (if x = γ then (1 : ℤ) else 0) • P.root x := by
      rw [Finset.sum_eq_single γ (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd hγ h)]; simp
    obtain ⟨p, rfl⟩ := (specialLinearRootEquivPairs n K).surjective γ
    have hh1 : (p.1.2 : ℤ) - (p.1.1 : ℤ) = 1 := by
      rw [← height_specialLinearRootEquivPairs n K p, RootPairing.Base.height_eq_sum hsum,
        Finset.sum_ite_eq' b.support _, ite_eq_left hγ]
    have hi : p.1.1.1 < n := by have := p.1.2.isLt; omega
    refine Finset.mem_map.mpr ⟨⟨p.1.1.1, hi⟩, Finset.mem_univ _, ?_⟩
    exact congrArg (specialLinearRootEquivPairs n K) (Subtype.ext (Prod.ext
      (Fin.ext (by simp)) (Fin.ext (by simp; omega))))
  · simp [support_specialLinearKillingBase]

/-- Bijection between `Fin n` and `(specialLinearKillingBase n K).support`. -/
noncomputable def typeASimpleEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Fin n ≃ (specialLinearKillingBase n K).support :=
  Equiv.ofBijective
    (fun i : Fin n ↦ ⟨specialLinearRootEquivPairs n K (typeAPosPair (typeASimpleRoot i)), by
      rw [support_specialLinearKillingBase_eq_map]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h ↦ specialLinearSimplePairMap_injective n K (congrArg Subtype.val h),
     fun ⟨γ, hγ⟩ ↦ by
       rw [support_specialLinearKillingBase_eq_map, Finset.mem_map] at hγ
       obtain ⟨i, _, rfl⟩ := hγ
       exact ⟨i, rfl⟩⟩

/-- Adapted `TriangularLieData` for $\mathfrak{sl}_{n+1}(K)$ with standard diagonal Cartan
subalgebra and Bourbaki base. -/
noncomputable def typeATriangularLieData (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    TriangularLieData K (sl (Fin (n + 1)) K) (specialLinearDiagonalCartan n K)
      (specialLinearKillingBase n K) (TypeAPosRoot n) n where
  posRootEquiv := typeAPosRootEquiv n K
  simpleEquiv := typeASimpleEquiv n K
  rootVecE := typeARootVecE n K
  rootVecF := typeARootVecF n K
  rootVecE_mem α := by
    rw [rootSpace, mem_genWeightSpace]
    intro h
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, toEnd_apply_apply,
      sub_eq_zero, LieSubalgebra.coe_bracket_of_module]
    have hd := (TauCeti.mem_specialLinearDiagonalCartan_iff n K h).mp h.2
    have hlt : α.1.1.castSucc < α.1.2.succ := Fin.lt_def.mpr (Nat.lt_succ_of_le α.2)
    have hbr := LieAlgebra.SpecialLinear.lie_single_of_isDiag hd hlt.ne (1 : K)
    have hwt : (((typeAPosRootEquiv n K α : (specialLinearDiagonalCartan n K).root) :
        Weight K (specialLinearDiagonalCartan n K) (sl (Fin (n + 1)) K)) :
          specialLinearDiagonalCartan n K → K) h =
        (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) α.1.1.castSucc α.1.1.castSucc -
          (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) α.1.2.succ α.1.2.succ := by
      change ((specialLinearRootEquivPairs n K (typeAPosPair α) :
          (specialLinearDiagonalCartan n K).root) :
        Dual K (specialLinearDiagonalCartan n K)) h = _
      rw [coe_specialLinearRootEquivPairs_apply, LinearMap.sub_apply,
        TauCeti.specialLinearEpsilon_apply, TauCeti.specialLinearEpsilon_apply,
        typeAPosPair_fst, typeAPosPair_snd]
    rw [hwt]
    exact hbr
  rootVecE_ne_zero α h0 := by
    have hentry := congrArg (fun X : sl (Fin (n + 1)) K ↦ X.val α.1.1.castSucc α.1.2.succ) h0
    simp [typeARootVecE] at hentry
  rootVecF_mem α := by
    rw [rootSpace, mem_genWeightSpace]
    intro h
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, toEnd_apply_apply,
      sub_eq_zero, LieSubalgebra.coe_bracket_of_module]
    have hd := (TauCeti.mem_specialLinearDiagonalCartan_iff n K h).mp h.2
    have hlt : α.1.1.castSucc < α.1.2.succ := Fin.lt_def.mpr (Nat.lt_succ_of_le α.2)
    have hbr := LieAlgebra.SpecialLinear.lie_single_of_isDiag hd hlt.ne' (1 : K)
    have hwt : (-(((typeAPosRootEquiv n K α : (specialLinearDiagonalCartan n K).root) :
        Weight K (specialLinearDiagonalCartan n K) (sl (Fin (n + 1)) K)) :
          specialLinearDiagonalCartan n K → K)) h =
        (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) α.1.2.succ α.1.2.succ -
          (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) α.1.1.castSucc α.1.1.castSucc := by
      change -(((specialLinearRootEquivPairs n K (typeAPosPair α) :
          (specialLinearDiagonalCartan n K).root) :
        Dual K (specialLinearDiagonalCartan n K)) h) = _
      rw [coe_specialLinearRootEquivPairs_apply, LinearMap.sub_apply,
        TauCeti.specialLinearEpsilon_apply, TauCeti.specialLinearEpsilon_apply,
        typeAPosPair_fst, typeAPosPair_snd]
      ring
    rw [hwt]
    exact hbr
  rootVecF_ne_zero α h0 := by
    have hentry := congrArg (fun X : sl (Fin (n + 1)) K ↦ X.val α.1.2.succ α.1.1.castSucc) h0
    simp [typeARootVecF] at hentry

@[simp] theorem typeATriangularLieData_rootVecE (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (α : TypeAPosRoot n) :
    (typeATriangularLieData n K).rootVecE α = typeARootVecE n K α := id rfl

@[simp] theorem typeATriangularLieData_rootVecF (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (α : TypeAPosRoot n) :
    (typeATriangularLieData n K).rootVecF α = typeARootVecF n K α := id rfl

@[simp] theorem typeATriangularLieData_posRootEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (typeATriangularLieData n K).posRootEquiv = typeAPosRootEquiv n K := id rfl

@[simp] theorem typeATriangularLieData_simpleEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (typeATriangularLieData n K).simpleEquiv = typeASimpleEquiv n K := id rfl

@[simp] theorem coe_typeAPosRootEquiv_apply (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (α : TypeAPosRoot n) :
    (typeAPosRootEquiv n K α : (specialLinearDiagonalCartan n K).root) =
      specialLinearRootEquivPairs n K (typeAPosPair α) := id rfl

theorem typeAPosRootEquiv_simple (n : ℕ) (K : Type*) [Field K] [CharZero K] (i : Fin n) :
    ((typeATriangularLieData n K).posRootEquiv (typeASimpleRoot i) :
      (specialLinearDiagonalCartan n K).root) =
    ((typeATriangularLieData n K).simpleEquiv i :
      (specialLinearDiagonalCartan n K).root) := id rfl

theorem val_typeASimpleCoroot (n : ℕ) (K : Type*) [Field K] [CharZero K] (i : Fin n) :
    ((typeATriangularLieData n K).simpleCoroot i : sl (Fin (n + 1)) K) =
      singleSubSingle i.castSucc i.succ 1 := by
  rw [(typeATriangularLieData n K).simpleCoroot_def, ← typeAPosRootEquiv_simple,
    typeATriangularLieData_posRootEquiv, coe_typeAPosRootEquiv_apply,
    coroot_specialLinearRootEquivPairs]
  simp

/-- Evaluates $\sum_{r=1}^n m_r \omega_r$ on the coroot of $\alpha_{i,j}$ in $\mathfrak{sl}_{n+1}$,
obtaining `typeADyckBound m i j`. -/
theorem typeA_sum_fundWeight_coroot (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (m : Fin n → ℕ) (α : TypeAPosRoot n) :
    let D := typeATriangularLieData n K
    (∑ r : Fin n, (m r : K) • D.fundWeight r)
      ((IsKilling.rootSystem (specialLinearDiagonalCartan n K)).coroot
        (D.posRootEquiv α : (specialLinearDiagonalCartan n K).root)) =
      (typeADyckBound m α.1.1 α.1.2 : K) := by
  intro D
  have hcoroot : (IsKilling.rootSystem (specialLinearDiagonalCartan n K)).coroot
      (D.posRootEquiv α : (specialLinearDiagonalCartan n K).root) =
      ∑ r ∈ Finset.Icc α.1.1 α.1.2, D.simpleCoroot r := by
    apply Subtype.ext
    dsimp only [D]
    rw [typeATriangularLieData_posRootEquiv, coe_typeAPosRootEquiv_apply,
      coroot_specialLinearRootEquivPairs, Submodule.coe_sum]
    simp only [val_typeASimpleCoroot, typeAPosPair_fst, typeAPosPair_snd]
    rw [← TauCeti.sum_Icc_specialLinearCoroot n K α.1.1 α.1.2 α.2]
    exact Finset.sum_congr rfl fun r _ ↦ TauCeti.specialLinearCorootBasis_apply n K r
  rw [hcoroot, map_sum]
  simp only [D.sum_fundWeight_apply_simpleCoroot, typeADyckBound_def, Nat.cast_sum]

end TypeALieData

/-! ### Part 2: Type $A_n$ Straightening -/

section TypeAStraightening

/-- Row sum $s_{a,\bullet} = \sum_{b \ge a} s_{\alpha_{a,b}}$ of `s : TypeAPosRoot n →₀ ℕ`. -/
def typeARowSum {n : ℕ} (s : TypeAPosRoot n →₀ ℕ) (a : Fin n) : ℕ :=
  ∑ α ∈ Finset.univ.filter (fun α : TypeAPosRoot n ↦ α.1.1 = a), s α

theorem typeARowSum_def {n : ℕ} (s : TypeAPosRoot n →₀ ℕ) (a : Fin n) :
    typeARowSum s a = ∑ α ∈ Finset.univ.filter (fun α : TypeAPosRoot n ↦ α.1.1 = a), s α := id rfl

/-- Column sum $s_{\bullet,b} = \sum_{a \le b} s_{\alpha_{a,b}}$ of `s : TypeAPosRoot n →₀ ℕ`. -/
def typeAColSum {n : ℕ} (s : TypeAPosRoot n →₀ ℕ) (b : Fin n) : ℕ :=
  ∑ α ∈ Finset.univ.filter (fun α : TypeAPosRoot n ↦ α.1.2 = b), s α

theorem typeAColSum_def {n : ℕ} (s : TypeAPosRoot n →₀ ℕ) (b : Fin n) :
    typeAColSum s b = ∑ α ∈ Finset.univ.filter (fun α : TypeAPosRoot n ↦ α.1.2 = b), s α := id rfl

theorem sum_typeARowSum {n : ℕ} (s : TypeAPosRoot n →₀ ℕ) :
    ∑ a : Fin n, typeARowSum s a = s.degree := by
  unfold typeARowSum
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun α : TypeAPosRoot n ↦ α.1.1) (fun _ _ ↦ Finset.mem_univ _),
    Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ _)
    fun α _ hnot ↦ Finsupp.notMem_support_iff.mp hnot).symm

theorem sum_typeAColSum {n : ℕ} (s : TypeAPosRoot n →₀ ℕ) :
    ∑ b : Fin n, typeAColSum s b = s.degree := by
  unfold typeAColSum
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun α : TypeAPosRoot n ↦ α.1.2) (fun _ _ ↦ Finset.mem_univ _),
    Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ _)
    fun α _ hnot ↦ Finsupp.notMem_support_iff.mp hnot).symm

/-- Strictly upper-triangular `(n + 1) × (n + 1)` matrix encoding `t : TypeAPosRoot n →₀ ℕ`. -/
def typeAMatrix {n : ℕ} (t : TypeAPosRoot n →₀ ℕ) (i j : Fin (n + 1)) : ℕ :=
  if h : i < j then
    t ⟨(⟨i.1, Nat.lt_of_lt_of_le h (Nat.lt_succ_iff.mp j.isLt)⟩,
        ⟨j.1 - 1, by have := j.isLt; have := Fin.lt_def.mp h; omega⟩),
       by change i.1 ≤ j.1 - 1; have := Fin.lt_def.mp h; omega⟩
  else 0

theorem typeAMatrix_eq_zero_of_le {n : ℕ} (t : TypeAPosRoot n →₀ ℕ) {i j : Fin (n + 1)}
    (hij : j ≤ i) : typeAMatrix t i j = 0 :=
  dite_eq_right (not_lt_of_ge hij)

@[simp] theorem typeAMatrix_castSucc_succ {n : ℕ} (t : TypeAPosRoot n →₀ ℕ) (α : TypeAPosRoot n) :
    typeAMatrix t α.1.1.castSucc α.1.2.succ = t α := by
  have hlt : α.1.1.castSucc < α.1.2.succ := Fin.lt_def.mpr (Nat.lt_succ_of_le α.2)
  rw [typeAMatrix, dite_eq_left hlt]
  exact congrArg t (Subtype.ext (Prod.ext (Fin.ext rfl)
    (Fin.ext (Nat.add_sub_cancel α.1.2.1 1))))

theorem sum_row_typeAMatrix {n : ℕ} (t : TypeAPosRoot n →₀ ℕ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), typeAMatrix t i j =
      if hi : i.1 < n then typeARowSum t ⟨i.1, hi⟩ else 0 := by
  split_ifs with hi
  · let a : Fin n := ⟨i.1, hi⟩
    have hai : a.castSucc = i := Fin.ext rfl
    have hlhs : ∑ j : Fin (n + 1), typeAMatrix t i j =
        ∑ j : Fin (n + 1), typeAMatrix t a.castSucc j := by rw [hai]
    rw [hlhs, Fin.sum_univ_succ, typeAMatrix_eq_zero_of_le t (Fin.zero_le a.castSucc), zero_add,
      typeARowSum]
    have hsplit : ∑ b : Fin n, typeAMatrix t a.castSucc b.succ =
        ∑ b ∈ Finset.Ici a, typeAMatrix t a.castSucc b.succ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
      rw [Finset.mem_Ici, not_le] at hb
      exact typeAMatrix_eq_zero_of_le t (Fin.le_def.mpr hb)
    rw [hsplit]
    refine Finset.sum_bij (fun b hb ↦ (⟨(a, b), Finset.mem_Ici.mp hb⟩ : TypeAPosRoot n))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ congrArg (fun α : TypeAPosRoot n ↦ α.1.2) h)
      (fun α hα ↦ by
        have ha_eq : α.1.1 = a := (Finset.mem_filter.mp hα).2
        exact ⟨α.1.2, Finset.mem_Ici.mpr (ha_eq ▸ α.2),
          Subtype.ext (Prod.ext ha_eq.symm rfl)⟩)
      (fun b hb ↦ typeAMatrix_castSucc_succ t ⟨(a, b), Finset.mem_Ici.mp hb⟩)
  · refine Finset.sum_eq_zero fun j _ ↦ typeAMatrix_eq_zero_of_le t ?_
    have := j.isLt; rw [Fin.le_def]; omega

theorem sum_col_typeAMatrix {n : ℕ} (t : TypeAPosRoot n →₀ ℕ) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), typeAMatrix t i j =
      Fin.cases 0 (fun b ↦ typeAColSum t b) j := by
  induction j using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero]
    exact Finset.sum_eq_zero fun i _ ↦ typeAMatrix_eq_zero_of_le t (Fin.zero_le i)
  | succ b =>
    simp only [Fin.cases_succ]
    rw [Fin.sum_univ_castSucc, typeAMatrix_eq_zero_of_le t (Fin.le_last b.succ), add_zero,
      typeAColSum]
    have hsplit : ∑ a : Fin n, typeAMatrix t a.castSucc b.succ =
        ∑ a ∈ Finset.Iic b, typeAMatrix t a.castSucc b.succ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
      rw [Finset.mem_Iic, not_le] at ha
      exact typeAMatrix_eq_zero_of_le t (Fin.le_def.mpr ha)
    rw [hsplit]
    refine Finset.sum_bij (fun a ha ↦ (⟨(a, b), Finset.mem_Iic.mp ha⟩ : TypeAPosRoot n))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ congrArg (fun α : TypeAPosRoot n ↦ α.1.1) h)
      (fun α hα ↦ by
        have hb_eq : α.1.2 = b := (Finset.mem_filter.mp hα).2
        exact ⟨α.1.1, Finset.mem_Iic.mpr (hb_eq ▸ α.2),
          Subtype.ext (Prod.ext rfl hb_eq.symm)⟩)
      (fun a ha ↦ typeAMatrix_castSucc_succ t ⟨(a, b), Finset.mem_Iic.mp ha⟩)

/-- Starting root $\alpha_{\ell, k}$ of the Type $A_n$ straightening operator (`main.tex:119`). -/
def typeAStartRoot {n : ℕ} [NeZero n] (s : TypeAPosRoot n →₀ ℕ) : TypeAPosRoot n :=
  if hs : s = 0 then typeASimpleRoot 0
  else ⟨(typeAMinLeft s hs, typeAMinRight s hs), typeAMinLeft_le_typeAMinRight hs⟩

theorem typeAStartRoot_def {n : ℕ} [NeZero n] (s : TypeAPosRoot n →₀ ℕ) :
    typeAStartRoot s = if hs : s = 0 then typeASimpleRoot 0
      else ⟨(typeAMinLeft s hs, typeAMinRight s hs), typeAMinLeft_le_typeAMinRight hs⟩ := id rfl

/-- Single-column Stage 1 raising block for `b : Fin n`. -/
noncomputable def typeAStage1Block (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeAPosRoot n →₀ ℕ) (ℓ k b : Fin n) :
    List (positiveNilradical (specialLinearDiagonalCartan n K) (specialLinearKillingBase n K)) :=
  if h : ℓ ≤ b ∧ b < k then
    let b1 : Fin n := ⟨b.1 + 1, Nat.lt_of_le_of_lt h.2 k.isLt⟩
    let α_op : TypeAPosRoot n := ⟨(b1, k), h.2⟩
    List.replicate (typeAColSum s b)
      ⟨typeARootVecE n K α_op,
        (typeATriangularLieData_rootVecE n K α_op).symm ▸
          (typeATriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
  else []

theorem typeAStage1Block_def (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeAPosRoot n →₀ ℕ) (ℓ k b : Fin n) :
    typeAStage1Block n K s ℓ k b =
      if h : ℓ ≤ b ∧ b < k then
        let b1 : Fin n := ⟨b.1 + 1, Nat.lt_of_le_of_lt h.2 k.isLt⟩
        let α_op : TypeAPosRoot n := ⟨(b1, k), h.2⟩
        List.replicate (typeAColSum s b)
          ⟨typeARootVecE n K α_op,
            (typeATriangularLieData_rootVecE n K α_op).symm ▸
              (typeATriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
      else [] := id rfl

/-- Single-row Stage 2 raising block for `a : Fin n`. -/
noncomputable def typeAStage2Block (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeAPosRoot n →₀ ℕ) (ℓ k a : Fin n) :
    List (positiveNilradical (specialLinearDiagonalCartan n K) (specialLinearKillingBase n K)) :=
  if h : ℓ < a ∧ a ≤ k then
    let a0 : Fin n := ⟨a.1 - 1, by have := a.isLt; omega⟩
    let α_op : TypeAPosRoot n :=
      ⟨(ℓ, a0), by have := Fin.lt_def.mp h.1; change ℓ.1 ≤ a.1 - 1; omega⟩
    List.replicate (typeARowSum s a)
      ⟨typeARootVecE n K α_op,
        (typeATriangularLieData_rootVecE n K α_op).symm ▸
          (typeATriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
  else []

theorem typeAStage2Block_def (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeAPosRoot n →₀ ℕ) (ℓ k a : Fin n) :
    typeAStage2Block n K s ℓ k a =
      if h : ℓ < a ∧ a ≤ k then
        let a0 : Fin n := ⟨a.1 - 1, by have := a.isLt; omega⟩
        let α_op : TypeAPosRoot n :=
          ⟨(ℓ, a0), by have := Fin.lt_def.mp h.1; change ℓ.1 ≤ a.1 - 1; omega⟩
        List.replicate (typeARowSum s a)
          ⟨typeARootVecE n K α_op,
            (typeATriangularLieData_rootVecE n K α_op).symm ▸
              (typeATriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
      else [] := id rfl

/-- Full Type $A_n$ differential operator list $\partial_{\mathbf{s}}$ (`main.tex:119`). -/
noncomputable def typeADiffOps (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeAPosRoot n →₀ ℕ) :
    List (positiveNilradical (specialLinearDiagonalCartan n K) (specialLinearKillingBase n K)) :=
  if hs : s = 0 then []
  else
    let ℓ := typeAMinLeft s hs
    let k := typeAMinRight s hs
    ((List.finRange n).map (typeAStage2Block n K s ℓ k)).flatten ++
      ((List.finRange n).map (typeAStage1Block n K s ℓ k)).flatten

theorem typeADiffOps_def (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeAPosRoot n →₀ ℕ) :
    typeADiffOps n K s =
      if hs : s = 0 then []
      else
        let ℓ := typeAMinLeft s hs
        let k := typeAMinRight s hs
        ((List.finRange n).map (typeAStage2Block n K s ℓ k)).flatten ++
          ((List.finRange n).map (typeAStage1Block n K s ℓ k)).flatten := id rfl

theorem typeA_simple_pow_start_and_diff (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (m : Fin n → ℕ) (i : Fin n) :
    let s := (m i + 1) • Finsupp.single (typeASimpleRoot i) 1
    s ∈ typeAMinimalViolations m ∧ typeAStartRoot s = typeASimpleRoot i ∧
      typeADiffOps n K s = [] := by
  intro s
  have hmin := smul_single_typeASimpleRoot_mem_typeAMinimalViolations m i
  have hs_ne : s ≠ 0 := ne_zero_of_mem_typeAMinimalViolations hmin
  have hsupp : s.support = {typeASimpleRoot i} := by
    ext α
    simp only [s, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mem_support_iff,
      Finsupp.single_apply, Finset.mem_singleton]
    by_cases hα : typeASimpleRoot i = α
    · subst hα; simp
    · simp [hα, Ne.symm hα]
  have hL : typeAMinLeft s hs_ne = i := by simp [typeAMinLeft_def, hsupp]
  have hR : typeAMinRight s hs_ne = i := by simp [typeAMinRight_def, hsupp]
  refine ⟨hmin, ?_, ?_⟩
  · rw [typeAStartRoot, dite_eq_right hs_ne]
    apply Subtype.ext; apply Prod.ext <;> simp [hL, hR]
  · have h1 : ∀ b : Fin n, typeAStage1Block n K s i i b = [] := fun b ↦
      dite_eq_right fun ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2
    have h2 : ∀ a : Fin n, typeAStage2Block n K s i i a = [] := fun a ↦
      dite_eq_right fun ⟨h1, h2⟩ ↦ not_lt_of_ge h2 h1
    simp [typeADiffOps, dite_eq_right hs_ne, hL, hR, h1, h2]

private theorem negDeriv_typeA_stage1 (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {ℓ c k : Fin n} (hℓc : ℓ ≤ c) (hck : c < k) :
    let D := typeATriangularLieData n K
    let c1 : Fin n := ⟨c.1 + 1, Nat.lt_of_le_of_lt hck k.isLt⟩
    let α_op : TypeAPosRoot n := ⟨(c1, k), hck⟩
    let α_top : TypeAPosRoot n := ⟨(ℓ, k), hℓc.trans hck.le⟩
    let α_dst : TypeAPosRoot n := ⟨(ℓ, c), hℓc⟩
    ∀ β : TypeAPosRoot n, β.1.1 = ℓ → β.1.2 ≤ k →
      negDeriv D (typeARootVecE n K α_op) (MvPolynomial.X β) =
        (1 : K) • ((if β = α_top then 1 else 0 : ℕ) : K) • MvPolynomial.X α_dst := by
  intro D c1 α_op α_top α_dst β hβ1 hβ2
  have hne_outer : ℓ.castSucc ≠ c1.castSucc := by
    intro h; have := Fin.ext_iff.mp h; change ℓ.1 = c.1 + 1 at this
    have := Fin.le_def.mp hℓc; omega
  by_cases hβk : β.1.2 = k
  · have hβ_eq : β = α_top := Subtype.ext (Prod.ext hβ1 hβk)
    subst hβ_eq
    rw [ite_eq_left rfl, Nat.cast_one, one_smul, ← typeATriangularLieData_rootVecE]
    refine negDeriv_X_eq_smul_of_eq_smul_rootVecF D ?_
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeATriangularLieData_rootVecE,
      typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecF, val_typeARootVecE,
      val_typeARootVecF, one_smul, val_typeARootVecF, Matrix.lie_single_single]
    have hc1_eq : c1.castSucc = c.succ := Fin.ext rfl
    have hne_c : ℓ.castSucc ≠ c.succ := hc1_eq ▸ hne_outer
    simp [α_op, α_top, α_dst, hc1_eq, hne_c]
  · have hβ_ne : β ≠ α_top := fun h ↦ hβk (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h)
    rw [ite_eq_right hβ_ne, Nat.cast_zero, zero_smul, smul_zero, ← typeATriangularLieData_rootVecE]
    refine negDeriv_X_eq_zero_of_mem_borel D ?_
    have hbr0 : ⁅D.rootVecE α_op, D.rootVecF β⁆ = 0 := by
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket, typeATriangularLieData_rootVecE,
        typeATriangularLieData_rootVecF, val_typeARootVecE, val_typeARootVecF,
        Matrix.lie_single_single]
      have hk_ne : k.succ ≠ β.1.2.succ := fun h ↦ hβk (Fin.succ_injective _ h).symm
      have hℓ_ne : β.1.1.castSucc ≠ c1.castSucc := hβ1 ▸ hne_outer
      simp [α_op, hk_ne, hℓ_ne]
    rw [hbr0]
    exact (borelSubalgebra _ _).zero_mem

private theorem negDeriv_typeA_stage2 (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {ℓ a k : Fin n} (hℓa : ℓ < a) :
    let D := typeATriangularLieData n K
    let a0 : Fin n := ⟨a.1 - 1, by have := a.isLt; omega⟩
    let α_op : TypeAPosRoot n :=
      ⟨(ℓ, a0), by have := Fin.lt_def.mp hℓa; change ℓ.1 ≤ a.1 - 1; omega⟩
    let w₂ : TypeAPosRoot n → ℕ := fun β ↦ if β.1.1 = ℓ ∧ a ≤ β.1.2 then 1 else 0
    let next₂ : TypeAPosRoot n → TypeAPosRoot n := fun β ↦
      if h : a ≤ β.1.2 then ⟨(a, β.1.2), h⟩ else β
    ∀ β : TypeAPosRoot n, ℓ ≤ β.1.1 → β.1.2 ≤ k →
      negDeriv D (typeARootVecE n K α_op) (MvPolynomial.X β) =
        (-1 : K) • ((w₂ β : K) • MvPolynomial.X (next₂ β)) := by
  intro D a0 α_op w₂ next₂ β hβ1 _
  have ha0_succ : a0.succ = a.castSucc :=
    Fin.ext (by change (a.1 - 1) + 1 = a.1; have := Fin.lt_def.mp hℓa; omega)
  by_cases hu : β.1.1 = ℓ
  · by_cases haj : a ≤ β.1.2
    · have hw1 : w₂ β = 1 := ite_eq_left ⟨hu, haj⟩
      have hnext : next₂ β = ⟨(a, β.1.2), haj⟩ := dite_eq_left haj
      rw [hw1, hnext, Nat.cast_one, one_smul, ← typeATriangularLieData_rootVecE]
      refine negDeriv_X_eq_smul_of_eq_smul_rootVecF D ?_
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeATriangularLieData_rootVecE,
        typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecF, val_typeARootVecE,
        val_typeARootVecF, val_typeARootVecF, Matrix.lie_single_single]
      have hne_mid : a.castSucc ≠ β.1.2.succ := by
        intro h; have := Fin.ext_iff.mp h; change a.1 = β.1.2.1 + 1 at this
        have := Fin.le_def.mp haj; omega
      simp [α_op, ha0_succ, hu, hne_mid]
    · have hw0 : w₂ β = 0 := ite_eq_right fun h ↦ haj h.2
      rw [hw0, Nat.cast_zero, zero_smul, smul_zero, ← typeATriangularLieData_rootVecE]
      refine negDeriv_X_eq_zero_of_mem_borel D ?_
      have hj_lt_a : β.1.2.1 < a.1 := lt_of_not_ge (mt Fin.le_def.mpr haj)
      by_cases hja : β.1.2.1 + 1 = a.1
      · have hsucc_eq : β.1.2.succ = a.castSucc := Fin.ext hja
        have hbr : ⁅D.rootVecE α_op, D.rootVecF β⁆ =
            singleSubSingle ℓ.castSucc a.castSucc 1 := by
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, typeATriangularLieData_rootVecE,
            typeATriangularLieData_rootVecF, val_typeARootVecE, val_typeARootVecF,
            val_singleSubSingle, Matrix.lie_single_single]
          simp [α_op, ha0_succ, hu, hsucc_eq]
        rw [hbr]
        exact TauCeti.le_borelSubalgebra _ _
          (singleSubSingle_mem_specialLinearDiagonalCartan n K _ _ 1)
      · have hj1_lt : β.1.2.1 + 1 < a.1 := by omega
        let γ : TypeAPosRoot n :=
          ⟨(⟨β.1.2.1 + 1, Nat.lt_trans hj1_lt a.isLt⟩, a0),
           by change β.1.2.1 + 1 ≤ a.1 - 1; omega⟩
        have hbr : ⁅D.rootVecE α_op, D.rootVecF β⁆ = -D.rootVecE γ := by
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, typeATriangularLieData_rootVecE,
            typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecE, val_typeARootVecE,
            val_typeARootVecF, val_typeARootVecE, Matrix.lie_single_single]
          have hne_mid : a.castSucc ≠ β.1.2.succ := fun h ↦ hja (Fin.ext_iff.mp h.symm)
          have hγ1 : γ.1.1.castSucc = β.1.2.succ := Fin.ext rfl
          simp [α_op, ha0_succ, hu, hne_mid, γ, hγ1]
        rw [hbr]
        exact Submodule.neg_mem _ (D.rootVecE_mem_borelSubalgebra γ)
  · have hw0 : w₂ β = 0 := ite_eq_right fun h ↦ hu h.1
    rw [hw0, Nat.cast_zero, zero_smul, smul_zero, ← typeATriangularLieData_rootVecE]
    refine negDeriv_X_eq_zero_of_mem_borel D ?_
    have hℓ_lt_u : ℓ < β.1.1 := lt_of_le_of_ne hβ1 (Ne.symm hu)
    have hne_outer : β.1.1.castSucc ≠ ℓ.castSucc := fun h ↦ hu (Fin.castSucc_injective n h)
    by_cases hmid : a.castSucc = β.1.2.succ
    · let γ : TypeAPosRoot n :=
        ⟨(ℓ, ⟨β.1.1.1 - 1, by have := β.1.1.isLt; omega⟩),
         by have := Fin.lt_def.mp hℓ_lt_u; change ℓ.1 ≤ β.1.1.1 - 1; omega⟩
      have hbr : ⁅D.rootVecE α_op, D.rootVecF β⁆ = D.rootVecE γ := by
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, typeATriangularLieData_rootVecE,
          typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecE, val_typeARootVecE,
          val_typeARootVecF, val_typeARootVecE, Matrix.lie_single_single]
        have hγ2 : γ.1.2.succ = β.1.1.castSucc :=
          Fin.ext (by change (β.1.1.1 - 1) + 1 = β.1.1.1; have := Fin.lt_def.mp hℓ_lt_u; omega)
        simp [α_op, ha0_succ, hmid, hne_outer, hγ2, γ]
      rw [hbr]
      exact D.rootVecE_mem_borelSubalgebra γ
    · have hbr0 : ⁅D.rootVecE α_op, D.rootVecF β⁆ = 0 := by
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, typeATriangularLieData_rootVecE,
          typeATriangularLieData_rootVecF, val_typeARootVecE, val_typeARootVecF,
          Matrix.lie_single_single]
        simp [α_op, ha0_succ, hmid, hne_outer]
      rw [hbr0]
      exact (borelSubalgebra _ _).zero_mem

private noncomputable def typeASt1 {n : ℕ} (s : TypeAPosRoot n →₀ ℕ)
    (ℓ k : Fin n) (C : Finset (Fin n)) : TypeAPosRoot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun α ↦
    if α.1.1 = ℓ then
      if α.1.2 = k then s.degree - ∑ b ∈ C, typeAColSum s b
      else if α.1.2 ∈ C then typeAColSum s α.1.2
      else 0
    else 0

private noncomputable def typeASt2 {n : ℕ} (s : TypeAPosRoot n →₀ ℕ)
    (ℓ k : Fin n) (A : Finset (Fin n)) : TypeAPosRoot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun α ↦
    if α.1.1 = ℓ then
      if α.1.2 ≤ k then
        s α + ∑ u ∈ (Finset.Ioc ℓ k \ A).attach,
          if hu : u.1 ≤ α.1.2 then s ⟨(u.1, α.1.2), hu⟩ else 0
      else 0
    else if α.1.1 ∈ A ∧ α.1.2 ≤ k then s α
    else 0

private theorem typeA_stage1_eval (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {s : TypeAPosRoot n →₀ ℕ} {ℓ k : Fin n} (hℓk : ℓ ≤ k)
    (L : List (Fin n)) (hL : L.Nodup) :
    let D := typeATriangularLieData n K
    let α_top : TypeAPosRoot n := ⟨(ℓ, k), hℓk⟩
    let C := L.toFinset ∩ Finset.Ico ℓ k
    ∃ (c₁ : K) (Q₁ : MvPolynomial (TypeAPosRoot n) ℕ),
      c₁ ≠ 0 ∧ typeASt1 s ℓ k C ∈ Q₁.support ∧
      (∀ t ∈ Q₁.support, t = typeASt1 s ℓ k C) ∧
      (L.map (typeAStage1Block n K s ℓ k)).flatten.foldr
        (fun (x : positiveNilradical _ _) q ↦ negDeriv D x.val q)
        (MvPolynomial.X α_top ^ s.degree) = c₁ • MvPolynomial.map (Nat.castRingHom K) Q₁ := by
  intro D α_top
  induction L with
  | nil =>
    let Q₀ : MvPolynomial (TypeAPosRoot n) ℕ := monomial (s.degree • Finsupp.single α_top 1) 1
    have hst0 : typeASt1 s ℓ k ∅ = s.degree • Finsupp.single α_top 1 := by
      ext α
      simp only [typeASt1, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_empty, tsub_zero,
        Finset.notMem_empty, ↓reduceIte, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases h1 : α.1.1 = ℓ
      · by_cases h2 : α.1.2 = k
        · rw [show α = α_top from Subtype.ext (Prod.ext h1 h2)]; simp [α_top]
        · have hne : α ≠ α_top := fun h ↦ h2 (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h)
          simp [h1, h2, Finsupp.single_eq_of_ne hne]
      · have hne : α ≠ α_top := fun h ↦ h1 (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1) h)
        simp [h1, Finsupp.single_eq_of_ne hne]
    refine ⟨1, Q₀, one_ne_zero, ?_, ?_, ?_⟩
    · simp [hst0, Q₀]
    · intro t ht; simp only [List.toFinset_nil, Finset.empty_inter, hst0]
      classical
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
    · simp [Q₀, MvPolynomial.X_pow_eq_monomial]
  | cons b tl ih =>
    obtain ⟨hb_not_tl, htl_nodup⟩ := List.nodup_cons.mp hL
    obtain ⟨c₀, Q₀, hc₀, hmem₀, hall₀, heq₀⟩ := ih htl_nodup
    set C₀ := tl.toFinset ∩ Finset.Ico ℓ k
    rw [List.map_cons, List.flatten_cons, List.foldr_append, heq₀]
    by_cases hb : ℓ ≤ b ∧ b < k
    · have hb_Ico : b ∈ Finset.Ico ℓ k := Finset.mem_Ico.mpr hb
      have hb_not_C₀ : b ∉ C₀ := fun h ↦ hb_not_tl (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
      have hC_eq : (b :: tl).toFinset ∩ Finset.Ico ℓ k = insert b C₀ := by
        ext x
        simp only [C₀, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id fun htl ↦ ⟨htl, h2⟩,
          fun h ↦ h.elim (fun hxb ↦ ⟨Or.inl hxb, hxb ▸ hb_Ico⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hC_eq, typeAStage1Block, dite_eq_left hb]
      let b1 : Fin n := ⟨b.1 + 1, Nat.lt_of_le_of_lt hb.2 k.isLt⟩
      let α_op : TypeAPosRoot n := ⟨(b1, k), hb.2⟩
      let α_dst : TypeAPosRoot n := ⟨(ℓ, b), hb.1⟩
      let w₁ : TypeAPosRoot n → ℕ := fun β ↦ if β = α_top then 1 else 0
      let next₁ : TypeAPosRoot n → TypeAPosRoot n := fun _ ↦ α_dst
      let S₁ : Set (TypeAPosRoot n) := { β | β.1.1 = ℓ ∧ β.1.2 ≤ k }
      have hsupp_S₁ : ∀ t ∈ Q₀.support, ∀ β ∈ t.support, β ∈ S₁ := fun t ht β hβ ↦ by
        rw [hall₀ t ht] at hβ
        simp only [typeASt1, Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm] at hβ
        by_cases h1 : β.1.1 = ℓ
        · refine ⟨h1, ?_⟩
          by_cases h2 : β.1.2 = k
          · exact h2.le
          · by_cases h3 : β.1.2 ∈ C₀
            · exact (Finset.mem_Ico.mp (Finset.mem_inter.mp h3).2).2.le
            · simp [h1, h2, h3] at hβ
        · simp [h1] at hβ
      rw [foldr_replicate_derivation_map_natCast (negDeriv D (typeARootVecE n K α_op))
        (⟨typeARootVecE n K α_op,
          (typeATriangularLieData_rootVecE n K α_op).symm ▸
            D.rootVecE_mem_positiveNilradical α_op⟩ : positiveNilradical _ _)
        (fun (y : positiveNilradical _ _) q ↦ negDeriv D y.val q) (fun _ ↦ rfl) w₁ next₁ S₁ 1
        (fun β hβ ↦ negDeriv_typeA_stage1 n K hb.1 hb.2 β hβ.1 hβ.2)
        (fun _ _ _ ↦ ⟨rfl, hb.2.le⟩) (typeAColSum s b) c₀ hsupp_S₁]
      let r_b := typeAColSum s b
      have hsum_le : (∑ x ∈ C₀, typeAColSum s x) + r_b ≤ s.degree := by
        rw [← sum_typeAColSum s, add_comm, ← Finset.sum_insert hb_not_C₀]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hrb_le : r_b ≤ (typeASt1 s ℓ k C₀) α_top := by
        simp only [typeASt1, α_top, Finsupp.coe_equivFunOnFinite_symm, ↓reduceIte]
        omega
      have hdst_ne : α_dst ≠ α_top := fun h ↦
        hb.2.ne (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h)
      have hstep_eq : ∀ j ≤ r_b,
          typeASt1 s ℓ k C₀ - j • Finsupp.single α_top 1 + j • Finsupp.single α_dst 1 =
            Finsupp.equivFunOnFinite.symm fun α ↦
              if α.1.1 = ℓ then
                if α.1.2 = k then s.degree - ∑ x ∈ C₀, typeAColSum s x - j
                else if α.1.2 = b then j
                else if α.1.2 ∈ C₀ then typeAColSum s α.1.2
                else 0
              else 0 := fun j _ ↦ by
        ext α
        simp only [typeASt1, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.coe_equivFunOnFinite_symm, Finsupp.smul_single, smul_eq_mul, mul_one]
        by_cases h1 : α.1.1 = ℓ
        · by_cases h2 : α.1.2 = k
          · have hα : α = α_top := Subtype.ext (Prod.ext h1 h2)
            subst hα
            simp only [α_top, ↓reduceIte, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hdst_ne.symm, add_zero]
          · have hα_top : α ≠ α_top := fun h ↦ h2 (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h)
            by_cases h3 : α.1.2 = b
            · have hα_dst : α = α_dst := Subtype.ext (Prod.ext h1 h3)
              subst hα_dst
              simp [α_dst, h2, hb_not_C₀, Finsupp.single_eq_of_ne hdst_ne]
            · have hα_dst : α ≠ α_dst := fun h ↦ h3 (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h)
              simp [h1, h2, h3, Finsupp.single_eq_of_ne hα_top, Finsupp.single_eq_of_ne hα_dst]
        · have hα_top : α ≠ α_top := fun h ↦ h1 (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1) h)
          have hα_dst : α ≠ α_dst := fun h ↦ h1 (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1) h)
          simp [h1, Finsupp.single_eq_of_ne hα_top, Finsupp.single_eq_of_ne hα_dst]
      have hfinal_eq :
          typeASt1 s ℓ k C₀ - r_b • Finsupp.single α_top 1 + r_b • Finsupp.single α_dst 1 =
            typeASt1 s ℓ k (insert b C₀) := by
        rw [hstep_eq r_b le_rfl]
        ext α
        simp only [typeASt1, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_insert hb_not_C₀,
          Finset.mem_insert]
        by_cases h1 : α.1.1 = ℓ
        · by_cases h2 : α.1.2 = k
          · simp only [h1, h2, ↓reduceIte, r_b]; omega
          · by_cases h3 : α.1.2 = b
            · subst h3; simp [h1, h2, r_b]
            · simp [h1, h2, h3]
        · simp [h1]
      let Q₁ := ((natDeriv w₁ next₁)^[r_b]) Q₀
      refine ⟨c₀ * 1 ^ r_b, Q₁, by simp [hc₀], ?_, ?_, rfl⟩
      · rw [← hfinal_eq]
        exact mem_support_iterate_natDeriv_of_le w₁ next₁ hmem₀ hdst_ne (by simp [w₁]) hrb_le
      · have hinv := support_iterate_natDeriv w₁ next₁
          (fun j t ↦ j ≤ r_b →
            t = typeASt1 s ℓ k C₀ - j • Finsupp.single α_top 1 + j • Finsupp.single α_dst 1)
          (fun t ht _ ↦ by simpa using hall₀ t ht)
          (fun j t ihj β _ hw_ne hj1 ↦ by
            have hβα : β = α_top := by by_contra hne; simp [w₁, hne] at hw_ne
            subst hβα
            have ht_eq := ihj (Nat.le_of_succ_le hj1)
            rw [ht_eq]
            ext γ
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single, smul_eq_mul,
              mul_one, next₁]
            by_cases hγ1 : γ = α_top
            · subst hγ1
              simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hdst_ne.symm, add_zero]
              have := hrb_le; omega
            · by_cases hγ2 : γ = α_dst
              · subst hγ2
                simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hdst_ne, tsub_zero]
                omega
              · simp [Finsupp.single_eq_of_ne hγ1, Finsupp.single_eq_of_ne hγ2])
          r_b
        intro t ht
        exact (hinv t ht le_rfl).trans hfinal_eq
    · have hC_eq : (b :: tl).toFinset ∩ Finset.Ico ℓ k = C₀ := by
        ext x; simp only [C₀, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun hxb ↦ hb (hxb ▸ h2)), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hC_eq, typeAStage1Block, dite_eq_right hb, List.foldr_nil]
      exact ⟨c₀, Q₀, hc₀, hmem₀, hall₀, rfl⟩

private def typeAInv2 {n : ℕ} (s : TypeAPosRoot n →₀ ℕ) (ℓ k : Fin n)
    (A : Finset (Fin n)) (t : TypeAPosRoot n →₀ ℕ) : Prop :=
  (∀ α ∈ t.support, ℓ ≤ α.1.1 ∧ α.1.2 ≤ k) ∧
  (∀ b : Fin n, typeAColSum t b = typeAColSum s b) ∧
  (∀ u : Fin n, u ≠ ℓ → typeARowSum t u = if u ∈ A then typeARowSum s u else 0)

private theorem typeA_stage2_eval (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {s : TypeAPosRoot n →₀ ℕ} {ℓ k : Fin n} (_hℓk : ℓ ≤ k)
    (hs_bounds : ∀ α ∈ s.support, ℓ ≤ α.1.1 ∧ α.1.2 ≤ k)
    (c₁ : K) (hc₁ : c₁ ≠ 0) (Q₁ : MvPolynomial (TypeAPosRoot n) ℕ)
    (hmem₁ : typeASt2 s ℓ k ∅ ∈ Q₁.support)
    (hinv₁ : ∀ t ∈ Q₁.support, typeAInv2 s ℓ k ∅ t)
    (L : List (Fin n)) (hL : L.Nodup) :
    let D := typeATriangularLieData n K
    let A := L.toFinset ∩ Finset.Ioc ℓ k
    ∃ (c₂ : K) (Q₂ : MvPolynomial (TypeAPosRoot n) ℕ),
      c₂ ≠ 0 ∧ typeASt2 s ℓ k A ∈ Q₂.support ∧
      (∀ t ∈ Q₂.support, typeAInv2 s ℓ k A t) ∧
      (L.map (typeAStage2Block n K s ℓ k)).flatten.foldr
        (fun (x : positiveNilradical _ _) q ↦ negDeriv D x.val q)
        (c₁ • MvPolynomial.map (Nat.castRingHom K) Q₁) =
        c₂ • MvPolynomial.map (Nat.castRingHom K) Q₂ := by
  intro D
  induction L with
  | nil =>
    refine ⟨c₁, Q₁, hc₁, ?_, ?_, rfl⟩
    · simpa using hmem₁
    · simpa using hinv₁
  | cons a tl ih =>
    obtain ⟨ha_not_tl, htl_nodup⟩ := List.nodup_cons.mp hL
    obtain ⟨c₀, Q₀, hc₀, hmem₀, hinv₀, heq₀⟩ := ih htl_nodup
    set A₀ := tl.toFinset ∩ Finset.Ioc ℓ k
    rw [List.map_cons, List.flatten_cons, List.foldr_append, heq₀]
    by_cases ha : ℓ < a ∧ a ≤ k
    · have ha_Ioc : a ∈ Finset.Ioc ℓ k := Finset.mem_Ioc.mpr ha
      have ha_not_A₀ : a ∉ A₀ := fun h ↦ ha_not_tl (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
      have hA_eq : (a :: tl).toFinset ∩ Finset.Ioc ℓ k = insert a A₀ := by
        ext x; simp only [A₀, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id fun htl ↦ ⟨htl, h2⟩,
          fun h ↦ h.elim (fun hxa ↦ ⟨Or.inl hxa, hxa ▸ ha_Ioc⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hA_eq, typeAStage2Block, dite_eq_left ha]
      let a0 : Fin n := ⟨a.1 - 1, by have := a.isLt; omega⟩
      let α_op : TypeAPosRoot n :=
        ⟨(ℓ, a0), by have := Fin.lt_def.mp ha.1; change ℓ.1 ≤ a.1 - 1; omega⟩
      let w₂ : TypeAPosRoot n → ℕ := fun β ↦ if β.1.1 = ℓ ∧ a ≤ β.1.2 then 1 else 0
      let next₂ : TypeAPosRoot n → TypeAPosRoot n := fun β ↦
        if h : a ≤ β.1.2 then ⟨(a, β.1.2), h⟩ else β
      let S₂ : Set (TypeAPosRoot n) := { β | ℓ ≤ β.1.1 ∧ β.1.2 ≤ k }
      have hsupp_S₂ : ∀ t ∈ Q₀.support, ∀ β ∈ t.support, β ∈ S₂ :=
        fun t ht ↦ (hinv₀ t ht).1
      rw [foldr_replicate_derivation_map_natCast (negDeriv D (typeARootVecE n K α_op))
        (⟨typeARootVecE n K α_op,
          (typeATriangularLieData_rootVecE n K α_op).symm ▸
            D.rootVecE_mem_positiveNilradical α_op⟩ : positiveNilradical _ _)
        (fun (y : positiveNilradical _ _) q ↦ negDeriv D y.val q) (fun _ ↦ rfl) w₂ next₂ S₂ (-1)
        (fun β hβ ↦ negDeriv_typeA_stage2 n K ha.1 β hβ.1 hβ.2)
        (fun β hβ hw_ne ↦ by
          have haj : a ≤ β.1.2 := by by_contra hnot; simp [w₂, hnot] at hw_ne
          simp only [next₂, dite_eq_left haj, S₂, Set.mem_ofPred_eq]
          exact ⟨ha.1.le, hβ.2⟩)
        (typeARowSum s a) c₀ hsupp_S₂]
      let r_a := typeARowSum s a
      let Q₂ := ((natDeriv w₂ next₂)^[r_a]) Q₀
      refine ⟨c₀ * (-1 : K) ^ r_a, Q₂,
        mul_ne_zero hc₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
        ?_, ?_, rfl⟩
      · -- Witness `typeASt2 s ℓ k (insert a A₀) ∈ Q₂.support`:
        let cols : List { c : Fin n // a ≤ c ∧ c ≤ k } :=
          (List.finRange n).filterMap fun c ↦ if hc : a ≤ c ∧ c ≤ k then some ⟨c, hc⟩ else none
        have hcols_nodup : (cols.map Subtype.val).Nodup := by
          have hsub : cols.map Subtype.val = (List.finRange n).filter (fun c ↦ a ≤ c ∧ c ≤ k) := by
            simp only [cols]
            induction (List.finRange n) with
            | nil => rfl
            | cons x xs ihx =>
              by_cases hx : a ≤ x ∧ x ≤ k <;> simp [hx, ihx]
          rw [hsub]
          exact (List.nodup_finRange n).filter _
        let ops : List (TypeAPosRoot n × ℕ) :=
          cols.map fun c ↦ (⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩, s ⟨(a, c.1), c.2.1⟩)
        have hops_nodup : (ops.map Prod.fst).Nodup := by
          have heq_map : (ops.map Prod.fst).map (fun α : TypeAPosRoot n ↦ α.1.2) =
              cols.map Subtype.val := by simp [ops, List.map_map, Function.comp_def]
          exact List.Nodup.of_map (fun α : TypeAPosRoot n ↦ α.1.2) (heq_map ▸ hcols_nodup)
        have hops_sum : (ops.map Prod.snd).sum = r_a := by
          have hmem_cols : ∀ c : Fin n, ∀ hc : a ≤ c ∧ c ≤ k,
              (⟨c, hc⟩ : { c : Fin n // a ≤ c ∧ c ≤ k }) ∈ cols := fun c hc ↦ by
            simp [cols, hc]
          have hnodup_c : cols.Nodup := List.Nodup.of_map Subtype.val hcols_nodup
          have heq_list : ops.map Prod.snd = cols.map (fun c ↦ s ⟨(a, c.1), c.2.1⟩) := by
            simp [ops, List.map_map, Function.comp_def]
          rw [heq_list, ← List.sum_toFinset _ hnodup_c]
          change (∑ x ∈ cols.toFinset, s ⟨(a, x.1), x.2.1⟩) = typeARowSum s a
          rw [typeARowSum]
          symm
          have hfilt_sub : ∀ α ∈ Finset.univ.filter (fun α : TypeAPosRoot n ↦ α.1.1 = a),
              s α ≠ 0 → a ≤ α.1.2 ∧ α.1.2 ≤ k := fun α hα hne ↦ by
            have ha_eq : α.1.1 = a := (Finset.mem_filter.mp hα).2
            exact ⟨ha_eq ▸ α.2, (hs_bounds α (Finsupp.mem_support_iff.mpr hne)).2⟩
          rw [← Finset.sum_filter_of_ne (p := fun α : TypeAPosRoot n ↦ a ≤ α.1.2 ∧ α.1.2 ≤ k)
            hfilt_sub]
          refine Finset.sum_bij
            (fun α hα ↦ ⟨α.1.2, (Finset.mem_filter.mp hα).2⟩)
            (fun α hα ↦ List.mem_toFinset.mpr (hmem_cols _ _))
            (fun α₁ hα₁ α₂ hα₂ h ↦ by
              have h1 : α₁.1.1 = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hα₁).1).2
              have h2 : α₂.1.1 = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hα₂).1).2
              exact Subtype.ext (Prod.ext (h1.trans h2.symm) (congrArg Subtype.val h)))
            (fun x _ ↦ ⟨⟨(a, x.1), x.2.1⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, x.2⟩, rfl⟩)
            (fun α hα ↦ by
              have h1 : α.1.1 = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
              exact congrArg s (Subtype.ext (Prod.ext h1 rfl)))
        have hops_le : ∀ p ∈ ops, p.2 ≤ typeASt2 s ℓ k A₀ p.1 := by
          intro p hp
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
          simp only [typeASt2, Finsupp.coe_equivFunOnFinite_symm, ↓reduceIte, c.2.2]
          have ha_mem : a ∈ Finset.Ioc ℓ k \ A₀ := Finset.mem_sdiff.mpr ⟨ha_Ioc, ha_not_A₀⟩
          have hle_sum := Finset.single_le_sum
            (f := fun u : { x // x ∈ Finset.Ioc ℓ k \ A₀ } ↦
              if hu : u.1 ≤ c.1 then s ⟨(u.1, c.1), hu⟩ else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ ⟨a, ha_mem⟩)
          simp only [dite_eq_left c.2.1] at hle_sum
          omega
        have hlist_mem := mem_support_iterate_natDeriv_list w₂ next₂ hmem₀ ops hops_nodup
          (fun p hp ↦ by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp; simp [w₂, c.2.1])
          (fun p hp h ↦ by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
            dsimp only [next₂] at h
            rw [dite_eq_left c.2.1] at h
            exact ha.1.ne (congrArg (fun α : TypeAPosRoot n ↦ α.1.1) h).symm)
          (fun p hp q hq h ↦ by
            obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp hp
            obtain ⟨c₂, _, rfl⟩ := List.mem_map.mp hq
            dsimp only [next₂] at h
            rw [dite_eq_left c₁.2.1] at h
            exact ha.1.ne (congrArg (fun α : TypeAPosRoot n ↦ α.1.1) h).symm)
          hops_le
        rw [hops_sum] at hlist_mem
        suffices hst_eq : (typeASt2 s ℓ k A₀ -
            (ops.map fun p ↦ p.2 • Finsupp.single p.1 1).sum +
            (ops.map fun p ↦ p.2 • Finsupp.single (next₂ p.1) 1).sum) =
            typeASt2 s ℓ k (insert a A₀) by rwa [← hst_eq]
        have hnodup_c : cols.Nodup := List.Nodup.of_map Subtype.val hcols_nodup
        ext β
        simp only [Finsupp.add_apply, Finsupp.tsub_apply]
        have hsum_app : ∀ (f : { c : Fin n // a ≤ c ∧ c ≤ k } → TypeAPosRoot n →₀ ℕ),
            (cols.map f).sum β = ∑ c ∈ cols.toFinset, f c β := fun f ↦ by
          have h1 : ∀ l : List { c : Fin n // a ≤ c ∧ c ≤ k },
              (l.map f).sum β = (l.map fun c ↦ f c β).sum := fun l ↦ by
            induction l with
            | nil => simp
            | cons x xs ihx => simp [ihx]
          rw [h1, List.sum_toFinset _ hnodup_c]
        simp only [ops, List.map_map, Function.comp_def]
        rw [hsum_app, hsum_app]
        by_cases hβ1 : β.1.1 = ℓ
        · have h2_zero : (∑ c ∈ cols.toFinset,
              (s ⟨(a, c.1), c.2.1⟩ •
                Finsupp.single (next₂ ⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩) (1 : ℕ)) β) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ by
              simp only [next₂, dite_eq_left c.2.1]
              have hne : β ≠ ⟨(a, c.1), c.2.1⟩ := fun h ↦
                ha.1.ne (hβ1.symm.trans (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1) h))
              simp [Finsupp.single_eq_of_ne hne]
          rw [h2_zero, add_zero]
          by_cases hβ2 : β.1.2 ≤ k
          · by_cases hab : a ≤ β.1.2
            · let c₀_sub : { c : Fin n // a ≤ c ∧ c ≤ k } := ⟨β.1.2, hab, hβ2⟩
              have hc₀_mem : c₀_sub ∈ cols.toFinset :=
                List.mem_toFinset.mpr (by simp [cols, c₀_sub, hab, hβ2])
              have h1_val : (∑ c ∈ cols.toFinset,
                  (s ⟨(a, c.1), c.2.1⟩ •
                    Finsupp.single (⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩ : TypeAPosRoot n) 1) β) =
                  s ⟨(a, β.1.2), hab⟩ := by
                rw [Finset.sum_eq_single c₀_sub
                  (fun c _ hne ↦ by
                    have hβ_ne : β ≠ ⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩ := fun h ↦
                      hne (Subtype.ext (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h).symm)
                    simp [Finsupp.single_eq_of_ne hβ_ne])
                  (fun h ↦ absurd hc₀_mem h)]
                have hβ_eq : β = ⟨(ℓ, c₀_sub.1), ha.1.le.trans c₀_sub.2.1⟩ :=
                  Subtype.ext (Prod.ext hβ1 rfl)
                conv_lhs => rw [hβ_eq]
                simp [c₀_sub]
              rw [h1_val]
              simp only [typeASt2, Finsupp.coe_equivFunOnFinite_symm, hβ1, hβ2, ↓reduceIte]
              have hsdiff : Finset.Ioc ℓ k \ A₀ =
                  insert a (Finset.Ioc ℓ k \ insert a A₀) := by
                ext u; simp only [Finset.mem_sdiff, Finset.mem_insert]
                exact ⟨fun ⟨h1, h2⟩ ↦ by by_cases hua : u = a <;> simp_all,
                  fun h ↦ h.elim (fun hua ↦ ⟨hua ▸ ha_Ioc, hua ▸ ha_not_A₀⟩)
                    fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (Or.inr h3)⟩⟩
              have hnot_in : a ∉ Finset.Ioc ℓ k \ insert a A₀ := by simp
              rw [Finset.sum_attach (Finset.Ioc ℓ k \ A₀)
                  (fun u ↦ if hu : u ≤ β.1.2 then s ⟨(u, β.1.2), hu⟩ else 0),
                Finset.sum_attach (Finset.Ioc ℓ k \ insert a A₀)
                  (fun u ↦ if hu : u ≤ β.1.2 then s ⟨(u, β.1.2), hu⟩ else 0),
                hsdiff, Finset.sum_insert hnot_in, dite_eq_left hab]
              omega
            · have h1_zero : (∑ c ∈ cols.toFinset,
                  (s ⟨(a, c.1), c.2.1⟩ •
                    Finsupp.single (⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩ : TypeAPosRoot n) 1) β) = 0 :=
                Finset.sum_eq_zero fun c _ ↦ by
                  have hne : β ≠ ⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩ := fun h ↦
                    hab ((congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h) ▸ c.2.1)
                  simp [Finsupp.single_eq_of_ne hne]
              rw [h1_zero, tsub_zero]
              simp only [typeASt2, Finsupp.coe_equivFunOnFinite_symm, hβ1, hβ2, ↓reduceIte]
              rw [Finset.sum_attach (Finset.Ioc ℓ k \ A₀)
                  (fun u ↦ if hu : u ≤ β.1.2 then s ⟨(u, β.1.2), hu⟩ else 0),
                Finset.sum_attach (Finset.Ioc ℓ k \ insert a A₀)
                  (fun u ↦ if hu : u ≤ β.1.2 then s ⟨(u, β.1.2), hu⟩ else 0)]
              congr 1
              refine (Finset.sum_subset
                (fun u hu ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
                  fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert.mpr (Or.inr h))⟩)
                (fun u hu hnot ↦ by
                  have hua : u = a := by
                    simp only [Finset.mem_sdiff, Finset.mem_insert, not_and, not_not] at hu hnot
                    exact (hnot hu.1).resolve_right hu.2
                  subst hua; exact dite_eq_right hab)).symm
          · have h1_zero : (∑ c ∈ cols.toFinset,
                (s ⟨(a, c.1), c.2.1⟩ •
                  Finsupp.single (⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩ : TypeAPosRoot n) 1) β) = 0 :=
              Finset.sum_eq_zero fun c _ ↦ by
                have hne : β ≠ ⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩ := fun h ↦
                  hβ2 ((congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h) ▸ c.2.2)
                simp [Finsupp.single_eq_of_ne hne]
            rw [h1_zero, tsub_zero]
            simp [typeASt2, hβ1, hβ2]
        · have h1_zero : (∑ c ∈ cols.toFinset,
              (s ⟨(a, c.1), c.2.1⟩ •
                Finsupp.single (⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩ : TypeAPosRoot n) 1) β) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ by
              have hne : β ≠ ⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩ := fun h ↦
                hβ1 (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1) h)
              simp [Finsupp.single_eq_of_ne hne]
          rw [h1_zero, tsub_zero]
          by_cases hβa : β.1.1 = a
          · by_cases hβ2 : β.1.2 ≤ k
            · let c₀_sub : { c : Fin n // a ≤ c ∧ c ≤ k } := ⟨β.1.2, hβa ▸ β.2, hβ2⟩
              have hc₀_mem : c₀_sub ∈ cols.toFinset :=
                List.mem_toFinset.mpr (by simp [cols, c₀_sub, hβa ▸ β.2, hβ2])
              have h2_val : (∑ c ∈ cols.toFinset,
                  (s ⟨(a, c.1), c.2.1⟩ •
                    Finsupp.single (next₂ ⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩) (1 : ℕ)) β) =
                  s β := by
                rw [Finset.sum_eq_single c₀_sub
                  (fun c _ hne ↦ by
                    simp only [next₂, dite_eq_left c.2.1]
                    have hβ_ne : β ≠ ⟨(a, c.1), c.2.1⟩ := fun h ↦
                      hne (Subtype.ext (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h).symm)
                    simp [Finsupp.single_eq_of_ne hβ_ne])
                  (fun h ↦ absurd hc₀_mem h)]
                simp only [next₂, dite_eq_left c₀_sub.2.1]
                have hβ_eq : β = ⟨(a, c₀_sub.1), c₀_sub.2.1⟩ :=
                  Subtype.ext (Prod.ext hβa rfl)
                rw [← hβ_eq]; simp
              rw [h2_val]
              simp [typeASt2, hβa, ha.1.ne', ha_not_A₀, hβ2]
            · have h2_zero : (∑ c ∈ cols.toFinset,
                  (s ⟨(a, c.1), c.2.1⟩ •
                    Finsupp.single (next₂ ⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩) (1 : ℕ)) β) = 0 :=
                Finset.sum_eq_zero fun c _ ↦ by
                  simp only [next₂, dite_eq_left c.2.1]
                  have hne : β ≠ ⟨(a, c.1), c.2.1⟩ := fun h ↦
                    hβ2 ((congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h) ▸ c.2.2)
                  simp [Finsupp.single_eq_of_ne hne]
              rw [h2_zero, add_zero]
              simp [typeASt2, hβ1, hβ2]
          · have h2_zero : (∑ c ∈ cols.toFinset,
                (s ⟨(a, c.1), c.2.1⟩ •
                  Finsupp.single (next₂ ⟨(ℓ, c.1), ha.1.le.trans c.2.1⟩) (1 : ℕ)) β) = 0 :=
              Finset.sum_eq_zero fun c _ ↦ by
                simp only [next₂, dite_eq_left c.2.1]
                have hne : β ≠ ⟨(a, c.1), c.2.1⟩ := fun h ↦
                  hβa (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1) h)
                simp [Finsupp.single_eq_of_ne hne]
            rw [h2_zero, add_zero]
            simp [typeASt2, hβ1, hβa]
      · -- Invariant `typeAInv2 s ℓ k (insert a A₀)` on `Q₂.support`:
        have hstep_inv := support_iterate_natDeriv w₂ next₂
          (fun j t ↦
            (∀ α ∈ t.support, ℓ ≤ α.1.1 ∧ α.1.2 ≤ k) ∧
            (∀ b : Fin n, typeAColSum t b = typeAColSum s b) ∧
            (∀ u : Fin n, u ≠ ℓ →
              typeARowSum t u = if u = a then j else if u ∈ A₀ then typeARowSum s u else 0))
          (fun t ht ↦ by
            obtain ⟨h1, h2, h3⟩ := hinv₀ t ht
            refine ⟨h1, h2, fun u hu ↦ ?_⟩
            rw [h3 u hu]
            by_cases hua : u = a
            · subst hua; simp [ha_not_A₀]
            · simp [hua])
          (fun j t ⟨h1, h2, h3⟩ α hα hw_ne ↦ by
            have hα_cond : α.1.1 = ℓ ∧ a ≤ α.1.2 := by
              by_contra hnot; simp [w₂, hnot] at hw_ne
            have hα_pos : 0 < t α := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hα)
            let α' : TypeAPosRoot n := ⟨(a, α.1.2), hα_cond.2⟩
            have hnext_eq : next₂ α = α' := dite_eq_left hα_cond.2
            have hne_α : α' ≠ α := fun h ↦
              ha.1.ne (hα_cond.1.symm.trans (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1) h).symm)
            rw [hnext_eq]
            refine ⟨?_, ?_, ?_⟩
            · intro β hβ
              by_cases hβ1 : β = α'
              · subst hβ1; exact ⟨ha.1.le, (h1 α hα).2⟩
              · refine h1 β (Finsupp.mem_support_iff.mpr fun h0 ↦ Finsupp.mem_support_iff.mp hβ ?_)
                by_cases hβ2 : β = α
                · subst hβ2; omega
                · simp [Finsupp.single_eq_of_ne hβ1, Finsupp.single_eq_of_ne hβ2, h0]
            · intro b
              rw [← h2 b, typeAColSum, typeAColSum]
              by_cases hb : α.1.2 = b
              · have hα_mem : α ∈ Finset.univ.filter (fun γ : TypeAPosRoot n ↦ γ.1.2 = b) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
                have hα'_mem : α' ∈ Finset.univ.filter (fun γ : TypeAPosRoot n ↦ γ.1.2 = b) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
                rw [← Finset.add_sum_erase _ _ hα_mem,
                  ← Finset.add_sum_erase (Finset.univ.filter _) t hα_mem]
                have hα'_er : α' ∈ (Finset.univ.filter
                    (fun γ : TypeAPosRoot n ↦ γ.1.2 = b)).erase α :=
                  Finset.mem_erase.mpr ⟨hne_α, hα'_mem⟩
                rw [← Finset.add_sum_erase _ _ hα'_er,
                  ← Finset.add_sum_erase ((Finset.univ.filter _).erase α) t hα'_er]
                have hrest : ∑ x ∈ ((Finset.univ.filter
                    (fun γ : TypeAPosRoot n ↦ γ.1.2 = b)).erase α).erase α',
                    (t - Finsupp.single α (1 : ℕ) + Finsupp.single α' (1 : ℕ)) x =
                    ∑ x ∈ ((Finset.univ.filter
                      (fun γ : TypeAPosRoot n ↦ γ.1.2 = b)).erase α).erase α', t x :=
                  Finset.sum_congr rfl fun x hx ↦ by
                    have hx1 : x ≠ α' := (Finset.mem_erase.mp hx).1
                    have hx2 : x ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                    simp [Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hx2]
                rw [hrest]
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne hne_α, Finsupp.single_eq_of_ne hne_α.symm]
                omega
              · refine Finset.sum_congr rfl fun x hx ↦ ?_
                have hx_b : x.1.2 = b := (Finset.mem_filter.mp hx).2
                have hx1 : x ≠ α := fun h ↦ hb (h ▸ hx_b)
                have hx2 : x ≠ α' := fun h ↦
                  hb ((congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2) h).symm.trans hx_b)
                simp [Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hx2]
            · intro u hu
              have h_prev := h3 u hu
              rw [typeARowSum]
              by_cases hua : u = a
              · subst hua
                rw [ite_eq_left rfl]
                have hα'_mem : α' ∈ Finset.univ.filter (fun γ : TypeAPosRoot n ↦ γ.1.1 = u) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                rw [← Finset.add_sum_erase _ _ hα'_mem]
                have hrest : ∑ x ∈ (Finset.univ.filter
                    (fun γ : TypeAPosRoot n ↦ γ.1.1 = u)).erase α',
                    (t - Finsupp.single α (1 : ℕ) + Finsupp.single α' (1 : ℕ)) x =
                    ∑ x ∈ (Finset.univ.filter
                      (fun γ : TypeAPosRoot n ↦ γ.1.1 = u)).erase α', t x :=
                  Finset.sum_congr rfl fun x hx ↦ by
                    have hx1 : x ≠ α' := (Finset.mem_erase.mp hx).1
                    have hx2 : x ≠ α := fun h ↦
                      hu ((Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2.symm.trans
                        (h ▸ hα_cond.1))
                    simp [Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hx2]
                rw [hrest]
                have hsum_prev : t α' + ∑ x ∈ (Finset.univ.filter
                    (fun γ : TypeAPosRoot n ↦ γ.1.1 = u)).erase α', t x = j := by
                  rw [Finset.add_sum_erase _ _ hα'_mem]
                  simpa [typeARowSum] using h_prev
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne hne_α, tsub_zero]
                omega
              · rw [ite_eq_right hua] at h_prev ⊢
                rw [← h_prev, typeARowSum]
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                have hxu : x.1.1 = u := (Finset.mem_filter.mp hx).2
                have hx1 : x ≠ α := fun h ↦ hu (hxu.symm.trans (h ▸ hα_cond.1))
                have hx2 : x ≠ α' := fun h ↦
                  hua (hxu.symm.trans (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1) h))
                simp [Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hx2])
          r_a
        intro t ht
        obtain ⟨h1, h2, h3⟩ := hstep_inv t ht
        refine ⟨h1, h2, fun u hu ↦ ?_⟩
        rw [h3 u hu]
        by_cases hua : u = a
        · subst hua; simp [r_a]
        · simp [hua]
    · have hA_eq : (a :: tl).toFinset ∩ Finset.Ioc ℓ k = A₀ := by
        ext x; simp only [A₀, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun hxa ↦ ha (hxa ▸ h2)), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hA_eq, typeAStage2Block, dite_eq_right ha, List.foldr_nil]
      exact ⟨c₀, Q₀, hc₀, hmem₀, hinv₀, rfl⟩

/-- **Type $A_n$ Straightening Leading-Monomial Theorem (`main.tex:120-124`)**: for every good
linear ordering `g : GoodOrderTypeA n` and every minimal violation `s ∈ typeAMinimalViolations m`,
`straighteningPoly` is nonzero with `degRevLex` leading exponent `s`. -/
theorem typeA_straightening_leading (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) {m : Fin n → ℕ} {s : TypeAPosRoot n →₀ ℕ}
    (hs_min : s ∈ typeAMinimalViolations m) :
    let lo : LinearOrder (TypeAPosRoot n) := dualPosRootLinearOrder g.linOrder
    have wf : @WellFoundedGT (TypeAPosRoot n) lo.toLT :=
      @Finite.to_wellFoundedGT (TypeAPosRoot n) inferInstance lo.toPreorder
    let D := typeATriangularLieData n K
    straighteningPoly D typeAStartRoot (typeADiffOps n K) s ≠ 0 ∧
      (@TauCeti.MonomialOrder.degRevLex (TypeAPosRoot n) lo wf).degree
        (straighteningPoly D typeAStartRoot (typeADiffOps n K) s) = s := by
  intro lo wf D
  have hs_ne : s ≠ 0 := ne_zero_of_mem_typeAMinimalViolations hs_min
  obtain ⟨p_can, hp_supp, _⟩ := exists_canonical_path_of_mem_typeAMinimalViolations hs_min
  let ℓ := typeAMinLeft s hs_ne
  let k := typeAMinRight s hs_ne
  have hℓk : ℓ ≤ k := typeAMinLeft_le_typeAMinRight hs_ne
  have hs_bounds : ∀ α ∈ s.support, ℓ ≤ α.1.1 ∧ α.1.2 ≤ k :=
    fun α hα ↦ ⟨typeAMinLeft_le hs_ne hα, le_typeAMinRight hs_ne hα⟩
  have hcol_out : ∀ b : Fin n, ¬ (ℓ ≤ b ∧ b ≤ k) → typeAColSum s b = 0 := fun b hb ↦ by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    by_contra hne
    have hmem := hs_bounds α (Finsupp.mem_support_iff.mpr hne)
    have hαb : α.1.2 = b := (Finset.mem_filter.mp hα).2
    exact hb ⟨(hmem.1.trans α.2).trans hαb.le, hαb ▸ hmem.2⟩
  have hrow_out : ∀ a : Fin n, ¬ (ℓ ≤ a ∧ a ≤ k) → typeARowSum s a = 0 := fun a ha ↦ by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    by_contra hne
    have hmem := hs_bounds α (Finsupp.mem_support_iff.mpr hne)
    have hαa : α.1.1 = a := (Finset.mem_filter.mp hα).2
    exact ha ⟨hαa ▸ hmem.1, (hαa ▸ α.2).trans hmem.2⟩
  obtain ⟨c₁, Q₁, hc₁, hmem₁, hall₁, heq₁⟩ :=
    typeA_stage1_eval n K (s := s) hℓk (List.finRange n) (List.nodup_finRange n)
  have huniv_Ico : (List.finRange n).toFinset ∩ Finset.Ico ℓ k = Finset.Ico ℓ k := by
    ext x; simp
  rw [huniv_Ico] at hmem₁ hall₁
  have hst1_eq_st2 : typeASt1 s ℓ k (Finset.Ico ℓ k) = typeASt2 s ℓ k ∅ := by
    have hdeg_split : s.degree - ∑ b ∈ Finset.Ico ℓ k, typeAColSum s b = typeAColSum s k := by
      have hdeg_Icc : s.degree = ∑ b ∈ Finset.Icc ℓ k, typeAColSum s b := by
        rw [← sum_typeAColSum s]
        exact (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦
          hcol_out b (by simpa [Finset.mem_Icc] using hb)).symm
      have hIcc_eq : Finset.Icc ℓ k = insert k (Finset.Ico ℓ k) := by
        ext b; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico, Fin.le_def, Fin.lt_def,
          Fin.ext_iff]
        have := Fin.le_def.mp hℓk; omega
      have hk_not : k ∉ Finset.Ico ℓ k := by simp
      rw [hdeg_Icc, hIcc_eq, Finset.sum_insert hk_not]
      omega
    ext α
    simp only [typeASt1, typeASt2, Finsupp.coe_equivFunOnFinite_symm,
      Finset.notMem_empty, false_and, ↓reduceIte]
    by_cases h1 : α.1.1 = ℓ
    · by_cases hαk : α.1.2 ≤ k
      · have hcol_α : typeAColSum s α.1.2 =
            s α + ∑ u ∈ (Finset.Ioc ℓ k \ ∅).attach,
              if hu : u.1 ≤ α.1.2 then s ⟨(u.1, α.1.2), hu⟩ else 0 := by
          rw [Finset.sum_attach (Finset.Ioc ℓ k \ ∅)
              (fun u ↦ if hu : u ≤ α.1.2 then s ⟨(u, α.1.2), hu⟩ else 0),
            Finset.sdiff_empty, typeAColSum]
          have hsub_u : Finset.Ioc ℓ α.1.2 ⊆ Finset.Ioc ℓ k :=
            fun u hu ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hu).1,
              (Finset.mem_Ioc.mp hu).2.trans hαk⟩
          rw [← Finset.sum_subset hsub_u fun u hu_k hnot ↦ dite_eq_right fun hu ↦
            hnot (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hu_k).1, hu⟩)]
          have hfilt : ∀ γ ∈ Finset.univ.filter (fun γ : TypeAPosRoot n ↦ γ.1.2 = α.1.2),
              s γ ≠ 0 → ℓ ≤ γ.1.1 :=
            fun γ _ hne ↦ (hs_bounds γ (Finsupp.mem_support_iff.mpr hne)).1
          rw [← Finset.sum_filter_of_ne hfilt]
          have hα_mem : α ∈ (Finset.univ.filter (fun γ : TypeAPosRoot n ↦ γ.1.2 = α.1.2)).filter
              (fun γ : TypeAPosRoot n ↦ ℓ ≤ γ.1.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, h1.symm.le⟩
          rw [← Finset.add_sum_erase _ _ hα_mem]
          congr 1
          refine Finset.sum_bij
            (fun γ _ ↦ γ.1.1)
            (fun γ hγ ↦ by
              obtain ⟨hne_α, hγf⟩ := Finset.mem_erase.mp hγ
              obtain ⟨hγc, hℓγ⟩ := Finset.mem_filter.mp hγf
              have hγ2 : γ.1.2 = α.1.2 := (Finset.mem_filter.mp hγc).2
              have hlt : ℓ < γ.1.1 := lt_of_le_of_ne hℓγ fun heq ↦
                hne_α (Subtype.ext (Prod.ext (heq.symm.trans h1.symm) hγ2))
              exact Finset.mem_Ioc.mpr ⟨hlt, hγ2 ▸ γ.2⟩)
            (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ by
              have h1' :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hγ₁).2).1).2
              have h2' :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hγ₂).2).1).2
              exact Subtype.ext (Prod.ext heq (h1'.trans h2'.symm)))
            (fun u hu ↦ ⟨⟨(u, α.1.2), (Finset.mem_Ioc.mp hu).2⟩,
              Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_Ioc.mp hu).1.ne
                (h1.symm.trans (congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1) heq).symm),
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                  (Finset.mem_Ioc.mp hu).1.le⟩⟩, rfl⟩)
            (fun γ hγ ↦ by
              have hγ2 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hγ).2).1).2
              rw [dite_eq_left (hγ2 ▸ γ.2)]
              exact congrArg s (Subtype.ext (Prod.ext rfl hγ2)))
        by_cases h2 : α.1.2 = k
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left hαk, hdeg_split,
            ← hcol_α, h2]
        · have hIco : α.1.2 ∈ Finset.Ico ℓ k :=
            Finset.mem_Ico.mpr ⟨h1 ▸ α.2, lt_of_le_of_ne hαk h2⟩
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hIco, ite_eq_left h1, ite_eq_left hαk,
            hcol_α]
      · have hne_k : α.1.2 ≠ k := fun h2 ↦ hαk h2.le
        have hnot_Ico : α.1.2 ∉ Finset.Ico ℓ k :=
          fun h ↦ hαk (Finset.mem_Ico.mp h).2.le
        simp [h1, hne_k, hnot_Ico, hαk]
    · simp [h1]
  have hinv₁ : ∀ t ∈ Q₁.support, typeAInv2 s ℓ k ∅ t := fun t ht ↦ by
    rw [hall₁ t ht]
    have hdeg_split : s.degree - ∑ b ∈ Finset.Ico ℓ k, typeAColSum s b = typeAColSum s k := by
      have hdeg_Icc : s.degree = ∑ b ∈ Finset.Icc ℓ k, typeAColSum s b := by
        rw [← sum_typeAColSum s]
        exact (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦
          hcol_out b (by simpa [Finset.mem_Icc] using hb)).symm
      have hIcc_eq : Finset.Icc ℓ k = insert k (Finset.Ico ℓ k) := by
        ext b; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico, Fin.le_def, Fin.lt_def,
          Fin.ext_iff]
        have := Fin.le_def.mp hℓk; omega
      have hk_not : k ∉ Finset.Ico ℓ k := by simp
      rw [hdeg_Icc, hIcc_eq, Finset.sum_insert hk_not]
      omega
    refine ⟨fun α hα ↦ ?_, fun b ↦ ?_, fun u hu ↦ ?_⟩
    · simp only [typeASt1, Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm] at hα
      by_cases h1 : α.1.1 = ℓ
      · refine ⟨h1.symm.le, ?_⟩
        by_cases h2 : α.1.2 = k
        · exact h2.le
        · by_cases h3 : α.1.2 ∈ Finset.Ico ℓ k
          · exact (Finset.mem_Ico.mp h3).2.le
          · simp [h1, h2, h3] at hα
      · simp [h1] at hα
    · by_cases hb : ℓ ≤ b ∧ b ≤ k
      · let α_b : TypeAPosRoot n := ⟨(ℓ, b), hb.1⟩
        have hmem_b : α_b ∈ Finset.univ.filter (fun γ : TypeAPosRoot n ↦ γ.1.2 = b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [typeAColSum, Finset.sum_eq_single α_b
          (fun γ hγ hne ↦ by
            have hγb : γ.1.2 = b := (Finset.mem_filter.mp hγ).2
            have hγ1 : γ.1.1 ≠ ℓ := fun h1 ↦ hne (Subtype.ext (Prod.ext h1 hγb))
            simp [typeASt1, hγ1])
          (fun h ↦ absurd hmem_b h)]
        by_cases hbk : b = k
        · subst hbk; simp [typeASt1, α_b, hdeg_split]
        · simp [typeASt1, α_b, hbk, hb.1, lt_of_le_of_ne hb.2 hbk]
      · rw [hcol_out b hb, typeAColSum]
        refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        have hγb : γ.1.2 = b := (Finset.mem_filter.mp hγ).2
        by_cases hγ1 : γ.1.1 = ℓ
        · have hℓb : ℓ ≤ b := hγ1 ▸ (hγb ▸ γ.2)
          have hbk_ne : b ≠ k := fun heq ↦ hb ⟨hℓb, heq.le⟩
          have hnot_lt : ¬ (b < k) := fun hlt ↦ hb ⟨hℓb, hlt.le⟩
          simp [typeASt1, hγ1, hγb, hbk_ne, hnot_lt]
        · simp [typeASt1, hγ1]
    · simp only [Finset.notMem_empty, ↓reduceIte, typeARowSum]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hγu : γ.1.1 = u := (Finset.mem_filter.mp hγ).2
      simp [typeASt1, hγu, hu]
  obtain ⟨c₂, Q₂, hc₂, hmem₂, hinv₂, heq₂⟩ :=
    typeA_stage2_eval n K hℓk hs_bounds c₁ hc₁ Q₁ (hst1_eq_st2 ▸ hmem₁) hinv₁
      (List.finRange n) (List.nodup_finRange n)
  have huniv_Ioc : (List.finRange n).toFinset ∩ Finset.Ioc ℓ k = Finset.Ioc ℓ k := by ext x; simp
  rw [huniv_Ioc] at hmem₂ hinv₂
  have hst2_end : typeASt2 s ℓ k (Finset.Ioc ℓ k) = s := by
    ext α
    simp only [typeASt2, Finsupp.coe_equivFunOnFinite_symm]
    by_cases h1 : α.1.1 = ℓ
    · rw [ite_eq_left h1]
      by_cases h2 : α.1.2 ≤ k
      · rw [ite_eq_left h2,
          Finset.sum_attach (Finset.Ioc ℓ k \ Finset.Ioc ℓ k)
            (fun u ↦ if hu : u ≤ α.1.2 then s ⟨(u, α.1.2), hu⟩ else 0)]
        simp
      · rw [ite_eq_right h2]
        exact Eq.symm (by_contra fun hne ↦ h2 (hs_bounds α (Finsupp.mem_support_iff.mpr hne)).2)
    · rw [ite_eq_right h1]
      by_cases h2 : α.1.1 ∈ Finset.Ioc ℓ k ∧ α.1.2 ≤ k
      · exact ite_eq_left h2
      · rw [ite_eq_right h2]
        exact Eq.symm (by_contra fun hne ↦ by
          have hb := hs_bounds α (Finsupp.mem_support_iff.mpr hne)
          exact h2 ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hb.1 (Ne.symm h1), α.2.trans hb.2⟩,
            hb.2⟩)
  rw [hst2_end] at hmem₂
  have hP_eq : straighteningPoly D typeAStartRoot (typeADiffOps n K) s =
      c₂ • MvPolynomial.map (Nat.castRingHom K) Q₂ := by
    rw [straighteningPoly_def, typeAStartRoot, typeADiffOps, dite_eq_right hs_ne,
      dite_eq_right hs_ne, expDegree_eq_degree, List.foldr_append, heq₁, heq₂]
  have hdeg_Q₂ : ∀ t ∈ Q₂.support, t.degree = s.degree := fun t ht ↦ by
    rw [← sum_typeAColSum t, ← sum_typeAColSum s]
    exact Finset.sum_congr rfl fun b _ ↦ (hinv₂ t ht).2.1 b
  refine degRevLex_of_natPoly_dominates g.linOrder hP_eq hc₂ hmem₂ hdeg_Q₂
    fun t ht β₀ hne_β₀ hmin_β₀ ↦ ?_
  by_cases hs_β₀ : s β₀ = 0
  · omega
  · have hβ₀_p : β₀ ∈ p_can.roots := (isSupportedOn_def _ _).mp hp_supp β₀ hs_β₀
    have hrow_t : ∀ a : Fin n, typeARowSum t a = typeARowSum s a := fun a ↦ by
      by_cases haℓ : a = ℓ
      · rw [haℓ]
        have hsum_eq : ∑ u : Fin n, typeARowSum t u = ∑ u : Fin n, typeARowSum s u := by
          rw [sum_typeARowSum, sum_typeARowSum, hdeg_Q₂ t ht]
        have herase_eq : ∑ u ∈ (Finset.univ : Finset (Fin n)).erase ℓ, typeARowSum t u =
            ∑ u ∈ (Finset.univ : Finset (Fin n)).erase ℓ, typeARowSum s u :=
          Finset.sum_congr rfl fun u hu ↦ by
            have huℓ : u ≠ ℓ := (Finset.mem_erase.mp hu).1
            rw [(hinv₂ t ht).2.2 u huℓ]; split_ifs with hu_Ioc
            · rfl
            · exact (hrow_out u fun ⟨h1, h2⟩ ↦
                hu_Ioc (Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne h1 (Ne.symm huℓ), h2⟩)).symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ),
          ← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (typeARowSum s)
            (Finset.mem_univ ℓ), herase_eq] at hsum_eq
        omega
      · rw [(hinv₂ t ht).2.2 a haℓ]; split_ifs with ha_Ioc
        · rfl
        · exact (hrow_out a fun ⟨h1, h2⟩ ↦
            ha_Ioc (Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne h1 (Ne.symm haℓ), h2⟩)).symm
    let i₀ : Fin (n + 1) := β₀.1.1.castSucc
    let j₀ : Fin (n + 1) := β₀.1.2.succ
    have hij₀ : i₀ < j₀ := Fin.lt_def.mpr (Nat.lt_succ_of_le β₀.2)
    have hrect_id := upperTri_rect_sub_quadrant (typeAMatrix t) (typeAMatrix s)
      (fun _ _ ↦ typeAMatrix_eq_zero_of_le t) (fun _ _ ↦ typeAMatrix_eq_zero_of_le s)
      (fun i ↦ by rw [sum_row_typeAMatrix, sum_row_typeAMatrix]; split_ifs <;> simp [hrow_t])
      (fun j ↦ by
        rw [sum_col_typeAMatrix, sum_col_typeAMatrix]
        induction j using Fin.cases with
        | zero => simp
        | succ b => simp [(hinv₂ t ht).2.1 b]) hij₀
    have hrect_diff :
        (∑ i ∈ Finset.Icc i₀ j₀, ∑ j ∈ Finset.Icc i₀ j₀, (typeAMatrix t i j : ℤ)) -
          (∑ i ∈ Finset.Icc i₀ j₀, ∑ j ∈ Finset.Icc i₀ j₀, (typeAMatrix s i j : ℤ)) =
        (t β₀ : ℤ) - (s β₀ : ℤ) := by
      have hoff : ∀ i ∈ Finset.Icc i₀ j₀, ∀ j ∈ Finset.Icc i₀ j₀,
          (i, j) ≠ (i₀, j₀) → (typeAMatrix t i j : ℤ) - (typeAMatrix s i j : ℤ) = 0 := by
        intro i hi j hj hp_ne
        by_cases hij : i < j
        · let β : TypeAPosRoot n :=
            ⟨(⟨i.1, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩,
              ⟨j.1 - 1, by have := j.isLt; have := Fin.lt_def.mp hij; omega⟩),
             by change i.1 ≤ j.1 - 1; have := Fin.lt_def.mp hij; omega⟩
          have hle_root : typeARootLE β β₀ := (typeARootLE_def _ _).mpr
            ⟨Fin.le_def.mpr (Fin.le_def.mp (Finset.mem_Icc.mp hi).1),
              Fin.le_def.mpr (by
                have hj_le : j.1 ≤ β₀.1.2.1 + 1 := Fin.le_def.mp (Finset.mem_Icc.mp hj).2
                dsimp [β]; omega)⟩
          have hβ_ne : β ≠ β₀ := fun heq ↦ hp_ne <| by
            have h1 : i.1 = β₀.1.1.1 := congrArg (fun γ : TypeAPosRoot n ↦ γ.1.1.1) heq
            have h2 : j.1 - 1 = β₀.1.2.1 := congrArg (fun γ : TypeAPosRoot n ↦ γ.1.2.1) heq
            have hj_pos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hij)
            exact Prod.ext (Fin.ext h1) (Fin.ext (by change j.1 = β₀.1.2.1 + 1; omega))
          have htβ : t β = s β :=
            hmin_β₀ β (g.lt_of_rootLT ((typeARootLT_def _ _).mpr ⟨hle_root, hβ_ne⟩))
          simp only [typeAMatrix, dite_eq_left hij]
          change (t β : ℤ) - (s β : ℤ) = 0; omega
        · rw [typeAMatrix_eq_zero_of_le t (le_of_not_gt hij),
            typeAMatrix_eq_zero_of_le s (le_of_not_gt hij)]; simp
      rw [← Finset.sum_sub_distrib]
      have hi₀_mem : i₀ ∈ Finset.Icc i₀ j₀ := Finset.mem_Icc.mpr ⟨le_rfl, hij₀.le⟩
      have hj₀_mem : j₀ ∈ Finset.Icc i₀ j₀ := Finset.mem_Icc.mpr ⟨hij₀.le, le_rfl⟩
      rw [Finset.sum_eq_single i₀
        (fun i hi hne_i ↦ by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j hj ↦ hoff i hi j hj fun h ↦ hne_i (congrArg Prod.fst h))
        (fun h ↦ absurd hi₀_mem h), ← Finset.sum_sub_distrib,
        Finset.sum_eq_single j₀
          (fun j hj hne_j ↦ hoff i₀ hi₀_mem j hj fun h ↦ hne_j (congrArg Prod.snd h))
          (fun h ↦ absurd hj₀_mem h)]
      simp [i₀, j₀]
    have hquad_s : ∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Ioi j₀, (typeAMatrix s i j : ℤ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        have hi_lt : i < i₀ := Finset.mem_Iio.mp hi
        have hj_gt : j₀ < j := Finset.mem_Ioi.mp hj
        have hij : i < j := hi_lt.trans (hij₀.trans hj_gt)
        let γ : TypeAPosRoot n :=
          ⟨(⟨i.1, Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩,
            ⟨j.1 - 1, by have := j.isLt; have := Fin.lt_def.mp hij; omega⟩),
           by change i.1 ≤ j.1 - 1; have := Fin.lt_def.mp hij; omega⟩
        have hsγ : s γ = 0 := by_contra fun hne ↦ by
          have hγ_p : γ ∈ p_can.roots := (isSupportedOn_def _ _).mp hp_supp γ hne
          rcases chain_of_pairwise_lt p_can.strictlyIncreasing (S := p_can.roots.toFinset)
              (fun _ ↦ List.mem_toFinset.mp) γ (List.mem_toFinset.mpr hγ_p)
              β₀ (List.mem_toFinset.mpr hβ₀_p) with hle | hle
          · have h2 : j.1 - 1 ≤ β₀.1.2.1 := Fin.le_def.mp hle.2
            have hj_val : β₀.1.2.1 + 1 < j.1 := Fin.lt_def.mp hj_gt
            omega
          · have h1 : β₀.1.1.1 ≤ i.1 := Fin.le_def.mp hle.1
            have hi_val : i.1 < β₀.1.1.1 := Fin.lt_def.mp hi_lt
            omega
        simp only [typeAMatrix, dite_eq_left hij]
        change (s γ : ℤ) = 0; simp [hsγ]
    have hquad_t : 0 ≤ ∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Ioi j₀, (typeAMatrix t i j : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    omega

end TypeAStraightening

end Papers.arxiv_2401_01634
