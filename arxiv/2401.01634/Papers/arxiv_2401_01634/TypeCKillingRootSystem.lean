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

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Papers.arxiv_2401_01634.DyckPathsTypeC
public import Papers.arxiv_2401_01634.TriangularPBW
public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
public import TauCeti.Algebra.Lie.Symplectic.Coordinates
public import TauCeti.Algebra.Lie.Symplectic.Killing

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.Cartan

/-!
# Killing Root System, Simple Base, and Triangular Lie Data for $\mathfrak{sp}_{2n}$ (Type $C_n$)

Constructs the diagonal Cartan subalgebra `spDiagonalCartan n K` of the symplectic Lie algebra
`LieAlgebra.Symplectic.sp (Fin n) K` over any field `K` of characteristic zero, proves that it is a
triangularizable Cartan subalgebra, identifies the Killing root system
`IsKilling.rootSystem (spDiagonalCartan n K)` and its coroots via `RootSubgroupIndex n`, constructs
the Bourbaki simple-root base `spKillingBase n K`, establishes the bijection with `TypeCPosRoot n`,
instantiates `typeCTriangularLieData`, and computes fundamental-weight pairings on all positive
coroots.

## Main declarations

* `Papers.«arxiv-2401.01634».spDiagonalCartan`: diagonal Cartan subalgebra of `sp (Fin n) K`, with
  `IsCartanSubalgebra` and `IsTriangularizable` instances.
* `Papers.«arxiv-2401.01634».spRootEquiv`: explicit bijection from
  `TauCeti.GLSymplecticFin.RootSubgroupIndex n` to `(spDiagonalCartan n K).root`.
* `Papers.«arxiv-2401.01634».coroot_spRootEquiv`: explicit coroot formula on all symplectic roots.
* `Papers.«arxiv-2401.01634».spKillingBase`: Bourbaki simple-root base of `sp (Fin n) K`
  ($\alpha_i = \varepsilon_i - \varepsilon_{i+1}$ for $i < n - 1$,
  $\alpha_{n-1} = 2\varepsilon_{n-1}$).
* `Papers.«arxiv-2401.01634».isPos_spRootEquiv_iff`: characterization of positive roots.
* `Papers.«arxiv-2401.01634».typeCPosRootEquiv` / `typeCTriangularLieData`: adapted triangular
  root-vector data for `sp (Fin n) K`.
* `Papers.«arxiv-2401.01634».typeC_sum_fundWeight_coroot`: coroot pairings of
  $\sum_{r=0}^{n-1} m_r \omega_r$ on short and long positive roots of Type $C_n$.

## Source correspondence

* Section 2 (`\label{sec-pre}`, `\label{subsec-gb}`) of `arXiv:2401.01634v2`, verified under
  standard Lean axioms.

## Formalization notes

* Distinguishes short-root coroot pairings $H_i + H_c$ ($\alpha_{i,\overline{c}} = \varepsilon_i +
  \varepsilon_c$, $i < c$) from long-root coroot pairings $H_i$ ($\alpha_{i,\overline{i}} =
  2\varepsilon_i$), clarifying why long-end minimal violations (`isLongEnd = true`, degree
  $m_i + \dots + m_{n-1} + 1$) begin from $f_{i,\overline{i}}^{\deg \mathbf{s}} \in I_\lambda$
  rather than $f_{i,n-1}^{\deg \mathbf{s}}$ (`main.tex:164, 208`).
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module Matrix
open LieAlgebra.Symplectic
open TauCeti (posRoots)
open TauCeti.LieAlgebra.Symplectic (RootEntryIndex rootEntryEquiv rootEntryBasis)
open TauCeti.GLSymplecticFin (RootSubgroupIndex)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Part 1: Diagonal Cartan Subalgebra & Triangularizability of `sp (Fin n) K` -/

section SpCartan

/-- Diagonal Cartan subalgebra of `sp (Fin n) R`, obtained by pulling back `diagonalCartan`. -/
def spDiagonalCartan (n : ℕ) (R : Type*) [CommRing R] : LieSubalgebra R (sp (Fin n) R) :=
  (TauCeti.diagonalCartan R (Fin n ⊕ Fin n)).comap (sp (Fin n) R).incl

@[simp] theorem mem_spDiagonalCartan_iff (n : ℕ) (R : Type*) [CommRing R] (X : sp (Fin n) R) :
    X ∈ spDiagonalCartan n R ↔ X.1.IsDiag :=
  TauCeti.mem_diagonalCartan_iff_isDiag

instance instIsLieAbelianSpDiagonalCartan (n : ℕ) (R : Type*) [CommRing R] :
    IsLieAbelian (spDiagonalCartan n R) where
  trivial X Y := Subtype.ext <| Subtype.ext <| by
    simpa using TauCeti.lie_eq_zero_of_isDiag
      ((mem_spDiagonalCartan_iff n R X).mp X.2)
      ((mem_spDiagonalCartan_iff n R Y).mp Y.2)

/-- Coordinate Cartan unit
$H_i = E_{.inl i, .inl i} - E_{.inr i, .inr i} \in \mathfrak{sp}_{2n}$. -/
noncomputable def spCartanUnit (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    spDiagonalCartan n R :=
  ⟨rootEntryBasis (Fin n) R (.inl (i, i)), by
    rw [mem_spDiagonalCartan_iff, TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl]
    intro a b hab
    simp only [Matrix.sub_apply, Matrix.single_apply]
    by_cases h1 : Sum.inl i = a ∧ Sum.inl i = b
    · exact absurd (h1.1.symm.trans h1.2) hab
    · by_cases h2 : Sum.inr i = a ∧ Sum.inr i = b
      · exact absurd (h2.1.symm.trans h2.2) hab
      · simp [h1, h2]⟩

@[simp] theorem val_spCartanUnit (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    (spCartanUnit n R i).1.1 =
      Matrix.single (Sum.inl i) (Sum.inl i) 1 - Matrix.single (Sum.inr i) (Sum.inr i) 1 :=
  TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl (Fin n) R i i

/-- Coordinate linear form
$\varepsilon_i \in \mathrm{Dual}\, R\, (\mathrm{spDiagonalCartan}\, n\, R)$
reading the `(.inl i, .inl i)` entry. -/
def spEpsilon (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    Dual R (spDiagonalCartan n R) where
  toFun h := h.1.1 (Sum.inl i) (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spEpsilon_apply (n : ℕ) (R : Type*) [CommRing R] (i : Fin n)
    (h : spDiagonalCartan n R) :
    spEpsilon n R i h = h.1.1 (Sum.inl i) (Sum.inl i) :=
  id rfl

theorem val_spDiagonalCartan_inr_inr (n : ℕ) (R : Type*) [CommRing R]
    (h : spDiagonalCartan n R) (i : Fin n) :
    h.1.1 (Sum.inr i) (Sum.inr i) = -spEpsilon n R i h :=
  ((Matrix.mem_symplecticLieAlgebra_iff h.1.1).mp h.1.2).2.2 i i

@[simp] theorem spEpsilon_spCartanUnit (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    spEpsilon n R i (spCartanUnit n R j) = if i = j then 1 else 0 := by
  rw [spEpsilon_apply, val_spCartanUnit]
  simp [Matrix.single_apply, eq_comm]

/-- Over a field of characteristic zero, `spDiagonalCartan n K` is self-normalizing in
`sp (Fin n) K`. -/
theorem spDiagonalCartan_normalizer_eq_self (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (spDiagonalCartan n K).normalizer = spDiagonalCartan n K := by
  refine le_antisymm (fun X hX ↦ ?_) (spDiagonalCartan n K).le_normalizer
  rw [mem_spDiagonalCartan_iff]
  intro a b hab
  have hentry : ∀ c : Fin n,
      ((spCartanUnit n K c).1.1 a a - (spCartanUnit n K c).1.1 b b) * X.1 a b = 0 := fun c ↦ by
    have hmem := ((spDiagonalCartan n K).mem_normalizer_iff X).mp hX
      (spCartanUnit n K c) (spCartanUnit n K c).2
    have hdiag : (spCartanUnit n K c).1.1.IsDiag :=
      (mem_spDiagonalCartan_iff n K _).mp (spCartanUnit n K c).2
    have h := (mem_spDiagonalCartan_iff n K _).mp hmem hab
    change (⁅X, (spCartanUnit n K c).1⁆).1 a b = 0 at h
    rw [LieSubalgebra.coe_bracket, ← lie_skew, Matrix.neg_apply, neg_eq_zero,
      TauCeti.lie_apply_of_mem_diagonalCartan
        (TauCeti.mem_diagonalCartan_iff_isDiag.mpr hdiag)] at h
    exact h
  rcases a with i | i <;> rcases b with j | j
  · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inl h)
    refine (mul_eq_zero.mp (hentry i)).resolve_left ?_
    rw [val_spCartanUnit]
    simp [hij]
  · refine (mul_eq_zero.mp (hentry i)).resolve_left ?_
    rw [val_spCartanUnit]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.single_apply, and_self, ↓reduceIte, reduceCtorEq]
      norm_num
    · simp [hij]
  · refine (mul_eq_zero.mp (hentry i)).resolve_left ?_
    rw [val_spCartanUnit]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.single_apply, and_self, ↓reduceIte, reduceCtorEq]
      norm_num
    · simp [hij]
  · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inr h)
    refine (mul_eq_zero.mp (hentry i)).resolve_left ?_
    rw [val_spCartanUnit]
    simp [hij]

instance instIsCartanSubalgebraSpDiagonalCartan (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (spDiagonalCartan n K).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := spDiagonalCartan_normalizer_eq_self n K

instance instIsKillingSp (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsKilling K (sp (Fin n) K) :=
  have _ : HasTrivialRadical K (sp (Fin n) K) := TauCeti.hasTrivialRadical_sp K
  inferInstance

/-- Weight functional on `spDiagonalCartan n R` attached to each basis index in
`RootEntryIndex (Fin n)`. -/
def spRootEntryWeight (n : ℕ) (R : Type*) [CommRing R] :
    RootEntryIndex (Fin n) → Dual R (spDiagonalCartan n R)
  | .inl (i, j) => spEpsilon n R i - spEpsilon n R j
  | .inr (.inl p) =>
      Sym2.lift ⟨fun i j ↦ spEpsilon n R i + spEpsilon n R j, fun _ _ ↦ add_comm _ _⟩ p
  | .inr (.inr p) =>
      Sym2.lift ⟨fun i j ↦ -(spEpsilon n R i + spEpsilon n R j), fun _ _ ↦ by abel_nf⟩ p

/-- Every vector of `rootEntryBasis (Fin n) R` is an eigenvector of `spDiagonalCartan n R` of weight
`spRootEntryWeight n R p`. -/
theorem lie_spDiagonalCartan_rootEntryBasis (n : ℕ) (R : Type*) [CommRing R]
    (h : spDiagonalCartan n R) (p : RootEntryIndex (Fin n)) :
    ⁅(h : sp (Fin n) R), rootEntryBasis (Fin n) R p⁆ =
      (spRootEntryWeight n R p h) • rootEntryBasis (Fin n) R p := by
  have hd : h.1.1.IsDiag := (mem_spDiagonalCartan_iff n R _).mp h.2
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, SetLike.val_smul]
  ext a b
  rw [TauCeti.lie_apply_of_mem_diagonalCartan (TauCeti.mem_diagonalCartan_iff_isDiag.mpr hd),
    Matrix.smul_apply, smul_eq_mul]
  rcases p with ⟨i, j⟩ | (p | p)
  · rw [TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl, spRootEntryWeight,
      LinearMap.sub_apply]
    rcases a with u | u <;> rcases b with v | v
    · by_cases huv : u = i ∧ v = j
      · rcases huv with ⟨rfl, rfl⟩
        simp only [Matrix.sub_apply, Matrix.single_apply, reduceCtorEq, and_self, ↓reduceIte,
          sub_zero]
        rfl
      · have h0 : ((Matrix.single (Sum.inl i) (Sum.inl j) (1 : R) -
            Matrix.single (Sum.inr j) (Sum.inr i) 1) :
              Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (Sum.inl u) (Sum.inl v) = 0 := by
          simp only [Matrix.sub_apply, Matrix.single_apply, reduceCtorEq, false_and, ↓reduceIte,
            sub_zero, Sum.inl.injEq]
          exact ite_eq_right fun ⟨h1, h2⟩ ↦ huv ⟨h1.symm, h2.symm⟩
        rw [h0, mul_zero, mul_zero]
    · simp
    · simp
    · by_cases huv : u = j ∧ v = i
      · rcases huv with ⟨rfl, rfl⟩
        simp only [Matrix.sub_apply, Matrix.single_apply, reduceCtorEq, and_self, ↓reduceIte,
          zero_sub]
        change (h.1.1 (Sum.inr u) (Sum.inr u) - h.1.1 (Sum.inr v) (Sum.inr v)) * (-1) =
          (spEpsilon n R v h - spEpsilon n R u h) * (-1)
        rw [val_spDiagonalCartan_inr_inr n R h u, val_spDiagonalCartan_inr_inr n R h v]
        ring
      · have h0 : ((Matrix.single (Sum.inl i) (Sum.inl j) (1 : R) -
            Matrix.single (Sum.inr j) (Sum.inr i) 1) :
              Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (Sum.inr u) (Sum.inr v) = 0 := by
          simp only [Matrix.sub_apply, Matrix.single_apply, reduceCtorEq, false_and, ↓reduceIte,
            zero_sub, neg_eq_zero, Sum.inr.injEq]
          exact ite_eq_right fun ⟨h1, h2⟩ ↦ huv ⟨h1.symm, h2.symm⟩
        rw [h0, mul_zero, mul_zero]
  · induction p using Sym2.inductionOn with
    | _ i j =>
      rw [TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inl, spRootEntryWeight,
        Sym2.lift_mk, LinearMap.add_apply]
      rcases a with u | u <;> rcases b with v | v
      · simp
      · simp only [fromBlocks_apply₁₂, of_apply]
        by_cases hs : s(u, v) = s(i, j)
        · rw [ite_eq_left hs]
          change (h.1.1 (Sum.inl u) (Sum.inl u) - h.1.1 (Sum.inr v) (Sum.inr v)) * 1 =
            (spEpsilon n R i h + spEpsilon n R j h) * 1
          rw [val_spDiagonalCartan_inr_inr n R h v, ← spEpsilon_apply]
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
        · rw [ite_eq_right hs, mul_zero, mul_zero]
      · simp
      · simp
  · induction p using Sym2.inductionOn with
    | _ i j =>
      rw [TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inr_inr, spRootEntryWeight,
        Sym2.lift_mk, LinearMap.neg_apply, LinearMap.add_apply]
      rcases a with u | u <;> rcases b with v | v
      · simp
      · simp
      · simp only [fromBlocks_apply₂₁, of_apply]
        by_cases hs : s(u, v) = s(i, j)
        · rw [ite_eq_left hs]
          change (h.1.1 (Sum.inr u) (Sum.inr u) - h.1.1 (Sum.inl v) (Sum.inl v)) * 1 =
            -(spEpsilon n R i h + spEpsilon n R j h) * 1
          rw [val_spDiagonalCartan_inr_inr n R h u, ← spEpsilon_apply]
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
        · rw [ite_eq_right hs, mul_zero, mul_zero]
      · simp

instance instIsTriangularizableSpDiagonalCartan (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    IsTriangularizable K (spDiagonalCartan n K) (sp (Fin n) K) := by
  refine ⟨fun x ↦ top_unique ?_⟩
  rw [← (rootEntryBasis (Fin n) K).span_eq, Submodule.span_le]
  rintro v ⟨p, rfl⟩
  refine Submodule.mem_iSup_of_mem (spRootEntryWeight n K p x) ?_
  exact genWeightSpace_le_genWeightSpaceOf (sp (Fin n) K) x
    ⇑(spRootEntryWeight n K p) ((mem_genWeightSpace _ _ _).mpr fun y ↦ ⟨1, by
      rw [pow_one]
      change ((toEnd K (spDiagonalCartan n K) (sp (Fin n) K)) y -
        (spRootEntryWeight n K p y) • (1 : Module.End K (sp (Fin n) K)))
        (rootEntryBasis (Fin n) K p) = 0
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, toEnd_apply_apply]
      exact sub_eq_zero.mpr (lie_spDiagonalCartan_rootEntryBasis n K y p)⟩)

end SpCartan

/-! ### Part 2: Symplectic Killing Roots, Coroots, and Simple-Root Base -/

section SpRootSystem

/-- Root linear form on `spDiagonalCartan n K` attached to `r : RootSubgroupIndex n`. -/
def spRootFunctional (n : ℕ) (R : Type*) [CommRing R] (r : RootSubgroupIndex n) :
    Dual R (spDiagonalCartan n R) :=
  spRootEntryWeight n R r.rootEntryIndex

@[simp] theorem spRootFunctional_positiveLong (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    spRootFunctional n R (.positiveLong i) = spEpsilon n R i + spEpsilon n R i := by
  simp [spRootFunctional, spRootEntryWeight]

@[simp] theorem spRootFunctional_negativeLong (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    spRootFunctional n R (.negativeLong i) = -(spEpsilon n R i + spEpsilon n R i) := by
  simp [spRootFunctional, spRootEntryWeight]

@[simp] theorem spRootFunctional_difference (n : ℕ) (R : Type*) [CommRing R] {i j : Fin n}
    (hij : i ≠ j) :
    spRootFunctional n R (.difference i j hij) = spEpsilon n R i - spEpsilon n R j := by
  simp [spRootFunctional, spRootEntryWeight]

@[simp] theorem spRootFunctional_positiveSum (n : ℕ) (R : Type*) [CommRing R] {i j : Fin n}
    (hij : i < j) :
    spRootFunctional n R (.positiveSum i j hij) = spEpsilon n R i + spEpsilon n R j := by
  simp [spRootFunctional, spRootEntryWeight]

@[simp] theorem spRootFunctional_negativeSum (n : ℕ) (R : Type*) [CommRing R] {i j : Fin n}
    (hij : i < j) :
    spRootFunctional n R (.negativeSum i j hij) = -(spEpsilon n R i + spEpsilon n R j) := by
  simp [spRootFunctional, spRootEntryWeight]

/-- Standard root vector in `sp (Fin n) R` attached to `r : RootSubgroupIndex n`. -/
noncomputable def spRootVec (n : ℕ) (R : Type*) [CommRing R] (r : RootSubgroupIndex n) :
    sp (Fin n) R :=
  rootEntryBasis (Fin n) R r.rootEntryIndex

@[simp] theorem val_spRootVec (n : ℕ) (R : Type*) [CommRing R] (r : RootSubgroupIndex n) :
    (spRootVec n R r).val = r.tangentMatrix 1 :=
  RootSubgroupIndex.val_rootEntryBasis_rootEntryIndex r R

theorem spRootVec_ne_zero (n : ℕ) (K : Type*) [Field K] (r : RootSubgroupIndex n) :
    spRootVec n K r ≠ 0 :=
  (rootEntryBasis (Fin n) K).ne_zero r.rootEntryIndex

theorem spRootVec_mem_rootSpace (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) :
    spRootVec n K r ∈ rootSpace (spDiagonalCartan n K) ⇑(spRootFunctional n K r) := by
  rw [rootSpace, mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, toEnd_apply_apply]
  exact sub_eq_zero.mpr (lie_spDiagonalCartan_rootEntryBasis n K h r.rootEntryIndex)

private theorem spRootFunctional_ne_zero (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) : spRootFunctional n K r ≠ 0 := by
  intro h0
  cases r with
  | positiveLong i =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp at h
  | negativeLong i =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp at h
  | difference i j hij =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp [hij.symm] at h
  | positiveSum i j hij =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp [hij.ne'] at h
  | negativeSum i j hij =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp [hij.ne'] at h

/-- `spRootFunctional n K` is injective on `RootSubgroupIndex n` in characteristic zero. -/
theorem spRootFunctional_injective (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Function.Injective (spRootFunctional n K) := by
  intro r₁ r₂ heq
  have hsum : ∀ r : RootSubgroupIndex n,
      ∑ k : Fin n, spRootFunctional n K r (spCartanUnit n K k) =
        match r with
        | .positiveLong _ => 2
        | .negativeLong _ => -2
        | .difference _ _ _ => 0
        | .positiveSum _ _ _ => 2
        | .negativeSum _ _ _ => -2 := fun r ↦ by
    cases r with
    | positiveLong i => simp [Finset.sum_add_distrib]; ring
    | negativeLong i => simp [Finset.sum_add_distrib]; ring
    | difference i j hij => simp [Finset.sum_sub_distrib]
    | positiveSum i j hij => simp [Finset.sum_add_distrib]; ring
    | negativeSum i j hij => simp [Finset.sum_add_distrib]; ring
  have hs_eq : (∑ k : Fin n, spRootFunctional n K r₁ (spCartanUnit n K k)) =
      ∑ k : Fin n, spRootFunctional n K r₂ (spCartanUnit n K k) := by rw [heq]
  rw [hsum r₁, hsum r₂] at hs_eq
  have hev (k : Fin n) := DFunLike.congr_fun heq (spCartanUnit n K k)
  cases r₁ with
  | positiveLong i =>
    cases r₂ with
    | positiveLong i' =>
      have h := hev i
      by_cases hii' : i = i'
      · exact congrArg _ hii'
      · simp [Ne.symm hii'] at h
    | negativeLong _ => norm_num at hs_eq
    | difference _ _ _ => norm_num at hs_eq
    | positiveSum a b hab =>
      have h := hev i
      simp only [spRootFunctional_positiveLong, spRootFunctional_positiveSum,
        LinearMap.add_apply, spEpsilon_spCartanUnit, ↓reduceIte] at h
      split_ifs at h with hia hib
      · exact absurd (hia.trans hib.symm) hab.ne
      all_goals norm_num at h
    | negativeSum _ _ _ => norm_num at hs_eq
  | negativeLong i =>
    cases r₂ with
    | positiveLong _ => norm_num at hs_eq
    | negativeLong i' =>
      have h := hev i
      by_cases hii' : i = i'
      · exact congrArg _ hii'
      · simp [Ne.symm hii'] at h
    | difference _ _ _ => norm_num at hs_eq
    | positiveSum _ _ _ => norm_num at hs_eq
    | negativeSum a b hab =>
      have h := hev i
      simp only [spRootFunctional_negativeLong, spRootFunctional_negativeSum,
        LinearMap.neg_apply, LinearMap.add_apply, spEpsilon_spCartanUnit, ↓reduceIte] at h
      split_ifs at h with hia hib
      · exact absurd (hia.trans hib.symm) hab.ne
      all_goals norm_num at h
  | difference i j hij =>
    cases r₂ with
    | positiveLong _ | negativeLong _ | positiveSum _ _ _ | negativeSum _ _ _ =>
      norm_num at hs_eq
    | difference i' j' hij' =>
      have hi := hev i; have hj := hev j
      have hii' : i = i' := by
        by_contra hne
        simp only [spRootFunctional_difference, LinearMap.sub_apply, spEpsilon_spCartanUnit,
          hij.symm, Ne.symm hne, ↓reduceIte] at hi
        split_ifs at hi <;> norm_num at hi
      subst hii'
      have hjj' : j = j' := by by_contra hne; simp [hij, Ne.symm hne] at hj
      subst hjj'; rfl
  | positiveSum a b hab =>
    cases r₂ with
    | negativeLong _ | difference _ _ _ | negativeSum _ _ _ => norm_num at hs_eq
    | positiveLong i' =>
      have h := hev i'
      simp only [spRootFunctional_positiveSum, spRootFunctional_positiveLong,
        LinearMap.add_apply, spEpsilon_spCartanUnit, ↓reduceIte] at h
      split_ifs at h with ha hb
      · exact absurd (ha.trans hb.symm) hab.ne
      all_goals norm_num at h
    | positiveSum a' b' hab' =>
      have ha := hev a; have hb := hev b
      have ha_mem : a = a' ∨ a = b' := by
        by_contra hnot; push Not at hnot
        simp [hab.ne', Ne.symm hnot.1, Ne.symm hnot.2] at ha
      have hb_mem : b = a' ∨ b = b' := by
        by_contra hnot; push Not at hnot
        simp [hab.ne, Ne.symm hnot.1, Ne.symm hnot.2] at hb
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · exact absurd rfl hab.ne
      · rfl
      · exact absurd (lt_trans hab hab') (lt_irrefl _)
      · exact absurd rfl hab.ne
  | negativeSum a b hab =>
    cases r₂ with
    | positiveLong _ | difference _ _ _ | positiveSum _ _ _ => norm_num at hs_eq
    | negativeLong i' =>
      have h := hev i'
      simp only [spRootFunctional_negativeSum, spRootFunctional_negativeLong,
        LinearMap.neg_apply, LinearMap.add_apply, spEpsilon_spCartanUnit, ↓reduceIte] at h
      split_ifs at h with ha hb
      · exact absurd (ha.trans hb.symm) hab.ne
      all_goals norm_num at h
    | negativeSum a' b' hab' =>
      have ha := hev a
      have hb := hev b
      have ha_mem : a = a' ∨ a = b' := by
        by_contra hnot; push Not at hnot
        simp [hab.ne', Ne.symm hnot.1, Ne.symm hnot.2] at ha
      have hb_mem : b = a' ∨ b = b' := by
        by_contra hnot; push Not at hnot
        simp [hab.ne, Ne.symm hnot.1, Ne.symm hnot.2] at hb
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · exact absurd rfl hab.ne
      · rfl
      · exact absurd (lt_trans hab hab') (lt_irrefl _)
      · exact absurd rfl hab.ne

private noncomputable def spWeight (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) : Weight K (spDiagonalCartan n K) (sp (Fin n) K) :=
  ⟨⇑(spRootFunctional n K r), fun hbot ↦ by
    have hmem := spRootVec_mem_rootSpace n K r
    rw [rootSpace, hbot, LieSubmodule.mem_bot] at hmem
    exact spRootVec_ne_zero n K r hmem⟩

private theorem spWeight_isNonZero (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) : (spWeight n K r).IsNonZero := fun h0 ↦
  spRootFunctional_ne_zero n K r (LinearMap.ext fun h ↦ congrFun h0 h)

private theorem existsUnique_spRoot (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (α : (spDiagonalCartan n K).root) :
    ∃! r : RootSubgroupIndex n,
      ((α : Weight K (spDiagonalCartan n K) (sp (Fin n) K)) : spDiagonalCartan n K → K) =
        ⇑(spRootFunctional n K r) := by
  let H := spDiagonalCartan n K
  let L := sp (Fin n) K
  obtain ⟨v, hv_mem, hv_ne⟩ := (α : Weight K H L).exists_ne_zero
  have hne0 : (α : Weight K H L).IsNonZero := LieSubalgebra.isNonZero_coe_root α
  have hnot_all : ¬ ∀ r : RootSubgroupIndex n,
      ((α : Weight K H L) : H → K) ≠ ⇑(spRootFunctional n K r) := by
    intro hne
    let S : Set (H → K) := Set.range (fun p ↦ ⇑(spRootEntryWeight n K p))
    have hnot_mem : ((α : Weight K H L) : H → K) ∉ S := by
      rintro ⟨p, hp⟩
      by_cases hdiag : ∃ i : Fin n, p = .inl (i, i)
      · obtain ⟨i, rfl⟩ := hdiag
        apply hne0
        funext x
        simpa [spRootEntryWeight] using congrFun hp.symm x
      · push Not at hdiag
        have hrange : p ∈ Set.range (RootSubgroupIndex.rootEntryIndex (m := n)) := by
          rw [RootSubgroupIndex.range_rootEntryIndex]
          exact hdiag
        obtain ⟨r, rfl⟩ := hrange
        exact hne r hp.symm
    have hdisj : Disjoint (genWeightSpace L ((α : Weight K H L) : H → K))
        (⨆ χ ∈ S, genWeightSpace L χ) :=
      (iSupIndep_genWeightSpace K H L).disjoint_biSup hnot_mem
    have htop : (⨆ χ ∈ S, genWeightSpace L χ) = ⊤ := by
      rw [eq_top_iff]
      change (⊤ : Submodule K L) ≤
        ((⨆ χ ∈ S, genWeightSpace L χ : LieSubmodule K H L) : Submodule K L)
      rw [← (rootEntryBasis (Fin n) K).span_eq, Submodule.span_le]
      rintro x ⟨p, rfl⟩
      refine LieSubmodule.mem_iSup_of_mem (spRootEntryWeight n K p) ?_
      refine LieSubmodule.mem_iSup_of_mem ⟨p, rfl⟩ ?_
      exact (mem_genWeightSpace _ _ _).mpr fun h ↦ ⟨1, by
        rw [pow_one]
        change ((toEnd K H L) h - (spRootEntryWeight n K p h) • (1 : Module.End K L))
          (rootEntryBasis (Fin n) K p) = 0
        rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, toEnd_apply_apply]
        exact sub_eq_zero.mpr (lie_spDiagonalCartan_rootEntryBasis n K h p)⟩
    rw [htop, disjoint_top] at hdisj
    have hv_bot : v ∈ (⊥ : LieSubmodule K H L) := hdisj ▸ hv_mem
    exact hv_ne ((LieSubmodule.mem_bot (R := K) (L := H) (M := L) v).mp hv_bot)
  push Not at hnot_all
  obtain ⟨r, hr⟩ := hnot_all
  exact ⟨r, hr, fun r' hr' ↦
    spRootFunctional_injective n K (DFunLike.coe_injective (hr'.symm.trans hr))⟩

/-- Explicit bijection between `RootSubgroupIndex n` and Killing roots of `spDiagonalCartan n K`. -/
noncomputable def spRootEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    RootSubgroupIndex n ≃ (spDiagonalCartan n K).root where
  toFun r := ⟨spWeight n K r, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, spWeight_isNonZero n K r⟩⟩
  invFun α := (existsUnique_spRoot n K α).choose
  left_inv r := ((existsUnique_spRoot n K _).choose_spec.2 r rfl).symm
  right_inv α := Subtype.ext (Weight.ext (fun x ↦
    congrFun (existsUnique_spRoot n K α).choose_spec.1.symm x))

@[simp] theorem coe_spRootEquiv_apply (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) :
    ((spRootEquiv n K r : (spDiagonalCartan n K).root) : Dual K (spDiagonalCartan n K)) =
      spRootFunctional n K r := by
  ext x; rfl

/-- Opposite root index on `RootSubgroupIndex n`. -/
def spRootOpposite {n : ℕ} : RootSubgroupIndex n → RootSubgroupIndex n
  | .positiveLong i => .negativeLong i
  | .negativeLong i => .positiveLong i
  | .difference i j hij => .difference j i hij.symm
  | .positiveSum i j hij => .negativeSum i j hij
  | .negativeSum i j hij => .positiveSum i j hij

@[simp] theorem spRootOpposite_positiveLong {n : ℕ} (i : Fin n) :
    spRootOpposite (RootSubgroupIndex.positiveLong i) = .negativeLong i := id rfl

@[simp] theorem spRootOpposite_negativeLong {n : ℕ} (i : Fin n) :
    spRootOpposite (RootSubgroupIndex.negativeLong i) = .positiveLong i := id rfl

@[simp] theorem spRootOpposite_difference {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    spRootOpposite (RootSubgroupIndex.difference i j hij) = .difference j i hij.symm := id rfl

@[simp] theorem spRootOpposite_positiveSum {n : ℕ} {i j : Fin n} (hij : i < j) :
    spRootOpposite (RootSubgroupIndex.positiveSum i j hij) = .negativeSum i j hij := id rfl

@[simp] theorem spRootOpposite_negativeSum {n : ℕ} {i j : Fin n} (hij : i < j) :
    spRootOpposite (RootSubgroupIndex.negativeSum i j hij) = .positiveSum i j hij := id rfl

/-- Explicit coroot candidate in `spDiagonalCartan n R` for each `r : RootSubgroupIndex n`. -/
noncomputable def spCorootCandidate (n : ℕ) (R : Type*) [CommRing R] :
    RootSubgroupIndex n → spDiagonalCartan n R
  | .positiveLong i => spCartanUnit n R i
  | .negativeLong i => -spCartanUnit n R i
  | .difference i j _ => spCartanUnit n R i - spCartanUnit n R j
  | .positiveSum i j _ => spCartanUnit n R i + spCartanUnit n R j
  | .negativeSum i j _ => -(spCartanUnit n R i + spCartanUnit n R j)

@[simp] theorem spCorootCandidate_positiveLong (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    spCorootCandidate n R (.positiveLong i) = spCartanUnit n R i := id rfl

@[simp] theorem spCorootCandidate_difference (n : ℕ) (R : Type*) [CommRing R] {i j : Fin n}
    (hij : i ≠ j) :
    spCorootCandidate n R (.difference i j hij) = spCartanUnit n R i - spCartanUnit n R j := id rfl

@[simp] theorem spCorootCandidate_positiveSum (n : ℕ) (R : Type*) [CommRing R] {i j : Fin n}
    (hij : i < j) :
    spCorootCandidate n R (.positiveSum i j hij) = spCartanUnit n R i + spCartanUnit n R j := id rfl

/-- **Symplectic Coroot Theorem**: the Killing coroot of `spRootEquiv n K r` equals
`spCorootCandidate n K r`. -/
theorem coroot_spRootEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) :
    (IsKilling.rootSystem (spDiagonalCartan n K)).coroot (spRootEquiv n K r) =
      spCorootCandidate n K r := by
  let H := spDiagonalCartan n K
  let α : H.root := spRootEquiv n K r
  let wα : Weight K H (sp (Fin n) K) := α.1
  let h : H := spCorootCandidate n K r
  have hx : spRootVec n K r ∈ LieAlgebra.rootSpace H ⇑wα := spRootVec_mem_rootSpace n K r
  have hy : spRootVec n K (spRootOpposite r) ∈ LieAlgebra.rootSpace H (-⇑wα) := by
    have hneg : (-⇑wα : H → K) = ⇑(spRootFunctional n K (spRootOpposite r)) := by
      ext z
      change -(spRootFunctional n K r z) = spRootFunctional n K (spRootOpposite r) z
      cases r <;> simp [spRootOpposite, sub_eq_add_neg, add_comm]
    rw [hneg]
    exact spRootVec_mem_rootSpace n K (spRootOpposite r)
  have hbr : ⁅spRootVec n K r, spRootVec n K (spRootOpposite r)⁆ = (h : sp (Fin n) K) := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, val_spRootVec, val_spRootVec]
    cases r with
    | positiveLong i =>
      change ⁅(RootSubgroupIndex.positiveLong i).tangentMatrix (1 : K),
        (RootSubgroupIndex.negativeLong i).tangentMatrix 1⁆ = (spCartanUnit n K i).1.1
      simp [Matrix.lie_single_single]
    | negativeLong i =>
      change ⁅(RootSubgroupIndex.negativeLong i).tangentMatrix (1 : K),
        (RootSubgroupIndex.positiveLong i).tangentMatrix 1⁆ = -(spCartanUnit n K i).1.1
      rw [RootSubgroupIndex.tangentMatrix_negativeLong,
        RootSubgroupIndex.tangentMatrix_positiveLong, Matrix.lie_single_single]
      simp only [↓reduceIte, mul_one, val_spCartanUnit]
      abel
    | difference i j hij =>
      change ⁅(RootSubgroupIndex.difference i j hij).tangentMatrix (1 : K),
        (RootSubgroupIndex.difference j i hij.symm).tangentMatrix 1⁆ =
        (spCartanUnit n K i).1.1 - (spCartanUnit n K j).1.1
      simp only [RootSubgroupIndex.tangentMatrix_difference, sub_lie, lie_sub,
        Matrix.lie_single_single, reduceCtorEq, ↓reduceIte, mul_one, val_spCartanUnit]
      abel
    | positiveSum i j hij =>
      change ⁅(RootSubgroupIndex.positiveSum i j hij).tangentMatrix (1 : K),
        (RootSubgroupIndex.negativeSum i j hij).tangentMatrix 1⁆ =
        (spCartanUnit n K i).1.1 + (spCartanUnit n K j).1.1
      simp only [RootSubgroupIndex.tangentMatrix_positiveSum,
        RootSubgroupIndex.tangentMatrix_negativeSum, add_lie, lie_add,
        Matrix.lie_single_single, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
        hij.ne, hij.ne', mul_one, val_spCartanUnit]
      abel
    | negativeSum i j hij =>
      change ⁅(RootSubgroupIndex.negativeSum i j hij).tangentMatrix (1 : K),
        (RootSubgroupIndex.positiveSum i j hij).tangentMatrix 1⁆ =
        -((spCartanUnit n K i).1.1 + (spCartanUnit n K j).1.1)
      simp only [RootSubgroupIndex.tangentMatrix_negativeSum,
        RootSubgroupIndex.tangentMatrix_positiveSum, add_lie, lie_add,
        Matrix.lie_single_single, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
        hij.ne, hij.ne', mul_one, val_spCartanUnit]
      abel
  have hmem : h ∈ LieAlgebra.corootSpace wα := by
    rw [LieAlgebra.mem_corootSpace]
    exact Submodule.subset_span ⟨_, hx, _, hy, hbr⟩
  have hh2 : wα h = 2 := by
    change spRootFunctional n K r (spCorootCandidate n K r) = 2
    cases r with
    | positiveLong i => simp [spCorootCandidate]; norm_num
    | negativeLong i => simp [spCorootCandidate]; norm_num
    | difference i j hij =>
      simp only [spCorootCandidate, spRootFunctional_difference, map_sub, LinearMap.sub_apply,
        spEpsilon_spCartanUnit, hij, hij.symm, ↓reduceIte]
      norm_num
    | positiveSum i j hij =>
      simp only [spCorootCandidate, spRootFunctional_positiveSum, map_add, LinearMap.add_apply,
        spEpsilon_spCartanUnit, hij.ne, hij.ne', ↓reduceIte]
      norm_num
    | negativeSum i j hij =>
      simp only [spCorootCandidate, spRootFunctional_negativeSum, map_neg, map_add,
        LinearMap.neg_apply, LinearMap.add_apply, spEpsilon_spCartanUnit, hij.ne, hij.ne',
        ↓reduceIte]
      norm_num
  exact (IsKilling.eq_coroot_of_mem_corootSpace_of_two wα hmem hh2).symm

/-- Bourbaki simple root index `Fin n → RootSubgroupIndex n`: $\varepsilon_i - \varepsilon_{i+1}$
for $i < n - 1$, and $2\varepsilon_{n-1}$ at $i = n - 1$. -/
def spSimpleSubgroupIndex {n : ℕ} (i : Fin n) : RootSubgroupIndex n :=
  if hi : i.1 + 1 < n then
    .difference i ⟨i.1 + 1, hi⟩ (by simp [Fin.ext_iff])
  else
    .positiveLong i

/-- The `i`-th simple Killing root index in `(spDiagonalCartan n K).root`. -/
noncomputable def spSimpleIndex (n : ℕ) (K : Type*) [Field K] [CharZero K] (i : Fin n) :
    (spDiagonalCartan n K).root :=
  spRootEquiv n K (spSimpleSubgroupIndex i)

theorem spSimpleIndex_injective (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Function.Injective (spSimpleIndex n K) := by
  intro i j hij
  have h := (spRootEquiv n K).injective hij
  unfold spSimpleSubgroupIndex at h
  by_cases hi : i.1 + 1 < n <;> by_cases hj : j.1 + 1 < n <;>
    simp only [hi, hj, ↓reduceDIte, RootSubgroupIndex.difference.injEq,
      RootSubgroupIndex.positiveLong.injEq, reduceCtorEq] at h
  · exact h.1
  · exact h

private theorem spSimpleRoot_linearIndependent (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    LinearIndependent K (fun i : Fin n ↦
      (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K i)) := by
  let G : Fin n → spDiagonalCartan n K := fun m ↦ ∑ r ∈ Finset.Iic m, spCartanUnit n K r
  have heps : ∀ (m r : Fin n), spEpsilon n K r (G m) = if r ≤ m then 1 else 0 := fun m r ↦ by
    simp [G, map_sum]
  have hpair : ∀ (i m : Fin n),
      (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K i) (G m) =
        if i = m then (if i.1 + 1 < n then 1 else 2) else 0 := fun i m ↦ by
    rw [IsKilling.rootSystem_root_apply, spSimpleIndex, coe_spRootEquiv_apply]
    unfold spSimpleSubgroupIndex
    by_cases hi : i.1 + 1 < n
    · rw [dite_eq_left hi, ite_eq_left hi]
      by_cases him : i = m
      · subst him
        have hnot_le : ¬ ((⟨i.1 + 1, hi⟩ : Fin n) ≤ i) := by rw [Fin.le_def]; dsimp; omega
        simp [heps, hnot_le]
      · rw [ite_eq_right him]
        have hne : i.1 ≠ m.1 := Fin.val_ne_of_ne him
        simp only [spRootFunctional_difference, LinearMap.sub_apply, heps, Fin.le_def]
        by_cases hle : i.1 ≤ m.1
        · have hle2 : (⟨i.1 + 1, hi⟩ : Fin n).1 ≤ m.1 := by dsimp; omega
          simp [hle, hle2]
        · have hle2 : ¬ ((⟨i.1 + 1, hi⟩ : Fin n).1 ≤ m.1) := by dsimp; omega
          simp [hle, hle2]
    · rw [dite_eq_right hi, ite_eq_right hi]
      have hilast : i.1 = n - 1 := by have := i.isLt; omega
      by_cases him : i = m
      · subst him
        simp only [spRootFunctional_positiveLong, LinearMap.add_apply, heps, le_rfl, ↓reduceIte]
        norm_num
      · rw [ite_eq_right him]
        have hne : i.1 ≠ m.1 := Fin.val_ne_of_ne him
        have hnot : ¬ (i ≤ m) := by rw [Fin.le_def]; have := m.isLt; omega
        simp [heps, hnot]
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have heval := DFunLike.congr_fun hc (G m)
  simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.zero_apply, hpair, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at heval
  split_ifs at heval with hm
  · simpa using heval
  · exact (mul_eq_zero.mp heval).resolve_right (by norm_num)

private theorem linearIndepOn_spSimpleIndex (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    LinearIndepOn K (IsKilling.rootSystem (spDiagonalCartan n K)).root
      (Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩ :
        Set (spDiagonalCartan n K).root) := by
  classical
  rw [linearIndepOn_iff]
  intro l hl hsum
  have hl' : ∀ x : (spDiagonalCartan n K).root,
      x ∉ Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩ → l x = 0 :=
    fun x hx ↦ Finsupp.notMem_support_iff.mp fun hx' ↦ hx (hl hx')
  have hsum' : (∑ i : Fin n, l (spSimpleIndex n K i) •
      (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K i)) = 0 := by
    have hmap : l.sum (fun α a ↦ a • (IsKilling.rootSystem (spDiagonalCartan n K)).root α) =
        ∑ k ∈ Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩,
          l k • (IsKilling.rootSystem (spDiagonalCartan n K)).root k := by
      refine Finset.sum_subset (fun x hx ↦ hl (by simpa using hx)) fun x _ hx ↦ ?_
      change l x • (IsKilling.rootSystem (spDiagonalCartan n K)).root x = 0
      rw [Finsupp.notMem_support_iff.mp hx, zero_smul]
    rw [← hsum, Finsupp.linearCombination_apply, hmap, Finset.sum_map]
    rfl
  have hind := Fintype.linearIndependent_iff.mp (spSimpleRoot_linearIndependent n K)
    (fun i ↦ l (spSimpleIndex n K i)) hsum'
  ext x
  by_cases hx : x ∈ Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hind i
  · exact hl' x hx

private theorem pairwise_pairingIn_le_zero_spSimpleIndex (n : ℕ) (K : Type*) [Field K]
    [CharZero K] :
    Set.Pairwise
      ((Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩ :
        Finset (spDiagonalCartan n K).root) : Set (spDiagonalCartan n K).root)
      fun α β ↦ (IsKilling.rootSystem (spDiagonalCartan n K)).pairingIn ℤ α β ≤ 0 := by
  intro α hα β hβ hne
  rw [Finset.mem_coe, Finset.mem_map] at hα hβ
  obtain ⟨i, _, rfl⟩ := hα
  obtain ⟨j, _, rfl⟩ := hβ
  have hij : i ≠ j := fun h ↦ hne (congrArg (spSimpleIndex n K) h)
  have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  let zVal : ℤ :=
    if j.1 + 1 < n then
      if i.1 + 1 < n then
        (if i.1 = j.1 + 1 then -1 else 0) + (if i.1 + 1 = j.1 then -1 else 0)
      else
        if i.1 = j.1 + 1 then -2 else 0
    else
      if i.1 + 1 = j.1 then -1 else 0
  have hz_le : zVal ≤ 0 := by dsimp only [zVal]; split_ifs <;> omega
  suffices hpairK : (algebraMap ℤ K)
      ((IsKilling.rootSystem (spDiagonalCartan n K)).pairingIn ℤ
        (spSimpleIndex n K i) (spSimpleIndex n K j)) = (algebraMap ℤ K) zVal from
    (FaithfulSMul.algebraMap_injective ℤ K hpairK) ▸ hz_le
  rw [RootPairing.algebraMap_pairingIn, IsKilling.rootSystem_pairing_apply,
    ← IsKilling.rootSystem_coroot_apply (H := spDiagonalCartan n K),
    spSimpleIndex, spSimpleIndex, coroot_spRootEquiv]
  change spRootFunctional n K (spSimpleSubgroupIndex i)
    (spCorootCandidate n K (spSimpleSubgroupIndex j)) = (zVal : K)
  dsimp only [spSimpleSubgroupIndex, zVal]
  by_cases hj : j.1 + 1 < n <;> by_cases hi : i.1 + 1 < n <;> simp only [hj, hi, ↓reduceDIte,
    ↓reduceIte]
  · simp only [spRootFunctional_difference, spCorootCandidate, map_sub, LinearMap.sub_apply,
      spEpsilon_spCartanUnit, Fin.ext_iff]
    have h11 : ¬ (i.1 = j.1) := hij_val
    have h22 : ¬ (i.1 + 1 = j.1 + 1) := by omega
    simp only [h11, h22, ↓reduceIte]
    push_cast
    split_ifs <;> ring
  · simp only [spRootFunctional_positiveLong, spCorootCandidate, map_sub, LinearMap.add_apply,
      spEpsilon_spCartanUnit, Fin.ext_iff, hij_val, ↓reduceIte]
    push_cast
    split_ifs <;> ring
  · simp only [spRootFunctional_difference, spCorootCandidate, LinearMap.sub_apply,
      spEpsilon_spCartanUnit, Fin.ext_iff, hij_val, ↓reduceIte]
    push_cast
    split_ifs <;> ring
  · have hilast : i.1 = n - 1 := by have := i.isLt; omega
    have hjlast : j.1 = n - 1 := by have := j.isLt; omega
    exact absurd (hilast.trans hjlast.symm) hij_val

/-- Sum of simple coroots from `a` to `n - 1` equals `spCartanUnit n K a`. -/
theorem sum_Ici_spSimpleCoroot (n : ℕ) (K : Type*) [Field K] [CharZero K] (a : Fin n) :
    ∑ r ∈ Finset.Ici a,
        (IsKilling.rootSystem (spDiagonalCartan n K)).coroot (spSimpleIndex n K r) =
      spCartanUnit n K a := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hstep : ∀ d : ℕ, ∀ hd : d < n,
      ∑ r ∈ Finset.Ici (⟨n - 1 - d, by omega⟩ : Fin n),
          (IsKilling.rootSystem (spDiagonalCartan n K)).coroot (spSimpleIndex n K r) =
        spCartanUnit n K ⟨n - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      let last : Fin n := ⟨n - 1, by omega⟩
      have hIci : Finset.Ici last = {last} := by
        ext r; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, last]
        have := r.isLt; omega
      change ∑ r ∈ Finset.Ici last, _ = spCartanUnit n K last
      rw [hIci, Finset.sum_singleton, spSimpleIndex, coroot_spRootEquiv]
      have hnot : ¬ (last.1 + 1 < n) := by dsimp [last]; omega
      simp [spSimpleSubgroupIndex, hnot, spCorootCandidate]
    | succ d ih =>
      intro hd
      let cur : Fin n := ⟨n - 1 - (d + 1), by omega⟩
      let nxt : Fin n := ⟨n - 1 - d, by omega⟩
      have hcur_lt : cur.1 + 1 < n := by change (n - 1 - (d + 1)) + 1 < n; omega
      have hnxt_eq : (⟨cur.1 + 1, hcur_lt⟩ : Fin n) = nxt :=
        Fin.ext (by change (n - 1 - (d + 1)) + 1 = n - 1 - d; omega)
      have hsplit : Finset.Ici cur = insert cur (Finset.Ici nxt) := by
        ext r; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, cur, nxt]
        omega
      have hnot_mem : cur ∉ Finset.Ici nxt := by
        simp only [Finset.mem_Ici, Fin.le_def, cur, nxt]; omega
      change ∑ r ∈ Finset.Ici cur, _ = spCartanUnit n K cur
      rw [hsplit, Finset.sum_insert hnot_mem, ih (by omega), spSimpleIndex, coroot_spRootEquiv,
        spSimpleSubgroupIndex, dite_eq_left hcur_lt, spCorootCandidate, hnxt_eq, sub_add_cancel]
  have ha_eq : (⟨n - 1 - (n - 1 - a.1), by have := a.isLt; omega⟩ : Fin n) = a :=
    Fin.ext (by dsimp; have := a.isLt; omega)
  simpa only [ha_eq] using hstep (n - 1 - a.1) (by omega)

private theorem coroot_mem_span_spSimpleIndex (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (α : (spDiagonalCartan n K).root) :
    (IsKilling.rootSystem (spDiagonalCartan n K)).coroot α ∈
      Submodule.span ℤ ((IsKilling.rootSystem (spDiagonalCartan n K)).coroot ''
        (Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩)) := by
  let P := IsKilling.rootSystem (spDiagonalCartan n K)
  let s := Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩
  have hunit_mem : ∀ i : Fin n, spCartanUnit n K i ∈ Submodule.span ℤ (P.coroot '' s) := fun i ↦ by
    rw [← sum_Ici_spSimpleCoroot n K i]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.subset_span
      ⟨spSimpleIndex n K r, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩),
        rfl⟩
  obtain ⟨r, rfl⟩ := (spRootEquiv n K).surjective α
  change P.coroot (spRootEquiv n K r) ∈ Submodule.span ℤ (P.coroot '' s)
  rw [coroot_spRootEquiv]
  cases r with
  | positiveLong i => exact hunit_mem i
  | negativeLong i => exact Submodule.neg_mem _ (hunit_mem i)
  | difference i j _ => exact Submodule.sub_mem _ (hunit_mem i) (hunit_mem j)
  | positiveSum i j _ => exact Submodule.add_mem _ (hunit_mem i) (hunit_mem j)
  | negativeSum i j _ => exact Submodule.neg_mem _ (Submodule.add_mem _ (hunit_mem i) (hunit_mem j))

/-- Integer simple-root coordinate of `r : RootSubgroupIndex n` at `k : Fin n`. -/
def spRootSimpleCoord {n : ℕ} (r : RootSubgroupIndex n) (k : Fin n) : ℤ :=
  let indTail (a : Fin n) : ℤ := if a ≤ k ∧ k.1 + 1 < n then 1 else 0
  let indLast : ℤ := if k.1 = n - 1 then 1 else 0
  match r with
  | .difference i j _ => indTail i - indTail j
  | .positiveLong i => 2 * indTail i + indLast
  | .negativeLong i => -(2 * indTail i + indLast)
  | .positiveSum i j _ => indTail i + indTail j + indLast
  | .negativeSum i j _ => -(indTail i + indTail j + indLast)

private theorem sum_indTail_spSimpleRoot (n : ℕ) (K : Type*) [Field K] [CharZero K] (a : Fin n) :
    have hn : n - 1 < n := Nat.sub_lt (Nat.zero_lt_of_lt a.isLt) Nat.one_pos
    ∑ k : Fin n, (if a ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) •
        (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) =
      spEpsilon n K a - spEpsilon n K ⟨n - 1, hn⟩ := by
  intro hn
  have hstep : ∀ d : ℕ, ∀ hd : d < n,
      ∑ k : Fin n, (if (⟨n - 1 - d, by omega⟩ : Fin n) ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) •
          (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) =
        spEpsilon n K ⟨n - 1 - d, by omega⟩ - spEpsilon n K ⟨n - 1, hn⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have heq0 : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, hn⟩ := Fin.ext (Nat.sub_zero _)
      rw [heq0, sub_self]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ ((⟨n - 1, hn⟩ : Fin n) ≤ k ∧ k.1 + 1 < n) := by
        rw [Fin.le_def]; have := k.isLt; dsimp; omega
      rw [ite_eq_right hnot, zero_smul]
    | succ d ih =>
      intro hd
      let cur : Fin n := ⟨n - 1 - (d + 1), by omega⟩
      let nxt : Fin n := ⟨n - 1 - d, by omega⟩
      have hcur_lt : cur.1 + 1 < n := by change (n - 1 - (d + 1)) + 1 < n; omega
      have hnxt_eq : (⟨cur.1 + 1, hcur_lt⟩ : Fin n) = nxt :=
        Fin.ext (by change (n - 1 - (d + 1)) + 1 = n - 1 - d; omega)
      have hsplit : ∀ k : Fin n,
          (if cur ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) =
            (if k = cur then (1 : ℤ) else 0) +
              (if nxt ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) := fun k ↦ by
        by_cases hkc : k = cur
        · subst hkc
          have hnot : ¬ (nxt ≤ cur) := by simp only [Fin.le_def, cur, nxt]; omega
          simp [hcur_lt, hnot]
        · have hne : k.1 ≠ cur.1 := Fin.val_ne_of_ne hkc
          have hiff : (cur ≤ k ∧ k.1 + 1 < n) ↔ (nxt ≤ k ∧ k.1 + 1 < n) := by
            simp only [Fin.le_def]; dsimp only [cur, nxt] at hne ⊢; omega
          rw [ite_eq_right hkc, zero_add]
          exact if_congr hiff rfl rfl
      change ∑ k : Fin n, (if cur ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) •
          (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) =
        spEpsilon n K cur - spEpsilon n K ⟨n - 1, hn⟩
      have hcongr : ∑ k : Fin n, (if cur ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) •
          (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) =
        ∑ k : Fin n, ((if k = cur then (1 : ℤ) else 0) •
          (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) +
          (if nxt ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) •
            (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hsplit k, add_smul]
      rw [hcongr, Finset.sum_add_distrib, ih (by omega)]
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        IsKilling.rootSystem_root_apply, spSimpleIndex, coe_spRootEquiv_apply,
        spSimpleSubgroupIndex, dite_eq_left hcur_lt, spRootFunctional_difference, hnxt_eq]
      abel
  have ha_eq : (⟨n - 1 - (n - 1 - a.1), by have := a.isLt; omega⟩ : Fin n) = a :=
    Fin.ext (by dsimp; have := a.isLt; omega)
  simpa only [ha_eq] using hstep (n - 1 - a.1) (by omega)

/-- Expansion of any Killing root of `sp (Fin n) K` in the simple-root basis. -/
theorem sum_spRootSimpleCoord_eq_root (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) :
    ∑ k : Fin n, spRootSimpleCoord r k •
        (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) =
      (IsKilling.rootSystem (spDiagonalCartan n K)).root (spRootEquiv n K r) := by
  have hn_of : ∀ i : Fin n, n - 1 < n := fun i ↦ Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos
  have hlast : ∀ hn : n - 1 < n,
      ∑ k : Fin n, (if k.1 = n - 1 then (1 : ℤ) else 0) •
          (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) =
        spEpsilon n K ⟨n - 1, hn⟩ + spEpsilon n K ⟨n - 1, hn⟩ := fun hn ↦ by
    let last : Fin n := ⟨n - 1, hn⟩
    have hiff : ∀ k : Fin n, (k.1 = n - 1) ↔ k = last := fun k ↦
      ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    simp_rw [hiff]
    have hnot : ¬ (last.1 + 1 < n) := by dsimp [last]; omega
    simp [ite_smul, spSimpleIndex, spSimpleSubgroupIndex, hnot, last]
  rw [IsKilling.rootSystem_root_apply, coe_spRootEquiv_apply]
  cases r with
  | difference i j hij =>
    simp only [spRootSimpleCoord, sub_smul, Finset.sum_sub_distrib,
      sum_indTail_spSimpleRoot n K i, sum_indTail_spSimpleRoot n K j, spRootFunctional_difference]
    abel
  | positiveLong i =>
    have hn := hn_of i
    have hmul2 : ∀ k : Fin n,
        (2 * (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0)) •
            (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) =
          (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) •
            (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) +
          (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) •
            (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) := fun k ↦ by
      rw [← add_smul, two_mul]
    simp only [spRootSimpleCoord, add_smul, Finset.sum_add_distrib, hmul2,
      sum_indTail_spSimpleRoot n K i, hlast hn, spRootFunctional_positiveLong]
    abel
  | negativeLong i =>
    have hn := hn_of i
    have hmul2 : ∀ k : Fin n,
        (2 * (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0)) •
            (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) =
          (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) •
            (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) +
          (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) •
            (IsKilling.rootSystem (spDiagonalCartan n K)).root (spSimpleIndex n K k) := fun k ↦ by
      rw [← add_smul, two_mul]
    simp only [spRootSimpleCoord, neg_smul, Finset.sum_neg_distrib, add_smul,
      Finset.sum_add_distrib, hmul2, sum_indTail_spSimpleRoot n K i, hlast hn,
      spRootFunctional_negativeLong]
    abel
  | positiveSum i j hij =>
    have hn := hn_of i
    simp only [spRootSimpleCoord, add_smul, Finset.sum_add_distrib,
      sum_indTail_spSimpleRoot n K i, sum_indTail_spSimpleRoot n K j, hlast hn,
      spRootFunctional_positiveSum]
    abel
  | negativeSum i j hij =>
    have hn := hn_of i
    simp only [spRootSimpleCoord, neg_smul, Finset.sum_neg_distrib, add_smul,
      Finset.sum_add_distrib, sum_indTail_spSimpleRoot n K i, sum_indTail_spSimpleRoot n K j,
      hlast hn, spRootFunctional_negativeSum]
    abel

private theorem root_mem_span_spSimpleIndex (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (α : (spDiagonalCartan n K).root) :
    (IsKilling.rootSystem (spDiagonalCartan n K)).root α ∈
      Submodule.span ℤ ((IsKilling.rootSystem (spDiagonalCartan n K)).root ''
        (Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩)) := by
  let P := IsKilling.rootSystem (spDiagonalCartan n K)
  let s := Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩
  obtain ⟨r, rfl⟩ := (spRootEquiv n K).surjective α
  rw [← sum_spRootSimpleCoord_eq_root n K r]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨spSimpleIndex n K k,
      Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩), rfl⟩)

/-- **Bourbaki Simple-Root Base of `IsKilling.rootSystem (spDiagonalCartan n K)`**. -/
noncomputable def spKillingBase (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (IsKilling.rootSystem (spDiagonalCartan n K)).Base :=
  RootPairing.Base.mkOfPairwiseLEZero
    (IsKilling.rootSystem (spDiagonalCartan n K))
    (s := Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩)
    (linearIndepOn_spSimpleIndex n K)
    (pairwise_pairingIn_le_zero_spSimpleIndex n K)
    (coroot_mem_span_spSimpleIndex n K)
    (root_mem_span_spSimpleIndex n K)

@[simp] theorem support_spKillingBase (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (spKillingBase n K).support =
      Finset.univ.map ⟨spSimpleIndex n K, spSimpleIndex_injective n K⟩ := by
  rw [spKillingBase, RootPairing.Base.mkOfPairwiseLEZero_support]

/-- Predicate characterizing the positive roots inside `RootSubgroupIndex n`. -/
def IsSpPositiveSubgroup {n : ℕ} : RootSubgroupIndex n → Prop
  | .difference i j _ => i < j
  | .positiveLong _ => True
  | .negativeLong _ => False
  | .positiveSum _ _ _ => True
  | .negativeSum _ _ _ => False

@[simp] theorem isSpPositiveSubgroup_difference {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsSpPositiveSubgroup (RootSubgroupIndex.difference i j hij) ↔ i < j := Iff.rfl

@[simp] theorem isSpPositiveSubgroup_positiveLong {n : ℕ} (i : Fin n) :
    IsSpPositiveSubgroup (RootSubgroupIndex.positiveLong i) := trivial

@[simp] theorem not_isSpPositiveSubgroup_negativeLong {n : ℕ} (i : Fin n) :
    ¬ IsSpPositiveSubgroup (RootSubgroupIndex.negativeLong i) := id

@[simp] theorem isSpPositiveSubgroup_positiveSum {n : ℕ} {i j : Fin n} (hij : i < j) :
    IsSpPositiveSubgroup (RootSubgroupIndex.positiveSum i j hij) := trivial

@[simp] theorem not_isSpPositiveSubgroup_negativeSum {n : ℕ} {i j : Fin n} (hij : i < j) :
    ¬ IsSpPositiveSubgroup (RootSubgroupIndex.negativeSum i j hij) := id

/-- Height of `spRootEquiv n K r` relative to `spKillingBase n K`. -/
theorem height_spRootEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) :
    (spKillingBase n K).height (spRootEquiv n K r) = ∑ k : Fin n, spRootSimpleCoord r k := by
  classical
  let f : (spDiagonalCartan n K).root → ℤ := fun γ ↦
    if h : ∃ k : Fin n, γ = spSimpleIndex n K k then spRootSimpleCoord r h.choose else 0
  have hf_eq : ∀ k : Fin n, f (spSimpleIndex n K k) = spRootSimpleCoord r k := fun k ↦ by
    have hex : ∃ k' : Fin n, spSimpleIndex n K k = spSimpleIndex n K k' := ⟨k, rfl⟩
    simp only [f, dite_eq_left hex]
    exact congrArg (spRootSimpleCoord r) (spSimpleIndex_injective n K hex.choose_spec.symm)
  have hp_sum : (IsKilling.rootSystem (spDiagonalCartan n K)).root (spRootEquiv n K r) =
      ∑ γ ∈ (spKillingBase n K).support,
        f γ • (IsKilling.rootSystem (spDiagonalCartan n K)).root γ := by
    rw [← sum_spRootSimpleCoord_eq_root n K r, support_spKillingBase, Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Function.Embedding.coeFn_mk, hf_eq]
  rw [RootPairing.Base.height_eq_sum hp_sum, support_spKillingBase, Finset.sum_map]
  exact Finset.sum_congr rfl fun k _ ↦ hf_eq k

/-- **Positivity Characterization for Symplectic Roots**: `spRootEquiv n K r` is positive with
respect to `spKillingBase n K` if and only if `IsSpPositiveSubgroup r` holds. -/
@[simp] theorem isPos_spRootEquiv_iff (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) :
    (spKillingBase n K).IsPos (spRootEquiv n K r) ↔ IsSpPositiveSubgroup r := by
  rw [RootPairing.Base.isPos_iff, height_spRootEquiv]
  have htail_nonneg : ∀ a k : Fin n, 0 ≤ (if a ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) :=
    fun _ _ ↦ by split_ifs <;> omega
  have hlast_sum : ∀ i : Fin n,
      ∑ k : Fin n, (if k.1 = n - 1 then (1 : ℤ) else 0) = 1 := fun i ↦ by
    let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩
    have hiff : ∀ k : Fin n, (k.1 = n - 1) ↔ k = last := fun k ↦
      ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    simp [hiff]
  cases r with
  | difference i j hij =>
    simp only [IsSpPositiveSubgroup, spRootSimpleCoord, Finset.sum_sub_distrib]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hge : ∀ k : Fin n,
          (if j ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) ≤
            (if i ≤ k ∧ k.1 + 1 < n then 1 else 0) := fun k ↦ by
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd ⟨hlt.le.trans h1.1, h1.2⟩ h2
        · omega
        · exact le_rfl
      have hstr : (if j ≤ i ∧ i.1 + 1 < n then (1 : ℤ) else 0) <
          (if i ≤ i ∧ i.1 + 1 < n then 1 else 0) := by
        have hi_lt : i.1 + 1 < n := Nat.lt_of_le_of_lt (Fin.lt_def.mp hlt) j.isLt
        have hnot : ¬ (j ≤ i) := not_le_of_gt hlt
        simp [hi_lt, hnot]
      have hsum_lt := Finset.sum_lt_sum
        (f := fun k : Fin n ↦ if j ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0)
        (g := fun k : Fin n ↦ if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0)
        (fun k _ ↦ hge k) ⟨i, Finset.mem_univ i, hstr⟩
      exact ⟨fun _ ↦ hlt, fun _ ↦ sub_pos.mpr hsum_lt⟩
    · have hge : ∀ k : Fin n,
          (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) ≤
            (if j ≤ k ∧ k.1 + 1 < n then 1 else 0) := fun k ↦ by
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd ⟨hgt.le.trans h1.1, h1.2⟩ h2
        · omega
        · exact le_rfl
      have hle_sum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hge k
      exact ⟨fun hpos ↦ absurd hpos (by omega), fun hlt ↦ absurd (lt_trans hlt hgt) (lt_irrefl _)⟩
  | positiveLong i =>
    simp only [IsSpPositiveSubgroup, iff_true, spRootSimpleCoord, Finset.sum_add_distrib,
      hlast_sum i]
    have hnn : 0 ≤ ∑ k : Fin n, 2 * (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) :=
      Finset.sum_nonneg fun k _ ↦ by have := htail_nonneg i k; omega
    omega
  | negativeLong i =>
    simp only [IsSpPositiveSubgroup, iff_false, spRootSimpleCoord, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, hlast_sum i]
    have hnn : 0 ≤ ∑ k : Fin n, 2 * (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) :=
      Finset.sum_nonneg fun k _ ↦ by have := htail_nonneg i k; omega
    omega
  | positiveSum i j hij =>
    simp only [IsSpPositiveSubgroup, iff_true, spRootSimpleCoord, Finset.sum_add_distrib,
      hlast_sum i]
    have h1 : 0 ≤ ∑ k : Fin n, (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) :=
      Finset.sum_nonneg fun k _ ↦ htail_nonneg i k
    have h2 : 0 ≤ ∑ k : Fin n, (if j ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) :=
      Finset.sum_nonneg fun k _ ↦ htail_nonneg j k
    omega
  | negativeSum i j hij =>
    simp only [IsSpPositiveSubgroup, iff_false, spRootSimpleCoord, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, hlast_sum i]
    have h1 : 0 ≤ ∑ k : Fin n, (if i ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) :=
      Finset.sum_nonneg fun k _ ↦ htail_nonneg i k
    have h2 : 0 ≤ ∑ k : Fin n, (if j ≤ k ∧ k.1 + 1 < n then (1 : ℤ) else 0) :=
      Finset.sum_nonneg fun k _ ↦ htail_nonneg j k
    omega

end SpRootSystem

/-! ### Part 3: Bijection with `TypeCPosRoot n` & `typeCTriangularLieData` -/

section TypeCTriangular

/-- Maps `α : TypeCPosRoot n` to its positive `RootSubgroupIndex n`. -/
def typeCToSubgroup {n : ℕ} (α : TypeCPosRoot n) : RootSubgroupIndex n :=
  if hb : α.1.2.1 < n - 1 then
    .difference α.1.1 ⟨α.1.2.1 + 1, by omega⟩ (by
      intro h
      have h1 := Fin.ext_iff.mp h
      have h2 := Fin.le_def.mp α.2.1
      simp only [typeCLeftEnd_val] at h2
      dsimp at h1
      omega)
  else if hlong : α.1.2.1 = 2 * n - 2 - α.1.1.1 then
    .positiveLong α.1.1
  else
    .positiveSum α.1.1
      ⟨2 * n - 2 - α.1.2.1, by have := α.1.1.isLt; have := α.1.2.isLt; omega⟩
      (by
        have hle := Fin.le_def.mp α.2.2
        simp only [Fin.lt_def, typeCRightEnd_val] at *; omega)

theorem typeCToSubgroup_def {n : ℕ} (α : TypeCPosRoot n) :
    typeCToSubgroup α =
      if hb : α.1.2.1 < n - 1 then
        .difference α.1.1 ⟨α.1.2.1 + 1, by omega⟩ (by
          intro h
          have h1 := Fin.ext_iff.mp h
          have h2 := Fin.le_def.mp α.2.1
          simp only [typeCLeftEnd_val] at h2
          dsimp at h1
          omega)
      else if hlong : α.1.2.1 = 2 * n - 2 - α.1.1.1 then
        .positiveLong α.1.1
      else
        .positiveSum α.1.1
          ⟨2 * n - 2 - α.1.2.1, by have := α.1.1.isLt; have := α.1.2.isLt; omega⟩
          (by
            have hle := Fin.le_def.mp α.2.2
            simp only [Fin.lt_def, typeCRightEnd_val] at *; omega) := by
  unfold typeCToSubgroup
  split_ifs <;> rfl

theorem isSpPositiveSubgroup_typeCToSubgroup {n : ℕ} (α : TypeCPosRoot n) :
    IsSpPositiveSubgroup (typeCToSubgroup α) := by
  unfold typeCToSubgroup
  split_ifs with hb hlong
  · simp only [IsSpPositiveSubgroup, Fin.lt_def]
    have := Fin.le_def.mp α.2.1; simp only [typeCLeftEnd_val] at this; omega
  · trivial
  · trivial

/-- Maps any positive `r : RootSubgroupIndex n` back to `TypeCPosRoot n`. -/
def subgroupToTypeC {n : ℕ} (r : RootSubgroupIndex n) (hr : IsSpPositiveSubgroup r) :
    TypeCPosRoot n :=
  match r with
  | .difference i j _ =>
      have hij : i < j := hr
      ⟨(i, ⟨j.1 - 1, by have := j.isLt; have := Fin.lt_def.mp hij; omega⟩),
       ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; have := Fin.lt_def.mp hij; omega,
        by simp only [Fin.le_def, typeCRightEnd_val]; have := i.isLt; have := j.isLt; omega⟩⟩
  | .positiveLong i => typeCHighestSubRoot i
  | .positiveSum i j hij =>
      ⟨(i, typeCRightEnd j),
       ⟨typeCLeftEnd_le_typeCRightEnd i j, (typeCRightEnd_le_iff j i).mpr hij.le⟩⟩
  | .negativeLong _ => False.elim hr
  | .negativeSum _ _ _ => False.elim hr

private theorem subgroupToTypeC_congr {n : ℕ} {r₁ r₂ : RootSubgroupIndex n} (h : r₁ = r₂)
    (hr₁ : IsSpPositiveSubgroup r₁) (hr₂ : IsSpPositiveSubgroup r₂) :
    subgroupToTypeC r₁ hr₁ = subgroupToTypeC r₂ hr₂ := by
  subst h; rfl

theorem subgroupToTypeC_typeCToSubgroup {n : ℕ} (α : TypeCPosRoot n) :
    subgroupToTypeC (typeCToSubgroup α) (isSpPositiveSubgroup_typeCToSubgroup α) = α := by
  unfold typeCToSubgroup
  split_ifs with hb hlong
  · apply Subtype.ext; apply Prod.ext
    · rfl
    · exact Fin.ext (Nat.add_sub_cancel α.1.2.1 1)
  · simp only [subgroupToTypeC]
    apply Subtype.ext; apply Prod.ext
    · exact typeCHighestSubRoot_fst _
    · rw [typeCHighestSubRoot_snd]
      exact Fin.ext (by rw [typeCRightEnd_val]; exact hlong.symm)
  · apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Fin.ext
      simp only [subgroupToTypeC, typeCRightEnd_val]
      have := α.1.2.isLt; omega

theorem typeCToSubgroup_subgroupToTypeC {n : ℕ} (r : RootSubgroupIndex n)
    (hr : IsSpPositiveSubgroup r) :
    typeCToSubgroup (subgroupToTypeC r hr) = r := by
  cases r with
  | difference i j hij =>
    have hlt : i < j := hr
    have hb : j.1 - 1 < n - 1 := by have := j.isLt; have := Fin.lt_def.mp hlt; omega
    dsimp only [subgroupToTypeC, typeCToSubgroup]
    rw [dite_eq_left hb]
    congr 1
    exact Fin.ext (by dsimp; have := Fin.lt_def.mp hlt; omega)
  | positiveLong i =>
    have hnb : ¬ ((typeCRightEnd i).1 < n - 1) := by
      simp only [typeCRightEnd_val]; have := i.isLt; omega
    rw [subgroupToTypeC, typeCHighestSubRoot_def, typeCToSubgroup, dite_eq_right hnb,
      dite_eq_left (by simp)]
  | positiveSum i j hij =>
    have hnb : ¬ ((typeCRightEnd j).1 < n - 1) := by
      simp only [typeCRightEnd_val]; have := j.isLt; omega
    have hnlong : (typeCRightEnd j).1 ≠ 2 * n - 2 - i.1 := by
      simp only [typeCRightEnd_val]
      have := Fin.lt_def.mp hij; have := j.isLt; omega
    dsimp only [subgroupToTypeC, typeCToSubgroup]
    rw [dite_eq_right hnb, dite_eq_right hnlong]
    congr 1
    exact Fin.ext (by simp only [typeCRightEnd_val]; have := j.isLt; omega)
  | negativeLong _ => exact False.elim hr
  | negativeSum _ _ _ => exact False.elim hr

/-- Bijection between `TypeCPosRoot n` and positive Killing roots of `sp (Fin n) K`. -/
noncomputable def typeCPosRootEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    TypeCPosRoot n ≃
      posRoots (IsKilling.rootSystem (spDiagonalCartan n K)) (spKillingBase n K) where
  toFun α := ⟨spRootEquiv n K (typeCToSubgroup α), by
    rw [TauCeti.mem_posRoots, isPos_spRootEquiv_iff]
    exact isSpPositiveSubgroup_typeCToSubgroup α⟩
  invFun γ :=
    let r := (spRootEquiv n K).symm γ.1
    have hr : IsSpPositiveSubgroup r := by
      have hpos := (TauCeti.mem_posRoots _ _ γ.1).mp γ.2
      rwa [← (spRootEquiv n K).apply_symm_apply γ.1, isPos_spRootEquiv_iff] at hpos
    subgroupToTypeC r hr
  left_inv α := (subgroupToTypeC_congr ((spRootEquiv n K).symm_apply_apply _) _ _).trans
    (subgroupToTypeC_typeCToSubgroup α)
  right_inv γ := Subtype.ext ((congrArg (spRootEquiv n K)
    (typeCToSubgroup_subgroupToTypeC _ _)).trans ((spRootEquiv n K).apply_symm_apply γ.1))

/-- Bijection between `Fin n` and `(spKillingBase n K).support`. -/
noncomputable def typeCSimpleEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Fin n ≃ (spKillingBase n K).support :=
  Equiv.ofBijective
    (fun i : Fin n ↦ ⟨spSimpleIndex n K i, by
      rw [support_spKillingBase]
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h ↦ spSimpleIndex_injective n K (congrArg Subtype.val h),
     fun ⟨γ, hγ⟩ ↦ by
       rw [support_spKillingBase, Finset.mem_map] at hγ
       obtain ⟨i, _, rfl⟩ := hγ
       exact ⟨i, rfl⟩⟩

/-- Raising root vector $e_\alpha \in \mathfrak{sp}_{2n}(R)$ for `α : TypeCPosRoot n`. -/
noncomputable def typeCRootVecE (n : ℕ) (R : Type*) [CommRing R] (α : TypeCPosRoot n) :
    sp (Fin n) R :=
  spRootVec n R (typeCToSubgroup α)

@[simp] theorem typeCRootVecE_def (n : ℕ) (R : Type*) [CommRing R] (α : TypeCPosRoot n) :
    typeCRootVecE n R α = spRootVec n R (typeCToSubgroup α) := id rfl

/-- Lowering root vector $f_\alpha \in \mathfrak{sp}_{2n}(R)$ for `α : TypeCPosRoot n`. -/
noncomputable def typeCRootVecF (n : ℕ) (R : Type*) [CommRing R] (α : TypeCPosRoot n) :
    sp (Fin n) R :=
  spRootVec n R (spRootOpposite (typeCToSubgroup α))

@[simp] theorem typeCRootVecF_def (n : ℕ) (R : Type*) [CommRing R] (α : TypeCPosRoot n) :
    typeCRootVecF n R α = spRootVec n R (spRootOpposite (typeCToSubgroup α)) := id rfl

/-- Adapted `TriangularLieData` for $\mathfrak{sp}_{2n}(K)$ with diagonal Cartan subalgebra and
Bourbaki base. -/
noncomputable def typeCTriangularLieData (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    TriangularLieData K (sp (Fin n) K) (spDiagonalCartan n K) (spKillingBase n K)
      (TypeCPosRoot n) n where
  posRootEquiv := typeCPosRootEquiv n K
  simpleEquiv := typeCSimpleEquiv n K
  rootVecE := typeCRootVecE n K
  rootVecF := typeCRootVecF n K
  rootVecE_mem α := spRootVec_mem_rootSpace n K (typeCToSubgroup α)
  rootVecE_ne_zero α := spRootVec_ne_zero n K (typeCToSubgroup α)
  rootVecF_mem α := by
    have hneg : (-(((typeCPosRootEquiv n K α : (spDiagonalCartan n K).root) :
        Weight K (spDiagonalCartan n K) (sp (Fin n) K)) : spDiagonalCartan n K → K)) =
        ⇑(spRootFunctional n K (spRootOpposite (typeCToSubgroup α))) := by
      ext z
      change -(spRootFunctional n K (typeCToSubgroup α) z) = _
      cases typeCToSubgroup α <;> simp [spRootOpposite, sub_eq_add_neg, add_comm]
    rw [hneg]
    exact spRootVec_mem_rootSpace n K (spRootOpposite (typeCToSubgroup α))
  rootVecF_ne_zero α := spRootVec_ne_zero n K (spRootOpposite (typeCToSubgroup α))

@[simp] theorem typeCTriangularLieData_rootVecE (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (α : TypeCPosRoot n) :
    (typeCTriangularLieData n K).rootVecE α = typeCRootVecE n K α := id rfl

@[simp] theorem typeCTriangularLieData_rootVecF (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (α : TypeCPosRoot n) :
    (typeCTriangularLieData n K).rootVecF α = typeCRootVecF n K α := id rfl

@[simp] theorem typeCTriangularLieData_posRootEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (typeCTriangularLieData n K).posRootEquiv = typeCPosRootEquiv n K := id rfl

@[simp] theorem typeCTriangularLieData_simpleEquiv (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    (typeCTriangularLieData n K).simpleEquiv = typeCSimpleEquiv n K := id rfl

@[simp] theorem coe_typeCPosRootEquiv_apply (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (α : TypeCPosRoot n) :
    (typeCPosRootEquiv n K α : (spDiagonalCartan n K).root) =
      spRootEquiv n K (typeCToSubgroup α) := id rfl

theorem typeCSimpleCoroot_eq (n : ℕ) (K : Type*) [Field K] [CharZero K] (i : Fin n) :
    (typeCTriangularLieData n K).simpleCoroot i =
      if hi : i.1 + 1 < n then
        spCartanUnit n K i - spCartanUnit n K ⟨i.1 + 1, hi⟩
      else spCartanUnit n K i := by
  have heq : ((typeCTriangularLieData n K).simpleEquiv i : (spDiagonalCartan n K).root) =
      spRootEquiv n K (spSimpleSubgroupIndex i) := rfl
  rw [(typeCTriangularLieData n K).simpleCoroot_def, heq, coroot_spRootEquiv]
  unfold spSimpleSubgroupIndex
  split_ifs with hi <;> rfl

private theorem difference_congr {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    RootSubgroupIndex.difference a₁ b₁ h₁ = .difference a₂ b₂ h₂ := by
  subst ha; subst hb; rfl

theorem typeCPosRootEquiv_simple (n : ℕ) (K : Type*) [Field K] [CharZero K] (i : Fin n) :
    ((typeCTriangularLieData n K).posRootEquiv (typeCSimpleRoot i) :
      (spDiagonalCartan n K).root) =
    ((typeCTriangularLieData n K).simpleEquiv i : (spDiagonalCartan n K).root) := by
  change spRootEquiv n K (typeCToSubgroup (typeCSimpleRoot i)) = spSimpleIndex n K i
  rw [spSimpleIndex]
  congr 1
  unfold typeCToSubgroup spSimpleSubgroupIndex
  by_cases hi : i.1 + 1 < n
  · have hb : (typeCSimpleRoot i).1.2.1 < n - 1 := by simp; omega
    rw [dite_eq_left hb, dite_eq_left hi]
    exact difference_congr (typeCSimpleRoot_fst i) (Fin.ext (by simp)) _ _
  · have hnb : ¬ ((typeCSimpleRoot i).1.2.1 < n - 1) := by simp; omega
    have hlong : (typeCSimpleRoot i).1.2.1 = 2 * n - 2 - (typeCSimpleRoot i).1.1.1 := by
      have := i.isLt; simp; omega
    rw [dite_eq_right hnb, dite_eq_left hlong, dite_eq_right hi]
    exact congrArg RootSubgroupIndex.positiveLong (typeCSimpleRoot_fst i)

theorem spCartanUnit_eq_sum_simpleCoroot (n : ℕ) (K : Type*) [Field K] [CharZero K] (a : Fin n) :
    spCartanUnit n K a = ∑ r ∈ Finset.Ici a, (typeCTriangularLieData n K).simpleCoroot r := by
  rw [← sum_Ici_spSimpleCoroot n K a]
  exact Finset.sum_congr rfl fun r _ ↦ ((typeCTriangularLieData n K).simpleCoroot_def r).symm

/-- Evaluates $\sum_{r=0}^{n-1} m_r \omega_r$ on `spCartanUnit n K a`, giving
$\sum_{r \ge a} m_r$. -/
theorem sum_fundWeight_spCartanUnit (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (m : Fin n → ℕ) (a : Fin n) :
    let D := typeCTriangularLieData n K
    (∑ r : Fin n, (m r : K) • D.fundWeight r) (spCartanUnit n K a) =
      ((∑ r ∈ Finset.Ici a, m r : ℕ) : K) := by
  intro D
  dsimp only [D]
  rw [spCartanUnit_eq_sum_simpleCoroot n K a, map_sum]
  simp only [(typeCTriangularLieData n K).sum_fundWeight_apply_simpleCoroot, Nat.cast_sum]

/-- Evaluates $\sum_{r=0}^{n-1} m_r \omega_r$ on the coroot of any `α : TypeCPosRoot n`:
* For $b' < n - 1$ ($\varepsilon_a - \varepsilon_{b'+1}$): $\sum_{r=a}^{b'} m_r$.
* For $b' = \overline{a}$ ($2\varepsilon_a$): $\sum_{r=a}^{n-1} m_r$.
* For $n - 1 \le b' < \overline{a}$ ($\varepsilon_a + \varepsilon_c$, $c = 2n - 2 - b'$):
  $\sum_{r=a}^{n-1} m_r + \sum_{r=c}^{n-1} m_r$. -/
theorem typeC_sum_fundWeight_coroot (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (m : Fin n → ℕ) (α : TypeCPosRoot n) :
    let D := typeCTriangularLieData n K
    (∑ r : Fin n, (m r : K) • D.fundWeight r)
      ((IsKilling.rootSystem (spDiagonalCartan n K)).coroot
        (D.posRootEquiv α : (spDiagonalCartan n K).root)) =
      if hb : α.1.2.1 < n - 1 then
        (typeCDyckBound m α.1.1 ⟨α.1.2.1, by omega⟩ false : K)
      else if α.1.2.1 = 2 * n - 2 - α.1.1.1 then
        (typeCDyckBound m α.1.1 α.1.1 true : K)
      else
        ((∑ r ∈ Finset.Ici α.1.1, m r : ℕ) : K) +
          ((∑ r ∈ Finset.Ici (⟨2 * n - 2 - α.1.2.1,
            by have := α.1.1.isLt; have := α.1.2.isLt; omega⟩ : Fin n), m r : ℕ) : K) := by
  intro D
  change (∑ r : Fin n, (m r : K) • D.fundWeight r)
    ((IsKilling.rootSystem (spDiagonalCartan n K)).coroot
      (spRootEquiv n K (typeCToSubgroup α))) = _
  rw [coroot_spRootEquiv]
  unfold typeCToSubgroup
  split_ifs with hb hlong
  · rw [spCorootCandidate, map_sub, sum_fundWeight_spCartanUnit, sum_fundWeight_spCartanUnit,
      typeCDyckBound_def, ite_eq_right Bool.false_ne_true]
    let bFin : Fin n := ⟨α.1.2.1, by omega⟩
    let bSucc : Fin n := ⟨α.1.2.1 + 1, by omega⟩
    have hsub : Finset.Ici bSucc ⊆ Finset.Ici α.1.1 := fun r hr ↦ by
      simp only [Finset.mem_Ici, Fin.le_def, bSucc] at hr ⊢
      have := Fin.le_def.mp α.2.1; simp only [typeCLeftEnd_val] at this; omega
    have hsdiff : Finset.Ici α.1.1 \ Finset.Ici bSucc = Finset.Icc α.1.1 bFin := by
      ext r; simp only [Finset.mem_sdiff, Finset.mem_Ici, Finset.mem_Icc, Fin.le_def, bFin, bSucc]
      omega
    have hsum := Finset.sum_sdiff hsub (f := m)
    rw [hsdiff] at hsum
    have hsumK : ((∑ r ∈ Finset.Icc α.1.1 bFin, m r : ℕ) : K) +
        ((∑ r ∈ Finset.Ici bSucc, m r : ℕ) : K) =
        ((∑ r ∈ Finset.Ici α.1.1, m r : ℕ) : K) := by exact_mod_cast hsum
    exact (eq_sub_of_add_eq hsumK).symm
  · rw [spCorootCandidate, sum_fundWeight_spCartanUnit, typeCDyckBound_def, ite_eq_left rfl]
  · rw [spCorootCandidate, map_add, sum_fundWeight_spCartanUnit, sum_fundWeight_spCartanUnit]

end TypeCTriangular

end Papers.arxiv_2401_01634
