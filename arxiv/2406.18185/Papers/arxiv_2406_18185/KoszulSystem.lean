module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schenzel, "A note on Deligne's
   formula", arXiv:2406.18185, https://arxiv.org/abs/2406.18185, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107754. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Basic
public import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Homotopy
public import Mathlib.Algebra.Colimit.Module
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.ProZero
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.RingTheory.KoszulComplex.Basic
public import TauCeti.RingTheory.KoszulComplex.Basis

/-!
# Power Sequences, Koszul Homology Towers, and Koszul Co-Complex Systems

This module formalizes Section 2 ((A) and the Koszul co-complex system of
(B)) of Peter Schenzel, *A note on Deligne's formula* (`arXiv:2406.18185`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18185.powSeq`, `Papers.arxiv_2406_18185.powTransitionLinearMap`,
  `Papers.arxiv_2406_18185.linearCombination_powSeq_comp_powTransition`: power sequences `x^(n)`
  and diagonal transition maps on `Fin k → R`.
* `Papers.arxiv_2406_18185.koszulModuleTransition`,
  `Papers.arxiv_2406_18185.koszulRingTransition`: chain maps `K_•(x^(m); M) ⟶ K_•(x^(n); M)` and
  `K_•(x^(m)) ⟶ K_•(x^(n))` for `n ≤ m`.
* `Papers.arxiv_2406_18185.koszulHomologyTower`,
  `Papers.arxiv_2406_18185.koszulHomologyTowerZero`,
  `Papers.arxiv_2406_18185.koszulRingHomologyTower`,
  `Papers.arxiv_2406_18185.koszulHomologyTowerMap`,
  `Papers.arxiv_2406_18185.koszulHomologyTowerUnitIso`,
  `Papers.arxiv_2406_18185.koszulHomologyTower_isProZero_iff`,
  `Papers.arxiv_2406_18185.koszulHomologyTower_isProZero_iff_zero`: the Koszul homology inverse
  systems `{H_i(x^(n); M)}_{n ≥ 1}` and `{H_i(x^(n); M)}_{n ≥ 0}` and their pro-zero equivalence.
* `Papers.arxiv_2406_18185.koszulCocomplex`, `Papers.arxiv_2406_18185.koszulCohomology`,
  `Papers.arxiv_2406_18185.koszulCocomplexMap`,
  `Papers.arxiv_2406_18185.koszulCocomplexDiagram`,
  `Papers.arxiv_2406_18185.koszulCohomologyDiagram`,
  `Papers.arxiv_2406_18185.koszulCohomologyDirectLimit`,
  `Papers.arxiv_2406_18185.koszulCohomologyDirectLimitOf`: the Koszul co-complexes
  `K^•(x^(n); M)`, their directed system for `n ≥ 1`, and the direct limit
  `\varinjlim_{n ≥ 1} H^i(x^(n); M)`.

## Source correspondence

In `arx-del.tex` (`arXiv:2406.18185`):

* Section 2 standing notation (lines 247–251) and (A) (lines 254–261): `powSeq`,
  `koszulModuleTransition`, `koszulRingTransition`, `koszulHomologyTower`,
  `koszulHomologyTowerZero`, `koszulRingHomologyTower`, `koszulHomologyTower_isProZero_iff`,
  `koszulHomologyTower_isProZero_iff_zero`.
* (B) (lines 262–263): `koszulCocomplex`, `koszulCohomology`, `koszulCocomplexMap`,
  `koszulCocomplexDiagram`, `koszulCohomologyDiagram`, `koszulCohomologyDirectLimit`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_18185

open CategoryTheory Opposite Limits PaperLib TauCeti TensorProduct

universe u v

section PowerSequence

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The `n`-th power sequence `x^(n) = (x_1^n, …, x_k^n)` of a finite tuple `x : Fin k → R`. -/
def powSeq (x : Fin k → R) (n : ℕ) : Fin k → R :=
  fun j ↦ x j ^ n

/-- Definitional expansion of `powSeq`. -/
theorem powSeq_def (x : Fin k → R) (n : ℕ) : powSeq x n = fun j ↦ x j ^ n := by
  rfl

@[simp]
theorem powSeq_apply (x : Fin k → R) (n : ℕ) (j : Fin k) : powSeq x n j = x j ^ n := by
  rfl

@[simp]
theorem powSeq_zero (x : Fin k → R) : powSeq x 0 = fun _ ↦ 1 := by
  ext j
  simp [powSeq_apply]

@[simp]
theorem powSeq_one (x : Fin k → R) : powSeq x 1 = x := by
  ext j
  simp [powSeq_apply]

/-- The diagonal `R`-linear transition map on `Fin k → R` multiplying coordinate `j` by
`x j ^ (m - n)` for `n ≤ m`. -/
def powTransitionLinearMap (x : Fin k → R) {n m : ℕ} (_h : n ≤ m) :
    (Fin k → R) →ₗ[R] (Fin k → R) where
  toFun v j := x j ^ (m - n) * v j
  map_add' u v := by
    ext j
    simp [mul_add]
  map_smul' r v := by
    ext j
    simp [mul_left_comm]

/-- Definitional expansion of `powTransitionLinearMap`. -/
theorem powTransitionLinearMap_def (x : Fin k → R) {n m : ℕ} (h : n ≤ m) (v : Fin k → R) :
    powTransitionLinearMap x h v = fun j ↦ x j ^ (m - n) * v j := by
  rfl

@[simp]
theorem powTransitionLinearMap_apply (x : Fin k → R) {n m : ℕ} (h : n ≤ m)
    (v : Fin k → R) (j : Fin k) :
    powTransitionLinearMap x h v j = x j ^ (m - n) * v j := by
  rfl

@[simp]
theorem powTransitionLinearMap_refl (x : Fin k → R) (n : ℕ) :
    powTransitionLinearMap x (le_refl n) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext j
  simp

@[simp]
theorem powTransitionLinearMap_comp (x : Fin k → R) {n p m : ℕ} (hnp : n ≤ p) (hpm : p ≤ m) :
    powTransitionLinearMap x hnp ∘ₗ powTransitionLinearMap x hpm =
      powTransitionLinearMap x (hnp.trans hpm) := by
  apply LinearMap.ext
  intro v
  ext j
  simp only [LinearMap.comp_apply, powTransitionLinearMap_apply, ← mul_assoc, ← pow_add]
  have hsub : p - n + (m - p) = m - n := by omega
  rw [hsub]

/-- Compatibility of `powTransitionLinearMap` with the Koszul functionals of `powSeq`. -/
theorem linearCombination_powSeq_comp_powTransition (x : Fin k → R) {n m : ℕ} (h : n ≤ m) :
    Fintype.linearCombination R (powSeq x n) ∘ₗ powTransitionLinearMap x h =
      Fintype.linearCombination R (powSeq x m) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, powTransitionLinearMap_apply,
    powSeq_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    x j ^ (m - n) * v j * x j ^ n = v j * (x j ^ (m - n) * x j ^ n) := by ring
    _ = v j * x j ^ m := by rw [← pow_add, Nat.sub_add_cancel h]

end PowerSequence

/-! ### Koszul Homology Inverse Systems ((A)) -/

section KoszulHomologyTower

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The chain map `K_•(x^(m); M) ⟶ K_•(x^(n); M)` for `n ≤ m` induced by the diagonal transition
map `powTransitionLinearMap x h`. -/
def koszulModuleTransition (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    {n m : ℕ} (h : n ≤ m) :
    koszulModuleComplex (Fintype.linearCombination R (powSeq x m)) M ⟶
      koszulModuleComplex (Fintype.linearCombination R (powSeq x n)) M :=
  koszulModuleComplex.mapLeft (powTransitionLinearMap x h)
    (linearCombination_powSeq_comp_powTransition x h) M

/-- Definitional expansion of `koszulModuleTransition`. -/
theorem koszulModuleTransition_def (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    {n m : ℕ} (h : n ≤ m) :
    koszulModuleTransition x M h =
      koszulModuleComplex.mapLeft (powTransitionLinearMap x h)
        (linearCombination_powSeq_comp_powTransition x h) M := by
  rfl

@[simp]
theorem koszulModuleTransition_refl (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    koszulModuleTransition x M (le_refl n) = 𝟙 _ := by
  rw [koszulModuleTransition_def, ← koszulModuleComplex.mapLeft_id]
  congr 1
  exact powTransitionLinearMap_refl x n

@[reassoc (attr := simp)]
theorem koszulModuleTransition_comp (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    {n p m : ℕ} (hnp : n ≤ p) (hpm : p ≤ m) :
    koszulModuleTransition x M hpm ≫ koszulModuleTransition x M hnp =
      koszulModuleTransition x M (hnp.trans hpm) := by
  rw [koszulModuleTransition_def, koszulModuleTransition_def, koszulModuleTransition_def,
    ← koszulModuleComplex.mapLeft_comp]
  congr 1
  exact powTransitionLinearMap_comp x hnp hpm

/-- The chain map `K_•(x^(m)) ⟶ K_•(x^(n))` for `n ≤ m` on the ring-coefficient Koszul complex. -/
def koszulRingTransition (x : Fin k → R) {n m : ℕ} (h : n ≤ m) :
    koszulComplex (Fintype.linearCombination R (powSeq x m)) ⟶
      koszulComplex (Fintype.linearCombination R (powSeq x n)) :=
  koszulComplex.map (powTransitionLinearMap x h)
    (linearCombination_powSeq_comp_powTransition x h)

/-- Definitional expansion of `koszulRingTransition`. -/
theorem koszulRingTransition_def (x : Fin k → R) {n m : ℕ} (h : n ≤ m) :
    koszulRingTransition x h =
      koszulComplex.map (powTransitionLinearMap x h)
        (linearCombination_powSeq_comp_powTransition x h) := by
  rfl

@[simp]
theorem koszulRingTransition_refl (x : Fin k → R) (n : ℕ) :
    koszulRingTransition x (le_refl n) = 𝟙 _ := by
  rw [koszulRingTransition_def, ← koszulComplex.map_id]
  congr 1
  exact powTransitionLinearMap_refl x n

@[reassoc (attr := simp)]
theorem koszulRingTransition_comp (x : Fin k → R) {n p m : ℕ} (hnp : n ≤ p) (hpm : p ≤ m) :
    koszulRingTransition x hpm ≫ koszulRingTransition x hnp =
      koszulRingTransition x (hnp.trans hpm) := by
  rw [koszulRingTransition_def, koszulRingTransition_def, koszulRingTransition_def,
    ← koszulComplex.map_comp]
  congr 1
  exact powTransitionLinearMap_comp x hnp hpm

/-- The Koszul homology inverse system `{H_i(x^(n); M)}_{n ≥ 1}` indexed by `n : ℕ` corresponding
to exponent `n + 1`. -/
@[expose] def koszulHomologyTower (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (i : ℕ) : ModuleTower.{max u v} R where
  obj n := (koszulModuleComplex (Fintype.linearCombination R (powSeq x (n.unop + 1))) M).homology i
  map f := HomologicalComplex.homologyMap
    (koszulModuleTransition x M (Nat.add_le_add_right (leOfHom f.unop) 1)) i
  map_id n := by
    change HomologicalComplex.homologyMap (koszulModuleTransition x M (le_refl (n.unop + 1))) i = _
    rw [koszulModuleTransition_refl, HomologicalComplex.homologyMap_id]
  map_comp _ _ := by
    rw [← HomologicalComplex.homologyMap_comp, koszulModuleTransition_comp]

/-- The `0`-indexed Koszul homology inverse system `{H_i(x^(n); M)}_{n ≥ 0}`. -/
@[expose] def koszulHomologyTowerZero (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (i : ℕ) : ModuleTower.{max u v} R where
  obj n := (koszulModuleComplex (Fintype.linearCombination R (powSeq x n.unop)) M).homology i
  map f := HomologicalComplex.homologyMap (koszulModuleTransition x M (leOfHom f.unop)) i
  map_id n := by
    change HomologicalComplex.homologyMap (koszulModuleTransition x M (le_refl n.unop)) i = _
    rw [koszulModuleTransition_refl, HomologicalComplex.homologyMap_id]
  map_comp _ _ := by
    rw [← HomologicalComplex.homologyMap_comp, koszulModuleTransition_comp]

/-- The ring-coefficient Koszul homology inverse system `{H_i(x^(n); R)}_{n ≥ 1}` built directly
from `TauCeti.koszulComplex`. -/
@[expose] def koszulRingHomologyTower (x : Fin k → R) (i : ℕ) : ModuleTower.{u} R where
  obj n := (koszulComplex (Fintype.linearCombination R (powSeq x (n.unop + 1)))).homology i
  map f := HomologicalComplex.homologyMap
    (koszulRingTransition x (Nat.add_le_add_right (leOfHom f.unop) 1)) i
  map_id n := by
    change HomologicalComplex.homologyMap (koszulRingTransition x (le_refl (n.unop + 1))) i = _
    rw [koszulRingTransition_refl, HomologicalComplex.homologyMap_id]
  map_comp _ _ := by
    rw [← HomologicalComplex.homologyMap_comp, koszulRingTransition_comp]

@[simp]
theorem koszulHomologyTower_obj (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (i n : ℕ) :
    (koszulHomologyTower x M i).obj (op n) =
      (koszulModuleComplex (Fintype.linearCombination R (powSeq x (n + 1))) M).homology i := by
  rfl

@[simp]
theorem koszulHomologyTower_transitionOfLE (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (i : ℕ) {n m : ℕ} (h : n ≤ m) :
    (koszulHomologyTower x M i).transitionOfLE h =
      (HomologicalComplex.homologyMap
        (koszulModuleTransition x M (Nat.add_le_add_right h 1)) i).hom := by
  rw [ModuleTower.transitionOfLE_def]
  rfl

@[simp]
theorem koszulHomologyTower_transition (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (i n : ℕ) :
    (koszulHomologyTower x M i).transition n =
      (HomologicalComplex.homologyMap
        (koszulModuleTransition x M (Nat.le_succ (n + 1))) i).hom := by
  rw [ModuleTower.transition_def]
  rfl

@[simp]
theorem koszulHomologyTowerZero_obj (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (i n : ℕ) :
    (koszulHomologyTowerZero x M i).obj (op n) =
      (koszulModuleComplex (Fintype.linearCombination R (powSeq x n)) M).homology i := by
  rfl

@[simp]
theorem koszulHomologyTowerZero_transitionOfLE (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (i : ℕ) {n m : ℕ} (h : n ≤ m) :
    (koszulHomologyTowerZero x M i).transitionOfLE h =
      (HomologicalComplex.homologyMap (koszulModuleTransition x M h) i).hom := by
  rw [ModuleTower.transitionOfLE_def]
  rfl

@[simp]
theorem koszulHomologyTowerZero_transition (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (i n : ℕ) :
    (koszulHomologyTowerZero x M i).transition n =
      (HomologicalComplex.homologyMap (koszulModuleTransition x M (Nat.le_succ n)) i).hom := by
  rw [ModuleTower.transition_def]
  rfl

@[simp]
theorem koszulRingHomologyTower_obj (x : Fin k → R) (i n : ℕ) :
    (koszulRingHomologyTower x i).obj (op n) =
      (koszulComplex (Fintype.linearCombination R (powSeq x (n + 1)))).homology i := by
  rfl

@[simp]
theorem koszulRingHomologyTower_transitionOfLE (x : Fin k → R) (i : ℕ) {n m : ℕ} (h : n ≤ m) :
    (koszulRingHomologyTower x i).transitionOfLE h =
      (HomologicalComplex.homologyMap
        (koszulRingTransition x (Nat.add_le_add_right h 1)) i).hom := by
  rw [ModuleTower.transitionOfLE_def]
  rfl

/-- Natural morphism of Koszul homology towers induced by an `R`-linear map `f : M₁ →ₗ[R] M₂`. -/
def koszulHomologyTowerMap (x : Fin k → R) {M₁ M₂ : Type v} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (f : M₁ →ₗ[R] M₂) (i : ℕ) :
    koszulHomologyTower x M₁ i ⟶ koszulHomologyTower x M₂ i where
  app n := HomologicalComplex.homologyMap
    (koszulModuleComplex.mapRight (Fintype.linearCombination R (powSeq x (n.unop + 1))) f) i
  naturality m n g := by
    dsimp only [koszulHomologyTower]
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      koszulModuleTransition_def, koszulModuleTransition_def,
      koszulModuleComplex.mapLeft_comp_mapRight]

@[simp]
theorem koszulHomologyTowerMap_app (x : Fin k → R) {M₁ M₂ : Type v} [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] (f : M₁ →ₗ[R] M₂) (i n : ℕ) :
    (koszulHomologyTowerMap x f i).app (op n) =
      HomologicalComplex.homologyMap
        (koszulModuleComplex.mapRight (Fintype.linearCombination R (powSeq x (n + 1))) f) i := by
  rfl

@[simp]
theorem koszulHomologyTowerMap_id (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (i : ℕ) :
    koszulHomologyTowerMap x (LinearMap.id : M →ₗ[R] M) i = 𝟙 (koszulHomologyTower x M i) := by
  ext n : 2
  rcases n with ⟨n⟩
  rw [koszulHomologyTowerMap_app, koszulModuleComplex.mapRight_id,
    HomologicalComplex.homologyMap_id]
  rfl

@[simp]
theorem koszulHomologyTowerMap_comp (x : Fin k → R) {M₁ M₂ M₃ : Type v}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (i : ℕ) :
    koszulHomologyTowerMap x (g ∘ₗ f) i =
      koszulHomologyTowerMap x f i ≫ koszulHomologyTowerMap x g i := by
  ext n : 2
  rcases n with ⟨n⟩
  rw [NatTrans.comp_app, koszulHomologyTowerMap_app, koszulHomologyTowerMap_app,
    koszulHomologyTowerMap_app, koszulModuleComplex.mapRight_comp,
    HomologicalComplex.homologyMap_comp]
  rfl

private theorem koszulModuleTransition_comp_unitIso (x : Fin k → R) {n m : ℕ} (h : n ≤ m) :
    koszulModuleTransition x R h ≫
        (koszulModuleComplex.unitIso (Fintype.linearCombination R (powSeq x n))).hom =
      (koszulModuleComplex.unitIso (Fintype.linearCombination R (powSeq x m))).hom ≫
        koszulRingTransition x h := by
  ext p : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, koszulModuleTransition_def,
    koszulRingTransition_def, koszulModuleComplex.mapLeft_f, koszulModuleComplex.unitIso_hom_f,
    koszulModuleComplex.unitIso_hom_f, koszulComplex.map_f]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun a r ↦ ?_)
  change TensorProduct.rid R _ (exteriorPower.map p (powTransitionLinearMap x h) a ⊗ₜ[R] r) =
    exteriorPower.map p (powTransitionLinearMap x h) (TensorProduct.rid R _ (a ⊗ₜ[R] r))
  simp

/-- Canonical tower isomorphism identifying the module-coefficient Koszul homology tower
`{H_i(x^(n); R)}_{n ≥ 1}` with the ring-coefficient tower `{H_i(x^(n))}_{n ≥ 1}`. -/
def koszulHomologyTowerUnitIso (x : Fin k → R) (i : ℕ) :
    koszulHomologyTower x R i ≅ koszulRingHomologyTower x i :=
  NatIso.ofComponents
    (fun n ↦ (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) i).mapIso
      (koszulModuleComplex.unitIso (Fintype.linearCombination R (powSeq x (n.unop + 1)))))
    fun {m n} f ↦ by
      change HomologicalComplex.homologyMap
            (koszulModuleTransition x R (Nat.add_le_add_right (leOfHom f.unop) 1)) i ≫
          HomologicalComplex.homologyMap
            (koszulModuleComplex.unitIso (Fintype.linearCombination R (powSeq x (n.unop + 1)))).hom
            i =
        HomologicalComplex.homologyMap
            (koszulModuleComplex.unitIso (Fintype.linearCombination R (powSeq x (m.unop + 1)))).hom
            i ≫
          HomologicalComplex.homologyMap
            (koszulRingTransition x (Nat.add_le_add_right (leOfHom f.unop) 1)) i
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        koszulModuleTransition_comp_unitIso]

@[simp]
theorem koszulHomologyTowerUnitIso_hom_app (x : Fin k → R) (i n : ℕ) :
    (koszulHomologyTowerUnitIso x i).hom.app (op n) =
      HomologicalComplex.homologyMap
        (koszulModuleComplex.unitIso (Fintype.linearCombination R (powSeq x (n + 1)))).hom i := by
  rfl

@[simp]
theorem koszulHomologyTowerUnitIso_inv_app (x : Fin k → R) (i n : ℕ) :
    (koszulHomologyTowerUnitIso x i).inv.app (op n) =
      HomologicalComplex.homologyMap
        (koszulModuleComplex.unitIso (Fintype.linearCombination R (powSeq x (n + 1)))).inv i := by
  rfl

/-- Explicit pro-zero characterization for `{H_i(x^(n); M)}_{n ≥ 1}` using positive exponents. -/
theorem koszulHomologyTower_isProZero_iff (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (i : ℕ) :
    (koszulHomologyTower x M i).IsProZero ↔
      ∀ n ≥ 1, ∃ (m : ℕ) (h : n ≤ m),
        (HomologicalComplex.homologyMap (koszulModuleTransition x M h) i).hom = 0 := by
  rw [ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero]
  constructor
  · intro h n hn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨m', hle, hm'⟩ := h n'
    rw [koszulHomologyTower_transitionOfLE] at hm'
    exact ⟨m' + 1, Nat.add_le_add_right hle 1, hm'⟩
  · intro h n
    obtain ⟨m, hle, hm⟩ := h (n + 1) (Nat.succ_pos n)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.succ_pos n) hle)
    refine ⟨m', Nat.le_of_add_le_add_right hle, ?_⟩
    rw [koszulHomologyTower_transitionOfLE]
    exact hm

private theorem subsingleton_koszulHomology_powSeq_zero (x : Fin k → R) (M : Type v)
    [AddCommGroup M] [Module R M] {i : ℕ} (hi : 0 < i) :
    Subsingleton
      ((koszulModuleComplex (Fintype.linearCombination R (powSeq x 0)) M).homology i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsubE : Subsingleton (⋀[R]^i (Fin 0 → R)) := by
      rcases subsingleton_or_nontrivial R with hR | hR
      · exact Module.subsingleton R _
      · refine subsingleton_of_forall_eq 0 fun a ↦
          exteriorPower.eq_zero_of_finrank_lt i ?_ a
        have hfr : Module.finrank R (Fin 0 → R) = 0 := by simp
        rw [hfr]
        exact hi
    have hsub : Subsingleton (⋀[R]^i (Fin 0 → R) ⊗[R] M) := inferInstance
    have hzero : IsZero
        ((koszulModuleComplex (Fintype.linearCombination R (powSeq x 0)) M).X i) :=
      ModuleCat.isZero_iff_subsingleton.mpr hsub
    have hhz : IsZero
        ((koszulModuleComplex (Fintype.linearCombination R (powSeq x 0)) M).homology i) := by
      rw [← HomologicalComplex.exactAt_iff_isZero_homology]
      exact ShortComplex.exact_of_isZero_X₂ _ hzero
    exact ModuleCat.isZero_iff_subsingleton.mp hhz
  · refine koszulModuleComplex.subsingleton_homology_of_range_eq_top ?_ i
    rw [Fintype.range_linearCombination]
    have h1 : (1 : R) ∈ Ideal.span (Set.range (powSeq x 0)) :=
      Ideal.subset_span ⟨⟨0, hk⟩, by simp⟩
    have htop : Ideal.span (Set.range (powSeq x 0)) = ⊤ := (Ideal.eq_top_iff_one _).mpr h1
    exact htop

/-- For every positive degree `i > 0`, the inverse system `{H_i(x^(n); M)}_{n ≥ 1}` is pro-zero
if and only if the `0`-indexed system `{H_i(x^(n); M)}_{n ≥ 0}` is pro-zero. -/
theorem koszulHomologyTower_isProZero_iff_zero (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] {i : ℕ} (hi : 0 < i) :
    (koszulHomologyTower x M i).IsProZero ↔ (koszulHomologyTowerZero x M i).IsProZero := by
  rw [ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero,
    ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero]
  constructor
  · intro h n
    cases n with
    | zero =>
      refine ⟨0, le_refl 0, ?_⟩
      have : Subsingleton ((koszulHomologyTowerZero x M i).obj (op 0)) :=
        subsingleton_koszulHomology_powSeq_zero x M hi
      exact Subsingleton.elim _ _
    | succ n =>
      obtain ⟨m, hle, hm⟩ := h n
      rw [koszulHomologyTower_transitionOfLE] at hm
      refine ⟨m + 1, Nat.add_le_add_right hle 1, ?_⟩
      rw [koszulHomologyTowerZero_transitionOfLE]
      exact hm
  · intro h n
    obtain ⟨m, hle, hm⟩ := h (n + 1)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.succ_pos n) hle)
    rw [koszulHomologyTowerZero_transitionOfLE] at hm
    refine ⟨m', Nat.le_of_add_le_add_right hle, ?_⟩
    rw [koszulHomologyTower_transitionOfLE]
    exact hm

end KoszulHomologyTower

/-! ### Koszul Co-Complexes and Directed System ((B)) -/

section KoszulCocomplex

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The Koszul co-complex `K^•(x^(n); M) = Hom_R(K_•(x^(n)), M)` as a cochain complex in
`ModuleCat.{u} R`. -/
@[expose] def koszulCocomplex (x : Fin k → R) (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  (koszulComplex (Fintype.linearCombination R (powSeq x n))).linearYonedaObj R
    (ModuleCat.of R M)

/-- The `i`-th Koszul cohomology module `H^i(x^(n); M)`. -/
@[expose] def koszulCohomology (x : Fin k → R) (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M]
    (i : ℕ) : ModuleCat.{u} R :=
  (koszulCocomplex x n M).homology i

/-- Definitional expansion of `koszulCocomplex`. -/
theorem koszulCocomplex_def (x : Fin k → R) (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] :
    koszulCocomplex x n M =
      (koszulComplex (Fintype.linearCombination R (powSeq x n))).linearYonedaObj R
        (ModuleCat.of R M) := by
  rfl

/-- Definitional expansion of `koszulCohomology`. -/
theorem koszulCohomology_def (x : Fin k → R) (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M]
    (i : ℕ) :
    koszulCohomology x n M i = (koszulCocomplex x n M).homology i := by
  rfl

/-- The cochain transition morphism `K^•(x^(n); M) ⟶ K^•(x^(m); M)` for `n ≤ m`, induced
contravariantly by `koszulRingTransition x h`. -/
@[expose] def koszulCocomplexMap (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    {n m : ℕ} (h : n ≤ m) :
    koszulCocomplex x n M ⟶ koszulCocomplex x m M :=
  (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R M)).map
    (koszulRingTransition x h).op

/-- Definitional expansion of `koszulCocomplexMap`. -/
theorem koszulCocomplexMap_def (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    {n m : ℕ} (h : n ≤ m) :
    koszulCocomplexMap x M h =
      (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R M)).map
        (koszulRingTransition x h).op := by
  rfl

@[simp]
theorem koszulCocomplexMap_refl (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    koszulCocomplexMap x M (le_refl n) = 𝟙 (koszulCocomplex x n M) := by
  rw [koszulCocomplexMap_def, koszulRingTransition_refl, op_id]
  exact (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R M)).map_id
    (op (koszulComplex (Fintype.linearCombination R (powSeq x n))))

@[reassoc (attr := simp)]
theorem koszulCocomplexMap_comp (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    {n p m : ℕ} (hnp : n ≤ p) (hpm : p ≤ m) :
    koszulCocomplexMap x M hnp ≫ koszulCocomplexMap x M hpm =
      koszulCocomplexMap x M (hnp.trans hpm) := by
  have hc := (TauCeti.ChainComplex.linearYonedaFunctor R (ModuleCat.of R M)).map_comp
    (koszulRingTransition x hnp).op (koszulRingTransition x hpm).op
  rw [← op_comp, koszulRingTransition_comp] at hc
  exact hc.symm

/-- The directed diagram `n ↦ K^•(x^(n + 1); M)` (`n ≥ 1`) in
`CochainComplex (ModuleCat.{u} R) ℕ`. -/
@[expose] def koszulCocomplexDiagram (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M] :
    ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℕ where
  obj n := koszulCocomplex x (n + 1) M
  map f := koszulCocomplexMap x M (Nat.add_le_add_right (leOfHom f) 1)
  map_id n := koszulCocomplexMap_refl x M (n + 1)
  map_comp _ _ := (koszulCocomplexMap_comp x M _ _).symm

@[simp]
theorem koszulCocomplexDiagram_obj (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (n : ℕ) :
    (koszulCocomplexDiagram x M).obj n = koszulCocomplex x (n + 1) M := by
  rfl

@[simp]
theorem koszulCocomplexDiagram_map (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    {n m : ℕ} (f : n ⟶ m) :
    (koszulCocomplexDiagram x M).map f =
      koszulCocomplexMap x M (Nat.add_le_add_right (leOfHom f) 1) := by
  rfl

/-- The directed diagram `n ↦ H^i(x^(n + 1); M)` of Koszul cohomology modules for `n ≥ 1`. -/
@[expose] def koszulCohomologyDiagram (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (i : ℕ) : ℕ ⥤ ModuleCat.{u} R :=
  koszulCocomplexDiagram x M ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) i

/-- The direct limit `\varinjlim_{n ≥ 1} H^i(x^(n); M)` as a `Module.DirectLimit` over `ℕ`. -/
@[expose] def koszulCohomologyDirectLimit (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) : Type u :=
  Module.DirectLimit (R := R) (ι := ℕ)
    (fun n ↦ (koszulCohomology x (n + 1) M i : Type u))
    (fun _ _ h ↦ (HomologicalComplex.homologyMap
      (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom)

/-- `AddCommGroup` structure on `koszulCohomologyDirectLimit`. -/
instance instAddCommGroupKoszulCohomologyDirectLimit (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] (i : ℕ) :
    AddCommGroup (koszulCohomologyDirectLimit x M i) :=
  Module.DirectLimit.addCommGroup
    (fun n ↦ (koszulCohomology x (n + 1) M i : Type u))
    (fun _ _ h ↦ (HomologicalComplex.homologyMap
      (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom)

/-- `R`-module structure on `koszulCohomologyDirectLimit`. -/
instance instModuleKoszulCohomologyDirectLimit (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] (i : ℕ) :
    Module R (koszulCohomologyDirectLimit x M i) :=
  Module.DirectLimit.module (R := R) (ι := ℕ)
    (G := fun n ↦ (koszulCohomology x (n + 1) M i : Type u))
    (f := fun _ _ h ↦ (HomologicalComplex.homologyMap
      (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom)

/-- The canonical map `H^i(x^(n + 1); M) →ₗ[R] \varinjlim H^i(x^(m); M)`. -/
def koszulCohomologyDirectLimitOf (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (i n : ℕ) :
    koszulCohomology x (n + 1) M i →ₗ[R] koszulCohomologyDirectLimit x M i :=
  Module.DirectLimit.of R ℕ
    (fun m ↦ (koszulCohomology x (m + 1) M i : Type u))
    (fun _ _ h ↦ (HomologicalComplex.homologyMap
      (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom) n

/-- Transition compatibility for `koszulCohomologyDirectLimitOf`. -/
@[simp]
theorem koszulCohomologyDirectLimitOf_transition (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) {n m : ℕ} (h : n ≤ m) (z : koszulCohomology x (n + 1) M i) :
    koszulCohomologyDirectLimitOf x M i m
        ((HomologicalComplex.homologyMap
          (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom z) =
      koszulCohomologyDirectLimitOf x M i n z :=
  Module.DirectLimit.of_f (R := R) (ι := ℕ)
    (G := fun m ↦ (koszulCohomology x (m + 1) M i : Type u))
    (f := fun _ _ hij ↦ (HomologicalComplex.homologyMap
      (koszulCocomplexMap x M (Nat.add_le_add_right hij 1)) i).hom)
    (hij := h) (x := z)

/-- Universal property of `koszulCohomologyDirectLimit`. -/
def koszulCohomologyDirectLimitLift (x : Fin k → R) (M : Type u) [AddCommGroup M] [Module R M]
    (i : ℕ) {P : Type*} [AddCommMonoid P] [Module R P]
    (g : ∀ n : ℕ, koszulCohomology x (n + 1) M i →ₗ[R] P)
    (hg : ∀ ⦃n m : ℕ⦄ (h : n ≤ m) (z : koszulCohomology x (n + 1) M i),
      g m ((HomologicalComplex.homologyMap
        (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom z) = g n z) :
    koszulCohomologyDirectLimit x M i →ₗ[R] P :=
  Module.DirectLimit.lift R ℕ
    (fun m ↦ (koszulCohomology x (m + 1) M i : Type u))
    (fun _ _ h ↦ (HomologicalComplex.homologyMap
      (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom)
    g (fun _ _ h z ↦ hg h z)

@[simp]
theorem koszulCohomologyDirectLimitLift_of (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) {P : Type*} [AddCommMonoid P] [Module R P]
    (g : ∀ n : ℕ, koszulCohomology x (n + 1) M i →ₗ[R] P)
    (hg : ∀ ⦃n m : ℕ⦄ (h : n ≤ m) (z : koszulCohomology x (n + 1) M i),
      g m ((HomologicalComplex.homologyMap
        (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom z) = g n z)
    (n : ℕ) (z : koszulCohomology x (n + 1) M i) :
    koszulCohomologyDirectLimitLift x M i g hg (koszulCohomologyDirectLimitOf x M i n z) =
      g n z :=
  Module.DirectLimit.lift_of g (fun _ _ h w ↦ hg h w) z

/-- Extensionality for linear maps out of `koszulCohomologyDirectLimit`. -/
@[ext]
theorem koszulCohomologyDirectLimit_hom_ext (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) {P : Type*} [AddCommMonoid P] [Module R P]
    {g₁ g₂ : koszulCohomologyDirectLimit x M i →ₗ[R] P}
    (h : ∀ n : ℕ, g₁ ∘ₗ koszulCohomologyDirectLimitOf x M i n =
      g₂ ∘ₗ koszulCohomologyDirectLimitOf x M i n) :
    g₁ = g₂ :=
  Module.DirectLimit.hom_ext h

/-- Exactness of the stage map `koszulCohomologyDirectLimitOf`: a class maps to zero in the direct
limit if and only if it maps to zero at some higher stage `m ≥ n`. -/
theorem koszulCohomologyDirectLimitOf_eq_zero_iff (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i n : ℕ) (z : koszulCohomology x (n + 1) M i) :
    koszulCohomologyDirectLimitOf x M i n z = 0 ↔
      ∃ (m : ℕ) (h : n ≤ m),
        (HomologicalComplex.homologyMap
          (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom z = 0 := by
  let G : ℕ → Type u := fun m ↦ (koszulCohomology x (m + 1) M i : Type u)
  let f : ∀ a b, a ≤ b → G a →ₗ[R] G b := fun _ _ h ↦
    (HomologicalComplex.homologyMap (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom
  have : DirectedSystem G fun a b h ↦ f a b h :=
    { map_self := fun a w ↦ by
        change (HomologicalComplex.homologyMap
          (koszulCocomplexMap x M (le_refl (a + 1))) i).hom w = w
        rw [koszulCocomplexMap_refl, HomologicalComplex.homologyMap_id]
        rfl
      map_map := @fun c b a hab hbc w ↦ by
        have hc := HomologicalComplex.homologyMap_comp
          (koszulCocomplexMap x M (Nat.add_le_add_right hab 1))
          (koszulCocomplexMap x M (Nat.add_le_add_right hbc 1)) i
        rw [koszulCocomplexMap_comp] at hc
        exact congrArg (fun φ : koszulCohomology x (a + 1) M i ⟶ koszulCohomology x (c + 1) M i ↦
          φ.hom w) hc.symm }
  constructor
  · intro hz
    exact Module.DirectLimit.of.zero_exact hz
  · rintro ⟨m, h, hm⟩
    have hm' : (HomologicalComplex.homologyMap
        (koszulCocomplexMap x M (Nat.add_le_add_right h 1)) i).hom z =
        (0 : koszulCohomology x (m + 1) M i) := hm
    rw [← koszulCohomologyDirectLimitOf_transition x M i h z, hm', map_zero]

/-- Every element of `koszulCohomologyDirectLimit` arises from some stage `n : ℕ`. -/
theorem koszulCohomologyDirectLimit_exists_of (x : Fin k → R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) (w : koszulCohomologyDirectLimit x M i) :
    ∃ (n : ℕ) (z : koszulCohomology x (n + 1) M i),
      koszulCohomologyDirectLimitOf x M i n z = w :=
  Module.DirectLimit.exists_of w

end KoszulCocomplex

end Papers.arxiv_2406_18185
