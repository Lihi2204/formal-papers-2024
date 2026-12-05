module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Types.End
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2407_21129.AnalyticFunctors
public import Papers.arxiv_2407_21129.DifferencesOfPowers

import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Differences of Analytic Functors

Formalization of Section 4.3 (`Section4.tex`, lines 231–600) of
Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`):

* Finite symmetric tensor difference (`\label{Prop-Analytic}`, lines 234–347):
  `extendFinPerm`, `finFixLtSetoid`, `speciesFinQuot`, `deltaSymmetricTensorFinEquiv`,
  `deltaSymmetricTensorFinIso`, and `prop_analytic`.
* Closure of classical analytic functors under `delta` (`\label{Cor-Analytic}`, lines 351–379):
  `diffSpeciesCoeff`, `diffSpecies`, `deltaAnalyticFunctorIso`, and `analyticFunctor_delta_closed`.
* Proper powerset groupoid `ProperPowerset A` and the coend formula for
  `delta (symmetricTensorFunctor (Equiv.Perm A) A C)` (lines 390–509):
  `properPowersetPowerFunctor`, `properPowersetCoeffFunctor`, `properPowersetCoendBifunctor`,
  `deltaSymmetricTensorObjEquivCoend`, `deltaSymmetricTensorObjIsoCoend`, and
  `deltaSymmetricTensorIsoCoend`.
* Orbit/skeleton reduction (`orbitProperSubset_iff_cardinal_eq`, `properSubsetStabilizerEquivProd`,
  `deltaSymmetricTensorIsoCoprodProdGroup`, lines 513–546; noting that the printed side condition
  $\kappa_1 > 0$ at lines 522 and 544 omits the empty proper subset $\kappa_1 = 0$, see
  `exists_orbitProperSubset_cardinal_zero_fst` and `not_iso_deltaSymmetricTensor_pos_fst`),
  complement quotient reduction (`complOrbitQuot`, `midTensorQuot`,
  `deltaSymmetricTensorIsoCoprodQuot`, lines 548–596), and closure of generalized analytic functors
  under `delta` (`GeneralizedAnalyticData.diffData`, `deltaGeneralizedAnalyticFunctorIso`,
  `generalizedAnalyticFunctor_delta_closed`, lines 597–600).
-/

public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits Opposite

section AnalyticTautInstances
universe w v₁ v₂ u

/-- `symmetricTensorFunctor G A C` is taut. -/
instance instIsTautSymmetricTensorFunctor (G : Type w) [Group G] (A : Type v₁) [MulAction G A]
    (C : Type v₂) [MulAction G C] : IsTaut (symmetricTensorFunctor.{w, v₁, v₂, u} G A C) :=
  isTaut_symmetricTensorFunctor G A C

/-- Every classical analytic functor is taut. -/
instance instIsTautAnalyticFunctor (C : Species.{u}) : IsTaut (analyticFunctor C) :=
  isTaut_analyticFunctor C

/-- `sigmaSymmetricTensorFunctor C` is taut. -/
instance instIsTautSigmaSymmetricTensorFunctor (C : Species.{u}) :
    IsTaut (sigmaSymmetricTensorFunctor C) :=
  (isTaut_iff_of_iso (analyticFunctorIsoSigmaTensor C).symm).2 (isTaut_analyticFunctor C)

/-- Every generalized analytic functor is taut. -/
instance instIsTautGeneralizedAnalyticFunctor (E : GeneralizedAnalyticData.{u}) :
    IsTaut (generalizedAnalyticFunctor E) :=
  isTaut_generalizedAnalyticFunctor E

end AnalyticTautInstances

section FiniteAnalyticDifferences
universe u

/-- Underlying function extending `τ : Fin k.1 → Fin k.1` by the identity on `k.1 ≤ i.1`. -/
@[expose] def extendFinPermFun {n : ℕ} (k : Fin n) (τ : Fin k.1 → Fin k.1) (i : Fin n) : Fin n :=
  if hi : i.1 < k.1 then ⟨(τ ⟨i.1, hi⟩).1, lt_trans (τ ⟨i.1, hi⟩).2 k.2⟩ else i

private lemma extendFinPermFun_lt {n : ℕ} (k : Fin n) (τ : Fin k.1 → Fin k.1)
    {i : Fin n} (hi : i.1 < k.1) :
    extendFinPermFun k τ i = ⟨(τ ⟨i.1, hi⟩).1, lt_trans (τ ⟨i.1, hi⟩).2 k.2⟩ := by
  unfold extendFinPermFun; split_ifs; rfl

private lemma extendFinPermFun_not_lt {n : ℕ} (k : Fin n) (τ : Fin k.1 → Fin k.1)
    {i : Fin n} (hi : ¬ i.1 < k.1) :
    extendFinPermFun k τ i = i := by
  unfold extendFinPermFun; split_ifs; rfl

/-- Extend a permutation `τ : Equiv.Perm (Fin k.1)` by the identity on `k.1 ≤ i.1` to a
permutation of `Fin n` (`Section4.tex:275–283`). -/
@[expose] def extendFinPerm (n : ℕ) (k : Fin n) :
    Equiv.Perm (Fin k.1) →* Equiv.Perm (Fin n) where
  toFun τ :=
    { toFun := extendFinPermFun k τ
      invFun := extendFinPermFun k τ.symm
      left_inv := fun i ↦ by
        by_cases hi : i.1 < k.1
        · rw [extendFinPermFun_lt k τ hi, extendFinPermFun_lt k τ.symm (τ ⟨i.1, hi⟩).2]
          exact Fin.ext (by simp)
        · rw [extendFinPermFun_not_lt k τ hi, extendFinPermFun_not_lt k τ.symm hi]
      right_inv := fun i ↦ by
        by_cases hi : i.1 < k.1
        · rw [extendFinPermFun_lt k τ.symm hi, extendFinPermFun_lt k τ (τ.symm ⟨i.1, hi⟩).2]
          exact Fin.ext (by simp)
        · rw [extendFinPermFun_not_lt k τ.symm hi, extendFinPermFun_not_lt k τ hi] }
  map_one' := Equiv.ext fun i ↦ by
    change extendFinPermFun k (⇑(1 : Equiv.Perm (Fin k.1))) i = i
    by_cases hi : i.1 < k.1
    · rw [extendFinPermFun_lt k _ hi]; rfl
    · exact extendFinPermFun_not_lt k _ hi
  map_mul' τ₁ τ₂ := Equiv.ext fun i ↦ by
    change extendFinPermFun k (⇑(τ₁ * τ₂)) i =
      extendFinPermFun k τ₁ (extendFinPermFun k τ₂ i)
    by_cases hi : i.1 < k.1
    · rw [extendFinPermFun_lt k _ hi, extendFinPermFun_lt k τ₂ hi,
        extendFinPermFun_lt k τ₁ (τ₂ ⟨i.1, hi⟩).2]
      rfl
    · rw [extendFinPermFun_not_lt k _ hi, extendFinPermFun_not_lt k τ₂ hi,
        extendFinPermFun_not_lt k τ₁ hi]

/-- Evaluation of `extendFinPerm` on indices strictly below `k`. -/
@[simp] lemma extendFinPerm_apply_lt (n : ℕ) (k : Fin n) (τ : Equiv.Perm (Fin k.1))
    {i : Fin n} (hi : i.1 < k.1) :
    (extendFinPerm n k τ i).1 = (τ ⟨i.1, hi⟩).1 :=
  congrArg Fin.val (extendFinPermFun_lt k τ hi)

/-- Evaluation of `extendFinPerm` on indices at least `k`. -/
@[simp] lemma extendFinPerm_apply_not_lt (n : ℕ) (k : Fin n) (τ : Equiv.Perm (Fin k.1))
    {i : Fin n} (hi : ¬ i.1 < k.1) :
    extendFinPerm n k τ i = i :=
  extendFinPermFun_not_lt k τ hi

/-- `extendFinPerm` preserves the predicate `i.1 < k.1`. -/
lemma extendFinPerm_lt_iff (n : ℕ) (k : Fin n) (τ : Equiv.Perm (Fin k.1)) (i : Fin n) :
    (extendFinPerm n k τ i).1 < k.1 ↔ i.1 < k.1 := by
  by_cases hi : i.1 < k.1
  · rw [extendFinPerm_apply_lt n k τ hi]; exact ⟨fun _ ↦ hi, fun _ ↦ (τ ⟨i.1, hi⟩).2⟩
  · rw [extendFinPerm_apply_not_lt n k τ hi]

private lemma perm_not_lt_of_fix_lt {n : ℕ} {k : Fin n} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i : Fin n, i.1 < k.1 → σ i = i) {i : Fin n} (hi : ¬ i.1 < k.1) :
    ¬ (σ i).1 < k.1 := fun hsi ↦ hi (σ.injective (hσ (σ i) hsi) ▸ hsi)

private lemma commute_extendFinPerm_of_fix_lt {n : ℕ} {k : Fin n} (τ : Equiv.Perm (Fin k.1))
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ i : Fin n, i.1 < k.1 → σ i = i) :
    extendFinPerm n k τ * σ = σ * extendFinPerm n k τ := by
  ext i; by_cases hi : i.1 < k.1
  · have hti := hσ (extendFinPerm n k τ i) ((extendFinPerm_lt_iff n k τ i).2 hi)
    simp only [Equiv.Perm.mul_apply, hσ i hi, extendFinPerm_apply_lt n k τ hi]
    rw [← extendFinPerm_apply_lt n k τ hi]; exact (congrArg Fin.val hti).symm
  · have hsi := perm_not_lt_of_fix_lt hσ hi
    simp only [Equiv.Perm.mul_apply, extendFinPerm_apply_not_lt n k τ hsi,
      extendFinPerm_apply_not_lt n k τ hi]

/-- Equivalence relation on a left `S_n`-set `C` identifying elements related by permutations
fixing `{ i : Fin n | i.1 < k.1 }` (`Section4.tex:270–273`). -/
@[expose, instance_reducible]
def finFixLtSetoid (n : ℕ) (C : Type u) [MulAction (Equiv.Perm (Fin n)) C] (k : Fin n) :
    Setoid C where
  r c d := ∃ σ : Equiv.Perm (Fin n), (∀ i : Fin n, i.1 < k.1 → σ i = i) ∧ c = σ • d
  iseqv :=
    ⟨fun c ↦ ⟨1, fun _ _ ↦ rfl, (one_smul _ c).symm⟩,
     fun ⟨σ, hfix, hcd⟩ ↦ ⟨σ⁻¹, fun i hi ↦ by
       have hs := congrArg (⇑σ⁻¹) (hfix i hi); simpa using hs.symm, eq_inv_smul_iff.mpr hcd.symm⟩,
     fun ⟨σ₁, h₁, hcd⟩ ⟨σ₂, h₂, hde⟩ ↦ ⟨σ₁ * σ₂, fun i hi ↦ by
       simp [Equiv.Perm.mul_apply, h₂ i hi, h₁ i hi], hcd.trans (hde ▸ (mul_smul σ₁ σ₂ _).symm)⟩⟩

/-- Characterization of equivalence in `finFixLtSetoid`. -/
theorem finFixLtSetoid_iff (n : ℕ) (C : Type u) [MulAction (Equiv.Perm (Fin n)) C] (k : Fin n)
    (c d : C) :
    (finFixLtSetoid n C k).r c d ↔
      ∃ σ : Equiv.Perm (Fin n), (∀ i : Fin n, i.1 < k.1 → σ i = i) ∧ c = σ • d := Iff.rfl

/-- Quotient `C_k` of a left `S_n`-set `C` by permutations fixing `{ i | i.1 < k.1 }`
(`Section4.tex:270–273`). -/
@[expose] def speciesFinQuot (n : ℕ) (C : Type u) [MulAction (Equiv.Perm (Fin n)) C]
    (k : Fin n) : Type u := Quotient (finFixLtSetoid n C k)

/-- Left `S_k`-action on `speciesFinQuot n C k` induced by `extendFinPerm`
(`Section4.tex:273–290`). -/
instance instMulActionSpeciesFinQuot (n : ℕ) (C : Type u) [MulAction (Equiv.Perm (Fin n)) C]
    (k : Fin n) : MulAction (Equiv.Perm (Fin k.1)) (speciesFinQuot n C k) where
  smul τ := Quotient.map (fun c ↦ extendFinPerm n k τ • c) fun c d ⟨σ, hfix, hcd⟩ ↦ by
    refine ⟨σ, hfix, ?_⟩; rw [hcd, ← mul_smul, commute_extendFinPerm_of_fix_lt τ hfix, mul_smul]
  one_smul q := Quotient.inductionOn' q fun c ↦ congrArg (Quotient.mk _) (by simp)
  mul_smul τ₁ τ₂ q := Quotient.inductionOn' q fun c ↦
    congrArg (Quotient.mk _) (by simp [map_mul, mul_smul])

/-- Equality criterion in `speciesFinQuot`. -/
theorem speciesFinQuot_mk_eq_iff (n : ℕ) (C : Type u) [MulAction (Equiv.Perm (Fin n)) C]
    (k : Fin n) (c d : C) :
    (Quotient.mk (finFixLtSetoid n C k) c : speciesFinQuot n C k) =
        Quotient.mk (finFixLtSetoid n C k) d ↔
      ∃ σ : Equiv.Perm (Fin n), (∀ i : Fin n, i.1 < k.1 → σ i = i) ∧ c = σ • d := Quotient.eq''

private noncomputable def finLtSubset {n : ℕ} (k : Fin n) : ProperSubset (Fin n) :=
  ⟨{ i : Fin n | i.1 < k.1 }, fun hu ↦ lt_irrefl k.1 (Set.eq_univ_iff_forall.mp hu k)⟩

private noncomputable def extendFinFun {n : ℕ} (k : Fin n) {X : Type u} (ψ : Fin k.1 → X) :
    Fin n → X ⊕ PUnit.{u + 1} :=
  shiftExtend (finLtSubset k).1 fun i ↦ ψ ⟨i.1, i.2⟩

private lemma extendFinFun_apply_lt {n : ℕ} (k : Fin n) {X : Type u} (ψ : Fin k.1 → X)
    {i : Fin n} (hi : i.1 < k.1) : extendFinFun k ψ i = Sum.inl (ψ ⟨i.1, hi⟩) :=
  shiftExtend_of_mem _ _ hi

private lemma extendFinFun_apply_not_lt {n : ℕ} (k : Fin n) {X : Type u} (ψ : Fin k.1 → X)
    {i : Fin n} (hi : ¬ i.1 < k.1) : extendFinFun k ψ i = Sum.inr PUnit.unit :=
  shiftExtend_of_notMem _ _ hi

private lemma not_mem_range_tensor_inl_iff {n : ℕ} {C : Type u} [MulAction (Equiv.Perm (Fin n)) C]
    {X : Type u} (φ : Fin n → X ⊕ PUnit.{u + 1}) (c : C) :
    Quotient.mk (tensorOrbitSetoid (Equiv.Perm (Fin n)) (Fin n) C (X ⊕ PUnit.{u + 1})) (φ, c) ∉
      Set.range ((symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) (Fin n) C).map
        (shiftInclusion.app X)) ↔
      shiftSupport φ ≠ Set.univ := by
  refine ⟨fun hne huniv ↦ ?_, fun hne ⟨q, hq⟩ ↦ Quotient.inductionOn' q (fun r hr ↦ ?_) hq⟩
  · have hmem : ∀ i : Fin n, ∃ x : X, φ i = Sum.inl x := fun i ↦
      Sum.isLeft_iff.mp ((mem_shiftSupport_iff φ i).mp (Set.eq_univ_iff_forall.mp huniv i))
    refine hne ⟨Quotient.mk _ (fun i ↦ (hmem i).choose, c),
      congrArg (Quotient.mk _) (Prod.ext (funext fun i ↦ (hmem i).choose_spec.symm) rfl)⟩
  · obtain ⟨σ, h₁, _⟩ := (symmetricTensorFunctor_mk_eq_iff (Sum.inl ∘ r.1) φ r.2 c).1 hr
    exact hne (Set.eq_univ_of_forall fun i ↦ (mem_shiftSupport_iff φ i).2
      (by rw [← congrFun h₁ i]; rfl))

private noncomputable def finTensorDeltaFwd (n : ℕ) (C : Type u)
    [MulAction (Equiv.Perm (Fin n)) C] (X : Type u)
    (p : Σ k : Fin n, (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k.1)) (Fin k.1)
      (speciesFinQuot n C k)).obj X) :
    (delta (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) (Fin n) C)).obj X :=
  Quotient.liftOn' p.2 (fun r ↦ Quotient.liftOn' r.2 (fun c ↦
    ⟨Quotient.mk _ (extendFinFun p.1 r.1, c), (not_mem_range_tensor_inl_iff _ c).2
      (by simp only [extendFinFun, shiftSupport_shiftExtend]; exact (finLtSubset p.1).2)⟩)
    fun c₁ c₂ ⟨σ, hfix, hcd⟩ ↦ Subtype.ext <| (symmetricTensorFunctor_mk_eq_iff _ _ _ _).2
      ⟨σ, funext fun i ↦ by
        change extendFinFun p.1 r.1 (σ i) = extendFinFun p.1 r.1 i
        by_cases hi : i.1 < p.1.1
        · rw [hfix i hi]
        · rw [extendFinFun_apply_not_lt p.1 r.1 (perm_not_lt_of_fix_lt hfix hi),
            extendFinFun_apply_not_lt p.1 r.1 hi], hcd⟩)
    fun r₁ r₂ hr ↦ by
      obtain ⟨τ, h₁, h₂⟩ := (tensorOrbitSetoid_iff' r₁ r₂).1 hr
      rcases r₁ with ⟨ψ₁, q₁⟩; rcases r₂ with ⟨ψ₂, q₂⟩
      induction q₁ using Quotient.inductionOn' with | h c₁ =>
      induction q₂ using Quotient.inductionOn' with | h c₂ =>
      obtain ⟨σ, hfix, hcd⟩ := (speciesFinQuot_mk_eq_iff n C p.1 c₁ (extendFinPerm n p.1 τ • c₂)).1
        h₂
      refine Subtype.ext ((symmetricTensorFunctor_mk_eq_iff _ _ _ _).2
        ⟨σ * extendFinPerm n p.1 τ, funext fun i ↦ ?_,
          hcd.trans (mul_smul σ (extendFinPerm n p.1 τ) c₂).symm⟩)
      by_cases hi : i.1 < p.1.1
      · have hti : (extendFinPerm n p.1 τ i).1 < p.1.1 := (extendFinPerm_lt_iff n p.1 τ i).2 hi
        change extendFinFun p.1 ψ₁ (σ (extendFinPerm n p.1 τ i)) = extendFinFun p.1 ψ₂ i
        rw [hfix _ hti, extendFinFun_apply_lt p.1 ψ₁ hti, extendFinFun_apply_lt p.1 ψ₂ hi]
        exact congrArg Sum.inl ((congrArg ψ₁ (Fin.ext (by simp [hi]))).trans
          (congrFun h₁ ⟨i.1, hi⟩))
      · have hsi : ¬ (σ (extendFinPerm n p.1 τ i)).1 < p.1.1 := by
          rw [extendFinPerm_apply_not_lt n p.1 τ hi]; exact perm_not_lt_of_fix_lt hfix hi
        change extendFinFun p.1 ψ₁ (σ (extendFinPerm n p.1 τ i)) = extendFinFun p.1 ψ₂ i
        rw [extendFinFun_apply_not_lt p.1 ψ₁ hsi, extendFinFun_apply_not_lt p.1 ψ₂ hi]

private lemma finTensorDeltaFwd_bijective (n : ℕ) (C : Type u)
    [MulAction (Equiv.Perm (Fin n)) C] (X : Type u) :
    Function.Bijective (finTensorDeltaFwd n C X) := by
  classical constructor
  · rintro ⟨k₁, q₁⟩ ⟨k₂, q₂⟩ h
    refine Quotient.inductionOn₂' q₁ q₂ (fun r₁ r₂ h ↦ ?_) h
    rcases r₁ with ⟨ψ₁, q₁'⟩; rcases r₂ with ⟨ψ₂, q₂'⟩
    induction q₁' using Quotient.inductionOn' with | h c₁ =>
    induction q₂' using Quotient.inductionOn' with | h c₂ =>
    obtain ⟨ρ, hρ₁, hρ₂⟩ := (symmetricTensorFunctor_mk_eq_iff
      (extendFinFun k₁ ψ₁) (extendFinFun k₂ ψ₂) c₁ c₂).1 (congrArg Subtype.val h)
    have hlt_iff : ∀ i : Fin n, (ρ i).1 < k₁.1 ↔ i.1 < k₂.1 := fun i ↦ by
      have hi : extendFinFun k₁ ψ₁ (ρ i) = extendFinFun k₂ ψ₂ i := congrFun hρ₁ i
      constructor <;> intro h'
      · by_contra hni; rw [extendFinFun_apply_not_lt k₂ ψ₂ hni,
          extendFinFun_apply_lt k₁ ψ₁ h'] at hi; exact Sum.inl_ne_inr hi
      · by_contra hni; rw [extendFinFun_apply_lt k₂ ψ₂ h',
          extendFinFun_apply_not_lt k₁ ψ₁ hni] at hi; exact Sum.inr_ne_inl hi
    let eLt : { i : Fin n // i.1 < k₂.1 } ≃ { i : Fin n // i.1 < k₁.1 } :=
      { toFun := fun i ↦ ⟨ρ i.1, (hlt_iff i.1).2 i.2⟩
        invFun := fun j ↦ ⟨ρ.symm j.1,
          (hlt_iff (ρ.symm j.1)).1 (by rw [ρ.apply_symm_apply]; exact j.2)⟩
        left_inv := fun i ↦ Subtype.ext (ρ.symm_apply_apply i.1)
        right_inv := fun j ↦ Subtype.ext (ρ.apply_symm_apply j.1) }
    have hcard (k : Fin n) : Fintype.card { i : Fin n // i.1 < k.1 } = k.1 :=
      Fintype.card_congr
        { toFun := fun i ↦ ⟨i.1.1, i.2⟩, invFun := fun j ↦ ⟨⟨j.1, lt_trans j.2 k.2⟩, j.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin k.1)
    obtain rfl : k₁ = k₂ :=
      Fin.ext ((hcard k₁).symm.trans ((Fintype.card_congr eLt.symm).trans (hcard k₂)))
    refine Sigma.ext rfl (heq_of_eq ((symmetricTensorFunctor_mk_eq_iff ψ₁ ψ₂ _ _).2 ?_))
    let τ : Equiv.Perm (Fin k₁.1) :=
      { toFun := fun j ↦ ⟨(ρ ⟨j.1, lt_trans j.2 k₁.2⟩).1, (hlt_iff _).2 j.2⟩
        invFun := fun j ↦ ⟨(ρ.symm ⟨j.1, lt_trans j.2 k₁.2⟩).1,
          (hlt_iff (ρ.symm ⟨j.1, lt_trans j.2 k₁.2⟩)).1 (by rw [ρ.apply_symm_apply]; exact j.2)⟩
        left_inv := fun j ↦ Fin.ext (by simp)
        right_inv := fun j ↦ Fin.ext (by simp) }
    refine ⟨τ, funext fun j ↦ ?_, Quotient.sound ?_⟩
    · have hj : extendFinFun k₁ ψ₁ (ρ ⟨j.1, lt_trans j.2 k₁.2⟩) =
          extendFinFun k₁ ψ₂ ⟨j.1, lt_trans j.2 k₁.2⟩ :=
        congrFun hρ₁ ⟨j.1, lt_trans j.2 k₁.2⟩
      rw [extendFinFun_apply_lt k₁ ψ₁ ((hlt_iff ⟨j.1, lt_trans j.2 k₁.2⟩).2 j.2),
        extendFinFun_apply_lt k₁ ψ₂ j.2] at hj
      exact Sum.inl.inj hj
    · let σ : Equiv.Perm (Fin n) := (extendFinPerm n k₁ τ)⁻¹ * ρ
      have hfix : ∀ i : Fin n, i.1 < k₁.1 → σ i = i := fun i hi ↦ by
        simp only [σ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        exact (extendFinPerm n k₁ τ).symm_apply_eq.mpr
          (Fin.ext (by simp [extendFinPerm_apply_lt n k₁ τ hi, τ]))
      refine ⟨σ, hfix, ?_⟩
      rw [hρ₂, ← mul_smul, ← commute_extendFinPerm_of_fix_lt τ hfix]
      dsimp only [σ]; rw [← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨q, hq⟩
    refine Quotient.inductionOn' q (fun (p : (Fin n → X ⊕ PUnit.{u + 1}) × C) hq ↦ ?_) hq
    rcases p with ⟨φ, c⟩
    classical
    have hsup : shiftSupport φ ≠ Set.univ := (not_mem_range_tensor_inl_iff φ c).1 hq
    let s : Finset (Fin n) := Finset.univ.filter (· ∈ shiftSupport φ)
    have hs_eq : (s : Set (Fin n)) = shiftSupport φ := by ext i; simp [s]
    have hlt : s.card < n := by
      refine lt_of_le_of_ne (by simpa using s.card_le_univ) fun hc ↦ hsup ?_
      have huniv : s = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hc)
      rw [← hs_eq, huniv]; simp
    let k : Fin n := ⟨s.card, hlt⟩
    let eLt : (finLtSubset k).1 ≃ Fin k.1 :=
      { toFun := fun i ↦ ⟨i.1.1, i.2⟩, invFun := fun j ↦ ⟨⟨j.1, lt_trans j.2 k.2⟩, j.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcardS : Fintype.card (shiftSupport φ) = k.1 :=
      (Fintype.card_congr
        { toFun := fun i ↦ ⟨i.1, Finset.mem_coe.mp ((Set.ext_iff.mp hs_eq i.1).mpr i.2)⟩
          invFun := fun i ↦ ⟨i.1, (Set.ext_iff.mp hs_eq i.1).mp (Finset.mem_coe.mpr i.2)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans (Fintype.card_coe s)
    have hcardLt : Fintype.card (finLtSubset k).1 = k.1 :=
      (Fintype.card_congr eLt).trans (Fintype.card_fin k.1)
    obtain ⟨ρ, hρ⟩ := (exists_perm_image_eq_iff (S := (finLtSubset k).1)
        (T := shiftSupport φ)).mpr
      ⟨⟨Fintype.equivOfCardEq (hcardLt.trans hcardS.symm)⟩,
       ⟨Fintype.equivOfCardEq (by
         have h1 := Fintype.card_compl_set (finLtSubset k).1
         have h2 := Fintype.card_compl_set (shiftSupport φ)
         rw [hcardLt] at h1; rw [hcardS] at h2; exact h1.trans h2.symm)⟩⟩
    have hmem : ∀ j : Fin k.1, ρ ⟨j.1, lt_trans j.2 k.2⟩ ∈ shiftSupport φ := fun j ↦
      (Set.ext_iff.mp hρ _).mp ⟨⟨j.1, lt_trans j.2 k.2⟩, j.2, rfl⟩
    let ψ : Fin k.1 → X := fun j ↦ shiftRestrict φ ⟨ρ ⟨j.1, lt_trans j.2 k.2⟩, hmem j⟩
    let qc : speciesFinQuot n C k := Quotient.mk (finFixLtSetoid n C k) (ρ⁻¹ • c)
    let qk : (@symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k.1)) _ (Fin k.1) _
        (speciesFinQuot n C k) (instMulActionSpeciesFinQuot n C k)).obj X :=
      Quotient.mk _ (ψ, qc)
    refine ⟨⟨k, qk⟩,
      Subtype.ext ((symmetricTensorFunctor_mk_eq_iff (extendFinFun k ψ) φ (ρ⁻¹ • c) c).2
        ⟨ρ⁻¹, funext fun i ↦ ?_, rfl⟩)⟩
    have him : (ρ⁻¹ • i).1 < k.1 ↔ i ∈ shiftSupport φ :=
      (smul_mem_iff_of_image_eq hρ (ρ⁻¹ • i)).symm.trans (by rw [smul_inv_smul])
    by_cases hi : i ∈ shiftSupport φ
    · have hri : (ρ⁻¹ • i).1 < k.1 := him.2 hi
      rw [extendFinFun_apply_lt k ψ hri]
      exact (congrArg Sum.inl (by dsimp [ψ]; simp)).trans
        (inl_shiftRestrict_eq φ ⟨i, hi⟩)
    · have hri : ¬ (ρ⁻¹ • i).1 < k.1 := mt him.1 hi
      rw [extendFinFun_apply_not_lt k ψ hri]
      rcases hφi : φ i with _ | ⟨⟩
      · exact False.elim (hi ((mem_shiftSupport_iff φ i).2 (by simp [hφi])))
      · rfl

/-- Pointwise equivalence decomposing `delta (symmetricTensorFunctor (Perm (Fin n)) (Fin n) C)`
into the finite sum over `k : Fin n` of `X^k ⊗_{S_k} C_k` (`\label{Prop-Analytic}`,
`Section4.tex:234–347`). -/
noncomputable def deltaSymmetricTensorFinEquiv (n : ℕ) (C : Type u)
    [MulAction (Equiv.Perm (Fin n)) C] (X : Type u) :
    (delta (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) (Fin n) C)).obj X ≃
      Σ k : Fin n, (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k.1)) (Fin k.1)
        (speciesFinQuot n C k)).obj X :=
  (Equiv.ofBijective _ (finTensorDeltaFwd_bijective n C X)).symm

/-- Naturality of `(deltaSymmetricTensorFinEquiv n C _).symm`. -/
lemma deltaSymmetricTensorFinEquiv_symm_naturality (n : ℕ) (C : Type u)
    [MulAction (Equiv.Perm (Fin n)) C] {X Y : Type u} (f : X ⟶ Y) (k : Fin n)
    (q : (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k.1)) (Fin k.1)
      (speciesFinQuot n C k)).obj X) :
    (delta (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) (Fin n) C)).map f
        ((deltaSymmetricTensorFinEquiv n C X).symm ⟨k, q⟩) =
      (deltaSymmetricTensorFinEquiv n C Y).symm
        ⟨k, (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k.1)) (Fin k.1)
          (speciesFinQuot n C k)).map f q⟩ := by
  refine Quotient.inductionOn' q fun ⟨ψ, qc⟩ ↦ ?_
  induction qc using Quotient.inductionOn' with | h c =>
  apply Subtype.ext
  exact congrArg (Quotient.mk _)
    (Prod.ext (sumMap_comp_shiftExtend f (finLtSubset k).1 fun i ↦ ψ ⟨i.1, i.2⟩) rfl)

/-- Natural isomorphism $\Delta[X^n \otimes_{S_n} C] \cong \sum_{k=0}^{n-1} X^k \otimes_{S_k} C_k$
(`\label{Prop-Analytic}`, `Section4.tex:234–347`). -/
noncomputable def deltaSymmetricTensorFinIso (n : ℕ) (C : Type u)
    [MulAction (Equiv.Perm (Fin n)) C] :
    delta (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) (Fin n) C) ≅
      ∐ fun k : Fin n ↦ symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k.1)) (Fin k.1)
        (speciesFinQuot n C k) :=
  sigmaIsoCoprod
    (fun k : Fin n ↦ symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k.1)) (Fin k.1)
      (speciesFinQuot n C k))
    (delta (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) (Fin n) C))
    (fun X ↦ (deltaSymmetricTensorFinEquiv n C X).symm)
    fun {_ _} f k q ↦ deltaSymmetricTensorFinEquiv_symm_naturality n C f k q

/-- Proposition (`\label{Prop-Analytic}`, `Section4.tex:234–245`): for any left $S_n$-set $C$,
there exist left $S_k$-sets $C_k$ ($0 \le k < n$) with
$\Delta[X^n \otimes_{S_n} C] \cong \sum_{k=0}^{n-1} X^k \otimes_{S_k} C_k$. -/
theorem prop_analytic (n : ℕ) (C : Type u) [MulAction (Equiv.Perm (Fin n)) C] :
    ∃ (C' : Fin n → Type u) (_ : ∀ k, MulAction (Equiv.Perm (Fin k.1)) (C' k)),
      Nonempty (delta (symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) (Fin n) C) ≅
        ∐ fun k : Fin n ↦
          symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k.1)) (Fin k.1) (C' k)) :=
  ⟨speciesFinQuot n C, inferInstance, ⟨deltaSymmetricTensorFinIso n C⟩⟩

/-- Coefficient `S_k`-set `∑_{l > k} C(l)_k` of the difference species of `C : Species`
(`\label{Cor-Analytic}`, `Section4.tex:360–362`). -/
@[expose] def diffSpeciesCoeff (C : Species.{u}) (k : ℕ) : Type u :=
  Σ l : { m : ℕ // k < m },
    @speciesFinQuot l.1 (C.obj (TauCeti.FiniteBijection.mk l.1)) (speciesMulAction C l.1)
      ⟨k, l.2⟩

/-- Left `S_k`-action on the `(l, k)` summand of `diffSpeciesCoeff C k`. -/
@[expose, instance_reducible]
def coeffTermAction (C : Species.{u}) (k l : ℕ) (hl : k < l) :
    MulAction (Equiv.Perm (Fin k))
      (@speciesFinQuot l (C.obj (TauCeti.FiniteBijection.mk l)) (speciesMulAction C l) ⟨k, hl⟩) :=
  @instMulActionSpeciesFinQuot l (C.obj (TauCeti.FiniteBijection.mk l))
    (speciesMulAction C l) ⟨k, hl⟩

/-- Componentwise left `S_k`-action on `diffSpeciesCoeff C k`. -/
instance instMulActionDiffSpeciesCoeff (C : Species.{u}) (k : ℕ) :
    MulAction (Equiv.Perm (Fin k)) (diffSpeciesCoeff C k) where
  smul τ p := ⟨p.1, (coeffTermAction C k p.1.1 p.1.2).smul τ p.2⟩
  one_smul := fun ⟨⟨l, hl⟩, x⟩ ↦
    Sigma.ext rfl (heq_of_eq ((coeffTermAction C k l hl).one_smul x))
  mul_smul τ₁ τ₂ := fun ⟨⟨l, hl⟩, x⟩ ↦
    Sigma.ext rfl (heq_of_eq ((coeffTermAction C k l hl).mul_smul τ₁ τ₂ x))

/-- Difference Joyal species `ΔC : Species` sending `k` to `∑_{l > k} C(l)_k`
(`\label{Cor-Analytic}`, `Section4.tex:360–362`). -/
@[expose] def diffSpecies (C : Species.{u}) : Species.{u} :=
  Species.ofSeq (diffSpeciesCoeff C)

private noncomputable def deltaSigmaSymmetricTensorIso (C : Species.{u}) :
    delta (sigmaSymmetricTensorFunctor C) ≅ sigmaSymmetricTensorFunctor (diffSpecies C) := by
  have : IsTaut (sigmaSymmetricTensorFunctor C) :=
    (isTaut_iff_of_iso (analyticFunctorIsoSigmaTensor C).symm).2 (isTaut_analyticFunctor C)
  let F (n : ℕ) : Type u ⥤ Type u :=
    @symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) _ (Fin n) _
      (C.obj (TauCeti.FiniteBijection.mk n)) (speciesMulAction C n)
  let eCoeff (k : ℕ) (X : Type u) :=
    (@symmetricTensorEquivOfEquiv (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) _ _ (Fin k) (Fin k)
      _ _ ((diffSpecies C).obj (TauCeti.FiniteBijection.mk k)) (diffSpeciesCoeff C k)
      (speciesMulAction (diffSpecies C) k) (instMulActionDiffSpeciesCoeff C k)
      (MulEquiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ _ ↦ rfl)
      (fun σ c ↦ (@Species.ofSeq_map_self (diffSpeciesCoeff C)
        (instMulActionDiffSpeciesCoeff C) k σ c).symm) X).trans
      (@symmetricTensorSigmaEquiv (Equiv.Perm (Fin k)) _ (Fin k) _ { m : ℕ // k < m }
        (fun l ↦ @speciesFinQuot l.1 (C.obj (TauCeti.FiniteBijection.mk l.1))
          (speciesMulAction C l.1) ⟨k, l.2⟩)
        (fun l ↦ coeffTermAction C k l.1 l.2)
        (instMulActionDiffSpeciesCoeff C k) (fun _ _ _ ↦ rfl) X)
  let swap (X : Type u) :
      (Σ k : ℕ, Σ l : { m : ℕ // k < m },
        (@symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k)) _ (Fin k) _
          (@speciesFinQuot l.1 (C.obj (TauCeti.FiniteBijection.mk l.1))
            (speciesMulAction C l.1) ⟨k, l.2⟩)
          (@instMulActionSpeciesFinQuot l.1 _ (speciesMulAction C l.1) ⟨k, l.2⟩)).obj X) ≃
      (Σ n : ℕ, Σ k : Fin n,
        (@symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin k.1)) _ (Fin k.1) _
          (@speciesFinQuot n (C.obj (TauCeti.FiniteBijection.mk n))
            (speciesMulAction C n) k)
          (@instMulActionSpeciesFinQuot n _ (speciesMulAction C n) k)).obj X) :=
    { toFun := fun ⟨k, ⟨n, hkn⟩, q⟩ ↦ ⟨n, ⟨k, hkn⟩, q⟩
      invFun := fun ⟨n, ⟨k, hkn⟩, q⟩ ↦ ⟨k, ⟨n, hkn⟩, q⟩
      left_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl }
  let e₂ (X : Type u) :
      (sigmaSymmetricTensorFunctor (diffSpecies C)).obj X ≃ Σ n : ℕ, (delta (F n)).obj X :=
    ((Equiv.sigmaCongrRight fun k ↦ eCoeff k X).trans (swap X)).trans
      (Equiv.sigmaCongrRight fun n ↦
        (@deltaSymmetricTensorFinEquiv n (C.obj (TauCeti.FiniteBijection.mk n))
          (speciesMulAction C n) X).symm)
  refine deltaOfSigmaEquiv F (sigmaSymmetricTensorFunctor C)
    (sigmaSymmetricTensorFunctor (diffSpecies C))
    (fun _ ↦ Equiv.refl _) (fun _ _ _ ↦ rfl) e₂ fun {X Y} f ⟨k, q⟩ ↦ ?_
  induction q using Quotient.inductionOn' with | h r =>
  rcases r with ⟨φ, ⟨⟨n, hkn⟩, c₀⟩⟩
  let kFin : Fin n := ⟨k, hkn⟩
  let qk : (@symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin kFin.1)) _ (Fin kFin.1) _
      (@speciesFinQuot n (C.obj (TauCeti.FiniteBijection.mk n)) (speciesMulAction C n) kFin)
      (@instMulActionSpeciesFinQuot n _ (speciesMulAction C n) kFin)).obj X :=
    Quotient.mk _ (φ, c₀)
  change e₂ Y _ = ⟨n, (delta (F n)).map f
    ((@deltaSymmetricTensorFinEquiv n (C.obj (TauCeti.FiniteBijection.mk n))
      (speciesMulAction C n) X).symm ⟨kFin, qk⟩)⟩
  rw [@deltaSymmetricTensorFinEquiv_symm_naturality n (C.obj (TauCeti.FiniteBijection.mk n))
    (speciesMulAction C n) X Y f kFin qk]
  rfl

/-- Natural isomorphism $\Delta[\widetilde{C}] \cong \widetilde{\Delta C}$
(`\label{Cor-Analytic}`, `Section4.tex:351–379`). -/
noncomputable def deltaAnalyticFunctorIso (C : Species.{u}) :
    delta (analyticFunctor C) ≅ analyticFunctor (diffSpecies C) :=
  deltaMapIso (analyticFunctorIsoSigmaTensor C) ≪≫ deltaSigmaSymmetricTensorIso C ≪≫
    (analyticFunctorIsoSigmaTensor (diffSpecies C)).symm

/-- Corollary (`\label{Cor-Analytic}`, `Section4.tex:351–379`): the class of classical analytic
functors is closed under `delta`. -/
theorem analyticFunctor_delta_closed (C : Species.{u}) :
    ∃ C' : Species.{u}, Nonempty (delta (analyticFunctor C) ≅ analyticFunctor C') :=
  ⟨diffSpecies C, ⟨deltaAnalyticFunctorIso C⟩⟩

end FiniteAnalyticDifferences

section ProperPowersetCoend
universe u

/-- Object of the proper powerset groupoid $\mathbb{P}(A)$, wrapping `ProperSubset A`
(`Section4.tex:390–400`). -/
@[ext] structure ProperPowerset (A : Type u) : Type u where
  /-- Underlying proper subset $A_0 \subsetneq A$. -/
  toProperSubset : ProperSubset A

/-- Groupoid structure on `ProperPowerset A` whose morphisms $A_0 \to B_0$ are permutations
$\sigma \in S_A$ satisfying $\sigma A_0 = B_0$ (`Section4.tex:390–400`). -/
instance instGroupoidProperPowerset (A : Type u) : Groupoid (ProperPowerset A) where
  Hom A₀ B₀ := { σ : Equiv.Perm A // (σ • ·) '' A₀.1.1 = B₀.1.1 }
  id A₀ := ⟨1, by ext a; simp⟩
  comp f g := ⟨g.1 * f.1, by
    ext a; simp only [Set.mem_image, Equiv.Perm.smul_def, Equiv.Perm.mul_apply]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (Set.ext_iff.mp g.2 (g.1 (f.1 x))).mp
      ⟨f.1 x, (Set.ext_iff.mp f.2 (f.1 x)).mp ⟨x, hx, rfl⟩, rfl⟩, fun ha ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := (Set.ext_iff.mp g.2 a).mpr ha
    obtain ⟨x, hx, hyx⟩ := (Set.ext_iff.mp f.2 y).mpr hy
    exact ⟨x, hx, congrArg g.1 hyx⟩⟩
  inv f := ⟨f.1⁻¹, by
    ext a; simp only [Set.mem_image, Equiv.Perm.smul_def]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (smul_mem_iff_of_image_eq f.2 (f.1⁻¹ x)).1 ?_,
      fun ha ↦ ⟨f.1 a, (Set.ext_iff.mp f.2 (f.1 a)).mp ⟨a, ha, rfl⟩, by simp⟩⟩
    simpa [Equiv.Perm.smul_def] using hx⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

/-- Extensionality for morphisms in `ProperPowerset A`. -/
@[ext] lemma properPowerset_hom_ext {A : Type u} {A₀ B₀ : ProperPowerset A} {f g : A₀ ⟶ B₀}
    (h : f.1 = g.1) : f = g := Subtype.ext h

/-- Underlying permutation of an identity morphism in `ProperPowerset A`. -/
@[simp] lemma properPowerset_id_val {A : Type u} (A₀ : ProperPowerset A) :
    (𝟙 A₀ : A₀ ⟶ A₀).1 = 1 := rfl

/-- Underlying permutation of a composite morphism in `ProperPowerset A`. -/
@[simp] lemma properPowerset_comp_val {A : Type u} {A₀ B₀ C₀ : ProperPowerset A}
    (f : A₀ ⟶ B₀) (g : B₀ ⟶ C₀) : (f ≫ g).1 = g.1 * f.1 := rfl

/-- Underlying permutation of an inverse morphism in `ProperPowerset A`. -/
@[simp] lemma properPowerset_inv_val {A : Type u} {A₀ B₀ : ProperPowerset A} (f : A₀ ⟶ B₀) :
    (Groupoid.inv f).1 = f.1⁻¹ := rfl

/-- Contravariant power functor $X^{(-)} : \mathbb{P}(A)^{\mathrm{op}} \to \mathbf{Set}$
(`Section4.tex:402–435`). -/
@[expose] def properPowersetPowerFunctor (A : Type u) (X : Type u) :
    (ProperPowerset A)ᵒᵖ ⥤ Type u where
  obj A₀ := (unop A₀).1.1 → X
  map σ := ↾fun g a ↦ g ⟨σ.unop.1 a.1,
    (Set.ext_iff.mp σ.unop.2 (σ.unop.1 a.1)).mp ⟨a.1, a.2, rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object evaluation of `properPowersetPowerFunctor`. -/
lemma properPowersetPowerFunctor_obj (A X : Type u) (A₀ : (ProperPowerset A)ᵒᵖ) :
    (properPowersetPowerFunctor A X).obj A₀ = ((unop A₀).1.1 → X) := rfl

/-- Morphism evaluation of `properPowersetPowerFunctor`. -/
@[simp] lemma properPowersetPowerFunctor_map_apply (A X : Type u) {A₀ B₀ : ProperPowerset A}
    (σ : A₀ ⟶ B₀) (g : B₀.1.1 → X) (a : A₀.1.1) :
    (properPowersetPowerFunctor A X).map σ.op g a =
      g ⟨σ.1 a.1, (Set.ext_iff.mp σ.2 (σ.1 a.1)).mp ⟨a.1, a.2, rfl⟩⟩ := rfl

/-- Covariant coefficient functor $\overline{C} : \mathbb{P}(A) \to \mathbf{Set}$
(`Section4.tex:437–451`). -/
@[expose] def properPowersetCoeffFunctor (A C : Type u) [MulAction (Equiv.Perm A) C] :
    ProperPowerset A ⥤ Type u where
  obj _ := C
  map σ := ↾fun c ↦ σ.1 • c
  map_id _ := by ext c; simp
  map_comp _ _ := by ext c; simp [mul_smul]

/-- Object evaluation of `properPowersetCoeffFunctor`. -/
lemma properPowersetCoeffFunctor_obj (A C : Type u) [MulAction (Equiv.Perm A) C]
    (A₀ : ProperPowerset A) : (properPowersetCoeffFunctor A C).obj A₀ = C := rfl

/-- Morphism evaluation of `properPowersetCoeffFunctor`. -/
@[simp] lemma properPowersetCoeffFunctor_map_apply (A C : Type u) [MulAction (Equiv.Perm A) C]
    {A₀ B₀ : ProperPowerset A} (σ : A₀ ⟶ B₀) (c : C) :
    (properPowersetCoeffFunctor A C).map σ c = σ.1 • c := rfl

/-- Coend bifunctor $(B_0, A_0) \mapsto X^{B_0} \times \overline{C}(A_0)$ on $\mathbb{P}(A)$
(`Section4.tex:457–459`). -/
@[expose] def properPowersetCoendBifunctor (A C X : Type u) [MulAction (Equiv.Perm A) C] :
    (ProperPowerset A)ᵒᵖ ⥤ ProperPowerset A ⥤ Type u where
  obj B₀ :=
    { obj := fun _ ↦ ((unop B₀).1.1 → X) × C
      map := fun σ ↦ ↾fun p ↦ (p.1, σ.1 • p.2)
      map_id := fun _ ↦ by ext ⟨_, _⟩ <;> simp
      map_comp := fun _ _ ↦ by ext ⟨_, _⟩ <;> simp [mul_smul] }
  map τ :=
    { app := fun _ ↦ ↾fun p ↦ ((properPowersetPowerFunctor A X).map τ p.1, p.2)
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := by ext _ ⟨_, _⟩ <;> rfl
  map_comp _ _ := by ext _ ⟨_, _⟩ <;> rfl

/-- Object evaluation of `properPowersetCoendBifunctor`. -/
lemma properPowersetCoendBifunctor_obj_obj (A C X : Type u) [MulAction (Equiv.Perm A) C]
    (B₀ : (ProperPowerset A)ᵒᵖ) (A₀ : ProperPowerset A) :
    ((properPowersetCoendBifunctor A C X).obj B₀).obj A₀ = (((unop B₀).1.1 → X) × C) := rfl

/-- Covariant morphism action of `properPowersetCoendBifunctor`. -/
@[simp] lemma properPowersetCoendBifunctor_obj_map_apply (A C X : Type u)
    [MulAction (Equiv.Perm A) C] (B₀ : (ProperPowerset A)ᵒᵖ) {A₀ A₁ : ProperPowerset A}
    (σ : A₀ ⟶ A₁) (g : (unop B₀).1.1 → X) (c : C) :
    ((properPowersetCoendBifunctor A C X).obj B₀).map σ (g, c) = (g, σ.1 • c) := rfl

/-- Contravariant morphism action of `properPowersetCoendBifunctor`. -/
@[simp] lemma properPowersetCoendBifunctor_map_app_apply (A C X : Type u)
    [MulAction (Equiv.Perm A) C] {B₀ B₁ : ProperPowerset A} (τ : B₀ ⟶ B₁)
    (A₀ : ProperPowerset A) (g : B₁.1.1 → X) (c : C) :
    ((properPowersetCoendBifunctor A C X).map τ.op).app A₀ (g, c) =
      ((properPowersetPowerFunctor A X).map τ.op g, c) := rfl

/-- Natural transformation `properPowersetCoendBifunctor A C X ⟶ properPowersetCoendBifunctor A C Y`
induced by `f : X ⟶ Y`. -/
@[expose] def properPowersetCoendBifunctorMap (A C : Type u) [MulAction (Equiv.Perm A) C]
    {X Y : Type u} (f : X ⟶ Y) :
    properPowersetCoendBifunctor A C X ⟶ properPowersetCoendBifunctor A C Y where
  app _ := { app := fun _ ↦ ↾fun p ↦ (f ∘ p.1, p.2), naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := by ext _ _; rfl

/-- Endofunctor $X \mapsto \int^{A_0 \in \mathbb{P}(A)} X^{A_0} \times \overline{C}(A_0)$ on
`Type u` (`Section4.tex:457–459`). -/
@[expose] def properPowersetCoendFunctor (A C : Type u)
    [MulAction (Equiv.Perm A) C] : Type u ⥤ Type u where
  obj X := Limits.Types.coend (properPowersetCoendBifunctor A C X)
  map {X Y} f := ↾Quot.map (fun ⟨A₀, g, c⟩ ↦ ⟨A₀, (f ∘ g, c)⟩)
    fun ⟨A₀, g₁, c₁⟩ ⟨B₀, g₂, c₂⟩ h ↦ by
      obtain ⟨σ, ⟨z₁, z₂⟩, h₁, h₂⟩ := (Limits.Types.coendRel_iff
        (properPowersetCoendBifunctor A C X) A₀ B₀ (g₁, c₁) (g₂, c₂)).1 h
      have hc₁ : z₂ = c₁ := congrArg Prod.snd h₁
      have hz₁ : z₁ = g₂ := congrArg Prod.fst h₂
      have hc₂ : σ.1 • z₂ = c₂ := congrArg Prod.snd h₂
      refine (Limits.Types.coendRel_iff
        (properPowersetCoendBifunctor A C Y) A₀ B₀ (f ∘ g₁, c₁) (f ∘ g₂, c₂)).2
        ⟨σ, (f ∘ z₁, z₂), Prod.ext ?_ hc₁, Prod.ext (congrArg (f ∘ ·) hz₁) hc₂⟩
      exact funext fun a ↦ congrArg f (congrFun (congrArg Prod.fst h₁) a)
  map_id _ := ConcreteCategory.hom_ext _ _ (Quot.ind fun ⟨_, _, _⟩ ↦ rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (Quot.ind fun ⟨_, _, _⟩ ↦ rfl)

private lemma not_mem_range_perm_tensor_inl_iff {A C : Type u} [MulAction (Equiv.Perm A) C]
    {X : Type u} (φ : A → X ⊕ PUnit.{u + 1}) (c : C) :
    Quotient.mk (tensorOrbitSetoid (Equiv.Perm A) A C (X ⊕ PUnit.{u + 1})) (φ, c) ∉
      Set.range ((symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C).map
        (shiftInclusion.app X)) ↔
      shiftSupport φ ≠ Set.univ := by
  refine ⟨fun hne huniv ↦ ?_, fun hne ⟨q, hq⟩ ↦ Quotient.inductionOn' q (fun r hr ↦ ?_) hq⟩
  · have hmem : ∀ a : A, ∃ x : X, φ a = Sum.inl x := fun a ↦
      Sum.isLeft_iff.mp ((mem_shiftSupport_iff φ a).mp (Set.eq_univ_iff_forall.mp huniv a))
    refine hne ⟨Quotient.mk _ (fun a ↦ (hmem a).choose, c),
      congrArg (Quotient.mk _) (Prod.ext (funext fun a ↦ (hmem a).choose_spec.symm) rfl)⟩
  · obtain ⟨σ, h₁, _⟩ := (symmetricTensorFunctor_mk_eq_iff (Sum.inl ∘ r.1) φ r.2 c).1 hr
    exact hne (Set.eq_univ_of_forall fun a ↦ (mem_shiftSupport_iff φ a).2
      (by rw [← congrFun h₁ a]; rfl))

private noncomputable def toCoendOpt (A C X : Type u) [MulAction (Equiv.Perm A) C] :
    (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C).obj (X ⊕ PUnit.{u + 1}) →
      Option (Limits.Types.coend (properPowersetCoendBifunctor A C X)) := by
  classical
  refine Quotient.lift (fun p ↦ if h : shiftSupport p.1 = Set.univ then none else
      some (Quot.mk (Limits.Types.coendRel (properPowersetCoendBifunctor A C X))
        ⟨ProperPowerset.mk ⟨shiftSupport p.1, h⟩, (shiftRestrict p.1, p.2)⟩))
    fun p₁ p₂ h ↦ ?_
  obtain ⟨σ, h₁, h₂⟩ := (tensorOrbitSetoid_iff' p₁ p₂).1 h
  have himg : (σ • ·) '' shiftSupport p₂.1 = shiftSupport p₁.1 := by
    ext a; simp only [Set.mem_image, Equiv.Perm.smul_def, mem_shiftSupport_iff]
    refine ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ (congrFun h₁ b ▸ hb), fun ha ↦ ⟨σ.symm a, ?_,
      σ.apply_symm_apply a⟩⟩
    have h1s : p₁.1 (σ (σ.symm a)) = p₂.1 (σ.symm a) := congrFun h₁ (σ.symm a)
    rw [← h1s, σ.apply_symm_apply]; exact ha
  by_cases h₂eq : shiftSupport p₂.1 = Set.univ
  · have h₁eq : shiftSupport p₁.1 = Set.univ := by
      rw [← himg, h₂eq]
      ext a
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨σ⁻¹ • a, trivial, smul_inv_smul σ a⟩⟩
    simp [h₁eq, h₂eq]
  · have h₁eq : shiftSupport p₁.1 ≠ Set.univ := fun huniv ↦ h₂eq <| Set.eq_univ_of_forall fun a ↦
      (smul_mem_iff_of_image_eq himg a).1 (by rw [huniv]; exact Set.mem_univ _)
    simp only [dite_eq_right h₁eq, dite_eq_right h₂eq]
    let A₀ : ProperPowerset A := ⟨⟨shiftSupport p₂.1, h₂eq⟩⟩
    let B₀ : ProperPowerset A := ⟨⟨shiftSupport p₁.1, h₁eq⟩⟩
    let σ₀ : A₀ ⟶ B₀ := ⟨σ, himg⟩
    refine congrArg some (Quot.sound ((Limits.Types.coendRel_iff
      (properPowersetCoendBifunctor A C X) A₀ B₀ (shiftRestrict p₂.1, p₂.2)
      (shiftRestrict p₁.1, p₁.2)).2
      ⟨σ₀, (shiftRestrict p₁.1, p₂.2), Prod.ext (funext fun a ↦ ?_) rfl,
        Prod.ext rfl h₂.symm⟩)).symm
    have hsum := (inl_shiftRestrict_eq p₁.1
        ⟨σ₀.1 a.1, (Set.ext_iff.mp σ₀.2 (σ₀.1 a.1)).mp ⟨a.1, a.2, rfl⟩⟩).trans
      ((congrFun h₁ a.1).trans (inl_shiftRestrict_eq p₂.1 a).symm)
    exact Sum.inl.inj hsum

private lemma toCoendOpt_mk_of_ne (A C X : Type u) [MulAction (Equiv.Perm A) C]
    (p : (A → X ⊕ PUnit.{u + 1}) × C) (hp : shiftSupport p.1 ≠ Set.univ) :
    toCoendOpt A C X (Quotient.mk (tensorOrbitSetoid (Equiv.Perm A) A C _) p) =
      some (Quot.mk (Limits.Types.coendRel (properPowersetCoendBifunctor A C X))
        ⟨ProperPowerset.mk ⟨shiftSupport p.1, hp⟩, (shiftRestrict p.1, p.2)⟩) := by
  unfold toCoendOpt
  change (if h : shiftSupport p.1 = Set.univ then none else _) = _
  split_ifs with h
  · exact absurd h hp
  · rfl

private lemma option_get_eq {α : Type*} {o : Option α} (h : o.isSome = true) {a : α}
    (ho : o = some a) : o.get h = a := by
  subst ho; rfl

private lemma toCoendOpt_isSome_of_mem_delta (A C X : Type u) [MulAction (Equiv.Perm A) C]
    (q : (delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C)).obj X) :
    (toCoendOpt A C X q.1).isSome = true := by
  obtain ⟨q₁, hq⟩ := q
  change (toCoendOpt A C X q₁).isSome = true
  refine Quotient.inductionOn' q₁ (fun (p : (A → X ⊕ PUnit.{u + 1}) × C) hq ↦ ?_) hq
  have hp : shiftSupport p.1 ≠ Set.univ := (not_mem_range_perm_tensor_inl_iff p.1 p.2).1 hq
  exact congrArg Option.isSome (toCoendOpt_mk_of_ne A C X p hp)

private noncomputable def deltaToCoend (A C X : Type u) [MulAction (Equiv.Perm A) C]
    (q : (delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C)).obj X) :
    Limits.Types.coend (properPowersetCoendBifunctor A C X) :=
  (toCoendOpt A C X q.1).get (toCoendOpt_isSome_of_mem_delta A C X q)

private lemma deltaToCoend_mk (A C X : Type u) [MulAction (Equiv.Perm A) C]
    (p : (A → X ⊕ PUnit.{u + 1}) × C)
    (hq : Quotient.mk (tensorOrbitSetoid (Equiv.Perm A) A C (X ⊕ PUnit.{u + 1})) p ∈
      (deltaSubfunctor (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C)).obj X)
    (hp : shiftSupport p.1 ≠ Set.univ) :
    deltaToCoend A C X
        ⟨Quotient.mk (tensorOrbitSetoid (Equiv.Perm A) A C (X ⊕ PUnit.{u + 1})) p, hq⟩ =
      Quot.mk (Limits.Types.coendRel (properPowersetCoendBifunctor A C X))
        ⟨ProperPowerset.mk ⟨shiftSupport p.1, hp⟩, (shiftRestrict p.1, p.2)⟩ :=
  option_get_eq (toCoendOpt_isSome_of_mem_delta A C X ⟨_, hq⟩)
    (toCoendOpt_mk_of_ne A C X p hp)

private noncomputable def coendToDelta (A C X : Type u) [MulAction (Equiv.Perm A) C] :
    Limits.Types.coend (properPowersetCoendBifunctor A C X) →
      (delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C)).obj X :=
  Quot.lift (fun ⟨A₀, g, c⟩ ↦
    ⟨Quotient.mk _ (shiftExtend A₀.1.1 g, c), (not_mem_range_perm_tensor_inl_iff _ c).2
      (by rw [shiftSupport_shiftExtend]; exact A₀.1.2)⟩) fun ⟨A₀, f₀, c⟩ ⟨B₀, g₀, d⟩ h ↦ by
    obtain ⟨σ, ⟨y₁, y₂⟩, h₁, h₂⟩ := (Limits.Types.coendRel_iff
      (properPowersetCoendBifunctor A C X) A₀ B₀ (f₀, c) (g₀, d)).1 h
    have hy₁ : y₁ = g₀ := congrArg Prod.fst h₂
    have hc : y₂ = c := congrArg Prod.snd h₁
    have hd : σ.1 • c = d := hc ▸ congrArg Prod.snd h₂
    have hf₀ : (properPowersetPowerFunctor A X).map σ.op g₀ = f₀ :=
      hy₁ ▸ congrArg Prod.fst h₁
    refine Subtype.ext ((symmetricTensorFunctor_mk_eq_iff _ _ _ _).2 ⟨σ.1⁻¹, funext fun b ↦ ?_,
      hd ▸ (inv_smul_smul σ.1 c).symm⟩)
    change shiftExtend A₀.1.1 f₀ (σ.1⁻¹ b) = shiftExtend B₀.1.1 g₀ b
    have hmem : σ.1⁻¹ b ∈ A₀.1.1 ↔ b ∈ B₀.1.1 :=
      (smul_mem_iff_of_image_eq σ.2 (σ.1⁻¹ b)).symm.trans (by simp)
    by_cases hb : b ∈ B₀.1.1
    · rw [shiftExtend_of_mem _ _ (hmem.2 hb), shiftExtend_of_mem _ _ hb]
      exact congrArg Sum.inl ((congrFun hf₀ ⟨σ.1⁻¹ b, hmem.2 hb⟩).symm.trans
        (congrArg g₀ (Subtype.ext (by simp))))
    · rw [shiftExtend_of_notMem _ _ (mt hmem.1 hb), shiftExtend_of_notMem _ _ hb]

/-- Pointwise equivalence between `Δ[X^A ⊗_{S_A} C]` and the coend
`∫^{A₀ ∈ ℙ(A)} X^{A₀} × C` (`Section4.tex:454–509`). -/
noncomputable def deltaSymmetricTensorObjEquivCoend (A C X : Type u)
    [MulAction (Equiv.Perm A) C] :
    (delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C)).obj X ≃
      Limits.Types.coend (properPowersetCoendBifunctor A C X) where
  toFun := deltaToCoend A C X
  invFun := coendToDelta A C X
  left_inv q := by
    obtain ⟨q₁, hq⟩ := q
    apply Subtype.ext
    refine Quotient.inductionOn' q₁ (fun (p : (A → X ⊕ PUnit.{u + 1}) × C) hq ↦ ?_) hq
    have hp : shiftSupport p.1 ≠ Set.univ := (not_mem_range_perm_tensor_inl_iff p.1 p.2).1 hq
    exact (congrArg (fun z ↦ (coendToDelta A C X z).1) (deltaToCoend_mk A C X p hq hp)).trans
      (congrArg (Quotient.mk (tensorOrbitSetoid (Equiv.Perm A) A C (X ⊕ PUnit.{u + 1})))
        (Prod.ext (shiftExtend_shiftRestrict p.1) rfl))
  right_inv z := by
    refine Quot.inductionOn z fun ⟨A₀, g, c⟩ ↦ ?_
    have hsup : shiftSupport (shiftExtend A₀.1.1 g) ≠ Set.univ := by
      rw [shiftSupport_shiftExtend]; exact A₀.1.2
    let A₀' : ProperPowerset A := ⟨⟨shiftSupport (shiftExtend A₀.1.1 g), hsup⟩⟩
    let σ₀ : A₀' ⟶ A₀ := ⟨1, by ext a; simp [A₀']⟩
    have hget := deltaToCoend_mk A C X (shiftExtend A₀.1.1 g, c)
      ((not_mem_range_perm_tensor_inl_iff (shiftExtend A₀.1.1 g) c).2 hsup) hsup
    refine hget.trans (Quot.sound ((Limits.Types.coendRel_iff
      (properPowersetCoendBifunctor A C X) A₀' A₀ _ (g, c)).2
      ⟨σ₀, (g, c), Prod.ext ?_ rfl, Prod.ext rfl (one_smul _ c)⟩))
    funext a
    have hmemA : a.1 ∈ A₀.1.1 := by
      have ha2 : a.1 ∈ shiftSupport (shiftExtend A₀.1.1 g) := a.2
      rwa [shiftSupport_shiftExtend A₀.1.1 g] at ha2
    have hsum := (shiftExtend_of_mem A₀.1.1 g hmemA).symm.trans
      (inl_shiftRestrict_eq (shiftExtend A₀.1.1 g) a).symm
    exact (congrArg g (Subtype.ext rfl)).trans (Sum.inl.inj hsum)

/-- Pointwise isomorphism `(delta (symmetricTensorFunctor (Perm A) A C)).obj X ≅ coend ...`
(`Section4.tex:454–509`). -/
noncomputable def deltaSymmetricTensorObjIsoCoend (A C X : Type u)
    [MulAction (Equiv.Perm A) C] :
    (delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C)).obj X ≅
      (properPowersetCoendFunctor A C).obj X :=
  (deltaSymmetricTensorObjEquivCoend A C X).toIso

/-- Naturality of `deltaSymmetricTensorObjIsoCoend` in `X`. -/
lemma deltaSymmetricTensorObjIsoCoend_naturality (A C : Type u) [MulAction (Equiv.Perm A) C]
    {X Y : Type u} (f : X ⟶ Y) :
    (deltaSymmetricTensorObjIsoCoend A C X).inv ≫
        (delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C)).map f =
      (properPowersetCoendFunctor A C).map f ≫ (deltaSymmetricTensorObjIsoCoend A C Y).inv := by
  refine ConcreteCategory.hom_ext _ _ (Quot.ind fun ⟨A₀, g, c⟩ ↦ Subtype.ext ?_)
  exact congrArg (Quotient.mk _) (Prod.ext (sumMap_comp_shiftExtend f A₀.1.1 g) rfl)

/-- Natural isomorphism `delta (symmetricTensorFunctor (Perm A) A C) ≅
properPowersetCoendFunctor A C` (`Section4.tex:454–509`). -/
noncomputable def deltaSymmetricTensorIsoCoend (A C : Type u) [MulAction (Equiv.Perm A) C] :
    delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C) ≅
      properPowersetCoendFunctor A C :=
  NatIso.ofComponents (fun X ↦ deltaSymmetricTensorObjIsoCoend A C X) fun {X Y} f ↦ by
    rw [← cancel_epi (deltaSymmetricTensorObjIsoCoend A C X).inv]
    have hL : (deltaSymmetricTensorObjIsoCoend A C X).inv ≫
        ((delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C)).map f ≫
          (deltaSymmetricTensorObjIsoCoend A C Y).hom) =
        (properPowersetCoendFunctor A C).map f := by
      rw [← Category.assoc, deltaSymmetricTensorObjIsoCoend_naturality A C f,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hR : (deltaSymmetricTensorObjIsoCoend A C X).inv ≫
        ((deltaSymmetricTensorObjIsoCoend A C X).hom ≫
          (properPowersetCoendFunctor A C).map f) =
        (properPowersetCoendFunctor A C).map f := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact hL.trans hR.symm

end ProperPowersetCoend

section SkeletonAndGeneralizedAnalytic
universe w v u

/-- Product decomposition of the stabilizer of a proper subset `B` under `Equiv.Perm A`:
$\mathrm{Stab}(B) \cong S_B \times S_{B^c}$ (`Section4.tex:528–531`). -/
noncomputable def properSubsetStabilizerEquivProd (A : Type v) (B : ProperSubset A) :
    ProperSubsetStabilizer (Equiv.Perm A) B ≃* Equiv.Perm B.1 × Equiv.Perm ↥(B.1ᶜ) where
  toFun g :=
    have hg := mem_properSubsetStabilizer_iff.mp g.2
    ({ toFun := fun b ↦ ⟨g.1 b.1, (Set.ext_iff.mp hg (g.1 b.1)).mp ⟨b.1, b.2, rfl⟩⟩
       invFun := fun b ↦ ⟨g.1.symm b.1,
         (smul_mem_iff_of_image_eq hg (g.1.symm b.1)).1 (by simp [Equiv.Perm.smul_def])⟩
       left_inv := fun b ↦ Subtype.ext (g.1.symm_apply_apply b.1)
       right_inv := fun b ↦ Subtype.ext (g.1.apply_symm_apply b.1) },
     { toFun := fun c ↦ ⟨g.1 c.1, fun hc ↦ c.2 ((smul_mem_iff_of_image_eq hg c.1).1 hc)⟩
       invFun := fun c ↦ ⟨g.1.symm c.1, fun hc ↦ c.2 <| by
         have h := (smul_mem_iff_of_image_eq hg (g.1.symm c.1)).2 hc
         simpa [Equiv.Perm.smul_def] using h⟩
       left_inv := fun c ↦ Subtype.ext (g.1.symm_apply_apply c.1)
       right_inv := fun c ↦ Subtype.ext (g.1.apply_symm_apply c.1) })
  invFun p :=
    ⟨(permOfSetEquiv p.1 p.2).1, mem_properSubsetStabilizer_iff.mpr (permOfSetEquiv p.1 p.2).2⟩
  left_inv g := Subtype.ext <| Equiv.ext fun a ↦ by
    classical by_cases ha : a ∈ B.1
    · exact permOfSetEquiv_apply_mem _ _ ⟨a, ha⟩
    · exact permOfSetEquiv_apply_compl _ _ ⟨a, ha⟩
  right_inv p := Prod.ext
    (Equiv.ext fun b ↦ Subtype.ext (permOfSetEquiv_apply_mem p.1 p.2 b))
    (Equiv.ext fun c ↦ Subtype.ext (permOfSetEquiv_apply_compl p.1 p.2 c))
  map_mul' g₁ g₂ := Prod.ext
    (Equiv.ext fun _ ↦ Subtype.ext rfl) (Equiv.ext fun _ ↦ Subtype.ext rfl)

private lemma permOfSetEquiv_refl {A : Type v} (S : Set A) :
    (permOfSetEquiv (1 : Equiv.Perm S) (1 : Equiv.Perm ↥(Sᶜ))).1 = 1 := by
  classical ext a; by_cases ha : a ∈ S
  · exact permOfSetEquiv_apply_mem _ _ ⟨a, ha⟩
  · exact permOfSetEquiv_apply_compl _ _ ⟨a, ha⟩

private lemma permOfSetEquiv_mul {A : Type v} (S : Set A) (τ₁ τ₁' : Equiv.Perm S)
    (τ₂ τ₂' : Equiv.Perm ↥(Sᶜ)) :
    (permOfSetEquiv (τ₁ * τ₁') (τ₂ * τ₂')).1 =
      (permOfSetEquiv τ₁ τ₂).1 * (permOfSetEquiv τ₁' τ₂').1 := by
  classical ext a; by_cases ha : a ∈ S
  · simp only [Equiv.Perm.mul_apply, permOfSetEquiv_apply_mem _ _ ⟨a, ha⟩]
    exact (permOfSetEquiv_apply_mem τ₁ τ₂ (τ₁' ⟨a, ha⟩)).symm
  · simp only [Equiv.Perm.mul_apply, permOfSetEquiv_apply_compl _ _ ⟨a, ha⟩]
    exact (permOfSetEquiv_apply_compl τ₁ τ₂ (τ₂' ⟨a, ha⟩)).symm

private lemma permOfSetEquiv_inv {A : Type v} (S : Set A) (τ₁ : Equiv.Perm S)
    (τ₂ : Equiv.Perm ↥(Sᶜ)) :
    (permOfSetEquiv τ₁⁻¹ τ₂⁻¹).1 = (permOfSetEquiv τ₁ τ₂).1⁻¹ := by
  have h : (permOfSetEquiv τ₁⁻¹ τ₂⁻¹).1 * (permOfSetEquiv τ₁ τ₂).1 = 1 :=
    (permOfSetEquiv_mul S τ₁⁻¹ τ₁ τ₂⁻¹ τ₂).symm.trans
      (by rw [inv_mul_cancel, inv_mul_cancel, permOfSetEquiv_refl])
  exact mul_eq_one_iff_eq_inv.mp h

/-- Two objects of `ProperPowerset A` are isomorphic iff both the subsets and their complements
have the same cardinalities (`Section4.tex:514–521`). -/
theorem properPowerset_iso_iff_cardinal_eq (A : Type u) (A₀ B₀ : ProperPowerset A) :
    Nonempty (A₀ ≅ B₀) ↔
      Cardinal.mk A₀.1.1 = Cardinal.mk B₀.1.1 ∧
        Cardinal.mk ↥(A₀.1.1ᶜ) = Cardinal.mk ↥(B₀.1.1ᶜ) := by
  have h1 : Nonempty (A₀ ≅ B₀) ↔ ∃ σ : Equiv.Perm A, (σ • ·) '' A₀.1.1 = B₀.1.1 :=
    ⟨fun ⟨e⟩ ↦ ⟨e.hom.1, e.hom.2⟩, fun ⟨σ, hσ⟩ ↦
      let f : A₀ ⟶ B₀ := ⟨σ, hσ⟩
      ⟨{ hom := f
         inv := Groupoid.inv f
         hom_inv_id := Groupoid.comp_inv f
         inv_hom_id := Groupoid.inv_comp f }⟩⟩
  rw [h1, exists_perm_image_eq_iff, Cardinal.eq, Cardinal.eq]

/-- Two `OrbitProperSubset (Equiv.Perm A) A` elements coincide iff their representatives and
complements have the same cardinalities (`Section4.tex:514–521`). -/
theorem orbitProperSubset_iff_cardinal_eq (A : Type u)
    (o₁ o₂ : OrbitProperSubset (Equiv.Perm A) A) :
    o₁ = o₂ ↔
      Cardinal.mk o₁.out.1 = Cardinal.mk o₂.out.1 ∧
        Cardinal.mk ↥(o₁.out.1ᶜ) = Cardinal.mk ↥(o₂.out.1ᶜ) := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [Cardinal.eq] at h₁ h₂
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq_iff.mpr ⟨h₁, h₂⟩
  have hu : (⟨o₁.out, o₁, rfl⟩ : Set.range
      (Quotient.out : OrbitProperSubset (Equiv.Perm A) A → ProperSubset A)) =
      ⟨o₂.out, o₂, rfl⟩ :=
    (isOrbitTransversal_range_out (Equiv.Perm A) A o₂.out).unique ⟨σ, hσ⟩ ⟨1, by ext a; simp⟩
  exact Quotient.out_injective (congrArg Subtype.val hu)

private lemma cardinal_mk_pos_iff (α : Type*) : 0 < Cardinal.mk α ↔ Nonempty α :=
  ⟨fun h ↦ Classical.byContradiction fun hne ↦
    ne_of_gt h (Cardinal.mk_eq_zero_iff.mpr ⟨fun x ↦ hne ⟨x⟩⟩),
   fun ⟨x⟩ ↦ lt_of_le_of_ne zero_le fun h ↦
    (Cardinal.mk_eq_zero_iff.mp h.symm).elim x⟩

/-- Every proper subset has a nonempty complement, hence positive complement cardinality. -/
theorem orbitProperSubset_cardinal_pos_compl (A : Type u) (o : OrbitProperSubset (Equiv.Perm A) A) :
    0 < Cardinal.mk ↥(o.out.1ᶜ) :=
  (cardinal_mk_pos_iff _).mpr (Set.nonempty_compl.2 o.out.2).to_subtype

/-- Whenever `A` is nonempty, `OrbitProperSubset (Equiv.Perm A) A` contains the empty proper
subset orbit with `κ₁ = 0` (`Section4.tex:522,544` requires `κ₂ > 0` while `κ₁ = 0` occurs). -/
theorem exists_orbitProperSubset_cardinal_zero_fst {A : Type u} [Nonempty A] :
    ∃ o : OrbitProperSubset (Equiv.Perm A) A, Cardinal.mk o.out.1 = 0 := by
  let emptySub : ProperSubset A := ⟨∅, fun h ↦ by
    obtain ⟨a⟩ := ‹Nonempty A›; exact Set.notMem_empty a (h ▸ Set.mem_univ a)⟩
  obtain ⟨⟨_, o, rfl⟩, ⟨σ, hσ⟩, _⟩ := isOrbitTransversal_range_out (Equiv.Perm A) A emptySub
  refine ⟨o, Cardinal.mk_eq_zero_iff.mpr ⟨fun x ↦ ?_⟩⟩
  have hmem : σ x.1 ∈ (∅ : Set A) := (Set.ext_iff.mp hσ (σ x.1)).mp ⟨x.1, x.2, rfl⟩
  exact False.elim hmem

/-- Action of `Equiv.Perm B.1 × Equiv.Perm ↥(B.1ᶜ)` on `B.1` via its first projection. -/
@[expose, instance_reducible]
def prodPermSubsetMulAction (A : Type v) (B : ProperSubset A) :
    MulAction (Equiv.Perm B.1 × Equiv.Perm ↥(B.1ᶜ)) B.1 where
  smul p b := p.1 b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Action of `Equiv.Perm B.1 × Equiv.Perm ↥(B.1ᶜ)` on `C` via `permOfSetEquiv`. -/
@[expose, instance_reducible]
noncomputable def prodPermCoeffMulAction (A : Type v) (B : ProperSubset A) (C : Type w)
    [MulAction (Equiv.Perm A) C] :
    MulAction (Equiv.Perm B.1 × Equiv.Perm ↥(B.1ᶜ)) C where
  smul p c := (permOfSetEquiv p.1 p.2).1 • c
  one_smul c := by
    change (permOfSetEquiv (1 : Equiv.Perm B.1) (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c = c
    rw [permOfSetEquiv_refl, one_smul]
  mul_smul p₁ p₂ c := by
    change (permOfSetEquiv (p₁.1 * p₂.1) (p₁.2 * p₂.2)).1 • c = _
    rw [permOfSetEquiv_mul, mul_smul]; rfl

/-- Counterexample to the literal `κ₁ > 0` side condition in `Section4.tex:522,544`: for
`A = C = PUnit`, every proper subset orbit has `κ₁ = 0`, so restricting the coproduct in
`deltaSymmetricTensorIsoCoprodProdGroup` to `0 < Cardinal.mk o.out.1` yields an empty functor at
`PEmpty`, whereas `Δ[X^1 ⊗_{S_1} 1]` is nonempty at `PEmpty`. -/
theorem not_iso_deltaSymmetricTensor_pos_fst :
    IsEmpty (delta (symmetricTensorFunctor.{u, u, u, u}
        (Equiv.Perm PUnit.{u + 1}) PUnit.{u + 1} PUnit.{u + 1}) ≅
      ∐ fun o : { o : OrbitProperSubset (Equiv.Perm PUnit.{u + 1}) PUnit.{u + 1} //
          0 < Cardinal.mk o.out.1 ∧ 0 < Cardinal.mk ↥(o.out.1ᶜ) } ↦
        @symmetricTensorFunctor.{u, u, u, u}
          (Equiv.Perm o.1.out.1 × Equiv.Perm ↥(o.1.out.1ᶜ)) _ o.1.out.1
          (prodPermSubsetMulAction PUnit.{u + 1} o.1.out) PUnit.{u + 1}
          (prodPermCoeffMulAction PUnit.{u + 1} o.1.out PUnit.{u + 1})) := by
  refine ⟨fun e ↦ ?_⟩
  have hEmptyIdx : IsEmpty { o : OrbitProperSubset (Equiv.Perm PUnit.{u + 1}) PUnit.{u + 1} //
      0 < Cardinal.mk o.out.1 ∧ 0 < Cardinal.mk ↥(o.out.1ᶜ) } :=
    ⟨fun ⟨o, hpos, _⟩ ↦ by
      obtain ⟨⟨⟨⟩, hx⟩⟩ := (cardinal_mk_pos_iff _).mp hpos
      exact o.out.2 (Set.eq_univ_of_forall fun ⟨⟩ ↦ hx)⟩
  let toEmpty : (∐ fun o : { o : OrbitProperSubset (Equiv.Perm PUnit.{u + 1}) PUnit.{u + 1} //
      0 < Cardinal.mk o.out.1 ∧ 0 < Cardinal.mk ↥(o.out.1ᶜ) } ↦
        @symmetricTensorFunctor.{u, u, u, u}
          (Equiv.Perm o.1.out.1 × Equiv.Perm ↥(o.1.out.1ᶜ)) _ o.1.out.1
          (prodPermSubsetMulAction PUnit.{u + 1} o.1.out) PUnit.{u + 1}
          (prodPermCoeffMulAction PUnit.{u + 1} o.1.out PUnit.{u + 1})) ⟶
      (Functor.const (Type u)).obj PEmpty.{u + 1} :=
    Sigma.desc fun o ↦ hEmptyIdx.elim o
  let d₀ : (delta (symmetricTensorFunctor.{u, u, u, u}
      (Equiv.Perm PUnit.{u + 1}) PUnit.{u + 1} PUnit.{u + 1})).obj PEmpty.{u + 1} :=
    ⟨Quotient.mk _ (fun _ ↦ Sum.inr PUnit.unit, PUnit.unit), fun ⟨q, _⟩ ↦
      Quotient.inductionOn' q fun ⟨ψ, _⟩ ↦ PEmpty.elim (ψ PUnit.unit)⟩
  exact PEmpty.elim (toEmpty.app PEmpty.{u + 1} (e.hom.app PEmpty.{u + 1} d₀))

/-- Action of `Equiv.Perm ↥(B.1ᶜ)` on `C` via identity on `B.1` (`Section4.tex:576–586`). -/
@[expose, instance_reducible]
noncomputable def complPermCoeffMulAction (A : Type v) (B : ProperSubset A) (C : Type w)
    [MulAction (Equiv.Perm A) C] : MulAction (Equiv.Perm ↥(B.1ᶜ)) C where
  smul ρ' c := (permOfSetEquiv (1 : Equiv.Perm B.1) ρ').1 • c
  one_smul c := by
    change (permOfSetEquiv (1 : Equiv.Perm B.1) (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c = c
    rw [permOfSetEquiv_refl, one_smul]
  mul_smul ρ₁ ρ₂ c := by
    change (permOfSetEquiv (1 : Equiv.Perm B.1) (ρ₁ * ρ₂)).1 • c = _
    rw [show (1 : Equiv.Perm B.1) = 1 * 1 from (mul_one 1).symm, permOfSetEquiv_mul, mul_smul]
    rfl

private noncomputable def coendEquivCoprodProdGroup (A C X : Type u)
    [MulAction (Equiv.Perm A) C] :
    Limits.Types.coend (properPowersetCoendBifunctor A C X) ≃
      Σ o : OrbitProperSubset (Equiv.Perm A) A,
        (@symmetricTensorFunctor.{u, u, u, u}
          (Equiv.Perm o.out.1 × Equiv.Perm ↥(o.out.1ᶜ)) _ o.out.1
          (prodPermSubsetMulAction A o.out) C (prodPermCoeffMulAction A o.out C)).obj X := by
  let hS := isOrbitTransversal_range_out (Equiv.Perm A) A
  let F (o : OrbitProperSubset (Equiv.Perm A) A) :=
    @symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm o.out.1 × Equiv.Perm ↥(o.out.1ᶜ)) _ o.out.1
      (prodPermSubsetMulAction A o.out) C (prodPermCoeffMulAction A o.out C)
  let fwd : (Σ o : OrbitProperSubset (Equiv.Perm A) A, (F o).obj X) →
      Limits.Types.coend (properPowersetCoendBifunctor A C X) := fun ⟨o, q⟩ ↦
    Quotient.liftOn' q (fun r ↦
      Quot.mk (Limits.Types.coendRel (properPowersetCoendBifunctor A C X)) ⟨⟨o.out⟩, (r.1, r.2)⟩)
      fun r₁ r₂ h ↦ by
        obtain ⟨⟨τ₁, τ₂⟩, h₁, h₂⟩ := (@tensorOrbitSetoid_iff' _ _ _
          (prodPermSubsetMulAction A o.out) _ (prodPermCoeffMulAction A o.out C) _ r₁ r₂).1 h
        let σ : (⟨o.out⟩ : ProperPowerset A) ⟶ ⟨o.out⟩ :=
          ⟨(permOfSetEquiv τ₁ τ₂).1, (permOfSetEquiv τ₁ τ₂).2⟩
        refine (Quot.sound ((Limits.Types.coendRel_iff
          (properPowersetCoendBifunctor A C X) ⟨o.out⟩ ⟨o.out⟩ (r₂.1, r₂.2) (r₁.1, r₁.2)).2
          ⟨σ, (r₁.1, r₂.2), Prod.ext (funext fun a ↦ ?_) rfl, Prod.ext rfl h₂.symm⟩)).symm
        have ha : r₁.1 (τ₁ a) = r₂.1 a := congrFun h₁ a
        exact (congrArg r₁.1 (Subtype.ext (permOfSetEquiv_apply_mem τ₁ τ₂ a))).trans ha
  have hwd_rep : ∀ (o : OrbitProperSubset (Equiv.Perm A) A) (A₀ : ProperPowerset A)
      (σ₁ σ₂ : ProperPowerset.mk o.out ⟶ A₀) (f₀ : A₀.1.1 → X) (c : C),
      (Quotient.mk (@tensorOrbitSetoid _ _ _ (prodPermSubsetMulAction A o.out) _
          (prodPermCoeffMulAction A o.out C) X)
        (fun a : o.out.1 ↦ f₀ ⟨σ₁.1 a.1,
          (Set.ext_iff.mp σ₁.2 (σ₁.1 a.1)).mp ⟨a.1, a.2, rfl⟩⟩, σ₁.1⁻¹ • c) :
        (F o).obj X) =
      Quotient.mk _ (fun a : o.out.1 ↦ f₀ ⟨σ₂.1 a.1,
        (Set.ext_iff.mp σ₂.2 (σ₂.1 a.1)).mp ⟨a.1, a.2, rfl⟩⟩, σ₂.1⁻¹ • c) := by
    intro o A₀ σ₁ σ₂ f₀ c
    let ρ : ProperPowerset.mk o.out ⟶ ProperPowerset.mk o.out := σ₂ ≫ Groupoid.inv σ₁
    let gStab : ProperSubsetStabilizer (Equiv.Perm A) o.out :=
      ⟨ρ.1, mem_properSubsetStabilizer_iff.mpr ρ.2⟩
    let p := properSubsetStabilizerEquivProd A o.out gStab
    refine (@symmetricTensorFunctor_mk_eq_iff _ _ _ (prodPermSubsetMulAction A o.out)
      _ (prodPermCoeffMulAction A o.out C) X _ _ _ _).2 ⟨p, funext fun a ↦ ?_, ?_⟩
    · refine congrArg f₀ (Subtype.ext ?_); change σ₁.1 (σ₁.1⁻¹ (σ₂.1 a.1)) = σ₂.1 a.1; simp
    · change σ₁.1⁻¹ • c = (permOfSetEquiv p.1 p.2).1 • (σ₂.1⁻¹ • c)
      have hp : (permOfSetEquiv p.1 p.2).1 = ρ.1 :=
        congrArg (Subtype.val : ProperSubsetStabilizer (Equiv.Perm A) o.out → Equiv.Perm A)
          ((properSubsetStabilizerEquivProd A o.out).left_inv gStab)
      rw [hp, ← mul_smul]; change σ₁.1⁻¹ • c = ((σ₁.1⁻¹ * σ₂.1) * σ₂.1⁻¹) • c; simp
  let mkRep (o : OrbitProperSubset (Equiv.Perm A) A) {A₀ : ProperPowerset A}
      (σ : ProperPowerset.mk o.out ⟶ A₀) (f₀ : A₀.1.1 → X) (c : C) : (F o).obj X :=
    Quotient.mk (@tensorOrbitSetoid _ _ _ (prodPermSubsetMulAction A o.out) _
      (prodPermCoeffMulAction A o.out C) X)
      (fun a : o.out.1 ↦ f₀ ⟨σ.1 a.1,
        (Set.ext_iff.mp σ.2 (σ.1 a.1)).mp ⟨a.1, a.2, rfl⟩⟩, σ.1⁻¹ • c)
  let orbOf (A₀ : ProperPowerset A) : OrbitProperSubset (Equiv.Perm A) A :=
    (hS A₀.1).choose.2.choose
  have orbOf_hom (A₀ : ProperPowerset A) : ∃ σ : ProperPowerset.mk (orbOf A₀).out ⟶ A₀, True := by
    obtain ⟨σ, hσ⟩ := (hS A₀.1).choose_spec.1
    refine ⟨⟨σ, ?_⟩, trivial⟩
    have hq : (orbOf A₀).out = (hS A₀.1).choose.1 := (hS A₀.1).choose.2.choose_spec
    rwa [hq]
  have orbOf_eq_of_hom {A₀ B₀ : ProperPowerset A} (τ : A₀ ⟶ B₀) : orbOf A₀ = orbOf B₀ := by
    obtain ⟨σ₀, _⟩ := orbOf_hom A₀
    refine Quotient.out_injective ?_
    have hqB : (orbOf B₀).out = (hS B₀.1).choose.1 := (hS B₀.1).choose.2.choose_spec
    have hu : (⟨(orbOf A₀).out, orbOf A₀, rfl⟩ : Set.range
        (Quotient.out : OrbitProperSubset (Equiv.Perm A) A → ProperSubset A)) =
        (hS B₀.1).choose :=
      (hS B₀.1).unique ⟨(σ₀ ≫ τ).1, (σ₀ ≫ τ).2⟩ (hS B₀.1).choose_spec.1
    exact (congrArg Subtype.val hu).trans hqB.symm
  let bwd : Limits.Types.coend (properPowersetCoendBifunctor A C X) →
      (Σ o : OrbitProperSubset (Equiv.Perm A) A, (F o).obj X) := Quot.lift (fun ⟨A₀, f₀, c⟩ ↦
    ⟨orbOf A₀, mkRep (orbOf A₀) (orbOf_hom A₀).choose f₀ c⟩)
    fun ⟨A₀, f₀, c⟩ ⟨B₀, g₀, d⟩ h ↦ by
      obtain ⟨τ, ⟨y₁, y₂⟩, h₁, h₂⟩ := (Limits.Types.coendRel_iff
        (properPowersetCoendBifunctor A C X) A₀ B₀ (f₀, c) (g₀, d)).1 h
      have hy₁ : y₁ = g₀ := congrArg Prod.fst h₂
      have hc : y₂ = c := congrArg Prod.snd h₁
      have hd : τ.1 • c = d := hc ▸ congrArg Prod.snd h₂
      have hf₀ : (properPowersetPowerFunctor A X).map τ.op g₀ = f₀ :=
        hy₁ ▸ congrArg Prod.fst h₁
      have ho : orbOf A₀ = orbOf B₀ := orbOf_eq_of_hom τ
      have hmk : ∀ (o₁ o₂ : OrbitProperSubset (Equiv.Perm A) A) (_ : o₁ = o₂)
          (σ₁ : ProperPowerset.mk o₁.out ⟶ A₀) (σ₂ : ProperPowerset.mk o₂.out ⟶ B₀),
          (⟨o₁, mkRep o₁ σ₁ f₀ c⟩ : Σ o, (F o).obj X) = ⟨o₂, mkRep o₂ σ₂ g₀ d⟩ := by
        rintro o₁ _ rfl σ₁ σ₂
        refine congrArg (Sigma.mk o₁) (Eq.trans ?_ (hwd_rep o₁ B₀ (σ₁ ≫ τ) σ₂ g₀ d))
        refine congrArg (Quotient.mk (@tensorOrbitSetoid _ _ _ (prodPermSubsetMulAction A o₁.out)
          _ (prodPermCoeffMulAction A o₁.out C) X)) (Prod.ext (funext fun a ↦ ?_) ?_)
        · exact (congrFun hf₀ ⟨σ₁.1 a.1,
            (Set.ext_iff.mp σ₁.2 (σ₁.1 a.1)).mp ⟨a.1, a.2, rfl⟩⟩).symm.trans
            (congrArg g₀ (Subtype.ext rfl))
        · rw [← hd]; change σ₁.1⁻¹ • c = (τ.1 * σ₁.1)⁻¹ • (τ.1 • c)
          rw [mul_inv_rev, mul_smul, inv_smul_smul]
      exact hmk (orbOf A₀) (orbOf B₀) ho (orbOf_hom A₀).choose (orbOf_hom B₀).choose
  refine (Equiv.ofBijective fwd ⟨fun ⟨o₁, q₁⟩ ⟨o₂, q₂⟩ h ↦ ?_, fun z ↦ ?_⟩).symm
  · have hb : bwd (fwd ⟨o₁, q₁⟩) = bwd (fwd ⟨o₂, q₂⟩) := congrArg bwd h
    have hleft : ∀ (o : OrbitProperSubset (Equiv.Perm A) A) (q : (F o).obj X),
        bwd (fwd ⟨o, q⟩) = ⟨o, q⟩ := fun o q ↦ by
      refine Quotient.inductionOn' q fun ⟨ψ, c⟩ ↦ ?_
      dsimp only [fwd, bwd]
      have ho : orbOf ⟨o.out⟩ = o := by
        have hq : (orbOf ⟨o.out⟩).out = (hS o.out).choose.1 := (hS o.out).choose.2.choose_spec
        have hu : (hS o.out).choose = (⟨o.out, o, rfl⟩ : Set.range
            (Quotient.out : OrbitProperSubset (Equiv.Perm A) A → ProperSubset A)) :=
          (hS o.out).unique (hS o.out).choose_spec.1 ⟨1, by ext a; simp⟩
        exact Quotient.out_injective (hq.trans (congrArg Subtype.val hu))
      have haux : ∀ (o' : OrbitProperSubset (Equiv.Perm A) A) (_ : o' = o)
          (σ : ProperPowerset.mk o'.out ⟶ ⟨o.out⟩),
          (⟨o', mkRep o' σ ψ c⟩ : Σ o, (F o).obj X) =
            ⟨o, Quotient.mk (@tensorOrbitSetoid _ _ _ (prodPermSubsetMulAction A o.out) _
              (prodPermCoeffMulAction A o.out C) X) (ψ, c)⟩ := by
        rintro _ rfl σ
        refine congrArg (Sigma.mk _) ((hwd_rep _ ⟨_⟩ σ (𝟙 _) ψ c).trans ?_)
        refine congrArg (Quotient.mk (@tensorOrbitSetoid _ _ _ (prodPermSubsetMulAction A _) _
          (prodPermCoeffMulAction A _ C) X)) (Prod.ext (funext fun _ ↦ rfl) ?_)
        change (1 : Equiv.Perm A)⁻¹ • c = c; simp
      exact haux (orbOf ⟨o.out⟩) ho (orbOf_hom ⟨o.out⟩).choose
    rw [hleft o₁ q₁, hleft o₂ q₂] at hb; exact hb
  · refine Quot.inductionOn z fun ⟨A₀, f₀, c⟩ ↦ ?_
    let σ := (orbOf_hom A₀).choose
    refine ⟨⟨orbOf A₀, Quotient.mk _ (fun a : (orbOf A₀).out.1 ↦ f₀ ⟨σ.1 a.1,
      (Set.ext_iff.mp σ.2 (σ.1 a.1)).mp ⟨a.1, a.2, rfl⟩⟩, σ.1⁻¹ • c)⟩, ?_⟩
    exact Quot.sound ((Limits.Types.coendRel_iff
      (properPowersetCoendBifunctor A C X) ⟨(orbOf A₀).out⟩ A₀ _ (f₀, c)).2
      ⟨σ, (f₀, σ.1⁻¹ • c), Prod.ext rfl rfl, Prod.ext rfl (smul_inv_smul σ.1 c)⟩)

/-- Skeleton decomposition of $\Delta[X^A \otimes_{S_A} C]$ over orbits of proper subsets:
$\Delta[X^A \otimes_{S_A} C] \cong \sum_{o} X^{o.\mathrm{out}} \otimes_{S_{o.\mathrm{out}} \times
S_{o.\mathrm{out}^c}} C$ (`Section4.tex:536–546`). -/
noncomputable def deltaSymmetricTensorIsoCoprodProdGroup (A C : Type u)
    [MulAction (Equiv.Perm A) C] :
    delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C) ≅
      ∐ fun o : OrbitProperSubset (Equiv.Perm A) A ↦
        @symmetricTensorFunctor.{u, u, u, u}
          (Equiv.Perm o.out.1 × Equiv.Perm ↥(o.out.1ᶜ)) _ o.out.1
          (prodPermSubsetMulAction A o.out) C (prodPermCoeffMulAction A o.out C) := by
  let F (o : OrbitProperSubset (Equiv.Perm A) A) :=
    @symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm o.out.1 × Equiv.Perm ↥(o.out.1ᶜ)) _ o.out.1
      (prodPermSubsetMulAction A o.out) C (prodPermCoeffMulAction A o.out C)
  refine sigmaIsoCoprod F (delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C))
    (fun X ↦ (coendEquivCoprodProdGroup A C X).symm.trans
      (deltaSymmetricTensorObjEquivCoend A C X).symm)
    fun {X Y} f o q ↦ Quotient.inductionOn' q fun ⟨ψ, c⟩ ↦ Subtype.ext ?_
  exact congrArg (Quotient.mk _) (Prod.ext (sumMap_comp_shiftExtend f o.out.1 ψ) rfl)

/-- Orbit setoid on `C` under `Equiv.Perm ↥(B.1ᶜ)` (`Section4.tex:582–586`). -/
@[expose, instance_reducible]
noncomputable def complOrbitSetoid (A C : Type u) [MulAction (Equiv.Perm A) C]
    (B : ProperSubset A) : Setoid C :=
  @MulAction.orbitRel (Equiv.Perm ↥(B.1ᶜ)) C _ (complPermCoeffMulAction A B C)

/-- Complement quotient $C_B = C / S_{B^c}$ (`Section4.tex:582–586`). -/
@[expose] def complOrbitQuot (A C : Type u) [MulAction (Equiv.Perm A) C] (B : ProperSubset A) :
    Type u := Quotient (complOrbitSetoid A C B)

/-- Left `Equiv.Perm B.1`-action on `complOrbitQuot A C B` (`Section4.tex:558–586`). -/
noncomputable instance instMulActionComplOrbitQuot (A C : Type u) [MulAction (Equiv.Perm A) C]
    (B : ProperSubset A) : MulAction (Equiv.Perm B.1) (complOrbitQuot A C B) where
  smul τ := Quotient.map (fun c ↦ (permOfSetEquiv τ (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c)
    fun c₁ c₂ ⟨ρ', (hρ' : (permOfSetEquiv (1 : Equiv.Perm B.1) ρ').1 • c₂ = c₁)⟩ ↦ ⟨ρ', by
      have hcomm : (permOfSetEquiv τ (1 : Equiv.Perm ↥(B.1ᶜ))).1 *
          (permOfSetEquiv (1 : Equiv.Perm B.1) ρ').1 =
          (permOfSetEquiv (1 : Equiv.Perm B.1) ρ').1 *
            (permOfSetEquiv τ (1 : Equiv.Perm ↥(B.1ᶜ))).1 := by
        rw [← permOfSetEquiv_mul, ← permOfSetEquiv_mul, mul_one, one_mul, one_mul, mul_one]
      change (permOfSetEquiv (1 : Equiv.Perm B.1) ρ').1 •
          ((permOfSetEquiv τ (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c₂) =
        (permOfSetEquiv τ (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c₁
      rw [← mul_smul, ← hcomm, mul_smul]
      exact congrArg ((permOfSetEquiv τ (1 : Equiv.Perm ↥(B.1ᶜ))).1 • ·) hρ'⟩
  one_smul q := Quotient.inductionOn' q fun c ↦ congrArg (Quotient.mk _) (by
    change (permOfSetEquiv (1 : Equiv.Perm B.1) (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c = c
    rw [permOfSetEquiv_refl, one_smul])
  mul_smul τ₁ τ₂ q := Quotient.inductionOn' q fun c ↦ congrArg (Quotient.mk _) (by
    change (permOfSetEquiv (τ₁ * τ₂) (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c =
      (permOfSetEquiv τ₁ (1 : Equiv.Perm ↥(B.1ᶜ))).1 •
        ((permOfSetEquiv τ₂ (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c)
    rw [show (1 : Equiv.Perm ↥(B.1ᶜ)) = 1 * 1 from (mul_one 1).symm, permOfSetEquiv_mul, mul_smul]
    rfl)

/-- Equality criterion in `complOrbitQuot A C B`. -/
theorem complOrbitQuot_mk_eq_iff (A C : Type u) [MulAction (Equiv.Perm A) C] (B : ProperSubset A)
    (c d : C) :
    (Quotient.mk (complOrbitSetoid A C B) c : complOrbitQuot A C B) =
        Quotient.mk (complOrbitSetoid A C B) d ↔
      ∃ ρ' : Equiv.Perm ↥(B.1ᶜ), c = (permOfSetEquiv (1 : Equiv.Perm B.1) ρ').1 • d :=
  Quotient.eq''.trans (exists_congr fun _ ↦ eq_comm)

/-- Equivalence relation on `Equiv.Perm B.1 × C` defining $S_B \otimes_{S_B \times S_{B^c}} C$
(`Section4.tex:563–572`). -/
@[expose, instance_reducible]
noncomputable def midTensorSetoid (A C : Type u) [MulAction (Equiv.Perm A) C]
    (B : ProperSubset A) : Setoid (Equiv.Perm B.1 × C) where
  r p₁ p₂ := ∃ (ρ : Equiv.Perm B.1) (ρ' : Equiv.Perm ↥(B.1ᶜ)),
    p₂.1 = p₁.1 * ρ ∧ p₁.2 = (permOfSetEquiv ρ ρ').1 • p₂.2
  iseqv :=
    ⟨fun _ ↦ ⟨1, 1, (mul_one _).symm, by rw [permOfSetEquiv_refl, one_smul]⟩,
     fun ⟨ρ, ρ', h₁, h₂⟩ ↦ ⟨ρ⁻¹, ρ'⁻¹, by rw [h₁, mul_inv_cancel_right], by
       rw [h₂, permOfSetEquiv_inv, inv_smul_smul]⟩,
     fun ⟨ρ₁, ρ₁', h₁, h₂⟩ ⟨ρ₂, ρ₂', h₃, h₄⟩ ↦ ⟨ρ₁ * ρ₂, ρ₁' * ρ₂', by
       rw [h₃, h₁, mul_assoc], by rw [h₂, h₄, permOfSetEquiv_mul, mul_smul]⟩⟩

/-- Middle tensor quotient $S_B \otimes_{S_B \times S_{B^c}} C$ (`Section4.tex:554–581`). -/
@[expose] def midTensorQuot (A C : Type u) [MulAction (Equiv.Perm A) C] (B : ProperSubset A) :
    Type u := Quotient (midTensorSetoid A C B)

/-- Left `Equiv.Perm B.1`-action on `midTensorQuot A C B` by left multiplication on the first
factor (`Section4.tex:557–558`). -/
noncomputable instance instMulActionMidTensorQuot (A C : Type u) [MulAction (Equiv.Perm A) C]
    (B : ProperSubset A) : MulAction (Equiv.Perm B.1) (midTensorQuot A C B) where
  smul α := Quotient.map (fun p ↦ (α * p.1, p.2)) fun _ _ ⟨ρ, ρ', h₁, h₂⟩ ↦
    ⟨ρ, ρ', by simp [h₁, mul_assoc], h₂⟩
  one_smul q := Quotient.inductionOn' q fun ⟨_, _⟩ ↦ congrArg (Quotient.mk _) (by simp)
  mul_smul α₁ α₂ q := Quotient.inductionOn' q fun ⟨_, _⟩ ↦
    congrArg (Quotient.mk _) (by simp [mul_assoc])

/-- Identification $S_B \otimes_{S_B \times S_{B^c}} C \simeq C / S_{B^c}$
(`Section4.tex:578–586`). -/
noncomputable def midTensorQuotEquivComplOrbitQuot (A C : Type u) [MulAction (Equiv.Perm A) C]
    (B : ProperSubset A) : midTensorQuot A C B ≃ complOrbitQuot A C B where
  toFun := Quotient.lift (fun p ↦ Quotient.mk (complOrbitSetoid A C B)
      ((permOfSetEquiv p.1 (1 : Equiv.Perm ↥(B.1ᶜ))).1 • p.2)) fun p₁ p₂ ⟨ρ, ρ', h₁, h₂⟩ ↦
    (complOrbitQuot_mk_eq_iff A C B _ _).2 ⟨ρ', by
      have hperm : (permOfSetEquiv p₁.1 (1 : Equiv.Perm ↥(B.1ᶜ))).1 * (permOfSetEquiv ρ ρ').1 =
          (permOfSetEquiv (1 : Equiv.Perm B.1) ρ').1 *
            (permOfSetEquiv (p₁.1 * ρ) (1 : Equiv.Perm ↥(B.1ᶜ))).1 := by
        rw [← permOfSetEquiv_mul, ← permOfSetEquiv_mul, one_mul, mul_one, one_mul]
      rw [h₁, h₂, ← mul_smul, ← mul_smul, hperm]⟩
  invFun := Quotient.lift (fun c ↦ Quotient.mk (midTensorSetoid A C B) (1, c))
    fun c₁ c₂ ⟨ρ', (hρ' : (permOfSetEquiv (1 : Equiv.Perm B.1) ρ').1 • c₂ = c₁)⟩ ↦
      Quotient.sound ⟨1, ρ', (mul_one 1).symm, hρ'.symm⟩
  left_inv q := Quotient.inductionOn' q fun ⟨σ, c⟩ ↦ Quotient.sound
    ⟨σ, 1, (one_mul σ).symm, rfl⟩
  right_inv q := Quotient.inductionOn' q fun c ↦ congrArg (Quotient.mk _) (by
    change (permOfSetEquiv (1 : Equiv.Perm B.1) (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c = c
    rw [permOfSetEquiv_refl, one_smul])

/-- Equivariance of `midTensorQuotEquivComplOrbitQuot` under `Equiv.Perm B.1`. -/
lemma midTensorQuotEquivComplOrbitQuot_smul (A C : Type u) [MulAction (Equiv.Perm A) C]
    (B : ProperSubset A) (α : Equiv.Perm B.1) (q : midTensorQuot A C B) :
    midTensorQuotEquivComplOrbitQuot A C B (α • q) =
      α • midTensorQuotEquivComplOrbitQuot A C B q := by
  refine Quotient.inductionOn' q fun ⟨σ, c⟩ ↦ congrArg (Quotient.mk (complOrbitSetoid A C B)) ?_
  change (permOfSetEquiv (α * σ) (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c =
    (permOfSetEquiv α (1 : Equiv.Perm ↥(B.1ᶜ))).1 •
      ((permOfSetEquiv σ (1 : Equiv.Perm ↥(B.1ᶜ))).1 • c)
  rw [show (1 : Equiv.Perm ↥(B.1ᶜ)) = 1 * 1 from (mul_one 1).symm, permOfSetEquiv_mul, mul_smul]
  rfl

/-- Middle associativity equivalence
$X^B \otimes_{S_B \times S_{B^c}} C \simeq X^B \otimes_{S_B} (S_B \otimes_{S_B \times S_{B^c}} C)$
(`Section4.tex:551–556`). -/
noncomputable def symmetricTensorProdGroupEquivMidTensor (A C : Type u)
    [MulAction (Equiv.Perm A) C] (B : ProperSubset A) (X : Type u) :
    (@symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm B.1 × Equiv.Perm ↥(B.1ᶜ)) _ B.1
      (prodPermSubsetMulAction A B) C (prodPermCoeffMulAction A B C)).obj X ≃
      (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm B.1) B.1 (midTensorQuot A C B)).obj X where
  toFun := Quotient.lift (fun p ↦ Quotient.mk _ (p.1, Quotient.mk (midTensorSetoid A C B) (1, p.2)))
    fun p₁ p₂ h ↦ by
      obtain ⟨⟨ρ, ρ'⟩, h₁, h₂⟩ := (@tensorOrbitSetoid_iff' _ _ _ (prodPermSubsetMulAction A B)
        _ (prodPermCoeffMulAction A B C) _ p₁ p₂).1 h
      exact (symmetricTensorFunctor_mk_eq_iff _ _ _ _).2
        ⟨ρ, h₁, Quotient.sound ⟨ρ, ρ', by simp, h₂⟩⟩
  invFun := Quotient.lift (fun p ↦ Quotient.liftOn' p.2 (fun ⟨σ, c⟩ ↦
      Quotient.mk (@tensorOrbitSetoid _ _ _ (prodPermSubsetMulAction A B) _
        (prodPermCoeffMulAction A B C) X) (fun b ↦ p.1 (σ b), c))
      fun ⟨σ₁, c₁⟩ ⟨σ₂, c₂⟩ ⟨ρ, ρ', h₁, h₂⟩ ↦ Quotient.sound ((@tensorOrbitSetoid_iff' _ _ _
        (prodPermSubsetMulAction A B) _ (prodPermCoeffMulAction A B C) X _ _).2
        ⟨(ρ, ρ'), funext fun b ↦ by
          dsimp only at h₁; rw [h₁]; rfl, h₂⟩))
    fun p₁ p₂ h ↦ by
      obtain ⟨α, h₁, h₂⟩ := (tensorOrbitSetoid_iff' p₁ p₂).1 h
      rcases p₁ with ⟨φ₁, q₁⟩; rcases p₂ with ⟨φ₂, q₂⟩
      induction q₁ using Quotient.inductionOn' with | h s₁ =>
      induction q₂ using Quotient.inductionOn' with | h s₂ =>
      obtain ⟨ρ, ρ', hr₁, hr₂⟩ := Quotient.exact h₂
      refine Quotient.sound ((@tensorOrbitSetoid_iff' _ _ _ (prodPermSubsetMulAction A B) _
        (prodPermCoeffMulAction A B C) X _ _).2 ⟨(ρ, ρ'), funext fun b ↦ ?_, hr₂⟩)
      dsimp only at hr₁
      have hb : φ₁ (α (s₂.1 b)) = φ₂ (s₂.1 b) := congrFun h₁ (s₂.1 b)
      have hhr : s₁.1 (ρ b) = α (s₂.1 b) := congrArg (fun τ : Equiv.Perm B.1 ↦ τ b) hr₁.symm
      exact (congrArg φ₁ hhr).trans hb
  left_inv q := Quotient.inductionOn' q fun ⟨_, _⟩ ↦ rfl
  right_inv q := by
    refine Quotient.inductionOn' q fun ⟨φ, qm⟩ ↦ ?_
    refine Quotient.inductionOn' qm fun ⟨σ, c⟩ ↦ ?_
    let q1 : midTensorQuot A C B := Quotient.mk (midTensorSetoid A C B) (1, c)
    let qs : midTensorQuot A C B := Quotient.mk (midTensorSetoid A C B) (σ, c)
    exact (symmetricTensorFunctor_mk_eq_iff (fun b ↦ φ (σ b)) φ q1 qs).2
      ⟨σ⁻¹, funext fun b ↦ congrArg φ (σ.apply_symm_apply b),
        congrArg (Quotient.mk (midTensorSetoid A C B))
          (Prod.ext (inv_mul_cancel σ).symm rfl)⟩

/-- Pointwise equivalence $X^B \otimes_{S_B \times S_{B^c}} C \simeq X^B \otimes_{S_B} C_B$
(`Section4.tex:551–586`). -/
noncomputable def symmetricTensorProdGroupEquivComplQuot (A C : Type u)
    [MulAction (Equiv.Perm A) C] (B : ProperSubset A) (X : Type u) :
    (@symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm B.1 × Equiv.Perm ↥(B.1ᶜ)) _ B.1
      (prodPermSubsetMulAction A B) C (prodPermCoeffMulAction A B C)).obj X ≃
      (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm B.1) B.1 (complOrbitQuot A C B)).obj X :=
  (symmetricTensorProdGroupEquivMidTensor A C B X).trans
    (symmetricTensorEquivOfEquiv (MulEquiv.refl (Equiv.Perm B.1)) (Equiv.refl B.1)
      (midTensorQuotEquivComplOrbitQuot A C B) (fun _ _ ↦ rfl)
      (fun α q ↦ midTensorQuotEquivComplOrbitQuot_smul A C B α q) X)

private noncomputable def symmetricTensorProdGroupIsoComplQuot (A C : Type u)
    [MulAction (Equiv.Perm A) C] (B : ProperSubset A) :
    @symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm B.1 × Equiv.Perm ↥(B.1ᶜ)) _ B.1
      (prodPermSubsetMulAction A B) C (prodPermCoeffMulAction A B C) ≅
      symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm B.1) B.1 (complOrbitQuot A C B) :=
  NatIso.ofComponents (fun X ↦ (symmetricTensorProdGroupEquivComplQuot A C B X).toIso)
    fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
      refine Quotient.inductionOn' q fun ⟨_, _⟩ ↦ rfl

/-- Main orbit-quotient decomposition of $\Delta[X^A \otimes_{S_A} C]$
(`Section4.tex:593–595`):
$\Delta[X^A \otimes_{S_A} C] \cong \sum_{o} X^{o.\mathrm{out}} \otimes_{S_{o.\mathrm{out}}} C_o$. -/
noncomputable def deltaSymmetricTensorIsoCoprodQuot (A C : Type u) [MulAction (Equiv.Perm A) C] :
    delta (symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm A) A C) ≅
      ∐ fun o : OrbitProperSubset (Equiv.Perm A) A ↦
        symmetricTensorFunctor.{u, u, u, u} (Equiv.Perm o.out.1) o.out.1
          (complOrbitQuot A C o.out) :=
  deltaSymmetricTensorIsoCoprodProdGroup A C ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun ⟨o⟩ ↦
      symmetricTensorProdGroupIsoComplQuot A C o.out)

private noncomputable def deltaSymmetricTensorOrbitFwd {G : Type w} [Group G] {A : Type u}
    [MulAction G A] {C : Type u} [MulAction G C] (X : Type u)
    (p : Σ o : OrbitProperSubset G A,
      (symmetricTensorFunctor.{w, u, u, u} (ProperSubsetStabilizer G o.out) o.out.1 C).obj X) :
    (delta (symmetricTensorFunctor.{w, u, u, u} G A C)).obj X :=
  Quotient.liftOn' p.2 (fun r ↦
    ⟨Quotient.mk _ (shiftExtend p.1.out.1 r.1, r.2), by
      rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn' with | h s =>
      obtain ⟨g, h₁, _⟩ := (symmetricTensorFunctor_mk_eq_iff (Sum.inl ∘ s.1)
        (shiftExtend p.1.out.1 r.1) s.2 r.2).1 hq
      exact p.1.out.2 (Set.eq_univ_of_forall fun a ↦ by
        by_contra hna; have ha := congrFun h₁ a
        rw [shiftExtend_of_notMem _ _ hna] at ha; exact Sum.inl_ne_inr ha)⟩)
    fun r₁ r₂ h ↦ Subtype.ext <| by
      obtain ⟨k, h₁, h₂⟩ := (tensorOrbitSetoid_iff' r₁ r₂).1 h
      refine (symmetricTensorFunctor_mk_eq_iff _ _ _ _).2 ⟨k.1, funext fun a ↦ ?_, h₂⟩
      have hmem := smul_mem_iff_of_image_eq (mem_properSubsetStabilizer_iff.mp k.2) a
      by_cases ha : a ∈ p.1.out.1
      · rw [shiftExtend_of_mem _ _ (hmem.2 ha), shiftExtend_of_mem _ _ ha]
        exact congrArg Sum.inl (congrFun h₁ ⟨a, ha⟩)
      · rw [shiftExtend_of_notMem _ _ (mt hmem.1 ha), shiftExtend_of_notMem _ _ ha]

private lemma deltaSymmetricTensorOrbitFwd_bijective (G : Type w) [Group G] (A : Type u)
    [MulAction G A] (C : Type u) [MulAction G C] (X : Type u) :
    Function.Bijective (@deltaSymmetricTensorOrbitFwd G _ A _ C _ X) := by
  have hS := isOrbitTransversal_range_out G A
  constructor
  · rintro ⟨o₁, q₁⟩ ⟨o₂, q₂⟩ h
    refine Quotient.inductionOn₂' q₁ q₂ (fun r₁ r₂ h ↦ ?_) h
    obtain ⟨g, h₁, h₂⟩ := (symmetricTensorFunctor_mk_eq_iff (shiftExtend o₁.out.1 r₁.1)
      (shiftExtend o₂.out.1 r₂.1) r₁.2 r₂.2).1 (congrArg Subtype.val h)
    have himg : (g • ·) '' o₂.out.1 = o₁.out.1 := Set.ext fun a ↦
      ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ by
        have hb' := congrFun h₁ b; rw [shiftExtend_of_mem _ _ hb] at hb'
        by_contra hna; rw [shiftExtend_of_notMem _ _ hna] at hb'; exact Sum.inr_ne_inl hb',
       fun ha ↦ ⟨g⁻¹ • a, by
        have ha' := congrFun h₁ (g⁻¹ • a); rw [smul_inv_smul, shiftExtend_of_mem _ _ ha] at ha'
        by_contra hna; rw [shiftExtend_of_notMem _ _ hna] at ha'; exact Sum.inl_ne_inr ha',
        smul_inv_smul g a⟩⟩
    have hu : (⟨o₂.out, o₂, rfl⟩ : Set.range
        (Quotient.out : OrbitProperSubset G A → ProperSubset A)) =
        ⟨o₁.out, o₁, rfl⟩ :=
      (hS o₁.out).unique ⟨g, himg⟩ ⟨1, by ext a; simp⟩
    have ho : o₂ = o₁ :=
      @Quotient.out_injective (ProperSubset A)
        (@MulAction.orbitRel G (ProperSubset A) _ (properSubsetMulAction G A))
        o₂ o₁ (congrArg Subtype.val hu)
    obtain rfl : o₁ = o₂ := ho.symm
    refine Sigma.ext rfl (heq_of_eq ((symmetricTensorFunctor_mk_eq_iff r₁.1 r₂.1 r₁.2 r₂.2).2
      ⟨⟨g, mem_properSubsetStabilizer_iff.mpr himg⟩, funext fun b ↦ ?_, h₂⟩))
    have hb' := congrFun h₁ b.1
    have hgb : g • b.1 ∈ o₁.out.1 := (Set.ext_iff.mp himg (g • b.1)).mp ⟨b.1, b.2, rfl⟩
    rw [shiftExtend_of_mem _ _ hgb, shiftExtend_of_mem _ _ b.2] at hb'; exact Sum.inl.inj hb'
  · rintro ⟨q, hq⟩
    refine Quotient.inductionOn' q (fun (p : (A → X ⊕ PUnit.{u + 1}) × C) hq ↦ ?_) hq
    rcases p with ⟨φ, c⟩
    have hsup : shiftSupport φ ≠ Set.univ := fun huniv ↦ hq <| by
      have hall : ∀ a : A, ∃ x : X, φ a = Sum.inl x := fun a ↦
        Sum.isLeft_iff.mp ((mem_shiftSupport_iff φ a).mp (Set.eq_univ_iff_forall.mp huniv a))
      exact ⟨Quotient.mk _ (fun a ↦ (hall a).choose, c),
        congrArg (Quotient.mk _) (Prod.ext (funext fun a ↦ (hall a).choose_spec.symm) rfl)⟩
    obtain ⟨⟨_, o, rfl⟩, ⟨g, hg⟩, _⟩ := hS ⟨shiftSupport φ, hsup⟩
    have hg' : (g • ·) '' o.out.1 = shiftSupport φ := hg
    let ψ : o.out.1 → X := fun b ↦
      shiftRestrict φ ⟨g • b.1, (Set.ext_iff.mp hg' (g • b.1)).mp ⟨b.1, b.2, rfl⟩⟩
    refine ⟨⟨o, Quotient.mk _ (ψ, g⁻¹ • c)⟩,
      Subtype.ext ((symmetricTensorFunctor_mk_eq_iff (shiftExtend o.out.1 ψ) φ (g⁻¹ • c) c).2
        ⟨g⁻¹, funext fun a ↦ ?_, rfl⟩)⟩
    have hmem : g⁻¹ • a ∈ o.out.1 ↔ a ∈ shiftSupport φ :=
      (smul_mem_iff_of_image_eq hg' (g⁻¹ • a)).symm.trans (by rw [smul_inv_smul])
    by_cases ha : a ∈ shiftSupport φ
    · rw [shiftExtend_of_mem _ _ (hmem.2 ha)]; dsimp only [ψ]
      exact (inl_shiftRestrict_eq φ ⟨g • (g⁻¹ • a),
        (Set.ext_iff.mp hg' _).mp ⟨g⁻¹ • a, hmem.2 ha, rfl⟩⟩).trans
        (congrArg φ (smul_inv_smul g a))
    · rw [shiftExtend_of_notMem _ _ (mt hmem.1 ha)]
      rcases hφa : φ a with _ | ⟨⟩
      · exact False.elim (ha ((mem_shiftSupport_iff φ a).2 (by simp [hφa])))
      · rfl

private noncomputable def deltaSymmetricTensorOrbitEquiv (G : Type w) [Group G] (A : Type u)
    [MulAction G A] (C : Type u) [MulAction G C] (X : Type u) :
    (delta (symmetricTensorFunctor.{w, u, u, u} G A C)).obj X ≃
      Σ o : OrbitProperSubset G A,
        (symmetricTensorFunctor.{w, u, u, u} (ProperSubsetStabilizer G o.out) o.out.1 C).obj X :=
  (Equiv.ofBijective _ (deltaSymmetricTensorOrbitFwd_bijective G A C X)).symm

/-- Generalized analytic data for $\Delta[E]$ (`Section4.tex:597–600`). -/
noncomputable def GeneralizedAnalyticData.diffData (E : GeneralizedAnalyticData.{u}) :
    GeneralizedAnalyticData.{u} where
  I := Σ i : E.I, OrbitProperSubset (E.G i) (E.A i)
  G p := ProperSubsetStabilizer (E.G p.1) p.2.out
  group _ := inferInstance
  A p := p.2.out.1
  mulActionA _ := inferInstance
  C p := E.C p.1
  mulActionC _ := inferInstance

/-- Natural isomorphism witnessing closure of `generalizedAnalyticFunctor` under `delta`
(`Section4.tex:597–600`). -/
noncomputable def deltaGeneralizedAnalyticFunctorIso (E : GeneralizedAnalyticData.{u}) :
    delta (generalizedAnalyticFunctor E) ≅ generalizedAnalyticFunctor E.diffData :=
  deltaOfSigmaEquiv (fun i : E.I ↦ symmetricTensorFunctor.{u, u, u, u} (E.G i) (E.A i) (E.C i))
    (generalizedAnalyticFunctor E) (generalizedAnalyticFunctor E.diffData)
    (fun _ ↦ Equiv.refl _) (fun _ _ _ ↦ rfl)
    (fun X ↦ (Equiv.sigmaAssoc _).trans (Equiv.sigmaCongrRight fun i ↦
      (deltaSymmetricTensorOrbitEquiv (E.G i) (E.A i) (E.C i) X).symm))
    fun f ⟨⟨i, o⟩, q⟩ ↦ Quotient.inductionOn' q fun ⟨ψ, _⟩ ↦
      congrArg (Sigma.mk i) (Subtype.ext (congrArg (Quotient.mk _)
        (Prod.ext (sumMap_comp_shiftExtend f o.out.1 ψ).symm rfl)))

/-- Corollary (`Section4.tex:597–600`): generalized analytic functors are closed under `delta`. -/
theorem generalizedAnalyticFunctor_delta_closed (E : GeneralizedAnalyticData.{u}) :
    ∃ E' : GeneralizedAnalyticData.{u},
      Nonempty (delta (generalizedAnalyticFunctor E) ≅ generalizedAnalyticFunctor E') :=
  ⟨E.diffData, ⟨deltaGeneralizedAnalyticFunctorIso E⟩⟩

end SkeletonAndGeneralizedAnalytic

end Papers.arxiv_2407_21129
