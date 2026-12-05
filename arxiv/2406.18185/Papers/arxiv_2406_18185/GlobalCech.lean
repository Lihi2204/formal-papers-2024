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

public import PaperLib.RingTheory.LocalCohomology.IdealTransform
public import Mathlib.RingTheory.Localization.Module
public import Papers.arxiv_2406_18185.CechComplex

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Rat.Init
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Global Čech Complex, Exact Sequence, and Functoriality

This module completes Section 2 ((B)) of Peter Schenzel, *A note on Deligne's
formula* (`arXiv:2406.18185`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18185.cechTermZeroEquiv`,
  `Papers.arxiv_2406_18185.cechTermOneEquiv`: explicit identifications of degrees `0` and `1` of
  the algebraic Čech complex `\check{C}_x(M)` with `M` and `∀ i : Fin k, M_{x_i}`, together with
  explicit formulas for `cechDifferential x M 0` and `LinearMap.ker (cechDifferential x M 1)`.
* `Papers.arxiv_2406_18185.globalCechComplex`, `Papers.arxiv_2406_18185.globalCechZero`,
  `Papers.arxiv_2406_18185.globalCechTuple`, `Papers.arxiv_2406_18185.globalCechZeroEquivKer`,
  `Papers.arxiv_2406_18185.globalCechZeroEquivTuple`,
  `Papers.arxiv_2406_18185.globalCechZeroCoord`, `Papers.arxiv_2406_18185.globalCechZeroMk`:
  the global Čech complex `\check{D}_x(M)`, its degree-`0` cohomology `\check{D}^0_x(M)`, and its
  identification with compatible tuples in `∀ i : Fin k, M_{x_i}`.
* `Papers.arxiv_2406_18185.cechTermMap`, `Papers.arxiv_2406_18185.cechComplexMap`,
  `Papers.arxiv_2406_18185.globalCechComplexMap`, `Papers.arxiv_2406_18185.cechCohomologyMap`,
  `Papers.arxiv_2406_18185.globalCechZeroMap`,
  `Papers.arxiv_2406_18185.globalCechZeroMap_bijective_of_localized_bijective`,
  `Papers.arxiv_2406_18185.globalCechZeroEquivOfLocalizedEquiv`,
  `Papers.arxiv_2406_18185.globalCechZeroIdealTransformEquiv`: functoriality in `M` and
  invariance of `\check{D}^0_x` under maps inducing isomorphisms on every `M_{x_i}`.
* `Papers.arxiv_2406_18185.shiftedGlobalCechComplex`,
  `Papers.arxiv_2406_18185.singleZeroComplex`,
  `Papers.arxiv_2406_18185.shiftedGlobalCechToCech`,
  `Papers.arxiv_2406_18185.cechToSingleZero`, `Papers.arxiv_2406_18185.globalCechShortComplex`,
  `Papers.arxiv_2406_18185.globalCech_shortExact`,
  `Papers.arxiv_2406_18185.cechH0EquivPowerTorsion`,
  `Papers.arxiv_2406_18185.cechH0ToModule`, `Papers.arxiv_2406_18185.toGlobalCechZero`,
  `Papers.arxiv_2406_18185.globalCechZeroToCechH1`,
  `Papers.arxiv_2406_18185.cokerToGlobalCechZeroEquivCechH1`: the short exact sequence of
  complexes `0 → \check{D}_x(M)[-1] → \check{C}_x(M) → M[0] → 0` and the induced natural 4-term
  exact sequence `0 → \check{H}^0_x(M) → M → \check{D}^0_x(M) → \check{H}^1_x(M) → 0`.

## Source correspondence

In `arx-del.tex` (`arXiv:2406.18185`), Section 2 (B)
(lines 272–285):
* Global Čech complex `\check{D}_x(M)` and `\check{D}^0_x(M) := H^0(\check{D}_x(M))`:
  `globalCechComplex`, `globalCechZero`.
* Short exact sequence `0 → \check{D}_x(M)[-1] → \check{C}_x(M) → M[0] → 0`:
  `shiftedGlobalCechComplex`, `singleZeroComplex`, `shiftedGlobalCechToCech`, `cechToSingleZero`,
  `globalCechShortComplex`, `globalCech_shortExact`.
* Induced 4-term exact sequence
  `0 → \check{H}^0_x(M) → M → \check{D}^0_x(M) → \check{H}^1_x(M) → 0`:
  `cechH0ToModule`, `cechH0EquivPowerTorsion`, `toGlobalCechZero`, `globalCechZeroToCechH1`,
  `injective_cechH0ToModule`, `exact_cechH0ToModule_toGlobalCechZero`,
  `exact_toGlobalCechZero_globalCechZeroToCechH1`, `surjective_globalCechZeroToCechH1`,
  `cokerToGlobalCechZeroEquivCechH1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_18185

open CategoryTheory Limits TauCeti

universe u v w

/-! ### Private Localization, Subset & Homology Helpers -/

section PrivateHelpers

variable {R : Type u} [CommRing R] {k : ℕ}

private def emptySubset (k : ℕ) : Set.powersetCard (Fin k) 0 :=
  Set.powersetCard.ofCard (s := (∅ : Finset (Fin k))) Finset.card_empty

private theorem emptySubset_eq (s : Set.powersetCard (Fin k) 0) : s = emptySubset k :=
  Subtype.ext (Finset.card_eq_zero.mp s.2)

private def singletonSubset (i : Fin k) : Set.powersetCard (Fin k) 1 :=
  Set.powersetCard.ofCard (s := ({i} : Finset (Fin k))) (Finset.card_singleton i)

private theorem prodSeq_singleton (x : Fin k → R) (i : Fin k) :
    prodSeq x (singletonSubset i) = x i := by
  simp [prodSeq_def, singletonSubset]

private def pairSubset {i j : Fin k} (hij : i ≠ j) : Set.powersetCard (Fin k) 2 :=
  Set.powersetCard.ofCard (s := ({i, j} : Finset (Fin k))) (Finset.card_pair hij)

private theorem prodSeq_pair (x : Fin k → R) {i j : Fin k} (hij : i ≠ j) :
    prodSeq x (pairSubset hij) = x i * x j := by
  simp [prodSeq_def, pairSubset, Finset.prod_pair hij]

private theorem basisEraseSign_pair_left {i j : Fin k} (hij : i < j) :
    ExteriorAlgebra.basisEraseSign i (pairSubset (ne_of_lt hij)).1 = 1 := by
  rw [ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hflt : {a ∈ (pairSubset (ne_of_lt hij)).1 | a < i} = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt, pairSubset,
      Set.powersetCard.val_ofCard, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact le_rfl
    · exact le_of_lt hij
  simp [hflt]

private theorem basisEraseSign_pair_right {i j : Fin k} (hij : i < j) :
    ExteriorAlgebra.basisEraseSign j (pairSubset (ne_of_lt hij)).1 = -1 := by
  rw [ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hflt : {a ∈ (pairSubset (ne_of_lt hij)).1 | a < j} = {i} := by
    ext a
    simp only [Finset.mem_filter, pairSubset, Set.powersetCard.val_ofCard, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨h, haj⟩ ↦ h.resolve_right (ne_of_lt haj),
      fun ha ↦ by subst ha; exact ⟨Or.inl rfl, hij⟩⟩
  simp [hflt]

private def locOfEq {a b : R} (h : a = b) (M : Type v) [AddCommGroup M] [Module R M] :
    LocalizedModule (.powers a) M ≃ₗ[R] LocalizedModule (.powers b) M :=
  LinearEquiv.ofLinearMap (locOfDvd (dvd_of_eq h) M) (locOfDvd (dvd_of_eq h.symm) M)
    (by rw [locOfDvd_comp, locOfDvd_self]) (by rw [locOfDvd_comp, locOfDvd_self])

private theorem locMulLeft_eq_locOfDvd (a b : R) (M : Type v) [AddCommGroup M] [Module R M] :
    locMulLeft a b M = locOfDvd (dvd_mul_right a b) M := by
  ext z
  induction z using LocalizedModule.induction_on with
  | h m s => rcases s with ⟨_, n, rfl⟩; rw [locMulLeft_mk_pow, locOfDvd_mk_pow_of_mul rfl]

private theorem locMulRight_eq_locOfDvd (a b : R) (M : Type v) [AddCommGroup M] [Module R M] :
    locMulRight a b M = locOfDvd (dvd_mul_left b a) M := by
  ext z
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rcases s with ⟨_, n, rfl⟩
    rw [locMulRight_mk_pow, locOfDvd_mk_pow_of_mul (mul_comm a b)]

private theorem cechTerm_eval_loc {x : Fin k → R} {M : Type v} [AddCommGroup M] [Module R M]
    {p : ℕ} (f : cechTerm x M p) {s t : Set.powersetCard (Fin k) p} (hst : s = t)
    {a : R} (ha : prodSeq x s ∣ a) (hb : prodSeq x t ∣ a) :
    locOfDvd ha M (f s) = locOfDvd hb M (f t) := by
  subst hst; rfl

private theorem isUnit_algebraMap_powers_one (M : Type v) [AddCommGroup M] [Module R M]
    (s : Submonoid.powers (1 : R)) :
    IsUnit (algebraMap R (Module.End R M) s.1) := by
  rcases s with ⟨_, n, rfl⟩; simp

private def locPowersOneEquiv (M : Type v) [AddCommGroup M] [Module R M] :
    LocalizedModule (.powers (1 : R)) M ≃ₗ[R] M := by
  refine LinearEquiv.ofLinearMap
    (LocalizedModule.lift (.powers (1 : R)) LinearMap.id (isUnit_algebraMap_powers_one M))
    (LocalizedModule.mkLinearMap (.powers (1 : R)) M) (by ext m; simp) ?_
  have h1 := LocalizedModule.lift_unique (.powers (1 : R))
    (LocalizedModule.mkLinearMap (.powers (1 : R)) M)
    (localizedModuleIsLocalizedModule (.powers (1 : R)) (M := M)).map_units LinearMap.id rfl
  have h2 := LocalizedModule.lift_unique (.powers (1 : R))
    (LocalizedModule.mkLinearMap (.powers (1 : R)) M)
    (localizedModuleIsLocalizedModule (.powers (1 : R)) (M := M)).map_units
    (LocalizedModule.mkLinearMap (.powers (1 : R)) M ∘ₗ
      LocalizedModule.lift (.powers (1 : R)) LinearMap.id (isUnit_algebraMap_powers_one M))
    (by ext m; simp)
  exact h2.symm.trans h1

private theorem locPowersOneEquiv_mk_one (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    locPowersOneEquiv (R := R) M (LocalizedModule.mk m 1) = m := by
  simp [locPowersOneEquiv]

private theorem eraseSubset_subset {p : ℕ} (t : Set.powersetCard (Fin k) (p + 1)) (j : Fin k)
    (hj : j ∈ t.1) : (eraseSubset t j hj).1 ⊆ t.1 := by
  intro a ha
  by_contra hat
  let x : Fin k → ℤ := fun c ↦ if c = a then 0 else 1
  have h1 : prodSeq x (eraseSubset t j hj) = 0 := by
    rw [prodSeq_def]; exact Finset.prod_eq_zero ha (by simp [x])
  have h2 : prodSeq x t = 1 := by
    rw [prodSeq_def]
    refine Finset.prod_eq_one fun c hc ↦ ?_
    simp only [x]
    split_ifs with hca
    · exact absurd (hca ▸ hc) hat
    · rfl
  have hdvd := prodSeq_erase_dvd x t j hj
  rw [h1, h2, zero_dvd_iff] at hdvd
  exact one_ne_zero hdvd

private theorem eraseSubset_pair_eq {i j : Fin k} (hij : i < j) :
    let t := pairSubset (ne_of_lt hij)
    let hi : i ∈ t.1 := Finset.mem_insert_self i {j}
    let hj : j ∈ t.1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    eraseSubset t i hi = singletonSubset j ∧ eraseSubset t j hj = singletonSubset i := by
  intro t hi hj
  have hmem : ∀ s : Set.powersetCard (Fin k) 1, s.1 ⊆ t.1 →
      s = singletonSubset i ∨ s = singletonSubset j := by
    intro s hs
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.2
    rcases Finset.mem_insert.mp (hs (ha.symm ▸ Finset.mem_singleton_self a)) with rfl | haj
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext (ha.trans (congrArg _ (Finset.mem_singleton.mp haj))))
  have hi_cases := hmem (eraseSubset t i hi) (eraseSubset_subset t i hi)
  have hj_cases := hmem (eraseSubset t j hj) (eraseSubset_subset t j hj)
  let x : Fin k → ℚ := fun _ ↦ 1
  let b := Pi.basisFun ℚ (Fin k)
  let gLin : ⋀[ℚ]^1 (Fin k → ℚ) →ₗ[ℚ] ℚ :=
    (b.exteriorPower 1).constr ℚ fun s ↦ if s = singletonSubset j then (1 : ℚ) else 0
  let g : (koszulCocomplex x 1 ℚ).X 1 := ModuleCat.ofHom gLin
  have hcech : cechDifferential x ℚ 1 (koszulToCechTerm x ℚ 1 1 g) t =
      koszulToCechTerm x ℚ 1 2 (((koszulCocomplex x 1 ℚ).d 1 2) g) t := by
    have h1 := congrArg (fun φ : (koszulCocomplex x 1 ℚ).X 1 ⟶ (cechComplex x ℚ).X 2 ↦ φ.hom g t)
      ((koszulCocomplexToCech x ℚ 1).comm 1 2)
    rw [koszulCocomplexToCech_f, koszulCocomplexToCech_f, cechComplex_d] at h1
    exact h1
  have hprod_t : prodSeq x t = 1 := by simp [prodSeq_def, x]
  have hne : (⟨i, hi⟩ : {a // a ∈ t.1}) ≠ ⟨j, hj⟩ := fun h ↦ ne_of_lt hij (congrArg Subtype.val h)
  have hattach : t.1.attach = {⟨i, hi⟩, ⟨j, hj⟩} := by
    ext ⟨a, ha⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    exact (Finset.mem_insert.mp ha).imp id Finset.mem_singleton.mp
  have hne_s : singletonSubset i ≠ singletonSubset j := fun h ↦
    ne_of_lt hij (Finset.singleton_injective (congrArg Subtype.val h))
  have hrhs_val : (((koszulCocomplex x 1 ℚ).d 1 2) g).hom (b.exteriorPower 2 t) = 1 := by
    have hd_raw := TauCeti.ChainComplex.linearYonedaObj_d_apply
      (X := koszulComplex (Fintype.linearCombination ℚ (powSeq x 1))) (k := ℚ)
      (Y := ModuleCat.of ℚ ℚ) 1 2 g
    let φ : (koszulComplex (Fintype.linearCombination ℚ (powSeq x 1))).X 2 ⟶ ModuleCat.of ℚ ℚ :=
      ((koszulCocomplex x 1 ℚ).d 1 2) g
    have hφ : φ = (koszulComplex (Fintype.linearCombination ℚ (powSeq x 1))).d 2 1 ≫ g := hd_raw
    change φ.hom (b.exteriorPower 2 t) = 1
    rw [hφ]
    change gLin (((koszulComplex (Fintype.linearCombination ℚ (powSeq x 1))).d 2 1).hom
      (b.exteriorPower 2 t)) = 1
    rw [koszulComplex_d_apply, b.koszulDifferential_eq_sum]
    have hval : ∀ a : Fin k, Fintype.linearCombination ℚ (powSeq x 1) (b a) = 1 := fun a ↦ by
      simp [b, Pi.basisFun_apply, x]
    simp_rw [hval, one_smul]
    rw [← Finset.sum_subset (Finset.subset_univ t.1)]
    · rw [show t.1 = {i, j} from rfl, Finset.sum_pair (ne_of_lt hij), map_add,
        b.koszulDifferential_coord_exteriorPower_basis_of_mem (s := t) hi,
        b.koszulDifferential_coord_exteriorPower_basis_of_mem (s := t) hj,
        map_zsmul_unit, map_zsmul_unit, basisEraseSign_pair_left hij,
        basisEraseSign_pair_right hij, one_smul, Units.smul_def, Units.val_neg, Units.val_one,
        neg_smul, one_smul]
      have heri : Set.powersetCard.ofCard (s := t.1.erase i)
          (by simp [Finset.card_erase_of_mem hi, Set.powersetCard.card_eq]) =
            singletonSubset j := by
        apply Subtype.ext; ext a
        simp only [singletonSubset, Set.powersetCard.val_ofCard, Finset.mem_erase,
          Finset.mem_singleton, t, pairSubset, Finset.mem_insert]
        exact ⟨fun ⟨hai, h⟩ ↦ h.resolve_left hai, fun h ↦ ⟨h ▸ (ne_of_lt hij).symm, Or.inr h⟩⟩
      have herj : Set.powersetCard.ofCard (s := t.1.erase j)
          (by simp [Finset.card_erase_of_mem hj, Set.powersetCard.card_eq]) =
            singletonSubset i := by
        apply Subtype.ext; ext a
        simp only [singletonSubset, Set.powersetCard.val_ofCard, Finset.mem_erase,
          Finset.mem_singleton, t, pairSubset, Finset.mem_insert]
        exact ⟨fun ⟨haj, h⟩ ↦ h.resolve_right haj, fun h ↦ ⟨h ▸ ne_of_lt hij, Or.inl h⟩⟩
      rw [heri, herj]
      simp [gLin, hne_s]
    · intro a _ ha; rw [b.koszulDifferential_coord_exteriorPower_basis_of_notMem ha]
  have hmk : ∀ (a : Fin k) (ha : a ∈ t.1),
      locPowersOneEquiv (R := ℚ) ℚ (locOfEq hprod_t ℚ
        (locOfDvd (prodSeq_erase_dvd x t a ha) ℚ
          (koszulToCechTerm x ℚ 1 1 g (eraseSubset t a ha)))) =
        if eraseSubset t a ha = singletonSubset j then (1 : ℚ) else 0 := by
    intro a ha
    rw [koszulToCechTerm_apply]
    have hpow : (⟨prodSeq x (eraseSubset t a ha) ^ 1, 1, rfl⟩ :
        Submonoid.powers (prodSeq x (eraseSubset t a ha))) = 1 :=
      Subtype.ext (by simp [prodSeq_def, x])
    rw [hpow, locOfDvd_mk_one]
    change locPowersOneEquiv (R := ℚ) ℚ
      (locOfDvd (dvd_of_eq hprod_t) ℚ (LocalizedModule.mk _ 1)) = _
    rw [locOfDvd_mk_one, locPowersOneEquiv_mk_one]
    exact (b.exteriorPower 1).constr_basis ℚ _ (eraseSubset t a ha)
  have heval := congrArg (fun z ↦ locPowersOneEquiv (R := ℚ) ℚ (locOfEq hprod_t ℚ z)) hcech
  rw [cechDifferential_apply, hattach, Finset.sum_pair hne, basisEraseSign_pair_left hij,
    basisEraseSign_pair_right hij, one_smul, Units.smul_def, Units.val_neg, Units.val_one,
    neg_smul, one_smul, map_add, map_neg, map_add, map_neg, hmk i hi, hmk j hj,
    koszulToCechTerm_apply, hrhs_val] at heval
  have hpow_t : (⟨prodSeq x t ^ 1, 1, rfl⟩ : Submonoid.powers (prodSeq x t)) = 1 :=
    Subtype.ext (by simp [prodSeq_def, x])
  rw [hpow_t] at heval
  have hrhs1 : locPowersOneEquiv (R := ℚ) ℚ
      (locOfEq hprod_t ℚ (LocalizedModule.mk (1 : ℚ) 1)) = 1 := by
    change locPowersOneEquiv (R := ℚ) ℚ
      (locOfDvd (dvd_of_eq hprod_t) ℚ (LocalizedModule.mk (1 : ℚ) 1)) = 1
    rw [locOfDvd_mk_one, locPowersOneEquiv_mk_one]
  rw [hrhs1] at heval
  rcases hi_cases with hi_eq | hi_eq <;> rcases hj_cases with hj_eq | hj_eq
  · simp [hi_eq, hj_eq, hne_s] at heval
  · norm_num [hi_eq, hj_eq, hne_s] at heval
  · exact ⟨hi_eq, hj_eq⟩
  · simp [hi_eq, hj_eq] at heval

private theorem localizedModuleMap_comp {S : Submonoid R} {M : Type v} {N : Type w} {P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) (z : LocalizedModule S M) :
    LocalizedModule.map S (g ∘ₗ f) z = LocalizedModule.map S g (LocalizedModule.map S f z) := by
  induction z using LocalizedModule.induction_on with
  | h m s => simp [LocalizedModule.map_mk]

private theorem locOfDvd_localizedModuleMap {a b : R} (hdvd : a ∣ b) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (z : LocalizedModule (.powers a) M) :
    locOfDvd hdvd N (LocalizedModule.map (.powers a) f z) =
      LocalizedModule.map (.powers b) f (locOfDvd hdvd M z) := by
  induction z using LocalizedModule.induction_on with
  | h m s => rcases s with ⟨_, n, rfl⟩; simp [LocalizedModule.map_mk, locOfDvd_mk_pow, map_smul]

private theorem injective_localizedModuleMap_mul {a b : R} {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (hf : Function.Injective (LocalizedModule.map (.powers a) f)) :
    Function.Injective (LocalizedModule.map (.powers (a * b)) f) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.map_mk] at hz
    have hz0 : LocalizedModule.mk (f m) s = LocalizedModule.mk (0 : N) 1 := by
      simpa [LocalizedModule.zero_mk] using hz
    rw [LocalizedModule.mk_eq] at hz0
    rcases hz0 with ⟨⟨_, d, rfl⟩, hd⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero] at hd
    have hfa : LocalizedModule.map (.powers a) f (LocalizedModule.mk (b ^ d • m) 1) = 0 := by
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : Submonoid.powers a),
        LocalizedModule.mk_eq]
      refine ⟨⟨a ^ d, d, rfl⟩, ?_⟩
      simp only [Submonoid.smul_def, one_smul, smul_zero, map_smul]
      rw [← mul_smul, ← mul_pow]; exact hd
    have hma0 : LocalizedModule.mk (b ^ d • m) (1 : Submonoid.powers a) =
        LocalizedModule.mk (0 : M) 1 := by
      simpa [LocalizedModule.zero_mk] using hf (hfa.trans (map_zero _).symm)
    rw [LocalizedModule.mk_eq] at hma0
    rcases hma0 with ⟨⟨_, e, rfl⟩, he⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero] at he
    rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (a * b)), LocalizedModule.mk_eq]
    refine ⟨⟨(a * b) ^ max d e, max d e, rfl⟩, ?_⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero]
    have hcalc : (a * b) ^ max d e • m =
        (a ^ (max d e - e) * b ^ (max d e - d)) • (a ^ e • b ^ d • m) := by
      rw [← mul_smul, ← mul_smul]
      congr 1
      have ha : a ^ (max d e - e) * a ^ e = a ^ max d e := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right d e)]
      have hb : b ^ (max d e - d) * b ^ d = b ^ max d e := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left d e)]
      rw [mul_pow, ← ha, ← hb]
      ring
    rw [hcalc, he, smul_zero]

private theorem up_prev_zero : (ComplexShape.up ℕ).prev 0 = 0 :=
  ComplexShape.prev_eq_self (ComplexShape.up ℕ) (0 : ℕ) fun h ↦ Nat.succ_ne_zero _ h

private theorem up_next_zero : (ComplexShape.up ℕ).next 0 = 1 :=
  ComplexShape.next_eq' (ComplexShape.up ℕ) rfl

private theorem up_prev_one : (ComplexShape.up ℕ).prev 1 = 0 :=
  ComplexShape.prev_eq' (ComplexShape.up ℕ) rfl

private theorem up_next_one : (ComplexShape.up ℕ).next 1 = 2 :=
  ComplexShape.next_eq' (ComplexShape.up ℕ) rfl

private theorem sc'_zero_range_toCycles_eq_bot (K : CochainComplex (ModuleCat.{w} R) ℕ) :
    LinearMap.range (K.sc' 0 0 1).moduleCatToCycles = ⊥ := by
  have hf0 : (K.sc' 0 0 1).f = 0 := K.shape 0 0 (by simp)
  rw [eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  apply Subtype.ext
  change (K.sc' 0 0 1).f.hom x = 0
  rw [hf0]
  rfl

private def cochainHomologyZeroEquivKer (K : CochainComplex (ModuleCat.{w} R) ℕ) :
    K.homology 0 ≃ₗ[R] LinearMap.ker (K.d 0 1).hom :=
  ((K.homologyIsoSc' 0 0 1 up_prev_zero up_next_zero) ≪≫
    (K.sc' 0 0 1).moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.quotEquivOfEqBot _ (sc'_zero_range_toCycles_eq_bot K))

private theorem cochainHomologyZeroEquivKer_π (K : CochainComplex (ModuleCat.{w} R) ℕ)
    (c : K.cycles 0) :
    ((cochainHomologyZeroEquivKer K (K.homologyπ 0 c) : LinearMap.ker (K.d 0 1).hom) : K.X 0) =
      K.iCycles 0 c := by
  let S := K.sc' 0 0 1
  have hsc : (K.homologyIsoSc' 0 0 1 up_prev_zero up_next_zero).hom (K.homologyπ 0 c) =
      S.homologyπ ((K.cyclesIsoSc' 0 0 1 up_prev_zero up_next_zero).hom c) :=
    congrArg (fun φ : K.cycles 0 ⟶ S.homology ↦ φ.hom c)
      (K.π_homologyIsoSc'_hom 0 0 1 up_prev_zero up_next_zero)
  have hπ : S.moduleCatHomologyIso.hom
      (S.homologyπ ((K.cyclesIsoSc' 0 0 1 up_prev_zero up_next_zero).hom c)) =
      S.moduleCatLeftHomologyData.π
        (S.moduleCatCyclesIso.hom ((K.cyclesIsoSc' 0 0 1 up_prev_zero up_next_zero).hom c)) :=
    congrArg (fun φ : S.cycles ⟶ S.moduleCatLeftHomologyData.H ↦ φ.hom _)
      S.π_moduleCatCyclesIso_hom
  have hi : S.moduleCatLeftHomologyData.i
      (S.moduleCatCyclesIso.hom ((K.cyclesIsoSc' 0 0 1 up_prev_zero up_next_zero).hom c)) =
      S.iCycles ((K.cyclesIsoSc' 0 0 1 up_prev_zero up_next_zero).hom c) :=
    congrArg (fun φ : S.cycles ⟶ S.X₂ ↦ φ.hom _) S.moduleCatCyclesIso_hom_i
  have hic : S.iCycles ((K.cyclesIsoSc' 0 0 1 up_prev_zero up_next_zero).hom c) = K.iCycles 0 c :=
    congrArg (fun φ : K.cycles 0 ⟶ K.X 0 ↦ φ.hom c)
      (K.cyclesIsoSc'_hom_iCycles 0 0 1 up_prev_zero up_next_zero)
  change ((Submodule.quotEquivOfEqBot _ (sc'_zero_range_toCycles_eq_bot K))
      (S.moduleCatHomologyIso.hom
        ((K.homologyIsoSc' 0 0 1 up_prev_zero up_next_zero).hom (K.homologyπ 0 c)))).1 =
    K.iCycles 0 c
  rw [hsc, hπ]
  exact hi.trans hic

private theorem cochainHomologyZeroEquivKer_natural
    {K L : CochainComplex (ModuleCat.{w} R) ℕ} (φ : K ⟶ L) (z : K.homology 0) :
    ((cochainHomologyZeroEquivKer L ((HomologicalComplex.homologyMap φ 0) z) :
        LinearMap.ker (L.d 0 1).hom) : L.X 0) =
      (φ.f 0) ((cochainHomologyZeroEquivKer K z : LinearMap.ker (K.d 0 1).hom) : K.X 0) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).mp inferInstance z
  have hnat : (HomologicalComplex.homologyMap φ 0) (K.homologyπ 0 c) =
      L.homologyπ 0 (HomologicalComplex.cyclesMap φ 0 c) :=
    congrArg (fun ψ : K.cycles 0 ⟶ L.homology 0 ↦ ψ.hom c)
      (HomologicalComplex.homologyπ_naturality φ 0)
  have hcyc : L.iCycles 0 (HomologicalComplex.cyclesMap φ 0 c) = (φ.f 0) (K.iCycles 0 c) :=
    congrArg (fun ψ : K.cycles 0 ⟶ L.X 0 ↦ ψ.hom c) (HomologicalComplex.cyclesMap_i φ 0)
  rw [hnat, cochainHomologyZeroEquivKer_π, cochainHomologyZeroEquivKer_π, hcyc]

private def cochainHomologyOneEquivQuot (K : CochainComplex (ModuleCat.{w} R) ℕ) :
    K.homology 1 ≃ₗ[R]
      (LinearMap.ker (K.d 1 2).hom ⧸ LinearMap.range (K.sc' 0 1 2).moduleCatToCycles) :=
  ((K.homologyIsoSc' 0 1 2 up_prev_one up_next_one) ≪≫
    (K.sc' 0 1 2).moduleCatHomologyIso).toLinearEquiv

private theorem cochainHomologyOneEquivQuot_π (K : CochainComplex (ModuleCat.{w} R) ℕ)
    (c : K.cycles 1) :
    cochainHomologyOneEquivQuot K (K.homologyπ 1 c) =
      Submodule.Quotient.mk
        ((K.sc' 0 1 2).moduleCatCyclesIso.hom
          ((K.cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c)) := by
  let S := K.sc' 0 1 2
  have hsc : (K.homologyIsoSc' 0 1 2 up_prev_one up_next_one).hom (K.homologyπ 1 c) =
      S.homologyπ ((K.cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c) :=
    congrArg (fun φ : K.cycles 1 ⟶ S.homology ↦ φ.hom c)
      (K.π_homologyIsoSc'_hom 0 1 2 up_prev_one up_next_one)
  have hπ : S.moduleCatHomologyIso.hom
      (S.homologyπ ((K.cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c)) =
      Submodule.Quotient.mk
        (S.moduleCatCyclesIso.hom ((K.cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c)) :=
    congrArg (fun φ : S.cycles ⟶ S.moduleCatLeftHomologyData.H ↦ φ.hom _)
      S.π_moduleCatCyclesIso_hom
  change S.moduleCatHomologyIso.hom
      ((K.homologyIsoSc' 0 1 2 up_prev_one up_next_one).hom (K.homologyπ 1 c)) = _
  rw [hsc, hπ]

end PrivateHelpers

/-! ### Degree-0 and Degree-1 Explicit Characterizations -/

section DegreeZeroOne

variable {R : Type u} [CommRing R] {k : ℕ}

/-- Canonical `R`-linear equivalence identifying the degree-`0` Čech term `\check{C}^0_x(M)` with
`M`. -/
def cechTermZeroEquiv (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    cechTerm x M 0 ≃ₗ[R] M where
  toFun f :=
    locPowersOneEquiv (R := R) M (locOfEq (prodSeq_empty x (emptySubset k)) M (f (emptySubset k)))
  invFun m s := (locOfEq (prodSeq_empty x s) M).symm ((locPowersOneEquiv (R := R) M).symm m)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv f := by ext s; rw [emptySubset_eq s]; simp
  right_inv m := by simp

@[simp]
theorem cechTermZeroEquiv_symm_apply (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (m : M) (s : Set.powersetCard (Fin k) 0) :
    (cechTermZeroEquiv x M).symm m s = LocalizedModule.mk m 1 := by
  change locOfDvd (dvd_of_eq (prodSeq_empty x s).symm) M (LocalizedModule.mk m 1) =
    LocalizedModule.mk m 1
  exact locOfDvd_mk_one _ M m

/-- Evaluating `cechTermZeroEquiv` on a degree-`0` Čech cochain represented by `m / 1`. -/
theorem cechTermZeroEquiv_apply_mk_one (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (f : cechTerm x M 0) (s : Set.powersetCard (Fin k) 0) (m : M)
    (hm : f s = LocalizedModule.mk m 1) :
    cechTermZeroEquiv x M f = m := by
  have hs : s = emptySubset k := emptySubset_eq s
  subst hs
  change locPowersOneEquiv (R := R) M (locOfDvd (dvd_of_eq (prodSeq_empty x (emptySubset k))) M
    (f (emptySubset k))) = m
  rw [hm, locOfDvd_mk_one, locPowersOneEquiv_mk_one]

/-- Canonical `R`-linear equivalence identifying the degree-`1` Čech term `\check{C}^1_x(M)` with
`∀ i : Fin k, M_{x_i}`. -/
def cechTermOneEquiv (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    cechTerm x M 1 ≃ₗ[R] (∀ i : Fin k, LocalizedModule (.powers (x i)) M) where
  toFun f i := locOfEq (prodSeq_singleton x i) M (f (singletonSubset i))
  invFun g s :=
    let i : Fin k := (Finset.card_eq_one.mp s.2).choose
    have hs : s = singletonSubset i := Subtype.ext (Finset.card_eq_one.mp s.2).choose_spec
    locOfDvd (dvd_of_eq (by rw [hs, prodSeq_singleton] : x i = prodSeq x s)) M (g i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv f := by
    ext s
    let i : Fin k := (Finset.card_eq_one.mp s.2).choose
    have hs : s = singletonSubset i := Subtype.ext (Finset.card_eq_one.mp s.2).choose_spec
    change locOfDvd _ M (locOfDvd _ M (f (singletonSubset i))) = f s
    rw [← LinearMap.comp_apply, locOfDvd_comp, cechTerm_eval_loc f hs.symm _ (dvd_refl _),
      locOfDvd_self, LinearMap.id_apply]
  right_inv g := by
    ext i
    let j : Fin k := (Finset.card_eq_one.mp (singletonSubset i).2).choose
    have hj : (singletonSubset i).1 = {j} :=
      (Finset.card_eq_one.mp (singletonSubset i).2).choose_spec
    have hij : j = i :=
      Finset.mem_singleton.mp (show j ∈ ({i} : Finset (Fin k)) by
        change j ∈ (singletonSubset i).1; rw [hj]; exact Finset.mem_singleton_self j)
    have hstep : ∀ (j' : Fin k) (hji : j' = i) (hp : x j' = prodSeq x (singletonSubset i)),
        locOfDvd (dvd_of_eq (prodSeq_singleton x i)) M
          (locOfDvd (dvd_of_eq hp) M (g j')) = g i := by
      rintro j' rfl hp
      rw [← LinearMap.comp_apply, locOfDvd_comp, locOfDvd_self, LinearMap.id_apply]
    exact hstep j hij (by rw [hij, prodSeq_singleton])

private theorem cechTermOneEquiv_apply_priv (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (f : cechTerm x M 1) (i : Fin k) :
    cechTermOneEquiv x M f i =
      locOfDvd (dvd_of_eq (prodSeq_singleton x i)) M (f (singletonSubset i)) := by
  rfl

/-- Explicit formula for `cechDifferential x M 0` under `cechTermZeroEquiv` and
`cechTermOneEquiv`: it sends `m : M` to `(LocalizedModule.mkLinearMap (.powers (x i)) M m)_i`. -/
@[simp]
theorem cechTermOneEquiv_cechDifferential_zero_symm (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (m : M) (i : Fin k) :
    cechTermOneEquiv x M (cechDifferential x M 0 ((cechTermZeroEquiv x M).symm m)) i =
      LocalizedModule.mkLinearMap (.powers (x i)) M m := by
  rw [cechTermOneEquiv_apply_priv, cechDifferential_apply]
  have hattach : (singletonSubset i).1.attach = {⟨i, Finset.mem_singleton_self i⟩} := by
    ext ⟨a, ha⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp ha)
  have hsign : ExteriorAlgebra.basisEraseSign i (singletonSubset i).1 = 1 := by
    rw [ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    have hflt : {j ∈ (singletonSubset i).1 | j < i} = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hj
      exact le_of_eq (Finset.mem_singleton.mp hj).symm
    simp [hflt]
  rw [hattach, Finset.sum_singleton, hsign, one_smul, cechTermZeroEquiv_symm_apply,
    locOfDvd_mk_one, locOfDvd_mk_one, LocalizedModule.mkLinearMap_apply]

/-- Explicit formula for `cechDifferential x M 0` evaluated at any `f : cechTerm x M 0`. -/
theorem cechTermOneEquiv_cechDifferential_zero (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (f : cechTerm x M 0) (i : Fin k) :
    cechTermOneEquiv x M (cechDifferential x M 0 f) i =
      LocalizedModule.mkLinearMap (.powers (x i)) M (cechTermZeroEquiv x M f) := by
  have hf := ((cechTermZeroEquiv x M).symm_apply_apply f).symm
  conv_lhs => rw [hf]
  exact cechTermOneEquiv_cechDifferential_zero_symm x M (cechTermZeroEquiv x M f) i

private theorem cechDifferential_one_pair (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (f : cechTerm x M 1) {i j : Fin k} (hij : i < j) :
    locOfDvd (dvd_of_eq (prodSeq_pair x (ne_of_lt hij))) M
        (cechDifferential x M 1 f (pairSubset (ne_of_lt hij))) =
      locMulRight (x i) (x j) M (cechTermOneEquiv x M f j) -
        locMulLeft (x i) (x j) M (cechTermOneEquiv x M f i) := by
  let t := pairSubset (ne_of_lt hij)
  have hi : i ∈ t.1 := Finset.mem_insert_self i {j}
  have hj : j ∈ t.1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hne : (⟨i, hi⟩ : {a // a ∈ t.1}) ≠ ⟨j, hj⟩ := fun h ↦ ne_of_lt hij (congrArg Subtype.val h)
  have hattach : t.1.attach = {⟨i, hi⟩, ⟨j, hj⟩} := by
    ext ⟨a, ha⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    exact (Finset.mem_insert.mp ha).imp id Finset.mem_singleton.mp
  obtain ⟨herase_i, herase_j⟩ := eraseSubset_pair_eq hij
  rw [cechDifferential_apply, hattach, Finset.sum_pair hne, basisEraseSign_pair_left hij,
    basisEraseSign_pair_right hij, one_smul, Units.smul_def, Units.val_neg, Units.val_one,
    neg_smul, one_smul, map_add, map_neg, ← sub_eq_add_neg]
  congr 1
  · rw [cechTermOneEquiv_apply_priv, locMulRight_eq_locOfDvd, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, locOfDvd_comp, locOfDvd_comp]
    exact cechTerm_eval_loc f herase_i _ _
  · rw [cechTermOneEquiv_apply_priv, locMulLeft_eq_locOfDvd, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, locOfDvd_comp, locOfDvd_comp]
    exact cechTerm_eval_loc f herase_j _ _

/-- Explicit characterization of `LinearMap.ker (cechDifferential x M 1)` in terms of overlap
compatibility in `M_{x_i x_j}`. -/
theorem mem_ker_cechDifferential_one_iff (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (f : cechTerm x M 1) :
    f ∈ LinearMap.ker (cechDifferential x M 1) ↔
      ∀ i j : Fin k,
        locMulLeft (x i) (x j) M (cechTermOneEquiv x M f i) =
          locMulRight (x i) (x j) M (cechTermOneEquiv x M f j) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hf i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hpair := cechDifferential_one_pair x M f hij
      rw [hf, cechTerm_zero_apply, map_zero] at hpair
      exact (sub_eq_zero.mp hpair.symm).symm
    · rw [locMulLeft_eq_locOfDvd, locMulRight_eq_locOfDvd]
    · have hpair := cechDifferential_one_pair x M f hji
      rw [hf, cechTerm_zero_apply, map_zero] at hpair
      have hcomm := congrArg (locOfDvd (dvd_of_eq (mul_comm (x j) (x i))) M)
        (sub_eq_zero.mp hpair.symm).symm
      rw [locMulLeft_eq_locOfDvd, locMulRight_eq_locOfDvd, ← LinearMap.comp_apply,
        ← LinearMap.comp_apply, locOfDvd_comp, locOfDvd_comp] at hcomm
      rw [locMulLeft_eq_locOfDvd, locMulRight_eq_locOfDvd]
      exact hcomm.symm
  · intro h
    ext t
    rw [cechTerm_zero_apply]
    obtain ⟨a, b, hab, htab⟩ := Finset.card_eq_two.mp t.2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have ht : t = pairSubset (ne_of_lt hlt) := Subtype.ext htab
      subst ht
      apply (locOfEq (prodSeq_pair x (ne_of_lt hlt)) M).injective
      change locOfDvd _ M _ = locOfDvd _ M 0
      rw [map_zero, cechDifferential_one_pair x M f hlt, sub_eq_zero]
      exact (h a b).symm
    · have ht : t = pairSubset (ne_of_lt hgt) := Subtype.ext (by rw [htab, Finset.pair_comm]; rfl)
      subst ht
      apply (locOfEq (prodSeq_pair x (ne_of_lt hgt)) M).injective
      change locOfDvd _ M _ = locOfDvd _ M 0
      rw [map_zero, cechDifferential_one_pair x M f hgt, sub_eq_zero]
      exact (h b a).symm

/-- Explicit characterization of when a tuple in `∀ i, M_{x_i}` maps into the kernel of
`cechDifferential x M 1`. -/
theorem cechDifferential_one_symm_eq_zero_iff (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (g : ∀ i : Fin k, LocalizedModule (.powers (x i)) M) :
    cechDifferential x M 1 ((cechTermOneEquiv x M).symm g) = 0 ↔
      ∀ i j : Fin k, locMulLeft (x i) (x j) M (g i) = locMulRight (x i) (x j) M (g j) := by
  rw [← LinearMap.mem_ker, mem_ker_cechDifferential_one_iff]
  simp

end DegreeZeroOne

/-! ### Global Čech Complex `\check{D}_x(M)` and `\check{D}^0_x(M)` -/

section GlobalCech

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The **global Čech complex** `\check{D}_x(M)` of `M` with respect to `x : Fin k → R`,
obtained by truncating `\check{C}_x(M)` in degree `0` and shifting left by `1`. -/
@[expose] def globalCechComplex (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of R (cechTerm x M (p + 1)))
    (fun p ↦ ModuleCat.ofHom (cechDifferential x M (p + 1)))
    fun p ↦ ModuleCat.hom_ext (cechDifferential_comp_cechDifferential x M (p + 1))

@[simp]
theorem globalCechComplex_X (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (p : ℕ) :
    (globalCechComplex x M).X p = ModuleCat.of R (cechTerm x M (p + 1)) := by
  rfl

theorem globalCechComplex_d (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (p : ℕ) :
    (globalCechComplex x M).d p (p + 1) = ModuleCat.ofHom (cechDifferential x M (p + 1)) := by
  simp [globalCechComplex]

@[simp]
theorem globalCechComplex_d_apply (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (p : ℕ) (f : cechTerm x M (p + 1)) :
    ((globalCechComplex x M).d p (p + 1)).hom f = cechDifferential x M (p + 1) f :=
  congr($(globalCechComplex_d x M p).hom f)

/-- The degree-`0` cohomology `\check{D}^0_x(M) := H^0(\check{D}_x(M))` of the global Čech
complex. -/
@[expose] def globalCechZero (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    ModuleCat.{max u v} R :=
  (globalCechComplex x M).homology 0

/-- Definitional expansion of `globalCechZero`. -/
theorem globalCechZero_def (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    globalCechZero x M = (globalCechComplex x M).homology 0 := by
  rfl

/-- The submodule of `∀ i : Fin k, M_{x_i}` consisting of tuples compatible on overlaps
`M_{x_i x_j}`. -/
def globalCechTuple (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    Submodule R (∀ i : Fin k, LocalizedModule (.powers (x i)) M) where
  carrier := { f | ∀ i j : Fin k,
    locMulLeft (x i) (x j) M (f i) = locMulRight (x i) (x j) M (f j) }
  add_mem' {f g} hf hg i j := by simp [hf i j, hg i j]
  zero_mem' i j := by simp
  smul_mem' r {f} hf i j := by simp [hf i j]

@[simp]
theorem mem_globalCechTuple_iff (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (f : ∀ i : Fin k, LocalizedModule (.powers (x i)) M) :
    f ∈ globalCechTuple x M ↔
      ∀ i j : Fin k, locMulLeft (x i) (x j) M (f i) = locMulRight (x i) (x j) M (f j) := by
  rfl

/-- Canonical `R`-linear equivalence `\check{D}^0_x(M) ≃ₗ[R] ker (d^1)`. -/
def globalCechZeroEquivKer (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    globalCechZero x M ≃ₗ[R] LinearMap.ker (cechDifferential x M 1) :=
  (cochainHomologyZeroEquivKer (globalCechComplex x M)).trans
    (LinearEquiv.ofEq _ _ (by rw [globalCechComplex_d]; rfl))

/-- Canonical `R`-linear equivalence identifying `\check{D}^0_x(M)` with the submodule of
overlap-compatible tuples in `∀ i : Fin k, M_{x_i}`. -/
def globalCechZeroEquivTuple (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    globalCechZero x M ≃ₗ[R] globalCechTuple x M :=
  (globalCechZeroEquivKer x M).trans
    { toFun := fun f ↦ ⟨cechTermOneEquiv x M f.1,
        (mem_ker_cechDifferential_one_iff x M f.1).mp f.2⟩
      invFun := fun g ↦ ⟨(cechTermOneEquiv x M).symm g.1,
        (cechDifferential_one_symm_eq_zero_iff x M g.1).mpr g.2⟩
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp
      left_inv := fun f ↦ by ext s; simp
      right_inv := fun g ↦ by ext i; simp }

/-- The `i`-th localization coordinate `\check{D}^0_x(M) →ₗ[R] M_{x_i}`. -/
def globalCechZeroCoord (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (i : Fin k) :
    globalCechZero x M →ₗ[R] LocalizedModule (.powers (x i)) M :=
  (LinearMap.proj i).comp ((globalCechTuple x M).subtype.comp
    (globalCechZeroEquivTuple x M).toLinearMap)

theorem globalCechZeroCoord_eq_tuple (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (i : Fin k) (a : globalCechZero x M) :
    globalCechZeroCoord x M i a = (globalCechZeroEquivTuple x M a).1 i := by
  rfl

theorem globalCechZeroCoord_eq_ker (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (i : Fin k) (a : globalCechZero x M) :
    globalCechZeroCoord x M i a = cechTermOneEquiv x M (globalCechZeroEquivKer x M a).1 i := by
  rfl

/-- Extensionality for `\check{D}^0_x(M)` in terms of its coordinates in `M_{x_i}`. -/
@[ext]
theorem globalCechZero_ext {x : Fin k → R} {M : Type v} [AddCommGroup M] [Module R M]
    {a b : globalCechZero x M}
    (h : ∀ i : Fin k, globalCechZeroCoord x M i a = globalCechZeroCoord x M i b) : a = b := by
  apply (globalCechZeroEquivTuple x M).injective
  ext i; exact h i

/-- Overlap compatibility of the coordinates of any element of `\check{D}^0_x(M)`. -/
theorem globalCechZeroCoord_compat (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (a : globalCechZero x M) (i j : Fin k) :
    locMulLeft (x i) (x j) M (globalCechZeroCoord x M i a) =
      locMulRight (x i) (x j) M (globalCechZeroCoord x M j a) :=
  (globalCechZeroEquivTuple x M a).2 i j

/-- Construct an element of `\check{D}^0_x(M)` from an overlap-compatible tuple in
`∀ i : Fin k, M_{x_i}`. -/
def globalCechZeroMk (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (f : ∀ i : Fin k, LocalizedModule (.powers (x i)) M)
    (hf : ∀ i j : Fin k, locMulLeft (x i) (x j) M (f i) = locMulRight (x i) (x j) M (f j)) :
    globalCechZero x M :=
  (globalCechZeroEquivTuple x M).symm ⟨f, hf⟩

@[simp]
theorem globalCechZeroEquivTuple_mk (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (f : ∀ i : Fin k, LocalizedModule (.powers (x i)) M)
    (hf : ∀ i j : Fin k, locMulLeft (x i) (x j) M (f i) = locMulRight (x i) (x j) M (f j)) :
    globalCechZeroEquivTuple x M (globalCechZeroMk x M f hf) =
      ⟨f, (mem_globalCechTuple_iff x M f).mpr hf⟩ := by
  simp [globalCechZeroMk]

@[simp]
theorem globalCechZeroCoord_mk (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M]
    (f : ∀ i : Fin k, LocalizedModule (.powers (x i)) M)
    (hf : ∀ i j : Fin k, locMulLeft (x i) (x j) M (f i) = locMulRight (x i) (x j) M (f j))
    (i : Fin k) :
    globalCechZeroCoord x M i (globalCechZeroMk x M f hf) = f i := by
  rw [globalCechZeroCoord_eq_tuple, globalCechZeroEquivTuple_mk]

end GlobalCech

/-! ### Functoriality in `M` and Localization Invariance -/

section Functoriality

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The induced `R`-linear map `cechTerm x M p →ₗ[R] cechTerm x N p` for `f : M →ₗ[R] N`. -/
def cechTermMap (x : Fin k → R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (p : ℕ) :
    cechTerm x M p →ₗ[R] cechTerm x N p where
  toFun g s := LocalizedModule.map (.powers (prodSeq x s)) f (g s)
  map_add' g₁ g₂ := by
    ext s
    change LocalizedModule.map (.powers (prodSeq x s)) f (g₁ s + g₂ s) =
      LocalizedModule.map (.powers (prodSeq x s)) f (g₁ s) +
        LocalizedModule.map (.powers (prodSeq x s)) f (g₂ s)
    exact map_add _ _ _
  map_smul' r g := by
    ext s
    change LocalizedModule.map (.powers (prodSeq x s)) f (r • g s) =
      r • LocalizedModule.map (.powers (prodSeq x s)) f (g s)
    exact ((LocalizedModule.map (.powers (prodSeq x s)) f).restrictScalars R).map_smul r (g s)

@[simp]
theorem cechTermMap_apply (x : Fin k → R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (p : ℕ) (g : cechTerm x M p)
    (s : Set.powersetCard (Fin k) p) :
    cechTermMap x f p g s = LocalizedModule.map (.powers (prodSeq x s)) f (g s) := by
  rfl

@[simp]
theorem cechTermMap_id (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (p : ℕ) :
    cechTermMap x (LinearMap.id (R := R) (M := M)) p = LinearMap.id := by
  ext g s; simp [LocalizedModule.map_id]

@[simp]
theorem cechTermMap_comp (x : Fin k → R) {M : Type v} {N : Type w} {P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) (p : ℕ) :
    cechTermMap x (g ∘ₗ f) p = cechTermMap x g p ∘ₗ cechTermMap x f p := by
  ext h s; exact localizedModuleMap_comp g f (h s)

/-- Naturality of the Čech coboundary `cechDifferential` in the module `M`. -/
theorem cechDifferential_natural (x : Fin k → R) {M : Type v} {N : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (p : ℕ) :
    cechTermMap x f (p + 1) ∘ₗ cechDifferential x M p =
      cechDifferential x N p ∘ₗ cechTermMap x f p := by
  ext g t
  simp only [LinearMap.comp_apply, cechTermMap_apply, cechDifferential_apply, map_sum,
    map_zsmul_unit]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [locOfDvd_localizedModuleMap]

/-- Cochain map `\check{C}_x(M) ⟶ \check{C}_x(N)` induced by `f : M →ₗ[R] N`. -/
def cechComplexMap (x : Fin k → R) {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    cechComplex x M ⟶ cechComplex x N :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (cechTermMap x f p)) fun p ↦ by
    rw [cechComplex_d, cechComplex_d]
    exact ModuleCat.hom_ext (cechDifferential_natural x f p).symm

@[simp]
theorem cechComplexMap_f (x : Fin k → R) {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (p : ℕ) :
    (cechComplexMap x f).f p = ModuleCat.ofHom (cechTermMap x f p) := by
  rfl

@[simp]
theorem cechComplexMap_id (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    cechComplexMap x (LinearMap.id (R := R) (M := M)) = 𝟙 (cechComplex x M) := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  rw [cechComplexMap_f, cechTermMap_id, HomologicalComplex.id_f]
  rfl

@[simp]
theorem cechComplexMap_comp (x : Fin k → R) {M N P : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    cechComplexMap x (g ∘ₗ f) = cechComplexMap x f ≫ cechComplexMap x g := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  rw [cechComplexMap_f, cechTermMap_comp, HomologicalComplex.comp_f, cechComplexMap_f,
    cechComplexMap_f]
  rfl

/-- Cochain map `\check{D}_x(M) ⟶ \check{D}_x(N)` induced by `f : M →ₗ[R] N`. -/
def globalCechComplexMap (x : Fin k → R) {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    globalCechComplex x M ⟶ globalCechComplex x N :=
  CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom (cechTermMap x f (p + 1))) fun p ↦ by
    rw [globalCechComplex_d, globalCechComplex_d]
    exact ModuleCat.hom_ext (cechDifferential_natural x f (p + 1)).symm

@[simp]
theorem globalCechComplexMap_f (x : Fin k → R) {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (p : ℕ) :
    (globalCechComplexMap x f).f p = ModuleCat.ofHom (cechTermMap x f (p + 1)) := by
  rfl

@[simp]
theorem globalCechComplexMap_id (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    globalCechComplexMap x (LinearMap.id (R := R) (M := M)) = 𝟙 (globalCechComplex x M) := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  rw [globalCechComplexMap_f, cechTermMap_id, HomologicalComplex.id_f]
  rfl

@[simp]
theorem globalCechComplexMap_comp (x : Fin k → R) {M N P : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    globalCechComplexMap x (g ∘ₗ f) = globalCechComplexMap x f ≫ globalCechComplexMap x g := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
  rw [globalCechComplexMap_f, cechTermMap_comp, HomologicalComplex.comp_f,
    globalCechComplexMap_f, globalCechComplexMap_f]
  rfl

/-- Induced `R`-linear map on Čech cohomology `\check{H}^i_x(M) →ₗ[R] \check{H}^i_x(N)`. -/
def cechCohomologyMap (x : Fin k → R) {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (i : ℕ) :
    cechCohomology x M i →ₗ[R] cechCohomology x N i :=
  (HomologicalComplex.homologyMap (cechComplexMap x f) i).hom

/-- Definitional expansion of `cechCohomologyMap`. -/
theorem cechCohomologyMap_def (x : Fin k → R) {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (i : ℕ) :
    cechCohomologyMap x f i = (HomologicalComplex.homologyMap (cechComplexMap x f) i).hom := by
  rfl

@[simp]
theorem cechCohomologyMap_id (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] (i : ℕ) :
    cechCohomologyMap x (LinearMap.id (R := R) (M := M)) i = LinearMap.id := by
  rw [cechCohomologyMap_def, cechComplexMap_id, HomologicalComplex.homologyMap_id]; rfl

@[simp]
theorem cechCohomologyMap_comp (x : Fin k → R) {M N P : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) (i : ℕ) :
    cechCohomologyMap x (g ∘ₗ f) i = cechCohomologyMap x g i ∘ₗ cechCohomologyMap x f i := by
  rw [cechCohomologyMap_def, cechCohomologyMap_def, cechCohomologyMap_def, cechComplexMap_comp,
    HomologicalComplex.homologyMap_comp]
  rfl

/-- Induced `R`-linear map `\check{D}^0_x(M) →ₗ[R] \check{D}^0_x(N)` for `f : M →ₗ[R] N`
(universe-polymorphic across `M : Type v` and `N : Type w`). -/
def globalCechZeroMap (x : Fin k → R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    globalCechZero x M →ₗ[R] globalCechZero x N where
  toFun a :=
    globalCechZeroMk x N
      (fun i ↦ LocalizedModule.map (.powers (x i)) f (globalCechZeroCoord x M i a))
      fun i j ↦ by
        rw [locMulLeft_eq_locOfDvd, locMulRight_eq_locOfDvd, locOfDvd_localizedModuleMap,
          locOfDvd_localizedModuleMap]
        have hc := globalCechZeroCoord_compat x M a i j
        rw [locMulLeft_eq_locOfDvd, locMulRight_eq_locOfDvd] at hc
        exact congrArg (LocalizedModule.map (.powers (x i * x j)) f) hc
  map_add' _ _ := by ext i; simp
  map_smul' r a := by
    ext i
    simp only [RingHom.id_apply, globalCechZeroCoord_mk, map_smul]
    exact ((LocalizedModule.map (.powers (x i)) f).restrictScalars R).map_smul r
      (globalCechZeroCoord x M i a)

@[simp]
theorem globalCechZeroCoord_map (x : Fin k → R) {M : Type v} {N : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (i : Fin k)
    (a : globalCechZero x M) :
    globalCechZeroCoord x N i (globalCechZeroMap x f a) =
      LocalizedModule.map (.powers (x i)) f (globalCechZeroCoord x M i a) := by
  simp [globalCechZeroMap]

@[simp]
theorem globalCechZeroMap_id (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    globalCechZeroMap x (LinearMap.id (R := R) (M := M)) = LinearMap.id := by
  ext a i; simp [LocalizedModule.map_id]

@[simp]
theorem globalCechZeroMap_comp (x : Fin k → R) {M : Type v} {N : Type w} {P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    globalCechZeroMap x (g ∘ₗ f) = globalCechZeroMap x g ∘ₗ globalCechZeroMap x f := by
  ext a i; simp [localizedModuleMap_comp]

/-- When `M` and `N` live in the same universe, `globalCechZeroMap x f` coincides with the map
induced on `H^0` by `globalCechComplexMap x f`. -/
theorem globalCechZeroMap_eq_homologyMap (x : Fin k → R) {M N : Type v} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    globalCechZeroMap x f = (HomologicalComplex.homologyMap (globalCechComplexMap x f) 0).hom := by
  ext a i
  rw [globalCechZeroCoord_map, globalCechZeroCoord_eq_ker, globalCechZeroCoord_eq_ker]
  let g : cechTerm x M 1 := (cochainHomologyZeroEquivKer (globalCechComplex x M) a).1
  have hnat : (cochainHomologyZeroEquivKer (globalCechComplex x N)
      ((HomologicalComplex.homologyMap (globalCechComplexMap x f) 0) a)).1 =
      cechTermMap x f 1 g :=
    cochainHomologyZeroEquivKer_natural (globalCechComplexMap x f) a
  change LocalizedModule.map (.powers (x i)) f (cechTermOneEquiv x M g i) =
    cechTermOneEquiv x N
      (cochainHomologyZeroEquivKer (globalCechComplex x N)
        ((HomologicalComplex.homologyMap (globalCechComplexMap x f) 0) a)).1 i
  rw [hnat, cechTermOneEquiv_apply_priv, cechTermOneEquiv_apply_priv, cechTermMap_apply,
    locOfDvd_localizedModuleMap]

/-- If `f : M →ₗ[R] N` induces a bijection `M_{x_i} → N_{x_i}` for every `i`, then
`globalCechZeroMap x f : \check{D}^0_x(M) →ₗ[R] \check{D}^0_x(N)` is bijective. -/
theorem globalCechZeroMap_bijective_of_localized_bijective (x : Fin k → R) {M : Type v}
    {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (hf : ∀ i : Fin k, Function.Bijective (LocalizedModule.map (.powers (x i)) f)) :
    Function.Bijective (globalCechZeroMap x f) := by
  constructor
  · intro a b hab
    ext i
    apply (hf i).1
    simpa only [globalCechZeroCoord_map] using congrArg (globalCechZeroCoord x N i) hab
  · intro b
    choose g hg using fun i ↦ (hf i).2 (globalCechZeroCoord x N i b)
    have hcompat : ∀ i j : Fin k,
        locMulLeft (x i) (x j) M (g i) = locMulRight (x i) (x j) M (g j) := by
      intro i j
      apply injective_localizedModuleMap_mul (hf i).1
      rw [locMulLeft_eq_locOfDvd, locMulRight_eq_locOfDvd, ← locOfDvd_localizedModuleMap,
        ← locOfDvd_localizedModuleMap, hg i, hg j]
      have hc := globalCechZeroCoord_compat x N b i j
      rw [locMulLeft_eq_locOfDvd, locMulRight_eq_locOfDvd] at hc
      exact hc
    refine ⟨globalCechZeroMk x M g hcompat, ?_⟩
    ext i; simp [hg i]

/-- `R`-linear equivalence `\check{D}^0_x(M) ≃ₗ[R] \check{D}^0_x(N)` induced by a map `f` that
becomes bijective after localizing at each `x i`. -/
def globalCechZeroEquivOfLocalizedEquiv (x : Fin k → R) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : ∀ i : Fin k, Function.Bijective (LocalizedModule.map (.powers (x i)) f)) :
    globalCechZero x M ≃ₗ[R] globalCechZero x N :=
  LinearEquiv.ofBijective (globalCechZeroMap x f)
    (globalCechZeroMap_bijective_of_localized_bijective x hf)

@[simp]
theorem globalCechZeroEquivOfLocalizedEquiv_apply (x : Fin k → R) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : ∀ i : Fin k, Function.Bijective (LocalizedModule.map (.powers (x i)) f))
    (a : globalCechZero x M) :
    globalCechZeroEquivOfLocalizedEquiv x f hf a = globalCechZeroMap x f a := by
  rfl

/-- Canonical `R`-linear equivalence
`\check{D}^0_x(M) ≃ₗ[R] \check{D}^0_x(\mathcal{D}_J(M))` for `J = Ideal.span (Set.range x)`. -/
def globalCechZeroIdealTransformEquiv (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    globalCechZero x M ≃ₗ[R] globalCechZero x ((Ideal.span (Set.range x)).idealTransform M) :=
  globalCechZeroEquivOfLocalizedEquiv x
    (Ideal.idealTransform.toIdealTransform (Ideal.span (Set.range x)) M) fun i ↦
      (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
        (S := .powers (x i)) (g₁ := LocalizedModule.mkLinearMap (.powers (x i)) M)
        (g₂ := LocalizedModule.mkLinearMap (.powers (x i))
          ((Ideal.span (Set.range x)).idealTransform M))
        (l := Ideal.idealTransform.toIdealTransform (Ideal.span (Set.range x)) M)).mp
        (Ideal.idealTransform.localizedToIdealTransform_bijective (Ideal.span (Set.range x))
          (Ideal.subset_span (Set.mem_range_self i)))

@[simp]
theorem globalCechZeroIdealTransformEquiv_apply (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (a : globalCechZero x M) :
    globalCechZeroIdealTransformEquiv x M a =
      globalCechZeroMap x (Ideal.idealTransform.toIdealTransform (Ideal.span (Set.range x)) M) a :=
  by rfl

end Functoriality

/-! ### Short Exact Sequence of Complexes & 4-Term Exact Sequence ((B)) -/

section ExactSequence

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The shifted global Čech complex `\check{D}_x(M)[-1]`, with `0` in degree `0` and
`cechTerm x M (p + 1)` in degree `p + 1`. -/
def shiftedGlobalCechComplex (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of
    (fun p ↦ match p with
      | 0 => ModuleCat.of R PUnit
      | p + 1 => ModuleCat.of R (cechTerm x M (p + 1)))
    (fun p ↦ match p with
      | 0 => 0
      | p + 1 => ModuleCat.ofHom (cechDifferential x M (p + 1)))
    fun p ↦ match p with
      | 0 => by simp
      | p + 1 => ModuleCat.hom_ext (cechDifferential_comp_cechDifferential x M (p + 1))

@[simp]
theorem shiftedGlobalCechComplex_X_zero (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] : (shiftedGlobalCechComplex x M).X 0 = ModuleCat.of R PUnit := by rfl

@[simp]
theorem shiftedGlobalCechComplex_X_succ (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (p : ℕ) :
    (shiftedGlobalCechComplex x M).X (p + 1) = ModuleCat.of R (cechTerm x M (p + 1)) := by rfl

/-- The complex `M[0]` concentrated in degree `0` (lifted to `ModuleCat.{max u v} R`). -/
def singleZeroComplex (M : Type v) [AddCommGroup M] [Module R M] :
    CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of
    (fun p ↦ match p with
      | 0 => ModuleCat.of R (ULift.{u} M)
      | _ + 1 => ModuleCat.of R PUnit)
    (fun _ ↦ 0) (fun _ ↦ by simp)

@[simp]
theorem singleZeroComplex_X_zero (M : Type v) [AddCommGroup M] [Module R M] :
    (singleZeroComplex (R := R) M).X 0 = ModuleCat.of R (ULift.{u} M) := by rfl

@[simp]
theorem singleZeroComplex_X_succ (M : Type v) [AddCommGroup M] [Module R M] (p : ℕ) :
    (singleZeroComplex (R := R) M).X (p + 1) = ModuleCat.of R PUnit := by rfl

private theorem shiftedGlobalCechComplex_d_zero (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] : (shiftedGlobalCechComplex x M).d 0 1 = 0 := by
  dsimp only [shiftedGlobalCechComplex]; exact CochainComplex.of_d _ _ 0

private theorem shiftedGlobalCechComplex_d_succ (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (p : ℕ) :
    (shiftedGlobalCechComplex x M).d (p + 1) (p + 2) =
      ModuleCat.ofHom (cechDifferential x M (p + 1)) := by
  dsimp only [shiftedGlobalCechComplex]; exact CochainComplex.of_d _ _ (p + 1)

private theorem singleZeroComplex_d (M : Type v) [AddCommGroup M] [Module R M] (p : ℕ) :
    (singleZeroComplex (R := R) M).d p (p + 1) = 0 := by
  dsimp only [singleZeroComplex]; exact CochainComplex.of_d _ _ p

/-- The canonical inclusion of complexes `\check{D}_x(M)[-1] ⟶ \check{C}_x(M)`. -/
def shiftedGlobalCechToCech (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    shiftedGlobalCechComplex x M ⟶ cechComplex x M :=
  CochainComplex.ofHom
    (fun p ↦ match p with
      | 0 => 0
      | p + 1 => ModuleCat.ofHom (LinearMap.id : cechTerm x M (p + 1) →ₗ[R] cechTerm x M (p + 1)))
    fun p ↦ match p with
      | 0 => ModuleCat.hom_ext (by
          ext a
          change ((cechComplex x M).d 0 1).hom 0 =
            ((shiftedGlobalCechComplex x M).d 0 1).hom a
          rw [map_zero, shiftedGlobalCechComplex_d_zero]; rfl)
      | p + 1 => ModuleCat.hom_ext (by
          ext a
          change ((cechComplex x M).d (p + 1) (p + 2)).hom a =
            ((shiftedGlobalCechComplex x M).d (p + 1) (p + 2)).hom a
          rw [cechComplex_d, shiftedGlobalCechComplex_d_succ]; rfl)

/-- The canonical projection of complexes `\check{C}_x(M) ⟶ M[0]`. -/
def cechToSingleZero (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    cechComplex x M ⟶ singleZeroComplex (R := R) M :=
  CochainComplex.ofHom
    (fun p ↦ match p with
      | 0 => ModuleCat.ofHom
          ((ULift.moduleEquiv (R := R) (M := M)).symm.toLinearMap ∘ₗ
            (cechTermZeroEquiv x M).toLinearMap)
      | _ + 1 => 0)
    fun p ↦ match p with
      | 0 => by
        rw [singleZeroComplex_d, Limits.comp_zero, Limits.comp_zero]
      | _ + 1 => by
        rw [singleZeroComplex_d, Limits.zero_comp, Limits.comp_zero]

/-- The short complex `0 → \check{D}_x(M)[-1] → \check{C}_x(M) → M[0] → 0`. -/
def globalCechShortComplex (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    ShortComplex (CochainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (shiftedGlobalCechToCech x M) (cechToSingleZero x M) <| by
    ext p a
    cases p with
    | zero => simp [shiftedGlobalCechToCech]
    | succ p => simp [cechToSingleZero]

/-- Exactness of the short exact sequence of complexes
`0 → \check{D}_x(M)[-1] → \check{C}_x(M) → M[0] → 0`. -/
theorem globalCech_shortExact (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    (globalCechShortComplex x M).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦ ?_
  cases p with
  | zero =>
    refine ModuleCat.shortComplex_shortExact _ ?_ (fun _ _ _ ↦ rfl) ?_
    · intro a
      constructor
      · intro ha
        refine ⟨PUnit.unit, ?_⟩
        have hlin : (ULift.moduleEquiv (R := R) (M := M)).symm (cechTermZeroEquiv x M a) = 0 := ha
        have ha0 : a = 0 :=
          (cechTermZeroEquiv x M).injective
            ((congrArg ULift.down hlin).trans (map_zero (cechTermZeroEquiv x M)).symm)
        rw [ha0]; rfl
      · rintro ⟨⟨⟩, rfl⟩
        change ((cechToSingleZero x M).f 0).hom
          (((shiftedGlobalCechToCech x M).f 0).hom PUnit.unit) = 0
        have h0 : ((shiftedGlobalCechToCech x M).f 0).hom PUnit.unit = 0 := rfl
        rw [h0, map_zero]
    · intro u
      refine ⟨(cechTermZeroEquiv x M).symm (ULift.moduleEquiv (R := R) (M := M) u), ?_⟩
      change (ULift.moduleEquiv (R := R) (M := M)).symm
        (cechTermZeroEquiv x M
          ((cechTermZeroEquiv x M).symm (ULift.moduleEquiv (R := R) (M := M) u))) = u
      rw [LinearEquiv.apply_symm_apply]; rfl
  | succ p =>
    refine ModuleCat.shortComplex_shortExact _ (fun a ↦ ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ rfl⟩)
      (fun _ _ hab ↦ hab) fun u ↦ ?_
    change ∃ a : cechTerm x M (p + 1), (0 : cechTerm x M (p + 1) →ₗ[R] PUnit) a = u
    cases u; exact ⟨0, rfl⟩

private theorem mem_powerTorsion_span_range_iff (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (m : M) :
    m ∈ (Ideal.span (Set.range x)).powerTorsion M ↔
      ∀ i : Fin k, LocalizedModule.mkLinearMap (.powers (x i)) M m = 0 := by
  rw [Ideal.mem_powerTorsion_iff]
  constructor
  · rintro ⟨n, hn⟩ i
    rw [LocalizedModule.mkLinearMap_apply, ← LocalizedModule.zero_mk (1 : Submonoid.powers (x i)),
      LocalizedModule.mk_eq]
    refine ⟨⟨x i ^ n, n, rfl⟩, ?_⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero]
    exact hn (x i ^ n) (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n)
  · intro h
    classical
    let ann : Ideal R :=
      { carrier := { r : R | r • m = 0 }
        add_mem' := fun {a b} ha hb ↦ by change (a + b) • m = 0; rw [add_smul, ha, hb, add_zero]
        zero_mem' := zero_smul R m
        smul_mem' := fun c {a} ha ↦ by change (c * a) • m = 0; rw [mul_smul, ha, smul_zero] }
    have hle : Ideal.span (Set.range x) ≤ ann.radical := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hi := h i
      rw [LocalizedModule.mkLinearMap_apply, ← LocalizedModule.zero_mk (1 : Submonoid.powers (x i)),
        LocalizedModule.mk_eq] at hi
      rcases hi with ⟨⟨_, n, rfl⟩, hn⟩
      refine ⟨n, ?_⟩
      change x i ^ n • m = 0
      simpa only [Submonoid.smul_def, one_smul, smul_zero] using hn
    obtain ⟨n, hn⟩ :=
      Ideal.exists_pow_le_of_le_radical_of_fg hle ⟨Finset.image x Finset.univ, by simp⟩
    exact ⟨n, fun a ha ↦ hn ha⟩

private def cechH0EquivKer (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    cechCohomology x M 0 ≃ₗ[R] LinearMap.ker (cechDifferential x M 0) :=
  (cochainHomologyZeroEquivKer (cechComplex x M)).trans
    (LinearEquiv.ofEq _ _ (by rw [cechComplex_d]; rfl))

/-- The canonical `R`-linear map `\check{H}^0_x(M) →ₗ[R] M`. -/
def cechH0ToModule (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    cechCohomology x M 0 →ₗ[R] M :=
  (cechTermZeroEquiv x M).toLinearMap.comp
    ((LinearMap.ker (cechDifferential x M 0)).subtype.comp (cechH0EquivKer x M).toLinearMap)

/-- Injectivity of `\check{H}^0_x(M) →ₗ[R] M`. -/
theorem injective_cechH0ToModule (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Injective (cechH0ToModule x M) :=
  (cechTermZeroEquiv x M).injective.comp
    (Subtype.val_injective.comp (cechH0EquivKer x M).injective)

/-- The image of `\check{H}^0_x(M) →ₗ[R] M` equals `(Ideal.span (Set.range x)).powerTorsion M`. -/
theorem range_cechH0ToModule (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    LinearMap.range (cechH0ToModule x M) = (Ideal.span (Set.range x)).powerTorsion M := by
  ext m
  rw [LinearMap.mem_range, mem_powerTorsion_span_range_iff]
  constructor
  · rintro ⟨z, rfl⟩ i
    have hzero := congrArg (fun g ↦ cechTermOneEquiv x M g i) (cechH0EquivKer x M z).2
    rw [cechTermOneEquiv_cechDifferential_zero, map_zero, Pi.zero_apply] at hzero
    exact hzero
  · intro hm
    have hker : (cechTermZeroEquiv x M).symm m ∈ LinearMap.ker (cechDifferential x M 0) := by
      rw [LinearMap.mem_ker]
      apply (cechTermOneEquiv x M).injective
      ext i; simpa [cechTermOneEquiv_cechDifferential_zero_symm] using hm i
    refine ⟨(cechH0EquivKer x M).symm ⟨(cechTermZeroEquiv x M).symm m, hker⟩, ?_⟩
    simp [cechH0ToModule]

/-- Canonical `R`-linear equivalence
`\check{H}^0_x(M) ≃ₗ[R] (Ideal.span (Set.range x)).powerTorsion M`. -/
def cechH0EquivPowerTorsion (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    cechCohomology x M 0 ≃ₗ[R] (Ideal.span (Set.range x)).powerTorsion M :=
  (LinearEquiv.ofInjective (cechH0ToModule x M) (injective_cechH0ToModule x M)).trans
    (LinearEquiv.ofEq _ _ (range_cechH0ToModule x M))

@[simp]
theorem coe_cechH0EquivPowerTorsion_apply (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (z : cechCohomology x M 0) :
    (cechH0EquivPowerTorsion x M z : M) = cechH0ToModule x M z := by
  rfl

/-- The canonical `R`-linear map `M →ₗ[R] \check{D}^0_x(M)` sending `m` to the tuple
`(m / 1)_{i : Fin k}`. -/
def toGlobalCechZero (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    M →ₗ[R] globalCechZero x M where
  toFun m :=
    globalCechZeroMk x M (fun i ↦ LocalizedModule.mkLinearMap (.powers (x i)) M m) fun _ _ ↦ by simp
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

@[simp]
theorem globalCechZeroCoord_toGlobalCechZero (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (i : Fin k) (m : M) :
    globalCechZeroCoord x M i (toGlobalCechZero x M m) =
      LocalizedModule.mkLinearMap (.powers (x i)) M m := by
  simp [toGlobalCechZero]

/-- The kernel of `toGlobalCechZero x M` equals `(Ideal.span (Set.range x)).powerTorsion M`. -/
theorem ker_toGlobalCechZero (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    LinearMap.ker (toGlobalCechZero x M) = (Ideal.span (Set.range x)).powerTorsion M := by
  ext m
  rw [LinearMap.mem_ker, mem_powerTorsion_span_range_iff]
  exact ⟨fun hm i ↦ by simpa using congrArg (globalCechZeroCoord x M i) hm,
    fun hm ↦ by ext i; simpa using hm i⟩

/-- Exactness at `M` in `0 → \check{H}^0_x(M) → M → \check{D}^0_x(M) → \check{H}^1_x(M) → 0`. -/
theorem exact_cechH0ToModule_toGlobalCechZero (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    Function.Exact (cechH0ToModule x M) (toGlobalCechZero x M) := by
  rw [LinearMap.exact_iff, ker_toGlobalCechZero, range_cechH0ToModule]

private def cechComplexKerOneEquiv (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    LinearMap.ker (cechDifferential x M 1) ≃ₗ[R]
      LinearMap.ker (((cechComplex x M).d 1 2).hom) :=
  LinearEquiv.ofEq _ _ (by rw [cechComplex_d]; rfl)

/-- The canonical `R`-linear surjection `\check{D}^0_x(M) →ₗ[R] \check{H}^1_x(M)`. -/
def globalCechZeroToCechH1 (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    globalCechZero x M →ₗ[R] cechCohomology x M 1 :=
  (cochainHomologyOneEquivQuot (cechComplex x M)).symm.toLinearMap.comp
    ((Submodule.mkQ _).comp
      ((cechComplexKerOneEquiv x M).toLinearMap.comp (globalCechZeroEquivKer x M).toLinearMap))

/-- Surjectivity of `\check{D}^0_x(M) →ₗ[R] \check{H}^1_x(M)`. -/
theorem surjective_globalCechZeroToCechH1 (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    Function.Surjective (globalCechZeroToCechH1 x M) :=
  (cochainHomologyOneEquivQuot (cechComplex x M)).symm.surjective.comp
    ((Submodule.mkQ_surjective _).comp
      ((cechComplexKerOneEquiv x M).surjective.comp (globalCechZeroEquivKer x M).surjective))

private theorem globalCechZeroEquivKer_toGlobalCechZero (x : Fin k → R) (M : Type v)
    [AddCommGroup M] [Module R M] (m : M) :
    (globalCechZeroEquivKer x M (toGlobalCechZero x M m)).1 =
      cechDifferential x M 0 ((cechTermZeroEquiv x M).symm m) := by
  apply (cechTermOneEquiv x M).injective
  ext i
  rw [← globalCechZeroCoord_eq_ker, globalCechZeroCoord_toGlobalCechZero,
    cechTermOneEquiv_cechDifferential_zero_symm]

/-- The kernel of `globalCechZeroToCechH1 x M` equals `LinearMap.range (toGlobalCechZero x M)`. -/
theorem ker_globalCechZeroToCechH1 (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    LinearMap.ker (globalCechZeroToCechH1 x M) = LinearMap.range (toGlobalCechZero x M) := by
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  change (cochainHomologyOneEquivQuot (cechComplex x M)).symm
      (Submodule.Quotient.mk (cechComplexKerOneEquiv x M (globalCechZeroEquivKer x M a))) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨f, hf⟩
    let f' : cechTerm x M 0 := f
    refine ⟨cechTermZeroEquiv x M f', ?_⟩
    apply (globalCechZeroEquivKer x M).injective
    apply Subtype.ext
    rw [globalCechZeroEquivKer_toGlobalCechZero, LinearEquiv.symm_apply_apply]
    have hval : ((cechComplex x M).d 0 1).hom f' = (globalCechZeroEquivKer x M a).1 :=
      congrArg Subtype.val hf
    exact (cechComplex_d_apply x M 0 f').symm.trans hval
  · rintro ⟨m, rfl⟩
    refine ⟨(cechTermZeroEquiv x M).symm m, ?_⟩
    apply Subtype.ext
    change ((cechComplex x M).d 0 1).hom ((cechTermZeroEquiv x M).symm m) =
      (globalCechZeroEquivKer x M (toGlobalCechZero x M m)).1
    rw [cechComplex_d_apply, globalCechZeroEquivKer_toGlobalCechZero]

/-- Exactness at `\check{D}^0_x(M)` in
`0 → \check{H}^0_x(M) → M → \check{D}^0_x(M) → \check{H}^1_x(M) → 0`. -/
theorem exact_toGlobalCechZero_globalCechZeroToCechH1 (x : Fin k → R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    Function.Exact (toGlobalCechZero x M) (globalCechZeroToCechH1 x M) := by
  rw [LinearMap.exact_iff, ker_globalCechZeroToCechH1]

/-- Canonical `R`-linear equivalence
`\check{D}^0_x(M) ⧸ im(M → \check{D}^0_x(M)) ≃ₗ[R] \check{H}^1_x(M)`. -/
def cokerToGlobalCechZeroEquivCechH1 (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    (globalCechZero x M ⧸ LinearMap.range (toGlobalCechZero x M)) ≃ₗ[R]
      cechCohomology x M 1 :=
  (Submodule.quotEquivOfEq _ _ (ker_globalCechZeroToCechH1 x M).symm).trans
    (LinearMap.quotKerEquivOfSurjective (globalCechZeroToCechH1 x M)
      (surjective_globalCechZeroToCechH1 x M))

@[simp]
theorem cokerToGlobalCechZeroEquivCechH1_apply (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (a : globalCechZero x M) :
    cokerToGlobalCechZeroEquivCechH1 x M (Submodule.Quotient.mk a) =
      globalCechZeroToCechH1 x M a := by
  rfl

/-- Naturality of `cechH0ToModule` in `f : M →ₗ[R] N`. -/
theorem cechH0ToModule_natural (x : Fin k → R) {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    f ∘ₗ cechH0ToModule x M = cechH0ToModule x N ∘ₗ cechCohomologyMap x f 0 := by
  ext z
  simp only [LinearMap.comp_apply, cechH0ToModule, LinearEquiv.coe_coe, Submodule.coe_subtype]
  have hker : (cechH0EquivKer x N (cechCohomologyMap x f 0 z)).1 =
      cechTermMap x f 0 (cechH0EquivKer x M z).1 :=
    cochainHomologyZeroEquivKer_natural (cechComplexMap x f) z
  rw [hker]
  set g : cechTerm x M 0 := (cechH0EquivKer x M z).1
  have hval : cechTermMap x f 0 g (emptySubset k) =
      LocalizedModule.mk (f (cechTermZeroEquiv x M g)) 1 := by
    rw [cechTermMap_apply]
    conv_lhs => rw [((cechTermZeroEquiv x M).symm_apply_apply g).symm]
    rw [cechTermZeroEquiv_symm_apply, LocalizedModule.map_mk]
  exact (cechTermZeroEquiv_apply_mk_one x N (cechTermMap x f 0 g) (emptySubset k)
    (f (cechTermZeroEquiv x M g)) hval).symm

/-- Naturality of `toGlobalCechZero` in `f : M →ₗ[R] N` (universe-polymorphic). -/
theorem toGlobalCechZero_natural (x : Fin k → R) {M : Type v} {N : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    globalCechZeroMap x f ∘ₗ toGlobalCechZero x M = toGlobalCechZero x N ∘ₗ f := by
  ext m i
  simp [LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk]

/-- Naturality of `globalCechZeroToCechH1` in `f : M →ₗ[R] N`. -/
theorem globalCechZeroToCechH1_natural (x : Fin k → R) {M N : Type v} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    cechCohomologyMap x f 1 ∘ₗ globalCechZeroToCechH1 x M =
      globalCechZeroToCechH1 x N ∘ₗ globalCechZeroMap x f := by
  ext a
  simp only [LinearMap.comp_apply]
  let S₁ := (cechComplex x M).sc' 0 1 2
  let S₂ := (cechComplex x N).sc' 0 1 2
  let k₁ := cechComplexKerOneEquiv x M (globalCechZeroEquivKer x M a)
  let c₁ : (cechComplex x M).cycles 1 :=
    ((cechComplex x M).cyclesIsoSc' 0 1 2 up_prev_one up_next_one).inv
      (S₁.moduleCatCyclesIso.inv k₁)
  have hc₁ : S₁.moduleCatCyclesIso.hom
      (((cechComplex x M).cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c₁) = k₁ := by
    have h1 : ((cechComplex x M).cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c₁ =
        S₁.moduleCatCyclesIso.inv k₁ :=
      congrArg (fun φ : S₁.cycles ⟶ S₁.cycles ↦ φ.hom (S₁.moduleCatCyclesIso.inv k₁))
        ((cechComplex x M).cyclesIsoSc' 0 1 2 up_prev_one up_next_one).inv_hom_id
    rw [h1]
    exact congrArg (fun φ : S₁.moduleCatLeftHomologyData.K ⟶ S₁.moduleCatLeftHomologyData.K ↦
      φ.hom k₁) S₁.moduleCatCyclesIso.inv_hom_id
  have hlhs_arg : globalCechZeroToCechH1 x M a = (cechComplex x M).homologyπ 1 c₁ := by
    apply (cochainHomologyOneEquivQuot (cechComplex x M)).injective
    rw [cochainHomologyOneEquivQuot_π, hc₁]
    exact (cochainHomologyOneEquivQuot (cechComplex x M)).apply_symm_apply
      (Submodule.Quotient.mk k₁)
  have hnat : cechCohomologyMap x f 1 ((cechComplex x M).homologyπ 1 c₁) =
      (cechComplex x N).homologyπ 1 (HomologicalComplex.cyclesMap (cechComplexMap x f) 1 c₁) :=
    congrArg (fun ψ : (cechComplex x M).cycles 1 ⟶ cechCohomology x N 1 ↦ ψ.hom c₁)
      (HomologicalComplex.homologyπ_naturality (cechComplexMap x f) 1)
  rw [hlhs_arg, hnat]
  apply (cochainHomologyOneEquivQuot (cechComplex x N)).injective
  rw [cochainHomologyOneEquivQuot_π]
  have hrhs_arg : cochainHomologyOneEquivQuot (cechComplex x N)
      (globalCechZeroToCechH1 x N (globalCechZeroMap x f a)) =
      Submodule.Quotient.mk
        (cechComplexKerOneEquiv x N (globalCechZeroEquivKer x N (globalCechZeroMap x f a))) :=
    (cochainHomologyOneEquivQuot (cechComplex x N)).apply_symm_apply _
  rw [hrhs_arg]
  congr 1
  apply Subtype.ext
  let c₂ := HomologicalComplex.cyclesMap (cechComplexMap x f) 1 c₁
  have hi₂ : S₂.moduleCatLeftHomologyData.i
      (S₂.moduleCatCyclesIso.hom
        (((cechComplex x N).cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c₂)) =
      S₂.iCycles (((cechComplex x N).cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c₂) :=
    congrArg (fun ψ : S₂.cycles ⟶ S₂.X₂ ↦ ψ.hom _) S₂.moduleCatCyclesIso_hom_i
  have hic₂ : S₂.iCycles (((cechComplex x N).cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c₂) =
      (cechComplex x N).iCycles 1 c₂ :=
    congrArg (fun ψ : (cechComplex x N).cycles 1 ⟶ (cechComplex x N).X 1 ↦ ψ.hom _)
      ((cechComplex x N).cyclesIsoSc'_hom_iCycles 0 1 2 up_prev_one up_next_one)
  have hcyc : (cechComplex x N).iCycles 1 c₂ =
      ((cechComplexMap x f).f 1) ((cechComplex x M).iCycles 1 c₁) :=
    congrArg (fun ψ : (cechComplex x M).cycles 1 ⟶ (cechComplex x N).X 1 ↦ ψ.hom c₁)
      (HomologicalComplex.cyclesMap_i (cechComplexMap x f) 1)
  have hic₁ : (cechComplex x M).iCycles 1 c₁ = S₁.iCycles (S₁.moduleCatCyclesIso.inv k₁) :=
    congrArg (fun ψ : S₁.cycles ⟶ (cechComplex x M).X 1 ↦ ψ.hom (S₁.moduleCatCyclesIso.inv k₁))
      ((cechComplex x M).cyclesIsoSc'_inv_iCycles 0 1 2 up_prev_one up_next_one)
  have hi₁ : S₁.iCycles (S₁.moduleCatCyclesIso.inv k₁) = k₁.1 :=
    congrArg (fun ψ : S₁.moduleCatLeftHomologyData.K ⟶ S₁.X₂ ↦ ψ.hom k₁)
      S₁.moduleCatCyclesIso_inv_iCycles
  change S₂.moduleCatLeftHomologyData.i
      (S₂.moduleCatCyclesIso.hom
        (((cechComplex x N).cyclesIsoSc' 0 1 2 up_prev_one up_next_one).hom c₂)) =
    (globalCechZeroEquivKer x N (globalCechZeroMap x f a)).1
  rw [hi₂, hic₂, hcyc, hic₁, hi₁, cechComplexMap_f]
  change cechTermMap x f 1 (globalCechZeroEquivKer x M a).1 =
    (globalCechZeroEquivKer x N (globalCechZeroMap x f a)).1
  rw [globalCechZeroMap_eq_homologyMap]
  exact (cochainHomologyZeroEquivKer_natural (globalCechComplexMap x f) a).symm

end ExactSequence

end Papers.arxiv_2406_18185
