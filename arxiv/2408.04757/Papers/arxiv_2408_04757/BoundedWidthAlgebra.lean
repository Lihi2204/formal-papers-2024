module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Castaño, José Patricio Díaz Varela,
   Gabriel Savoy, "Strong standard completeness theorems for S5-modal Lukasiewicz logics",
   arXiv:2408.04757, https://arxiv.org/abs/2408.04757v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.ChainAmalgamation
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_04757.MVFilterFunctional

/-!
# Bounded-Width Monadic MV-Algebras, Rutledge Filter Extension, and Functional Representation

Formalizes bounded-width monadic MV-algebras `𝕄𝕄𝕍_k`, orthogonal sets, the three-way width-`≤ k`
characterization on FSI algebras, Rutledge prime-filter extension, and `k`-world functional
representation from Section 2.4 (`main.tex` lines 323–383) of Castaño, Díaz Varela, and Savoy
(`arXiv:2408.04757v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.widthTerm`, `HasWidthLe`, `HasWidth`, `IsOrthogonalSet`,
  `exists_orthogonalSet_of_pairwise_incomparable_isPrime`, `fsi_widthLe_tfae`, `hasWidthLe_mono`.
- `rutledge_filter_extension`, `fsi_hasWidthLe_embedding`, `fsi_hasWidth_embedding`,
  `functionalMMV_fin_hasWidthLe`, `functionalMMV_fin_hasWidth`,
  `standardFunctionalMMV_fin_hasWidthLe`, `monadicMVEquivStandardFin`.

## Source correspondence

- `(W_k)`, `𝕄𝕄𝕍_k`, orthogonal sets, and `𝕄𝕄𝕍_k ⊆ 𝕄𝕄𝕍_{k+1}` (`main.tex` lines 323–332, 346–347,
  `arXiv:2408.04757v1`): `widthTerm`, `HasWidthLe`, `HasWidth`, `IsOrthogonalSet`,
  `hasWidthLe_mono`, `hasWidth_succ_iff`.
-  (`main.tex` lines 333–345): `fsi_widthLe_tfae`,
  `IsMonadicFSI.hasWidthLe_iff_orthogonal_card_le`,
  `IsMonadicFSI.hasWidthLe_iff_exists_prime_filters`,
  `IsMonadicFSI.exists_prime_filters_of_hasWidthLe`,
  `IsMonadicFSI.exists_prime_filters_of_hasWidth`.
-  (`main.tex` lines 350–370):
  `rutledge_filter_extension`.
-  (`main.tex` lines 374–383):
  `fsi_hasWidthLe_embedding`, `fsi_hasWidth_embedding`, `functionalMMV_fin_hasWidthLe`,
  `functionalMMV_fin_hasWidth`, `standardFunctionalMMV_fin_hasWidthLe`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra

/-! ### Section 1: Bounded-Width Identity `(W_k)`, Orthogonal Sets, and FSI Characterizations -/

section BoundedWidth

private theorem mvLe_existsSubalgebra {A : Type*} [MonadicMVAlgebra A]
    {u v : existsSubalgebra A} : mvLe u v ↔ mvLe (u : A) (v : A) := Subtype.ext_iff

private theorem mvHom_map_finset_sup {α A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (f : MVHom A B) (s : Finset α) (g : α → A) :
    f (ofAsResiduatedLattice (s.sup fun i ↦ toAsResiduatedLattice (g i))) =
      ofAsResiduatedLattice (s.sup fun i ↦ toAsResiduatedLattice (f (g i))) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [ofAsResiduatedLattice_bot]
  | cons a t hat ih =>
    rw [Finset.sup_cons, Finset.sup_cons, ofAsResiduatedLattice_sup, ofAsResiduatedLattice_sup,
      f.map_mvSup, ofAsResiduatedLattice_toAsResiduatedLattice,
      ofAsResiduatedLattice_toAsResiduatedLattice, ih]

private theorem mvHom_map_finset_inf {α A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (f : MVHom A B) (s : Finset α) (g : α → A) :
    f (ofAsResiduatedLattice (s.inf fun i ↦ toAsResiduatedLattice (g i))) =
      ofAsResiduatedLattice (s.inf fun i ↦ toAsResiduatedLattice (f (g i))) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [ofAsResiduatedLattice_top]
  | cons a t hat ih =>
    rw [Finset.inf_cons, Finset.inf_cons, ofAsResiduatedLattice_inf, ofAsResiduatedLattice_inf,
      f.map_mvInf, ofAsResiduatedLattice_toAsResiduatedLattice,
      ofAsResiduatedLattice_toAsResiduatedLattice, ih]

private theorem finset_inf_mem_subalgebra {α A : Type*} [MVAlgebra A] (S : MVSubalgebra A)
    (s : Finset α) {g : α → A} (hg : ∀ i ∈ s, g i ∈ S) :
    ofAsResiduatedLattice (s.inf fun i ↦ toAsResiduatedLattice (g i)) ∈ S := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.inf_empty, ofAsResiduatedLattice_top]; exact S.mvOne_mem
  | cons a t hat ih =>
    let r := ofAsResiduatedLattice (t.inf fun i ↦ toAsResiduatedLattice (g i))
    rw [Finset.inf_cons, ofAsResiduatedLattice_inf, ofAsResiduatedLattice_toAsResiduatedLattice]
    change mvInf (g a) r ∈ S; rw [mvInf_def, mvSup_eq_mvSub_mvAdd]
    have ht : r ∈ S := ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    exact S.mvNeg_mem (S.mvAdd_mem (S.mvMul_mem (S.mvNeg_mem (hg a (Finset.mem_cons_self a t)))
      (S.mvNeg_mem (S.mvNeg_mem ht))) (S.mvNeg_mem ht))

private theorem finset_sup_mem_isPrime_iff {α A : Type*} [MVAlgebra A] {P : MVAlgebra.Filter A}
    (hP : P.IsPrime) (s : Finset α) (g : α → A) :
    ofAsResiduatedLattice (s.sup fun i ↦ toAsResiduatedLattice (g i)) ∈ P ↔ ∃ i ∈ s, g i ∈ P := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sup_empty, ofAsResiduatedLattice_bot]
    exact ⟨fun h ↦ absurd h ((MVAlgebra.Filter.isProper_iff P).mp hP.isProper),
      fun ⟨_, hi, _⟩ ↦ absurd hi (Finset.notMem_empty _)⟩
  | cons a t hat ih =>
    rw [Finset.sup_cons, ofAsResiduatedLattice_sup, ofAsResiduatedLattice_toAsResiduatedLattice]
    exact ⟨fun h ↦ (hP.mem_or_mem h).elim (fun ha ↦ ⟨a, Finset.mem_cons_self a t, ha⟩)
        fun ht ↦ let ⟨i, hit, hgi⟩ := ih.mp ht; ⟨i, Finset.mem_cons_of_mem hit, hgi⟩,
      fun ⟨i, hi, hgi⟩ ↦ (Finset.mem_cons.mp hi).elim (fun h ↦ P.mvSup_mem_left (h ▸ hgi) _)
        fun hit ↦ P.mvSup_mem_right _ (ih.mpr ⟨i, hit, hgi⟩)⟩

private theorem exists_mem_eq_finset_sup_existsSubalgebra {α A : Type*} [MonadicMVAlgebra A]
    (hFSI : IsMonadicFSI A) {s : Finset α} (hs : s.Nonempty) {g : α → A}
    (hg : ∀ i ∈ s, g i ∈ existsSubalgebra A) :
    ∃ a ∈ s, ofAsResiduatedLattice (s.sup fun i ↦ toAsResiduatedLattice (g i)) = g a ∧
      ∀ b ∈ s, mvLe (g b) (g a) := by
  classical
  let gSub : s → existsSubalgebra A := fun i ↦ ⟨g i.1, hg i.1 i.2⟩
  obtain ⟨⟨a, has⟩, _, hsup, hle⟩ := FunctionalMMV.exists_mem_eq_finset_sup_of_isMVChain
    (isMonadicFSI_iff_isMVChain_existsSubalgebra.mp hFSI)
    (Finset.univ_nonempty_iff.mpr hs.to_subtype) gSub
  have hmap := mvHom_map_finset_sup (existsSubalgebra A).subtype Finset.univ gSub
  rw [hsup] at hmap
  change g a = ofAsResiduatedLattice (Finset.univ.sup fun i : s ↦ toAsResiduatedLattice (g i.1))
    at hmap
  have hsup_eq : (s.sup fun j ↦ toAsResiduatedLattice (g j)) =
      Finset.univ.sup fun i : s ↦ toAsResiduatedLattice (g i.1) :=
    le_antisymm
      (Finset.sup_le fun j hj ↦ Finset.le_sup (f := fun i : s ↦ toAsResiduatedLattice (g i.1))
        (Finset.mem_univ (⟨j, hj⟩ : s)))
      (Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun j ↦ toAsResiduatedLattice (g j)) i.2)
  exact ⟨a, has, (congrArg ofAsResiduatedLattice hsup_eq).trans hmap.symm,
    fun b hb ↦ mvLe_existsSubalgebra.mp (hle ⟨b, hb⟩ (Finset.mem_univ _))⟩

/-- Algebraic width `≤ k` term `(W_k)` on `(k + 1)` elements of a monadic MV-algebra. -/
def widthTerm {A : Type*} [MonadicMVAlgebra A] {k : ℕ} (x : Fin (k + 1) → A) : A :=
  mvImp (ofAsResiduatedLattice (Finset.univ.inf
      fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ↦
        toAsResiduatedLattice (mForall (mvSup (x p.1.1) (x p.1.2)))))
    (ofAsResiduatedLattice (Finset.univ.sup fun i : Fin (k + 1) ↦
      toAsResiduatedLattice (mForall (x i))))
theorem widthTerm_def {A : Type*} [MonadicMVAlgebra A] {k : ℕ} (x : Fin (k + 1) → A) :
    widthTerm x = mvImp (ofAsResiduatedLattice (Finset.univ.inf
        fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ↦
          toAsResiduatedLattice (mForall (mvSup (x p.1.1) (x p.1.2)))))
      (ofAsResiduatedLattice (Finset.univ.sup fun i : Fin (k + 1) ↦
        toAsResiduatedLattice (mForall (x i)))) := by rfl

/-- Lattice-order characterization of `widthTerm x = mvOne`. -/
theorem widthTerm_eq_one_iff {A : Type*} [MonadicMVAlgebra A] {k : ℕ} (x : Fin (k + 1) → A) :
    widthTerm x = mvOne ↔
      (Finset.univ.inf fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ↦
          toAsResiduatedLattice (mForall (mvSup (x p.1.1) (x p.1.2)))) ≤
        Finset.univ.sup fun i : Fin (k + 1) ↦ toAsResiduatedLattice (mForall (x i)) := by
  rw [widthTerm_def, ← mvLe_iff_mvImp_eq_one, ofAsResiduatedLattice_le_iff]

@[simp, grind =] theorem map_widthTerm {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (f : MonadicMVHom A B) {k : ℕ} (x : Fin (k + 1) → A) :
    f (widthTerm x) = widthTerm (f ∘ x) := by
  rw [widthTerm_def, widthTerm_def, f.map_mvImp]; change mvImp (f.toMVHom _) (f.toMVHom _) = _
  rw [mvHom_map_finset_inf f.toMVHom, mvHom_map_finset_sup f.toMVHom]; simp

/-- A monadic MV-algebra `A` has width `≤ k` (`A ∈ 𝕄𝕄𝕍_k`) if it satisfies `(W_k)` identically. -/
def HasWidthLe (A : Type*) [MonadicMVAlgebra A] (k : ℕ) : Prop :=
  ∀ x : Fin (k + 1) → A, widthTerm x = mvOne
theorem hasWidthLe_def (A : Type*) [MonadicMVAlgebra A] (k : ℕ) :
    HasWidthLe A k = (∀ x : Fin (k + 1) → A, widthTerm x = mvOne) := by rfl
@[simp, grind =] theorem hasWidthLe_iff {A : Type*} [MonadicMVAlgebra A] {k : ℕ} :
    HasWidthLe A k ↔ ∀ x : Fin (k + 1) → A, widthTerm x = mvOne := Iff.rfl

/-- Surjective monadic MV-homomorphisms preserve `HasWidthLe`. -/
theorem HasWidthLe.of_surjective {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    {f : MonadicMVHom A B} (hf : Function.Surjective f) {k : ℕ} (hA : HasWidthLe A k) :
    HasWidthLe B k := fun y ↦ by
  have hx : f ∘ Function.surjInv hf ∘ y = y := funext fun i ↦ Function.surjInv_eq hf (y i)
  rw [← hx, ← map_widthTerm f (Function.surjInv hf ∘ y), hA _, f.map_mvOne]

/-- Injective monadic MV-homomorphisms reflect `HasWidthLe`. -/
theorem HasWidthLe.of_injective {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    {f : MonadicMVHom A B} (hf : Function.Injective f) {k : ℕ} (hB : HasWidthLe B k) :
    HasWidthLe A k := fun x ↦
  hf ((map_widthTerm f x).trans ((hB (f ∘ x)).trans f.map_mvOne.symm))

/-- A monadic MV-algebra has width `≤ 0` iff it is subsingleton. -/
theorem hasWidthLe_zero_iff {A : Type*} [MonadicMVAlgebra A] :
    HasWidthLe A 0 ↔ Subsingleton A := by
  refine ⟨fun h ↦ ?_, fun _ _ ↦ Subsingleton.elim _ _⟩
  have h0 := (widthTerm_eq_one_iff (fun _ : Fin 1 ↦ (mvZero : A))).mp (h _)
  have hemp : (Finset.univ : Finset {p : Fin 1 × Fin 1 // p.1 < p.2}) = ∅ := by
    ext ⟨⟨i, j⟩, hij⟩; fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  have hu1 : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  rw [hemp, Finset.inf_empty, hu1, Finset.sup_singleton, mForall_mvZero,
    toAsResiduatedLattice_mvZero, top_le_iff] at h0
  have h01 : (mvZero : A) = mvOne := by
    simpa [ofAsResiduatedLattice_top, ofAsResiduatedLattice_bot] using
      congrArg ofAsResiduatedLattice h0
  exact not_nontrivial_iff_subsingleton.mp
    (by rw [nontrivial_iff_mvOne_ne_mvZero]; exact not_not.mpr h01.symm)

/-- A monadic MV-algebra `A` has exact width `k` if `(W_k)` holds and `(W_j)` fails for `j < k`. -/
def HasWidth (A : Type*) [MonadicMVAlgebra A] (k : ℕ) : Prop :=
  HasWidthLe A k ∧ ∀ j < k, ¬ HasWidthLe A j
theorem hasWidth_def (A : Type*) [MonadicMVAlgebra A] (k : ℕ) :
    HasWidth A k = (HasWidthLe A k ∧ ∀ j < k, ¬ HasWidthLe A j) := by rfl
@[simp, grind =] theorem hasWidth_iff {A : Type*} [MonadicMVAlgebra A] {k : ℕ} :
    HasWidth A k ↔ HasWidthLe A k ∧ ∀ j < k, ¬ HasWidthLe A j := Iff.rfl

/-- Every FSI monadic MV-algebra of exact width `k` satisfies `1 ≤ k`. -/
theorem IsMonadicFSI.pos_of_hasWidth {A : Type*} [MonadicMVAlgebra A] (hFSI : IsMonadicFSI A)
    {k : ℕ} (hw : HasWidth A k) : 1 ≤ k :=
  (Nat.eq_zero_or_pos k).resolve_left fun hk0 ↦ absurd (isMonadicFSI_iff.mp hFSI).1
    (not_nontrivial_iff_subsingleton.mpr (hasWidthLe_zero_iff.mp (hk0 ▸ hw.1)))

/-- A subset `S ⊆ A` is orthogonal if `1 ∉ S` and `x ∨ y = 1` for all distinct `x, y ∈ S`. -/
def IsOrthogonalSet {A : Type*} [MVAlgebra A] (S : Set A) : Prop :=
  (mvOne : A) ∉ S ∧ ∀ ⦃x : A⦄, x ∈ S → ∀ ⦃y : A⦄, y ∈ S → x ≠ y → mvSup x y = mvOne
theorem isOrthogonalSet_def {A : Type*} [MVAlgebra A] (S : Set A) :
    IsOrthogonalSet S =
      ((mvOne : A) ∉ S ∧ ∀ ⦃x : A⦄, x ∈ S → ∀ ⦃y : A⦄, y ∈ S → x ≠ y → mvSup x y = mvOne) := by
  rfl
@[simp, grind =] theorem isOrthogonalSet_iff {A : Type*} [MVAlgebra A] {S : Set A} :
    IsOrthogonalSet S ↔
      (mvOne : A) ∉ S ∧ ∀ ⦃x : A⦄, x ∈ S → ∀ ⦃y : A⦄, y ∈ S → x ≠ y → mvSup x y = mvOne :=
  Iff.rfl
private theorem mvSup_mvImp_comm {A : Type*} [MVAlgebra A] (x y : A) :
    mvSup (mvImp x y) (mvImp y x) = mvOne := by
  rw [← mvNeg_neg (mvSup _ _), mvNeg_mvSup, mvNeg_mvImp, mvNeg_mvImp, mvSub_mvInf_mvSub,
    ← mvOne_def]

/-- Any family of `m` pairwise incomparable prime MV-filters yields an `m`-element orthogonal
subset of `A`. -/
theorem exists_orthogonalSet_of_pairwise_incomparable_isPrime {A : Type*} [MVAlgebra A] {m : ℕ}
    (P : Fin m → MVAlgebra.Filter A) (hP : ∀ i, (P i).IsPrime)
    (hinc : ∀ i j, i ≠ j → ¬ P i ≤ P j) :
    ∃ s : Fin m → A, Function.Injective s ∧ IsOrthogonalSet (Set.range s) := by
  classical
  have hex : ∀ i j : Fin m, i ≠ j → ∃ w : A, w ∈ P i ∧ w ∉ P j := fun i j hij ↦ by
    by_contra! hall; exact hinc i j hij fun x hx ↦ hall x hx
  let w : Fin m → Fin m → A := fun i j ↦ if h : i ≠ j then Classical.choose (hex i j h) else mvOne
  have hw_mem {i j : Fin m} (hij : i ≠ j) : w i j ∈ P i ∧ w i j ∉ P j := by
    dsimp only [w]; split_ifs; exact Classical.choose_spec (hex i j hij)
  let b : Fin m → Fin m → A := fun i j ↦ mvImp (w i j) (w j i)
  have hb_not_mem {i j : Fin m} (hij : i ≠ j) : b i j ∉ P i := fun hb ↦
    (hw_mem hij.symm).2 ((P i).mem_of_mvImp_mem (hw_mem hij).1 hb)
  have hb_mem {i j : Fin m} (hij : i ≠ j) : b j i ∈ P i := (P i).mem_of_mvLe
    (by change mvLe (w i j) (mvImp _ _); rw [mvImp_def]; exact mvLe_mvAdd_right _ _) (hw_mem hij).1
  let s : Fin m → A := fun i ↦
    ofAsResiduatedLattice ((Finset.univ.erase i).sup fun j ↦ toAsResiduatedLattice (b i j))
  have hs_not_mem (i : Fin m) : s i ∉ P i := by
    rw [finset_sup_mem_isPrime_iff (hP i)]
    rintro ⟨j, hj, hbj⟩; exact hb_not_mem (Finset.ne_of_mem_erase hj).symm hbj
  have hs_mem {i j : Fin m} (hij : i ≠ j) : s j ∈ P i :=
    (finset_sup_mem_isPrime_iff (hP i) _ _).mpr
      ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, hb_mem hij⟩
  have hinj : Function.Injective s := fun i j hij_eq ↦ by
    by_contra hij; exact hs_not_mem i (hij_eq ▸ hs_mem hij)
  refine ⟨s, hinj, ⟨fun ⟨i, hi⟩ ↦ hs_not_mem i (hi ▸ (P i).mvOne_mem), ?_⟩⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hsij; have hij : i ≠ j := fun h ↦ hsij (congrArg s h)
  have hle_b {u v : Fin m} (huv : u ≠ v) : mvLe (b u v) (s u) := by
    rw [← toAsResiduatedLattice_le_iff]
    change toAsResiduatedLattice (b u v) ≤ toAsResiduatedLattice (ofAsResiduatedLattice _)
    rw [toAsResiduatedLattice_ofAsResiduatedLattice]
    exact Finset.le_sup (f := fun l ↦ toAsResiduatedLattice (b u l))
      (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
  exact one_mvLe_iff.mp ((mvSup_mvImp_comm (w i j) (w j i)) ▸
    mvSup_le (mvLe_trans (hle_b hij) (mvLe_mvSup_left _ _))
      (mvLe_trans (hle_b hij.symm) (mvLe_mvSup_right _ _)))
private theorem finite_and_ncard_le_of_no_fin_embedding {α : Type*} {S : Set α} {k : ℕ}
    (hno : ∀ f : Fin (k + 1) → α, Function.Injective f → ¬ ∀ i, f i ∈ S) :
    S.Finite ∧ S.ncard ≤ k := by
  have hfin : S.Finite := by
    by_contra hinf; obtain ⟨t, htS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
    let e : Fin (k + 1) ≃ t := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    exact hno (fun i ↦ (e i).1) (Subtype.val_injective.comp e.injective) fun i ↦ htS (e i).2
  refine ⟨hfin, ?_⟩; by_contra hgt
  have hle : k + 1 ≤ Fintype.card hfin.toFinset := by
    rw [Fintype.card_coe]; rw [Set.ncard_eq_toFinset_card S hfin] at hgt; omega
  let e := (Fintype.equivFin hfin.toFinset).symm
  exact hno (fun i ↦ (e (Fin.castLE hle i)).1)
    (Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective hle)))
    fun i ↦ hfin.mem_toFinset.mp (e (Fin.castLE hle i)).2

/-- Three-way characterization of width `≤ k` on FSI monadic MV-algebras: identity `(W_k)`,
orthogonal set size `≤ k`, and subdirect decomposition into `≤ k` prime MV-filters intersecting
`∃ A` trivially. -/
theorem fsi_widthLe_tfae {A : Type*} [MonadicMVAlgebra A] (hFSI : IsMonadicFSI A) (k : ℕ) :
    List.TFAE [HasWidthLe A k, ∀ S : Set A, IsOrthogonalSet S → S.Finite ∧ S.ncard ≤ k,
      ∃ (r : ℕ) (_ : r ≤ k) (P : Fin r → MVAlgebra.Filter A), (∀ i, (P i).IsPrime) ∧
        (⋂ i, (P i : Set A)) = {mvOne} ∧
        ∀ i, (P i : Set A) ∩ (existsSubalgebra A : Set A) = {mvOne}] := by
  have hntA : Nontrivial A := (isMonadicFSI_iff.mp hFSI).1
  have hchain : IsMVChain (existsSubalgebra A) :=
    isMonadicFSI_iff_isMVChain_existsSubalgebra.mp hFSI
  tfae_have 1 → 2 := fun hw S hS ↦ finite_and_ncard_le_of_no_fin_embedding fun x hx hmem ↦ by
    have h1 := (widthTerm_eq_one_iff x).mp (hw x)
    have hinf_top : (Finset.univ.inf fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ↦
        toAsResiduatedLattice (mForall (mvSup (x p.1.1) (x p.1.2)))) = ⊤ :=
      eq_top_iff.mpr (Finset.le_inf fun p _ ↦ by
        rw [hS.2 (hmem p.1.1) (hmem p.1.2) (fun hEq ↦ p.2.ne (hx hEq)), mForall_mvOne,
          ← ofAsResiduatedLattice_le_iff, ofAsResiduatedLattice_top,
          ofAsResiduatedLattice_toAsResiduatedLattice]
        exact mvLe_refl _)
    rw [hinf_top, top_le_iff] at h1
    obtain ⟨i₀, _, hsup, _⟩ := exists_mem_eq_finset_sup_existsSubalgebra hFSI ⟨0, Finset.mem_univ 0⟩
      (g := fun i : Fin (k + 1) ↦ mForall (x i)) (fun i _ ↦ mForall_mem_existsSubalgebra (x i))
    have hall_one : mForall (x i₀) = mvOne := by rw [← hsup, h1, ofAsResiduatedLattice_top]
    exact hS.1 ((one_mvLe_iff.mp (hall_one ▸ mForall_mvLe (x i₀))) ▸ hmem i₀)
  tfae_have 2 → 3 := fun horth ↦ by
    let Disj : MVAlgebra.Filter A → Prop := fun F ↦
      (F : Set A) ∩ (existsSubalgebra A : Set A) = {mvOne}
    have hDisj_iff {F : MVAlgebra.Filter A} :
        Disj F ↔ ∀ c ∈ existsSubalgebra A, c ∈ F → c = mvOne :=
      ⟨fun h c hc hcF ↦ Set.mem_singleton_iff.mp (h ▸ ⟨hcF, hc⟩),
       fun h ↦ Set.Subset.antisymm (fun c ⟨hcF, hc⟩ ↦ Set.mem_singleton_iff.mpr (h c hc hcF))
         (Set.singleton_subset_iff.mpr ⟨F.mvOne_mem, (existsSubalgebra A).mvOne_mem⟩)⟩
    let Mset : Set (MVAlgebra.Filter A) := {Q : MVAlgebra.Filter A | Maximal Disj Q}
    have hex_max {F₀ : MVAlgebra.Filter A} (hF₀ : Disj F₀) : ∃ Q ∈ Mset, F₀ ≤ Q := by
      obtain ⟨Q, hF₀Q, hQmax⟩ := zorn_le_nonempty₀ {F : MVAlgebra.Filter A | F₀ ≤ F ∧ Disj F}
        (fun C hCU hC F₁ hF₁ ↦ ⟨sSup C, ⟨le_trans (hCU hF₁).1 (le_sSup hF₁),
          hDisj_iff.mpr fun c hc hcs ↦ by
            obtain ⟨F, hFC, hcF⟩ :=
              (MVAlgebra.Filter.mem_sSup_of_directedOn ⟨F₁, hF₁⟩ hC.directedOn).mp hcs
            exact hDisj_iff.mp (hCU hFC).2 c hc hcF⟩, fun _ hFC ↦ le_sSup hFC⟩) F₀ ⟨le_rfl, hF₀⟩
      exact ⟨Q, ⟨hQmax.1.2, fun {G} hDG hQG ↦ hQmax.2 ⟨le_trans hF₀Q hQG, hDG⟩ hQG⟩, hF₀Q⟩
    have hM_prime {Q : MVAlgebra.Filter A} (hQ : Q ∈ Mset) : Q.IsPrime := by
      have hQ_prop : Q.IsProper := (MVAlgebra.Filter.isProper_iff Q).mpr fun h0 ↦
        nontrivial_iff_mvOne_ne_mvZero.mp hntA
          (hDisj_iff.mp hQ.1 mvZero (existsSubalgebra A).mvZero_mem h0).symm
      refine (MVAlgebra.Filter.isPrime_iff Q).mpr
        ⟨(MVAlgebra.Filter.isProper_iff_ne_top Q).mp hQ_prop, fun x y hxy ↦ ?_⟩
      by_contra! hnot; obtain ⟨hxQ, hyQ⟩ := hnot
      have hnot₁ : ¬ Disj (Q ⊔ MVAlgebra.Filter.principal x) := fun hD ↦
        hxQ (MVAlgebra.Filter.principal_le_iff.mp (le_trans le_sup_right (hQ.2 hD le_sup_left)))
      have hnot₂ : ¬ Disj (Q ⊔ MVAlgebra.Filter.principal y) := fun hD ↦
        hyQ (MVAlgebra.Filter.principal_le_iff.mp (le_trans le_sup_right (hQ.2 hD le_sup_left)))
      rw [hDisj_iff] at hnot₁ hnot₂; push Not at hnot₁ hnot₂
      obtain ⟨c₁, hc₁E, hc₁F, hc₁ne⟩ := hnot₁; obtain ⟨c₂, hc₂E, hc₂F, hc₂ne⟩ := hnot₂
      have hcE : mvSup c₁ c₂ ∈ existsSubalgebra A := mvSup_eq_mvSub_mvAdd c₁ c₂ ▸
        (existsSubalgebra A).mvAdd_mem ((existsSubalgebra A).mvMul_mem hc₁E
          ((existsSubalgebra A).mvNeg_mem hc₂E)) hc₂E
      have hcne : mvSup c₁ c₂ ≠ mvOne := by
        rcases ((isMVChain_iff.mp hchain).2 ⟨c₁, hc₁E⟩ ⟨c₂, hc₂E⟩).imp mvLe_existsSubalgebra.mp
          mvLe_existsSubalgebra.mp with h12 | h21
        · rwa [mvSup_eq_right_of_mvLe h12]
        · rwa [mvSup_comm c₁ c₂, mvSup_eq_right_of_mvLe h21]
      have hc_inf : mvSup c₁ c₂ ∈
          (Q ⊔ MVAlgebra.Filter.principal x) ⊓ (Q ⊔ MVAlgebra.Filter.principal y) :=
        ⟨(Q ⊔ MVAlgebra.Filter.principal x).mem_of_mvLe (mvLe_mvSup_left c₁ c₂) hc₁F,
         (Q ⊔ MVAlgebra.Filter.principal y).mem_of_mvLe (mvLe_mvSup_right c₁ c₂) hc₂F⟩
      have heq_Q : (Q ⊔ MVAlgebra.Filter.principal x) ⊓ (Q ⊔ MVAlgebra.Filter.principal y) = Q := by
        rwa [← sup_inf_left, MVAlgebra.Filter.principal_inf, sup_eq_left,
          MVAlgebra.Filter.principal_le_iff]
      exact hcne (hDisj_iff.mp hQ.1 (mvSup c₁ c₂) hcE (heq_Q ▸ hc_inf))
    have hM_inter : (⋂ Q ∈ Mset, (Q : Set A)) = {mvOne} := by
      refine Set.Subset.antisymm (fun a ha ↦ ?_)
        (Set.singleton_subset_iff.mpr (Set.mem_biInter fun Q _ ↦ Q.mvOne_mem))
      rw [Set.mem_singleton_iff]; by_contra hne
      let b := mvImp a (mForall a)
      have hb_mExists : mExists b = mvOne := by
        have hb_eq : b = mvImp (mExists (mvNeg a)) (mvNeg a) := by
          change mvImp a (mForall a) = _
          rw [mExists_mvNeg, mvImp_def, mvImp_def, mvNeg_neg, mvAdd_comm]
        rw [hb_eq, mExists_mvImp_mExists_self]
      have hFb : Disj (MVAlgebra.Filter.principal b) := hDisj_iff.mpr fun c hc hcb ↦ by
        obtain ⟨n, hn⟩ := MVAlgebra.Filter.mem_principal_iff.mp hcb; have hm := mExists_mono hn
        rw [mExists_mvPow, hb_mExists, mvOne_mvPow, mem_existsSubalgebra_iff_mExists_eq.mp hc] at hm
        exact one_mvLe_iff.mp hm
      obtain ⟨Q, hQM, hbQ⟩ := hex_max hFb
      have hall1 : mForall a = mvOne := hDisj_iff.mp hQM.1 (mForall a)
        (mForall_mem_existsSubalgebra a)
        (Q.mem_of_mvImp_mem (Set.mem_iInter₂.mp ha Q hQM)
          (MVAlgebra.Filter.principal_le_iff.mp hbQ))
      exact hne (one_mvLe_iff.mp (hall1 ▸ mForall_mvLe a))
    have hM_fin : Mset.Finite ∧ Mset.ncard ≤ k :=
      finite_and_ncard_le_of_no_fin_embedding fun f hf hmem ↦ by
        obtain ⟨s, hs_inj, hs_orth⟩ := exists_orthogonalSet_of_pairwise_incomparable_isPrime f
          (fun i ↦ hM_prime (hmem i)) fun i j hij hle ↦
            hij (hf (le_antisymm hle ((hmem i).2 (hmem j).1 hle)))
        have hcard := (horth (Set.range s) hs_orth).2
        rw [Set.ncard_range_of_injective hs_inj, Nat.card_fin] at hcard; omega
    classical
    let e := (Fintype.equivFin hM_fin.1.toFinset).symm; let r := Fintype.card hM_fin.1.toFinset
    have hrk : r ≤ k := by
      have := hM_fin.2; rw [Set.ncard_eq_toFinset_card Mset hM_fin.1] at this; simpa [r] using this
    let P : Fin r → MVAlgebra.Filter A := fun i ↦ (e i).1
    have hP_mem (i : Fin r) : P i ∈ Mset := hM_fin.1.mem_toFinset.mp (e i).2
    refine ⟨r, hrk, P, fun i ↦ hM_prime (hP_mem i), ?_, fun i ↦ (hP_mem i).1⟩
    rw [← hM_inter]; ext x; simp only [Set.mem_iInter]
    exact ⟨fun h Q hQM ↦ by
      simpa [P] using h (e.symm ⟨Q, hM_fin.1.mem_toFinset.mpr hQM⟩), fun h i ↦ h (P i) (hP_mem i)⟩
  tfae_have 3 → 1 := by
    rintro ⟨r, hrk, P, hP_prime, hP_inter, _⟩ x
    rw [widthTerm_eq_one_iff, ← ofAsResiduatedLattice_le_iff]
    let c : A := ofAsResiduatedLattice (Finset.univ.inf
      fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ↦
        toAsResiduatedLattice (mForall (mvSup (x p.1.1) (x p.1.2))))
    have hcE : c ∈ existsSubalgebra A := finset_inf_mem_subalgebra (existsSubalgebra A) _
      fun _ _ ↦ mForall_mem_existsSubalgebra _
    by_contra hnot_le
    have hnot_cx (i : Fin (k + 1)) : ¬ mvLe c (x i) := fun hcx ↦ hnot_le (mvLe_trans
      ((mForall_isGreatest_existsSubalgebra (x i)).2.2 c hcE hcx) (by
        rw [← toAsResiduatedLattice_le_iff, toAsResiduatedLattice_ofAsResiduatedLattice]
        exact Finset.le_sup (f := fun j ↦ toAsResiduatedLattice (mForall (x j)))
          (Finset.mem_univ i)))
    have hex_idx (i : Fin (k + 1)) : ∃ l : Fin r, mvImp c (x i) ∉ P l := by
      by_contra! hall
      have hmem : mvImp c (x i) ∈ ⋂ l : Fin r, (P l : Set A) := Set.mem_iInter.mpr hall
      rw [hP_inter, Set.mem_singleton_iff, ← mvLe_iff_mvImp_eq_one] at hmem; exact hnot_cx i hmem
    classical
    let idx : Fin (k + 1) → Fin r := fun i ↦ Classical.choose (hex_idx i)
    have hidx_not (i : Fin (k + 1)) : mvImp c (x i) ∉ P (idx i) := Classical.choose_spec (hex_idx i)
    obtain ⟨i₁, i₂, hne, hidx_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp; omega)
    let p₁ := min i₁ i₂; let p₂ := max i₁ i₂; let l : Fin r := idx i₁
    have hnot₁ : mvImp c (x p₁) ∉ P l := (min_choice i₁ i₂).elim
      (fun h ↦ by rw [show p₁ = i₁ from h]; exact hidx_not i₁)
      (fun h ↦ by rw [show p₁ = i₂ from h, show l = idx i₂ from hidx_eq]; exact hidx_not i₂)
    have hnot₂ : mvImp c (x p₂) ∉ P l := (max_choice i₁ i₂).elim
      (fun h ↦ by rw [show p₂ = i₁ from h]; exact hidx_not i₁)
      (fun h ↦ by rw [show p₂ = i₂ from h, show l = idx i₂ from hidx_eq]; exact hidx_not i₂)
    have hc_sup : mvLe c (mvSup (x p₁) (x p₂)) := mvLe_trans (by
      rw [← toAsResiduatedLattice_le_iff]
      change toAsResiduatedLattice (ofAsResiduatedLattice _) ≤ _
      rw [toAsResiduatedLattice_ofAsResiduatedLattice]
      exact Finset.inf_le (f := fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ↦
        toAsResiduatedLattice (mForall (mvSup (x p.1.1) (x p.1.2))))
        (Finset.mem_univ ⟨(p₁, p₂), min_lt_max.mpr hne⟩)) (mForall_mvLe _)
    have hsup_mem : mvSup (mvImp c (x p₁)) (mvImp c (x p₂)) ∈ P l := by
      rw [show mvSup (mvImp c (x p₁)) (mvImp c (x p₂)) = mvImp c (mvSup (x p₁) (x p₂)) by
        rw [mvImp_def, mvImp_def, mvImp_def, mvAdd_mvSup], mvLe_iff_mvImp_eq_one.mp hc_sup]
      exact (P l).mvOne_mem
    exact ((hP_prime l).mem_or_mem hsup_mem).elim hnot₁ hnot₂
  tfae_finish

/-- Equivalence between `HasWidthLe A k` and orthogonal-set cardinality `≤ k` on FSI algebras. -/
theorem IsMonadicFSI.hasWidthLe_iff_orthogonal_card_le {A : Type*} [MonadicMVAlgebra A]
    (hFSI : IsMonadicFSI A) (k : ℕ) :
    HasWidthLe A k ↔ ∀ S : Set A, IsOrthogonalSet S → S.Finite ∧ S.ncard ≤ k :=
  (fsi_widthLe_tfae hFSI k).out 1 2

/-- Equivalence between `HasWidthLe A k` and prime-filter decomposition on FSI algebras. -/
theorem IsMonadicFSI.hasWidthLe_iff_exists_prime_filters {A : Type*} [MonadicMVAlgebra A]
    (hFSI : IsMonadicFSI A) (k : ℕ) :
    HasWidthLe A k ↔ ∃ (r : ℕ) (_ : r ≤ k) (P : Fin r → MVAlgebra.Filter A),
      (∀ i, (P i).IsPrime) ∧ (⋂ i, (P i : Set A)) = {mvOne} ∧
      ∀ i, (P i : Set A) ∩ (existsSubalgebra A : Set A) = {mvOne} :=
  (fsi_widthLe_tfae hFSI k).out 1 3

/-- Any set of pairwise incomparable prime MV-filters in an FSI monadic MV-algebra of width `≤ k`
is finite of cardinality at most `k`. -/
theorem IsMonadicFSI.finite_and_ncard_le_of_pairwise_incomparable_isPrime
    {A : Type*} [MonadicMVAlgebra A] (hFSI : IsMonadicFSI A) {k : ℕ} (hw : HasWidthLe A k)
    {S : Set (MVAlgebra.Filter A)} (hP : ∀ F ∈ S, F.IsPrime)
    (hinc : ∀ ⦃F₁⦄, F₁ ∈ S → ∀ ⦃F₂⦄, F₂ ∈ S → F₁ ≠ F₂ → ¬ F₁ ≤ F₂) :
    S.Finite ∧ S.ncard ≤ k :=
  finite_and_ncard_le_of_no_fin_embedding fun f hf hmem ↦ by
    obtain ⟨s, hs_inj, hs_orth⟩ := exists_orthogonalSet_of_pairwise_incomparable_isPrime f
      (fun i ↦ hP (f i) (hmem i)) fun i j hij ↦ hinc (hmem i) (hmem j) (fun h ↦ hij (hf h))
    have hcard := ((hFSI.hasWidthLe_iff_orthogonal_card_le k).mp hw (Set.range s) hs_orth).2
    rw [Set.ncard_range_of_injective hs_inj, Nat.card_fin] at hcard; omega

/-- Monotonicity of bounded-width varieties: `𝕄𝕄𝕍_k ⊆ 𝕄𝕄𝕍_l` whenever `k ≤ l`. -/
theorem hasWidthLe_mono {A : Type*} [MonadicMVAlgebra A] {k l : ℕ} (hkl : k ≤ l)
    (hw : HasWidthLe A k) : HasWidthLe A l := by
  let eI : MonadicCongruence A ≃o Ideal (existsSubalgebra A) :=
    (MonadicCongruence.orderIsoMonadicIdeal A).trans (monadicIdealOrderIsoIdeal A)
  have heI_toIdeal (P : Ideal (existsSubalgebra A)) :
      (eI.symm P).toMonadicIdeal = (monadicIdealOrderIsoIdeal A).symm P := by
    rw [← MonadicCongruence.orderIsoMonadicIdeal_apply]
    exact (MonadicCongruence.orderIsoMonadicIdeal A).apply_symm_apply _
  have hquot_fsi {P : Ideal (existsSubalgebra A)} (hP : P.IsPrime) :
      IsMonadicFSI (eI.symm P).Quotient := by
    let c := eI.symm P
    have hnt : Nontrivial c.Quotient := nontrivial_iff_mvOne_ne_mvZero.mpr fun h10 ↦ by
      have hmemI : (mvOne : A) ∈ (monadicIdealOrderIsoIdeal A).symm P := by
        rw [← heI_toIdeal P]
        exact MonadicCongruence.mem_toMonadicIdeal.mpr (c.quotientMk_eq_iff.mp h10)
      exact hP.isProper ((Subtype.ext (by simp) : mExistsElem (mvOne : A) = mvOne) ▸
        (mem_monadicIdealOrderIsoIdeal_symm P mvOne).mp hmemI)
    refine isMonadicFSI_iff.mpr ⟨hnt, fun d₁ d₂ hd ↦ ?_⟩
    let pull : MonadicCongruence c.Quotient → MonadicCongruence A := fun d ↦
      ⟨⟨⟨fun x y ↦ (c.quotientMk x, c.quotientMk y) ∈ d,
         ⟨fun _ ↦ d.iseqv.refl _, fun h ↦ d.iseqv.symm h, fun h₁ h₂ ↦ d.iseqv.trans h₁ h₂⟩⟩,
        fun h₁ h₂ ↦ d.mvAdd' h₁ h₂, fun h ↦ d.mvNeg' h⟩,
       fun h ↦ d.mExists' h, fun h ↦ d.mForall' h⟩
    have hle_pull (d : MonadicCongruence c.Quotient) : c ≤ pull d := fun ⟨x, y⟩ hxy ↦ by
      change (c.quotientMk x, c.quotientMk y) ∈ d
      rw [c.quotientMk_eq_iff.mpr hxy]; exact d.iseqv.refl _
    have hinf_pull : pull d₁ ⊓ pull d₂ = c := MonadicCongruence.ext fun x y ↦
      ⟨fun ⟨h₁, h₂⟩ ↦ by
        have hbot : (c.quotientMk x, c.quotientMk y) ∈ d₁ ⊓ d₂ := ⟨h₁, h₂⟩
        rwa [hd, MonadicCongruence.mem_bot, c.quotientMk_eq_iff] at hbot,
       fun hxy ↦ ⟨hle_pull d₁ hxy, hle_pull d₂ hxy⟩⟩
    have hpull_eq_bot {d : MonadicCongruence c.Quotient} (heq : pull d = c) : d = ⊥ :=
      MonadicCongruence.ext fun q₁ q₂ ↦ _root_.Quotient.inductionOn q₁ fun x ↦
        _root_.Quotient.inductionOn q₂ fun y ↦ by
          change (c.quotientMk x, c.quotientMk y) ∈ d ↔
            (c.quotientMk x, c.quotientMk y) ∈ (⊥ : MonadicCongruence c.Quotient)
          rw [MonadicCongruence.mem_bot, c.quotientMk_eq_iff]
          exact ⟨fun h ↦ heq ▸ (h : (x, y) ∈ pull d),
            fun h ↦ show (x, y) ∈ pull d from heq.symm ▸ h⟩
    have hinf_P : eI (pull d₁) ⊓ eI (pull d₂) = P := by
      rw [← map_inf, hinf_pull, eI.apply_symm_apply]
    have hP_le₁ : P ≤ eI (pull d₁) := eI.apply_symm_apply P ▸ eI.monotone (hle_pull d₁)
    have hP_le₂ : P ≤ eI (pull d₂) := eI.apply_symm_apply P ▸ eI.monotone (hle_pull d₂)
    by_contra! hne
    have hex_out {I : Ideal (existsSubalgebra A)} (hPI : P ≤ I) (hneP : I ≠ P) :
        ∃ u ∈ I, u ∉ P := by by_contra! hall; exact hneP (le_antisymm hall hPI)
    obtain ⟨u₁, hu₁I, hu₁P⟩ := hex_out hP_le₁ fun h ↦
      hne.1 (hpull_eq_bot (eI.injective (h.trans (eI.apply_symm_apply P).symm)))
    obtain ⟨u₂, hu₂I, hu₂P⟩ := hex_out hP_le₂ fun h ↦
      hne.2 (hpull_eq_bot (eI.injective (h.trans (eI.apply_symm_apply P).symm)))
    rcases (P.isPrime_iff_mvSub_mem_or.mp hP).2 u₁ u₂ with h12 | h21
    · exact hu₁P (hinf_P ▸ ⟨hu₁I, (mvSub_mvAdd_mvInf u₁ u₂) ▸
        (eI (pull d₂)).mvAdd_mem (hP_le₂ h12) ((eI (pull d₂)).mvInf_mem_right u₁ hu₂I)⟩)
    · exact hu₂P (hinf_P ▸ ⟨(mvSub_mvAdd_mvInf u₂ u₁) ▸
        (eI (pull d₁)).mvAdd_mem (hP_le₁ h21) ((eI (pull d₁)).mvInf_mem_right u₂ hu₁I), hu₂I⟩)
  intro x
  suffices hneg0 : mvNeg (widthTerm x) = mvZero by
    rw [← mvNeg_neg (widthTerm x), hneg0, ← mvOne_def]
  have hex0 : mExistsElem (mvNeg (widthTerm x)) ∈ (⊥ : Ideal (existsSubalgebra A)) := by
    rw [← Ideal.sInf_isPrime_eq_bot, Ideal.mem_sInf]; intro P hP
    let c := eI.symm P; have hFSI_Q : IsMonadicFSI c.Quotient := hquot_fsi hP
    have hw_l : HasWidthLe c.Quotient l :=
      (hFSI_Q.hasWidthLe_iff_orthogonal_card_le l).mpr fun S hS ↦
        let ⟨hf, hc⟩ := (hFSI_Q.hasWidthLe_iff_orthogonal_card_le k).mp
          (hw.of_surjective c.quotientMkHom_surjective) S hS
        ⟨hf, le_trans hc hkl⟩
    have hq0 : (mvNeg (widthTerm x), mvZero) ∈ c := by
      rw [← c.quotientMk_eq_iff, ← c.quotientMkHom_apply, c.quotientMkHom.map_mvNeg, map_widthTerm,
        hw_l _, mvNeg_one]; rfl
    have hmemI : mvNeg (widthTerm x) ∈ (monadicIdealOrderIsoIdeal A).symm P := by
      rw [← heI_toIdeal P]; exact MonadicCongruence.mem_toMonadicIdeal.mpr hq0
    exact (mem_monadicIdealOrderIsoIdeal_symm P _).mp hmemI
  rw [Ideal.mem_bot, Subtype.ext_iff, coe_mExistsElem, MVSubalgebra.coe_mvZero] at hex0
  exact mvLe_zero_iff.mp (hex0 ▸ mvLe_mExists _)

/-- Exact width `k + 1` holds iff `(W_{k+1})` holds and `(W_k)` fails. -/
theorem hasWidth_succ_iff {A : Type*} [MonadicMVAlgebra A] (k : ℕ) :
    HasWidth A (k + 1) ↔ HasWidthLe A (k + 1) ∧ ¬ HasWidthLe A k :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂ k (Nat.lt_succ_self k)⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ hj hjw ↦ h₂ (hasWidthLe_mono (Nat.lt_succ_iff.mp hj) hjw)⟩⟩

/-- An FSI monadic MV-algebra of width `≤ k` (`1 ≤ k`) admits `k` prime MV-filters intersecting
in `{1}` and each intersecting `∃ A` in `{1}`. -/
theorem IsMonadicFSI.exists_prime_filters_of_hasWidthLe {A : Type*} [MonadicMVAlgebra A]
    (hFSI : IsMonadicFSI A) {k : ℕ} (_hk : 1 ≤ k) (hw : HasWidthLe A k) :
    ∃ P : Fin k → MVAlgebra.Filter A, (∀ i, (P i).IsPrime) ∧ (⋂ i, (P i : Set A)) = {mvOne} ∧
      ∀ i, (P i : Set A) ∩ (existsSubalgebra A : Set A) = {mvOne} := by
  obtain ⟨r, hrk, P₀, hP₀_prime, hP₀_inter, hP₀_disj⟩ :=
    (hFSI.hasWidthLe_iff_exists_prime_filters k).mp hw
  have hr_pos : 0 < r := Nat.eq_zero_or_pos r |>.resolve_left fun hr0 ↦ by
    subst hr0
    have h0 : (mvZero : A) ∈ ⋂ i : Fin 0, (P₀ i : Set A) := Set.mem_iInter.mpr fun i ↦ i.elim0
    rw [hP₀_inter, Set.mem_singleton_iff] at h0
    exact nontrivial_iff_mvOne_ne_mvZero.mp (isMonadicFSI_iff.mp hFSI).1 h0.symm
  let P : Fin k → MVAlgebra.Filter A :=
    fun i ↦ if hi : i.1 < r then P₀ ⟨i.1, hi⟩ else P₀ ⟨0, hr_pos⟩
  refine ⟨P, fun i ↦ by dsimp [P]; split_ifs <;> exact hP₀_prime _, ?_,
    fun i ↦ by dsimp [P]; split_ifs <;> exact hP₀_disj _⟩
  rw [← hP₀_inter]; ext x; simp only [Set.mem_iInter]
  exact ⟨fun h j ↦ by simpa [P, j.2] using h ⟨j.1, lt_of_lt_of_le j.2 hrk⟩,
    fun h i ↦ by dsimp [P]; split_ifs <;> exact h _⟩

/-- An FSI monadic MV-algebra of exact width `k` has `k` pairwise-incomparable prime MV-filters
intersecting in `{1}` and each intersecting `∃ A` in `{1}`. -/
theorem IsMonadicFSI.exists_prime_filters_of_hasWidth {A : Type*} [MonadicMVAlgebra A]
    (hFSI : IsMonadicFSI A) {k : ℕ} (hw : HasWidth A k) :
    ∃ P : Fin k → MVAlgebra.Filter A, (∀ i, (P i).IsPrime) ∧ (∀ i j, i ≠ j → ¬ P i ≤ P j) ∧
      (⋂ i, (P i : Set A)) = {mvOne} ∧
      ∀ i, (P i : Set A) ∩ (existsSubalgebra A : Set A) = {mvOne} := by
  have hk_pos : 1 ≤ k := hFSI.pos_of_hasWidth hw
  rcases k with _ | m; · omega
  obtain ⟨r, hrk, P₀, hP₀_prime, hP₀_inter, hP₀_disj⟩ :=
    (hFSI.hasWidthLe_iff_exists_prime_filters (m + 1)).mp hw.1
  have hr_eq : r = m + 1 := by
    by_contra hne
    exact hw.2 r (lt_of_le_of_ne hrk hne) ((hFSI.hasWidthLe_iff_exists_prime_filters r).mpr
      ⟨r, le_rfl, P₀, hP₀_prime, hP₀_inter, hP₀_disj⟩)
  subst hr_eq; refine ⟨P₀, hP₀_prime, fun i j hij hle ↦ ?_, hP₀_inter, hP₀_disj⟩
  let emb : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb j
  have hP'_inter : (⋂ l : Fin m, (P₀ (emb l) : Set A)) = {mvOne} := by
    rw [← hP₀_inter]; ext x; simp only [Set.mem_iInter]
    refine ⟨fun h idx ↦ ?_, fun h l ↦ h (emb l)⟩
    by_cases hidx : idx = j
    · subst hidx; obtain ⟨l₀, hl₀⟩ := Fin.exists_succAbove_eq hij; exact hle (hl₀ ▸ h l₀)
    · obtain ⟨l₀, hl₀⟩ := Fin.exists_succAbove_eq hidx; exact hl₀ ▸ h l₀
  exact hw.2 m (Nat.lt_succ_self m) ((hFSI.hasWidthLe_iff_exists_prime_filters m).mpr
    ⟨m, le_rfl, fun l ↦ P₀ (emb l), fun l ↦ hP₀_prime (emb l), hP'_inter,
      fun l ↦ hP₀_disj (emb l)⟩)
end BoundedWidth

/-! ### Section 2: Rutledge Filter Extension and Width-`k` Functional Representation -/
section RutledgeAndRepresentation
private theorem eq_zero_or_eq_one_of_mvMul_idem_of_isMVChain {B : Type*} [MVAlgebra B]
    (hB : IsMVChain B) {c : B} (hc : mvMul c c = c) : c = mvZero ∨ c = mvOne := by
  rcases (isMVChain_iff.mp hB).2 c (mvNeg c) with hcn | hnc
  · exact Or.inl (mvLe_zero_iff.mp (hc ▸ mvMul_mvNeg_self c ▸ mvMul_mono (mvLe_refl c) hcn))
  · right
    have hpad : IsPartialAddDefined (mvNeg c) (mvNeg c) :=
      isPartialAddDefined_iff_mvLe_mvNeg.mpr (by simpa only [mvNeg_neg] using hnc)
    have hneg0 : mvNeg c = mvZero := hpad.mvSub_mvAdd_self.symm.trans
      ((congrArg (mvSub · (mvNeg c)) (by rw [← mvNeg_mvMul, hc])).trans (mvSub_self _))
    rw [← mvNeg_neg c, hneg0, ← mvOne_def]
private theorem mvNSMul_two_mvSup_mvNeg {B : Type*} [MVAlgebra B] (a : B) :
    mvNSMul 2 (mvSup a (mvNeg a)) = mvOne := one_mvLe_iff.mp (by
  rw [mvNSMul_succ, mvNSMul_one, ← mvAdd_mvNeg_self a]
  exact mvAdd_mono (mvLe_mvSup_left a (mvNeg a)) (mvLe_mvSup_right a (mvNeg a)))

/-- Rutledge prime-filter extension: given an FSI monadic MV-algebra `A` and prime MV-filters
`P : I → MVAlgebra.Filter A` with `(P i : Set A) ∩ ∃ A = {1}` and `⋂ i, P i = {1}`, there exist
prime MV-filters `Q : I → MVAlgebra.Filter A` extending each `P i`, preserving
`(Q i : Set A) ∩ ∃ A = {1}` and `⋂ i, Q i = {1}`, and satisfying the Rutledge cofinality condition
for every `a ∉ Q i`. -/
theorem rutledge_filter_extension {A I : Type*} [MonadicMVAlgebra A] (hFSI : IsMonadicFSI A)
    (P : I → MVAlgebra.Filter A) (hP : ∀ i, (P i).IsPrime)
    (hP_disj : ∀ i, (P i : Set A) ∩ (existsSubalgebra A : Set A) = {mvOne})
    (hP_inter : (⋂ i, (P i : Set A)) = {mvOne}) :
    ∃ Q : I → MVAlgebra.Filter A, (∀ i, (Q i).IsPrime) ∧ (∀ i, P i ≤ Q i) ∧
      (∀ i, (Q i : Set A) ∩ (existsSubalgebra A : Set A) = {mvOne}) ∧
      (⋂ i, (Q i : Set A)) = {mvOne} ∧ ∀ i (a : A), a ∉ Q i →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ c ∈ existsSubalgebra A, c ≠ mvOne ∧ mvImp (mvPow a n) c ∈ Q i := by
  have hntA : Nontrivial A := (isMonadicFSI_iff.mp hFSI).1
  have hchainE : IsMVChain (existsSubalgebra A) :=
    isMonadicFSI_iff_isMVChain_existsSubalgebra.mp hFSI
  have hneI : Nonempty I := by
    by_contra hemp; have _ : IsEmpty I := not_nonempty_iff.mp hemp
    have h0 : (mvZero : A) ∈ ⋂ i : I, (P i : Set A) := Set.mem_iInter.mpr isEmptyElim
    rw [hP_inter, Set.mem_singleton_iff] at h0
    exact nontrivial_iff_mvOne_ne_mvZero.mp hntA h0.symm
  have hP_disj_one {i : I} {c : A} (hcE : c ∈ existsSubalgebra A) (hcP : c ∈ P i) : c = mvOne :=
    Set.mem_singleton_iff.mp (hP_disj i ▸ ⟨hcP, hcE⟩)
  have hprop_sq (a : A) : ∃ i : I, mvImp (mvPow a 2) (mForall a) ∈ P i := by
    by_contra! hnot
    have hle_sq : mvLe (mForall a) (mvPow a 2) := by
      rw [mvLe_iff_mvImp_eq_one, ← Set.mem_singleton_iff, ← hP_inter]
      exact Set.mem_iInter.mpr fun i ↦
        (((MVAlgebra.Filter.isPrime_iff_mvImp_mem_or (P i)).mp (hP i)).2
          (mvPow a 2) (mForall a)).resolve_left (hnot i)
    have hall_le : mvLe (mForall a) (mvMul (mForall a) (mForall a)) := by
      have h := mForall_mono hle_sq
      rwa [mForall_mForall, mForall_mvPow, mvPow_succ, mvPow_one] at h
    have hidem_sub : mvMul (mForallElem a) (mForallElem a) = mForallElem a :=
      Subtype.ext (((existsSubalgebra A).subtype.map_mvMul _ _).trans
        (by rw [MVSubalgebra.subtype_apply, coe_mForallElem]
            exact mvLe_antisymm (mvMul_le_left _ _) hall_le))
    have hall_ne_one : mForall a ≠ mvOne := fun h1 ↦ by
      obtain ⟨i₀⟩ := hneI; exact hnot i₀ (by rw [h1, mvImp_one]; exact (P i₀).mvOne_mem)
    have hall0 : mForall a = mvZero :=
      ((eq_zero_or_eq_one_of_mvMul_idem_of_isMVChain hchainE hidem_sub).imp
        (fun h0 ↦ by simpa [coe_mForallElem] using congrArg Subtype.val h0)
        (fun h1 ↦ by simpa [coe_mForallElem] using congrArg Subtype.val h1)).resolve_right
        hall_ne_one
    have h2a_mem (i : I) : mvNSMul 2 a ∈ P i :=
      ((hP i).mem_or_mem (by rw [← mvNSMul_mvSup, mvNSMul_two_mvSup_mvNeg]; exact (P i).mvOne_mem))
        |>.resolve_right (by rw [← mvNeg_mvPow, ← mvImp_zero, ← hall0]; exact hnot i)
    have h2a_one : mvNSMul 2 a = mvOne :=
      Set.mem_singleton_iff.mp (hP_inter ▸ Set.mem_iInter.mpr h2a_mem)
    exact nontrivial_iff_mvOne_ne_mvZero.mp hntA
      (mForall_mvOne.symm.trans ((congrArg mForall h2a_one.symm).trans
        ((mForall_mvNSMul 2 a).trans (by rw [hall0, mvNSMul_mvZero]))))
  let F : ∀ i : I, MVAlgebra.Filter (P i).Quotient := fun i ↦
    { carrier := {q : (P i).Quotient | ∀ c ∈ existsSubalgebra A, c ≠ mvOne →
        ∀ n : ℕ, 1 ≤ n → ¬ mvLe (mvPow q n) ((P i).quotientMk c)}
      mvOne_mem' := fun c hcE hc1 _ _ hle ↦ hc1 (hP_disj_one hcE (by
        rwa [mvOne_mvPow, ← (P i).quotientMk_mvOne, (P i).quotientMk_mvLe_iff, one_mvImp] at hle))
      mem_of_mvLe' := fun {_ _} hq h1 c hcE hc1 n hn hle ↦
        h1 c hcE hc1 n hn (mvLe_trans (mvPow_mono hq n) hle)
      mvMul_mem' := fun {q₁ q₂} h1 h2 c hcE hc1 n hn hle ↦ by
        rcases (isMVChain_iff.mp ((P i).isMVChain_quotient_iff_isPrime.mpr (hP i))).2 q₁ q₂ with
          h12 | h21
        · exact h1 c hcE hc1 (2 * n) (by omega) (mvLe_trans (by
            rw [← mvPow_mul, mvPow_succ, mvPow_one]
            exact mvPow_mono (mvMul_mono (mvLe_refl q₁) h12) n) hle)
        · exact h2 c hcE hc1 (2 * n) (by omega) (mvLe_trans (by
            rw [← mvPow_mul, mvPow_succ, mvPow_one]
            exact mvPow_mono (mvMul_mono h21 (mvLe_refl q₂)) n) hle) }
  let Q : I → MVAlgebra.Filter A := fun i ↦ (F i).comap (P i).quotientMkHom
  have hPQ (i : I) : P i ≤ Q i := fun a ha ↦ by
    rw [MVAlgebra.Filter.mem_comap, MVAlgebra.Filter.quotientMkHom_apply,
      ((P i).quotientMk_eq_one_iff).mpr ha]
    exact (F i).mvOne_mem
  have hQ_prime (i : I) : (Q i).IsPrime := by
    have hQ_prop : (Q i).IsProper := (MVAlgebra.Filter.isProper_iff (Q i)).mpr fun h0 ↦ by
      rw [MVAlgebra.Filter.mem_comap, MVAlgebra.Filter.quotientMkHom_apply] at h0
      exact h0 mvZero (existsSubalgebra A).mvZero_mem (nontrivial_iff_mvOne_ne_mvZero.mp hntA).symm
        1 le_rfl (by rw [mvPow_one]; exact mvLe_refl _)
    exact (MVAlgebra.Filter.isPrime_iff_mvImp_mem_or (Q i)).mpr
      ⟨hQ_prop, fun x y ↦ (((MVAlgebra.Filter.isPrime_iff_mvImp_mem_or (P i)).mp
        (hP i)).2 x y).imp (fun h ↦ hPQ i h) (fun h ↦ hPQ i h)⟩
  have hQ_disj (i : I) : (Q i : Set A) ∩ (existsSubalgebra A : Set A) = {mvOne} := by
    refine Set.Subset.antisymm (fun c ⟨hcQ, hcE⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨(Q i).mvOne_mem, (existsSubalgebra A).mvOne_mem⟩)
    rw [Set.mem_singleton_iff]; by_contra hc1
    rw [SetLike.mem_coe, MVAlgebra.Filter.mem_comap, MVAlgebra.Filter.quotientMkHom_apply] at hcQ
    exact hcQ c hcE hc1 1 le_rfl (by rw [mvPow_one]; exact mvLe_refl _)
  have hQ_inter : (⋂ i, (Q i : Set A)) = {mvOne} := by
    refine Set.Subset.antisymm (fun a ha ↦ ?_)
      (Set.singleton_subset_iff.mpr (Set.mem_iInter.mpr fun i ↦ (Q i).mvOne_mem))
    obtain ⟨i₀, hi₀⟩ := hprop_sq a
    have hallQ : mForall a ∈ Q i₀ :=
      (Q i₀).mem_of_mvImp_mem ((Q i₀).mvPow_mem (Set.mem_iInter.mp ha i₀) 2) (hPQ i₀ hi₀)
    have hall1 : mForall a = mvOne :=
      Set.mem_singleton_iff.mp (hQ_disj i₀ ▸ ⟨hallQ, mForall_mem_existsSubalgebra a⟩)
    exact Set.mem_singleton_iff.mpr (one_mvLe_iff.mp (hall1 ▸ mForall_mvLe a))
  refine ⟨Q, hQ_prime, hPQ, hQ_disj, hQ_inter, fun i a ha ↦ ?_⟩
  have hnot_mem : ¬ ∀ c ∈ existsSubalgebra A, c ≠ mvOne →
      ∀ n : ℕ, 1 ≤ n → ¬ mvLe (mvPow ((P i).quotientMk a) n) ((P i).quotientMk c) :=
    fun hall ↦ ha ((MVAlgebra.Filter.mem_comap).mpr hall)
  push Not at hnot_mem; obtain ⟨c, hcE, hc1, n, hn, hle⟩ := hnot_mem
  rw [← (P i).quotientMk_mvPow, (P i).quotientMk_mvLe_iff] at hle
  exact ⟨n, hn, c, hcE, hc1, hPQ i hle⟩

/-- Antitonicity of multiplicative powers `mvPow x` in the exponent. -/
theorem mvPow_antitone_exp {B : Type*} [MVAlgebra B] (x : B) {m n : ℕ} (hmn : m ≤ n) :
    mvLe (mvPow x n) (mvPow x m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact mvLe_refl _
  | succ d ih => rw [← Nat.add_assoc, mvPow_succ]; exact mvLe_trans (mvMul_le_left _ _) ih

/-- Functional representation of FSI monadic MV-algebras of width `≤ k` (`1 ≤ k`): every such `A`
embeds into `⟨V^k, ∃_∨, ∀_∧⟩` (`FunctionalMMV (Fin k) V`) for some totally ordered MV-algebra
`V`. -/
theorem fsi_hasWidthLe_embedding.{u} {A : Type u} [MonadicMVAlgebra A] (hFSI : IsMonadicFSI A)
    {k : ℕ} (hk : 1 ≤ k) (hw : HasWidthLe A k) :
    ∃ (V : Type u) (instV : MVAlgebra V) (hV : @IsMVChain V instV)
      (α : @MonadicMVHom A (FunctionalMMV (Fin k) V) _
        (@FunctionalMMV.ofFintypeMVChain (Fin k) V _ instV hV)), Function.Injective α := by
  obtain ⟨P, hP_prime, hP_inter, hP_disj⟩ := hFSI.exists_prime_filters_of_hasWidthLe hk hw
  obtain ⟨Q, hQ_prime, _, hQ_disj, hQ_inter, hQ_rut⟩ :=
    rutledge_filter_extension hFSI P hP_prime hP_disj hP_inter
  have hex_wit (a : A) : ∃ i : Fin k, mvImp (mExists a) a ∈ Q i := by
    by_contra! hnot
    let wit := fun i : Fin k ↦ hQ_rut i (mvImp (mExists a) a) (hnot i)
    classical
    let n_fn : Fin k → ℕ := fun i ↦ Classical.choose (wit i)
    let c_fn : Fin k → A := fun i ↦ Classical.choose (Classical.choose_spec (wit i)).2
    have hc_spec (i : Fin k) : c_fn i ∈ existsSubalgebra A ∧ c_fn i ≠ mvOne ∧
        mvImp (mvPow (mvImp (mExists a) a) (n_fn i)) (c_fn i) ∈ Q i :=
      Classical.choose_spec (Classical.choose_spec (wit i)).2
    let n : ℕ := Finset.univ.sup n_fn
    obtain ⟨i₀, _, _, hc_le⟩ := exists_mem_eq_finset_sup_existsSubalgebra hFSI
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (g := c_fn) (fun i _ ↦ (hc_spec i).1)
    have hle_c : mvLe (mvPow (mvImp (mExists a) a) n) (c_fn i₀) := by
      rw [mvLe_iff_mvImp_eq_one, ← Set.mem_singleton_iff, ← hQ_inter]
      exact Set.mem_iInter.mpr fun i ↦ (Q i).mem_of_mvLe
        (mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr (mvPow_antitone_exp _
          (Finset.le_sup (Finset.mem_univ i)))) (hc_le i (Finset.mem_univ i))) (hc_spec i).2.2
    have hex_le := mExists_mono hle_c
    rw [mExists_mvPow, mExists_mvImp_mExists_self, mvOne_mvPow,
      mem_existsSubalgebra_iff_mExists_eq.mp (hc_spec i₀).1] at hex_le
    exact (hc_spec i₀).2.1 (one_mvLe_iff.mp hex_le)
  let e : ∀ i : Fin k, MVHom (existsSubalgebra A) (Q i).Quotient :=
    fun i ↦ (Q i).quotientMkHom.comp (existsSubalgebra A).subtype
  have he_inj (i : Fin k) : Function.Injective (e i) := fun u v huv ↦ by
    simp only [e, MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply,
      MVSubalgebra.subtype_apply] at huv
    obtain ⟨h₁, h₂⟩ := ((Q i).quotientMk_eq_iff).mp huv
    have h1 {x y : existsSubalgebra A} (hxy : mvImp x.1 y.1 ∈ Q i) : mvLe x.1 y.1 :=
      mvLe_iff_mvImp_eq_one.mpr (Set.mem_singleton_iff.mp (hQ_disj i ▸
        ⟨hxy, (existsSubalgebra A).mvAdd_mem ((existsSubalgebra A).mvNeg_mem x.2) y.2⟩))
    exact Subtype.ext (mvLe_antisymm (h1 h₁) (h1 h₂))
  obtain ⟨V, instV, hV, _, β, _, hβ_inj, _, hβ_amalg⟩ := IsMVChain.exists_fin_amalgamation
    (isMonadicFSI_iff_isMVChain_existsSubalgebra.mp hFSI)
    (fun i ↦ ((Q i).isMVChain_quotient_iff_isPrime).mpr (hQ_prime i)) e he_inj
  let _ : MVAlgebra V := instV
  let _ : MonadicMVAlgebra (FunctionalMMV (Fin k) V) := FunctionalMMV.ofFintypeMVChain (Fin k) V hV
  let αMV : MVHom A (FunctionalMMV (Fin k) V) :=
    ⟨fun x ↦ ⟨fun i ↦ ((β i).comp (Q i).quotientMkHom) x⟩,
     FunctionalMMV.ext fun i ↦ ((β i).comp (Q i).quotientMkHom).map_mvZero,
     fun x ↦ FunctionalMMV.ext fun i ↦ ((β i).comp (Q i).quotientMkHom).map_mvNeg x,
     fun x y ↦ FunctionalMMV.ext fun i ↦ ((β i).comp (Q i).quotientMkHom).map_mvAdd x y⟩
  have hamalg_eval (i₁ i₂ : Fin k) (a : A) :
      β i₁ ((Q i₁).quotientMk (mExists a)) = β i₂ ((Q i₂).quotientMk (mExists a)) := by
    simpa [e, MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply, coe_mExistsElem] using
      DFunLike.congr_fun (hβ_amalg i₁ i₂) (mExistsElem a)
  have hα_mExists (a : A) : αMV (mExists a) = mExists (αMV a) := by
    obtain ⟨i₀, hi₀⟩ := hex_wit a
    have hmk_eq : (Q i₀).quotientMk a = (Q i₀).quotientMk (mExists a) :=
      ((Q i₀).quotientMk_eq_iff).mpr
        ⟨mvLe_iff_mvImp_eq_one.mp (mvLe_mExists a) ▸ (Q i₀).mvOne_mem, hi₀⟩
    have hval (l : Fin k) : (αMV (mExists a)) l = (αMV a) i₀ := by
      change β l ((Q l).quotientMkHom (mExists a)) = β i₀ ((Q i₀).quotientMkHom a)
      rw [MVAlgebra.Filter.quotientMkHom_apply, MVAlgebra.Filter.quotientMkHom_apply]
      exact (hamalg_eval l i₀ a).trans (congrArg (β i₀) hmk_eq.symm)
    refine FunctionalMMV.ext fun j ↦ ?_
    rw [hval j, FunctionalMMV.mExists_ofFintypeMVChain_apply,
      ← toAsResiduatedLattice.injective.eq_iff, toAsResiduatedLattice_ofAsResiduatedLattice]
    refine le_antisymm
      (Finset.le_sup (f := fun y : Fin k ↦ toAsResiduatedLattice ((αMV a) y)) (Finset.mem_univ i₀))
      (Finset.sup_le fun l _ ↦ toAsResiduatedLattice_le_iff.mpr ?_)
    have hle_l : mvLe ((αMV a) l) ((αMV (mExists a)) l) :=
      (β l).map_mvLe (((Q l).quotientMkHom).map_mvLe (mvLe_mExists a))
    rwa [hval l] at hle_l
  have hα_mForall (a : A) : αMV (mForall a) = mForall (αMV a) := by
    rw [mForall_eq_mvNeg_mExists_mvNeg a, αMV.map_mvNeg, hα_mExists (mvNeg a), αMV.map_mvNeg,
      ← mForall_eq_mvNeg_mExists_mvNeg]
  let α : MonadicMVHom A (FunctionalMMV (Fin k) V) := ⟨αMV, hα_mExists, hα_mForall⟩
  refine ⟨V, instV, hV, α, fun x y hxy ↦ ?_⟩
  have hxy' : αMV x = αMV y := by simpa only [α, ← MonadicMVHom.toMVHom_apply] using hxy
  have hmk_all (i : Fin k) : (Q i).quotientMk x = (Q i).quotientMk y :=
    hβ_inj i (by
      simpa only [αMV, FunctionalMMV.mk_apply, MVHom.coe_mk, ZeroHom.coe_mk, MVHom.comp_apply,
        MVAlgebra.Filter.quotientMkHom_apply] using
        congrArg (fun f : FunctionalMMV (Fin k) V ↦ f i) hxy')
  have himp {u v : A} (h : ∀ i, mvImp u v ∈ Q i) : mvLe u v :=
    mvLe_iff_mvImp_eq_one.mpr (Set.mem_singleton_iff.mp (hQ_inter ▸ Set.mem_iInter.mpr h))
  exact mvLe_antisymm (himp fun i ↦ (((Q i).quotientMk_eq_iff).mp (hmk_all i)).1)
    (himp fun i ↦ (((Q i).quotientMk_eq_iff).mp (hmk_all i)).2)

/-- Functional representation of FSI monadic MV-algebras of exact width `k`: every such `A` embeds
into `⟨V^k, ∃_∨, ∀_∧⟩` (`FunctionalMMV (Fin k) V`) for some totally ordered MV-algebra `V`. -/
theorem fsi_hasWidth_embedding.{u} {A : Type u} [MonadicMVAlgebra A] (hFSI : IsMonadicFSI A)
    {k : ℕ} (hw : HasWidth A k) :
    ∃ (V : Type u) (instV : MVAlgebra V) (hV : @IsMVChain V instV)
      (α : @MonadicMVHom A (FunctionalMMV (Fin k) V) _
        (@FunctionalMMV.ofFintypeMVChain (Fin k) V _ instV hV)), Function.Injective α :=
  fsi_hasWidthLe_embedding hFSI (hFSI.pos_of_hasWidth hw) hw.1

/-- For every `k : ℕ` and MV-chain `V`, the `k`-world functional monadic MV-algebra
`FunctionalMMV (Fin k) V` has width `≤ k`. -/
theorem functionalMMV_fin_hasWidthLe (k : ℕ) {V : Type*} [MVAlgebra V] (hV : IsMVChain V) :
    @HasWidthLe (FunctionalMMV (Fin k) V) (FunctionalMMV.ofFintypeMVChain (Fin k) V hV) k := by
  let _ : MonadicMVAlgebra (FunctionalMMV (Fin k) V) := FunctionalMMV.ofFintypeMVChain (Fin k) V hV
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hasWidthLe_zero_iff.mpr inferInstance
  · intro x; rw [widthTerm_eq_one_iff]
    have hex_min (j : Fin k) : ∃ i₀ : Fin (k + 1), ∀ i : Fin (k + 1), mvLe (x i₀ j) (x i j) := by
      obtain ⟨i₀, _, _, hle⟩ := FunctionalMMV.exists_mem_eq_finset_inf_of_isMVChain hV
        ⟨0, Finset.mem_univ 0⟩ (fun i ↦ x i j)
      exact ⟨i₀, fun i ↦ hle i (Finset.mem_univ i)⟩
    classical
    let minIdx : Fin k → Fin (k + 1) := fun j ↦ Classical.choose (hex_min j)
    have hminIdx (j : Fin k) (i : Fin (k + 1)) : mvLe (x (minIdx j) j) (x i j) :=
      Classical.choose_spec (hex_min j) i
    have hex_iStar : ∃ iStar : Fin (k + 1), ∀ j : Fin k, minIdx j ≠ iStar := by
      by_contra! hsurj; have hcard := Fintype.card_le_of_surjective minIdx hsurj; simp at hcard
    obtain ⟨iStar, hiStar⟩ := hex_iStar
    refine le_trans ?_ (Finset.le_sup
      (f := fun i : Fin (k + 1) ↦ toAsResiduatedLattice (mForall (x i))) (Finset.mem_univ iStar))
    rw [← ofAsResiduatedLattice_le_iff, ofAsResiduatedLattice_toAsResiduatedLattice,
      FunctionalMMV.mvLe_iff]
    let pairTerm : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} → FunctionalMMV (Fin k) V :=
      fun p ↦ mForall (mvSup (x p.1.1) (x p.1.2))
    intro j
    have hm := mvHom_map_finset_inf (FunctionalMMV.evalMVHom j) Finset.univ pairTerm
    simp only [FunctionalMMV.evalMVHom_apply] at hm
    rw [hm, FunctionalMMV.mForall_ofFintypeMVChain_apply, ofAsResiduatedLattice_le_iff]
    refine Finset.le_inf fun j' _ ↦ ?_
    let p₁ := min (minIdx j') iStar; let p₂ := max (minIdx j') iStar
    let pPair : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} :=
      ⟨(p₁, p₂), min_lt_max.mpr (hiStar j')⟩
    have hle₁ : (Finset.univ.inf fun p ↦ toAsResiduatedLattice (pairTerm p j)) ≤
        toAsResiduatedLattice (pairTerm pPair j') :=
      (rfl : pairTerm pPair j = pairTerm pPair j') ▸
        Finset.inf_le (f := fun p ↦ toAsResiduatedLattice (pairTerm p j)) (Finset.mem_univ pPair)
    refine le_trans hle₁ (toAsResiduatedLattice_le_iff.mpr ?_)
    have hsup_eq : mvSup (x p₁ j') (x p₂ j') = x iStar j' := by
      rcases le_total (minIdx j') iStar with hle_m | hle_m
      · rw [show p₁ = minIdx j' from min_eq_left hle_m, show p₂ = iStar from max_eq_right hle_m]
        exact mvSup_eq_right_of_mvLe (hminIdx j' iStar)
      · rw [show p₁ = iStar from min_eq_right hle_m, show p₂ = minIdx j' from max_eq_left hle_m,
          mvSup_comm]
        exact mvSup_eq_right_of_mvLe (hminIdx j' iStar)
    exact hsup_eq ▸ FunctionalMMV.mvLe_iff.mp (mForall_mvLe (mvSup (x p₁) (x p₂))) j'

/-- For every `k : ℕ` and MV-chain `V`, `FunctionalMMV (Fin (k + 1)) V` is FSI and has exact width
`k + 1`. -/
theorem functionalMMV_fin_hasWidth (k : ℕ) {V : Type*} [MVAlgebra V] (hV : IsMVChain V) :
    @IsMonadicFSI (FunctionalMMV (Fin (k + 1)) V)
        (FunctionalMMV.ofFintypeMVChain (Fin (k + 1)) V hV) ∧
      @HasWidth (FunctionalMMV (Fin (k + 1)) V)
        (FunctionalMMV.ofFintypeMVChain (Fin (k + 1)) V hV) (k + 1) := by
  let _ : MonadicMVAlgebra (FunctionalMMV (Fin (k + 1)) V) :=
    FunctionalMMV.ofFintypeMVChain (Fin (k + 1)) V hV
  have h01 : (mvZero : V) ≠ mvOne :=
    (nontrivial_iff_mvOne_ne_mvZero.mp (isMVChain_iff.mp hV).1).symm
  have hFSI : IsMonadicFSI (FunctionalMMV (Fin (k + 1)) V) := by
    rw [isMonadicFSI_iff_isMVChain_existsSubalgebra, isMVChain_iff]
    have hconst {g : FunctionalMMV (Fin (k + 1)) V}
        (hg : g ∈ existsSubalgebra (FunctionalMMV (Fin (k + 1)) V)) (j : Fin (k + 1)) :
        g j = g 0 := by
      have heq := mem_existsSubalgebra_iff_mExists_eq.mp hg
      exact (congrArg (· j) heq.symm).trans (congrArg (· 0) heq)
    refine ⟨nontrivial_existsSubalgebra_iff.mpr
      ⟨⟨mvZero, mvOne, fun h ↦ h01 (congrArg (fun f : FunctionalMMV (Fin (k + 1)) V ↦ f 0) h)⟩⟩,
      fun u v ↦ ((isMVChain_iff.mp hV).2 (u.1 0) (v.1 0)).imp
        (fun huv ↦ mvLe_existsSubalgebra.mpr (FunctionalMMV.mvLe_iff.mpr fun j ↦ by
          rw [hconst u.2 j, hconst v.2 j]; exact huv))
        (fun hvu ↦ mvLe_existsSubalgebra.mpr (FunctionalMMV.mvLe_iff.mpr fun j ↦ by
          rw [hconst u.2 j, hconst v.2 j]; exact hvu))⟩
  refine ⟨hFSI, (hasWidth_succ_iff k).mpr ⟨functionalMMV_fin_hasWidthLe (k + 1) hV, fun hwk ↦ ?_⟩⟩
  classical
  let s : Fin (k + 1) → FunctionalMMV (Fin (k + 1)) V := fun i ↦
    ⟨fun j ↦ if j = i then mvZero else mvOne⟩
  have hs_inj : Function.Injective s := fun i₁ i₂ h ↦ by
    by_contra hne
    exact h01 (by simpa [s, hne] using congrArg (fun f : FunctionalMMV (Fin (k + 1)) V ↦ f i₁) h)
  have hs_orth : IsOrthogonalSet (Set.range s) := by
    refine ⟨fun ⟨i, hi⟩ ↦
      h01 (by simpa [s] using congrArg (fun f : FunctionalMMV (Fin (k + 1)) V ↦ f i) hi), ?_⟩
    rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne; refine FunctionalMMV.ext fun j ↦ ?_
    have hij : i₁ ≠ i₂ := fun h ↦ hne (congrArg s h)
    rw [FunctionalMMV.mvSup_apply, FunctionalMMV.mvOne_apply]
    by_cases hj : j = i₁
    · subst hj; simp only [s, FunctionalMMV.mk_apply, ↓reduceIte, hij]
      exact mvSup_eq_right_of_mvLe (zero_mvLe _)
    · simp only [s, FunctionalMMV.mk_apply, hj, ↓reduceIte]
      rw [mvSup_comm]; exact mvSup_eq_right_of_mvLe (mvLe_one _)
  have hcard := ((hFSI.hasWidthLe_iff_orthogonal_card_le k).mp hwk (Set.range s) hs_orth).2
  rw [Set.ncard_range_of_injective hs_inj, Nat.card_fin] at hcard; omega

/-- Identity monadic MV-isomorphism between `FunctionalMMV (Fin k) unitInterval` equipped with
`ofFintypeMVChain` and `StandardFunctionalMMV (Fin k)` equipped with `ofUnitInterval`. -/
noncomputable def monadicMVEquivStandardFin (k : ℕ) :
    @MonadicMVEquiv (FunctionalMMV (Fin k) unitInterval) (StandardFunctionalMMV (Fin k))
      (FunctionalMMV.ofFintypeMVChain (Fin k) unitInterval FunctionalMMV.isMVChain_unitInterval)
      (FunctionalMMV.ofUnitInterval (Fin k)) :=
  FunctionalMMV.ofFintypeMVChain_unitInterval_eq (Fin k) ▸
    @MonadicMVEquiv.refl (StandardFunctionalMMV (Fin k)) (FunctionalMMV.ofUnitInterval (Fin k))

/-- For every `k : ℕ`, the standard `k`-world functional monadic MV-algebra
`StandardFunctionalMMV (Fin k)` has width `≤ k`. -/
theorem standardFunctionalMMV_fin_hasWidthLe (k : ℕ) :
    @HasWidthLe (StandardFunctionalMMV (Fin k)) (FunctionalMMV.ofUnitInterval (Fin k)) k :=
  FunctionalMMV.ofFintypeMVChain_unitInterval_eq (Fin k) ▸
    functionalMMV_fin_hasWidthLe k FunctionalMMV.isMVChain_unitInterval

end RutledgeAndRepresentation

end Papers.arxiv_2408_04757
