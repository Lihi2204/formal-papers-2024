module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wee Liang Gan, Khoa Ta, "Bounding
   regularity of $FI^m$-modules", arXiv:2407.20428, https://arxiv.org/abs/2407.20428. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Order.WithBot
public import Papers.arxiv_2407_20428.CategoryModules

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.CompleteLattice.Basic
import Papers.arxiv_2407_20428.AcyclicResolutions
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.LeftDerived

/-!
# The Categories $\mathrm{FI}$ and $\mathrm{FI}^m$, Degree, Regularity, and Shift Functors

Formalizes Sections 1.3 and 3.1 of Gan and Ta (`gt-v2_4.tex`): `FI`, `FIM m` (skeletal, EI, and
directed instances plus `fimOneEquivFI`, `fimSuccEquivProd`, `fimPermEquiv`), degree `fimDeg`,
homological degree `homDeg`, regularity `fimReg`, Nakayama's lemma, vanishing of higher homology
at `zeroObj`, generation/presentation degrees and Eq. (1.1), shift functors
`shiftFunctor`/`kerShift`/`cokerShift` and `totalShift`/`totalKer`/`totalCoker`, Li–Yu Lemma 2.3,
Lemma 3.2 (`fimDeg_le_one_add_totalShift`), and Lemma 3.3 (`isPresentedInDegLE_totalCoker` and
sharp `r - 1` bounds).

## Formalization Notes

None.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace Papers.arxiv_2407_20428

section Categories

/-- The skeletal category $\mathrm{FI}$ of finite sets `[n] = Fin n` and injective maps. -/
@[ext] structure FI : Type where
  /-- The cardinality `n` of the object `[n]` in `FI`. -/
  val : ℕ
/-- Morphisms in `FI` from `[a]` to `[b]` are injections `Fin a ↪ Fin b`. -/
@[ext] structure FIHom (a b : FI) : Type where
  /-- The underlying injective map `Fin a.val ↪ Fin b.val`. -/
  toEmbedding : Fin a.val ↪ Fin b.val
instance instSmallCategoryFI : SmallCategory FI where
  Hom := FIHom
  id a := ⟨Function.Embedding.refl (Fin a.val)⟩
  comp f g := ⟨f.toEmbedding.trans g.toEmbedding⟩
  id_comp _ := by cases ‹_›; rfl
  comp_id _ := by cases ‹_›; rfl
  assoc _ _ _ := rfl
@[ext] theorem FI.hom_ext {a b : FI} {f g : a ⟶ b}
    (h : ∀ x : Fin a.val, f.toEmbedding x = g.toEmbedding x) : f = g :=
  FIHom.ext (Function.Embedding.ext h)
@[simp] theorem FI.id_toEmbedding (a : FI) :
    (𝟙 a : a ⟶ a).toEmbedding = Function.Embedding.refl _ := rfl
@[simp] theorem FI.comp_toEmbedding {a b c : FI} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).toEmbedding = f.toEmbedding.trans g.toEmbedding := rfl
theorem FI.val_le_of_hom {a b : FI} (f : a ⟶ b) : a.val ≤ b.val := by
  simpa using Fintype.card_le_of_injective f.toEmbedding f.toEmbedding.injective
instance instIsEICatFI : IsEICat FI where
  isIso_end {a} f := by
    let e := Equiv.ofBijective f.toEmbedding
      (Finite.injective_iff_bijective.1 f.toEmbedding.injective)
    exact ⟨⟨⟨e.symm.toEmbedding⟩, FI.hom_ext e.symm_apply_apply, FI.hom_ext e.apply_symm_apply⟩⟩
theorem skeletal_FI : Skeletal FI := fun _ _ ⟨e⟩ ↦
  FI.ext (le_antisymm (FI.val_le_of_hom e.hom) (FI.val_le_of_hom e.inv))
instance instIsDirectedCatFI : IsDirectedCat FI := isDirectedCat_of_skeletal_isEICat skeletal_FI

/-- The product category $\mathrm{FI}^m$ with objects `Fin m → ℕ` and componentwise injections. -/
@[ext] structure FIM (m : ℕ) : Type where
  /-- The tuple of cardinalities `Fin m → ℕ` defining an object of `FIM m`. -/
  val : Fin m → ℕ
/-- Morphisms in `FIM m` are componentwise injections. -/
@[ext] structure FIMHom {m : ℕ} (a b : FIM m) : Type where
  /-- The `i`-th component injection `Fin (a.val i) ↪ Fin (b.val i)`. -/
  coord : ∀ i : Fin m, Fin (a.val i) ↪ Fin (b.val i)
instance instSmallCategoryFIM (m : ℕ) : SmallCategory (FIM m) where
  Hom := FIMHom
  id a := ⟨fun i ↦ Function.Embedding.refl (Fin (a.val i))⟩
  comp f g := ⟨fun i ↦ (f.coord i).trans (g.coord i)⟩
  id_comp _ := by cases ‹_›; rfl
  comp_id _ := by cases ‹_›; rfl
  assoc _ _ _ := rfl
@[ext] theorem FIM.hom_ext {m : ℕ} {a b : FIM m} {f g : a ⟶ b}
    (h : ∀ (i : Fin m) (x : Fin (a.val i)), f.coord i x = g.coord i x) : f = g :=
  FIMHom.ext <| funext fun i ↦ Function.Embedding.ext (h i)
@[simp] theorem FIM.id_coord {m : ℕ} (a : FIM m) (i : Fin m) :
    (𝟙 a : a ⟶ a).coord i = Function.Embedding.refl _ := rfl
@[simp] theorem FIM.comp_coord {m : ℕ} {a b c : FIM m} (f : a ⟶ b) (g : b ⟶ c) (i : Fin m) :
    (f ≫ g).coord i = (f.coord i).trans (g.coord i) := rfl
theorem FIM.eqToHom_coord {m : ℕ} {a b : FIM m} (h : a = b) (i : Fin m) (x : Fin (a.val i)) :
    ((eqToHom h).coord i x).val = x.val := by subst h; rfl
theorem FIM.val_le_of_hom {m : ℕ} {a b : FIM m} (f : a ⟶ b) (i : Fin m) : a.val i ≤ b.val i := by
  simpa using Fintype.card_le_of_injective (f.coord i) (f.coord i).injective
instance instIsEICatFIM (m : ℕ) : IsEICat (FIM m) where
  isIso_end {a} f := by
    let e : ∀ i, Fin (a.val i) ≃ Fin (a.val i) := fun i ↦
      Equiv.ofBijective (f.coord i) (Finite.injective_iff_bijective.1 (f.coord i).injective)
    exact ⟨⟨⟨fun i ↦ (e i).symm.toEmbedding⟩,
      FIM.hom_ext fun i x ↦ (e i).symm_apply_apply x,
      FIM.hom_ext fun i x ↦ (e i).apply_symm_apply x⟩⟩
theorem skeletal_FIM (m : ℕ) : Skeletal (FIM m) := fun _ _ ⟨e⟩ ↦
  FIM.ext <| funext fun i ↦ le_antisymm (FIM.val_le_of_hom e.hom i) (FIM.val_le_of_hom e.inv i)
instance instIsDirectedCatFIM (m : ℕ) : IsDirectedCat (FIM m) :=
  isDirectedCat_of_skeletal_isEICat (skeletal_FIM m)

/-- The zero object `0 = (0, …, 0)` in `FIM m`. -/
@[expose] def zeroObj {m : ℕ} : FIM m := ⟨fun _ ↦ 0⟩
/-- The total weight `|n| = n₁ + ⋯ + nₘ` of an object `n : FIM m`. -/
@[expose] def fimWeight {m : ℕ} (n : FIM m) : ℕ := ∑ i : Fin m, n.val i
@[simp] theorem fimWeight_zeroObj {m : ℕ} : fimWeight (zeroObj (m := m)) = 0 := by
  simp [fimWeight, zeroObj]
theorem fimWeight_eq_zero_iff {m : ℕ} {n : FIM m} : fimWeight n = 0 ↔ n = zeroObj :=
  ⟨fun h ↦ FIM.ext <| funext fun i ↦ Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i),
    by rintro rfl; exact fimWeight_zeroObj⟩
theorem fimWeight_le_of_hom {m : ℕ} {a b : FIM m} (f : a ⟶ b) : fimWeight a ≤ fimWeight b :=
  Finset.sum_le_sum fun i _ ↦ FIM.val_le_of_hom f i
theorem fimWeight_lt_of_homStrictRel {m : ℕ} {a b : FIM m} (h : homStrictRel a b) :
    fimWeight a < fimWeight b := by
  obtain ⟨⟨f⟩, hne⟩ := (homStrictRel_iff_homRel_and_ne).1 h
  have hle : ∀ i, a.val i ≤ b.val i := FIM.val_le_of_hom f
  have ⟨i, hi⟩ : ∃ i, a.val i < b.val i := by
    by_contra hall; push Not at hall
    exact hne (FIM.ext <| funext fun i ↦ le_antisymm (hle i) (hall i))
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hi⟩
theorem not_homStrictRel_zeroObj {m : ℕ} (W : FIM m) : ¬ homStrictRel W zeroObj := fun h ↦ by
  have hlt := fimWeight_lt_of_homStrictRel h
  rw [fimWeight_zeroObj] at hlt; exact Nat.not_lt_zero _ hlt

/-- Coordinatewise congruence isomorphism in `FIM m`. -/
@[expose] def fimCongrIso {m : ℕ} {a b : FIM m} (h : ∀ i, a.val i = b.val i) : a ≅ b :=
  ⟨⟨fun i ↦ (finCongr (h i)).toEmbedding⟩, ⟨fun i ↦ (finCongr (h i)).symm.toEmbedding⟩,
    FIM.hom_ext fun _ _ ↦ Fin.ext rfl, FIM.hom_ext fun _ _ ↦ Fin.ext rfl⟩
/-- Equivalence `FIM 1 ≌ FI`. -/
@[expose] def fimOneEquivFI : FIM 1 ≌ FI where
  functor := ⟨fun a ↦ ⟨a.val 0⟩, fun f ↦ ⟨f.coord 0⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  inverse := ⟨fun a ↦ ⟨fun _ ↦ a.val⟩, fun f ↦ ⟨fun _ ↦ f.toEmbedding⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  unitIso := NatIso.ofComponents
    (fun a ↦ fimCongrIso fun i ↦ by rw [Fin.eq_zero i]; rfl)
    (fun _ ↦ FIM.hom_ext fun i _ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact Fin.ext rfl)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := FI.hom_ext fun _ ↦ Fin.ext rfl
/-- Splitting equivalence `FIM (m + 1) ≌ FI × FIM m`. -/
@[expose] def fimSuccEquivProd (m : ℕ) : FIM (m + 1) ≌ FI × FIM m where
  functor := ⟨fun a ↦ (⟨a.val 0⟩, ⟨fun i ↦ a.val i.succ⟩),
    fun f ↦ (⟨f.coord 0⟩, ⟨fun i ↦ f.coord i.succ⟩), fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  inverse := ⟨fun p ↦ ⟨Fin.cons p.1.val p.2.val⟩,
    fun f ↦ ⟨fun i ↦ Fin.cases f.1.toEmbedding (fun j ↦ f.2.coord j) i⟩,
    fun _ ↦ FIMHom.ext <| funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
    fun _ _ ↦ FIMHom.ext <| funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩
  unitIso := NatIso.ofComponents
    (fun _ ↦ fimCongrIso fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
    (fun _ ↦ FIMHom.ext <| funext fun i ↦
      Fin.cases (Function.Embedding.ext fun _ ↦ Fin.ext rfl)
        (fun _ ↦ Function.Embedding.ext fun _ ↦ Fin.ext rfl) i)
  counitIso := Iso.refl _
  functor_unitIso_comp _ :=
    Prod.ext (FI.hom_ext fun _ ↦ Fin.ext rfl) (FIM.hom_ext fun _ _ ↦ Fin.ext rfl)
/-- Coordinate-permutation functor `FIM m ⥤ FIM m` induced by `σ : Equiv.Perm (Fin m)`. -/
@[expose] def fimPermFunctor {m : ℕ} (σ : Equiv.Perm (Fin m)) : FIM m ⥤ FIM m :=
  ⟨fun a ↦ ⟨fun i ↦ a.val (σ i)⟩, fun f ↦ ⟨fun i ↦ f.coord (σ i)⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
theorem fimWeight_fimPermFunctor_obj {m : ℕ} (σ : Equiv.Perm (Fin m)) (a : FIM m) :
    fimWeight ((fimPermFunctor σ).obj a) = fimWeight a := Fintype.sum_equiv σ _ _ fun _ ↦ rfl
/-- Coordinate-permutation autoequivalence `FIM m ≌ FIM m` induced by `σ : Equiv.Perm (Fin m)`. -/
@[expose] def fimPermEquiv {m : ℕ} (σ : Equiv.Perm (Fin m)) : FIM m ≌ FIM m where
  functor := fimPermFunctor σ
  inverse := fimPermFunctor σ.symm
  unitIso := NatIso.ofComponents
    (fun a ↦ fimCongrIso fun i ↦ congrArg a.val (σ.apply_symm_apply i).symm)
    (fun f ↦ FIM.hom_ext fun i x ↦ Fin.ext <|
      (Eq.rec (motive := fun j hij ↦ (f.coord j (Fin.cast (congrArg _ hij) x)).val =
        (f.coord i x).val) rfl (σ.apply_symm_apply i).symm).symm)
  counitIso := NatIso.ofComponents
    (fun a ↦ fimCongrIso fun i ↦ congrArg a.val (σ.symm_apply_apply i))
    (fun f ↦ FIM.hom_ext fun i x ↦ Fin.ext <|
      (Eq.rec (motive := fun j hij ↦ (f.coord j (Fin.cast (congrArg _ hij) x)).val =
        (f.coord (σ.symm (σ i)) x).val) rfl (σ.symm_apply_apply i)).symm)
  functor_unitIso_comp _ := FIM.hom_ext fun _ _ ↦ Fin.ext rfl

end Categories

section DegreeAndRegularity

universe u

variable {k : Type u} [CommRing k] {m : ℕ}

/-- Degree of an `FIM m`-module `V`, taking values in `ℤ_{≥ -1} ∪ {∞}` inside `WithTop ℤ`.
Equals `-1` when `V = 0`, `max { |n| | V_n ≠ 0 }` when bounded, and `⊤` otherwise. -/
def fimDeg (V : CMod k (FIM m)) : WithTop ℤ := by
  classical
  exact if _ : ∀ n : FIM m, IsZero (V.obj n) then ((-1 : ℤ) : WithTop ℤ)
    else if hbdd : ∃ B : ℕ, ∀ n : FIM m, B < fimWeight n → IsZero (V.obj n) then
      ((Nat.find hbdd : ℤ) : WithTop ℤ)
    else ⊤
theorem neg_one_le_fimDeg (V : CMod k (FIM m)) : ((-1 : ℤ) : WithTop ℤ) ≤ fimDeg V := by
  classical
  unfold fimDeg; split_ifs
  · exact le_rfl
  · exact WithTop.coe_le_coe.2 (by omega)
  · exact le_top
theorem fimDeg_eq_neg_one_iff (V : CMod k (FIM m)) :
    fimDeg V = ((-1 : ℤ) : WithTop ℤ) ↔ IsZero V := by
  classical
  have hzero : IsZero V → ∀ n : FIM m, IsZero (V.obj n) :=
    fun hV n ↦ ((evaluation (FIM m) (ModuleCat.{u} k)).obj n).map_isZero hV
  unfold fimDeg; split_ifs with h0 hbdd
  · exact ⟨fun _ ↦ isZero_cMod_of_forall h0, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by have : (Nat.find hbdd : ℤ) = -1 := WithTop.coe_inj.1 h; omega,
      fun hV ↦ (h0 (hzero hV)).elim⟩
  · exact ⟨fun h ↦ absurd h WithTop.top_ne_coe, fun hV ↦ (h0 (hzero hV)).elim⟩
theorem fimDeg_le_coe_iff (V : CMod k (FIM m)) {d : ℤ} (hd : -1 ≤ d) :
    fimDeg V ≤ (d : WithTop ℤ) ↔ ∀ n : FIM m, d < (fimWeight n : ℤ) → IsZero (V.obj n) := by
  classical
  unfold fimDeg; split_ifs with h0 hbdd
  · exact ⟨fun _ _ _ ↦ h0 _, fun _ ↦ WithTop.coe_le_coe.2 hd⟩
  · refine ⟨fun hle n hn ↦ Nat.find_spec hbdd n (by have := WithTop.coe_le_coe.1 hle; omega),
      fun hall ↦ ?_⟩
    by_cases hd0 : d = -1
    · subst hd0; exact (h0 fun n ↦ hall n (by omega)).elim
    · have hfind : Nat.find hbdd ≤ d.toNat := Nat.find_min' hbdd fun n hn ↦ hall n (by omega)
      exact WithTop.coe_le_coe.2 (by omega)
  · refine ⟨fun hle ↦ (WithTop.not_top_le_coe d hle).elim, fun hall ↦ ?_⟩
    by_cases hd0 : d = -1
    · subst hd0; exact (h0 fun n ↦ hall n (by omega)).elim
    · exact (hbdd ⟨d.toNat, fun n hn ↦ hall n (by omega)⟩).elim
theorem fimDeg_le_iff_of_withTop (V : CMod k (FIM m)) (d : WithTop ℤ)
    (hd : ((-1 : ℤ) : WithTop ℤ) ≤ d) :
    fimDeg V ≤ d ↔ ∀ n : FIM m, d < ((fimWeight n : ℤ) : WithTop ℤ) → IsZero (V.obj n) := by
  cases d with
  | top => simp
  | coe d =>
    rw [fimDeg_le_coe_iff V (WithTop.coe_le_coe.1 hd)]
    exact forall_congr' fun _ ↦ imp_congr_left WithTop.coe_lt_coe.symm
theorem fimDeg_of_iso {U V : CMod k (FIM m)} (e : U ≅ V) : fimDeg U = fimDeg V := by
  have hle : ∀ {A B : CMod k (FIM m)}, (A ≅ B) → fimDeg A ≤ fimDeg B := fun {A B} iso ↦
    (fimDeg_le_iff_of_withTop A (fimDeg B) (neg_one_le_fimDeg B)).2 fun n hn ↦
      ((fimDeg_le_iff_of_withTop B _ (neg_one_le_fimDeg B)).1 le_rfl n hn).of_iso (iso.app n)
  exact le_antisymm (hle e) (hle e.symm)
theorem fimDeg_le_of_epi {U V : CMod k (FIM m)} (f : U ⟶ V) [Epi f] : fimDeg V ≤ fimDeg U :=
  (fimDeg_le_iff_of_withTop V (fimDeg U) (neg_one_le_fimDeg U)).2 fun n hn ↦ by
    have : Epi (f.app n) := (NatTrans.epi_iff_epi_app f).1 inferInstance n
    exact IsZero.of_epi (f.app n)
      ((fimDeg_le_iff_of_withTop U _ (neg_one_le_fimDeg U)).1 le_rfl n hn)
theorem fimDeg_le_of_mono {U V : CMod k (FIM m)} (f : U ⟶ V) [Mono f] : fimDeg U ≤ fimDeg V :=
  (fimDeg_le_iff_of_withTop U (fimDeg V) (neg_one_le_fimDeg V)).2 fun n hn ↦ by
    have : Subsingleton (V.obj n) := ModuleCat.subsingleton_of_isZero
      ((fimDeg_le_iff_of_withTop V _ (neg_one_le_fimDeg V)).1 le_rfl n hn)
    have : Subsingleton (U.obj n) := ((ModuleCat.mono_iff_injective (f.app n)).1
      ((NatTrans.mono_iff_mono_app f).1 inferInstance n)).subsingleton
    exact ModuleCat.isZero_of_subsingleton (U.obj n)
theorem fimDeg_le_of_exact {S : ShortComplex (CMod k (FIM m))} (hS : S.Exact) :
    fimDeg S.X₂ ≤ max (fimDeg S.X₁) (fimDeg S.X₃) :=
  (fimDeg_le_iff_of_withTop S.X₂ _ (le_trans (neg_one_le_fimDeg S.X₁) (le_max_left _ _))).2
    fun n hn ↦ (hS.map ((evaluation (FIM m) (ModuleCat.{u} k)).obj n)).isZero_of_both_isZero
      ((fimDeg_le_iff_of_withTop S.X₁ _ (neg_one_le_fimDeg _)).1 le_rfl n
        (lt_of_le_of_lt (le_max_left _ _) hn))
      ((fimDeg_le_iff_of_withTop S.X₃ _ (neg_one_le_fimDeg _)).1 le_rfl n
        (lt_of_le_of_lt (le_max_right _ _) hn))
theorem fimDeg_biprod (U V : CMod k (FIM m)) : fimDeg (U ⊞ V) = max (fimDeg U) (fimDeg V) :=
  le_antisymm (fimDeg_le_of_exact (ShortComplex.Splitting.ofHasBinaryBiproduct U V).exact)
    (max_le (fimDeg_le_of_mono (biprod.inl : U ⟶ U ⊞ V))
      (fimDeg_le_of_mono (biprod.inr : V ⟶ U ⊞ V)))
theorem fimDeg_sigma_le {ι : Type*} [Small.{u} ι] (F : ι → CMod k (FIM m)) [HasCoproduct F]
    {d : WithTop ℤ} (hd : ((-1 : ℤ) : WithTop ℤ) ≤ d) (hF : ∀ i, fimDeg (F i) ≤ d) :
    fimDeg (∐ F) ≤ d :=
  (fimDeg_le_iff_of_withTop (∐ F) d hd).2 fun n hn ↦ by
    have hcol := isColimitCofanMkObjOfIsColimit ((evaluation (FIM m) (ModuleCat.{u} k)).obj n) F
      (Sigma.ι F) (coproductIsCoproduct F)
    rw [IsZero.iff_id_eq_zero]
    exact Cofan.IsColimit.hom_ext hcol _ _ fun i ↦
      ((fimDeg_le_iff_of_withTop (F i) d hd).1 (hF i) n hn).eq_of_src _ _
theorem fimDeg_biproduct_le {ι : Type*} [Small.{u} ι] (F : ι → CMod k (FIM m)) [HasBiproduct F]
    {d : WithTop ℤ} (hd : ((-1 : ℤ) : WithTop ℤ) ≤ d) (hF : ∀ i, fimDeg (F i) ≤ d) :
    fimDeg (⨁ F) ≤ d := by
  rw [fimDeg_of_iso (biproduct.isoCoproduct F)]; exact fimDeg_sigma_le F hd hF

/-- The `i`-th homological degree `t_i(V) = \deg \mathrm{H}^{\mathrm{FI}^m}_i(V)`. -/
@[expose] def homDeg (V : CMod k (FIM m)) (i : ℕ) : WithTop ℤ :=
  fimDeg ((cHomology (k := k) (C := FIM m) i).obj V)
theorem neg_one_le_homDeg (V : CMod k (FIM m)) (i : ℕ) :
    ((-1 : ℤ) : WithTop ℤ) ≤ homDeg V i := neg_one_le_fimDeg _
theorem homDeg_zero_eq (V : CMod k (FIM m)) :
    homDeg V 0 = fimDeg ((cHomologyZero (k := k) (C := FIM m)).obj V) :=
  fimDeg_of_iso ((cHomologyZeroIso (k := k) (C := FIM m)).app V)
theorem homDeg_of_iso {U V : CMod k (FIM m)} (e : U ≅ V) (i : ℕ) :
    homDeg U i = homDeg V i := fimDeg_of_iso ((cHomology (k := k) (C := FIM m) i).mapIso e)
theorem homDeg_succ_of_projective (P : CMod k (FIM m)) [Projective P] (i : ℕ) :
    homDeg P (i + 1) = ((-1 : ℤ) : WithTop ℤ) :=
  (fimDeg_eq_neg_one_iff _).2 (isZero_cHomology_succ_of_projective P i)

/-- Regularity `\mathrm{reg}(V) = \sup \{ t_i(V) - i \mid i \ge 0 \}` in `WithTop ℤ`. -/
def fimReg (V : CMod k (FIM m)) : WithTop ℤ := by
  classical
  exact if hbdd : ∃ B : ℕ, ∀ i : ℕ, homDeg V i ≤ (((i : ℤ) + (B : ℤ) - 1 : ℤ) : WithTop ℤ) then
      (((Nat.find hbdd : ℤ) - 1 : ℤ) : WithTop ℤ)
    else ⊤
theorem neg_one_le_fimReg (V : CMod k (FIM m)) : ((-1 : ℤ) : WithTop ℤ) ≤ fimReg V := by
  classical
  unfold fimReg; split_ifs
  · exact WithTop.coe_le_coe.2 (by omega)
  · exact le_top
theorem fimReg_le_coe_iff (V : CMod k (FIM m)) {c : ℤ} (hc : -1 ≤ c) :
    fimReg V ≤ (c : WithTop ℤ) ↔ ∀ i : ℕ, homDeg V i ≤ (((i : ℤ) + c : ℤ) : WithTop ℤ) := by
  classical
  unfold fimReg; split_ifs with hbdd
  · refine ⟨fun hle i ↦ le_trans (Nat.find_spec hbdd i)
        (WithTop.coe_le_coe.2 (by have := WithTop.coe_le_coe.1 hle; omega)),
      fun hall ↦ ?_⟩
    have hfind : Nat.find hbdd ≤ (c + 1).toNat := Nat.find_min' hbdd fun i ↦
      le_trans (hall i) (WithTop.coe_le_coe.2 (by omega))
    exact WithTop.coe_le_coe.2 (by omega)
  · exact ⟨fun hle ↦ (WithTop.not_top_le_coe c hle).elim, fun hall ↦
      (hbdd ⟨(c + 1).toNat, fun i ↦ le_trans (hall i) (WithTop.coe_le_coe.2 (by omega))⟩).elim⟩
theorem homDeg_le_add_fimReg (V : CMod k (FIM m)) (i : ℕ) :
    homDeg V i ≤ ((i : ℤ) : WithTop ℤ) + fimReg V := by
  cases h : fimReg V with
  | top => simp
  | coe c =>
    have hc : -1 ≤ c := WithTop.coe_le_coe.1 (h ▸ neg_one_le_fimReg V)
    simpa [WithTop.coe_add] using (fimReg_le_coe_iff V hc).1 (le_of_eq h) i
theorem fimReg_of_iso {U V : CMod k (FIM m)} (e : U ≅ V) : fimReg U = fimReg V := by
  have hle : ∀ {A B : CMod k (FIM m)}, (A ≅ B) → fimReg A ≤ fimReg B := fun {A B} iso ↦ by
    cases h : fimReg B with
    | top => exact le_top
    | coe c =>
      have hc : -1 ≤ c := WithTop.coe_le_coe.1 (h ▸ neg_one_le_fimReg B)
      exact (fimReg_le_coe_iff A hc).2 fun i ↦ by
        rw [homDeg_of_iso iso i]; exact (fimReg_le_coe_iff B hc).1 (le_of_eq h) i
  exact le_antisymm (hle e) (hle e.symm)

/-- Nakayama's lemma for `FIM m`: if `H_0(V) = 0`, then `V = 0`. -/
theorem isZero_of_isZero_cHomologyZero (V : CMod k (FIM m))
    (h : IsZero ((cHomologyZero (k := k) (C := FIM m)).obj V)) : IsZero V := by
  have htop := (isZero_cHomologyZero_iff (k := k) (C := FIM m) V).1 h
  have hweight : ∀ w : ℕ, ∀ n : FIM m, fimWeight n = w → IsZero (V.obj n) := fun w ↦ by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro n hwn
      have hbot : tildeSubmodule V n = ⊥ := by
        rw [eq_bot_iff, tildeSubmodule_le_iff]; intro W hWn f v
        have hW := ih (fimWeight W) (hwn ▸ fimWeight_lt_of_homStrictRel hWn) W rfl
        rw [@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hW) v 0, map_zero]
        exact Submodule.zero_mem _
      have hbt : (⊥ : Submodule k (V.obj n)) = ⊤ := hbot.symm.trans (htop n)
      have : Subsingleton (V.obj n) := subsingleton_iff_forall_eq 0 |>.2 fun x ↦
        (Submodule.mem_bot k).1 (show x ∈ (⊥ : Submodule k (V.obj n)) from hbt.symm ▸ trivial)
      exact ModuleCat.isZero_of_subsingleton (V.obj n)
  exact isZero_cMod_of_forall fun n ↦ hweight (fimWeight n) n rfl
theorem homDeg_zero_le_neg_one_iff (V : CMod k (FIM m)) :
    homDeg V 0 ≤ ((-1 : ℤ) : WithTop ℤ) ↔ IsZero V := by
  rw [homDeg_zero_eq]
  exact ⟨fun h ↦ isZero_of_isZero_cHomologyZero V
      ((fimDeg_eq_neg_one_iff _).1 (le_antisymm h (neg_one_le_fimDeg _))),
    fun hV ↦ le_of_eq ((fimDeg_eq_neg_one_iff _).2
      ((cHomologyZero (k := k) (C := FIM m)).map_isZero hV))⟩
/-- At `zeroObj`, `cHomologyZero ⋙ evaluation zeroObj ≅ evaluation zeroObj`, which is exact.
Consequently, `((cHomology (p + 1)).obj V).obj zeroObj = 0` for all `V` and `p`. -/
theorem isZero_cHomology_succ_obj_zero (V : CMod k (FIM m)) (p : ℕ) :
    IsZero (((cHomology (k := k) (C := FIM m) (p + 1)).obj V).obj zeroObj) := by
  let ev0 : CMod k (FIM m) ⥤ ModuleCat.{u} k := (evaluation (FIM m) (ModuleCat.{u} k)).obj zeroObj
  have hbot : ∀ U : CMod k (FIM m), tildeSubmodule U zeroObj = ⊥ := fun U ↦ by
    rw [eq_bot_iff, tildeSubmodule_le_iff]; intro W hW; exact (not_homStrictRel_zeroObj W hW).elim
  let α : cHomologyZero (k := k) (C := FIM m) ⋙ ev0 ≅ ev0 := NatIso.ofComponents
    (fun U ↦ (Submodule.quotEquivOfEqBot (tildeSubmodule U zeroObj) (hbot U)).toModuleIso)
    (fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl)
  exact (Functor.isZero_leftDerived_succ ev0 V p).of_iso
    (((leftDerivedCompExactIso (cHomologyZero (k := k) (C := FIM m)) ev0 (p + 1)).app V).symm ≪≫
      (natIsoLeftDerived α (p + 1)).app V)

private structure CHomologyHorseshoeData (S : ShortComplex (CMod k (FIM m))) where
  FS : ShortComplex (ChainComplex (CMod k (FIM m)) ℕ)
  hFS : FS.ShortExact
  e₁ : ∀ i, (cHomology (k := k) (C := FIM m) i).obj S.X₁ ≅ FS.X₁.homology i
  e₂ : ∀ i, (cHomology (k := k) (C := FIM m) i).obj S.X₂ ≅ FS.X₂.homology i
  e₃ : ∀ i, (cHomology (k := k) (C := FIM m) i).obj S.X₃ ≅ FS.X₃.homology i
private def mkCHomologyHorseshoeData {S : ShortComplex (CMod k (FIM m))} (hS : S.ShortExact) :
    CHomologyHorseshoeData S :=
  let P₁ := projectiveResolution S.X₁; let P₃ := projectiveResolution S.X₃
  let H := projectiveHorseshoe hS P₁ P₃; let F := cHomologyZero (k := k) (C := FIM m)
  ⟨(ShortComplex.mk H.inl H.snd H.inl_snd).map (F.mapHomologicalComplex (ComplexShape.down ℕ)),
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦
      ((H.degreewiseSplitting p).map F).shortExact,
    P₁.isoLeftDerivedObj F, H.res.isoLeftDerivedObj F, P₃.isoLeftDerivedObj F⟩
/-- Exactness of `cHomology` on short exact sequences gives connecting homological degree bounds. -/
theorem homDeg_le_of_shortExact {S : ShortComplex (CMod k (FIM m))} (hS : S.ShortExact) (i : ℕ) :
    homDeg S.X₂ i ≤ max (homDeg S.X₁ i) (homDeg S.X₃ i) := by
  let d := mkCHomologyHorseshoeData hS
  simpa only [homDeg, fimDeg_of_iso (d.e₁ i), fimDeg_of_iso (d.e₂ i), fimDeg_of_iso (d.e₃ i)]
    using fimDeg_le_of_exact (d.hFS.homology_exact₂ i)
theorem homDeg_X₃_succ_le_of_shortExact {S : ShortComplex (CMod k (FIM m))} (hS : S.ShortExact)
    (i : ℕ) : homDeg S.X₃ (i + 1) ≤ max (homDeg S.X₂ (i + 1)) (homDeg S.X₁ i) := by
  let d := mkCHomologyHorseshoeData hS
  simpa only [homDeg, fimDeg_of_iso (d.e₁ i), fimDeg_of_iso (d.e₂ (i + 1)),
    fimDeg_of_iso (d.e₃ (i + 1))]
    using fimDeg_le_of_exact (d.hFS.homology_exact₃ (i + 1) i (by simp))
theorem homDeg_X₁_le_of_shortExact {S : ShortComplex (CMod k (FIM m))} (hS : S.ShortExact)
    (i : ℕ) : homDeg S.X₁ i ≤ max (homDeg S.X₃ (i + 1)) (homDeg S.X₂ i) := by
  let d := mkCHomologyHorseshoeData hS
  simpa only [homDeg, fimDeg_of_iso (d.e₁ i), fimDeg_of_iso (d.e₂ i),
    fimDeg_of_iso (d.e₃ (i + 1))]
    using fimDeg_le_of_exact (d.hFS.homology_exact₁ (i + 1) i (by simp))

/-- An `FIM m`-module `V` is generated in degree `≤ d` when `t_0(V) ≤ d`. -/
@[expose] def IsGeneratedInDegLE (V : CMod k (FIM m)) (d : ℤ) : Prop :=
  homDeg V 0 ≤ (d : WithTop ℤ)
/-- An `FIM m`-module `P` is free generated in degree `≤ d` (`d ≥ -1`) when `P ≅ ∐_j M(n_j)` with
`|n_j| ≤ d` for all `j`. -/
@[expose] def IsFreeInDegLE (P : CMod k (FIM m)) (d : ℤ) : Prop :=
  -1 ≤ d ∧ ∃ (J : Type u) (w : J → FIM m), (∀ j, (fimWeight (w j) : ℤ) ≤ d) ∧
    Nonempty (P ≅ ∐ fun j ↦ principalProj (k := k) (w j))
theorem IsFreeInDegLE.neg_one_le {P : CMod k (FIM m)} {d : ℤ} (hP : IsFreeInDegLE P d) :
    -1 ≤ d := hP.1
theorem IsFreeInDegLE.isFreeCMod {P : CMod k (FIM m)} {d : ℤ} (hP : IsFreeInDegLE P d) :
    IsFreeCMod P := by obtain ⟨_, _, w, _, ⟨e⟩⟩ := hP; exact IsFreeCMod.of_iso_sigma w e
theorem IsFreeInDegLE.projective {P : CMod k (FIM m)} {d : ℤ} (hP : IsFreeInDegLE P d) :
    Projective P := hP.isFreeCMod.projective
theorem IsFreeInDegLE.of_iso {P Q : CMod k (FIM m)} {d : ℤ} (e : P ≅ Q)
    (hP : IsFreeInDegLE P d) : IsFreeInDegLE Q d := by
  obtain ⟨hd, J, w, hw, ⟨e'⟩⟩ := hP; exact ⟨hd, J, w, hw, ⟨e.symm ≪≫ e'⟩⟩
theorem IsFreeInDegLE.mono {P : CMod k (FIM m)} {d d' : ℤ} (hP : IsFreeInDegLE P d)
    (hdd' : d ≤ d') : IsFreeInDegLE P d' := by
  obtain ⟨hd, J, w, hw, hne⟩ := hP
  exact ⟨le_trans hd hdd', J, w, fun j ↦ le_trans (hw j) hdd', hne⟩
private theorem sigma_ι_eqToHom_fim {J : Type*} (F : J → CMod k (FIM m)) [HasCoproduct F]
    {j j' : J} (h : j = j') : eqToHom (congrArg F h.symm) ≫ Sigma.ι F j = Sigma.ι F j' := by
  subst h; simp
theorem IsFreeInDegLE.of_iso_sigma {I : Type*} [Small.{u} I] {d : ℤ} (hd : -1 ≤ d) (w : I → FIM m)
    [HasCoproduct fun i ↦ principalProj (k := k) (w i)] {P : CMod k (FIM m)}
    (hw : ∀ i, (fimWeight (w i) : ℤ) ≤ d)
    (e : P ≅ ∐ fun i ↦ principalProj (k := k) (w i)) : IsFreeInDegLE P d := by
  let eqv := equivShrink.{u} I
  refine ⟨hd, Shrink.{u} I, fun j ↦ w (eqv.symm j), fun j ↦ hw (eqv.symm j), ⟨e ≪≫
    ⟨Sigma.desc fun i ↦ eqToHom (by rw [eqv.symm_apply_apply]) ≫
      Sigma.ι (fun j ↦ principalProj (k := k) (w (eqv.symm j))) (eqv i),
     Sigma.desc fun j ↦ Sigma.ι (fun i ↦ principalProj (k := k) (w i)) (eqv.symm j),
     Sigma.hom_ext _ _ fun i ↦ by
       rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
       exact sigma_ι_eqToHom_fim (fun i' ↦ principalProj (k := k) (w i')) (eqv.symm_apply_apply i),
     Sigma.hom_ext _ _ fun j ↦ by
       rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
       exact sigma_ι_eqToHom_fim (fun j' ↦ principalProj (k := k) (w (eqv.symm j')))
         (eqv.apply_symm_apply j)⟩⟩⟩
theorem IsFreeInDegLE.of_isZero {P : CMod k (FIM m)} (hP : IsZero P) {d : ℤ} (hd : -1 ≤ d) :
    IsFreeInDegLE P d :=
  ⟨hd, PEmpty.{u + 1}, PEmpty.elim, fun j ↦ j.elim, ⟨hP.iso <| by
    rw [IsZero.iff_id_eq_zero]; exact Sigma.hom_ext _ _ fun j ↦ j.elim⟩⟩
theorem IsFreeInDegLE.sigma {I : Type*} [Small.{u} I] {d : ℤ} (hd : -1 ≤ d)
    (P : I → CMod k (FIM m)) [HasCoproduct P] (hP : ∀ i, IsFreeInDegLE (P i) d) :
    IsFreeInDegLE (∐ P) d := by
  classical
  choose J w hw he using fun i ↦ (hP i).2
  let K := Σ i : I, J i; have : Small.{u} K := inferInstance
  let eqv : ∀ i, P i ≅ ∐ fun j : J i ↦ principalProj (k := k) (w i j) := fun i ↦ (he i).some
  exact IsFreeInDegLE.of_iso_sigma hd (fun p : K ↦ w p.1 p.2) (fun p ↦ hw p.1 p.2)
    ⟨Sigma.desc fun i ↦ (eqv i).hom ≫
      Sigma.desc fun j ↦ Sigma.ι (fun p : K ↦ principalProj (k := k) (w p.1 p.2)) ⟨i, j⟩,
     Sigma.desc fun p ↦ Sigma.ι (fun j ↦ principalProj (k := k) (w p.1 j)) p.2 ≫
      (eqv p.1).inv ≫ Sigma.ι P p.1,
     Sigma.hom_ext _ _ fun i ↦ by
       simp only [Category.assoc, Sigma.ι_comp_desc_assoc, Category.comp_id]
       rw [← Iso.eq_inv_comp]
       exact Sigma.hom_ext _ _ fun j ↦ by rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc],
     Sigma.hom_ext _ _ fun ⟨i, j⟩ ↦ by
       simp only [Category.assoc, Sigma.ι_comp_desc_assoc, Iso.inv_hom_id_assoc,
         Sigma.ι_comp_desc, Category.comp_id]⟩
theorem IsFreeInDegLE.biproduct {ι : Type*} [Small.{u} ι] {d : ℤ} (hd : -1 ≤ d)
    (P : ι → CMod k (FIM m)) [HasBiproduct P] (hP : ∀ i, IsFreeInDegLE (P i) d) :
    IsFreeInDegLE (⨁ P) d :=
  IsFreeInDegLE.of_iso (biproduct.isoCoproduct P).symm (IsFreeInDegLE.sigma hd P hP)
theorem homDeg_zero_principalProj_le (W : FIM m) :
    homDeg (principalProj (k := k) W) 0 ≤ ((fimWeight W : ℤ) : WithTop ℤ) := by
  rw [homDeg_zero_eq, fimDeg_le_coe_iff _ (by omega)]
  exact fun _ hn ↦ isZero_cHomologyZero_principalProj_obj_of_ne (k := k) fun h ↦ by subst h; omega
theorem IsFreeInDegLE.homDeg_zero_le {P : CMod k (FIM m)} {d : ℤ}
    (hP : IsFreeInDegLE P d) : homDeg P 0 ≤ (d : WithTop ℤ) := by
  obtain ⟨hd, J, w, hw, ⟨e⟩⟩ := hP
  rw [homDeg_of_iso e 0, homDeg_zero_eq,
    fimDeg_of_iso (PreservesCoproduct.iso (cHomologyZero (k := k) (C := FIM m)) _)]
  refine fimDeg_sigma_le _ (WithTop.coe_le_coe.2 hd) fun j ↦ ?_
  rw [← homDeg_zero_eq]
  exact le_trans (homDeg_zero_principalProj_le (w j)) (WithTop.coe_le_coe.2 (hw j))

private theorem surj_freeCover_app {P : FIM m → Prop} (V : CMod k (FIM m)) (n : FIM m) (hn : P n) :
    Function.Surjective ((Sigma.desc fun p : Σ W : { W : FIM m // P W }, V.obj W.1 ↦
      (principalProjHomEquiv p.1.1 V).symm p.2).app n).hom := fun v ↦ by
  let I : Type u := Σ W : { W : FIM m // P W }, V.obj W.1
  let f : ∀ p : I, principalProj (k := k) p.1.1 ⟶ V :=
    fun p ↦ (principalProjHomEquiv p.1.1 V).symm p.2
  have happ := DFunLike.congr_fun
    (congrArg (fun t : principalProj (k := k) n ⟶ V ↦ (t.app n).hom)
      (Sigma.ι_comp_desc f (⟨⟨n, hn⟩, v⟩ : I))) (Finsupp.single (𝟙 n) (1 : k))
  simp only [NatTrans.comp_app, ModuleCat.hom_comp] at happ
  change ((Sigma.desc f).app n).hom _ = _ at happ
  exact ⟨_, happ.trans ((principalProjHomEquiv n V).apply_symm_apply v)⟩
/-- A module `V` has `t_0(V) ≤ d` iff there is an epimorphism `P ⟶ V` from a free `FIM m`-module
generated in degree `≤ d`. -/
theorem isGeneratedInDegLE_iff_exists_free_epi (V : CMod k (FIM m)) (d : ℤ) :
    IsGeneratedInDegLE V d ↔ ∃ P : CMod k (FIM m), IsFreeInDegLE P d ∧ ∃ π : P ⟶ V, Epi π := by
  constructor
  · intro hV
    have hd : -1 ≤ d := WithTop.coe_le_coe.1 (le_trans (neg_one_le_homDeg V 0) hV)
    let I : Type u := Σ (W : { W : FIM m // (fimWeight W : ℤ) ≤ d }), V.obj W.1
    let P : CMod k (FIM m) := ∐ fun p : I ↦ principalProj (k := k) p.1.1
    let π : P ⟶ V := Sigma.desc fun p : I ↦ (principalProjHomEquiv p.1.1 V).symm p.2
    have hEpi : Epi π := by
      let Q := cokernel π
      refine Preadditive.epi_of_isZero_cokernel π (isZero_of_isZero_cHomologyZero Q ?_)
      rw [isZero_cHomologyZero_iff]; intro n
      have hEpiQ : Epi ((cHomologyZero (k := k) (C := FIM m)).map (cokernel.π π)) := inferInstance
      by_cases hn : (fimWeight n : ℤ) ≤ d
      · have hEpi_n : Epi (π.app n) := (ModuleCat.epi_iff_surjective _).2
          (surj_freeCover_app (P := fun W ↦ (fimWeight W : ℤ) ≤ d) V n hn)
        have hQ_n : IsZero (Q.obj n) :=
          (IsZero.of_iso (Limits.isZero_zero _) (cokernel.ofEpi (π.app n))).of_iso
            (PreservesCokernel.iso ((evaluation (FIM m) (ModuleCat.{u} k)).obj n) π)
        rw [eq_top_iff]; intro x _
        rw [@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hQ_n) x 0]
        exact Submodule.zero_mem _
      · rw [IsGeneratedInDegLE, homDeg_zero_eq, fimDeg_le_coe_iff _ hd] at hV
        have : Epi (((cHomologyZero (k := k) (C := FIM m)).map (cokernel.π π)).app n) :=
          (NatTrans.epi_iff_epi_app _).1 hEpiQ n
        have hQn := IsZero.of_epi
          (((cHomologyZero (k := k) (C := FIM m)).map (cokernel.π π)).app n) (hV n (by omega))
        rw [eq_top_iff]; intro x _; rw [← Submodule.Quotient.mk_eq_zero (tildeSubmodule Q n)]
        exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hQn) _ 0
    exact ⟨P, ⟨hd, I, fun p ↦ p.1.1, fun p ↦ p.1.2, ⟨Iso.refl _⟩⟩, π, hEpi⟩
  · rintro ⟨P, hP, π, _⟩; rw [IsGeneratedInDegLE, homDeg_zero_eq]
    have : Epi ((cHomologyZero (k := k) (C := FIM m)).map π) := inferInstance
    exact le_trans (fimDeg_le_of_epi ((cHomologyZero (k := k) (C := FIM m)).map π))
      (by rw [← homDeg_zero_eq]; exact hP.homDeg_zero_le)

/-- An `FIM m`-module `V` is generated in degree `≤ d` and related in degree `≤ r` when there
exists a short exact sequence `0 ⟶ U ⟶ P ⟶ V ⟶ 0` with `P` free generated in degree `≤ d` and
`U` generated in degree `≤ r`. -/
@[expose] def IsPresentedInDegLE (V : CMod k (FIM m)) (d r : ℤ) : Prop :=
  ∃ (S : ShortComplex (CMod k (FIM m))),
    S.X₃ = V ∧ S.ShortExact ∧ IsFreeInDegLE S.X₂ d ∧ IsGeneratedInDegLE S.X₁ r
theorem IsPresentedInDegLE.of_iso {U V : CMod k (FIM m)} {d r : ℤ} (e : U ≅ V)
    (hU : IsPresentedInDegLE U d r) : IsPresentedInDegLE V d r := by
  obtain ⟨S, rfl, hS, hP, hK⟩ := hU
  let S' := ShortComplex.mk S.f (S.g ≫ e.hom) (by rw [← Category.assoc, S.zero, zero_comp])
  exact ⟨S', rfl, ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := S) (S₂ := S')
    (Iso.refl _) (Iso.refl _) e (by simp [S']) (by simp [S'])) hS, hP, hK⟩
theorem IsPresentedInDegLE.mono {V : CMod k (FIM m)} {d d' r r' : ℤ}
    (hV : IsPresentedInDegLE V d r) (hd : d ≤ d') (hr : r ≤ r') : IsPresentedInDegLE V d' r' := by
  obtain ⟨S, hX₃, hS, hP, hK⟩ := hV
  exact ⟨S, hX₃, hS, hP.mono hd, le_trans hK (WithTop.coe_le_coe.2 hr)⟩
theorem IsPresentedInDegLE.homDeg_zero_le {V : CMod k (FIM m)} {d r : ℤ}
    (hV : IsPresentedInDegLE V d r) : homDeg V 0 ≤ (d : WithTop ℤ) := by
  obtain ⟨S, rfl, hS, hP, _⟩ := hV; have := hS.epi_g
  exact (isGeneratedInDegLE_iff_exists_free_epi S.X₃ d).2 ⟨S.X₂, hP, S.g, inferInstance⟩
theorem IsPresentedInDegLE.homDeg_one_le {V : CMod k (FIM m)} {d r : ℤ}
    (hV : IsPresentedInDegLE V d r) : homDeg V 1 ≤ (r : WithTop ℤ) := by
  obtain ⟨S, rfl, hS, hP, hK⟩ := hV; have : Projective S.X₂ := hP.projective
  have h1 := homDeg_X₃_succ_le_of_shortExact hS 0
  rw [homDeg_succ_of_projective S.X₂ 0, max_eq_right (neg_one_le_homDeg S.X₁ 0)] at h1
  exact le_trans h1 hK
/-- For any projective presentation `0 ⟶ U ⟶ P ⟶ V ⟶ 0` with `t_0(P) = t_0(V)`,
`t_1(V) ≤ t_0(U) ≤ max (t_0(V)) (t_1(V))`. -/
theorem eq_relation_degree {S : ShortComplex (CMod k (FIM m))} (hS : S.ShortExact)
    [Projective S.X₂] (ht0 : homDeg S.X₂ 0 = homDeg S.X₃ 0) :
    homDeg S.X₃ 1 ≤ homDeg S.X₁ 0 ∧ homDeg S.X₁ 0 ≤ max (homDeg S.X₃ 0) (homDeg S.X₃ 1) := by
  have hlow := homDeg_X₃_succ_le_of_shortExact hS 0
  rw [homDeg_succ_of_projective S.X₂ 0, max_eq_right (neg_one_le_homDeg S.X₁ 0)] at hlow
  have hhigh := homDeg_X₁_le_of_shortExact hS 0; rw [ht0, max_comm] at hhigh; exact ⟨hlow, hhigh⟩
theorem exists_free_presentation_eq_homDeg_zero (V : CMod k (FIM m)) {d : ℤ}
    (hV : homDeg V 0 = (d : WithTop ℤ)) :
    ∃ (S : ShortComplex (CMod k (FIM m))),
      S.X₃ = V ∧ S.ShortExact ∧ IsFreeInDegLE S.X₂ d ∧ homDeg S.X₂ 0 = homDeg V 0 := by
  obtain ⟨P, hP, π, _⟩ := (isGeneratedInDegLE_iff_exists_free_epi V d).1 (le_of_eq hV)
  refine ⟨ShortComplex.mk (kernel.ι π) π (kernel.condition π), rfl,
    TauCeti.kernelSequence_shortExact π, hP, le_antisymm (hV ▸ hP.homDeg_zero_le) ?_⟩
  rw [homDeg_zero_eq, homDeg_zero_eq]
  have : Epi ((cHomologyZero (k := k) (C := FIM m)).map π) := inferInstance
  exact fimDeg_le_of_epi ((cHomologyZero (k := k) (C := FIM m)).map π)
theorem isPresentedInDegLE_of_homDeg (V : CMod k (FIM m)) {d r : ℤ}
    (ht0 : homDeg V 0 ≤ (d : WithTop ℤ)) (ht1 : homDeg V 1 ≤ (r : WithTop ℤ))
    (hdr : d ≤ r) : IsPresentedInDegLE V d r := by
  obtain ⟨P, hP, π, _⟩ := (isGeneratedInDegLE_iff_exists_free_epi V d).1 ht0
  let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have hS := TauCeti.kernelSequence_shortExact π
  exact ⟨S, rfl, hS, hP, le_trans (homDeg_X₁_le_of_shortExact hS 0)
    (max_le ht1 (le_trans hP.homDeg_zero_le (WithTop.coe_le_coe.2 hdr)))⟩

end DegreeAndRegularity

section ShiftFunctors

universe u

variable {k : Type u} [CommRing k] {m : ℕ}

/-- Reindex domain and codomain of a `Fin` embedding along equalities. -/
@[expose] def fimEmbCast {a a' b b' : ℕ} (ha : a' = a) (hb : b = b') (f : Fin a ↪ Fin b) :
    Fin a' ↪ Fin b' :=
  (finCongr ha).toEmbedding.trans (f.trans (finCongr hb).toEmbedding)
@[simp] theorem fimEmbCast_val {a a' b b' : ℕ} (ha : a' = a) (hb : b = b') (f : Fin a ↪ Fin b)
    (x : Fin a') : (fimEmbCast ha hb f x).val = (f (Fin.cast ha x)).val := rfl
private theorem fimEmbCast_fimEmbCast {a b c d e f : ℕ} (h1 : c = b) (h2 : b = a)
    (h3 : d = e) (h4 : e = f) (g : Fin a ↪ Fin d) :
    fimEmbCast h1 h4 (fimEmbCast h2 h3 g) = fimEmbCast (h1.trans h2) (h3.trans h4) g :=
  Function.Embedding.ext fun _ ↦ Fin.ext rfl
private theorem fimEmbCast_rfl {a b : ℕ} (ha : a = a) (hb : b = b) (g : Fin a ↪ Fin b) :
    fimEmbCast ha hb g = g := Function.Embedding.ext fun _ ↦ Fin.ext rfl

/-- The `i`-th basis vector `e_i` in `FIM m`, with `1` in coordinate `i` and `0` elsewhere. -/
@[expose] def fimBasis (i : Fin m) : FIM m := ⟨fun j ↦ if j = i then 1 else 0⟩
/-- Coordinatewise addition `n + e_i` in `FIM m`. -/
@[expose] def fimAddBasis (i : Fin m) (n : FIM m) : FIM m :=
  ⟨fun j ↦ if j = i then n.val i + 1 else n.val j⟩
/-- Coordinatewise decrement `n - e_i` in `FIM m` (using `n.val i - 1` at coordinate `i`). -/
@[expose] def fimSubBasis (i : Fin m) (n : FIM m) : FIM m :=
  ⟨fun j ↦ if j = i then n.val i - 1 else n.val j⟩
@[simp] theorem fimAddBasis_val_self (i : Fin m) (n : FIM m) :
    (fimAddBasis i n).val i = n.val i + 1 := by simp [fimAddBasis]
@[simp] theorem fimAddBasis_val_ne {i j : Fin m} (h : j ≠ i) (n : FIM m) :
    (fimAddBasis i n).val j = n.val j := by simp [fimAddBasis, h]
@[simp] theorem fimSubBasis_val_self (i : Fin m) (n : FIM m) :
    (fimSubBasis i n).val i = n.val i - 1 := by simp [fimSubBasis]
@[simp] theorem fimSubBasis_val_ne {i j : Fin m} (h : j ≠ i) (n : FIM m) :
    (fimSubBasis i n).val j = n.val j := by simp [fimSubBasis, h]
theorem fimAddBasis_fimSubBasis {i : Fin m} {n : FIM m} (h : 1 ≤ n.val i) :
    fimAddBasis i (fimSubBasis i n) = n := by
  ext j; by_cases hj : j = i <;> simp [fimAddBasis, fimSubBasis, hj]; omega
theorem fimWeight_fimAddBasis (i : Fin m) (n : FIM m) :
    fimWeight (fimAddBasis i n) = fimWeight n + 1 := by
  classical
  have hsplit : (∑ j : Fin m, if j = i then n.val i + 1 else n.val j) =
      (∑ j : Fin m, n.val j) + ∑ j : Fin m, if j = i then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with h
      · subst h; rfl
      · omega
  simpa [fimWeight, fimAddBasis] using hsplit
theorem fimWeight_fimSubBasis {i : Fin m} {n : FIM m} (h : 1 ≤ n.val i) :
    fimWeight (fimSubBasis i n) + 1 = fimWeight n := by
  have heq := fimWeight_fimAddBasis i (fimSubBasis i n)
  rw [fimAddBasis_fimSubBasis h] at heq; exact heq.symm

/-- Given `f : Fin a ↪ Fin b`, `embLiftZero f` fixes `0` and sends `t.succ` to `(f t).succ`. -/
@[expose] def embLiftZero {a b : ℕ} (f : Fin a ↪ Fin b) : Fin (a + 1) ↪ Fin (b + 1) where
  toFun := Fin.cases 0 (fun t ↦ (f t).succ)
  inj' x y h := by
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
    · rfl
    · exact absurd h (Fin.succ_ne_zero _).symm
    · exact absurd h (Fin.succ_ne_zero _)
    · exact congrArg Fin.succ (f.injective (Fin.succ_injective _ h))
@[simp] theorem embLiftZero_zero {a b : ℕ} (f : Fin a ↪ Fin b) : embLiftZero f 0 = 0 := rfl
@[simp] theorem embLiftZero_succ {a b : ℕ} (f : Fin a ↪ Fin b) (t : Fin a) :
    embLiftZero f t.succ = (f t).succ := rfl
private theorem embLiftZero_refl {a : ℕ} (x : Fin (a + 1)) :
    embLiftZero (Function.Embedding.refl (Fin a)) x = x := by
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨t, rfl⟩ <;> rfl
private theorem embLiftZero_comp {a b c : ℕ} (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c)
    (x : Fin (a + 1)) : embLiftZero (f.trans g) x = embLiftZero g (embLiftZero f x) := by
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨t, rfl⟩ <;> rfl

/-- The functor `ι_i : FIM m ⥤ FIM m` sending `n` to `n + e_i` and extending coordinate `i` by
fixing `0` and shifting all other indices by `+ 1`. -/
@[expose] def iota (i : Fin m) : FIM m ⥤ FIM m where
  obj := fimAddBasis i
  map {a b} f := ⟨fun j ↦
    if h : j = i then
      fimEmbCast (by simp [fimAddBasis, h]) (by simp [fimAddBasis, h]) (embLiftZero (f.coord i))
    else fimEmbCast (by simp [fimAddBasis, h]) (by simp [fimAddBasis, h]) (f.coord j)⟩
  map_id a := FIM.hom_ext fun j x ↦ Fin.ext <| by
    by_cases h : j = i
    · subst h; simp [embLiftZero_refl]
    · simp [h]
  map_comp {a b c} f g := FIM.hom_ext fun j x ↦ Fin.ext <| by
    by_cases h : j = i
    · subst h; simp only [FIM.comp_coord, Function.Embedding.trans_apply, dite_true, fimEmbCast_val]
      have hcast : Fin.cast (fimAddBasis_val_self j b)
          (fimEmbCast (fimAddBasis_val_self j a) (fimAddBasis_val_self j b).symm
            (embLiftZero (f.coord j)) x) =
          embLiftZero (f.coord j) (Fin.cast (fimAddBasis_val_self j a) x) := Fin.ext rfl
      rw [hcast, embLiftZero_comp]
    · simp only [FIM.comp_coord, Function.Embedding.trans_apply, dite_false, h, fimEmbCast_val]
      exact congrArg (fun y ↦ (g.coord j y).val) (Fin.ext rfl)
@[simp] theorem iota_obj (i : Fin m) (n : FIM m) : (iota i).obj n = fimAddBasis i n := rfl
theorem iota_map_coord_self_val (i : Fin m) {a b : FIM m} (f : a ⟶ b)
    (x : Fin (((iota i).obj a).val i)) :
    (((iota i).map f).coord i x).val =
      (embLiftZero (f.coord i) (Fin.cast (fimAddBasis_val_self i a) x)).val := by
  dsimp [iota]; simp only [dite_true]; rfl
theorem iota_map_coord_ne_val {i j : Fin m} (h : j ≠ i) {a b : FIM m} (f : a ⟶ b)
    (x : Fin (((iota i).obj a).val j)) :
    (((iota i).map f).coord j x).val =
      (f.coord j (Fin.cast (fimAddBasis_val_ne h a) x)).val := by
  dsimp [iota]; simp only [h, dite_false]; rfl

/-- The morphism `ϖ_i : n ⟶ n + e_i` in `FIM m`, equal to `id` on `j ≠ i` and `Fin.succEmb` on
coordinate `i`. -/
@[expose] def varpi (i : Fin m) (n : FIM m) : n ⟶ (iota i).obj n :=
  ⟨fun j ↦ if h : j = i then
      fimEmbCast (congrArg n.val h) (by simp [iota, fimAddBasis, h]) (Fin.succEmb (n.val i))
    else fimEmbCast rfl (by simp [iota, fimAddBasis, h]) (Function.Embedding.refl _)⟩
theorem varpi_coord_self_val (i : Fin m) (n : FIM m) (x : Fin (n.val i)) :
    ((varpi i n).coord i x).val = x.val + 1 := by dsimp [varpi]; simp only [dite_true]; rfl
theorem varpi_coord_ne_val {i j : Fin m} (h : j ≠ i) (n : FIM m) (x : Fin (n.val j)) :
    ((varpi i n).coord j x).val = x.val := by dsimp [varpi]; simp only [h, dite_false]; rfl
/-- Naturality of `ϖ_i`: `f ≫ ϖ_i(b) = ϖ_i(a) ≫ ι_i(f)`. -/
theorem varpi_naturality (i : Fin m) {a b : FIM m} (f : a ⟶ b) :
    f ≫ varpi i b = varpi i a ≫ (iota i).map f := FIM.hom_ext fun j x ↦ Fin.ext <| by
  by_cases h : j = i
  · subst h; simp only [FIM.comp_coord, Function.Embedding.trans_apply]
    rw [varpi_coord_self_val, iota_map_coord_self_val]
    have hcast : Fin.cast (fimAddBasis_val_self j a) ((varpi j a).coord j x) = x.succ :=
      Fin.ext (varpi_coord_self_val j a x)
    rw [hcast, embLiftZero_succ, Fin.val_succ]
  · simp only [FIM.comp_coord, Function.Embedding.trans_apply]
    rw [varpi_coord_ne_val h, iota_map_coord_ne_val h]
    exact congrArg (fun y ↦ (f.coord j y).val) (Fin.ext (varpi_coord_ne_val h a x).symm)
/-- The natural transformation `ϖ_i : 𝟭 (FIM m) ⟶ ι_i`. -/
@[expose] def varpiNat (i : Fin m) : 𝟭 (FIM m) ⟶ iota i :=
  ⟨varpi i, fun _ _ f ↦ varpi_naturality i f⟩
@[simp] theorem varpiNat_app (i : Fin m) (n : FIM m) : (varpiNat i).app n = varpi i n := rfl
/-- The `i`-th shift functor `\Sigma_i` given by pullback along `ι_i`. -/
@[expose] def shiftFunctor (i : Fin m) : CMod k (FIM m) ⥤ CMod k (FIM m) :=
  (Functor.whiskeringLeft (FIM m) (FIM m) (ModuleCat.{u} k)).obj (iota i)
instance instAdditiveShiftFunctor (i : Fin m) : (shiftFunctor (k := k) i).Additive :=
  inferInstanceAs ((Functor.whiskeringLeft _ _ _).obj (iota i)).Additive
instance instPreservesFiniteLimitsShiftFunctor (i : Fin m) :
    PreservesFiniteLimits (shiftFunctor (k := k) i) :=
  inferInstanceAs (PreservesFiniteLimits ((Functor.whiskeringLeft _ _ _).obj (iota i)))
instance instPreservesFiniteColimitsShiftFunctor (i : Fin m) :
    PreservesFiniteColimits (shiftFunctor (k := k) i) :=
  inferInstanceAs (PreservesFiniteColimits ((Functor.whiskeringLeft _ _ _).obj (iota i)))
instance instPreservesHomologyShiftFunctor (i : Fin m) :
    (shiftFunctor (k := k) i).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _
theorem shiftFunctor_obj_obj (i : Fin m) (V : CMod k (FIM m)) (n : FIM m) :
    ((shiftFunctor i).obj V).obj n = V.obj (fimAddBasis i n) := rfl
theorem shiftFunctor_obj_map (i : Fin m) (V : CMod k (FIM m)) {a b : FIM m} (f : a ⟶ b) :
    ((shiftFunctor i).obj V).map f = V.map ((iota i).map f) := rfl
theorem shiftFunctor_map_app (i : Fin m) {U V : CMod k (FIM m)} (η : U ⟶ V) (n : FIM m) :
    ((shiftFunctor i).map η).app n = η.app ((iota i).obj n) := rfl
/-- Degree bound for shift: if `0 ≤ d` and `fimDeg W ≤ d`, then `fimDeg (Σ_i W) ≤ d - 1`. -/
theorem fimDeg_shiftFunctor_le (i : Fin m) (W : CMod k (FIM m)) {d : ℤ} (hd : 0 ≤ d)
    (hW : fimDeg W ≤ (d : WithTop ℤ)) :
    fimDeg ((shiftFunctor i).obj W) ≤ ((d - 1 : ℤ) : WithTop ℤ) := by
  rw [fimDeg_le_coe_iff _ (by omega)]; intro n hn; rw [fimDeg_le_coe_iff W (by omega)] at hW
  exact hW (fimAddBasis i n) (by rw [fimWeight_fimAddBasis]; omega)
theorem isZero_shiftFunctor_of_isZero (i : Fin m) {W : CMod k (FIM m)} (hW : IsZero W) :
    IsZero ((shiftFunctor i).obj W) := (shiftFunctor i).map_isZero hW
/-- The natural transformation `ε_i : 𝟭 ⟶ Σ_i` induced by `ϖ_i`. -/
@[expose] def shiftNat (i : Fin m) : 𝟭 (CMod k (FIM m)) ⟶ shiftFunctor (k := k) i :=
  (Functor.whiskeringLeft (FIM m) (FIM m) (ModuleCat.{u} k)).map (varpiNat i)
theorem shiftNat_app_app (i : Fin m) (V : CMod k (FIM m)) (n : FIM m) :
    ((shiftNat i).app V).app n = V.map (varpi i n) := rfl
theorem shiftNat_naturality (i : Fin m) {U V : CMod k (FIM m)} (f : U ⟶ V) :
    f ≫ (shiftNat (k := k) i).app V = (shiftNat i).app U ≫ (shiftFunctor i).map f :=
  (shiftNat i).naturality f

/-- The kernel functor `K_i` of `ε_i : 𝟭 ⟶ Σ_i`. -/
@[expose] def kerShift (i : Fin m) : CMod k (FIM m) ⥤ CMod k (FIM m) where
  obj V := kernel ((shiftNat (k := k) i).app V)
  map {U V} f := kernel.map ((shiftNat (k := k) i).app U) ((shiftNat (k := k) i).app V)
    f ((shiftFunctor (k := k) i).map f) ((shiftNat (k := k) i).naturality f).symm
  map_id _ := by rw [← cancel_mono (kernel.ι _)]; simp
  map_comp _ _ := by rw [← cancel_mono (kernel.ι _)]; simp
/-- Canonical inclusion `K_i V ⟶ V`. -/
@[expose] def kerShiftι (i : Fin m) (V : CMod k (FIM m)) : (kerShift i).obj V ⟶ V :=
  kernel.ι ((shiftNat i).app V)
instance instMonoKerShiftι (i : Fin m) (V : CMod k (FIM m)) : Mono (kerShiftι i V) :=
  inferInstanceAs (Mono (kernel.ι ((shiftNat i).app V)))
theorem kerShiftι_naturality (i : Fin m) {U V : CMod k (FIM m)} (f : U ⟶ V) :
    (kerShift i).map f ≫ kerShiftι i V = kerShiftι i U ≫ f := kernel.lift_ι _ _ _
/-- The cokernel functor `D_i` of `ε_i : 𝟭 ⟶ Σ_i`. -/
@[expose] def cokerShift (i : Fin m) : CMod k (FIM m) ⥤ CMod k (FIM m) where
  obj V := cokernel ((shiftNat (k := k) i).app V)
  map {U V} f := cokernel.map ((shiftNat (k := k) i).app U) ((shiftNat (k := k) i).app V)
    f ((shiftFunctor (k := k) i).map f) ((shiftNat (k := k) i).naturality f).symm
  map_id _ := by rw [← cancel_epi (cokernel.π _)]; simp
  map_comp _ _ := by rw [← cancel_epi (cokernel.π _)]; simp
/-- Canonical projection `Σ_i V ⟶ D_i V`. -/
@[expose] def cokerShiftπ (i : Fin m) (V : CMod k (FIM m)) :
    (shiftFunctor i).obj V ⟶ (cokerShift i).obj V := cokernel.π ((shiftNat i).app V)
instance instEpiCokerShiftπ (i : Fin m) (V : CMod k (FIM m)) : Epi (cokerShiftπ i V) :=
  inferInstanceAs (Epi (cokernel.π ((shiftNat i).app V)))
@[reassoc] theorem cokerShiftπ_naturality (i : Fin m) {U V : CMod k (FIM m)} (f : U ⟶ V) :
    (shiftFunctor i).map f ≫ cokerShiftπ i V = cokerShiftπ i U ≫ (cokerShift i).map f :=
  (cokernel.π_desc _ _ _).symm
instance instAdditiveKerShift (i : Fin m) : (kerShift (k := k) i).Additive where
  map_add {_ V f g} := by
    rw [← cancel_mono (kerShiftι i V)]
    simp [Preadditive.add_comp, Preadditive.comp_add, kerShiftι_naturality]
instance instAdditiveCokerShift (i : Fin m) : (cokerShift (k := k) i).Additive where
  map_add {U _ f g} := by
    rw [← cancel_epi (cokerShiftπ i U)]
    simp [Preadditive.add_comp, Preadditive.comp_add, ← cokerShiftπ_naturality]
@[reassoc] theorem shiftNat_comp_cokerShiftπ (i : Fin m) (V : CMod k (FIM m)) :
    (shiftNat (k := k) i).app V ≫ cokerShiftπ i V = 0 := cokernel.condition _
/-- `cokerShift i` preserves all colimits of shape `J` whenever `CMod k (FIM m)` has them. -/
theorem preservesColimit_cokerShift (i : Fin m) {J : Type*} [Category* J] (F : J ⥤ CMod k (FIM m))
    [HasColimit F] [PreservesColimit F (shiftFunctor i)] :
    PreservesColimit F (cokerShift (k := k) i) := by
  refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F) ?_
  let hShift := isColimitOfPreserves (shiftFunctor i) (colimit.isColimit F)
  let mkCoc (t : Cocone (F ⋙ cokerShift i)) : Cocone (F ⋙ shiftFunctor i) :=
    ⟨t.pt, ⟨fun j ↦ cokerShiftπ i (F.obj j) ≫ t.ι.app j, fun {j₁ j₂} g ↦ by
      dsimp; rw [Category.comp_id, cokerShiftπ_naturality_assoc]; exact congrArg (_ ≫ ·) (t.w g)⟩⟩
  have hdesc (t : Cocone (F ⋙ cokerShift i)) :
      (shiftNat i).app (colimit F) ≫ hShift.desc (mkCoc t) = 0 := colimit.hom_ext fun j ↦ by
    rw [comp_zero, ← Category.assoc, shiftNat_naturality i (colimit.ι F j), Category.assoc]
    change (shiftNat i).app (F.obj j) ≫
        ((shiftFunctor i).mapCocone (colimit.cocone F)).ι.app j ≫ hShift.desc (mkCoc t) = 0
    rw [hShift.fac (mkCoc t) j, ← Category.assoc, shiftNat_comp_cokerShiftπ, zero_comp]
  let desc (t : Cocone (F ⋙ cokerShift i)) :
      ((cokerShift i).mapCocone (colimit.cocone F)).pt ⟶ t.pt :=
    cokernel.desc ((shiftNat i).app (colimit F)) (hShift.desc (mkCoc t)) (hdesc t)
  have hπ (t : Cocone (F ⋙ cokerShift i)) :
      cokerShiftπ i (colimit F) ≫ desc t = hShift.desc (mkCoc t) := cokernel.π_desc _ _ _
  exact ⟨desc, fun t j ↦ by
      rw [← cancel_epi (cokerShiftπ i (F.obj j))]
      change cokerShiftπ i (F.obj j) ≫ (cokerShift i).map (colimit.ι F j) ≫ desc t = _
      rw [← cokerShiftπ_naturality_assoc, hπ t]; exact hShift.fac (mkCoc t) j,
    fun t f hf ↦ by
      rw [← cancel_epi (cokerShiftπ i (colimit F)), hπ t]
      refine hShift.hom_ext fun j ↦ ?_
      change (shiftFunctor i).map (colimit.ι F j) ≫ cokerShiftπ i (colimit F) ≫ f = _
      rw [cokerShiftπ_naturality_assoc, hShift.fac (mkCoc t) j]
      exact congrArg (cokerShiftπ i (F.obj j) ≫ ·) (hf j)⟩
instance instPreservesFiniteColimitsCokerShift (i : Fin m) :
    PreservesFiniteColimits (cokerShift (k := k) i) :=
  ⟨fun _ _ _ ↦ ⟨fun {F} ↦ preservesColimit_cokerShift i F⟩⟩
theorem preservesColimitsOfShape_cokerShift (i : Fin m) (J : Type*) [Category* J]
    [HasColimitsOfShape J (CMod k (FIM m))]
    [PreservesColimitsOfShape J (shiftFunctor (k := k) i)] :
    PreservesColimitsOfShape J (cokerShift (k := k) i) :=
  ⟨fun {F} ↦ preservesColimit_cokerShift i F⟩

/-- Vanishing property of `K_i V`: if `n_i < r_i` and `f : n ⟶ r`, then `f_*(v) = 0` for
`v ∈ (K_i V)_n`. -/
theorem kerShift_map_eq_zero_of_lt (i : Fin m) (V : CMod k (FIM m)) {n r : FIM m} (f : n ⟶ r)
    (hlt : n.val i < r.val i) (v : ((kerShift i).obj V).obj n) :
    (((kerShift i).obj V).map f).hom v = 0 := by
  apply (ModuleCat.mono_iff_injective _).1
    ((NatTrans.mono_iff_mono_app (kerShiftι i V)).1 inferInstance r)
  rw [map_zero]
  have hnat := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((kerShiftι i V).naturality f)) v
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat; rw [hnat]
  have hker : (V.map (varpi i n)).hom (((kerShiftι i V).app n).hom v) = 0 := by
    have hc := congrArg (fun η : (kerShift i).obj V ⟶ (shiftFunctor i).obj V ↦ (η.app n).hom v)
      (kernel.condition ((shiftNat i).app V))
    rw [NatTrans.comp_app, NatTrans.app_zero] at hc; exact hc
  have hns : ¬ Function.Surjective (f.coord i) := fun hsurj ↦ by
    have : r.val i ≤ n.val i := by simpa using Fintype.card_le_of_surjective (f.coord i) hsurj
    omega
  obtain ⟨y, hy⟩ : ∃ y : Fin (r.val i), ∀ x : Fin (n.val i), f.coord i x ≠ y := by
    simpa [Function.Surjective] using hns
  let g_i : Fin (n.val i + 1) ↪ Fin (r.val i) := ⟨Fin.cases y (f.coord i), fun a b h ↦ by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · rfl
    · exact (hy b' (by simpa using h.symm)).elim
    · exact (hy a' (by simpa using h)).elim
    · exact congrArg Fin.succ ((f.coord i).injective (by simpa using h))⟩
  let g : (iota i).obj n ⟶ r := ⟨fun j ↦ if h : j = i then
      fimEmbCast (by simp [iota, fimAddBasis, h]) (congrArg r.val h.symm) g_i
    else fimEmbCast (by simp [iota, fimAddBasis, h]) rfl (f.coord j)⟩
  have hfac : varpi i n ≫ g = f := FIM.hom_ext fun j x ↦ Fin.ext <| by
    by_cases h : j = i
    · subst h
      simp only [FIM.comp_coord, Function.Embedding.trans_apply, g, dite_true, fimEmbCast_val]
      have hcast : ∀ heq : ((iota j).obj n).val j = n.val j + 1,
          Fin.cast heq ((varpi j n).coord j x) = x.succ :=
        fun _ ↦ Fin.ext (varpi_coord_self_val j n x)
      exact congrArg (fun u : Fin (n.val j + 1) ↦ (g_i u).val) (hcast _)
    · simp only [FIM.comp_coord, Function.Embedding.trans_apply, g, dite_false, h, fimEmbCast_val]
      exact congrArg (fun u ↦ (f.coord j u).val) (Fin.ext (varpi_coord_ne_val h n x))
  rw [← hfac, V.map_comp]; simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hker, map_zero]

scoped instance instHasFiniteBiproductsCMod : HasFiniteBiproducts (CMod k (FIM m)) :=
  CategoryTheory.Abelian.hasFiniteBiproducts
/-- The total shift functor `\mathbf{\Sigma} V = \bigoplus_i \Sigma_i V`. -/
@[expose] def totalShift : CMod k (FIM m) ⥤ CMod k (FIM m) :=
  ⟨fun V ↦ ⨁ fun i : Fin m ↦ (shiftFunctor (k := k) i).obj V,
   fun f ↦ biproduct.map fun i : Fin m ↦ (shiftFunctor i).map f,
   fun _ ↦ biproduct.hom_ext _ _ fun _ ↦ by simp, fun _ _ ↦ biproduct.hom_ext _ _ fun _ ↦ by simp⟩
/-- The total kernel functor `\mathbf{K} V = \bigoplus_i K_i V`. -/
@[expose] def totalKer : CMod k (FIM m) ⥤ CMod k (FIM m) :=
  ⟨fun V ↦ ⨁ fun i : Fin m ↦ (kerShift (k := k) i).obj V,
   fun f ↦ biproduct.map fun i : Fin m ↦ (kerShift i).map f,
   fun _ ↦ biproduct.hom_ext _ _ fun _ ↦ by simp, fun _ _ ↦ biproduct.hom_ext _ _ fun _ ↦ by simp⟩
/-- The total cokernel functor `\mathbf{D} V = \bigoplus_i D_i V`. -/
@[expose] def totalCoker : CMod k (FIM m) ⥤ CMod k (FIM m) :=
  ⟨fun V ↦ ⨁ fun i : Fin m ↦ (cokerShift (k := k) i).obj V,
   fun f ↦ biproduct.map fun i : Fin m ↦ (cokerShift i).map f,
   fun _ ↦ biproduct.hom_ext _ _ fun _ ↦ by simp, fun _ _ ↦ biproduct.hom_ext _ _ fun _ ↦ by simp⟩
@[simp] theorem totalShift_obj (V : CMod k (FIM m)) :
    (totalShift (k := k) (m := m)).obj V = ⨁ fun i : Fin m ↦ (shiftFunctor (k := k) i).obj V := rfl
@[simp] theorem totalShift_map {U V : CMod k (FIM m)} (f : U ⟶ V) :
    (totalShift (k := k) (m := m)).map f =
      biproduct.map fun i : Fin m ↦ (shiftFunctor (k := k) i).map f := rfl
@[simp] theorem totalKer_obj (V : CMod k (FIM m)) :
    (totalKer (k := k) (m := m)).obj V = ⨁ fun i : Fin m ↦ (kerShift (k := k) i).obj V := rfl
@[simp] theorem totalKer_map {U V : CMod k (FIM m)} (f : U ⟶ V) :
    (totalKer (k := k) (m := m)).map f =
      biproduct.map fun i : Fin m ↦ (kerShift (k := k) i).map f := rfl
@[simp] theorem totalCoker_obj (V : CMod k (FIM m)) :
    (totalCoker (k := k) (m := m)).obj V = ⨁ fun i : Fin m ↦ (cokerShift (k := k) i).obj V := rfl
@[simp] theorem totalCoker_map {U V : CMod k (FIM m)} (f : U ⟶ V) :
    (totalCoker (k := k) (m := m)).map f =
      biproduct.map fun i : Fin m ↦ (cokerShift (k := k) i).map f := rfl
private theorem biproduct_map_functor_add (F : Fin m → CMod k (FIM m) ⥤ CMod k (FIM m))
    [∀ i, (F i).Additive] {U V : CMod k (FIM m)} (f g : U ⟶ V) :
    biproduct.map (fun i ↦ (F i).map (f + g)) =
      biproduct.map (fun i ↦ (F i).map f) + biproduct.map (fun i ↦ (F i).map g) :=
  biproduct.hom_ext _ _ fun i ↦ by
    rw [biproduct.map_π, Preadditive.add_comp, biproduct.map_π, biproduct.map_π,
      Functor.map_add, Preadditive.comp_add]
instance instAdditiveTotalShift : (totalShift (k := k) (m := m)).Additive :=
  ⟨fun {_ _ f g} ↦ biproduct_map_functor_add (fun i ↦ shiftFunctor i) f g⟩
instance instAdditiveTotalKer : (totalKer (k := k) (m := m)).Additive :=
  ⟨fun {_ _ f g} ↦ biproduct_map_functor_add (fun i ↦ kerShift i) f g⟩
instance instAdditiveTotalCoker : (totalCoker (k := k) (m := m)).Additive :=
  ⟨fun {_ _ f g} ↦ biproduct_map_functor_add (fun i ↦ cokerShift i) f g⟩
private theorem biproduct_map_exact (S : ShortComplex (CMod k (FIM m)))
    (F : Fin m → CMod k (FIM m) ⥤ CMod k (FIM m)) [∀ i, (F i).Additive]
    (hEx : ∀ i, (S.map (F i)).Exact)
    (hz : (biproduct.map fun i ↦ (F i).map S.f) ≫ (biproduct.map fun i ↦ (F i).map S.g) = 0 :=
      biproduct.hom_ext _ _ fun i ↦ by
        simp only [Category.assoc, biproduct.map_π, zero_comp]
        rw [← Category.assoc, biproduct.map_π, Category.assoc, ← (F i).map_comp, S.zero,
          (F i).map_zero, comp_zero]) :
    (ShortComplex.mk (biproduct.map fun i ↦ (F i).map S.f)
      (biproduct.map fun i ↦ (F i).map S.g) hz).Exact := by
  let S' := ShortComplex.mk (biproduct.map fun i ↦ (F i).map S.f)
    (biproduct.map fun i ↦ (F i).map S.g) hz
  rw [ShortComplex.exact_iff_isZero_homology]; refine isZero_cMod_of_forall fun n ↦ ?_
  let ev := (evaluation (FIM m) (ModuleCat.{u} k)).obj n
  suffices hpt : (S'.map ev).Exact from
    ((ShortComplex.exact_iff_isZero_homology _).1 hpt).of_iso (S'.mapHomologyIso ev).symm
  rw [ShortComplex.moduleCat_exact_iff]; intro x hx; change (S'.g.app n).hom x = 0 at hx
  have hx_i : ∀ i : Fin m,
      (((F i).map S.g).app n).hom (((biproduct.π (fun j ↦ (F j).obj S.X₂) i).app n).hom x) = 0 :=
    fun i ↦ by
      have hc := DFunLike.congr_fun (congrArg (fun η : _ ⟶ _ ↦ (η.app n).hom)
        (biproduct.map_π (fun j ↦ (F j).map S.g) i)) x
      change ((biproduct.π (fun j ↦ (F j).obj S.X₃) i).app n).hom ((S'.g.app n).hom x) = _ at hc
      rw [hx, map_zero] at hc; exact hc.symm
  classical
  choose u hu using fun i ↦ (ShortComplex.moduleCat_exact_iff _).1 ((hEx i).map ev) _ (hx_i i)
  refine ⟨∑ i : Fin m, ((biproduct.ι (fun j ↦ (F j).obj S.X₁) i).app n).hom (u i), ?_⟩
  have hsum_id : ∑ i : Fin m, ((biproduct.ι (fun j ↦ (F j).obj S.X₂) i).app n).hom
      (((biproduct.π (fun j ↦ (F j).obj S.X₂) i).app n).hom x) = x := by
    have hid := congrArg (fun η : _ ⟶ _ ↦ (η.app n).hom x)
      (biproduct.total (f := fun j ↦ (F j).obj S.X₂))
    simp only [NatTrans.app_sum, NatTrans.comp_app, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.hom_id,
      LinearMap.id_apply] at hid; exact hid
  change ((biproduct.map fun i ↦ (F i).map S.f).app n).hom _ = x
  rw [map_sum]; conv_rhs => rw [← hsum_id]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := DFunLike.congr_fun (congrArg (fun η : _ ⟶ _ ↦ (η.app n).hom)
    (biproduct.ι_map (fun j ↦ (F j).map S.f) i)) (u i)
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  exact hc.trans (congrArg ((biproduct.ι (fun j ↦ (F j).obj S.X₂) i).app n).hom (hu i))
instance instPreservesFiniteLimitsTotalShift :
    PreservesFiniteLimits (totalShift (k := k) (m := m)) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]; intro S hS
  have hex_i : ∀ i, (S.map (shiftFunctor i)).ShortExact := fun i ↦ hS.map_of_exact (shiftFunctor i)
  have : ∀ i, Mono ((shiftFunctor (k := k) i).map S.f) := fun i ↦ (hex_i i).mono_f
  exact ⟨biproduct_map_exact S (fun i ↦ shiftFunctor i) fun i ↦ (hex_i i).exact,
    biproduct.map_mono fun i ↦ (shiftFunctor (k := k) i).map S.f⟩
instance instPreservesFiniteColimitsTotalShift :
    PreservesFiniteColimits (totalShift (k := k) (m := m)) := by
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]; intro S hS
  have hex_i : ∀ i, (S.map (shiftFunctor i)).ShortExact := fun i ↦ hS.map_of_exact (shiftFunctor i)
  have : ∀ i, Epi ((shiftFunctor (k := k) i).map S.g) := fun i ↦ (hex_i i).epi_g
  exact ⟨biproduct_map_exact S (fun i ↦ shiftFunctor i) fun i ↦ (hex_i i).exact,
    biproduct.map_epi fun i ↦ (shiftFunctor (k := k) i).map S.g⟩
instance instPreservesHomologyTotalShift : (totalShift (k := k) (m := m)).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _
instance instPreservesFiniteColimitsTotalCoker :
    PreservesFiniteColimits (totalCoker (k := k) (m := m)) := by
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]; intro S hS
  have hrex_i : ∀ i, (S.map (cokerShift i)).Exact ∧ Epi ((cokerShift i).map S.g) := fun i ↦
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (cokerShift i)).1
      (instPreservesFiniteColimitsCokerShift i) S hS
  have : ∀ i, Epi ((cokerShift (k := k) i).map S.g) := fun i ↦ (hrex_i i).2
  exact ⟨biproduct_map_exact S (fun i ↦ cokerShift i) fun i ↦ (hrex_i i).1,
    biproduct.map_epi fun i ↦ (cokerShift (k := k) i).map S.g⟩

/-! ### Li–Yu Lemma 2.3: Action of `Σ_i`, `K_i`, `D_i` on Principal Projectives and Free Modules -/

private def finEmbInsert {a b : ℕ} (p : Fin (a + 1)) (g : Fin a ↪ Fin b) :
    Fin (a + 1) ↪ Fin (b + 1) :=
  ⟨p.insertNth (α := fun _ ↦ Fin (b + 1)) 0 (fun s ↦ (g s).succ), fun t₁ t₂ ht ↦ by
    rcases Fin.eq_self_or_eq_succAbove p t₁ with h1 | ⟨s₁, h1⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove p t₂ with h2 | ⟨s₂, h2⟩
    · exact h1.trans h2.symm
    · rw [h1, h2, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at ht
      exact absurd ht (Fin.succ_ne_zero _).symm
    · rw [h1, h2, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at ht
      exact absurd ht (Fin.succ_ne_zero _)
    · rw [h1, h2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at ht
      rw [h1, h2, g.injective (Fin.succ_injective _ ht)]⟩
private theorem finEmbInsert_self {a b : ℕ} (p : Fin (a + 1)) (g : Fin a ↪ Fin b) :
    finEmbInsert p g p = 0 :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin (b + 1)) p 0 (fun s ↦ (g s).succ)
private theorem finEmbInsert_succAbove {a b : ℕ} (p : Fin (a + 1)) (g : Fin a ↪ Fin b) (s : Fin a) :
    finEmbInsert p g (p.succAbove s) = (g s).succ :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (b + 1)) p 0 (fun s' ↦ (g s').succ) s
private def finEmbSuccEquiv (a b : ℕ) :
    (Fin (a + 1) ↪ Fin (b + 1)) ≃ (Fin (a + 1) ↪ Fin b) ⊕ (Fin (a + 1) × (Fin a ↪ Fin b)) := by
  classical
  refine ⟨fun f ↦
      if h : ∃ p : Fin (a + 1), f p = 0 then
        let p := Classical.choose h
        Sum.inr (p, ⟨fun s ↦ (f (p.succAbove s)).pred fun h0 ↦
            p.succAbove_ne s (f.injective (h0.trans (Classical.choose_spec h).symm)),
          fun s₁ s₂ hs ↦ Fin.succAbove_right_injective <| f.injective <| by
            have := congrArg Fin.succ hs; rwa [Fin.succ_pred, Fin.succ_pred] at this⟩)
      else Sum.inl ⟨fun t ↦ (f t).pred fun h0 ↦ h ⟨t, h0⟩, fun t₁ t₂ ht ↦ f.injective <| by
        have := congrArg Fin.succ ht; rwa [Fin.succ_pred, Fin.succ_pred] at this⟩,
    fun | Sum.inl g => g.trans (Fin.succEmb b) | Sum.inr (p, g) => finEmbInsert p g,
    fun f ↦ by
      dsimp only; split_ifs with h
      · set p := Classical.choose h; refine Function.Embedding.ext fun t ↦ ?_
        rcases Fin.eq_self_or_eq_succAbove p t with ht | ⟨s, ht⟩
        · rw [ht]; exact (finEmbInsert_self p _).trans (Classical.choose_spec h).symm
        · rw [ht, finEmbInsert_succAbove]
          exact Fin.succ_pred (f (p.succAbove s)) fun h0 ↦
            p.succAbove_ne s (f.injective (h0.trans (Classical.choose_spec h).symm))
      · exact Function.Embedding.ext fun t ↦ Fin.succ_pred (f t) fun h0 ↦ h ⟨t, h0⟩,
    fun
      | Sum.inl g => by
        dsimp only; split_ifs with h
        · obtain ⟨p, hp⟩ := h; exact absurd hp (Fin.succ_ne_zero _)
        · exact congrArg Sum.inl (Function.Embedding.ext fun t ↦ by simp)
      | Sum.inr (p, g) => by
        dsimp only; split_ifs with hex
        · have hp : Classical.choose hex = p := by
            have hspec := Classical.choose_spec hex
            rcases Fin.eq_self_or_eq_succAbove p (Classical.choose hex) with hq | ⟨s, hq⟩
            · exact hq
            · rw [hq, finEmbInsert_succAbove] at hspec; exact absurd hspec (Fin.succ_ne_zero _)
          refine congrArg Sum.inr (Prod.ext hp (Function.Embedding.ext fun s ↦
            Fin.succ_injective _ ?_))
          simp only [Function.Embedding.coeFn_mk, Fin.succ_pred, hp, finEmbInsert_succAbove]
        · exact (hex ⟨p, finEmbInsert_self p g⟩).elim⟩
private def finEmbShiftEquiv : ∀ (a b : ℕ),
    (Fin a ↪ Fin (b + 1)) ≃ (Fin a ↪ Fin b) ⊕ (Fin a × (Fin (a - 1) ↪ Fin b))
  | 0, _ => ⟨fun _ ↦ Sum.inl ⟨Fin.elim0, fun x ↦ x.elim0⟩, fun _ ↦ ⟨Fin.elim0, fun x ↦ x.elim0⟩,
      fun _ ↦ Function.Embedding.ext fun x ↦ x.elim0,
      fun | Sum.inl _ => congrArg Sum.inl (Function.Embedding.ext fun x ↦ x.elim0)
          | Sum.inr (p, _) => p.elim0⟩
  | a + 1, b => finEmbSuccEquiv a b
private theorem finEmbShiftEquiv_symm_inl (a b : ℕ) (g : Fin a ↪ Fin b) :
    (finEmbShiftEquiv a b).symm (Sum.inl g) = g.trans (Fin.succEmb b) := by
  cases a with | zero => exact Function.Embedding.ext fun x ↦ x.elim0 | succ _ => rfl
private theorem finEmbShiftEquiv_symm_inr_trans {a b c : ℕ} (p : Fin a)
    (g : Fin (a - 1) ↪ Fin b) (h : Fin b ↪ Fin c) :
    ((finEmbShiftEquiv a b).symm (Sum.inr (p, g))).trans (embLiftZero h) =
      (finEmbShiftEquiv a c).symm (Sum.inr (p, g.trans h)) := by
  cases a with
  | zero => exact p.elim0
  | succ _ =>
    refine Function.Embedding.ext fun t ↦ ?_
    rcases Fin.eq_self_or_eq_succAbove p t with ht | ⟨s, ht⟩ <;>
      simp [ht, finEmbShiftEquiv, finEmbSuccEquiv, finEmbInsert_self, finEmbInsert_succAbove]
private theorem iota_obj_val_self (i : Fin m) (x : FIM m) :
    ((iota i).obj x).val i = x.val i + 1 := fimAddBasis_val_self i x
private def homShiftEquiv (i : Fin m) (n x : FIM m) :
    (n ⟶ (iota i).obj x) ≃ (n ⟶ x) ⊕ (Fin (n.val i) × (fimSubBasis i n ⟶ x)) where
  toFun f :=
    match finEmbShiftEquiv (n.val i) (x.val i)
        (fimEmbCast rfl (iota_obj_val_self i x) (f.coord i)) with
    | Sum.inl g_i => Sum.inl ⟨fun j ↦
        if hj : j = i then fimEmbCast (congrArg n.val hj) (congrArg x.val hj.symm) g_i
        else fimEmbCast rfl (fimAddBasis_val_ne hj x) (f.coord j)⟩
    | Sum.inr (a, g_i) => Sum.inr (a, ⟨fun j ↦
        if hj : j = i then fimEmbCast (by simp [fimSubBasis, hj]) (congrArg x.val hj.symm) g_i
        else fimEmbCast (fimSubBasis_val_ne hj n) (fimAddBasis_val_ne hj x) (f.coord j)⟩)
  invFun
    | Sum.inl g => g ≫ varpi i x
    | Sum.inr (a, g) => ⟨fun j ↦
        if hj : j = i then
          fimEmbCast (congrArg n.val hj) (by rw [hj]; exact (iota_obj_val_self i x).symm)
            ((finEmbShiftEquiv (n.val i) (x.val i)).symm
              (Sum.inr (a, fimEmbCast (fimSubBasis_val_self i n).symm rfl (g.coord i))))
        else fimEmbCast (fimSubBasis_val_ne hj n).symm (fimAddBasis_val_ne hj x).symm (g.coord j)⟩
  left_inv f := by
    dsimp only; set fi := fimEmbCast rfl (iota_obj_val_self i x) (f.coord i)
    cases hEq : finEmbShiftEquiv (n.val i) (x.val i) fi with
    | inl g_i =>
      have hfi : g_i.trans (Fin.succEmb (x.val i)) = fi := by
        rw [← finEmbShiftEquiv_symm_inl, ← hEq, (finEmbShiftEquiv _ _).symm_apply_apply]
      refine FIM.hom_ext fun j t ↦ Fin.ext ?_
      by_cases hj : j = i
      · subst hj; simp only [FIM.comp_coord, Function.Embedding.trans_apply]
        rw [varpi_coord_self_val]; exact congrArg (fun e : Fin (n.val j) ↪ _ ↦ (e t).val) hfi
      · simp only [FIM.comp_coord, Function.Embedding.trans_apply]
        rw [varpi_coord_ne_val hj]; simp only [hj, dite_false]; rfl
    | inr p =>
      rcases p with ⟨a, g_i⟩
      have hfi : (finEmbShiftEquiv (n.val i) (x.val i)).symm (Sum.inr (a, g_i)) = fi := by
        rw [← hEq, (finEmbShiftEquiv _ _).symm_apply_apply]
      refine FIM.hom_ext fun j t ↦ Fin.ext ?_
      by_cases hj : j = i
      · subst hj; simp only [dite_true, fimEmbCast_val]
        rw [fimEmbCast_fimEmbCast, fimEmbCast_rfl]
        exact congrArg (fun e : Fin (n.val j) ↪ _ ↦ (e t).val) hfi
      · simp only [hj, dite_false]; rfl
  right_inv
    | Sum.inl g => by
      dsimp only
      have hfi : fimEmbCast rfl (iota_obj_val_self i x) ((g ≫ varpi i x).coord i) =
          (finEmbShiftEquiv (n.val i) (x.val i)).symm (Sum.inl (g.coord i)) := by
        rw [finEmbShiftEquiv_symm_inl]
        exact Function.Embedding.ext fun t ↦ Fin.ext (varpi_coord_self_val i x (g.coord i t))
      simp only [hfi, (finEmbShiftEquiv _ _).apply_symm_apply]
      refine congrArg Sum.inl (FIM.hom_ext fun j t ↦ Fin.ext ?_)
      by_cases hj : j = i
      · subst hj; simp
      · simp only [hj, dite_false, FIM.comp_coord]; exact varpi_coord_ne_val hj x (g.coord j t)
    | Sum.inr (a, g) => by
      dsimp only; set g_i := fimEmbCast (fimSubBasis_val_self i n).symm rfl (g.coord i)
      simp only [dite_true]
      rw [fimEmbCast_fimEmbCast, fimEmbCast_rfl, (finEmbShiftEquiv _ _).apply_symm_apply]
      refine congrArg Sum.inr (Prod.ext rfl (FIM.hom_ext fun j t ↦ Fin.ext ?_))
      by_cases hj : j = i
      · subst hj; simp [g_i]
      · simp [hj]
private theorem homShiftEquiv_symm_inr_comp (i : Fin m) (n x y : FIM m) (a : Fin (n.val i))
    (g : fimSubBasis i n ⟶ x) (h : x ⟶ y) :
    (homShiftEquiv i n x).symm (Sum.inr (a, g)) ≫ (iota i).map h =
      (homShiftEquiv i n y).symm (Sum.inr (a, g ≫ h)) := FIM.hom_ext fun j t ↦ Fin.ext <| by
  by_cases hj : j = i
  · subst hj
    simp only [FIM.comp_coord, Function.Embedding.trans_apply]; rw [iota_map_coord_self_val]
    set g_j := fimEmbCast (fimSubBasis_val_self j n).symm rfl (g.coord j)
    have hcast : Fin.cast (fimAddBasis_val_self j x)
        (((homShiftEquiv j n x).symm (Sum.inr (a, g))).coord j t) =
        (finEmbShiftEquiv (n.val j) (x.val j)).symm (Sum.inr (a, g_j)) t :=
      Fin.ext (by simp only [homShiftEquiv, Equiv.coe_fn_symm_mk, dite_true, g_j]; rfl)
    have hgj : g_j.trans (h.coord j) =
        fimEmbCast (fimSubBasis_val_self j n).symm rfl ((g ≫ h).coord j) :=
      Function.Embedding.ext fun _ ↦ Fin.ext rfl
    have hrhs : (((homShiftEquiv j n y).symm (Sum.inr (a, g ≫ h))).coord j t).val =
        ((finEmbShiftEquiv (n.val j) (y.val j)).symm
          (Sum.inr (a, g_j.trans (h.coord j))) t).val := by
      rw [hgj]; simp only [homShiftEquiv, Equiv.coe_fn_symm_mk, dite_true, fimEmbCast_val]; rfl
    rw [hcast, hrhs]
    exact congrArg (fun e : Fin (n.val j) ↪ _ ↦ (e t).val)
      (finEmbShiftEquiv_symm_inr_trans a g_j (h.coord j))
  · simp only [FIM.comp_coord, Function.Embedding.trans_apply]; rw [iota_map_coord_ne_val hj]
    simp only [homShiftEquiv, Equiv.coe_fn_symm_mk, dite_false, hj]
    exact congrArg (fun u ↦ (h.coord j u).val) (Fin.ext rfl)
private def shiftPrincipalProjInr (i : Fin m) (n : FIM m) (a : Fin (n.val i)) :
    principalProj (k := k) (fimSubBasis i n) ⟶ (shiftFunctor (k := k) i).obj (principalProj n) :=
  (principalProjHomEquiv (fimSubBasis i n) _).symm
    (Finsupp.single ((homShiftEquiv i n (fimSubBasis i n)).symm (Sum.inr (a, 𝟙 _))) (1 : k))
private def shiftPrincipalProjInv (i : Fin m) (n : FIM m) :
    principalProj (k := k) n ⊞
      (∐ fun _ : Fin (n.val i) ↦ principalProj (k := k) (fimSubBasis i n)) ⟶
      (shiftFunctor (k := k) i).obj (principalProj (k := k) n) :=
  biprod.desc ((shiftNat i).app (principalProj (k := k) n)) (Sigma.desc (shiftPrincipalProjInr i n))
private instance instIsIsoShiftPrincipalProjInv (i : Fin m) (n : FIM m) :
    IsIso (shiftPrincipalProjInv (k := k) i n) := by
  let S : CMod k (FIM m) := ∐ fun _ : Fin (n.val i) ↦ principalProj (k := k) (fimSubBasis i n)
  let invMap := shiftPrincipalProjInv (k := k) i n
  suffices ∀ x : FIM m, IsIso (invMap.app x) from NatIso.isIso_of_isIso_app invMap
  intro x
  let ιS (a : Fin (n.val i)) : principalProj (k := k) (fimSubBasis i n) ⟶ S :=
    Sigma.ι (fun _ : Fin (n.val i) ↦ principalProj (k := k) (fimSubBasis i n)) a
  let bInl : principalProj (k := k) n ⟶ principalProj (k := k) n ⊞ S := biprod.inl
  let bInr : S ⟶ principalProj (k := k) n ⊞ S := biprod.inr
  let bFst : principalProj (k := k) n ⊞ S ⟶ principalProj (k := k) n := biprod.fst
  let bSnd : principalProj (k := k) n ⊞ S ⟶ S := biprod.snd
  let g_inv_lin : ((n ⟶ (iota i).obj x) →₀ k) →ₗ[k] ↑((principalProj (k := k) n ⊞ S).obj x) :=
    Finsupp.linearCombination k fun f : n ⟶ (iota i).obj x ↦
      match homShiftEquiv i n x f with
      | Sum.inl g => (bInl.app x).hom (Finsupp.single g (1 : k))
      | Sum.inr (a, g) => ((ιS a ≫ bInr).app x).hom (Finsupp.single g (1 : k))
  let g_inv : ((shiftFunctor (k := k) i).obj (principalProj (k := k) n)).obj x ⟶
      (principalProj (k := k) n ⊞ S).obj x := ModuleCat.ofHom g_inv_lin
  have h_inl : ∀ g : n ⟶ x,
      (invMap.app x).hom ((bInl.app x).hom (Finsupp.single g (1 : k))) =
        Finsupp.single (g ≫ varpi i x) (1 : k) := fun g ↦
    (congrArg (fun η : principalProj (k := k) n ⟶ _ ↦ (η.app x).hom (Finsupp.single g (1 : k)))
      (biprod.inl_desc ((shiftNat i).app (principalProj (k := k) n))
        (Sigma.desc (shiftPrincipalProjInr i n)))).trans (principalProj_map_single _ _ _)
  have h_inr : ∀ (a : Fin (n.val i)) (g : fimSubBasis i n ⟶ x),
      (invMap.app x).hom (((ιS a ≫ bInr).app x).hom (Finsupp.single g (1 : k))) =
        Finsupp.single ((homShiftEquiv i n x).symm (Sum.inr (a, g))) (1 : k) := fun a g ↦ by
    have hcomp : ιS a ≫ bInr ≫ invMap = shiftPrincipalProjInr i n a := by
      simp [ιS, bInr, invMap, shiftPrincipalProjInv]
    have h := congrArg (fun η : principalProj (k := k) (fimSubBasis i n) ⟶ _ ↦
        (η.app x).hom (Finsupp.single g (1 : k))) hcomp
    have hp := principalProjHomEquiv_symm_app_single (fimSubBasis i n)
      ((shiftFunctor (k := k) i).obj (principalProj (k := k) n))
      (Finsupp.single ((homShiftEquiv i n (fimSubBasis i n)).symm (Sum.inr (a, 𝟙 _))) (1 : k))
      g (1 : k)
    have hmap : (((shiftFunctor (k := k) i).obj (principalProj (k := k) n)).map g).hom
        (Finsupp.single ((homShiftEquiv i n (fimSubBasis i n)).symm (Sum.inr (a, 𝟙 _))) (1 : k)) =
        Finsupp.single ((homShiftEquiv i n x).symm (Sum.inr (a, g))) (1 : k) := by
      change ((principalProj (k := k) n).map ((iota i).map g)).hom _ = _
      rw [principalProj_map_single, homShiftEquiv_symm_inr_comp, Category.id_comp]
    rw [one_smul, hmap] at hp; exact h.trans hp
  refine ⟨⟨g_inv, ?_, ?_⟩⟩
  · have h1 : bInl.app x ≫ invMap.app x ≫ g_inv = bInl.app x :=
      ModuleCat.hom_ext <| Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring <| by
        change g_inv_lin ((invMap.app x).hom ((bInl.app x).hom (Finsupp.single g 1))) = _
        rw [h_inl]; change g_inv_lin (Finsupp.single ((homShiftEquiv i n x).symm (Sum.inl g)) 1) = _
        simp only [g_inv_lin, Finsupp.linearCombination_single, one_smul,
          (homShiftEquiv i n x).apply_symm_apply]; rfl
    have h2 : bInr.app x ≫ invMap.app x ≫ g_inv = bInr.app x := by
      have hcol := isColimitCofanMkObjOfIsColimit ((evaluation (FIM m) (ModuleCat.{u} k)).obj x)
        (fun _ : Fin (n.val i) ↦ principalProj (k := k) (fimSubBasis i n))
        (Sigma.ι _) (coproductIsCoproduct _)
      refine Cofan.IsColimit.hom_ext hcol _ _ fun a ↦
        ModuleCat.hom_ext <| Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
      change g_inv_lin ((invMap.app x).hom (((ιS a ≫ bInr).app x).hom (Finsupp.single g 1))) = _
      rw [h_inr]; simp only [g_inv_lin, Finsupp.linearCombination_single, one_smul,
        (homShiftEquiv i n x).apply_symm_apply]; rfl
    have htot := congrArg (fun η : principalProj (k := k) n ⊞ S ⟶ _ ↦ η.app x)
      (biprod.total : bFst ≫ bInl + bSnd ≫ bInr = 𝟙 _)
    simp only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app] at htot
    rw [← Category.id_comp (invMap.app x ≫ g_inv), ← htot, Preadditive.add_comp,
      Category.assoc, Category.assoc, h1, h2, htot]
  · refine ModuleCat.hom_ext <| Finsupp.lhom_ext' fun f ↦ LinearMap.ext_ring ?_
    change (invMap.app x).hom (g_inv_lin (Finsupp.single f 1)) = Finsupp.single f 1
    simp only [g_inv_lin, Finsupp.linearCombination_single, one_smul]
    cases hEq : homShiftEquiv i n x f with
    | inl g =>
      have hf : g ≫ varpi i x = f := by
        have := (homShiftEquiv i n x).symm_apply_apply f; rwa [hEq] at this
      exact (h_inl g).trans (congrArg (Finsupp.single · 1) hf)
    | inr p =>
      rcases p with ⟨a, g⟩
      have hf : (homShiftEquiv i n x).symm (Sum.inr (a, g)) = f := by
        have := (homShiftEquiv i n x).symm_apply_apply f; rwa [hEq] at this
      exact (h_inr a g).trans (congrArg (Finsupp.single · 1) hf)

/-- Splitting of shifted principal projectives:
`Σ_i M(n) ≅ M(n) ⊞ ∐_{Fin (n_i)} M(n - e_i)`. -/
def shiftFunctor_principalProj_iso (i : Fin m) (n : FIM m) :
    (shiftFunctor (k := k) i).obj (principalProj (k := k) n) ≅
      principalProj (k := k) n ⊞
        ∐ fun _ : Fin (n.val i) ↦ principalProj (k := k) (fimSubBasis i n) :=
  (asIso (shiftPrincipalProjInv (k := k) i n)).symm
@[reassoc] theorem shiftNat_comp_shiftFunctor_principalProj_iso_hom (i : Fin m) (n : FIM m) :
    (shiftNat (k := k) i).app (principalProj (k := k) n) ≫
      (shiftFunctor_principalProj_iso i n).hom = biprod.inl := by
  rw [shiftFunctor_principalProj_iso, Iso.symm_hom, Iso.comp_inv_eq, asIso_hom]
  simp [shiftPrincipalProjInv]
/-- The shift natural transformation `ε_i` is a monomorphism on principal projectives. -/
instance instMonoShiftNatPrincipalProj (i : Fin m) (n : FIM m) :
    Mono ((shiftNat (k := k) i).app (principalProj (k := k) n)) :=
  (SplitMono.mk ((shiftFunctor_principalProj_iso i n).hom ≫ biprod.fst) (by
    rw [← Category.assoc, shiftNat_comp_shiftFunctor_principalProj_iso_hom, biprod.inl_fst])).mono
/-- The shift kernel `K_i` vanishes on principal projectives `M(n)`. -/
theorem isZero_kerShift_principalProj (i : Fin m) (n : FIM m) :
    IsZero ((kerShift (k := k) i).obj (principalProj (k := k) n)) :=
  IsZero.of_iso (Limits.isZero_zero (CMod k (FIM m)))
    (kernel.ofMono ((shiftNat (k := k) i).app (principalProj (k := k) n)))
/-- Isomorphism `D_i M(n) ≅ ∐_{Fin (n_i)} M(n - e_i)` for principal projectives. -/
def cokerShift_principalProj_iso (i : Fin m) (n : FIM m) :
    (cokerShift (k := k) i).obj (principalProj (k := k) n) ≅
      ∐ fun _ : Fin (n.val i) ↦ principalProj (k := k) (fimSubBasis i n) := by
  let S := ∐ fun _ : Fin (n.val i) ↦ principalProj (k := k) (fimSubBasis i n)
  exact cokernel.mapIso ((shiftNat (k := k) i).app (principalProj (k := k) n))
      (biprod.inl : principalProj (k := k) n ⟶ principalProj (k := k) n ⊞ S)
      (Iso.refl _) (shiftFunctor_principalProj_iso i n) (by
        rw [Iso.refl_hom, Category.id_comp, shiftNat_comp_shiftFunctor_principalProj_iso_hom]
        rfl) ≪≫
    colimit.isoColimitCocone ⟨_,
      (ShortComplex.Splitting.ofHasBinaryBiproduct (principalProj (k := k) n) S).gIsCokernel⟩
/-- For `|n| ≤ d` with `0 ≤ d`, `D_i M(n)` is free generated in degree `≤ d - 1`. -/
theorem isFreeInDegLE_cokerShift_principalProj (i : Fin m) (n : FIM m) {d : ℤ} (hd : 0 ≤ d)
    (hn : (fimWeight n : ℤ) ≤ d) :
    IsFreeInDegLE ((cokerShift (k := k) i).obj (principalProj (k := k) n)) (d - 1) := by
  by_cases h0 : n.val i = 0
  · refine IsFreeInDegLE.of_isZero (IsZero.of_iso ?_ (cokerShift_principalProj_iso i n)) (by omega)
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ fun a ↦ (by have := a.isLt; omega : False).elim
  · have hwt : (fimWeight (fimSubBasis i n) : ℤ) ≤ d - 1 := by
      have := fimWeight_fimSubBasis (Nat.one_le_iff_ne_zero.2 h0); omega
    exact IsFreeInDegLE.of_iso_sigma (k := k) (by omega) (fun _ : Fin (n.val i) ↦ fimSubBasis i n)
      (fun _ ↦ hwt) (cokerShift_principalProj_iso i n)
/-- `D_i` sends free modules generated in degree `≤ d` (`0 ≤ d`) to free modules in `≤ d - 1`. -/
theorem isFreeInDegLE_cokerShift_of_isFreeInDegLE (i : Fin m) {P : CMod k (FIM m)} {d : ℤ}
    (hd : 0 ≤ d) (hP : IsFreeInDegLE P d) :
    IsFreeInDegLE ((cokerShift (k := k) i).obj P) (d - 1) := by
  obtain ⟨_, J, w, hw, ⟨e⟩⟩ := hP
  have : PreservesColimitsOfShape (Discrete J) (shiftFunctor (k := k) i) := by
    unfold shiftFunctor; infer_instance
  have : PreservesColimitsOfShape (Discrete J) (cokerShift (k := k) i) :=
    preservesColimitsOfShape_cokerShift i (Discrete J)
  exact IsFreeInDegLE.of_iso ((cokerShift i).mapIso e ≪≫ PreservesCoproduct.iso _ _).symm <|
    IsFreeInDegLE.sigma (by omega) _ fun j ↦
      isFreeInDegLE_cokerShift_principalProj i (w j) hd (hw j)
/-- `\mathbf{D}` sends free modules in degree `≤ d` (`0 ≤ d`) to free modules in `≤ d - 1`. -/
theorem isFreeInDegLE_totalCoker_of_isFreeInDegLE {P : CMod k (FIM m)} {d : ℤ} (hd : 0 ≤ d)
    (hP : IsFreeInDegLE P d) : IsFreeInDegLE (totalCoker.obj P) (d - 1) :=
  IsFreeInDegLE.biproduct (by omega) _ fun i ↦ isFreeInDegLE_cokerShift_of_isFreeInDegLE i hd hP
private theorem exists_retract_sigma_principalProj (P : CMod k (FIM m)) [Projective P] :
    ∃ (I : Type u) (w : I → FIM m),
      Nonempty (Retract P (∐ fun j : I ↦ principalProj (k := k) (w j))) := by
  let I : Type u := Σ W : { W : FIM m // True }, P.obj W.1
  let π : (∐ fun p : I ↦ principalProj (k := k) p.1.1) ⟶ P :=
    Sigma.desc fun p ↦ (principalProjHomEquiv p.1.1 P).symm p.2
  have : Epi π := (NatTrans.epi_iff_epi_app _).2 fun X ↦
    (ModuleCat.epi_iff_surjective _).2 (surj_freeCover_app (P := fun _ ↦ True) P X trivial)
  exact ⟨I, fun p ↦ p.1.1, ⟨⟨Projective.factorThru (𝟙 P) π, π, Projective.factorThru_comp _ _⟩⟩⟩
/-- `K_i(P) = 0` for every projective `FIM m`-module `P`. -/
theorem isZero_kerShift_of_projective (i : Fin m) (P : CMod k (FIM m)) [Projective P] :
    IsZero ((kerShift (k := k) i).obj P) := by
  obtain ⟨I, w, ⟨hR⟩⟩ := exists_retract_sigma_principalProj P
  let F : I → CMod k (FIM m) := fun j ↦ principalProj (k := k) (w j)
  have : PreservesColimitsOfShape (Discrete I) (shiftFunctor (k := k) i) := by
    unfold shiftFunctor; infer_instance
  let ret : (shiftFunctor i).obj (∐ F) ⟶ ∐ F :=
    (PreservesCoproduct.iso (shiftFunctor i) F).hom ≫
      Sigma.desc fun j ↦ (shiftFunctor_principalProj_iso i (w j)).hom ≫ biprod.fst ≫ Sigma.ι F j
  have hret : (shiftNat i).app (∐ F) ≫ ret = 𝟙 (∐ F) := Sigma.hom_ext _ _ fun j ↦ by
    rw [Category.comp_id, ← Category.assoc, shiftNat_naturality i (Sigma.ι F j), Category.assoc]
    have hcomp : (shiftFunctor i).map (Sigma.ι F j) ≫
        (PreservesCoproduct.iso (shiftFunctor i) F).hom =
        Sigma.ι (fun j' ↦ (shiftFunctor i).obj (F j')) j := by
      rw [← Iso.eq_comp_inv]; simp [PreservesCoproduct.inv_hom]
    rw [← Category.assoc ((shiftFunctor i).map _), hcomp, Sigma.ι_comp_desc, ← Category.assoc,
      show (shiftNat i).app (F j) ≫ (shiftFunctor_principalProj_iso i (w j)).hom = biprod.inl from
        shiftNat_comp_shiftFunctor_principalProj_iso_hom i (w j),
      ← Category.assoc, biprod.inl_fst, Category.id_comp]
  have : Mono ((shiftNat (k := k) i).app (∐ F)) := (SplitMono.mk ret hret).mono
  have hzeroF : IsZero ((kerShift (k := k) i).obj (∐ F)) :=
    IsZero.of_iso (Limits.isZero_zero (CMod k (FIM m)))
      (kernel.ofMono ((shiftNat (k := k) i).app (∐ F)))
  rw [IsZero.iff_id_eq_zero, ← (kerShift i).map_id P, ← hR.retract, Functor.map_comp,
    hzeroF.eq_of_src ((kerShift i).map hR.r) 0, comp_zero]
/-- `K_i(P) = 0` for every free `FIM m`-module `P`. -/
theorem isZero_kerShift_of_isFreeCMod (i : Fin m) {P : CMod k (FIM m)} (hP : IsFreeCMod P) :
    IsZero ((kerShift (k := k) i).obj P) := by
  have : Projective P := hP.projective; exact isZero_kerShift_of_projective i P
theorem mono_shiftNat_of_projective (i : Fin m) (P : CMod k (FIM m)) [Projective P] :
    Mono ((shiftNat (k := k) i).app P) :=
  Preadditive.mono_of_isZero_kernel _ (isZero_kerShift_of_projective i P)
/-- `D_i(P)` is projective for every projective `FIM m`-module `P`. -/
instance instProjectiveCokerShiftOfProjective (i : Fin m) (P : CMod k (FIM m)) [Projective P] :
    Projective ((cokerShift (k := k) i).obj P) := by
  obtain ⟨I, w, ⟨hR⟩⟩ := exists_retract_sigma_principalProj P
  have : PreservesColimitsOfShape (Discrete I) (shiftFunctor (k := k) i) := by
    unfold shiftFunctor; infer_instance
  have : PreservesColimitsOfShape (Discrete I) (cokerShift (k := k) i) :=
    preservesColimitsOfShape_cokerShift i (Discrete I)
  have : ∀ j : I, Projective ((cokerShift i).obj (principalProj (k := k) (w j))) := fun j ↦
    Projective.of_iso (cokerShift_principalProj_iso i (w j)).symm
      (projective_sigma fun _ : Fin ((w j).val i) ↦ principalProj (k := k) (fimSubBasis i (w j)))
  have : Projective ((cokerShift i).obj (∐ fun j : I ↦ principalProj (k := k) (w j))) :=
    Projective.of_iso (PreservesCoproduct.iso (cokerShift i) _).symm (projective_sigma _)
  let r := hR.map (cokerShift i)
  exact ⟨fun f e _ ↦ ⟨r.i ≫ Projective.factorThru (r.r ≫ f) e, by
    rw [Category.assoc, Projective.factorThru_comp, r.retract_assoc]⟩⟩

/-! ### Lemma 3.2 (`degS`) and Lemma 3.3 (`degD`) -/
/-- For any `FIM m`-module `V`, `deg V ≤ 1 + deg (\mathbf{Σ} V)`. -/
theorem fimDeg_le_one_add_totalShift (V : CMod k (FIM m)) :
    fimDeg V ≤ (1 : WithTop ℤ) + fimDeg (totalShift.obj V) := by
  cases h : fimDeg (totalShift.obj V) with
  | top => simp
  | coe c =>
    have hc : -1 ≤ c := WithTop.coe_le_coe.1 (h ▸ neg_one_le_fimDeg (totalShift.obj V))
    change fimDeg V ≤ ((1 + c : ℤ) : WithTop ℤ); rw [fimDeg_le_coe_iff V (by omega)]
    intro n hn
    have ⟨i, hi⟩ : ∃ i : Fin m, 1 ≤ n.val i := by
      by_contra hall; push Not at hall
      have : fimWeight n = 0 := Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
      omega
    have hTotZero : IsZero ((totalShift.obj V).obj (fimSubBasis i n)) :=
      (fimDeg_le_coe_iff (totalShift.obj V) hc).1 (le_of_eq h) (fimSubBasis i n)
        (by have := fimWeight_fimSubBasis hi; omega)
    have hmono : Mono ((biproduct.ι (fun j : Fin m ↦ (shiftFunctor j).obj V) i).app
        (fimSubBasis i n)) := (NatTrans.mono_iff_mono_app _).1 inferInstance _
    have : Subsingleton ((⨁ fun j : Fin m ↦ (shiftFunctor j).obj V).obj (fimSubBasis i n)) :=
      ModuleCat.subsingleton_of_isZero hTotZero
    have : Subsingleton (V.obj (fimAddBasis i (fimSubBasis i n))) :=
      ((ModuleCat.mono_iff_injective _).1 hmono).subsingleton
    have hshift_zero : IsZero (V.obj (fimAddBasis i (fimSubBasis i n))) :=
      ModuleCat.isZero_of_subsingleton _
    rwa [fimAddBasis_fimSubBasis hi] at hshift_zero
private theorem isPresentedInDegLE_map_sharp (G : CMod k (FIM m) ⥤ CMod k (FIM m))
    [G.Additive] [PreservesFiniteColimits G]
    (hFree : ∀ {P : CMod k (FIM m)} {c : ℤ}, 0 ≤ c → IsFreeInDegLE P c →
      IsFreeInDegLE (G.obj P) (c - 1))
    {V : CMod k (FIM m)} {d r : ℤ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hV : IsPresentedInDegLE V d r) :
    IsPresentedInDegLE (G.obj V) (d - 1) (r - 1) := by
  obtain ⟨S, rfl, hS, hP, hU⟩ := hV
  have hrex :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi G).1 inferInstance S hS
  have : Epi (G.map S.g) := hrex.2
  obtain ⟨Q, hQ, q, _⟩ := (isGeneratedInDegLE_iff_exists_free_epi S.X₁ r).1 hU
  let g' := G.map S.g; let S' := ShortComplex.mk (kernel.ι g') g' (kernel.condition g')
  have : Epi (kernel.lift g' (G.map S.f) (S.map G).zero) :=
    (ShortComplex.exact_iff_epi_kernel_lift (S := S.map G)).1 hrex.1
  have hKer : IsGeneratedInDegLE S'.X₁ (r - 1) := by
    rw [IsGeneratedInDegLE, homDeg_zero_eq]
    let φ := (cHomologyZero (k := k) (C := FIM m)).map
      (G.map q ≫ kernel.lift g' (G.map S.f) (S.map G).zero)
    have : Epi φ := inferInstance
    exact le_trans (fimDeg_le_of_epi φ)
      (by rw [← homDeg_zero_eq]; exact (hFree hr hQ).homDeg_zero_le)
  exact ⟨S', rfl, TauCeti.kernelSequence_shortExact g', hFree hd hP, hKer⟩
private theorem isPresentedInDegLE_map (G : CMod k (FIM m) ⥤ CMod k (FIM m))
    [G.Additive] [PreservesFiniteColimits G]
    (hFree : ∀ {P : CMod k (FIM m)} {c : ℤ}, 0 ≤ c → IsFreeInDegLE P c →
      IsFreeInDegLE (G.obj P) (c - 1))
    {V : CMod k (FIM m)} {d r : ℤ} (hd : 0 ≤ d) (hr : -1 ≤ r) (hV : IsPresentedInDegLE V d r) :
    IsPresentedInDegLE (G.obj V) (d - 1) r := by
  by_cases hr0 : 0 ≤ r
  · exact (isPresentedInDegLE_map_sharp G hFree hd hr0 hV).mono le_rfl (by omega)
  · have hr_eq : r = -1 := by omega
    subst hr_eq; obtain ⟨S, rfl, hS, hP, hU⟩ := hV
    have : IsIso S.g :=
      (ShortComplex.ShortExact.isIso_g_iff hS).2 ((homDeg_zero_le_neg_one_iff S.X₁).1 hU)
    have : IsIso (G.map S.g) := inferInstance; let g' := G.map S.g
    exact ⟨ShortComplex.mk (kernel.ι g') g' (kernel.condition g'), rfl,
      TauCeti.kernelSequence_shortExact g', hFree hd hP, (homDeg_zero_le_neg_one_iff _).2
        (IsZero.of_iso (Limits.isZero_zero (CMod k (FIM m))) (kernel.ofMono g'))⟩

/-- Presentation bound for `D_i V`: `(d, r) ↦ (d - 1, r - 1)` for `0 ≤ d`, `0 ≤ r`. -/
theorem isPresentedInDegLE_cokerShift_sharp (i : Fin m) {V : CMod k (FIM m)} {d r : ℤ}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hV : IsPresentedInDegLE V d r) :
    IsPresentedInDegLE ((cokerShift (k := k) i).obj V) (d - 1) (r - 1) :=
  isPresentedInDegLE_map_sharp (cokerShift i)
    (fun hc hP ↦ isFreeInDegLE_cokerShift_of_isFreeInDegLE i hc hP) hd hr hV
/-- Presentation bound for `D_i V`: `(d, r) ↦ (d - 1, r)` for `0 ≤ d`, `-1 ≤ r`. -/
theorem isPresentedInDegLE_cokerShift (i : Fin m) {V : CMod k (FIM m)} {d r : ℤ}
    (hd : 0 ≤ d) (hr : -1 ≤ r) (hV : IsPresentedInDegLE V d r) :
    IsPresentedInDegLE ((cokerShift (k := k) i).obj V) (d - 1) r :=
  isPresentedInDegLE_map (cokerShift i)
    (fun hc hP ↦ isFreeInDegLE_cokerShift_of_isFreeInDegLE i hc hP) hd hr hV
/-- Presentation bound for `\mathbf{D} V`: `(d, r) ↦ (d - 1, r - 1)` for `0 ≤ d`, `0 ≤ r`. -/
theorem isPresentedInDegLE_totalCoker_sharp {V : CMod k (FIM m)} {d r : ℤ}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hV : IsPresentedInDegLE V d r) :
    IsPresentedInDegLE (totalCoker.obj V) (d - 1) (r - 1) :=
  isPresentedInDegLE_map_sharp totalCoker isFreeInDegLE_totalCoker_of_isFreeInDegLE hd hr hV
/-- Presentation bound for `\mathbf{D} V`: `(d, r) ↦ (d - 1, r)` for `0 ≤ d`, `-1 ≤ r`. -/
theorem isPresentedInDegLE_totalCoker {V : CMod k (FIM m)} {d r : ℤ}
    (hd : 0 ≤ d) (hr : -1 ≤ r) (hV : IsPresentedInDegLE V d r) :
    IsPresentedInDegLE (totalCoker.obj V) (d - 1) r :=
  isPresentedInDegLE_map totalCoker isFreeInDegLE_totalCoker_of_isFreeInDegLE hd hr hV

end ShiftFunctors

end Papers.arxiv_2407_20428

end
