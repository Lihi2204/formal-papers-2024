module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v3), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10553.SingleSetIteratedSym

/-!
# Truncation Functors for Single-Set Cubical Categories

This module formalizes helper laws for `SingleSetCubNCat`, subtype restriction for single-set
categories, and the truncation functors $U^n_m : \SinCat{n} \to \SinCat{m}$ and
$U_m : \SinCat{\omega} \to \SinCat{m}$ from Malbos, Massacrier, and Struth (`arXiv:2401.10553v3`,
Section 2.2).

## Main declarations

- `restrictSingleSetCat`: subtype restriction of a `SingleSetCat` preserving `face` and `comp`.
- `SingleSetCubNCat.face_comm`, `face_comp`, `isFixedAbove_face`, `isFixedAbove_comp`,
  `isFixedAbove_sym`, `isFixedAbove_invSym`
- `SingleSetCubNCat.truncNCat`: truncation functor $U^N_M : \SinCat{N} \to \SinCat{M}$ ($M \le N$).
- `SingleSetCubOmegaCat.truncOmegaCat`: truncation functor $U_M : \SinCat{\omega} \to \SinCat{M}$.

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v3`, Section 2.2 `\label{SS:SingleSetCubicalCategories}`, Truncations).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u

namespace SingleSetCubNCat

variable {N : ℕ} {S : Type u} (C : SingleSetCubNCat N S)

lemma isFixed_iff_face (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (α : Bool) (x : S) :
    C.IsFixed i hi hiN x ↔ C.face i hi hiN α x = x :=
  (C.cat i hi hiN).isId_iff_face α x

lemma isFixed_face_self (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (α : Bool) (x : S) :
    C.IsFixed i hi hiN (C.face i hi hiN α x) :=
  (C.cat i hi hiN).isId_face α x

lemma face_comm {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N) (hij : i ≠ j)
    (α β : Bool) (x : S) :
    C.face i hi hiN α (C.face j hj hjN β x) = C.face j hj hjN β (C.face i hi hiN α x) :=
  C.face_comm' hi hiN hj hjN hij α β x

lemma isFixed_face_ne {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N)
    (hij : i ≠ j) (α : Bool) {x : S} (hx : C.IsFixed i hi hiN x) :
    C.IsFixed i hi hiN (C.face j hj hjN α x) := by
  rw [isFixed_iff, C.face_comm hi hiN hj hjN hij false α, (C.isFixed_iff i hi hiN x).mp hx]

lemma isFixedAbove_face {m i : ℕ} (hm : m ≤ N) (hi : 1 ≤ i) (hiM : i ≤ m) (α : Bool) {x : S}
    (hx : C.IsFixedAbove m x) : C.IsFixedAbove m (C.face i hi (hiM.trans hm) α x) :=
  fun k hk hk1 hkN ↦ C.isFixed_face_ne hk1 hkN hi (hiM.trans hm) (by omega) α (hx k hk hk1 hkN)

lemma face_comp {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N) (hij : i ≠ j)
    (α : Bool) {x y : S} (h : C.Composable j hj hjN x y)
    (h' : C.Composable j hj hjN (C.face i hi hiN α x) (C.face i hi hiN α y) := by
      rw [C.composable_iff, C.face_comm hj hjN hi hiN hij.symm true α,
        C.face_comm hj hjN hi hiN hij.symm false α]
      exact congrArg (C.face i hi hiN α) ((C.composable_iff j hj hjN x y).mp h)) :
    C.face i hi hiN α (C.comp j hj hjN x y h) =
      C.comp j hj hjN (C.face i hi hiN α x) (C.face i hi hiN α y) h' :=
  C.face_comp' hi hiN hj hjN hij α h h'

lemma isFixed_comp {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N) {x y : S}
    (hx : C.IsFixed i hi hiN x) (hy : C.IsFixed i hi hiN y) (h : C.Composable j hj hjN x y) :
    C.IsFixed i hi hiN (C.comp j hj hjN x y h) := by
  by_cases hij : i = j
  · subst hij
    obtain rfl : hi = hj := rfl
    obtain rfl : hiN = hjN := rfl
    change (C.cat i hi hiN).IsId ((C.cat i hi hiN).comp x y h)
    rw [(C.cat i hi hiN).comp_eq_of_isId_left hx h]
    exact hy
  · have h' : C.Composable j hj hjN (C.face i hi hiN false x) (C.face i hi hiN false y) := by
      rw [C.composable_iff, C.face_comm hj hjN hi hiN (Ne.symm hij) true false,
        C.face_comm hj hjN hi hiN (Ne.symm hij) false false]
      exact congrArg (C.face i hi hiN false) ((C.composable_iff j hj hjN x y).mp h)
    rw [isFixed_iff, C.face_comp hi hiN hj hjN hij false h h']
    exact (C.cat j hj hjN).comp_congr_cells hx hy h' h

lemma isFixedAbove_comp {m i : ℕ} (hm : m ≤ N) (hi : 1 ≤ i) (hiM : i ≤ m) {x y : S}
    (hx : C.IsFixedAbove m x) (hy : C.IsFixedAbove m y)
    (h : C.Composable i hi (hiM.trans hm) x y) :
    C.IsFixedAbove m (C.comp i hi (hiM.trans hm) x y h) :=
  fun k hk hk1 hkN ↦ C.isFixed_comp hk1 hkN hi (hiM.trans hm) (hx k hk hk1 hkN) (hy k hk hk1 hkN) h

lemma face_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j + 1 ≤ N)
    (hij1 : i ≠ j) (hij2 : i ≠ j + 1) (α : Bool) {x : S}
    (hx : C.IsFixed j hj (by omega) x) :
    C.face i hi hiN α (C.sym j hj hjN x) = C.sym j hj hjN (C.face i hi hiN α x) :=
  C.face_sym_ne' hi hiN hj hjN hij1 hij2 α hx

lemma isFixed_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j + 1 ≤ N)
    (hij1 : i ≠ j) (hij2 : i ≠ j + 1) {x : S}
    (hxj : C.IsFixed j hj (by omega) x) (hxi : C.IsFixed i hi hiN x) :
    C.IsFixed i hi hiN (C.sym j hj hjN x) := by
  rw [isFixed_iff, C.face_sym_ne hi hiN hj hjN hij1 hij2 false hxj,
    (C.isFixed_iff i hi hiN x).mp hxi]

lemma isFixedAbove_sym {m i : ℕ} (hm : m ≤ N) (hi : 1 ≤ i) (hiM : i + 1 ≤ m) {x : S}
    (hx : C.IsFixedAbove m x) (hfix : C.IsFixed i hi (by omega) x) :
    C.IsFixedAbove m (C.sym i hi (by omega) x) :=
  fun k hk hk1 hkN ↦ C.isFixed_sym_ne hk1 hkN hi (by omega) (by omega) (by omega) hfix
    (hx k hk hk1 hkN)

lemma face_invSym_ne {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j + 1 ≤ N)
    (hij1 : i ≠ j) (hij2 : i ≠ j + 1) (α : Bool) {x : S}
    (hx : C.IsFixed (j + 1) (by omega) hjN x) :
    C.face i hi hiN α (C.invSym j hj hjN x) = C.invSym j hj hjN (C.face i hi hiN α x) := by
  have h1 : C.IsFixed j hj (by omega) (C.face i hi hiN α (C.invSym j hj hjN x)) :=
    C.isFixed_face_ne hj (by omega) hi hiN hij1.symm α (C.invSym_fixed' hj hjN hx)
  calc
    C.face i hi hiN α (C.invSym j hj hjN x)
        = C.invSym j hj hjN (C.sym j hj hjN (C.face i hi hiN α (C.invSym j hj hjN x))) :=
          (C.invSym_sym' hj hjN h1).symm
    _ = C.invSym j hj hjN (C.face i hi hiN α (C.sym j hj hjN (C.invSym j hj hjN x))) := by
          rw [C.face_sym_ne hi hiN hj hjN hij1 hij2 α (C.invSym_fixed' hj hjN hx)]
    _ = C.invSym j hj hjN (C.face i hi hiN α x) := by
          rw [C.sym_invSym' hj hjN hx]

lemma isFixedAbove_invSym {m i : ℕ} (hm : m ≤ N) (hi : 1 ≤ i) (hiM : i + 1 ≤ m) {x : S}
    (hx : C.IsFixedAbove m x) (hfix : C.IsFixed (i + 1) (by omega) (by omega) x) :
    C.IsFixedAbove m (C.invSym i hi (by omega) x) := by
  intro k hk hk1 hkN
  rw [isFixed_iff, C.face_invSym_ne hk1 hkN hi (by omega) (by omega) (by omega) false hfix,
    (C.isFixed_iff k hk1 hkN x).mp (hx k hk hk1 hkN)]

end SingleSetCubNCat

/-- Restricts a `SingleSetCat` to a subtype `{x : S // P x}` closed under `face` and `comp`. -/
noncomputable def restrictSingleSetCat {S : Type u} (C : SingleSetCat S) (P : S → Prop)
    (hface : ∀ α x, P x → P (C.face α x))
    (hcomp : ∀ x y (h : C.Composable x y), P x → P y → P (C.comp x y h)) :
    SingleSetCat {x : S // P x} :=
  SingleSetCat.ofPartial
    (fun α x ↦ ⟨C.face α x.1, hface α x.1 x.2⟩)
    (fun x y h ↦ ⟨C.comp x.1 y.1 ((C.composable_iff x.1 y.1).mpr (congrArg Subtype.val h)),
      hcomp x.1 y.1 _ x.2 y.2⟩)
    (fun α β x ↦ Subtype.ext (C.face_face α β x.1))
    (fun _ _ _ ↦ Subtype.ext (C.face_comp_left _))
    (fun _ _ _ ↦ Subtype.ext (C.face_comp_right _))
    (fun x ↦ Subtype.ext (C.src_comp x.1 _))
    (fun x ↦ Subtype.ext (C.comp_tgt x.1 _))
    (fun _ _ _ _ _ _ _ ↦ Subtype.ext (C.comp_assoc _ _ _ _))

lemma restrictSingleSetCat_face {S : Type u} (C : SingleSetCat S) (P : S → Prop)
    (hface : ∀ α x, P x → P (C.face α x))
    (hcomp : ∀ x y (h : C.Composable x y), P x → P y → P (C.comp x y h))
    (α : Bool) (x : {x : S // P x}) :
    ((restrictSingleSetCat C P hface hcomp).face α x).1 = C.face α x.1 :=
  rfl

lemma restrictSingleSetCat_composable {S : Type u} (C : SingleSetCat S) (P : S → Prop)
    (hface : ∀ α x, P x → P (C.face α x))
    (hcomp : ∀ x y (h : C.Composable x y), P x → P y → P (C.comp x y h))
    {x y : {x : S // P x}}
    (h : (restrictSingleSetCat C P hface hcomp).Composable x y) :
    C.Composable x.1 y.1 :=
  (C.composable_iff x.1 y.1).mpr
    (congrArg Subtype.val (((restrictSingleSetCat C P hface hcomp).composable_iff x y).mp h))

lemma restrictSingleSetCat_comp {S : Type u} (C : SingleSetCat S) (P : S → Prop)
    (hface : ∀ α x, P x → P (C.face α x))
    (hcomp : ∀ x y (h : C.Composable x y), P x → P y → P (C.comp x y h))
    {x y : {x : S // P x}}
    (h : (restrictSingleSetCat C P hface hcomp).Composable x y) :
    ((restrictSingleSetCat C P hface hcomp).comp x y h).1 =
      C.comp x.1 y.1 (restrictSingleSetCat_composable C P hface hcomp h) := by
  have heq := SingleSetCat.ofPartial_comp _ _ _ _ _ _ _ _ x y
    (((restrictSingleSetCat C P hface hcomp).composable_iff x y).mp h) h
  exact congrArg Subtype.val heq

lemma restrictSingleSetCat_interchange {S : Type u} (P : S → Prop)
    {Ci Cj : SingleSetCat S}
    (hfi : ∀ α x, P x → P (Ci.face α x))
    (hci : ∀ x y (h : Ci.Composable x y), P x → P y → P (Ci.comp x y h))
    (hfj : ∀ α x, P x → P (Cj.face α x))
    (hcj : ∀ x y (h : Cj.Composable x y), P x → P y → P (Cj.comp x y h))
    (hint : ∀ {w x y z : S} (hwx : Ci.Composable w x) (hyz : Ci.Composable y z)
      (hwy : Cj.Composable w y) (hxz : Cj.Composable x z)
      (hL : Cj.Composable (Ci.comp w x hwx) (Ci.comp y z hyz))
      (hR : Ci.Composable (Cj.comp w y hwy) (Cj.comp x z hxz)),
      Cj.comp (Ci.comp w x hwx) (Ci.comp y z hyz) hL =
        Ci.comp (Cj.comp w y hwy) (Cj.comp x z hxz) hR)
    {w x y z : {x : S // P x}}
    (hwx : (restrictSingleSetCat Ci P hfi hci).Composable w x)
    (hyz : (restrictSingleSetCat Ci P hfi hci).Composable y z)
    (hwy : (restrictSingleSetCat Cj P hfj hcj).Composable w y)
    (hxz : (restrictSingleSetCat Cj P hfj hcj).Composable x z)
    (hL : (restrictSingleSetCat Cj P hfj hcj).Composable
      ((restrictSingleSetCat Ci P hfi hci).comp w x hwx)
      ((restrictSingleSetCat Ci P hfi hci).comp y z hyz))
    (hR : (restrictSingleSetCat Ci P hfi hci).Composable
      ((restrictSingleSetCat Cj P hfj hcj).comp w y hwy)
      ((restrictSingleSetCat Cj P hfj hcj).comp x z hxz)) :
    (restrictSingleSetCat Cj P hfj hcj).comp
        ((restrictSingleSetCat Ci P hfi hci).comp w x hwx)
        ((restrictSingleSetCat Ci P hfi hci).comp y z hyz) hL =
      (restrictSingleSetCat Ci P hfi hci).comp
        ((restrictSingleSetCat Cj P hfj hcj).comp w y hwy)
        ((restrictSingleSetCat Cj P hfj hcj).comp x z hxz) hR := by
  have hwx' := restrictSingleSetCat_composable Ci P hfi hci hwx
  have hyz' := restrictSingleSetCat_composable Ci P hfi hci hyz
  have hwy' := restrictSingleSetCat_composable Cj P hfj hcj hwy
  have hxz' := restrictSingleSetCat_composable Cj P hfj hcj hxz
  have cwx := restrictSingleSetCat_comp Ci P hfi hci hwx
  have cyz := restrictSingleSetCat_comp Ci P hfi hci hyz
  have cwy := restrictSingleSetCat_comp Cj P hfj hcj hwy
  have cxz := restrictSingleSetCat_comp Cj P hfj hcj hxz
  have hL0 := restrictSingleSetCat_composable Cj P hfj hcj hL
  have hR0 := restrictSingleSetCat_composable Ci P hfi hci hR
  have hL' : Cj.Composable (Ci.comp w.1 x.1 hwx') (Ci.comp y.1 z.1 hyz') := by
    rw [Cj.composable_iff, ← cwx, ← cyz]
    exact (Cj.composable_iff _ _).mp hL0
  have hR' : Ci.Composable (Cj.comp w.1 y.1 hwy') (Cj.comp x.1 z.1 hxz') := by
    rw [Ci.composable_iff, ← cwy, ← cxz]
    exact (Ci.composable_iff _ _).mp hR0
  apply Subtype.ext
  calc
    ((restrictSingleSetCat Cj P hfj hcj).comp _ _ hL).1
        = Cj.comp ((restrictSingleSetCat Ci P hfi hci).comp w x hwx).1
            ((restrictSingleSetCat Ci P hfi hci).comp y z hyz).1 hL0 :=
          restrictSingleSetCat_comp Cj P hfj hcj hL
    _ = Cj.comp (Ci.comp w.1 x.1 hwx') (Ci.comp y.1 z.1 hyz') hL' :=
          Cj.comp_congr_cells cwx cyz hL0 hL'
    _ = Ci.comp (Cj.comp w.1 y.1 hwy') (Cj.comp x.1 z.1 hxz') hR' :=
          hint hwx' hyz' hwy' hxz' hL' hR'
    _ = Ci.comp ((restrictSingleSetCat Cj P hfj hcj).comp w y hwy).1
            ((restrictSingleSetCat Cj P hfj hcj).comp x z hxz).1 hR0 :=
          Ci.comp_congr_cells cwy.symm cxz.symm hR' hR0
    _ = ((restrictSingleSetCat Ci P hfi hci).comp _ _ hR).1 :=
          (restrictSingleSetCat_comp Ci P hfi hci hR).symm

namespace SingleSetCubNCat

/-- Symmetry map on the subtype `{x : S // C.IsFixedAbove M x}` for truncation. -/
noncomputable def truncSym {N : ℕ} {S : Type u} (C : SingleSetCubNCat N S)
    {M : ℕ} (hMN : M ≤ N) (i : ℕ) (hi : 1 ≤ i) (hiM : i + 1 ≤ M)
    (x : {x : S // C.IsFixedAbove M x}) : {x : S // C.IsFixedAbove M x} := by
  classical
  exact if h : C.IsFixed i hi (by omega) x.1 then
    ⟨C.sym i hi (by omega) x.1, C.isFixedAbove_sym hMN hi hiM x.2 h⟩ else x

/-- Reverse symmetry map on the subtype `{x : S // C.IsFixedAbove M x}` for truncation. -/
noncomputable def truncInvSym {N : ℕ} {S : Type u} (C : SingleSetCubNCat N S)
    {M : ℕ} (hMN : M ≤ N) (i : ℕ) (hi : 1 ≤ i) (hiM : i + 1 ≤ M)
    (x : {x : S // C.IsFixedAbove M x}) : {x : S // C.IsFixedAbove M x} := by
  classical
  exact if h : C.IsFixed (i + 1) (by omega) (by omega) x.1 then
    ⟨C.invSym i hi (by omega) x.1, C.isFixedAbove_invSym hMN hi hiM x.2 h⟩ else x

/-- Truncated single-set cubical $M$-category structure on `{x : S // C.IsFixedAbove M x}`. -/
noncomputable def truncStr {M N : ℕ} (hMN : M ≤ N) {S : Type u}
    (C : SingleSetCubNCat N S) : SingleSetCubNCat M {x : S // C.IsFixedAbove M x} where
  cat i hi hiM := restrictSingleSetCat (C.cat i hi (hiM.trans hMN))
    (C.IsFixedAbove M)
    (fun α _ hx ↦ C.isFixedAbove_face hMN hi hiM α hx)
    (fun _ _ h hx hy ↦ C.isFixedAbove_comp hMN hi hiM hx hy h)
  sym i hi hiM x := C.truncSym hMN i hi hiM x
  invSym i hi hiM x := C.truncInvSym hMN i hi hiM x
  face_comm' := @fun i j hi hiM hj hjM hij α β x ↦
    Subtype.ext (C.face_comm' hi (hiM.trans hMN) hj (hjM.trans hMN) hij α β x.1)
  face_comp' := @fun i j hi hiM hj hjM hij α x y h h' ↦ by
    apply Subtype.ext
    rw [restrictSingleSetCat_face, restrictSingleSetCat_comp, restrictSingleSetCat_comp]
    exact C.face_comp' hi (hiM.trans hMN) hj (hjM.trans hMN) hij α _ _
  interchange' := @fun i j hi hiM hj hjM hij w x y z hwx hyz hwy hxz hL hR ↦
    restrictSingleSetCat_interchange (C.IsFixedAbove M) _ _ _ _
      (C.interchange' hi (hiM.trans hMN) hj (hjM.trans hMN) hij) hwx hyz hwy hxz hL hR
  sym_fixed' := @fun i hi hiM x hx ↦ by
    classical
    have hfx : C.IsFixed i hi (by omega) x.1 := congrArg Subtype.val hx
    simp only [truncSym, hfx, ↓reduceDIte]
    exact Subtype.ext (C.sym_fixed' hi (by omega) hfx)
  invSym_fixed' := @fun i hi hiM x hx ↦ by
    classical
    have hfx : C.IsFixed (i + 1) (by omega) (by omega) x.1 := congrArg Subtype.val hx
    simp only [truncInvSym, hfx, ↓reduceDIte]
    exact Subtype.ext (C.invSym_fixed' hi (by omega) hfx)
  invSym_sym' := @fun i hi hiM x hx ↦ by
    classical
    have hfx : C.IsFixed i hi (by omega) x.1 := congrArg Subtype.val hx
    have hfx2 : C.IsFixed (i + 1) (by omega) (by omega) (C.sym i hi (by omega) x.1) :=
      C.sym_fixed' hi (by omega) hfx
    simp only [truncSym, truncInvSym, hfx, hfx2, ↓reduceDIte]
    exact Subtype.ext (C.invSym_sym' hi (by omega) hfx)
  sym_invSym' := @fun i hi hiM y hy ↦ by
    classical
    have hfy : C.IsFixed (i + 1) (by omega) (by omega) y.1 := congrArg Subtype.val hy
    have hfy2 : C.IsFixed i hi (by omega) (C.invSym i hi (by omega) y.1) :=
      C.invSym_fixed' hi (by omega) hfy
    simp only [truncSym, truncInvSym, hfy, hfy2, ↓reduceDIte]
    exact Subtype.ext (C.sym_invSym' hi (by omega) hfy)
  face_sym_eq' := @fun j hj hjM α x hx ↦ by
    classical
    have hfx : C.IsFixed j hj (by omega) x.1 := congrArg Subtype.val hx
    have hfx2 : C.IsFixed j hj (by omega)
        ((C.cat (j + 1) (by omega) (hjM.trans hMN)).face α x.1) :=
      C.isFixed_face_ne hj (by omega) (by omega) (hjM.trans hMN) (by omega) α hfx
    apply Subtype.ext
    simp only [truncSym, restrictSingleSetCat_face, hfx, hfx2, ↓reduceDIte]
    exact C.face_sym_eq' hj (by omega) α hfx
  face_sym_ne' := @fun i j hi hiM hj hjM hij1 hij2 α x hx ↦ by
    classical
    have hfx : C.IsFixed j hj (by omega) x.1 := congrArg Subtype.val hx
    have hfx2 : C.IsFixed j hj (by omega) ((C.cat i hi (hiM.trans hMN)).face α x.1) :=
      C.isFixed_face_ne hj (by omega) hi (hiM.trans hMN) hij1.symm α hfx
    apply Subtype.ext
    simp only [truncSym, restrictSingleSetCat_face, hfx, hfx2, ↓reduceDIte]
    exact C.face_sym_ne' hi (hiM.trans hMN) hj (by omega) hij1 hij2 α hfx
  sym_comp_succ' := @fun i hi hiM x y hx hy h h' ↦ by
    classical
    have hfx : C.IsFixed i hi (by omega) x.1 := congrArg Subtype.val hx
    have hfy : C.IsFixed i hi (by omega) y.1 := congrArg Subtype.val hy
    have hcomp : C.IsFixed i hi (by omega)
        ((restrictSingleSetCat (C.cat (i + 1) (by omega) (hiM.trans hMN)) _ _ _).comp
          x y h).1 := by
      rw [restrictSingleSetCat_comp]
      exact C.isFixed_comp hi (by omega) (by omega) (hiM.trans hMN) hfx hfy _
    apply Subtype.ext
    simp only [truncSym, hfx, hfy, hcomp, ↓reduceDIte]
    rw [restrictSingleSetCat_comp, restrictSingleSetCat_comp]
    exact C.sym_comp_succ' hi (by omega) hfx hfy _ _
  sym_comp_ne' := @fun i j hi hiM hj hjM hji1 hji2 x y hx hy h h' ↦ by
    classical
    have hfx : C.IsFixed i hi (by omega) x.1 := congrArg Subtype.val hx
    have hfy : C.IsFixed i hi (by omega) y.1 := congrArg Subtype.val hy
    have hcomp : C.IsFixed i hi (by omega)
        ((restrictSingleSetCat (C.cat j hj (hjM.trans hMN)) _ _ _).comp x y h).1 := by
      rw [restrictSingleSetCat_comp]
      exact C.isFixed_comp hi (by omega) hj (hjM.trans hMN) hfx hfy _
    apply Subtype.ext
    simp only [truncSym, hfx, hfy, hcomp, ↓reduceDIte]
    rw [restrictSingleSetCat_comp, restrictSingleSetCat_comp]
    exact C.sym_comp_ne' hi (by omega) hj (hjM.trans hMN) hji1 hji2 hfx hfy _ _
  sym_self_of_fixed' := @fun i hi hiM x hx1 hx2 ↦ by
    classical
    have hfx1 : C.IsFixed i hi (by omega) x.1 := congrArg Subtype.val hx1
    have hfx2 : C.IsFixed (i + 1) (by omega) (hiM.trans hMN) x.1 :=
      congrArg Subtype.val hx2
    simp only [truncSym, hfx1, ↓reduceDIte]
    exact Subtype.ext (C.sym_self_of_fixed' hi (by omega) hfx1 hfx2)
  sym_braid' := @fun i j hi hiM hj hjM hij x hxi hxj ↦ by
    classical
    have hfxi : C.IsFixed i hi (by omega) x.1 := congrArg Subtype.val hxi
    have hfxj : C.IsFixed j hj (by omega) x.1 := congrArg Subtype.val hxj
    have hfx1 : C.IsFixed i hi (by omega) (C.sym j hj (by omega) x.1) :=
      C.isFixed_sym_ne hi (by omega) hj (by omega) (by omega) (by omega) hfxj hfxi
    have hfx2 : C.IsFixed j hj (by omega) (C.sym i hi (by omega) x.1) :=
      C.isFixed_sym_ne hj (by omega) hi (by omega) (by omega) (by omega) hfxi hfxj
    simp only [truncSym, hfxi, hfxj, hfx1, hfx2, ↓reduceDIte]
    exact Subtype.ext (C.sym_braid' hi (by omega) hj (by omega) hij hfxi hfxj)

private lemma truncStr_comp {M N : ℕ} (hMN : M ≤ N) {S : Type u} (C : SingleSetCubNCat N S)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M) {x y : {x : S // C.IsFixedAbove M x}}
    (h : (C.truncStr hMN).Composable i hi hiM x y) :
    ∃ hc : C.Composable i hi (hiM.trans hMN) x.1 y.1,
      ((C.truncStr hMN).comp i hi hiM x y h).1 = C.comp i hi (hiM.trans hMN) x.1 y.1 hc :=
  ⟨restrictSingleSetCat_composable (C.cat i hi (hiM.trans hMN)) (C.IsFixedAbove M)
      (fun α _ hx ↦ C.isFixedAbove_face hMN hi hiM α hx)
      (fun _ _ h hx hy ↦ C.isFixedAbove_comp hMN hi hiM hx hy h) h,
    restrictSingleSetCat_comp (C.cat i hi (hiM.trans hMN)) (C.IsFixedAbove M)
      (fun α _ hx ↦ C.isFixedAbove_face hMN hi hiM α hx)
      (fun _ _ h hx hy ↦ C.isFixedAbove_comp hMN hi hiM hx hy h) h⟩

/-- Truncation functor $U^N_M : \SinCat{N} \to \SinCat{M}$ for $M \le N$, restricting to
$\Scal^{M+1,\dots,N}$. -/
noncomputable def truncNCat {M N : ℕ} (hMN : M ≤ N) : Obj.{u} N ⥤ Obj.{u} M where
  obj A := { Carrier := {x : A.Carrier // A.str.IsFixedAbove M x}, str := A.str.truncStr hMN }
  map {A B} f :=
    { toFun := fun x ↦ ⟨f.toFun x.1, fun k hk hk1 hkN ↦ f.map_isFixed hk1 hkN (x.2 k hk hk1 hkN)⟩
      map_face' := fun i hi hiM α x ↦ by
        apply Subtype.ext
        exact f.map_face i hi (hiM.trans hMN) α x.1
      map_comp' := fun i hi hiM {x y} h h' ↦ by
        obtain ⟨hc, hL⟩ := truncStr_comp hMN A.str hi hiM h
        obtain ⟨hc', hR⟩ := truncStr_comp hMN B.str hi hiM h'
        apply Subtype.ext
        dsimp only
        rw [hL, hR]
        exact f.map_comp i hi (hiM.trans hMN) hc hc'
      map_sym' := fun i hi hiM {x} hx ↦ by
        classical
        have hfx : A.str.IsFixed i hi (by omega) x.1 := congrArg Subtype.val hx
        have hfy : B.str.IsFixed i hi (by omega) (f.toFun x.1) := f.map_isFixed hi (by omega) hfx
        apply Subtype.ext
        simp only [truncStr, truncSym, hfx, hfy, ↓reduceDIte]
        exact f.map_sym i hi (by omega) hfx }
  map_id _ := Morphism.ext rfl
  map_comp _ _ := Morphism.ext rfl

end SingleSetCubNCat

namespace SingleSetCubOmegaCat

/-- Symmetry map on the subtype `{x : S // C.IsFixedAbove M x}` for $\omega$-to-$M$ truncation. -/
noncomputable def truncSym {S : Type u} (C : SingleSetCubOmegaCat S)
    (M i : ℕ) (hi : 1 ≤ i) (hiM : i + 1 ≤ M) (x : {x : S // C.IsFixedAbove M x}) :
    {x : S // C.IsFixedAbove M x} := by
  classical
  exact if h : C.IsFixed i hi x.1 then
    ⟨C.sym i hi x.1, fun k hk hk1 ↦ C.isFixed_sym_ne hk1 hi (by omega) (by omega) h (x.2 k hk hk1)⟩
  else x

/-- Reverse symmetry map on `{x : S // C.IsFixedAbove M x}` for $\omega$-to-$M$ truncation. -/
noncomputable def truncInvSym {S : Type u} (C : SingleSetCubOmegaCat S)
    (M i : ℕ) (hi : 1 ≤ i) (hiM : i + 1 ≤ M) (x : {x : S // C.IsFixedAbove M x}) :
    {x : S // C.IsFixedAbove M x} := by
  classical
  exact if h : C.IsFixed (i + 1) (by omega) x.1 then
    ⟨C.invSym i hi x.1, fun k hk hk1 ↦
      C.isFixed_invSym_ne hk1 hi (by omega) (by omega) h (x.2 k hk hk1)⟩
  else x

/-- Truncated single-set cubical $M$-category structure on `{x : S // C.IsFixedAbove M x}`. -/
noncomputable def truncStr (M : ℕ) {S : Type u} (C : SingleSetCubOmegaCat S) :
    SingleSetCubNCat M {x : S // C.IsFixedAbove M x} where
  cat i hi _ := restrictSingleSetCat (C.cat i hi) (C.IsFixedAbove M)
    (fun α _ hx ↦ C.isFixedAbove_face hi α hx)
    (fun _ _ h hx hy ↦ C.isFixedAbove_comp hi hx hy h)
  sym i hi hiM x := C.truncSym M i hi hiM x
  invSym i hi hiM x := C.truncInvSym M i hi hiM x
  face_comm' := @fun i j hi _ hj _ hij α β x ↦
    Subtype.ext (C.face_comm hi hj hij α β x.1)
  face_comp' := @fun i j hi _ hj _ hij α x y h h' ↦ by
    apply Subtype.ext
    rw [restrictSingleSetCat_face, restrictSingleSetCat_comp, restrictSingleSetCat_comp]
    exact C.face_comp hi hj hij α _
  interchange' := @fun i j hi _ hj _ hij w x y z hwx hyz hwy hxz hL hR ↦
    restrictSingleSetCat_interchange (C.IsFixedAbove M) _ _ _ _
      (C.interchange' hi hj hij) hwx hyz hwy hxz hL hR
  sym_fixed' := @fun i hi hiM x hx ↦ by
    classical
    have hfx : C.IsFixed i hi x.1 := congrArg Subtype.val hx
    simp only [truncSym, hfx, ↓reduceDIte]
    exact Subtype.ext (C.sym_fixed hi hfx)
  invSym_fixed' := @fun i hi hiM x hx ↦ by
    classical
    have hfx : C.IsFixed (i + 1) (by omega) x.1 := congrArg Subtype.val hx
    simp only [truncInvSym, hfx, ↓reduceDIte]
    exact Subtype.ext (C.invSym_fixed hi hfx)
  invSym_sym' := @fun i hi hiM x hx ↦ by
    classical
    have hfx : C.IsFixed i hi x.1 := congrArg Subtype.val hx
    have hfx2 : C.IsFixed (i + 1) (by omega) (C.sym i hi x.1) := C.sym_fixed hi hfx
    simp only [truncSym, truncInvSym, hfx, hfx2, ↓reduceDIte]
    exact Subtype.ext (C.invSym_sym hi hfx)
  sym_invSym' := @fun i hi hiM y hy ↦ by
    classical
    have hfy : C.IsFixed (i + 1) (by omega) y.1 := congrArg Subtype.val hy
    have hfy2 : C.IsFixed i hi (C.invSym i hi y.1) := C.invSym_fixed hi hfy
    simp only [truncSym, truncInvSym, hfy, hfy2, ↓reduceDIte]
    exact Subtype.ext (C.sym_invSym hi hfy)
  face_sym_eq' := @fun j hj hjM α x hx ↦ by
    classical
    have hfx : C.IsFixed j hj x.1 := congrArg Subtype.val hx
    have hfx2 : C.IsFixed j hj (C.face (j + 1) (by omega) α x.1) :=
      C.isFixed_face_ne hj (by omega) (by omega) α hfx
    apply Subtype.ext
    simp only [truncSym, restrictSingleSetCat_face, hfx, hfx2, ↓reduceDIte]
    exact C.face_sym_eq hj α hfx
  face_sym_ne' := @fun i j hi hiM hj hjM hij1 hij2 α x hx ↦ by
    classical
    have hfx : C.IsFixed j hj x.1 := congrArg Subtype.val hx
    have hfx2 : C.IsFixed j hj (C.face i hi α x.1) :=
      C.isFixed_face_ne hj hi hij1.symm α hfx
    apply Subtype.ext
    simp only [truncSym, restrictSingleSetCat_face, hfx, hfx2, ↓reduceDIte]
    exact C.face_sym_ne hi hj hij1 hij2 α hfx
  sym_comp_succ' := @fun i hi hiM x y hx hy h h' ↦ by
    classical
    have hfx : C.IsFixed i hi x.1 := congrArg Subtype.val hx
    have hfy : C.IsFixed i hi y.1 := congrArg Subtype.val hy
    have hcomp : C.IsFixed i hi
        ((restrictSingleSetCat (C.cat (i + 1) (by omega)) _ _ _).comp x y h).1 := by
      rw [restrictSingleSetCat_comp]
      exact C.isFixed_comp hi (by omega) hfx hfy _
    apply Subtype.ext
    simp only [truncSym, hfx, hfy, hcomp, ↓reduceDIte]
    rw [restrictSingleSetCat_comp, restrictSingleSetCat_comp]
    exact C.sym_comp_succ hi hfx hfy _
  sym_comp_ne' := @fun i j hi hiM hj hjM hji1 hji2 x y hx hy h h' ↦ by
    classical
    have hfx : C.IsFixed i hi x.1 := congrArg Subtype.val hx
    have hfy : C.IsFixed i hi y.1 := congrArg Subtype.val hy
    have hcomp : C.IsFixed i hi
        ((restrictSingleSetCat (C.cat j hj) _ _ _).comp x y h).1 := by
      rw [restrictSingleSetCat_comp]
      exact C.isFixed_comp hi hj hfx hfy _
    apply Subtype.ext
    simp only [truncSym, hfx, hfy, hcomp, ↓reduceDIte]
    rw [restrictSingleSetCat_comp, restrictSingleSetCat_comp]
    exact C.sym_comp_ne hi hj hji1 hji2 hfx hfy _
  sym_self_of_fixed' := @fun i hi hiM x hx1 hx2 ↦ by
    classical
    have hfx1 : C.IsFixed i hi x.1 := congrArg Subtype.val hx1
    have hfx2 : C.IsFixed (i + 1) (by omega) x.1 := congrArg Subtype.val hx2
    simp only [truncSym, hfx1, ↓reduceDIte]
    exact Subtype.ext (C.sym_self_of_fixed hi hfx1 hfx2)
  sym_braid' := @fun i j hi hiM hj hjM hij x hxi hxj ↦ by
    classical
    have hfxi : C.IsFixed i hi x.1 := congrArg Subtype.val hxi
    have hfxj : C.IsFixed j hj x.1 := congrArg Subtype.val hxj
    have hfx1 : C.IsFixed i hi (C.sym j hj x.1) :=
      C.isFixed_sym_ne hi hj (by omega) (by omega) hfxj hfxi
    have hfx2 : C.IsFixed j hj (C.sym i hi x.1) :=
      C.isFixed_sym_ne hj hi (by omega) (by omega) hfxi hfxj
    simp only [truncSym, hfxi, hfxj, hfx1, hfx2, ↓reduceDIte]
    exact Subtype.ext (C.sym_braid hi hj hij hfxi hfxj)

private lemma truncStr_face {S : Type u} (C : SingleSetCubOmegaCat S) (M : ℕ)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M) (α : Bool) (x : {x : S // C.IsFixedAbove M x}) :
    ((C.truncStr M).face i hi hiM α x).1 = C.face i hi α x.1 :=
  rfl

private lemma truncStr_comp {S : Type u} (C : SingleSetCubOmegaCat S) (M : ℕ)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M) {x y : {x : S // C.IsFixedAbove M x}}
    (h : (C.truncStr M).Composable i hi hiM x y) :
    ∃ hc : C.Composable i hi x.1 y.1,
      ((C.truncStr M).comp i hi hiM x y h).1 = C.comp i hi x.1 y.1 hc :=
  ⟨restrictSingleSetCat_composable (C.cat i hi) (C.IsFixedAbove M)
      (fun α _ hx ↦ C.isFixedAbove_face hi α hx)
      (fun _ _ h hx hy ↦ C.isFixedAbove_comp hi hx hy h) h,
    restrictSingleSetCat_comp (C.cat i hi) (C.IsFixedAbove M)
      (fun α _ hx ↦ C.isFixedAbove_face hi α hx)
      (fun _ _ h hx hy ↦ C.isFixedAbove_comp hi hx hy h) h⟩

private lemma truncStr_isFixed_iff {S : Type u} (C : SingleSetCubOmegaCat S) (M : ℕ)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M) (x : {x : S // C.IsFixedAbove M x}) :
    (C.truncStr M).IsFixed i hi hiM x ↔ C.IsFixed i hi x.1 := by
  rw [SingleSetCubNCat.isFixed_iff, SingleSetCubOmegaCat.isFixed_iff,
    ← truncStr_face C M hi hiM false x]
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

/-- Truncation functor $U_M : \SinCat{\omega} \to \SinCat{M}$, restricting to $\Scal^{>M}$. -/
noncomputable def truncOmegaCat (M : ℕ) : Obj.{u} ⥤ SingleSetCubNCat.Obj.{u} M where
  obj A := { Carrier := {x : A.Carrier // A.str.IsFixedAbove M x}, str := A.str.truncStr M }
  map {A B} f :=
    { toFun := fun x ↦ ⟨f.toFun x.1, f.map_isFixedAbove x.2⟩
      map_face' := fun i hi hiM α x ↦ by
        apply Subtype.ext
        dsimp only
        rw [truncStr_face A.str M hi hiM α x, truncStr_face B.str M hi hiM α _]
        exact f.map_face i hi α x.1
      map_comp' := fun i hi hiM {x y} h h' ↦ by
        obtain ⟨hc, hL⟩ := truncStr_comp A.str M hi hiM h
        obtain ⟨hc', hR⟩ := truncStr_comp B.str M hi hiM h'
        apply Subtype.ext
        dsimp only
        rw [hL, hR]
        exact f.map_comp i hi hc hc'
      map_sym' := fun i hi hiM {x} hx ↦ by
        classical
        have hfx : A.str.IsFixed i hi x.1 := (truncStr_isFixed_iff A.str M hi (by omega) x).mp hx
        have hfy : B.str.IsFixed i hi (f.toFun x.1) := f.map_isFixed hi hfx
        apply Subtype.ext
        simp only [truncStr, truncSym, hfx, hfy, ↓reduceDIte]
        exact f.map_sym i hi hfx }
  map_id _ := SingleSetCubNCat.Morphism.ext rfl
  map_comp _ _ := SingleSetCubNCat.Morphism.ext rfl

end SingleSetCubOmegaCat

end Papers.arxiv_2401_10553
