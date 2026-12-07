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

public import Papers.arxiv_2401_10553.Connections

/-!
# Inverses in Single-Set Cubical Categories

Formalizes $r_i$-inverses, $(\omega, p)$-categories, and $(N, p)$-categories for single-set
cubical categories with connections from Malbos, Massacrier, and Struth (`arXiv:2401.10553v3`,
Sections 2.4 `\label{SS:SinSetWithInv}` and 4.5 `\label{SS:isaatwork}`):

- `SingleSetCubOmegaConnCatBase.{IsRiInvPair, IsRiInv, riInv_unique, rInv, HasRiInvShell,
  IsOmegaPCat}`, `SingleSetCubOmegaConnCat.Morphism.{map_isRiInvPair, map_isRiInv, map_rInv}`,
  `SingleSetCubOmegaInvCat`, `SingleSetCubOmegaInvCat.Obj`, and remark `rInv_of_isFixed`.
- Compatibility `I:PropRiCompatFace` (`face_rInv_self`, `face_rInv_ne`, `rInv_comp_self`,
  `rInv_comp_ne`, repaired `rInv_sym_pred`, `rInv_sym_ne`, `rInv_invSym_self`, `rInv_invSym_ne`,
  `rInv_conn_ne`) and stabilization `L:SingleSetInverseFaceStab` (`isFixedAbove_rInv`).
- Global invertibility in $(\omega, 0)$-categories (`P:OmegaZeroInv`):
  `isRiInv_of_isFixedAbove_of_isOmegaZero` and
  `SingleSetCubOmegaInvCat.isRiInv_of_isOmegaZeroCat`.
- Finite-$N$ analogues and truncations: `SingleSetCubNConnCat.{IsRiInvPair, IsRiInv,
  HasRiInvShell, IsNPCat}`, `SingleSetCubNInvCat`, `SingleSetCubNInvCat.Obj`, `truncNInvCat`,
  `truncOmegaInvCat`.

## Formalization Notes

- In `\label{I:PropRiCompatFace}` (iii), $j \neq i$ is added alongside $j + 1 \neq i$ in
  `isRiInv_sym_ne` and `rInv_sym_ne`.
- In `\label{I:PropRiCompatFace}` (iv), $j + 1 \neq i$ is added alongside $j \neq i$ in
  `isRiInv_invSym_ne` and `rInv_invSym_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u v w

private lemma singleSetCat_riInv_unique {S : Type u} (D : SingleSetCat S) {x y₁ y₂ : S}
    (h11 : D.Composable y₁ x) (hc1' : D.comp y₁ x h11 = D.face true x)
    (h22 : D.Composable x y₂) (hc2 : D.comp x y₂ h22 = D.face false x) : y₁ = y₂ := by
  have hy1x : D.Composable y₁ (D.face false x) := by
    rw [D.composable_iff, D.face_face]; exact (D.composable_iff y₁ x).mp h11
  have hy1c := (D.composable_iff y₁ (D.comp x y₂ h22)).mpr
    (((D.composable_iff y₁ x).mp h11).trans (D.face_comp_left h22).symm)
  have hc1y2 := (D.composable_iff (D.comp y₁ x h11) y₂).mpr
    ((D.face_comp_right h11).trans ((D.composable_iff x y₂).mp h22))
  have htxy2 : D.Composable (D.face true x) y₂ := by
    rw [D.composable_iff, D.face_face]; exact (D.composable_iff x y₂).mp h22
  calc y₁ = D.comp y₁ (D.face true y₁) (D.composable_tgt y₁) := (D.comp_tgt y₁ _).symm
    _ = D.comp y₁ (D.face false x) hy1x :=
      D.comp_congr_cells rfl ((D.composable_iff y₁ x).mp h11) _ _
    _ = D.comp y₁ (D.comp x y₂ h22) hy1c := D.comp_congr_cells rfl hc2.symm _ _
    _ = D.comp (D.comp y₁ x h11) y₂ hc1y2 := D.comp_assoc h11 h22 hy1c hc1y2
    _ = D.comp (D.face true x) y₂ htxy2 := D.comp_congr_cells hc1' rfl _ _
    _ = D.comp (D.face false y₂) y₂ (D.composable_src y₂) :=
      D.comp_congr_cells ((D.composable_iff x y₂).mp h22) rfl _ _
    _ = y₂ := D.src_comp y₂ _

private lemma singleSetCat_comp_mid_id {S : Type u} (D : SingleSetCat S) {a b c d : S}
    (hab : D.Composable a b) (hbc : D.Composable b c) (hcd : D.Composable c d)
    (hbc_id : D.IsId (D.comp b c hbc))
    (h1 : D.Composable (D.comp a b hab) (D.comp c d hcd)) (had : D.Composable a d) :
    D.comp (D.comp a b hab) (D.comp c d hcd) h1 = D.comp a d had :=
  let habc := (D.composable_iff (D.comp a b hab) c).mpr
    ((D.face_comp_right hab).trans ((D.composable_iff b c).mp hbc))
  let h_abc := (D.composable_iff a (D.comp b c hbc)).mpr
    (((D.composable_iff a b).mp hab).trans (D.face_comp_left hbc).symm)
  let h_abcd := (D.composable_iff (D.comp a (D.comp b c hbc) h_abc) d).mpr
    ((D.face_comp_right h_abc).trans
      ((D.face_comp_right hbc).trans ((D.composable_iff c d).mp hcd)))
  let h_ab_c := (D.composable_iff (D.comp (D.comp a b hab) c habc) d).mpr
    ((D.face_comp_right habc).trans ((D.composable_iff c d).mp hcd))
  (D.comp_assoc habc hcd h1 h_ab_c).trans
    ((D.comp_congr_cells (D.comp_assoc hab hbc h_abc habc).symm rfl h_ab_c h_abcd).trans
      (D.comp_congr_cells (D.comp_eq_of_isId_right hbc_id h_abc) rfl h_abcd had))

private lemma singleSetCat_isRiInv_comp_self {S : Type u} (D : SingleSetCat S) {x x' y y' : S}
    (hx1 : D.Composable x x') (hx2 : D.Composable x' x)
    (hxc1 : D.comp x x' hx1 = D.face false x) (hxc2 : D.comp x' x hx2 = D.face true x)
    (hy1 : D.Composable y y') (hy2 : D.Composable y' y)
    (hyc1 : D.comp y y' hy1 = D.face false y) (hyc2 : D.comp y' y hy2 = D.face true y)
    (h : D.Composable x y) (hy'x' : D.Composable y' x') :
    ∃ (h1 : D.Composable (D.comp x y h) (D.comp y' x' hy'x'))
      (h2 : D.Composable (D.comp y' x' hy'x') (D.comp x y h)),
      D.comp (D.comp x y h) (D.comp y' x' hy'x') h1 = D.face false (D.comp x y h) ∧
        D.comp (D.comp y' x' hy'x') (D.comp x y h) h2 = D.face true (D.comp x y h) :=
  let h1 := (D.composable_iff (D.comp x y h) (D.comp y' x' hy'x')).mpr
    ((D.face_comp_right h).trans
      (((D.composable_iff y y').mp hy1).trans (D.face_comp_left hy'x').symm))
  let h2 := (D.composable_iff (D.comp y' x' hy'x') (D.comp x y h)).mpr
    ((D.face_comp_right hy'x').trans
      (((D.composable_iff x' x).mp hx2).trans (D.face_comp_left h).symm))
  ⟨h1, h2,
    (singleSetCat_comp_mid_id D h hy1 hy'x' (hyc1 ▸ D.isId_face false y) h1 hx1).trans
      (hxc1.trans (D.face_comp_left h).symm),
    (singleSetCat_comp_mid_id D hy'x' hx2 h (hxc2 ▸ D.isId_face true x) h2 hy2).trans
      (hyc2.trans (D.face_comp_right h).symm)⟩

private lemma singleSetCat_isRiInvPair_self_of_isFixed {S : Type u} (D : SingleSetCat S)
    {x : S} (hx : D.IsId x) : ∃ (hxx : D.Composable x x),
      D.comp x x hxx = D.face false x ∧ D.comp x x hxx = D.face true x :=
  have htx : D.face true x = x := (D.isId_iff_face true x).mp hx
  have hxx : D.Composable x x := (D.composable_iff _ _).mpr (htx.trans hx.symm)
  ⟨hxx, (D.comp_eq_of_isId_left hx hxx).trans hx.symm,
    (D.comp_eq_of_isId_left hx hxx).trans htx.symm⟩

private lemma trunc_isRiInv_proj {S : Type u} (D : SingleSetCat S) {P : S → Prop}
    (TD : SingleSetCat {x : S // P x})
    (hTf : ∀ α (a : {x : S // P x}), (TD.face α a).1 = D.face α a.1)
    (hTc : ∀ {a b : {x : S // P x}} (h : TD.Composable a b),
      ∃ hc : D.Composable a.1 b.1, (TD.comp a b h).1 = D.comp a.1 b.1 hc)
    {x y : {x : S // P x}} (hxy : TD.Composable x y) (hyx : TD.Composable y x)
    (hc1 : TD.comp x y hxy = TD.face false x) (hc2 : TD.comp y x hyx = TD.face true x) :
    ∃ (h1 : D.Composable x.1 y.1) (h2 : D.Composable y.1 x.1),
      D.comp x.1 y.1 h1 = D.face false x.1 ∧ D.comp y.1 x.1 h2 = D.face true x.1 :=
  let ⟨h1, heq1⟩ := hTc hxy; let ⟨h2, heq2⟩ := hTc hyx
  ⟨h1, h2, heq1.symm.trans ((congrArg Subtype.val hc1).trans (hTf false x)),
    heq2.symm.trans ((congrArg Subtype.val hc2).trans (hTf true x))⟩

private lemma trunc_isRiInv_of_pair {S : Type u} (D : SingleSetCat S) {P : S → Prop}
    (TD : SingleSetCat {x : S // P x})
    (hTf : ∀ α (a : {x : S // P x}), (TD.face α a).1 = D.face α a.1)
    (hTc : ∀ {a b : {x : S // P x}} (h : TD.Composable a b),
      ∃ hc : D.Composable a.1 b.1, (TD.comp a b h).1 = D.comp a.1 b.1 hc)
    {x : {x : S // P x}} {y : S} (hy : P y)
    (hxy : D.Composable x.1 y) (hyx : D.Composable y x.1)
    (hc1 : D.comp x.1 y hxy = D.face false x.1) (hc2 : D.comp y x.1 hyx = D.face true x.1) :
    ∃ (h1 : TD.Composable x ⟨y, hy⟩) (h2 : TD.Composable ⟨y, hy⟩ x),
      TD.comp x ⟨y, hy⟩ h1 = TD.face false x ∧ TD.comp ⟨y, hy⟩ x h2 = TD.face true x :=
  have h1 : TD.Composable x ⟨y, hy⟩ := (TD.composable_iff _ _).mpr <| Subtype.ext <|
    (hTf true x).trans (((D.composable_iff x.1 y).mp hxy).trans (hTf false ⟨y, hy⟩).symm)
  have h2 : TD.Composable ⟨y, hy⟩ x := (TD.composable_iff _ _).mpr <| Subtype.ext <|
    (hTf true ⟨y, hy⟩).trans (((D.composable_iff y x.1).mp hyx).trans (hTf false x).symm)
  let ⟨hc1', heq1⟩ := hTc h1; let ⟨hc2', heq2⟩ := hTc h2
  ⟨h1, h2,
    Subtype.ext (heq1.trans (((D.comp_congr hc1' hxy).trans hc1).trans (hTf false x).symm)),
    Subtype.ext (heq2.trans (((D.comp_congr hc2' hyx).trans hc2).trans (hTf true x).symm))⟩

namespace SingleSetCubOmegaConnCatBase

variable {S : Type u} (C : SingleSetCubOmegaConnCatBase S)

/-! ### $r_i$-Inverses, Shells, and $(\omega, p)$-Categories (`SSS:DefInverse`) -/

/-- Predicate asserting that `y` is a two-sided $r_i$-inverse of `x` wrt $\circ_i$. -/
def IsRiInvPair (i : ℕ) (hi : 1 ≤ i) (x y : S) : Prop :=
  ∃ (hxy : C.Composable i hi x y) (hyx : C.Composable i hi y x),
    C.comp i hi x y hxy = C.face i hi false x ∧ C.comp i hi y x hyx = C.face i hi true x

/-- Predicate asserting that `x` is $r_i$-invertible in direction $i \ge 1$. -/
def IsRiInv (i : ℕ) (hi : 1 ≤ i) (x : S) : Prop := ∃ y : S, C.IsRiInvPair i hi x y

lemma isRiInvPair_symm {i : ℕ} (hi : 1 ≤ i) {x y : S} (h : C.IsRiInvPair i hi x y) :
    C.IsRiInvPair i hi y x :=
  let ⟨hxy, hyx, h1, h2⟩ := h
  ⟨hyx, hxy, h2.trans ((C.composable_iff i hi x y).mp hxy),
    h1.trans ((C.composable_iff i hi y x).mp hyx).symm⟩

/-- Uniqueness of $r_i$-inverses in a single-set cubical category. -/
lemma riInv_unique {i : ℕ} (hi : 1 ≤ i) {x y₁ y₂ : S}
    (h1 : C.IsRiInvPair i hi x y₁) (h2 : C.IsRiInvPair i hi x y₂) : y₁ = y₂ :=
  let ⟨_, h11, _, hc1'⟩ := h1; let ⟨h22, _, hc2, _⟩ := h2
  singleSetCat_riInv_unique (C.cat i hi) h11 hc1' h22 hc2

/-- Chosen $r_i$-inverse $r_i x$ of an $r_i$-invertible cell `x` (returning `x` outside its
domain). -/
noncomputable def rInv (i : ℕ) (hi : 1 ≤ i) (x : S) : S := by
  classical exact if h : C.IsRiInv i hi x then h.choose else x

lemma isRiInvPair_rInv {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsRiInv i hi x) :
    C.IsRiInvPair i hi x (C.rInv i hi x) := by
  classical simpa only [rInv, hx, ↓reduceDIte] using hx.choose_spec
lemma eq_rInv_of_isRiInvPair {i : ℕ} (hi : 1 ≤ i) {x y : S} (h : C.IsRiInvPair i hi x y) :
    y = C.rInv i hi x := C.riInv_unique hi h (C.isRiInvPair_rInv hi ⟨y, h⟩)
lemma rInv_eq_of_isRiInvPair {i : ℕ} (hi : 1 ≤ i) {x y : S} (h : C.IsRiInvPair i hi x y) :
    C.rInv i hi x = y := (C.eq_rInv_of_isRiInvPair hi h).symm
lemma isRiInv_rInv {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsRiInv i hi x) :
    C.IsRiInv i hi (C.rInv i hi x) := ⟨x, C.isRiInvPair_symm hi (C.isRiInvPair_rInv hi hx)⟩
lemma rInv_rInv {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsRiInv i hi x) :
    C.rInv i hi (C.rInv i hi x) = x :=
  C.rInv_eq_of_isRiInvPair hi (C.isRiInvPair_symm hi (C.isRiInvPair_rInv hi hx))
lemma composable_rInv_right {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsRiInv i hi x) :
    C.Composable i hi x (C.rInv i hi x) := (C.isRiInvPair_rInv hi hx).choose
lemma composable_rInv_left {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsRiInv i hi x) :
    C.Composable i hi (C.rInv i hi x) x := (C.isRiInvPair_rInv hi hx).choose_spec.choose
lemma comp_rInv_right {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsRiInv i hi x)
    (h : C.Composable i hi x (C.rInv i hi x) := C.composable_rInv_right hi hx) :
    C.comp i hi x (C.rInv i hi x) h = C.face i hi false x :=
  (C.isRiInvPair_rInv hi hx).choose_spec.choose_spec.1
lemma comp_rInv_left {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsRiInv i hi x)
    (h : C.Composable i hi (C.rInv i hi x) x := C.composable_rInv_left hi hx) :
    C.comp i hi (C.rInv i hi x) x h = C.face i hi true x :=
  (C.isRiInvPair_rInv hi hx).choose_spec.choose_spec.2

/-- A cell `x` has an $r_i$-invertible $(n-1)$-shell if all faces $\delta_j^\alpha x$
($1 \le j \le n$, $j \neq i$) are $r_i$-invertible. -/
def HasRiInvShell (n i : ℕ) (hi : 1 ≤ i) (x : S) : Prop :=
  ∀ (j : ℕ) (hj : 1 ≤ j), j ≤ n → j ≠ i → ∀ α : Bool, C.IsRiInv i hi (C.face j hj α x)

/-- Property of being a single-set cubical $(\omega, p)$-category: for every $n > p$ and
$1 \le i \le n$, every cell in $\Scal^{>n}$ with an $r_i$-invertible $(n-1)$-shell is
$r_i$-invertible. -/
def IsOmegaPCat (p : ℕ) : Prop :=
  ∀ (n : ℕ), p < n → ∀ (i : ℕ) (hi : 1 ≤ i), i ≤ n →
    ∀ {x : S}, C.IsFixedAbove n x → C.HasRiInvShell n i hi x → C.IsRiInv i hi x

/-- Remark (Section 2.4): every cell in $\Scal^i$ is its own $r_i$-inverse. -/
lemma isRiInvPair_self_of_isFixed {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    C.IsRiInvPair i hi x x :=
  let ⟨hxx, h1, h2⟩ := singleSetCat_isRiInvPair_self_of_isFixed (C.cat i hi) hx
  ⟨hxx, hxx, h1, h2⟩
lemma isRiInv_of_isFixed {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    C.IsRiInv i hi x := ⟨x, C.isRiInvPair_self_of_isFixed hi hx⟩
lemma rInv_of_isFixed {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    C.rInv i hi x = x := C.rInv_eq_of_isRiInvPair hi (C.isRiInvPair_self_of_isFixed hi hx)

/-! ### Compatibility of $r_i$ (`I:PropRiCompatFace`) -/

private lemma isRiInvPair_map_ne {i : ℕ} (hi : 1 ≤ i) {x : S} (f : S → S)
    (hx : C.IsRiInv i hi x)
    (h1 : C.Composable i hi (f x) (f (C.rInv i hi x)))
    (h2 : C.Composable i hi (f (C.rInv i hi x)) (f x))
    (hc1 : f (C.comp i hi x (C.rInv i hi x) (C.composable_rInv_right hi hx)) =
      C.comp i hi (f x) (f (C.rInv i hi x)) h1)
    (hc2 : f (C.comp i hi (C.rInv i hi x) x (C.composable_rInv_left hi hx)) =
      C.comp i hi (f (C.rInv i hi x)) (f x) h2)
    (hf1 : f (C.face i hi false x) = C.face i hi false (f x))
    (hf2 : f (C.face i hi true x) = C.face i hi true (f x)) :
    C.IsRiInvPair i hi (f x) (f (C.rInv i hi x)) :=
  ⟨h1, h2, hc1.symm.trans ((congrArg f (C.comp_rInv_right hi hx)).trans hf1),
    hc2.symm.trans ((congrArg f (C.comp_rInv_left hi hx)).trans hf2)⟩

/-- `I:PropRiCompatFace` (i), first equation: $\delta_i^\alpha r_i x = \delta_i^{-\alpha} x$. -/
lemma face_rInv_self {i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S} (hx : C.IsRiInv i hi x) :
    C.face i hi α (C.rInv i hi x) = C.face i hi (!α) x := by
  rcases C.isRiInvPair_rInv hi hx with ⟨hxy, hyx, _, _⟩
  cases α <;> [exact ((C.composable_iff i hi x _).mp hxy).symm;
    exact (C.composable_iff i hi _ x).mp hyx]

private lemma isRiInvPair_face_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i)
    (α : Bool) {x : S} (hx : C.IsRiInv i hi x) :
    C.IsRiInvPair i hi (C.face j hj α x) (C.face j hj α (C.rInv i hi x)) :=
  let Ω := C.toSingleSetCubOmegaCat
  C.isRiInvPair_map_ne hi (C.face j hj α) hx
    (Ω.composable_face hj hi hji α (C.composable_rInv_right hi hx))
    (Ω.composable_face hj hi hji α (C.composable_rInv_left hi hx))
    (Ω.face_comp hj hi hji α (C.composable_rInv_right hi hx))
    (Ω.face_comp hj hi hji α (C.composable_rInv_left hi hx))
    (Ω.face_comm hj hi hji α false x) (Ω.face_comm hj hi hji α true x)
lemma isRiInv_face_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (α : Bool) {x : S}
    (hx : C.IsRiInv i hi x) : C.IsRiInv i hi (C.face j hj α x) :=
  ⟨_, C.isRiInvPair_face_ne hi hj hji α hx⟩
/-- `I:PropRiCompatFace` (i), second equation:
$\delta_j^\alpha r_i x = r_i \delta_j^\alpha x$ for $j \neq i$. -/
lemma face_rInv_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (α : Bool) {x : S}
    (hx : C.IsRiInv i hi x) : C.face j hj α (C.rInv i hi x) = C.rInv i hi (C.face j hj α x) :=
  C.eq_rInv_of_isRiInvPair hi (C.isRiInvPair_face_ne hi hj hji α hx)

lemma composable_rInv_symm {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable i hi x y) :
    C.Composable i hi (C.rInv i hi y) (C.rInv i hi x) := by
  rw [C.composable_iff, C.face_rInv_self hi true hy, C.face_rInv_self hi false hx]
  exact ((C.composable_iff i hi x y).mp h).symm
private lemma isRiInvPair_comp_self {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable i hi x y) :
    C.IsRiInvPair i hi (C.comp i hi x y h)
      (C.comp i hi (C.rInv i hi y) (C.rInv i hi x) (C.composable_rInv_symm hi hx hy h)) :=
  let ⟨hx1, hx2, hxc1, hxc2⟩ := C.isRiInvPair_rInv hi hx
  let ⟨hy1, hy2, hyc1, hyc2⟩ := C.isRiInvPair_rInv hi hy
  singleSetCat_isRiInv_comp_self (C.cat i hi) hx1 hx2 hxc1 hxc2 hy1 hy2 hyc1 hyc2 h _
lemma isRiInv_comp_self {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable i hi x y) :
    C.IsRiInv i hi (C.comp i hi x y h) := ⟨_, C.isRiInvPair_comp_self hi hx hy h⟩
/-- `I:PropRiCompatFace` (ii), first equation:
$r_i (x \circ_i y) = r_i y \circ_i r_i x$ when $\Delta_i(x, y)$. -/
lemma rInv_comp_self {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable i hi x y)
    (h' : C.Composable i hi (C.rInv i hi y) (C.rInv i hi x) :=
      C.composable_rInv_symm hi hx hy h) :
    C.rInv i hi (C.comp i hi x y h) = C.comp i hi (C.rInv i hi y) (C.rInv i hi x) h' :=
  C.rInv_eq_of_isRiInvPair hi (C.isRiInvPair_comp_self hi hx hy h)

lemma composable_rInv_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable j hj x y) :
    C.Composable j hj (C.rInv i hi x) (C.rInv i hi y) := by
  rw [C.composable_iff, C.face_rInv_ne hi hj hji true hx, C.face_rInv_ne hi hj hji false hy]
  exact congrArg (C.rInv i hi) ((C.composable_iff j hj x y).mp h)
private lemma isRiInvPair_comp_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable j hj x y) :
    C.IsRiInvPair i hi (C.comp j hj x y h)
      (C.comp j hj (C.rInv i hi x) (C.rInv i hi y) (C.composable_rInv_ne hi hj hji hx hy h)) :=
  let Ω := C.toSingleSetCubOmegaCat; let hxy' := C.composable_rInv_ne hi hj hji hx hy h
  let hr1 := C.composable_rInv_right hi hx; let hr2 := C.composable_rInv_right hi hy
  let hl1 := C.composable_rInv_left hi hx; let hl2 := C.composable_rInv_left hi hy
  ⟨Ω.composable_interchange_left hj hi hji h hxy' hr1 hr2,
    Ω.composable_interchange_left hj hi hji hxy' h hl1 hl2,
    (Ω.interchange hj hi hji h hxy' hr1 hr2).trans (((C.cat j hj).comp_congr_cells
      (C.comp_rInv_right hi hx) (C.comp_rInv_right hi hy) _
      (Ω.composable_face hi hj hji.symm false h)).trans
        (Ω.face_comp hi hj hji.symm false h).symm),
    (Ω.interchange hj hi hji hxy' h hl1 hl2).trans (((C.cat j hj).comp_congr_cells
      (C.comp_rInv_left hi hx) (C.comp_rInv_left hi hy) _
      (Ω.composable_face hi hj hji.symm true h)).trans (Ω.face_comp hi hj hji.symm true h).symm)⟩
lemma isRiInv_comp_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable j hj x y) :
    C.IsRiInv i hi (C.comp j hj x y h) := ⟨_, C.isRiInvPair_comp_ne hi hj hji hx hy h⟩
/-- `I:PropRiCompatFace` (ii), second equation:
$r_i (x \circ_j y) = r_i x \circ_j r_i y$ for $j \neq i$ when $\Delta_j(x, y)$. -/
lemma rInv_comp_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable j hj x y)
    (h' : C.Composable j hj (C.rInv i hi x) (C.rInv i hi y) :=
      C.composable_rInv_ne hi hj hji hx hy h) :
    C.rInv i hi (C.comp j hj x y h) = C.comp j hj (C.rInv i hi x) (C.rInv i hi y) h' :=
  C.rInv_eq_of_isRiInvPair hi (C.isRiInvPair_comp_ne hi hj hji hx hy h)

lemma isRiInv_sym_pred {i : ℕ} (hi2 : 2 ≤ i) {x : S} (hx : C.IsFixed (i - 1) (by omega) x) :
    C.IsRiInv i (by omega) (C.sym (i - 1) (by omega) x) :=
  C.isRiInv_of_isFixed (by omega) (C.toSingleSetCubOmegaCat.isFixed_congr_idx
    (by omega) (by omega) (by omega) (C.toSingleSetCubOmegaCat.sym_fixed (i := i - 1) _ hx))
/-- `I:PropRiCompatFace` (iii), first equation:
$r_i s_{i-1} x = s_{i-1} x$ for $i \ge 2$ and $x \in \Scal^{i-1}$. -/
lemma rInv_sym_pred {i : ℕ} (hi2 : 2 ≤ i) {x : S} (hx : C.IsFixed (i - 1) (by omega) x) :
    C.rInv i (by omega) (C.sym (i - 1) (by omega) x) = C.sym (i - 1) (by omega) x :=
  C.rInv_of_isFixed (by omega) (C.toSingleSetCubOmegaCat.isFixed_congr_idx
    (by omega) (by omega) (by omega) (C.toSingleSetCubOmegaCat.sym_fixed (i := i - 1) _ hx))

private lemma isFixed_rInv_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) {x : S}
    (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) : C.IsFixed j hj (C.rInv i hi x) := by
  rw [C.isFixed_iff, C.face_rInv_ne hi hj hji false hxi, (C.isFixed_iff j hj x).mp hxj]
private lemma isRiInvPair_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i)
    (hji1 : j + 1 ≠ i) {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) :
    C.IsRiInvPair i hi (C.sym j hj x) (C.sym j hj (C.rInv i hi x)) :=
  let Ω := C.toSingleSetCubOmegaCat; let hx'j := C.isFixed_rInv_ne hi hj hji hxj hxi
  C.isRiInvPair_map_ne hi (C.sym j hj) hxi
    (Ω.composable_sym_ne hj hi hji.symm hji1.symm hxj hx'j (C.composable_rInv_right hi hxi))
    (Ω.composable_sym_ne hj hi hji.symm hji1.symm hx'j hxj (C.composable_rInv_left hi hxi))
    (Ω.sym_comp_ne hj hi hji.symm hji1.symm hxj hx'j (C.composable_rInv_right hi hxi))
    (Ω.sym_comp_ne hj hi hji.symm hji1.symm hx'j hxj (C.composable_rInv_left hi hxi))
    (Ω.face_sym_ne hi hj hji.symm hji1.symm false hxj).symm
    (Ω.face_sym_ne hi hj hji.symm hji1.symm true hxj).symm
lemma isRiInv_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (hji1 : j + 1 ≠ i)
    {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) :
    C.IsRiInv i hi (C.sym j hj x) := ⟨_, C.isRiInvPair_sym_ne hi hj hji hji1 hxj hxi⟩
/-- `I:PropRiCompatFace` (iii), second equation (repaired with $j \neq i$):
$r_i s_j x = s_j r_i x$ for $j \neq i, i - 1$ and $x \in \Scal^j$. -/
lemma rInv_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (hji1 : j + 1 ≠ i)
    {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) :
    C.rInv i hi (C.sym j hj x) = C.sym j hj (C.rInv i hi x) :=
  C.rInv_eq_of_isRiInvPair hi (C.isRiInvPair_sym_ne hi hj hji hji1 hxj hxi)

lemma isRiInv_invSym_self {i : ℕ} (hi : 1 ≤ i) {x : S}
    (hx : C.IsFixed (i + 1) (by omega) x) : C.IsRiInv i hi (C.invSym i hi x) :=
  C.isRiInv_of_isFixed hi (C.toSingleSetCubOmegaCat.invSym_fixed hi hx)
/-- `I:PropRiCompatFace` (iv), first equation:
$r_i \tilde{s}_i x = \tilde{s}_i x$ for $x \in \Scal^{i+1}$. -/
lemma rInv_invSym_self {i : ℕ} (hi : 1 ≤ i) {x : S}
    (hx : C.IsFixed (i + 1) (by omega) x) : C.rInv i hi (C.invSym i hi x) = C.invSym i hi x :=
  C.rInv_of_isFixed hi (C.toSingleSetCubOmegaCat.invSym_fixed hi hx)

private lemma isRiInvPair_invSym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i)
    (hji1 : j + 1 ≠ i) {x : S} (hxj : C.IsFixed (j + 1) (by omega) x)
    (hxi : C.IsRiInv i hi x) :
    C.IsRiInvPair i hi (C.invSym j hj x) (C.invSym j hj (C.rInv i hi x)) :=
  let Ω := C.toSingleSetCubOmegaCat; let hx'j := C.isFixed_rInv_ne hi (by omega) hji1 hxj hxi
  C.isRiInvPair_map_ne hi (C.invSym j hj) hxi
    (Ω.composable_invSym_ne hj hi hji.symm hji1.symm hxj hx'j (C.composable_rInv_right hi hxi))
    (Ω.composable_invSym_ne hj hi hji.symm hji1.symm hx'j hxj (C.composable_rInv_left hi hxi))
    (Ω.invSym_comp_ne hj hi hji.symm hji1.symm hxj hx'j (C.composable_rInv_right hi hxi))
    (Ω.invSym_comp_ne hj hi hji.symm hji1.symm hx'j hxj (C.composable_rInv_left hi hxi))
    (Ω.face_invSym_ne hi hj hji.symm hji1.symm false hxj).symm
    (Ω.face_invSym_ne hi hj hji.symm hji1.symm true hxj).symm
lemma isRiInv_invSym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (hji1 : j + 1 ≠ i)
    {x : S} (hxj : C.IsFixed (j + 1) (by omega) x) (hxi : C.IsRiInv i hi x) :
    C.IsRiInv i hi (C.invSym j hj x) := ⟨_, C.isRiInvPair_invSym_ne hi hj hji hji1 hxj hxi⟩
/-- `I:PropRiCompatFace` (iv), second equation (repaired with $j + 1 \neq i$):
$r_i \tilde{s}_j x = \tilde{s}_j r_i x$ for $j \neq i, i - 1$ and $x \in \Scal^{j+1}$. -/
lemma rInv_invSym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (hji1 : j + 1 ≠ i)
    {x : S} (hxj : C.IsFixed (j + 1) (by omega) x) (hxi : C.IsRiInv i hi x) :
    C.rInv i hi (C.invSym j hj x) = C.invSym j hj (C.rInv i hi x) :=
  C.rInv_eq_of_isRiInvPair hi (C.isRiInvPair_invSym_ne hi hj hji hji1 hxj hxi)

private lemma isRiInvPair_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    (hij1 : i ≠ j + 1) (α : Bool) {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) :
    C.IsRiInvPair i hi (C.conn j hj α x) (C.conn j hj α (C.rInv i hi x)) :=
  let hx'j := C.isFixed_rInv_ne hi hj hij.symm hxj hxi
  C.isRiInvPair_map_ne hi (C.conn j hj α) hxi
    (C.composable_conn_ne hj hi hij hij1 α hxj hx'j (C.composable_rInv_right hi hxi))
    (C.composable_conn_ne hj hi hij hij1 α hx'j hxj (C.composable_rInv_left hi hxi))
    (C.conn_comp_ne hj hi hij hij1 α hxj hx'j (C.composable_rInv_right hi hxi))
    (C.conn_comp_ne hj hi hij hij1 α hx'j hxj (C.composable_rInv_left hi hxi))
    (C.face_conn_ne hi hj hij hij1 false α hxj).symm
    (C.face_conn_ne hi hj hij hij1 true α hxj).symm
lemma isRiInv_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (hij1 : i ≠ j + 1)
    (α : Bool) {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) :
    C.IsRiInv i hi (C.conn j hj α x) := ⟨_, C.isRiInvPair_conn_ne hi hj hij hij1 α hxj hxi⟩
/-- `I:PropRiCompatFace` (v):
$r_i \gamma_j^\alpha x = \gamma_j^\alpha r_i x$ for $i \neq j, j+1$ and $x \in \Scal^j$. -/
lemma rInv_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (hij1 : i ≠ j + 1)
    (α : Bool) {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) :
    C.rInv i hi (C.conn j hj α x) = C.conn j hj α (C.rInv i hi x) :=
  C.rInv_eq_of_isRiInvPair hi (C.isRiInvPair_conn_ne hi hj hij hij1 α hxj hxi)

/-! ### Face Stabilization & Global Invertibility (`L:SingleSetInverseFaceStab`, `P:OmegaZeroInv`)
-/

/-- `L:SingleSetInverseFaceStab`: if $x \in \Scal^{>n}$ is $r_i$-invertible, then
$r_i x \in \Scal^{>n}$. -/
lemma isFixedAbove_rInv {n i : ℕ} (hi : 1 ≤ i) {x : S}
    (hx : C.IsFixedAbove n x) (hinv : C.IsRiInv i hi x) : C.IsFixedAbove n (C.rInv i hi x) := by
  by_cases hni : n < i
  · rw [C.rInv_of_isFixed hi (hx i hni hi)]; exact hx
  · intro m hm hm1; exact C.isFixed_rInv_ne hi hm1 (by omega) (hx m hm hm1) hinv

/-- Inductive core of `P:OmegaZeroInv`: in any $(\omega, 0)$-category, every cell in $\Scal^{>n}$
is $r_i$-invertible for all $i \ge 1$. -/
lemma isRiInv_of_isFixedAbove_of_isOmegaZero (h0 : C.IsOmegaPCat 0) :
    ∀ (n : ℕ) {x : S}, C.IsFixedAbove n x → ∀ (i : ℕ) (hi : 1 ≤ i), C.IsRiInv i hi x
  | 0, x, hx, i, hi => C.isRiInv_of_isFixed hi (hx i (by omega) hi)
  | n + 1, x, hx, i, hi => by
    by_cases hin : n + 1 < i
    · exact C.isRiInv_of_isFixed hi (hx i hin hi)
    · refine h0 (n + 1) (by omega) i hi (by omega) hx fun j hj hjn hji α ↦ ?_
      let Ω := C.toSingleSetCubOmegaCat
      set z₀ := C.face j hj α x; set k := n + 1 - j
      have hz₀_j := Ω.isFixed_face_self j hj α x; have hz₀_above := Ω.isFixedAbove_face hj α hx
      set w := Ω.symcomp j hj k z₀
      have hw_above : C.IsFixedAbove n w := (Ω.isFixedAbove_succ_iff n w).mpr
        ⟨Ω.isFixed_congr_idx (by omega) (by omega) (by omega) (Ω.symcomp_isFixed hj k hz₀_j),
          fun m hm hm1 ↦ Ω.isFixed_symcomp_of_gt hm1 hj (by omega) hz₀_j (hz₀_above m hm hm1)⟩
      have hz₀_eq : Ω.invSymcomp j hj k w = z₀ := Ω.invSymcomp_symcomp hj k hz₀_j
      have hw_n1 : C.IsFixed (j + k) (by omega) w :=
        Ω.isFixed_congr_idx (by omega) (by omega) (by omega)
          (hw_above (n + 1) (by omega) (by omega))
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        have hw_inv := isRiInv_of_isFixedAbove_of_isOmegaZero h0 n hw_above m (by omega)
        set y := C.rInv m (by omega) w
        have hy_n1 : C.IsFixed (j + k) (by omega) y :=
          Ω.isFixed_congr_idx (by omega) (by omega) (by omega)
            (C.isFixedAbove_rInv (by omega) hw_above hw_inv (n + 1) (by omega) (by omega))
        rcases C.isRiInvPair_rInv (by omega) hw_inv with ⟨hwy, hyw, hcomp1, hcomp2⟩
        exact ⟨_, hz₀_eq ▸
          (⟨Ω.composable_invSymcomp_within hj (by omega) (by omega) hw_n1 hy_n1 hwy,
            Ω.composable_invSymcomp_within hj (by omega) (by omega) hy_n1 hw_n1 hyw,
            (Ω.invSymcomp_comp_within (i := j) (j := k) (m := m) hj (by omega) (by omega)
              hw_n1 hy_n1 hwy).symm.trans ((congrArg _ hcomp1).trans (Ω.face_invSymcomp_within
                (m := m + 1) (i := j) (j := k) hj (by omega) (by omega) false hw_n1).symm),
            (Ω.invSymcomp_comp_within (i := j) (j := k) (m := m) hj (by omega) (by omega)
              hy_n1 hw_n1 hyw).symm.trans ((congrArg _ hcomp2).trans (Ω.face_invSymcomp_within
                (m := m + 1) (i := j) (j := k) hj (by omega) (by omega) true hw_n1).symm)⟩ :
            C.IsRiInvPair (m + 1) hi (Ω.invSymcomp j hj k w) (Ω.invSymcomp j hj k y))⟩
      · have hw_inv := isRiInv_of_isFixedAbove_of_isOmegaZero h0 n hw_above i hi
        set y := C.rInv i hi w
        have hy_n1 : C.IsFixed (j + k) (by omega) y :=
          Ω.isFixed_congr_idx (by omega) (by omega) (by omega)
            (C.isFixedAbove_rInv hi hw_above hw_inv (n + 1) (by omega) (by omega))
        rcases C.isRiInvPair_rInv hi hw_inv with ⟨hwy, hyw, hcomp1, hcomp2⟩
        exact ⟨_, hz₀_eq ▸ (⟨Ω.composable_invSymcomp_lt hj hi hgt hw_n1 hy_n1 hwy,
          Ω.composable_invSymcomp_lt hj hi hgt hy_n1 hw_n1 hyw,
          (Ω.invSymcomp_comp_lt hj hi hgt hw_n1 hy_n1 hwy).symm.trans ((congrArg _ hcomp1).trans
            (Ω.face_invSymcomp_lt hi hj hgt k false hw_n1).symm),
          (Ω.invSymcomp_comp_lt hj hi hgt hy_n1 hw_n1 hyw).symm.trans ((congrArg _ hcomp2).trans
            (Ω.face_invSymcomp_lt hi hj hgt k true hw_n1).symm)⟩ :
          C.IsRiInvPair i hi (Ω.invSymcomp j hj k w) (Ω.invSymcomp j hj k y))⟩

end SingleSetCubOmegaConnCatBase

namespace SingleSetCubOmegaConnCat

variable {S : Type u} (C : SingleSetCubOmegaConnCat S)

/-- Two-sided $r_i$-inverse predicate in direction $i \ge 1$. -/
abbrev IsRiInvPair (i : ℕ) (hi : 1 ≤ i) (x y : S) : Prop :=
  C.toSingleSetCubOmegaConnCatBase.IsRiInvPair i hi x y
/-- $r_i$-invertibility predicate in direction $i \ge 1$. -/
abbrev IsRiInv (i : ℕ) (hi : 1 ≤ i) (x : S) : Prop :=
  C.toSingleSetCubOmegaConnCatBase.IsRiInv i hi x
/-- Chosen $r_i$-inverse $r_i x$ in direction $i \ge 1$. -/
noncomputable abbrev rInv (i : ℕ) (hi : 1 ≤ i) (x : S) : S :=
  C.toSingleSetCubOmegaConnCatBase.rInv i hi x
/-- Shell $r_i$-invertibility predicate in direction $i \ge 1$. -/
abbrev HasRiInvShell (n i : ℕ) (hi : 1 ≤ i) (x : S) : Prop :=
  C.toSingleSetCubOmegaConnCatBase.HasRiInvShell n i hi x
/-- Property of being a single-set cubical $(\omega, p)$-category. -/
abbrev IsOmegaPCat (p : ℕ) : Prop := C.toSingleSetCubOmegaConnCatBase.IsOmegaPCat p

namespace Morphism

variable {T : Type v} {C : SingleSetCubOmegaConnCat S} {D : SingleSetCubOmegaConnCat T}

/-- Morphisms in $\SinCatG{\omega}$ preserve $r_i$-inverse pairs. -/
lemma map_isRiInvPair (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (h : C.IsRiInvPair i hi x y) : D.IsRiInvPair i hi (f.toFun x) (f.toFun y) :=
  let ⟨hxy, hyx, hc1, hc2⟩ := h; let mf := f.toMorphism
  ⟨mf.map_composable hi hxy, mf.map_composable hi hyx,
    (mf.map_comp i hi hxy _).symm.trans
      ((congrArg f.toFun hc1).trans (mf.map_face i hi false x)),
    (mf.map_comp i hi hyx _).symm.trans
      ((congrArg f.toFun hc2).trans (mf.map_face i hi true x))⟩
/-- Morphisms in $\SinCatG{\omega}$ preserve $r_i$-invertibility. -/
lemma map_isRiInv (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsRiInv i hi x) :
    D.IsRiInv i hi (f.toFun x) :=
  ⟨_, f.map_isRiInvPair hi (C.toSingleSetCubOmegaConnCatBase.isRiInvPair_rInv hi hx)⟩
/-- Morphisms in $\SinCatG{\omega}$ preserve chosen $r_i$-inverses on $r_i$-invertible cells. -/
lemma map_rInv (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsRiInv i hi x) :
    f.toFun (C.rInv i hi x) = D.rInv i hi (f.toFun x) :=
  D.toSingleSetCubOmegaConnCatBase.eq_rInv_of_isRiInvPair hi
    (f.map_isRiInvPair hi (C.toSingleSetCubOmegaConnCatBase.isRiInvPair_rInv hi hx))

end Morphism

end SingleSetCubOmegaConnCat

/-- Single-set cubical $(\omega, p)$-category with connections (`SSS:DefInverse`). -/
@[ext]
structure SingleSetCubOmegaInvCat (p : ℕ) (S : Type u) extends SingleSetCubOmegaConnCat S where
  /-- Every cell in $\Scal^{>n}$ ($n > p$) with an $r_i$-invertible $(n-1)$-shell is
  $r_i$-invertible. -/
  isOmegaP' : toSingleSetCubOmegaConnCatBase.IsOmegaPCat p

namespace SingleSetCubOmegaInvCat

variable {p : ℕ} {S : Type u} (C : SingleSetCubOmegaInvCat p S)

/-- Face map $\delta_i^\alpha : S \to S$ in direction $i \ge 1$. -/
abbrev face (i : ℕ) (hi : 1 ≤ i) (α : Bool) (x : S) : S :=
  C.toSingleSetCubOmegaConnCatBase.face i hi α x
/-- Composability predicate $\Delta_i(x, y)$ in direction $i \ge 1$. -/
abbrev Composable (i : ℕ) (hi : 1 ≤ i) (x y : S) : Prop :=
  C.toSingleSetCubOmegaConnCatBase.Composable i hi x y
/-- Partial composition $x \circ_i y$ in direction $i \ge 1$. -/
noncomputable abbrev comp (i : ℕ) (hi : 1 ≤ i) (x y : S) (h : C.Composable i hi x y) : S :=
  C.toSingleSetCubOmegaConnCatBase.comp i hi x y h
/-- Fixed-point predicate $x \in \Scal^i$ in direction $i \ge 1$. -/
abbrev IsFixed (i : ℕ) (hi : 1 ≤ i) (x : S) : Prop :=
  C.toSingleSetCubOmegaConnCatBase.IsFixed i hi x
/-- Upper fixed-point predicate $x \in \Scal^{>n}$. -/
abbrev IsFixedAbove (n : ℕ) (x : S) : Prop := C.toSingleSetCubOmegaConnCatBase.IsFixedAbove n x
/-- Two-sided $r_i$-inverse predicate in direction $i \ge 1$. -/
abbrev IsRiInvPair (i : ℕ) (hi : 1 ≤ i) (x y : S) : Prop :=
  C.toSingleSetCubOmegaConnCatBase.IsRiInvPair i hi x y
/-- $r_i$-invertibility predicate in direction $i \ge 1$. -/
abbrev IsRiInv (i : ℕ) (hi : 1 ≤ i) (x : S) : Prop :=
  C.toSingleSetCubOmegaConnCatBase.IsRiInv i hi x
/-- Chosen $r_i$-inverse $r_i x$ in direction $i \ge 1$. -/
noncomputable abbrev rInv (i : ℕ) (hi : 1 ≤ i) (x : S) : S :=
  C.toSingleSetCubOmegaConnCatBase.rInv i hi x
/-- Shell $r_i$-invertibility predicate in direction $i \ge 1$. -/
abbrev HasRiInvShell (n i : ℕ) (hi : 1 ≤ i) (x : S) : Prop :=
  C.toSingleSetCubOmegaConnCatBase.HasRiInvShell n i hi x

lemma isOmegaP : C.toSingleSetCubOmegaConnCatBase.IsOmegaPCat p := C.isOmegaP'
lemma face_rInv_self {i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S} (hx : C.IsRiInv i hi x) :
    C.face i hi α (C.rInv i hi x) = C.face i hi (!α) x :=
  C.toSingleSetCubOmegaConnCatBase.face_rInv_self hi α hx
lemma isRiInv_face_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (α : Bool) {x : S}
    (hx : C.IsRiInv i hi x) : C.IsRiInv i hi (C.face j hj α x) :=
  C.toSingleSetCubOmegaConnCatBase.isRiInv_face_ne hi hj hji α hx
lemma face_rInv_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (α : Bool) {x : S}
    (hx : C.IsRiInv i hi x) : C.face j hj α (C.rInv i hi x) = C.rInv i hi (C.face j hj α x) :=
  C.toSingleSetCubOmegaConnCatBase.face_rInv_ne hi hj hji α hx
lemma isRiInv_comp_self {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable i hi x y) :
    C.IsRiInv i hi (C.comp i hi x y h) :=
  C.toSingleSetCubOmegaConnCatBase.isRiInv_comp_self hi hx hy h
lemma rInv_comp_self {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable i hi x y)
    (h' : C.Composable i hi (C.rInv i hi y) (C.rInv i hi x) :=
      C.toSingleSetCubOmegaConnCatBase.composable_rInv_symm hi hx hy h) :
    C.rInv i hi (C.comp i hi x y h) = C.comp i hi (C.rInv i hi y) (C.rInv i hi x) h' :=
  C.toSingleSetCubOmegaConnCatBase.rInv_comp_self hi hx hy h h'
lemma isRiInv_comp_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable j hj x y) :
    C.IsRiInv i hi (C.comp j hj x y h) :=
  C.toSingleSetCubOmegaConnCatBase.isRiInv_comp_ne hi hj hji hx hy h
lemma rInv_comp_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) {x y : S}
    (hx : C.IsRiInv i hi x) (hy : C.IsRiInv i hi y) (h : C.Composable j hj x y)
    (h' : C.Composable j hj (C.rInv i hi x) (C.rInv i hi y) :=
      C.toSingleSetCubOmegaConnCatBase.composable_rInv_ne hi hj hji hx hy h) :
    C.rInv i hi (C.comp j hj x y h) = C.comp j hj (C.rInv i hi x) (C.rInv i hi y) h' :=
  C.toSingleSetCubOmegaConnCatBase.rInv_comp_ne hi hj hji hx hy h h'
lemma rInv_sym_pred {i : ℕ} (hi2 : 2 ≤ i) {x : S} (hx : C.IsFixed (i - 1) (by omega) x) :
    C.rInv i (by omega) (C.sym (i - 1) (by omega) x) = C.sym (i - 1) (by omega) x :=
  C.toSingleSetCubOmegaConnCatBase.rInv_sym_pred hi2 hx
lemma isRiInv_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (hji1 : j + 1 ≠ i)
    {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) : C.IsRiInv i hi (C.sym j hj x) :=
  C.toSingleSetCubOmegaConnCatBase.isRiInv_sym_ne hi hj hji hji1 hxj hxi
lemma rInv_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (hji1 : j + 1 ≠ i)
    {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) :
    C.rInv i hi (C.sym j hj x) = C.sym j hj (C.rInv i hi x) :=
  C.toSingleSetCubOmegaConnCatBase.rInv_sym_ne hi hj hji hji1 hxj hxi
lemma rInv_invSym_self {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed (i + 1) (by omega) x) :
    C.rInv i hi (C.invSym i hi x) = C.invSym i hi x :=
  C.toSingleSetCubOmegaConnCatBase.rInv_invSym_self hi hx
lemma isRiInv_invSym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (hji1 : j + 1 ≠ i)
    {x : S} (hxj : C.IsFixed (j + 1) (by omega) x) (hxi : C.IsRiInv i hi x) :
    C.IsRiInv i hi (C.invSym j hj x) :=
  C.toSingleSetCubOmegaConnCatBase.isRiInv_invSym_ne hi hj hji hji1 hxj hxi
lemma rInv_invSym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji : j ≠ i) (hji1 : j + 1 ≠ i)
    {x : S} (hxj : C.IsFixed (j + 1) (by omega) x) (hxi : C.IsRiInv i hi x) :
    C.rInv i hi (C.invSym j hj x) = C.invSym j hj (C.rInv i hi x) :=
  C.toSingleSetCubOmegaConnCatBase.rInv_invSym_ne hi hj hji hji1 hxj hxi
lemma isRiInv_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (hij1 : i ≠ j + 1)
    (α : Bool) {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) :
    C.IsRiInv i hi (C.conn j hj α x) :=
  C.toSingleSetCubOmegaConnCatBase.isRiInv_conn_ne hi hj hij hij1 α hxj hxi
lemma rInv_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (hij1 : i ≠ j + 1)
    (α : Bool) {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsRiInv i hi x) :
    C.rInv i hi (C.conn j hj α x) = C.conn j hj α (C.rInv i hi x) :=
  C.toSingleSetCubOmegaConnCatBase.rInv_conn_ne hi hj hij hij1 α hxj hxi
lemma isFixedAbove_rInv {n i : ℕ} (hi : 1 ≤ i) {x : S}
    (hx : C.IsFixedAbove n x) (hinv : C.IsRiInv i hi x) : C.IsFixedAbove n (C.rInv i hi x) :=
  C.toSingleSetCubOmegaConnCatBase.isFixedAbove_rInv hi hx hinv

/-- `P:OmegaZeroInv`: every cell in a single-set cubical $(\omega, 0)$-category is
$r_i$-invertible in every direction $i \ge 1$. -/
lemma isRiInv_of_isOmegaZeroCat {S : Type u} (C : SingleSetCubOmegaInvCat 0 S)
    (x : S) (i : ℕ) (hi : 1 ≤ i) : C.IsRiInv i hi x := by
  obtain ⟨n, hn⟩ := C.toSingleSetCubOmegaCat.finite_dim x
  exact C.toSingleSetCubOmegaConnCatBase.isRiInv_of_isFixedAbove_of_isOmegaZero
    C.isOmegaP' n hn i hi

/-- Bundled object of $\SinCatG{(\omega, p)}$ of single-set cubical $(\omega, p)$-categories. -/
structure Obj (p : ℕ) : Type (u + 1) where
  /-- Underlying set of cells. -/
  Carrier : Type u
  /-- Single-set cubical $(\omega, p)$-category structure on `Carrier`. -/
  str : SingleSetCubOmegaInvCat p Carrier

/-- Category instance on single-set cubical $(\omega, p)$-categories. -/
instance (p : ℕ) : CategoryTheory.Category (Obj.{u} p) where
  Hom A B := SingleSetCubOmegaConnCat.Morphism A.str.toSingleSetCubOmegaConnCat
    B.str.toSingleSetCubOmegaConnCat
  id A := SingleSetCubOmegaConnCat.Morphism.id A.str.toSingleSetCubOmegaConnCat
  comp f g := SingleSetCubOmegaConnCat.Morphism.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

end SingleSetCubOmegaInvCat

/-! ### Finite $N$ Inverses, $(N, p)$-Categories, and Truncations -/

namespace SingleSetCubNConnCat

variable {N : ℕ} {S : Type u} (C : SingleSetCubNConnCat N S)

/-- Two-sided $r_i$-inverse predicate in direction $1 \le i \le N$. -/
def IsRiInvPair (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x y : S) : Prop :=
  ∃ (hxy : C.Composable i hi hiN x y) (hyx : C.Composable i hi hiN y x),
    C.comp i hi hiN x y hxy = C.face i hi hiN false x ∧
      C.comp i hi hiN y x hyx = C.face i hi hiN true x

/-- $r_i$-invertibility predicate in direction $1 \le i \le N$. -/
def IsRiInv (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) : Prop :=
  ∃ y : S, C.IsRiInvPair i hi hiN x y
lemma isRiInvPair_symm {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x y : S}
    (h : C.IsRiInvPair i hi hiN x y) : C.IsRiInvPair i hi hiN y x :=
  let ⟨hxy, hyx, h1, h2⟩ := h
  ⟨hyx, hxy, h2.trans ((C.composable_iff i hi hiN x y).mp hxy),
    h1.trans ((C.composable_iff i hi hiN y x).mp hyx).symm⟩
/-- Uniqueness of $r_i$-inverses in a single-set cubical $N$-category. -/
lemma riInv_unique {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x y₁ y₂ : S}
    (h1 : C.IsRiInvPair i hi hiN x y₁) (h2 : C.IsRiInvPair i hi hiN x y₂) : y₁ = y₂ :=
  let ⟨_, h11, _, hc1'⟩ := h1; let ⟨h22, _, hc2, _⟩ := h2
  singleSetCat_riInv_unique (C.cat i hi hiN) h11 hc1' h22 hc2

/-- Chosen $r_i$-inverse $r_i x$ in direction $1 \le i \le N$. -/
noncomputable def rInv (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) : S := by
  classical exact if h : C.IsRiInv i hi hiN x then h.choose else x
lemma isRiInvPair_rInv {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsRiInv i hi hiN x) : C.IsRiInvPair i hi hiN x (C.rInv i hi hiN x) := by
  classical simpa only [rInv, hx, ↓reduceDIte] using hx.choose_spec
lemma eq_rInv_of_isRiInvPair {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x y : S}
    (h : C.IsRiInvPair i hi hiN x y) : y = C.rInv i hi hiN x :=
  C.riInv_unique hi hiN h (C.isRiInvPair_rInv hi hiN ⟨y, h⟩)
lemma rInv_eq_of_isRiInvPair {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x y : S}
    (h : C.IsRiInvPair i hi hiN x y) : C.rInv i hi hiN x = y :=
  (C.eq_rInv_of_isRiInvPair hi hiN h).symm
lemma isRiInv_rInv {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsRiInv i hi hiN x) : C.IsRiInv i hi hiN (C.rInv i hi hiN x) :=
  ⟨x, C.isRiInvPair_symm hi hiN (C.isRiInvPair_rInv hi hiN hx)⟩
lemma rInv_rInv {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsRiInv i hi hiN x) : C.rInv i hi hiN (C.rInv i hi hiN x) = x :=
  C.rInv_eq_of_isRiInvPair hi hiN (C.isRiInvPair_symm hi hiN (C.isRiInvPair_rInv hi hiN hx))
lemma isRiInvPair_self_of_isFixed {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsFixed i hi hiN x) : C.IsRiInvPair i hi hiN x x :=
  let ⟨hxx, h1, h2⟩ := singleSetCat_isRiInvPair_self_of_isFixed (C.cat i hi hiN) hx
  ⟨hxx, hxx, h1, h2⟩
lemma isRiInv_of_isFixed {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsFixed i hi hiN x) : C.IsRiInv i hi hiN x :=
  ⟨x, C.isRiInvPair_self_of_isFixed hi hiN hx⟩
lemma rInv_of_isFixed {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsFixed i hi hiN x) : C.rInv i hi hiN x = x :=
  C.rInv_eq_of_isRiInvPair hi hiN (C.isRiInvPair_self_of_isFixed hi hiN hx)

lemma isFixedAbove_rInv {n i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsFixedAbove n x) (hinv : C.IsRiInv i hi hiN x) :
    C.IsFixedAbove n (C.rInv i hi hiN x) := by
  by_cases hni : n < i
  · rw [C.rInv_of_isFixed hi hiN (hx i hni hi hiN)]; exact hx
  · intro m hm hm1 hmN
    have hmi : m ≠ i := by omega
    rcases C.isRiInvPair_rInv hi hiN hinv with ⟨hxy, hyx, hc1, hc2⟩
    let Nc := C.toSingleSetCubNCat; set y := C.rInv i hi hiN x; let f := C.face m hm1 hmN false
    have h1 : C.Composable i hi hiN (f x) (f y) := (C.composable_iff i hi hiN _ _).mpr <|
      (Nc.face_comm hi hiN hm1 hmN hmi.symm true false x).trans <|
        (congrArg f ((C.composable_iff i hi hiN x y).mp hxy)).trans
        (Nc.face_comm hi hiN hm1 hmN hmi.symm false false y).symm
    have h2 : C.Composable i hi hiN (f y) (f x) := (C.composable_iff i hi hiN _ _).mpr <|
      (Nc.face_comm hi hiN hm1 hmN hmi.symm true false y).trans <|
        (congrArg f ((C.composable_iff i hi hiN y x).mp hyx)).trans
        (Nc.face_comm hi hiN hm1 hmN hmi.symm false false x).symm
    have hpair : C.IsRiInvPair i hi hiN (f x) (f y) := ⟨h1, h2,
      (Nc.face_comp hm1 hmN hi hiN hmi false hxy h1).symm.trans ((congrArg f hc1).trans
        (Nc.face_comm hm1 hmN hi hiN hmi false false x)),
      (Nc.face_comp hm1 hmN hi hiN hmi false hyx h2).symm.trans ((congrArg f hc2).trans
        (Nc.face_comm hm1 hmN hi hiN hmi false true x))⟩
    rw [show f x = x from hx m hm hm1 hmN] at hpair
    exact (C.isFixed_iff m hm1 hmN y).mpr (C.eq_rInv_of_isRiInvPair hi hiN hpair)

/-- Shell $r_i$-invertibility in a single-set cubical $N$-category. -/
def HasRiInvShell (n i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) : Prop :=
  ∀ (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N), j ≤ n → j ≠ i → ∀ α : Bool,
    C.IsRiInv i hi hiN (C.face j hj hjN α x)

/-- Property of being a single-set cubical $(N, p)$-category. -/
def IsNPCat (p : ℕ) : Prop :=
  ∀ (n : ℕ), p < n → ∀ (hnN : n ≤ N) (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n),
    ∀ {x : S}, C.IsFixedAbove n x → C.HasRiInvShell n i hi (hin.trans hnN) x →
      C.IsRiInv i hi (hin.trans hnN) x

namespace Morphism

variable {T : Type v} {C : SingleSetCubNConnCat N S} {D : SingleSetCubNConnCat N T}

/-- Morphisms in $\SinCatG{N}$ preserve $r_i$-inverse pairs. -/
lemma map_isRiInvPair (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x y : S}
    (h : C.IsRiInvPair i hi hiN x y) : D.IsRiInvPair i hi hiN (f.toFun x) (f.toFun y) :=
  let ⟨hxy, hyx, hc1, hc2⟩ := h; let mf := f.toMorphism
  ⟨mf.map_composable hi hiN hxy, mf.map_composable hi hiN hyx,
    (mf.map_comp i hi hiN hxy _).symm.trans
      ((congrArg f.toFun hc1).trans (mf.map_face i hi hiN false x)),
    (mf.map_comp i hi hiN hyx _).symm.trans
      ((congrArg f.toFun hc2).trans (mf.map_face i hi hiN true x))⟩
/-- Morphisms in $\SinCatG{N}$ preserve $r_i$-invertibility. -/
lemma map_isRiInv (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsRiInv i hi hiN x) : D.IsRiInv i hi hiN (f.toFun x) :=
  ⟨_, f.map_isRiInvPair hi hiN (C.isRiInvPair_rInv hi hiN hx)⟩
/-- Morphisms in $\SinCatG{N}$ preserve chosen $r_i$-inverses on $r_i$-invertible cells. -/
lemma map_rInv (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsRiInv i hi hiN x) : f.toFun (C.rInv i hi hiN x) = D.rInv i hi hiN (f.toFun x) :=
  D.eq_rInv_of_isRiInvPair hi hiN (f.map_isRiInvPair hi hiN (C.isRiInvPair_rInv hi hiN hx))

end Morphism

end SingleSetCubNConnCat

/-- Single-set cubical $(N, p)$-category with connections (`SSS:DefInverse`). -/
@[ext]
structure SingleSetCubNInvCat (N p : ℕ) (S : Type u) extends SingleSetCubNConnCat N S where
  /-- Every cell in $\Scal^{n+1,\dots,N}$ ($p < n \le N$) with an $r_i$-invertible
  $(n-1)$-shell is $r_i$-invertible. -/
  isNP' : toSingleSetCubNConnCat.IsNPCat p

namespace SingleSetCubNInvCat

variable {N p : ℕ} {S : Type u} (C : SingleSetCubNInvCat N p S)

/-- Two-sided $r_i$-inverse predicate in direction $1 \le i \le N$. -/
abbrev IsRiInvPair (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x y : S) : Prop :=
  C.toSingleSetCubNConnCat.IsRiInvPair i hi hiN x y
/-- $r_i$-invertibility predicate in direction $1 \le i \le N$. -/
abbrev IsRiInv (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) : Prop :=
  C.toSingleSetCubNConnCat.IsRiInv i hi hiN x
/-- Chosen $r_i$-inverse $r_i x$ in direction $1 \le i \le N$. -/
noncomputable abbrev rInv (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) : S :=
  C.toSingleSetCubNConnCat.rInv i hi hiN x
/-- Shell $r_i$-invertibility predicate in direction $1 \le i \le N$. -/
abbrev HasRiInvShell (n i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) : Prop :=
  C.toSingleSetCubNConnCat.HasRiInvShell n i hi hiN x

lemma isNP : C.toSingleSetCubNConnCat.IsNPCat p := C.isNP'

/-- Bundled object of $\SinCatG{(N, p)}$ of single-set cubical $(N, p)$-categories. -/
structure Obj (N p : ℕ) : Type (u + 1) where
  /-- Underlying set of cells. -/
  Carrier : Type u
  /-- Single-set cubical $(N, p)$-category structure on `Carrier`. -/
  str : SingleSetCubNInvCat N p Carrier

/-- Category instance on single-set cubical $(N, p)$-categories. -/
instance (N p : ℕ) : CategoryTheory.Category (Obj.{u} N p) where
  Hom A B := SingleSetCubNConnCat.Morphism A.str.toSingleSetCubNConnCat
    B.str.toSingleSetCubNConnCat
  id A := SingleSetCubNConnCat.Morphism.id A.str.toSingleSetCubNConnCat
  comp f g := SingleSetCubNConnCat.Morphism.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

private lemma truncN_comp_val {M N : ℕ} (hMN : M ≤ N) {S : Type u}
    (C : SingleSetCubNConnCat N S) {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M)
    {x y : {x : S // C.IsFixedAbove M x}} (h : (C.truncStr hMN).Composable i hi hiM x y) :
    ∃ hc : C.Composable i hi (hiM.trans hMN) x.1 y.1,
      ((C.truncStr hMN).comp i hi hiM x y h).1 = C.comp i hi (hiM.trans hMN) x.1 y.1 hc :=
  let hf := fun α _ hx ↦ C.toSingleSetCubNCat.isFixedAbove_face hMN hi hiM α hx
  let hc := fun _ _ h hx hy ↦ C.toSingleSetCubNCat.isFixedAbove_comp hMN hi hiM hx hy h
  ⟨restrictSingleSetCat_composable (C.cat i hi (hiM.trans hMN)) (C.IsFixedAbove M) hf hc h,
    restrictSingleSetCat_comp (C.cat i hi (hiM.trans hMN)) (C.IsFixedAbove M) hf hc h⟩

/-- Truncation functor $U^N_M : \SinCatG{(N, p)} \to \SinCatG{(M, p)}$ for $M \le N$. -/
noncomputable def truncNInvCat {M N : ℕ} (p : ℕ) (hMN : M ≤ N) : Obj.{u} N p ⥤ Obj.{u} M p where
  obj A := ⟨{x : A.Carrier // A.str.IsFixedAbove M x},
    ⟨A.str.toSingleSetCubNConnCat.truncStr hMN, fun n hpn hnM i hi hin {x} hx_fix hx_shell ↦ by
      let C := A.str.toSingleSetCubNConnCat; let T := C.truncStr hMN
      have hxC : C.IsFixedAbove n x.1 := fun k hnk hk1 hkN ↦
        if hkM : k ≤ M then Subtype.ext_iff.mp (hx_fix k hnk hk1 hkM)
        else x.2 k (by omega) hk1 hkN
      have hinv := A.str.isNP' n hpn (hnM.trans hMN) i hi hin hxC fun j hj _ hjn hji α ↦ by
        rcases hx_shell j hj (hjn.trans hnM) hjn hji α with ⟨y, hy1, hy2, hc1, hc2⟩
        exact ⟨y.1, trunc_isRiInv_proj (C.cat i hi _) (T.cat i hi (hin.trans hnM))
          (fun _ _ ↦ rfl) (fun h ↦ truncN_comp_val hMN _ hi (hin.trans hnM) h) hy1 hy2 hc1 hc2⟩
      rcases C.isRiInvPair_rInv hi ((hin.trans hnM).trans hMN) hinv with ⟨hxy, hyx, hc1, hc2⟩
      exact ⟨_, trunc_isRiInv_of_pair (C.cat i hi _) (T.cat i hi (hin.trans hnM))
        (fun _ _ ↦ rfl) (fun h ↦ truncN_comp_val hMN _ hi (hin.trans hnM) h)
        (C.isFixedAbove_rInv hi _ x.2 hinv) hxy hyx hc1 hc2⟩⟩⟩
  map f := (SingleSetCubNConnCat.truncNConnCat hMN).map (X := ⟨_, _⟩) (Y := ⟨_, _⟩) f
  map_id _ := SingleSetCubNConnCat.Morphism.ext rfl
  map_comp _ _ := SingleSetCubNConnCat.Morphism.ext rfl

end SingleSetCubNInvCat

namespace SingleSetCubOmegaInvCat

private lemma truncOmega_comp_val (M : ℕ) {S : Type u} (C : SingleSetCubOmegaConnCat S)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M)
    {x y : {x : S // C.toSingleSetCubOmegaCat.IsFixedAbove M x}}
    (h : (C.truncStr M).Composable i hi hiM x y) :
    ∃ hc : C.toSingleSetCubOmegaCat.Composable i hi x.1 y.1,
      ((C.truncStr M).comp i hi hiM x y h).1 = C.toSingleSetCubOmegaCat.comp i hi x.1 y.1 hc :=
  let hf := fun α _ hx ↦ C.toSingleSetCubOmegaCat.isFixedAbove_face hi α hx
  let hc := fun _ _ h hx hy ↦ C.toSingleSetCubOmegaCat.isFixedAbove_comp hi hx hy h
  ⟨restrictSingleSetCat_composable (C.cat i hi) (C.toSingleSetCubOmegaCat.IsFixedAbove M) hf hc h,
    restrictSingleSetCat_comp (C.cat i hi) (C.toSingleSetCubOmegaCat.IsFixedAbove M) hf hc h⟩

/-- Truncation functor $U_M : \SinCatG{(\omega, p)} \to \SinCatG{(M, p)}$. -/
noncomputable def truncOmegaInvCat (M p : ℕ) : Obj.{u} p ⥤ SingleSetCubNInvCat.Obj.{u} M p where
  obj A := ⟨{x : A.Carrier // A.str.toSingleSetCubOmegaCat.IsFixedAbove M x},
    ⟨A.str.toSingleSetCubOmegaConnCat.truncStr M, fun n hpn hnM i hi hin {x} hx_fix hx_shell ↦ by
      let C := A.str.toSingleSetCubOmegaConnCatBase
      let T := A.str.toSingleSetCubOmegaConnCat.truncStr M
      have hxC : C.IsFixedAbove n x.1 := fun k hnk hk1 ↦
        if hkM : k ≤ M then Subtype.ext_iff.mp (hx_fix k hnk hk1 hkM)
        else x.2 k (by omega) hk1
      have hinv := A.str.isOmegaP' n hpn i hi hin hxC fun j hj hjn hji α ↦ by
        rcases hx_shell j hj (hjn.trans hnM) hjn hji α with ⟨y, hy1, hy2, hc1, hc2⟩
        exact ⟨y.1, trunc_isRiInv_proj (C.cat i hi) (T.cat i hi (hin.trans hnM))
          (fun _ _ ↦ rfl) (fun h ↦ truncOmega_comp_val M _ hi (hin.trans hnM) h)
          hy1 hy2 hc1 hc2⟩
      rcases C.isRiInvPair_rInv hi hinv with ⟨hxy, hyx, hc1, hc2⟩
      exact ⟨_, trunc_isRiInv_of_pair (C.cat i hi) (T.cat i hi (hin.trans hnM))
        (fun _ _ ↦ rfl) (fun h ↦ truncOmega_comp_val M _ hi (hin.trans hnM) h)
        (C.isFixedAbove_rInv hi x.2 hinv) hxy hyx hc1 hc2⟩⟩⟩
  map f := (SingleSetCubOmegaConnCat.truncOmegaConnCat M).map (X := ⟨_, _⟩) (Y := ⟨_, _⟩) f
  map_id _ := SingleSetCubNConnCat.Morphism.ext rfl
  map_comp _ _ := SingleSetCubNConnCat.Morphism.ext rfl

end SingleSetCubOmegaInvCat

end Papers.arxiv_2401_10553
