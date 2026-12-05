module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v1), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10553.SingleSetCubicalProps

/-!
# Iterated Symmetry Compatibility and Braiding Laws

This module develops face, composition, and braiding compatibility laws for the iterated
symmetry and reverse-symmetry operations `symcomp` ($\Sigma$) and `invSymcomp` ($\Theta$) on
single-set cubical $\omega$-categories from Malbos, Massacrier, and Struth (`arXiv:2401.10553v1`,
Section 4.4 and Appendix A.1–A.2).

## Main declarations

- `SingleSetCubOmegaCat.face_symcomp_lt`, `face_symcomp_gt`, `face_symcomp_within`
- `SingleSetCubOmegaCat.face_invSymcomp_lt`, `face_invSymcomp_gt`, `face_invSymcomp_within`
- `SingleSetCubOmegaCat.symcomp_comp_lt`, `symcomp_comp_gt`, `symcomp_comp_within`
- `SingleSetCubOmegaCat.invSymcomp_comp_lt`, `invSymcomp_comp_gt`, `invSymcomp_comp_within`
- `SingleSetCubOmegaCat.symcomp_braid`, `symcomp_invSymcomp_braid`, `invSymcomp_braid`
- `SingleSetCubOmegaCat.symcomp_invSymcomp_lt_eq`

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v1`, Sections 2.2, 4.4, and Appendix A.1–A.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

universe u

namespace SingleSetCubOmegaCat

variable {S : Type u} (C : SingleSetCubOmegaCat S)

lemma face_symcomp_lt {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (hmi : m < i) (j : ℕ) (α : Bool)
    {x : S} (hx : C.IsFixed i hi x) :
    C.face m hm α (C.symcomp i hi j x) = C.symcomp i hi j (C.face m hm α x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [symcomp_succ, symcomp_succ, C.face_sym_ne hm (j := i + j) (by omega) (by omega) (by omega)
      α (C.symcomp_isFixed hi j hx), ih]

lemma face_symcomp_gt {m i j : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (hjm : i + j < m) (α : Bool)
    {x : S} (hx : C.IsFixed i hi x) :
    C.face m hm α (C.symcomp i hi j x) = C.symcomp i hi j (C.face m hm α x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [symcomp_succ, symcomp_succ, C.face_sym_ne hm (j := i + j) (by omega) (by omega) (by omega)
      α (C.symcomp_isFixed hi j hx), ih (by omega)]

lemma face_symcomp_within {m i j : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (him : i ≤ m) (hmj : m < i + j)
    (α : Bool) {x : S} (hx : C.IsFixed i hi x) :
    C.face m hm α (C.symcomp i hi j x) =
      C.symcomp i hi j (C.face (m + 1) (by omega) α x) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [symcomp_succ, symcomp_succ]
    rcases Nat.eq_or_lt_of_le (by omega : m ≤ i + j) with hmeq | hlt
    · rw [C.face_congr_idx (i := m) (j := i + j) hm (by omega) hmeq,
        C.face_sym_eq (j := i + j) (by omega) α (C.symcomp_isFixed hi j hx),
        C.face_symcomp_gt (m := i + j + 1) (by omega) hi (by omega) α hx,
        C.face_congr_idx (i := i + j + 1) (j := m + 1) (by omega) (by omega) (by omega)]
    · rw [C.face_sym_ne hm (j := i + j) (by omega) (by omega) (by omega) α
        (C.symcomp_isFixed hi j hx), ih hlt]

lemma face_invSymcomp_lt {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (hmi : m < i) (j : ℕ) (α : Bool)
    {y : S} (hy : C.IsFixed (i + j) (by omega) y) :
    C.face m hm α (C.invSymcomp i hi j y) = C.invSymcomp i hi j (C.face m hm α y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [invSymcomp_succ, invSymcomp_succ, ih (C.invSym_fixed (i := i + j) (by omega) hy),
      C.face_invSym_ne hm (j := i + j) (by omega) (by omega) (by omega) α hy]

lemma face_invSymcomp_gt {m i j : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (hjm : i + j < m) (α : Bool)
    {y : S} (hy : C.IsFixed (i + j) (by omega) y) :
    C.face m hm α (C.invSymcomp i hi j y) = C.invSymcomp i hi j (C.face m hm α y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [invSymcomp_succ, invSymcomp_succ, ih (by omega) (C.invSym_fixed (i := i + j) (by omega) hy),
      C.face_invSym_ne hm (j := i + j) (by omega) (by omega) (by omega) α hy]

lemma face_invSymcomp_within {m i j : ℕ} (hi : 1 ≤ i) (him : i < m) (hmj : m ≤ i + j)
    (α : Bool) {y : S} (hy : C.IsFixed (i + j) (by omega) y) :
    C.face m (by omega) α (C.invSymcomp i hi j y) =
      C.invSymcomp i hi j (C.face (m - 1) (by omega) α y) := by
  induction j generalizing y with
  | zero => omega
  | succ j ih =>
    rw [invSymcomp_succ, invSymcomp_succ]
    rcases Nat.eq_or_lt_of_le (by omega : m ≤ i + j + 1) with hmeq | hlt
    · rw [C.face_invSymcomp_gt (m := m) (by omega) hi (by omega) α
          (C.invSym_fixed (i := i + j) (by omega) hy),
        C.face_congr_idx (i := m) (j := i + j + 1) (by omega) (by omega) hmeq,
        C.face_invSym_succ (j := i + j) (by omega) α hy,
        C.face_congr_idx (i := i + j) (j := m - 1) (by omega) (by omega) (by omega)]
    · have hlt' : m ≤ i + j := by omega
      rw [ih hlt' (C.invSym_fixed (i := i + j) (by omega) hy),
        C.face_invSym_ne (by omega) (j := i + j) (by omega) (by omega) (by omega) α hy]

lemma composable_symcomp_lt {i j m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hmi : m < i) {x y : S}
    (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y) (h : C.Composable m hm x y) :
    C.Composable m hm (C.symcomp i hi j x) (C.symcomp i hi j y) := by
  rw [C.composable_iff, C.face_symcomp_lt hm hi hmi j true hx,
    C.face_symcomp_lt hm hi hmi j false hy]
  exact congrArg (C.symcomp i hi j) ((C.composable_iff m hm x y).mp h)

lemma symcomp_comp_lt {i j m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hmi : m < i) {x y : S}
    (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y) (h : C.Composable m hm x y) :
    C.symcomp i hi j (C.comp m hm x y h) =
      C.comp m hm (C.symcomp i hi j x) (C.symcomp i hi j y)
        (C.composable_symcomp_lt hi hm hmi hx hy h) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [symcomp_succ]
    rw [ih, C.sym_comp_ne (i := i + j) (by omega) hm (by omega) (by omega)
      (C.symcomp_isFixed hi j hx) (C.symcomp_isFixed hi j hy)]

lemma composable_symcomp_gt {i j m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hjm : i + j < m) {x y : S}
    (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y) (h : C.Composable m hm x y) :
    C.Composable m hm (C.symcomp i hi j x) (C.symcomp i hi j y) := by
  rw [C.composable_iff, C.face_symcomp_gt hm hi hjm true hx,
    C.face_symcomp_gt hm hi hjm false hy]
  exact congrArg (C.symcomp i hi j) ((C.composable_iff m hm x y).mp h)

lemma symcomp_comp_gt {i j m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hjm : i + j < m) {x y : S}
    (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y) (h : C.Composable m hm x y) :
    C.symcomp i hi j (C.comp m hm x y h) =
      C.comp m hm (C.symcomp i hi j x) (C.symcomp i hi j y)
        (C.composable_symcomp_gt hi hm hjm hx hy h) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [symcomp_succ]
    rw [ih (by omega), C.sym_comp_ne (i := i + j) (by omega) hm (by omega) (by omega)
      (C.symcomp_isFixed hi j hx) (C.symcomp_isFixed hi j hy)]

lemma composable_symcomp_within {i j m : ℕ} (hi : 1 ≤ i) (him : i < m) (hmj : m ≤ i + j)
    {x y : S} (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y)
    (h : C.Composable m (by omega) x y) :
    C.Composable (m - 1) (by omega) (C.symcomp i hi j x) (C.symcomp i hi j y) := by
  rw [C.composable_iff, C.face_symcomp_within (by omega) hi (by omega) (by omega) true hx,
    C.face_symcomp_within (by omega) hi (by omega) (by omega) false hy,
    C.face_congr_idx (i := m - 1 + 1) (j := m) (by omega) (by omega) (by omega) true x,
    C.face_congr_idx (i := m - 1 + 1) (j := m) (by omega) (by omega) (by omega) false y]
  exact congrArg (C.symcomp i hi j) ((C.composable_iff m (by omega) x y).mp h)

lemma symcomp_comp_within {i j m : ℕ} (hi : 1 ≤ i) (him : i < m) (hmj : m ≤ i + j)
    {x y : S} (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y)
    (h : C.Composable m (by omega) x y) :
    C.symcomp i hi j (C.comp m (by omega) x y h) =
      C.comp (m - 1) (by omega) (C.symcomp i hi j x) (C.symcomp i hi j y)
        (C.composable_symcomp_within hi him hmj hx hy h) := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [symcomp_succ]
    rcases Nat.eq_or_lt_of_le (by omega : m ≤ i + j + 1) with hmeq | hlt
    · subst hmeq
      have hc := C.symcomp_comp_gt (i := i) (j := j) (m := i + j + 1) hi (by omega) (by omega)
        hx hy h
      rw [hc, C.sym_comp_succ (i := i + j) (by omega) (C.symcomp_isFixed hi j hx)
        (C.symcomp_isFixed hi j hy)]
      exact (C.cat (i + j) (by omega)).comp_congr_cells rfl rfl _ _
    · have hlt' : m ≤ i + j := by omega
      rw [ih hlt', C.sym_comp_ne (i := i + j) (by omega) (j := m - 1) (by omega) (by omega)
        (by omega) (C.symcomp_isFixed hi j hx) (C.symcomp_isFixed hi j hy)]

lemma composable_invSymcomp_lt {i j m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hmi : m < i) {x y : S}
    (hx : C.IsFixed (i + j) (by omega) x) (hy : C.IsFixed (i + j) (by omega) y)
    (h : C.Composable m hm x y) :
    C.Composable m hm (C.invSymcomp i hi j x) (C.invSymcomp i hi j y) := by
  rw [C.composable_iff, C.face_invSymcomp_lt hm hi hmi j true hx,
    C.face_invSymcomp_lt hm hi hmi j false hy]
  exact congrArg (C.invSymcomp i hi j) ((C.composable_iff m hm x y).mp h)

lemma invSymcomp_comp_lt {i j m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hmi : m < i) {x y : S}
    (hx : C.IsFixed (i + j) (by omega) x) (hy : C.IsFixed (i + j) (by omega) y)
    (h : C.Composable m hm x y) :
    C.invSymcomp i hi j (C.comp m hm x y h) =
      C.comp m hm (C.invSymcomp i hi j x) (C.invSymcomp i hi j y)
        (C.composable_invSymcomp_lt hi hm hmi hx hy h) := by
  induction j generalizing x y with
  | zero => rfl
  | succ j ih =>
    simp only [invSymcomp_succ]
    rw [C.invSym_comp_ne (i := i + j) (by omega) hm (by omega) (by omega) hx hy h,
      ih (C.invSym_fixed (i := i + j) (by omega) hx) (C.invSym_fixed (i := i + j) (by omega) hy)]

lemma composable_invSymcomp_gt {i j m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hjm : i + j < m) {x y : S}
    (hx : C.IsFixed (i + j) (by omega) x) (hy : C.IsFixed (i + j) (by omega) y)
    (h : C.Composable m hm x y) :
    C.Composable m hm (C.invSymcomp i hi j x) (C.invSymcomp i hi j y) := by
  rw [C.composable_iff, C.face_invSymcomp_gt hm hi hjm true hx,
    C.face_invSymcomp_gt hm hi hjm false hy]
  exact congrArg (C.invSymcomp i hi j) ((C.composable_iff m hm x y).mp h)

lemma invSymcomp_comp_gt {i j m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hjm : i + j < m) {x y : S}
    (hx : C.IsFixed (i + j) (by omega) x) (hy : C.IsFixed (i + j) (by omega) y)
    (h : C.Composable m hm x y) :
    C.invSymcomp i hi j (C.comp m hm x y h) =
      C.comp m hm (C.invSymcomp i hi j x) (C.invSymcomp i hi j y)
        (C.composable_invSymcomp_gt hi hm hjm hx hy h) := by
  induction j generalizing x y with
  | zero => rfl
  | succ j ih =>
    simp only [invSymcomp_succ]
    rw [C.invSym_comp_ne (i := i + j) (by omega) hm (by omega) (by omega) hx hy h,
      ih (by omega) (C.invSym_fixed (i := i + j) (by omega) hx)
        (C.invSym_fixed (i := i + j) (by omega) hy)]

lemma composable_invSymcomp_within {i j m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hmj : m < i + j)
    {x y : S} (hx : C.IsFixed (i + j) (by omega) x) (hy : C.IsFixed (i + j) (by omega) y)
    (h : C.Composable m (by omega) x y) :
    C.Composable (m + 1) (by omega) (C.invSymcomp i hi j x) (C.invSymcomp i hi j y) := by
  rw [C.composable_iff, C.face_invSymcomp_within hi (by omega) (by omega) true hx,
    C.face_invSymcomp_within hi (by omega) (by omega) false hy]
  exact congrArg (C.invSymcomp i hi j) ((C.composable_iff m (by omega) x y).mp h)

lemma invSymcomp_comp_within {i j m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hmj : m < i + j)
    {x y : S} (hx : C.IsFixed (i + j) (by omega) x) (hy : C.IsFixed (i + j) (by omega) y)
    (h : C.Composable m (by omega) x y) :
    C.invSymcomp i hi j (C.comp m (by omega) x y h) =
      C.comp (m + 1) (by omega) (C.invSymcomp i hi j x) (C.invSymcomp i hi j y)
        (C.composable_invSymcomp_within hi him hmj hx hy h) := by
  induction j generalizing x y with
  | zero => omega
  | succ j ih =>
    simp only [invSymcomp_succ]
    rcases Nat.eq_or_lt_of_le (by omega : m ≤ i + j) with hmeq | hlt
    · subst hmeq
      rw [C.invSym_comp_eq (i := i + j) (by omega) hx hy h,
        C.invSymcomp_comp_gt hi (m := i + j + 1) (by omega) (by omega)
          (C.invSym_fixed (i := i + j) (by omega) hx)
          (C.invSym_fixed (i := i + j) (by omega) hy)]
    · rw [C.invSym_comp_ne (i := i + j) (by omega) (j := m) (by omega) (by omega) (by omega) hx
          hy h,
        ih hlt (C.invSym_fixed (i := i + j) (by omega) hx)
          (C.invSym_fixed (i := i + j) (by omega) hy)]

lemma sym_symcomp_braid {i p : ℕ} (hi : 1 ≤ i) (hp : 1 ≤ p) (q : ℕ) (hip : i + 2 ≤ p)
    {x : S} (hxi : C.IsFixed i hi x) (hxp : C.IsFixed p hp x) :
    C.sym i hi (C.symcomp p hp q x) = C.symcomp p hp q (C.sym i hi x) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [symcomp_succ]
    have hfix1 : C.IsFixed i hi (C.symcomp p hp q x) :=
      C.isFixed_symcomp_of_lt hi hp (by omega) q hxp hxi
    have hfix2 : C.IsFixed (p + q) (by omega) (C.symcomp p hp q x) := C.symcomp_isFixed hp q hxp
    rw [C.sym_braid hi (j := p + q) (by omega) (Or.inl (by omega)) hfix1 hfix2, ih]

lemma symcomp_braid {i p : ℕ} (hi : 1 ≤ i) (hp : 1 ≤ p) (j q : ℕ) (hijp : i + j + 1 ≤ p)
    {x : S} (hxi : C.IsFixed i hi x) (hxp : C.IsFixed p hp x) :
    C.symcomp i hi j (C.symcomp p hp q x) = C.symcomp p hp q (C.symcomp i hi j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [symcomp_succ]
    have hxp' : C.IsFixed p hp (C.symcomp i hi j x) :=
      C.isFixed_symcomp_of_gt hp hi (by omega) hxi hxp
    rw [ih (by omega), C.sym_symcomp_braid (i := i + j) (by omega) hp q (by omega)
      (C.symcomp_isFixed hi j hxi) hxp']

lemma sym_invSymcomp_braid {i p : ℕ} (hi : 1 ≤ i) (hp : 1 ≤ p) (q : ℕ) (hip : i + 2 ≤ p)
    {x : S} (hxi : C.IsFixed i hi x) (hxp : C.IsFixed (p + q) (by omega) x) :
    C.sym i hi (C.invSymcomp p hp q x) = C.invSymcomp p hp q (C.sym i hi x) := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    simp only [invSymcomp_succ]
    have h1 := C.isFixed_invSym_ne hi (j := p + q) (by omega) (by omega) (by omega) hxp hxi
    have h2 := C.invSym_fixed (i := p + q) (by omega) hxp
    rw [ih h1 h2, C.sym_invSym_braid hi (j := p + q) (by omega) (Or.inl (by omega)) hxi hxp]

lemma symcomp_invSymcomp_braid {i p : ℕ} (hi : 1 ≤ i) (hp : 1 ≤ p) (j q : ℕ) (hijp : i + j + 1 ≤ p)
    {x : S} (hxi : C.IsFixed i hi x) (hxp : C.IsFixed (p + q) (by omega) x) :
    C.symcomp i hi j (C.invSymcomp p hp q x) = C.invSymcomp p hp q (C.symcomp i hi j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [symcomp_succ]
    have hxp' : C.IsFixed (p + q) (by omega) (C.symcomp i hi j x) :=
      C.isFixed_symcomp_of_gt (by omega) hi (by omega) hxi hxp
    rw [ih (by omega) hxp, C.sym_invSymcomp_braid (i := i + j) (by omega) hp q (by omega)
      (C.symcomp_isFixed hi j hxi) hxp']

lemma invSym_invSymcomp_braid {i p : ℕ} (hi : 1 ≤ i) (hp : 1 ≤ p) (q : ℕ) (hip : i + 2 ≤ p)
    {x : S} (hxi : C.IsFixed (i + 1) (by omega) x) (hxp : C.IsFixed (p + q) (by omega) x) :
    C.invSym i hi (C.invSymcomp p hp q x) = C.invSymcomp p hp q (C.invSym i hi x) := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    simp only [invSymcomp_succ]
    have h1 := C.isFixed_invSym_ne (i := i + 1) (by omega) (j := p + q) (by omega) (by omega)
      (by omega) hxp hxi
    have h2 := C.invSym_fixed (i := p + q) (by omega) hxp
    rw [ih h1 h2, C.invSym_braid hi (j := p + q) (by omega) (Or.inl (by omega)) hxi hxp]

lemma invSymcomp_braid {i p : ℕ} (hi : 1 ≤ i) (hp : 1 ≤ p) (j q : ℕ) (hijp : i + j + 1 ≤ p)
    {x : S} (hxi : C.IsFixed (i + j) (by omega) x) (hxp : C.IsFixed (p + q) (by omega) x) :
    C.invSymcomp i hi j (C.invSymcomp p hp q x) =
      C.invSymcomp p hp q (C.invSymcomp i hi j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [invSymcomp_succ]
    have h1 := C.invSym_fixed (i := i + j) (by omega) hxi
    have h2 := C.isFixed_invSym_ne (i := p + q) (by omega) (j := i + j) (by omega) (by omega)
      (by omega) hxi hxp
    rw [C.invSym_invSymcomp_braid (i := i + j) (by omega) hp q (by omega) hxi hxp,
      ih (by omega) h1 h2]

lemma symcomp_invSymcomp_lt_eq {i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjk : j ≤ k)
    {x : S} (hxi : C.IsFixed i hi x) (hxk : C.IsFixed k (by omega) x) :
    C.symcomp i hi (k - i) (C.invSymcomp j (by omega) (k - j) x) =
      C.symcomp i hi (j - 1 - i) x := by
  have hk1 : k - i = (j - 1 - i) + (k - j + 1) := by omega
  have hj_add : j + (k - j) = k := by omega
  have hxk' : C.IsFixed (j + (k - j)) (by omega) x :=
    C.isFixed_congr_idx (by omega) (by omega) hj_add.symm hxk
  rw [hk1, C.symcomp_add i hi (j - 1 - i) (k - j + 1),
    C.symcomp_invSymcomp_braid hi (p := j) (by omega) (j - 1 - i) (k - j) (by omega) hxi hxk']
  set w := C.symcomp i hi (j - 1 - i) x
  have hj1 : i + (j - 1 - i) = j - 1 := by omega
  have hw1 : C.IsFixed (j - 1) (by omega) w :=
    C.isFixed_congr_idx (by omega) (by omega) hj1 (C.symcomp_isFixed hi (j - 1 - i) hxi)
  have hw2 : C.IsFixed k (by omega) w :=
    C.isFixed_symcomp_of_gt (by omega) hi (by omega) hxi hxk
  have hw2' : C.IsFixed (j + (k - j)) (by omega) w :=
    C.isFixed_congr_idx (by omega) (by omega) hj_add.symm hw2
  have hw_inv1 : C.IsFixed j (by omega) (C.invSymcomp j (by omega) (k - j) w) :=
    C.invSymcomp_isFixed (by omega) (k - j) hw2'
  have hw_inv2 : C.IsFixed (j - 1) (by omega) (C.invSymcomp j (by omega) (k - j) w) :=
    C.isFixed_invSymcomp_of_lt (by omega) (by omega) (by omega) (k - j) hw2' hw1
  have hk2 : k - j + 1 = 1 + (k - j) := by omega
  rw [hk2, C.symcomp_add _ (by omega) 1 (k - j)]
  have hs1 : C.symcomp (i + (j - 1 - i)) (by omega) 1 (C.invSymcomp j (by omega) (k - j) w) =
      C.invSymcomp j (by omega) (k - j) w := by
    rw [symcomp_succ, symcomp_zero,
      C.sym_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) + 0 = j - 1)]
    exact C.sym_self_of_fixed (i := j - 1) (by omega) hw_inv2
      (C.isFixed_congr_idx (by omega) (by omega) (by omega) hw_inv1)
  rw [hs1, C.symcomp_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) + 1 = j)]
  exact C.symcomp_invSymcomp (i := j) (by omega) (k - j) hw2'

end SingleSetCubOmegaCat

end Papers.arxiv_2401_10553
