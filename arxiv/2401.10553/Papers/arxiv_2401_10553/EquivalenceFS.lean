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

public import Papers.arxiv_2401_10553.ClassicalCubical
public import Papers.arxiv_2401_10553.SingleSetCubical

/-!
# The Functor $F_{\mathrm{S}} : \mathrm{Cub}_\omega \to \mathrm{Sin}_\omega$

This module formalizes the functor $F_{\mathrm{S}}(-)$ from classical cubical
$\omega$-categories to single-set cubical $\omega$-categories (`arXiv:2401.10553v1`,
Section 3.2.2 `\label{SSS:FS}`, Lemma `\label{L:FS-well-defined}`, and Appendix A.2
`\label{A:FS-well-defined}`).

## Main declarations

- `ClassCubOmegaCat.degenLastDiagram_map_face`, `degenLastDiagram_map_degen`,
  `degenLastDiagram_map_comp`
- `ClassCubOmegaCat.exists_triple_rep_above`, `ClassCubOmegaCat.exists_quad_rep_above`
- `fsCell`, `fsFace`, `fsSym`, `fsInvSym`, `fsCompOf`
- `fsCat`, `fsObj`, `fsMap`, `FS`

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v1`, Section 3.2.2 and Appendix A.2):

- `\label{SSS:FS}`: `fsCell`, `fsFace`, `fsSym`, `fsInvSym`, `fsCompOf`, `fsMap`.
- `\label{L:FS-well-defined}` & `\label{A:FS-well-defined}`: `fsCat`, `fsObj`, `FS`.

## Formalization Notes

None (uses the repaired `ClassCubOmegaCat.interchange'` with `i ≠ j`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u

namespace ClassCubOmegaCat

variable (C : ClassCubOmegaCat.{u})

/-! ### Colimit Diagram Compatibility and Multi-Representative Helpers -/

private lemma degenLastDiagram_map_succ_of_le {k m : ℕ} (h : k ≤ m) (a : C.Cell k) :
    C.degenLastDiagram.map (homOfLE (by omega : k ≤ m + 1)) a =
      C.embedStep m (C.degenLastDiagram.map (homOfLE h) a) := by
  have hcomp : homOfLE (by omega : k ≤ m + 1) = homOfLE h ≫ homOfLE (Nat.le_succ m) :=
    Subsingleton.elim _ _
  rw [hcomp, C.degenLastDiagram.map_comp]; exact C.degenLastDiagram_map_succ m _

private lemma degenLastDiagram_map_refl {n m : ℕ} (h : n = m) {f : n ⟶ m} (a : C.Cell n) :
    C.degenLastDiagram.map f a = h ▸ a := by
  subst h; rw [Subsingleton.elim f (𝟙 _), C.degenLastDiagram.map_id]; rfl

/-- `C.degenLastDiagram.map` commutes with `C.face i` whenever `i ≤ n + 1`. -/
lemma degenLastDiagram_map_face {n m i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (f : n ⟶ m) (g : n + 1 ⟶ m + 1)
    (him : i ≤ m + 1 := le_trans hin (Nat.add_le_add_right (leOfHom f) 1))
    (α : Bool) (a : C.Cell (n + 1)) :
    C.degenLastDiagram.map f (C.face i hi1 hin α a) =
      C.face i hi1 him α (C.degenLastDiagram.map g a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  rw [Subsingleton.elim f (homOfLE (Nat.le_add_right n d)),
    Subsingleton.elim g (homOfLE (by omega : n + 1 ≤ n + d + 1))]
  clear f g
  induction d with
  | zero =>
    rw [C.degenLastDiagram_map_refl (rfl : n = n + 0),
      C.degenLastDiagram_map_refl (rfl : n + 1 = n + 0 + 1)]
  | @succ d ih =>
    rw [C.degenLastDiagram_map_succ_of_le (Nat.le_add_right n d), ih (by omega),
      C.degenLastDiagram_map_succ_of_le (by omega : n + 1 ≤ n + d + 1)]
    exact (C.face_degen_lt' (n := n + d) (i := i) (j := n + d + 2)
      hi1 (by omega) (le_refl _) α _).symm

/-- `C.degenLastDiagram.map` commutes with `C.degen i` whenever `i ≤ n + 1`. -/
lemma degenLastDiagram_map_degen {n m i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (f : n ⟶ m) (g : n + 1 ⟶ m + 1)
    (him : i ≤ m + 1 := le_trans hin (Nat.add_le_add_right (leOfHom f) 1))
    (a : C.Cell n) :
    C.degenLastDiagram.map g (C.degen i hi1 hin a) =
      C.degen i hi1 him (C.degenLastDiagram.map f a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  rw [Subsingleton.elim f (homOfLE (Nat.le_add_right n d)),
    Subsingleton.elim g (homOfLE (by omega : n + 1 ≤ n + d + 1))]
  clear f g
  induction d with
  | zero =>
    rw [C.degenLastDiagram_map_refl (rfl : n = n + 0),
      C.degenLastDiagram_map_refl (rfl : n + 1 = n + 0 + 1)]
  | @succ d ih =>
    rw [C.degenLastDiagram_map_succ_of_le (by omega : n + 1 ≤ n + d + 1), ih (by omega),
      C.degenLastDiagram_map_succ_of_le (Nat.le_add_right n d)]
    exact (C.degen_degen' (n := n + d) (i := i) (j := n + d + 1)
      hi1 (by omega) (le_refl _) _).symm

/-- `C.degenLastDiagram.map` commutes with `C.comp i` whenever `i ≤ n + 1`. -/
lemma degenLastDiagram_map_comp {n m i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (g : n + 1 ⟶ m + 1) (him : i ≤ m + 1 := Nat.le_trans hin (leOfHom g))
    {a b : C.Cell (n + 1)} (h : C.face i hi1 hin true a = C.face i hi1 hin false b)
    (h' : C.face i hi1 him true (C.degenLastDiagram.map g a) =
      C.face i hi1 him false (C.degenLastDiagram.map g b)) :
    C.degenLastDiagram.map g (C.comp i hi1 hin a b h) =
      C.comp i hi1 him (C.degenLastDiagram.map g a) (C.degenLastDiagram.map g b) h' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by have := leOfHom g; omega : n ≤ m)
  have hg : g = homOfLE (by omega : n + 1 ≤ n + d + 1) := Subsingleton.elim _ _
  subst hg
  induction d with
  | zero =>
    have hid (c : C.Cell (n + 1)) :=
      C.degenLastDiagram_map_refl (rfl : n + 1 = n + 0 + 1)
        (f := homOfLE (by omega : n + 1 ≤ n + 0 + 1)) c
    rw [hid (C.comp i hi1 hin a b h)]
    exact C.comp_congr_cells hi1 (by omega) (hid a).symm (hid b).symm h h'
  | @succ d ih =>
    have hmid : C.face i hi1 (by omega : i ≤ n + d + 1) true
          (C.degenLastDiagram.map (homOfLE (by omega : n + 1 ≤ n + d + 1)) a) =
        C.face i hi1 (by omega : i ≤ n + d + 1) false
          (C.degenLastDiagram.map (homOfLE (by omega : n + 1 ≤ n + d + 1)) b) := by
      rw [← C.degenLastDiagram_map_face hi1 hin (homOfLE (Nat.le_add_right n d)) _ (by omega),
        ← C.degenLastDiagram_map_face hi1 hin (homOfLE (Nat.le_add_right n d)) _ (by omega), h]
    have ha := C.degenLastDiagram_map_succ_of_le (by omega : n + 1 ≤ n + d + 1) a
    have hb := C.degenLastDiagram_map_succ_of_le (by omega : n + 1 ≤ n + d + 1) b
    have h'emb : C.face i hi1 (by omega : i ≤ n + (d + 1) + 1) true
          (C.embedStep (n + d + 1)
            (C.degenLastDiagram.map (homOfLE (by omega : n + 1 ≤ n + d + 1)) a)) =
        C.face i hi1 (by omega : i ≤ n + (d + 1) + 1) false
          (C.embedStep (n + d + 1)
            (C.degenLastDiagram.map (homOfLE (by omega : n + 1 ≤ n + d + 1)) b)) := by
      rw [← ha, ← hb]; exact h'
    rw [C.degenLastDiagram_map_succ_of_le (by omega : n + 1 ≤ n + d + 1), ih (by omega) hmid]
    exact (C.degen_comp_gt' (n := n + d) (i := n + d + 2) (j := i)
      hi1 (by omega) (le_refl _) hmid h'emb).trans
      (C.comp_congr_cells hi1 (by omega) ha.symm hb.symm h'emb h')

/-- Finds a common level `m ≥ k₀` representing three elements of `C.degenLastDiagram.ColimitType`.
-/
lemma exists_triple_rep_above (x y z : C.degenLastDiagram.ColimitType) (k₀ : ℕ) :
    ∃ (m : ℕ), k₀ ≤ m ∧ ∃ (a b c : C.Cell m), C.ι m a = x ∧ C.ι m b = y ∧ C.ι m c = z := by
  obtain ⟨m₁, hm₁, a₁, b₁, rfl, rfl⟩ := C.exists_pair_rep_above x y k₀
  obtain ⟨n₃, c₃, rfl⟩ := C.degenLastDiagram.ιColimitType_jointly_surjective z
  refine ⟨max m₁ n₃, hm₁.trans (le_max_left _ _),
    C.degenLastDiagram.map (homOfLE (le_max_left _ _)) a₁,
    C.degenLastDiagram.map (homOfLE (le_max_left _ _)) b₁,
    C.degenLastDiagram.map (homOfLE (le_max_right _ _)) c₃,
    C.ι_map _ a₁, C.ι_map _ b₁, C.ι_map _ c₃⟩

/-- Finds a common level `m ≥ k₀` representing four elements of `C.degenLastDiagram.ColimitType`.
-/
lemma exists_quad_rep_above (w x y z : C.degenLastDiagram.ColimitType) (k₀ : ℕ) :
    ∃ (m : ℕ), k₀ ≤ m ∧ ∃ (a b c d : C.Cell m),
      C.ι m a = w ∧ C.ι m b = x ∧ C.ι m c = y ∧ C.ι m d = z := by
  obtain ⟨m₁, hm₁, a₁, b₁, rfl, rfl⟩ := C.exists_pair_rep_above w x k₀
  obtain ⟨m₂, _, c₂, d₂, rfl, rfl⟩ := C.exists_pair_rep_above y z k₀
  refine ⟨max m₁ m₂, hm₁.trans (le_max_left _ _),
    C.degenLastDiagram.map (homOfLE (le_max_left _ _)) a₁,
    C.degenLastDiagram.map (homOfLE (le_max_left _ _)) b₁,
    C.degenLastDiagram.map (homOfLE (le_max_right _ _)) c₂,
    C.degenLastDiagram.map (homOfLE (le_max_right _ _)) d₂,
    C.ι_map _ a₁, C.ι_map _ b₁, C.ι_map _ c₂, C.ι_map _ d₂⟩

lemma exists_pair_succ_above (x y : C.degenLastDiagram.ColimitType) {k₀ : ℕ} (hk : 1 ≤ k₀) :
    ∃ (n : ℕ), k₀ ≤ n + 1 ∧ ∃ (a b : C.Cell (n + 1)),
      C.ι (n + 1) a = x ∧ C.ι (n + 1) b = y := by
  obtain ⟨m, hm, a, b, ha, hb⟩ := C.exists_pair_rep_above x y k₀
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩; exact ⟨n, hm, a, b, ha, hb⟩

end ClassCubOmegaCat

/-! ### Colimit Carrier and Induced Single-Set Operations (`SSS:FS`) -/

/-- Underlying cell set $\Scal = \mathrm{colim}_n\, \Ccal_n$ of $F_{\mathrm{S}}(\Ccal)$. -/
abbrev fsCell (C : ClassCubOmegaCat.{u}) : Type u := C.degenLastDiagram.ColimitType

private lemma face_degen_lt_succ {C : ClassCubOmegaCat.{u}} {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjn : j + 1 ≤ n + 2) (α : Bool) (a : C.Cell (n + 1)) :
    C.face i hi (by omega) α (C.degen (j + 1) (by omega) hjn a) =
      C.degen j (by omega) (by omega) (C.face i hi (by omega) α a) :=
  C.face_degen_lt' hi (by omega) hjn α a

private lemma face_degen_gt_succ {C : ClassCubOmegaCat.{u}} {n i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i)
    (hin : i + 1 ≤ n + 2) (α : Bool) (a : C.Cell (n + 1)) :
    C.face (i + 1) (by omega) hin α (C.degen j hj (by omega) a) =
      C.degen j hj (by omega) (C.face i (by omega) (by omega) α a) :=
  C.face_degen_gt' hj (by omega) hin α a

private lemma face_face_succ {C : ClassCubOmegaCat.{u}} {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjn : j + 1 ≤ n + 2) (α β : Bool) (a : C.Cell (n + 2)) :
    C.face i hi (by omega) α (C.face (j + 1) (by omega) hjn β a) =
      C.face j (by omega) (by omega) β (C.face i hi (by omega) α a) :=
  C.face_face' hi (by omega) hjn α β a

private lemma face_comp_lt_succ {C : ClassCubOmegaCat.{u}} {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjn : j + 1 ≤ n + 2) (α : Bool) {a b : C.Cell (n + 2)}
    (h : C.face (j + 1) (by omega) hjn true a = C.face (j + 1) (by omega) hjn false b)
    (h' : C.face j (by omega) (by omega) true (C.face i hi (by omega) α a) =
      C.face j (by omega) (by omega) false (C.face i hi (by omega) α b)) :
    C.face i hi (by omega) α (C.comp (j + 1) (by omega) hjn a b h) =
      C.comp j (by omega) (by omega) (C.face i hi (by omega) α a)
        (C.face i hi (by omega) α b) h' :=
  C.face_comp_lt' hi (by omega) hjn α h h'

private lemma degen_face_embedStep {C : ClassCubOmegaCat.{u}} {n j k : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n + 1) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (α : Bool) (a : C.Cell (n + 1)) :
    C.ι (n + 2) (C.degen j hj (by omega) (C.face k hk (by omega) α (C.embedStep (n + 1) a))) =
      C.ι (n + 1) (C.degen j hj hjn (C.face k hk hkn α a)) := by
  rw [← C.ι_embedStep (n + 1)]
  refine congrArg (C.ι (n + 2)) ?_
  change C.degen j hj (by omega)
      (C.face k hk (by omega) α (C.degen (n + 2) (by omega) (le_refl _) a)) =
    C.degen (n + 2) (by omega) (le_refl _) (C.degen j hj hjn (C.face k hk hkn α a))
  rw [face_degen_lt_succ hk hkn (le_refl _) α a, C.degen_degen' hj hjn (le_refl _)]

/-- Face map $\delta_i^\alpha$ on `fsCell C` induced by
`a ↦ ι (n + 1) (degen i (face i α a))`. -/
def fsFace (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) (α : Bool) :
    fsCell C → fsCell C :=
  C.descFrom i
    (fun m hm a ↦ match m, hm, a with
      | 0, hm, _ => False.elim (by omega)
      | n + 1, hm, a => C.ι (n + 1) (C.degen i hi hm (C.face i hi hm α a)))
    (fun {m} hm a ↦ by
      cases m with | zero => omega | succ _ => exact degen_face_embedStep hi hm hi hm α a)

@[simp]
lemma fsFace_ι (C : ClassCubOmegaCat.{u}) {n : ℕ} (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n + 1)
    (α : Bool) (a : C.Cell (n + 1)) :
    fsFace C i hi α (C.ι (n + 1) a) =
      C.ι (n + 1) (C.degen i hi hin (C.face i hi hin α a)) :=
  C.descFrom_ι i _ _ hin a

/-- Symmetry map $s_i$ on `fsCell C` induced by
`a ↦ ι (n + 1) (degen (i + 1) (face i false a))`. -/
def fsSym (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) : fsCell C → fsCell C :=
  C.descFrom (i + 1)
    (fun m hm a ↦ match m, hm, a with
      | 0, hm, _ => False.elim (by omega)
      | n + 1, hm, a =>
        C.ι (n + 1) (C.degen (i + 1) (by omega) hm (C.face i hi (by omega) false a)))
    (fun {m} hm a ↦ by
      cases m with
      | zero => omega
      | succ _ => exact degen_face_embedStep (by omega) hm hi (by omega) false a)

@[simp]
lemma fsSym_ι (C : ClassCubOmegaCat.{u}) {n : ℕ} (i : ℕ) (hi : 1 ≤ i) (hin : i + 1 ≤ n + 1)
    (a : C.Cell (n + 1)) :
    fsSym C i hi (C.ι (n + 1) a) =
      C.ι (n + 1) (C.degen (i + 1) (by omega) hin (C.face i hi (by omega) false a)) :=
  C.descFrom_ι (i + 1) _ _ hin a

/-- Reverse symmetry map $\tilde{s}_i$ on `fsCell C` induced by
`a ↦ ι (n + 1) (degen i (face (i + 1) false a))`. -/
def fsInvSym (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) : fsCell C → fsCell C :=
  C.descFrom (i + 1)
    (fun m hm a ↦ match m, hm, a with
      | 0, hm, _ => False.elim (by omega)
      | n + 1, hm, a =>
        C.ι (n + 1) (C.degen i hi (by omega) (C.face (i + 1) (by omega) hm false a)))
    (fun {m} hm a ↦ by
      cases m with
      | zero => omega
      | succ _ => exact degen_face_embedStep hi (by omega) (by omega) hm false a)

@[simp]
lemma fsInvSym_ι (C : ClassCubOmegaCat.{u}) {n : ℕ} (i : ℕ) (hi : 1 ≤ i) (hin : i + 1 ≤ n + 1)
    (a : C.Cell (n + 1)) :
    fsInvSym C i hi (C.ι (n + 1) a) =
      C.ι (n + 1) (C.degen i hi (by omega) (C.face (i + 1) (by omega) hin false a)) :=
  C.descFrom_ι (i + 1) _ _ hin a

private lemma face_eq_of_fsFace_eq {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n + 1) {a b : C.Cell (n + 1)}
    (h : fsFace C i hi true (C.ι (n + 1) a) = fsFace C i hi false (C.ι (n + 1) b)) :
    C.face i hi hin true a = C.face i hi hin false b := by
  rw [fsFace_ι C i hi hin true a, fsFace_ι C i hi hin false b] at h
  have hres := congrArg (C.face i hi hin false) (C.ι_injective (n + 1) h)
  rwa [C.face_degen_eq, C.face_degen_eq] at hres

/-- Guarded partial composition on `fsCell C` in direction `i ≥ 1`. -/
noncomputable def fsCompOf (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i)
    (x y : fsCell C) (h : fsFace C i hi true x = fsFace C i hi false y) : fsCell C :=
  let hex := C.exists_pair_succ_above x y hi
  let n := hex.choose
  let hin : i ≤ n + 1 := hex.choose_spec.1
  let a := hex.choose_spec.2.choose
  let b := hex.choose_spec.2.choose_spec.choose
  let ha : C.ι (n + 1) a = x := hex.choose_spec.2.choose_spec.choose_spec.1
  let hb : C.ι (n + 1) b = y := hex.choose_spec.2.choose_spec.choose_spec.2
  C.ι (n + 1) (C.comp i hi hin a b (by apply face_eq_of_fsFace_eq hi hin; rw [ha, hb]; exact h))

lemma fsCompOf_congr (C : ClassCubOmegaCat.{u}) {i : ℕ} (hi : 1 ≤ i)
    {x₁ x₂ y₁ y₂ : fsCell C} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h₁ : fsFace C i hi true x₁ = fsFace C i hi false y₁)
    (h₂ : fsFace C i hi true x₂ = fsFace C i hi false y₂) :
    fsCompOf C i hi x₁ y₁ h₁ = fsCompOf C i hi x₂ y₂ h₂ := by
  subst hx hy; rfl

/-- Representation independence of `fsCompOf`: on any `(n + 1)`-cell representatives with
`i ≤ n + 1`, `fsCompOf` evaluates to `C.ι (n + 1) (C.comp i hi hin a b h0)`. -/
lemma fsCompOf_ι (C : ClassCubOmegaCat.{u}) {n : ℕ} (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n + 1)
    {a b : C.Cell (n + 1)} (h0 : C.face i hi hin true a = C.face i hi hin false b)
    (h : fsFace C i hi true (C.ι (n + 1) a) = fsFace C i hi false (C.ι (n + 1) b)) :
    fsCompOf C i hi (C.ι (n + 1) a) (C.ι (n + 1) b) h =
      C.ι (n + 1) (C.comp i hi hin a b h0) := by
  let hex := C.exists_pair_succ_above (C.ι (n + 1) a) (C.ι (n + 1) b) hi
  let m := hex.choose; let him : i ≤ m + 1 := hex.choose_spec.1
  let a0 := hex.choose_spec.2.choose; let b0 := hex.choose_spec.2.choose_spec.choose
  have ha0 : C.ι (m + 1) a0 = C.ι (n + 1) a := hex.choose_spec.2.choose_spec.choose_spec.1
  have hb0 : C.ι (m + 1) b0 = C.ι (n + 1) b := hex.choose_spec.2.choose_spec.choose_spec.2
  have h0' : C.face i hi him true a0 = C.face i hi him false b0 :=
    face_eq_of_fsFace_eq hi him (by rw [ha0, hb0]; exact h)
  let k := max m n
  have hmk : m + 1 ≤ k + 1 := by omega
  have hnk : n + 1 ≤ k + 1 := by omega
  have ha_eq := (C.ι_eq_iff_of_le a0 a (homOfLE hmk) (homOfLE hnk)).mp ha0
  have hb_eq := (C.ι_eq_iff_of_le b0 b (homOfLE hmk) (homOfLE hnk)).mp hb0
  have hmk' : C.face i hi (by omega : i ≤ k + 1) true
        (C.degenLastDiagram.map (homOfLE hmk) a0) =
      C.face i hi (by omega : i ≤ k + 1) false
        (C.degenLastDiagram.map (homOfLE hmk) b0) := by
    rw [← C.degenLastDiagram_map_face hi him (homOfLE (by omega : m ≤ k)) (homOfLE hmk) (by omega),
      ← C.degenLastDiagram_map_face hi him (homOfLE (by omega : m ≤ k)) (homOfLE hmk) (by omega),
      h0']
  have hnk' : C.face i hi (by omega : i ≤ k + 1) true
        (C.degenLastDiagram.map (homOfLE hnk) a) =
      C.face i hi (by omega : i ≤ k + 1) false
        (C.degenLastDiagram.map (homOfLE hnk) b) := by
    rw [← C.degenLastDiagram_map_face hi hin (homOfLE (by omega : n ≤ k)) (homOfLE hnk) (by omega),
      ← C.degenLastDiagram_map_face hi hin (homOfLE (by omega : n ≤ k)) (homOfLE hnk) (by omega),
      h0]
  change C.ι (m + 1) (C.comp i hi him a0 b0 h0') = C.ι (n + 1) (C.comp i hi hin a b h0)
  rw [← C.ι_map (homOfLE hmk), ← C.ι_map (homOfLE hnk) (C.comp i hi hin a b h0),
    C.degenLastDiagram_map_comp hi him (homOfLE hmk) (by omega) h0' hmk',
    C.degenLastDiagram_map_comp hi hin (homOfLE hnk) (by omega) h0 hnk']
  exact congrArg (C.ι (k + 1)) (C.comp_congr_cells hi (by omega) ha_eq hb_eq hmk' hnk')

/-! ### Single-Set Cubical $\omega$-Category Structure `fsObj` (`L:FS-well-defined`) -/

private lemma exists_rep_succ {C : ClassCubOmegaCat.{u}} (x : fsCell C) {k₀ : ℕ} (hk : 1 ≤ k₀) :
    ∃ n, k₀ ≤ n + 1 ∧ ∃ a : C.Cell (n + 1), C.ι (n + 1) a = x := by
  obtain ⟨m, hm, a, ha⟩ := C.exists_rep_above x k₀
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩; exact ⟨n, hm, a, ha⟩

private lemma exists_rep_succ2 {C : ClassCubOmegaCat.{u}} (x : fsCell C) {k₀ : ℕ} (hk : 2 ≤ k₀) :
    ∃ n, k₀ ≤ n + 2 ∧ ∃ a : C.Cell (n + 2), C.ι (n + 2) a = x := by
  obtain ⟨m, hm, a, ha⟩ := C.exists_rep_above x k₀
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩; exact ⟨n, hm, a, ha⟩

private lemma exists_pair_succ2 {C : ClassCubOmegaCat.{u}} (x y : fsCell C) {k₀ : ℕ}
    (hk : 2 ≤ k₀) :
    ∃ n, k₀ ≤ n + 2 ∧ ∃ a b : C.Cell (n + 2), C.ι (n + 2) a = x ∧ C.ι (n + 2) b = y := by
  obtain ⟨m, hm, a, b, ha, hb⟩ := C.exists_pair_rep_above x y k₀
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩; exact ⟨n, hm, a, b, ha, hb⟩

private lemma fsFace_face (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i)
    (α β : Bool) (x : fsCell C) :
    fsFace C i hi α (fsFace C i hi β x) = fsFace C i hi β x := by
  obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ x hi
  rw [fsFace_ι C i hi hin β a, fsFace_ι C i hi hin α _, C.face_degen_eq]

private lemma fsCompOf_assoc (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i)
    (x y z : fsCell C) (hxy : fsFace C i hi true x = fsFace C i hi false y)
    (hyz : fsFace C i hi true y = fsFace C i hi false z)
    (hx_yz : fsFace C i hi true x = fsFace C i hi false (fsCompOf C i hi y z hyz))
    (hxy_z : fsFace C i hi true (fsCompOf C i hi x y hxy) = fsFace C i hi false z) :
    fsCompOf C i hi x (fsCompOf C i hi y z hyz) hx_yz =
      fsCompOf C i hi (fsCompOf C i hi x y hxy) z hxy_z := by
  obtain ⟨m, hm, a, b, c, ha, hb, hc⟩ := C.exists_triple_rep_above x y z i
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩; subst ha hb hc
  have h0ab := face_eq_of_fsFace_eq hi hm hxy; have h0bc := face_eq_of_fsFace_eq hi hm hyz
  have h0a_bc : C.face i hi hm true a = C.face i hi hm false (C.comp i hi hm b c h0bc) := by
    simpa using h0ab
  have h0ab_c : C.face i hi hm true (C.comp i hi hm a b h0ab) = C.face i hi hm false c := by
    simpa using h0bc
  have hf1 : fsFace C i hi true (C.ι (n + 1) a) =
      fsFace C i hi false (C.ι (n + 1) (C.comp i hi hm b c h0bc)) := by
    rw [fsFace_ι C i hi hm true a, fsFace_ι C i hi hm false _, h0a_bc]
  have hf2 : fsFace C i hi true (C.ι (n + 1) (C.comp i hi hm a b h0ab)) =
      fsFace C i hi false (C.ι (n + 1) c) := by
    rw [fsFace_ι C i hi hm true _, fsFace_ι C i hi hm false c, h0ab_c]
  rw [fsCompOf_congr C hi rfl (fsCompOf_ι C i hi hm h0bc hyz) hx_yz hf1,
    fsCompOf_ι C i hi hm h0a_bc hf1,
    fsCompOf_congr C hi (fsCompOf_ι C i hi hm h0ab hxy) rfl hxy_z hf2,
    fsCompOf_ι C i hi hm h0ab_c hf2, C.comp_assoc hi hm h0ab h0bc]

/-- Single-set category structure on `fsCell C` in direction `i ≥ 1`. -/
noncomputable def fsCat (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) :
    SingleSetCat (fsCell C) :=
  SingleSetCat.ofPartial (fsFace C i hi) (fsCompOf C i hi)
    (fun α β x ↦ by exact fsFace_face C i hi α β x)
    (fun x y h ↦ by
      obtain ⟨n, hin, a, b, rfl, rfl⟩ := C.exists_pair_succ_above x y hi
      rw [fsCompOf_ι C i hi hin (face_eq_of_fsFace_eq hi hin h) h, fsFace_ι C i hi hin false _,
        fsFace_ι C i hi hin false a, C.face_comp_false])
    (fun x y h ↦ by
      obtain ⟨n, hin, a, b, rfl, rfl⟩ := C.exists_pair_succ_above x y hi
      rw [fsCompOf_ι C i hi hin (face_eq_of_fsFace_eq hi hin h) h, fsFace_ι C i hi hin true _,
        fsFace_ι C i hi hin true b, C.face_comp_true])
    (fun x ↦ by
      obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ x hi
      have hf : fsFace C i hi true (C.ι (n + 1) (C.degen i hi hin (C.face i hi hin false a))) =
          fsFace C i hi false (C.ι (n + 1) a) := by
        rw [fsFace_ι C i hi hin true _, fsFace_ι C i hi hin false a, C.face_degen_eq]
      rw [fsCompOf_congr C hi (fsFace_ι C i hi hin false a) rfl _ hf,
        fsCompOf_ι C i hi hin (by simp) hf, C.degen_comp_left])
    (fun x ↦ by
      obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ x hi
      have hf : fsFace C i hi true (C.ι (n + 1) a) =
          fsFace C i hi false (C.ι (n + 1) (C.degen i hi hin (C.face i hi hin true a))) := by
        rw [fsFace_ι C i hi hin true a, fsFace_ι C i hi hin false _, C.face_degen_eq]
      rw [fsCompOf_congr C hi rfl (fsFace_ι C i hi hin true a) _ hf,
        fsCompOf_ι C i hi hin (by simp) hf, C.comp_degen_right])
    (fun x y z hxy hyz hx_yz hxy_z ↦ by exact fsCompOf_assoc C i hi x y z hxy hyz hx_yz hxy_z)

lemma fsCat_face (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) (α : Bool) (x : fsCell C) :
    (fsCat C i hi).face α x = fsFace C i hi α x := rfl

lemma fsCat_composable_iff (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) (x y : fsCell C) :
    (fsCat C i hi).Composable x y ↔ fsFace C i hi true x = fsFace C i hi false y :=
  (fsCat C i hi).composable_iff x y

lemma fsCat_comp_eq (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) {x y : fsCell C}
    (h : (fsCat C i hi).Composable x y) :
    (fsCat C i hi).comp x y h =
      fsCompOf C i hi x y ((fsCat_composable_iff C i hi x y).mp h) :=
  SingleSetCat.ofPartial_comp _ _ _ _ _ _ _ _ x y
    ((fsCat_composable_iff C i hi x y).mp h) h

lemma fsComp_ι (C : ClassCubOmegaCat.{u}) {n : ℕ} (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n + 1)
    {a b : C.Cell (n + 1)} (h0 : C.face i hi hin true a = C.face i hi hin false b)
    (h : (fsCat C i hi).Composable (C.ι (n + 1) a) (C.ι (n + 1) b)) :
    (fsCat C i hi).comp (C.ι (n + 1) a) (C.ι (n + 1) b) h =
      C.ι (n + 1) (C.comp i hi hin a b h0) :=
  (fsCat_comp_eq C i hi h).trans (fsCompOf_ι C i hi hin h0 _)

private lemma fsComp_eq_ι {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1)
    {x y : fsCell C} {a b : C.Cell (n + 1)} (hx : x = C.ι (n + 1) a) (hy : y = C.ι (n + 1) b)
    (h : (fsCat C i hi).Composable x y) :
    (fsCat C i hi).comp x y h = C.ι (n + 1) (C.comp i hi hin a b
      (face_eq_of_fsFace_eq hi hin
        (by rw [← hx, ← hy]; exact (fsCat_composable_iff C i hi x y).mp h))) := by
  subst hx hy; exact fsComp_ι C i hi hin _ h

private lemma fsFace_false_eq_self_iff_ι {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n + 1) (a : C.Cell (n + 1)) :
    (fsCat C i hi).IsId (C.ι (n + 1) a) ↔
      C.degen i hi hin (C.face i hi hin false a) = a := by
  rw [(fsCat C i hi).isId_iff, fsCat_face, fsFace_ι C i hi hin false a]
  exact ⟨fun h ↦ C.ι_injective (n + 1) h, fun h ↦ congrArg (C.ι (n + 1)) h⟩

private lemma fsFace_comm_lt {C : ClassCubOmegaCat.{u}} {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (α β : Bool) (x : fsCell C) :
    fsFace C i hi α (fsFace C j (by omega) β x) =
      fsFace C j (by omega) β (fsFace C i hi α x) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨n, hjn, a, rfl⟩ := exists_rep_succ2 x (by omega : 2 ≤ j' + 1)
  rw [fsFace_ι C (j' + 1) (by omega) hjn β a, fsFace_ι C i hi (by omega) α _,
    fsFace_ι C i hi (by omega) α a, fsFace_ι C (j' + 1) (by omega) hjn β _]
  refine congrArg (C.ι (n + 2)) ?_
  rw [face_degen_lt_succ hi (by omega) hjn, C.degen_degen' hi (by omega) (by omega),
    face_face_succ hi (by omega) hjn, ← face_degen_gt_succ hi (by omega) hjn]

private lemma fsFace_comp {C : ClassCubOmegaCat.{u}} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i ≠ j) (α : Bool) {x y : fsCell C}
    (h : (fsCat C j hj).Composable x y)
    (h' : (fsCat C j hj).Composable ((fsCat C i hi).face α x) ((fsCat C i hi).face α y)) :
    (fsCat C i hi).face α ((fsCat C j hj).comp x y h) =
      (fsCat C j hj).comp ((fsCat C i hi).face α x) ((fsCat C i hi).face α y) h' := by
  obtain ⟨n, hn, a, b, rfl, rfl⟩ := exists_pair_succ2 x y (by omega : 2 ≤ max i j)
  have h0 := face_eq_of_fsFace_eq hj (by omega) ((fsCat_composable_iff C j hj _ _).mp h)
  rw [fsCat_face, fsComp_ι C j hj (by omega) h0 h, fsFace_ι C i hi (by omega) α _,
    fsComp_eq_ι hj (by omega) ((fsCat_face C i hi α _).trans (fsFace_ι C i hi (by omega) α a))
      ((fsCat_face C i hi α _).trans (fsFace_ι C i hi (by omega) α b)) h']
  refine congrArg (C.ι (n + 2)) ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hfa : C.face j' (by omega) (by omega) true (C.face i hi (by omega) α a) =
        C.face j' (by omega) (by omega) false (C.face i hi (by omega) α b) := by
      rw [← face_face_succ hi (by omega) (by omega), ← face_face_succ hi (by omega) (by omega), h0]
    rw [face_comp_lt_succ hi (by omega) (by omega) α h0 hfa,
      C.degen_comp_le' hi (by omega) (by omega) hfa _]
  · have hfa : C.face j hj (by omega) true (C.face i hi (by omega) α a) =
        C.face j hj (by omega) false (C.face i hi (by omega) α b) := by
      rw [C.face_face' hj hgt (by omega) true α a, C.face_face' hj hgt (by omega) false α b, h0]
    rw [C.face_comp_gt' hj hgt (by omega) α h0 hfa, C.degen_comp_gt' hj hgt (by omega) hfa _]

private lemma fsInterchange {C : ClassCubOmegaCat.{u}} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i ≠ j) {w x y z : fsCell C}
    (hwx : (fsCat C i hi).Composable w x) (hyz : (fsCat C i hi).Composable y z)
    (hwy : (fsCat C j hj).Composable w y) (hxz : (fsCat C j hj).Composable x z)
    (hL : (fsCat C j hj).Composable ((fsCat C i hi).comp w x hwx)
      ((fsCat C i hi).comp y z hyz))
    (hR : (fsCat C i hi).Composable ((fsCat C j hj).comp w y hwy)
      ((fsCat C j hj).comp x z hxz)) :
    (fsCat C j hj).comp ((fsCat C i hi).comp w x hwx) ((fsCat C i hi).comp y z hyz) hL =
      (fsCat C i hi).comp ((fsCat C j hj).comp w y hwy) ((fsCat C j hj).comp x z hxz) hR := by
  obtain ⟨m, hm, a, b, c, d, ha, hb, hc, hd⟩ := C.exists_quad_rep_above w x y z (max i j)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩; subst ha hb hc hd
  have h1 : i ≤ n + 1 := by omega
  have h2 : j ≤ n + 1 := by omega
  have hab := face_eq_of_fsFace_eq hi h1 ((fsCat_composable_iff C i hi _ _).mp hwx)
  have hcd := face_eq_of_fsFace_eq hi h1 ((fsCat_composable_iff C i hi _ _).mp hyz)
  have hac := face_eq_of_fsFace_eq hj h2 ((fsCat_composable_iff C j hj _ _).mp hwy)
  have hbd := face_eq_of_fsFace_eq hj h2 ((fsCat_composable_iff C j hj _ _).mp hxz)
  rw [fsComp_eq_ι hj h2 (fsComp_ι C i hi h1 hab hwx) (fsComp_ι C i hi h1 hcd hyz) hL,
    fsComp_eq_ι hi h1 (fsComp_ι C j hj h2 hac hwy) (fsComp_ι C j hj h2 hbd hxz) hR]
  exact congrArg (C.ι (n + 1)) (C.interchange' hi h1 hj h2 hij hab hcd hac hbd _ _)

private lemma fsFace_sym_ne {C : ClassCubOmegaCat.{u}} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij1 : i ≠ j) (hij2 : i ≠ j + 1) (α : Bool) {x : fsCell C} :
    (fsCat C i hi).face α (fsSym C j hj x) = fsSym C j hj ((fsCat C i hi).face α x) := by
  obtain ⟨n, hn, a, rfl⟩ := exists_rep_succ2 x (by omega : 2 ≤ max i (j + 1))
  rw [fsCat_face, fsSym_ι C j hj (by omega) a, fsFace_ι C i hi (by omega) α _,
    fsCat_face, fsFace_ι C i hi (by omega) α a, fsSym_ι C j hj (by omega) _]
  refine congrArg (C.ι (n + 2)) ?_
  rcases lt_or_gt_of_ne hij1 with hlt | hgt
  · rw [face_degen_lt_succ hi (by omega) (by omega), C.degen_degen' hi (by omega) (by omega),
      C.face_face' hi hlt (by omega), ← C.face_degen_gt' hi hlt (by omega)]
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [face_degen_gt_succ (by omega) (by omega) (by omega),
      ← C.degen_degen' (by omega) (by omega) (by omega),
      face_degen_lt_succ hj (by omega) (by omega), face_face_succ hj (by omega) (by omega)]

private lemma fsSym_comp_succ {C : ClassCubOmegaCat.{u}} {i : ℕ} (hi : 1 ≤ i) {x y : fsCell C}
    (h : (fsCat C (i + 1) (by omega)).Composable x y)
    (h' : (fsCat C i hi).Composable (fsSym C i hi x) (fsSym C i hi y)) :
    fsSym C i hi ((fsCat C (i + 1) (by omega)).comp x y h) =
      (fsCat C i hi).comp (fsSym C i hi x) (fsSym C i hi y) h' := by
  obtain ⟨n, hin, a, b, rfl, rfl⟩ := exists_pair_succ2 x y (by omega : 2 ≤ i + 1)
  have h0 := face_eq_of_fsFace_eq (by omega : 1 ≤ i + 1) hin
    ((fsCat_composable_iff C (i + 1) (by omega) _ _).mp h)
  have hfa : C.face i hi (by omega) true (C.face i hi (by omega) false a) =
      C.face i hi (by omega) false (C.face i hi (by omega) false b) := by
    rw [← face_face_succ hi (le_refl i) hin, ← face_face_succ hi (le_refl i) hin, h0]
  rw [fsComp_ι C (i + 1) (by omega) hin h0 h, fsSym_ι C i hi hin _,
    fsComp_eq_ι hi (by omega) (fsSym_ι C i hi hin a) (fsSym_ι C i hi hin b) h']
  refine congrArg (C.ι (n + 2)) ?_
  rw [face_comp_lt_succ hi (le_refl i) hin false h0 hfa,
    C.degen_comp_gt' hi (Nat.lt_succ_self i) hin hfa _]

private lemma fsSym_comp_ne {C : ClassCubOmegaCat.{u}} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hji1 : j ≠ i) (hji2 : j ≠ i + 1) {x y : fsCell C}
    (h : (fsCat C j hj).Composable x y)
    (h' : (fsCat C j hj).Composable (fsSym C i hi x) (fsSym C i hi y)) :
    fsSym C i hi ((fsCat C j hj).comp x y h) =
      (fsCat C j hj).comp (fsSym C i hi x) (fsSym C i hi y) h' := by
  obtain ⟨n, hn, a, b, rfl, rfl⟩ := exists_pair_succ2 x y (by omega : 2 ≤ max (i + 1) j)
  have h0 := face_eq_of_fsFace_eq hj (by omega) ((fsCat_composable_iff C j hj _ _).mp h)
  rw [fsComp_ι C j hj (by omega) h0 h, fsSym_ι C i hi (by omega) _,
    fsComp_eq_ι hj (by omega) (fsSym_ι C i hi (by omega) a) (fsSym_ι C i hi (by omega) b) h']
  refine congrArg (C.ι (n + 2)) ?_
  rcases lt_or_gt_of_ne hji1 with hlt | hgt
  · have hfa : C.face j hj (by omega) true (C.face i hi (by omega) false a) =
        C.face j hj (by omega) false (C.face i hi (by omega) false b) := by
      rw [C.face_face' hj hlt (by omega) true false a,
        C.face_face' hj hlt (by omega) false false b, h0]
    rw [C.face_comp_gt' hj hlt (by omega) false h0 hfa,
      C.degen_comp_gt' hj (by omega) (by omega) hfa _]
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hfa : C.face j' (by omega) (by omega) true (C.face i hi (by omega) false a) =
        C.face j' (by omega) (by omega) false (C.face i hi (by omega) false b) := by
      rw [← face_face_succ hi (by omega) (by omega),
        ← face_face_succ hi (by omega) (by omega), h0]
    rw [face_comp_lt_succ hi (by omega) (by omega) false h0 hfa,
      C.degen_comp_le' (by omega) (by omega) (by omega) hfa _]

private lemma fsSym_self_of_fixed {C : ClassCubOmegaCat.{u}} {i : ℕ} (hi : 1 ≤ i) {x : fsCell C}
    (hx1 : (fsCat C i hi).IsId x) (hx2 : (fsCat C (i + 1) (by omega)).IsId x) :
    fsSym C i hi x = x := by
  obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ2 x (by omega : 2 ≤ i + 1)
  have ha1 := (fsFace_false_eq_self_iff_ι hi (by omega) a).mp hx1
  have ha2 := (fsFace_false_eq_self_iff_ι (by omega) hin a).mp hx2
  rw [fsSym_ι C i hi hin a]
  refine congrArg (C.ι (n + 2)) ?_
  conv_lhs =>
    rw [← ha2, face_degen_lt_succ hi (le_refl i) hin,
      face_face_succ hi (le_refl i) hin, ← face_degen_gt_succ hi (le_refl i) hin, ha1]
  exact ha2

private lemma fsSym_braid_lt {C : ClassCubOmegaCat.{u}} {i j : ℕ} (hi : 1 ≤ i) (hij : i + 2 ≤ j)
    {x : fsCell C} :
    fsSym C i hi (fsSym C j (by omega) x) = fsSym C j (by omega) (fsSym C i hi x) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨n, hn, a, rfl⟩ := exists_rep_succ2 x (by omega : 2 ≤ j' + 2)
  rw [fsSym_ι C (j' + 1) (by omega) hn a, fsSym_ι C i hi (by omega) _,
    fsSym_ι C i hi (by omega) a, fsSym_ι C (j' + 1) (by omega) hn _]
  refine congrArg (C.ι (n + 2)) ?_
  rw [face_degen_lt_succ hi (by omega) hn, C.degen_degen' (by omega) (by omega) (by omega),
    face_face_succ hi (by omega) (by omega), ← face_degen_gt_succ (by omega) (by omega) (by omega)]

/-- Single-set cubical $\omega$-category $F_{\mathrm{S}}(\Ccal)$ associated to a classical cubical
$\omega$-category $\Ccal$ (`L:FS-well-defined`). -/
noncomputable def fsObj (C : ClassCubOmegaCat.{u}) : SingleSetCubOmegaCat (fsCell C) where
  cat := fsCat C
  sym := fsSym C
  invSym := fsInvSym C
  face_comm' := @fun _ _ hi hj hij α β x ↦ by
    rcases lt_or_gt_of_ne hij with h | h
    · exact fsFace_comm_lt hi h α β x
    · exact (fsFace_comm_lt hj h β α x).symm
  face_comp' := @fun _ _ hi hj hij α _ _ h h' ↦ by exact fsFace_comp hi hj hij α h h'
  interchange' := @fun _ _ hi hj hij _ _ _ _ hwx hyz hwy hxz hL hR ↦ by
    exact fsInterchange hi hj hij hwx hyz hwy hxz hL hR
  sym_fixed' := @fun i hi x _ ↦ by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ x (by omega : 1 ≤ i + 1)
    rw [fsSym_ι C i hi hin a, fsFace_false_eq_self_iff_ι (by omega) hin, C.face_degen_eq]
  invSym_fixed' := @fun i hi x _ ↦ by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ x (by omega : 1 ≤ i + 1)
    rw [fsInvSym_ι C i hi hin a, fsFace_false_eq_self_iff_ι hi (by omega), C.face_degen_eq]
  invSym_sym' := @fun i hi x hx ↦ by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ x (by omega : 1 ≤ i + 1)
    rw [fsSym_ι C i hi hin a, fsInvSym_ι C i hi hin _, C.face_degen_eq]
    exact congrArg (C.ι (n + 1)) ((fsFace_false_eq_self_iff_ι hi (by omega) a).mp hx)
  sym_invSym' := @fun i hi y hy ↦ by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ y (by omega : 1 ≤ i + 1)
    rw [fsInvSym_ι C i hi hin a, fsSym_ι C i hi hin _, C.face_degen_eq]
    exact congrArg (C.ι (n + 1)) ((fsFace_false_eq_self_iff_ι (by omega) hin a).mp hy)
  face_sym_eq' := @fun j hj α x _ ↦ by
    obtain ⟨n, hjn, a, rfl⟩ := exists_rep_succ2 x (by omega : 2 ≤ j + 1)
    rw [fsCat_face, fsSym_ι C j hj hjn a, fsFace_ι C j hj (by omega) α _,
      fsCat_face, fsFace_ι C (j + 1) (by omega) hjn α a, fsSym_ι C j hj hjn _]
    refine congrArg (C.ι (n + 2)) ?_
    rw [face_degen_lt_succ hj (le_refl j) hjn, C.degen_degen' hj (le_refl j) (by omega),
      face_degen_lt_succ hj (le_refl j) hjn, face_face_succ hj (le_refl j) hjn]
  face_sym_ne' := @fun _ _ hi hj hij1 hij2 α _ _ ↦ by exact fsFace_sym_ne hi hj hij1 hij2 α
  sym_comp_succ' := @fun _ hi _ _ _ _ h h' ↦ by exact fsSym_comp_succ hi h h'
  sym_comp_ne' := @fun _ _ hi hj hji1 hji2 _ _ _ _ h h' ↦ by
    exact fsSym_comp_ne hi hj hji1 hji2 h h'
  sym_self_of_fixed' := @fun _ hi _ hx1 hx2 ↦ by exact fsSym_self_of_fixed hi hx1 hx2
  sym_braid' := @fun _ _ hi hj hij _ _ _ ↦ by
    rcases hij with h | h
    · exact fsSym_braid_lt hi h
    · exact (fsSym_braid_lt hj h).symm
  finite_dim' x := by
    obtain ⟨k, _, a, rfl⟩ := C.exists_rep_above x 0
    refine ⟨k, fun i hi_gt hi1 ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    let b : C.Cell m := C.degenLastDiagram.map (homOfLE (by omega : k ≤ m)) a
    rw [← C.ι_map (homOfLE (by omega : k ≤ m)) a, ← C.ι_embedStep m b,
      fsFace_false_eq_self_iff_ι hi1 (le_refl _)]
    exact congrArg (C.degen (m + 1) hi1 (le_refl _))
      (C.face_degen_eq (i := m + 1) hi1 (le_refl _) false b)

@[simp]
lemma fsObj_face (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) (α : Bool) (x : fsCell C) :
    (fsObj C).face i hi α x = fsFace C i hi α x := rfl

lemma fsObj_composable_iff (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) (x y : fsCell C) :
    (fsObj C).Composable i hi x y ↔ fsFace C i hi true x = fsFace C i hi false y :=
  fsCat_composable_iff C i hi x y

lemma fsObj_comp_eq (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) {x y : fsCell C}
    (h : (fsObj C).Composable i hi x y) :
    (fsObj C).comp i hi x y h =
      fsCompOf C i hi x y ((fsObj_composable_iff C i hi x y).mp h) :=
  fsCat_comp_eq C i hi h

lemma fsObj_comp_ι (C : ClassCubOmegaCat.{u}) {n : ℕ} (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n + 1)
    {a b : C.Cell (n + 1)} (h0 : C.face i hi hin true a = C.face i hi hin false b)
    (h : (fsObj C).Composable i hi (C.ι (n + 1) a) (C.ι (n + 1) b)) :
    (fsObj C).comp i hi (C.ι (n + 1) a) (C.ι (n + 1) b) h =
      C.ι (n + 1) (C.comp i hi hin a b h0) :=
  fsComp_ι C i hi hin h0 h

@[simp]
lemma fsObj_sym (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) (x : fsCell C) :
    (fsObj C).sym i hi x = fsSym C i hi x := rfl

@[simp]
lemma fsObj_invSym (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) (x : fsCell C) :
    (fsObj C).invSym i hi x = fsInvSym C i hi x := rfl

lemma fsIsFixed_iff_ι (C : ClassCubOmegaCat.{u}) {n : ℕ} (i : ℕ) (hi : 1 ≤ i)
    (hin : i ≤ n + 1) (a : C.Cell (n + 1)) :
    (fsObj C).IsFixed i hi (C.ι (n + 1) a) ↔
      C.degen i hi hin (C.face i hi hin false a) = a :=
  fsFace_false_eq_self_iff_ι hi hin a

/-! ### Morphism Action `fsMap` and the Functor `FS` (`SSS:FS`, `L:FS-well-defined`) -/

/-- Underlying cell map of $F_{\mathrm{S}}(F) : \mathrm{colim}\,\Ccal \to \mathrm{colim}\,\Dcal$.
-/
def fsMapFun {C D : ClassCubOmegaCat.{u}} (F : C.Morphism D) : fsCell C → fsCell D :=
  C.descFrom 0 (fun m _ a ↦ D.ι m (F.mapCell m a))
    (fun {m} _ a ↦ by
      rw [← D.ι_embedStep m]
      exact congrArg (D.ι (m + 1)) (F.map_degen (m + 1) (by omega) (le_refl _) a))

lemma fsMapFun_ι {C D : ClassCubOmegaCat.{u}} (F : C.Morphism D) (n : ℕ) (a : C.Cell n) :
    fsMapFun F (C.ι n a) = D.ι n (F.mapCell n a) :=
  C.descFrom_ι 0 _ _ (Nat.zero_le n) a

/-- Morphism $F_{\mathrm{S}}(F) : F_{\mathrm{S}}(\Ccal) \to F_{\mathrm{S}}(\Dcal)$ in
$\mathrm{Sin}_\omega$ induced by a classical cubical morphism $F : \Ccal \to \Dcal$. -/
def fsMap {C D : ClassCubOmegaCat.{u}} (F : C.Morphism D) :
    (fsObj C).Morphism (fsObj D) where
  toFun := fsMapFun F
  map_face' i hi α x := by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ x hi
    rw [fsObj_face, fsFace_ι C i hi hin α a, fsMapFun_ι, fsMapFun_ι,
      fsObj_face, fsFace_ι D i hi hin α _, F.map_degen, F.map_face]
  map_comp' i hi {x y} h h' := by
    obtain ⟨n, hin, a, b, rfl, rfl⟩ := C.exists_pair_succ_above x y hi
    have h0 := face_eq_of_fsFace_eq hi hin ((fsObj_composable_iff C i hi _ _).mp h)
    have h0' : D.face i hi hin true (F.mapCell (n + 1) a) =
        D.face i hi hin false (F.mapCell (n + 1) b) := by
      rw [← F.map_face, ← F.map_face, h0]
    rw [fsObj_comp_ι C i hi hin h0 h, fsMapFun_ι, F.map_comp i hi hin h0 h0']
    exact (fsComp_eq_ι hi hin (fsMapFun_ι F (n + 1) a) (fsMapFun_ι F (n + 1) b) h').symm
  map_sym' i hi {x} _hx := by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_succ x (by omega : 1 ≤ i + 1)
    rw [fsObj_sym, fsSym_ι C i hi hin a, fsMapFun_ι, fsMapFun_ι,
      fsObj_sym, fsSym_ι D i hi hin _, F.map_degen, F.map_face]

@[simp]
lemma fsMap_ι {C D : ClassCubOmegaCat.{u}} (F : C.Morphism D) (n : ℕ) (a : C.Cell n) :
    (fsMap F).toFun (C.ι n a) = D.ι n (F.mapCell n a) :=
  fsMapFun_ι F n a

/-- Functor $F_{\mathrm{S}} : \mathrm{Cub}_\omega \to \mathrm{Sin}_\omega$ (`SSS:FS`,
`L:FS-well-defined`). -/
noncomputable def FS : ClassCubOmegaCat.{u} ⥤ SingleSetCubOmegaCat.Obj.{u} where
  obj C := ⟨fsCell C, fsObj C⟩
  map F := fsMap F
  map_id C := SingleSetCubOmegaCat.Morphism.ext (funext fun x ↦ by
    obtain ⟨n, _, a, rfl⟩ := C.exists_rep_above x 0
    exact fsMap_ι (𝟙 C) n a)
  map_comp {C D E} F G := SingleSetCubOmegaCat.Morphism.ext (funext fun x ↦ by
    obtain ⟨n, _, a, rfl⟩ := C.exists_rep_above x 0
    change (fsMap (F ≫ G)).toFun (C.ι n a) = (fsMap G).toFun ((fsMap F).toFun (C.ι n a))
    rw [fsMap_ι, fsMap_ι, fsMap_ι]; rfl)

end Papers.arxiv_2401_10553
