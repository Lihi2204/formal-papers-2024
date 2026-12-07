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

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.NatIso
public import Papers.arxiv_2401_10553.EquivalenceFC
public import Papers.arxiv_2401_10553.EquivalenceFS

/-!
# Equivalence $\mathrm{Sin}_\omega \simeq \mathrm{Cub}_\omega$ (`T:EquivSinSetClass`)

This module formalizes the equivalence of categories between single-set cubical
$\omega$-categories and classical cubical $\omega$-categories from Malbos, Massacrier, and
Struth (`arXiv:2401.10553v3`, Section 3.2 `\label{SS:EquivalenceWithCubicalCategories}`):

1. **Natural Isomorphism $\mu : F_{\mathrm{S}} \circ F_{\mathrm{C}} \Rightarrow \mathrm{id}$**:
`muHom`, `muInv`,
   `FS_FC_map`, and `natIsoFSFCId`.
2. **Natural Isomorphism $\eta : \mathrm{id} \Rightarrow F_{\mathrm{C}} \circ F_{\mathrm{S}}$**:
`etaHom`, `contractAbove`,
   `etaInvMapCell`, `etaInv`, and `natIsoIdFCFS`.
3. **Categorical Equivalence**:
   `equivSinSetClass : SingleSetCubOmegaCat.Obj.{u} ≌ ClassCubOmegaCat.{u}` with
   `functor := FC`, `inverse := FS`, `unitIso := natIsoFSFCId.symm`, and
   `counitIso := natIsoIdFCFS.symm`, explicitly verifying the triangle identity
   `functor_unitIso_comp`.

## Main declarations

- `muHom`, `muInv`, `FS_FC_map`, `natIsoFSFCId` (`L:NatIsoFSFCId`)
- `etaHom`, `contractAbove`, `etaInvMapCell`, `etaInv`, `natIsoIdFCFS` (`L:NatIsoIdFCFS`)
- `equivSinSetClass` (`T:EquivSinSetClass`)

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v3`, Section 3.2 `\label{SS:EquivalenceWithCubicalCategories}`):

- `\label{SSS:NaturalIsomorphism1}`, `\label{L:NatIsoFSFCId}`: `muHom`, `muInv`, `FS_FC_map`,
  `natIsoFSFCId`.
- `\label{SSS:NaturalIsomorphism2}`, `\label{L:NatIsoIdFCFS}`: `etaHom`, `contractAbove`,
  `etaInvMapCell`, `etaInv`, `natIsoIdFCFS`.
- `\label{T:EquivSinSetClass}`: `equivSinSetClass`.

## Formalization Notes

None (uses the repaired `ClassCubOmegaCat.interchange'` with `i ≠ j` inherited from
`ClassicalCubical.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u

/-! ### Auxiliary Helpers -/

private lemma exists_rep_succ {C : ClassCubOmegaCat.{u}} (x : fsCell C) {k₀ : ℕ}
    (hk : 1 ≤ k₀) :
    ∃ n, k₀ ≤ n + 1 ∧ ∃ a : C.Cell (n + 1), C.ι (n + 1) a = x := by
  obtain ⟨m, hm, a, ha⟩ := C.exists_rep_above x k₀
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact ⟨n, hm, a, ha⟩

private lemma degen_congr_idx {C : ClassCubOmegaCat.{u}} {n i j : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n + 1) (hj : 1 ≤ j) (hjn : j ≤ n + 1) (hij : i = j) (a : C.Cell n) :
    C.degen i hi hin a = C.degen j hj hjn a := by
  subst hij; rfl

/-! ### Natural Isomorphism $\mu : F_{\mathrm{S}} \circ F_{\mathrm{C}} \Rightarrow \mathrm{id}$
(`SSS:NaturalIsomorphism1`, `L:NatIsoFSFCId`) -/

lemma fcObj_embedStep_val {S : Type u} (C : SingleSetCubOmegaCat.{u} S) (m : ℕ)
    (a : (fcObj C).Cell m) : ((fcObj C).embedStep m a).1 = a.1 := by
  change ((fcObj C).degen (m + 1) (by omega) (le_refl _) a).1 = a.1
  rw [fcObj_degen_val, Nat.sub_self, SingleSetCubOmegaCat.invSymcomp_zero]

private lemma fcObj_degenLastDiagram_map_val {S : Type u} (C : SingleSetCubOmegaCat.{u} S)
    {n m : ℕ} (f : n ⟶ m) (a : (fcObj C).Cell n) :
    ((fcObj C).degenLastDiagram.map f a).1 = a.1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  rw [Subsingleton.elim f (homOfLE (Nat.le_add_right n d))]
  clear f
  induction d with
  | zero =>
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right n 0)) (𝟙 n),
      (fcObj C).degenLastDiagram.map_id]
    rfl
  | @succ d ih =>
    have hcomp : homOfLE (Nat.le_add_right n (d + 1)) =
        homOfLE (Nat.le_add_right n d) ≫ homOfLE (Nat.le_succ (n + d)) :=
      Subsingleton.elim _ _
    rw [hcomp, (fcObj C).degenLastDiagram.map_comp]
    let b : (fcObj C).Cell (n + d) :=
      (fcObj C).degenLastDiagram.map (homOfLE (Nat.le_add_right n d)) a
    change ((fcObj C).degenLastDiagram.map (homOfLE (Nat.le_succ (n + d))) b).1 = a.1
    rw [ClassCubOmegaCat.degenLastDiagram_map_succ (fcObj C) (n + d) b,
      fcObj_embedStep_val, ih]

/-- Component morphism $\mu_{\mathcal{S}} : F_{\mathrm{S}}(F_{\mathrm{C}}(\mathcal{S})) \to
\mathcal{S}$ (`SSS:NaturalIsomorphism1`, `L:NatIsoFSFCId`). -/
noncomputable def muHom (A : SingleSetCubOmegaCat.Obj.{u}) : (FC ⋙ FS).obj A ⟶ A where
  toFun := (fcObj A.str).descFrom 0 (fun _ _ a ↦ a.1)
    (fun _ a ↦ fcObj_embedStep_val A.str _ a)
  map_face' i hi α x := by
    have h_ι (m : ℕ) (b : (fcObj A.str).Cell m) :
        (fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
          (fun _ c ↦ fcObj_embedStep_val A.str _ c) ((fcObj A.str).ι m b) = b.1 :=
      (fcObj A.str).descFrom_ι 0 _ _ (Nat.zero_le m) b
    obtain ⟨n, hin, a, ha⟩ := exists_rep_succ (C := fcObj A.str) x hi
    have hx : x = (fcObj A.str).ι (n + 1) a := ha.symm
    subst hx
    change (fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
        (fun _ c ↦ fcObj_embedStep_val A.str _ c)
        ((fsObj (fcObj A.str)).face i hi α ((fcObj A.str).ι (n + 1) a)) =
      A.str.face i hi α ((fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
        (fun _ c ↦ fcObj_embedStep_val A.str _ c) ((fcObj A.str).ι (n + 1) a))
    rw [fsObj_face, fsFace_ι (fcObj A.str) i hi hin α a, h_ι, h_ι]
    exact fcDegen_fcFace_val A.str i hi hin α a
  map_comp' i hi {x y} h h' := by
    have h_ι (m : ℕ) (b : (fcObj A.str).Cell m) :
        (fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
          (fun _ c ↦ fcObj_embedStep_val A.str _ c) ((fcObj A.str).ι m b) = b.1 :=
      (fcObj A.str).descFrom_ι 0 _ _ (Nat.zero_le m) b
    obtain ⟨n, hin, a, b, ha, hb⟩ := (fcObj A.str).exists_pair_succ_above x y hi
    have hx : x = (fcObj A.str).ι (n + 1) a := ha.symm
    have hy : y = (fcObj A.str).ι (n + 1) b := hb.symm
    subst hx hy
    have h0' : (fsObj (fcObj A.str)).Composable i hi
        ((fcObj A.str).ι (n + 1) a) ((fcObj A.str).ι (n + 1) b) := h
    have hcomp_str : A.str.Composable i hi a.1 b.1 := by
      rw [h_ι, h_ι] at h'; exact h'
    have h0 : (fcObj A.str).face i hi hin true a = (fcObj A.str).face i hi hin false b :=
      (fcObj_composable_iff A.str i hi hin a b).mpr hcomp_str
    change (fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
        (fun _ c ↦ fcObj_embedStep_val A.str _ c)
        ((fsObj (fcObj A.str)).comp i hi ((fcObj A.str).ι (n + 1) a)
          ((fcObj A.str).ι (n + 1) b) h0') =
      A.str.comp i hi
        ((fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
          (fun _ c ↦ fcObj_embedStep_val A.str _ c) ((fcObj A.str).ι (n + 1) a))
        ((fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
          (fun _ c ↦ fcObj_embedStep_val A.str _ c) ((fcObj A.str).ι (n + 1) b)) h'
    rw [fsObj_comp_ι (fcObj A.str) i hi hin h0 h0', h_ι, fcObj_comp_val]
    exact (A.str.cat i hi).comp_congr_cells
      (h_ι (n + 1) a).symm (h_ι (n + 1) b).symm _ h'
  map_sym' i hi {x} hx := by
    have h_ι (m : ℕ) (b : (fcObj A.str).Cell m) :
        (fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
          (fun _ c ↦ fcObj_embedStep_val A.str _ c) ((fcObj A.str).ι m b) = b.1 :=
      (fcObj A.str).descFrom_ι 0 _ _ (Nat.zero_le m) b
    obtain ⟨n, hin, a, ha⟩ := exists_rep_succ (C := fcObj A.str) x (by omega : 1 ≤ i + 1)
    have hx_eq : x = (fcObj A.str).ι (n + 1) a := ha.symm
    subst hx_eq
    have hx0 : (fsObj (fcObj A.str)).IsFixed i hi ((fcObj A.str).ι (n + 1) a) := hx
    have hfix_fc : (fcObj A.str).degen i hi (by omega)
        ((fcObj A.str).face i hi (by omega) false a) = a :=
      (fsIsFixed_iff_ι (fcObj A.str) i hi (by omega) a).mp hx0
    have hfix_a : A.str.IsFixed i hi a.1 := by
      rw [SingleSetCubOmegaCat.isFixed_iff]
      calc
        A.str.face i hi false a.1
            = ((fcObj A.str).degen i hi (by omega)
                ((fcObj A.str).face i hi (by omega) false a)).1 :=
              (fcDegen_fcFace_val A.str i hi (by omega) false a).symm
        _ = a.1 := congrArg Subtype.val hfix_fc
    change (fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
        (fun _ c ↦ fcObj_embedStep_val A.str _ c)
        ((fsObj (fcObj A.str)).sym i hi ((fcObj A.str).ι (n + 1) a)) =
      A.str.sym i hi ((fcObj A.str).descFrom 0 (fun _ _ c ↦ c.1)
        (fun _ c ↦ fcObj_embedStep_val A.str _ c) ((fcObj A.str).ι (n + 1) a))
    rw [fsObj_sym, fsSym_ι (fcObj A.str) i hi hin a, h_ι, h_ι,
      fcObj_degen_val, fcObj_face_val]
    have hlen : n + 1 - i = 1 + (n + 1 - (i + 1)) := by omega
    have hface_fix : A.str.IsFixed (i + 1) (by omega)
        (A.str.sym i hi (A.str.face i hi false a.1)) :=
      A.str.sym_fixed hi (A.str.isFixed_face_self i hi false a.1)
    rw [hlen, A.str.symcomp_add i hi 1 (n + 1 - (i + 1))]
    have hs1 : A.str.symcomp i hi 1 (A.str.face i hi false a.1) =
        A.str.sym i hi (A.str.face i hi false a.1) := by
      rw [SingleSetCubOmegaCat.symcomp_succ, SingleSetCubOmegaCat.symcomp_zero,
        A.str.sym_congr_idx (by omega) hi (Nat.add_zero i)]
    rw [hs1, A.str.invSymcomp_symcomp (i := i + 1) (by omega) (n + 1 - (i + 1)) hface_fix,
      (A.str.isFixed_iff i hi a.1).mp hfix_a]

@[simp]
lemma muHom_ι (A : SingleSetCubOmegaCat.Obj.{u}) (n : ℕ) (a : (fcObj A.str).Cell n) :
    (muHom A).toFun ((fcObj A.str).ι n a) = a.1 :=
  (fcObj A.str).descFrom_ι 0 (fun _ _ c ↦ c.1) (fun _ c ↦ fcObj_embedStep_val A.str _ c)
    (Nat.zero_le n) a

private lemma fcObj_ι_eq_of_isFixedAbove {A : SingleSetCubOmegaCat.Obj.{u}} {x : A.Carrier}
    {k m : ℕ} (hk : A.str.IsFixedAbove k x) (hm : A.str.IsFixedAbove m x) :
    (fcObj A.str).ι k ⟨x, hk⟩ = (fcObj A.str).ι m ⟨x, hm⟩ := by
  let a : (fcObj A.str).Cell k := ⟨x, hk⟩
  let b : (fcObj A.str).Cell m := ⟨x, hm⟩
  rw [(fcObj A.str).ι_eq_iff_of_le a b (homOfLE (le_max_left k m)) (homOfLE (le_max_right k m))]
  apply Subtype.ext
  exact (fcObj_degenLastDiagram_map_val A.str (homOfLE (le_max_left k m)) a).trans
    (fcObj_degenLastDiagram_map_val A.str (homOfLE (le_max_right k m)) b).symm

private lemma muInv_raw_muHom (A : SingleSetCubOmegaCat.Obj.{u})
    (y : ((FC ⋙ FS).obj A).Carrier) :
    ((fcObj A.str).ι (A.str.finite_dim ((muHom A).toFun y)).choose
      ⟨(muHom A).toFun y, (A.str.finite_dim ((muHom A).toFun y)).choose_spec⟩ :
        ((FC ⋙ FS).obj A).Carrier) = y := by
  obtain ⟨n, _, a, ha⟩ := (fcObj A.str).exists_rep_above y 0
  have hy : y = (fcObj A.str).ι n a := ha.symm
  subst hy
  have heq := congrArg
    (fun z ↦ (fcObj A.str).ι (A.str.finite_dim z).choose ⟨z, (A.str.finite_dim z).choose_spec⟩)
    (muHom_ι A n a)
  exact heq.trans (fcObj_ι_eq_of_isFixedAbove (A.str.finite_dim a.1).choose_spec a.2)

/-- Inverse component morphism $\mu_{\mathcal{S}}^{-1} : \mathcal{S} \to
F_{\mathrm{S}}(F_{\mathrm{C}}(\mathcal{S}))$ (`SSS:NaturalIsomorphism1`, `L:NatIsoFSFCId`). -/
noncomputable def muInv (A : SingleSetCubOmegaCat.Obj.{u}) : A ⟶ (FC ⋙ FS).obj A where
  toFun x := (fcObj A.str).ι (A.str.finite_dim x).choose ⟨x, (A.str.finite_dim x).choose_spec⟩
  map_face' i hi α x := by
    let g : A.Carrier → ((FC ⋙ FS).obj A).Carrier := fun z ↦
      (fcObj A.str).ι (A.str.finite_dim z).choose ⟨z, (A.str.finite_dim z).choose_spec⟩
    have hfg (z : A.Carrier) : (muHom A).toFun (g z) = z := muHom_ι A _ _
    change g (A.str.face i hi α x) = ((FC ⋙ FS).obj A).str.face i hi α (g x)
    calc
      g (A.str.face i hi α x)
          = g (A.str.face i hi α ((muHom A).toFun (g x))) := by rw [hfg x]
      _ = g ((muHom A).toFun (((FC ⋙ FS).obj A).str.face i hi α (g x))) := by
            rw [(muHom A).map_face]
      _ = ((FC ⋙ FS).obj A).str.face i hi α (g x) := muInv_raw_muHom A _
  map_comp' i hi {x y} h h' := by
    let g : A.Carrier → ((FC ⋙ FS).obj A).Carrier := fun z ↦
      (fcObj A.str).ι (A.str.finite_dim z).choose ⟨z, (A.str.finite_dim z).choose_spec⟩
    have hfg (z : A.Carrier) : (muHom A).toFun (g z) = z := muHom_ι A _ _
    have hA : A.str.Composable i hi ((muHom A).toFun (g x)) ((muHom A).toFun (g y)) := by
      rw [hfg x, hfg y]; exact h
    change g (A.str.comp i hi x y h) = ((FC ⋙ FS).obj A).str.comp i hi (g x) (g y) h'
    calc
      g (A.str.comp i hi x y h)
          = g (A.str.comp i hi ((muHom A).toFun (g x)) ((muHom A).toFun (g y)) hA) :=
            congrArg g ((A.str.cat i hi).comp_congr_cells (hfg x).symm (hfg y).symm h hA)
      _ = g ((muHom A).toFun (((FC ⋙ FS).obj A).str.comp i hi (g x) (g y) h')) := by
            rw [(muHom A).map_comp i hi h' hA]
      _ = ((FC ⋙ FS).obj A).str.comp i hi (g x) (g y) h' := muInv_raw_muHom A _
  map_sym' i hi {x} hx := by
    let g : A.Carrier → ((FC ⋙ FS).obj A).Carrier := fun z ↦
      (fcObj A.str).ι (A.str.finite_dim z).choose ⟨z, (A.str.finite_dim z).choose_spec⟩
    have hfg (z : A.Carrier) : (muHom A).toFun (g z) = z := muHom_ι A _ _
    have hface : ((FC ⋙ FS).obj A).str.face i hi false (g x) =
        g (A.str.face i hi false x) := by
      calc
        ((FC ⋙ FS).obj A).str.face i hi false (g x)
            = g ((muHom A).toFun (((FC ⋙ FS).obj A).str.face i hi false (g x))) :=
              (muInv_raw_muHom A _).symm
        _ = g (A.str.face i hi false ((muHom A).toFun (g x))) := by rw [(muHom A).map_face]
        _ = g (A.str.face i hi false x) := by rw [hfg x]
    have hGx : ((FC ⋙ FS).obj A).str.IsFixed i hi (g x) := by
      rw [SingleSetCubOmegaCat.isFixed_iff, hface, (A.str.isFixed_iff i hi x).mp hx]
    change g (A.str.sym i hi x) = ((FC ⋙ FS).obj A).str.sym i hi (g x)
    calc
      g (A.str.sym i hi x)
          = g (A.str.sym i hi ((muHom A).toFun (g x))) := by rw [hfg x]
      _ = g ((muHom A).toFun (((FC ⋙ FS).obj A).str.sym i hi (g x))) := by
            rw [(muHom A).map_sym i hi hGx]
      _ = ((FC ⋙ FS).obj A).str.sym i hi (g x) := muInv_raw_muHom A _

lemma muInv_apply_eq_ι (A : SingleSetCubOmegaCat.Obj.{u}) (x : A.Carrier) (m : ℕ)
    (hm : A.str.IsFixedAbove m x) :
    (muInv A).toFun x = (fcObj A.str).ι m ⟨x, hm⟩ :=
  fcObj_ι_eq_of_isFixedAbove (A.str.finite_dim x).choose_spec hm

@[simp]
lemma muHom_apply_muInv (A : SingleSetCubOmegaCat.Obj.{u}) (x : A.Carrier) :
    (muHom A).toFun ((muInv A).toFun x) = x :=
  muHom_ι A _ _

@[simp]
lemma muInv_apply_muHom (A : SingleSetCubOmegaCat.Obj.{u})
    (y : ((FC ⋙ FS).obj A).Carrier) :
    (muInv A).toFun ((muHom A).toFun y) = y :=
  muInv_raw_muHom A y

@[simp]
lemma muHom_muInv (A : SingleSetCubOmegaCat.Obj.{u}) : muInv A ≫ muHom A = 𝟙 A := by
  apply SingleSetCubOmegaCat.Morphism.ext
  funext x
  exact muHom_apply_muInv A x

@[simp]
lemma muInv_muHom (A : SingleSetCubOmegaCat.Obj.{u}) :
    muHom A ≫ muInv A = 𝟙 ((FC ⋙ FS).obj A) := by
  apply SingleSetCubOmegaCat.Morphism.ext
  funext y
  exact muInv_apply_muHom A y

lemma FS_FC_map_ι {A B : SingleSetCubOmegaCat.Obj.{u}} (f : A ⟶ B) (n : ℕ)
    (a : (fcObj A.str).Cell n) :
    ((FC ⋙ FS).map f).toFun ((fcObj A.str).ι n a) =
      (fcObj B.str).ι n ⟨f.toFun a.1, f.map_isFixedAbove a.2⟩ := by
  change (fsMap (fcMap f)).toFun ((fcObj A.str).ι n a) = _
  rw [fsMap_ι, fcMap_mapCell]

lemma muHom_naturality {A B : SingleSetCubOmegaCat.Obj.{u}} (f : A ⟶ B) :
    (FC ⋙ FS).map f ≫ muHom B = muHom A ≫ f := by
  apply SingleSetCubOmegaCat.Morphism.ext
  funext y
  obtain ⟨n, _, a, rfl⟩ := (fcObj A.str).exists_rep_above y 0
  change (muHom B).toFun (((FC ⋙ FS).map f).toFun ((fcObj A.str).ι n a)) =
    f.toFun ((muHom A).toFun ((fcObj A.str).ι n a))
  rw [FS_FC_map_ι]
  exact (muHom_ι B n ⟨f.toFun a.1, f.map_isFixedAbove a.2⟩).trans
    (congrArg f.toFun (muHom_ι A n a).symm)

lemma muInv_naturality {A B : SingleSetCubOmegaCat.Obj.{u}} (f : A ⟶ B) :
    f ≫ muInv B = muInv A ≫ (FC ⋙ FS).map f := by
  apply SingleSetCubOmegaCat.Morphism.ext
  funext x
  obtain ⟨k, hk⟩ := A.str.finite_dim x
  change (muInv B).toFun (f.toFun x) = ((FC ⋙ FS).map f).toFun ((muInv A).toFun x)
  rw [muInv_apply_eq_ι A x k hk, FS_FC_map_ι f k ⟨x, hk⟩]
  exact muInv_apply_eq_ι B (f.toFun x) k (f.map_isFixedAbove hk)

lemma FS_FC_map_apply {A B : SingleSetCubOmegaCat.Obj.{u}} (f : A ⟶ B)
    (y : ((FC ⋙ FS).obj A).Carrier) :
    ((FC ⋙ FS).map f).toFun y = (muInv B).toFun (f.toFun ((muHom A).toFun y)) := by
  have hnat := congrArg (fun m ↦ (muInv B).toFun (m.toFun y)) (muHom_naturality f)
  change (muInv B).toFun ((muHom B).toFun (((FC ⋙ FS).map f).toFun y)) =
      (muInv B).toFun (f.toFun ((muHom A).toFun y)) at hnat
  rwa [muInv_apply_muHom] at hnat

lemma FS_FC_map {A B : SingleSetCubOmegaCat.Obj.{u}} (f : A ⟶ B) :
    (FC ⋙ FS).map f = muHom A ≫ f ≫ muInv B := by
  apply SingleSetCubOmegaCat.Morphism.ext
  funext y
  exact FS_FC_map_apply f y

/-- Natural isomorphism $\mu : F_{\mathrm{S}} \circ F_{\mathrm{C}} \Rightarrow \mathrm{id}$
(`SSS:NaturalIsomorphism1`, `L:NatIsoFSFCId`). -/
noncomputable def natIsoFSFCId : FC ⋙ FS ≅ 𝟭 SingleSetCubOmegaCat.Obj.{u} :=
  NatIso.ofComponents
    (fun A ↦
      { hom := muHom A
        inv := muInv A
        hom_inv_id := muInv_muHom A
        inv_hom_id := muHom_muInv A })
    (fun f ↦ muHom_naturality f)

lemma natIsoFSFCId_hom_app (A : SingleSetCubOmegaCat.Obj.{u}) :
    natIsoFSFCId.hom.app A = muHom A := rfl

lemma natIsoFSFCId_inv_app (A : SingleSetCubOmegaCat.Obj.{u}) :
    natIsoFSFCId.inv.app A = muInv A := rfl

/-! ### Natural Isomorphism $\eta : \mathrm{id} \Rightarrow F_{\mathrm{C}} \circ F_{\mathrm{S}}$
(`SSS:NaturalIsomorphism2`, `L:NatIsoIdFCFS`) -/

private lemma fsSym_ι_degen {C : ClassCubOmegaCat.{u}} {n j : ℕ} (hj : 1 ≤ j)
    (hjn : j + 1 ≤ n + 1) (u : C.Cell n) :
    fsSym C j hj (C.ι (n + 1) (C.degen j hj (by omega) u)) =
      C.ι (n + 1) (C.degen (j + 1) (by omega) hjn u) := by
  rw [fsSym_ι C j hj hjn _, C.face_degen_eq]

lemma fsObj_symcomp_degen_ι {C : ClassCubOmegaCat.{u}} {n i k : ℕ} (hi : 1 ≤ i)
    (hik : i + k ≤ n + 1) (u : C.Cell n) :
    (fsObj C).symcomp i hi k (C.ι (n + 1) (C.degen i hi (by omega) u)) =
      C.ι (n + 1) (C.degen (i + k) (by omega) hik u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [SingleSetCubOmegaCat.symcomp_succ, ih (by omega), fsObj_sym,
      fsSym_ι_degen (j := i + k) (by omega) (by omega) u]
    exact congrArg (C.ι (n + 1)) (degen_congr_idx (by omega) (by omega) (by omega) hik
      (by omega : i + k + 1 = i + (k + 1)) u)

lemma fsObj_symcomp_degen_last_ι {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n + 1) (u : C.Cell n) :
    (fsObj C).symcomp i hi (n + 1 - i) (C.ι (n + 1) (C.degen i hi hin u)) = C.ι n u := by
  rw [fsObj_symcomp_degen_ι (k := n + 1 - i) hi (by omega) u,
    degen_congr_idx (by omega) (by omega) (by omega) (le_refl _)
      (by omega : i + (n + 1 - i) = n + 1)]
  exact C.ι_embedStep n u

private lemma fsInvSym_ι_degen {C : ClassCubOmegaCat.{u}} {n j : ℕ} (hj : 1 ≤ j)
    (hjn : j + 1 ≤ n + 1) (u : C.Cell n) :
    fsInvSym C j hj (C.ι (n + 1) (C.degen (j + 1) (by omega) hjn u)) =
      C.ι (n + 1) (C.degen j hj (by omega) u) := by
  rw [fsInvSym_ι C j hj hjn _, C.face_degen_eq]

lemma fsObj_invSymcomp_degen_ι {C : ClassCubOmegaCat.{u}} {n i k : ℕ} (hi : 1 ≤ i)
    (hik : i + k ≤ n + 1) (u : C.Cell n) :
    (fsObj C).invSymcomp i hi k (C.ι (n + 1) (C.degen (i + k) (by omega) hik u)) =
      C.ι (n + 1) (C.degen i hi (by omega) u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [SingleSetCubOmegaCat.invSymcomp_succ, fsObj_invSym,
      degen_congr_idx (by omega) hik (by omega) (by omega : i + k + 1 ≤ n + 1)
        (by omega : i + (k + 1) = i + k + 1) u,
      fsInvSym_ι_degen (j := i + k) (by omega) (by omega) u]
    exact ih (by omega)

lemma fsObj_invSymcomp_ι {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n + 1) (u : C.Cell n) :
    (fsObj C).invSymcomp i hi (n + 1 - i) (C.ι n u) = C.ι (n + 1) (C.degen i hi hin u) := by
  rw [← C.ι_embedStep n u]
  change (fsObj C).invSymcomp i hi (n + 1 - i)
      (C.ι (n + 1) (C.degen (n + 1) (by omega) (le_refl _) u)) = _
  rw [degen_congr_idx (by omega) (le_refl _) (by omega) (by omega : i + (n + 1 - i) ≤ n + 1)
    (by omega : n + 1 = i + (n + 1 - i))]
  exact fsObj_invSymcomp_degen_ι (k := n + 1 - i) hi (by omega) u

lemma fsObj_isFixedAbove_ι (C : ClassCubOmegaCat.{u}) (n : ℕ) (a : C.Cell n) :
    (fsObj C).IsFixedAbove n (C.ι n a) := by
  intro i hi_gt hi1
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  let b : C.Cell m := C.degenLastDiagram.map (homOfLE (by omega : n ≤ m)) a
  rw [← C.ι_map (homOfLE (by omega : n ≤ m)) a, ← C.ι_embedStep m b,
    fsIsFixed_iff_ι C (m + 1) hi1 (le_refl _)]
  exact congrArg (C.degen (m + 1) hi1 (le_refl _))
    (C.face_degen_eq (i := m + 1) hi1 (le_refl _) false b)

/-- Component morphism $\eta_{\mathcal{C}} : \mathcal{C} \to
F_{\mathrm{C}}(F_{\mathrm{S}}(\mathcal{C}))$ (`SSS:NaturalIsomorphism2`, `L:NatIsoIdFCFS`). -/
noncomputable def etaHom (C : ClassCubOmegaCat.{u}) : C ⟶ (FS ⋙ FC).obj C where
  mapCell n a := ⟨C.ι n a, fsObj_isFixedAbove_ι C n a⟩
  map_face' {n} i hi1 hin α a := by
    apply Subtype.ext
    let a' : (fcObj (fsObj C)).Cell (n + 1) := ⟨C.ι (n + 1) a, fsObj_isFixedAbove_ι C (n + 1) a⟩
    change C.ι n (C.face i hi1 hin α a) = ((fcObj (fsObj C)).face i hi1 hin α a').1
    rw [fcObj_face_val, fsObj_face, fsFace_ι C i hi1 hin α a]
    exact (fsObj_symcomp_degen_last_ι hi1 hin (C.face i hi1 hin α a)).symm
  map_degen' {n} i hi1 hin a := by
    apply Subtype.ext
    let a' : (fcObj (fsObj C)).Cell n := ⟨C.ι n a, fsObj_isFixedAbove_ι C n a⟩
    change C.ι (n + 1) (C.degen i hi1 hin a) = ((fcObj (fsObj C)).degen i hi1 hin a').1
    rw [fcObj_degen_val]
    exact (fsObj_invSymcomp_ι hi1 hin a).symm
  map_comp' {n} i hi1 hin {a b} h h' := by
    apply Subtype.ext
    let a' : (fcObj (fsObj C)).Cell (n + 1) := ⟨C.ι (n + 1) a, fsObj_isFixedAbove_ι C (n + 1) a⟩
    let b' : (fcObj (fsObj C)).Cell (n + 1) := ⟨C.ι (n + 1) b, fsObj_isFixedAbove_ι C (n + 1) b⟩
    have h'' : (fcObj (fsObj C)).face i hi1 hin true a' =
        (fcObj (fsObj C)).face i hi1 hin false b' := h'
    change C.ι (n + 1) (C.comp i hi1 hin a b h) = ((fcObj (fsObj C)).comp i hi1 hin a' b' h'').1
    rw [fcObj_comp_val]
    exact (fsObj_comp_ι C i hi1 hin h _).symm

lemma etaHom_mapCell (C : ClassCubOmegaCat.{u}) (n : ℕ) (a : C.Cell n) :
    (etaHom C).mapCell n a = ⟨C.ι n a, fsObj_isFixedAbove_ι C n a⟩ := rfl

@[simp]
lemma etaHom_mapCell_val (C : ClassCubOmegaCat.{u}) (n : ℕ) (a : C.Cell n) :
    ((etaHom C).mapCell n a).1 = C.ι n a := rfl

/-- Contraction map $\partial_{n+1,n+1}^- \cdots \partial_{n+k,n+k}^- : \mathcal{C}_{n+k} \to
\mathcal{C}_n$ (`SSS:NaturalIsomorphism2`). -/
def contractAbove (C : ClassCubOmegaCat.{u}) (n : ℕ) : ∀ k : ℕ, C.Cell (n + k) → C.Cell n
  | 0, a => a
  | k + 1, a => contractAbove C n k (C.face (n + k + 1) (by omega) (le_refl _) false a)

@[simp]
lemma contractAbove_zero (C : ClassCubOmegaCat.{u}) (n : ℕ) (a : C.Cell n) :
    contractAbove C n 0 a = a := rfl

@[simp]
lemma contractAbove_succ (C : ClassCubOmegaCat.{u}) (n k : ℕ) (a : C.Cell (n + (k + 1))) :
    contractAbove C n (k + 1) a =
      contractAbove C n k (C.face (n + k + 1) (by omega) (le_refl _) false a) := rfl

lemma contractAbove_embedStep (C : ClassCubOmegaCat.{u}) (n k : ℕ) (a : C.Cell (n + k)) :
    contractAbove C n (k + 1) (C.embedStep (n + k) a) = contractAbove C n k a := by
  rw [contractAbove_succ]
  change contractAbove C n k
      (C.face (n + k + 1) (by omega) (le_refl _) false
        (C.degen (n + k + 1) (by omega) (le_refl _) a)) = _
  rw [C.face_degen_eq]

private lemma contractAbove_eq_of_le (C : ClassCubOmegaCat.{u}) {n k : ℕ}
    (h : n ≤ n + k) (a : C.Cell (n + k)) :
    contractAbove C n (n + k - n) ((Nat.add_sub_of_le h).symm ▸ a) = contractAbove C n k a := by
  have hk : n + k - n = k := Nat.add_sub_cancel_left n k
  have hcast : ∀ (k' : ℕ) (hk' : k' = k) (heq : n + k = n + k'),
      contractAbove C n k' (heq ▸ a) = contractAbove C n k a := by
    intro k' hk' _; subst hk'; rfl
  exact hcast (n + k - n) hk _

/-- Component map $(\overline{\eta}_{\mathcal{C}})_n :
F_{\mathrm{C}}(F_{\mathrm{S}}(\mathcal{C}))_n \to \mathcal{C}_n$ descending `contractAbove` from
the sequential colimit (`L:NatIsoIdFCFS`). -/
def etaInvMapCell (C : ClassCubOmegaCat.{u}) (n : ℕ)
    (b : (fcObj (fsObj C)).Cell n) : C.Cell n :=
  C.descFrom n (fun m hm a ↦ contractAbove C n (m - n) ((Nat.add_sub_of_le hm).symm ▸ a))
    (fun {m} hm a ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      change contractAbove C n (n + (k + 1) - n)
          ((Nat.add_sub_of_le (by omega : n ≤ n + (k + 1))).symm ▸ C.embedStep (n + k) a) =
        contractAbove C n (n + k - n) ((Nat.add_sub_of_le hm).symm ▸ a)
      rw [contractAbove_eq_of_le C (by omega : n ≤ n + (k + 1)) (C.embedStep (n + k) a),
        contractAbove_eq_of_le C hm a]
      exact contractAbove_embedStep C n k a)
    b.1

lemma etaInvMapCell_ι (C : ClassCubOmegaCat.{u}) {n k : ℕ} (a : C.Cell (n + k))
    (hfix : (fsObj C).IsFixedAbove n (C.ι (n + k) a)) :
    etaInvMapCell C n ⟨C.ι (n + k) a, hfix⟩ = contractAbove C n k a := by
  dsimp [etaInvMapCell]
  rw [C.descFrom_ι n _ _ (by omega : n ≤ n + k) a]
  exact contractAbove_eq_of_le C (by omega) a

private lemma ι_contractAbove_eq (C : ClassCubOmegaCat.{u}) (n : ℕ) :
    ∀ (k : ℕ) (a : C.Cell (n + k)),
      (fsObj C).IsFixedAbove n (C.ι (n + k) a) →
      C.ι n (contractAbove C n k a) = C.ι (n + k) a
  | 0, a, _ => rfl
  | k + 1, a, hfix => by
    let a' : C.Cell (n + k) := C.face (n + k + 1) (by omega) (le_refl _) false a
    have hfix_step : (fsObj C).IsFixed (n + k + 1) (by omega) (C.ι (n + k + 1) a) :=
      hfix (n + k + 1) (by omega) (by omega)
    have hstep : C.embedStep (n + k) a' = a :=
      (fsIsFixed_iff_ι C (n + k + 1) (by omega) (le_refl _) a).mp hfix_step
    have hι : C.ι (n + k) a' = C.ι (n + k + 1) a := by
      rw [← hstep, C.ι_embedStep]
    have hfix' : (fsObj C).IsFixedAbove n (C.ι (n + k) a') := by
      rw [hι]; exact hfix
    rw [contractAbove_succ, ι_contractAbove_eq C n k a' hfix']
    exact hι

@[simp]
lemma etaInv_etaHom (C : ClassCubOmegaCat.{u}) (n : ℕ) (a : C.Cell n) :
    etaInvMapCell C n ((etaHom C).mapCell n a) = a :=
  (etaInvMapCell_ι C (n := n) (k := 0) a (fsObj_isFixedAbove_ι C n a)).trans
    (contractAbove_zero C n a)

@[simp]
lemma etaHom_etaInv (C : ClassCubOmegaCat.{u}) (n : ℕ) (b : (fcObj (fsObj C)).Cell n) :
    (etaHom C).mapCell n (etaInvMapCell C n b) = b := by
  obtain ⟨m, hm, a, ha⟩ := C.exists_rep_above b.1 n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hfix : (fsObj C).IsFixedAbove n (C.ι (n + k) a) := by
    rw [ha]; exact b.2
  have hb : b = ⟨C.ι (n + k) a, hfix⟩ := Subtype.ext ha.symm
  rw [hb, etaInvMapCell_ι]
  apply Subtype.ext
  change C.ι n (contractAbove C n k a) = C.ι (n + k) a
  exact ι_contractAbove_eq C n k a hfix

/-- Inverse component morphism $\overline{\eta}_{\mathcal{C}} :
F_{\mathrm{C}}(F_{\mathrm{S}}(\mathcal{C})) \to \mathcal{C}$
(`SSS:NaturalIsomorphism2`, `L:NatIsoIdFCFS`). -/
noncomputable def etaInv (C : ClassCubOmegaCat.{u}) : (FS ⋙ FC).obj C ⟶ C where
  mapCell n b := etaInvMapCell C n b
  map_face' {n} i hi1 hin α b := by
    let b' : (fcObj (fsObj C)).Cell (n + 1) := b
    change etaInvMapCell C n ((fcObj (fsObj C)).face i hi1 hin α b') =
      C.face i hi1 hin α (etaInvMapCell C (n + 1) b')
    have hb : (etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) b') = b' :=
      etaHom_etaInv C (n + 1) b'
    have hface : ((fcObj (fsObj C)).face i hi1 hin α
          ((etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) b'))) =
        (etaHom C).mapCell n (C.face i hi1 hin α (etaInvMapCell C (n + 1) b')) :=
      ((etaHom C).map_face i hi1 hin α (etaInvMapCell C (n + 1) b')).symm
    calc
      etaInvMapCell C n ((fcObj (fsObj C)).face i hi1 hin α b')
          = etaInvMapCell C n ((fcObj (fsObj C)).face i hi1 hin α
              ((etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) b'))) := by rw [hb]
      _ = etaInvMapCell C n ((etaHom C).mapCell n
            (C.face i hi1 hin α (etaInvMapCell C (n + 1) b'))) :=
            congrArg (etaInvMapCell C n) hface
      _ = C.face i hi1 hin α (etaInvMapCell C (n + 1) b') := etaInv_etaHom C n _
  map_degen' {n} i hi1 hin b := by
    let b' : (fcObj (fsObj C)).Cell n := b
    change etaInvMapCell C (n + 1) ((fcObj (fsObj C)).degen i hi1 hin b') =
      C.degen i hi1 hin (etaInvMapCell C n b')
    have hb : (etaHom C).mapCell n (etaInvMapCell C n b') = b' := etaHom_etaInv C n b'
    have hdegen : ((fcObj (fsObj C)).degen i hi1 hin
          ((etaHom C).mapCell n (etaInvMapCell C n b'))) =
        (etaHom C).mapCell (n + 1) (C.degen i hi1 hin (etaInvMapCell C n b')) :=
      ((etaHom C).map_degen i hi1 hin (etaInvMapCell C n b')).symm
    calc
      etaInvMapCell C (n + 1) ((fcObj (fsObj C)).degen i hi1 hin b')
          = etaInvMapCell C (n + 1) ((fcObj (fsObj C)).degen i hi1 hin
              ((etaHom C).mapCell n (etaInvMapCell C n b'))) := by rw [hb]
      _ = etaInvMapCell C (n + 1) ((etaHom C).mapCell (n + 1)
            (C.degen i hi1 hin (etaInvMapCell C n b'))) :=
            congrArg (etaInvMapCell C (n + 1)) hdegen
      _ = C.degen i hi1 hin (etaInvMapCell C n b') := etaInv_etaHom C (n + 1) _
  map_comp' {n} i hi1 hin {a b} h h' := by
    let a' : (fcObj (fsObj C)).Cell (n + 1) := a
    let b' : (fcObj (fsObj C)).Cell (n + 1) := b
    have h0 : (fcObj (fsObj C)).face i hi1 hin true a' =
        (fcObj (fsObj C)).face i hi1 hin false b' := h
    have ha : (etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) a') = a' :=
      etaHom_etaInv C (n + 1) a'
    have hb : (etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) b') = b' :=
      etaHom_etaInv C (n + 1) b'
    have hFC : (fcObj (fsObj C)).face i hi1 hin true
          ((etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) a')) =
        (fcObj (fsObj C)).face i hi1 hin false
          ((etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) b')) := by
      rw [ha, hb]; exact h0
    have hcomp : ((fcObj (fsObj C)).comp i hi1 hin
          ((etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) a'))
          ((etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) b')) hFC) =
        (etaHom C).mapCell (n + 1)
          (C.comp i hi1 hin (etaInvMapCell C (n + 1) a') (etaInvMapCell C (n + 1) b') h') :=
      ((etaHom C).map_comp i hi1 hin h' hFC).symm
    change etaInvMapCell C (n + 1) ((fcObj (fsObj C)).comp i hi1 hin a' b' h0) =
      C.comp i hi1 hin (etaInvMapCell C (n + 1) a') (etaInvMapCell C (n + 1) b') h'
    calc
      etaInvMapCell C (n + 1) ((fcObj (fsObj C)).comp i hi1 hin a' b' h0)
          = etaInvMapCell C (n + 1) ((fcObj (fsObj C)).comp i hi1 hin
              ((etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) a'))
              ((etaHom C).mapCell (n + 1) (etaInvMapCell C (n + 1) b')) hFC) :=
            congrArg (etaInvMapCell C (n + 1))
              ((fcObj (fsObj C)).comp_congr_cells hi1 hin ha.symm hb.symm h0 hFC)
      _ = etaInvMapCell C (n + 1) ((etaHom C).mapCell (n + 1)
            (C.comp i hi1 hin (etaInvMapCell C (n + 1) a')
              (etaInvMapCell C (n + 1) b') h')) :=
            congrArg (etaInvMapCell C (n + 1)) hcomp
      _ = C.comp i hi1 hin (etaInvMapCell C (n + 1) a') (etaInvMapCell C (n + 1) b') h' :=
            etaInv_etaHom C (n + 1) _

lemma etaInv_mapCell (C : ClassCubOmegaCat.{u}) (n : ℕ) (b : (fcObj (fsObj C)).Cell n) :
    (etaInv C).mapCell n b = etaInvMapCell C n b := rfl

lemma etaInv_mapCell_ι (C : ClassCubOmegaCat.{u}) {n k : ℕ} (a : C.Cell (n + k))
    (hfix : (fsObj C).IsFixedAbove n (C.ι (n + k) a)) :
    (etaInv C).mapCell n ⟨C.ι (n + k) a, hfix⟩ = contractAbove C n k a :=
  etaInvMapCell_ι C a hfix

@[simp]
lemma etaInv_comp_etaHom (C : ClassCubOmegaCat.{u}) : etaHom C ≫ etaInv C = 𝟙 C := by
  apply ClassCubOmegaCat.Morphism.ext
  funext n a
  exact etaInv_etaHom C n a

@[simp]
lemma etaHom_comp_etaInv (C : ClassCubOmegaCat.{u}) :
    etaInv C ≫ etaHom C = 𝟙 ((FS ⋙ FC).obj C) := by
  apply ClassCubOmegaCat.Morphism.ext
  funext n b
  exact etaHom_etaInv C n b

lemma etaHom_naturality {C D : ClassCubOmegaCat.{u}} (F : C ⟶ D) :
    F ≫ etaHom D = etaHom C ≫ (FS ⋙ FC).map F := by
  apply ClassCubOmegaCat.Morphism.ext
  funext n a
  apply Subtype.ext
  change ((etaHom D).mapCell n (F.mapCell n a)).1 =
    ((FC.map (FS.map F)).mapCell n ((etaHom C).mapCell n a)).1
  rw [etaHom_mapCell_val, FC_map_mapCell_val, etaHom_mapCell_val]
  change D.ι n (F.mapCell n a) = (fsMap F).toFun (C.ι n a)
  exact (fsMap_ι F n a).symm

/-- Natural isomorphism $\eta : \mathrm{id} \Rightarrow F_{\mathrm{C}} \circ F_{\mathrm{S}}$
(`SSS:NaturalIsomorphism2`, `L:NatIsoIdFCFS`). -/
noncomputable def natIsoIdFCFS : 𝟭 ClassCubOmegaCat.{u} ≅ FS ⋙ FC :=
  NatIso.ofComponents
    (fun C ↦
      { hom := etaHom C
        inv := etaInv C
        hom_inv_id := etaInv_comp_etaHom C
        inv_hom_id := etaHom_comp_etaInv C })
    (fun F ↦ etaHom_naturality F)

lemma natIsoIdFCFS_hom_app (C : ClassCubOmegaCat.{u}) :
    natIsoIdFCFS.hom.app C = etaHom C := rfl

lemma natIsoIdFCFS_inv_app (C : ClassCubOmegaCat.{u}) :
    natIsoIdFCFS.inv.app C = etaInv C := rfl

lemma natIsoIdFCFS_hom_mapCell (C : ClassCubOmegaCat.{u}) (n : ℕ) (a : C.Cell n) :
    (natIsoIdFCFS.hom.app C).mapCell n a = (etaHom C).mapCell n a := rfl

lemma natIsoIdFCFS_inv_mapCell (C : ClassCubOmegaCat.{u}) (n : ℕ)
    (b : (fcObj (fsObj C)).Cell n) :
    (natIsoIdFCFS.inv.app C).mapCell n b = etaInvMapCell C n b := rfl

/-! ### Equivalence of Categories $\mathrm{Sin}_\omega \simeq \mathrm{Cub}_\omega$
(`T:EquivSinSetClass`) -/

/-- Equivalence of categories between single-set cubical $\omega$-categories and classical cubical
$\omega$-categories (`T:EquivSinSetClass`). -/
noncomputable def equivSinSetClass : SingleSetCubOmegaCat.Obj.{u} ≌ ClassCubOmegaCat.{u} where
  functor := FC
  inverse := FS
  unitIso := natIsoFSFCId.symm
  counitIso := natIsoIdFCFS.symm
  functor_unitIso_comp A := by
    apply ClassCubOmegaCat.Morphism.ext
    funext n x
    change (etaInv (FC.obj A)).mapCell n ((FC.map (muInv A)).mapCell n x) = x
    have hcell : (FC.map (muInv A)).mapCell n x = (etaHom (FC.obj A)).mapCell n x := by
      apply Subtype.ext
      rw [FC_map_mapCell_val, etaHom_mapCell_val]
      exact muInv_apply_eq_ι A x.1 n x.2
    rw [hcell]
    exact (etaInv_mapCell (FC.obj A) n _).trans (etaInv_etaHom (FC.obj A) n x)

end Papers.arxiv_2401_10553
