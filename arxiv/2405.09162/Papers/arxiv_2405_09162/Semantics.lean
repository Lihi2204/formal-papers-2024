module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v1),
   https://arxiv.org/abs/2405.09162v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.Syntax
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Kripke Semantics of Hybrid Logic, Orthoframes, Frame Correspondence, and Bulldozing

Kripke frames and models for hybrid logic $\mathcal{L}(@, \diamondsuit)$, Tarskian satisfaction,
validity, orthoframes and orthomodels (irreflexive and symmetric Kripke frames/models) with their
canonical equivalence to `SimpleGraph`, frame correspondence for the hybrid axioms `(irr)` and
`(sym)`, and the Segerberg–Blackburn–Nishimura–Takagi bulldozing construction.

## Main declarations

- `Papers.arxiv_2405_09162.HybridModel`: Kripke model $(W, R, V)$ with accessibility relation
  `R : SetRel W W`, propositional valuation `val : P → Set W`, and nominal denotation `nom : N → W`.
- `Papers.arxiv_2405_09162.HybridModel.Satisfies`, `HybridModel.reindex`: Tarskian satisfaction
  $\mathcal{M}, w \models \varphi$ and model transport across world equivalences.
- `Papers.arxiv_2405_09162.IsValid`, `Papers.arxiv_2405_09162.IsOrthoframe`,
  `Papers.arxiv_2405_09162.IsOrthomodel`, `Papers.arxiv_2405_09162.IsOrthoValid`: universe-
  polymorphic validity on all Kripke models and on all orthomodels.
- `Papers.arxiv_2405_09162.simpleGraphEquivOrthoframe`,
  `Papers.arxiv_2405_09162.isOrthoValid_iff_isSimpleGraphValid`: canonical equivalence between
  orthoframes and undirected graphs `SimpleGraph`.
- `Papers.arxiv_2405_09162.isIrrefl_iff_valid_axiomIrr`,
  `Papers.arxiv_2405_09162.isSymm_iff_valid_axiomSym`,
  `Papers.arxiv_2405_09162.isOrthoValid_axiomIrr`,
  `Papers.arxiv_2405_09162.isOrthoValid_axiomSym`: hybrid frame correspondence and
  orthomodel validity for `(irr)` ($@_i \neg \diamondsuit i$) and `(sym)`
  ($@_i \square \diamondsuit i$).
- `Papers.arxiv_2405_09162.BulldozeWorld`, `Papers.arxiv_2405_09162.bulldozeRel`,
  `Papers.arxiv_2405_09162.bulldozeModel`, `Papers.arxiv_2405_09162.bulldozeModel_isOrthomodel`:
  bulldozing construction turning any symmetric Kripke model into an orthomodel.

## Source correspondence

- `main.tex` (`\label{secsemantics}`, Definitions 2, `defsatis`,
  `defvalid`): `HybridModel`, `HybridModel.Satisfies`, `IsValid`.
- `main.tex` (`\label{secsyntaxIB}`, Definition on line 314 and
  axioms `(irr)`/`(sym)` on line 319): `IsOrthoframe`, `IsOrthomodel`, `IsOrthoValid`,
  `isIrrefl_iff_valid_axiomIrr`, `isSymm_iff_valid_axiomSym`, `isOrthoValid_axiomIrr`,
  `isOrthoValid_axiomSym`.
- `main.tex` (`\label{subseccomp}`, Definition `defbulldoze`):
  `BulldozeWorld`, `bulldozeAlpha`, `toBulldoze`, `bulldozeRel`, `bulldozeModel`,
  `bulldozeModel_isOrthomodel`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v w w'

section ModelsAndSatisfaction

/-- A Kripke model $\mathcal{M} = (W, R, V)$ for hybrid logic over propositional variables `P`,
nominals `N`, and world carrier `W`, where `nom i` denotes the unique world $i^V \in W$ with
$V(i) = \{i^V\}$. -/
@[ext]
structure HybridModel (P : Type u) (N : Type v) (W : Type w) where
  /-- Binary accessibility relation $R$ on $W$. -/
  R : SetRel W W
  /-- Valuation $V(p) \subseteq W$ for propositional variables $p \in \mathbf{Prop}$. -/
  val : P → Set W
  /-- Unique world $i^V \in W$ satisfying nominal $i \in \mathbf{Nom}$. -/
  nom : N → W

namespace HybridModel

variable {P : Type u} {N : Type v} {W : Type w}

/-- Singleton set $V(i) = \{i^V\} \subseteq W$ assigned to nominal `i`. -/
def nomSet (M : HybridModel P N W) (i : N) : Set W := {M.nom i}

/-- Definitional expansion of `HybridModel.nomSet`. -/
lemma nomSet_def (M : HybridModel P N W) (i : N) : M.nomSet i = {M.nom i} := rfl

@[simp, grind =]
theorem mem_nomSet_iff (M : HybridModel P N W) (i : N) (w : W) :
    w ∈ M.nomSet i ↔ w = M.nom i := Set.mem_singleton_iff

/-- Tarskian satisfaction relation $\mathcal{M}, w \models \varphi$ for hybrid formulas. -/
def Satisfies (M : HybridModel P N W) (w : W) : HybridFormula P N → Prop
  | .var p => w ∈ M.val p
  | .nom i => w = M.nom i
  | .neg φ => ¬ M.Satisfies w φ
  | .and φ ψ => M.Satisfies w φ ∧ M.Satisfies w ψ
  | .dia φ => ∃ v : W, (w, v) ∈ M.R ∧ M.Satisfies v φ
  | .at i φ => M.Satisfies (M.nom i) φ

/-- Definitional expansion of `HybridModel.Satisfies`. -/
lemma satisfies_def (M : HybridModel P N W) (w : W) (φ : HybridFormula P N) :
    M.Satisfies w φ = match φ with
      | .var p => w ∈ M.val p
      | .nom i => w = M.nom i
      | .neg ψ => ¬ M.Satisfies w ψ
      | .and ψ₁ ψ₂ => M.Satisfies w ψ₁ ∧ M.Satisfies w ψ₂
      | .dia ψ => ∃ v : W, (w, v) ∈ M.R ∧ M.Satisfies v ψ
      | .at i ψ => M.Satisfies (M.nom i) ψ := by
  cases φ <;> rfl

@[simp, grind =]
theorem satisfies_var (M : HybridModel P N W) (w : W) (p : P) :
    M.Satisfies w (.var p) ↔ w ∈ M.val p := Iff.rfl

@[simp, grind =]
theorem satisfies_nom (M : HybridModel P N W) (w : W) (i : N) :
    M.Satisfies w (.nom i) ↔ w = M.nom i := Iff.rfl

@[simp, grind =]
theorem satisfies_neg (M : HybridModel P N W) (w : W) (φ : HybridFormula P N) :
    M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := Iff.rfl

@[simp, grind =]
theorem satisfies_and (M : HybridModel P N W) (w : W) (φ ψ : HybridFormula P N) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := Iff.rfl

@[simp, grind =]
theorem satisfies_dia (M : HybridModel P N W) (w : W) (φ : HybridFormula P N) :
    M.Satisfies w φ.dia ↔ ∃ v : W, (w, v) ∈ M.R ∧ M.Satisfies v φ := Iff.rfl

@[simp, grind =]
theorem satisfies_at (M : HybridModel P N W) (w : W) (i : N) (φ : HybridFormula P N) :
    M.Satisfies w (.at i φ) ↔ M.Satisfies (M.nom i) φ := Iff.rfl

@[simp, grind =]
theorem satisfies_or (M : HybridModel P N W) (w : W) (φ ψ : HybridFormula P N) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  simp only [HybridFormula.or_def, satisfies_neg, satisfies_and]
  tauto

@[simp, grind =]
theorem satisfies_imp (M : HybridModel P N W) (w : W) (φ ψ : HybridFormula P N) :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := by
  simp only [HybridFormula.imp_def, satisfies_neg, satisfies_and]
  tauto

@[simp, grind =]
theorem satisfies_box (M : HybridModel P N W) (w : W) (φ : HybridFormula P N) :
    M.Satisfies w φ.box ↔ ∀ v : W, (w, v) ∈ M.R → M.Satisfies v φ := by
  simp only [HybridFormula.box_def, satisfies_neg, satisfies_dia, not_exists, not_and, not_not]

/-- Adequacy of the translation `HybridFormula.ofModalFormula` with respect to `ModalFormula`
satisfaction (`PaperLib.Logic.Modal.Defs`). -/
theorem satisfies_ofModalFormula_iff (M : HybridModel P N W) (i₀ : N) (w : W)
    (φ : ModalFormula P) :
    M.Satisfies w (HybridFormula.ofModalFormula i₀ φ) ↔ φ.Satisfies M.R M.val w := by
  induction φ generalizing w with
  | var p => simp [satisfies_var]
  | top =>
    rw [HybridFormula.ofModalFormula_top, satisfies_at, satisfies_nom]
    exact iff_of_true rfl (ModalFormula.satisfies_top M.R M.val w)
  | bot =>
    rw [HybridFormula.ofModalFormula_bot, satisfies_neg, satisfies_at, satisfies_nom]
    exact iff_of_false (fun h ↦ h rfl) (ModalFormula.satisfies_bot M.R M.val w)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [HybridFormula.ofModalFormula_and, satisfies_and, ModalFormula.satisfies_and, ih₁ w, ih₂ w]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    rw [HybridFormula.ofModalFormula_or, satisfies_or, ModalFormula.satisfies_or, ih₁ w, ih₂ w]
  | neg ψ ih =>
    rw [HybridFormula.ofModalFormula_neg, satisfies_neg, ModalFormula.satisfies_neg, ih w]
  | box ψ ih =>
    rw [HybridFormula.ofModalFormula_box, satisfies_box, ModalFormula.satisfies_box]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ ih v
  | dia ψ ih =>
    rw [HybridFormula.ofModalFormula_dia, satisfies_dia, ModalFormula.satisfies_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v

/-- Transport a Kripke model along a bijection `e : W ≃ W'` of world carriers. -/
def reindex {W' : Type w'} (M : HybridModel P N W) (e : W ≃ W') : HybridModel P N W' where
  R := {p | (e.symm p.1, e.symm p.2) ∈ M.R}
  val p := {w' | e.symm w' ∈ M.val p}
  nom i := e (M.nom i)

@[simp, grind =]
theorem mem_reindex_R_iff {W' : Type w'} (M : HybridModel P N W) (e : W ≃ W') (x y : W') :
    (x, y) ∈ (M.reindex e).R ↔ (e.symm x, e.symm y) ∈ M.R := Iff.rfl

@[simp, grind =]
theorem mem_reindex_val_iff {W' : Type w'} (M : HybridModel P N W) (e : W ≃ W') (p : P)
    (x : W') : x ∈ (M.reindex e).val p ↔ e.symm x ∈ M.val p := Iff.rfl

@[simp, grind =]
theorem reindex_nom {W' : Type w'} (M : HybridModel P N W) (e : W ≃ W') (i : N) :
    (M.reindex e).nom i = e (M.nom i) := rfl

/-- Satisfaction is invariant under world-carrier bijections `HybridModel.reindex`. -/
@[simp, grind =]
theorem satisfies_reindex_iff {W' : Type w'} (M : HybridModel P N W) (e : W ≃ W') (w : W)
    (φ : HybridFormula P N) :
    (M.reindex e).Satisfies (e w) φ ↔ M.Satisfies w φ := by
  induction φ generalizing w with
  | var p => simp
  | nom i => simp [e.injective.eq_iff]
  | neg ψ ih => exact not_congr (ih w)
  | and ψ₁ ψ₂ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | dia ψ ih =>
    simp only [satisfies_dia, mem_reindex_R_iff, Equiv.symm_apply_apply]
    refine ⟨fun ⟨v', hrv, hv'⟩ ↦ ⟨e.symm v', hrv, (ih (e.symm v')).mp (by simpa using hv')⟩,
      fun ⟨v, hrv, hv⟩ ↦ ⟨e v, by simpa using hrv, (ih v).mpr hv⟩⟩
  | «at» i ψ ih =>
    simp only [satisfies_at, reindex_nom]
    exact ih (M.nom i)

/-- Coincidence lemma for nominal updates: changing `M.nom i` when `i` does not occur in `φ`
preserves satisfaction of `φ`. -/
theorem satisfies_updateNom_of_not_occursIn [DecidableEq N] (M : HybridModel P N W)
    {i : N} {φ : HybridFormula P N} (hocc : ¬ HybridFormula.OccursIn i φ) (v w : W) :
    ({ M with nom := Function.update M.nom i v } : HybridModel P N W).Satisfies w φ ↔
      M.Satisfies w φ := by
  induction φ generalizing w with
  | var p => rfl
  | nom j =>
    have hij : j ≠ i := fun h ↦ hocc (HybridFormula.occursIn_nom i j |>.mpr h.symm)
    simp [Function.update_of_ne hij]
  | neg ψ ih => exact not_congr (ih hocc w)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [HybridFormula.occursIn_and, not_or] at hocc
    exact and_congr (ih₁ hocc.1 w) (ih₂ hocc.2 w)
  | dia ψ ih =>
    simp only [satisfies_dia]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih hocc u
  | «at» j ψ ih =>
    rw [HybridFormula.occursIn_at, not_or] at hocc
    have hji : j ≠ i := Ne.symm hocc.1
    simp only [satisfies_at, Function.update_of_ne hji]
    exact ih hocc.2 (M.nom j)

end HybridModel

end ModelsAndSatisfaction

section OrthoframesAndCorrespondence

variable {P : Type u} {N : Type v}

/-- Validity $\models \varphi$ across all Kripke models in `Type w`. -/
def IsValid (φ : HybridFormula P N) : Prop :=
  ∀ (W : Type w) [Nonempty W] (M : HybridModel P N W) (w : W), M.Satisfies w φ

/-- Definitional expansion of `IsValid`. -/
lemma isValid_def (φ : HybridFormula P N) :
    IsValid.{u, v, w} φ =
      ∀ (W : Type w) [Nonempty W] (M : HybridModel P N W) (w : W), M.Satisfies w φ := rfl

/-- An *orthoframe* is a Kripke frame $(W, R)$ whose accessibility relation $R$ is irreflexive and
symmetric. -/
def IsOrthoframe {W : Type w} (R : SetRel W W) : Prop := R.IsIrrefl ∧ R.IsSymm

/-- Definitional expansion of `IsOrthoframe`. -/
lemma isOrthoframe_def {W : Type w} (R : SetRel W W) :
    IsOrthoframe R = (R.IsIrrefl ∧ R.IsSymm) := rfl

/-- Unfolding characterization of `IsOrthoframe`. -/
@[simp, grind =]
theorem isOrthoframe_iff {W : Type w} {R : SetRel W W} :
    IsOrthoframe R ↔ R.IsIrrefl ∧ R.IsSymm := Iff.rfl

/-- An *orthomodel* is a Kripke model whose underlying frame is an orthoframe. -/
def IsOrthomodel {W : Type w} (M : HybridModel P N W) : Prop := IsOrthoframe M.R

/-- Definitional expansion of `IsOrthomodel`. -/
lemma isOrthomodel_def {W : Type w} (M : HybridModel P N W) :
    IsOrthomodel M = IsOrthoframe M.R := rfl

/-- Unfolding characterization of `IsOrthomodel`. -/
@[simp, grind =]
theorem isOrthomodel_iff {W : Type w} {M : HybridModel P N W} :
    IsOrthomodel M ↔ M.R.IsIrrefl ∧ M.R.IsSymm := Iff.rfl

/-- `IsOrthomodel` is preserved under `HybridModel.reindex`. -/
@[grind =]
theorem isOrthomodel_reindex_iff {W : Type w} {W' : Type w'} (M : HybridModel P N W)
    (e : W ≃ W') : IsOrthomodel (M.reindex e) ↔ IsOrthomodel M := by
  refine ⟨fun ⟨hirr, hsym⟩ ↦ ⟨⟨fun x hx ↦ ?_⟩, ⟨fun x y hxy ↦ ?_⟩⟩,
    fun ⟨hirr, hsym⟩ ↦ ⟨⟨fun x hx ↦ hirr.irrefl _ hx⟩, ⟨fun x y hxy ↦ hsym.symm _ _ hxy⟩⟩⟩
  · exact hirr.irrefl (e x) (by simpa using hx)
  · have h' := hsym.symm (e x) (e y) (by simpa using hxy)
    simpa using h'

/-- Validity $\models_{\mathbf{IB(@)}} \varphi$ across all orthomodels in `Type w`. -/
def IsOrthoValid (φ : HybridFormula P N) : Prop :=
  ∀ (W : Type w) [Nonempty W] (M : HybridModel P N W), IsOrthomodel M → ∀ w : W, M.Satisfies w φ

/-- Definitional expansion of `IsOrthoValid`. -/
lemma isOrthoValid_def (φ : HybridFormula P N) :
    IsOrthoValid.{u, v, w} φ =
      ∀ (W : Type w) [Nonempty W] (M : HybridModel P N W),
        IsOrthomodel M → ∀ w : W, M.Satisfies w φ :=
  rfl

/-- Every universally valid hybrid formula is valid on all orthomodels. -/
theorem IsValid.isOrthoValid {φ : HybridFormula P N} (h : IsValid.{u, v, w} φ) :
    IsOrthoValid.{u, v, w} φ :=
  fun W _ M _ w ↦ h W M w

/-- Any finite countermodel in any universe `Type w'` refutes `IsValid.{u, v, w}` in every
universe `Type w`. -/
theorem not_isValid_of_finite_countermodel {W' : Type w'} [Nonempty W'] [Finite W']
    (M : HybridModel P N W') {w' : W'} {φ : HybridFormula P N} (hnot : ¬ M.Satisfies w' φ) :
    ¬ IsValid.{u, v, w} φ := by
  intro hval
  have _ : Fintype W' := Fintype.ofFinite W'
  let e : W' ≃ ULift.{w} (Fin (Fintype.card W')) :=
    (Fintype.equivFin W').trans Equiv.ulift.symm
  have hne : Nonempty (ULift.{w} (Fin (Fintype.card W'))) := Nonempty.map e ‹Nonempty W'›
  exact hnot ((M.satisfies_reindex_iff e w' φ).mp (@hval _ hne (M.reindex e) (e w')))

/-- Any finite orthomodel countermodel in any universe `Type w'` refutes `IsOrthoValid.{u, v, w}`
in every universe `Type w`. -/
theorem not_isOrthoValid_of_finite_countermodel {W' : Type w'} [Nonempty W'] [Finite W']
    (M : HybridModel P N W') (hortho : IsOrthomodel M) {w' : W'} {φ : HybridFormula P N}
    (hnot : ¬ M.Satisfies w' φ) : ¬ IsOrthoValid.{u, v, w} φ := by
  intro hval
  have _ : Fintype W' := Fintype.ofFinite W'
  let e : W' ≃ ULift.{w} (Fin (Fintype.card W')) :=
    (Fintype.equivFin W').trans Equiv.ulift.symm
  have hne : Nonempty (ULift.{w} (Fin (Fintype.card W'))) := Nonempty.map e ‹Nonempty W'›
  have hortho' : IsOrthomodel (M.reindex e) := (isOrthomodel_reindex_iff M e).mpr hortho
  exact hnot ((M.satisfies_reindex_iff e w' φ).mp (@hval _ hne (M.reindex e) hortho' (e w')))

/-- Canonical bijection between undirected simple graphs `SimpleGraph W` and orthoframe relations
`{R : SetRel W W // IsOrthoframe R}`. -/
def simpleGraphEquivOrthoframe (W : Type w) :
    SimpleGraph W ≃ {R : SetRel W W // IsOrthoframe R} where
  toFun G := ⟨G.toDigraph.toSetRel,
    ⟨⟨fun w hw ↦ G.loopless.irrefl w hw⟩, ⟨fun _ _ h ↦ G.symm.symm _ _ h⟩⟩⟩
  invFun R :=
    { Adj := fun u v ↦ (u, v) ∈ R.1
      symm := ⟨fun _ _ h ↦ R.2.2.symm _ _ h⟩
      loopless := ⟨fun w hw ↦ R.2.1.irrefl w hw⟩ }
  left_inv G := by ext u v; rfl
  right_inv R := by ext ⟨u, v⟩; rfl

@[simp, grind =]
theorem simpleGraphEquivOrthoframe_apply_coe (W : Type w) (G : SimpleGraph W) :
    ((simpleGraphEquivOrthoframe W G : {R : SetRel W W // IsOrthoframe R}) : SetRel W W) =
      G.toDigraph.toSetRel := rfl

/-- Validity of a hybrid formula across all undirected graphs `SimpleGraph` in `Type w`. -/
def IsSimpleGraphValid (φ : HybridFormula P N) : Prop :=
  ∀ (W : Type w) [Nonempty W] (G : SimpleGraph W) (val : P → Set W) (nom : N → W) (w : W),
    ({ R := G.toDigraph.toSetRel, val := val, nom := nom } : HybridModel P N W).Satisfies w φ

/-- Definitional expansion of `IsSimpleGraphValid`. -/
lemma isSimpleGraphValid_def (φ : HybridFormula P N) :
    IsSimpleGraphValid.{u, v, w} φ =
      ∀ (W : Type w) [Nonempty W] (G : SimpleGraph W) (val : P → Set W) (nom : N → W) (w : W),
        ({ R := G.toDigraph.toSetRel, val := val, nom := nom } : HybridModel P N W).Satisfies w φ :=
  rfl

/-- Orthomodel validity coincides with validity over all undirected graphs `SimpleGraph`. -/
theorem isOrthoValid_iff_isSimpleGraphValid (φ : HybridFormula P N) :
    IsOrthoValid.{u, v, w} φ ↔ IsSimpleGraphValid.{u, v, w} φ := by
  refine ⟨fun h W _ G val nom w ↦ h W ⟨G.toDigraph.toSetRel, val, nom⟩
    (simpleGraphEquivOrthoframe W G).2 w, fun h W _ M hM w ↦ ?_⟩
  let G : SimpleGraph W := (simpleGraphEquivOrthoframe W).symm ⟨M.R, hM⟩
  have hR : G.toDigraph.toSetRel = M.R := by
    ext ⟨x, y⟩; rfl
  have hM' :
      ({ R := G.toDigraph.toSetRel, val := M.val, nom := M.nom } : HybridModel P N W) = M := by
    ext <;> simp [hR]
  exact hM' ▸ h W G M.val M.nom w

/-- Hybrid irreflexivity axiom $(irr): @_i \neg \diamondsuit i$. -/
def axiomIrr (i : N) : HybridFormula P N := .at i (HybridFormula.nom i).dia.neg

/-- Definitional expansion of `axiomIrr`. -/
lemma axiomIrr_def (i : N) :
    axiomIrr (P := P) i = .at i (HybridFormula.nom i).dia.neg := rfl

/-- Hybrid symmetry axiom $(sym): @_i \square \diamondsuit i$. -/
def axiomSym (i : N) : HybridFormula P N := .at i (HybridFormula.nom i).dia.box

/-- Definitional expansion of `axiomSym`. -/
lemma axiomSym_def (i : N) :
    axiomSym (P := P) i = .at i (HybridFormula.nom i).dia.box := rfl

/-- Frame correspondence for $(irr)$: a binary relation $R$ on $W$ is irreflexive iff
$@_i \neg \diamondsuit i$ holds at all worlds under all valuations on $(W, R)$. -/
theorem isIrrefl_iff_valid_axiomIrr (W : Type w) (R : SetRel W W) (i : N) :
    R.IsIrrefl ↔ ∀ (val : P → Set W) (nom : N → W) (w : W),
      ({ R := R, val := val, nom := nom } : HybridModel P N W).Satisfies w (axiomIrr i) := by
  refine ⟨fun hR val nom w ↦ ?_, fun h ↦ ⟨fun w hw ↦ ?_⟩⟩
  · simp only [axiomIrr, HybridModel.satisfies_at, HybridModel.satisfies_neg,
      HybridModel.satisfies_dia, HybridModel.satisfies_nom]
    rintro ⟨v, hrv, hv⟩
    subst hv
    exact hR.irrefl (nom i) hrv
  · have hsat := h (fun _ ↦ ∅) (fun _ ↦ w) w
    simp only [axiomIrr, HybridModel.satisfies_at, HybridModel.satisfies_neg,
      HybridModel.satisfies_dia, HybridModel.satisfies_nom] at hsat
    exact hsat ⟨w, hw, rfl⟩

/-- Frame correspondence for $(sym)$: a binary relation $R$ on $W$ is symmetric iff
$@_i \square \diamondsuit i$ holds at all worlds under all valuations on $(W, R)$. -/
theorem isSymm_iff_valid_axiomSym (W : Type w) (R : SetRel W W) (i : N) :
    R.IsSymm ↔ ∀ (val : P → Set W) (nom : N → W) (w : W),
      ({ R := R, val := val, nom := nom } : HybridModel P N W).Satisfies w (axiomSym i) := by
  refine ⟨fun hR val nom w ↦ ?_, fun h ↦ ⟨fun u v huv ↦ ?_⟩⟩
  · simp only [axiomSym, HybridModel.satisfies_at, HybridModel.satisfies_box,
      HybridModel.satisfies_dia, HybridModel.satisfies_nom]
    intro v hrv
    exact ⟨nom i, hR.symm _ _ hrv, rfl⟩
  · have hsat := h (fun _ ↦ ∅) (fun _ ↦ u) u
    simp only [axiomSym, HybridModel.satisfies_at, HybridModel.satisfies_box,
      HybridModel.satisfies_dia, HybridModel.satisfies_nom] at hsat
    obtain ⟨z, hvz, rfl⟩ := hsat v huv
    exact hvz

/-- Combined orthoframe correspondence for $(irr)$ and $(sym)$. -/
theorem isOrthoframe_iff_valid_axiomIrr_and_axiomSym (W : Type w) (R : SetRel W W) (i : N) :
    IsOrthoframe R ↔ ∀ (val : P → Set W) (nom : N → W) (w : W),
      ({ R := R, val := val, nom := nom } : HybridModel P N W).Satisfies w
        ((axiomIrr i).and (axiomSym i)) := by
  simp only [isOrthoframe_iff, HybridModel.satisfies_and, forall_and]
  exact and_congr (isIrrefl_iff_valid_axiomIrr W R i) (isSymm_iff_valid_axiomSym W R i)

/-- The hybrid irreflexivity axiom $(irr)$ is valid across all orthomodels. -/
theorem isOrthoValid_axiomIrr (i : N) : IsOrthoValid.{u, v, w} (axiomIrr (P := P) i) :=
  fun W _ M hM w ↦ (isIrrefl_iff_valid_axiomIrr W M.R i).mp hM.1 M.val M.nom w

/-- The hybrid symmetry axiom $(sym)$ is valid across all orthomodels. -/
theorem isOrthoValid_axiomSym (i : N) : IsOrthoValid.{u, v, w} (axiomSym (P := P) i) :=
  fun W _ M hM w ↦ (isSymm_iff_valid_axiomSym W M.R i).mp hM.2 M.val M.nom w

end OrthoframesAndCorrespondence

section Bulldozing

variable {P : Type u} {N : Type v} {W : Type w}

/-- Bulldozed world carrier $W_B = W^- \cup \{(w, n) \mid w \in W_r,\, n \in \{0, 1\}\}$
splitting every reflexive world into two copies. -/
inductive BulldozeWorld (W : Type w) (R : SetRel W W) : Type w
  /-- An irreflexive world $w \in W^- = W \setminus W_r$. -/
  | irrefl (w : W) (hw : (w, w) ∉ R) : BulldozeWorld W R
  /-- A duplicated copy $(w, b)$ of a reflexive world $w \in W_r$ with $b \in \{0, 1\}$. -/
  | refl (w : W) (hw : (w, w) ∈ R) (b : Bool) : BulldozeWorld W R

/-- Decidable equality on `BulldozeWorld W R` inherited from decidable equality on `W`. -/
instance [DecidableEq W] {R : SetRel W W} : DecidableEq (BulldozeWorld W R) := by
  intro x y
  cases x with
  | irrefl w₁ hw₁ =>
    cases y with
    | irrefl w₂ hw₂ =>
      by_cases h : w₁ = w₂
      · subst h; exact isTrue rfl
      · exact isFalse fun heq ↦ h (BulldozeWorld.irrefl.inj heq)
    | refl _ _ _ => exact isFalse (by rintro ⟨⟩)
  | refl w₁ hw₁ b₁ =>
    cases y with
    | irrefl _ _ => exact isFalse (by rintro ⟨⟩)
    | refl w₂ hw₂ b₂ =>
      by_cases hw : w₁ = w₂
      · subst hw
        by_cases hb : b₁ = b₂
        · subst hb; exact isTrue rfl
        · exact isFalse fun heq ↦ hb (BulldozeWorld.refl.inj heq).2
      · exact isFalse fun heq ↦ hw (BulldozeWorld.refl.inj heq).1

/-- Projection map $\alpha : W_B \to W$ collapsing $(w, b)$ back to $w$. -/
def bulldozeAlpha {R : SetRel W W} : BulldozeWorld W R → W
  | .irrefl w _ => w
  | .refl w _ _ => w

@[simp, grind =]
theorem bulldozeAlpha_irrefl {R : SetRel W W} (w : W) (hw : (w, w) ∉ R) :
    bulldozeAlpha (BulldozeWorld.irrefl w hw) = w := rfl

@[simp, grind =]
theorem bulldozeAlpha_refl {R : SetRel W W} (w : W) (hw : (w, w) ∈ R) (b : Bool) :
    bulldozeAlpha (BulldozeWorld.refl w hw b) = w := rfl

/-- Canonical embedding $w \mapsto w_B$ of $W$ into $W_B$, sending $w \in W_r$ to $(w, 0)$ and
$w \in W^-$ to $w$. -/
noncomputable def toBulldoze {R : SetRel W W} (w : W) : BulldozeWorld W R := by
  classical
  exact if hw : (w, w) ∈ R then .refl w hw false else .irrefl w hw

/-- Evaluation of `toBulldoze` at a reflexive world. -/
theorem toBulldoze_of_mem_refl {R : SetRel W W} {w : W} (hw : (w, w) ∈ R) :
    toBulldoze w = BulldozeWorld.refl w hw false := by
  classical
  simp [toBulldoze, hw]

/-- Evaluation of `toBulldoze` at an irreflexive world. -/
theorem toBulldoze_of_not_mem_refl {R : SetRel W W} {w : W} (hw : (w, w) ∉ R) :
    toBulldoze w = BulldozeWorld.irrefl w hw := by
  classical
  simp [toBulldoze, hw]

@[simp, grind =]
theorem bulldozeAlpha_toBulldoze {R : SetRel W W} (w : W) :
    bulldozeAlpha (toBulldoze (R := R) w) = w := by
  classical
  by_cases hw : (w, w) ∈ R <;> simp [toBulldoze, hw]

/-- `toBulldoze` is injective on `W`. -/
theorem toBulldoze_injective {R : SetRel W W} : Function.Injective (toBulldoze (R := R)) := by
  intro w₁ w₂ h
  have := congrArg bulldozeAlpha h
  simpa using this

/-- Nonemptiness of `BulldozeWorld W R` inherited from nonemptiness of `W`. -/
instance [Nonempty W] {R : SetRel W W} : Nonempty (BulldozeWorld W R) :=
  let ⟨w⟩ := ‹Nonempty W›
  ⟨toBulldoze w⟩

/-- Finiteness of `BulldozeWorld W R` whenever `W` is finite. -/
instance [Finite W] {R : SetRel W W} : Finite (BulldozeWorld W R) := by
  let f : BulldozeWorld W R → W × Bool := fun x ↦ match x with
    | .irrefl w _ => (w, false)
    | .refl w _ b => (w, b)
  refine Finite.of_injective f fun x y h ↦ ?_
  cases x with
  | irrefl w₁ hw₁ =>
    cases y with
    | irrefl w₂ hw₂ =>
      have hw : w₁ = w₂ := (Prod.mk.inj h).1
      subst hw; rfl
    | refl w₂ hw₂ b₂ =>
      have hw : w₁ = w₂ := (Prod.mk.inj h).1
      subst hw; exact absurd hw₂ hw₁
  | refl w₁ hw₁ b₁ =>
    cases y with
    | irrefl w₂ hw₂ =>
      have hw : w₁ = w₂ := (Prod.mk.inj h).1
      subst hw; exact absurd hw₁ hw₂
    | refl w₂ hw₂ b₂ =>
      obtain ⟨hw, hb⟩ := Prod.mk.inj h
      subst hw; subst hb; rfl

/-- Bulldozed accessibility relation $R_B$ on $W_B$. -/
def bulldozeRel (R : SetRel W W) : SetRel (BulldozeWorld W R) (BulldozeWorld W R) :=
  {p | ((match p.1, p.2 with | .irrefl _ _, _ | _, .irrefl _ _ => True | _, _ => False) ∧
          (bulldozeAlpha p.1, bulldozeAlpha p.2) ∈ R) ∨
        (match p.1, p.2 with
          | .refl w' _ _, .refl v' _ _ => w' ≠ v' ∧ (w', v') ∈ R
          | _, _ => False) ∨
        (p.1 ≠ p.2 ∧ bulldozeAlpha p.1 = bulldozeAlpha p.2)}

/-- Definitional expansion of `bulldozeRel`. -/
lemma bulldozeRel_def (R : SetRel W W) :
    bulldozeRel R =
      {p | ((match p.1, p.2 with | .irrefl _ _, _ | _, .irrefl _ _ => True | _, _ => False) ∧
              (bulldozeAlpha p.1, bulldozeAlpha p.2) ∈ R) ∨
            (match p.1, p.2 with
              | .refl w' _ _, .refl v' _ _ => w' ≠ v' ∧ (w', v') ∈ R
              | _, _ => False) ∨
            (p.1 ≠ p.2 ∧ bulldozeAlpha p.1 = bulldozeAlpha p.2)} := rfl

/-- Characterization of `bulldozeRel`:
$(x, y) \in R_B \iff x \neq y \land (\alpha(x), \alpha(y)) \in R$. -/
@[simp, grind =]
theorem mem_bulldozeRel_iff {R : SetRel W W} {x y : BulldozeWorld W R} :
    (x, y) ∈ bulldozeRel R ↔ x ≠ y ∧ (bulldozeAlpha x, bulldozeAlpha y) ∈ R := by
  cases x with
  | irrefl u hu =>
    cases y with
    | irrefl v hv =>
      simp only [bulldozeRel, Set.mem_ofPred_eq, bulldozeAlpha_irrefl, true_and, false_or, ne_eq,
        BulldozeWorld.irrefl.injEq]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h.2⟩
      rcases h with h | ⟨hne, rfl⟩
      · exact ⟨fun huv ↦ hu (huv ▸ h), h⟩
      · exact absurd rfl hne
    | refl v hv b =>
      simp only [bulldozeRel, Set.mem_ofPred_eq, bulldozeAlpha_irrefl, bulldozeAlpha_refl, true_and,
        false_or, ne_eq, reduceCtorEq, not_false_eq_true]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
      rcases h with h | rfl
      · exact h
      · exact absurd hv hu
  | refl u hu b₁ =>
    cases y with
    | irrefl v hv =>
      simp only [bulldozeRel, Set.mem_ofPred_eq, bulldozeAlpha_refl, bulldozeAlpha_irrefl, true_and,
        false_or, ne_eq, reduceCtorEq, not_false_eq_true]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
      rcases h with h | rfl
      · exact h
      · exact absurd hu hv
    | refl v hv b₂ =>
      simp only [bulldozeRel, Set.mem_ofPred_eq, bulldozeAlpha_refl, false_and, false_or, ne_eq,
        BulldozeWorld.refl.injEq, not_and]
      by_cases huv : u = v
      · subst huv
        simp [hu]
      · simp [huv]

/-- For every relation $R$, the bulldozed relation $R_B$ is irreflexive. -/
theorem bulldozeRel_isIrrefl (R : SetRel W W) : (bulldozeRel R).IsIrrefl :=
  ⟨fun _ h ↦ (mem_bulldozeRel_iff.mp h).1 rfl⟩

/-- If $R$ is symmetric, then the bulldozed relation $R_B$ is symmetric. -/
theorem bulldozeRel_isSymm {R : SetRel W W} (hR : R.IsSymm) : (bulldozeRel R).IsSymm :=
  ⟨fun _ _ h ↦
    let ⟨hne, hr⟩ := mem_bulldozeRel_iff.mp h
    mem_bulldozeRel_iff.mpr ⟨hne.symm, hR.symm _ _ hr⟩⟩

/-- Bulldozed Kripke model $\mathcal{M}_B = (W_B, R_B, V_B)$. -/
noncomputable def bulldozeModel (M : HybridModel P N W) :
    HybridModel P N (BulldozeWorld W M.R) where
  R := bulldozeRel M.R
  val p := bulldozeAlpha ⁻¹' M.val p
  nom i := toBulldoze (M.nom i)

@[simp, grind =]
theorem bulldozeModel_R (M : HybridModel P N W) : (bulldozeModel M).R = bulldozeRel M.R := rfl

@[simp, grind =]
theorem mem_bulldozeModel_val_iff (M : HybridModel P N W) (p : P) (x : BulldozeWorld W M.R) :
    x ∈ (bulldozeModel M).val p ↔ bulldozeAlpha x ∈ M.val p := Iff.rfl

@[simp, grind =]
theorem bulldozeModel_nom (M : HybridModel P N W) (i : N) :
    (bulldozeModel M).nom i = toBulldoze (M.nom i) := rfl

/-- For every symmetric Kripke model $\mathcal{M}$, its bulldozed model $\mathcal{M}_B$ is an
orthomodel (irreflexive and symmetric). -/
theorem bulldozeModel_isOrthomodel {M : HybridModel P N W} (hR : M.R.IsSymm) :
    IsOrthomodel (bulldozeModel M) :=
  ⟨bulldozeRel_isIrrefl M.R, bulldozeRel_isSymm hR⟩

end Bulldozing

end Papers.arxiv_2405_09162
