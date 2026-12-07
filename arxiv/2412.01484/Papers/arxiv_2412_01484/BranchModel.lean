module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Michał Zawidzki,
   "Definite Descriptions and Hybrid Tense Logic", arXiv:2412.01484 (v1),
   https://arxiv.org/abs/2412.01484v1, DOI: https://doi.org/10.1007/s11229-023-04319-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01484.HintikkaBranch
public import Papers.arxiv_2412_01484.SubstSemantics
public import Papers.arxiv_2412_01484.AlphaRenaming

/-!
# Canonical Branch Models and the Branch Model Lemma

This module constructs the canonical quotient model `branchModel` and assignment `branchAssign`
over an open Hintikka branch `B` and proves the Branch Model Lemma.

## Main declarations

- `Papers.arxiv_2412_01484.BranchTime`, `Papers.arxiv_2412_01484.BranchObj`: canonical time
  and object quotient domains.
- `Papers.arxiv_2412_01484.branchFrame`, `Papers.arxiv_2412_01484.branchModel`,
  `Papers.arxiv_2412_01484.branchAssign`: canonical quotient tense model and assignment.
- `Papers.arxiv_2412_01484.branchModel_sat_of_mem`,
  `Papers.arxiv_2412_01484.branchModel_not_sat_of_neg_mem`: Branch Model Lemma.

## Source correspondence

- `main.tex:576-704`: canonical model
  construction and Lemma 6 (`main.tex:631`).

## Formalization Notes

- In `main.tex` (Section 4.2, definition of `I_B(P, t)`), `n ∈ ℕ⁺` omits `0`-ary predicates
  (such as `B ∈ PRED^0` in Example 2, `main.tex:495`); `branchModel` defines `interpPred`
  uniformly for all `n : ℕ`.
- Lemma 6 (`main.tex:631`) uses `IsHintikkaBranch` for $\mathscr{TC}'$ with `@_j ⊥ / ⊥` rather
  than cut-free $\mathscr{TC}$, which is incomplete even with `@_j ⊥ / ⊥` (see
  `Incompleteness.lean`).
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

/-! ### Canonical Branch Model and Branch Model Lemma -/

section BranchModelDef

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Time domain $\mathcal{T}_{\mathfrak{B}}$: equivalence classes of `BranchNom B` under
`approxSetoid B`. -/
abbrev BranchTime {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) : Type w :=
  Quotient (approxSetoid hB)

/-- Object domain $\mathcal{D}_{\mathfrak{B}}$: equivalence classes of `BranchObjAtom B` under
`simSetoid B`. -/
abbrev BranchObj {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) : Type v :=
  Quotient (simSetoid hB)

/-- Canonical branch frame $\mathcal{F}_{\mathfrak{B}} =
(\mathcal{T}_{\mathfrak{B}}, \prec_{\mathfrak{B}}, \mathcal{D}_{\mathfrak{B}})$. -/
@[expose] noncomputable def branchFrame {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) :
    TenseFrame.{w, v} where
  Time := BranchTime hB
  prec := {p | .atNom p.1.out.1 (.future (.tenseAtom (.nom p.2.out.1))) ∈ B}
  Obj := BranchObj hB
  nonemptyTime := ⟨Quotient.mk (approxSetoid hB) ⟨hB.nonemptyNoms.some, hB.nonemptyNoms.some_mem⟩⟩
  nonemptyObj := ⟨Quotient.mk (simSetoid hB)
    ⟨hB.nonemptyObjAtoms.some, hB.nonemptyObjAtoms.some_mem⟩⟩

/-- Canonical branch tense model $\mathcal{M}_{\mathfrak{B}}$. -/
@[expose] noncomputable def branchModel {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) :
    TenseModel.{u, v, w, w, v} Pred Cons Nom := by
  classical
  exact
    { frame := branchFrame hB
      interpNom := fun j ↦
        if hj : j ∈ BranchNoms B then Quotient.mk (approxSetoid hB) ⟨j, hj⟩
        else (branchFrame hB).nonemptyTime.some
      interpCons := fun c ↦
        if hc : c ∈ BranchCons B then
          Quotient.mk (simSetoid hB) ⟨.cons c, mem_branchObjAtoms_cons.mpr hc⟩
        else (branchFrame hB).nonemptyObj.some
      interpPred := fun P t ↦ {tup | .atNom t.out.1 (.pred P fun i ↦ (tup i).out.1) ∈ B} }

/-- Canonical branch assignment $\mathcal{v}_{\mathfrak{B}}$. -/
noncomputable def branchAssign {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) :
    Assignment (branchModel hB).frame := by
  classical
  exact
    { tvarVal := fun _ ↦ (branchFrame hB).nonemptyTime.some
      fvarVal := fun a ↦
        if ha : a ∈ BranchFVars B then
          Quotient.mk (simSetoid hB) ⟨.fvar a, mem_branchObjAtoms_fvar.mpr ha⟩
        else (branchFrame hB).nonemptyObj.some
      bvarVal := fun _ ↦ (branchFrame hB).nonemptyObj.some }

lemma branchModel_interpNom_of_mem {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j : Nom} (hj : j ∈ BranchNoms B) :
    (branchModel hB).interpNom j = Quotient.mk (approxSetoid hB) ⟨j, hj⟩ := by
  classical
  show (branchModel hB).interpNom j = Quotient.mk (approxSetoid hB) ⟨j, hj⟩
  dsimp [branchModel]
  simp [hj]
  rfl

lemma evalObjAtom_branchAssign_of_mem {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {b : ObjAtom Cons} (hb : b ∈ BranchObjAtoms B) :
    evalObjAtom (branchModel hB) (branchAssign hB) b = Quotient.mk (simSetoid hB) ⟨b, hb⟩ := by
  classical
  cases b with
  | fvar a =>
    have ha : a ∈ BranchFVars B := mem_branchObjAtoms_fvar.mp hb
    rw [evalObjAtom_fvar]
    dsimp [branchAssign]
    simp [ha]
    rfl
  | cons c =>
    have hc : c ∈ BranchCons B := mem_branchObjAtoms_cons.mp hb
    rw [evalObjAtom_cons]
    dsimp [branchModel]
    simp [hc]
    rfl
  | bvar x =>
    exact absurd (mem_branchObjAtoms_isFreeOrCons hb) (by simp)

private lemma interpNom_out {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    (s : BranchTime hB) :
    (branchModel hB).interpNom s.out.1 = s := by
  rw [branchModel_interpNom_of_mem hB s.out.2, Quotient.out_eq]

private lemma evalObjAtom_out {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    (o : BranchObj hB) :
    evalObjAtom (branchModel hB) (branchAssign hB) o.out.1 = o := by
  rw [evalObjAtom_branchAssign_of_mem hB o.out.2, Quotient.out_eq]

lemma branchModel_interpNom_eq_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j₁ j₂ : Nom} (hj₁ : j₁ ∈ BranchNoms B) (hj₂ : j₂ ∈ BranchNoms B) :
    (branchModel hB).interpNom j₁ = (branchModel hB).interpNom j₂ ↔
      .atNom j₁ (.tenseAtom (.nom j₂)) ∈ B := by
  rw [branchModel_interpNom_of_mem hB hj₁, branchModel_interpNom_of_mem hB hj₂]
  exact quotient_approx_eq_iff hB ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩

lemma branchModel_evalObjAtom_eq_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {b₁ b₂ : ObjAtom Cons} (hb₁ : b₁ ∈ BranchObjAtoms B) (hb₂ : b₂ ∈ BranchObjAtoms B) :
    evalObjAtom (branchModel hB) (branchAssign hB) b₁ =
        evalObjAtom (branchModel hB) (branchAssign hB) b₂ ↔
      .eq b₁ b₂ ∈ B := by
  rw [evalObjAtom_branchAssign_of_mem hB hb₁, evalObjAtom_branchAssign_of_mem hB hb₂]
  exact quotient_sim_eq_iff hB ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩

lemma branchModel_prec_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j₁ j₂ : Nom} (hj₁ : j₁ ∈ BranchNoms B) (hj₂ : j₂ ∈ BranchNoms B) :
    ((branchModel hB).interpNom j₁, (branchModel hB).interpNom j₂) ∈
        (branchModel hB).frame.prec ↔
      .atNom j₁ (.future (.tenseAtom (.nom j₂))) ∈ B := by
  rw [branchModel_interpNom_of_mem hB hj₁, branchModel_interpNom_of_mem hB hj₂]
  let t₁ := Quotient.mk (approxSetoid hB) ⟨j₁, hj₁⟩
  let t₂ := Quotient.mk (approxSetoid hB) ⟨j₂, hj₂⟩
  have h₁ : .atNom j₁ (.tenseAtom (.nom t₁.out.1)) ∈ B :=
    quotient_approx_exact hB (Quotient.out_eq t₁).symm
  have h₂ : .atNom j₂ (.tenseAtom (.nom t₂.out.1)) ∈ B :=
    quotient_approx_exact hB (Quotient.out_eq t₂).symm
  change .atNom t₁.out.1 (.future (.tenseAtom (.nom t₂.out.1))) ∈ B ↔
    .atNom j₁ (.future (.tenseAtom (.nom j₂))) ∈ B
  exact (hB.atNom_future_tenseNom_iff hj₁ t₁.out.2 hj₂ t₂.out.2 h₁ h₂).symm

lemma branchModel_pred_iff {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j : Nom} (hj : j ∈ BranchNoms B) {n : ℕ} (P : Pred n)
    {args : Fin n → ObjAtom Cons} (hargs : ∀ i, args i ∈ BranchObjAtoms B) :
    Sat (branchModel hB) ((branchModel hB).interpNom j) (branchAssign hB) (.pred P args) ↔
      .atNom j (.pred P args) ∈ B := by
  rw [sat_pred, branchModel_interpNom_of_mem hB hj]
  let t := Quotient.mk (approxSetoid hB) ⟨j, hj⟩
  have hargsEq : (fun i ↦ evalObjAtom (branchModel hB) (branchAssign hB) (args i)) =
      fun i ↦ Quotient.mk (simSetoid hB) ⟨args i, hargs i⟩ := by
    funext i; exact evalObjAtom_branchAssign_of_mem hB (hargs i)
  change (fun i ↦ evalObjAtom (branchModel hB) (branchAssign hB) (args i)) ∈
      {tup | .atNom t.out.1 (.pred P fun i ↦ (tup i).out.1) ∈ B} ↔
    .atNom j (.pred P args) ∈ B
  rw [hargsEq]
  change .atNom t.out.1
      (.pred P fun i ↦ (Quotient.mk (simSetoid hB) ⟨args i, hargs i⟩).out.1) ∈ B ↔
    .atNom j (.pred P args) ∈ B
  have hjt : .atNom t.out.1 (.tenseAtom (.nom j)) ∈ B :=
    quotient_approx_exact hB (Quotient.out_eq t)
  have hbi : ∀ i, .eq ((Quotient.mk (simSetoid hB) ⟨args i, hargs i⟩).out.1) (args i) ∈ B :=
    fun i ↦ quotient_sim_exact hB (Quotient.out_eq _)
  exact hB.atNom_pred_iff t.out.2 hj hjt P
    (fun i ↦ (Quotient.mk (simSetoid hB) ⟨args i, hargs i⟩).out.2) hargs hbi

private lemma mem_branchObjAtoms_of_noFreeBVars {B : Set (Form Pred Cons Nom)}
    {φ : Form Pred Cons Nom} (hφ : φ ∈ B) (hbv : φ.freeBVars = ∅)
    {η : ObjAtom Cons} (hsub : η.bvarSet ⊆ φ.freeBVars)
    (hfv : η.fvarSet ⊆ φ.fvars) (hcs : η.consSet ⊆ φ.consSet) :
    η ∈ BranchObjAtoms B := by
  cases η with
  | fvar a =>
    exact mem_branchObjAtoms_fvar.mpr (mem_branchFVars_iff.mpr ⟨φ, hφ, hfv (by simp)⟩)
  | cons c =>
    exact mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr ⟨φ, hφ, hcs (by simp)⟩)
  | bvar x =>
    have : x ∈ (∅ : Set ℕ) := hbv ▸ hsub (by simp)
    simp at this

private lemma branchModel_sat_aux {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B) :
    ∀ (k : ℕ) (ψ : Form Pred Cons Nom), ψ.size ≤ k → ψ.NoFreeBinders →
      (∀ j : Nom, .atNom j ψ ∈ B →
        Sat (branchModel hB) ((branchModel hB).interpNom j) (branchAssign hB) ψ) ∧
      (∀ j : Nom, .neg (.atNom j ψ) ∈ B →
        ¬ Sat (branchModel hB) ((branchModel hB).interpNom j) (branchAssign hB) ψ)
  | k, ψ, hsz, hnfb => by
    have ih {χ : Form Pred Cons Nom} (hlt : χ.size < ψ.size) (hcn : χ.NoFreeBinders) :
        (∀ j : Nom, .atNom j χ ∈ B →
          Sat (branchModel hB) ((branchModel hB).interpNom j) (branchAssign hB) χ) ∧
        (∀ j : Nom, .neg (.atNom j χ) ∈ B →
          ¬ Sat (branchModel hB) ((branchModel hB).interpNom j) (branchAssign hB) χ) := by
      cases k with
      | zero => exact absurd hlt (by omega)
      | succ k' => exact branchModel_sat_aux hB k' χ (by omega) hcn
    cases ψ with
    | bot =>
      refine ⟨fun j hm ↦ absurd hm (hB.closeAt_open j), fun j _ ↦ by simp⟩
    | pred P args =>
      rw [Form.noFreeBinders_iff] at hnfb
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · have hargs : ∀ i, args i ∈ BranchObjAtoms B := fun i ↦
          mem_branchObjAtoms_of_noFreeBVars hm (by simpa using hnfb.1)
            (fun z hz ↦ by
              simp only [Form.freeBVars_atAtom, Form.freeBVars_pred]
              exact Set.mem_iUnion.mpr ⟨i, hz⟩)
            (fun a ha ↦ by
              simp only [Form.fvars_atAtom, Form.fvars_pred]
              exact Set.mem_iUnion.mpr ⟨i, ha⟩)
            (fun c hc ↦ by
              simp only [Form.consSet_atAtom, Form.consSet_pred]
              exact Set.mem_iUnion.mpr ⟨i, hc⟩)
        have hj : j ∈ BranchNoms B := mem_branchNoms_iff.mpr ⟨.atNom j (.pred P args), hm, by simp⟩
        exact (branchModel_pred_iff hB hj P hargs).mpr hm
      · have hargs : ∀ i, args i ∈ BranchObjAtoms B := fun i ↦
          mem_branchObjAtoms_of_noFreeBVars hm (by simpa using hnfb.1)
            (fun z hz ↦ by
              simp only [Form.freeBVars_neg, Form.freeBVars_atAtom, Form.freeBVars_pred]
              exact Set.mem_iUnion.mpr ⟨i, hz⟩)
            (fun a ha ↦ by
              simp only [Form.fvars_neg, Form.fvars_atAtom, Form.fvars_pred]
              exact Set.mem_iUnion.mpr ⟨i, ha⟩)
            (fun c hc ↦ by
              simp only [Form.consSet_neg, Form.consSet_atAtom, Form.consSet_pred]
              exact Set.mem_iUnion.mpr ⟨i, hc⟩)
        have hj : j ∈ BranchNoms B :=
          mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.pred P args)), hm, by simp⟩
        rw [branchModel_pred_iff hB hj P hargs]
        intro hpos
        exact hB.close_open (.atNom j (.pred P args)) hpos hm
    | eq η₁ η₂ =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeBVars_eq, Set.union_empty_iff] at hnfb
      have hfree₁ : η₁.isFreeOrCons = true := by
        cases η₁ with
        | fvar _ | cons _ => simp
        | bvar x => have : x ∈ (∅ : Set ℕ) := hnfb.1.1 ▸ (by simp); simp at this
      have hfree₂ : η₂.isFreeOrCons = true := by
        cases η₂ with
        | fvar _ | cons _ => simp
        | bvar x => have : x ∈ (∅ : Set ℕ) := hnfb.1.2 ▸ (by simp); simp at this
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · have h₁ : η₁ ∈ BranchObjAtoms B := mem_branchObjAtoms_of_noFreeBVars hm
          (by simp [hnfb.1.1, hnfb.1.2]) (by simp [hnfb.1.1])
          (fun a ha ↦ by simp [ha]) (fun c hc ↦ by simp [hc])
        have h₂ : η₂ ∈ BranchObjAtoms B := mem_branchObjAtoms_of_noFreeBVars hm
          (by simp [hnfb.1.1, hnfb.1.2]) (by simp [hnfb.1.2])
          (fun a ha ↦ by simp [ha]) (fun c hc ↦ by simp [hc])
        rw [sat_eq, branchModel_evalObjAtom_eq_iff hB h₁ h₂]
        exact hB.eqRule hm hfree₁ hfree₂
      · have h₁ : η₁ ∈ BranchObjAtoms B := mem_branchObjAtoms_of_noFreeBVars hm
          (by simp [hnfb.1.1, hnfb.1.2]) (by simp [hnfb.1.1])
          (fun a ha ↦ by simp [ha]) (fun c hc ↦ by simp [hc])
        have h₂ : η₂ ∈ BranchObjAtoms B := mem_branchObjAtoms_of_noFreeBVars hm
          (by simp [hnfb.1.1, hnfb.1.2]) (by simp [hnfb.1.2])
          (fun a ha ↦ by simp [ha]) (fun c hc ↦ by simp [hc])
        rw [sat_eq, branchModel_evalObjAtom_eq_iff hB h₁ h₂]
        intro hpos
        exact hB.close_open (.eq η₁ η₂) hpos (Form.neq_def η₁ η₂ ▸ hB.negEq hm hfree₁ hfree₂)
    | tenseAtom ξ =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeTVars_tenseAtom] at hnfb
      cases ξ with
      | tvar x =>
        have : x ∈ (∅ : Set ℕ) := hnfb.2 ▸ (by simp)
        simp at this
      | nom j' =>
        refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
        · have hj : j ∈ BranchNoms B :=
            mem_branchNoms_iff.mpr ⟨.atNom j (.tenseAtom (.nom j')), hm, by simp⟩
          have hj' : j' ∈ BranchNoms B :=
            mem_branchNoms_iff.mpr ⟨.atNom j (.tenseAtom (.nom j')), hm, by simp⟩
          rw [sat_tenseAtom, evalTenseAtom_nom, branchModel_interpNom_eq_iff hB hj hj']
          exact hm
        · have hj : j ∈ BranchNoms B :=
            mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.tenseAtom (.nom j'))), hm, by simp⟩
          have hj' : j' ∈ BranchNoms B :=
            mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.tenseAtom (.nom j'))), hm, by simp⟩
          rw [sat_tenseAtom, evalTenseAtom_nom, branchModel_interpNom_eq_iff hB hj hj']
          intro hpos
          exact hB.close_open (.atNom j (.tenseAtom (.nom j'))) hpos hm
    | tenseIota x φ =>
      have hsubT (j : Nom) : (φ.substTVar x (.nom j)).NoFreeBinders := by
        rw [Form.noFreeBinders_iff] at hnfb
        simp only [Form.freeBVars_tenseIota, Form.freeTVars_tenseIota] at hnfb
        exact Form.NoFreeBinders.substTVar (by simp) hnfb.1
          (fun y hy ↦ by
            by_cases hyx : y = x
            · exact hyx ▸ Set.mem_singleton _
            · have : y ∈ (∅ : Set ℕ) := hnfb.2 ▸ (by simp [hy, hyx])
              simp at this)
      have hih (j : Nom) := ih (χ := φ.substTVar x (.nom j))
        (by rw [Form.size_substTVar]; simp) (hsubT j)
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · rw [sat_tenseIota]
        refine ⟨(sat_substTVar_nom x j φ).mp ((hih j).1 j (hB.iota1T hm)), fun s hs ↦ ?_⟩
        have heq : (branchModel hB).interpNom s.out.1 = s := interpNom_out hB s
        have hs' : Sat (branchModel hB) ((branchModel hB).interpNom s.out.1) (branchAssign hB)
            (φ.substTVar x (.nom s.out.1)) := by
          rw [sat_substTVar_nom, heq]
          exact hs
        have hj : j ∈ BranchNoms B :=
          mem_branchNoms_iff.mpr ⟨.atNom j (.tenseIota x φ), hm, by simp⟩
        rcases hB.iota2TPrime hm s.out.1 s.out.2 with hneg | heqN
        · exact absurd hs' ((hih s.out.1).2 s.out.1 hneg)
        · exact heq.symm.trans ((branchModel_interpNom_eq_iff hB hj s.out.2).mpr heqN).symm
      · rw [sat_tenseIota]
        rintro ⟨hs1, huniq⟩
        rcases hB.negIotaT hm with h1 | ⟨i, h2, hne⟩
        · exact (hih j).2 j h1 ((sat_substTVar_nom x j φ).mpr hs1)
        · have hi : i ∈ BranchNoms B :=
            mem_branchNoms_iff.mpr ⟨.atNom i (φ.substTVar x (.nom i)), h2, by simp⟩
          have hj : j ∈ BranchNoms B :=
            mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.tenseIota x φ)), hm, by simp⟩
          have hsat : Sat (branchModel hB) ((branchModel hB).interpNom i)
              ((branchAssign hB).updateTVar x ((branchModel hB).interpNom i)) φ :=
            (sat_substTVar_nom x i φ).mp ((hih i).1 i h2)
          have heq : (branchModel hB).interpNom i = (branchModel hB).interpNom j := huniq _ hsat
          have hpos : .atNom j (.tenseAtom (.nom i)) ∈ B :=
            (branchModel_interpNom_eq_iff hB hj hi).mp heq.symm
          exact hB.close_open (.atNom j (.tenseAtom (.nom i))) hpos hne
    | neg φ =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeBVars_neg, Form.freeTVars_neg] at hnfb
      have hih := ih (χ := φ) (by simp) ((Form.noFreeBinders_iff _).mpr hnfb)
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · rw [sat_neg]
        exact hih.2 j (hB.negElim hm)
      · rw [sat_neg, not_not]
        exact hih.1 j (hB.negNeg hm)
    | and φ ψ =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeBVars_and, Form.freeTVars_and, Set.union_empty_iff] at hnfb
      have hih₁ := ih (χ := φ) (by simp; omega)
        ((Form.noFreeBinders_iff _).mpr ⟨hnfb.1.1, hnfb.2.1⟩)
      have hih₂ := ih (χ := ψ) (by simp; omega)
        ((Form.noFreeBinders_iff _).mpr ⟨hnfb.1.2, hnfb.2.2⟩)
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · rw [sat_and]
        rcases hB.conj hm with ⟨h1, h2⟩
        exact ⟨hih₁.1 j h1, hih₂.1 j h2⟩
      · rw [sat_and]
        rcases hB.negConj hm with h1 | h2
        · exact fun ⟨hφ, _⟩ ↦ hih₁.2 j h1 hφ
        · exact fun ⟨_, hψ⟩ ↦ hih₂.2 j h2 hψ
    | future φ =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeBVars_future, Form.freeTVars_future] at hnfb
      have hih := ih (χ := φ) (by simp) ((Form.noFreeBinders_iff _).mpr hnfb)
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · rw [sat_future]
        rcases hB.future hm with ⟨i, hrel, hφ⟩
        have hj : j ∈ BranchNoms B := mem_branchNoms_iff.mpr ⟨.atNom j (.future φ), hm, by simp⟩
        have hi : i ∈ BranchNoms B := mem_branchNoms_iff.mpr ⟨.atNom i φ, hφ, by simp⟩
        exact ⟨(branchModel hB).interpNom i, (branchModel_prec_iff hB hj hi).mpr hrel, hih.1 i hφ⟩
      · rw [sat_future]
        rintro ⟨s, hrel, hs⟩
        have heq : (branchModel hB).interpNom s.out.1 = s := interpNom_out hB s
        have hj : j ∈ BranchNoms B :=
          mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.future φ)), hm, by simp⟩
        have hrel' : .atNom j (.future (.tenseAtom (.nom s.out.1))) ∈ B := by
          rw [← heq] at hrel
          exact (branchModel_prec_iff hB hj s.out.2).mp hrel
        rw [← heq] at hs
        exact hih.2 s.out.1 (hB.negFuture hm hrel') hs
    | past φ =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeBVars_past, Form.freeTVars_past] at hnfb
      have hih := ih (χ := φ) (by simp) ((Form.noFreeBinders_iff _).mpr hnfb)
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · rw [sat_past]
        rcases hB.past hm with ⟨i, hrel, hφ⟩
        have hj : j ∈ BranchNoms B := mem_branchNoms_iff.mpr ⟨.atNom j (.past φ), hm, by simp⟩
        have hi : i ∈ BranchNoms B := mem_branchNoms_iff.mpr ⟨.atNom i φ, hφ, by simp⟩
        exact ⟨(branchModel hB).interpNom i, (branchModel_prec_iff hB hi hj).mpr hrel, hih.1 i hφ⟩
      · rw [sat_past]
        rintro ⟨s, hrel, hs⟩
        have heq : (branchModel hB).interpNom s.out.1 = s := interpNom_out hB s
        have hj : j ∈ BranchNoms B :=
          mem_branchNoms_iff.mpr ⟨.neg (.atNom j (.past φ)), hm, by simp⟩
        have hrel' : .atNom s.out.1 (.future (.tenseAtom (.nom j))) ∈ B := by
          rw [← heq] at hrel
          exact (branchModel_prec_iff hB s.out.2 hj).mp hrel
        rw [← heq] at hs
        exact hih.2 s.out.1 (hB.negPast hm hrel') hs
    | ex x φ =>
      have hsubB (b : ObjAtom Cons) (hb : b.isFreeOrCons = true) :
          (φ.substBVar x b).NoFreeBinders := by
        rw [Form.noFreeBinders_iff] at hnfb
        simp only [Form.freeBVars_ex, Form.freeTVars_ex] at hnfb
        exact Form.NoFreeBinders.substBVar hb
          (fun y hy ↦ by
            by_cases hyx : y = x
            · exact hyx ▸ Set.mem_singleton _
            · have : y ∈ (∅ : Set ℕ) := hnfb.1 ▸ (by simp [hy, hyx])
              simp at this)
          hnfb.2
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · rw [sat_ex]
        rcases hB.ex hm with ⟨a, ha⟩
        have hih := ih (χ := φ.substBVar x (.fvar a))
          (by rw [Form.size_substBVar]; simp) (hsubB (.fvar a) (by simp))
        have hsat := hih.1 j ha
        rw [sat_substBVar_of_isFreeOrCons (by simp)] at hsat
        exact ⟨_, hsat⟩
      · rw [sat_ex]
        rintro ⟨o, ho⟩
        have heval : evalObjAtom (branchModel hB) (branchAssign hB) o.out.1 = o :=
          evalObjAtom_out hB o
        have hsat : Sat (branchModel hB) ((branchModel hB).interpNom j)
            ((branchAssign hB).updateBVar x
              (evalObjAtom (branchModel hB) (branchAssign hB) o.out.1)) φ := by
          rwa [heval]
        have hfree : o.out.1.isFreeOrCons = true := mem_branchObjAtoms_isFreeOrCons o.out.2
        have hih := ih (χ := φ.substBVar x o.out.1)
          (by rw [Form.size_substBVar]; simp) (hsubB o.out.1 hfree)
        exact hih.2 j (hB.negEx hm o.out.1 o.out.2)
          ((sat_substBVar_of_isFreeOrCons hfree φ).mpr hsat)
    | lambdaAtom x ψ η =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeBVars_lambdaAtom, Form.freeTVars_lambdaAtom, Set.union_empty_iff] at hnfb
      have hfree : η.isFreeOrCons = true := by
        cases η with
        | fvar _ | cons _ => simp
        | bvar z => have : z ∈ (∅ : Set ℕ) := hnfb.1.2 ▸ (by simp); simp at this
      have hnfbψ : (ψ.substBVar x η).NoFreeBinders :=
        Form.NoFreeBinders.substBVar hfree
          (fun y hy ↦ by
            by_cases hyx : y = x
            · exact hyx ▸ Set.mem_singleton _
            · have : y ∈ (∅ : Set ℕ) := hnfb.1.1 ▸ (by simp [hy, hyx])
              simp at this)
          hnfb.2
      have hih := ih (χ := ψ.substBVar x η) (by rw [Form.size_substBVar]; simp) hnfbψ
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · have hη : η ∈ BranchObjAtoms B := mem_branchObjAtoms_of_noFreeBVars hm
          (by simp [hnfb.1.1, hnfb.1.2]) (by simp [hnfb.1.2])
          (fun a ha ↦ by simp [ha]) (fun c hc ↦ by simp [hc])
        rw [sat_lambdaAtom]
        exact (sat_substBVar_of_isFreeOrCons hfree ψ).mp (hih.1 j (hB.lambdaRule hm hη))
      · have hη : η ∈ BranchObjAtoms B := mem_branchObjAtoms_of_noFreeBVars hm
          (by simp [hnfb.1.1, hnfb.1.2]) (by simp [hnfb.1.2])
          (fun a ha ↦ by simp [ha]) (fun c hc ↦ by simp [hc])
        rw [sat_lambdaAtom, ← sat_substBVar_of_isFreeOrCons hfree ψ]
        exact hih.2 j (hB.negLambda hm hη)
    | lambdaIota x ψ y φ =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeBVars_lambdaIota, Form.freeTVars_lambdaIota, Set.union_empty_iff] at hnfb
      have hsubψ (b : ObjAtom Cons) (hb : b.isFreeOrCons = true) :
          (ψ.substBVar x b).NoFreeBinders :=
        Form.NoFreeBinders.substBVar hb
          (fun z hz ↦ by
            by_cases hzx : z = x
            · exact hzx ▸ Set.mem_singleton _
            · have : z ∈ (∅ : Set ℕ) := hnfb.1.1 ▸ (by simp [hz, hzx])
              simp at this)
          hnfb.2.1
      have hsubφ (b : ObjAtom Cons) (hb : b.isFreeOrCons = true) :
          (φ.substBVar y b).NoFreeBinders :=
        Form.NoFreeBinders.substBVar hb
          (fun z hz ↦ by
            by_cases hzy : z = y
            · exact hzy ▸ Set.mem_singleton _
            · have : z ∈ (∅ : Set ℕ) := hnfb.1.2 ▸ (by simp [hz, hzy])
              simp at this)
          hnfb.2.2
      have hihψ (b : ObjAtom Cons) (hb : b.isFreeOrCons = true) :=
        ih (χ := ψ.substBVar x b) (by rw [Form.size_substBVar]; simp; omega) (hsubψ b hb)
      have hihφ (b : ObjAtom Cons) (hb : b.isFreeOrCons = true) :=
        ih (χ := φ.substBVar y b) (by rw [Form.size_substBVar]; simp; omega) (hsubφ b hb)
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · rcases hB.iota1O hm with ⟨a, haφ, haψ⟩
        rw [sat_lambdaIota]
        have hsatφa : Sat (branchModel hB) ((branchModel hB).interpNom j)
            ((branchAssign hB).updateBVar y
              (evalObjAtom (branchModel hB) (branchAssign hB) (.fvar a))) φ :=
          (sat_substBVar_of_isFreeOrCons (by simp) φ).mp ((hihφ (.fvar a) (by simp)).1 j haφ)
        have hsatψa : Sat (branchModel hB) ((branchModel hB).interpNom j)
            ((branchAssign hB).updateBVar x
              (evalObjAtom (branchModel hB) (branchAssign hB) (.fvar a))) ψ :=
          (sat_substBVar_of_isFreeOrCons (by simp) ψ).mp ((hihψ (.fvar a) (by simp)).1 j haψ)
        by_cases hyφ : y ∈ φ.freeBVars
        · have ha_fvar : a ∈ BranchFVars B := mem_branchFVars_iff.mpr
            ⟨.atNom j (φ.substBVar y (.fvar a)), haφ, by
              change a ∈ (Form.atAtom (.nom j) (φ.substBVar y (.fvar a))).fvars
              rw [Form.fvars_atAtom]
              exact Form.fvar_mem_fvars_substBVar hyφ⟩
          have ha_obj : (.fvar a : ObjAtom Cons) ∈ BranchObjAtoms B :=
            mem_branchObjAtoms_fvar.mpr ha_fvar
          refine ⟨evalObjAtom (branchModel hB) (branchAssign hB) (.fvar a),
            hsatφa, hsatψa, fun o' ho' ↦ ?_⟩
          have heval : evalObjAtom (branchModel hB) (branchAssign hB) o'.out.1 = o' :=
            evalObjAtom_out hB o'
          have hsatφb : Sat (branchModel hB) ((branchModel hB).interpNom j)
              (branchAssign hB) (φ.substBVar y o'.out.1) := by
            rw [sat_substBVar_of_isFreeOrCons (mem_branchObjAtoms_isFreeOrCons o'.out.2), heval]
            exact ho'
          rcases hB.iota2OPrime hm o'.out.1 o'.out.2 (.fvar a) ha_obj with hneg1 | hneg2 | heq
          · exact absurd hsatφb
              ((hihφ o'.out.1 (mem_branchObjAtoms_isFreeOrCons o'.out.2)).2 j hneg1)
          · exact absurd ((hihφ (.fvar a) (by simp)).1 j haφ)
              ((hihφ (.fvar a) (by simp)).2 j hneg2)
          · exact heval.symm.trans ((branchModel_evalObjAtom_eq_iff hB o'.out.2 ha_obj).mpr heq)
        · let b₀ := hB.nonemptyObjAtoms.some
          have hb₀ : b₀ ∈ BranchObjAtoms B := hB.nonemptyObjAtoms.some_mem
          have hfree₀ : b₀.isFreeOrCons = true := mem_branchObjAtoms_isFreeOrCons hb₀
          have hsub_eq0 : φ.substBVar y b₀ = φ.substBVar y (.fvar a) :=
            Form.substBVar_of_notMem b₀ (.fvar a) hyφ
          have hsatφ0 : Sat (branchModel hB) ((branchModel hB).interpNom j)
              ((branchAssign hB).updateBVar y
                (evalObjAtom (branchModel hB) (branchAssign hB) b₀)) φ :=
            (sat_updateBVar_of_notMem hyφ).mpr ((sat_updateBVar_of_notMem hyφ).mp hsatφa)
          have hsatψ0 : Sat (branchModel hB) ((branchModel hB).interpNom j)
              ((branchAssign hB).updateBVar x
                (evalObjAtom (branchModel hB) (branchAssign hB) b₀)) ψ := by
            by_cases hxψ : x ∈ ψ.freeBVars
            · have ha_fvar : a ∈ BranchFVars B := mem_branchFVars_iff.mpr
                ⟨.atNom j (ψ.substBVar x (.fvar a)), haψ, by
                  change a ∈ (Form.atAtom (.nom j) (ψ.substBVar x (.fvar a))).fvars
                  rw [Form.fvars_atAtom]
                  exact Form.fvar_mem_fvars_substBVar hxψ⟩
              have ha_obj : (.fvar a : ObjAtom Cons) ∈ BranchObjAtoms B :=
                mem_branchObjAtoms_fvar.mpr ha_fvar
              rcases hB.iota2OPrime hm (.fvar a) ha_obj b₀ hb₀ with hneg1 | hneg2 | heq
              · exact absurd haφ (fun hm1 ↦ hB.close_open _ hm1 hneg1)
              · exact absurd (hsub_eq0 ▸ haφ) (fun hm2 ↦ hB.close_open _ hm2 hneg2)
              · exact ((branchModel_evalObjAtom_eq_iff hB ha_obj hb₀).mpr heq) ▸ hsatψa
            · exact (sat_updateBVar_of_notMem hxψ).mpr ((sat_updateBVar_of_notMem hxψ).mp hsatψa)
          refine ⟨evalObjAtom (branchModel hB) (branchAssign hB) b₀,
            hsatφ0, hsatψ0, fun o' _ ↦ ?_⟩
          have heval : evalObjAtom (branchModel hB) (branchAssign hB) o'.out.1 = o' :=
            evalObjAtom_out hB o'
          have hsub_eq' : φ.substBVar y o'.out.1 = φ.substBVar y (.fvar a) :=
            Form.substBVar_of_notMem o'.out.1 (.fvar a) hyφ
          rcases hB.iota2OPrime hm o'.out.1 o'.out.2 b₀ hb₀ with hneg1 | hneg2 | heq
          · exact absurd (hsub_eq' ▸ haφ) (fun hm1 ↦ hB.close_open _ hm1 hneg1)
          · exact absurd (hsub_eq0 ▸ haφ) (fun hm2 ↦ hB.close_open _ hm2 hneg2)
          · exact heval.symm.trans ((branchModel_evalObjAtom_eq_iff hB o'.out.2 hb₀).mpr heq)
      · rw [sat_lambdaIota]
        rintro ⟨o, hoφ, hoψ, huniq⟩
        have hfree : o.out.1.isFreeOrCons = true := mem_branchObjAtoms_isFreeOrCons o.out.2
        have heval : evalObjAtom (branchModel hB) (branchAssign hB) o.out.1 = o :=
          evalObjAtom_out hB o
        rcases hB.negIotaO hm o.out.1 o.out.2 with h1 | h2 | ⟨a, haφ, hne⟩
        · have hsat : Sat (branchModel hB) ((branchModel hB).interpNom j)
              (branchAssign hB) (ψ.substBVar x o.out.1) := by
            rw [sat_substBVar_of_isFreeOrCons hfree ψ, heval]; exact hoψ
          exact (hihψ o.out.1 hfree).2 j h1 hsat
        · have hsat : Sat (branchModel hB) ((branchModel hB).interpNom j)
              (branchAssign hB) (φ.substBVar y o.out.1) := by
            rw [sat_substBVar_of_isFreeOrCons hfree φ, heval]; exact hoφ
          exact (hihφ o.out.1 hfree).2 j h2 hsat
        · have ha_fvar : a ∈ BranchFVars B :=
            mem_branchFVars_iff.mpr ⟨.neq (.fvar a) o.out.1, hne, by simp⟩
          have ha_obj : (.fvar a : ObjAtom Cons) ∈ BranchObjAtoms B :=
            mem_branchObjAtoms_fvar.mpr ha_fvar
          have hsat : Sat (branchModel hB) ((branchModel hB).interpNom j)
              ((branchAssign hB).updateBVar y
                (evalObjAtom (branchModel hB) (branchAssign hB) (.fvar a))) φ :=
            (sat_substBVar_of_isFreeOrCons (by simp) φ).mp ((hihφ (.fvar a) (by simp)).1 j haφ)
          have heq : evalObjAtom (branchModel hB) (branchAssign hB) (.fvar a) = o := huniq _ hsat
          have hpos : .eq (.fvar a) o.out.1 ∈ B :=
            (branchModel_evalObjAtom_eq_iff hB ha_obj o.out.2).mp (heq.trans heval.symm)
          exact hB.close_open (.eq (.fvar a) o.out.1) hpos (Form.neq_def (.fvar a) o.out.1 ▸ hne)
    | atAtom ξ φ =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeBVars_atAtom, Form.freeTVars_atAtom, Set.union_empty_iff] at hnfb
      cases ξ with
      | tvar z =>
        have : z ∈ (∅ : Set ℕ) := hnfb.2.1 ▸ (by simp)
        simp at this
      | nom j₂ =>
        have hih := ih (χ := φ) (by simp) ((Form.noFreeBinders_iff _).mpr ⟨hnfb.1, hnfb.2.2⟩)
        refine ⟨fun j₁ hm ↦ ?_, fun j₁ hm ↦ ?_⟩
        · rw [sat_atAtom, evalTenseAtom_nom]
          exact hih.1 j₂ (hB.gl hm)
        · rw [sat_atAtom, evalTenseAtom_nom]
          exact hih.2 j₂ (hB.negGl hm)
    | atIota x θ φ =>
      rw [Form.noFreeBinders_iff] at hnfb
      simp only [Form.freeBVars_atIota, Form.freeTVars_atIota, Set.union_empty_iff] at hnfb
      have hθ : (Form.tenseIota x θ).NoFreeBinders := by
        rw [Form.noFreeBinders_iff, Form.freeBVars_tenseIota, Form.freeTVars_tenseIota]
        exact ⟨hnfb.1.1, hnfb.2.1⟩
      have hihθ := ih (χ := .tenseIota x θ) (Form.size_tenseIota_lt_atIota x θ φ) hθ
      have hihφ := ih (χ := φ) (by simp; omega)
        ((Form.noFreeBinders_iff _).mpr ⟨hnfb.1.2, hnfb.2.2⟩)
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · rw [sat_atIota]
        rcases hB.atIotaT hm with ⟨i, h1, h2⟩
        exact ⟨(branchModel hB).interpNom i, hihθ.1 i h1, hihφ.1 i h2⟩
      · rw [sat_atIota]
        rintro ⟨s, hsθ, hsφ⟩
        have heq : (branchModel hB).interpNom s.out.1 = s := interpNom_out hB s
        rw [← heq] at hsθ hsφ
        rcases hB.negAtIotaT hm s.out.1 s.out.2 with h1 | h2
        · exact hihθ.2 s.out.1 h1 hsθ
        · exact hihφ.2 s.out.1 h2 hsφ
    | down x φ =>
      have hsubT (j : Nom) : (φ.substTVar x (.nom j)).NoFreeBinders := by
        rw [Form.noFreeBinders_iff] at hnfb
        simp only [Form.freeBVars_down, Form.freeTVars_down] at hnfb
        exact Form.NoFreeBinders.substTVar (by simp) hnfb.1
          (fun y hy ↦ by
            by_cases hyx : y = x
            · exact hyx ▸ Set.mem_singleton _
            · have : y ∈ (∅ : Set ℕ) := hnfb.2 ▸ (by simp [hy, hyx])
              simp at this)
      have hih (j : Nom) := ih (χ := φ.substTVar x (.nom j))
        (by rw [Form.size_substTVar]; simp) (hsubT j)
      refine ⟨fun j hm ↦ ?_, fun j hm ↦ ?_⟩
      · rw [sat_down, ← sat_substTVar_nom]
        exact (hih j).1 j (hB.down hm)
      · rw [sat_down, ← sat_substTVar_nom]
        exact (hih j).2 j (hB.negDown hm)

/-- Branch Model Lemma (Lemma 6, `main.tex:631`, part 1): if $@_{\bm{j}} \psi \in \mathfrak{B}$
for a `NoFreeBinders` formula $\psi$, then $\mathcal{M}_{\mathfrak{B}}, \I_{\mathfrak{B}}(\bm{j}),
\mathcal{v}_{\mathfrak{B}} \models \psi$. -/
theorem branchModel_sat_of_mem {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j : Nom} {ψ : Form Pred Cons Nom} (hnfb : ψ.NoFreeBinders) (hm : .atNom j ψ ∈ B) :
    Sat (branchModel hB) ((branchModel hB).interpNom j) (branchAssign hB) ψ :=
  (branchModel_sat_aux hB ψ.size ψ le_rfl hnfb).1 j hm

/-- Branch Model Lemma (Lemma 6, `main.tex:631`, part 2): if $\neg @_{\bm{j}} \psi \in
\mathfrak{B}$ for a `NoFreeBinders` formula $\psi$, then $\mathcal{M}_{\mathfrak{B}},
\I_{\mathfrak{B}}(\bm{j}), \mathcal{v}_{\mathfrak{B}} \not\models \psi$. -/
theorem branchModel_not_sat_of_neg_mem {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j : Nom} {ψ : Form Pred Cons Nom} (hnfb : ψ.NoFreeBinders) (hm : .neg (.atNom j ψ) ∈ B) :
    ¬ Sat (branchModel hB) ((branchModel hB).interpNom j) (branchAssign hB) ψ :=
  (branchModel_sat_aux hB ψ.size ψ le_rfl hnfb).2 j hm

/-- Combined Branch Model Lemma: for any `NoFreeBinders` formula
$\psi$, `@_j ψ ∈ B` implies satisfaction at `interpNom j`, and `¬ @_j ψ ∈ B` implies
non-satisfaction at `interpNom j`. -/
theorem branchModel_sat_atNom_or_neg {B : Set (Form Pred Cons Nom)} (hB : IsHintikkaBranch B)
    {j : Nom} {ψ : Form Pred Cons Nom} (hnfb : ψ.NoFreeBinders) :
    (.atNom j ψ ∈ B → Sat (branchModel hB) ((branchModel hB).interpNom j) (branchAssign hB) ψ) ∧
    (.neg (.atNom j ψ) ∈ B →
      ¬ Sat (branchModel hB) ((branchModel hB).interpNom j) (branchAssign hB) ψ) :=
  ⟨branchModel_sat_of_mem hB hnfb, branchModel_not_sat_of_neg_mem hB hnfb⟩

end BranchModelDef

end Papers.arxiv_2412_01484
