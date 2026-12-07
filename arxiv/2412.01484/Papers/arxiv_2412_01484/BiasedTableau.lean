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

public import Papers.arxiv_2412_01484.WorldQuantifiers
public import Papers.arxiv_2412_01484.TableauRules

/-!
# Biased Tableau Interpolants and Binding Eliminators

This module provides the biased-branch interpolant specification (`IsBiasedInterp`), branch symbol
occurrence lemmas, branch-invariant preservation across `RuleStep`, object-atom and nominal
substitution/quantifier eliminators, and base closure combinators used in the proof of
Craig Interpolation for $\mathscr{TC}'_\bot$.

## Main declarations

- `Papers.arxiv_2412_01484.BranchPreds`: predicate symbols occurring on a tableau branch.
- `Papers.arxiv_2412_01484.IsBiasedBranch`: invariant on split branches `(L, R)`.
- `Papers.arxiv_2412_01484.IsBiasedInterp`: specification of a biased Craig interpolant `χ` for
  `(L, R)` tracking `NoFreeBinders`, `preds`, `consSet`, `fvars`, `noms`, and semantic bounds.
- `Papers.arxiv_2412_01484.TenseModel.withObjAtom`, `Assignment.withObjAtom`: uniform object-atom
  re-interpretation preserving frame universes.
- `Papers.arxiv_2412_01484.bindUnivObjAtom`, `bindExObjAtom`, `bindUnivNom`, `bindExNom`,
  `bindDownNom`: syntactic binders eliminating unshared object atoms and nominals.

## Source correspondence

- `main.tex`: biased tableau interpolation invariants and eliminators.

## Formalization Notes

- As formalized in `InterpolationErrata.lean` and `WorldQuantifiers.lean`, nominal elimination uses
  the definable world quantifiers `Form.univWorld` and `Form.exWorld` instead of $\downarrow_x$.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

/-! ### Branch Symbol Sets and Union Helpers -/

section BranchPredicates

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- All predicate symbols (`PRED`) occurring in some formula of `B`. -/
def BranchPreds (B : Set (Form Pred Cons Nom)) : Set (Σ n, Pred n) :=
  ⋃ φ ∈ B, φ.preds

@[simp] lemma mem_branchPreds_iff {B : Set (Form Pred Cons Nom)} {p : Σ n, Pred n} :
    p ∈ BranchPreds B ↔ ∃ φ ∈ B, p ∈ φ.preds := by
  simp [BranchPreds]

lemma branchPreds_mono {B₁ B₂ : Set (Form Pred Cons Nom)} (h : B₁ ⊆ B₂) :
    BranchPreds B₁ ⊆ BranchPreds B₂ := by
  intro p hp; rcases mem_branchPreds_iff.mp hp with ⟨φ, hφ, hp'⟩
  exact mem_branchPreds_iff.mpr ⟨φ, h hφ, hp'⟩

lemma mem_branchPreds_of_mem {B : Set (Form Pred Cons Nom)} {φ : Form Pred Cons Nom}
    (hφ : φ ∈ B) : φ.preds ⊆ BranchPreds B :=
  fun _ hp ↦ mem_branchPreds_iff.mpr ⟨φ, hφ, hp⟩

lemma mem_branchCons_of_mem {B : Set (Form Pred Cons Nom)} {φ : Form Pred Cons Nom}
    (hφ : φ ∈ B) : φ.consSet ⊆ BranchCons B :=
  fun _ hc ↦ mem_branchCons_iff.mpr ⟨φ, hφ, hc⟩

lemma mem_branchFVars_of_mem {B : Set (Form Pred Cons Nom)} {φ : Form Pred Cons Nom}
    (hφ : φ ∈ B) : φ.fvars ⊆ BranchFVars B :=
  fun _ ha ↦ mem_branchFVars_iff.mpr ⟨φ, hφ, ha⟩

lemma mem_branchNoms_of_mem {B : Set (Form Pred Cons Nom)} {φ : Form Pred Cons Nom}
    (hφ : φ ∈ B) : φ.noms ⊆ BranchNoms B :=
  fun _ hj ↦ mem_branchNoms_iff.mpr ⟨φ, hφ, hj⟩

lemma mem_branchObjAtoms_union {L R : Set (Form Pred Cons Nom)} {b : ObjAtom Cons} :
    b ∈ BranchObjAtoms (L ∪ R) ↔ b ∈ BranchObjAtoms L ∨ b ∈ BranchObjAtoms R := by
  simp only [mem_branchObjAtoms_iff, mem_branchFVars_iff, mem_branchCons_iff, Set.mem_union]
  constructor
  · rintro (⟨a, rfl, φ, hφ | hφ, ha⟩ | ⟨c, rfl, φ, hφ | hφ, hc⟩)
    · exact .inl (.inl ⟨a, rfl, φ, hφ, ha⟩)
    · exact .inr (.inl ⟨a, rfl, φ, hφ, ha⟩)
    · exact .inl (.inr ⟨c, rfl, φ, hφ, hc⟩)
    · exact .inr (.inr ⟨c, rfl, φ, hφ, hc⟩)
  · rintro ((⟨a, rfl, φ, hφ, ha⟩ | ⟨c, rfl, φ, hφ, hc⟩) |
      (⟨a, rfl, φ, hφ, ha⟩ | ⟨c, rfl, φ, hφ, hc⟩))
    · exact .inl ⟨a, rfl, φ, .inl hφ, ha⟩
    · exact .inr ⟨c, rfl, φ, .inl hφ, hc⟩
    · exact .inl ⟨a, rfl, φ, .inr hφ, ha⟩
    · exact .inr ⟨c, rfl, φ, .inr hφ, hc⟩

lemma mem_branchNoms_union {L R : Set (Form Pred Cons Nom)} {j : Nom} :
    j ∈ BranchNoms (L ∪ R) ↔ j ∈ BranchNoms L ∨ j ∈ BranchNoms R := by
  simp only [mem_branchNoms_iff, Set.mem_union]
  constructor
  · rintro ⟨φ, hφ | hφ, hj⟩
    · exact .inl ⟨φ, hφ, hj⟩
    · exact .inr ⟨φ, hφ, hj⟩
  · rintro (⟨φ, hφ, hj⟩ | ⟨φ, hφ, hj⟩)
    · exact ⟨φ, .inl hφ, hj⟩
    · exact ⟨φ, .inr hφ, hj⟩

lemma notMem_fvars_of_notMem_branchFVars {B : Set (Form Pred Cons Nom)} {a : ℕ}
    (ha : a ∉ BranchFVars B) {φ : Form Pred Cons Nom} (hφ : φ ∈ B) : a ∉ φ.fvars :=
  fun hm ↦ ha (mem_branchFVars_iff.mpr ⟨φ, hφ, hm⟩)

lemma notMem_noms_of_notMem_branchNoms {B : Set (Form Pred Cons Nom)} {j : Nom}
    (hj : j ∉ BranchNoms B) {φ : Form Pred Cons Nom} (hφ : φ ∈ B) : j ∉ φ.noms :=
  fun hm ↦ hj (mem_branchNoms_iff.mpr ⟨φ, hφ, hm⟩)

lemma branchPreds_union_subset {B C : Set (Form Pred Cons Nom)} :
    BranchPreds (B ∪ C) ⊆ BranchPreds B ∪ BranchPreds C := by
  intro p hp
  rcases mem_branchPreds_iff.mp hp with ⟨ψ, hB | hC, hp'⟩
  · exact .inl (mem_branchPreds_iff.mpr ⟨ψ, hB, hp'⟩)
  · exact .inr (mem_branchPreds_iff.mpr ⟨ψ, hC, hp'⟩)

lemma branchCons_union_subset {B C : Set (Form Pred Cons Nom)} :
    BranchCons (B ∪ C) ⊆ BranchCons B ∪ BranchCons C := by
  intro c hc
  rcases mem_branchCons_iff.mp hc with ⟨ψ, hB | hC, hc'⟩
  · exact .inl (mem_branchCons_iff.mpr ⟨ψ, hB, hc'⟩)
  · exact .inr (mem_branchCons_iff.mpr ⟨ψ, hC, hc'⟩)

lemma branchFVars_union_subset {B C : Set (Form Pred Cons Nom)} :
    BranchFVars (B ∪ C) ⊆ BranchFVars B ∪ BranchFVars C := by
  intro a ha
  rcases mem_branchFVars_iff.mp ha with ⟨ψ, hB | hC, ha'⟩
  · exact .inl (mem_branchFVars_iff.mpr ⟨ψ, hB, ha'⟩)
  · exact .inr (mem_branchFVars_iff.mpr ⟨ψ, hC, ha'⟩)

lemma branchNoms_union_subset {B C : Set (Form Pred Cons Nom)} :
    BranchNoms (B ∪ C) ⊆ BranchNoms B ∪ BranchNoms C := by
  intro j hj
  rcases mem_branchNoms_iff.mp hj with ⟨ψ, hB | hC, hj'⟩
  · exact .inl (mem_branchNoms_iff.mpr ⟨ψ, hB, hj'⟩)
  · exact .inr (mem_branchNoms_iff.mpr ⟨ψ, hC, hj'⟩)

lemma isObjRepl_eq_self_of_notMem_branchObjAtoms {src tgt : ObjAtom Cons}
    (hsrc : src.isFreeOrCons = true) {B : Set (Form Pred Cons Nom)}
    (hnot : src ∉ BranchObjAtoms B) {φ φ' : Form Pred Cons Nom} (hφ : φ ∈ B)
    (hr : Form.IsObjRepl src tgt φ φ') : φ' = φ := by
  have hAt : ∀ a a' : ObjAtom Cons, a' = a ∨ (a = src ∧ a' = tgt) →
      (∀ c, src = .cons c → c ∉ a.consSet) →
      (∀ f, src = .fvar f → f ∉ a.fvarSet) → a' = a := by
    intro a a' h hc hf
    rcases h with rfl | ⟨rfl, rfl⟩
    · rfl
    · cases a with
      | fvar f => exact absurd (by simp : f ∈ (ObjAtom.fvar f).fvarSet) (hf f rfl)
      | cons c => exact absurd (by simp : c ∈ (ObjAtom.cons c).consSet) (hc c rfl)
      | bvar _ => simp at hsrc
  have hnotC : ∀ c, src = .cons c → c ∉ φ.consSet := by
    intro c hc hm
    exact hnot (hc ▸ mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr ⟨φ, hφ, hm⟩))
  have hnotF : ∀ f, src = .fvar f → f ∉ φ.fvars := by
    intro f hf hm
    exact hnot (hf ▸ mem_branchObjAtoms_fvar.mpr (mem_branchFVars_iff.mpr ⟨φ, hφ, hm⟩))
  clear hφ hnot
  induction hr with
  | bot | tenseAtom _ => rfl
  | @pred n P args args' hargs =>
    congr 1; funext i
    exact hAt _ _ (hargs i)
      (fun c hc hm ↦ hnotC c hc (by simp only [Form.consSet_pred, Set.mem_iUnion]; exact ⟨i, hm⟩))
      (fun f hf hm ↦ hnotF f hf (by simp only [Form.fvars_pred, Set.mem_iUnion]; exact ⟨i, hm⟩))
  | eq h₁ h₂ =>
    congr 1
    · exact hAt _ _ h₁ (fun c hc hm ↦ hnotC c hc (by simp [hm]))
        (fun f hf hm ↦ hnotF f hf (by simp [hm]))
    · exact hAt _ _ h₂ (fun c hc hm ↦ hnotC c hc (by simp [hm]))
        (fun f hf hm ↦ hnotF f hf (by simp [hm]))
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | down _ _ ih =>
    congr 1; exact ih (fun c hc hm ↦ hnotC c hc (by simpa using hm))
      (fun f hf hm ↦ hnotF f hf (by simpa using hm))
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    congr 1
    · exact ih₁ (fun c hc hm ↦ hnotC c hc (by simp [hm])) (fun f hf hm ↦ hnotF f hf (by simp [hm]))
    · exact ih₂ (fun c hc hm ↦ hnotC c hc (by simp [hm])) (fun f hf hm ↦ hnotF f hf (by simp [hm]))
  | atAtom _ _ ih =>
    congr 1; exact ih (fun c hc hm ↦ hnotC c hc (by simp [hm]))
      (fun f hf hm ↦ hnotF f hf (by simp [hm]))
  | lambdaAtom _ _ hη ih =>
    congr 1
    · exact ih (fun c hc hm ↦ hnotC c hc (by simp [hm])) (fun f hf hm ↦ hnotF f hf (by simp [hm]))
    · exact hAt _ _ hη (fun c hc hm ↦ hnotC c hc (by simp [hm]))
        (fun f hf hm ↦ hnotF f hf (by simp [hm]))

end BranchPredicates

/-! ### Uniform Object-Atom Model/Assignment Override -/

section ObjectAtomOverride

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Re-interpret an object atom (`FVAR` or `CONS`) on a `TenseModel` (`CONS` only). -/
@[expose] def TenseModel.withObjAtom [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (b : ObjAtom Cons) (o : M.frame.Obj) :
    TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom where
  frame := M.frame
  interpNom := M.interpNom
  interpCons d := match b with
    | .cons c => if d = c then o else M.interpCons d
    | _ => M.interpCons d
  interpPred := M.interpPred

/-- Re-interpret an object atom (`FVAR` or `CONS`) on an `Assignment` (`FVAR` only). -/
@[expose] def Assignment.withObjAtom {F : TenseFrame.{u₁, u₂}} (v : Assignment F)
    (b : ObjAtom Cons) (o : F.Obj) : Assignment F where
  tvarVal := v.tvarVal
  fvarVal a := match b with
    | .fvar a₀ => if a = a₀ then o else v.fvarVal a
    | _ => v.fvarVal a
  bvarVal := v.bvarVal

@[simp] lemma TenseModel.withObjAtom_frame [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (b : ObjAtom Cons) (o : M.frame.Obj) :
    (M.withObjAtom b o).frame = M.frame := rfl

@[simp] lemma TenseModel.withObjAtom_interpNom [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (b : ObjAtom Cons) (o : M.frame.Obj) :
    (M.withObjAtom b o).interpNom = M.interpNom := rfl

lemma Assignment.withObjAtom_updateBVar {F : TenseFrame.{u₁, u₂}} (v : Assignment F)
    (b : ObjAtom Cons) (o : F.Obj) (z : ℕ) (o' : F.Obj) :
    (v.withObjAtom b o).updateBVar z o' = (v.updateBVar z o').withObjAtom b o := by
  cases v
  ext y
  · simp [Assignment.withObjAtom]
  · simp [Assignment.withObjAtom]
  · by_cases hy : y = z <;> simp [hy, Assignment.withObjAtom]

lemma evalObjAtom_withObjAtom_self [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
    {b : ObjAtom Cons} (hb : b.isFreeOrCons = true) (o : M.frame.Obj) :
    evalObjAtom (M.withObjAtom b o) (v.withObjAtom b o) b = o := by
  cases M; cases v
  cases b with
  | fvar a => simp [TenseModel.withObjAtom, Assignment.withObjAtom]
  | cons c => simp [TenseModel.withObjAtom, Assignment.withObjAtom]
  | bvar _ => simp at hb

lemma evalObjAtom_withObjAtom_of_ne [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (v : Assignment M.frame)
    {a b : ObjAtom Cons} (ha : a.isFreeOrCons = true) (hne : a ≠ b) (o : M.frame.Obj) :
    evalObjAtom (M.withObjAtom b o) (v.withObjAtom b o) a = evalObjAtom M v a := by
  cases a with
  | fvar f =>
    rw [evalObjAtom_fvar (M.withObjAtom b o) (v.withObjAtom b o) f, evalObjAtom_fvar]
    cases b with
    | fvar f₀ =>
      have hne' : f ≠ f₀ := fun h ↦ hne (congrArg ObjAtom.fvar h)
      simp [Assignment.withObjAtom, hne']
    | cons _ | bvar _ => simp [Assignment.withObjAtom]
  | cons c =>
    rw [evalObjAtom_cons (M.withObjAtom b o) (v.withObjAtom b o) c, evalObjAtom_cons]
    cases b with
    | cons c₀ =>
      have hne' : c ≠ c₀ := fun h ↦ hne (congrArg ObjAtom.cons h)
      simp [TenseModel.withObjAtom, hne']
    | fvar _ | bvar _ => simp [TenseModel.withObjAtom]
  | bvar _ => simp at ha

lemma sat_withObjAtom_of_notMem [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time) (v : Assignment M.frame)
    {b : ObjAtom Cons} (o : M.frame.Obj) {φ : Form Pred Cons Nom}
    (hc : ∀ c, b = .cons c → c ∉ φ.consSet)
    (hf : ∀ a, b = .fvar a → a ∉ φ.fvars) :
    Sat (M.withObjAtom b o) t (v.withObjAtom b o) φ ↔ Sat M t v φ := by
  have h1 : Sat (M.withObjAtom b o) t (v.withObjAtom b o) φ ↔
      Sat M t (v.withObjAtom b o) φ := by
    refine sat_model_coincidence (F := M.frame) (fun _ _ ↦ rfl) (fun d hd ↦ ?_)
      (fun _ _ _ _ ↦ rfl)
    cases b with
    | fvar _ | bvar _ => rfl
    | cons c =>
      have hne : d ≠ c := fun h ↦ hc c rfl (h ▸ hd)
      simp [hne]
  have h2 : Sat M t (v.withObjAtom b o) φ ↔ Sat M t v φ := by
    refine sat_coincidence (fun _ _ ↦ rfl) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
    cases b with
    | cons _ | bvar _ => rfl
    | fvar a₀ =>
      have hne : a ≠ a₀ := fun h ↦ hf a₀ rfl (h ▸ ha)
      simp [Assignment.withObjAtom, hne]
  exact h1.trans h2

lemma sat_withObjAtom_branch_of_notMem [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time) (v : Assignment M.frame)
    {B : Set (Form Pred Cons Nom)} {b : ObjAtom Cons} (hb : b ∉ BranchObjAtoms B)
    (o : M.frame.Obj) {γ : Form Pred Cons Nom} (hγ : γ ∈ B) :
    Sat (M.withObjAtom b o) t (v.withObjAtom b o) γ ↔ Sat M t v γ :=
  sat_withObjAtom_of_notMem M t v o
    (fun _ hc hm ↦ hb (hc ▸ mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr ⟨γ, hγ, hm⟩)))
    (fun _ ha hm ↦ hb (ha ▸ mem_branchObjAtoms_fvar.mpr (mem_branchFVars_iff.mpr ⟨γ, hγ, hm⟩)))

lemma sat_withObjAtom_self [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time) (v : Assignment M.frame)
    (b : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    Sat (M.withObjAtom b (evalObjAtom M v b)) t (v.withObjAtom b (evalObjAtom M v b)) φ ↔
      Sat M t v φ := by
  have h1 : Sat (M.withObjAtom b (evalObjAtom M v b)) t (v.withObjAtom b (evalObjAtom M v b)) φ ↔
      Sat M t (v.withObjAtom b (evalObjAtom M v b)) φ := by
    refine sat_model_coincidence (F := M.frame) (fun _ _ ↦ rfl) (fun d _ ↦ ?_)
      (fun _ _ _ _ ↦ rfl)
    cases b with
    | fvar _ | bvar _ => rfl
    | cons c => by_cases hd : d = c <;> simp [hd]
  have h2 : Sat M t (v.withObjAtom b (evalObjAtom M v b)) φ ↔ Sat M t v φ := by
    refine sat_coincidence (fun _ _ ↦ rfl) (fun a _ ↦ ?_) (fun _ _ ↦ rfl)
    cases b with
    | cons _ | bvar _ => rfl
    | fvar a₀ => by_cases ha : a = a₀ <;> simp [Assignment.withObjAtom, ha]
  exact h1.trans h2

lemma sat_replaceObjAtom_bvar_withObjAtom [DecidableEq Cons]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time) (v : Assignment M.frame)
    {b : ObjAtom Cons} (hb : b.isFreeOrCons = true) (o : M.frame.Obj)
    {z : ℕ} (χ : Form Pred Cons Nom) (hz : z ∉ χ.allBVars) :
    Sat (M.withObjAtom b o) t (v.withObjAtom b o) χ ↔
      Sat M t (v.updateBVar z o) (χ.replaceObjAtom b (.bvar z)) := by
  have h1 : Sat (M.withObjAtom b o) t (v.withObjAtom b o) χ ↔
      Sat (M.withObjAtom b o) t ((v.updateBVar z o).withObjAtom b o)
        (χ.replaceObjAtom b (.bvar z)) := by
    have h0 := (sat_replaceObjAtom_bvar (M := M.withObjAtom b o) (t := t)
      (v := v.withObjAtom b o) hb χ hz).symm
    have hev : evalObjAtom (M.withObjAtom b o) (v.withObjAtom b o) b = o :=
      evalObjAtom_withObjAtom_self M v hb o
    rw [hev] at h0
    have hup : (v.withObjAtom b o).updateBVar z o = (v.updateBVar z o).withObjAtom b o :=
      Assignment.withObjAtom_updateBVar v b o z o
    exact h0.trans (sat_coincidence
      (fun y _ ↦ congrFun (congrArg Assignment.bvarVal hup) y)
      (fun a _ ↦ congrFun (congrArg Assignment.fvarVal hup) a)
      (fun y _ ↦ congrFun (congrArg Assignment.tvarVal hup) y))
  have hc : ∀ c, b = .cons c → c ∉ (χ.replaceObjAtom b (.bvar z)).consSet := by
    intro c hc hm; subst hc
    have hsub := Form.consSet_replaceObjAtom_subset (.cons c) (.bvar z) χ hm
    simp at hsub
  have hf : ∀ a, b = .fvar a → a ∉ (χ.replaceObjAtom b (.bvar z)).fvars := by
    intro a ha hm; subst ha
    have hsub := Form.fvars_replaceObjAtom_subset (.fvar a) (.bvar z) χ hm
    simp at hsub
  exact h1.trans (sat_withObjAtom_of_notMem M t (v.updateBVar z o) o hc hf)

lemma sat_substNom_tvar_withNom [DecidableEq Nom]
    (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom) (t : M.frame.Time) (v : Assignment M.frame)
    (j : Nom) (s : M.frame.Time) {z : ℕ} (χ : Form Pred Cons Nom) (hz : z ∉ χ.allTVars) :
    Sat (M.withNom j s) t v χ ↔
      Sat M t (v.updateTVar z s) (χ.substNom j (.tvar z)) := by
  have h1 := (sat_substNom_tvar (M := M.withNom j s) (t := t) (v := v) j χ hz).symm
  rw [TenseModel.withNom_interpNom_self] at h1
  have hnj : j ∉ (χ.substNom j (.tvar z)).noms := by
    intro hm
    have hsub := Form.noms_substNom_subset j (.tvar z) χ hm
    simp at hsub
  exact h1.trans (sat_withNom_of_notMem hnj)

end ObjectAtomOverride

/-! ### Biased Branches, Biased Interpolants, and Binding Eliminators -/

section BiasedInterpolant

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

lemma isStateIndep_atNom (j : Nom) (φ : Form Pred Cons Nom) :
    IsStateIndep.{u, v, w, u₁, u₂} (.atNom j φ) :=
  isStateIndep_atAtom (.nom j) φ

/-- Syntactic form of formulas appearing on tableau branches: $\bot$, $b_1 = b_2$, $b_1 \neq b_2$,
$@_{\bm{j}}\theta$, or $\neg @_{\bm{j}}\theta$. Every such formula is state-independent. -/
inductive IsBranchForm : Form Pred Cons Nom → Prop
  | bot : IsBranchForm .bot
  | eq (η₁ η₂ : ObjAtom Cons) : IsBranchForm (.eq η₁ η₂)
  | neq (η₁ η₂ : ObjAtom Cons) : IsBranchForm (.neq η₁ η₂)
  | atNom (j : Nom) (θ : Form Pred Cons Nom) : IsBranchForm (.atNom j θ)
  | negAtNom (j : Nom) (θ : Form Pred Cons Nom) : IsBranchForm (.neg (.atNom j θ))

lemma IsBranchForm.isStateIndep {φ : Form Pred Cons Nom} (h : IsBranchForm φ) :
    IsStateIndep.{u, v, w, u₁, u₂} φ := by
  cases h with
  | bot => exact isStateIndep_bot
  | eq η₁ η₂ => exact isStateIndep_eq η₁ η₂
  | neq η₁ η₂ => exact isStateIndep_neq η₁ η₂
  | atNom j θ => exact isStateIndep_atNom j θ
  | negAtNom j θ => exact isStateIndep_neg (isStateIndep_atNom j θ)

/-- Branch side invariant: every formula in `L` and `R` has `NoFreeBinders` and satisfies
`IsBranchForm` (hence `IsStateIndep`). -/
def IsBiasedBranch (L R : Set (Form Pred Cons Nom)) : Prop :=
  (∀ γ ∈ L, γ.NoFreeBinders ∧ IsBranchForm γ) ∧
    (∀ δ ∈ R, δ.NoFreeBinders ∧ IsBranchForm δ)

lemma isBiasedBranch_iff {L R : Set (Form Pred Cons Nom)} :
    IsBiasedBranch L R ↔
      (∀ γ ∈ L, γ.NoFreeBinders ∧ IsBranchForm γ) ∧
        (∀ δ ∈ R, δ.NoFreeBinders ∧ IsBranchForm δ) := Iff.rfl

lemma IsBiasedBranch.mem_left {L R : Set (Form Pred Cons Nom)} (h : IsBiasedBranch L R)
    {γ : Form Pred Cons Nom} (hγ : γ ∈ L) : γ.NoFreeBinders ∧ IsBranchForm γ :=
  h.1 γ hγ

lemma IsBiasedBranch.mem_right {L R : Set (Form Pred Cons Nom)} (h : IsBiasedBranch L R)
    {δ : Form Pred Cons Nom} (hδ : δ ∈ R) : δ.NoFreeBinders ∧ IsBranchForm δ :=
  h.2 δ hδ

/-- Specification of a biased Craig interpolant `χ` for split branch `(L, R)`. -/
structure IsBiasedInterp (L R : Set (Form Pred Cons Nom)) (χ : Form Pred Cons Nom) : Prop where
  noFreeBinders : χ.NoFreeBinders
  preds_subset : χ.preds ⊆ BranchPreds L ∩ BranchPreds R
  consSet_subset : χ.consSet ⊆ BranchCons L ∩ BranchCons R
  fvars_subset : χ.fvars ⊆ BranchFVars L ∩ BranchFVars R
  noms_subset : χ.noms ⊆ BranchNoms L ∩ BranchNoms R
  left_entails : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) → Sat M t v χ
  right_refutes : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
    (t : M.frame.Time) (v : Assignment M.frame), Sat M t v χ → ¬ (∀ δ ∈ R, Sat M t v δ)

lemma noFreeBinders_atNom_mp {j : Nom} {φ : Form Pred Cons Nom}
    (h : (.atNom j φ : Form Pred Cons Nom).NoFreeBinders) : φ.NoFreeBinders := by
  rw [Form.noFreeBinders_iff] at h ⊢
  refine ⟨by simpa using h.1, ?_⟩
  ext x; simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hm : x ∈ (Form.atNom j φ).freeTVars := by simp [hx]
  rw [h.2] at hm
  exact hm

lemma noFreeBinders_neg_mp {φ : Form Pred Cons Nom}
    (h : (.neg φ : Form Pred Cons Nom).NoFreeBinders) : φ.NoFreeBinders := by
  simpa [Form.noFreeBinders_iff] using h

lemma noFreeBinders_atNom_of_nfb {j : Nom} {φ : Form Pred Cons Nom} (h : φ.NoFreeBinders) :
    (.atNom j φ : Form Pred Cons Nom).NoFreeBinders := by
  rw [Form.noFreeBinders_iff] at h ⊢
  simp [h.1, h.2]

lemma noFreeBinders_neg_atNom_of_nfb {j : Nom} {φ : Form Pred Cons Nom} (h : φ.NoFreeBinders) :
    (.neg (.atNom j φ) : Form Pred Cons Nom).NoFreeBinders := by
  rw [Form.noFreeBinders_iff] at h ⊢
  simp [h.1, h.2]

lemma isBiasedBranch_union_left {L R C : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R)
    (hC : ∀ γ ∈ C, γ.NoFreeBinders ∧ IsBranchForm γ) :
    IsBiasedBranch (L ∪ C) R :=
  ⟨fun γ hγ ↦ by
    rcases hγ with hL | hC'
    · exact hBR.1 γ hL
    · exact hC γ hC', hBR.2⟩

lemma isBiasedBranch_union_right {L R C : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R)
    (hC : ∀ δ ∈ C, δ.NoFreeBinders ∧ IsBranchForm δ) :
    IsBiasedBranch L (R ∪ C) :=
  ⟨hBR.1, fun δ hδ ↦ by
    rcases hδ with hR | hC'
    · exact hBR.2 δ hR
    · exact hC δ hC'⟩

lemma IsBiasedBranch.sat_all_left_iff_of_time {L R : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R)
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t₁ t₂ : M.frame.Time}
    {v : Assignment M.frame} :
    (∀ γ ∈ L, Sat M t₁ v γ) ↔ (∀ γ ∈ L, Sat M t₂ v γ) :=
  ⟨fun h γ hγ ↦ ((isStateIndep_iff _).mp (hBR.1 γ hγ).2.isStateIndep M v t₁ t₂).mp (h γ hγ),
   fun h γ hγ ↦ ((isStateIndep_iff _).mp (hBR.1 γ hγ).2.isStateIndep M v t₁ t₂).mpr (h γ hγ)⟩

lemma IsBiasedBranch.sat_all_right_iff_of_time {L R : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R)
    {M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom} {t₁ t₂ : M.frame.Time}
    {v : Assignment M.frame} :
    (∀ δ ∈ R, Sat M t₁ v δ) ↔ (∀ δ ∈ R, Sat M t₂ v δ) :=
  ⟨fun h δ hδ ↦ ((isStateIndep_iff _).mp (hBR.2 δ hδ).2.isStateIndep M v t₁ t₂).mp (h δ hδ),
   fun h δ hδ ↦ ((isStateIndep_iff _).mp (hBR.2 δ hδ).2.isStateIndep M v t₁ t₂).mpr (h δ hδ)⟩

/-! ### Base Closure and Propositional Combinators -/

private lemma biasedInterp_of_left_unsat {L R : Set (Form Pred Cons Nom)}
    (hunsat : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), ¬ (∀ γ ∈ L, Sat M t v γ)) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R .bot where
  noFreeBinders := by simp [Form.noFreeBinders_iff]
  preds_subset := by simp
  consSet_subset := by simp
  fvars_subset := by simp
  noms_subset := by simp
  left_entails M t v hL := absurd hL (hunsat M t v)
  right_refutes _ _ _ h _ := by simp at h

private lemma biasedInterp_of_right_unsat {L R : Set (Form Pred Cons Nom)}
    (hunsat : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), ¬ (∀ δ ∈ R, Sat M t v δ)) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R .top where
  noFreeBinders := by simp [Form.noFreeBinders_iff]
  preds_subset := by simp
  consSet_subset := by simp
  fvars_subset := by simp
  noms_subset := by simp
  left_entails _ _ _ _ := by simp
  right_refutes M t v _ hR := hunsat M t v hR

lemma biasedInterp_bot_left {L R : Set (Form Pred Cons Nom)} (hbot : .bot ∈ L) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R .bot :=
  biasedInterp_of_left_unsat fun _ _ _ hL ↦ absurd (hL .bot hbot) (by simp)

lemma biasedInterp_bot_right {L R : Set (Form Pred Cons Nom)} (hbot : .bot ∈ R) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R .top :=
  biasedInterp_of_right_unsat fun _ _ _ hR ↦ absurd (hR .bot hbot) (by simp)

lemma biasedInterp_closeAt_left {L R : Set (Form Pred Cons Nom)} {j : Nom}
    (hj : .atNom j .bot ∈ L) : IsBiasedInterp.{u, v, w, u₁, u₂} L R .bot :=
  biasedInterp_of_left_unsat fun _ _ _ hL ↦ by simpa [sat_atAtom] using hL (.atNom j .bot) hj

lemma biasedInterp_closeAt_right {L R : Set (Form Pred Cons Nom)} {j : Nom}
    (hj : .atNom j .bot ∈ R) : IsBiasedInterp.{u, v, w, u₁, u₂} L R .top :=
  biasedInterp_of_right_unsat fun _ _ _ hR ↦ by simpa [sat_atAtom] using hR (.atNom j .bot) hj

lemma biasedInterp_close_ll {L R : Set (Form Pred Cons Nom)} {φ : Form Pred Cons Nom}
    (h₁ : φ ∈ L) (h₂ : .neg φ ∈ L) : IsBiasedInterp.{u, v, w, u₁, u₂} L R .bot :=
  biasedInterp_of_left_unsat fun _ _ _ hL ↦
    absurd (hL φ h₁) (by simpa [sat_neg] using hL (.neg φ) h₂)

lemma biasedInterp_close_rr {L R : Set (Form Pred Cons Nom)} {φ : Form Pred Cons Nom}
    (h₁ : φ ∈ R) (h₂ : .neg φ ∈ R) : IsBiasedInterp.{u, v, w, u₁, u₂} L R .top :=
  biasedInterp_of_right_unsat fun _ _ _ hR ↦
    absurd (hR φ h₁) (by simpa [sat_neg] using hR (.neg φ) h₂)

lemma biasedInterp_close_lr {L R : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R)
    {φ : Form Pred Cons Nom} (h₁ : φ ∈ L) (h₂ : .neg φ ∈ R) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R φ where
  noFreeBinders := (hBR.1 φ h₁).1
  preds_subset := Set.subset_inter (mem_branchPreds_of_mem h₁)
    (by simpa [Form.preds_neg] using mem_branchPreds_of_mem h₂)
  consSet_subset := Set.subset_inter (mem_branchCons_of_mem h₁)
    (by simpa [Form.consSet_neg] using mem_branchCons_of_mem h₂)
  fvars_subset := Set.subset_inter (mem_branchFVars_of_mem h₁)
    (by simpa [Form.fvars_neg] using mem_branchFVars_of_mem h₂)
  noms_subset := Set.subset_inter (mem_branchNoms_of_mem h₁)
    (by simpa [Form.noms_neg] using mem_branchNoms_of_mem h₂)
  left_entails _ _ _ hL := hL φ h₁
  right_refutes M t v hφ hR := absurd hφ (by simpa [sat_neg] using hR (.neg φ) h₂)

lemma biasedInterp_close_rl {L R : Set (Form Pred Cons Nom)}
    (hBR : IsBiasedBranch L R)
    {φ : Form Pred Cons Nom} (h₁ : φ ∈ R) (h₂ : .neg φ ∈ L) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R (.neg φ) where
  noFreeBinders := (hBR.1 (.neg φ) h₂).1
  preds_subset := Set.subset_inter
    (by simpa [Form.preds_neg] using mem_branchPreds_of_mem h₂)
    (by simpa [Form.preds_neg] using mem_branchPreds_of_mem h₁)
  consSet_subset := Set.subset_inter
    (by simpa [Form.consSet_neg] using mem_branchCons_of_mem h₂)
    (by simpa [Form.consSet_neg] using mem_branchCons_of_mem h₁)
  fvars_subset := Set.subset_inter
    (by simpa [Form.fvars_neg] using mem_branchFVars_of_mem h₂)
    (by simpa [Form.fvars_neg] using mem_branchFVars_of_mem h₁)
  noms_subset := Set.subset_inter
    (by simpa [Form.noms_neg] using mem_branchNoms_of_mem h₂)
    (by simpa [Form.noms_neg] using mem_branchNoms_of_mem h₁)
  left_entails _ _ _ hL := hL (.neg φ) h₂
  right_refutes M t v hneg hR := absurd (hR φ h₁) (by simpa [sat_neg] using hneg)

lemma biasedInterp_replace_left {L L' R : Set (Form Pred Cons Nom)} {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L' R χ)
    (hp : BranchPreds L' ⊆ BranchPreds L)
    (hc : BranchCons L' ⊆ BranchCons L)
    (hf : BranchFVars L' ⊆ BranchFVars L)
    (hn : BranchNoms L' ⊆ BranchNoms L)
    (hent : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame),
      (∀ γ ∈ L, Sat M t v γ) → (∀ γ ∈ L', Sat M t v γ)) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_left _ hp)
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_left _ hc)
  fvars_subset := hχ.fvars_subset.trans (Set.inter_subset_inter_left _ hf)
  noms_subset := hχ.noms_subset.trans (Set.inter_subset_inter_left _ hn)
  left_entails M t v hL := hχ.left_entails M t v (hent M t v hL)
  right_refutes := hχ.right_refutes

lemma biasedInterp_replace_right {L R R' : Set (Form Pred Cons Nom)} {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L R' χ)
    (hp : BranchPreds R' ⊆ BranchPreds R)
    (hc : BranchCons R' ⊆ BranchCons R)
    (hf : BranchFVars R' ⊆ BranchFVars R)
    (hn : BranchNoms R' ⊆ BranchNoms R)
    (hent : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame),
      (∀ δ ∈ R, Sat M t v δ) → (∀ δ ∈ R', Sat M t v δ)) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ where
  noFreeBinders := hχ.noFreeBinders
  preds_subset := hχ.preds_subset.trans (Set.inter_subset_inter_right _ hp)
  consSet_subset := hχ.consSet_subset.trans (Set.inter_subset_inter_right _ hc)
  fvars_subset := hχ.fvars_subset.trans (Set.inter_subset_inter_right _ hf)
  noms_subset := hχ.noms_subset.trans (Set.inter_subset_inter_right _ hn)
  left_entails := hχ.left_entails
  right_refutes M t v hsat hR := hχ.right_refutes M t v hsat (hent M t v hR)

lemma biasedInterp_or_two_left {L R C₁ C₂ : Set (Form Pred Cons Nom)}
    {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ C₁) R χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} (L ∪ C₂) R χ₂)
    (hp₁ : BranchPreds C₁ ⊆ BranchPreds L) (hp₂ : BranchPreds C₂ ⊆ BranchPreds L)
    (hc₁ : BranchCons C₁ ⊆ BranchCons L) (hc₂ : BranchCons C₂ ⊆ BranchCons L)
    (hf₁ : BranchFVars C₁ ⊆ BranchFVars L) (hf₂ : BranchFVars C₂ ⊆ BranchFVars L)
    (hn₁ : BranchNoms C₁ ⊆ BranchNoms L) (hn₂ : BranchNoms C₂ ⊆ BranchNoms L)
    (hor : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), (∀ γ ∈ L, Sat M t v γ) →
      (∀ γ ∈ C₁, Sat M t v γ) ∨ (∀ γ ∈ C₂, Sat M t v γ)) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R (χ₁.or χ₂) where
  noFreeBinders := by
    have hn1 := (Form.noFreeBinders_iff _).mp h₁.noFreeBinders
    have hn2 := (Form.noFreeBinders_iff _).mp h₂.noFreeBinders
    rw [Form.noFreeBinders_iff, Form.freeBVars_or, Form.freeTVars_or, hn1.1, hn2.1, hn1.2, hn2.2]
    exact ⟨Set.empty_union _, Set.empty_union _⟩
  preds_subset := by
    rw [Form.preds_or]
    exact Set.union_subset
      (h₁.preds_subset.trans (Set.inter_subset_inter_left _
        (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl hp₁))))
      (h₂.preds_subset.trans (Set.inter_subset_inter_left _
        (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl hp₂))))
  consSet_subset := by
    rw [Form.consSet_or]
    exact Set.union_subset
      (h₁.consSet_subset.trans (Set.inter_subset_inter_left _
        (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl hc₁))))
      (h₂.consSet_subset.trans (Set.inter_subset_inter_left _
        (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl hc₂))))
  fvars_subset := by
    rw [Form.fvars_or]
    exact Set.union_subset
      (h₁.fvars_subset.trans (Set.inter_subset_inter_left _
        (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl hf₁))))
      (h₂.fvars_subset.trans (Set.inter_subset_inter_left _
        (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl hf₂))))
  noms_subset := by
    rw [Form.noms_or]
    exact Set.union_subset
      (h₁.noms_subset.trans (Set.inter_subset_inter_left _
        (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl hn₁))))
      (h₂.noms_subset.trans (Set.inter_subset_inter_left _
        (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl hn₂))))
  left_entails M t v hL := by
    rw [sat_or]
    rcases hor M t v hL with hC₁ | hC₂
    · exact .inl (h₁.left_entails M t v fun γ hγ ↦ hγ.elim (hL γ) (hC₁ γ))
    · exact .inr (h₂.left_entails M t v fun γ hγ ↦ hγ.elim (hL γ) (hC₂ γ))
  right_refutes M t v hsat hR := by
    rw [sat_or] at hsat
    rcases hsat with hsat₁ | hsat₂
    · exact h₁.right_refutes M t v hsat₁ hR
    · exact h₂.right_refutes M t v hsat₂ hR

lemma biasedInterp_and_two_right {L R C₁ C₂ : Set (Form Pred Cons Nom)}
    {χ₁ χ₂ : Form Pred Cons Nom}
    (h₁ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ C₁) χ₁)
    (h₂ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ C₂) χ₂)
    (hp₁ : BranchPreds C₁ ⊆ BranchPreds R) (hp₂ : BranchPreds C₂ ⊆ BranchPreds R)
    (hc₁ : BranchCons C₁ ⊆ BranchCons R) (hc₂ : BranchCons C₂ ⊆ BranchCons R)
    (hf₁ : BranchFVars C₁ ⊆ BranchFVars R) (hf₂ : BranchFVars C₂ ⊆ BranchFVars R)
    (hn₁ : BranchNoms C₁ ⊆ BranchNoms R) (hn₂ : BranchNoms C₂ ⊆ BranchNoms R)
    (hor : ∀ (M : TenseModel.{u, v, w, u₁, u₂} Pred Cons Nom)
      (t : M.frame.Time) (v : Assignment M.frame), (∀ δ ∈ R, Sat M t v δ) →
      (∀ δ ∈ C₁, Sat M t v δ) ∨ (∀ δ ∈ C₂, Sat M t v δ)) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R (χ₁.and χ₂) where
  noFreeBinders := by
    have hn1 := (Form.noFreeBinders_iff _).mp h₁.noFreeBinders
    have hn2 := (Form.noFreeBinders_iff _).mp h₂.noFreeBinders
    rw [Form.noFreeBinders_iff, Form.freeBVars_and, Form.freeTVars_and, hn1.1, hn2.1, hn1.2, hn2.2]
    exact ⟨Set.empty_union _, Set.empty_union _⟩
  preds_subset := by
    rw [Form.preds_and]
    exact Set.union_subset
      (h₁.preds_subset.trans (Set.inter_subset_inter_right _
        (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl hp₁))))
      (h₂.preds_subset.trans (Set.inter_subset_inter_right _
        (branchPreds_union_subset.trans (Set.union_subset Set.Subset.rfl hp₂))))
  consSet_subset := by
    rw [Form.consSet_and]
    exact Set.union_subset
      (h₁.consSet_subset.trans (Set.inter_subset_inter_right _
        (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl hc₁))))
      (h₂.consSet_subset.trans (Set.inter_subset_inter_right _
        (branchCons_union_subset.trans (Set.union_subset Set.Subset.rfl hc₂))))
  fvars_subset := by
    rw [Form.fvars_and]
    exact Set.union_subset
      (h₁.fvars_subset.trans (Set.inter_subset_inter_right _
        (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl hf₁))))
      (h₂.fvars_subset.trans (Set.inter_subset_inter_right _
        (branchFVars_union_subset.trans (Set.union_subset Set.Subset.rfl hf₂))))
  noms_subset := by
    rw [Form.noms_and]
    exact Set.union_subset
      (h₁.noms_subset.trans (Set.inter_subset_inter_right _
        (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl hn₁))))
      (h₂.noms_subset.trans (Set.inter_subset_inter_right _
        (branchNoms_union_subset.trans (Set.union_subset Set.Subset.rfl hn₂))))
  left_entails M t v hL := by
    rw [sat_and]
    exact ⟨h₁.left_entails M t v hL, h₂.left_entails M t v hL⟩
  right_refutes M t v hsat hR := by
    rw [sat_and] at hsat
    rcases hor M t v hR with hC₁ | hC₂
    · exact h₁.right_refutes M t v hsat.1 fun δ hδ ↦ hδ.elim (hR δ) (hC₁ δ)
    · exact h₂.right_refutes M t v hsat.2 fun δ hδ ↦ hδ.elim (hR δ) (hC₂ δ)

end BiasedInterpolant

end Papers.arxiv_2412_01484
