module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.Syntax.RawTerm
public import Mathlib.Data.Finset.Image

import Mathlib.Data.Nat.Notation

/-!
# $\alpha$-Quotiented $\mathsf{f}$-Cube Terms (`Term`)

This module defines $\mathrm{Term}$ as `RawTerm` modulo cofinite $\alpha$-equivalence and
finite-set restriction equivalence `AlphaEq`, together with constructors `sort`, `var`, `bind`,
`app`, degree `sharp`, `freeVars`, `perm`, `swapVar`, sort maps `rsort` and `tsort`,
$\alpha$-renaming `bind_alpha`, injectivity lemmas, and fresh-binder strong induction
`recOn_fresh`.

## Main declarations

- `Papers.arxiv_2405_00440.Term`: $\mathsf{f}$-cube terms modulo $\alpha$-equivalence and
  finite-set restriction equality.
- `Papers.arxiv_2405_00440.Term.sort`, `Papers.arxiv_2405_00440.Term.var`,
  `Papers.arxiv_2405_00440.Term.bind`, `Papers.arxiv_2405_00440.Term.app`: term
  constructors.
- `Papers.arxiv_2405_00440.Term.sharp`, `Papers.arxiv_2405_00440.Term.freeVars`,
  `Papers.arxiv_2405_00440.Term.perm`, `Papers.arxiv_2405_00440.Term.swapVar`,
  `Papers.arxiv_2405_00440.Term.rsort`, `Papers.arxiv_2405_00440.Term.tsort`: degree,
  free variables, permutations, and sort helpers.
- `Papers.arxiv_2405_00440.Term.bind_alpha`, `Papers.arxiv_2405_00440.Term.recOn_fresh`,
  `Papers.arxiv_2405_00440.Term.recOn_strong`: $\alpha$-renaming and induction principles.

## Source correspondence

Corresponds to `main.tex` (`\label{def:synt}`,
Figure `fig:syntaxintertype`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-- Expressions of the $\mathsf{f}$-cube ($\mathrm{Term}$), quotiented by $\alpha$-equivalence
and finite-set equivalence of restrictions. -/
abbrev Term : Type := Quotient AlphaEq.setoid

/-- Decidable equality on `Term`. -/
@[expose, instance_reducible]
noncomputable def Term.instDecidableEq : DecidableEq Term := Classical.decEq _

attribute [scoped instance] Term.instDecidableEq

/-- `Inhabited` instance for `Term`. -/
@[expose, instance_reducible]
def Term.instInhabited : Inhabited Term := ⟨Quotient.mk AlphaEq.setoid (.sort .star)⟩

attribute [scoped instance] Term.instInhabited

namespace Term

/-- Sort constant $*$ or $\square$ as a `Term`. -/
def sort (s : CubeSort) : Term := Quotient.mk AlphaEq.setoid (.sort s)

/-- Variable $x^\varsigma$ as a `Term`. -/
def var (v : Var) : Term := Quotient.mk AlphaEq.setoid (.var v)

/-- Application $A\,B$ as a `Term`. -/
def app : Term → Term → Term :=
  Quotient.map₂ RawTerm.app fun _ _ hM _ _ hN ↦ .app hM hN

private lemma exists_repList (ρ : Finset Term) :
    ∃ l : List RawTerm, ∀ t : Term, t ∈ ρ ↔ ∃ a ∈ l, Quotient.mk AlphaEq.setoid a = t := by
  classical
  induction ρ using Finset.induction_on with
  | empty => exact ⟨[], fun t ↦ by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a, ha⟩ := Quotient.exists_rep x
    obtain ⟨l, hl⟩ := ih
    refine ⟨a :: l, fun t ↦ ?_⟩
    simp only [Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (rfl | hts)
      · exact ⟨a, Or.inl rfl, ha⟩
      · rcases (hl t).mp hts with ⟨b, hbl, rfl⟩
        exact ⟨b, Or.inr hbl, rfl⟩
    · rintro ⟨b, rfl | hbl, rfl⟩
      · exact Or.inl ha
      · exact Or.inr ((hl _).mpr ⟨b, hbl, rfl⟩)

private noncomputable def repList (ρ : Finset Term) : List RawTerm :=
  Classical.choose (exists_repList ρ)

private lemma mem_iff_repList (ρ : Finset Term) (t : Term) :
    t ∈ ρ ↔ ∃ a ∈ repList ρ, Quotient.mk AlphaEq.setoid a = t :=
  Classical.choose_spec (exists_repList ρ) t

private lemma alphaEqSub_of_subset {l₁ l₂ : List RawTerm}
    (h : ∀ a ∈ l₁, ∃ b ∈ l₂, Quotient.mk AlphaEq.setoid a = Quotient.mk AlphaEq.setoid b) :
    AlphaEqSub l₁ l₂ :=
  alphaEqSub_iff.mpr fun a ha ↦
    let ⟨b, hb, hab⟩ := h a ha
    ⟨b, hb, Quotient.exact hab⟩

/-- Binding term $\pi (x\,\rho : A).\, B$ ($\lambda$ or $\Pi$ with finite-set restriction). -/
noncomputable def bind (b : Binder) (x : Var) (ρ : Finset Term) (A B : Term) : Term :=
  Quotient.lift₂ (fun rA rB ↦ Quotient.mk AlphaEq.setoid (.bind b x (repList ρ) rA rB))
    (fun _ _ _ _ hA hB ↦ Quotient.sound
      (.bind [] rfl
        (alphaEqSub_iff.mpr fun a ha ↦ ⟨a, ha, AlphaEq.refl a⟩)
        (alphaEqSub_iff.mpr fun a ha ↦ ⟨a, ha, AlphaEq.refl a⟩)
        hA fun _ _ ↦ AlphaEq.swapVar_congr _ _ hB))
    A B

/-- Degree $\sharp(B) \in \{0, 1, 2, 3\}$ of a `Term`. -/
def sharp : Term → ℕ :=
  Quotient.lift RawTerm.sharp fun _ _ h ↦ AlphaEq.sharp_eq h

/-- Free variables of a `Term`. -/
noncomputable def freeVars : Term → Finset Var :=
  Quotient.lift (fun r ↦ by classical exact r.freeVars.toFinset) fun r₁ r₂ h ↦ by
    classical
    ext u
    simp only [List.mem_toFinset]
    exact AlphaEq.mem_freeVars_iff h u

/-- Apply a sort-preserving variable permutation to a `Term`. -/
def perm (π : VarPerm) : Term → Term :=
  Quotient.map (RawTerm.perm π) fun _ _ h ↦ AlphaEq.perm π h

/-- Swap two variables of the same sort in a `Term`. -/
def swapVar (x y : Var) (t : Term) : Term := t.perm (VarPerm.swap x y)

/-- Canonical fresh variable of sort `k` avoiding a finite set `s : Finset Var`. -/
noncomputable def freshVar (k : CubeSort) (s : Finset Var) : Var :=
  let ids : Finset ℕ := by classical exact s.image Var.idx
  let l := Classical.choose (Quot.exists_rep ids.1)
  Var.mk k (freshNat l)

lemma sort_freshVar (k : CubeSort) (s : Finset Var) : (freshVar k s).sort = k := by
  simp [freshVar]

lemma freshVar_not_mem (k : CubeSort) (s : Finset Var) : freshVar k s ∉ s := by
  classical
  dsimp only [freshVar]
  set ids : Finset ℕ := s.image Var.idx
  let l₀ := Classical.choose (Quot.exists_rep ids.1)
  have hl₀ : Quot.mk List.Perm l₀ = ids.1 := Classical.choose_spec (Quot.exists_rep ids.1)
  have hl₁ : (l₀ : Multiset ℕ) = ids.1 := hl₀
  intro hmem
  have him : freshNat l₀ ∈ ids :=
    Finset.mem_image.mpr ⟨Var.mk k (freshNat l₀), hmem, Var.idx_mk k _⟩
  have hmult : freshNat l₀ ∈ ids.1 := him
  rw [← hl₁, Multiset.mem_coe] at hmult
  exact freshNat_not_mem l₀ hmult

/-- Required sort $\mathrm{rsort}(B)$ of a `Term` (intended domain $\sharp(B) \in \{0, 1\}$). -/
def rsort (B : Term) : CubeSort := if B.sharp = 0 then .star else .box

/-- Type-as-sort $\mathrm{tsort}(B)$ of a `Term` (intended domain $\sharp(B) \in \{1, 2\}$). -/
def tsort (B : Term) : CubeSort := if B.sharp = 1 then .star else .box

lemma sort_mk (s : CubeSort) : sort s = Quotient.mk AlphaEq.setoid (.sort s) := by rfl

lemma var_mk (v : Var) : var v = Quotient.mk AlphaEq.setoid (.var v) := by rfl

lemma app_mk (rA rB : RawTerm) :
    app (Quotient.mk AlphaEq.setoid rA) (Quotient.mk AlphaEq.setoid rB) =
      Quotient.mk AlphaEq.setoid (.app rA rB) := by rfl

lemma bind_mk (b : Binder) (x : Var) {l : List RawTerm} {ρ : Finset Term}
    (hl : ∀ t, t ∈ ρ ↔ ∃ a ∈ l, Quotient.mk AlphaEq.setoid a = t)
    (rA rB : RawTerm) :
    bind b x ρ (Quotient.mk AlphaEq.setoid rA) (Quotient.mk AlphaEq.setoid rB) =
      Quotient.mk AlphaEq.setoid (.bind b x l rA rB) := by
  dsimp only [bind]
  rw [Quotient.lift₂_mk]
  apply Quotient.sound
  refine .bind [] rfl (alphaEqSub_of_subset fun a ha ↦ ?_)
    (alphaEqSub_of_subset fun b' hb' ↦ ?_) (AlphaEq.refl rA) fun _ _ ↦ AlphaEq.refl _
  · have hmem : Quotient.mk AlphaEq.setoid a ∈ ρ := (mem_iff_repList ρ _).mpr ⟨a, ha, rfl⟩
    rcases (hl _).mp hmem with ⟨b', hb', hbeq⟩
    exact ⟨b', hb', hbeq.symm⟩
  · have hmem : Quotient.mk AlphaEq.setoid b' ∈ ρ := (hl _).mpr ⟨b', hb', rfl⟩
    rcases (mem_iff_repList ρ _).mp hmem with ⟨a, ha, haeq⟩
    exact ⟨a, ha, haeq.symm⟩

lemma perm_mk (π : VarPerm) (r : RawTerm) :
    perm π (Quotient.mk AlphaEq.setoid r) = Quotient.mk AlphaEq.setoid (r.perm π) := by rfl

lemma swapVar_mk (x y : Var) (r : RawTerm) :
    swapVar x y (Quotient.mk AlphaEq.setoid r) =
      Quotient.mk AlphaEq.setoid (RawTerm.swapVar x y r) := by rfl

lemma swapVar_def (x y : Var) (t : Term) :
    swapVar x y t = t.perm (VarPerm.swap x y) := by rfl

lemma rsort_def (B : Term) : B.rsort = if B.sharp = 0 then .star else .box := by rfl

lemma tsort_def (B : Term) : B.tsort = if B.sharp = 1 then .star else .box := by rfl

lemma mem_freeVars_mk (r : RawTerm) (u : Var) :
    u ∈ freeVars (Quotient.mk AlphaEq.setoid r) ↔ u ∈ r.freeVars := by
  classical
  dsimp only [freeVars]
  rw [Quotient.lift_mk, List.mem_toFinset]

@[simp]
lemma sharp_sort (s : CubeSort) : (sort s).sharp = s.sharp := by rfl

@[simp]
lemma sharp_var (v : Var) : (var v).sharp = v.sort.sharp - 2 := by rfl

@[simp]
lemma sharp_bind (b : Binder) (x : Var) (ρ : Finset Term) (A B : Term) :
    (bind b x ρ A B).sharp = B.sharp := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    dsimp only [bind, sharp]
    rw [Quotient.lift₂_mk, Quotient.lift_mk, RawTerm.sharp_bind, Quotient.lift_mk]

@[simp]
lemma sharp_app (A B : Term) : (app A B).sharp = A.sharp := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    rw [app_mk, sharp, Quotient.lift_mk, RawTerm.sharp_app]
    rfl

lemma rsort_eq_star {B : Term} (h : B.sharp = 0) : B.rsort = .star := by
  simp [rsort, h]

lemma rsort_eq_box {B : Term} (h : B.sharp = 1) : B.rsort = .box := by
  simp [rsort, h]

lemma tsort_eq_star {B : Term} (h : B.sharp = 1) : B.tsort = .star := by
  simp [tsort, h]

lemma tsort_eq_box {B : Term} (h : B.sharp = 2) : B.tsort = .box := by
  simp [tsort, h]

@[simp]
lemma perm_refl (t : Term) : t.perm VarPerm.refl = t := by
  induction t using Quotient.inductionOn with
  | h r => rw [perm_mk, RawTerm.perm_refl]

lemma perm_comp (π₁ π₂ : VarPerm) (t : Term) :
    t.perm (π₁.comp π₂) = (t.perm π₂).perm π₁ := by
  induction t using Quotient.inductionOn with
  | h r => rw [perm_mk, perm_mk, perm_mk, RawTerm.perm_comp]

@[simp]
lemma sharp_perm (π : VarPerm) (t : Term) : (t.perm π).sharp = t.sharp := by
  induction t using Quotient.inductionOn with
  | h r =>
    dsimp only [sharp]
    rw [perm_mk, Quotient.lift_mk, Quotient.lift_mk, RawTerm.sharp_perm]

@[simp]
lemma sharp_swapVar (x y : Var) (t : Term) : (swapVar x y t).sharp = t.sharp :=
  sharp_perm _ t

@[simp]
lemma perm_sort (π : VarPerm) (s : CubeSort) : (sort s).perm π = sort s := by
  rw [sort_mk, perm_mk, RawTerm.perm_sort]

@[simp]
lemma perm_var (π : VarPerm) (v : Var) : (var v).perm π = var (π.apply v) := by
  rw [var_mk, perm_mk, RawTerm.perm_var, var_mk]

@[simp]
lemma perm_app (π : VarPerm) (A B : Term) : (app A B).perm π = app (A.perm π) (B.perm π) := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    rw [app_mk, perm_mk, RawTerm.perm_app, perm_mk, perm_mk, app_mk]

@[simp]
lemma perm_bind (π : VarPerm) (b : Binder) (x : Var) (ρ : Finset Term) (A B : Term) :
    (bind b x ρ A B).perm π = bind b (π.apply x) (ρ.image (perm π)) (A.perm π) (B.perm π) := by
  classical
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    dsimp only [bind]
    rw [Quotient.lift₂_mk, perm_mk, RawTerm.perm_bind, perm_mk, perm_mk]
    refine (bind_mk b (π.apply x) (ρ := ρ.image (perm π)) ?_ (rA.perm π) (rB.perm π)).symm
    intro t
    simp only [Finset.mem_image, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases (mem_iff_repList ρ a).mp ha with ⟨ra, hra, rfl⟩
      exact ⟨ra.perm π, ⟨ra, hra, rfl⟩, (perm_mk π ra).symm⟩
    · rintro ⟨_, ⟨ra, hra, rfl⟩, rfl⟩
      exact ⟨Quotient.mk AlphaEq.setoid ra, (mem_iff_repList ρ _).mpr ⟨ra, hra, rfl⟩,
        perm_mk π ra⟩

@[simp]
lemma swapVar_self (x : Var) (t : Term) : swapVar x x t = t := by
  simp [swapVar]

@[simp]
lemma swapVar_involutive (x y : Var) (t : Term) : swapVar x y (swapVar x y t) = t := by
  simp [swapVar, ← perm_comp]

@[simp]
lemma swapVar_sort (x y : Var) (s : CubeSort) : swapVar x y (sort s) = sort s :=
  perm_sort _ s

@[simp]
lemma swapVar_var (x y v : Var) : swapVar x y (var v) = var ((VarPerm.swap x y).apply v) :=
  perm_var _ v

@[simp]
lemma swapVar_app (x y : Var) (A B : Term) :
    swapVar x y (app A B) = app (swapVar x y A) (swapVar x y B) :=
  perm_app _ A B

@[simp]
lemma swapVar_bind (x y : Var) (b : Binder) (z : Var) (ρ : Finset Term) (A B : Term) :
    swapVar x y (bind b z ρ A B) =
      bind b ((VarPerm.swap x y).apply z) (ρ.image (swapVar x y))
        (swapVar x y A) (swapVar x y B) :=
  perm_bind _ b z ρ A B

@[simp]
lemma freeVars_sort (s : CubeSort) : (sort s).freeVars = ∅ := by
  classical
  rw [sort, freeVars, Quotient.lift_mk]
  simp

@[simp]
lemma freeVars_var (v : Var) : (var v).freeVars = {v} := by
  classical
  rw [var, freeVars, Quotient.lift_mk]
  simp

@[simp]
lemma freeVars_app (A B : Term) : (app A B).freeVars = A.freeVars ∪ B.freeVars := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    classical
    ext u
    rw [app_mk, freeVars, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
    simp

@[simp]
lemma mem_freeVars_bind_iff {b : Binder} {x u : Var} {ρ : Finset Term} {A B : Term} :
    u ∈ (bind b x ρ A B).freeVars ↔
      (∃ a ∈ ρ, u ∈ a.freeVars) ∨ u ∈ A.freeVars ∨ (u ∈ B.freeVars ∧ u ≠ x) := by
  classical
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    dsimp only [bind, freeVars]
    rw [Quotient.lift₂_mk, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
    rw [List.mem_toFinset, RawTerm.mem_freeVars_bind_iff]
    constructor
    · rintro (⟨ra, hra, hua⟩ | huA | ⟨huB, hux⟩)
      · exact Or.inl ⟨Quotient.mk AlphaEq.setoid ra, (mem_iff_repList ρ _).mpr ⟨ra, hra, rfl⟩,
          by rw [Quotient.lift_mk]; exact List.mem_toFinset.mpr hua⟩
      · exact Or.inr (Or.inl (List.mem_toFinset.mpr huA))
      · exact Or.inr (Or.inr ⟨List.mem_toFinset.mpr huB, hux⟩)
    · rintro (⟨a, ha, hua⟩ | huA | ⟨huB, hux⟩)
      · rcases (mem_iff_repList ρ a).mp ha with ⟨ra, hra, rfl⟩
        rw [Quotient.lift_mk, List.mem_toFinset] at hua
        exact Or.inl ⟨ra, hra, hua⟩
      · exact Or.inr (Or.inl (List.mem_toFinset.mp huA))
      · exact Or.inr (Or.inr ⟨List.mem_toFinset.mp huB, hux⟩)

@[simp]
lemma mem_freeVars_perm_iff (π : VarPerm) (t : Term) (u : Var) :
    u ∈ (t.perm π).freeVars ↔ π.symm.apply u ∈ t.freeVars := by
  induction t using Quotient.inductionOn with
  | h r =>
    classical
    rw [perm_mk, freeVars, Quotient.lift_mk, Quotient.lift_mk]
    simp

@[simp]
lemma mem_freeVars_swapVar_iff (x y : Var) (t : Term) (u : Var) :
    u ∈ (swapVar x y t).freeVars ↔ (VarPerm.swap x y).apply u ∈ t.freeVars := by
  simp [swapVar]

lemma sort_inj {s₁ s₂ : CubeSort} : sort s₁ = sort s₂ ↔ s₁ = s₂ := by
  constructor
  · intro h
    rw [sort_mk, sort_mk] at h
    have he := Quotient.exact h
    change AlphaEq (.sort s₁) (.sort s₂) at he
    cases he; rfl
  · intro h; rw [h]

lemma var_inj {v₁ v₂ : Var} : var v₁ = var v₂ ↔ v₁ = v₂ := by
  constructor
  · intro h
    rw [var_mk, var_mk] at h
    have he := Quotient.exact h
    change AlphaEq (.var v₁) (.var v₂) at he
    cases he; rfl
  · intro h; rw [h]

lemma app_inj {A₁ A₂ B₁ B₂ : Term} :
    app A₁ B₁ = app A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    induction A₁ using Quotient.inductionOn with | h rA₁ =>
    induction A₂ using Quotient.inductionOn with | h rA₂ =>
    induction B₁ using Quotient.inductionOn with | h rB₁ =>
    induction B₂ using Quotient.inductionOn with | h rB₂ =>
      rw [app_mk, app_mk] at h
      have he := Quotient.exact h
      change AlphaEq (.app rA₁ rB₁) (.app rA₂ rB₂) at he
      cases he with
      | app hA hB => exact ⟨Quotient.sound hA, Quotient.sound hB⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- $\alpha$-renaming of a `Term` binder to a fresh (or equal) variable of the same sort. -/
theorem bind_alpha (b : Binder) (x z : Var) (hs : z.sort = x.sort)
    (ρ : Finset Term) (A B : Term) (hz : z = x ∨ z ∉ B.freeVars) :
    bind b x ρ A B = bind b z ρ A (swapVar x z B) := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    dsimp only [bind]
    rw [Quotient.lift₂_mk, swapVar_mk, Quotient.lift₂_mk]
    apply Quotient.sound
    apply AlphaEq.bind_swap b x z hs (repList ρ) rA rB
    rcases hz with rfl | hnfv
    · exact Or.inl rfl
    · refine Or.inr fun hm ↦ hnfv ?_
      classical
      rw [freeVars, Quotient.lift_mk]
      simpa using hm

lemma bind_inj_head {b₁ b₂ : Binder} {x₁ x₂ : Var} {ρ₁ ρ₂ : Finset Term} {A₁ A₂ B₁ B₂ : Term}
    (h : bind b₁ x₁ ρ₁ A₁ B₁ = bind b₂ x₂ ρ₂ A₂ B₂) :
    b₁ = b₂ ∧ x₁.sort = x₂.sort ∧ ρ₁ = ρ₂ ∧ A₁ = A₂ := by
  induction A₁ using Quotient.inductionOn with | h rA₁ =>
  induction A₂ using Quotient.inductionOn with | h rA₂ =>
  induction B₁ using Quotient.inductionOn with | h rB₁ =>
  induction B₂ using Quotient.inductionOn with | h rB₂ =>
    dsimp only [bind] at h
    rw [Quotient.lift₂_mk, Quotient.lift₂_mk] at h
    have he := Quotient.exact h
    change AlphaEq (.bind b₁ x₁ (repList ρ₁) rA₁ rB₁)
      (.bind b₂ x₂ (repList ρ₂) rA₂ rB₂) at he
    cases he with
    | bind _ hs hρ₁ hρ₂ hA _ =>
      refine ⟨rfl, hs, ?_, Quotient.sound hA⟩
      classical
      ext t
      constructor
      · intro ht
        rcases (mem_iff_repList ρ₁ t).mp ht with ⟨a, ha, rfl⟩
        rcases alphaEqSub_iff.mp hρ₁ a ha with ⟨b, hb, hab⟩
        rw [Quotient.sound hab]
        exact (mem_iff_repList ρ₂ _).mpr ⟨b, hb, rfl⟩
      · intro ht
        rcases (mem_iff_repList ρ₂ t).mp ht with ⟨b, hb, rfl⟩
        rcases alphaEqSub_iff.mp hρ₂ b hb with ⟨a, ha, hba⟩
        rw [Quotient.sound hba]
        exact (mem_iff_repList ρ₁ _).mpr ⟨a, ha, rfl⟩

lemma bind_inj_same {b : Binder} {x : Var} {ρ₁ ρ₂ : Finset Term} {A₁ A₂ B₁ B₂ : Term} :
    bind b x ρ₁ A₁ B₁ = bind b x ρ₂ A₂ B₂ ↔ ρ₁ = ρ₂ ∧ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    obtain ⟨_, _, hρ, hA⟩ := bind_inj_head h
    refine ⟨hρ, hA, ?_⟩
    induction A₁ using Quotient.inductionOn with | h rA₁ =>
    induction A₂ using Quotient.inductionOn with | h rA₂ =>
    induction B₁ using Quotient.inductionOn with | h rB₁ =>
    induction B₂ using Quotient.inductionOn with | h rB₂ =>
      dsimp only [bind] at h
      rw [Quotient.lift₂_mk, Quotient.lift₂_mk] at h
      have he := Quotient.exact h
      change AlphaEq (.bind b x (repList ρ₁) rA₁ rB₁)
        (.bind b x (repList ρ₂) rA₂ rB₂) at he
      cases he with
      | bind L _ _ _ _ hB =>
        obtain ⟨z, hz⟩ := exists_fresh_nat L
        have h1 := AlphaEq.swapVar_congr x (Var.mk x.sort z) (hB z hz)
        simp only [RawTerm.swapVar_involutive] at h1
        exact Quotient.sound h1
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma bind_inj_of_fresh {b₁ b₂ : Binder} {x₁ x₂ z : Var}
    {ρ₁ ρ₂ : Finset Term} {A₁ A₂ B₁ B₂ : Term}
    (h : bind b₁ x₁ ρ₁ A₁ B₁ = bind b₂ x₂ ρ₂ A₂ B₂)
    (hzs : z.sort = x₁.sort)
    (hz₁ : z = x₁ ∨ z ∉ B₁.freeVars) (hz₂ : z = x₂ ∨ z ∉ B₂.freeVars) :
    swapVar x₁ z B₁ = swapVar x₂ z B₂ := by
  obtain ⟨rfl, hxs, _, _⟩ := bind_inj_head h
  rw [bind_alpha b₁ x₁ z hzs ρ₁ A₁ B₁ hz₁,
    bind_alpha b₁ x₂ z (hzs.trans hxs) ρ₂ A₂ B₂ hz₂] at h
  exact (bind_inj_same.mp h).2.2

lemma sort_ne_var (s : CubeSort) (v : Var) : sort s ≠ var v := by
  intro h
  rw [sort_mk, var_mk] at h
  have he := Quotient.exact h
  change AlphaEq (.sort s) (.var v) at he
  cases he

lemma sort_ne_bind (s : CubeSort) (b : Binder) (x : Var) (ρ : Finset Term) (A B : Term) :
    sort s ≠ bind b x ρ A B := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    intro h
    dsimp only [bind] at h
    rw [sort_mk, Quotient.lift₂_mk] at h
    have he := Quotient.exact h
    change AlphaEq (.sort s) (.bind b x (repList ρ) rA rB) at he
    cases he

lemma sort_ne_app (s : CubeSort) (A B : Term) : sort s ≠ app A B := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    intro h
    rw [sort_mk, app_mk] at h
    have he := Quotient.exact h
    change AlphaEq (.sort s) (.app rA rB) at he
    cases he

lemma var_ne_bind (v : Var) (b : Binder) (x : Var) (ρ : Finset Term) (A B : Term) :
    var v ≠ bind b x ρ A B := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    intro h
    dsimp only [bind] at h
    rw [var_mk, Quotient.lift₂_mk] at h
    have he := Quotient.exact h
    change AlphaEq (.var v) (.bind b x (repList ρ) rA rB) at he
    cases he

lemma var_ne_app (v : Var) (A B : Term) : var v ≠ app A B := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    intro h
    rw [var_mk, app_mk] at h
    have he := Quotient.exact h
    change AlphaEq (.var v) (.app rA rB) at he
    cases he

lemma bind_ne_app (b : Binder) (x : Var) (ρ : Finset Term) (A B C D : Term) :
    bind b x ρ A B ≠ app C D := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
  induction C using Quotient.inductionOn with | h rC =>
  induction D using Quotient.inductionOn with | h rD =>
    intro h
    dsimp only [bind] at h
    rw [Quotient.lift₂_mk, app_mk] at h
    have he := Quotient.exact h
    change AlphaEq (.bind b x (repList ρ) rA rB) (.app rC rD) at he
    cases he

/-- Fresh-binder strong induction on `Term` avoiding any finite set `L : Finset Var`. -/
@[elab_as_elim]
theorem recOn_fresh (L : Finset Var) {motive : Term → Prop}
    (hsort : ∀ s, motive (sort s))
    (hvar : ∀ v, motive (var v))
    (hbind : ∀ b x ρ A B, x ∉ L → (∀ a ∈ ρ, motive a) → motive A → motive B →
      motive (bind b x ρ A B))
    (happ : ∀ A B, motive A → motive B → motive (app A B))
    (t : Term) : motive t := by
  have aux : ∀ n (r : RawTerm), r.size ≤ n → motive (Quotient.mk AlphaEq.setoid r) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro r hsz
      cases r with
      | sort s => exact hsort s
      | var v => exact hvar v
      | app rA rB =>
        simp only [RawTerm.size_app] at hsz
        rw [← app_mk]
        exact happ _ _ (ih rA.size (by omega) rA (Nat.le_refl _))
          (ih rB.size (by omega) rB (Nat.le_refl _))
      | bind b x l rA rB =>
        simp only [RawTerm.size_bind] at hsz
        classical
        let avoid : Finset Var := L ∪ rB.freeVars.toFinset
        let z := freshVar x.sort avoid
        have hzL : z ∉ L := fun hm ↦ freshVar_not_mem x.sort avoid (Finset.mem_union_left _ hm)
        have hzrB : z ∉ rB.freeVars := fun hm ↦
          freshVar_not_mem x.sort avoid (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
        have hsw := AlphaEq.bind_swap b x z (sort_freshVar x.sort avoid) l rA rB (Or.inr hzrB)
        rw [Quotient.sound hsw]
        let mkT : RawTerm → Term := Quotient.mk AlphaEq.setoid
        let ρ : Finset Term := l.toFinset.image mkT
        have hlρ : ∀ t, t ∈ ρ ↔ ∃ a ∈ l, Quotient.mk AlphaEq.setoid a = t := by
          intro t
          simp only [ρ, Finset.mem_image, List.mem_toFinset, mkT]
        rw [← bind_mk b z hlρ rA (RawTerm.swapVar x z rB)]
        refine hbind b z ρ _ _ hzL (fun a ha ↦ ?_)
          (ih rA.size (by omega) rA (Nat.le_refl _))
          (ih (RawTerm.swapVar x z rB).size (by simp; omega) _ (Nat.le_refl _))
        rcases (hlρ a).mp ha with ⟨ra, hram, rfl⟩
        have hlt : ra.size < n :=
          lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem hram) (by omega)
        exact ih ra.size hlt ra (Nat.le_refl _)
  induction t using Quotient.inductionOn with
  | h r => exact aux r.size r (Nat.le_refl _)

/-- Standard strong structural induction on `Term`. -/
@[elab_as_elim]
theorem recOn_strong {motive : Term → Prop}
    (hsort : ∀ s, motive (sort s))
    (hvar : ∀ v, motive (var v))
    (hbind : ∀ b x ρ A B, (∀ a ∈ ρ, motive a) → motive A → motive B → motive (bind b x ρ A B))
    (happ : ∀ A B, motive A → motive B → motive (app A B))
    (t : Term) : motive t :=
  recOn_fresh ∅ hsort hvar (fun b x ρ A B _ hρ hA hB ↦ hbind b x ρ A B hρ hA hB) happ t

end Term

end

end Papers.arxiv_2405_00440
