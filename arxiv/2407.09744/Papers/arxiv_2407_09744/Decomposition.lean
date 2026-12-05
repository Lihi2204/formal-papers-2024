module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Kuldeep S Meel, "On Lower
   Bounding Minimal Model Count", arXiv:2407.09744, https://arxiv.org/abs/2407.09744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09744.MinimalModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Formula Decomposition and the `Proj-Enum` Algorithm

This module formalizes disjoint-component decomposition of CNF formulas, the projected minimal
model product formula, and Algorithm 1 (`Proj-Enum`) from Kabir and Meel, *On Lower Bounding
Minimal Model Count* (`arXiv:2407.09744`), Section 3.1 (`main.tex:330-432`) and Appendix B
(`main.tex:770-793`).

## Main definitions

* `Papers.arxiv_2407_09744.IsDecomposition`: a decomposition of a CNF formula `F` into pairwise
  variable-disjoint components `F₁, …, Fₖ` covering `Var(F)` (`main.tex:386`).
* `Papers.arxiv_2407_09744.cnfComponents`: computable decomposition of any CNF formula into
  pairwise variable-disjoint connected clause components (`Components(F)`, `main.tex:405`).
* `Papers.arxiv_2407_09744.IsCut`: a variable subset `C ⊆ Var(F)` whose partial assignments
  decompose `F` into disjoint components (`main.tex:344-345`).
* `Papers.arxiv_2407_09744.projEnumWithPicker`, `Papers.arxiv_2407_09744.projEnum`:
  Algorithm 1 (`Proj-Enum(F, C)`, `main.tex:410-424`), including an optional per-component
  enumeration threshold (`main.tex:429`).

## Main results

* `Papers.arxiv_2407_09744.card_minModels_eq_prod_proj`: **Lemma 2** (`theorem:decomposition`,
  `main.tex:384-389`), `|MinModels(F)| = ∏ᵢ |MinModels(F)_{↓ Vᵢ}|`.
* `Papers.arxiv_2407_09744.minModels_eq_biUnion_condProj`: **Lemma 4**
  (`lemma:proof_of_enumproj`, `main.tex:783-787`),
  `MinModels(F) = ⋃_{τ ∈ 2^C} ProjMinModels(F, τ, Var(F))`.
* `Papers.arxiv_2407_09744.card_condMinModels_eq_prod_components`: exact component-product
  formula for `|ProjMinModels(F, τ, Var(F))|` via justified unit propagation `F|_{τ★}`.
* `Papers.arxiv_2407_09744.projEnum_eq_card_minModels`: exact correctness of `Proj-Enum`
  without thresholding (`projEnum F C none = |MinModels(F)|`).
* `Papers.arxiv_2407_09744.projEnum_le_card_minModels`: lower-bound soundness of `Proj-Enum`
  under any optional enumeration threshold (`projEnum F C threshold ≤ |MinModels(F)|`).
-/

public section

namespace Papers.arxiv_2407_09744

open Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-! ### Disjoint-Component Decompositions and Lemma 2 (`theorem:decomposition`) -/

/-- A CNF formula `F` is decomposed into pairwise variable-disjoint components `comps : Fin k →
CNF V` when `F` is semantically equivalent to the conjunction of the components, their variable
sets are pairwise disjoint, and their union equals `Var(F)` (`main.tex:386`). -/
structure IsDecomposition (F : CNF V) {k : ℕ} (comps : Fin k → CNF V) : Prop where
  /-- `F` holds under an assignment iff every component does. -/
  eval_iff : ∀ σ : V → Bool, F.eval σ = true ↔ ∀ i : Fin k, (comps i).eval σ = true
  /-- Distinct components share no variables. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (comps i).vars.toFinset (comps j).vars.toFinset
  /-- The component variables cover `Var(F)`. -/
  vars_eq_biUnion : F.vars.toFinset = Finset.univ.biUnion fun i ↦ (comps i).vars.toFinset

/-- Glue component assignments `f i` on pairwise disjoint variable sets into a total assignment
on `V` (defaulting to `false` outside all components). -/
def glueDecomp {k : ℕ} (comps : Fin k → CNF V)
    (f : ∀ i : Fin k, (comps i).vars.toFinset → Bool) (v : V) : Bool :=
  (List.finRange k).any fun i ↦
    if h : v ∈ (comps i).vars.toFinset then f i ⟨v, h⟩ else false

/-- On a variable belonging to component `j`, `glueDecomp` recovers `f j` whenever the components
are pairwise variable-disjoint. -/
theorem glueDecomp_of_mem {k : ℕ} {comps : Fin k → CNF V}
    (hdisj : Pairwise fun i j ↦ Disjoint (comps i).vars.toFinset (comps j).vars.toFinset)
    (f : ∀ i : Fin k, (comps i).vars.toFinset → Bool) {j : Fin k} {v : V}
    (hv : v ∈ (comps j).vars.toFinset) :
    glueDecomp comps f v = f j ⟨v, hv⟩ := by
  unfold glueDecomp
  cases hval : f j ⟨v, hv⟩
  · rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    obtain ⟨i, -, hi⟩ := htrue
    by_cases hij : i = j
    · subst hij
      simp [hv, hval] at hi
    · have hnot : v ∉ (comps i).vars.toFinset :=
        Finset.disjoint_right.mp (hdisj hij) hv
      simp [hnot] at hi
  · rw [List.any_eq_true]
    exact ⟨j, List.mem_finRange j, by simp [hv, hval]⟩

/-- Gluing component assignments agrees with `F.extendAssignment` on `F.vars.toFinset`. -/
private theorem extendAssignment_glueDecomp {F : CNF V} {k : ℕ} {comps : Fin k → CNF V}
    (hD : IsDecomposition F comps)
    (f : ∀ i : Fin k, (comps i).vars.toFinset → Bool) :
    F.extendAssignment (fun v : F.vars.toFinset ↦ glueDecomp comps f v.1) =
      glueDecomp comps f := by
  funext v
  by_cases hv : v ∈ F.vars.toFinset
  · simp [CNF.extendAssignment, hv]
  · simp only [CNF.extendAssignment, hv, ↓reduceDIte]
    symm
    rw [glueDecomp, Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    obtain ⟨i, -, hi⟩ := htrue
    by_cases hvi : v ∈ (comps i).vars.toFinset
    · exact hv (hD.vars_eq_biUnion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩)
    · simp [hvi] at hi

/-- A glued assignment satisfies `F` iff each component assignment satisfies its component. -/
private theorem isModel_glueDecomp_iff {F : CNF V} {k : ℕ} {comps : Fin k → CNF V}
    (hD : IsDecomposition F comps)
    (f : ∀ i : Fin k, (comps i).vars.toFinset → Bool) :
    IsModel F (fun v : F.vars.toFinset ↦ glueDecomp comps f v.1) ↔
      ∀ i : Fin k, IsModel (comps i) (f i) := by
  rw [isModel_iff, extendAssignment_glueDecomp hD, hD.eval_iff]
  refine forall_congr' fun i ↦ ?_
  rw [isModel_iff]
  have hcongr : (comps i).eval (glueDecomp comps f) =
      (comps i).eval ((comps i).extendAssignment (f i)) :=
    CNF.eval_congr fun v hv ↦ by
      have hv' : v ∈ (comps i).vars.toFinset := List.mem_toFinset.mpr hv
      rw [glueDecomp_of_mem hD.pairwise_disjoint f hv', CNF.extendAssignment_of_mem _ hv]
  rw [hcongr]

/-- Gluing the component projections of `σ` reconstructs `σ`. -/
private theorem glueDecomp_project {F : CNF V} {k : ℕ} {comps : Fin k → CNF V}
    (hD : IsDecomposition F comps) (σ : F.vars.toFinset → Bool) :
    (fun v : F.vars.toFinset ↦
      glueDecomp comps (fun i ↦ projectAssignment F (comps i).vars.toFinset σ) v.1) = σ := by
  funext ⟨v, hv⟩
  have hvU : v ∈ Finset.univ.biUnion fun i ↦ (comps i).vars.toFinset := hD.vars_eq_biUnion ▸ hv
  obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hvU
  rw [glueDecomp_of_mem hD.pairwise_disjoint _ hvi, projectAssignment_of_mem_vars σ hvi hv]

/-- `glueDecomp` preserves pointwise order. -/
private theorem glueDecomp_mono {k : ℕ} {comps : Fin k → CNF V}
    (hdisj : Pairwise fun i j ↦ Disjoint (comps i).vars.toFinset (comps j).vars.toFinset)
    {f₁ f₂ : ∀ i : Fin k, (comps i).vars.toFinset → Bool} (hle : f₁ ≤ f₂) (v : V) :
    glueDecomp comps f₁ v ≤ glueDecomp comps f₂ v := by
  by_cases hex : ∃ i : Fin k, v ∈ (comps i).vars.toFinset
  · obtain ⟨i, hvi⟩ := hex
    rw [glueDecomp_of_mem hdisj f₁ hvi, glueDecomp_of_mem hdisj f₂ hvi]
    exact hle i ⟨v, hvi⟩
  · push Not at hex
    have hfalse : glueDecomp comps f₁ v = false := by
      rw [glueDecomp, Bool.eq_false_iff]
      intro htrue
      rw [List.any_eq_true] at htrue
      obtain ⟨i, -, hi⟩ := htrue
      simp [hex i] at hi
    rw [hfalse]
    exact Bool.false_le _

/-- Under a disjoint-component decomposition, an assignment is a minimal model of `F` iff its
projection to each component is a minimal model of that component. -/
theorem mem_minModels_iff_forall_comp {F : CNF V} {k : ℕ} {comps : Fin k → CNF V}
    (hD : IsDecomposition F comps) {σ : F.vars.toFinset → Bool} :
    σ ∈ minModels F ↔
      ∀ i : Fin k, projectAssignment F (comps i).vars.toFinset σ ∈ minModels (comps i) := by
  constructor
  · intro hσ i
    have hσMod : IsModel F σ := isModel_of_mem_minModels hσ
    have hiMod : IsModel (comps i) (projectAssignment F (comps i).vars.toFinset σ) := by
      have := (isModel_glueDecomp_iff hD
        (fun j ↦ projectAssignment F (comps j).vars.toFinset σ)).mp
        (by rwa [glueDecomp_project hD])
      exact this i
    refine mem_minModels_iff.mpr ⟨hiMod, fun μi hμi hle ↦ ?_⟩
    let f : ∀ j : Fin k, (comps j).vars.toFinset → Bool :=
      fun j ↦ if hij : j = i then hij ▸ μi else projectAssignment F (comps j).vars.toFinset σ
    have hfMod : ∀ j : Fin k, IsModel (comps j) (f j) := by
      intro j
      by_cases hij : j = i
      · subst hij
        simpa [f] using hμi
      · simp only [f, hij, ↓reduceDIte]
        have := (isModel_glueDecomp_iff hD
          (fun j ↦ projectAssignment F (comps j).vars.toFinset σ)).mp
          (by rwa [glueDecomp_project hD])
        exact this j
    have hfLe : f ≤ fun j ↦ projectAssignment F (comps j).vars.toFinset σ := by
      intro j
      by_cases hij : j = i
      · subst hij
        simpa [f] using hle
      · simp [f, hij]
    let μ : F.vars.toFinset → Bool := fun v ↦ glueDecomp comps f v.1
    have hμMod : IsModel F μ := (isModel_glueDecomp_iff hD f).mpr hfMod
    have hμLe : μ ≤ σ := by
      intro v
      have h1 := glueDecomp_mono hD.pairwise_disjoint hfLe v.1
      have h2 := congrFun (glueDecomp_project hD σ) v
      exact h2 ▸ h1
    have hμEq : μ = σ := eq_of_mem_minModels_of_le hσ hμMod hμLe
    funext ⟨v, hv⟩
    have hvF : v ∈ F.vars.toFinset :=
      hD.vars_eq_biUnion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
    have hval := congrFun hμEq ⟨v, hvF⟩
    change glueDecomp comps f v = σ ⟨v, hvF⟩ at hval
    rw [glueDecomp_of_mem hD.pairwise_disjoint f hv] at hval
    simpa [f, projectAssignment_of_mem_vars σ hv hvF] using hval
  · intro hall
    have hσMod : IsModel F σ := by
      rw [← glueDecomp_project hD σ]
      exact (isModel_glueDecomp_iff hD _).mpr fun i ↦ isModel_of_mem_minModels (hall i)
    refine mem_minModels_iff.mpr ⟨hσMod, fun μ hμ hle ↦ ?_⟩
    have hμComp : ∀ i : Fin k, IsModel (comps i) (projectAssignment F (comps i).vars.toFinset μ) :=
      (isModel_glueDecomp_iff hD _).mp (by rwa [glueDecomp_project hD])
    have hprojEq : ∀ i : Fin k,
        projectAssignment F (comps i).vars.toFinset μ =
          projectAssignment F (comps i).vars.toFinset σ := by
      intro i
      refine eq_of_mem_minModels_of_le (hall i) (hμComp i) fun ⟨v, hv⟩ ↦ ?_
      have hvF : v ∈ F.vars.toFinset :=
        hD.vars_eq_biUnion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
      rw [projectAssignment_of_mem_vars μ hv hvF, projectAssignment_of_mem_vars σ hv hvF]
      exact hle ⟨v, hvF⟩
    rw [← glueDecomp_project hD μ, ← glueDecomp_project hD σ]
    funext v
    congr 1
    funext i
    exact hprojEq i

/-- Explicit bijection between `MinModels(F)` and the Cartesian product of component minimal
models `∏ᵢ MinModels(Fᵢ)`. -/
def minModelsDecompEquiv {F : CNF V} {k : ℕ} {comps : Fin k → CNF V}
    (hD : IsDecomposition F comps) :
    {σ : F.vars.toFinset → Bool // σ ∈ minModels F} ≃
    ∀ i : Fin k, {σi : (comps i).vars.toFinset → Bool // σi ∈ minModels (comps i)} where
  toFun σ i := ⟨projectAssignment F (comps i).vars.toFinset σ.1,
    (mem_minModels_iff_forall_comp hD).mp σ.2 i⟩
  invFun f := ⟨fun v ↦ glueDecomp comps (fun i ↦ (f i).1) v.1, by
    rw [mem_minModels_iff_forall_comp hD]
    intro i
    have hproj : projectAssignment F (comps i).vars.toFinset
        (fun v ↦ glueDecomp comps (fun j ↦ (f j).1) v.1) = (f i).1 := by
      funext ⟨v, hv⟩
      have hvF : v ∈ F.vars.toFinset :=
        hD.vars_eq_biUnion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
      rw [projectAssignment_of_mem_vars _ hv hvF, glueDecomp_of_mem hD.pairwise_disjoint _ hv]
    rw [hproj]
    exact (f i).2⟩
  left_inv σ := Subtype.ext (glueDecomp_project hD σ.1)
  right_inv f := by
    funext i
    apply Subtype.ext
    funext ⟨v, hv⟩
    have hvF : v ∈ F.vars.toFinset :=
      hD.vars_eq_biUnion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
    dsimp only
    rw [projectAssignment_of_mem_vars _ hv hvF, glueDecomp_of_mem hD.pairwise_disjoint _ hv]

/-- When `F` has at least one minimal model, its projected minimal models onto component `i`
coincide with `minModels (comps i)`. -/
theorem projMinModels_eq_minModels_comp {F : CNF V} {k : ℕ} {comps : Fin k → CNF V}
    (hD : IsDecomposition F comps) (hnon : (minModels F).Nonempty) (i : Fin k) :
    projMinModels F (comps i).vars.toFinset = minModels (comps i) := by
  obtain ⟨σ₀, hσ₀⟩ := hnon
  ext σi
  rw [mem_projMinModels_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact (mem_minModels_iff_forall_comp hD).mp hσ i
  · intro hσi
    let f : ∀ j : Fin k, {μj : (comps j).vars.toFinset → Bool // μj ∈ minModels (comps j)} :=
      fun j ↦ if hij : j = i then ⟨hij ▸ σi, by subst hij; exact hσi⟩
        else ⟨projectAssignment F (comps j).vars.toFinset σ₀,
          (mem_minModels_iff_forall_comp hD).mp hσ₀ j⟩
    refine ⟨((minModelsDecompEquiv hD).symm f).1, ((minModelsDecompEquiv hD).symm f).2, ?_⟩
    have h := congrFun ((minModelsDecompEquiv hD).right_inv f) i
    simpa [minModelsDecompEquiv, f] using congrArg Subtype.val h

/-- **Lemma 2** (`theorem:decomposition`, `main.tex:384-389`, proof `main.tex:771-781`):
if `F` decomposes into pairwise variable-disjoint components `F₁, …, Fₖ` covering `Var(F)`,
then `|MinModels(F)| = ∏ᵢ |MinModels(F)_{↓ Vᵢ}|`. -/
theorem card_minModels_eq_prod_proj {F : CNF V} {k : ℕ} {comps : Fin k → CNF V}
    (hD : IsDecomposition F comps) :
    (minModels F).card = ∏ i : Fin k, (projMinModels F (comps i).vars.toFinset).card := by
  by_cases hnon : (minModels F).Nonempty
  · have hcard : (minModels F).card = ∏ i : Fin k, (minModels (comps i)).card := by
      have heq := Fintype.card_congr (minModelsDecompEquiv hD)
      simpa only [Fintype.card_coe, Fintype.card_pi] using heq
    rw [hcard]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [projMinModels_eq_minModels_comp hD hnon i]
  · rw [Finset.not_nonempty_iff_eq_empty] at hnon
    cases k with
    | zero =>
      exfalso
      have hsat : F.Satisfiable := ⟨fun _ ↦ false, (hD.eval_iff _).mpr fun i ↦ Fin.elim0 i⟩
      have hne := minModels_nonempty_iff_satisfiable.mpr hsat
      rw [hnon] at hne
      exact Finset.not_nonempty_empty hne
    | succ m =>
      have hproj : projMinModels F (comps 0).vars.toFinset = ∅ :=
        projMinModels_eq_empty_of_minModels_eq_empty hnon
      rw [hnon, Finset.card_empty]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (by simp [hproj])

/-! ### Computable Connected-Component Decomposition `cnfComponents` -/

/-- Insert a single clause `c` into a list of pairwise variable-disjoint CNF components,
merging all existing components that share a variable with `c`. -/
def addClauseToComponents (comps : List (CNF V)) (c : Clause V) : List (CNF V) :=
  let touches : CNF V → Bool :=
    fun g ↦ g.vars.any fun v ↦ c.any fun l ↦ decide (l.1 = v)
  let touching := comps.filter touches
  let apart := comps.filter fun g ↦ !touches g
  (c :: touching.flatten) :: apart

/-- Decompose a CNF formula `F` into pairwise variable-disjoint components (`Components(F)`,
`main.tex:405`). -/
def cnfComponents (F : CNF V) : List (CNF V) :=
  F.foldl addClauseToComponents []

/-- Two clauses with disjoint variable sets yield exactly two components in `cnfComponents`. -/
theorem cnfComponents_length_two_of_disjoint {c₁ c₂ : Clause V}
    (hdisj : ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.1 ≠ l₂.1) :
    (cnfComponents [c₁, c₂]).length = 2 := by
  unfold cnfComponents addClauseToComponents
  simp only [List.foldl_cons, List.foldl_nil, List.filter_nil, List.flatten_nil, List.filter_cons]
  have hnot : (CNF.vars [c₁]).any (fun v ↦ c₂.any fun l ↦ decide (l.1 = v)) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [List.any_eq_true] at htrue
    obtain ⟨v, hv, h2⟩ := htrue
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
    rw [List.mem_singleton] at hc
    subst hc
    obtain ⟨l₂, hl₂, hl₂eq⟩ := List.any_eq_true.mp h2
    exact hdisj (v, b) hb l₂ hl₂ (of_decide_eq_true hl₂eq).symm
  simp [hnot]

private theorem addClause_mem_clause_iff (comps : List (CNF V)) (c c' : Clause V) :
    (∃ g ∈ addClauseToComponents comps c, c' ∈ g) ↔ c' = c ∨ ∃ g ∈ comps, c' ∈ g := by
  simp only [addClauseToComponents, List.mem_cons, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨g, rfl | ⟨hg, _⟩, hc'⟩
    · rcases List.mem_cons.mp hc' with rfl | hflat
      · exact Or.inl rfl
      · obtain ⟨g', hg', hc'g⟩ := List.mem_flatten.mp hflat
        exact Or.inr ⟨g', (List.mem_filter.mp hg').1, hc'g⟩
    · exact Or.inr ⟨g, hg, hc'⟩
  · rintro (rfl | ⟨g, hg, hc'⟩)
    · exact ⟨_, Or.inl rfl, List.mem_cons_self⟩
    · cases ht : (g.vars.any fun v ↦ c.any fun l ↦ decide (l.1 = v))
      · exact ⟨g, Or.inr ⟨hg, ht⟩, hc'⟩
      · exact ⟨_, Or.inl rfl, List.mem_cons_of_mem _
          (List.mem_flatten.mpr ⟨g, List.mem_filter.mpr ⟨hg, ht⟩, hc'⟩)⟩

private theorem addClause_pairwise_disjoint {comps : List (CNF V)}
    (hdisj : comps.Pairwise fun g₁ g₂ ↦ Disjoint g₁.vars.toFinset g₂.vars.toFinset)
    (c : Clause V) :
    (addClauseToComponents comps c).Pairwise
      fun g₁ g₂ ↦ Disjoint g₁.vars.toFinset g₂.vars.toFinset := by
  dsimp only [addClauseToComponents]
  set touches : CNF V → Bool := fun g ↦ g.vars.any fun v ↦ c.any fun l ↦ decide (l.1 = v)
  rw [List.pairwise_cons]
  refine ⟨fun g₂ hg₂ ↦ ?_, hdisj.filter _⟩
  obtain ⟨hg₂Mem, hg₂No⟩ := List.mem_filter.mp hg₂
  rw [Bool.not_eq_true'] at hg₂No
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hv1' := List.mem_toFinset.mp hv1
  have hv2' := List.mem_toFinset.mp hv2
  obtain ⟨cl, hcl, b, hb⟩ := CNF.mem_vars.mp hv1'
  rcases List.mem_cons.mp hcl with rfl | hflat
  · have htouch : touches g₂ = true := by
      rw [List.any_eq_true]
      exact ⟨v, hv2', List.any_eq_true.mpr ⟨(v, b), hb, decide_eq_true rfl⟩⟩
    exact Bool.false_ne_true (hg₂No.symm.trans htouch)
  · obtain ⟨g₁, hg₁, hclg₁⟩ := List.mem_flatten.mp hflat
    obtain ⟨hg₁Mem, hg₁Yes⟩ := List.mem_filter.mp hg₁
    have hv1g₁ : v ∈ (CNF.vars g₁).toFinset :=
      List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨cl, hclg₁, b, hb⟩)
    have hne : g₁ ≠ g₂ := fun heq ↦ by
      rw [heq] at hg₁Yes
      exact Bool.false_ne_true (hg₂No.symm.trans hg₁Yes)
    have hdisj12 : Disjoint (CNF.vars g₁).toFinset g₂.vars.toFinset := by
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hg₁Mem
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hg₂Mem
      have hneIdx : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
      have hpw := List.pairwise_iff_getElem.mp hdisj
      rcases Nat.lt_or_gt_of_ne hneIdx with hlt | hgt
      · exact hpw i₁ i₂ hi₁ hi₂ hlt
      · exact (hpw i₂ i₁ hi₂ hi₁ hgt).symm
    exact Finset.disjoint_left.mp hdisj12 hv1g₁ hv2

/-- Every clause of `F` belongs to some component in `cnfComponents F` and vice versa. -/
theorem mem_clause_cnfComponents_iff (F : CNF V) (c : Clause V) :
    (∃ g ∈ cnfComponents F, c ∈ g) ↔ c ∈ F := by
  suffices ∀ (acc : List (CNF V)) (G : CNF V),
      (∃ g ∈ G.foldl addClauseToComponents acc, c ∈ g) ↔
        c ∈ G ∨ ∃ g ∈ acc, c ∈ g by
    simpa [cnfComponents] using this [] F
  intro acc G
  induction G generalizing acc with
  | nil => simp
  | cons cl cls ih =>
    rw [List.foldl_cons, ih, addClause_mem_clause_iff, List.mem_cons]
    tauto

/-- The components produced by `cnfComponents F` are pairwise variable-disjoint. -/
theorem pairwise_disjoint_cnfComponents (F : CNF V) :
    (cnfComponents F).Pairwise fun g₁ g₂ ↦ Disjoint g₁.vars.toFinset g₂.vars.toFinset := by
  suffices ∀ (acc : List (CNF V)) (G : CNF V),
      (acc.Pairwise fun g₁ g₂ ↦ Disjoint g₁.vars.toFinset g₂.vars.toFinset) →
      (G.foldl addClauseToComponents acc).Pairwise
        fun g₁ g₂ ↦ Disjoint g₁.vars.toFinset g₂.vars.toFinset from
    this [] F List.Pairwise.nil
  intro acc G hacc
  induction G generalizing acc with
  | nil => exact hacc
  | cons cl cls ih => exact ih _ (addClause_pairwise_disjoint hacc cl)

/-- `cnfComponents F` forms a valid `IsDecomposition` of `F`. -/
theorem isDecomposition_cnfComponents (F : CNF V) :
    IsDecomposition F (fun i : Fin (cnfComponents F).length ↦ (cnfComponents F)[i]) where
  eval_iff σ := by
    simp only [CNF.eval_eq_true_iff]
    constructor
    · intro h i c hc
      exact h c ((mem_clause_cnfComponents_iff F c).mp ⟨_, List.getElem_mem i.2, hc⟩)
    · intro h c hc
      obtain ⟨g, hg, hcg⟩ := (mem_clause_cnfComponents_iff F c).mpr hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
      exact h ⟨i, hi⟩ c hcg
  pairwise_disjoint := by
    intro i j hij
    have hpw := List.pairwise_iff_getElem.mp (pairwise_disjoint_cnfComponents F)
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hpw i.1 j.1 i.2 j.2 hlt
    · exact (hpw j.1 i.1 j.2 i.2 hgt).symm
  vars_eq_biUnion := by
    ext v
    simp only [List.mem_toFinset, CNF.mem_vars, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, b, hb⟩
      obtain ⟨g, hg, hcg⟩ := (mem_clause_cnfComponents_iff F c).mpr hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
      exact ⟨⟨i, hi⟩, c, hcg, b, hb⟩
    · rintro ⟨i, c, hc, b, hb⟩
      exact ⟨c, (mem_clause_cnfComponents_iff F c).mp ⟨_, List.getElem_mem i.2, hc⟩, b, hb⟩

/-- A variable subset `C ⊆ Var(F)` is a cut of `F` when every total assignment `τ` on `C`
causes `F|_{τ}` to decompose into pairwise variable-disjoint components (trivially satisfied
for all `C ⊆ Var(F)` by `cnfComponents`, and nontrivially yielding multiple components when
`2 ≤ (cnfComponents (unitPropBy F _)).length`, `main.tex:344-345`). -/
def IsCut (F : CNF V) (C : Finset V) : Prop :=
  C ⊆ F.vars.toFinset ∧
    ∀ τ : C → Bool,
      let ρ : V → Option Bool := fun v ↦ if h : v ∈ C then some (τ ⟨v, h⟩) else none
      IsDecomposition (unitPropBy F ρ)
        (fun i : Fin (cnfComponents (unitPropBy F ρ)).length ↦
          (cnfComponents (unitPropBy F ρ))[i])

/-- Every subset of `Var(F)` satisfies `IsCut`. -/
theorem isCut_of_subset {F : CNF V} {C : Finset V} (hC : C ⊆ F.vars.toFinset) :
    IsCut F C :=
  ⟨hC, fun _ ↦ isDecomposition_cnfComponents _⟩

/-! ### Lemma 4 (`lemma:proof_of_enumproj`) and Component Product for Conditioned Projections -/

/-- **Lemma 4** (`lemma:proof_of_enumproj`, `main.tex:783-787`): for any CNF formula `F` and
variable set `C`, `MinModels(F) = ⋃_{τ ∈ 2^C} ProjMinModels(F, τ, Var(F))`. -/
theorem minModels_eq_biUnion_condProj (F : CNF V) (C : Finset V) :
    minModels F =
      Finset.univ.biUnion (fun τ : C → Bool ↦ condProjMinModels F C τ F.vars.toFinset) := by
  ext σ
  simp only [condProjMinModels_vars, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_condMinModels_iff]
  exact ⟨fun hσ ↦ ⟨projectAssignment F C σ, hσ, rfl⟩, fun ⟨_, hσ, _⟩ ↦ hσ⟩

/-- The conditioned minimal-model sets `condMinModels F C τ` are pairwise disjoint as `τ`
ranges over `C → Bool`. -/
theorem pairwiseDisjoint_condMinModels (F : CNF V) (C : Finset V) :
    Set.PairwiseDisjoint (Finset.univ : Finset (C → Bool)) (fun τ ↦ condMinModels F C τ) := by
  intro τ₁ _ τ₂ _ hne
  change Disjoint (condMinModels F C τ₁) (condMinModels F C τ₂)
  rw [Finset.disjoint_left]
  intro σ h1 h2
  rw [mem_condMinModels_iff] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

/-- Summing `|ProjMinModels(F, τ, Var(F))|` over all `τ ∈ 2^C` yields `|MinModels(F)|`. -/
theorem card_minModels_eq_sum_condProj (F : CNF V) (C : Finset V) :
    (minModels F).card = ∑ τ : C → Bool, (condProjMinModels F C τ F.vars.toFinset).card := by
  conv_lhs => rw [minModels_eq_biUnion_condProj F C]
  simp only [condProjMinModels_vars]
  exact Finset.card_biUnion (pairwiseDisjoint_condMinModels F C)

/-- Summing `|ProjMinModels(F, τ, Var(F))|` over only the realized cut projections
`τ ∈ MinModels(F)_{↓ C}` yields `|MinModels(F)|`. -/
theorem card_minModels_eq_sum_projMinModels (F : CNF V) (C : Finset V) :
    (minModels F).card =
      ∑ τ ∈ projMinModels F C, (condMinModels F C τ).card := by
  rw [card_minModels_eq_sum_condProj F C]
  simp only [condProjMinModels_vars]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot ↦ ?_
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_condMinModels_iff] at hσ
  exact hnot (mem_projMinModels_iff.mpr ⟨σ, hσ.1, hσ.2⟩)

/-- **Conditioned component-product formula** (core of Algorithm 1 lines 4–5, `main.tex:416-417`):
when `τ : C → Bool` is realized by some minimal model of `F`, and `F' = unitPropBy F τ★`
decomposes into pairwise variable-disjoint components `comps : Fin k → CNF V`, then
`|condMinModels F C τ| = ∏ᵢ |ProjMinModels(F, τ, Var(comps i))|`. -/
theorem card_condMinModels_eq_prod_decomp (F : CNF V) (C : Finset V) (τ : C → Bool)
    (hnon : (condMinModels F C τ).Nonempty)
    {k : ℕ} {comps : Fin k → CNF V}
    (hD : IsDecomposition (unitPropBy F (justifiedAssign C τ)) comps) :
    (condMinModels F C τ).card =
      ∏ i : Fin k, (condProjMinModels F C τ (comps i).vars.toFinset).card := by
  let ρ := justifiedAssign C τ
  have hρ : IsFalseOnly ρ := isFalseOnly_justifiedAssign C τ
  let F' := unitPropBy F ρ
  obtain ⟨σ₀, hσ₀⟩ := hnon
  have hσ₀Min : σ₀ ∈ minModels F := (mem_condMinModels_iff.mp hσ₀).1
  have hσ₀Proj : projectAssignment F C σ₀ = τ := (mem_condMinModels_iff.mp hσ₀).2
  have hσ₀Agrees : AgreesWithPartial ρ (F.extendAssignment σ₀) :=
    agreesWithPartial_justifiedAssign_of_proj_eq hσ₀Proj
  -- Local condition on component `i`: match `τ` on any variable of `C` occurring in `comps i`.
  let LocalCond (i : Fin k) (μi : (comps i).vars.toFinset → Bool) : Prop :=
    μi ∈ minModels (comps i) ∧
      ∀ v : C, ∀ hv : v.1 ∈ (comps i).vars.toFinset, μi ⟨v.1, hv⟩ = τ v
  -- Helper: any minimal model of `F` agreeing with `ρ` equals `σ₀` outside `F'.vars`.
  have hExtOutside : ∀ σ : F.vars.toFinset → Bool,
      σ ∈ minModels F → AgreesWithPartial ρ (F.extendAssignment σ) →
      ∀ v : V, v ∉ F'.vars → F.extendAssignment σ v = F.extendAssignment σ₀ v := by
    intro σ hσ hσAg v hvNot
    have hEq1 := (project_mem_minModels_unitPropBy F hρ hσ hσAg).2
    have hEq0 := (project_mem_minModels_unitPropBy F hρ hσ₀Min hσ₀Agrees).2
    by_cases hvF : v ∈ F.vars.toFinset
    · rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hvF),
        CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hvF), ← hEq1, ← hEq0]
      exact extendFromUnitProp_eq_outside F ρ _ _ hvF hvNot
    · simp [CNF.extendAssignment, hvF]
  -- Explicit bijection between `condMinModels F C τ` and `∀ i, {μi // LocalCond i μi}`.
  let e : {σ : F.vars.toFinset → Bool // σ ∈ condMinModels F C τ} ≃
      ∀ i : Fin k, {μi : (comps i).vars.toFinset → Bool // LocalCond i μi} :=
    { toFun := fun σ i ↦
        have hσMin : σ.1 ∈ minModels F := (mem_condMinModels_iff.mp σ.2).1
        have hσProj : projectAssignment F C σ.1 = τ := (mem_condMinModels_iff.mp σ.2).2
        have hσAg := agreesWithPartial_justifiedAssign_of_proj_eq hσProj
        have hσ' : projectAssignment F F'.vars.toFinset σ.1 ∈ minModels F' :=
          (project_mem_minModels_unitPropBy F hρ hσMin hσAg).1
        have hprojEq : projectAssignment F' (comps i).vars.toFinset
            (projectAssignment F F'.vars.toFinset σ.1) =
            projectAssignment F (comps i).vars.toFinset σ.1 := by
          funext ⟨v, hv⟩
          have hvF' : v ∈ F'.vars.toFinset :=
            hD.vars_eq_biUnion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
          rw [projectAssignment_of_mem_vars _ hv hvF', projectAssignment_apply,
            projectAssignment_apply]
        ⟨projectAssignment F (comps i).vars.toFinset σ.1,
          hprojEq ▸ (mem_minModels_iff_forall_comp hD).mp hσ' i,
          fun v hv ↦ by
            have hvF' : v.1 ∈ F'.vars.toFinset :=
              hD.vars_eq_biUnion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
            have hvF : v.1 ∈ F.vars.toFinset := vars_unitPropBy_subset F ρ hvF'
            have h1 := congrFun hσProj v
            rw [projectAssignment_apply] at h1
            rwa [projectAssignment_of_mem_vars σ.1 hv hvF,
              ← CNF.extendAssignment_of_mem σ.1 (List.mem_toFinset.mp hvF)]⟩
      invFun := fun f ↦
        let σ' := ((minModelsDecompEquiv hD).symm fun i ↦ ⟨(f i).1, (f i).2.1⟩)
        let σ := extendFromUnitProp F ρ σ'.1
        have hσProp := extendFromUnitProp_mem_minModels F hρ σ'.2
        ⟨σ, mem_condMinModels_iff.mpr ⟨hσProp.1, by
          funext v
          rw [projectAssignment_apply]
          by_cases hvF' : v.1 ∈ F'.vars
          · have hvU : v.1 ∈ Finset.univ.biUnion fun i ↦ (comps i).vars.toFinset :=
              hD.vars_eq_biUnion ▸ List.mem_toFinset.mpr hvF'
            obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hvU
            have h1 : F.extendAssignment σ v.1 = σ'.1 ⟨v.1, List.mem_toFinset.mpr hvF'⟩ := by
              rw [← projectAssignment_apply F F'.vars.toFinset σ ⟨v.1, List.mem_toFinset.mpr hvF'⟩]
              exact congrFun (projectAssignment_extendFromUnitProp F ρ σ'.1)
                ⟨v.1, List.mem_toFinset.mpr hvF'⟩
            have h2 : σ'.1 ⟨v.1, List.mem_toFinset.mpr hvF'⟩ = (f i).1 ⟨v.1, hvi⟩ :=
              glueDecomp_of_mem hD.pairwise_disjoint (fun j ↦ (f j).1) hvi
            rw [h1, h2]
            exact (f i).2.2 v hvi
          · rw [hExtOutside σ hσProp.1 hσProp.2 v.1 hvF', ← projectAssignment_apply F C σ₀ v]
            exact congrFun hσ₀Proj v⟩⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext
        have hσMin : σ.1 ∈ minModels F := (mem_condMinModels_iff.mp σ.2).1
        have hσProj : projectAssignment F C σ.1 = τ := (mem_condMinModels_iff.mp σ.2).2
        have hσAg := agreesWithPartial_justifiedAssign_of_proj_eq hσProj
        have hglue : (fun v : F'.vars.toFinset ↦
            glueDecomp comps (fun i ↦ projectAssignment F (comps i).vars.toFinset σ.1) v.1) =
            projectAssignment F F'.vars.toFinset σ.1 := by
          funext ⟨v, hv⟩
          have hvU : v ∈ Finset.univ.biUnion fun i ↦ (comps i).vars.toFinset :=
            hD.vars_eq_biUnion ▸ hv
          obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hvU
          rw [glueDecomp_of_mem hD.pairwise_disjoint _ hvi, projectAssignment_apply,
            projectAssignment_apply]
        change extendFromUnitProp F ρ (fun v ↦
          glueDecomp comps (fun i ↦ projectAssignment F (comps i).vars.toFinset σ.1) v.1) = σ.1
        rw [hglue]
        exact (project_mem_minModels_unitPropBy F hρ hσMin hσAg).2
      right_inv := fun f ↦ by
        funext i
        apply Subtype.ext
        funext ⟨v, hv⟩
        have hvF' : v ∈ F'.vars.toFinset :=
          hD.vars_eq_biUnion ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
        let σ' := ((minModelsDecompEquiv hD).symm fun j ↦ ⟨(f j).1, (f j).2.1⟩)
        let σ := extendFromUnitProp F ρ σ'.1
        change projectAssignment F (comps i).vars.toFinset σ ⟨v, hv⟩ = (f i).1 ⟨v, hv⟩
        rw [projectAssignment_apply]
        have h1 : F.extendAssignment σ v = σ'.1 ⟨v, hvF'⟩ := by
          rw [← projectAssignment_apply F F'.vars.toFinset σ ⟨v, hvF'⟩]
          exact congrFun (projectAssignment_extendFromUnitProp F ρ σ'.1) ⟨v, hvF'⟩
        rw [h1]
        exact glueDecomp_of_mem hD.pairwise_disjoint (fun j ↦ (f j).1) hv }
  -- Now show each factor `{μi // LocalCond i μi}` coincides with `condProjMinModels F C τ Vᵢ`.
  have hfactor : ∀ i : Fin k,
      (Finset.univ.filter (fun μi : (comps i).vars.toFinset → Bool ↦ LocalCond i μi)) =
        condProjMinModels F C τ (comps i).vars.toFinset := by
    intro i
    ext μi
    rw [Finset.mem_filter, mem_condProjMinModels_iff]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hloc
      let f0 := e ⟨σ₀, hσ₀⟩
      let f : ∀ j : Fin k, {μj : (comps j).vars.toFinset → Bool // LocalCond j μj} :=
        fun j ↦ if hij : j = i then ⟨hij ▸ μi, by subst hij; exact hloc⟩ else f0 j
      refine ⟨(e.symm f).1, (e.symm f).2, ?_⟩
      have h := congrFun (e.right_inv f) i
      simpa [e, f] using congrArg Subtype.val h
    · rintro ⟨σ, hσ, rfl⟩
      exact (e ⟨σ, hσ⟩ i).2
  have hcard : (condMinModels F C τ).card =
      ∏ i : Fin k, (Finset.univ.filter
        (fun μi : (comps i).vars.toFinset → Bool ↦ LocalCond i μi)).card := by
    classical
    have he := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_pi] at he
    rw [he]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa only [Fintype.card_coe] using (Fintype.card_subtype (LocalCond i))
  rw [hcard]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hfactor i]

private theorem prod_fin_getElem {α : Type*} (l : List α) (f : α → ℕ) :
    (∏ i : Fin l.length, f l[i]) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, Fin.prod_univ_succ]
    exact congrArg (f a * ·) ih

/-- Specialization of `card_condMinModels_eq_prod_decomp` to `cnfComponents (unitPropBy F τ★)`
(exact product computed in lines 4–5 of Algorithm 1). -/
theorem card_condMinModels_eq_prod_components (F : CNF V) (C : Finset V) (τ : C → Bool)
    (hnon : (condMinModels F C τ).Nonempty) :
    (condMinModels F C τ).card =
      ((cnfComponents (unitPropBy F (justifiedAssign C τ))).map
        fun comp ↦ (condProjMinModels F C τ comp.vars.toFinset).card).prod := by
  have h := card_condMinModels_eq_prod_decomp F C τ hnon
    (isDecomposition_cnfComponents (unitPropBy F (justifiedAssign C τ)))
  exact h.trans (prod_fin_getElem (cnfComponents (unitPropBy F (justifiedAssign C τ)))
    fun comp ↦ (condProjMinModels F C τ comp.vars.toFinset).card)

/-! ### Algorithm 1: `Proj-Enum` (`alg:projected_enumeration`, `main.tex:410-424`) -/

/-- One component-product step of `Proj-Enum` (lines 4–5 of Algorithm 1), with optional
per-component enumeration threshold (`main.tex:429`). -/
def projEnumStepCount (F : CNF V) (C : Finset V) (τ : C → Bool) (threshold : Option ℕ) : ℕ :=
  ((cnfComponents (unitPropBy F (justifiedAssign C τ))).map fun comp ↦
    let c := (condProjMinModels F C τ comp.vars.toFinset).card
    match threshold with
    | none => c
    | some cap => min cap c).prod

/-- Without thresholding, `projEnumStepCount` equals `|condMinModels F C τ|` whenever `τ` is
realized by a minimal model of `F`. -/
theorem projEnumStepCount_none (F : CNF V) (C : Finset V) (τ : C → Bool)
    (hnon : (condMinModels F C τ).Nonempty) :
    projEnumStepCount F C τ none = (condMinModels F C τ).card :=
  (card_condMinModels_eq_prod_components F C τ hnon).symm

/-- With any optional threshold, `projEnumStepCount` is a lower bound on `|condMinModels F C τ|`. -/
theorem projEnumStepCount_le (F : CNF V) (C : Finset V) (τ : C → Bool)
    (hnon : (condMinModels F C τ).Nonempty) (threshold : Option ℕ) :
    projEnumStepCount F C τ threshold ≤ (condMinModels F C τ).card := by
  rw [card_condMinModels_eq_prod_components F C τ hnon, projEnumStepCount]
  cases threshold with
  | none => exact le_rfl
  | some cap =>
    generalize cnfComponents (unitPropBy F (justifiedAssign C τ)) = comps
    induction comps with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (Nat.min_le_right _ _) ih

/-- Blocking-loop implementation of Algorithm 1 (`Proj-Enum`, `main.tex:410-424`), parameterized
by any oracle `pick` returning an unblocked minimal model from `MinModelswithBlocking(F, B)`. -/
def projEnumLoop (F : CNF V) (C : Finset V) (threshold : Option ℕ)
    (pick : ∀ B : Finset (C → Bool), (minModelsWithBlocking F C B).Nonempty →
      {σ : F.vars.toFinset → Bool // σ ∈ minModelsWithBlocking F C B})
    (B : Finset (C → Bool)) (cnt : ℕ) : ℕ :=
  if h : (minModelsWithBlocking F C B).Nonempty then
    let σ := (pick B h).1
    let τ := projectAssignment F C σ
    let d := projEnumStepCount F C τ threshold
    projEnumLoop F C threshold pick (insert τ B) (cnt + d)
  else
    cnt
termination_by (projMinModels F C \ B).card
decreasing_by
  have hσ := (pick B h).2
  rw [mem_minModelsWithBlocking_iff] at hσ
  have hτMem : projectAssignment F C (pick B h).1 ∈ projMinModels F C \ B :=
    Finset.mem_sdiff.mpr ⟨mem_projMinModels_iff.mpr ⟨_, hσ.1, rfl⟩, hσ.2⟩
  have hssub : projMinModels F C \ insert (projectAssignment F C (pick B h).1) B ⊂
      projMinModels F C \ B := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _), fun heq ↦ ?_⟩
    have hnot : projectAssignment F C (pick B h).1 ∉
        projMinModels F C \ insert (projectAssignment F C (pick B h).1) B := by
      simp
    rw [heq] at hnot
    exact hnot hτMem
  exact Finset.card_lt_card hssub

/-- Algorithm 1 (`Proj-Enum(F, C)`) with an explicit unblocked-minimal-model oracle `pick` and
optional per-component enumeration threshold (`main.tex:410-429`). -/
def projEnumWithPicker (F : CNF V) (C : Finset V) (threshold : Option ℕ)
    (pick : ∀ B : Finset (C → Bool), (minModelsWithBlocking F C B).Nonempty →
      {σ : F.vars.toFinset → Bool // σ ∈ minModelsWithBlocking F C B}) : ℕ :=
  projEnumLoop F C threshold pick ∅ 0

/-- Exact loop invariant of `projEnumLoop` without thresholding. -/
private theorem projEnumLoop_none_eq (F : CNF V) (C : Finset V)
    (pick : ∀ B : Finset (C → Bool), (minModelsWithBlocking F C B).Nonempty →
      {σ : F.vars.toFinset → Bool // σ ∈ minModelsWithBlocking F C B})
    (B : Finset (C → Bool)) (cnt : ℕ) :
    projEnumLoop F C none pick B cnt =
      cnt + ∑ τ ∈ projMinModels F C \ B, (condMinModels F C τ).card := by
  induction hn : (projMinModels F C \ B).card using Nat.strong_induction_on generalizing B cnt with
  | ind n ih =>
    rw [projEnumLoop.eq_def]
    split_ifs with h
    · have hσ := (pick B h).2
      rw [mem_minModelsWithBlocking_iff] at hσ
      set τ := projectAssignment F C (pick B h).1
      have hτMem : τ ∈ projMinModels F C \ B :=
        Finset.mem_sdiff.mpr ⟨mem_projMinModels_iff.mpr ⟨_, hσ.1, rfl⟩, hσ.2⟩
      have hnon : (condMinModels F C τ).Nonempty :=
        ⟨(pick B h).1, mem_condMinModels_iff.mpr ⟨hσ.1, rfl⟩⟩
      have hsdiff : projMinModels F C \ insert τ B = (projMinModels F C \ B).erase τ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      have hlt : (projMinModels F C \ insert τ B).card < n := by
        rw [hsdiff, ← hn]
        exact Finset.card_erase_lt_of_mem hτMem
      rw [ih _ hlt (insert τ B) (cnt + projEnumStepCount F C τ none) rfl,
        projEnumStepCount_none F C τ hnon, hsdiff, add_assoc]
      congr 1
      exact Finset.add_sum_erase (projMinModels F C \ B) (fun x ↦ (condMinModels F C x).card) hτMem
    · have hempty : projMinModels F C \ B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro τ hτ
        rw [Finset.mem_sdiff, mem_projMinModels_iff] at hτ
        obtain ⟨⟨σ, hσ, rfl⟩, hnotB⟩ := hτ
        exact h ⟨σ, mem_minModelsWithBlocking_iff.mpr ⟨hσ, hnotB⟩⟩
      simp [hempty]

/-- Lower-bound loop invariant of `projEnumLoop` for any optional threshold. -/
private theorem projEnumLoop_le (F : CNF V) (C : Finset V) (threshold : Option ℕ)
    (pick : ∀ B : Finset (C → Bool), (minModelsWithBlocking F C B).Nonempty →
      {σ : F.vars.toFinset → Bool // σ ∈ minModelsWithBlocking F C B})
    (B : Finset (C → Bool)) (cnt : ℕ) :
    projEnumLoop F C threshold pick B cnt ≤
      cnt + ∑ τ ∈ projMinModels F C \ B, (condMinModels F C τ).card := by
  induction hn : (projMinModels F C \ B).card using Nat.strong_induction_on generalizing B cnt with
  | ind n ih =>
    rw [projEnumLoop.eq_def]
    split_ifs with h
    · have hσ := (pick B h).2
      rw [mem_minModelsWithBlocking_iff] at hσ
      set τ := projectAssignment F C (pick B h).1
      have hτMem : τ ∈ projMinModels F C \ B :=
        Finset.mem_sdiff.mpr ⟨mem_projMinModels_iff.mpr ⟨_, hσ.1, rfl⟩, hσ.2⟩
      have hnon : (condMinModels F C τ).Nonempty :=
        ⟨(pick B h).1, mem_condMinModels_iff.mpr ⟨hσ.1, rfl⟩⟩
      have hsdiff : projMinModels F C \ insert τ B = (projMinModels F C \ B).erase τ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      have hlt : (projMinModels F C \ insert τ B).card < n := by
        rw [hsdiff, ← hn]
        exact Finset.card_erase_lt_of_mem hτMem
      calc projEnumLoop F C threshold pick (insert τ B) (cnt + projEnumStepCount F C τ threshold)
          ≤ cnt + projEnumStepCount F C τ threshold +
              ∑ x ∈ projMinModels F C \ insert τ B, (condMinModels F C x).card :=
            ih _ hlt (insert τ B) _ rfl
        _ ≤ cnt + (condMinModels F C τ).card +
              ∑ x ∈ (projMinModels F C \ B).erase τ, (condMinModels F C x).card := by
            rw [hsdiff]
            have hstep := projEnumStepCount_le F C τ hnon threshold
            omega
        _ = cnt + ∑ x ∈ projMinModels F C \ B, (condMinModels F C x).card := by
            rw [add_assoc, Finset.add_sum_erase (projMinModels F C \ B)
              (fun x ↦ (condMinModels F C x).card) hτMem]
    · exact Nat.le_add_right _ _

/-- **Correctness of Algorithm 1 (`Proj-Enum`)** (`alg:projected_enumeration`,
`lemma:proof_of_enumproj`, `main.tex:410-424`, `783-793`): for any unblocked-model oracle `pick`,
`projEnumWithPicker F C none pick` returns the exact number of minimal models `|MinModels(F)|`. -/
theorem projEnumWithPicker_eq_card_minModels (F : CNF V) (C : Finset V)
    (pick : ∀ B : Finset (C → Bool), (minModelsWithBlocking F C B).Nonempty →
      {σ : F.vars.toFinset → Bool // σ ∈ minModelsWithBlocking F C B}) :
    projEnumWithPicker F C none pick = (minModels F).card := by
  rw [projEnumWithPicker, projEnumLoop_none_eq, zero_add, Finset.sdiff_empty,
    card_minModels_eq_sum_projMinModels]

/-- **Lower-bound soundness of thresholded `Proj-Enum`** (`main.tex:429-430`): under any
per-component enumeration threshold `threshold`, `projEnumWithPicker F C threshold pick` returns
a valid lower bound `≤ |MinModels(F)|`. -/
theorem projEnumWithPicker_le_card_minModels (F : CNF V) (C : Finset V)
    (threshold : Option ℕ)
    (pick : ∀ B : Finset (C → Bool), (minModelsWithBlocking F C B).Nonempty →
      {σ : F.vars.toFinset → Bool // σ ∈ minModelsWithBlocking F C B}) :
    projEnumWithPicker F C threshold pick ≤ (minModels F).card := by
  calc projEnumWithPicker F C threshold pick
      ≤ 0 + ∑ τ ∈ projMinModels F C \ ∅, (condMinModels F C τ).card :=
        projEnumLoop_le F C threshold pick ∅ 0
    _ = (minModels F).card := by
        rw [zero_add, Finset.sdiff_empty, card_minModels_eq_sum_projMinModels]

/-- Canonical `Proj-Enum(F, C)` instantiating `projEnumWithPicker` with an arbitrary unblocked
minimal model choice. -/
noncomputable def projEnum (F : CNF V) (C : Finset V) (threshold : Option ℕ := none) : ℕ :=
  projEnumWithPicker F C threshold (fun _ h ↦ ⟨h.choose, h.choose_spec⟩)

/-- `projEnum F C none` equals `|MinModels(F)|`. -/
theorem projEnum_eq_card_minModels (F : CNF V) (C : Finset V) :
    projEnum F C none = (minModels F).card :=
  projEnumWithPicker_eq_card_minModels F C _

/-- `projEnum F C threshold` is always at most `|MinModels(F)|`. -/
theorem projEnum_le_card_minModels (F : CNF V) (C : Finset V) (threshold : Option ℕ) :
    projEnum F C threshold ≤ (minModels F).card :=
  projEnumWithPicker_le_card_minModels F C threshold _

end Papers.arxiv_2407_09744
