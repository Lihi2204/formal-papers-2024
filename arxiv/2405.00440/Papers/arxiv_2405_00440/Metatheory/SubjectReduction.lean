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

public import Papers.arxiv_2405_00440.Metatheory.RestrSatInversion
public import Papers.arxiv_2405_00440.Metatheory.NoStarArg
public import Papers.arxiv_2405_00440.Metatheory.WeakeningAndSubst

import Mathlib.Data.Nat.Notation

/-!
# Generation, Invariants, Context Reduction, and Subject Reduction for the $\mathsf{f}$-Cube

This module establishes the syntactic sort helper `Term.dsort`, context well-formedness predicates
(`Decl.NoBox`, `Decl.NoStarArg`, `Context.NoStarArg`), generation (inversion) lemmas for
`HasTypeF` (`sort_inv`, `var_inv`, `pi_inv`, `pi_inv_fresh`, `lam_inv`, `lam_inv_fresh`,
`app_inv`), the typing invariant, correctness of types, degree uniqueness (`sharp_eq`,
`HasTypeF3.sort_eq`), context reduction (`ctx_betaStep`, `ctx_multiBeta`), and subject reduction
(`subject_reduction`, `subject_reduction_multi`) for the $\mathsf{f}$-cube (`isFCube = true`).

## Main declarations

- `Papers.arxiv_2405_00440.Term.dsort`: syntactic sort $\mathrm{sort}(B)$ (`defsystems`).
- `Papers.arxiv_2405_00440.Decl.NoBox`, `Papers.arxiv_2405_00440.Decl.NoStarArg`,
  `Papers.arxiv_2405_00440.Context.NoStarArg`: syntactic well-formedness invariants on
  declarations and contexts.
- `Papers.arxiv_2405_00440.HasTypeF.sort_inv`, `Papers.arxiv_2405_00440.HasTypeF.var_inv`,
  `Papers.arxiv_2405_00440.HasTypeF.pi_inv`, `Papers.arxiv_2405_00440.HasTypeF.pi_inv_fresh`,
  `Papers.arxiv_2405_00440.HasTypeF.lam_inv`,
  `Papers.arxiv_2405_00440.HasTypeF.lam_inv_fresh`,
  `Papers.arxiv_2405_00440.HasTypeF.app_inv`: generation lemmas for `HasTypeF`.
- `Papers.arxiv_2405_00440.HasTypeF.invariant`,
  `Papers.arxiv_2405_00440.HasTypeF.not_hasType_box`,
  `Papers.arxiv_2405_00440.HasTypeF.correctness`,
  `Papers.arxiv_2405_00440.HasTypeF.sharp_eq`,
  `Papers.arxiv_2405_00440.HasTypeF3.sort_eq`: typing invariant, correctness of types, and
  degree/sort uniqueness.
- `Papers.arxiv_2405_00440.HasTypeF.ctx_betaStep`,
  `Papers.arxiv_2405_00440.HasTypeF.ctx_multiBeta`,
  `Papers.arxiv_2405_00440.HasTypeF.subject_reduction`,
  `Papers.arxiv_2405_00440.HasTypeF.subject_reduction_multi`: context reduction and subject
  reduction for `HasTypeF`.

## Source correspondence

Supports the PTS metatheory used in `main.tex` (Section 3,
Definition `defsystems`, Figure `newsimplifiedtypes`, and Section 4).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### Syntactic Sort Helper and Context `NoBox` / `NoStarArg` Invariants -/

/-- Syntactic sort $\mathrm{sort}(B)$ of a term (`defsystems`), defined as `B.rsort`. -/
def Term.dsort (B : Term) : CubeSort := B.rsort

/-- Definitional unfolding of `Term.dsort`. -/
lemma Term.dsort_def (B : Term) : B.dsort = B.rsort := by rfl

/-- `@[simp]` unfolding of `Term.dsort` to `Term.rsort`. -/
@[simp]
lemma Term.dsort_eq_rsort (B : Term) : B.dsort = B.rsort := by rfl

/-- Predicate asserting that no $\square$ constant appears in a declaration `δ`. -/
def Decl.NoBox (δ : Decl) : Prop :=
  (∀ a ∈ δ.restr, a.NoBox) ∧ δ.type.NoBox

/-- Definitional unfolding of `Decl.NoBox`. -/
lemma decl_noBox_def (δ : Decl) :
    δ.NoBox = ((∀ a ∈ δ.restr, a.NoBox) ∧ δ.type.NoBox) := by rfl

/-- Equivalence characterization of `Decl.NoBox`. -/
@[simp]
lemma decl_noBox_iff (δ : Decl) :
    δ.NoBox ↔ (∀ a ∈ δ.restr, a.NoBox) ∧ δ.type.NoBox := Iff.rfl

/-- Predicate asserting that every restriction element and the type of `δ` satisfy `NoStarArg`,
and every restriction element has degree `≤ 1`. -/
def Decl.NoStarArg (δ : Decl) : Prop :=
  (∀ a ∈ δ.restr, a.NoStarArg ∧ a.sharp ≤ 1) ∧ δ.type.NoStarArg

/-- Definitional unfolding of `Decl.NoStarArg`. -/
lemma decl_noStarArg_def (δ : Decl) :
    δ.NoStarArg = ((∀ a ∈ δ.restr, a.NoStarArg ∧ a.sharp ≤ 1) ∧ δ.type.NoStarArg) := by rfl

/-- Equivalence characterization of `Decl.NoStarArg`. -/
@[simp]
lemma decl_noStarArg_iff (δ : Decl) :
    δ.NoStarArg ↔ (∀ a ∈ δ.restr, a.NoStarArg ∧ a.sharp ≤ 1) ∧ δ.type.NoStarArg := Iff.rfl

/-- Predicate asserting that every declaration in `Δ` satisfies `Decl.NoStarArg`. -/
def Context.NoStarArg (Δ : Context) : Prop :=
  ∀ δ ∈ Δ, δ.NoStarArg

/-- Definitional unfolding of `Context.NoStarArg`. -/
lemma context_noStarArg_def (Δ : Context) :
    Δ.NoStarArg = (∀ δ ∈ Δ, δ.NoStarArg) := by rfl

/-- Equivalence characterization of `Context.NoStarArg`. -/
@[simp]
lemma context_noStarArg_iff (Δ : Context) :
    Δ.NoStarArg ↔ ∀ δ ∈ Δ, δ.NoStarArg := Iff.rfl

private lemma mem_rdec_exists_decl {Δ : Context} {γ : RDecl} (h : γ ∈ rdec Δ) :
    ∃ δ ∈ Δ, γ.var = δ.var ∧ γ.restr = δ.restr := by
  induction Δ with
  | nil => rw [rdec_nil] at h; cases h
  | cons δ Δ ih =>
    by_cases hne : δ.restr.Nonempty
    · rw [rdec_cons_nonempty hne, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact ⟨δ, List.mem_cons_self, rfl, rfl⟩
      · rcases ih hrest with ⟨δ', hδ', hv, hr⟩
        exact ⟨δ', List.mem_cons_of_mem _ hδ', hv, hr⟩
    · have he : δ.restr = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [rdec_cons_empty he] at h
      rcases ih h with ⟨δ', hδ', hv, hr⟩
      exact ⟨δ', List.mem_cons_of_mem _ hδ', hv, hr⟩

private lemma wellScoped_freeVars_mem_subset_sr {Δ : Context} (hws : Context.WellScoped Δ) :
    ∀ δ ∈ Δ, (∀ a ∈ δ.restr, a.freeVars ⊆ Δ.vars) ∧ δ.type.freeVars ⊆ Δ.vars := by
  induction Δ using List.reverseRecOn with
  | nil => intro _ hm; cases hm
  | append_singleton Δ δ₀ ih =>
    rw [← Context.snoc_eq_append] at hws
    obtain ⟨hws', _, hρ₀, ht₀⟩ := hws.snoc_inv
    intro δ hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hmem | rfl
    · obtain ⟨hρ, ht⟩ := ih hws' δ hmem
      refine ⟨fun a ha ↦ Finset.Subset.trans (hρ a ha) ?_, Finset.Subset.trans ht ?_⟩ <;>
      · intro v hv; simp [hv]
    · refine ⟨fun a ha ↦ Finset.Subset.trans (hρ₀ a ha) ?_, Finset.Subset.trans ht₀ ?_⟩ <;>
      · intro v hv; simp [hv]

private lemma mem_vars_of_mem_decl_sr {δ : Decl} {Δ : Context} (h : δ ∈ Δ) : δ.var ∈ Δ.vars := by
  induction Δ with
  | nil => cases h
  | cons δ' Δ ih =>
    simp only [Context.vars_cons, Finset.mem_insert]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (ih hmem)

private lemma context_perm_swap_eq_self_sr {Δ : Context} (hws : Context.WellScoped Δ)
    {u v : Var} (hu : u ∉ Δ.vars) (hv : v ∉ Δ.vars) :
    Context.perm (VarPerm.swap u v) Δ = Δ := by
  rw [Context.perm_def]
  conv_rhs => rw [← List.map_id Δ]
  refine List.map_congr_left fun δ hδ ↦ ?_
  obtain ⟨hρ, ht⟩ := wellScoped_freeVars_mem_subset_sr hws δ hδ
  have hvar := mem_vars_of_mem_decl_sr hδ
  exact Decl.swapVar_eq_self_of_notMem
    (fun h ↦ hu (h ▸ hvar)) (fun h ↦ hv (h ▸ hvar))
    (fun a ha hm ↦ hu (hρ a ha hm)) (fun a ha hm ↦ hv (hρ a ha hm))
    (fun hm ↦ hu (ht hm)) (fun hm ↦ hv (ht hm))

private lemma varPerm_swap_comm (u v : Var) : VarPerm.swap u v = VarPerm.swap v u := by
  by_cases huv : u.sort = v.sort
  · have happly : ∀ w : Var, (VarPerm.swap u v).apply w = (VarPerm.swap v u).apply w := by
      intro w
      by_cases hwu : w = u
      · rw [hwu, VarPerm.swap_apply_left huv, VarPerm.swap_apply_right huv.symm]
      · by_cases hwv : w = v
        · rw [hwv, VarPerm.swap_apply_right huv, VarPerm.swap_apply_left huv.symm]
        · rw [VarPerm.swap_apply_of_ne hwu hwv, VarPerm.swap_apply_of_ne hwv hwu]
    ext n
    · exact Var.star.inj (happly (.star n))
    · exact Var.box.inj (happly (.box n))
  · rw [VarPerm.swap_of_ne_sort huv, VarPerm.swap_of_ne_sort (fun h ↦ huv h.symm)]

private lemma swapVar_comm (u v : Var) (t : Term) :
    Term.swapVar u v t = Term.swapVar v u t := by
  simp only [Term.swapVar_def, varPerm_swap_comm]

/-- Every declaration in the context of a `HasType` derivation satisfies `Decl.NoBox`. -/
lemma hasType_noBox_forall_decl {isFCube : Bool} {R : RuleSet} {Δ : Context} {A B : Term}
    (h : HasType isFCube R Δ A B) : ∀ δ ∈ Δ, δ.NoBox := by
  induction h with
  | ax => intro _ hm; cases hm
  | weak _ _ ih₁ _ => exact ih₁
  | @start Δ x ρ A _ hA hρ hdiam ihA _ =>
    have hρnb : ∀ b ∈ ρ, b.NoBox := by
      intro b hb
      cases isFCube
      · rw [hdiam rfl] at hb; exact absurd hb (Finset.notMem_empty _)
      · exact (hρ rfl ⟨b, hb⟩ b hb).noBox.2.1
    intro δ hm
    simp only [Context.snoc_eq_append, List.mem_append, List.mem_singleton] at hm
    rcases hm with hmem | rfl
    · exact ihA δ hmem
    · exact ⟨hρnb, hA.noBox.2.1⟩
  | pi _ _ _ _ ihA => exact ihA
  | lam _ _ _ ihPi => exact ihPi
  | app _ _ _ ihF _ => exact ihF
  | conv _ _ _ _ ihA _ => exact ihA

/-- Restriction elements extracted via `rdec` from a well-typed context satisfy `Term.NoBox`. -/
lemma rdec_noBox_of_hasType {isFCube : Bool} {R : RuleSet} {Δ : Context} {A B : Term}
    (h : HasType isFCube R Δ A B) :
    ∀ γ ∈ rdec Δ, ∀ a ∈ γ.restr, a.NoBox := by
  intro γ hγ a ha
  rcases mem_rdec_exists_decl hγ with ⟨δ, hδ, _, hr⟩
  rw [hr] at ha
  exact (hasType_noBox_forall_decl h δ hδ).1 a ha

/-- Restriction elements extracted via `rdec` from a `Decl.NoBox` context satisfy `Term.NoBox`. -/
lemma rdec_noBox_of_forall_decl {Δ : Context} (hnb : ∀ δ ∈ Δ, δ.NoBox) :
    ∀ γ ∈ rdec Δ, ∀ a ∈ γ.restr, a.NoBox := by
  intro γ hγ a ha
  rcases mem_rdec_exists_decl hγ with ⟨δ, hδ, _, hr⟩
  rw [hr] at ha
  exact (hnb δ hδ).1 a ha

/-- Extract `NoStarArg` and degree `≤ 1` invariants across `rdec Δ` from `Context.NoStarArg Δ`. -/
lemma rdec_noStarArg_of_context {Δ : Context} (hns : Δ.NoStarArg) :
    ∀ γ ∈ rdec Δ, ∀ a ∈ γ.restr, a.NoStarArg ∧ a.sharp ≤ 1 := by
  intro γ hγ a ha
  rcases mem_rdec_exists_decl hγ with ⟨δ, hδ, _, hr⟩
  rw [hr] at ha
  exact ((context_noStarArg_iff Δ).mp hns δ hδ).1 a ha

/-- Bridge lemma combining `Decl.NoBox` across `Δ` and `Context.NoStarArg Δ` into the
hypothesis required by `RestrSat.sharp_eq_of_noStarArg`. -/
lemma rdec_noBox_and_noStarArg {Δ : Context} (hnb : ∀ δ ∈ Δ, δ.NoBox) (hns : Δ.NoStarArg) :
    ∀ γ ∈ rdec Δ, ∀ a ∈ γ.restr, a.NoBox ∧ a.NoStarArg ∧ a.sharp ≤ 1 :=
  fun γ hγ a ha ↦ ⟨rdec_noBox_of_forall_decl hnb γ hγ a ha, rdec_noStarArg_of_context hns γ hγ a ha⟩

/-- Bridge lemma connecting a `HasType` derivation (witnessing `Context.NoBox Δ`) and
`Context.NoStarArg Δ` to `RestrSat.sharp_eq_of_noStarArg`'s context hypothesis. -/
lemma rdec_noBox_and_noStarArg_of_hasType {isFCube : Bool} {R : RuleSet} {Δ : Context}
    {A B : Term} (h : HasType isFCube R Δ A B) (hns : Δ.NoStarArg) :
    ∀ γ ∈ rdec Δ, ∀ a ∈ γ.restr, a.NoBox ∧ a.NoStarArg ∧ a.sharp ≤ 1 :=
  fun γ hγ a ha ↦ ⟨rdec_noBox_of_hasType h γ hγ a ha, rdec_noStarArg_of_context hns γ hγ a ha⟩

private lemma restrSat_weak_snoc_rdec {Δ : Context} {δ : Decl} {B : Term} {ρ : Restriction}
    (hws1 : Context.WellScoped (Δ.snoc δ)) (hws : Context.WellScoped Δ)
    (hB : B.freeVars ⊆ Δ.vars) (hρ : ∀ c ∈ ρ, c.freeVars ⊆ Δ.vars)
    (hsat : RestrSat (rdec Δ) B ρ) :
    RestrSat (rdec (Δ.snoc δ)) B ρ := by
  by_cases hne : δ.restr.Nonempty
  · rw [rdec_snoc_nonempty Δ hne]
    obtain ⟨_, hnot, _, _⟩ := hws1.snoc_inv
    refine RestrSat.weak_snoc hsat (fun hm ↦ hnot (vars_rdec_subset Δ hm))
      (fun γ hγ a ha ↦ ?_) (fun hm ↦ hnot (hB hm)) (fun c hc hm ↦ hnot (hρ c hc hm))
    rcases mem_rdec_exists_decl hγ with ⟨δ₁, hδ₁, _, hr⟩
    rw [hr] at ha
    exact fun hm ↦ hnot ((wellScoped_freeVars_mem_subset_sr hws δ₁ hδ₁).1 a ha hm)
  · have he : δ.restr = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [Context.snoc_eq_append, rdec_append, rdec_cons_empty he, rdec_nil, List.append_nil]
    exact hsat

private lemma restrSat_weak_snoc_singleton_of_hasType {isFCube : Bool} {R : RuleSet}
    {Δ : Context} {δ : Decl} {A B C D : Term}
    (h₁ : HasType isFCube R (Δ.snoc δ) A B)
    (h₂ : HasType isFCube R Δ C D)
    {M : Term} (hMfv : M.freeVars ⊆ Δ.vars) (hsat : RestrSat (rdec Δ) M {D}) :
    RestrSat (rdec (Δ.snoc δ)) M {D} :=
  restrSat_weak_snoc_rdec h₁.wellScoped.1 h₂.wellScoped.1 hMfv
    (fun c hc ↦ by simp only [Finset.mem_singleton] at hc; subst hc; exact h₂.wellScoped.2.2) hsat

/-! ### Generation / Inversion Lemmas for `HasTypeF` -/

/-- Generation lemma for sort constants in `HasTypeF`. -/
theorem HasTypeF.sort_inv {R : RuleSet} {Δ : Context} {s : CubeSort} {T : Term}
    (h : HasTypeF R Δ (Term.sort s) T) :
    s = .star ∧ RestrSat (rdec Δ) (Term.sort .box) {T} := by
  have aux : ∀ isFCube Δ₀ M T₀, HasType isFCube R Δ₀ M T₀ →
      isFCube = true → M = Term.sort s →
      s = .star ∧ RestrSat (rdec Δ₀) (Term.sort .box) {T₀} := by
    intro isFCube Δ₀ M T₀ h
    induction h with
    | ax =>
      intro _ hM
      obtain rfl := Term.sort_inj.mp hM.symm
      exact ⟨rfl, RestrSat.refl_rdec .nil _⟩
    | @weak Δ' δ A B C D h₁ h₂ _ ih₂ =>
      intro hfc hM
      rcases ih₂ hfc hM with ⟨rfl, hsat⟩
      exact ⟨rfl, restrSat_weak_snoc_singleton_of_hasType h₁ h₂ (by simp) hsat⟩
    | start _ _ _ _ _ _ => intro _ hM; exact absurd hM.symm (Term.sort_ne_var _ _)
    | pi _ _ _ _ _ => intro _ hM; exact absurd hM.symm (Term.sort_ne_bind _ _ _ _ _ _)
    | lam _ _ _ _ => intro _ hM; exact absurd hM.symm (Term.sort_ne_bind _ _ _ _ _ _)
    | app _ _ _ _ _ => intro _ hM; exact absurd hM.symm (Term.sort_ne_app _ _ _)
    | @conv Δ' A B C ς hA hC hsat _ ihA _ =>
      intro hfc hM
      rcases ihA hfc hM with ⟨rfl, hBsat⟩
      exact ⟨rfl, hBsat.trans (hsat hfc)⟩
  exact aux true Δ (Term.sort s) T h rfl rfl

/-- Generation lemma for variables in `HasTypeF`. -/
theorem HasTypeF.var_inv {R : RuleSet} {Δ : Context} {x : Var} {T : Term}
    (h : HasTypeF R Δ (Term.var x) T) :
    ∃ ρ A, ⟨x, ρ, A⟩ ∈ Δ ∧ HasTypeF R Δ A (Term.sort x.sort) ∧ RestrSat (rdec Δ) A {T} := by
  have aux : ∀ isFCube Δ₀ M T₀, HasType isFCube R Δ₀ M T₀ →
      isFCube = true → M = Term.var x →
      ∃ ρ A, ⟨x, ρ, A⟩ ∈ Δ₀ ∧ HasType isFCube R Δ₀ A (Term.sort x.sort) ∧
        RestrSat (rdec Δ₀) A {T₀} := by
    intro isFCube Δ₀ M T₀ h
    induction h with
    | ax => intro _ hM; exact absurd hM (Term.sort_ne_var _ _)
    | @weak Δ' δ A B C D h₁ h₂ _ ih₂ =>
      intro hfc hM
      rcases ih₂ hfc hM with ⟨ρ, A₀, hmem, hA₀, hsat⟩
      have hlegal := hasType_isLegalCtx h₁
      refine ⟨ρ, A₀, ?_, hasType_weak_legal hlegal hA₀, ?_⟩
      · rw [Context.snoc_eq_append]; exact List.mem_append_left [δ] hmem
      · exact restrSat_weak_snoc_singleton_of_hasType h₁ h₂ hA₀.wellScoped.2.1 hsat
    | @start Δ' y ρ A hnot hA hρ hdiam _ _ =>
      intro _ hM
      obtain rfl := Term.var_inj.mp hM.symm
      have hs : HasType isFCube R (Δ'.snoc ⟨x, ρ, A⟩) (Term.var x) A :=
        .start hnot hA hρ hdiam
      have hlegal : IsLegalCtx isFCube R (Δ'.snoc ⟨x, ρ, A⟩) := hasType_isLegalCtx hs
      exact ⟨ρ, A, by simp, hasType_weak_legal hlegal hA, RestrSat.refl_rdec hs.wellScoped.1 A⟩
    | pi _ _ _ _ _ => intro _ hM; exact absurd hM.symm (Term.var_ne_bind _ _ _ _ _ _)
    | lam _ _ _ _ => intro _ hM; exact absurd hM.symm (Term.var_ne_bind _ _ _ _ _ _)
    | app _ _ _ _ _ => intro _ hM; exact absurd hM.symm (Term.var_ne_app _ _ _)
    | @conv Δ' A B C ς hA hC hsat _ ihA _ =>
      intro hfc hM
      rcases ihA hfc hM with ⟨ρ, A₀, hmem, hA₀, hBsat⟩
      exact ⟨ρ, A₀, hmem, hA₀, hBsat.trans (hsat hfc)⟩
  exact aux true Δ (Term.var x) T h rfl rfl

private lemma context_perm_comp_snoc_swap {Δ : Context} {x z : Var} {ρ : Restriction} {A : Term}
    {π : VarPerm}
    (hws : Context.WellScoped
      ((Context.perm π Δ).snoc ⟨π.apply x, Restriction.perm π ρ, A.perm π⟩))
    (hzx : z.sort = (π.apply x).sort) (hzΔ : z ∉ (Context.perm π Δ).vars) :
    Context.perm ((VarPerm.swap (π.apply x) z).comp π) (Δ.snoc ⟨x, ρ, A⟩) =
      (Context.perm π Δ).snoc ⟨z, Restriction.perm π ρ, A.perm π⟩ := by
  obtain ⟨hws₁, hxΔ, hρfv, hAfv⟩ := hws.snoc_inv
  have hcomp : ∀ π₁ π₂ : VarPerm, ∀ Γ : Context,
      Context.perm (π₁.comp π₂) Γ = Context.perm π₁ (Context.perm π₂ Γ) := by
    intro π₁ π₂ Γ
    induction Γ with
    | nil => simp
    | cons δ Γ ih =>
      rw [Context.perm_cons, Context.perm_cons, Context.perm_cons, ih]
      congr 1; ext <;> [simp; skip; simp [Term.perm_comp]]
      classical
      simp only [Decl.perm_restr, Restriction.mem_perm_iff]
      exact ⟨fun ⟨a, ha, e⟩ ↦ ⟨a.perm π₂, ⟨a, ha, rfl⟩, e ▸ (Term.perm_comp π₁ π₂ a).symm⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, e⟩ ↦ ⟨a, ha, e ▸ Term.perm_comp π₁ π₂ a⟩⟩
  rw [hcomp, Context.perm_snoc, Context.perm_snoc,
    context_perm_swap_eq_self_sr hws₁ hxΔ hzΔ, Decl.perm_def, Decl.perm_def,
    VarPerm.swap_apply_left hzs_eq,
    Restriction.swapVar_eq_self_of_notMem (fun a ha hm ↦ hxΔ (hρfv a ha hm))
      (fun a ha hm ↦ hzΔ (hρfv a ha hm)),
    ← Term.swapVar_def,
    Term.swapVar_eq_self_of_notMem (fun hm ↦ hxΔ (hAfv hm)) (fun hm ↦ hzΔ (hAfv hm))]
where
  hzs_eq : (π.apply x).sort = z.sort := hzx.symm

private lemma hasType_snoc_swapVar_ctx {isFCube : Bool} {R : RuleSet} {Δ : Context}
    {x z : Var} {ρ : Restriction} {A M T : Term}
    (h : HasType isFCube R (Δ.snoc ⟨x, ρ, A⟩) M T) (hzx : z.sort = x.sort)
    (hzΔ : z ∉ Δ.vars) :
    HasType isFCube R (Δ.snoc ⟨z, ρ, A⟩) (Term.swapVar x z M) (Term.swapVar x z T) := by
  obtain ⟨hws₁, hxΔ, hρfv, hAfv⟩ := h.wellScoped.1.snoc_inv
  have h1 := HasType.swapVar x z h
  rw [Context.perm_snoc, context_perm_swap_eq_self_sr hws₁ hxΔ hzΔ, Decl.perm_def,
    VarPerm.swap_apply_left hzx.symm,
    Restriction.swapVar_eq_self_of_notMem (fun a ha hm ↦ hxΔ (hρfv a ha hm))
      (fun a ha hm ↦ hzΔ (hρfv a ha hm)),
    ← Term.swapVar_def,
    Term.swapVar_eq_self_of_notMem (fun hm ↦ hxΔ (hAfv hm)) (fun hm ↦ hzΔ (hAfv hm))] at h1
  exact h1

private lemma hasType_pi_snoc_rename {isFCube : Bool} {R : RuleSet} {Δ : Context}
    {x₁ x : Var} {ρ : Restriction} {A B₁ B : Term} {ς : CubeSort}
    (heq : Term.bind .pi x₁ ρ A B₁ = Term.bind .pi x ρ A B)
    (hB₁ : HasType isFCube R (Δ.snoc ⟨x₁, ρ, A⟩) B₁ (Term.sort ς))
    (hxΔ : x ∉ Δ.vars) :
    HasType isFCube R (Δ.snoc ⟨x, ρ, A⟩) B (Term.sort ς) := by
  by_cases hxx : x₁ = x
  · subst hxx; obtain ⟨_, _, rfl⟩ := Term.bind_inj_same.mp heq; exact hB₁
  · obtain ⟨_, hxs, _, _⟩ := Term.bind_inj_head heq
    obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x.sort
      ({x₁, x} ∪ Δ.vars ∪ B₁.freeVars ∪ B.freeVars)
    have hzΔ : z ∉ Δ.vars := fun hm ↦ hz (by simp [hm])
    have hswB : Term.swapVar x₁ z B₁ = Term.swapVar x z B :=
      Term.bind_inj_of_fresh heq (hzs.trans hxs.symm)
        (Or.inr fun hm ↦ hz (by simp [hm])) (Or.inr fun hm ↦ hz (by simp [hm]))
    have h1 := hasType_snoc_swapVar_ctx hB₁ (hzs.trans hxs.symm) hzΔ
    rw [Term.swapVar_sort, hswB] at h1
    have h2 := hasType_snoc_swapVar_ctx h1 hzs.symm hxΔ
    rwa [Term.swapVar_sort, swapVar_comm z x, Term.swapVar_involutive] at h2

/-- Generation lemma for $\Pi$-types in `HasTypeF` when the binder variable is fresh for `Δ`. -/
theorem HasTypeF.pi_inv {R : RuleSet} {Δ : Context} {x : Var} {ρ : Restriction} {A B T : Term}
    (h : HasTypeF R Δ (Term.bind .pi x ρ A B) T) (hx : x ∉ Δ.vars) :
    ∃ ς ς', (ς', ς) ∈ R ∧ HasTypeF R Δ A (Term.sort ς') ∧
      HasTypeF R (Δ.snoc ⟨x, ρ, A⟩) B (Term.sort ς) ∧ RestrSat (rdec Δ) (Term.sort ς) {T} := by
  have aux : ∀ isFCube Δ₀ M T₀, HasType isFCube R Δ₀ M T₀ →
      isFCube = true → M = Term.bind .pi x ρ A B → x ∉ Δ₀.vars →
      ∃ ς ς', (ς', ς) ∈ R ∧ HasType isFCube R Δ₀ A (Term.sort ς') ∧
        HasType isFCube R (Δ₀.snoc ⟨x, ρ, A⟩) B (Term.sort ς) ∧
        RestrSat (rdec Δ₀) (Term.sort ς) {T₀} := by
    intro isFCube Δ₀ M T₀ h
    induction h with
    | ax => intro _ hM _; exact absurd hM (Term.sort_ne_bind _ _ _ _ _ _)
    | @weak Δ' δ A₀ B₀ C D h₁ h₂ _ ih₂ =>
      intro hfc hM hx'
      rw [Context.vars_snoc, Finset.mem_insert, not_or] at hx'
      rcases ih₂ hfc hM hx'.2 with ⟨ς, ς', hR, hA, hB, hsat⟩
      have hlegal := hasType_isLegalCtx h₁
      have hB' : HasType isFCube R ((Δ'.snoc δ).snoc ⟨x, ρ, A⟩) B (Term.sort ς) := by
        have hm := HasType.weak_middle (Δ₁ := Δ') (Δ₂ := [⟨x, ρ, A⟩]) (δ := δ)
          (by simpa using hB) hlegal (by simp [Ne.symm hx'.1])
        simpa [Context.snoc_eq_append] using hm
      exact ⟨ς, ς', hR, hasType_weak_legal hlegal hA, hB',
        restrSat_weak_snoc_singleton_of_hasType h₁ h₂ (by simp) hsat⟩
    | start _ _ _ _ _ _ => intro _ hM _; exact absurd hM (Term.var_ne_bind _ _ _ _ _ _)
    | @pi Δ' x₁ ρ₁ A₁ B₁ ς ς' hB₁ hA₁ hR _ _ =>
      intro _ hM hx'
      obtain ⟨_, _, rfl, rfl⟩ := Term.bind_inj_head hM
      exact ⟨ς, ς', hR, hA₁, hasType_pi_snoc_rename hM hB₁ hx',
        RestrSat.refl_rdec hA₁.wellScoped.1 _⟩
    | lam _ _ _ _ => intro _ hM _; exact absurd (Term.bind_inj_head hM).1 (by decide)
    | app _ _ _ _ _ => intro _ hM _; exact absurd hM.symm (Term.bind_ne_app _ _ _ _ _ _ _)
    | @conv Δ' A₀ B₀ C ς hA₀ hC hsat _ ihA _ =>
      intro hfc hM hx'
      rcases ihA hfc hM hx' with ⟨ς₀, ς', hR, hA, hB, hBsat⟩
      exact ⟨ς₀, ς', hR, hA, hB, hBsat.trans (hsat hfc)⟩
  exact aux true Δ (Term.bind .pi x ρ A B) T h rfl rfl hx

/-- Unrestricted fresh-binder generation lemma for $\Pi$-types in `HasTypeF` (requires no freshness
hypothesis on `x`). -/
theorem HasTypeF.pi_inv_fresh {R : RuleSet} {Δ : Context} {x : Var} {ρ : Restriction}
    {A B T : Term} (h : HasTypeF R Δ (Term.bind .pi x ρ A B) T) :
    ∃ z ς ς', z.sort = x.sort ∧ z ∉ Δ.vars ∧ z ∉ B.freeVars ∧ (ς', ς) ∈ R ∧
      HasTypeF R Δ A (Term.sort ς') ∧
      HasTypeF R (Δ.snoc ⟨z, ρ, A⟩) (Term.swapVar x z B) (Term.sort ς) ∧
      RestrSat (rdec Δ) (Term.sort ς) {T} := by
  obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x.sort (Δ.vars ∪ B.freeVars)
  have hzΔ : z ∉ Δ.vars := fun hm ↦ hz (Finset.mem_union_left _ hm)
  have hzB : z ∉ B.freeVars := fun hm ↦ hz (Finset.mem_union_right _ hm)
  rw [Term.bind_alpha .pi x z hzs ρ A B (Or.inr hzB)] at h
  obtain ⟨ς, ς', hR, hA, hB, hsat⟩ := h.pi_inv hzΔ
  exact ⟨z, ς, ς', hzs, hzΔ, hzB, hR, hA, hB, hsat⟩

private lemma hasType_lam_snoc_rename {isFCube : Bool} {R : RuleSet} {Δ : Context}
    {x₁ x : Var} {ρ : Restriction} {A B₁' B' B₁ : Term} {ς : CubeSort}
    (heq : Term.bind .lam x₁ ρ A B₁' = Term.bind .lam x ρ A B')
    (hB₁' : HasType isFCube R (Δ.snoc ⟨x₁, ρ, A⟩) B₁' B₁)
    (hPi : HasType isFCube R Δ (Term.bind .pi x₁ ρ A B₁) (Term.sort ς))
    (hxΔ : x ∉ Δ.vars) :
    ∃ B, HasType isFCube R (Δ.snoc ⟨x, ρ, A⟩) B' B ∧
      HasType isFCube R Δ (Term.bind .pi x ρ A B) (Term.sort ς) ∧
      Term.bind .pi x₁ ρ A B₁ = Term.bind .pi x ρ A B := by
  by_cases hxx : x₁ = x
  · subst hxx; obtain ⟨_, _, rfl⟩ := Term.bind_inj_same.mp heq; exact ⟨B₁, hB₁', hPi, rfl⟩
  · obtain ⟨_, hxs, _, _⟩ := Term.bind_inj_head heq
    have hxB₁ : x ∉ B₁.freeVars := fun hm ↦
      hxΔ (hPi.wellScoped.2.1 (Term.mem_freeVars_bind_iff.mpr (Or.inr (Or.inr ⟨hm, Ne.symm hxx⟩))))
    obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x.sort
      ({x₁, x} ∪ Δ.vars ∪ B₁'.freeVars ∪ B'.freeVars ∪ B₁.freeVars)
    have hzΔ : z ∉ Δ.vars := fun hm ↦ hz (by simp [hm])
    have hzB₁ : z ∉ B₁.freeVars := fun hm ↦ hz (by simp [hm])
    have hswB' : Term.swapVar x₁ z B₁' = Term.swapVar x z B' :=
      Term.bind_inj_of_fresh heq (hzs.trans hxs.symm)
        (Or.inr fun hm ↦ hz (by simp [hm])) (Or.inr fun hm ↦ hz (by simp [hm]))
    let Bz := Term.swapVar x₁ z B₁
    let B := Term.swapVar z x Bz
    have h1 := hasType_snoc_swapVar_ctx hB₁' (hzs.trans hxs.symm) hzΔ
    rw [hswB'] at h1
    have h2 := hasType_snoc_swapVar_ctx h1 hzs.symm hxΔ
    rw [swapVar_comm z x, Term.swapVar_involutive] at h2
    have hxBz : x ∉ Bz.freeVars := by
      intro hm
      have hzx : z ≠ x := fun hm' ↦ hz (by simp [hm'])
      rw [Term.mem_freeVars_swapVar_iff, VarPerm.swap_apply_of_ne (Ne.symm hxx) hzx.symm] at hm
      exact hxB₁ hm
    have hPiEq : Term.bind .pi x₁ ρ A B₁ = Term.bind .pi x ρ A B := by
      rw [Term.bind_alpha .pi x₁ z (hzs.trans hxs.symm) ρ A B₁ (Or.inr hzB₁),
        Term.bind_alpha .pi z x hzs.symm ρ A Bz (Or.inr hxBz)]
    refine ⟨B, ?_, ?_, hPiEq⟩
    · simpa [Bz, B, swapVar_comm] using h2
    · rwa [← hPiEq]

/-- Generation lemma for $\lambda$-abstractions in `HasTypeF` when the binder variable is fresh for
`Δ`. -/
theorem HasTypeF.lam_inv {R : RuleSet} {Δ : Context} {x : Var} {ρ : Restriction}
    {A B' T : Term} (h : HasTypeF R Δ (Term.bind .lam x ρ A B') T) (hx : x ∉ Δ.vars) :
    ∃ B ς, HasTypeF R (Δ.snoc ⟨x, ρ, A⟩) B' B ∧
      HasTypeF R Δ (Term.bind .pi x ρ A B) (Term.sort ς) ∧
      RestrSat (rdec Δ) (Term.bind .pi x ρ A B) {T} := by
  have aux : ∀ isFCube Δ₀ M T₀, HasType isFCube R Δ₀ M T₀ →
      isFCube = true → M = Term.bind .lam x ρ A B' → x ∉ Δ₀.vars →
      ∃ B ς, HasType isFCube R (Δ₀.snoc ⟨x, ρ, A⟩) B' B ∧
        HasType isFCube R Δ₀ (Term.bind .pi x ρ A B) (Term.sort ς) ∧
        RestrSat (rdec Δ₀) (Term.bind .pi x ρ A B) {T₀} := by
    intro isFCube Δ₀ M T₀ h
    induction h with
    | ax => intro _ hM _; exact absurd hM (Term.sort_ne_bind _ _ _ _ _ _)
    | @weak Δ' δ A₀ B₀ C D h₁ h₂ _ ih₂ =>
      intro hfc hM hx'
      rw [Context.vars_snoc, Finset.mem_insert, not_or] at hx'
      rcases ih₂ hfc hM hx'.2 with ⟨B, ς, hB', hPi, hsat⟩
      have hlegal := hasType_isLegalCtx h₁
      have hB'' : HasType isFCube R ((Δ'.snoc δ).snoc ⟨x, ρ, A⟩) B' B := by
        have hm := HasType.weak_middle (Δ₁ := Δ') (Δ₂ := [⟨x, ρ, A⟩]) (δ := δ)
          (by simpa using hB') hlegal (by simp [Ne.symm hx'.1])
        simpa [Context.snoc_eq_append] using hm
      have hPi' := hasType_weak_legal hlegal hPi
      exact ⟨B, ς, hB'', hPi', restrSat_weak_snoc_singleton_of_hasType h₁ h₂
        hPi.wellScoped.2.1 hsat⟩
    | start _ _ _ _ _ _ => intro _ hM _; exact absurd hM (Term.var_ne_bind _ _ _ _ _ _)
    | pi _ _ _ _ _ => intro _ hM _; exact absurd (Term.bind_inj_head hM).1 (by decide)
    | @lam Δ' δ B₁' B₁ ς hB₁' hPi _ _ =>
      intro _ hM hx'
      obtain ⟨_, _, hρeq, hAeq⟩ := Term.bind_inj_head hM
      have hδeq : δ = ⟨δ.var, δ.restr, δ.type⟩ := Decl.ext rfl rfl rfl
      rw [hδeq, hρeq, hAeq] at hB₁'
      rw [hρeq, hAeq] at hPi hM
      rcases hasType_lam_snoc_rename hM hB₁' hPi hx' with ⟨B, hB', hPi', hPiEq⟩
      refine ⟨B, ς, hB', hPi', ?_⟩
      rw [← hPiEq, hρeq, hAeq]
      exact RestrSat.refl_rdec hPi'.wellScoped.1 _
    | app _ _ _ _ _ => intro _ hM _; exact absurd hM.symm (Term.bind_ne_app _ _ _ _ _ _ _)
    | @conv Δ' A₀ B₀ C ς hA₀ hC hsat _ ihA _ =>
      intro hfc hM hx'
      rcases ihA hfc hM hx' with ⟨B, ς₀, hB', hPi, hBsat⟩
      exact ⟨B, ς₀, hB', hPi, hBsat.trans (hsat hfc)⟩
  exact aux true Δ (Term.bind .lam x ρ A B') T h rfl rfl hx

/-- Unrestricted fresh-binder generation lemma for $\lambda$-abstractions in `HasTypeF`. -/
theorem HasTypeF.lam_inv_fresh {R : RuleSet} {Δ : Context} {x : Var} {ρ : Restriction}
    {A B' T : Term} (h : HasTypeF R Δ (Term.bind .lam x ρ A B') T) :
    ∃ z B ς, z.sort = x.sort ∧ z ∉ Δ.vars ∧ z ∉ B'.freeVars ∧
      HasTypeF R (Δ.snoc ⟨z, ρ, A⟩) (Term.swapVar x z B') B ∧
      HasTypeF R Δ (Term.bind .pi z ρ A B) (Term.sort ς) ∧
      RestrSat (rdec Δ) (Term.bind .pi z ρ A B) {T} := by
  obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar x.sort (Δ.vars ∪ B'.freeVars)
  have hzΔ : z ∉ Δ.vars := fun hm ↦ hz (Finset.mem_union_left _ hm)
  have hzB' : z ∉ B'.freeVars := fun hm ↦ hz (Finset.mem_union_right _ hm)
  rw [Term.bind_alpha .lam x z hzs ρ A B' (Or.inr hzB')] at h
  obtain ⟨B, ς, hB', hPi, hsat⟩ := h.lam_inv hzΔ
  exact ⟨z, B, ς, hzs, hzΔ, hzB', hB', hPi, hsat⟩

/-- Generation lemma for applications in `HasTypeF`. -/
theorem HasTypeF.app_inv {R : RuleSet} {Δ : Context} {F A T : Term}
    (h : HasTypeF R Δ (Term.app F A) T) :
    ∃ x ρ C B, HasTypeF R Δ F (Term.bind .pi x ρ C B) ∧ HasTypeF R Δ A C ∧
      (ρ.Nonempty → RestrSat (rdec Δ) A ρ) ∧ RestrSat (rdec Δ) (B.subst x A) {T} := by
  have aux : ∀ isFCube Δ₀ M T₀, HasType isFCube R Δ₀ M T₀ →
      isFCube = true → M = Term.app F A →
      ∃ x ρ C B, HasType isFCube R Δ₀ F (Term.bind .pi x ρ C B) ∧ HasType isFCube R Δ₀ A C ∧
        (ρ.Nonempty → RestrSat (rdec Δ₀) A ρ) ∧ RestrSat (rdec Δ₀) (B.subst x A) {T₀} := by
    intro isFCube Δ₀ M T₀ h
    induction h with
    | ax => intro _ hM; exact absurd hM (Term.sort_ne_app _ _ _)
    | @weak Δ' δ A₀ B₀ C D h₁ h₂ _ ih₂ =>
      intro hfc hM
      rcases ih₂ hfc hM with ⟨x, ρ, C₀, B, hF, hA, hρ, hsat⟩
      have hlegal := hasType_isLegalCtx h₁
      refine ⟨x, ρ, C₀, B, hasType_weak_legal hlegal hF, hasType_weak_legal hlegal hA,
        fun hne ↦ ?_, ?_⟩
      · have hρfv : ∀ c ∈ ρ, c.freeVars ⊆ Δ'.vars := fun c hc u hu ↦
          hF.wellScoped.2.2 (Term.mem_freeVars_bind_iff.mpr (Or.inl ⟨c, hc, hu⟩))
        exact restrSat_weak_snoc_rdec h₁.wellScoped.1 hF.wellScoped.1 hA.wellScoped.2.1 hρfv
          (hρ hne)
      · have hBsubfv : (B.subst x A).freeVars ⊆ Δ'.vars := by
          intro u hu
          have hsub := Term.freeVars_subst_subset B x A hu
          simp only [Finset.mem_union, Finset.mem_erase] at hsub
          rcases hsub with ⟨hne', huB⟩ | huA
          · exact hF.wellScoped.2.2 (Term.mem_freeVars_bind_iff.mpr (Or.inr (Or.inr ⟨huB, hne'⟩)))
          · exact hA.wellScoped.2.1 huA
        exact restrSat_weak_snoc_singleton_of_hasType h₁ h₂ hBsubfv hsat
    | start _ _ _ _ _ _ => intro _ hM; exact absurd hM (Term.var_ne_app _ _ _)
    | pi _ _ _ _ _ => intro _ hM; exact absurd hM (Term.bind_ne_app _ _ _ _ _ _ _)
    | lam _ _ _ _ => intro _ hM; exact absurd hM (Term.bind_ne_app _ _ _ _ _ _ _)
    | @app Δ' x ρ F₀ A₀ C B hF hA hρ _ _ =>
      intro hfc hM
      obtain ⟨rfl, rfl⟩ := Term.app_inj.mp hM
      have hws : Context.WellScoped Δ' := hF.wellScoped.1
      exact ⟨x, ρ, C, B, hF, hA, hρ hfc, RestrSat.refl_rdec hws _⟩
    | @conv Δ' A₀ B₀ C ς hA₀ hC hsat _ ihA _ =>
      intro hfc hM
      rcases ihA hfc hM with ⟨x, ρ, C₀, B, hF, hA, hρ, hBsat⟩
      exact ⟨x, ρ, C₀, B, hF, hA, hρ, hBsat.trans (hsat hfc)⟩
  exact aux true Δ (Term.app F A) T h rfl rfl

/-! ### Typing Invariant, Correctness of Types, and Degree Uniqueness -/

private def RawTerm.wellBinderSharp : RawTerm → Bool
  | .sort _ => true
  | .var _ => true
  | .app A B => A.wellBinderSharp && B.wellBinderSharp
  | .bind _ x ρ A B =>
    ρ.all RawTerm.wellBinderSharp && A.wellBinderSharp && B.wellBinderSharp &&
      decide (A.sharp = x.sort.sharp - 1)

private lemma RawTerm.wellBinderSharp_perm (π : VarPerm) (r : RawTerm) :
    (r.perm π).wellBinderSharp = r.wellBinderSharp := by
  induction r using RawTerm.recOn_strong with
  | hsort _ | hvar _ => simp [RawTerm.wellBinderSharp]
  | happ A B ihA ihB => simp only [RawTerm.perm_app, RawTerm.wellBinderSharp, ihA, ihB]
  | hbind b x ρ A B ihρ ihA ihB =>
    simp only [RawTerm.perm_bind, RawTerm.wellBinderSharp, VarPerm.sort_apply,
      RawTerm.sharp_perm, ihA, ihB, List.all_map]
    congr 3
    induction ρ with
    | nil => rfl
    | cons a as ihas =>
      simp only [List.all_cons, Function.comp_apply, ihρ a List.mem_cons_self]
      rw [ihas fun c hc ↦ ihρ c (List.mem_cons_of_mem _ hc)]

private lemma RawTerm.wellBinderSharp_alphaEq_aux :
    ∀ n : ℕ, ∀ r₁ r₂ : RawTerm, r₁.size ≤ n → AlphaEq r₁ r₂ →
      r₁.wellBinderSharp = r₂.wellBinderSharp := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r₁ r₂ hsz h
    cases h with
    | sort _ | var _ => rfl
    | @app A₁ A₂ B₁ B₂ hA hB =>
      simp only [RawTerm.size_app] at hsz
      simp only [RawTerm.wellBinderSharp]
      rw [ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA,
        ih B₁.size (by omega) B₁ B₂ (Nat.le_refl _) hB]
    | @bind b x₁ x₂ ρ₁ ρ₂ A₁ A₂ B₁ B₂ L hs hρ₁ hρ₂ hA hB =>
      simp only [RawTerm.size_bind] at hsz
      have hAeq := ih A₁.size (by omega) A₁ A₂ (Nat.le_refl _) hA
      obtain ⟨z, hz⟩ := exists_fresh_nat L
      have hBeq := ih (RawTerm.swapVar x₁ (Var.mk x₁.sort z) B₁).size
        (by simp; omega) _ _ (Nat.le_refl _) (hB z hz)
      simp only [RawTerm.swapVar_def, RawTerm.wellBinderSharp_perm] at hBeq
      have hρeq : ρ₁.all RawTerm.wellBinderSharp = ρ₂.all RawTerm.wellBinderSharp := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor
        · intro h1 c hc
          rcases alphaEqSub_iff.mp hρ₂ c hc with ⟨a, ha, hca⟩
          exact ih a.size (lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega))
            a c (Nat.le_refl _) hca.symm ▸ h1 a ha
        · intro h2 a ha
          rcases alphaEqSub_iff.mp hρ₁ a ha with ⟨c, hc, hac⟩
          exact (ih a.size (lt_of_le_of_lt (RawTerm.size_le_sizeList_of_mem ha) (by omega))
            a c (Nat.le_refl _) hac).symm ▸ h2 c hc
      simp [RawTerm.wellBinderSharp, hρeq, hAeq, hBeq, hs, AlphaEq.sharp_eq hA]

private lemma exists_rawList_sr (ρ : Finset Term) :
    ∃ l : List RawTerm, ∀ t : Term, t ∈ ρ ↔ ∃ a ∈ l, Quotient.mk AlphaEq.setoid a = t := by
  classical
  induction ρ using Finset.induction_on with
  | empty => exact ⟨[], fun t ↦ by simp⟩
  | @insert u s _ ih =>
    obtain ⟨ru, hru⟩ := Quotient.exists_rep u
    rcases ih with ⟨ls, hls⟩
    refine ⟨ru :: ls, fun t ↦ ?_⟩
    simp only [Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (rfl | hts)
      · exact ⟨ru, Or.inl rfl, hru⟩
      · rcases (hls t).mp hts with ⟨a, ha, rfl⟩
        exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, rfl | ha, rfl⟩
      · exact Or.inl hru
      · exact Or.inr ((hls _).mpr ⟨a, ha, rfl⟩)

private lemma rawSharp_mk_sr (r : RawTerm) :
    Term.sharp (Quotient.mk AlphaEq.setoid r) = r.sharp := by
  induction r using RawTerm.recOn_strong with
  | hsort s => rw [← Term.sort_mk, Term.sharp_sort]; rfl
  | hvar v => rw [← Term.var_mk, Term.sharp_var]; rfl
  | happ A B ihA _ => rw [← Term.app_mk, Term.sharp_app, ihA]; rfl
  | hbind b x ρ A B _ _ ihB =>
    classical
    let s : Finset Term := ρ.toFinset.image (Quotient.mk AlphaEq.setoid)
    have hl : ∀ t, t ∈ s ↔ ∃ a ∈ ρ, Quotient.mk AlphaEq.setoid a = t := fun t ↦ by simp [s]
    rw [← Term.bind_mk b x hl A B, Term.sharp_bind, ihB]; rfl

private def Term.WellBinderSharp : Term → Prop :=
  Quotient.lift (fun r ↦ r.wellBinderSharp = true) fun _ _ h ↦
    propext (by rw [RawTerm.wellBinderSharp_alphaEq_aux _ _ _ (Nat.le_refl _) h])

private lemma wellBinderSharp_sort (s : CubeSort) : (Term.sort s).WellBinderSharp := by
  rw [Term.WellBinderSharp, Term.sort_mk, Quotient.lift_mk]; simp [RawTerm.wellBinderSharp]

private lemma wellBinderSharp_var (v : Var) : (Term.var v).WellBinderSharp := by
  rw [Term.WellBinderSharp, Term.var_mk, Quotient.lift_mk]; simp [RawTerm.wellBinderSharp]

private lemma wellBinderSharp_app_iff {A B : Term} :
    (Term.app A B).WellBinderSharp ↔ A.WellBinderSharp ∧ B.WellBinderSharp := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    dsimp only [Term.WellBinderSharp]
    rw [Term.app_mk, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk]
    simp [RawTerm.wellBinderSharp]

private lemma wellBinderSharp_bind_iff {b : Binder} {x : Var} {ρ : Finset Term} {A B : Term} :
    (Term.bind b x ρ A B).WellBinderSharp ↔
      (∀ a ∈ ρ, a.WellBinderSharp) ∧ A.WellBinderSharp ∧ B.WellBinderSharp ∧
        A.sharp = x.sort.sharp - 1 := by
  induction A using Quotient.inductionOn with | h rA =>
  induction B using Quotient.inductionOn with | h rB =>
    obtain ⟨l, hl⟩ := exists_rawList_sr ρ
    have hlall : l.all RawTerm.wellBinderSharp = true ↔ ∀ a ∈ ρ, a.WellBinderSharp := by
      rw [List.all_eq_true]
      constructor
      · intro h a ha
        rcases (hl a).mp ha with ⟨ra, hra, rfl⟩
        rw [Term.WellBinderSharp, Quotient.lift_mk]; exact h ra hra
      · intro h ra hra
        have := h (Quotient.mk AlphaEq.setoid ra) ((hl _).mpr ⟨ra, hra, rfl⟩)
        rwa [Term.WellBinderSharp, Quotient.lift_mk] at this
    rw [← hlall, Term.bind_mk b x hl rA rB]
    simp only [Term.WellBinderSharp, Quotient.lift_mk, RawTerm.wellBinderSharp, Bool.and_eq_true,
      decide_eq_true_eq, rawSharp_mk_sr, and_assoc]

private lemma wellBinderSharp_subst {M N : Term} (hM : M.WellBinderSharp)
    (hN : N.WellBinderSharp) {x : Var} (hNsh : N.sharp = (Term.var x).sharp) :
    (M.subst x N).WellBinderSharp := by
  induction M using Term.recOn_fresh (insert x N.freeVars) with
  | hsort _ => rw [Term.subst_sort]; exact wellBinderSharp_sort _
  | hvar v =>
    rw [Term.subst_var]
    split_ifs <;> [exact hN; exact wellBinderSharp_var v]
  | happ A B ihA ihB =>
    rw [wellBinderSharp_app_iff] at hM
    rw [Term.subst_app, wellBinderSharp_app_iff]
    exact ⟨ihA hM.1, ihB hM.2⟩
  | hbind b y ρ A B hy ihρ ihA ihB =>
    have hyx : y ≠ x := fun hm ↦ hy (by simp [hm])
    have hyN : y ∉ N.freeVars := fun hm ↦ hy (by simp [hm])
    rw [wellBinderSharp_bind_iff] at hM
    rw [Term.subst_bind b hyx hyN, wellBinderSharp_bind_iff]
    refine ⟨fun t ht ↦ ?_, ihA hM.2.1, ihB hM.2.2.1, ?_⟩
    · rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
      exact ihρ a ha (hM.1 a ha)
    · rw [Term.sharp_subst_of_sharp_eq hNsh A, hM.2.2.2]

private lemma hasType_sort_star_box_of_legal {isFCube : Bool} {R : RuleSet} {Δ : Context}
    (h : IsLegalCtx isFCube R Δ) : HasType isFCube R Δ (Term.sort .star) (Term.sort .box) := by
  induction Δ using List.reverseRecOn with
  | nil => exact .ax
  | append_singleton Δ δ ih =>
    rw [← Context.snoc_eq_append, isLegalCtx_def] at h
    rw [← Context.snoc_eq_append]
    rcases h with ⟨A, B, htop⟩
    exact .weak htop (ih (hasType_isLegalCtx htop.snoc_inv.2.1))

private lemma sort_sharp_of_noBox_eq {R : RuleSet} {Δ : Context} {M : Term} {s : CubeSort}
    (hMnb : M.NoBox)
    (hres : (Term.sort s = Term.sort .box ∧ M.sharp = 2) ∨
      (∃ s' : CubeSort, HasType true R Δ (Term.sort s) (Term.sort s') ∧
        (Term.sort s).NoBox ∧ (Term.sort s).NoStarArg ∧ (Term.sort s).WellBinderSharp ∧
        (Term.sort s).sharp = M.sharp + 1)) :
    M.sharp = s.sharp - 1 := by
  have hle := Term.sharp_le_two_of_noBox hMnb
  rcases hres with ⟨heq, hM2⟩ | ⟨_, _, _, _, _, hsh⟩
  · cases s <;> simp_all [Term.sort_inj]
  · cases s <;> simp [CubeSort.sharp_star, CubeSort.sharp_box] at hsh ⊢ <;> omega

/-- Combined structural invariant for `HasTypeF R Δ A B`: absence of $\square$ and degree $\ge 2$
arguments in `Δ` and `A`, plus either `B = □` with `A.sharp = 2` or `Δ ⊢ B : s` with `B.NoBox`,
`B.NoStarArg`, and `B.sharp = A.sharp + 1`. -/
theorem HasTypeF.invariant {R : RuleSet} {Δ : Context} {A B : Term}
    (h : HasTypeF R Δ A B) :
    Δ.NoBox ∧ Δ.NoStarArg ∧ A.NoBox ∧ A.NoStarArg ∧
      ((B = Term.sort .box ∧ A.sharp = 2) ∨
        (∃ s : CubeSort, HasTypeF R Δ B (Term.sort s) ∧
          B.NoBox ∧ B.NoStarArg ∧ B.sharp = A.sharp + 1)) := by
  have aux : ∀ isFCube Δ₀ A₀ B₀, HasType isFCube R Δ₀ A₀ B₀ → isFCube = true →
      Δ₀.NoStarArg ∧
        (∀ δ ∈ Δ₀, (∀ a ∈ δ.restr, a.WellBinderSharp) ∧ δ.type.WellBinderSharp ∧
          δ.type.sharp = δ.var.sort.sharp - 1) ∧
        A₀.NoBox ∧ A₀.NoStarArg ∧ A₀.WellBinderSharp ∧
        ((B₀ = Term.sort .box ∧ A₀.sharp = 2) ∨
          (∃ s : CubeSort, HasType true R Δ₀ B₀ (Term.sort s) ∧
            B₀.NoBox ∧ B₀.NoStarArg ∧ B₀.WellBinderSharp ∧ B₀.sharp = A₀.sharp + 1)) := by
    intro isFCube Δ₀ A₀ B₀ h
    induction h with
    | ax =>
      intro _
      refine ⟨fun _ hm ↦ (by cases hm), fun _ hm ↦ (by cases hm), Term.noBox_sort_star,
        Term.noStarArg_sort _, wellBinderSharp_sort _, Or.inl ⟨rfl, by simp⟩⟩
    | @weak Δ' δ A₁ B₁ C D h₁ h₂ ih₁ ih₂ =>
      intro hfc
      obtain ⟨hΔ₁ns, hΔ₁wbs, _, _, _, _⟩ := ih₁ hfc
      obtain ⟨_, _, hCnb, hCns, hCwbs, hD⟩ := ih₂ hfc
      have hlegal : IsLegalCtx true R (Δ'.snoc δ) := by subst hfc; exact hasType_isLegalCtx h₁
      refine ⟨hΔ₁ns, hΔ₁wbs, hCnb, hCns, hCwbs, ?_⟩
      rcases hD with ⟨rfl, hCs⟩ | ⟨s, hDs, hDnb, hDns, hDwbs, hDsh⟩
      · exact Or.inl ⟨rfl, hCs⟩
      · exact Or.inr ⟨s, hasType_weak_legal hlegal hDs, hDnb, hDns, hDwbs, hDsh⟩
    | @start Δ' x ρ A' hnot hA hρ hdiam ihA ihρ =>
      intro hfc
      obtain ⟨hΔns, hΔwbs, hAnb, hAns, hAwbs, hAsort⟩ := ihA hfc
      have hxs : A'.sharp = x.sort.sharp - 1 := sort_sharp_of_noBox_eq hAnb hAsort
      have hρinv : ∀ a ∈ ρ, a.NoBox ∧ a.NoStarArg ∧ a.WellBinderSharp ∧ a.sharp ≤ 1 := by
        intro a ha
        obtain ⟨_, _, hanb, hans, hawbs, hsh⟩ := ihρ hfc ⟨a, ha⟩ a ha hfc
        refine ⟨hanb, hans, hawbs, ?_⟩
        rcases hsh with ⟨heq, ha2⟩ | ⟨_, _, _, _, _, _⟩
        · rw [heq, Term.sharp_sort] at hxs
          cases hxsort : x.sort <;> simp [hxsort, CubeSort.sharp_star, CubeSort.sharp_box] at hxs
        · cases hxsort : x.sort <;> simp [hxsort, CubeSort.sharp_star,
            CubeSort.sharp_box] at hxs <;> omega
      have hδns : Decl.NoStarArg ⟨x, ρ, A'⟩ :=
        ⟨fun a ha ↦ ⟨(hρinv a ha).2.1, (hρinv a ha).2.2.2⟩, hAns⟩
      have hΔ'ns : (Δ'.snoc ⟨x, ρ, A'⟩).NoStarArg := by
        intro δ hm
        simp only [Context.snoc_eq_append, List.mem_append, List.mem_singleton] at hm
        rcases hm with hmem | rfl <;> [exact hΔns δ hmem; exact hδns]
      have hΔ'wbs : ∀ δ ∈ Δ'.snoc ⟨x, ρ, A'⟩,
          (∀ a ∈ δ.restr, a.WellBinderSharp) ∧ δ.type.WellBinderSharp ∧
            δ.type.sharp = δ.var.sort.sharp - 1 := by
        intro δ hm
        simp only [Context.snoc_eq_append, List.mem_append, List.mem_singleton] at hm
        rcases hm with hmem | rfl
        · exact hΔwbs δ hmem
        · exact ⟨fun a ha ↦ (hρinv a ha).2.2.1, hAwbs, hxs⟩
      have hlegal : IsLegalCtx true R (Δ'.snoc ⟨x, ρ, A'⟩) := by
        subst hfc; exact hasType_isLegalCtx (.start hnot hA hρ hdiam)
      refine ⟨hΔ'ns, hΔ'wbs, Term.noBox_var x, Term.noStarArg_var x, wellBinderSharp_var x,
        Or.inr ⟨x.sort, ?_, hAnb, hAns, hAwbs, ?_⟩⟩
      · subst hfc; exact hasType_weak_legal hlegal hA
      · rw [Term.sharp_var, hxs]
        cases x.sort <;> simp [CubeSort.sharp_star, CubeSort.sharp_box]
    | @pi Δ' x ρ A' B' ς ς' hB hA _ ihB ihA =>
      intro hfc
      obtain ⟨hΔ'ns, hΔ'wbs, hBnb, hBns, hBwbs, hBsort⟩ := ihB hfc
      obtain ⟨hΔns, hΔwbs, hAnb, hAns, hAwbs, _⟩ := ihA hfc
      have hδnb := hasType_noBox_forall_decl hB ⟨x, ρ, A'⟩ (by simp)
      have hδns := (context_noStarArg_iff _).mp hΔ'ns ⟨x, ρ, A'⟩ (by simp)
      have hδwbs := hΔ'wbs ⟨x, ρ, A'⟩ (by simp)
      have hBsh : B'.sharp = ς.sharp - 1 := sort_sharp_of_noBox_eq hBnb hBsort
      refine ⟨hΔns, hΔwbs, Term.noBox_bind_iff.mpr ⟨hδnb.1, hAnb, hBnb⟩,
        Term.noStarArg_bind_iff.mpr ⟨fun a ha ↦ (hδns.1 a ha).1, hAns, hBns⟩,
        wellBinderSharp_bind_iff.mpr ⟨hδwbs.1, hAwbs, hBwbs, hδwbs.2.2⟩, ?_⟩
      cases ς
      · refine Or.inr ⟨.box, ?_, Term.noBox_sort_star, Term.noStarArg_sort _,
          wellBinderSharp_sort _, ?_⟩
        · subst hfc; exact hasType_sort_star_box_of_legal (hasType_isLegalCtx hA)
        · rw [Term.sharp_bind, hBsh]; simp [CubeSort.sharp_star]
      · refine Or.inl ⟨rfl, ?_⟩
        rw [Term.sharp_bind, hBsh]; simp [CubeSort.sharp_box]
    | @lam Δ' δ B' B₀ ς hB' hPi ihB' ihPi =>
      intro hfc
      obtain ⟨hΔ'ns, _, hB'nb, hB'ns, hB'wbs, hB₀⟩ := ihB' hfc
      obtain ⟨hΔns, hΔwbs, hPinb, hPins, hPiwbs, _⟩ := ihPi hfc
      have hδnb := hasType_noBox_forall_decl hB' δ (by simp)
      have hδns := (context_noStarArg_iff _).mp hΔ'ns δ (by simp)
      have hδsh : δ.type.sharp = δ.var.sort.sharp - 1 := by
        rw [wellBinderSharp_bind_iff] at hPiwbs; exact hPiwbs.2.2.2
      have hB'sh : (Term.bind .pi δ.var δ.restr δ.type B₀).sharp =
          (Term.bind .lam δ.var δ.restr δ.type B').sharp + 1 := by
        rw [Term.sharp_bind, Term.sharp_bind]
        rcases hB₀ with ⟨rfl, _⟩ | ⟨_, _, _, _, _, hsh⟩
        · exfalso; rw [Term.noBox_bind_iff] at hPinb; exact Term.not_noBox_sort_box hPinb.2.2
        · exact hsh
      refine ⟨hΔns, hΔwbs, Term.noBox_bind_iff.mpr ⟨hδnb.1, hδnb.2, hB'nb⟩,
        Term.noStarArg_bind_iff.mpr ⟨fun a ha ↦ (hδns.1 a ha).1, hδns.2, hB'ns⟩,
        wellBinderSharp_bind_iff.mpr ⟨(wellBinderSharp_bind_iff.mp hPiwbs).1,
          (wellBinderSharp_bind_iff.mp hPiwbs).2.1, hB'wbs, hδsh⟩,
        Or.inr ⟨ς, ?_, hPinb, hPins, hPiwbs, hB'sh⟩⟩
      subst hfc; exact hPi
    | @app Δ' x ρ F A' C B₀ hF hA hsat ihF ihA =>
      intro hfc
      obtain ⟨hΔns, hΔwbs, hFnb, hFns, hFwbs, hPi⟩ := ihF hfc
      obtain ⟨_, _, hAnb, hAns, hAwbs, hC⟩ := ihA hfc
      rcases hPi with ⟨heq, _⟩ | ⟨ς, hPiTy, hPinb, hPins, hPiwbs, hPish⟩
      · exact absurd heq (Term.sort_ne_bind _ _ _ _ _ _).symm
      · rw [Term.noBox_bind_iff] at hPinb
        rw [Term.noStarArg_bind_iff] at hPins
        rw [wellBinderSharp_bind_iff] at hPiwbs
        have hCsh : C.sharp = A'.sharp + 1 := by
          rcases hC with ⟨rfl, _⟩ | ⟨_, _, _, _, _, hsh⟩
          · exact absurd hPinb.2.1 Term.not_noBox_sort_box
          · exact hsh
        have hAsh_le : A'.sharp ≤ 1 := by
          have hCle := Term.sharp_le_two_of_noBox hPinb.2.1; omega
        have hAsh_eq : A'.sharp = (Term.var x).sharp := by
          have hxsh := hPiwbs.2.2.2
          rw [Term.sharp_var]
          cases hxsort : x.sort <;> simp [hxsort, CubeSort.sharp_star,
            CubeSort.sharp_box] at hxsh ⊢ <;>
            omega
        have hPiTyF : HasTypeF R Δ' (Term.bind .pi x ρ C B₀) (Term.sort ς) := hPiTy
        obtain ⟨z, ς₀, _, hzs, _, hzB₀, _, _, hB₀ty, hsat_s⟩ := hPiTyF.pi_inv_fresh
        have hςeq : ς₀ = ς := RestrSat.sort_eq hsat_s
        subst hςeq
        have hB₀sub : HasType true R Δ' (B₀.subst x A') (Term.sort ς₀) := by
          subst hfc
          rw [Context.snoc_eq_append] at hB₀ty
          have hs := HasType.subst (Δ₁ := Δ') (Δ₂ := []) hB₀ty hA (fun hc hne ↦ hsat hc hne)
          simpa [Term.subst_swapVar_fresh hzs B₀ A' hzB₀, Term.subst_sort] using hs
        refine ⟨hΔns, hΔwbs, Term.noBox_app_iff.mpr ⟨hFnb, hAnb⟩,
          Term.noStarArg_app_iff.mpr ⟨hFns, hAns, hAsh_le⟩,
          wellBinderSharp_app_iff.mpr ⟨hFwbs, hAwbs⟩,
          Or.inr ⟨ς₀, hB₀sub, Term.noBox_subst hPinb.2.2 hAnb x,
            Term.noStarArg_subst hPins.2.2 hAns hAsh_le x,
            wellBinderSharp_subst hPiwbs.2.2.1 hAwbs hAsh_eq, ?_⟩⟩
        rw [Term.sharp_subst_of_sharp_eq hAsh_eq B₀, Term.sharp_app]
        simpa [Term.sharp_bind] using hPish
    | @conv Δ' A' B₀ C ς hA' hC hsat _ ihA ihC =>
      intro hfc
      obtain ⟨hΔns, hΔwbs, hAnb, hAns, hAwbs, hB₀⟩ := ihA hfc
      obtain ⟨_, _, hCnb, hCns, hCwbs, hCsort⟩ := ihC hfc
      have hCsh : C.sharp = ς.sharp - 1 := sort_sharp_of_noBox_eq hCnb hCsort
      have hC12 : C.sharp = 1 ∨ C.sharp = 2 := by
        cases ς <;> simp [CubeSort.sharp_star, CubeSort.sharp_box] at hCsh <;> omega
      rcases hB₀ with ⟨rfl, _⟩ | ⟨_, _, hBnb, hBns, _, hBsh⟩
      · exact absurd (RestrSat.not_box_right hA'.noBox.1.rdec hCnb (hsat hfc)) id
      · have hBle := Term.sharp_le_two_of_noBox hBnb
        have hEq2 : B₀.sharp = 2 ↔ C.sharp = 2 :=
          RestrSat.sharp_eq_of_noStarArg
            (rdec_noBox_and_noStarArg_of_hasType hA' hΔns) hBnb hBns hCnb hCns (hsat hfc)
        have hCB : C.sharp = B₀.sharp := by omega
        refine ⟨hΔns, hΔwbs, hAnb, hAns, hAwbs, Or.inr ⟨ς, ?_, hCnb, hCns, hCwbs, ?_⟩⟩
        · subst hfc; exact hC
        · omega
  obtain ⟨h2, _, h3, h4, _, h5⟩ := aux true Δ A B h rfl
  rcases h5 with hbox | ⟨s, hs, hBnb, hBns, _, hBsh⟩
  · exact ⟨h.noBox.1, h2, h3, h4, Or.inl hbox⟩
  · exact ⟨h.noBox.1, h2, h3, h4, Or.inr ⟨s, hs, hBnb, hBns, hBsh⟩⟩

/-- $\square$ is never typable in `HasTypeF`. -/
theorem HasTypeF.not_hasType_box {R : RuleSet} {Δ : Context} {T : Term}
    (h : HasTypeF R Δ (Term.sort .box) T) : False :=
  Term.not_noBox_sort_box h.invariant.2.2.1

/-- Correctness of types for `HasTypeF`: every assigned type is either $\square$ or itself typable
by some sort $\varsigma$. -/
theorem HasTypeF.correctness {R : RuleSet} {Δ : Context} {A B : Term} (h : HasTypeF R Δ A B) :
    B = Term.sort .box ∨ ∃ s : CubeSort, HasTypeF R Δ B (Term.sort s) := by
  rcases h.invariant.2.2.2.2 with ⟨rfl, _⟩ | ⟨s, hs, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s, hs⟩

/-- Degree increment across `HasTypeF`: if $\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}} A : B$, then
$\sharp(B) = \sharp(A) + 1$. -/
theorem HasTypeF.sharp_eq {R : RuleSet} {Δ : Context} {A B : Term} (h : HasTypeF R Δ A B) :
    B.sharp = A.sharp + 1 := by
  rcases h.invariant.2.2.2.2 with ⟨rfl, h2⟩ | ⟨_, _, _, _, hsh⟩
  · simp [h2]
  · exact hsh

/-- Syntactic sort consistency from `defsystems`: if
$\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}} A : B : \varsigma$, then $\mathrm{sort}(A) =
  \varsigma$. -/
theorem HasTypeF3.sort_eq {R : RuleSet} {Δ : Context} {A B : Term} {ς : CubeSort}
    (h : HasTypeF3 R Δ A B (Term.sort ς)) : A.dsort = ς := by
  have h' : HasType true R Δ A B ∧ HasType true R Δ B (Term.sort ς) :=
    (hasType3_def true R Δ A B (Term.sort ς)) ▸ h
  have h1 := HasTypeF.sharp_eq h'.1
  have h2 := HasTypeF.sharp_eq h'.2
  rw [Term.dsort_eq_rsort, Term.rsort_def]
  cases ς <;> simp [CubeSort.sharp_star, CubeSort.sharp_box] at h2
  · simp [show A.sharp = 0 by omega]
  · simp [show A.sharp = 1 by omega]

/-! ### Context Reduction and Subject Reduction for `HasTypeF` -/

private lemma snoc_inj_sr {Δ₁ Δ₂ : Context} {δ₁ δ₂ : Decl}
    (h : Δ₁.snoc δ₁ = Δ₂.snoc δ₂) : Δ₁ = Δ₂ ∧ δ₁ = δ₂ := by
  simp only [Context.snoc_eq_append] at h
  have hlen : Δ₁.length = Δ₂.length := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  exact ⟨List.append_inj_left h hlen, List.singleton_inj.mp (List.append_inj_right h hlen)⟩

private lemma context_betaStep_snoc_inv {Δ₁ : Context} {δ₁ : Decl} {Δ₂ : Context}
    (hstep : Context.BetaStep (Δ₁.snoc δ₁) Δ₂) :
    (∃ Δ₁', Δ₂ = Δ₁'.snoc δ₁ ∧ Context.BetaStep Δ₁ Δ₁') ∨
      (∃ δ₂, Δ₂ = Δ₁.snoc δ₂ ∧ Decl.BetaStep δ₁ δ₂) := by
  rw [Context.snoc_eq_append] at hstep
  induction Δ₁ generalizing Δ₂ with
  | nil =>
    cases hstep with
    | head _ hδ => exact Or.inr ⟨_, (Context.snoc_eq_append [] _).symm, hδ⟩
    | tail _ hnil => cases hnil
  | cons δ₀ Δ₁ ih =>
    cases hstep with
    | head _ hδ => exact Or.inl ⟨_ :: Δ₁, by simp [Context.snoc_eq_append], .head _ hδ⟩
    | tail _ htail =>
      rcases ih htail with ⟨Δ₁', rfl, hs⟩ | ⟨δ₂, rfl, hδ⟩
      · exact Or.inl ⟨δ₀ :: Δ₁', by simp [Context.snoc_eq_append], .tail _ hs⟩
      · exact Or.inr ⟨δ₂, by simp [Context.snoc_eq_append], hδ⟩

private lemma context_betaStep_vars_eq {Δ₁ Δ₂ : Context} (h : Context.BetaStep Δ₁ Δ₂) :
    Δ₁.vars = Δ₂.vars := by
  induction h with
  | head _ hδ => cases hδ <;> simp
  | tail _ _ ih => simp [ih]

private lemma context_betaStep_snoc {Δ₁ Δ₂ : Context} (hstep : Context.BetaStep Δ₁ Δ₂) (δ : Decl) :
    Context.BetaStep (Δ₁.snoc δ) (Δ₂.snoc δ) := by
  simp only [Context.snoc_eq_append]
  induction hstep with
  | head l h => exact .head (l ++ [δ]) h
  | tail a _ ih => exact .tail a ih

private theorem hasTypeF_ctx_betaStep_of_legal {R : RuleSet} {Δ₁ Δ₂ : Context} {M T : Term}
    (h : HasTypeF R Δ₁ M T) (hstep : Context.BetaStep Δ₁ Δ₂) (hlegal : IsLegalCtx true R Δ₂) :
    HasTypeF R Δ₂ M T := by
  have aux : ∀ isFCube Δ₀ M₀ T₀, HasType isFCube R Δ₀ M₀ T₀ → isFCube = true →
      (∀ Δ₂, Context.BetaStep Δ₀ Δ₂ → IsLegalCtx true R Δ₂ → HasType true R Δ₂ M₀ T₀) ∧
      (∀ Δ' δ, Δ₀ = Δ'.snoc δ → ∀ Δ'', Context.BetaStep Δ' Δ'' → IsLegalCtx true R Δ'' →
        IsLegalCtx true R (Δ''.snoc δ)) := by
    intro isFCube Δ₀ M₀ T₀ h
    induction h with
    | ax =>
      intro _
      refine ⟨fun _ hstep _ ↦ (by cases hstep), fun Δ' δ hΔ ↦ ?_⟩
      rw [Context.snoc_eq_append] at hΔ; simp at hΔ
    | @weak Δ δ A B C D h₁ h₂ ih₁ ih₂ =>
      intro hfc
      obtain ⟨_, ih₁_snoc⟩ := ih₁ hfc
      obtain ⟨ih₂_ctx, _⟩ := ih₂ hfc
      refine ⟨fun Δ₂ hstep hlegal ↦ ?_, fun Δ' δ' hΔ Δ'' hstep' hlegal' ↦ ?_⟩
      · rcases context_betaStep_snoc_inv hstep with ⟨Δ', rfl, hΔstep⟩ | ⟨δ', rfl, _⟩
        · obtain ⟨_, _, htop⟩ := (isLegalCtx_def _ _ _).mp hlegal
          exact hasType_weak_legal hlegal (ih₂_ctx Δ' hΔstep (hasType_isLegalCtx htop.snoc_inv.2.1))
        · subst hfc; exact hasType_weak_legal hlegal h₂
      · obtain ⟨rfl, rfl⟩ := snoc_inj_sr hΔ
        exact ih₁_snoc Δ δ rfl Δ'' hstep' hlegal'
    | @start Δ x ρ A hnot hA hρ hdiam ihA ihρ =>
      intro hfc
      obtain ⟨ihA_ctx, _⟩ := ihA hfc
      refine ⟨fun Δ₂ hstep hlegal ↦ ?_, fun Δ' δ' hΔ Δ'' hstep' hlegal' ↦ ?_⟩
      · rcases context_betaStep_snoc_inv hstep with ⟨Δ', rfl, hΔstep⟩ | ⟨δ', rfl, hδstep⟩
        · obtain ⟨_, _, htop⟩ := (isLegalCtx_def _ _ _).mp hlegal
          obtain ⟨_, hA', _, _⟩ := htop.snoc_inv
          have hnot' : x ∉ Δ'.vars := by rw [← context_betaStep_vars_eq hΔstep]; exact hnot
          exact .start hnot' (ihA_ctx Δ' hΔstep (hasType_isLegalCtx hA'))
            (fun _ hne b hb ↦ (ihρ hfc hne b hb hfc).1 Δ' hΔstep (hasType_isLegalCtx hA'))
            (fun hc ↦ by cases hc)
        · cases hδstep with
          | @restr _ _ ρ' _ _ =>
            obtain ⟨_, _, htop⟩ := (isLegalCtx_def _ _ _).mp hlegal
            obtain ⟨_, _, hρ', _⟩ := htop.snoc_inv
            subst hfc
            exact .start hnot hA (fun _ hne b hb ↦ hρ' rfl hne b hb) (fun hc ↦ by cases hc)
          | @type _ _ _ A' hAstep =>
            obtain ⟨_, _, htop⟩ := (isLegalCtx_def _ _ _).mp hlegal
            obtain ⟨_, hA', hρ', _⟩ := htop.snoc_inv
            have hs : HasType true R (Δ.snoc ⟨x, ρ, A'⟩) (Term.var x) A' :=
              .start hnot hA' (fun _ hne b hb ↦ hρ' rfl hne b hb) (fun hc ↦ by cases hc)
            have hAw : HasType true R (Δ.snoc ⟨x, ρ, A'⟩) A (Term.sort x.sort) := by
              subst hfc; exact hasType_weak_legal hlegal hA
            exact .conv hs hAw
              (fun _ ↦ RestrSat.of_betaConv_left (Relation.EqvGen.rel A A' hAstep)
                (RestrSat.refl_rdec hs.wellScoped.1 A))
              (fun hc ↦ by cases hc)
      · obtain ⟨rfl, rfl⟩ := snoc_inj_sr hΔ
        have hnot' : x ∉ Δ''.vars := by rw [← context_betaStep_vars_eq hstep']; exact hnot
        exact hasType_isLegalCtx (.start hnot' (ihA_ctx Δ'' hstep' hlegal')
          (fun _ hne b hb ↦ (ihρ hfc hne b hb hfc).1 Δ'' hstep' hlegal') (fun hc ↦ by cases hc))
    | @pi Δ x ρ A B ς ς' hB hA hR ihB ihA =>
      intro hfc
      obtain ⟨ihB_ctx, ihB_snoc⟩ := ihB hfc
      obtain ⟨ihA_ctx, ihA_snoc⟩ := ihA hfc
      refine ⟨fun Δ₂ hstep hlegal ↦ ?_, ihA_snoc⟩
      have hsnoc := ihB_snoc Δ ⟨x, ρ, A⟩ rfl Δ₂ hstep hlegal
      exact .pi (ihB_ctx (Δ₂.snoc ⟨x, ρ, A⟩) (context_betaStep_snoc hstep ⟨x, ρ, A⟩) hsnoc)
        (ihA_ctx Δ₂ hstep hlegal) hR
    | @lam Δ δ B' B ς hB' hPi ihB' ihPi =>
      intro hfc
      obtain ⟨ihB'_ctx, ihB'_snoc⟩ := ihB' hfc
      obtain ⟨ihPi_ctx, ihPi_snoc⟩ := ihPi hfc
      refine ⟨fun Δ₂ hstep hlegal ↦ ?_, ihPi_snoc⟩
      have hsnoc := ihB'_snoc Δ δ rfl Δ₂ hstep hlegal
      exact .lam (ihB'_ctx (Δ₂.snoc δ) (context_betaStep_snoc hstep δ) hsnoc)
        (ihPi_ctx Δ₂ hstep hlegal)
    | @app Δ x ρ F A C B hF hA hsat ihF ihA =>
      intro hfc
      obtain ⟨ihF_ctx, ihF_snoc⟩ := ihF hfc
      obtain ⟨ihA_ctx, _⟩ := ihA hfc
      refine ⟨fun Δ₂ hstep hlegal ↦ ?_, ihF_snoc⟩
      exact .app (ihF_ctx Δ₂ hstep hlegal) (ihA_ctx Δ₂ hstep hlegal)
        fun _ hne ↦ RestrSat.of_ctx_betaStep hstep (hsat hfc hne)
    | @conv Δ A B C ς hA hC hsat _ ihA ihC =>
      intro hfc
      obtain ⟨ihA_ctx, ihA_snoc⟩ := ihA hfc
      obtain ⟨ihC_ctx, _⟩ := ihC hfc
      refine ⟨fun Δ₂ hstep hlegal ↦ ?_, ihA_snoc⟩
      exact .conv (ihA_ctx Δ₂ hstep hlegal) (ihC_ctx Δ₂ hstep hlegal)
        (fun _ ↦ RestrSat.of_ctx_betaStep hstep (hsat hfc)) (fun hc ↦ by cases hc)
  exact (aux true Δ₁ M T h rfl).1 Δ₂ hstep hlegal

private lemma context_betaStep_snoc_decl {Δ : Context} {δ₁ δ₂ : Decl}
    (h : Decl.BetaStep δ₁ δ₂) : Context.BetaStep (Δ.snoc δ₁) (Δ.snoc δ₂) := by
  simp only [Context.snoc_eq_append]
  induction Δ with
  | nil => exact .head [] h
  | cons δ₀ Δ ih => exact .tail δ₀ ih

private lemma context_perm_refl_sr (Δ : Context) : Context.perm VarPerm.refl Δ = Δ := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih => simp [ih]

private theorem hasTypeF_subject_reduction_and_ctx_legal {R : RuleSet} :
    (∀ {Δ : Context} {M M' T : Term},
      HasTypeF R Δ M T → Term.BetaStep M M' → HasTypeF R Δ M' T) ∧
    (∀ {Δ₁ Δ₂ : Context},
      IsLegalCtx true R Δ₁ → Context.BetaStep Δ₁ Δ₂ → IsLegalCtx true R Δ₂) := by
  classical
  have aux : ∀ isFCube Δ₀ M₀ T₀, HasType isFCube R Δ₀ M₀ T₀ → isFCube = true →
      (∀ (π : VarPerm) (N' : Term),
        Term.BetaStep (M₀.perm π) N' → HasType true R (Context.perm π Δ₀) N' (T₀.perm π)) ∧
      (∀ (π : VarPerm) (Δ' : Context),
        Context.BetaStep (Context.perm π Δ₀) Δ' → IsLegalCtx true R Δ') := by
    intro isFCube Δ₀ M₀ T₀ h
    induction h with
    | ax =>
      intro _
      refine ⟨fun π N' hstep ↦ ?_, fun π Δ' hstep ↦ ?_⟩
      · rw [Term.perm_sort] at hstep
        have aux_f : ∀ A B : Term, Term.BetaStep A B → A = Term.sort .star → False := by
          intro A B hs hA
          cases hs <;> exact absurd hA.symm (by first | exact Term.sort_ne_app _ _ _ |
            exact Term.sort_ne_bind _ _ _ _ _ _)
        exact absurd rfl (aux_f _ _ hstep)
      · rw [Context.perm_nil] at hstep; cases hstep
    | @weak Δ δ A B C D h₁ h₂ ih₁ ih₂ =>
      intro hfc
      obtain ⟨_, ih₁_ctx⟩ := ih₁ hfc
      obtain ⟨ih₂_term, _⟩ := ih₂ hfc
      refine ⟨fun π N' hstep ↦ ?_, fun π Δ' hstep ↦ ih₁_ctx π Δ' hstep⟩
      have h₁π : HasType true R ((Context.perm π Δ).snoc (Decl.perm π δ))
          (A.perm π) (B.perm π) := by
        subst hfc; rw [← Context.perm_snoc]; exact HasType.perm π h₁
      rw [Context.perm_snoc]
      exact hasType_weak_legal (hasType_isLegalCtx h₁π) (ih₂_term π N' hstep)
    | @start Δ x ρ A hnot hA hρ hdiam ihA ihρ =>
      intro hfc
      obtain ⟨ihA_term, ihA_ctx⟩ := ihA hfc
      refine ⟨fun π N' hstep ↦ ?_, fun π Δ' hstep ↦ ?_⟩
      · rw [Term.perm_var] at hstep
        have aux_f : ∀ A B : Term, Term.BetaStep A B → A = Term.var (π.apply x) → False := by
          intro A B hs hA
          cases hs <;> exact absurd hA.symm (by first | exact Term.var_ne_app _ _ _ |
            exact Term.var_ne_bind _ _ _ _ _ _)
        exact absurd rfl (aux_f _ _ hstep)
      · rw [Context.perm_snoc, Decl.perm_def] at hstep
        rcases context_betaStep_snoc_inv hstep with ⟨Δ'', rfl, hΔstep⟩ | ⟨δ₂, rfl, hδstep⟩
        · have hΔ''_leg := ihA_ctx π Δ'' hΔstep
          have hnot' : π.apply x ∉ Δ''.vars := by
            rw [← context_betaStep_vars_eq hΔstep, Context.mem_vars_perm_iff]; exact hnot
          have hAπ : HasTypeF R (Context.perm π Δ) (A.perm π) (Term.sort x.sort) := by
            subst hfc; simpa [Term.perm_sort] using HasType.perm π hA
          have hA'' := hasTypeF_ctx_betaStep_of_legal hAπ hΔstep hΔ''_leg
          have hρ'' : true = true → (Restriction.perm π ρ).Nonempty →
              ∀ b ∈ Restriction.perm π ρ, HasType true R Δ'' b (A.perm π) := by
            intro _ hne b hb
            rcases Restriction.mem_perm_iff.mp hb with ⟨b₀, hb₀, rfl⟩
            have hb₀π : HasTypeF R (Context.perm π Δ) (b₀.perm π) (A.perm π) := by
              subst hfc
              exact HasType.perm π (hρ rfl (Restriction.perm_nonempty_iff.mp hne) b₀ hb₀)
            exact hasTypeF_ctx_betaStep_of_legal hb₀π hΔstep hΔ''_leg
          exact hasType_isLegalCtx
            (.start hnot' (by simpa [VarPerm.sort_apply] using hA'') hρ'' (fun hc ↦ by cases hc))
        · have hnot' : π.apply x ∉ (Context.perm π Δ).vars := by
            simpa [Context.mem_vars_perm_iff] using hnot
          have hAπ : HasType true R (Context.perm π Δ) (A.perm π) (Term.sort x.sort) := by
            subst hfc; simpa [Term.perm_sort] using HasType.perm π hA
          cases hδstep with
          | @restr _ _ ρ' _ hrs =>
            have hρ' : true = true → ρ'.Nonempty →
                ∀ b ∈ ρ', HasType true R (Context.perm π Δ) b (A.perm π) := by
              intro _ _ b hb
              cases hrs with
              | @eraseInsert a a' ha hastep =>
                rcases Restriction.mem_perm_iff.mp ha with ⟨a₀, ha₀, rfl⟩
                have hne : ρ.Nonempty := ⟨a₀, ha₀⟩
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact (ihρ hfc hne a₀ ha₀ hfc).1 π b hastep
                · rcases Restriction.mem_perm_iff.mp (Finset.mem_erase.mp hb').2 with
                    ⟨b₀, hb₀, rfl⟩
                  subst hfc; exact HasType.perm π (hρ rfl hne b₀ hb₀)
            exact hasType_isLegalCtx (.start hnot'
              (by simpa [VarPerm.sort_apply] using hAπ) hρ' (fun hc ↦ by cases hc))
          | @type _ _ _ A' hAstep =>
            have hA'π := ihA_term π A' (by simpa [Term.perm_sort] using hAstep)
            rw [Term.perm_sort] at hA'π
            have hρ' : true = true → (Restriction.perm π ρ).Nonempty →
                ∀ b ∈ Restriction.perm π ρ, HasType true R (Context.perm π Δ) b A' := by
              intro _ hne b hb
              rcases Restriction.mem_perm_iff.mp hb with ⟨b₀, hb₀, rfl⟩
              have hb₀π : HasType true R (Context.perm π Δ) (b₀.perm π) (A.perm π) := by
                subst hfc
                exact HasType.perm π (hρ rfl (Restriction.perm_nonempty_iff.mp hne) b₀ hb₀)
              exact .conv hb₀π hA'π
                (fun _ ↦ RestrSat.of_betaConv_left
                  (Relation.EqvGen.symm (A.perm π) A' (Relation.EqvGen.rel (A.perm π) A' hAstep))
                  (RestrSat.refl_rdec hA'π.wellScoped.1 A'))
                (fun hc ↦ by cases hc)
            exact hasType_isLegalCtx (.start hnot'
              (by simpa [VarPerm.sort_apply] using hA'π) hρ' (fun hc ↦ by cases hc))
    | @pi Δ x ρ A B ς ς' hB hA hR ihB ihA =>
      intro hfc
      obtain ⟨ihB_term, ihB_ctx⟩ := ihB hfc
      obtain ⟨ihA_term, ihA_ctx⟩ := ihA hfc
      refine ⟨fun π N' hstep ↦ ?_, ihA_ctx⟩
      rw [Term.perm_bind, ← Restriction.perm_def] at hstep
      rw [Term.perm_sort]
      have hBπ : HasTypeF R (Context.perm π (Δ.snoc ⟨x, ρ, A⟩)) (B.perm π) (Term.sort ς) := by
        subst hfc; simpa [Term.perm_sort] using HasType.perm π hB
      have hAπ : HasTypeF R (Context.perm π Δ) (A.perm π) (Term.sort ς') := by
        subst hfc; simpa [Term.perm_sort] using HasType.perm π hA
      rcases Term.betaStep_bind_inv hstep with
        ⟨ρ', hρstep, rfl⟩ | ⟨A', hAstep, rfl⟩ | ⟨B', hBstep, rfl⟩
      · have hsnoc : Context.BetaStep (Context.perm π (Δ.snoc ⟨x, ρ, A⟩))
            ((Context.perm π Δ).snoc ⟨π.apply x, ρ', A.perm π⟩) := by
          rw [Context.perm_snoc, Decl.perm_def]
          exact context_betaStep_snoc_decl (.restr _ _ hρstep)
        exact .pi (hasTypeF_ctx_betaStep_of_legal hBπ hsnoc (ihB_ctx π _ hsnoc)) hAπ hR
      · have hsnoc : Context.BetaStep (Context.perm π (Δ.snoc ⟨x, ρ, A⟩))
            ((Context.perm π Δ).snoc ⟨π.apply x, Restriction.perm π ρ, A'⟩) := by
          rw [Context.perm_snoc, Decl.perm_def]
          exact context_betaStep_snoc_decl (.type _ _ hAstep)
        have hA' := ihA_term π A' hAstep
        rw [Term.perm_sort] at hA'
        exact .pi (hasTypeF_ctx_betaStep_of_legal hBπ hsnoc (ihB_ctx π _ hsnoc)) hA' hR
      · obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar (π.apply x).sort
          ((Context.perm π Δ).vars ∪ (B.perm π).freeVars ∪ B'.freeVars)
        have hzΔ : z ∉ (Context.perm π Δ).vars :=
          fun hm ↦ hz (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
        have hzB' : z ∉ B'.freeVars := fun hm ↦ hz (Finset.mem_union_right _ hm)
        have hB' := ihB_term (VarPerm.swap (π.apply x) z |>.comp π) (Term.swapVar (π.apply x) z B')
          (by rw [Term.perm_comp, ← Term.swapVar_def]; exact Term.betaStep_swapVar _ z hBstep)
        have hBπ' := hBπ
        rw [Context.perm_snoc, Decl.perm_def] at hBπ'
        rw [context_perm_comp_snoc_swap hBπ'.wellScoped.1 hzs hzΔ, Term.perm_sort] at hB'
        rw [Term.bind_alpha .pi (π.apply x) z hzs (Restriction.perm π ρ) (A.perm π) B'
          (Or.inr hzB')]
        exact .pi hB' hAπ hR
    | @lam Δ δ B' B ς hB' hPi ihB' ihPi =>
      intro hfc
      obtain ⟨ihB'_term, ihB'_ctx⟩ := ihB' hfc
      obtain ⟨ihPi_term, ihPi_ctx⟩ := ihPi hfc
      refine ⟨fun π N' hstep ↦ ?_, ihPi_ctx⟩
      rw [Term.perm_bind, ← Restriction.perm_def] at hstep
      have hB'π : HasTypeF R (Context.perm π (Δ.snoc δ)) (B'.perm π) (B.perm π) := by
        subst hfc; exact HasType.perm π hB'
      have hPiπ : HasTypeF R (Context.perm π Δ)
          (Term.bind .pi (π.apply δ.var) (Restriction.perm π δ.restr)
            (δ.type.perm π) (B.perm π)) (Term.sort ς) := by
        subst hfc
        simpa [Term.perm_bind, Term.perm_sort, ← Restriction.perm_def] using HasType.perm π hPi
      rcases Term.betaStep_bind_inv hstep with
        ⟨ρ', hρstep, rfl⟩ | ⟨A', hAstep, rfl⟩ | ⟨B'', hBstep, rfl⟩
      · have hsnoc : Context.BetaStep (Context.perm π (Δ.snoc δ))
            ((Context.perm π Δ).snoc ⟨π.apply δ.var, ρ', δ.type.perm π⟩) := by
          rw [Context.perm_snoc, Decl.perm_def]
          exact context_betaStep_snoc_decl (.restr _ _ hρstep)
        have hstepPi : Term.BetaStep
            (Term.bind .pi (π.apply δ.var) (Restriction.perm π δ.restr) (δ.type.perm π)
              (B.perm π))
            (Term.bind .pi (π.apply δ.var) ρ' (δ.type.perm π) (B.perm π)) := by
          cases hρstep with
          | eraseInsert ha hs => exact .bindRestrErase .pi _ _ _ ha hs
        have hPi' := ihPi_term π (Term.bind .pi (π.apply δ.var) ρ' (δ.type.perm π) (B.perm π))
          (by rw [Term.perm_bind, ← Restriction.perm_def]; exact hstepPi)
        rw [Term.perm_sort] at hPi'
        rw [Term.perm_bind, ← Restriction.perm_def]
        have hlam : HasType true R (Context.perm π Δ)
            (Term.bind .lam (π.apply δ.var) ρ' (δ.type.perm π) (B'.perm π))
            (Term.bind .pi (π.apply δ.var) ρ' (δ.type.perm π) (B.perm π)) :=
          .lam (δ := ⟨π.apply δ.var, ρ', δ.type.perm π⟩)
            (hasTypeF_ctx_betaStep_of_legal hB'π hsnoc (ihB'_ctx π _ hsnoc)) hPi'
        exact .conv hlam hPiπ
          (fun _ ↦ RestrSat.of_betaConv_left (Relation.EqvGen.rel _ _ hstepPi)
            (RestrSat.refl_rdec hPiπ.wellScoped.1 _))
          (fun hc ↦ by cases hc)
      · have hsnoc : Context.BetaStep (Context.perm π (Δ.snoc δ))
            ((Context.perm π Δ).snoc ⟨π.apply δ.var, Restriction.perm π δ.restr, A'⟩) := by
          rw [Context.perm_snoc, Decl.perm_def]
          exact context_betaStep_snoc_decl (.type _ _ hAstep)
        have hstepPi : Term.BetaStep
            (Term.bind .pi (π.apply δ.var) (Restriction.perm π δ.restr) (δ.type.perm π)
              (B.perm π))
            (Term.bind .pi (π.apply δ.var) (Restriction.perm π δ.restr) A' (B.perm π)) :=
          Term.BetaStep.bindType .pi (π.apply δ.var) (Restriction.perm π δ.restr) (B.perm π) hAstep
        have hPi' := ihPi_term π _
          (by rw [Term.perm_bind, ← Restriction.perm_def]; exact hstepPi)
        rw [Term.perm_sort] at hPi'
        rw [Term.perm_bind, ← Restriction.perm_def]
        have hlam : HasType true R (Context.perm π Δ)
            (Term.bind .lam (π.apply δ.var) (Restriction.perm π δ.restr) A' (B'.perm π))
            (Term.bind .pi (π.apply δ.var) (Restriction.perm π δ.restr) A' (B.perm π)) :=
          .lam (δ := ⟨π.apply δ.var, Restriction.perm π δ.restr, A'⟩)
            (hasTypeF_ctx_betaStep_of_legal hB'π hsnoc (ihB'_ctx π _ hsnoc)) hPi'
        exact .conv hlam hPiπ
          (fun _ ↦ RestrSat.of_betaConv_left (Relation.EqvGen.rel _ _ hstepPi)
            (RestrSat.refl_rdec hPiπ.wellScoped.1 _))
          (fun hc ↦ by cases hc)
      · obtain ⟨z, hzs, hz⟩ := Term.exists_freshVar (π.apply δ.var).sort
          ((Context.perm π Δ).vars ∪ (B'.perm π).freeVars ∪ B''.freeVars ∪ (B.perm π).freeVars)
        have hzΔ : z ∉ (Context.perm π Δ).vars := fun hm ↦
          hz (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
        have hzB'' : z ∉ B''.freeVars :=
          fun hm ↦ hz (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
        have hzB : z ∉ (B.perm π).freeVars := fun hm ↦ hz (Finset.mem_union_right _ hm)
        let π' := (VarPerm.swap (π.apply δ.var) z).comp π
        have hB'' := ihB'_term π' (Term.swapVar (π.apply δ.var) z B'')
          (by rw [Term.perm_comp, ← Term.swapVar_def]; exact Term.betaStep_swapVar _ z hBstep)
        have hB'π' := hB'π
        have hδeq : δ = ⟨δ.var, δ.restr, δ.type⟩ := Decl.ext rfl rfl rfl
        rw [Context.perm_snoc, Decl.perm_def] at hB'π'
        have hctx_eq : Context.perm π' (Δ.snoc δ) =
            (Context.perm π Δ).snoc ⟨z, Restriction.perm π δ.restr, δ.type.perm π⟩ := by
          conv_lhs => rw [hδeq]
          exact context_perm_comp_snoc_swap (by simpa [← hδeq] using hB'π'.wellScoped.1) hzs hzΔ
        rw [hctx_eq, Term.perm_comp, ← Term.swapVar_def] at hB''
        rw [Term.bind_alpha .lam (π.apply δ.var) z hzs (Restriction.perm π δ.restr)
          (δ.type.perm π) B'' (Or.inr hzB'')]
        have hPi_eq : Term.bind .pi (π.apply δ.var) (Restriction.perm π δ.restr)
            (δ.type.perm π) (B.perm π) =
            Term.bind .pi z (Restriction.perm π δ.restr) (δ.type.perm π)
              (Term.swapVar (π.apply δ.var) z (B.perm π)) :=
          Term.bind_alpha .pi _ z hzs _ _ _ (Or.inr hzB)
        rw [Term.perm_bind, ← Restriction.perm_def, hPi_eq]
        rw [hPi_eq] at hPiπ
        exact .lam (δ := ⟨z, Restriction.perm π δ.restr, δ.type.perm π⟩) hB'' hPiπ
    | @app Δ x ρ F A C B hF hA hsat ihF ihA =>
      intro hfc
      obtain ⟨ihF_term, ihF_ctx⟩ := ihF hfc
      obtain ⟨ihA_term, _⟩ := ihA hfc
      refine ⟨fun π N' hstep ↦ ?_, ihF_ctx⟩
      rw [Term.perm_app] at hstep
      rw [Term.perm_subst]
      have hFπ : HasTypeF R (Context.perm π Δ) (F.perm π)
          (Term.bind .pi (π.apply x) (Restriction.perm π ρ) (C.perm π) (B.perm π)) := by
        subst hfc
        simpa [Term.perm_bind, ← Restriction.perm_def] using HasType.perm π hF
      have hAπ : HasTypeF R (Context.perm π Δ) (A.perm π) (C.perm π) := by
        subst hfc; exact HasType.perm π hA
      have hsatπ : true = true → (Restriction.perm π ρ).Nonempty →
          RestrSat (rdec (Context.perm π Δ)) (A.perm π) (Restriction.perm π ρ) := by
        intro _ hne
        rw [rdec_perm]
        exact RestrSat.perm π (hsat hfc (Restriction.perm_nonempty_iff.mp hne))
      have hBsub : ∃ ς : CubeSort, HasTypeF R (Context.perm π Δ)
          ((B.perm π).subst (π.apply x) (A.perm π)) (Term.sort ς) := by
        have happ : HasTypeF R (Context.perm π Δ)
            (Term.app (F.perm π) (A.perm π)) ((B.perm π).subst (π.apply x) (A.perm π)) :=
          .app hFπ hAπ hsatπ
        rcases happ.correctness with heq | ⟨ς, hty⟩
        · exfalso
          rcases hFπ.noBox.2.2 with h1 | h1
          · exact absurd h1 (Term.sort_ne_bind _ _ _ _ _ _).symm
          · rw [Term.noBox_bind_iff] at h1
            have hnb := Term.noBox_subst h1.2.2 hAπ.noBox.2.1 (π.apply x)
            rw [heq] at hnb
            exact Term.not_noBox_sort_box hnb
        · exact ⟨ς, hty⟩
      rcases hBsub with ⟨ς', hBsub_ty⟩
      have aux_app : ∀ M N', Term.BetaStep M N' → M = Term.app (F.perm π) (A.perm π) →
          HasType true R (Context.perm π Δ) N' ((B.perm π).subst (π.apply x) (A.perm π)) := by
        intro M N' hs hM
        cases hs with
        | @beta y ρ₀ C₀ B₀ A₀ =>
          obtain ⟨heq1, rfl⟩ := Term.app_inj.mp hM
          rw [← heq1] at hFπ
          obtain ⟨z, B₁, ς, hzs, _, hzB₀, hB₀ty, hPiTy, hPisat⟩ := hFπ.lam_inv_fresh
          have hdom := hPisat.pi_inv_domain
          have hPiTyF : HasTypeF R (Context.perm π Δ)
              (Term.bind .pi z ρ₀ C₀ B₁) (Term.sort ς) := hPiTy
          obtain ⟨_, _, _, _, _, _, _, hC₀, _, _⟩ := hPiTyF.pi_inv_fresh
          have hA_C₀ : HasType true R (Context.perm π Δ) (A.perm π) C₀ :=
            .conv hAπ hC₀ (fun _ ↦ hdom.symm) (fun hc ↦ by cases hc)
          have hA_ρ₀ : ρ₀.Nonempty → RestrSat (rdec (Context.perm π Δ)) (A.perm π) ρ₀ := by
            intro hne
            exact hPisat.pi_inv_restr_left (hsatπ rfl (hPisat.pi_nonempty_iff.mp hne))
          rw [Context.snoc_eq_append] at hB₀ty
          have hsub := HasType.subst (Δ₁ := Context.perm π Δ) (Δ₂ := []) hB₀ty hA_C₀
            (fun _ hne ↦ hA_ρ₀ hne)
          rw [Context.subst_nil, List.append_nil,
            Term.subst_swapVar_fresh hzs B₀ (A.perm π) hzB₀] at hsub
          have hBsat := RestrSat.pi_inv_body hPisat (RestrSat.refl_rdec hAπ.wellScoped.1 (A.perm π))
          exact .conv hsub hBsub_ty (fun _ ↦ hBsat) (fun hc ↦ by cases hc)
        | @appL B_unused F' _ hFstep =>
          obtain ⟨rfl, rfl⟩ := Term.app_inj.mp hM
          have hF' := ihF_term π F' hFstep
          rw [Term.perm_bind, ← Restriction.perm_def] at hF'
          exact .app hF' hAπ hsatπ
        | @appR A_unused _ A' hAstep =>
          obtain ⟨rfl, rfl⟩ := Term.app_inj.mp hM
          have hA' := ihA_term π A' hAstep
          have hconvA : Term.BetaConv (A.perm π) A' := Relation.EqvGen.rel (A.perm π) A' hAstep
          have hsat' : true = true → (Restriction.perm π ρ).Nonempty →
              RestrSat (rdec (Context.perm π Δ)) A' (Restriction.perm π ρ) := by
            intro _ hne
            exact RestrSat.of_betaConv_left hconvA (hsatπ rfl hne)
          exact .conv (.app hFπ hA' hsat') hBsub_ty
            (fun _ ↦ RestrSat.of_betaConv_left
              (Term.betaConv_subst_right (B.perm π) (π.apply x) hconvA)
              (RestrSat.refl_rdec hBsub_ty.wellScoped.1 _))
            (fun hc ↦ by cases hc)
        | bindRestrErase _ _ _ _ _ _
        | bindType _ _ _ _ _ | bindBody _ _ _ _ _ =>
          exact absurd hM (Term.bind_ne_app _ _ _ _ _ _ _)
      exact aux_app (Term.app (F.perm π) (A.perm π)) N' hstep rfl
    | @conv Δ A B C ς hA hC hsat _ ihA ihC =>
      intro hfc
      obtain ⟨ihA_term, ihA_ctx⟩ := ihA hfc
      refine ⟨fun π N' hstep ↦ ?_, ihA_ctx⟩
      have hCπ : HasType true R (Context.perm π Δ) (C.perm π) (Term.sort ς) := by
        subst hfc; simpa [Term.perm_sort] using HasType.perm π hC
      refine .conv (ihA_term π N' hstep) hCπ (fun _ ↦ ?_) (fun hc ↦ by cases hc)
      rw [rdec_perm, ← Restriction.perm_singleton]
      exact RestrSat.perm π (hsat hfc)
  refine ⟨fun h hstep ↦ ?_, fun hleg hstep ↦ ?_⟩
  · have hres := (aux true _ _ _ h rfl).1 VarPerm.refl _ (by simpa using hstep)
    simpa [context_perm_refl_sr] using hres
  · obtain ⟨A, B, h⟩ := (isLegalCtx_def true R _).mp hleg
    exact (aux true _ _ _ h rfl).2 VarPerm.refl _ (by simpa [context_perm_refl_sr] using hstep)

/-- Context $\beta$-reduction preserves legality of $\mathsf{f}$-cube contexts. -/
theorem IsLegalCtx.betaStep {R : RuleSet} {Δ₁ Δ₂ : Context}
    (h : IsLegalCtx true R Δ₁) (hstep : Context.BetaStep Δ₁ Δ₂) : IsLegalCtx true R Δ₂ :=
  hasTypeF_subject_reduction_and_ctx_legal.2 h hstep

/-- One-step context $\beta$-reduction preserves `HasTypeF`. -/
theorem HasTypeF.ctx_betaStep {R : RuleSet} {Δ₁ Δ₂ : Context} {M T : Term}
    (h : HasTypeF R Δ₁ M T) (hstep : Context.BetaStep Δ₁ Δ₂) : HasTypeF R Δ₂ M T :=
  hasTypeF_ctx_betaStep_of_legal h hstep ((hasType_isLegalCtx h).betaStep hstep)

/-- Subject reduction for `HasTypeF`: $\beta$-reduction of a typable term preserves its type. -/
theorem HasTypeF.subject_reduction {R : RuleSet} {Δ : Context} {M M' T : Term}
    (h : HasTypeF R Δ M T) (hstep : Term.BetaStep M M') : HasTypeF R Δ M' T :=
  hasTypeF_subject_reduction_and_ctx_legal.1 h hstep

/-- Multi-step context $\beta$-reduction preserves `HasTypeF`. -/
theorem HasTypeF.ctx_multiBeta {R : RuleSet} {Δ₁ Δ₂ : Context} {M T : Term}
    (h : HasTypeF R Δ₁ M T) (hmulti : Context.MultiBeta Δ₁ Δ₂) :
    HasTypeF R Δ₂ M T := by
  induction hmulti with
  | refl => exact h
  | tail _ hstep ih => exact ih.ctx_betaStep hstep

/-- Multi-step subject reduction for `HasTypeF`. -/
theorem HasTypeF.subject_reduction_multi {R : RuleSet} {Δ : Context} {M M' T : Term}
    (h : HasTypeF R Δ M T) (hmulti : Term.MultiBeta M M') : HasTypeF R Δ M' T := by
  induction hmulti with
  | refl => exact h
  | tail _ hstep ih => exact ih.subject_reduction hstep

end

end Papers.arxiv_2405_00440
