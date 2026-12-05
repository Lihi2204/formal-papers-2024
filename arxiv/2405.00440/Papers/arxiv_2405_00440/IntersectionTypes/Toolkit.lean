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

public import Papers.arxiv_2405_00440.IntersectionTypes.Syntax
public import Papers.arxiv_2405_00440.Metatheory

import Mathlib.Data.Nat.Notation

/-!
# Section 4 Type-Building Toolkit (`exampleslem`) and Intersection Type Formation

This module formalizes the type-building toolkit of Lemma `exampleslem` (Items 1--6) and
intersection-type formation from Section 4 of `arXiv:2405.00440`.

## Main declarations

- `Papers.arxiv_2405_00440.hasTypeF3_var_of_mem`,
  `Papers.arxiv_2405_00440.hasTypeF_var_of_mem`,
  `Papers.arxiv_2405_00440.hasTypeF_var_type_of_mem`: variable lookup in legal contexts
  (`examtypestart`).
- `Papers.arxiv_2405_00440.hasTypeF_starPow`,
  `Papers.arxiv_2405_00440.hasTypeF_projTerm`,
  `Papers.arxiv_2405_00440.hasTypeF_zVar_singleton`,
  `Papers.arxiv_2405_00440.isLegalCtx_singleton_declZ`,
  `Papers.arxiv_2405_00440.isLegalCtx_singleton_declY`,
  `Papers.arxiv_2405_00440.isLegalCtx_snoc_declY`,
  `Papers.arxiv_2405_00440.isLegalCtx_snoc_declZ`,
  `Papers.arxiv_2405_00440.isLegalCtx_snoc_ofVar`: typing of $*_i$, $P_{i,q}$, and $z_q^j$,
  and context-legality constructors (`lem:typing-P`, `examtype5`).
- `Papers.arxiv_2405_00440.hasTypeF_arrow`,
  `Papers.arxiv_2405_00440.hasTypeF_overline`,
  `Papers.arxiv_2405_00440.hasTypeF_overlinePow`,
  `Papers.arxiv_2405_00440.hasTypeF_tilde`,
  `Papers.arxiv_2405_00440.hasTypeF_underline`,
  `Papers.arxiv_2405_00440.hasTypeF_underlineSub`: function-type and shorthand formation
  (`examtypelast3p`, `examtypelast2`).
- `Papers.arxiv_2405_00440.hasTypeF_appList_starPow_of_list`,
  `Papers.arxiv_2405_00440.hasTypeF_appList_starPow_prefix`,
  `Papers.arxiv_2405_00440.hasTypeF_appList_starPow`,
  `Papers.arxiv_2405_00440.hasTypeF3_zVar_app_yOrOverline`: iterated application to $*_q$
  (`examtypelast`, `examtypeappn`).
- `Papers.arxiv_2405_00440.hasTypeF_interType`,
  `Papers.arxiv_2405_00440.hasTypeF3_interType`: formation of $\mathsf{f}$-cube intersection
  types $\bigcap^{\cdot}\{A_1,\dots,A_q\}$.

## Source correspondence

Corresponds to `main.tex` (Section `sec4`, Definition of
Intersection Types in the $\mathsf{f}$-cube, and Lemma `exampleslem`, Items 1--6).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-! ### Context Lookup and Variable Introduction (`examtypestart`) -/

private lemma hasTypeF3_iff {R : RuleSet} {Δ : Context} {A B C : Term} :
    HasTypeF3 R Δ A B C ↔ HasTypeF R Δ A B ∧ HasTypeF R Δ B C :=
  Iff.of_eq (hasType3_def true R Δ A B C)

/-- Item 2 (`examtypestart`) of Lemma `exampleslem`: if $\Delta$ is legal and
$(u^\varsigma\,\rho : A) \in \Delta$, then $\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}} u^\varsigma :
A : \varsigma$. -/
theorem hasTypeF3_var_of_mem {R : RuleSet} {Δ : Context} {u : Var} {ρ : Restriction} {A : Term}
    (hlegal : IsLegalCtx true R Δ) (hmem : ⟨u, ρ, A⟩ ∈ Δ) :
    HasTypeF3 R Δ (Term.var u) A (Term.sort u.sort) := by
  rw [hasTypeF3_iff]
  induction Δ using List.reverseRecOn with
  | nil => cases hmem
  | append_singleton Δ δ ih =>
    rw [← Context.snoc_eq_append] at hlegal ⊢
    obtain ⟨M, T, htop⟩ := (isLegalCtx_def true R (Context.snoc Δ δ)).mp hlegal
    obtain ⟨hnot, hδtype, hδrestr, _⟩ := htop.snoc_inv
    have hΔlegal : IsLegalCtx true R Δ := hasType_isLegalCtx hδtype
    rcases List.mem_append.mp hmem with hmemΔ | hmemδ
    · obtain ⟨h1, h2⟩ := ih hΔlegal hmemΔ
      exact ⟨hasType_weak_legal hlegal h1, hasType_weak_legal hlegal h2⟩
    · simp only [List.mem_singleton] at hmemδ
      obtain rfl : δ = ⟨u, ρ, A⟩ := hmemδ.symm
      exact ⟨.start hnot hδtype hδrestr (fun hc ↦ by cases hc),
        hasType_weak_legal hlegal hδtype⟩

/-- Variable typing extracted from context membership in a legal context. -/
theorem hasTypeF_var_of_mem {R : RuleSet} {Δ : Context} {u : Var} {ρ : Restriction} {A : Term}
    (hlegal : IsLegalCtx true R Δ) (hmem : ⟨u, ρ, A⟩ ∈ Δ) :
    HasTypeF R Δ (Term.var u) A :=
  (hasTypeF3_iff.mp (hasTypeF3_var_of_mem hlegal hmem)).1

/-- Type-correctness extracted from context membership in a legal context. -/
theorem hasTypeF_var_type_of_mem {R : RuleSet} {Δ : Context} {u : Var} {ρ : Restriction}
    {A : Term} (hlegal : IsLegalCtx true R Δ) (hmem : ⟨u, ρ, A⟩ ∈ Δ) :
    HasTypeF R Δ A (Term.sort u.sort) :=
  (hasTypeF3_iff.mp (hasTypeF3_var_of_mem hlegal hmem)).2

/-- Extending a legal context $\Delta$ by an unrestricted declaration $x\,\diamond : A$ preserves
context legality when $x \notin \mathrm{vars}(\Delta)$ and $\Delta \vdash A : x.\mathrm{sort}$. -/
theorem isLegalCtx_snoc_ofVar {R : RuleSet} {Δ : Context} {x : Var} {A : Term}
    (hx : x ∉ Δ.vars) (hA : HasTypeF R Δ A (Term.sort x.sort)) :
    IsLegalCtx true R (Δ.snoc (Decl.ofVar x A)) := by
  rw [Decl.ofVar_def]
  exact hasType_isLegalCtx (.start hx hA
    (fun _ hne ↦ by rcases hne with ⟨_, hb⟩; exact absurd hb (Finset.notMem_empty _))
    (fun hc ↦ by cases hc))

/-- Typing of a `yVar j` variable from membership `declY j ∈ Δ` in a legal context. -/
theorem hasTypeF_yVar_of_mem {R : RuleSet} {Δ : Context} (hlegal : IsLegalCtx true R Δ)
    {j : ℕ} (hy : declY j ∈ Δ) :
    HasTypeF R Δ (Term.var (yVar j)) (Term.sort .star) := by
  have hy_mem : ⟨yVar j, diamond, Term.sort .star⟩ ∈ Δ := by
    rwa [← Decl.ofVar_def, ← declY_def]
  exact hasTypeF_var_of_mem hlegal hy_mem

/-- Typing of a `zVar j q` variable from membership `declZ j q ∈ Δ` in a legal context. -/
theorem hasTypeF_zVar_of_mem {R : RuleSet} {Δ : Context} (hlegal : IsLegalCtx true R Δ)
    {j q : ℕ} (hz : declZ j q ∈ Δ) :
    HasTypeF R Δ (Term.var (zVar j q)) (starPow q) := by
  have hz_mem : ⟨zVar j q, restrProj q, starPow q⟩ ∈ Δ := by
    rwa [← declZ_def]
  exact hasTypeF_var_of_mem hlegal hz_mem

/-! ### Iterated Star Kinds, Projections, and Context Legality (`lem:typing-P`, `examtype5`) -/

/-- Item 1 (`lem:typing-P`, `examtype5`) of Lemma `exampleslem`, part 1:
$\varepsilon \vdash^{\mathbfit{R}}_{\mathsf{f}} *_i : \square$ under `R.HasHigherOrder`. -/
theorem hasTypeF_starPow {R : RuleSet} (hR : R.HasHigherOrder) (i : ℕ) :
    HasTypeF R [] (starPow i) (Term.sort .box) := by
  induction i with
  | zero => rw [starPow_zero]; exact .ax
  | succ i ih =>
    rw [starPow_succ, arrow_eq_bind (w := Var.box 0) (by simp [Term.tsort_def]) (by simp)]
    have hleg : IsLegalCtx true R (Context.snoc [] ⟨Var.box 0, diamond, Term.sort .star⟩) := by
      rw [← Decl.ofVar_def]
      exact isLegalCtx_snoc_ofVar (Δ := []) (by simp) .ax
    exact .pi (hasType_weak_legal hleg ih) .ax hR.box_box_mem

/-- Weakened typing of $*_i : \square$ in any legal context $\Delta$. -/
theorem hasTypeF_starPow_of_legal {R : RuleSet} (hR : R.HasHigherOrder) {Δ : Context}
    (hlegal : IsLegalCtx true R Δ) (i : ℕ) :
    HasTypeF R Δ (starPow i) (Term.sort .box) :=
  HasType.weak_right_append (Δ₁ := []) (Δ₂ := Δ) (hasTypeF_starPow hR i) hlegal

private lemma isLegalCtx_append_ofVar_star {R : RuleSet} :
    ∀ (xs : List Var) (Δ : Context),
      IsLegalCtx true R Δ →
      xs.Nodup →
      (∀ x ∈ xs, x.sort = .box) →
      (∀ x ∈ xs, x ∉ Δ.vars) →
      IsLegalCtx true R (Δ ++ xs.map fun x ↦ Decl.ofVar x (Term.sort .star)) := by
  intro xs
  induction xs with
  | nil => intro Δ hleg _ _ _; simpa using hleg
  | cons x xs ih =>
    intro Δ hleg hnod hsort hnot
    rw [List.nodup_cons] at hnod
    simp only [List.mem_cons, forall_eq_or_imp] at hsort hnot
    have hstar : HasTypeF R Δ (Term.sort .star) (Term.sort x.sort) := by
      rw [hsort.1]
      exact HasType.weak_right_append (Δ₁ := []) (Δ₂ := Δ) .ax hleg
    have hleg' : IsLegalCtx true R (Δ.snoc (Decl.ofVar x (Term.sort .star))) :=
      isLegalCtx_snoc_ofVar hnot.1 hstar
    have hnot' : ∀ y ∈ xs, y ∉ (Δ.snoc (Decl.ofVar x (Term.sort .star))).vars := by
      intro y hy hm
      rw [Context.vars_snoc, Decl.ofVar_var, Finset.mem_insert] at hm
      rcases hm with rfl | hmΔ
      · exact hnod.1 hy
      · exact hnot.2 y hy hmΔ
    simpa [Context.snoc_eq_append, List.append_assoc] using
      ih (Δ.snoc (Decl.ofVar x (Term.sort .star))) hleg' hnod.2 hsort.2 hnot'

private lemma hasTypeF_foldr_lam_star {R : RuleSet} (hR : R.HasHigherOrder) :
    ∀ (xs : List Var) (Δ : Context) (body : Term),
      IsLegalCtx true R Δ →
      xs.Nodup →
      (∀ x ∈ xs, x.sort = .box) →
      (∀ x ∈ xs, x ∉ Δ.vars) →
      HasTypeF R (Δ ++ xs.map fun x ↦ Decl.ofVar x (Term.sort .star)) body (Term.sort .star) →
      HasTypeF R Δ
        (xs.foldr (fun x acc ↦ Term.bind .lam x diamond (Term.sort .star) acc) body)
        (starPow xs.length) := by
  intro xs
  induction xs with
  | nil => intro Δ body _ _ _ _ hbody; simpa using hbody
  | cons x xs ih =>
    intro Δ body hleg hnod hsort hnot hbody
    rw [List.nodup_cons] at hnod
    simp only [List.mem_cons, forall_eq_or_imp] at hsort hnot
    simp only [List.foldr_cons, List.length_cons]
    have hstar : HasTypeF R Δ (Term.sort .star) (Term.sort x.sort) := by
      rw [hsort.1]
      exact HasType.weak_right_append (Δ₁ := []) (Δ₂ := Δ) .ax hleg
    have hleg' : IsLegalCtx true R (Δ.snoc (Decl.ofVar x (Term.sort .star))) :=
      isLegalCtx_snoc_ofVar hnot.1 hstar
    have hnot' : ∀ y ∈ xs, y ∉ (Δ.snoc (Decl.ofVar x (Term.sort .star))).vars := by
      intro y hy hm
      rw [Context.vars_snoc, Decl.ofVar_var, Finset.mem_insert] at hm
      rcases hm with rfl | hmΔ
      · exact hnod.1 hy
      · exact hnot.2 y hy hmΔ
    have hbody' : HasTypeF R
        ((Δ.snoc (Decl.ofVar x (Term.sort .star))) ++
          xs.map fun y ↦ Decl.ofVar y (Term.sort .star))
        body (Term.sort .star) := by
      simpa [Context.snoc_eq_append, List.append_assoc] using hbody
    have ih_res := ih (Δ.snoc (Decl.ofVar x (Term.sort .star)))
      body hleg' hnod.2 hsort.2 hnot' hbody'
    rw [Decl.ofVar_def] at ih_res
    have hpi : HasTypeF R Δ
        (Term.bind .pi x diamond (Term.sort .star) (starPow xs.length))
        (Term.sort .box) := by
      rw [← arrow_eq_bind (w := x) (by simp [hsort.1, Term.tsort_def]) (by simp), ← starPow_succ]
      exact hasTypeF_starPow_of_legal hR hleg (xs.length + 1)
    rw [starPow_succ, arrow_eq_bind (w := x) (by simp [hsort.1, Term.tsort_def]) (by simp)]
    exact .lam (δ := ⟨x, diamond, Term.sort .star⟩) ih_res hpi

/-- Item 1 (`lem:typing-P`, `examtype5`) of Lemma `exampleslem`, part 2:
$\varepsilon \vdash^{\mathbfit{R}}_{\mathsf{f}} P_{i,q} : *_q$ for $1 \le i \le q$. -/
theorem hasTypeF_projTerm {R : RuleSet} (hR : R.HasHigherOrder) {i q : ℕ}
    (hi1 : 1 ≤ i) (hiq : i ≤ q) :
    HasTypeF R [] (projTerm i q) (starPow q) := by
  let xs : List Var := (List.range q).map fun k ↦ xVar (k + 1)
  have hlen : xs.length = q := by simp [xs]
  have hnod : xs.Nodup :=
    List.Nodup.map (fun a b h ↦ by have := xVar_inj.mp h; omega) List.nodup_range
  have hsort : ∀ x ∈ xs, x.sort = .box := by
    intro x hx
    simp only [xs, List.mem_map] at hx
    rcases hx with ⟨k, _, rfl⟩
    simp
  let Δ₁ : Context := [] ++ xs.map fun x ↦ Decl.ofVar x (Term.sort .star)
  have hleg₁ : IsLegalCtx true R Δ₁ :=
    isLegalCtx_append_ofVar_star xs [] (isLegalCtx_nil true R) hnod hsort (by simp)
  have hxmem : xVar i ∈ xs := by
    simp only [xs, List.mem_map, List.mem_range]
    exact ⟨i - 1, by omega, by congr 1; omega⟩
  have hmem : ⟨xVar i, diamond, Term.sort .star⟩ ∈ Δ₁ := by
    rw [← Decl.ofVar_def]
    simp only [Δ₁, List.nil_append, List.mem_map]
    exact ⟨xVar i, hxmem, rfl⟩
  have hvar : HasTypeF R Δ₁ (Term.var (xVar i)) (Term.sort .star) :=
    hasTypeF_var_of_mem hleg₁ hmem
  have hres := hasTypeF_foldr_lam_star hR xs [] (Term.var (xVar i))
    (isLegalCtx_nil true R) hnod hsort (by simp) hvar
  have hproj : projTerm i q =
      xs.foldr (fun x acc ↦ Term.bind .lam x diamond (Term.sort .star) acc)
        (Term.var (xVar i)) := by
    simp [projTerm_def, xs, List.foldr_map]
  rw [hproj, ← hlen]
  exact hres

/-- Weakened typing of $P_{i,q} : *_q$ in any legal context $\Delta$. -/
theorem hasTypeF_projTerm_of_legal {R : RuleSet} (hR : R.HasHigherOrder) {Δ : Context}
    (hlegal : IsLegalCtx true R Δ) {i q : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ q) :
    HasTypeF R Δ (projTerm i q) (starPow q) :=
  HasType.weak_right_append (Δ₁ := []) (Δ₂ := Δ) (hasTypeF_projTerm hR hi1 hiq) hlegal

/-- Chained weakened typing $\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}} P_{i,q} : *_q : \square$
in any legal context $\Delta$. -/
theorem hasTypeF3_projTerm_of_legal {R : RuleSet} (hR : R.HasHigherOrder) {Δ : Context}
    (hlegal : IsLegalCtx true R Δ) {i q : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ q) :
    HasTypeF3 R Δ (projTerm i q) (starPow q) (Term.sort .box) :=
  hasTypeF3_iff.mpr
    ⟨hasTypeF_projTerm_of_legal hR hlegal hi1 hiq, hasTypeF_starPow_of_legal hR hlegal q⟩

/-- Item 1 (`lem:typing-P`, `examtype5`) of Lemma `exampleslem`, part 3:
$\delta^{z_q^j} \vdash^{\mathbfit{R}}_{\mathsf{f}} z_q^j : *_q$ for $q \ge 1$. -/
theorem hasTypeF_zVar_singleton {R : RuleSet} (hR : R.HasHigherOrder) (j : ℕ) {q : ℕ}
    (hq : 0 < q) :
    HasTypeF R [declZ j q] (Term.var (zVar j q)) (starPow q) := by
  cases q with
  | zero => exact absurd hq (Nat.not_lt_zero 0)
  | succ q' =>
    have hctx : ([declZ j (q' + 1)] : Context) = Context.snoc [] (declZ j (q' + 1)) := by
      simp [Context.snoc_eq_append]
    rw [hctx, declZ_def]
    refine .start (by simp) (by rw [zVar_sort]; exact hasTypeF_starPow hR (q' + 1))
      (fun _ _ b hb ↦ ?_) (fun hc ↦ by cases hc)
    rcases mem_restrProj_iff.mp hb with ⟨i, hi1, hiq, rfl⟩
    exact hasTypeF_projTerm hR hi1 hiq

/-- The singleton context $[\delta^{z_q^j}]$ is legal for $q \ge 1$. -/
theorem isLegalCtx_singleton_declZ {R : RuleSet} (hR : R.HasHigherOrder) (j : ℕ) {q : ℕ}
    (hq : 0 < q) :
    IsLegalCtx true R [declZ j q] :=
  hasType_isLegalCtx (hasTypeF_zVar_singleton hR j hq)

/-- Extending a legal context $\Delta$ by $\delta^{y_j}$ preserves legality when
$y_j \notin \mathrm{vars}(\Delta)$. -/
theorem isLegalCtx_snoc_declY {R : RuleSet} {Δ : Context} (hlegal : IsLegalCtx true R Δ)
    {j : ℕ} (hj : yVar j ∉ Δ.vars) :
    IsLegalCtx true R (Δ.snoc (declY j)) := by
  rw [declY_def]
  refine isLegalCtx_snoc_ofVar hj ?_
  rw [yVar_sort]
  exact HasType.weak_right_append (Δ₁ := []) (Δ₂ := Δ) .ax hlegal

/-- The singleton context $[\delta^{y_j}]$ is legal. -/
theorem isLegalCtx_singleton_declY {R : RuleSet} (j : ℕ) :
    IsLegalCtx true R [declY j] := by
  have hctx : ([declY j] : Context) = Context.snoc [] (declY j) := by
    simp [Context.snoc_eq_append]
  rw [hctx]
  exact isLegalCtx_snoc_declY (isLegalCtx_nil true R) (by simp)

/-- Extending a legal context $\Delta$ by $\delta^{z_q^j}$ ($q \ge 1$) preserves legality when
$z_q^j \notin \mathrm{vars}(\Delta)$. -/
theorem isLegalCtx_snoc_declZ {R : RuleSet} (hR : R.HasHigherOrder) {Δ : Context}
    (hlegal : IsLegalCtx true R Δ) {j q : ℕ} (hq : 0 < q) (hz : zVar j q ∉ Δ.vars) :
    IsLegalCtx true R (Δ.snoc (declZ j q)) := by
  cases q with
  | zero => exact absurd hq (Nat.not_lt_zero 0)
  | succ q' =>
    rw [declZ_def]
    refine hasType_isLegalCtx (.start hz
      (by rw [zVar_sort]; exact hasTypeF_starPow_of_legal hR hlegal (q' + 1))
      (fun _ _ b hb ↦ ?_) (fun hc ↦ by cases hc))
    rcases mem_restrProj_iff.mp hb with ⟨i, hi1, hiq, rfl⟩
    exact hasTypeF_projTerm_of_legal hR hlegal hi1 hiq

/-! ### Arrow Types and Shorthand Formation (`examtypelast3p`, `examtypelast2`) -/

/-- Item 5 (`examtypelast3p`) of Lemma `exampleslem`: if $\Delta \vdash A : *$ and
$\Delta \vdash B : *$, then $\Delta \vdash A \to B : *$. -/
theorem hasTypeF_arrow {R : RuleSet} {Δ : Context} {A B : Term}
    (hA : HasTypeF R Δ A (Term.sort .star)) (hB : HasTypeF R Δ B (Term.sort .star)) :
    HasTypeF R Δ (arrow A B) (Term.sort .star) := by
  have hsh : A.sharp = 1 := by
    have h := HasTypeF.sharp_eq hA
    rw [Term.sharp_sort, CubeSort.sharp_star] at h
    omega
  have hts : A.tsort = .star := Term.tsort_eq_star hsh
  let w := Term.freshVar .star (Δ.vars ∪ B.freeVars)
  have hws : w.sort = .star := Term.sort_freshVar .star _
  have hwΔ : w ∉ Δ.vars := fun hm ↦
    Term.freshVar_not_mem .star (Δ.vars ∪ B.freeVars) (Finset.mem_union_left _ hm)
  have hwB : w ∉ B.freeVars := fun hm ↦
    Term.freshVar_not_mem .star (Δ.vars ∪ B.freeVars) (Finset.mem_union_right _ hm)
  rw [arrow_eq_bind (hws.trans hts.symm) hwB]
  have hleg : IsLegalCtx true R (Δ.snoc ⟨w, diamond, A⟩) := by
    rw [← Decl.ofVar_def w A]
    exact isLegalCtx_snoc_ofVar hwΔ (by rwa [hws])
  exact .pi (hasType_weak_legal hleg hB) hA R.star_mem

/-- Formation of $\overline{A} = A \to A : *$. -/
theorem hasTypeF_overline {R : RuleSet} {Δ : Context} {A : Term}
    (hA : HasTypeF R Δ A (Term.sort .star)) :
    HasTypeF R Δ (overline A) (Term.sort .star) := by
  rw [overline_def]; exact hasTypeF_arrow hA hA

/-- Item 6 (`examtypelast2`) of Lemma `exampleslem`, part 1:
$\Delta \vdash \overline{A}^i : *$ when $\Delta \vdash A : *$. -/
theorem hasTypeF_overlinePow {R : RuleSet} {Δ : Context} {A : Term}
    (hA : HasTypeF R Δ A (Term.sort .star)) (i : ℕ) :
    HasTypeF R Δ (overlinePow A i) (Term.sort .star) := by
  induction i with
  | zero => rw [overlinePow_zero]; exact hA
  | succ i ih => rw [overlinePow_succ]; exact hasTypeF_overline ih

/-- Item 6 (`examtypelast2`) of Lemma `exampleslem`, part 2:
$\Delta \vdash \widetilde{A} : *$ when $\Delta \vdash A : *$. -/
theorem hasTypeF_tilde {R : RuleSet} {Δ : Context} {A : Term}
    (hA : HasTypeF R Δ A (Term.sort .star)) :
    HasTypeF R Δ (tilde A) (Term.sort .star) := by
  rw [tilde_def]; exact hasTypeF_arrow (hasTypeF_overline hA) hA

/-- Formation of $\underline{A} = A \to \widetilde{A} : *$. -/
theorem hasTypeF_underline {R : RuleSet} {Δ : Context} {A : Term}
    (hA : HasTypeF R Δ A (Term.sort .star)) :
    HasTypeF R Δ (underline A) (Term.sort .star) := by
  rw [underline_def]; exact hasTypeF_arrow hA (hasTypeF_tilde hA)

/-- Item 6 (`examtypelast2`) of Lemma `exampleslem`, part 3:
$\Delta \vdash \underline{A}_i : *$ when $\Delta \vdash A : *$. -/
theorem hasTypeF_underlineSub {R : RuleSet} {Δ : Context} {A : Term}
    (hA : HasTypeF R Δ A (Term.sort .star)) (i : ℕ) :
    HasTypeF R Δ (underlineSub A i) (Term.sort .star) := by
  induction i with
  | zero => rw [underlineSub_zero]; exact hA
  | succ i ih => rw [underlineSub_succ]; exact hasTypeF_underline ih

/-! ### Iterated Applications to Star Kinds (`examtypelast`, `examtypeappn`) -/

private lemma hasTypeF_appList_starPow_of_list_aux {R : RuleSet} {Δ : Context} :
    ∀ (Bs : List Term) (q : ℕ) (A : Term),
      HasTypeF R Δ A (starPow q) → Bs.length ≤ q →
      (∀ B ∈ Bs, HasTypeF R Δ B (Term.sort .star)) →
      HasTypeF R Δ (appList A Bs) (starPow (q - Bs.length)) := by
  intro Bs
  induction Bs with
  | nil => intro q A hA _ _; simpa using hA
  | cons B Bs ih =>
    intro q A hA hlen hBs
    simp only [List.length_cons] at hlen ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at hBs
    cases q with
    | zero => omega
    | succ q' =>
      rw [starPow_succ, arrow_def] at hA
      have happ : HasTypeF R Δ (Term.app A B) (starPow q') := by
        have h := HasType.app hA hBs.1 (fun _ hne ↦ by
          rcases hne with ⟨_, hb⟩; exact absurd hb (Finset.notMem_empty _))
        simpa using h
      have res := ih q' (Term.app A B) happ (by omega) hBs.2
      simpa [appList_cons, show q' + 1 - (Bs.length + 1) = q' - Bs.length by omega] using res

/-- List-based iterated application typing $\Delta \vdash A\,B_1\cdots B_k : *_{q - k}$ when
$\Delta \vdash A : *_q$, $k \le q$, and $\Delta \vdash B_i : *$. -/
theorem hasTypeF_appList_starPow_of_list {R : RuleSet} {Δ : Context} {q : ℕ} (hq : 0 < q)
    {A : Term} (hA : HasTypeF R Δ A (starPow q)) {Bs : List Term} (hlen : Bs.length ≤ q)
    (hBs : ∀ B ∈ Bs, HasTypeF R Δ B (Term.sort .star)) :
    HasTypeF R Δ (appList A Bs) (starPow (q - Bs.length)) := by
  cases q with
  | zero => exact absurd hq (Nat.not_lt_zero 0)
  | succ q' => exact hasTypeF_appList_starPow_of_list_aux Bs (q' + 1) A hA hlen hBs

/-- Prefix form of iterated application typing $\Delta \vdash A\,B_0\cdots B_{k-1} : *_{q - k}$ for
$k \le q$. -/
theorem hasTypeF_appList_starPow_prefix {R : RuleSet} {Δ : Context} {q : ℕ} (hq : 0 < q)
    {A : Term} (hA : HasTypeF R Δ A (starPow q)) (B : ℕ → Term) {k : ℕ} (hk : k ≤ q)
    (hB : ∀ m < k, HasTypeF R Δ (B m) (Term.sort .star)) :
    HasTypeF R Δ (appList A ((List.range k).map B)) (starPow (q - k)) := by
  have h := hasTypeF_appList_starPow_of_list hq hA (Bs := (List.range k).map B)
    (by simpa using hk) fun t ht ↦ by
    simp only [List.mem_map, List.mem_range] at ht
    rcases ht with ⟨m, hm, rfl⟩
    exact hB m hm
  simpa using h

/-- Item 4 (`examtypelast`) of Lemma `exampleslem`: if $q \in \mathbb{N}_1$,
$\Delta \vdash A : *_q$, and $\Delta \vdash B_i : *$ for $i < q$, then for $j < q$,
$\Delta \vdash A\,B_0\cdots B_j : *_{q - (j + 1)}$. -/
theorem hasTypeF_appList_starPow {R : RuleSet} {Δ : Context} {q : ℕ} (hq : 0 < q)
    {A : Term} (hA : HasTypeF R Δ A (starPow q)) (B : ℕ → Term)
    (hB : ∀ i < q, HasTypeF R Δ (B i) (Term.sort .star)) {j : ℕ} (hj : j < q) :
    HasTypeF R Δ (appList A ((List.range (j + 1)).map B)) (starPow (q - (j + 1))) :=
  hasTypeF_appList_starPow_prefix hq hA B (by omega) fun m hm ↦ hB m (by omega)

/-- Item 3 (`examtypeappn`) of Lemma `exampleslem`: in a legal context $\Delta$ containing
$\delta^{z_i^j}$ and $\delta^{y_{u(l)}}$ for each $l \in \mathrm{Fin}\,n$ ($1 \le n \le i$), if
each $A_l \in \{y_{u(l)}, \overline{y_{u(l)}}\}$, then
$\Delta \vdash z_i^j\,A_0\cdots A_{n-1} : *_{i - n} : \square$. -/
theorem hasTypeF3_zVar_app_yOrOverline {R : RuleSet} (hR : R.HasHigherOrder) {j i n : ℕ}
    (hi : 0 < i) (hn1 : 1 ≤ n) (hni : n ≤ i) (u : Fin n → ℕ) (A : Fin n → Term)
    (hA : ∀ l : Fin n,
      A l = Term.var (yVar (u l)) ∨ A l = overline (Term.var (yVar (u l))))
    {Δ : Context} (hlegal : IsLegalCtx true R Δ) (hz : declZ j i ∈ Δ)
    (hy : ∀ l : Fin n, declY (u l) ∈ Δ) :
    HasTypeF3 R Δ (appList (Term.var (zVar j i)) (List.ofFn A)) (starPow (i - n))
      (Term.sort .box) := by
  cases n with
  | zero => exact absurd hn1 (Nat.not_succ_le_zero 0)
  | succ n' =>
    rw [hasTypeF3_iff]
    have hz_ty : HasTypeF R Δ (Term.var (zVar j i)) (starPow i) :=
      hasTypeF_zVar_of_mem hlegal hz
    have hBs : ∀ B ∈ List.ofFn A, HasTypeF R Δ B (Term.sort .star) := by
      intro B hB
      rcases List.mem_ofFn.mp hB with ⟨l, rfl⟩
      have hy_ty : HasTypeF R Δ (Term.var (yVar (u l))) (Term.sort .star) :=
        hasTypeF_yVar_of_mem hlegal (hy l)
      rcases hA l with h1 | h2
      · rw [h1]; exact hy_ty
      · rw [h2]; exact hasTypeF_overline hy_ty
    have hleft := hasTypeF_appList_starPow_of_list hi hz_ty (Bs := List.ofFn A)
      (by simpa using hni) hBs
    simp only [List.length_ofFn] at hleft
    exact ⟨hleft, hasTypeF_starPow_of_legal hR hlegal (i - (n' + 1))⟩

/-! ### Intersection Type Formation (`sec4`) -/

private lemma exists_fresh_zVar (q : ℕ) (S : Finset Var) : ∃ j : ℕ, zVar j q ∉ S := by
  classical
  let ids : Finset ℕ := S.image fun v ↦ (Nat.unpair (Nat.unpair v.idx).2).1
  obtain ⟨l, hl⟩ := Quot.exists_rep ids.1
  refine ⟨freshNat l, fun hm ↦ ?_⟩
  have him : (Nat.unpair (Nat.unpair (zVar (freshNat l) q).idx).2).1 ∈ ids :=
    Finset.mem_image.mpr ⟨zVar (freshNat l) q, hm, rfl⟩
  have hidx : (Nat.unpair (Nat.unpair (zVar (freshNat l) q).idx).2).1 = freshNat l := by
    simp [zVar_def, Nat.unpair_pair]
  rw [hidx] at him
  have hmult : freshNat l ∈ ids.1 := him
  have hcoe : (l : Multiset ℕ) = ids.1 := hl
  rw [← hcoe, Multiset.mem_coe] at hmult
  exact freshNat_not_mem l hmult

/-- Well-typedness of $\mathsf{f}$-cube intersection types: if $A_1, \dots, A_q$ ($q \ge 1$) all
have type $*$ in $\Delta$ and `R.HasHigherOrder`, then
$\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}} \bigcap^{\cdot}\{A_1, \dots, A_q\} : *$. -/
theorem hasTypeF_interType {R : RuleSet} (hR : R.HasHigherOrder) {Δ : Context}
    {As : List Term} (hne : As ≠ []) (hAs : ∀ A ∈ As, HasTypeF R Δ A (Term.sort .star)) :
    HasTypeF R Δ (interType As) (Term.sort .star) := by
  obtain ⟨A₀, hA₀⟩ := List.exists_mem_of_ne_nil As hne
  have hlegal : IsLegalCtx true R Δ := hasType_isLegalCtx (hAs A₀ hA₀)
  have hq : 0 < As.length := List.length_pos_iff_ne_nil.mpr hne
  obtain ⟨j, hjΔ⟩ := exists_fresh_zVar As.length Δ.vars
  have hjAs : ∀ A ∈ As, zVar j As.length ∉ A.freeVars := fun A hA hm ↦
    hjΔ ((hAs A hA).wellScoped.2.1 hm)
  rw [interType_eq_of_notMem hjAs]
  have hleg' : IsLegalCtx true R (Δ.snoc (declZ j As.length)) :=
    isLegalCtx_snoc_declZ hR hlegal hq hjΔ
  have hz_mem : declZ j As.length ∈ Δ.snoc (declZ j As.length) := by
    rw [Context.snoc_eq_append]
    exact List.mem_append_right Δ List.mem_cons_self
  have hz_ty : HasTypeF R (Δ.snoc (declZ j As.length)) (Term.var (zVar j As.length))
      (starPow As.length) :=
    hasTypeF_zVar_of_mem hleg' hz_mem
  have hAs' : ∀ A ∈ As, HasTypeF R (Δ.snoc (declZ j As.length)) A (Term.sort .star) :=
    fun A hA ↦ hasType_weak_legal hleg' (hAs A hA)
  have hbody : HasTypeF R (Δ.snoc ⟨zVar j As.length, restrProj As.length, starPow As.length⟩)
      (appList (Term.var (zVar j As.length)) As) (Term.sort .star) := by
    rw [← declZ_def]
    have h := hasTypeF_appList_starPow_of_list hq hz_ty (le_refl As.length) hAs'
    simpa [Nat.sub_self, starPow_zero] using h
  have hdom : HasTypeF R Δ (starPow As.length) (Term.sort .box) :=
    hasTypeF_starPow_of_legal hR hlegal As.length
  exact .pi hbody hdom hR.box_star_mem

/-- Chained intersection-type formation $\Delta \vdash^{\mathbfit{R}}_{\mathsf{f}}
\bigcap^{\cdot}\{A_1,\dots,A_q\} : * : \square$ for nonempty $A_1, \dots, A_q : *$. -/
theorem hasTypeF3_interType {R : RuleSet} (hR : R.HasHigherOrder) {Δ : Context}
    {As : List Term} (hne : As ≠ []) (hAs : ∀ A ∈ As, HasTypeF R Δ A (Term.sort .star)) :
    HasTypeF3 R Δ (interType As) (Term.sort .star) (Term.sort .box) := by
  obtain ⟨A₀, hA₀⟩ := List.exists_mem_of_ne_nil As hne
  have hlegal : IsLegalCtx true R Δ := hasType_isLegalCtx (hAs A₀ hA₀)
  exact hasTypeF3_iff.mpr
    ⟨hasTypeF_interType hR hne hAs,
      HasType.weak_right_append (Δ₁ := []) (Δ₂ := Δ) .ax hlegal⟩

end

end Papers.arxiv_2405_00440
