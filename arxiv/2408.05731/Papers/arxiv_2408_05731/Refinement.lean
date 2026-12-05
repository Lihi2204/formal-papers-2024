module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Amartya Goswami, Zurab
   Janelidze, "Isbell's subfactor projections in a noetherian form", arXiv:2408.05731,
   https://arxiv.org/abs/2408.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05731.Butterfly

/-!
# Strict Subnormal Series and Schreier Refinement in a Noetherian Form

This module formalizes strict subnormal series, projective isomorphism of series,
`Lemma proj iso terms`, and `Theorem refinement` (the abstract Schreier Refinement Theorem)
from Dayaram, Goswami, and Janelidze, *Isbell's subfactor projections in a noetherian form*
(`arXiv:2408.05731`, Section 3), together with `refinement_grpFormFunctor` and a non-abelian
witness in `DihedralGroup 4`, all proved under standard Lean axioms:

1. **Series, refinement, and projective isomorphism (`DGJ.tex:320–326`)**:
   `StrictSubnormalSeries F G`, `IsRefinement`, and `IsProjectivelyIsomorphic`.
2. **Lemma `proj iso terms` (`DGJ.tex:327–336`)**:
   `projIsoTerms_other_eq`, `projIsoTerms_unique_target`, `projIsoTerms_unique_source`,
   `projIsoTerms_bijection`, `IsProjectivelyIsomorphic.len_eq`, and `IsProjectivelyIsomorphic.symm`.
3. **Schreier Refinement Theorem (`Theorem refinement`, `DGJ.tex:340–354`)**:
   `refinementLeft`, `refinementRight`, `refinement`, `exists_common_refinement`, and
   `refinement_canonical_isomorphisms`.
4. **Group specialization and `DihedralGroup 4` non-vacuity witness**:
   `refinement_grpFormFunctor` and `dihedralFour_refinement_witness`.
-/

public section

namespace Papers.arxiv_2408_05731

open CategoryTheory CategoryTheory.Functor CategoryTheory.NoetherianForm
open scoped CategoryTheory.NoetherianForm

universe v₁ u₁ v₂ u₂ u

/-! ### 1. Strict Subnormal Series, Refinement, and Projective Isomorphism -/

section SubnormalSeriesDefs

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]

/-- A strict subnormal (normal) series `⊤ = X₀ > X₁ > ... > X_n = ⊥` in `Fiber F G` such that
each consecutive interval `[X_{i+1}, X_i]` is a subfactor. -/
structure StrictSubnormalSeries (G : 𝒞) where
  /-- Number of steps (subfactors) in the series. -/
  len : ℕ
  /-- The strictly decreasing terms `X₀, X₁, ..., X_len : Fiber F G`. -/
  term : Fin (len + 1) → Fiber F G
  /-- The series starts at `⊤`. -/
  head_eq_top : term 0 = ⊤
  /-- The series terminates at `⊥`. -/
  last_eq_bot : term (Fin.last len) = ⊥
  /-- Consecutive terms are strictly decreasing: `X_{i+1} < X_i`. -/
  step_lt : ∀ i : Fin len, term i.succ < term i.castSucc
  /-- Every consecutive interval `[X_{i+1}, X_i]` is relatively normal. -/
  step_relNormal : ∀ i : Fin len, F.IsRelNormal (term i.succ) (term i.castSucc)

variable {F}

namespace StrictSubnormalSeries

/-- Extensionality for `StrictSubnormalSeries` given equal lengths and pointwise equal terms. -/
lemma ext_of_len {G : 𝒞} {S₁ S₂ : StrictSubnormalSeries F G} (hlen : S₁.len = S₂.len)
    (hterm : ∀ i : Fin (S₁.len + 1), S₁.term i = S₂.term (i.cast (congrArg (· + 1) hlen))) :
    S₁ = S₂ := by
  cases S₁; cases S₂; dsimp at hlen; subst hlen; congr 1; funext i; exact hterm i

/-- The `i`-th subfactor `[X_{i+1}, X_i]` of a strict subnormal series `S`. -/
@[expose]
noncomputable def subfactor {G : 𝒞} (S : StrictSubnormalSeries F G) (i : Fin S.len) :
    FiberInterval F G where
  lower := S.term i.succ; upper := S.term i.castSucc; le := (S.step_lt i).le

/-- Lower endpoint of `S.subfactor i`. -/
@[simp] lemma subfactor_lower {G : 𝒞} (S : StrictSubnormalSeries F G) (i : Fin S.len) :
    (S.subfactor i).lower = S.term i.succ := rfl

/-- Upper endpoint of `S.subfactor i`. -/
@[simp] lemma subfactor_upper {G : 𝒞} (S : StrictSubnormalSeries F G) (i : Fin S.len) :
    (S.subfactor i).upper = S.term i.castSucc := rfl

/-- Every step interval `S.subfactor i` is a subfactor. -/
lemma subfactor_isSubfactor {G : 𝒞} (S : StrictSubnormalSeries F G) (i : Fin S.len) :
    (S.subfactor i).IsSubfactor := S.step_relNormal i

/-- Every step interval `S.subfactor i` is strict: `lower < upper`. -/
lemma subfactor_strict {G : 𝒞} (S : StrictSubnormalSeries F G) (i : Fin S.len) :
    (S.subfactor i).lower < (S.subfactor i).upper := S.step_lt i

/-- The term sequence `S.term` is strictly antitone. -/
lemma strictAnti {G : 𝒞} (S : StrictSubnormalSeries F G) : StrictAnti S.term := by
  intro a b hab
  have hrec : ∀ k (hk : k < S.len + 1), a.val < k → S.term ⟨k, hk⟩ < S.term a := by
    intro k; induction k with
    | zero => intro _ hlt; omega
    | succ m ih =>
      intro hk hlt; have hm_lt : m < S.len := by omega
      have hstep := S.step_lt ⟨m, hm_lt⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hm | rfl
      · exact hstep.trans (ih (Nat.lt_succ_of_lt hm_lt) hm)
      · exact hstep
  exact hrec b.val b.isLt hab

/-- The term sequence `S.term` is antitone. -/
lemma antitone {G : 𝒞} (S : StrictSubnormalSeries F G) : Antitone S.term := S.strictAnti.antitone

/-- The term sequence `S.term` is injective. -/
lemma term_injective {G : 𝒞} (S : StrictSubnormalSeries F G) : Function.Injective S.term :=
  S.strictAnti.injective

/-- `S.term i = ⊤` if and only if `i = 0`. -/
lemma term_eq_top_iff {G : 𝒞} (S : StrictSubnormalSeries F G) {i : Fin (S.len + 1)} :
    S.term i = ⊤ ↔ i = 0 := by rw [← S.head_eq_top, S.term_injective.eq_iff]

/-- `S.term i = ⊥` if and only if `i = Fin.last S.len`. -/
lemma term_eq_bot_iff {G : 𝒞} (S : StrictSubnormalSeries F G) {i : Fin (S.len + 1)} :
    S.term i = ⊥ ↔ i = Fin.last S.len := by rw [← S.last_eq_bot, S.term_injective.eq_iff]

end StrictSubnormalSeries

/-- `IsRefinement S R` means `R` is a refinement of `S`: every subgroup occurring in `S` also
occurs in `R`. -/
@[expose]
def IsRefinement {G : 𝒞} (S R : StrictSubnormalSeries F G) : Prop :=
  ∀ i : Fin (S.len + 1), ∃ j : Fin (R.len + 1), S.term i = R.term j

/-- Definitional unfolding of `IsRefinement`. -/
lemma isRefinement_def {G : 𝒞} (S R : StrictSubnormalSeries F G) :
    IsRefinement S R = ∀ i : Fin (S.len + 1), ∃ j : Fin (R.len + 1), S.term i = R.term j := rfl

/-- Every strict subnormal series refines itself. -/
lemma IsRefinement.refl {G : 𝒞} (S : StrictSubnormalSeries F G) : IsRefinement S S :=
  fun i ↦ ⟨i, rfl⟩

/-- Refinement is transitive. -/
lemma IsRefinement.trans {G : 𝒞} {S₁ S₂ S₃ : StrictSubnormalSeries F G}
    (h₁₂ : IsRefinement S₁ S₂) (h₂₃ : IsRefinement S₂ S₃) : IsRefinement S₁ S₃ := fun i ↦ by
  obtain ⟨j, hj⟩ := h₁₂ i; obtain ⟨k, hk⟩ := h₂₃ j; exact ⟨k, hj.trans hk⟩

/-- If `R` refines `S`, the range of `S.term` is contained in the range of `R.term`. -/
lemma IsRefinement.range_subset {G : 𝒞} {S R : StrictSubnormalSeries F G}
    (h : IsRefinement S R) : Set.range S.term ⊆ Set.range R.term := by
  rintro _ ⟨i, rfl⟩; obtain ⟨j, hj⟩ := h i; exact ⟨j, hj.symm⟩

/-- A refinement has at least as many steps as the series it refines. -/
lemma IsRefinement.len_le {G : 𝒞} {S R : StrictSubnormalSeries F G}
    (h : IsRefinement S R) : S.len ≤ R.len := by
  classical
  let f : Fin (S.len + 1) → Fin (R.len + 1) := fun i ↦ (h i).choose
  have hcard := Fintype.card_le_of_injective f fun i₁ i₂ hEq ↦ S.term_injective <| by
    rw [(h i₁).choose_spec, (h i₂).choose_spec]; exact congrArg R.term hEq
  simp only [Fintype.card_fin] at hcard; omega

/-- `IsProjectivelyIsomorphic S₁ S₂` means each subfactor of `S₁` projects onto some subfactor of
`S₂` which in turn projects back onto it. -/
@[expose]
def IsProjectivelyIsomorphic {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) : Prop :=
  ∀ i : Fin S₁.len, ∃ j : Fin S₂.len,
    ProjectsOnto (S₁.subfactor i) (S₂.subfactor j) ∧
      ProjectsOnto (S₂.subfactor j) (S₁.subfactor i)

/-- Definitional unfolding of `IsProjectivelyIsomorphic`. -/
lemma isProjectivelyIsomorphic_def {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) :
    IsProjectivelyIsomorphic S₁ S₂ =
      ∀ i : Fin S₁.len, ∃ j : Fin S₂.len,
        ProjectsOnto (S₁.subfactor i) (S₂.subfactor j) ∧
          ProjectsOnto (S₂.subfactor j) (S₁.subfactor i) := rfl

/-- Every strict subnormal series is projectively isomorphic to itself. -/
lemma IsProjectivelyIsomorphic.refl {G : 𝒞} (S : StrictSubnormalSeries F G) :
    IsProjectivelyIsomorphic S S := fun i ↦ ⟨i, projInterval_self _, projInterval_self _⟩

end SubnormalSeriesDefs

/-! ### 2. `Lemma proj iso terms`: Uniqueness, Bijection, Length Equality, and Symmetry -/

section ProjIsoTerms

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]

private lemma not_projectsOnto_of_projSubgroup_eq {G : 𝒞} {S : StrictSubnormalSeries F G}
    {X : FiberInterval F G} {k : Fin S.len}
    (heq : projSubgroup X.lower (S.subfactor k) = projSubgroup X.upper (S.subfactor k)) :
    ¬ ProjectsOnto X (S.subfactor k) := fun hproj ↦
  let hp := projectsOnto_iff.1 hproj
  (S.subfactor_strict k).ne (by rw [← hp.1, ← hp.2, heq])

private lemma exists_step_ne_of_zero_ne_last {α : Type*} (n : ℕ) (p : Fin (n + 1) → α)
    (hne : p 0 ≠ p (Fin.last n)) : ∃ i : Fin n, p i.succ ≠ p i.castSucc := by
  by_contra h; push Not at h
  have hall : ∀ k (hk : k < n + 1), p ⟨k, hk⟩ = p 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hk; have hm : m < n := (by omega)
      exact (h ⟨m, hm⟩).trans (ih (Nat.lt_succ_of_lt hm))
  exact hne (hall n (Nat.lt_succ_self n)).symm

variable [F.IsModularForm] [F.IsNoetherianForm]

/-- **Part 1 of `Lemma proj iso terms`**: if step `j` of a strict subnormal series `S` projects onto
a subfactor `X`, then `X.lower` and `X.upper` have the same projection in every other step `k ≠ j`
of `S`. -/
theorem projIsoTerms_other_eq {G : 𝒞} (S : StrictSubnormalSeries F G) {X : FiberInterval F G}
    (hX : X.IsSubfactor) {j k : Fin S.len} (hkj : k ≠ j)
    (hproj : ProjectsOnto (S.subfactor j) X) :
    projSubgroup X.lower (S.subfactor k) = projSubgroup X.upper (S.subfactor k) := by
  have hproj' := projectsOnto_iff.1 hproj
  have hidem := subfactorProjection_idem_of_isSubfactor hX (S.subfactor_isSubfactor k)
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · have hlo_eq := le_antisymm (projSubgroup_mem _ X).2 <| calc
      X.upper = projSubgroup (S.subfactor j).upper X := hproj'.2.symm
      _ ≤ projSubgroup (S.subfactor k).lower X :=
        projSubgroup_mono X (S.antitone (Fin.le_iff_val_le_val.2 hlt))
    simpa only [projInterval_lower, hlo_eq] using (congrArg FiberInterval.lower hidem).symm
  · have hhi_eq : projSubgroup (S.subfactor k).upper X = X.lower := le_antisymm
      (le_trans (projSubgroup_mono X
        (S.antitone (Fin.le_iff_val_le_val.2 hgt : j.succ ≤ k.castSucc))) hproj'.1.le)
      (projSubgroup_mem _ X).1
    simpa only [projInterval_upper, hhi_eq] using congrArg FiberInterval.upper hidem

/-- When `IsProjectivelyIsomorphic S₁ S₂`, each subfactor `S₁.subfactor i` projects onto a unique
subfactor `S₂.subfactor j`. -/
theorem projIsoTerms_unique_target {G : 𝒞} {S₁ S₂ : StrictSubnormalSeries F G}
    (hIso : IsProjectivelyIsomorphic S₁ S₂) (i : Fin S₁.len) :
    ∃! j : Fin S₂.len, ProjectsOnto (S₁.subfactor i) (S₂.subfactor j) := by
  obtain ⟨j, h12, h21⟩ := hIso i
  refine ⟨j, h12, fun k h1k ↦ ?_⟩
  by_contra hkj
  exact not_projectsOnto_of_projSubgroup_eq
    (projIsoTerms_other_eq S₂ (S₁.subfactor_isSubfactor i) hkj h21) h1k

private lemma projIsoTerms_rev_of_fwd {G : 𝒞} {S₁ S₂ : StrictSubnormalSeries F G}
    (hIso : IsProjectivelyIsomorphic S₁ S₂) {i : Fin S₁.len} {j : Fin S₂.len}
    (h12 : ProjectsOnto (S₁.subfactor i) (S₂.subfactor j)) :
    ProjectsOnto (S₂.subfactor j) (S₁.subfactor i) := by
  rcases hIso i with ⟨j₀, h01, h02⟩
  exact (projIsoTerms_unique_target hIso i).unique h12 h01 ▸ h02

/-- When `IsProjectivelyIsomorphic S₁ S₂`, every subfactor `S₂.subfactor j` has a unique
subfactor `S₁.subfactor i` projecting onto it (and vice versa). -/
theorem projIsoTerms_unique_source {G : 𝒞} {S₁ S₂ : StrictSubnormalSeries F G}
    (hIso : IsProjectivelyIsomorphic S₁ S₂) (j : Fin S₂.len) :
    ∃! i : Fin S₁.len,
      ProjectsOnto (S₁.subfactor i) (S₂.subfactor j) ∧
        ProjectsOnto (S₂.subfactor j) (S₁.subfactor i) := by
  let p : Fin (S₁.len + 1) → Fiber F G := fun r ↦ projSubgroup (S₁.term r) (S₂.subfactor j)
  have hpne : p 0 ≠ p (Fin.last S₁.len) := by
    simp only [p, S₁.head_eq_top, projSubgroup_top, S₁.last_eq_bot, projSubgroup_bot]
    exact (S₂.subfactor_strict j).ne.symm
  obtain ⟨i, hi_ne⟩ := exists_step_ne_of_zero_ne_last S₁.len p hpne
  obtain ⟨j', hij', hj'i⟩ := hIso i
  have hj_eq : j = j' := by
    by_contra hne; exact hi_ne (projIsoTerms_other_eq S₂ (S₁.subfactor_isSubfactor i) hne hj'i)
  subst hj_eq
  refine ⟨i, ⟨hij', hj'i⟩, fun i' ⟨_, hji'⟩ ↦ ?_⟩
  by_contra hii'
  exact not_projectsOnto_of_projSubgroup_eq
    (projIsoTerms_other_eq S₁ (S₂.subfactor_isSubfactor j) hii' hij') hji'

/-- **Part 2 of `Lemma proj iso terms` (bijection)**: if `IsProjectivelyIsomorphic S₁ S₂`, mutual
projection between subfactors establishes a bijection `Fin S₁.len ≃ Fin S₂.len`. -/
theorem projIsoTerms_bijection {G : 𝒞} {S₁ S₂ : StrictSubnormalSeries F G}
    (hIso : IsProjectivelyIsomorphic S₁ S₂) :
    ∃ e : Fin S₁.len ≃ Fin S₂.len,
      ∀ (i : Fin S₁.len) (j : Fin S₂.len),
        (ProjectsOnto (S₁.subfactor i) (S₂.subfactor j) ∧
          ProjectsOnto (S₂.subfactor j) (S₁.subfactor i)) ↔ e i = j := by
  classical
  let f : Fin S₁.len → Fin S₂.len := fun i ↦ (projIsoTerms_unique_target hIso i).choose
  let g : Fin S₂.len → Fin S₁.len := fun j ↦ (projIsoTerms_unique_source hIso j).choose
  have hf : ∀ i, ProjectsOnto (S₁.subfactor i) (S₂.subfactor (f i)) ∧
      ProjectsOnto (S₂.subfactor (f i)) (S₁.subfactor i) := fun i ↦
    ⟨(projIsoTerms_unique_target hIso i).choose_spec.1,
      projIsoTerms_rev_of_fwd hIso (projIsoTerms_unique_target hIso i).choose_spec.1⟩
  have hg : ∀ j, ProjectsOnto (S₁.subfactor (g j)) (S₂.subfactor j) ∧
      ProjectsOnto (S₂.subfactor j) (S₁.subfactor (g j)) :=
    fun j ↦ (projIsoTerms_unique_source hIso j).choose_spec.1
  let e : Fin S₁.len ≃ Fin S₂.len :=
    { toFun := f, invFun := g
      left_inv := fun i ↦ (projIsoTerms_unique_source hIso (f i)).unique (hg (f i)) (hf i)
      right_inv := fun j ↦ (projIsoTerms_unique_target hIso (g j)).unique (hf (g j)).1 (hg j).1 }
  exact ⟨e, fun i j ↦ ⟨fun ⟨h12, _⟩ ↦
    (projIsoTerms_unique_target hIso i).unique (hf i).1 h12, fun heq ↦ heq ▸ hf i⟩⟩

/-- Projectively isomorphic strict subnormal series have the same length (`S₁.len = S₂.len`). -/
theorem IsProjectivelyIsomorphic.len_eq {G : 𝒞} {S₁ S₂ : StrictSubnormalSeries F G}
    (hIso : IsProjectivelyIsomorphic S₁ S₂) : S₁.len = S₂.len :=
  let ⟨e, _⟩ := projIsoTerms_bijection hIso
  by simpa only [Fintype.card_fin] using Fintype.card_congr e

/-- Projective isomorphism of strict subnormal series is symmetric. -/
theorem IsProjectivelyIsomorphic.symm {G : 𝒞} {S₁ S₂ : StrictSubnormalSeries F G}
    (hIso : IsProjectivelyIsomorphic S₁ S₂) : IsProjectivelyIsomorphic S₂ S₁ := fun j ↦
  let ⟨i, h12, h21⟩ := (projIsoTerms_unique_source hIso j).exists
  ⟨i, h21, h12⟩

end ProjIsoTerms

/-! ### 3. List Deduplication Helpers and `Theorem refinement` (Schreier Refinement) -/

section RefinementTheorem

private def dedupChainCons {α : Type*} [DecidableEq α] (x : α) : List α → List α
  | [] => [x]
  | y :: rest => if x = y then dedupChainCons y rest else x :: dedupChainCons y rest

private noncomputable def dedupFiberChain {α : Type*} : List α → List α
  | [] => []
  | x :: rest => @dedupChainCons α (Classical.typeDecidableEq α) x rest

private def adjPairsCons {α : Type*} (x : α) : List α → List (α × α)
  | [] => []
  | y :: rest => (x, y) :: adjPairsCons y rest

private def adjPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: rest => adjPairsCons x rest

private lemma dedupChainCons_ne_nil {α : Type*} [DecidableEq α] :
    ∀ (x : α) (rest : List α), dedupChainCons x rest ≠ []
  | _, [] => by simp [dedupChainCons]
  | x, y :: rest => by by_cases h : x = y <;> simp [dedupChainCons, h, dedupChainCons_ne_nil y rest]

private lemma head?_dedupChainCons {α : Type*} [DecidableEq α] :
    ∀ (x : α) (rest : List α), (dedupChainCons x rest).head? = some x
  | _, [] => rfl
  | x, y :: rest => by by_cases h : x = y <;> simp [dedupChainCons, h, head?_dedupChainCons y rest]

private lemma head?_dedupFiberChain {α : Type*} :
    ∀ l : List α, (dedupFiberChain l).head? = l.head?
  | [] => rfl
  | x :: rest => @head?_dedupChainCons α (Classical.typeDecidableEq α) x rest

private lemma getLast?_dedupChainCons {α : Type*} [DecidableEq α] (x : α) (rest : List α) :
    (dedupChainCons x rest).getLast? = (x :: rest).getLast? := by
  induction rest generalizing x with
  | nil => rfl
  | cons y rest ih =>
    by_cases h : x = y
    · simp [dedupChainCons, h, ih y]
    · simp only [dedupChainCons, h, ↓reduceIte]
      rw [List.getLast?_cons_of_ne_nil (dedupChainCons_ne_nil y rest), ih y,
        List.getLast?_cons_cons]

private lemma getLast?_dedupFiberChain {α : Type*} :
    ∀ l : List α, (dedupFiberChain l).getLast? = l.getLast?
  | [] => rfl
  | x :: rest => @getLast?_dedupChainCons α (Classical.typeDecidableEq α) x rest

private lemma mem_dedupChainCons {α : Type*} [DecidableEq α] (z x : α) (rest : List α) :
    z ∈ dedupChainCons x rest ↔ z ∈ x :: rest := by
  induction rest generalizing x with
  | nil => simp [dedupChainCons]
  | cons y rest ih => by_cases h : x = y <;> simp [dedupChainCons, h, ih y]

private lemma mem_dedupFiberChain {α : Type*} {z : α} :
    ∀ {l : List α}, z ∈ dedupFiberChain l ↔ z ∈ l
  | [] => by simp [dedupFiberChain]
  | x :: rest => @mem_dedupChainCons α (Classical.typeDecidableEq α) z x rest

private lemma adjPairsCons_eq_of_head?_eq_some {α : Type*} {x y : α} :
    ∀ {l : List α}, l.head? = some y → adjPairsCons x l = (x, y) :: adjPairs l
  | [], hl => by simp at hl
  | _ :: _, hl => by simp only [List.head?_cons, Option.some.injEq] at hl; subst hl; rfl

private lemma adjPairsCons_dedupChainCons {α : Type*} [DecidableEq α] (x : α) (rest : List α) :
    adjPairs (dedupChainCons x rest) =
      (adjPairsCons x rest).filter (fun p ↦ decide (p.1 ≠ p.2)) := by
  induction rest generalizing x with
  | nil => rfl
  | cons y rest ih =>
    dsimp [dedupChainCons, adjPairsCons]; split_ifs with h
    · rw [ih y, List.filter_cons_of_neg (by simp [h])]
    · rw [adjPairs, adjPairsCons_eq_of_head?_eq_some (head?_dedupChainCons y rest), ih y,
        List.filter_cons_of_pos (by simp [h])]

private lemma mem_adjPairs_dedupFiberChain_iff {α : Type*} {l : List α} {p : α × α} :
    p ∈ adjPairs (dedupFiberChain l) ↔ p ∈ adjPairs l ∧ p.1 ≠ p.2 := by
  cases l with
  | nil => simp [dedupFiberChain, adjPairs]
  | cons x rest =>
    change p ∈ adjPairs (@dedupChainCons α (Classical.typeDecidableEq α) x rest) ↔ _
    rw [@adjPairsCons_dedupChainCons α (Classical.typeDecidableEq α) x rest, List.mem_filter]
    simp [adjPairs]

private lemma adjPairsCons_length {α : Type*} (x : α) :
    ∀ rest : List α, (adjPairsCons x rest).length = rest.length
  | [] => rfl
  | y :: rest => by simp [adjPairsCons, adjPairsCons_length y rest]

private lemma adjPairsCons_getElem {α : Type*} (x : α) (rest : List α) (i : ℕ)
    (hi : i < rest.length) :
    (adjPairsCons x rest)[i]'(by rw [adjPairsCons_length]; exact hi) =
      ((x :: rest)[i]'(by simp; omega), (x :: rest)[i + 1]'(by simp; omega)) := by
  induction rest generalizing x i with
  | nil => simp at hi
  | cons y rest ih => cases i with | zero => rfl | succ j => exact ih y j (by simpa using hi)

private lemma adjPairs_getElem_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) (i : ℕ)
    (hi : i < l.length - 1) : (l[i]'(by omega), l[i + 1]'(by omega)) ∈ adjPairs l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons x rest =>
    rw [adjPairs, ← adjPairsCons_getElem x rest i (by simpa using hi)]; exact List.getElem_mem _

private lemma mem_adjPairs_iff {α : Type*} {l : List α} {p : α × α} :
    p ∈ adjPairs l ↔
      ∃ (i : ℕ) (hi : i + 1 < l.length), p = (l[i]'(by omega), l[i + 1]) := by
  cases l with
  | nil => simp [adjPairs]
  | cons x rest =>
    rw [adjPairs, List.mem_iff_getElem]; constructor
    · rintro ⟨i, hi, rfl⟩; rw [adjPairsCons_length] at hi
      exact ⟨i, by simpa using Nat.succ_lt_succ hi, adjPairsCons_getElem x rest i hi⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < rest.length := by simpa using Nat.lt_of_succ_lt_succ hi
      exact ⟨i, by rw [adjPairsCons_length]; exact hi', adjPairsCons_getElem x rest i hi'⟩

private lemma adjPairs_append_of_head?_eq {α : Type*} {xs ys : List α} {b : α}
    (hxs : xs ≠ []) (hys : ys.head? = some b) :
    adjPairs (xs ++ ys) = adjPairs (xs ++ [b]) ++ adjPairs ys := by
  have hcons : ∀ a xs' tail,
      adjPairsCons a (xs' ++ b :: tail) = adjPairsCons a (xs' ++ [b]) ++ adjPairsCons b tail :=
    fun a xs' tail ↦ by
      induction xs' generalizing a with | nil => rfl | cons y xs'' ih => simp [adjPairsCons, ih y]
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons a xs' => cases ys with
    | nil => simp at hys
    | cons _ tail =>
      simp only [List.head?_cons, Option.some.injEq] at hys; subst hys; exact hcons a xs' tail

private lemma adjPairs_ofFn_snoc {α : Type*} (n : ℕ) (g : Fin (n + 1) → α) :
    adjPairs (List.ofFn (fun j : Fin n ↦ g j.castSucc) ++ [g (Fin.last n)]) =
      List.ofFn (fun j : Fin n ↦ (g j.castSucc, g j.succ)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.cons_append, adjPairs]
    have hhead : (List.ofFn (fun j : Fin k ↦ g j.succ.castSucc) ++
        [g (Fin.last (k + 1))]).head? = some (g (0 : Fin (k + 1)).succ) := by
      cases k with | zero => rfl | succ _ => simp [List.ofFn_succ]
    have hcongr : (fun j : Fin k ↦ g j.succ.castSucc) = (fun j : Fin k ↦ g j.castSucc.succ) :=
      funext fun _ ↦ congrArg g (Fin.ext rfl)
    rw [adjPairsCons_eq_of_head?_eq_some hhead, hcongr,
      show g (Fin.last (k + 1)) = g (Fin.last k).succ from rfl,
      ih (fun j : Fin (k + 1) ↦ g j.succ), List.ofFn_succ]; congr 1

private lemma head?_ofFn_pos {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α) :
    (List.ofFn f).head? = some (f ⟨0, hn⟩) := by
  cases n with | zero => omega | succ _ => rw [List.ofFn_succ]; rfl

private lemma drop_eq_getElem_cons {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) :
    l.drop k = l[k] :: l.drop (k + 1) := by
  induction k generalizing l with
  | zero => cases l with | nil => simp at hk | cons _ _ => rfl
  | succ _ ih => cases l with | nil => simp at hk | cons _ _ => exact ih (by simpa using hk)

private lemma getElem_zero_of_head?_eq {α : Type*} {l : List α} (hl : 0 < l.length) {a : α}
    (h : l.head? = some a) : l[0] = a := by
  cases l with | nil => simp at hl | cons _ _ => simpa using h

private lemma getElem_last_of_getLast?_eq {α : Type*} {l : List α} (hl : 0 < l.length)
    {a : α} (h : l.getLast? = some a) : l[l.length - 1] = a := by
  have hne := List.length_pos_iff_ne_nil.mp hl
  rw [List.getLast?_eq_some_getLast hne] at h; rw [← List.getLast_eq_getElem hne, Option.some.inj h]

section RefinementConstruction

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]

private noncomputable def projBlock {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G)
    (i : Fin S₁.len) : List (Fiber F G) :=
  List.ofFn (fun j : Fin S₂.len ↦ projSubgroup (S₂.term j.castSucc) (S₁.subfactor i))

private noncomputable def rawChain {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) : List (Fiber F G) :=
  (List.finRange S₁.len).flatMap (projBlock S₁ S₂) ++ [⊥]

private noncomputable def projPair {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) (i : Fin S₁.len)
    (j : Fin S₂.len) : Fiber F G × Fiber F G :=
  (projSubgroup (S₂.term j.castSucc) (S₁.subfactor i),
    projSubgroup (S₂.term j.succ) (S₁.subfactor i))

private lemma len_pos_of_len_pos {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G)
    (h1 : 0 < S₁.len) : 0 < S₂.len := by
  by_contra h2
  have htop_bot : (⊤ : Fiber F G) = ⊥ := by
    rw [← S₂.head_eq_top, ← S₂.last_eq_bot]; congr 1; ext; omega
  exact not_lt_of_ge ((htop_bot ▸ (le_top : S₁.term ⟨0, Nat.succ_pos _⟩ ≤ ⊤)).trans bot_le)
    (S₁.step_lt ⟨0, h1⟩)

private noncomputable def chainFrom {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) (k : ℕ) :
    List (Fiber F G) :=
  ((List.finRange S₁.len).drop k).flatMap (projBlock S₁ S₂) ++ [⊥]

private lemma chainFrom_props {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) (h2 : 0 < S₂.len)
    (k : ℕ) (hk : k ≤ S₁.len) :
    (chainFrom S₁ S₂ k).head? = some (S₁.term ⟨k, Nat.lt_succ_of_le hk⟩) ∧
      adjPairs (chainFrom S₁ S₂ k) =
        ((List.finRange S₁.len).drop k).flatMap (fun i ↦ List.ofFn (projPair S₁ S₂ i)) := by
  have hrec : ∀ d (hd : d ≤ S₁.len),
      (chainFrom S₁ S₂ (S₁.len - d)).head? = some (S₁.term ⟨S₁.len - d, by omega⟩) ∧
      adjPairs (chainFrom S₁ S₂ (S₁.len - d)) =
        ((List.finRange S₁.len).drop (S₁.len - d)).flatMap
          (fun i ↦ List.ofFn (projPair S₁ S₂ i)) := by
    intro d; induction d with
    | zero =>
      intro _
      have hnil : (List.finRange S₁.len).drop S₁.len = [] := List.drop_eq_nil_iff.2 (by simp)
      simp only [Nat.sub_zero, chainFrom, hnil, List.flatMap_nil, List.nil_append, List.head?_cons,
        adjPairs]
      exact ⟨congrArg some (S₁.last_eq_bot.symm), rfl⟩
    | succ d' ih =>
      intro hd; obtain ⟨ih_head, ih_adj⟩ := ih (Nat.le_of_succ_le hd)
      let k' : ℕ := S₁.len - (d' + 1); have hsucc : k' + 1 = S₁.len - d' := by omega
      let i : Fin S₁.len := ⟨k', by omega⟩
      have hdrop : (List.finRange S₁.len).drop k' = i :: (List.finRange S₁.len).drop (k' + 1) := by
        rw [drop_eq_getElem_cons (by simp; omega)]; simp only [List.getElem_finRange]; rfl
      have hblock_ne : projBlock S₁ S₂ i ≠ [] := by simp [projBlock, Nat.pos_iff_ne_zero.mp h2]
      have hblock_head : (projBlock S₁ S₂ i).head? = some (S₁.term i.castSucc) := by
        rw [projBlock, head?_ofFn_pos h2]
        simp [show (⟨0, h2⟩ : Fin S₂.len).castSucc = 0 from rfl, S₂.head_eq_top, projSubgroup_top]
      have hchain_eq : chainFrom S₁ S₂ k' = projBlock S₁ S₂ i ++ chainFrom S₁ S₂ (k' + 1) := by
        simp only [chainFrom, hdrop, List.flatMap_cons, List.append_assoc]
      have hnext_head : (chainFrom S₁ S₂ (k' + 1)).head? = some (S₁.term i.succ) := by
        rw [hsucc, ih_head]; congr 2; ext; simp [i, hsucc]
      refine ⟨by rw [hchain_eq, List.head?_append_of_ne_nil _ hblock_ne, hblock_head]; rfl, ?_⟩
      rw [hchain_eq, adjPairs_append_of_head?_eq hblock_ne hnext_head,
        show S₁.term i.succ = projSubgroup (S₂.term (Fin.last S₂.len)) (S₁.subfactor i) by
          rw [S₂.last_eq_bot, projSubgroup_bot, S₁.subfactor_lower],
        show projBlock S₁ S₂ i ++ [projSubgroup (S₂.term (Fin.last S₂.len)) (S₁.subfactor i)] =
          List.ofFn (fun j : Fin S₂.len ↦ projSubgroup (S₂.term j.castSucc) (S₁.subfactor i)) ++
            [projSubgroup (S₂.term (Fin.last S₂.len)) (S₁.subfactor i)] from rfl,
        adjPairs_ofFn_snoc S₂.len (fun j ↦ projSubgroup (S₂.term j) (S₁.subfactor i)),
        hsucc, ih_adj, hdrop, hsucc, List.flatMap_cons]; rfl
  simpa only [show S₁.len - (S₁.len - k) = k by omega] using hrec (S₁.len - k) (Nat.sub_le S₁.len k)

private lemma head?_rawChain {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) :
    (rawChain S₁ S₂).head? = some ⊤ := by
  by_cases h1 : 0 < S₁.len
  · simpa only [rawChain, chainFrom, List.drop_zero, Fin.zero_eta, S₁.head_eq_top] using
      (chainFrom_props S₁ S₂ (len_pos_of_len_pos S₁ S₂ h1) 0 (Nat.zero_le _)).1
  · have hnil : List.finRange S₁.len = [] := List.eq_nil_of_length_eq_zero (by simp; omega)
    have htop_bot : (⊤ : Fiber F G) = ⊥ := by
      rw [← S₁.head_eq_top, ← S₁.last_eq_bot]; congr 1; ext; omega
    simp [rawChain, hnil, htop_bot]

private lemma getLast?_rawChain {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) :
    (rawChain S₁ S₂).getLast? = some ⊥ := by simp [rawChain]

private lemma adjPairs_rawChain {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) :
    adjPairs (rawChain S₁ S₂) =
      (List.finRange S₁.len).flatMap (fun i ↦ List.ofFn (projPair S₁ S₂ i)) := by
  by_cases h1 : 0 < S₁.len
  · simpa only [rawChain, chainFrom, List.drop_zero] using
      (chainFrom_props S₁ S₂ (len_pos_of_len_pos S₁ S₂ h1) 0 (Nat.zero_le _)).2
  · have hnil : List.finRange S₁.len = [] := List.eq_nil_of_length_eq_zero (by simp; omega)
    simp [rawChain, hnil, adjPairs, adjPairsCons]

private lemma dedupFiberChain_rawChain_ne_nil {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) :
    dedupFiberChain (rawChain S₁ S₂) ≠ [] := fun hnil ↦ by
  have hh := head?_dedupFiberChain (rawChain S₁ S₂)
  rw [hnil, head?_rawChain] at hh; simp at hh

private lemma mem_rawChain_iff {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) {z : Fiber F G} :
    z ∈ rawChain S₁ S₂ ↔ z = ⊥ ∨ ∃ (i : Fin S₁.len) (j : Fin S₂.len),
      z = projSubgroup (S₂.term j.castSucc) (S₁.subfactor i) := by
  simp only [rawChain, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_finRange,
    true_and, projBlock, List.mem_ofFn, or_comm]
  exact ⟨fun h ↦ h.elim Or.inl (fun ⟨i, j, eq⟩ ↦ Or.inr ⟨i, j, eq.symm⟩),
    fun h ↦ h.elim Or.inl (fun ⟨i, j, eq⟩ ↦ Or.inr ⟨i, j, eq.symm⟩)⟩

private lemma projSubgroup_mem_rawChain {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G)
    (i : Fin S₁.len) (j : Fin (S₂.len + 1)) :
    projSubgroup (S₂.term j) (S₁.subfactor i) ∈ rawChain S₁ S₂ := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
  · exact (mem_rawChain_iff S₁ S₂).2 (Or.inr ⟨i, ⟨j.val, hj⟩, rfl⟩)
  · rw [show j = Fin.last S₂.len from Fin.ext hj, S₂.last_eq_bot, projSubgroup_bot,
      S₁.subfactor_lower, mem_rawChain_iff]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hi | hi
    · refine Or.inr ⟨⟨i.val + 1, hi⟩, ⟨0, len_pos_of_len_pos S₁ S₂ (Nat.zero_lt_of_lt i.isLt)⟩, ?_⟩
      change S₁.term i.succ = projSubgroup (S₂.term 0) (S₁.subfactor ⟨i.val + 1, hi⟩)
      rw [S₂.head_eq_top, projSubgroup_top, S₁.subfactor_upper]; rfl
    · exact Or.inl (by rw [show i.succ = Fin.last S₁.len from Fin.ext hi, S₁.last_eq_bot])

section LeftRefinement

variable {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) [F.IsModularForm] [F.IsNoetherianForm]
  (hcon₁ : ∀ (i : Fin S₁.len) (j : Fin (S₂.len + 1)),
    projSubgroup (S₂.term j) (S₁.subfactor i) ≠ ⊥ →
      F.IsConormal (projSubgroup (S₂.term j) (S₁.subfactor i)))

/-- Construct the refined series `R₁` of `S₁` obtained by projecting every term of `S₂` into each
subfactor of `S₁` and eliminating consecutive duplicates. -/
noncomputable def refinementLeft : StrictSubnormalSeries F G :=
  let d := dedupFiberChain (rawChain S₁ S₂)
  have hd_ne : d ≠ [] := dedupFiberChain_rawChain_ne_nil S₁ S₂
  have hd_len : 0 < d.length := List.length_pos_of_ne_nil hd_ne
  have hstep_data : ∀ k : Fin (d.length - 1),
      (d[k.succ.val]'(by omega) < d[k.castSucc.val]'(by omega)) ∧
        F.IsRelNormal (d[k.succ.val]'(by omega)) (d[k.castSucc.val]'(by omega)) := fun k ↦ by
    have hmem : (d[k.castSucc.val]'(by omega), d[k.succ.val]'(by omega)) ∈
        adjPairs (dedupFiberChain (rawChain S₁ S₂)) :=
      adjPairs_getElem_of_ne_nil hd_ne k.val k.isLt
    rw [mem_adjPairs_dedupFiberChain_iff, adjPairs_rawChain, List.mem_flatMap] at hmem
    rcases hmem with ⟨⟨i, _, hp⟩, hne⟩; obtain ⟨j, hpair⟩ := List.mem_ofFn.1 hp
    have hfst : d[k.castSucc.val] = projSubgroup (S₂.term j.castSucc) (S₁.subfactor i) :=
      (congrArg Prod.fst hpair).symm
    have hsnd : d[k.succ.val] = projSubgroup (S₂.term j.succ) (S₁.subfactor i) :=
      (congrArg Prod.snd hpair).symm
    have hlt : d[k.succ.val] < d[k.castSucc.val] :=
      lt_of_le_of_ne (by rw [hfst, hsnd]; exact projSubgroup_mono _ (S₂.step_lt j).le) hne.symm
    have hsub := isSubfactor_projInterval (S₁.subfactor_isSubfactor i)
      (S₂.subfactor_isSubfactor j) (hcon₁ i j.castSucc fun hb ↦
        not_lt_of_ge ((hfst.trans hb) ▸ bot_le) hlt)
    rw [FiberInterval.isSubfactor_iff, projInterval_lower, projInterval_upper] at hsub
    change F.IsRelNormal (projSubgroup (S₂.term j.succ) (S₁.subfactor i))
      (projSubgroup (S₂.term j.castSucc) (S₁.subfactor i)) at hsub
    rw [← hfst, ← hsnd] at hsub; exact ⟨hlt, hsub⟩
  { len := d.length - 1, term := fun k ↦ d[k.val]'(by omega)
    head_eq_top := getElem_zero_of_head?_eq hd_len
      ((head?_dedupFiberChain (rawChain S₁ S₂)).trans (head?_rawChain S₁ S₂))
    last_eq_bot := getElem_last_of_getLast?_eq hd_len
      ((getLast?_dedupFiberChain (rawChain S₁ S₂)).trans (getLast?_rawChain S₁ S₂))
    step_lt := fun k ↦ (hstep_data k).1, step_relNormal := fun k ↦ (hstep_data k).2 }

private lemma mem_range_refinementLeft_iff {z : Fiber F G} :
    (∃ t : Fin ((refinementLeft S₁ S₂ hcon₁).len + 1),
        (refinementLeft S₁ S₂ hcon₁).term t = z) ↔ z ∈ rawChain S₁ S₂ := by
  dsimp only [refinementLeft]; let d := dedupFiberChain (rawChain S₁ S₂)
  have hd_len : 0 < d.length := List.length_pos_of_ne_nil (dedupFiberChain_rawChain_ne_nil S₁ S₂)
  rw [← mem_dedupFiberChain]
  change (∃ t : Fin ((d.length - 1) + 1), d[t.val]'(by omega) = z) ↔ z ∈ d
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.val, by omega, ht⟩, fun ⟨k, hk, hk'⟩ ↦ ⟨⟨k, by omega⟩, hk'⟩⟩

/-- Every projected subgroup `projSubgroup (S₂.term j) (S₁.subfactor i)` appears in
`refinementLeft S₁ S₂ hcon₁`. -/
theorem term_mem_refinementLeft (i : Fin S₁.len) (j : Fin (S₂.len + 1)) :
    ∃ t : Fin ((refinementLeft S₁ S₂ hcon₁).len + 1),
      (refinementLeft S₁ S₂ hcon₁).term t = projSubgroup (S₂.term j) (S₁.subfactor i) :=
  (mem_range_refinementLeft_iff S₁ S₂ hcon₁).2 (projSubgroup_mem_rawChain S₁ S₂ i j)

/-- Every term of `refinementLeft S₁ S₂ hcon₁` is either `⊥` or of the form
`projSubgroup (S₂.term j) (S₁.subfactor i)`. -/
theorem refinementLeft_term_mem (t : Fin ((refinementLeft S₁ S₂ hcon₁).len + 1)) :
    (refinementLeft S₁ S₂ hcon₁).term t = ⊥ ∨
      ∃ (i : Fin S₁.len) (j : Fin (S₂.len + 1)),
        (refinementLeft S₁ S₂ hcon₁).term t = projSubgroup (S₂.term j) (S₁.subfactor i) := by
  have hmem := (mem_range_refinementLeft_iff S₁ S₂ hcon₁).1 ⟨t, rfl⟩
  rw [mem_rawChain_iff] at hmem
  exact hmem.elim Or.inl (fun ⟨i, j, hij⟩ ↦ Or.inr ⟨i, j.castSucc, hij⟩)

/-- When `0 < S₁.len`, every term of `refinementLeft S₁ S₂ hcon₁` equals
`projSubgroup (S₂.term j) (S₁.subfactor i)` for some `i` and `j`. -/
theorem refinementLeft_term_mem_of_pos (hpos : 0 < S₁.len)
    (t : Fin ((refinementLeft S₁ S₂ hcon₁).len + 1)) :
    ∃ (i : Fin S₁.len) (j : Fin (S₂.len + 1)),
      (refinementLeft S₁ S₂ hcon₁).term t = projSubgroup (S₂.term j) (S₁.subfactor i) := by
  rcases refinementLeft_term_mem S₁ S₂ hcon₁ t with hbot | hproj
  · let i_last : Fin S₁.len := ⟨S₁.len - 1, Nat.sub_lt hpos Nat.one_pos⟩
    refine ⟨i_last, Fin.last S₂.len, ?_⟩
    rw [hbot, S₂.last_eq_bot, projSubgroup_bot, S₁.subfactor_lower,
      show i_last.succ = Fin.last S₁.len from Fin.ext (by simp [i_last]; omega), S₁.last_eq_bot]
  · exact hproj

/-- `refinementLeft S₁ S₂ hcon₁` refines `S₁`. -/
theorem isRefinement_refinementLeft : IsRefinement S₁ (refinementLeft S₁ S₂ hcon₁) := fun k ↦ by
  have hmem : S₁.term k ∈ rawChain S₁ S₂ := by
    rw [mem_rawChain_iff]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk | hk
    · refine Or.inr ⟨⟨k.val, hk⟩, ⟨0, len_pos_of_len_pos S₁ S₂ (Nat.zero_lt_of_lt hk)⟩, ?_⟩
      change S₁.term k = projSubgroup (S₂.term 0) (S₁.subfactor ⟨k.val, hk⟩)
      rw [S₂.head_eq_top, projSubgroup_top, S₁.subfactor_upper]; rfl
    · exact Or.inl (by rw [show k = Fin.last S₁.len from Fin.ext hk, S₁.last_eq_bot])
  obtain ⟨t, ht⟩ := (mem_range_refinementLeft_iff S₁ S₂ hcon₁).2 hmem; exact ⟨t, ht.symm⟩

private lemma subfactor_refinementLeft_eq (t : Fin (refinementLeft S₁ S₂ hcon₁).len) :
    ∃ (i : Fin S₁.len) (j : Fin S₂.len),
      (refinementLeft S₁ S₂ hcon₁).subfactor t =
        projInterval (S₂.subfactor j) (S₁.subfactor i) := by
  dsimp only [refinementLeft] at t ⊢; let d := dedupFiberChain (rawChain S₁ S₂)
  have ht_lt : t.val < d.length - 1 := t.isLt
  have hcast : t.castSucc.val < d.length := by simp only [Fin.val_castSucc]; omega
  have hsucc : t.succ.val < d.length := by simp only [Fin.val_succ]; omega
  have hmem : (d[t.castSucc.val]'hcast, d[t.succ.val]'hsucc) ∈
      adjPairs (dedupFiberChain (rawChain S₁ S₂)) :=
    adjPairs_getElem_of_ne_nil (dedupFiberChain_rawChain_ne_nil S₁ S₂) t.val ht_lt
  rw [mem_adjPairs_dedupFiberChain_iff, adjPairs_rawChain, List.mem_flatMap] at hmem
  rcases hmem with ⟨⟨i, _, hp⟩, _⟩; obtain ⟨j, hpair⟩ := List.mem_ofFn.1 hp
  refine ⟨i, j, FiberInterval.ext ?_ ?_⟩
  · rw [StrictSubnormalSeries.subfactor_lower, projInterval_lower, S₂.subfactor_lower]
    exact (congrArg Prod.snd hpair).symm
  · rw [StrictSubnormalSeries.subfactor_upper, projInterval_upper, S₂.subfactor_upper]
    exact (congrArg Prod.fst hpair).symm

private lemma eq_subfactor_refinementLeft_of_ne {i : Fin S₁.len} {j : Fin S₂.len}
    (hne : (projInterval (S₂.subfactor j) (S₁.subfactor i)).upper ≠
      (projInterval (S₂.subfactor j) (S₁.subfactor i)).lower) :
    ∃ t : Fin (refinementLeft S₁ S₂ hcon₁).len,
      (refinementLeft S₁ S₂ hcon₁).subfactor t =
        projInterval (S₂.subfactor j) (S₁.subfactor i) := by
  dsimp only [refinementLeft]; let d := dedupFiberChain (rawChain S₁ S₂)
  have hmem : projPair S₁ S₂ i j ∈ adjPairs d := by
    change projPair S₁ S₂ i j ∈ adjPairs (dedupFiberChain (rawChain S₁ S₂))
    rw [mem_adjPairs_dedupFiberChain_iff, adjPairs_rawChain, List.mem_flatMap]
    exact ⟨⟨i, List.mem_finRange i, List.mem_ofFn.2 ⟨j, rfl⟩⟩, by simpa [projPair] using hne⟩
  rw [mem_adjPairs_iff] at hmem; rcases hmem with ⟨k, hk, hp⟩
  have hk_lt : k < d.length - 1 := by omega
  refine ⟨⟨k, hk_lt⟩, FiberInterval.ext ?_ ?_⟩
  · rw [StrictSubnormalSeries.subfactor_lower, projInterval_lower, S₂.subfactor_lower]
    exact (congrArg Prod.snd hp).symm
  · rw [StrictSubnormalSeries.subfactor_upper, projInterval_upper, S₂.subfactor_upper]
    exact (congrArg Prod.fst hp).symm

end LeftRefinement

section BothRefinements

variable {G : 𝒞} (S₁ S₂ : StrictSubnormalSeries F G) [F.IsModularForm] [F.IsNoetherianForm]
  (hcon₁ : ∀ (i : Fin S₁.len) (j : Fin (S₂.len + 1)),
    projSubgroup (S₂.term j) (S₁.subfactor i) ≠ ⊥ →
      F.IsConormal (projSubgroup (S₂.term j) (S₁.subfactor i)))
  (hcon₂ : ∀ (j : Fin S₂.len) (i : Fin (S₁.len + 1)),
    projSubgroup (S₁.term i) (S₂.subfactor j) ≠ ⊥ →
      F.IsConormal (projSubgroup (S₁.term i) (S₂.subfactor j)))

/-- Construct the symmetric refined series `R₂` of `S₂` obtained by projecting every term of `S₁`
into each subfactor of `S₂` and eliminating consecutive duplicates. -/
noncomputable def refinementRight : StrictSubnormalSeries F G := refinementLeft S₂ S₁ hcon₂

/-- Every projected subgroup `projSubgroup (S₁.term i) (S₂.subfactor j)` appears in
`refinementRight S₁ S₂ hcon₂`. -/
theorem term_mem_refinementRight (j : Fin S₂.len) (i : Fin (S₁.len + 1)) :
    ∃ t : Fin ((refinementRight S₁ S₂ hcon₂).len + 1),
      (refinementRight S₁ S₂ hcon₂).term t = projSubgroup (S₁.term i) (S₂.subfactor j) :=
  term_mem_refinementLeft S₂ S₁ hcon₂ j i

/-- Every term of `refinementRight S₁ S₂ hcon₂` is either `⊥` or of the form
`projSubgroup (S₁.term i) (S₂.subfactor j)`. -/
theorem refinementRight_term_mem (t : Fin ((refinementRight S₁ S₂ hcon₂).len + 1)) :
    (refinementRight S₁ S₂ hcon₂).term t = ⊥ ∨
      ∃ (j : Fin S₂.len) (i : Fin (S₁.len + 1)),
        (refinementRight S₁ S₂ hcon₂).term t = projSubgroup (S₁.term i) (S₂.subfactor j) :=
  refinementLeft_term_mem S₂ S₁ hcon₂ t

/-- `refinementRight S₁ S₂ hcon₂` refines `S₂`. -/
theorem isRefinement_refinementRight : IsRefinement S₂ (refinementRight S₁ S₂ hcon₂) :=
  isRefinement_refinementLeft S₂ S₁ hcon₂

/-- `refinementLeft S₁ S₂ hcon₁` and `refinementRight S₁ S₂ hcon₂` are projectively isomorphic. -/
theorem isProjectivelyIsomorphic_refinement :
    IsProjectivelyIsomorphic (refinementLeft S₁ S₂ hcon₁) (refinementRight S₁ S₂ hcon₂) := by
  intro t₁; obtain ⟨i, j, ht₁⟩ := subfactor_refinementLeft_eq S₁ S₂ hcon₁ t₁
  have hbut := butterfly_proj_eq F (S₁.subfactor_isSubfactor i) (S₂.subfactor_isSubfactor j)
  have hne₂ : (projInterval (S₁.subfactor i) (S₂.subfactor j)).upper ≠
      (projInterval (S₁.subfactor i) (S₂.subfactor j)).lower := by
    intro heq
    have hlo : (projInterval (S₂.subfactor j) (S₁.subfactor i)).lower =
        (projInterval (S₂.subfactor j) (S₁.subfactor i)).upper := by
      rw [← congrArg FiberInterval.lower hbut.2, ← congrArg FiberInterval.upper hbut.2,
        projInterval_lower, projInterval_upper, heq]
    have hlt := (refinementLeft S₁ S₂ hcon₁).subfactor_strict t₁
    rw [ht₁, hlo] at hlt; exact lt_irrefl _ hlt
  obtain ⟨t₂, ht₂⟩ := eq_subfactor_refinementLeft_of_ne S₂ S₁ hcon₂ hne₂
  exact ⟨t₂, by dsimp only [refinementRight]; rw [projectsOnto_def, ht₁, ht₂, hbut.1],
    by dsimp only [refinementRight]; rw [projectsOnto_def, ht₁, ht₂, hbut.2]⟩

/-- **`Theorem refinement` (Schreier Refinement Theorem in a noetherian form)**:
given two strict subnormal series `S₁` and `S₂`, provided all nonzero projected terms are
conormal (`hcon₁`, `hcon₂`), `refinementLeft S₁ S₂ hcon₁` refines `S₁`,
`refinementRight S₁ S₂ hcon₂` refines `S₂`, and they are projectively isomorphic. -/
theorem refinement :
    IsRefinement S₁ (refinementLeft S₁ S₂ hcon₁) ∧
      IsRefinement S₂ (refinementRight S₁ S₂ hcon₂) ∧
      IsProjectivelyIsomorphic (refinementLeft S₁ S₂ hcon₁) (refinementRight S₁ S₂ hcon₂) :=
  ⟨isRefinement_refinementLeft S₁ S₂ hcon₁,
    isRefinement_refinementRight S₁ S₂ hcon₂,
    isProjectivelyIsomorphic_refinement S₁ S₂ hcon₁ hcon₂⟩

include hcon₁ hcon₂ in
/-- Existential form of `Theorem refinement` with explicit term-set characterizations for both
refinements `R₁` and `R₂`. -/
theorem exists_common_refinement :
    ∃ R₁ R₂ : StrictSubnormalSeries F G,
      IsRefinement S₁ R₁ ∧ IsRefinement S₂ R₂ ∧ IsProjectivelyIsomorphic R₁ R₂ ∧
        (∀ i j, ∃ t, R₁.term t = projSubgroup (S₂.term j) (S₁.subfactor i)) ∧
        (∀ t, R₁.term t = ⊥ ∨ ∃ i j, R₁.term t = projSubgroup (S₂.term j) (S₁.subfactor i)) ∧
        (∀ j i, ∃ t, R₂.term t = projSubgroup (S₁.term i) (S₂.subfactor j)) ∧
        (∀ t, R₂.term t = ⊥ ∨ ∃ j i, R₂.term t = projSubgroup (S₁.term i) (S₂.subfactor j)) :=
  ⟨refinementLeft S₁ S₂ hcon₁, refinementRight S₁ S₂ hcon₂,
    isRefinement_refinementLeft S₁ S₂ hcon₁, isRefinement_refinementRight S₁ S₂ hcon₂,
    isProjectivelyIsomorphic_refinement S₁ S₂ hcon₁ hcon₂,
    term_mem_refinementLeft S₁ S₂ hcon₁, refinementLeft_term_mem S₁ S₂ hcon₁,
    term_mem_refinementRight S₁ S₂ hcon₂, refinementRight_term_mem S₁ S₂ hcon₂⟩

/-- Connecting `Theorem refinement` to `Theorem ThmA`: paired subfactors of
`refinementLeft S₁ S₂ hcon₁` and `refinementRight S₁ S₂ hcon₂` have canonical unique quotient
isomorphisms induced by `subfactorCompZigzag`. -/
theorem refinement_canonical_isomorphisms :
    ∃ e : Fin (refinementLeft S₁ S₂ hcon₁).len ≃ Fin (refinementRight S₁ S₂ hcon₂).len,
      ∀ t₁, ∃! iso :
        subfactorProjObj F ((refinementLeft S₁ S₂ hcon₁).subfactor_isSubfactor t₁) ≅
          subfactorProjObj F ((refinementRight S₁ S₂ hcon₂).subfactor_isSubfactor (e t₁)),
        Zigzag.InducesIso F
          (subfactorCompZigzag F ((refinementLeft S₁ S₂ hcon₁).subfactor_isSubfactor t₁)
            ((refinementRight S₁ S₂ hcon₂).subfactor_isSubfactor (e t₁))) iso := by
  obtain ⟨e, he⟩ := projIsoTerms_bijection (isProjectivelyIsomorphic_refinement S₁ S₂ hcon₁ hcon₂)
  exact ⟨e, fun t₁ ↦ let ⟨h12, h21⟩ := (he t₁ (e t₁)).2 rfl
    thmA_uniqueIso F ((refinementLeft S₁ S₂ hcon₁).subfactor_isSubfactor t₁)
      ((refinementRight S₁ S₂ hcon₂).subfactor_isSubfactor (e t₁)) h12 h21⟩

end BothRefinements
end RefinementConstruction
end RefinementTheorem

/-! ### 4. Concrete Group Specialization and Non-Abelian `DihedralGroup 4` Witness -/

section ConcreteGroupRefinement

/-- Concrete group-theoretic specialization of `Theorem refinement`: in `grpFormFunctor`, every
subgroup is conormal, so any two strict subnormal series `S₁, S₂` admit projectively isomorphic
refinements unconditionally. -/
theorem refinement_grpFormFunctor {G : GrpCat.{u}}
    (S₁ S₂ : StrictSubnormalSeries grpFormFunctor.{u} G) :
    ∃ R₁ R₂ : StrictSubnormalSeries grpFormFunctor.{u} G,
      IsRefinement S₁ R₁ ∧ IsRefinement S₂ R₂ ∧ IsProjectivelyIsomorphic R₁ R₂ ∧
        R₁.len = R₂.len ∧
        (∀ i j, ∃ t, R₁.term t = projSubgroup (S₂.term j) (S₁.subfactor i)) ∧
        (∀ j i, ∃ t, R₂.term t = projSubgroup (S₁.term i) (S₂.subfactor j)) :=
  let ⟨R₁, R₂, h1, h2, h12, hR1, _, hR2, _⟩ := exists_common_refinement S₁ S₂
    (fun _ _ _ ↦ isConormal_grpFormFunctor _) (fun _ _ _ ↦ isConormal_grpFormFunctor _)
  ⟨R₁, R₂, h1, h2, h12, h12.len_eq, hR1, hR2⟩

/-- The order-`4` rotation subgroup `⟨r 1⟩` of `DihedralGroup 4` as a fiber object in
`grpFormFunctor`. -/
@[expose]
noncomputable def dihedralFourRotFiber :
    Fiber grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)) :=
  (fiberOrderIso (GrpCat.of (DihedralGroup 4))).symm (TauCeti.dihedralRotations 4)

/-- Definitional unfolding of `dihedralFourRotFiber`. -/
lemma dihedralFourRotFiber_def :
    dihedralFourRotFiber =
      (fiberOrderIso (GrpCat.of (DihedralGroup 4))).symm (TauCeti.dihedralRotations 4) := rfl

private lemma fiberOrderIso_dihedralFourRotFiber :
    fiberOrderIso (GrpCat.of (DihedralGroup 4)) dihedralFourRotFiber =
      TauCeti.dihedralRotations 4 := by
  rw [dihedralFourRotFiber_def, OrderIso.apply_symm_apply]

private lemma dihedralFourRotFiber_ne_bot : dihedralFourRotFiber ≠ ⊥ := by
  intro hEq
  have hsub := congrArg (fiberOrderIso (GrpCat.of (DihedralGroup 4))) hEq
  rw [fiberOrderIso_dihedralFourRotFiber, fiberOrderIso_bot] at hsub
  have h1 : DihedralGroup.r (1 : ZMod 4) = 1 :=
    Subgroup.mem_bot.mp (hsub ▸ TauCeti.r_mem_dihedralRotations 1)
  revert h1; decide

/-- Strict subnormal series `⊤ > ⟨r 1⟩ > ⊥` of length `2` in `DihedralGroup 4`. -/
noncomputable def dihedralFourRotSeries :
    StrictSubnormalSeries grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)) where
  len := 2; term := ![⊤, dihedralFourRotFiber, ⊥]; head_eq_top := rfl; last_eq_bot := rfl
  step_lt i := by
    fin_cases i <;> dsimp
    · refine lt_top_iff_ne_top.2 fun hEq ↦ TauCeti.sr_notMem_dihedralRotations (0 : ZMod 4) ?_
      have hsub := congrArg (fiberOrderIso (GrpCat.of (DihedralGroup 4))) hEq
      rw [fiberOrderIso_dihedralFourRotFiber, fiberOrderIso_top] at hsub
      exact hsub.symm ▸ Subgroup.mem_top _
    · exact bot_lt_iff_ne_bot.2 dihedralFourRotFiber_ne_bot
  step_relNormal i := by
    rw [isRelNormal_grpFormFunctor_iff]; fin_cases i <;> dsimp
    · change Subgroup.IsNormalStep (fiberOrderIso _ dihedralFourRotFiber) (fiberOrderIso _ ⊤)
      rw [fiberOrderIso_dihedralFourRotFiber, fiberOrderIso_top]
      exact Subgroup.Normal.isNormalStep ⟨fun n hn g ↦ by
        rcases TauCeti.mem_dihedralRotations_iff.1 hn with ⟨a, rfl⟩
        rw [TauCeti.mem_dihedralRotations_iff]
        rcases g with b | b <;> [exact ⟨b + a - b, by simp⟩; exact ⟨-a, by simp⟩]⟩ le_top
    · change Subgroup.IsNormalStep (fiberOrderIso _ ⊥) (fiberOrderIso _ dihedralFourRotFiber)
      rw [fiberOrderIso_bot, fiberOrderIso_dihedralFourRotFiber]; exact Subgroup.isNormalStep_bot _

/-- Strict subnormal series `⊤ > V > S₀ > ⊥` of length `3` in `DihedralGroup 4`, where
`V = ⟨r 2, sr 0⟩` and `S₀ = ⟨sr 0⟩`. -/
noncomputable def dihedralFourKleinSeries :
    StrictSubnormalSeries grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)) where
  len := 3; term := ![⊤, dihedralFourKleinFiber, dihedralFourReflFiber, ⊥]
  head_eq_top := rfl; last_eq_bot := rfl
  step_lt i := by
    fin_cases i <;> [exact dihedralFour_strict_chain.2.2; exact dihedralFour_strict_chain.2.1;
      exact dihedralFour_strict_chain.1]
  step_relNormal i := by
    fin_cases i <;> dsimp
    · rw [isRelNormal_grpFormFunctor_iff, fiberOrderIso_dihedralFourKleinFiber, fiberOrderIso_top]
      exact Subgroup.isNormalStep_dihedralFourKlein_top
    · exact isRelNormal_dihedralFourRefl_klein
    · exact grpFormFunctor.isRelNormal_bot (isConormal_grpFormFunctor _)

/-- Non-abelian non-vacuity witness for `Theorem refinement`: `dihedralFourRotSeries` (length `2`)
and `dihedralFourKleinSeries` (length `3`) in `DihedralGroup 4` admit distinct, projectively
isomorphic strict refinements `R₁` and `R₂` of length `≥ 3`. -/
theorem dihedralFour_refinement_witness :
    ∃ R₁ R₂ : StrictSubnormalSeries grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)),
      IsRefinement dihedralFourRotSeries R₁ ∧ IsRefinement dihedralFourKleinSeries R₂ ∧
        IsProjectivelyIsomorphic R₁ R₂ ∧ dihedralFourRotSeries.len = 2 ∧
        dihedralFourKleinSeries.len = 3 ∧ 3 ≤ R₁.len ∧ R₁.len = R₂.len ∧ R₁ ≠ R₂ := by
  obtain ⟨R₁, R₂, h1, h2, h12, _, _, _, hR2mem⟩ := exists_common_refinement
    dihedralFourRotSeries dihedralFourKleinSeries
    (fun _ _ _ ↦ isConormal_grpFormFunctor _) (fun _ _ _ ↦ isConormal_grpFormFunctor _)
  have hne : R₁ ≠ R₂ := fun hEq ↦ by
    obtain ⟨t₁, ht₁⟩ := h1 1
    obtain ⟨t₂, hrot⟩ := show dihedralFourRotFiber ∈ Set.range R₂.term from hEq ▸ ⟨t₁, ht₁.symm⟩
    rcases hR2mem t₂ with hbot | ⟨j, i, hij⟩
    · exact dihedralFourRotFiber_ne_bot (hrot.symm.trans hbot)
    · have hmem := projSubgroup_mem (dihedralFourRotSeries.term i)
        (dihedralFourKleinSeries.subfactor j)
      rw [← hij, hrot] at hmem; fin_cases j <;> dsimp [dihedralFourKleinSeries] at hmem
      · have hle := (fiberOrderIso (GrpCat.of (DihedralGroup 4))).map_rel_iff.2 hmem.1
        rw [fiberOrderIso_dihedralFourKleinFiber, fiberOrderIso_dihedralFourRotFiber] at hle
        exact TauCeti.sr_notMem_dihedralRotations (0 : ZMod 4)
          (hle (Subgroup.mem_dihedralFourKleinSubgroup_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))))
      · have hle := (fiberOrderIso (GrpCat.of (DihedralGroup 4))).map_rel_iff.2 hmem.2
        rw [fiberOrderIso_dihedralFourRotFiber, fiberOrderIso_dihedralFourKleinFiber] at hle
        have hr := Subgroup.mem_dihedralFourKleinSubgroup_iff.mp
          (hle (TauCeti.r_mem_dihedralRotations 1))
        revert hr; decide
      · have hle := (fiberOrderIso (GrpCat.of (DihedralGroup 4))).map_rel_iff.2 hmem.2
        rw [fiberOrderIso_dihedralFourRotFiber, fiberOrderIso_dihedralFourReflFiber] at hle
        have hr := Subgroup.mem_dihedralFourReflSubgroup_iff.mp
          (hle (TauCeti.r_mem_dihedralRotations 1))
        revert hr; decide
  exact ⟨R₁, R₂, h1, h2, h12, rfl, rfl, h12.len_eq ▸ h2.len_le, h12.len_eq, hne⟩

end ConcreteGroupRefinement

end Papers.arxiv_2408_05731
