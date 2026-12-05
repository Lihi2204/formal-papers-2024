module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Aurojit Panda, Mooly Sagiv,
   Scott Shenker, "A Decidable Case of Query Determinacy: Project-Select Views",
   arXiv:2411.08874v1, https://arxiv.org/abs/2411.08874v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Function

/-!
# Semantic Setup for Project-Select View Determinacy (`arXiv:2411.08874`)

This module formalizes the relational database setup from Section 2
(`main.tex`, lines 152–205) and the semantic characterization
formulas $\Phi_{i,j}$, $\Psi_{i,j}$, and $(\star)$ from Theorem 1 (`\label{thm:determine}`,
`\label{eqn:determine}`, lines 210–235).

## Main definitions

* `Papers.«arxiv-2411.08874».Tuple`: a database tuple in relation $R_i$, mapping column names
  `Cols i` to domain values `D`.
* `Papers.«arxiv-2411.08874».JoinedTuple`: a tuple sequence
  $\mathbf{t} = \langle t_1, \ldots, t_m \rangle$ in $R_1 \times \cdots \times R_m$.
* `Papers.«arxiv-2411.08874».DBInstance` and `DBInstance.IsFinite`: a database instance $\mathbf{I}$
  mapping each relation index $i$ to a set of tuples in $R_i$, and its finiteness predicate.
* `Papers.«arxiv-2411.08874».ProjectSelectView` and `ProjectSelectView.eval`: a project-select view
  $V_{i,j} = \pi_{U_{i,j}} \sigma_{\theta_{i,j}} R_i$ and its set-semantics evaluation.
* `Papers.«arxiv-2411.08874».PSJQuery` and `PSJQuery.eval`: a project-select-join query without
  self-joins $Q = \pi_U \sigma_\theta (R_1 \times \cdots \times R_m)$ and its set-semantics
  evaluation.
* `Papers.«arxiv-2411.08874».Determines` and `FiniteDetermines`: unrestricted and finite query
  determinacy under set semantics.
* `Papers.«arxiv-2411.08874».phi`, `psi`, and `starCondition`: the semantic sub-formulas
  $\Phi_{i,j}(t_i, t_i')$, $\Psi_{i,j}(\mathbf{t}, t_i')$, and the condition $(\star)$ of Theorem 1.
-/

public section

namespace Papers.arxiv_2411_08874

universe u v

/-- A database tuple for relation `i` with column-name type `Cols i` and value domain `D`. -/
abbrev Tuple {m : ℕ} (Cols : Fin m → Type u) (D : Type v) (i : Fin m) : Type (max u v) :=
  Cols i → D

/-- A tuple sequence `⟨t₁, …, tₘ⟩` in the Cartesian product `R₁ × ⋯ × Rₘ`. -/
abbrev JoinedTuple {m : ℕ} (Cols : Fin m → Type u) (D : Type v) : Type (max u v) :=
  ∀ i : Fin m, Tuple Cols D i

/-- A database instance mapping each relation `Rᵢ` (`i : Fin m`) to a set of tuples. -/
abbrev DBInstance {m : ℕ} (Cols : Fin m → Type u) (D : Type v) : Type (max u v) :=
  ∀ i : Fin m, Set (Tuple Cols D i)

/-- A database instance `I` is finite if every relation `I i` is a finite set of tuples. -/
def DBInstance.IsFinite {m : ℕ} {Cols : Fin m → Type u} {D : Type v}
    (I : DBInstance Cols D) : Prop :=
  ∀ i : Fin m, (I i).Finite

/-- The sub-tuple `t[U] : U → D` obtained by restricting a joined tuple `t` to a set `U` of
relation-qualified columns `Σ i : Fin m, Cols i`. -/
def joinedSubtuple {m : ℕ} {Cols : Fin m → Type u} {D : Type v}
    (U : Set (Σ i : Fin m, Cols i)) (t : JoinedTuple Cols D) : U → D :=
  fun c ↦ t c.1.1 c.1.2

/-- A project-select view `V = π_U σ_θ Rᵢ` referencing only relation `Rᵢ`. -/
@[ext]
structure ProjectSelectView {m : ℕ} (Cols : Fin m → Type u) (D : Type v) (i : Fin m) where
  /-- The projected column set `U` of relation `Rᵢ`. -/
  proj : Set (Cols i)
  /-- The selection predicate `θ` on tuples of relation `Rᵢ`. -/
  pred : Tuple Cols D i → Prop

/-- A project-select-join query without self-joins `Q = π_U σ_θ (R₁ × ⋯ × Rₘ)`. -/
@[ext]
structure PSJQuery {m : ℕ} (Cols : Fin m → Type u) (D : Type v) where
  /-- The projected set `U` of relation-qualified columns from `R₁ × ⋯ × Rₘ`. -/
  proj : Set (Σ i : Fin m, Cols i)
  /-- The selection predicate `θ` on joined tuples `⟨t₁, …, tₘ⟩`. -/
  pred : JoinedTuple Cols D → Prop

section Semantics

variable {m : ℕ} {Cols : Fin m → Type u} {D : Type v}

/-- Set-semantics evaluation of a project-select view `V = π_U σ_θ Rᵢ` on instance `I`. -/
def ProjectSelectView.eval {i : Fin m} (v : ProjectSelectView Cols D i)
    (I : DBInstance Cols D) : Set (v.proj → D) :=
  { s | ∃ t ∈ I i, v.pred t ∧ Set.domRestrict v.proj t = s }

/-- Set-semantics evaluation of a project-select-join query `Q = π_U σ_θ (R₁ × ⋯ × Rₘ)` on `I`. -/
def PSJQuery.eval (q : PSJQuery Cols D) (I : DBInstance Cols D) : Set (q.proj → D) :=
  { s | ∃ t : JoinedTuple Cols D, (∀ i, t i ∈ I i) ∧ q.pred t ∧ joinedSubtuple q.proj t = s }

/-- A family of project-select views `views` (partitioned by relation index `i : Fin m`) determines
query `q` under unrestricted set semantics if `views(I) = views(I')` implies `q(I) = q(I')` for all
database instances `I, I'`. -/
def Determines {n : Fin m → ℕ}
    (views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i)
    (q : PSJQuery Cols D) : Prop :=
  ∀ I I' : DBInstance Cols D,
    (∀ (i : Fin m) (j : Fin (n i)), (views i j).eval I = (views i j).eval I') →
    q.eval I = q.eval I'

/-- A family of project-select views `views` determines query `q` under finite set semantics if
`views(I) = views(I')` implies `q(I) = q(I')` for all finite database instances `I, I'`. -/
def FiniteDetermines {n : Fin m → ℕ}
    (views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i)
    (q : PSJQuery Cols D) : Prop :=
  ∀ I I' : DBInstance Cols D, I.IsFinite → I'.IsFinite →
    (∀ (i : Fin m) (j : Fin (n i)), (views i j).eval I = (views i j).eval I') →
    q.eval I = q.eval I'

/-- The sub-formula `Φ_{i,j}(tᵢ, tᵢ')` from Theorem 1: `tᵢ'` satisfies `θ_{i,j}` and agrees with
`tᵢ` on the projected columns `U_{i,j}`. -/
def phi {i : Fin m} (v : ProjectSelectView Cols D i)
    (t t' : Tuple Cols D i) : Prop :=
  v.pred t' ∧ Set.domRestrict v.proj t' = Set.domRestrict v.proj t

/-- The sub-formula `Ψ_{i,j}(t, tᵢ')` from Theorem 1: replacing `tᵢ` with `tᵢ'` in `t` yields a
joined tuple `s` satisfying `θ(s)` and `s[U] = t[U]`. -/
def psi (q : PSJQuery Cols D) (i : Fin m)
    (t : JoinedTuple Cols D) (t' : Tuple Cols D i) : Prop :=
  q.pred (Function.update t i t') ∧
    joinedSubtuple q.proj (Function.update t i t') = joinedSubtuple q.proj t

/-- Condition `(⋆)` from Theorem 1 (`\label{eqn:determine}`) for relation index `i : Fin m`. -/
def starCondition {n : Fin m → ℕ}
    (views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i)
    (q : PSJQuery Cols D) (i : Fin m) : Prop :=
  ∀ t : JoinedTuple Cols D, q.pred t →
    ∃ j : Fin (n i),
      (views i j).pred (t i) ∧
      ∀ t' : Tuple Cols D i, phi (views i j) (t i) t' → psi q i t t'

/-! ### Basic semantic API lemmas -/

/-- Extensionality characterization for `joinedSubtuple`. -/
theorem joinedSubtuple_eq_iff {U : Set (Σ i : Fin m, Cols i)}
    {t s : JoinedTuple Cols D} :
    joinedSubtuple U t = joinedSubtuple U s ↔
      ∀ c : Σ i : Fin m, Cols i, c ∈ U → t c.1 c.2 = s c.1 c.2 := by
  constructor
  · intro h c hc
    exact congrFun h ⟨c, hc⟩
  · intro h
    funext ⟨c, hc⟩
    exact h c hc

/-- Evaluating a projected joined tuple at a column `c : U`. -/
@[simp]
theorem joinedSubtuple_apply {U : Set (Σ i : Fin m, Cols i)}
    (t : JoinedTuple Cols D) (c : U) :
    joinedSubtuple U t c = t c.1.1 c.1.2 := by rfl

/-- Membership characterization for `ProjectSelectView.eval`. -/
theorem ProjectSelectView.mem_eval_iff {i : Fin m} {v : ProjectSelectView Cols D i}
    {I : DBInstance Cols D} {s : v.proj → D} :
    s ∈ v.eval I ↔ ∃ t ∈ I i, v.pred t ∧ Set.domRestrict v.proj t = s := by rfl

/-- Project-select view evaluation is monotone in the relation `I i`. -/
theorem ProjectSelectView.eval_mono {i : Fin m} (v : ProjectSelectView Cols D i)
    {I I' : DBInstance Cols D} (h : I i ⊆ I' i) :
    v.eval I ⊆ v.eval I' := by
  rintro s ⟨t, ht, hpred, rfl⟩
  exact ⟨t, h ht, hpred, rfl⟩

/-- Project-select view evaluation depends only on relation `Rᵢ`. -/
theorem ProjectSelectView.eval_congr {i : Fin m} (v : ProjectSelectView Cols D i)
    {I I' : DBInstance Cols D} (h : I i = I' i) :
    v.eval I = v.eval I' := by
  ext s
  simp only [mem_eval_iff, h]

/-- Membership characterization for `PSJQuery.eval`. -/
theorem PSJQuery.mem_eval_iff {q : PSJQuery Cols D}
    {I : DBInstance Cols D} {s : q.proj → D} :
    s ∈ q.eval I ↔
      ∃ t : JoinedTuple Cols D, (∀ i, t i ∈ I i) ∧ q.pred t ∧ joinedSubtuple q.proj t = s := by
  rfl

/-- Unrestricted determinacy immediately implies finite determinacy. -/
theorem Determines.toFinite {n : Fin m → ℕ}
    {views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i}
    {q : PSJQuery Cols D} (h : Determines views q) :
    FiniteDetermines views q :=
  fun I I' _ _ hv ↦ h I I' hv

/-- Characterization of `DBInstance.IsFinite`. -/
theorem DBInstance.isFinite_iff {I : DBInstance Cols D} :
    I.IsFinite ↔ ∀ i : Fin m, (I i).Finite := by rfl

/-- Characterization of unrestricted determinacy `Determines`. -/
theorem determines_iff {n : Fin m → ℕ}
    {views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i}
    {q : PSJQuery Cols D} :
    Determines views q ↔
      ∀ I I' : DBInstance Cols D,
        (∀ (i : Fin m) (j : Fin (n i)), (views i j).eval I = (views i j).eval I') →
        q.eval I = q.eval I' := by rfl

/-- Characterization of finite determinacy `FiniteDetermines`. -/
theorem finiteDetermines_iff {n : Fin m → ℕ}
    {views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i}
    {q : PSJQuery Cols D} :
    FiniteDetermines views q ↔
      ∀ I I' : DBInstance Cols D, I.IsFinite → I'.IsFinite →
        (∀ (i : Fin m) (j : Fin (n i)), (views i j).eval I = (views i j).eval I') →
        q.eval I = q.eval I' := by rfl

/-- Characterization of condition `(⋆)` (`starCondition`). -/
theorem starCondition_iff {n : Fin m → ℕ}
    {views : ∀ i : Fin m, Fin (n i) → ProjectSelectView Cols D i}
    {q : PSJQuery Cols D} {i : Fin m} :
    starCondition views q i ↔
      ∀ t : JoinedTuple Cols D, q.pred t →
        ∃ j : Fin (n i),
          (views i j).pred (t i) ∧
          ∀ t' : Tuple Cols D i, phi (views i j) (t i) t' → psi q i t t' := by rfl

/-- Characterization of `phi` via `Set.domRestrict`. -/
theorem phi_iff_domRestrict {i : Fin m} {v : ProjectSelectView Cols D i}
    {t t' : Tuple Cols D i} :
    phi v t t' ↔ v.pred t' ∧ Set.domRestrict v.proj t' = Set.domRestrict v.proj t := by rfl

/-- Characterization of `phi`. -/
theorem phi_iff {i : Fin m} {v : ProjectSelectView Cols D i}
    {t t' : Tuple Cols D i} :
    phi v t t' ↔ v.pred t' ∧ ∀ c ∈ v.proj, t' c = t c := by
  simp only [phi, funext_iff, Set.domRestrict_apply, Subtype.forall]

/-- Characterization of `psi`. -/
theorem psi_iff {q : PSJQuery Cols D} {i : Fin m}
    {t : JoinedTuple Cols D} {t' : Tuple Cols D i} :
    psi q i t t' ↔
      q.pred (Function.update t i t') ∧
      joinedSubtuple q.proj (Function.update t i t') = joinedSubtuple q.proj t := by
  rfl

/-- Updating a joined tuple at coordinate `i` leaves projections unchanged iff the new tuple agrees
with `t i` on all projected columns of relation `i`. -/
theorem joinedSubtuple_update_eq_iff {U : Set (Σ i : Fin m, Cols i)}
    {i : Fin m} {t : JoinedTuple Cols D} {t' : Tuple Cols D i} :
    joinedSubtuple U (Function.update t i t') = joinedSubtuple U t ↔
      ∀ c : Cols i, (⟨i, c⟩ : Σ k : Fin m, Cols k) ∈ U → t' c = t i c := by
  rw [joinedSubtuple_eq_iff]
  constructor
  · intro h c hc
    have h1 := h ⟨i, c⟩ hc
    simpa only [Function.update_self] using h1
  · intro h ⟨r, c⟩ hrc
    by_cases hr : r = i
    · subst hr
      simpa only [Function.update_self] using h c hrc
    · simp only [Function.update_of_ne hr]

end Semantics

end Papers.arxiv_2411_08874
