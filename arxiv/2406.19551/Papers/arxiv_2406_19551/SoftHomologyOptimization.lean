module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Taveras, Santiago Segarra, and César A. Uribe, "Efficient Path Planning with Soft
Homology Constraints", arXiv:2406.19551 (v1), https://arxiv.org/abs/2406.19551. Original paper
copyright (c) 2024 Carlos A. Taveras, Santiago Segarra, and César A. Uribe, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2406_19551.HarmonicProjection

/-!
# Soft Homology Constraints and Penalty Exactness

Formalization of Section III (`Problem Statement`) of Carlos A. Taveras, Santiago Segarra, and
César A. Uribe, *Efficient Path Planning with Soft Homology Constraints* (`arXiv:2406.19551v1`).

## Main declarations

- **Harmonic projection difference `Δγ` and induced class distance**:
  `Papers.arxiv_2406_19551.projDiff`,
  `Papers.arxiv_2406_19551.projDiff_nonneg`,
  `Papers.arxiv_2406_19551.projDiff_symm`,
  `Papers.arxiv_2406_19551.projDiff_triangle`,
  `Papers.arxiv_2406_19551.projDiff_eq_zero_iff_areHomologous`,
  `Papers.arxiv_2406_19551.projDiff_pos_of_not_areHomologous`,
  `Papers.arxiv_2406_19551.classProjDiff`.
- **Soft-constrained Lagrangian cost `C^α` and optimization formulations `(P1)` and `(P2)`**:
  `Papers.arxiv_2406_19551.softHomologyCost`,
  `Papers.arxiv_2406_19551.IsHardHomologyMinimizer`,
  `Papers.arxiv_2406_19551.IsSoftHomologyMinimizer`,
  `Papers.arxiv_2406_19551.exists_isHardHomologyMinimizer`.
- **Failure of Bellman optimal substructure and exact penalty theorem**:
  `Papers.arxiv_2406_19551.not_optimalSubstructure_softHomologyCost`,
  `Papers.arxiv_2406_19551.exists_threshold_softHomologyMinimizer_of_hardHomologyMinimizer`,
  `Papers.arxiv_2406_19551.isHardHomologyMinimizer_of_isSoftHomologyMinimizer_of_large_alpha`.

## Source correspondence

Formalized against `arXiv:2406.19551v1`:

- `section3.tex`, Section III:
  - `\label{P1}`: `IsHardHomologyMinimizer`, `exists_isHardHomologyMinimizer`.
  - `\label{eq:proj_diff}` and `section1.tex` line 34: `projDiff`, `projDiff_nonneg`,
    `projDiff_symm`, `projDiff_triangle`, `projDiff_eq_zero_iff`,
    `projDiff_eq_zero_iff_areHomologous`, `projDiff_pos_of_not_areHomologous`,
    `projDiff_congr_areHomologous`, `classProjDiff`.
  - `\label{P2}`: `softHomologyCost`, `IsSoftHomologyMinimizer`.
  - `section3.tex`, line 37 (lack of optimal substructure for dynamic programming):
    `not_optimalSubstructure_softHomologyCost`.
  - `\label{prop:2}` and `\label{eq:alphas}`:
    `exists_threshold_softHomologyMinimizer_of_hardHomologyMinimizer`,
    `isHardHomologyMinimizer_of_isSoftHomologyMinimizer_of_large_alpha`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19551

open AbstractSimplicialComplex

/-! ### 1. Harmonic projection difference `Δγ` and soft-constrained objective `C^α` -/

section SoftHomologyObjective

variable {ι : Type*} [LinearOrder ι]

/-- Harmonic projection difference `Δγ(τ₁, τ₂) = ‖γ(τ₁) - γ(τ₂)‖₂` between two walks `τ₁` and
`τ₂` with respect to a linear map `H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1`. -/
noncomputable def projDiff (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u₁ v₁ u₂ v₂ : ι} (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂) : ℝ :=
  ‖harmonicProj K H p - harmonicProj K H q‖

/-- Definitional equation for `projDiff`. -/
theorem projDiff_def (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u₁ v₁ u₂ v₂ : ι} (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂) :
    projDiff K H p q = ‖harmonicProj K H p - harmonicProj K H q‖ := rfl

/-- The harmonic projection difference is always nonnegative. -/
theorem projDiff_nonneg (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u₁ v₁ u₂ v₂ : ι} (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂) :
    0 ≤ projDiff K H p q :=
  norm_nonneg _

/-- The harmonic projection difference from a walk to itself is `0`. -/
@[simp, grind =]
theorem projDiff_self (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u v : ι} (p : K.oneSkeleton.Walk u v) :
    projDiff K H p p = 0 := by
  simp [projDiff_def]

/-- Symmetry of the harmonic projection difference: `Δγ(τ₁, τ₂) = Δγ(τ₂, τ₁)`. -/
theorem projDiff_symm (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u₁ v₁ u₂ v₂ : ι} (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂) :
    projDiff K H p q = projDiff K H q p :=
  norm_sub_rev _ _

/-- Triangle inequality for the harmonic projection difference. -/
theorem projDiff_triangle (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u₁ v₁ u₂ v₂ u₃ v₃ : ι} (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂)
    (r : K.oneSkeleton.Walk u₃ v₃) :
    projDiff K H p r ≤ projDiff K H p q + projDiff K H q r :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Vanishing of `projDiff K H p q` is equivalent to equality of harmonic projections. -/
@[simp, grind =]
theorem projDiff_eq_zero_iff (K : AbstractSimplicialComplex ι) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u₁ v₁ u₂ v₂ : ι} (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂) :
    projDiff K H p q = 0 ↔ harmonicProj K H p = harmonicProj K H q :=
  norm_sub_eq_zero_iff

/-- For walks with the same endpoints and a harmonic-spanning operator `H`, `Δγ(τ₁, τ₂) = 0` if
and only if `τ₁` and `τ₂` are homologous. -/
theorem projDiff_eq_zero_iff_areHomologous (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    {u v : ι} (p q : K.oneSkeleton.Walk u v) :
    projDiff K H p q = 0 ↔ AreHomologous K p q := by
  rw [projDiff_eq_zero_iff, areHomologous_iff_harmonicProj_eq K hH]

/-- Non-homologous walks between the same endpoints have strictly positive harmonic projection
difference `Δγ(τ₁, τ₂) > 0`. -/
theorem projDiff_pos_of_not_areHomologous (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    {u v : ι} {p q : K.oneSkeleton.Walk u v} (hnot : ¬ AreHomologous K p q) :
    0 < projDiff K H p q := by
  refine lt_of_le_of_ne (projDiff_nonneg K H p q) ?_
  exact Ne.symm (mt (projDiff_eq_zero_iff_areHomologous K hH p q).mp hnot)

/-- The harmonic projection difference depends only on the homology classes of its arguments. -/
theorem projDiff_congr_areHomologous (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    {u₁ v₁ u₂ v₂ : ι} {p₁ p₂ : K.oneSkeleton.Walk u₁ v₁} {q₁ q₂ : K.oneSkeleton.Walk u₂ v₂}
    (hp : AreHomologous K p₁ p₂) (hq : AreHomologous K q₁ q₂) :
    projDiff K H p₁ q₁ = projDiff K H p₂ q₂ := by
  rw [projDiff_def, projDiff_def,
    (areHomologous_iff_harmonicProj_eq K hH).mp hp,
    (areHomologous_iff_harmonicProj_eq K hH).mp hq]

/-- Induced Euclidean harmonic distance between path homology classes in `PathHomologyClass K u v`
with respect to a harmonic-spanning operator `H`. -/
noncomputable def classProjDiff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    {u v : ι} : PathHomologyClass K u v → PathHomologyClass K u v → ℝ :=
  Quotient.lift₂ (fun p q ↦ projDiff K H p q) fun _ _ _ _ hp hq ↦
    projDiff_congr_areHomologous K hH hp hq

/-- Evaluation of `classProjDiff` on quotient representatives. -/
@[simp, grind =]
theorem classProjDiff_mk (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    {u v : ι} (p q : K.oneSkeleton.Walk u v) :
    classProjDiff K hH (Quotient.mk _ p) (Quotient.mk _ q) = projDiff K H p q := rfl

/-- Two path homology classes have zero `classProjDiff` if and only if they are equal. -/
theorem classProjDiff_eq_zero_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    {u v : ι} (c₁ c₂ : PathHomologyClass K u v) :
    classProjDiff K hH c₁ c₂ = 0 ↔ c₁ = c₂ := by
  refine Quotient.inductionOn₂ c₁ c₂ fun p q ↦ ?_
  rw [classProjDiff_mk, projDiff_eq_zero_iff_areHomologous K hH, Quotient.eq'']
  rfl

/-- The soft-constrained Lagrangian objective `C^α(τ, τ̄) = W(τ) + α Δγ(τ, τ̄)` with penalty
weight `α : ℝ`. -/
noncomputable def softHomologyCost (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {u₁ v₁ u₂ v₂ : ι}
    (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂) : ℝ :=
  walkWeight K w p + α * projDiff K H p q

/-- Definitional equation for `softHomologyCost`. -/
theorem softHomologyCost_def (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {u₁ v₁ u₂ v₂ : ι}
    (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂) :
    softHomologyCost K w H α p q = walkWeight K w p + α * projDiff K H p q := rfl

/-- When `harmonicProj K H p = harmonicProj K H q`, `softHomologyCost K w H α p q` equals
`walkWeight K w p` independently of `α`. -/
@[simp, grind =]
theorem softHomologyCost_of_harmonicProj_eq (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {u₁ v₁ u₂ v₂ : ι}
    {p : K.oneSkeleton.Walk u₁ v₁} {q : K.oneSkeleton.Walk u₂ v₂}
    (hpq : harmonicProj K H p = harmonicProj K H q) :
    softHomologyCost K w H α p q = walkWeight K w p := by
  rw [softHomologyCost_def, (projDiff_eq_zero_iff K H p q).mpr hpq, mul_zero, add_zero]

/-- For homologous walks between the same endpoints, `softHomologyCost` reduces to `walkWeight`. -/
theorem softHomologyCost_of_areHomologous (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1} (hH : IsHarmonicSpanning K H)
    (α : ℝ) {u v : ι} {p q : K.oneSkeleton.Walk u v} (hpq : AreHomologous K p q) :
    softHomologyCost K w H α p q = walkWeight K w p :=
  softHomologyCost_of_harmonicProj_eq K w H α
    ((areHomologous_iff_harmonicProj_eq K hH).mp hpq)

/-- For `0 ≤ α`, the weighted length `walkWeight K w p` is a lower bound on
`softHomologyCost K w H α p q`. -/
theorem walkWeight_le_softHomologyCost (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {α : ℝ} (hα : 0 ≤ α) {u₁ v₁ u₂ v₂ : ι}
    (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂) :
    walkWeight K w p ≤ softHomologyCost K w H α p q := by
  rw [softHomologyCost_def]
  exact le_add_of_nonneg_right (mul_nonneg hα (projDiff_nonneg K H p q))

/-- Monotonicity of `softHomologyCost` in the penalty parameter `α`. -/
theorem softHomologyCost_mono_alpha (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {u₁ v₁ u₂ v₂ : ι}
    (p : K.oneSkeleton.Walk u₁ v₁) (q : K.oneSkeleton.Walk u₂ v₂) :
    softHomologyCost K w H α₁ p q ≤ softHomologyCost K w H α₂ p q := by
  rw [softHomologyCost_def, softHomologyCost_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hα (projDiff_nonneg K H p q)) _

end SoftHomologyObjective

/-! ### 2. Hard-constrained problem `(P1)`, soft problem `(P2)`, and penalty exactness -/

section WalkFiniteness

variable {ι : Type*}

private lemma finite_list_length_eq {α : Type*} [Finite α] :
    (n : ℕ) → Finite {l : List α // l.length = n}
  | 0 => Finite.of_equiv Unit
      { toFun := fun _ ↦ ⟨[], rfl⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨l, hl⟩ ↦ by cases l <;> simp at hl ⊢ }
  | n + 1 =>
    let _ := finite_list_length_eq (α := α) n
    Finite.of_equiv (α × {l : List α // l.length = n})
      { toFun := fun ⟨x, l, hl⟩ ↦ ⟨x :: l, by simp [hl]⟩
        invFun := fun ⟨l, hl⟩ ↦ match l, hl with
          | x :: xs, h => ⟨x, ⟨xs, by simpa using h⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨l, hl⟩ ↦ by cases l <;> simp at hl ⊢ }

private lemma finite_list_length_le {α : Type*} [Finite α] (N : ℕ) :
    Finite {l : List α // l.length ≤ N} := by
  let _ : ∀ k : Fin (N + 1), Finite {l : List α // l.length = k.1} :=
    fun k ↦ finite_list_length_eq k.1
  refine Finite.of_injective
    (fun l : {l : List α // l.length ≤ N} ↦
      (⟨⟨l.1.length, Nat.lt_succ_of_le l.2⟩, ⟨l.1, rfl⟩⟩ :
        Σ k : Fin (N + 1), {l : List α // l.length = k.1})) ?_
  intro l₁ l₂ h
  have hval := congrArg
    (fun x : Σ k : Fin (N + 1), {l : List α // l.length = k.1} ↦ x.2.1) h
  exact Subtype.ext hval

private lemma finite_walk_length_le [Finite ι] (K : AbstractSimplicialComplex ι)
    (u v : ι) (N : ℕ) :
    Finite {p : K.oneSkeleton.Walk u v // p.length ≤ N} := by
  have _ := finite_list_length_le (α := ι) (N + 1)
  refine Finite.of_injective
    (fun p : {p : K.oneSkeleton.Walk u v // p.length ≤ N} ↦
      (⟨p.1.support, by simp [p.2]⟩ : {l : List ι // l.length ≤ N + 1})) ?_
  intro p₁ p₂ h
  exact Subtype.ext (SimpleGraph.Walk.support_injective (congrArg Subtype.val h))

private lemma exists_pos_edgeWeight_lower_bound [Finite ι]
    (K : AbstractSimplicialComplex ι) {w : K.RealizationCell 1 → ℝ}
    (hw : IsPositiveEdgeWeight K w) :
    ∃ wMin : ℝ, 0 < wMin ∧ ∀ {u v : ι} (h : K.oneSkeleton.Adj u v), wMin ≤ adjWeight K w h := by
  by_cases hne : Nonempty (K.RealizationCell 1)
  · let _ := Fintype.ofFinite (K.RealizationCell 1)
    let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
    refine ⟨wMin, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro e _
      exact hw e
    · intro u v h
      exact Finset.inf'_le w (Finset.mem_univ (edgeCell K h))
  · refine ⟨1, zero_lt_one, fun {u v} h ↦ False.elim (hne ⟨edgeCell K h⟩)⟩

private lemma walkWeight_ge_length_mul (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {wMin : ℝ}
    (hwMin : ∀ {u v : ι} (h : K.oneSkeleton.Adj u v), wMin ≤ adjWeight K w h)
    {u v : ι} (p : K.oneSkeleton.Walk u v) :
    (p.length : ℝ) * wMin ≤ walkWeight K w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((p.length : ℝ) * wMin) wMin, walkWeight_cons]
    exact add_le_add (hwMin h) ih

end WalkFiniteness

section ProblemFormulations

variable {ι : Type*} [LinearOrder ι]

/-- `τStar` is a global minimizer of the hard homology-constrained shortest-path problem `(P1)`
with reference walk `τBar`: it has the same harmonic projection as `τBar` and achieves minimal
weighted length among all walks from `u` to `v` with that harmonic projection. -/
def IsHardHomologyMinimizer (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u v : ι} (τBar τStar : K.oneSkeleton.Walk u v) : Prop :=
  harmonicProj K H τStar = harmonicProj K H τBar ∧
    ∀ τ : K.oneSkeleton.Walk u v,
      harmonicProj K H τ = harmonicProj K H τBar → walkWeight K w τStar ≤ walkWeight K w τ

/-- Definitional characterization of `IsHardHomologyMinimizer`. -/
theorem isHardHomologyMinimizer_def (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u v : ι} (τBar τStar : K.oneSkeleton.Walk u v) :
    IsHardHomologyMinimizer K w H τBar τStar ↔
      harmonicProj K H τStar = harmonicProj K H τBar ∧
        ∀ τ : K.oneSkeleton.Walk u v,
          harmonicProj K H τ = harmonicProj K H τBar → walkWeight K w τStar ≤ walkWeight K w τ :=
  Iff.rfl

/-- `τStar` is a global minimizer of the soft homology-constrained problem `(P2)` at penalty
parameter `α`: `C^α(τStar, τBar) ≤ C^α(τ, τBar)` for every walk `τ` from `u` to `v`. -/
def IsSoftHomologyMinimizer (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {u v : ι} (τBar τStar : K.oneSkeleton.Walk u v) : Prop :=
  ∀ τ : K.oneSkeleton.Walk u v,
    softHomologyCost K w H α τStar τBar ≤ softHomologyCost K w H α τ τBar

/-- Definitional characterization of `IsSoftHomologyMinimizer`. -/
theorem isSoftHomologyMinimizer_def (K : AbstractSimplicialComplex ι)
    (w : K.RealizationCell 1 → ℝ) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    (α : ℝ) {u v : ι} (τBar τStar : K.oneSkeleton.Walk u v) :
    IsSoftHomologyMinimizer K w H α τBar τStar ↔
      ∀ τ : K.oneSkeleton.Walk u v,
        softHomologyCost K w H α τStar τBar ≤ softHomologyCost K w H α τ τBar :=
  Iff.rfl

/-- On any finite simplicial complex with positive edge weights, the hard homology-constrained
shortest-path problem `(P1)` attains a global minimum for every reference walk `τBar`. -/
theorem exists_isHardHomologyMinimizer [Finite ι]
    (K : AbstractSimplicialComplex ι) {w : K.RealizationCell 1 → ℝ}
    (hw : IsPositiveEdgeWeight K w) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u v : ι} (τBar : K.oneSkeleton.Walk u v) :
    ∃ τStar : K.oneSkeleton.Walk u v, IsHardHomologyMinimizer K w H τBar τStar := by
  obtain ⟨wMin, hwMin_pos, hwMin⟩ := exists_pos_edgeWeight_lower_bound K hw
  obtain ⟨N, hN⟩ := exists_nat_gt (walkWeight K w τBar / wMin)
  have hN_mul : walkWeight K w τBar < (N : ℝ) * wMin :=
    (div_lt_iff₀ hwMin_pos).mp hN
  let _ := finite_walk_length_le K u v N
  let _ := Fintype.ofFinite {p : K.oneSkeleton.Walk u v // p.length ≤ N}
  let S : Finset {p : K.oneSkeleton.Walk u v // p.length ≤ N} :=
    Finset.univ.filter fun p ↦ harmonicProj K H p.1 = harmonicProj K H τBar
  have hτBar_len : τBar.length ≤ N := by
    by_contra hlt
    push Not at hlt
    have hle1 : (N : ℝ) * wMin ≤ (τBar.length : ℝ) * wMin :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) hwMin_pos.le
    have hle2 := walkWeight_ge_length_mul K w hwMin τBar
    linarith
  have hS_ne : S.Nonempty := ⟨⟨τBar, hτBar_len⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨pMin, hpMin_mem, hpMin_le⟩ :=
    Finset.exists_min_image S (fun p ↦ walkWeight K w p.1) hS_ne
  refine ⟨pMin.1, (Finset.mem_filter.mp hpMin_mem).2, fun τ hτ ↦ ?_⟩
  by_cases hlen : τ.length ≤ N
  · exact hpMin_le ⟨τ, hlen⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩)
  · push Not at hlen
    have hpMin_le_τBar : walkWeight K w pMin.1 ≤ walkWeight K w τBar :=
      hpMin_le ⟨τBar, hτBar_len⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    have hle1 : (N : ℝ) * wMin ≤ (τ.length : ℝ) * wMin :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen.le) hwMin_pos.le
    have hle2 := walkWeight_ge_length_mul K w hwMin τ
    linarith

/-- **Exact Penalty Theorem (Proposition 2)**: on a finite simplicial complex with positive edge
weights, if `τStar` is a minimizer of `(P1)`, there exists a threshold `α₀ > 0` such that for
every `α > α₀`, `τStar` is a global minimizer of `(P2)` and strictly beats every walk outside the
target harmonic class. -/
theorem exists_threshold_softHomologyMinimizer_of_hardHomologyMinimizer [Finite ι]
    (K : AbstractSimplicialComplex ι) {w : K.RealizationCell 1 → ℝ}
    (hw : IsPositiveEdgeWeight K w) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u v : ι} {τBar τStar : K.oneSkeleton.Walk u v}
    (hStar : IsHardHomologyMinimizer K w H τBar τStar) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ < α →
      IsSoftHomologyMinimizer K w H α τBar τStar ∧
      ∀ τ : K.oneSkeleton.Walk u v,
        harmonicProj K H τ ≠ harmonicProj K H τBar →
        softHomologyCost K w H α τStar τBar < softHomologyCost K w H α τ τBar := by
  obtain ⟨wMin, hwMin_pos, hwMin⟩ := exists_pos_edgeWeight_lower_bound K hw
  obtain ⟨N, hN⟩ := exists_nat_gt (walkWeight K w τStar / wMin)
  have hN_mul : walkWeight K w τStar < (N : ℝ) * wMin :=
    (div_lt_iff₀ hwMin_pos).mp hN
  let B := {p : K.oneSkeleton.Walk u v // p.length ≤ N}
  let _ := finite_walk_length_le K u v N
  let _ := Fintype.ofFinite B
  let ratio : B → ℝ := fun p ↦
    if harmonicProj K H p.1 = harmonicProj K H τBar then 0
    else (walkWeight K w τStar - walkWeight K w p.1) / projDiff K H p.1 τBar
  let M : ℝ := ∑ p : B, max (ratio p) 0
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun p _ ↦ le_max_right _ _
  refine ⟨M + 1, by linarith, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := by linarith
  have hStarCost : softHomologyCost K w H α τStar τBar = walkWeight K w τStar :=
    softHomologyCost_of_harmonicProj_eq K w H α hStar.1
  have hstrict : ∀ τ : K.oneSkeleton.Walk u v,
      harmonicProj K H τ ≠ harmonicProj K H τBar →
      softHomologyCost K w H α τStar τBar < softHomologyCost K w H α τ τBar := by
    intro τ hneq
    have hdiff_pos : 0 < projDiff K H τ τBar := by
      refine lt_of_le_of_ne (projDiff_nonneg K H τ τBar) ?_
      exact Ne.symm (mt (projDiff_eq_zero_iff K H τ τBar).mp hneq)
    by_cases hlen : τ.length ≤ N
    · have hle_M : ratio (⟨τ, hlen⟩ : B) ≤ M :=
        le_trans (le_max_left _ _) (Finset.single_le_sum (fun p _ ↦ le_max_right _ _)
          (Finset.mem_univ (⟨τ, hlen⟩ : B)))
      have hratio_eq : ratio (⟨τ, hlen⟩ : B) =
          (walkWeight K w τStar - walkWeight K w τ) / projDiff K H τ τBar := by
        simp [ratio, hneq]
      have hratio_lt_α :
          (walkWeight K w τStar - walkWeight K w τ) / projDiff K H τ τBar < α := by
        linarith
      have hmul : walkWeight K w τStar - walkWeight K w τ < α * projDiff K H τ τBar :=
        (div_lt_iff₀ hdiff_pos).mp hratio_lt_α
      rw [hStarCost, softHomologyCost_def]
      linarith
    · push Not at hlen
      have hlen_le : (N : ℝ) * wMin ≤ (τ.length : ℝ) * wMin :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen.le) hwMin_pos.le
      have hw_le := walkWeight_ge_length_mul K w hwMin τ
      have hpen_pos : 0 < α * projDiff K H τ τBar := mul_pos hα_pos hdiff_pos
      rw [hStarCost, softHomologyCost_def]
      linarith
  refine ⟨fun τ ↦ ?_, hstrict⟩
  by_cases heq : harmonicProj K H τ = harmonicProj K H τBar
  · rw [hStarCost, softHomologyCost_of_harmonicProj_eq K w H α heq]
    exact hStar.2 τ heq
  · exact (hstrict τ heq).le

/-- Converse exactness above the threshold `α₀`: if `τStar` minimizes `(P1)` and `α > α₀`, then
every global minimizer `τ` of `(P2)` has the same harmonic projection as `τBar` (hence is
homologous to `τBar` when `H` is harmonic-spanning) and minimizes `(P1)`. -/
theorem isHardHomologyMinimizer_of_isSoftHomologyMinimizer_of_large_alpha [Finite ι]
    (K : AbstractSimplicialComplex ι) {w : K.RealizationCell 1 → ℝ}
    (hw : IsPositiveEdgeWeight K w) {D : ℕ}
    (H : EuclideanSpace ℝ (Fin D) →L[ℝ] K.HilbertChain 1)
    {u v : ι} {τBar τStar : K.oneSkeleton.Walk u v}
    (hStar : IsHardHomologyMinimizer K w H τBar τStar) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ < α →
      ∀ τ : K.oneSkeleton.Walk u v,
        IsSoftHomologyMinimizer K w H α τBar τ → IsHardHomologyMinimizer K w H τBar τ := by
  obtain ⟨α₀, hα₀, hmain⟩ :=
    exists_threshold_softHomologyMinimizer_of_hardHomologyMinimizer K hw H hStar
  refine ⟨α₀, hα₀, fun α hα τ hτ ↦ ?_⟩
  obtain ⟨_, hstrict⟩ := hmain α hα
  have hproj : harmonicProj K H τ = harmonicProj K H τBar := by
    by_contra hneq
    exact not_lt_of_ge (hτ τStar) (hstrict τ hneq)
  refine ⟨hproj, fun σ hσ ↦ ?_⟩
  have hle := hτ σ
  rw [softHomologyCost_of_harmonicProj_eq K w H α hproj,
    softHomologyCost_of_harmonicProj_eq K w H α hσ] at hle
  exact hle

end ProblemFormulations

/-! ### 3. Failure of Bellman optimal substructure for `C^α` -/

section FailureOfOptimalSubstructure

/-- On the hollow triangle `S¹₃ = standardSuccSimplexBoundary 1` with unit edge weights and
canonical harmonic projection, the soft-constrained cost `C^α(·, τ̄)` violates prefix optimal
substructure: there exist two partial walks `p₁, p₂` from `0` to `2` and a common suffix `σ`
from `2` to `2` such that `C^α(p₂, τ̄) < C^α(p₁, τ̄)`, yet
`C^α(p₁ + σ, τ̄) < C^α(p₂ + σ, τ̄)`. -/
theorem not_optimalSubstructure_softHomologyCost :
    let K : AbstractSimplicialComplex (Fin 3) := standardSuccSimplexBoundary 1
    let w : K.RealizationCell 1 → ℝ := fun _ ↦ 1
    let H := canonicalHarmonicOp K
    ∃ (α : ℝ) (τBar p₁ p₂ : K.oneSkeleton.Walk 0 2) (σ : K.oneSkeleton.Walk 2 2),
      0 < α ∧
      softHomologyCost K w H α p₂ τBar < softHomologyCost K w H α p₁ τBar ∧
      softHomologyCost K w H α (p₁.append σ) τBar <
        softHomologyCost K w H α (p₂.append σ) τBar := by
  intro K w H
  have h01 : K.oneSkeleton.Adj 0 1 := by
    rw [oneSkeleton_adj]
    exact ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by simp, by decide⟩⟩
  have h12 : K.oneSkeleton.Adj 1 2 := by
    rw [oneSkeleton_adj]
    exact ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by simp, by decide⟩⟩
  have h02 : K.oneSkeleton.Adj 0 2 := by
    rw [oneSkeleton_adj]
    exact ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by simp, by decide⟩⟩
  let p₁ : K.oneSkeleton.Walk 0 2 := .cons h01 (.cons h12 .nil)
  let σ : K.oneSkeleton.Walk 2 2 := .cons h02.symm (.cons h01 (.cons h12 .nil))
  let p₂ : K.oneSkeleton.Walk 0 2 := p₁.append σ
  let τBar : K.oneSkeleton.Walk 0 2 := p₂
  have hnot_hom : ¬ AreHomologous K p₁ (.cons h02 .nil) := by
    rw [areHomologous_iff]
    rintro ⟨c2, hc2⟩
    have hempty : ∀ c : K.RealizationCell 2, False := by
      intro c
      have hsub := (mem_standardSuccSimplexBoundary_iff.mp c.1.2).2
      have hcard := Finset.card_lt_card hsub
      rw [c.2, Finset.card_fin] at hcard
      omega
    have hc2_zero : c2 = 0 := by ext c; exact (hempty c).elim
    rw [hc2_zero, ContinuousLinearMap.coe_coe, map_zero] at hc2
    have hcoeff := congrArg (fun x : K.HilbertChain 1 ↦ x (edgeCell K h01)) hc2.symm
    have hne12 : edgeCell K h12 ≠ edgeCell K h01 := by
      intro heq
      have hv := congrArg (fun e : K.RealizationCell 1 ↦ e.1.1) heq
      rw [edgeCell_val, edgeCell_val] at hv
      have h0mem : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by rw [hv]; simp
      revert h0mem; decide
    have hne02 : edgeCell K h02 ≠ edgeCell K h01 := by
      intro heq
      have hv := congrArg (fun e : K.RealizationCell 1 ↦ e.1.1) heq
      rw [edgeCell_val, edgeCell_val] at hv
      have h1mem : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by rw [hv]; simp
      revert h1mem; decide
    simp only [p₁, walkChain_cons, walkChain_nil, add_zero,
      edgeChain_of_lt K h01 (by decide : (0 : Fin 3) < 1),
      edgeChain_of_lt K h12 (by decide : (1 : Fin 3) < 2),
      edgeChain_of_lt K h02 (by decide : (0 : Fin 3) < 2),
      lp.coeFn_zero, Pi.zero_apply, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
      hilbertBasis_apply_self, hilbertBasis_apply_of_ne K 1 hne12.symm,
      hilbertBasis_apply_of_ne K 1 hne02.symm] at hcoeff
    norm_num at hcoeff
  let z : EuclideanSpace ℝ (Fin (K.bettiNumber ℝ 1)) := harmonicProj K H σ
  have hz_eq : z = harmonicProj K H p₁ - harmonicProj K H (.cons h02 .nil) := by
    simp only [z, σ, p₁, harmonicProj_cons, harmonicProj_nil, add_zero,
      edgeHarmonicProj_symm K H h02]
    abel
  have hz_ne : z ≠ 0 := by
    rw [hz_eq, sub_ne_zero]
    exact mt (areHomologous_iff_harmonicProj_eq K (isHarmonicSpanning_canonicalHarmonicOp K)).mpr
      hnot_hom
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  refine ⟨10 / ‖z‖, τBar, p₁, p₂, σ, div_pos (by norm_num) hznorm_pos, ?_, ?_⟩
  · have hw1 : walkWeight K w p₁ = 2 := by
      simp [p₁, w]; norm_num
    have hwσ : walkWeight K w σ = 3 := by
      simp [σ, w]; norm_num
    have hw2 : walkWeight K w p₂ = 5 := by
      simp [p₂, walkWeight_append, hw1, hwσ]; norm_num
    have hd2 : projDiff K H p₂ τBar = 0 := projDiff_self K H p₂
    have hd1 : projDiff K H p₁ τBar = ‖z‖ := by
      rw [projDiff_def]
      have hsub : harmonicProj K H p₁ - harmonicProj K H τBar = -z := by
        simp only [τBar, p₂, z, harmonicProj_append]
        abel
      rw [hsub, norm_neg]
    rw [softHomologyCost_def, softHomologyCost_def, hw2, hw1, hd2, hd1, mul_zero, add_zero,
      div_mul_cancel₀ _ hznorm_pos.ne']
    norm_num
  · have hw1 : walkWeight K w p₁ = 2 := by
      simp [p₁, w]; norm_num
    have hwσ : walkWeight K w σ = 3 := by
      simp [σ, w]; norm_num
    have hw2 : walkWeight K w p₂ = 5 := by
      simp [p₂, walkWeight_append, hw1, hwσ]; norm_num
    have hd1s : projDiff K H (p₁.append σ) τBar = 0 := projDiff_self K H p₂
    have hd2s : projDiff K H (p₂.append σ) τBar = ‖z‖ := by
      rw [projDiff_def]
      have hsub : harmonicProj K H (p₂.append σ) - harmonicProj K H τBar = z := by
        simp only [τBar, p₂, z, harmonicProj_append]
        abel
      rw [hsub]
    rw [softHomologyCost_def, softHomologyCost_def, walkWeight_append, walkWeight_append,
      hw1, hw2, hwσ, hd1s, hd2s, mul_zero, add_zero, div_mul_cancel₀ _ hznorm_pos.ne']
    norm_num

end FailureOfOptimalSubstructure

end Papers.arxiv_2406_19551
