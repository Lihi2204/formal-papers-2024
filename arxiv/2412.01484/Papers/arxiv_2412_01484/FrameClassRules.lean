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

public import Papers.arxiv_2412_01484.FormulaEncoding

/-!
# Zero-Premise Axiom Extensions of $\mathscr{TC}$ and $\mathscr{TC}'$

This module formalizes the tableau calculus extension from Section 4.2 (`main.tex:717`) and
Section 5 (`main.tex:934`) of Indrzejczak and Zawidzki (`arXiv:2412.01484v1`): given an arbitrary
set `Ax` of axioms, each $\alpha \in \mathrm{Ax}$ induces the zero-premise rule
$\frac{}{@_{\bm{j}}\alpha}$ for every nominal $\bm{j}$ present on the branch.

## Main declarations

- `Papers.arxiv_2412_01484.RuleStepAx`: single-step rule extending `RuleStep` with the
  zero-premise rule $\frac{}{@_{\bm{j}}\alpha}$ for $\alpha \in \mathrm{Ax}$ and
  $\bm{j} \in \mathrm{BranchNoms}(B)$.
- `Papers.arxiv_2412_01484.ClosedTabAx`, `Papers.arxiv_2412_01484.TabProofAx`: closed tableaux and
  tableau provability in the axiom-extended calculus.
- `Papers.arxiv_2412_01484.closedTabAx_empty_iff`: equivalence with `ClosedTab` when `Ax = ∅`.
- `Papers.arxiv_2412_01484.closedTabAx_finite_ax_subset`: compactness of axiom usage (every closed
  `Ax`-tableau uses only finitely many axioms from `Ax`).
- `Papers.arxiv_2412_01484.ClosedTabAx.mapSymbols`: transport of `ClosedTabAx` along signature
  morphisms.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u' v' w'

section FrameClassTableau

/-- Tableau rule step extending calculus variant `v` with the zero-premise frame-class axiom
rule $\frac{}{@_{\bm{j}}\alpha}$ for $\alpha \in \mathrm{Ax}$ and
$\bm{j} \in \mathrm{BranchNoms}(B)$ (`main.tex:717`). -/
inductive RuleStepAx {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (Ax : Set (Form Pred Cons Nom)) :
    CalculusVariant → Set (Form Pred Cons Nom) → List (Set (Form Pred Cons Nom)) → Prop
  | base {v : CalculusVariant} {B : Set (Form Pred Cons Nom)}
      {cs : List (Set (Form Pred Cons Nom))} :
      RuleStep v B cs → RuleStepAx Ax v B cs
  | axRule (v : CalculusVariant) (B : Set (Form Pred Cons Nom))
      (α : Form Pred Cons Nom) (j : Nom) :
      α ∈ Ax → j ∈ BranchNoms B → RuleStepAx Ax v B [{.atNom j α}]

/-- Closed tableau derivation starting from branch `B` in calculus variant `v` extended by
zero-premise axiom rules for `Ax`. -/
inductive ClosedTabAx {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (Ax : Set (Form Pred Cons Nom)) (v : CalculusVariant) :
    Set (Form Pred Cons Nom) → Prop
  | closed (B : Set (Form Pred Cons Nom)) : .bot ∈ B → ClosedTabAx Ax v B
  | step (B : Set (Form Pred Cons Nom)) (cs : List (Set (Form Pred Cons Nom))) :
      RuleStepAx Ax v B cs → (∀ C ∈ cs, ClosedTabAx Ax v (B ∪ C)) → ClosedTabAx Ax v B

/-- Tableau proof of $\varphi$ in calculus variant `v` extended by zero-premise axiom rules for
`Ax` (`main.tex:717`). -/
def TabProofAx {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (Ax : Set (Form Pred Cons Nom)) (v : CalculusVariant) (φ : Form Pred Cons Nom) : Prop :=
  ∃ j : Nom, j ∉ φ.noms ∧ ClosedTabAx Ax v {.neg (.atNom j φ)}

lemma tabProofAx_iff {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (Ax : Set (Form Pred Cons Nom)) (v : CalculusVariant) (φ : Form Pred Cons Nom) :
    TabProofAx Ax v φ ↔ ∃ j : Nom, j ∉ φ.noms ∧ ClosedTabAx Ax v {.neg (.atNom j φ)} :=
  Iff.rfl

/-- Every closed tableau in the base calculus embeds into `ClosedTabAx Ax`. -/
theorem ClosedTab.toClosedTabAx {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    (Ax : Set (Form Pred Cons Nom)) {v : CalculusVariant} {B : Set (Form Pred Cons Nom)}
    (h : ClosedTab v B) : ClosedTabAx Ax v B := by
  induction h with
  | closed B hbot => exact .closed B hbot
  | step B cs hstep _ ih => exact .step B cs (.base hstep) ih

/-- Without axioms (`Ax = ∅`), `ClosedTabAx` coincides with `ClosedTab`. -/
theorem closedTabAx_empty_iff {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {v : CalculusVariant} {B : Set (Form Pred Cons Nom)} :
    ClosedTabAx (∅ : Set (Form Pred Cons Nom)) v B ↔ ClosedTab v B := by
  constructor
  · intro h
    induction h with
    | closed B hbot => exact .closed B hbot
    | step B cs hstep _ ih =>
      cases hstep with
      | base hs => exact .step B cs hs ih
      | axRule α _ hα _ => exact absurd hα (Set.notMem_empty α)
  · exact ClosedTab.toClosedTabAx ∅

/-- Monotonicity of `ClosedTabAx` with respect to axiom sets. -/
theorem ClosedTabAx.mono {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {Ax₁ Ax₂ : Set (Form Pred Cons Nom)} (hAx : Ax₁ ⊆ Ax₂) {v : CalculusVariant}
    {B : Set (Form Pred Cons Nom)} (h : ClosedTabAx Ax₁ v B) : ClosedTabAx Ax₂ v B := by
  induction h with
  | closed B hbot => exact .closed B hbot
  | step B cs hstep _ ih =>
    cases hstep with
    | base hs => exact .step B cs (.base hs) ih
    | axRule α j hα hj => exact .step B _ (.axRule v B α j (hAx hα) hj) ih

private lemma closedTabAx_list_combine {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {Ax : Set (Form Pred Cons Nom)} {v : CalculusVariant} {B : Set (Form Pred Cons Nom)} :
    ∀ cs : List (Set (Form Pred Cons Nom)),
      (∀ C ∈ cs, ∃ L : List (Form Pred Cons Nom),
        (∀ α ∈ L, α ∈ Ax) ∧ ClosedTabAx {α | α ∈ L} v (B ∪ C)) →
      ∃ L : List (Form Pred Cons Nom),
        (∀ α ∈ L, α ∈ Ax) ∧ ∀ C ∈ cs, ClosedTabAx {α | α ∈ L} v (B ∪ C)
  | [], _ => ⟨[], fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | C :: cs, h => by
    rcases h C (by simp) with ⟨L₁, hL₁, hC₁⟩
    rcases closedTabAx_list_combine cs (fun D hD ↦ h D (by simp [hD])) with ⟨L₂, hL₂, hcs₂⟩
    refine ⟨L₁ ++ L₂, fun α hα ↦ ?_, fun D hD ↦ ?_⟩
    · rcases List.mem_append.mp hα with h1 | h2
      · exact hL₁ α h1
      · exact hL₂ α h2
    · simp only [List.mem_cons] at hD
      rcases hD with rfl | hD'
      · exact hC₁.mono fun _ hα ↦ List.mem_append_left L₂ hα
      · exact (hcs₂ D hD').mono fun _ hα ↦ List.mem_append_right L₁ hα

/-- Compactness of axiom usage: any closed `Ax`-tableau uses only a finite list of axioms from
`Ax`. -/
theorem closedTabAx_finite_ax_subset {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {Ax : Set (Form Pred Cons Nom)} {v : CalculusVariant} {B : Set (Form Pred Cons Nom)}
    (h : ClosedTabAx Ax v B) :
    ∃ L : List (Form Pred Cons Nom), (∀ α ∈ L, α ∈ Ax) ∧ ClosedTabAx {α | α ∈ L} v B := by
  induction h with
  | closed B hbot => exact ⟨[], fun _ h ↦ by simp at h, .closed B hbot⟩
  | step B cs hstep _ ih =>
    rcases closedTabAx_list_combine cs ih with ⟨L, hL, hcsL⟩
    cases hstep with
    | base hs => exact ⟨L, hL, .step B cs (.base hs) hcsL⟩
    | axRule α j hα hj =>
      refine ⟨α :: L, fun β hβ ↦ ?_, .step B _ (.axRule v B α j (by simp) hj) fun C hC ↦ ?_⟩
      · rcases List.mem_cons.mp hβ with rfl | hβ'
        · exact hα
        · exact hL β hβ'
      · exact (hcsL C hC).mono fun _ hβ ↦ List.mem_cons_of_mem α hβ

/-- Every conclusion branch of a `RuleStepAx` step is finite. -/
lemma ruleStepAx_finite_conclusions {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}
    {Ax : Set (Form Pred Cons Nom)} {v : CalculusVariant} {B : Set (Form Pred Cons Nom)}
    {cs : List (Set (Form Pred Cons Nom))} (h : RuleStepAx Ax v B cs) :
    ∀ C ∈ cs, C.Finite := by
  cases h with
  | base hs => exact ruleStep_finite_conclusions hs
  | axRule _ _ _ _ =>
    intro C hC
    rw [List.mem_singleton] at hC
    subst hC
    exact Set.finite_singleton _

/-- Lift a `ClosedTabAx` derivation along a signature morphism `(fP, fC, fN)` with injective
`fN`. -/
theorem ClosedTabAx.mapSymbols {Pred₁ : ℕ → Type u} {Cons₁ : Type v} {Nom₁ : Type w}
    {Pred₂ : ℕ → Type u'} {Cons₂ : Type v'} {Nom₂ : Type w'}
    (fP : ∀ {n : ℕ}, Pred₁ n → Pred₂ n) (fC : Cons₁ → Cons₂) (fN : Nom₁ → Nom₂)
    (hfN : Function.Injective fN)
    {Ax₁ : Set (Form Pred₁ Cons₁ Nom₁)} {Ax₂ : Set (Form Pred₂ Cons₂ Nom₂)}
    (hAx : ∀ α ∈ Ax₁, α.mapSymbols fP fC fN ∈ Ax₂)
    {v : CalculusVariant} {B : Set (Form Pred₁ Cons₁ Nom₁)} (h : ClosedTabAx Ax₁ v B) :
    ClosedTabAx Ax₂ v ((fun φ ↦ Form.mapSymbols fP fC fN φ) '' B) := by
  induction h with
  | closed B hbot => exact .closed _ ⟨.bot, hbot, Form.mapSymbols_bot fP fC fN⟩
  | step B cs hstep _ ih =>
    cases hstep with
    | base hs =>
      refine .step _ _ (.base (ruleStep_mapSymbols fP fC fN hfN hs)) fun D hD ↦ ?_
      rw [List.mem_map] at hD
      rcases hD with ⟨C, hC, rfl⟩
      rw [← Set.image_union]
      exact ih C hC
    | axRule α j hα hj =>
      have hj' : fN j ∈ BranchNoms ((fun φ ↦ Form.mapSymbols fP fC fN φ) '' B) := by
        rw [branchNoms_image_mapSymbols]
        exact ⟨j, hj, rfl⟩
      refine .step _ _ (.axRule v _ (α.mapSymbols fP fC fN) (fN j) (hAx α hα) hj')
        fun D hD ↦ ?_
      rw [List.mem_singleton] at hD
      subst hD
      have himg : ((fun φ ↦ Form.mapSymbols fP fC fN φ) '' (B ∪ {.atNom j α})) =
          ((fun φ ↦ Form.mapSymbols fP fC fN φ) '' B) ∪
            {.atNom (fN j) (α.mapSymbols fP fC fN)} := by
        rw [Set.image_union, Set.image_singleton, Form.mapSymbols_atNom]
      rw [← himg]
      exact ih {.atNom j α} (by simp)

end FrameClassTableau

end Papers.arxiv_2412_01484
