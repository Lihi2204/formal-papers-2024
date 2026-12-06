module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt and David Pym,
   "Base-extension Semantics for S5 Modal Logic", arXiv:2403.19431 (v1),
   https://arxiv.org/abs/2403.19431v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.KripkeSemantics
public import Papers.arxiv_2403_19431.ClassicalBase
public import Papers.arxiv_2403_19431.Kripke

/-!
# Single-Agent Non-Euclidean Modal Base-Extension Semantics and Equivalence Collapse

Single-agent non-Euclidean modal base-extension semantics (`K`, `KT`, `K4`, `S4`) from Section 3.2
of Timo Eckhardt and David Pym, *Base-extension Semantics for S5 Modal Logic*
(`arXiv:2403.19431v1`), together with the consistency-guard analysis of Definition 3.7(d), the
Section 4 equivalence-relation collapse theorems motivating the revised $S5$ modal relations, and
concrete benchmarks over `ℕ`.

## Main declarations

- `Papers.arxiv_2403_19431.BaseExtension.IsOldModalRel`,
  `Papers.arxiv_2403_19431.BaseExtension.IsOldSystemModalRel`,
  `Papers.arxiv_2403_19431.BaseExtension.OldModalSupports`,
  `Papers.arxiv_2403_19431.BaseExtension.OldModalEntails`,
  `Papers.arxiv_2403_19431.BaseExtension.OldModalValid`,
  `Papers.arxiv_2403_19431.BaseExtension.OldSystemValid`: literal single-agent modal relations
  and $\gamma$-validity for $\gamma \in \{K, KT, K4, S4\}$.
- `Papers.arxiv_2403_19431.BaseExtension.oldModalRel_equiv_collapse`,
  `Papers.arxiv_2403_19431.BaseExtension.oldModalRel_refl_euclidean_collapse`,
  `Papers.arxiv_2403_19431.BaseExtension.not_isOldModalRel_of_equiv`,
  `Papers.arxiv_2403_19431.BaseExtension.not_isOldModalRel`: equivalence-relation collapse and
  inconsistency of unguarded downward left-subset closure over nonempty `P`.
- `Papers.arxiv_2403_19431.BaseExtension.IsGuardedOldModalRel`,
  `Papers.arxiv_2403_19431.BaseExtension.IsGuardedOldSystemModalRel`,
  `Papers.arxiv_2403_19431.BaseExtension.GuardedOldSystemValid`,
  `Papers.arxiv_2403_19431.BaseExtension.closureSubsetOldModalRel`,
  `Papers.arxiv_2403_19431.BaseExtension.guardedOldModalRel_equiv_collapse`: consistency-guarded
  repair inhabiting `K`/`KT`/`K4`/`S4` while still collapsing every equivalence relation across
  consistent bases.
- `Papers.arxiv_2403_19431.BaseExtension.natChainBase`,
  `Papers.arxiv_2403_19431.BaseExtension.closureSubsetOldModalRel_nat_benchmark`: concrete
  benchmarks over `ℕ`.

## Source correspondence

Corresponds to `S5-igpl_1_.tex` (`arXiv:2403.19431v1`):

- Section 3.2, Definitions 3.6–3.8 (`lines 291–377`): `UnimodalFormula P`,
  `IsOldModalRel`,
  `IsOldSystemModalRel`, `IsGuardedOldModalRel`, `IsGuardedOldSystemModalRel`, `OldModalSupports`,
  `OldModalEntails`, `OldModalValid`, `OldSystemValid`, `GuardedOldSystemValid`,
  `guardedOldSystemInconsistent_iff`.
- Section 4 collapse remark (lines 468–469): `oldModalRel_equiv_collapse`,
  `oldModalRel_refl_euclidean_collapse`, `not_isOldModalRel_of_equiv`,
  `guardedOldModalRel_equiv_collapse`, `oldModalSupports_neg_box_var_of_guardedOldModalRel_equiv`.

## Formalization Notes

1. Definition 3.7(d) (`line 321`): states downward left-subset closure
   without restricting to consistent bases (unlike condition (c) on line 320 and Definition 4.3(d)
   on line 495). When `[Nonempty P]`, combining (a) at an inconsistent base `B`, unguarded (d)
   along `∅ ⊆ B`, and (b) at `∅` yields a contradiction (`not_isOldModalRel`). Guarding (d) by
   `IsConsistent B` (`IsGuardedOldModalRel`) admits concrete reflexive and transitive $S4$
   relations (`isGuardedOldModalRel_closureSubsetOldModalRel`) while still collapsing any
   equivalence relation across all consistent bases (`guardedOldModalRel_equiv_collapse`).
2. Section 4 collapse remark (line 468): cites condition (c) where downward subset closure (d) is
   used to pass from `(D, D) ∈ R` and `∅ ⊆ D` to `(∅, D) ∈ R`.
-/

public section

universe u

namespace Papers.arxiv_2403_19431

namespace BaseExtension

open EpistemicModal

/-! ### Single-Agent Non-Euclidean Modal Base-Extension Semantics and Equivalence Collapse -/

section NonEuclideanModal
variable {P : Type u}

/-- Syntactic embedding of propositional formulas `PropForm P` into modal formulas
`UnimodalFormula P`. -/
@[expose] def toUnimodal : PropForm P → UnimodalFormula P
  | .var p => .var p
  | .bot => .bot
  | .imp φ ψ => .imp (toUnimodal φ) (toUnimodal ψ)

lemma toUnimodal_def (φ : PropForm P) :
    toUnimodal φ = match φ with
      | .var p => .var p
      | .bot => .bot
      | .imp ψ₁ ψ₂ => .imp (toUnimodal ψ₁) (toUnimodal ψ₂) := by cases φ <;> rfl
@[simp, grind =] theorem toUnimodal_var (p : P) : toUnimodal (.var p : PropForm P) = .var p := rfl
@[simp, grind =] theorem toUnimodal_bot : toUnimodal (.bot : PropForm P) = .bot := rfl
@[simp, grind =] theorem toUnimodal_imp (φ ψ : PropForm P) :
    toUnimodal (φ.imp ψ) = (toUnimodal φ).imp (toUnimodal ψ) := rfl
@[simp, grind =] theorem toUnimodal_neg (φ : PropForm P) :
    toUnimodal φ.neg = (toUnimodal φ).neg := rfl

/-- Single-agent modal relation conditions on bases (`SetRel (Base P) (Base P)`), following the
literal four-clause specification for non-Euclidean modal systems. -/
structure IsOldModalRel (R : SetRel (Base P) (Base P)) : Prop where
  /-- Inconsistent bases access at least one inconsistent base and only inconsistent bases. -/
  inconsistent_rel : ∀ B : Base P, ClassicalSupports B .bot →
    (∃ C : Base P, (B, C) ∈ R ∧ ClassicalSupports C .bot) ∧
    (∀ D : Base P, (B, D) ∈ R → ClassicalSupports D .bot)
  /-- Consistent bases access only consistent bases. -/
  consistent_rel : ∀ B : Base P, ¬ ClassicalSupports B .bot →
    ∀ C : Base P, (B, C) ∈ R → ¬ ClassicalSupports C .bot
  /-- Non-maximal consistent left endpoints extend to strict supersets preserving right endpoints.
  -/
  exists_ssuperset : ∀ B C : Base P, IsConsistent B → (B, C) ∈ R →
    IsMaxCon B ∨ ∃ D : Base P, B ⊂ D ∧ (D, C) ∈ R
  /-- Left endpoints are closed downward under base inclusion. -/
  subset_left : ∀ B C : Base P, (B, C) ∈ R → ∀ D : Base P, D ⊆ B → (D, C) ∈ R

@[grind =] theorem isOldModalRel_iff {R : SetRel (Base P) (Base P)} :
    IsOldModalRel R ↔
      (∀ B : Base P, ClassicalSupports B .bot →
          (∃ C : Base P, (B, C) ∈ R ∧ ClassicalSupports C .bot) ∧
          (∀ D : Base P, (B, D) ∈ R → ClassicalSupports D .bot)) ∧
      (∀ B : Base P, ¬ ClassicalSupports B .bot →
          ∀ C : Base P, (B, C) ∈ R → ¬ ClassicalSupports C .bot) ∧
      (∀ B C : Base P, IsConsistent B → (B, C) ∈ R →
          IsMaxCon B ∨ ∃ D : Base P, B ⊂ D ∧ (D, C) ∈ R) ∧
      (∀ B C : Base P, (B, C) ∈ R → ∀ D : Base P, D ⊆ B → (D, C) ∈ R) :=
  ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨ha, hb, hc, hd⟩, fun ⟨ha, hb, hc, hd⟩ ↦ ⟨ha, hb, hc, hd⟩⟩

/-- Literal `γ`-modal relation on `Base P` combining `IsOldModalRel R` with the relational frame
condition `γ.SatisfiesFrameCond R`. -/
@[expose] def IsOldSystemModalRel (γ : ModalSystem) (R : SetRel (Base P) (Base P)) : Prop :=
  IsOldModalRel R ∧ γ.SatisfiesFrameCond R

lemma isOldSystemModalRel_def (γ : ModalSystem) (R : SetRel (Base P) (Base P)) :
    IsOldSystemModalRel γ R = (IsOldModalRel R ∧ γ.SatisfiesFrameCond R) := rfl

@[simp, grind =] theorem isOldSystemModalRel_iff {γ : ModalSystem}
    {R : SetRel (Base P) (Base P)} :
    IsOldSystemModalRel γ R ↔ IsOldModalRel R ∧ γ.SatisfiesFrameCond R := Iff.rfl

/-- Single-agent non-Euclidean modal base-extension support
$\Vdash^\gamma_{\mathscr{B}, \mathfrak{R}} \varphi$, where necessity quantifies over all supersets
`C ⊇ B` and `R`-successors `C'`. -/
@[expose]
def OldModalSupports (R : SetRel (Base P) (Base P)) (B : Base P) : UnimodalFormula P → Prop
  | .var p => p ∈ closure B
  | .bot => ∀ p : P, p ∈ closure B
  | .imp φ ψ => ∀ C : Base P, B ⊆ C → OldModalSupports R C φ → OldModalSupports R C ψ
  | .box φ => ∀ C C' : Base P, B ⊆ C → (C, C') ∈ R → OldModalSupports R C' φ

lemma oldModalSupports_def (R : SetRel (Base P) (Base P)) (B : Base P) (φ : UnimodalFormula P) :
    OldModalSupports R B φ = match φ with
      | .var p => p ∈ closure B
      | .bot => ∀ p : P, p ∈ closure B
      | .imp ψ₁ ψ₂ => ∀ C : Base P, B ⊆ C → OldModalSupports R C ψ₁ → OldModalSupports R C ψ₂
      | .box ψ => ∀ C C' : Base P, B ⊆ C → (C, C') ∈ R → OldModalSupports R C' ψ := by
  cases φ <;> rfl
@[simp, grind =] theorem oldModalSupports_var {R : SetRel (Base P) (Base P)} {B : Base P} {p : P} :
    OldModalSupports R B (.var p) ↔ p ∈ closure B := Iff.rfl
@[simp, grind =] theorem oldModalSupports_bot {R : SetRel (Base P) (Base P)} {B : Base P} :
    OldModalSupports R B .bot ↔ ∀ p : P, p ∈ closure B := Iff.rfl
@[simp, grind =] theorem oldModalSupports_imp {R : SetRel (Base P) (Base P)} {B : Base P}
    {φ ψ : UnimodalFormula P} :
    OldModalSupports R B (φ.imp ψ) ↔
      ∀ C : Base P, B ⊆ C → OldModalSupports R C φ → OldModalSupports R C ψ := Iff.rfl
@[simp, grind =] theorem oldModalSupports_box {R : SetRel (Base P) (Base P)} {B : Base P}
    {φ : UnimodalFormula P} :
    OldModalSupports R B (.box φ) ↔
      ∀ C C' : Base P, B ⊆ C → (C, C') ∈ R → OldModalSupports R C' φ := Iff.rfl
theorem oldModalSupports_neg {R : SetRel (Base P) (Base P)} {B : Base P}
    {φ : UnimodalFormula P} :
    OldModalSupports R B φ.neg ↔
      ∀ C : Base P, B ⊆ C → OldModalSupports R C φ → OldModalSupports R C .bot := by
  rw [UnimodalFormula.neg_def, oldModalSupports_imp]
@[simp] theorem oldModalSupports_top (R : SetRel (Base P) (Base P)) (B : Base P) :
    OldModalSupports R B .top := by
  rw [UnimodalFormula.top_def, oldModalSupports_neg]; exact fun _ _ h ↦ h

/-- Support of `.bot` in `OldModalSupports` coincides with `IsInconsistent B` independently of
`R`. -/
theorem oldModalSupports_bot_iff_isInconsistent {R : SetRel (Base P) (Base P)} {B : Base P} :
    OldModalSupports R B .bot ↔ IsInconsistent B := Iff.rfl

/-- Monotonicity of `OldModalSupports` along base inclusion `B₁ ⊆ B₂` for any relation `R`. -/
theorem OldModalSupports.mono {R : SetRel (Base P) (Base P)} {B₁ B₂ : Base P}
    {φ : UnimodalFormula P} (hsub : B₁ ⊆ B₂) (h : OldModalSupports R B₁ φ) :
    OldModalSupports R B₂ φ := by
  cases φ with
  | var p => exact closure_mono hsub h
  | bot => exact fun p ↦ closure_mono hsub (h p)
  | imp _ _ => exact fun C hB₂C hφ ↦ h C (hsub.trans hB₂C) hφ
  | box _ => exact fun C C' hB₂C hR ↦ h C C' (hsub.trans hB₂C) hR

/-- Local modus ponens for `OldModalSupports`. -/
theorem OldModalSupports.mp {R : SetRel (Base P) (Base P)} {B : Base P}
    {φ ψ : UnimodalFormula P} (himp : OldModalSupports R B (φ.imp ψ))
    (hφ : OldModalSupports R B φ) : OldModalSupports R B ψ := himp B Set.Subset.rfl hφ

/-- On embedded propositional formulas, `OldModalSupports R B` agrees with `ClassicalSupports B`. -/
@[simp, grind =] theorem oldModalSupports_toUnimodal_iff {R : SetRel (Base P) (Base P)} {B : Base P}
    {φ : PropForm P} :
    OldModalSupports R B (toUnimodal φ) ↔ ClassicalSupports B φ := by
  induction φ generalizing B with
  | var _ | bot => rfl
  | imp _ _ ihφ ihψ =>
    simp only [toUnimodal_imp, oldModalSupports_imp, classicalSupports_imp, ihφ, ihψ]

/-- Single-agent non-Euclidean modal consequence $\Gamma \Vdash^\gamma_{\mathscr{B}, \mathfrak{R}}
\varphi$. -/
@[expose]
def OldModalEntails (R : SetRel (Base P) (Base P)) (B : Base P) (Γ : Set (UnimodalFormula P))
    (φ : UnimodalFormula P) : Prop :=
  ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, OldModalSupports R C ψ) → OldModalSupports R C φ

lemma oldModalEntails_def (R : SetRel (Base P) (Base P)) (B : Base P)
    (Γ : Set (UnimodalFormula P)) (φ : UnimodalFormula P) :
    OldModalEntails R B Γ φ =
      ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, OldModalSupports R C ψ) → OldModalSupports R C φ := rfl
@[grind =] theorem oldModalEntails_iff {R : SetRel (Base P) (Base P)} {B : Base P}
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} :
    OldModalEntails R B Γ φ ↔
      ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, OldModalSupports R C ψ) → OldModalSupports R C φ := Iff.rfl
@[simp, grind =] theorem oldModalEntails_empty_iff {R : SetRel (Base P) (Base P)} {B : Base P}
    {φ : UnimodalFormula P} :
    OldModalEntails R B ∅ φ ↔ OldModalSupports R B φ :=
  ⟨fun h ↦ h B Set.Subset.rfl fun _ hmem ↦ False.elim hmem, fun h _ hBC _ ↦ h.mono hBC⟩
@[simp, grind =] theorem oldModalEntails_singleton_iff {R : SetRel (Base P) (Base P)} {B : Base P}
    {φ ψ : UnimodalFormula P} :
    OldModalEntails R B {φ} ψ ↔ OldModalSupports R B (φ.imp ψ) := by
  simp only [oldModalEntails_iff, Set.mem_singleton_iff, forall_eq, oldModalSupports_imp]

/-- Minimal (`K`) modal validity with respect to `IsOldModalRel`. -/
@[expose] def OldModalValid (φ : UnimodalFormula P) : Prop :=
  ∀ R : SetRel (Base P) (Base P), IsOldModalRel R → ∀ B : Base P, OldModalSupports R B φ

lemma oldModalValid_def (φ : UnimodalFormula P) :
    OldModalValid φ =
      ∀ R : SetRel (Base P) (Base P), IsOldModalRel R → ∀ B : Base P, OldModalSupports R B φ := rfl
@[grind =] theorem oldModalValid_iff {φ : UnimodalFormula P} :
    OldModalValid φ ↔
      ∀ R : SetRel (Base P) (Base P), IsOldModalRel R → ∀ B : Base P, OldModalSupports R B φ :=
  Iff.rfl

/-- Parameterized `γ`-validity ($\Vdash^\gamma \varphi$) across all literal `IsOldSystemModalRel γ`
relations. -/
@[expose] def OldSystemValid (γ : ModalSystem) (φ : UnimodalFormula P) : Prop :=
  ∀ R : SetRel (Base P) (Base P), IsOldSystemModalRel γ R → ∀ B : Base P, OldModalSupports R B φ

lemma oldSystemValid_def (γ : ModalSystem) (φ : UnimodalFormula P) :
    OldSystemValid γ φ = ∀ R : SetRel (Base P) (Base P),
      IsOldSystemModalRel γ R → ∀ B : Base P, OldModalSupports R B φ := rfl

@[simp] theorem oldSystemValid_k_iff {φ : UnimodalFormula P} :
    OldSystemValid .K φ ↔ OldModalValid φ := by
  simp [oldSystemValid_def, oldModalValid_def]

/-- Any reflexive, symmetric, and transitive relation on `Base P` satisfying downward left-subset
closure collapses to the universal relation `Set.univ`. -/
theorem oldModalRel_equiv_collapse {R : SetRel (Base P) (Base P)} [R.IsRefl] [R.IsSymm]
    [R.IsTrans] (hd : ∀ B C : Base P, (B, C) ∈ R → ∀ D : Base P, D ⊆ B → (D, C) ∈ R) :
    R = Set.univ := by
  ext ⟨D₁, D₂⟩; simp only [Set.mem_univ, iff_true]
  exact R.trans (R.symm (hd D₁ D₁ (R.refl D₁) ∅ (Set.empty_subset D₁)))
    (hd D₂ D₂ (R.refl D₂) ∅ (Set.empty_subset D₂))

/-- Every reflexive and Euclidean homogeneous binary relation is symmetric. -/
theorem isSymm_of_isRefl_isEuclidean {W : Type*} {R : SetRel W W} [R.IsRefl]
    (hEuc : R.IsEuclidean) : R.IsSymm := ⟨fun w _ hwv ↦ hEuc hwv (R.refl w)⟩

/-- Every reflexive and Euclidean homogeneous binary relation is transitive. -/
theorem isTrans_of_isRefl_isEuclidean {W : Type*} {R : SetRel W W} [R.IsRefl]
    (hEuc : R.IsEuclidean) : R.IsTrans := ⟨fun w _ _ hwv hvu ↦ hEuc (hEuc hwv (R.refl w)) hvu⟩

/-- Any reflexive and Euclidean relation on `Base P` satisfying downward left-subset closure
collapses to `Set.univ`. -/
theorem oldModalRel_refl_euclidean_collapse {R : SetRel (Base P) (Base P)} [R.IsRefl]
    (hEuc : R.IsEuclidean)
    (hd : ∀ B C : Base P, (B, C) ∈ R → ∀ D : Base P, D ⊆ B → (D, C) ∈ R) :
    R = Set.univ := by
  have _ : R.IsSymm := isSymm_of_isRefl_isEuclidean hEuc
  have _ : R.IsTrans := isTrans_of_isRefl_isEuclidean hEuc
  exact oldModalRel_equiv_collapse hd

/-- Over a nonempty atom type `P`, no `IsOldModalRel` can be an equivalence relation. -/
theorem not_isOldModalRel_of_equiv [Nonempty P] {R : SetRel (Base P) (Base P)} [R.IsRefl]
    [R.IsSymm] [R.IsTrans] : ¬ IsOldModalRel R := fun hR ↦ by
  have huniv : R = Set.univ := oldModalRel_equiv_collapse hR.subset_left
  have hmem : ((∅ : Base P), (Set.univ : Base P)) ∈ R := by simp [huniv]
  exact hR.consistent_rel ∅ isConsistent_empty Set.univ hmem isInconsistent_univ

/-- Over a nonempty atom type `P`, literal unguarded downward subset closure in `IsOldModalRel`
is incompatible with consistency separation even without frame conditions. -/
theorem not_isOldModalRel [Nonempty P] (R : SetRel (Base P) (Base P)) : ¬ IsOldModalRel R := by
  intro hR
  obtain ⟨C, hUC, hCbot⟩ := (hR.inconsistent_rel Set.univ isInconsistent_univ).1
  exact hR.consistent_rel ∅ isConsistent_empty C (hR.subset_left Set.univ C hUC ∅ (by simp)) hCbot

/-- Over an empty atom type `P`, `Set.univ` satisfies `IsOldModalRel` (confirming `[Nonempty P]`
is sharp in `not_isOldModalRel` and `not_isOldModalRel_of_equiv`). -/
theorem isOldModalRel_univ_of_isEmpty [IsEmpty P] :
    IsOldModalRel (Set.univ : SetRel (Base P) (Base P)) where
  inconsistent_rel B _ := ⟨⟨B, trivial, isInconsistent_of_isEmpty B⟩,
    fun D _ ↦ isInconsistent_of_isEmpty D⟩
  consistent_rel B hB := False.elim (hB (isInconsistent_of_isEmpty B))
  exists_ssuperset B _ hB := False.elim (hB (isInconsistent_of_isEmpty B))
  subset_left _ _ _ _ _ := trivial

/-- Consistency-guarded repair of `IsOldModalRel`, restricting downward left-subset closure to
consistent bases `IsConsistent B` so that non-Euclidean `K`/`KT`/`K4`/`S4` modal relations are
genuinely inhabited over nonempty atom types. -/
structure IsGuardedOldModalRel (R : SetRel (Base P) (Base P)) : Prop where
  /-- Inconsistent bases access at least one inconsistent base and only inconsistent bases. -/
  inconsistent_rel : ∀ B : Base P, ClassicalSupports B .bot →
    (∃ C : Base P, (B, C) ∈ R ∧ ClassicalSupports C .bot) ∧
    (∀ D : Base P, (B, D) ∈ R → ClassicalSupports D .bot)
  /-- Consistent bases access only consistent bases. -/
  consistent_rel : ∀ B : Base P, ¬ ClassicalSupports B .bot →
    ∀ C : Base P, (B, C) ∈ R → ¬ ClassicalSupports C .bot
  /-- Non-maximal consistent left endpoints extend to strict supersets preserving right endpoints.
  -/
  exists_ssuperset : ∀ B C : Base P, IsConsistent B → (B, C) ∈ R →
    IsMaxCon B ∨ ∃ D : Base P, B ⊂ D ∧ (D, C) ∈ R
  /-- Consistent left endpoints are closed downward under base inclusion. -/
  subset_left : ∀ B C : Base P, IsConsistent B → (B, C) ∈ R → ∀ D : Base P, D ⊆ B → (D, C) ∈ R

@[grind =] theorem isGuardedOldModalRel_iff {R : SetRel (Base P) (Base P)} :
    IsGuardedOldModalRel R ↔
      (∀ B : Base P, ClassicalSupports B .bot →
          (∃ C : Base P, (B, C) ∈ R ∧ ClassicalSupports C .bot) ∧
          (∀ D : Base P, (B, D) ∈ R → ClassicalSupports D .bot)) ∧
      (∀ B : Base P, ¬ ClassicalSupports B .bot →
          ∀ C : Base P, (B, C) ∈ R → ¬ ClassicalSupports C .bot) ∧
      (∀ B C : Base P, IsConsistent B → (B, C) ∈ R →
          IsMaxCon B ∨ ∃ D : Base P, B ⊂ D ∧ (D, C) ∈ R) ∧
      (∀ B C : Base P, IsConsistent B → (B, C) ∈ R →
          ∀ D : Base P, D ⊆ B → (D, C) ∈ R) :=
  ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨ha, hb, hc, hd⟩, fun ⟨ha, hb, hc, hd⟩ ↦ ⟨ha, hb, hc, hd⟩⟩

/-- Consistency-guarded `γ`-modal relation on `Base P` for `γ : ModalSystem`. -/
@[expose] def IsGuardedOldSystemModalRel (γ : ModalSystem) (R : SetRel (Base P) (Base P)) : Prop :=
  IsGuardedOldModalRel R ∧ γ.SatisfiesFrameCond R

lemma isGuardedOldSystemModalRel_def (γ : ModalSystem) (R : SetRel (Base P) (Base P)) :
    IsGuardedOldSystemModalRel γ R = (IsGuardedOldModalRel R ∧ γ.SatisfiesFrameCond R) := rfl

@[simp, grind =] theorem isGuardedOldSystemModalRel_iff {γ : ModalSystem}
    {R : SetRel (Base P) (Base P)} :
    IsGuardedOldSystemModalRel γ R ↔ IsGuardedOldModalRel R ∧ γ.SatisfiesFrameCond R := Iff.rfl

/-- Consistency-guarded `γ`-validity across all `IsGuardedOldSystemModalRel γ` relations. -/
@[expose] def GuardedOldSystemValid (γ : ModalSystem) (φ : UnimodalFormula P) : Prop :=
  ∀ R : SetRel (Base P) (Base P), IsGuardedOldSystemModalRel γ R →
    ∀ B : Base P, OldModalSupports R B φ

lemma guardedOldSystemValid_def (γ : ModalSystem) (φ : UnimodalFormula P) :
    GuardedOldSystemValid γ φ = ∀ R : SetRel (Base P) (Base P),
      IsGuardedOldSystemModalRel γ R → ∀ B : Base P, OldModalSupports R B φ := rfl

/-- Canonical reflexive and transitive (`S4`) relation on `Base P` relating inconsistent bases to
inconsistent bases and consistent bases `B, C` whenever `closure B ⊆ closure C`. -/
@[expose] def closureSubsetOldModalRel : SetRel (Base P) (Base P) :=
  {x : Base P × Base P | (IsInconsistent x.1 ∧ IsInconsistent x.2) ∨
    (IsConsistent x.1 ∧ IsConsistent x.2 ∧ closure x.1 ⊆ closure x.2)}

@[simp, grind =] theorem mem_closureSubsetOldModalRel_iff {B C : Base P} :
    (B, C) ∈ (closureSubsetOldModalRel : SetRel (Base P) (Base P)) ↔
      (IsInconsistent B ∧ IsInconsistent C) ∨
        (IsConsistent B ∧ IsConsistent C ∧ closure B ⊆ closure C) := Iff.rfl

/-- `closureSubsetOldModalRel` is reflexive on `Base P`. -/
instance instIsReflClosureSubsetOldModalRel :
    (closureSubsetOldModalRel : SetRel (Base P) (Base P)).IsRefl :=
  ⟨fun B ↦ (Classical.em (IsInconsistent B)).imp (fun h ↦ ⟨h, h⟩) fun h ↦ ⟨h, h, .rfl⟩⟩

/-- `closureSubsetOldModalRel` is transitive on `Base P`. -/
instance instIsTransClosureSubsetOldModalRel :
    (closureSubsetOldModalRel : SetRel (Base P) (Base P)).IsTrans :=
  ⟨fun _ _ _ h₁ h₂ ↦ h₁.elim
    (fun h₁ ↦ h₂.elim (fun h₂ ↦ Or.inl ⟨h₁.1, h₂.2⟩) fun h₂ ↦ False.elim (h₂.1 h₁.2))
    fun h₁ ↦ h₂.elim (fun h₂ ↦ False.elim (h₁.2.1 h₂.1))
      fun h₂ ↦ Or.inr ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩⟩

/-- `closureSubsetOldModalRel` satisfies `IsGuardedOldModalRel` over any atom type `P`. -/
theorem isGuardedOldModalRel_closureSubsetOldModalRel :
    IsGuardedOldModalRel (closureSubsetOldModalRel : SetRel (Base P) (Base P)) where
  inconsistent_rel B hB := ⟨⟨B, Or.inl ⟨hB, hB⟩, hB⟩,
    fun _ hBD ↦ hBD.elim And.right fun h ↦ False.elim (h.1 hB)⟩
  consistent_rel B hB _ hBC := hBC.elim (fun h ↦ False.elim (hB h.1)) fun h ↦ h.2.1
  exists_ssuperset B C hB hBC := by
    have hC := hBC.elim (fun h ↦ False.elim (hB h.1)) And.right
    refine (Classical.em (IsMaxCon B)).imp_right fun hMax ↦ ?_
    have hMaxD := isMaxCon_maxConOfVal (isConsistent_iff_closure_ne_univ.mp hB)
    exact ⟨maxConOfVal (closure B),
      lt_of_le_of_ne (subset_maxConOfVal_closure B) (fun heq ↦ hMax (heq ▸ hMaxD)),
      Or.inr ⟨hMaxD.isConsistent, hC.1, by simpa only [closure_maxConOfVal] using hC.2⟩⟩
  subset_left B _ hB hBC D hDB :=
    let hC := hBC.elim (fun h ↦ False.elim (hB h.1)) And.right
    Or.inr ⟨hB.subset hDB, hC.1, (closure_mono hDB).trans hC.2⟩

/-- `closureSubsetOldModalRel` inhabits `IsGuardedOldSystemModalRel γ` for every non-Euclidean
modal system `γ` (`K`, `KT`, `K4`, and `S4`). -/
theorem isGuardedOldSystemModalRel_closureSubsetOldModalRel {γ : ModalSystem}
    (hγ : ¬ γ.HasFive) :
    IsGuardedOldSystemModalRel γ (closureSubsetOldModalRel : SetRel (Base P) (Base P)) := by
  refine ⟨isGuardedOldModalRel_closureSubsetOldModalRel, ?_⟩
  cases γ with
  | K => trivial
  | KT => exact instIsReflClosureSubsetOldModalRel
  | K4 => exact instIsTransClosureSubsetOldModalRel
  | S4 => exact ⟨instIsReflClosureSubsetOldModalRel, instIsTransClosureSubsetOldModalRel⟩
  | S5 => exact False.elim (hγ ModalSystem.hasFive_s5)

/-- For every non-Euclidean modal system `γ` (`K`, `KT`, `K4`, `S4`), `γ`-inconsistency (support
of `.bot` under any or all `IsGuardedOldSystemModalRel γ` relations) coincides with
`IsInconsistent B`. -/
theorem guardedOldSystemInconsistent_iff {γ : ModalSystem} (hγ : ¬ γ.HasFive) {B : Base P} :
    (∀ R : SetRel (Base P) (Base P),
        IsGuardedOldSystemModalRel γ R → OldModalSupports R B .bot) ↔ IsInconsistent B :=
  ⟨fun h ↦ h closureSubsetOldModalRel (isGuardedOldSystemModalRel_closureSubsetOldModalRel hγ),
    fun h _ _ ↦ h⟩

/-- Even under the consistency-guarded downward subset condition of `IsGuardedOldModalRel`, any
equivalence relation `R` collapses to the universal relation across all consistent bases. -/
theorem guardedOldModalRel_equiv_collapse {R : SetRel (Base P) (Base P)} [R.IsRefl] [R.IsSymm]
    [R.IsTrans]
    (hd : ∀ B C : Base P, IsConsistent B → (B, C) ∈ R → ∀ D : Base P, D ⊆ B → (D, C) ∈ R)
    {B₁ B₂ : Base P} (h₁ : IsConsistent B₁) (h₂ : IsConsistent B₂) : (B₁, B₂) ∈ R :=
  R.trans (R.symm (hd B₁ B₁ h₁ (R.refl B₁) ∅ (Set.empty_subset B₁)))
    (hd B₂ B₂ h₂ (R.refl B₂) ∅ (Set.empty_subset B₂))

/-- Under any equivalence relation `R` satisfying `IsGuardedOldModalRel`, every base supports
`¬ □ p` for every atom `p : P` (violating $S5$ soundness whenever `P` is nonempty). -/
theorem oldModalSupports_neg_box_var_of_guardedOldModalRel_equiv {R : SetRel (Base P) (Base P)}
    [R.IsRefl] [R.IsSymm] [R.IsTrans] (hR : IsGuardedOldModalRel R) (B : Base P) (p : P) :
    OldModalSupports R B ((UnimodalFormula.var p).box.neg) := by
  rw [oldModalSupports_neg]; intro C _ hbox
  refine (Classical.em (IsConsistent C)).elim (fun hC ↦ ?_) not_isConsistent_iff.mp
  have hCE := guardedOldModalRel_equiv_collapse hR.subset_left hC (hC.subset (Set.empty_subset C))
  exact False.elim (by simpa using (hbox C ∅ Set.Subset.rfl hCE : p ∈ closure (∅ : Base P)))

end NonEuclideanModal

/-! ### Concrete Non-Vacuity Witnesses over `ℕ` -/

section NatWitnesses

/-- Concrete two-rule base `{⟨∅, 0⟩, ⟨{0}, 1⟩}` over `ℕ` deriving `0` and `1` via chaining. -/
@[expose] def natChainBase : Base ℕ := {⟨∅, 0⟩, ⟨{0}, 1⟩}

lemma natChainBase_def : natChainBase = ({⟨∅, 0⟩, ⟨{0}, 1⟩} : Base ℕ) := rfl

/-- Exact atomic closure of `natChainBase`: `{0, 1}`. -/
theorem closure_natChainBase : closure natChainBase = ({0, 1} : Set ℕ) := by
  refine Set.Subset.antisymm (closure_subset_of_isClosedUnder ?_) fun n hn ↦ ?_
  · rintro r (rfl | rfl) _; exacts [Or.inl rfl, Or.inr rfl]
  · have h0 : 0 ∈ closure natChainBase := mem_closure_of_axiom (Or.inl rfl)
    refine hn.elim (fun h ↦ h ▸ h0) fun h ↦ h ▸ mem_closure_of_rule (r := ⟨{0}, 1⟩) (Or.inr rfl) ?_
    intro x hx; rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; exact hx ▸ h0

/-- `natChainBase` is consistent (`2 ∉ closure natChainBase`). -/
theorem isConsistent_natChainBase : IsConsistent natChainBase :=
  isConsistent_iff_exists_not_mem_closure.mpr ⟨2, by simp [closure_natChainBase]⟩

/-- `natChainBase` is consistent yet not maximally consistent (`⟨∅, 1⟩ ∉ natChainBase` while
`insert ⟨∅, 1⟩ natChainBase` remains consistent). -/
theorem not_isMaxCon_natChainBase : ¬ IsMaxCon natChainBase := fun ⟨_, hmax⟩ ↦ by
  rcases hmax ⟨∅, 1⟩ with hmem | hinc
  · simp [natChainBase_def] at hmem
  · have hsub : insert (⟨∅, 1⟩ : BaseRule ℕ) natChainBase ⊆ maxConOfVal ({0, 1} : Set ℕ) :=
      Set.insert_subset (mem_maxConOfVal_iff.mpr fun _ ↦ Or.inr rfl)
        (closure_natChainBase ▸ subset_maxConOfVal_closure natChainBase)
    exact absurd (closure_mono hsub (hinc 2)) (by simp)

/-- At the non-maximal consistent base `natChainBase`, `.var 1` holds while neither `.var 2` nor
its negation `(PropForm.var 2).neg` is supported. -/
theorem classicalSupports_natChainBase_benchmark :
    ClassicalSupports natChainBase (.var 1) ∧ ¬ ClassicalSupports natChainBase (.var 2) ∧
    ¬ ClassicalSupports natChainBase (PropForm.var 2).neg := by
  refine ⟨by simp [closure_natChainBase], by simp [closure_natChainBase], fun hneg ↦ ?_⟩
  have hsub : natChainBase ⊆ maxConOfVal ({0, 1, 2} : Set ℕ) := by
    rw [subset_maxConOfVal_iff]; rintro r (rfl | rfl) _
    exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  exact absurd (hneg (maxConOfVal ({0, 1, 2} : Set ℕ)) hsub (by simp) 3) (by simp)

/-- `closureSubsetOldModalRel` on `Base ℕ` is a non-symmetric `S4` guarded modal relation that
nontrivially separates `□ (.var 0)` across consistent bases. -/
theorem closureSubsetOldModalRel_nat_benchmark :
    ¬ (closureSubsetOldModalRel : SetRel (Base ℕ) (Base ℕ)).IsSymm ∧
    OldModalSupports closureSubsetOldModalRel (maxConOfVal ({0} : Set ℕ)) (.box (.var 0)) ∧
    ¬ OldModalSupports closureSubsetOldModalRel (∅ : Base ℕ) (.box (.var 0)) := by
  have h0ne : ({0} : Set ℕ) ≠ Set.univ := fun h ↦ by
    have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := h ▸ Set.mem_univ 1; simp at h1
  refine ⟨fun hsymm ↦ ?_, ?_, ?_⟩
  · have h01 : ((∅ : Base ℕ), maxConOfVal ({0} : Set ℕ)) ∈ closureSubsetOldModalRel :=
      Or.inr ⟨isConsistent_empty, isConsistent_maxConOfVal_iff.mpr h0ne, by simp⟩
    rcases mem_closureSubsetOldModalRel_iff.mp (hsymm.symm _ _ h01) with ⟨_, hinc⟩ | ⟨_, _, hsub⟩
    · exact isConsistent_empty hinc
    · exact absurd (hsub (by simp) : (0 : ℕ) ∈ closure (∅ : Base ℕ)) (by simp)
  · rw [oldModalSupports_box]
    have hMax : IsMaxCon (maxConOfVal ({0} : Set ℕ)) := isMaxCon_maxConOfVal h0ne
    intro C _ hBC hCC'
    rcases Set.eq_or_ssubset_of_subset hBC with rfl | hss
    · exact hCC'.elim (fun h ↦ False.elim (hMax.isConsistent h.1)) fun h ↦ h.2.2 (by simp)
    · have hincC : IsInconsistent C := hMax.isInconsistent_of_ssubset hss
      exact hCC'.elim (fun h ↦ h.2 0) fun h ↦ False.elim (h.1 hincC)
  · rw [oldModalSupports_box]; intro hbox
    exact absurd (hbox ∅ ∅ Set.Subset.rfl (closureSubsetOldModalRel.refl ∅) :
      (0 : ℕ) ∈ closure (∅ : Base ℕ)) (by simp)

end NatWitnesses

end BaseExtension

end Papers.arxiv_2403_19431
