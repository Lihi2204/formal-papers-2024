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

public import Papers.arxiv_2412_01484.Derivations
public import Papers.arxiv_2412_01484.Soundness

/-!
# Incompleteness and Cut Non-Admissibility in $\mathscr{TC}$ and $\mathscr{TC}'$

This module establishes counterexamples and formal disproofs (under standard Lean axioms) of the
literal completeness, cut-admissibility, and equivalence claims in Indrzejczak and Zawidzki
(`arXiv:2412.01484v1`):

1. **Missing $@_{\bm{j}} \bot / \bot$ closure (`allowsAtBot = false`)**: $\top = \neg\bot$ is
   valid across all tense models (`valid_top`), provable once `@_j ⊥ / ⊥` is added
   (`tabProof_tchflkAtBot_top`), yet unprovable in `.tchflk`, `.tchflkCut`, and `.tchflkPrime`
   (`not_tabProof_top`, `not_complete_of_not_allowsAtBot`).
2. **Object definite descriptions (`phiObj`)**: the valid sentence
   `phiObj := (λ x. x = x)(ι y. y = y) → c₀ = c₁` is provable in `.tchflkPrime`, `.tchflkCut`,
   `.tchflkPrimeAtBot`, and `.tchflkCutAtBot`, yet unprovable without `cut` or `iota2OPrime`
   (`.tchflk` and `.tchflkAtBot`), because `iota2O` requires positive equality atoms
   $@_{\bm{j}}(b_1 = b_1)$ and $@_{\bm{j}}(b_2 = b_2)$ which `refObj` supplies only unprefixed.
3. **Temporal definite descriptions (`phiTense`)**: the valid sentence
   `phiTense := (nom 0 ∧ ι x. c₀ = c₀) → @_1 (nom 0)` is provable in `.tchflkPrime`,
   `.tchflkCut`, `.tchflkPrimeAtBot`, and `.tchflkCutAtBot`, yet unprovable in `.tchflk` and
   `.tchflkAtBot`, because `iota2T` requires an explicit $@_{\bm{j}_2}(c_0 = c_0)$ premise for
   `j₂ = 1`.
4. **Disproof theorems**: refutations of completeness for `.tchflk`, `.tchflkAtBot`, `.tchflkCut`,
   and `.tchflkPrime`, of cut-admissibility in `.tchflk` and `.tchflkAtBot`, and of equivalence
   between `.tchflk` and `.tchflkPrime` (with or without `@_j ⊥ / ⊥`), over the countably
   infinite vocabulary `(fun _ ↦ ℕ, ℕ, ℕ)`.

## Main declarations

- `Papers.arxiv_2412_01484.valid_top`, `Papers.arxiv_2412_01484.not_tabProof_top`,
  `Papers.arxiv_2412_01484.tabProof_tchflkAtBot_top`,
  `Papers.arxiv_2412_01484.not_complete_of_not_allowsAtBot`.
- `Papers.arxiv_2412_01484.phiObj`, `Papers.arxiv_2412_01484.valid_phiObj`,
  `Papers.arxiv_2412_01484.tabProof_tchflkPrime_phiObj`,
  `Papers.arxiv_2412_01484.not_tabProof_tchflk_phiObj`,
  `Papers.arxiv_2412_01484.not_tabProof_tchflkAtBot_phiObj`.
- `Papers.arxiv_2412_01484.phiTense`, `Papers.arxiv_2412_01484.valid_phiTense`,
  `Papers.arxiv_2412_01484.tabProof_tchflkPrime_phiTense`,
  `Papers.arxiv_2412_01484.not_tabProof_tchflk_phiTense`,
  `Papers.arxiv_2412_01484.not_tabProof_tchflkAtBot_phiTense`.
- `Papers.arxiv_2412_01484.not_complete_tchflk`,
  `Papers.arxiv_2412_01484.not_complete_tchflkAtBot`,
  `Papers.arxiv_2412_01484.not_complete_tchflkCut`,
  `Papers.arxiv_2412_01484.not_complete_tchflkPrime`,
  `Papers.arxiv_2412_01484.not_cut_admissible_tchflk`,
  `Papers.arxiv_2412_01484.not_cut_admissible_tchflkAtBot`,
  `Papers.arxiv_2412_01484.not_equiv_tchflk_tchflkPrime`,
  `Papers.arxiv_2412_01484.not_equiv_tchflkAtBot_tchflkPrimeAtBot`.

## Source correspondence

- `main.tex`: refutation of
  the literal completeness, cut-admissibility, and calculus-equivalence claims.

## Formalization Notes

- Without the closure rule `@_j ⊥ / ⊥`, $\top = \neg\bot$ is valid yet unprovable even with
  `cut` or prime rules (`not_complete_of_not_allowsAtBot`).
- Even with `@_j ⊥ / ⊥`, cut-free $\mathscr{TC}$ fails to derive `phiObj` and `phiTense`,
  refuting completeness of $\mathscr{TC}$, cut-admissibility in $\mathscr{TC}$, and equivalence
  of $\mathscr{TC}$ and $\mathscr{TC}'$.
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

/-! ### Part 1: Failure of Completeness Without `@_j ⊥ / ⊥` -/

section TopIncompleteness

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

/-- Verum $\top = \neg\bot$ is valid in all tense models. -/
theorem valid_top : Valid.{u, v, w, u₁, u₂} (.top : Form Pred Cons Nom) := by
  rw [valid_iff]
  intro M v t
  exact (sat_top M t v).mpr trivial

private def satInner : Form Pred Cons Nom → Prop
  | .bot => True
  | .pred _ _ => True
  | .eq _ _ => True
  | .tenseAtom _ => True
  | .tenseIota _ φ => satInner φ
  | .neg φ => ¬ satInner φ
  | .and φ ψ => satInner φ ∧ satInner ψ
  | .future φ => satInner φ
  | .past φ => satInner φ
  | .ex _ φ => satInner φ
  | .lambdaAtom _ ψ _ => satInner ψ
  | .lambdaIota _ ψ _ φ => satInner φ ∧ satInner ψ
  | .atAtom _ φ => satInner φ
  | .atIota _ θ φ => satInner θ ∧ satInner φ
  | .down _ φ => satInner φ

private def satOuter : Form Pred Cons Nom → Prop
  | .bot => False
  | .pred _ _ => True
  | .eq _ _ => True
  | .tenseAtom _ => True
  | .tenseIota _ φ => satInner φ
  | .neg φ => ¬ satOuter φ
  | .and φ ψ => satInner φ ∧ satInner ψ
  | .future φ => satInner φ
  | .past φ => satInner φ
  | .ex _ φ => satInner φ
  | .lambdaAtom _ ψ _ => satInner ψ
  | .lambdaIota _ ψ _ φ => satInner φ ∧ satInner ψ
  | .atAtom _ φ => satInner φ
  | .atIota _ θ φ => satInner θ ∧ satInner φ
  | .down _ φ => satInner φ

private lemma satInner_substBVar (x : ℕ) (η : ObjAtom Cons) (φ : Form Pred Cons Nom) :
    satInner (φ.substBVar x η) ↔ satInner φ := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp [satInner]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih =>
    simp [satInner, ih]
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => simp [satInner, ih₁, ih₂]
  | ex y _ ih | lambdaAtom y _ _ ih =>
    by_cases h : y = x <;> simp [satInner, h, ih]
  | lambdaIota y _ z _ ih₁ ih₂ =>
    by_cases h₁ : y = x <;> by_cases h₂ : z = x <;> simp [satInner, h₁, h₂, ih₁, ih₂]

private lemma satInner_substTVar (x : ℕ) (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    satInner (φ.substTVar x ξ) ↔ satInner φ := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp [satInner]
  | tenseIota y _ ih | down y _ ih =>
    by_cases h : y = x <;> simp [satInner, h, ih]
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih | atAtom _ _ ih =>
    simp [satInner, ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => simp [satInner, ih₁, ih₂]
  | atIota y _ _ ih₁ ih₂ =>
    by_cases h : y = x <;> simp [satInner, h, ih₁, ih₂]

private lemma satInner_isObjRepl {b₁ b₂ : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : Form.IsObjRepl b₁ b₂ φ φ') : satInner φ' ↔ satInner φ := by
  induction h with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp [satInner]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => simp [satInner, ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ =>
    simp [satInner, ih₁, ih₂]

private lemma satOuter_isObjRepl {b₁ b₂ : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : Form.IsObjRepl b₁ b₂ φ φ') : satOuter φ' ↔ satOuter φ := by
  induction h with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp [satOuter]
  | neg _ ih => simp [satOuter, ih]
  | tenseIota _ h' => simp [satOuter, satInner_isObjRepl h']
  | future h' | past h' | ex _ h' | lambdaAtom _ h' _ | atAtom _ h' | down _ h' =>
    simp [satOuter, satInner_isObjRepl h']
  | and h₁ h₂ | lambdaIota _ _ h₁ h₂ | atIota _ h₁ h₂ =>
    simp [satOuter, satInner_isObjRepl h₁, satInner_isObjRepl h₂]

private lemma ruleStep_satOuter {v : CalculusVariant} (hv : v.allowsAtBot = false)
    {B : Set (Form Pred Cons Nom)} {cs : List (Set (Form Pred Cons Nom))}
    (hstep : RuleStep v B cs) (hB : ∀ φ ∈ B, satOuter φ) :
    ∃ C ∈ cs, ∀ φ ∈ C, satOuter φ := by
  cases hstep with
  | close φ h₁ h₂ => exact absurd (hB φ h₁) (hB (.neg φ) h₂)
  | closeAt _ hat _ => rw [hv] at hat; cases hat
  | negElim _ _ h₁ | negNeg _ _ h₁ | negFuture _ _ _ h₁ _ | negPast _ _ _ h₁ _
  | gl _ _ _ h₁ | negGl _ _ _ h₁ | nomRule _ _ _ _ h₁ =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    rintro _ rfl; simpa [satOuter, satInner] using hB _ h₁
  | conj j φ ψ h₁ =>
    have h := hB _ h₁
    simp only [satOuter, satInner] at h
    refine ⟨_, List.mem_cons_self, ?_⟩
    rintro _ (rfl | rfl) <;> simp [satOuter, h]
  | negConj j φ ψ h₁ =>
    have h := hB _ h₁
    simp only [satOuter, satInner, not_and] at h
    by_cases hφ : satInner φ
    · refine ⟨{.neg (.atNom j ψ)}, by simp, ?_⟩
      rintro _ rfl; simpa [satOuter] using h hφ
    · refine ⟨{.neg (.atNom j φ)}, by simp, ?_⟩
      rintro _ rfl; simpa [satOuter] using hφ
  | ex _ _ _ _ h₁ _ | negEx _ _ _ _ h₁ _ | lambdaRule _ _ _ _ h₁ _
  | negLambda _ _ _ _ h₁ _ =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    rintro _ rfl; simpa [satOuter, satInner, satInner_substBVar] using hB _ h₁
  | future _ _ _ h₁ _ | past _ _ _ h₁ _ =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    rintro _ (rfl | rfl)
    · simp [satOuter, satInner]
    · simpa [satOuter, satInner] using hB _ h₁
  | refJ _ _ | bridge _ _ _ _ _ | eqRule _ _ _ _ _ _ | iota2O _ _ _ _ _ _ _ _ _ _ _ _ _
  | iota2T _ _ _ _ _ _ _ _ | refObj _ _ | ned _ _ =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    rintro _ rfl; simp [satOuter, satInner]
  | down _ _ _ h₁ | negDown _ _ _ h₁ | iota1T _ _ _ h₁ =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    rintro _ rfl; simpa [satOuter, satInner, satInner_substTVar] using hB _ h₁
  | negEq _ _ _ h₁ _ _ =>
    have h := hB _ h₁
    simp [satOuter, satInner] at h
  | iota1O j x y a ψ φ h₁ _ =>
    have h := hB _ h₁
    simp only [satOuter, satInner] at h
    refine ⟨_, List.mem_cons_self, ?_⟩
    rintro _ (rfl | rfl) <;> simp [satOuter, satInner_substBVar, h]
  | iota2OPrime _ _ _ b₁ b₂ _ _ _ _ _ _ =>
    refine ⟨{.eq b₁ b₂}, by simp, ?_⟩
    rintro _ rfl; simp [satOuter]
  | negIotaO j x y a b ψ φ h₁ _ _ =>
    have h := hB _ h₁
    simp only [satOuter, satInner, not_and] at h
    by_cases hφ : satInner φ
    · refine ⟨{.neg (.atNom j (ψ.substBVar x b))}, by simp, ?_⟩
      rintro _ rfl; simpa [satOuter, satInner_substBVar] using h hφ
    · refine ⟨{.neg (.atNom j (φ.substBVar y b))}, by simp, ?_⟩
      rintro _ rfl; simpa [satOuter, satInner_substBVar] using hφ
  | iota2TPrime j₁ j₂ _ _ _ _ _ =>
    refine ⟨{.atNom j₁ (.tenseAtom (.nom j₂))}, by simp, ?_⟩
    rintro _ rfl; simp [satOuter, satInner]
  | negIotaT j i x φ h₁ _ =>
    refine ⟨{.neg (.atNom j (φ.substTVar x (.nom j)))}, by simp, ?_⟩
    rintro _ rfl; simpa [satOuter, satInner, satInner_substTVar] using hB _ h₁
  | atIotaT j i x φ ψ h₁ _ =>
    have h := hB _ h₁
    simp only [satOuter, satInner] at h
    refine ⟨_, List.mem_cons_self, ?_⟩
    rintro _ (rfl | rfl) <;> simp [satOuter, satInner, h]
  | negAtIotaT j₁ j₂ x φ ψ h₁ _ =>
    have h := hB _ h₁
    simp only [satOuter, satInner, not_and] at h
    by_cases hφ : satInner φ
    · refine ⟨{.neg (.atNom j₂ ψ)}, by simp, ?_⟩
      rintro _ rfl; simpa [satOuter] using h hφ
    · refine ⟨{.neg (.atNom j₂ (.tenseIota x φ))}, by simp, ?_⟩
      rintro _ rfl; simpa [satOuter, satInner] using hφ
  | replRule _ _ _ _ h₁ _ _ _ hrepl =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    rintro _ rfl; exact (satOuter_isObjRepl hrepl).mpr (hB _ h₁)
  | cut φ _ =>
    by_cases hφ : satOuter φ
    · refine ⟨{φ}, by simp, ?_⟩
      rintro _ rfl; exact hφ
    · refine ⟨{.neg φ}, by simp, ?_⟩
      rintro _ rfl; exact hφ

private lemma not_closedTab_of_satOuter {v : CalculusVariant} (hv : v.allowsAtBot = false)
    {B : Set (Form Pred Cons Nom)} (h : ClosedTab v B) : ¬ (∀ φ ∈ B, satOuter φ) := by
  induction h with
  | closed B hbot =>
    intro hB
    exact absurd (hB .bot hbot) (by simp [satOuter])
  | step B cs hstep _ ih =>
    intro hB
    rcases ruleStep_satOuter hv hstep hB with ⟨C, hC, hCsat⟩
    exact ih C hC fun φ hφ ↦ by
      rcases hφ with hφ | hφ
      · exact hB φ hφ
      · exact hCsat φ hφ

/-- No calculus variant lacking `@_j ⊥ / ⊥` (`allowsAtBot = false`) proves $\top = \neg\bot$. -/
theorem not_tabProof_top {v : CalculusVariant} (hv : v.allowsAtBot = false) :
    ¬ TabProof v (.top : Form Pred Cons Nom) := by
  rw [tabProof_iff]
  rintro ⟨j, _, hclosed⟩
  refine not_closedTab_of_satOuter hv hclosed fun φ hφ ↦ ?_
  rw [Set.mem_singleton_iff] at hφ
  subst hφ
  rw [Form.top_def]
  simp [satOuter, satInner]

/-- $\top$ is unprovable in $\mathscr{TC}$. -/
theorem not_tabProof_tchflk_top : ¬ TabProof .tchflk (.top : Form Pred Cons Nom) :=
  not_tabProof_top rfl

/-- $\top$ is unprovable in $\mathscr{TC} + (\mathsf{cut})$. -/
theorem not_tabProof_tchflkCut_top : ¬ TabProof .tchflkCut (.top : Form Pred Cons Nom) :=
  not_tabProof_top rfl

/-- $\top$ is unprovable in $\mathscr{TC}'$. -/
theorem not_tabProof_tchflkPrime_top : ¬ TabProof .tchflkPrime (.top : Form Pred Cons Nom) :=
  not_tabProof_top rfl

/-- With `@_j ⊥ / ⊥` (`closeAt`) restored, $\top$ is provable in $\mathscr{TC}_{\bot}$ whenever
`Nom` is nonempty. -/
theorem tabProof_tchflkAtBot_top [Nonempty Nom] :
    TabProof .tchflkAtBot (.top : Form Pred Cons Nom) := by
  classical
  let j : Nom := Classical.arbitrary Nom
  rw [tabProof_iff]
  refine ⟨j, by simp, ?_⟩
  let B₀ : Set (Form Pred Cons Nom) := {.neg (.atNom j .top)}
  have hneg : .neg (.atNom j (.neg .bot)) ∈ B₀ := by
    rw [← Form.top_def]
    exact Set.mem_singleton _
  refine .step B₀ _ (RuleStep.negNeg .tchflkAtBot B₀ j .bot hneg) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₁ := B₀ ∪ {.atNom j .bot}
  refine .step B₁ _ (RuleStep.closeAt .tchflkAtBot B₁ j rfl (by simp [B₁])) fun D hD ↦ ?_
  rw [List.mem_singleton] at hD; subst hD
  exact .closed _ (by simp)

/-- Every calculus variant with `allowsAtBot = false` is incomplete even on the countable
signature `(fun _ ↦ ℕ, ℕ, ℕ)`. -/
theorem not_complete_of_not_allowsAtBot {v : CalculusVariant} (hv : v.allowsAtBot = false) :
    ¬ (∀ φ : Form (fun _ ↦ ℕ) ℕ ℕ, Valid.{0, 0, 0, u₁, u₂} φ → TabProof v φ) :=
  fun h ↦ not_tabProof_top hv (h .top valid_top)

end TopIncompleteness

/-! ### Part 2: Object Definite Descriptions Separate `tchflk` from `tchflkPrime`/`tchflkCut` -/

section ObjSeparation

private def objA : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .lambdaIota 0 (.eq (.bvar 0) (.bvar 0)) 1 (.eq (.bvar 1) (.bvar 1))

/-- Valid sentence $(\lambda x\, x = x)(\iota y\, y = y) \to c_0 = c_1$ separating cut-free
$\mathscr{TC}$ (and $\mathscr{TC}_\bot$) from $\mathscr{TC}'$ and $\mathscr{TC} + (\mathsf{cut})$.
-/
def phiObj : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .imp (.lambdaIota 0 (.eq (.bvar 0) (.bvar 0)) 1 (.eq (.bvar 1) (.bvar 1)))
    (.eq (.cons 0) (.cons 1))

/-- Equational expansion of `phiObj`. -/
lemma phiObj_def :
    phiObj =
      .imp (.lambdaIota 0 (.eq (.bvar 0) (.bvar 0)) 1 (.eq (.bvar 1) (.bvar 1)))
        (.eq (.cons 0) (.cons 1)) := by rfl

/-- `phiObj` is a sentence (closed with respect to `BVAR`, `TVAR`, and `FVAR`). -/
theorem phiObj_isSentence : phiObj.IsSentence := by
  rw [Form.isSentence_iff, phiObj_def]
  refine ⟨?_, ?_, ?_⟩ <;> ext z <;> simp

/-- `phiObj` is valid in all tense models. -/
theorem valid_phiObj : Valid.{0, 0, 0, u₁, u₂} phiObj := by
  rw [valid_iff, phiObj_def]
  intro M v t
  rw [sat_imp, sat_lambdaIota, sat_eq, evalObjAtom_cons, evalObjAtom_cons]
  rintro ⟨o, _, _, huniq⟩
  have h0 : M.interpCons 0 = o := huniq (M.interpCons 0) (by simp)
  have h1 : M.interpCons 1 = o := huniq (M.interpCons 1) (by simp)
  exact h0.trans h1.symm

private lemma closedTab_phiObj_of_isPrime {v : CalculusVariant} (hp : v.isPrime = true) :
    ClosedTab v {.neg (.atNom (0 : ℕ) phiObj)} := by
  let B₀ : Set (Form (fun _ ↦ ℕ) ℕ ℕ) := {.neg (.atNom 0 phiObj)}
  have h0 : .neg (.atNom 0 (.neg (.and (.neg (.neg objA)) (.neg (.eq (.cons 0) (.cons 1))))))
      ∈ B₀ := by
    dsimp [B₀]
    rw [phiObj_def, Form.imp_def, Form.or_def]
    exact Set.mem_singleton _
  refine .step B₀ _ (RuleStep.negNeg v B₀ 0 _ h0) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₁ := B₀ ∪ {.atNom 0 (.and (.neg (.neg objA)) (.neg (.eq (.cons 0) (.cons 1))))}
  refine .step B₁ _ (RuleStep.conj v B₁ 0 (.neg (.neg objA)) (.neg (.eq (.cons 0) (.cons 1)))
    (by simp [B₁])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₂ := B₁ ∪ {.atNom 0 (.neg (.neg objA)), .atNom 0 (.neg (.eq (.cons 0) (.cons 1)))}
  refine .step B₂ _ (RuleStep.negElim v B₂ 0 (.neg objA) (by simp [B₂])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₃ := B₂ ∪ {.neg (.atNom 0 (.neg objA))}
  refine .step B₃ _ (RuleStep.negNeg v B₃ 0 objA (by simp [B₃])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₄ := B₃ ∪ {.atNom 0 objA}
  refine .step B₄ _
    (RuleStep.negElim v B₄ 0 (.eq (.cons 0) (.cons 1)) (by simp [B₄, B₃, B₂])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₅ := B₄ ∪ {.neg (.atNom 0 (.eq (.cons 0) (.cons 1)))}
  refine .step B₅ _ (RuleStep.negEq v B₅ 0 (.cons 0) (.cons 1)
    (by simp [B₅]) (by simp) (by simp)) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₆ := B₅ ∪ {.neq (.cons 0) (.cons 1)}
  have hc0 : (.cons 0 : ObjAtom ℕ) ∈ BranchObjAtoms B₆ :=
    mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr
      ⟨.neq (.cons 0) (.cons 1), by simp [B₆], by simp⟩)
  have hc1 : (.cons 1 : ObjAtom ℕ) ∈ BranchObjAtoms B₆ :=
    mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr
      ⟨.neq (.cons 0) (.cons 1), by simp [B₆], by simp⟩)
  refine .step B₆ _ (RuleStep.iota2OPrime v B₆ 0 0 1 (.cons 0) (.cons 1)
    (.eq (.bvar 0) (.bvar 0)) (.eq (.bvar 1) (.bvar 1)) hp
    (by simp [B₆, B₅, B₄, objA]) hc0 hc1) fun C hC ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · let B₇ := B₆ ∪ {.neg (.atNom 0 ((Form.eq (.bvar 1) (.bvar 1)).substBVar 1 (.cons 0)))}
    refine .step B₇ _ (RuleStep.negEq v B₇ 0 (.cons 0) (.cons 0)
      (by simp [B₇]) (by simp) (by simp)) fun D hD ↦ ?_
    rw [List.mem_singleton] at hD; subst hD
    let B₈ := B₇ ∪ {.neq (.cons 0) (.cons 0)}
    refine .step B₈ _ (RuleStep.refObj v B₈ (.cons 0)
      (branchObjAtoms_mono (Set.subset_union_left.trans Set.subset_union_left) hc0)) fun E hE ↦ ?_
    rw [List.mem_singleton] at hE; subst hE
    let B₉ := B₈ ∪ {.eq (.cons 0) (.cons 0)}
    refine .step B₉ _ (RuleStep.close v B₉ (.eq (.cons 0) (.cons 0))
      (by simp [B₉]) (by simp [B₉, B₈, Form.neq_def])) fun F hF ↦ ?_
    rw [List.mem_singleton] at hF; subst hF
    exact .closed _ (by simp)
  · let B₇ := B₆ ∪ {.neg (.atNom 0 ((Form.eq (.bvar 1) (.bvar 1)).substBVar 1 (.cons 1)))}
    refine .step B₇ _ (RuleStep.negEq v B₇ 0 (.cons 1) (.cons 1)
      (by simp [B₇]) (by simp) (by simp)) fun D hD ↦ ?_
    rw [List.mem_singleton] at hD; subst hD
    let B₈ := B₇ ∪ {.neq (.cons 1) (.cons 1)}
    refine .step B₈ _ (RuleStep.refObj v B₈ (.cons 1)
      (branchObjAtoms_mono (Set.subset_union_left.trans Set.subset_union_left) hc1)) fun E hE ↦ ?_
    rw [List.mem_singleton] at hE; subst hE
    let B₉ := B₈ ∪ {.eq (.cons 1) (.cons 1)}
    refine .step B₉ _ (RuleStep.close v B₉ (.eq (.cons 1) (.cons 1))
      (by simp [B₉]) (by simp [B₉, B₈, Form.neq_def])) fun F hF ↦ ?_
    rw [List.mem_singleton] at hF; subst hF
    exact .closed _ (by simp)
  · let B₇ := B₆ ∪ {.eq (.cons 0) (.cons 1)}
    refine .step B₇ _ (RuleStep.close v B₇ (.eq (.cons 0) (.cons 1))
      (by simp [B₇]) (by simp [B₇, B₆, Form.neq_def])) fun D hD ↦ ?_
    rw [List.mem_singleton] at hD; subst hD
    exact .closed _ (by simp)

/-- `phiObj` is provable in $\mathscr{TC}'$. -/
theorem tabProof_tchflkPrime_phiObj : TabProof .tchflkPrime phiObj := by
  rw [tabProof_iff]
  exact ⟨0, by simp [phiObj_def], closedTab_phiObj_of_isPrime rfl⟩

/-- `phiObj` is provable in $\mathscr{TC}'_\bot$. -/
theorem tabProof_tchflkPrimeAtBot_phiObj : TabProof .tchflkPrimeAtBot phiObj := by
  rw [tabProof_iff]
  exact ⟨0, by simp [phiObj_def], closedTab_phiObj_of_isPrime rfl⟩

/-- `phiObj` is provable in $\mathscr{TC} + (\mathsf{cut})$. -/
theorem tabProof_tchflkCut_phiObj : TabProof .tchflkCut phiObj := by
  rw [tabProof_iff]
  exact ⟨0, by simp [phiObj_def], closedTab_tchflkPrime_to_cut
    (finite_branchFVars_of_finite (Set.finite_singleton _))
    (finite_branchNoms_of_finite (Set.finite_singleton _))
    (closedTab_phiObj_of_isPrime rfl)⟩

/-- `phiObj` is provable in $\mathscr{TC}_\bot + (\mathsf{cut})$. -/
theorem tabProof_tchflkCutAtBot_phiObj : TabProof .tchflkCutAtBot phiObj := by
  rw [tabProof_iff]
  exact ⟨0, by simp [phiObj_def], closedTab_tchflkPrimeAtBot_to_cutAtBot
    (finite_branchFVars_of_finite (Set.finite_singleton _))
    (finite_branchNoms_of_finite (Set.finite_singleton _))
    (closedTab_phiObj_of_isPrime rfl)⟩

private def valObj : ObjAtom ℕ → Option ℕ
  | .cons c => some c
  | _ => none

private inductive SafeObjForm : Form (fun _ ↦ ℕ) ℕ ℕ → Prop
  | negAtImp (j : ℕ) (c₀ c₁ : ObjAtom ℕ) :
      valObj c₀ = some 0 → valObj c₁ = some 1 →
      SafeObjForm (.neg (.atNom j (.neg (.and (.neg (.neg objA)) (.neg (.eq c₀ c₁))))))
  | atAnd (j : ℕ) (c₀ c₁ : ObjAtom ℕ) :
      valObj c₀ = some 0 → valObj c₁ = some 1 →
      SafeObjForm (.atNom j (.and (.neg (.neg objA)) (.neg (.eq c₀ c₁))))
  | atNegNeg (j : ℕ) : SafeObjForm (.atNom j (.neg (.neg objA)))
  | negAtNeg (j : ℕ) : SafeObjForm (.neg (.atNom j (.neg objA)))
  | atObjA (j : ℕ) : SafeObjForm (.atNom j objA)
  | atNegEq (j : ℕ) (c₀ c₁ : ObjAtom ℕ) :
      valObj c₀ = some 0 → valObj c₁ = some 1 →
      SafeObjForm (.atNom j (.neg (.eq c₀ c₁)))
  | negAtEq (j : ℕ) (c₀ c₁ : ObjAtom ℕ) :
      valObj c₀ = some 0 → valObj c₁ = some 1 →
      SafeObjForm (.neg (.atNom j (.eq c₀ c₁)))
  | negEq (c₀ c₁ : ObjAtom ℕ) :
      valObj c₀ = some 0 → valObj c₁ = some 1 →
      SafeObjForm (.neg (.eq c₀ c₁))
  | atNomNom (j j' : ℕ) : SafeObjForm (.atNom j (.tenseAtom (.nom j')))
  | atEqNone (j : ℕ) (b₁ b₂ : ObjAtom ℕ) :
      valObj b₁ = none → valObj b₂ = none →
      SafeObjForm (.atNom j (.eq b₁ b₂))
  | eqSame (b₁ b₂ : ObjAtom ℕ) :
      valObj b₁ = valObj b₂ → SafeObjForm (.eq b₁ b₂)

private lemma valObj_repl {b₁ b₂ a a' : ObjAtom ℕ} (hb : valObj b₁ = valObj b₂)
    (h : a' = a ∨ (a = b₁ ∧ a' = b₂)) : valObj a' = valObj a := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · exact hb.symm

private lemma isObjRepl_objA {b₁ b₂ : ObjAtom ℕ} (hb₁ : b₁.isFreeOrCons = true)
    {φ' : Form (fun _ ↦ ℕ) ℕ ℕ} (h : Form.IsObjRepl b₁ b₂ objA φ') : φ' = objA := by
  have hbvar (x : ℕ) {η : ObjAtom ℕ} (hη : η = .bvar x ∨ (.bvar x = b₁ ∧ η = b₂)) :
      η = .bvar x := by
    rcases hη with rfl | ⟨heq, _⟩
    · rfl
    · subst heq; simp at hb₁
  cases h with
  | lambdaIota _ _ h₁ h₂ =>
    cases h₁ with
    | eq h₁a h₁b =>
      cases h₂ with
      | eq h₂a h₂b =>
        rw [hbvar 0 h₁a, hbvar 0 h₁b, hbvar 1 h₂a, hbvar 1 h₂b]
        rfl

private lemma safeObjForm_isObjRepl {b₁ b₂ : ObjAtom ℕ} (hb₁ : b₁.isFreeOrCons = true)
    (hb : valObj b₁ = valObj b₂) {φ φ' : Form (fun _ ↦ ℕ) ℕ ℕ}
    (hφ : SafeObjForm φ) (hrepl : Form.IsObjRepl b₁ b₂ φ φ') : SafeObjForm φ' := by
  cases hφ with
  | negAtImp j c₀ c₁ hc₀ hc₁ =>
    cases hrepl with | neg h1 => cases h1 with | atAtom _ h2 =>
      cases h2 with | neg h3 => cases h3 with | and h4 h5 =>
        cases h4 with | neg h6 => cases h6 with | neg h7 =>
          rw [isObjRepl_objA hb₁ h7]
          cases h5 with | neg h8 => cases h8 with | eq h9 h10 =>
            exact .negAtImp j _ _ (valObj_repl hb h9 ▸ hc₀) (valObj_repl hb h10 ▸ hc₁)
  | atAnd j c₀ c₁ hc₀ hc₁ =>
    cases hrepl with | atAtom _ h1 => cases h1 with | and h2 h3 =>
      cases h2 with | neg h4 => cases h4 with | neg h5 =>
        rw [isObjRepl_objA hb₁ h5]
        cases h3 with | neg h6 => cases h6 with | eq h7 h8 =>
          exact .atAnd j _ _ (valObj_repl hb h7 ▸ hc₀) (valObj_repl hb h8 ▸ hc₁)
  | atNegNeg j =>
    cases hrepl with | atAtom _ h1 => cases h1 with | neg h2 => cases h2 with | neg h3 =>
      rw [isObjRepl_objA hb₁ h3]; exact .atNegNeg j
  | negAtNeg j =>
    cases hrepl with | neg h1 => cases h1 with | atAtom _ h2 => cases h2 with | neg h3 =>
      rw [isObjRepl_objA hb₁ h3]; exact .negAtNeg j
  | atObjA j =>
    cases hrepl with | atAtom _ h1 => rw [isObjRepl_objA hb₁ h1]; exact .atObjA j
  | atNegEq j c₀ c₁ hc₀ hc₁ =>
    cases hrepl with | atAtom _ h1 => cases h1 with | neg h2 => cases h2 with | eq h3 h4 =>
      exact .atNegEq j _ _ (valObj_repl hb h3 ▸ hc₀) (valObj_repl hb h4 ▸ hc₁)
  | negAtEq j c₀ c₁ hc₀ hc₁ =>
    cases hrepl with | neg h1 => cases h1 with | atAtom _ h2 => cases h2 with | eq h3 h4 =>
      exact .negAtEq j _ _ (valObj_repl hb h3 ▸ hc₀) (valObj_repl hb h4 ▸ hc₁)
  | negEq c₀ c₁ hc₀ hc₁ =>
    cases hrepl with | neg h1 => cases h1 with | eq h2 h3 =>
      exact .negEq _ _ (valObj_repl hb h2 ▸ hc₀) (valObj_repl hb h3 ▸ hc₁)
  | atNomNom j j' =>
    cases hrepl with | atAtom _ h1 => cases h1; exact .atNomNom j j'
  | atEqNone j b₁' b₂' h1 h2 =>
    cases hrepl with | atAtom _ ha => cases ha with | eq h3 h4 =>
      exact .atEqNone j _ _ (valObj_repl hb h3 ▸ h1) (valObj_repl hb h4 ▸ h2)
  | eqSame b₁' b₂' heq =>
    cases hrepl with | eq h1 h2 =>
      exact .eqSame _ _ (by rw [valObj_repl hb h1, valObj_repl hb h2, heq])

private lemma safeObjForm_not_pair {φ : Form (fun _ ↦ ℕ) ℕ ℕ}
    (h1 : SafeObjForm φ) (h2 : SafeObjForm (.neg φ)) : False := by
  cases h2 with
  | negAtImp | negAtNeg => cases h1
  | negAtEq j c₀ c₁ hc₀ => cases h1 with | atEqNone _ _ _ hb₁ => simp [hc₀] at hb₁
  | negEq c₀ c₁ hc₀ hc₁ => cases h1 with | eqSame _ _ heq => simp [hc₀, hc₁] at heq

private lemma ruleStep_safeObjForm {v : CalculusVariant}
    (hnc : v.allowsCut = false) (hnp : v.isPrime = false)
    {B : Set (Form (fun _ ↦ ℕ) ℕ ℕ)} {cs : List (Set (Form (fun _ ↦ ℕ) ℕ ℕ))}
    (hstep : RuleStep v B cs) (hB : ∀ φ ∈ B, SafeObjForm φ) :
    ∃ C ∈ cs, ∀ φ ∈ C, SafeObjForm φ := by
  cases hstep with
  | close φ h₁ h₂ => exact absurd (hB _ h₂) (fun hneg ↦ safeObjForm_not_pair (hB _ h₁) hneg)
  | closeAt _ _ h₁ => cases (hB _ h₁)
  | negElim j φ h₁ =>
    refine ⟨{.neg (.atNom j φ)}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | atNegNeg _ => exact .negAtNeg j
    | atNegEq _ c₀ c₁ hc₀ hc₁ => exact .negAtEq j c₀ c₁ hc₀ hc₁
  | negNeg j φ h₁ =>
    refine ⟨{.atNom j φ}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | negAtImp _ c₀ c₁ hc₀ hc₁ => exact .atAnd j c₀ c₁ hc₀ hc₁
    | negAtNeg _ => exact .atObjA j
  | conj j φ ψ h₁ =>
    refine ⟨{.atNom j φ, .atNom j ψ}, by simp, ?_⟩
    cases hB _ h₁ with
    | atAnd _ c₀ c₁ hc₀ hc₁ =>
      rintro _ (rfl | rfl)
      · exact .atNegNeg j
      · exact .atNegEq j c₀ c₁ hc₀ hc₁
  | negConj _ _ _ h₁ | ex _ _ _ _ h₁ _ | negEx _ _ _ _ h₁ _
  | future _ _ _ h₁ _ | negFuture _ _ _ h₁ _ | past _ _ _ h₁ _ | negPast _ _ _ h₁ _
  | gl _ _ _ h₁ | negGl _ _ _ h₁ | down _ _ _ h₁ | negDown _ _ _ h₁
  | negIotaO _ _ _ _ _ _ _ h₁ _ _ | iota1T _ _ _ h₁ | iota2T _ _ _ _ _ h₁ _ _
  | negIotaT _ _ _ _ h₁ _ | atIotaT _ _ _ _ _ h₁ _ | negAtIotaT _ _ _ _ _ h₁ _
  | lambdaRule _ _ _ _ h₁ _ | negLambda _ _ _ _ h₁ _ => cases (hB _ h₁)
  | bridge _ _ _ _ h₂ => cases (hB _ h₂)
  | refJ j _ =>
    refine ⟨{.atNom j (.tenseAtom (.nom j))}, by simp, ?_⟩
    rintro _ rfl; exact .atNomNom j j
  | nomRule j₁ j₂ φ _ h₂ =>
    refine ⟨{.atNom j₂ φ}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₂ with
    | atAnd _ c₀ c₁ hc₀ hc₁ => exact .atAnd j₂ c₀ c₁ hc₀ hc₁
    | atNegNeg _ => exact .atNegNeg j₂
    | atObjA _ => exact .atObjA j₂
    | atNegEq _ c₀ c₁ hc₀ hc₁ => exact .atNegEq j₂ c₀ c₁ hc₀ hc₁
    | atNomNom _ j' => exact .atNomNom j₂ j'
    | atEqNone _ b₁ b₂ h1 h2 => exact .atEqNone j₂ b₁ b₂ h1 h2
  | eqRule j b₁ b₂ h₁ _ _ =>
    refine ⟨{.eq b₁ b₂}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | atEqNone _ _ _ h1 h2 => exact .eqSame b₁ b₂ (h1.trans h2.symm)
  | negEq j b₁ b₂ h₁ _ _ =>
    refine ⟨{.neq b₁ b₂}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | negAtEq _ _ _ hc₀ hc₁ => rw [Form.neq_def]; exact .negEq b₁ b₂ hc₀ hc₁
  | iota1O j x y a ψ φ h₁ _ =>
    refine ⟨{.atNom j (φ.substBVar y (.fvar a)), .atNom j (ψ.substBVar x (.fvar a))},
      by simp, ?_⟩
    cases hB _ h₁ with
    | atObjA _ =>
      rintro _ (rfl | rfl) <;>
        · simp only [Form.substBVar_eq, ObjAtom.substBVar_bvar_self]
          exact .atEqNone j (.fvar a) (.fvar a) rfl rfl
  | iota2O j x y b₁ b₂ ψ φ _ h₁ h₂ _ h₃ _ =>
    refine ⟨{.eq b₁ b₂}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | atObjA _ =>
      simp only [Form.substBVar_eq, ObjAtom.substBVar_bvar_self] at h₂ h₃
      have hb₁ : valObj b₁ = none := by
        cases hB _ h₂ with | atEqNone _ _ _ h => exact h
      have hb₂ : valObj b₂ = none := by
        cases hB _ h₃ with | atEqNone _ _ _ h => exact h
      exact .eqSame b₁ b₂ (hb₁.trans hb₂.symm)
  | iota2OPrime _ _ _ _ _ _ _ hp _ _ _ | iota2TPrime _ _ _ _ hp _ _ =>
    rw [hnp] at hp; cases hp
  | refObj b _ =>
    refine ⟨{.eq b b}, by simp, ?_⟩
    rintro _ rfl; exact .eqSame b b rfl
  | replRule b₁ b₂ φ φ' h₁ h₂ hb₁ _ hrepl =>
    refine ⟨{φ'}, by simp, ?_⟩
    rintro _ rfl
    have heq : valObj b₁ = valObj b₂ := by
      cases hB _ h₂ with | eqSame _ _ h => exact h
    exact safeObjForm_isObjRepl (mem_branchObjAtoms_isFreeOrCons hb₁) heq (hB _ h₁) hrepl
  | ned a _ =>
    refine ⟨{.eq (.fvar a) (.fvar a)}, by simp, ?_⟩
    rintro _ rfl; exact .eqSame (.fvar a) (.fvar a) rfl
  | cut _ hcut => rw [hnc] at hcut; cases hcut

/-- No calculus variant without `cut` and prime rules (`allowsCut = false`, `isPrime = false`)
can close a tableau starting from $\{\neg @_{\bm{j}_0} \mathrm{phiObj}\}$. -/
theorem not_closedTab_phiObj {v : CalculusVariant}
    (hnc : v.allowsCut = false) (hnp : v.isPrime = false)
    (j₀ : ℕ) (_hj₀ : j₀ ∉ phiObj.noms) :
    ¬ ClosedTab v {.neg (.atNom j₀ phiObj)} := by
  have haux : ∀ {B : Set (Form (fun _ ↦ ℕ) ℕ ℕ)}, ClosedTab v B → ¬ (∀ φ ∈ B, SafeObjForm φ) := by
    intro B h
    induction h with
    | closed B hbot => intro hB; cases (hB .bot hbot)
    | step B cs hstep _ ih =>
      intro hB
      rcases ruleStep_safeObjForm hnc hnp hstep hB with ⟨C, hC, hCsat⟩
      exact ih C hC fun φ hφ ↦ by
        rcases hφ with hφ | hφ
        · exact hB φ hφ
        · exact hCsat φ hφ
  refine fun hclosed ↦ haux hclosed fun φ hφ ↦ ?_
  rw [Set.mem_singleton_iff] at hφ
  subst hφ
  rw [phiObj_def, Form.imp_def, Form.or_def]
  exact .negAtImp j₀ (.cons 0) (.cons 1) rfl rfl

/-- `phiObj` is unprovable in $\mathscr{TC}$. -/
theorem not_tabProof_tchflk_phiObj : ¬ TabProof .tchflk phiObj := by
  rw [tabProof_iff]
  rintro ⟨j₀, hj₀, hclosed⟩
  exact not_closedTab_phiObj rfl rfl j₀ hj₀ hclosed

/-- `phiObj` is unprovable in $\mathscr{TC}_\bot$. -/
theorem not_tabProof_tchflkAtBot_phiObj : ¬ TabProof .tchflkAtBot phiObj := by
  rw [tabProof_iff]
  rintro ⟨j₀, hj₀, hclosed⟩
  exact not_closedTab_phiObj rfl rfl j₀ hj₀ hclosed

end ObjSeparation

/-! ### Part 3: Temporal Definite Descriptions Separate `tchflk` from `tchflkPrime`/`tchflkCut` -/

section TenseSeparation

private def tenseA : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .and (.tenseAtom (.nom 0)) (.tenseIota 0 (.eq (.cons 0) (.cons 0)))

private def tenseB : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .atNom 1 (.tenseAtom (.nom 0))

/-- Valid sentence $(\bm{0} \land \imath\bm{x}\,(c_0 = c_0)) \to @_{\bm{1}} \bm{0}$ separating
cut-free $\mathscr{TC}$ (and $\mathscr{TC}_\bot$) from $\mathscr{TC}'$ and
$\mathscr{TC} + (\mathsf{cut})$. -/
def phiTense : Form (fun _ ↦ ℕ) ℕ ℕ :=
  .imp (.and (.tenseAtom (.nom 0)) (.tenseIota 0 (.eq (.cons 0) (.cons 0))))
    (.atNom 1 (.tenseAtom (.nom 0)))

/-- Equational expansion of `phiTense`. -/
lemma phiTense_def :
    phiTense =
      .imp (.and (.tenseAtom (.nom 0)) (.tenseIota 0 (.eq (.cons 0) (.cons 0))))
        (.atNom 1 (.tenseAtom (.nom 0))) := by rfl

/-- `phiTense` is a sentence (closed with respect to `BVAR`, `TVAR`, and `FVAR`). -/
theorem phiTense_isSentence : phiTense.IsSentence := by
  rw [Form.isSentence_iff, phiTense_def]
  refine ⟨?_, ?_, ?_⟩ <;> ext z <;> simp

/-- `phiTense` is valid in all tense models. -/
theorem valid_phiTense : Valid.{0, 0, 0, u₁, u₂} phiTense := by
  rw [valid_iff, phiTense_def]
  intro M v t
  rw [sat_imp, sat_and, sat_tenseAtom, sat_tenseIota, sat_atAtom, sat_tenseAtom,
    evalTenseAtom_nom, evalTenseAtom_nom]
  rintro ⟨ht0, _, huniq⟩
  have h1 : M.interpNom 1 = t := huniq (M.interpNom 1) (by simp)
  exact h1.trans ht0

private lemma closedTab_phiTense_of_isPrime {v : CalculusVariant} (hp : v.isPrime = true) :
    ClosedTab v {.neg (.atNom (2 : ℕ) phiTense)} := by
  let B₀ : Set (Form (fun _ ↦ ℕ) ℕ ℕ) := {.neg (.atNom 2 phiTense)}
  have h0 : .neg (.atNom 2 (.neg (.and (.neg (.neg tenseA)) (.neg tenseB)))) ∈ B₀ := by
    dsimp [B₀]
    rw [phiTense_def, Form.imp_def, Form.or_def]
    exact Set.mem_singleton _
  refine .step B₀ _ (RuleStep.negNeg v B₀ 2 _ h0) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₁ := B₀ ∪ {.atNom 2 (.and (.neg (.neg tenseA)) (.neg tenseB))}
  refine .step B₁ _ (RuleStep.conj v B₁ 2 (.neg (.neg tenseA)) (.neg tenseB)
    (by simp [B₁])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₂ := B₁ ∪ {.atNom 2 (.neg (.neg tenseA)), .atNom 2 (.neg tenseB)}
  refine .step B₂ _ (RuleStep.negElim v B₂ 2 (.neg tenseA) (by simp [B₂])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₃ := B₂ ∪ {.neg (.atNom 2 (.neg tenseA))}
  refine .step B₃ _ (RuleStep.negNeg v B₃ 2 tenseA (by simp [B₃])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₄ := B₃ ∪ {.atNom 2 tenseA}
  refine .step B₄ _
    (RuleStep.conj v B₄ 2 (.tenseAtom (.nom 0)) (.tenseIota 0 (.eq (.cons 0) (.cons 0)))
      (by simp [B₄, tenseA])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₅ :=
    B₄ ∪ {.atNom 2 (.tenseAtom (.nom 0)), .atNom 2 (.tenseIota 0 (.eq (.cons 0) (.cons 0)))}
  refine .step B₅ _ (RuleStep.negElim v B₅ 2 tenseB (by simp [B₅, B₄, B₃, B₂])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₆ := B₅ ∪ {.neg (.atNom 2 tenseB)}
  refine .step B₆ _ (RuleStep.negGl v B₆ 2 1 (.tenseAtom (.nom 0))
    (by simp [B₆, tenseB])) fun C hC ↦ ?_
  rw [List.mem_singleton] at hC; subst hC
  let B₇ := B₆ ∪ {.neg (.atNom 1 (.tenseAtom (.nom 0)))}
  have h1Noms : (1 : ℕ) ∈ BranchNoms B₇ :=
    mem_branchNoms_iff.mpr ⟨.neg (.atNom 1 (.tenseAtom (.nom 0))), by simp [B₇], by simp⟩
  have hc0 : (.cons 0 : ObjAtom ℕ) ∈ BranchObjAtoms B₇ :=
    mem_branchObjAtoms_cons.mpr (mem_branchCons_iff.mpr
      ⟨.atNom 2 (.tenseIota 0 (.eq (.cons 0) (.cons 0))),
        by simp [B₇, B₆, B₅], by simp⟩)
  refine .step B₇ _ (RuleStep.iota2TPrime v B₇ 2 1 0 (.eq (.cons 0) (.cons 0)) hp
    (by simp [B₇, B₆, B₅]) h1Noms) fun C hC ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · let B₈ := B₇ ∪ {.neg (.atNom 1 ((Form.eq (.cons 0) (.cons 0)).substTVar 0 (.nom 1)))}
    refine .step B₈ _ (RuleStep.negEq v B₈ 1 (.cons 0) (.cons 0)
      (by simp [B₈]) (by simp) (by simp)) fun D hD ↦ ?_
    rw [List.mem_singleton] at hD; subst hD
    let B₉ := B₈ ∪ {.neq (.cons 0) (.cons 0)}
    refine .step B₉ _ (RuleStep.refObj v B₉ (.cons 0)
      (branchObjAtoms_mono (Set.subset_union_left.trans Set.subset_union_left) hc0)) fun E hE ↦ ?_
    rw [List.mem_singleton] at hE; subst hE
    let B₁₀ := B₉ ∪ {.eq (.cons 0) (.cons 0)}
    refine .step B₁₀ _ (RuleStep.close v B₁₀ (.eq (.cons 0) (.cons 0))
      (by simp [B₁₀]) (by simp [B₁₀, B₉, Form.neq_def])) fun F hF ↦ ?_
    rw [List.mem_singleton] at hF; subst hF
    exact .closed _ (by simp)
  · let B₈ := B₇ ∪ {.atNom 2 (.tenseAtom (.nom 1))}
    refine .step B₈ _ (RuleStep.nomRule v B₈ 2 1 (.tenseAtom (.nom 0))
      (by simp [B₈]) (by simp [B₈, B₇, B₆, B₅])) fun D hD ↦ ?_
    rw [List.mem_singleton] at hD; subst hD
    let B₉ := B₈ ∪ {.atNom 1 (.tenseAtom (.nom 0))}
    refine .step B₉ _ (RuleStep.close v B₉ (.atNom 1 (.tenseAtom (.nom 0)))
      (by simp [B₉]) (by simp [B₉, B₈, B₇])) fun E hE ↦ ?_
    rw [List.mem_singleton] at hE; subst hE
    exact .closed _ (by simp)

/-- `phiTense` is provable in $\mathscr{TC}'$. -/
theorem tabProof_tchflkPrime_phiTense : TabProof .tchflkPrime phiTense := by
  rw [tabProof_iff]
  exact ⟨2, by simp [phiTense_def], closedTab_phiTense_of_isPrime rfl⟩

/-- `phiTense` is provable in $\mathscr{TC}'_\bot$. -/
theorem tabProof_tchflkPrimeAtBot_phiTense : TabProof .tchflkPrimeAtBot phiTense := by
  rw [tabProof_iff]
  exact ⟨2, by simp [phiTense_def], closedTab_phiTense_of_isPrime rfl⟩

/-- `phiTense` is provable in $\mathscr{TC} + (\mathsf{cut})$. -/
theorem tabProof_tchflkCut_phiTense : TabProof .tchflkCut phiTense := by
  rw [tabProof_iff]
  exact ⟨2, by simp [phiTense_def], closedTab_tchflkPrime_to_cut
    (finite_branchFVars_of_finite (Set.finite_singleton _))
    (finite_branchNoms_of_finite (Set.finite_singleton _))
    (closedTab_phiTense_of_isPrime rfl)⟩

/-- `phiTense` is provable in $\mathscr{TC}_\bot + (\mathsf{cut})$. -/
theorem tabProof_tchflkCutAtBot_phiTense : TabProof .tchflkCutAtBot phiTense := by
  rw [tabProof_iff]
  exact ⟨2, by simp [phiTense_def], closedTab_tchflkPrimeAtBot_to_cutAtBot
    (finite_branchFVars_of_finite (Set.finite_singleton _))
    (finite_branchNoms_of_finite (Set.finite_singleton _))
    (closedTab_phiTense_of_isPrime rfl)⟩

private lemma isObjRepl_eq_of_eq {Cons : Type v} {Pred : ℕ → Type u} {Nom : Type w}
    {b : ObjAtom Cons} {φ φ' : Form Pred Cons Nom}
    (h : Form.IsObjRepl b b φ φ') : φ' = φ := by
  have hat {a a' : ObjAtom Cons} (ha : a' = a ∨ (a = b ∧ a' = b)) : a' = a := by
    rcases ha with rfl | ⟨rfl, rfl⟩ <;> rfl
  induction h with
  | bot | tenseAtom _ => rfl
  | pred P hargs => congr 1; funext i; exact hat (hargs i)
  | eq h₁ h₂ => rw [hat h₁, hat h₂]
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => rw [ih]
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => rw [ih₁, ih₂]
  | lambdaAtom _ _ hη ih => rw [ih, hat hη]

private inductive SafeTenseForm : Form (fun _ ↦ ℕ) ℕ ℕ → Prop
  | negAtImp (j : ℕ) : j ≠ 1 →
      SafeTenseForm (.neg (.atNom j (.neg (.and (.neg (.neg tenseA)) (.neg tenseB)))))
  | atAnd (j : ℕ) : j ≠ 1 →
      SafeTenseForm (.atNom j (.and (.neg (.neg tenseA)) (.neg tenseB)))
  | atNegNeg (j : ℕ) : j ≠ 1 → SafeTenseForm (.atNom j (.neg (.neg tenseA)))
  | negAtNeg (j : ℕ) : j ≠ 1 → SafeTenseForm (.neg (.atNom j (.neg tenseA)))
  | atTenseA (j : ℕ) : j ≠ 1 → SafeTenseForm (.atNom j tenseA)
  | atTenseIota (j : ℕ) : j ≠ 1 →
      SafeTenseForm (.atNom j (.tenseIota 0 (.eq (.cons 0) (.cons 0))))
  | atEqCons (j : ℕ) : j ≠ 1 → SafeTenseForm (.atNom j (.eq (.cons 0) (.cons 0)))
  | atNegB (j : ℕ) : j ≠ 1 → SafeTenseForm (.atNom j (.neg tenseB))
  | negAtB (j : ℕ) : j ≠ 1 → SafeTenseForm (.neg (.atNom j tenseB))
  | negB : SafeTenseForm (.neg tenseB)
  | atNomNom (j j' : ℕ) : (j = 1 ↔ j' = 1) → SafeTenseForm (.atNom j (.tenseAtom (.nom j')))
  | eqRefl (b : ObjAtom ℕ) : SafeTenseForm (.eq b b)

private lemma safeTenseForm_not_pair {φ : Form (fun _ ↦ ℕ) ℕ ℕ}
    (h1 : SafeTenseForm φ) (h2 : SafeTenseForm (.neg φ)) : False := by
  cases h2 with
  | negAtImp | negAtNeg | negAtB => cases h1
  | negB =>
    cases h1 with
    | atNomNom _ _ h => exact absurd (h.mp rfl) (by decide)

private lemma ruleStep_safeTenseForm {v : CalculusVariant}
    (hnc : v.allowsCut = false) (hnp : v.isPrime = false)
    {B : Set (Form (fun _ ↦ ℕ) ℕ ℕ)} {cs : List (Set (Form (fun _ ↦ ℕ) ℕ ℕ))}
    (hstep : RuleStep v B cs) (hB : ∀ φ ∈ B, SafeTenseForm φ) :
    ∃ C ∈ cs, ∀ φ ∈ C, SafeTenseForm φ := by
  cases hstep with
  | close φ h₁ h₂ => exact absurd (hB _ h₂) (fun hneg ↦ safeTenseForm_not_pair (hB _ h₁) hneg)
  | closeAt _ _ h₁ => cases (hB _ h₁)
  | negElim j φ h₁ =>
    refine ⟨{.neg (.atNom j φ)}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | atNegNeg _ hj => exact .negAtNeg j hj
    | atNegB _ hj => exact .negAtB j hj
  | negNeg j φ h₁ =>
    refine ⟨{.atNom j φ}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | negAtImp _ hj => exact .atAnd j hj
    | negAtNeg _ hj => exact .atTenseA j hj
  | conj j φ ψ h₁ =>
    refine ⟨{.atNom j φ, .atNom j ψ}, by simp, ?_⟩
    cases hB _ h₁ with
    | atAnd _ hj =>
      rintro _ (rfl | rfl)
      · exact .atNegNeg j hj
      · exact .atNegB j hj
    | atTenseA _ hj =>
      rintro _ (rfl | rfl)
      · exact .atNomNom j 0 (by simp [hj])
      · exact .atTenseIota j hj
  | negConj _ _ _ h₁ | ex _ _ _ _ h₁ _ | negEx _ _ _ _ h₁ _
  | future _ _ _ h₁ _ | negFuture _ _ _ h₁ _ | past _ _ _ h₁ _ | negPast _ _ _ h₁ _
  | gl _ _ _ h₁ | down _ _ _ h₁ | negDown _ _ _ h₁ | negEq _ _ _ h₁ _ _
  | iota1O _ _ _ _ _ _ h₁ _ | iota2O _ _ _ _ _ _ _ _ h₁ _ _ _ _
  | negIotaO _ _ _ _ _ _ _ h₁ _ _ | negIotaT _ _ _ _ h₁ _
  | atIotaT _ _ _ _ _ h₁ _ | negAtIotaT _ _ _ _ _ h₁ _
  | lambdaRule _ _ _ _ h₁ _ | negLambda _ _ _ _ h₁ _ => cases (hB _ h₁)
  | bridge _ _ _ _ h₂ => cases (hB _ h₂)
  | negGl j₁ j₂ φ h₁ =>
    refine ⟨{.neg (.atNom j₂ φ)}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | negAtB _ _ => exact .negB
  | refJ j _ =>
    refine ⟨{.atNom j (.tenseAtom (.nom j))}, by simp, ?_⟩
    rintro _ rfl; exact .atNomNom j j Iff.rfl
  | nomRule j₁ j₂ φ h₁ h₂ =>
    have hj12 : j₁ = 1 ↔ j₂ = 1 := by
      cases hB _ h₁ with | atNomNom _ _ h => exact h
    refine ⟨{.atNom j₂ φ}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₂ with
    | atAnd _ hj => exact .atAnd j₂ (fun h ↦ hj (hj12.mpr h))
    | atNegNeg _ hj => exact .atNegNeg j₂ (fun h ↦ hj (hj12.mpr h))
    | atTenseA _ hj => exact .atTenseA j₂ (fun h ↦ hj (hj12.mpr h))
    | atTenseIota _ hj => exact .atTenseIota j₂ (fun h ↦ hj (hj12.mpr h))
    | atEqCons _ hj => exact .atEqCons j₂ (fun h ↦ hj (hj12.mpr h))
    | atNegB _ hj => exact .atNegB j₂ (fun h ↦ hj (hj12.mpr h))
    | atNomNom _ j' hj' => exact .atNomNom j₂ j' (hj12.symm.trans hj')
  | eqRule j b₁ b₂ h₁ _ _ =>
    refine ⟨{.eq b₁ b₂}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | atEqCons _ _ => exact .eqRefl (.cons 0)
  | iota1T j x φ h₁ =>
    refine ⟨{.atNom j (φ.substTVar x (.nom j))}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | atTenseIota _ hj =>
      rw [Form.substTVar_eq]
      exact .atEqCons j hj
  | iota2T j₁ j₂ x φ _ h₁ h₂ _ =>
    refine ⟨{.atNom j₁ (.tenseAtom (.nom j₂))}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₁ with
    | atTenseIota _ hj₁ =>
      rw [Form.substTVar_eq] at h₂
      have hj₂ : j₂ ≠ 1 := by
        cases hB _ h₂ with | atEqCons _ hj => exact hj
      exact .atNomNom j₁ j₂ (by simp [hj₁, hj₂])
  | iota2OPrime _ _ _ _ _ _ _ hp _ _ _ | iota2TPrime _ _ _ _ hp _ _ =>
    rw [hnp] at hp; cases hp
  | refObj b _ =>
    refine ⟨{.eq b b}, by simp, ?_⟩
    rintro _ rfl; exact .eqRefl b
  | replRule b₁ b₂ φ φ' h₁ h₂ _ _ hrepl =>
    refine ⟨{φ'}, by simp, ?_⟩
    rintro _ rfl
    cases hB _ h₂ with
    | eqRefl _ => rw [isObjRepl_eq_of_eq hrepl]; exact hB _ h₁
  | ned a _ =>
    refine ⟨{.eq (.fvar a) (.fvar a)}, by simp, ?_⟩
    rintro _ rfl; exact .eqRefl (.fvar a)
  | cut _ hcut => rw [hnc] at hcut; cases hcut

/-- No calculus variant without `cut` and prime rules (`allowsCut = false`, `isPrime = false`)
can close a tableau starting from $\{\neg @_{\bm{j}_0} \mathrm{phiTense}\}$. -/
theorem not_closedTab_phiTense {v : CalculusVariant}
    (hnc : v.allowsCut = false) (hnp : v.isPrime = false)
    (j₀ : ℕ) (hj₀ : j₀ ∉ phiTense.noms) :
    ¬ ClosedTab v {.neg (.atNom j₀ phiTense)} := by
  have hj₀ne : j₀ ≠ 1 := fun heq ↦ by
    apply hj₀
    subst heq
    simp [phiTense_def]
  have haux :
      ∀ {B : Set (Form (fun _ ↦ ℕ) ℕ ℕ)}, ClosedTab v B → ¬ (∀ φ ∈ B, SafeTenseForm φ) := by
    intro B h
    induction h with
    | closed B hbot => intro hB; cases (hB .bot hbot)
    | step B cs hstep _ ih =>
      intro hB
      rcases ruleStep_safeTenseForm hnc hnp hstep hB with ⟨C, hC, hCsat⟩
      exact ih C hC fun φ hφ ↦ by
        rcases hφ with hφ | hφ
        · exact hB φ hφ
        · exact hCsat φ hφ
  refine fun hclosed ↦ haux hclosed fun φ hφ ↦ ?_
  rw [Set.mem_singleton_iff] at hφ
  subst hφ
  rw [phiTense_def, Form.imp_def, Form.or_def]
  exact .negAtImp j₀ hj₀ne

/-- `phiTense` is unprovable in $\mathscr{TC}$. -/
theorem not_tabProof_tchflk_phiTense : ¬ TabProof .tchflk phiTense := by
  rw [tabProof_iff]
  rintro ⟨j₀, hj₀, hclosed⟩
  exact not_closedTab_phiTense rfl rfl j₀ hj₀ hclosed

/-- `phiTense` is unprovable in $\mathscr{TC}_\bot$. -/
theorem not_tabProof_tchflkAtBot_phiTense : ¬ TabProof .tchflkAtBot phiTense := by
  rw [tabProof_iff]
  rintro ⟨j₀, hj₀, hclosed⟩
  exact not_closedTab_phiTense rfl rfl j₀ hj₀ hclosed

end TenseSeparation

/-! ### Part 4: Disproof Theorems of Literal Paper Claims -/

section Disproofs

/-- Refutation of literal completeness for $\mathscr{TC}$:
$\top$ is valid but has no $\mathscr{TC}$-proof because `@_j ⊥ / ⊥` is absent. -/
theorem not_complete_tchflk :
    ¬ (∀ φ : Form (fun _ ↦ ℕ) ℕ ℕ, Valid.{0, 0, 0, 0, 0} φ → TabProof .tchflk φ) :=
  not_complete_of_not_allowsAtBot rfl

/-- Refutation of completeness even for $\mathscr{TC}_\bot$ (with `@_j ⊥ / ⊥` restored):
`phiObj` (and `phiTense`) is valid yet has no cut-free $\mathscr{TC}_\bot$-proof. -/
theorem not_complete_tchflkAtBot :
    ¬ (∀ φ : Form (fun _ ↦ ℕ) ℕ ℕ, Valid.{0, 0, 0, 0, 0} φ → TabProof .tchflkAtBot φ) :=
  fun h ↦ not_tabProof_tchflkAtBot_phiObj (h phiObj valid_phiObj)

/-- Refutation of literal completeness for $\mathscr{TC} + (\mathsf{cut})$ without `@_j ⊥ / ⊥`:
$\top$ is valid yet unprovable. -/
theorem not_complete_tchflkCut :
    ¬ (∀ φ : Form (fun _ ↦ ℕ) ℕ ℕ, Valid.{0, 0, 0, 0, 0} φ → TabProof .tchflkCut φ) :=
  not_complete_of_not_allowsAtBot rfl

/-- Refutation of literal completeness for $\mathscr{TC}'$ without `@_j ⊥ / ⊥`:
$\top$ is valid yet unprovable. -/
theorem not_complete_tchflkPrime :
    ¬ (∀ φ : Form (fun _ ↦ ℕ) ℕ ℕ, Valid.{0, 0, 0, 0, 0} φ → TabProof .tchflkPrime φ) :=
  not_complete_of_not_allowsAtBot rfl

/-- Refutation of cut admissibility in $\mathscr{TC}$:
`phiObj` is provable in $\mathscr{TC} + (\mathsf{cut})$ yet unprovable in $\mathscr{TC}$. -/
theorem not_cut_admissible_tchflk :
    ¬ (∀ φ : Form (fun _ ↦ ℕ) ℕ ℕ, TabProof .tchflkCut φ → TabProof .tchflk φ) :=
  fun h ↦ not_tabProof_tchflk_phiObj (h phiObj tabProof_tchflkCut_phiObj)

/-- Refutation of cut admissibility in $\mathscr{TC}_\bot$: `phiObj` is provable in
$\mathscr{TC}_\bot + (\mathsf{cut})$ yet unprovable in $\mathscr{TC}_\bot$. -/
theorem not_cut_admissible_tchflkAtBot :
    ¬ (∀ φ : Form (fun _ ↦ ℕ) ℕ ℕ, TabProof .tchflkCutAtBot φ → TabProof .tchflkAtBot φ) :=
  fun h ↦ not_tabProof_tchflkAtBot_phiObj (h phiObj tabProof_tchflkCutAtBot_phiObj)

/-- Refutation of calculus equivalence between $\mathscr{TC}'$ and
$\mathscr{TC}$: `phiObj` is provable in $\mathscr{TC}'$ yet unprovable in $\mathscr{TC}$. -/
theorem not_equiv_tchflk_tchflkPrime :
    ¬ (∀ φ : Form (fun _ ↦ ℕ) ℕ ℕ, TabProof .tchflkPrime φ ↔ TabProof .tchflk φ) :=
  fun h ↦ not_tabProof_tchflk_phiObj ((h phiObj).mp tabProof_tchflkPrime_phiObj)

/-- Refutation of calculus equivalence between $\mathscr{TC}'_\bot$ and $\mathscr{TC}_\bot$:
`phiObj` is provable in $\mathscr{TC}'_\bot$ yet unprovable in $\mathscr{TC}_\bot$. -/
theorem not_equiv_tchflkAtBot_tchflkPrimeAtBot :
    ¬ (∀ φ : Form (fun _ ↦ ℕ) ℕ ℕ, TabProof .tchflkPrimeAtBot φ ↔ TabProof .tchflkAtBot φ) :=
  fun h ↦ not_tabProof_tchflkAtBot_phiObj ((h phiObj).mp tabProof_tchflkPrimeAtBot_phiObj)

end Disproofs

end Papers.arxiv_2412_01484
