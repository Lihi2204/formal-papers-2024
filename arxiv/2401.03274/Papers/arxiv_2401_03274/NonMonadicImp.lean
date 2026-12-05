module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Greati, Giuseppe Greco, Sérgio
   Marcelino, Alessandra Palmigiano, Umberto Rivieccio, "Generating proof systems for
   three-valued propositional logics", arXiv:2401.03274, https://arxiv.org/abs/2401.03274v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03274.NonMonadicDisj

/-!
# Implicative Fragments of Łukasiewicz's and Gödel's Three-Valued Logics

Formalizes Sections 5.2.2 and 5.2.3 (`MultipleConclusionCalculi.tex`, lines 1646–1896) of Greati,
Greco, Marcelino, Palmigiano, and Rivieccio (`arXiv:2401.03274v1`), giving finite
$\{p_1 \to p_2\}$-analytic $\textsc{Set-Set}$ axiomatizations of the two non-monadic implicative
fragments (`lukImpFrag_not_monadic` and `godelImpFrag_not_monadic` in
`Papers.arxiv_2401_03274.NonMonadicDisj`) under standard Lean axioms:
1. **Łukasiewicz implicative fragment $\mathbb{M}_{\mathbf{\L_3}}^{\to}$** (Section 5.2.2):
   `lukImpFragCalculus`, finiteness, finitariness, soundness, and $\{p_1 \to p_2\}$-analytic
   completeness.
2. **Gödel implicative fragment $\mathbb{M}_{\mathbf{G3}}^{\to}$** (Section 5.2.3):
   `godelImpFragCalculus` (replacing $r^{6,\to}_{\mathbf{\L_3}}$ by $r^{6,\to}_{\mathbf{G3}}$),
   finiteness, finitariness, soundness, and $\{p_1 \to p_2\}$-analytic completeness.

## Main declarations

- `Papers.arxiv_2401_03274.lukImpFragT`, `Papers.arxiv_2401_03274.lukImpBinSchema`,
  `Papers.arxiv_2401_03274.lukImpFragCalculus`,
  `Papers.arxiv_2401_03274.lukImpFragCalculus_finite`,
  `Papers.arxiv_2401_03274.lukImpFragCalculus_isFinitary`,
  `Papers.arxiv_2401_03274.lukImpFragCalculus_soundForMatrix`,
  `Papers.arxiv_2401_03274.lukImpFragCalculus_provableIn_of_setSetRel`,
  `Papers.arxiv_2401_03274.lukImpFragCalculus_complete_and_analytic`,
  `Papers.arxiv_2401_03274.lukImpFragCalculus_infinite_complete_and_analytic`.
- `Papers.arxiv_2401_03274.godelImpFragT`, `Papers.arxiv_2401_03274.godelImpBinSchema`,
  `Papers.arxiv_2401_03274.godelImpFragCalculus`,
  `Papers.arxiv_2401_03274.godelImpFragCalculus_finite`,
  `Papers.arxiv_2401_03274.godelImpFragCalculus_isFinitary`,
  `Papers.arxiv_2401_03274.godelImpFragCalculus_soundForMatrix`,
  `Papers.arxiv_2401_03274.godelImpFragCalculus_provableIn_of_setSetRel`,
  `Papers.arxiv_2401_03274.godelImpFragCalculus_complete_and_analytic`,
  `Papers.arxiv_2401_03274.godelImpFragCalculus_infinite_complete_and_analytic`.

## Source correspondence

- `MultipleConclusionCalculi.tex` (`arXiv:2401.03274v1`):
  lines 1670–1813 and lines 1840–1895.

## Formalization Notes

None in lines 1646–1896.
-/

public section

universe u v w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

/-! ### Shared Rule-Firing and Completeness Engine for Implicative Three-Valued Fragments -/

section ImpFragShared

private theorem ne_of_inj4 {P : Type*} {p₁ p₂ q₀ qHalf : P}
    (hinj : Function.Injective ![p₁, p₂, q₀, qHalf]) {i j : Fin 4} (hij : i ≠ j) :
    ![p₁, p₂, q₀, qHalf] i ≠ ![p₁, p₂, q₀, qHalf] j :=
  fun h ↦ hij (hinj h)

private theorem inj4_natEmbedding (P : Type*) [Infinite P] :
    Function.Injective
      ![Infinite.natEmbedding P 0, Infinite.natEmbedding P 1,
        Infinite.natEmbedding P 2, Infinite.natEmbedding P 3] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd ((Infinite.natEmbedding P).injective hij) (by decide)

private noncomputable def subst4 {L : Language.{u, v}} {P : Type*} (p₁ p₂ q₀ qHalf : P)
    (φ₁ φ₂ ψ₀ ψHalf : L.Term P) : P → L.Term P :=
  have := Classical.propDecidable
  fun x ↦ if x = p₁ then φ₁ else if x = p₂ then φ₂ else if x = q₀ then ψ₀
    else if x = qHalf then ψHalf else Term.var x

private theorem subst4_vars {L : Language.{u, v}} {P : Type*} {p₁ p₂ q₀ qHalf : P}
    (hinj : Function.Injective ![p₁, p₂, q₀, qHalf]) :
    (∀ φ₁ φ₂ ψ₀ ψHalf : L.Term P,
      (Term.var p₁).subst (subst4 p₁ p₂ q₀ qHalf φ₁ φ₂ ψ₀ ψHalf) = φ₁) ∧
    (∀ φ₁ φ₂ ψ₀ ψHalf : L.Term P,
      (Term.var p₂).subst (subst4 p₁ p₂ q₀ qHalf φ₁ φ₂ ψ₀ ψHalf) = φ₂) ∧
    (∀ φ₁ φ₂ ψ₀ ψHalf : L.Term P,
      (Term.var q₀).subst (subst4 p₁ p₂ q₀ qHalf φ₁ φ₂ ψ₀ ψHalf) = ψ₀) ∧
    (∀ φ₁ φ₂ ψ₀ ψHalf : L.Term P,
      (Term.var qHalf).subst (subst4 p₁ p₂ q₀ qHalf φ₁ φ₂ ψ₀ ψHalf) = ψHalf) := by
  have h10 : p₂ ≠ p₁ := ne_of_inj4 hinj (i := 1) (j := 0) (by decide)
  have h20 : q₀ ≠ p₁ := ne_of_inj4 hinj (i := 2) (j := 0) (by decide)
  have h21 : q₀ ≠ p₂ := ne_of_inj4 hinj (i := 2) (j := 1) (by decide)
  have h30 : qHalf ≠ p₁ := ne_of_inj4 hinj (i := 3) (j := 0) (by decide)
  have h31 : qHalf ≠ p₂ := ne_of_inj4 hinj (i := 3) (j := 1) (by decide)
  have h32 : qHalf ≠ q₀ := ne_of_inj4 hinj (i := 3) (j := 2) (by decide)
  refine ⟨fun _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_⟩
  · change subst4 _ _ _ _ _ _ _ _ p₁ = _; simp only [subst4, ↓reduceIte]
  · change subst4 _ _ _ _ _ _ _ _ p₂ = _; simp only [subst4, h10, ↓reduceIte]
  · change subst4 _ _ _ _ _ _ _ _ q₀ = _; simp only [subst4, h20, h21, ↓reduceIte]
  · change subst4 _ _ _ _ _ _ _ _ qHalf = _; simp only [subst4, h30, h31, h32, ↓reduceIte]

private theorem eightSet_finite {α : Type*} (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : α) :
    ({x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈} : Set α).Finite :=
  (((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert
    _).insert _

private theorem fire_1_1 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S T : Set (L.Term P)} (hnot : ¬ SetSetProvableIn R S T (S \ T))
    {a b a' b' : L.Term P} (hr : ⟨{a}, {b}⟩ ∈ R.schemas) (σ : P → L.Term P)
    (heq : a.subst σ = a' ∧ b.subst σ = b') (ha : a' ∈ T) (hb : b' ∈ S) : b' ∈ T := by
  obtain ⟨_, rfl, hT⟩ := mem_or_notMem_of_rule hnot hr σ
    (by rintro _ ⟨_, rfl, rfl⟩; dsimp only; rwa [heq.1])
    (by rintro _ ⟨_, rfl, rfl⟩; dsimp only; rwa [heq.2])
  rwa [heq.2] at hT

private theorem fire_2_1 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S T : Set (L.Term P)} (hnot : ¬ SetSetProvableIn R S T (S \ T))
    {a₁ a₂ b a₁' a₂' b' : L.Term P} (hr : ⟨{a₁, a₂}, {b}⟩ ∈ R.schemas) (σ : P → L.Term P)
    (heq : a₁.subst σ = a₁' ∧ a₂.subst σ = a₂' ∧ b.subst σ = b')
    (ha₁ : a₁' ∈ T) (ha₂ : a₂' ∈ T) (hb : b' ∈ S) : b' ∈ T := by
  obtain ⟨_, rfl, hT⟩ := mem_or_notMem_of_rule hnot hr σ
    (by rintro _ ⟨_, rfl | rfl, rfl⟩ <;> dsimp only; exacts [heq.1.symm ▸ ha₁, heq.2.1.symm ▸ ha₂])
    (by rintro _ ⟨_, rfl, rfl⟩; dsimp only; rwa [heq.2.2])
  rwa [heq.2.2] at hT

private theorem fire_1_2 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S T : Set (L.Term P)} (hnot : ¬ SetSetProvableIn R S T (S \ T))
    {a b₁ b₂ a' b₁' b₂' : L.Term P} (hr : ⟨{a}, {b₁, b₂}⟩ ∈ R.schemas) (σ : P → L.Term P)
    (heq : a.subst σ = a' ∧ b₁.subst σ = b₁' ∧ b₂.subst σ = b₂')
    (ha : a' ∈ T) (hb₁ : b₁' ∈ S) (hb₂ : b₂' ∈ S) : b₁' ∈ T ∨ b₂' ∈ T := by
  obtain ⟨_, rfl | rfl, hT⟩ := mem_or_notMem_of_rule hnot hr σ
    (by rintro _ ⟨_, rfl, rfl⟩; dsimp only; rwa [heq.1])
    (by rintro _ ⟨_, rfl | rfl, rfl⟩ <;> dsimp only
        exacts [heq.2.1.symm ▸ hb₁, heq.2.2.symm ▸ hb₂])
  exacts [Or.inl (heq.2.1 ▸ hT), Or.inr (heq.2.2 ▸ hT)]

private theorem fire_2_2 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S T : Set (L.Term P)} (hnot : ¬ SetSetProvableIn R S T (S \ T))
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : L.Term P} (hr : ⟨{a₁, a₂}, {b₁, b₂}⟩ ∈ R.schemas)
    (σ : P → L.Term P) (heq : a₁.subst σ = a₁' ∧ a₂.subst σ = a₂' ∧ b₁.subst σ = b₁' ∧
      b₂.subst σ = b₂') (ha₁ : a₁' ∈ T) (ha₂ : a₂' ∈ T) (hb₁ : b₁' ∈ S) (hb₂ : b₂' ∈ S) :
    b₁' ∈ T ∨ b₂' ∈ T := by
  obtain ⟨_, rfl | rfl, hT⟩ := mem_or_notMem_of_rule hnot hr σ
    (by rintro _ ⟨_, rfl | rfl, rfl⟩ <;> dsimp only; exacts [heq.1.symm ▸ ha₁, heq.2.1.symm ▸ ha₂])
    (by rintro _ ⟨_, rfl | rfl, rfl⟩ <;> dsimp only
        exacts [heq.2.2.1.symm ▸ hb₁, heq.2.2.2.symm ▸ hb₂])
  exacts [Or.inl (heq.2.2.1 ▸ hT), Or.inr (heq.2.2.2 ▸ hT)]

private theorem fire_1_3 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S T : Set (L.Term P)} (hnot : ¬ SetSetProvableIn R S T (S \ T))
    {a b₁ b₂ b₃ a' b₁' b₂' b₃' : L.Term P} (hr : ⟨{a}, {b₁, b₂, b₃}⟩ ∈ R.schemas)
    (σ : P → L.Term P)
    (heq : a.subst σ = a' ∧ b₁.subst σ = b₁' ∧ b₂.subst σ = b₂' ∧ b₃.subst σ = b₃')
    (ha : a' ∈ T) (hb₁ : b₁' ∈ S) (hb₂ : b₂' ∈ S) (hb₃ : b₃' ∈ S) :
    b₁' ∈ T ∨ b₂' ∈ T ∨ b₃' ∈ T := by
  obtain ⟨_, rfl | rfl | rfl, hT⟩ := mem_or_notMem_of_rule hnot hr σ
    (by rintro _ ⟨_, rfl, rfl⟩; dsimp only; rwa [heq.1])
    (by rintro _ ⟨_, rfl | rfl | rfl, rfl⟩ <;> dsimp only
        exacts [heq.2.1.symm ▸ hb₁, heq.2.2.1.symm ▸ hb₂, heq.2.2.2.symm ▸ hb₃])
  exacts [Or.inl (heq.2.1 ▸ hT), Or.inr (Or.inl (heq.2.2.1 ▸ hT)),
    Or.inr (Or.inr (heq.2.2.2 ▸ hT))]

private theorem fire_0_3 {L : Language.{u, v}} {P : Type*} {R : SetSetCalculus L P}
    {S T : Set (L.Term P)} (hnot : ¬ SetSetProvableIn R S T (S \ T))
    {b₁ b₂ b₃ b₁' b₂' b₃' : L.Term P} (hr : ⟨∅, {b₁, b₂, b₃}⟩ ∈ R.schemas) (σ : P → L.Term P)
    (heq : b₁.subst σ = b₁' ∧ b₂.subst σ = b₂' ∧ b₃.subst σ = b₃')
    (hb₁ : b₁' ∈ S) (hb₂ : b₂' ∈ S) (hb₃ : b₃' ∈ S) : b₁' ∈ T ∨ b₂' ∈ T ∨ b₃' ∈ T := by
  obtain ⟨_, rfl | rfl | rfl, hT⟩ := mem_or_notMem_of_rule hnot hr σ
    (by rintro _ ⟨_, h, _⟩; cases h)
    (by rintro _ ⟨_, rfl | rfl | rfl, rfl⟩ <;> dsimp only
        exacts [heq.1.symm ▸ hb₁, heq.2.1.symm ▸ hb₂, heq.2.2.symm ▸ hb₃])
  exacts [Or.inl (heq.1 ▸ hT), Or.inr (Or.inl (heq.2.1 ▸ hT)), Or.inr (Or.inr (heq.2.2 ▸ hT))]

private abbrev impTerm {tag : ThreeValLogicTag} (hs : hasBinarySym tag .imp = true) {α : Type*}
    (t₁ t₂ : (logicLanguage tag).Term α) : (logicLanguage tag).Term α :=
  mkBinaryTerm (tag := tag) .imp hs t₁ t₂

@[elab_as_elim]
private theorem impFragTerm_ind {tag : ThreeValLogicTag}
    (huni : ∀ s, hasUnarySym tag s = false)
    (hbin : ∀ s, hasBinarySym tag s = true → s = .imp)
    (hs : hasBinarySym tag .imp = true) {α : Type*}
    {motive : (logicLanguage tag).Term α → Prop}
    (hvar : ∀ x, motive (Term.var x))
    (himp : ∀ φ ψ, motive φ → motive ψ → motive (impTerm hs φ ψ))
    (χ : (logicLanguage tag).Term α) : motive χ := by
  induction χ with
  | var x => exact hvar x
  | @func n f ts ih =>
    match n, f with
    | 0, e => nomatch e
    | 1, ⟨s, hs'⟩ => rw [huni s] at hs'; cases hs'
    | 2, ⟨s, hs'⟩ =>
      obtain rfl := hbin s hs'
      have heq : Term.func (L := logicLanguage tag) (l := 2) ⟨.imp, hs'⟩ ts =
          impTerm hs (ts 0) (ts 1) :=
        congrArg (Term.func (L := logicLanguage tag) (l := 2) ⟨.imp, hs⟩)
          (funext fun i ↦ by fin_cases i <;> rfl)
      exact heq ▸ himp (ts 0) (ts 1) (ih 0) (ih 1)
    | _ + 3, e => nomatch e

private theorem mem_subtermClosure_of_impTerm {tag : ThreeValLogicTag}
    (hs : hasBinarySym tag .imp = true) {α : Type*}
    {Ω : Set ((logicLanguage tag).Term α)} {φ ψ : (logicLanguage tag).Term α}
    (h : impTerm hs φ ψ ∈ Term.setSubtermClosure Ω) :
    φ ∈ Term.setSubtermClosure Ω ∧ ψ ∈ Term.setSubtermClosure Ω :=
  ⟨Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff (L := logicLanguage tag) _ _ _).mpr
      (Or.inr ⟨0, Term.isSubterm_refl φ⟩)) h,
   Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff (L := logicLanguage tag) _ _ _).mpr
      (Or.inr ⟨1, Term.isSubterm_refl ψ⟩)) h⟩

private theorem impFrag_provableIn_of_setSetRel {tag : ThreeValLogicTag}
    (hD : logicDesignated tag = desOne) (huni : ∀ s, hasUnarySym tag s = false)
    (hbin : ∀ s, hasBinarySym tag s = true → s = .imp) (hs : hasBinarySym tag .imp = true)
    (htab : ∀ x y : Fin 3, (x, y) ≠ (1, 0) → evalBinarySym tag .imp x y = lukImp x y)
    {P : Type*} {p₁ p₂ q₀ qHalf : P} (hinj : Function.Injective ![p₁, p₂, q₀, qHalf])
    {R : SetSetCalculus (logicLanguage tag) P} (hfin : R.IsFinitary)
    (hr1 : ⟨{Term.var p₂}, {impTerm hs (Term.var p₁) (Term.var p₂)}⟩ ∈ R.schemas)
    (hr2 : ⟨{impTerm hs (Term.var p₁) (Term.var p₂), Term.var p₁}, {Term.var p₂}⟩ ∈ R.schemas)
    (hr3 : ⟨{impTerm hs (impTerm hs (Term.var p₁) (Term.var p₂)) (Term.var q₀)},
      {impTerm hs (Term.var p₂) (Term.var q₀)}⟩ ∈ R.schemas)
    (hr4 : ⟨{impTerm hs (Term.var p₂) (Term.var q₀), Term.var p₁},
      {impTerm hs (impTerm hs (Term.var p₁) (Term.var p₂)) (Term.var q₀)}⟩ ∈ R.schemas)
    (hr5 : ⟨{impTerm hs (Term.var p₁) (Term.var p₂), impTerm hs (Term.var p₂) (Term.var q₀)},
      {impTerm hs (Term.var p₁) (Term.var q₀)}⟩ ∈ R.schemas)
    (hr7 : ⟨{impTerm hs (Term.var p₁) (Term.var q₀)},
      {impTerm hs (Term.var p₁) (Term.var p₂), impTerm hs (Term.var qHalf) (Term.var q₀),
       Term.var qHalf}⟩ ∈ R.schemas)
    (hr8 : ⟨∅, {impTerm hs (Term.var p₁) (Term.var p₂), impTerm hs (Term.var p₂) (Term.var q₀),
      Term.var p₁}⟩ ∈ R.schemas)
    (hr6 : ∀ {S T : Set ((logicLanguage tag).Term P)}, ¬ SetSetProvableIn R S T (S \ T) →
      ∀ {φ ψ ψb : (logicLanguage tag).Term P},
        impTerm hs (impTerm hs φ ψ) ψb ∈ S → impTerm hs φ ψb ∈ S → φ ∈ S → φ ∉ T →
        impTerm hs φ ψb ∉ T → impTerm hs ψ ψb ∈ T →
        (evalBinarySym tag .imp 1 0 = 1 ∧ impTerm hs (impTerm hs φ ψ) ψb ∉ T) ∨
          (evalBinarySym tag .imp 1 0 = 0 ∧ impTerm hs (impTerm hs φ ψ) ψb ∈ T))
    {Φ Ψ : Set ((logicLanguage tag).Term P)} (hM : (logicMatrix tag).setSetRel P Φ Ψ) :
    SetSetProvableIn R
      (Term.binSepSubtermClosure (impTerm hs (Term.var 0) (Term.var 1)) (Φ ∪ Ψ)) Φ Ψ := by
  classical
  let binC : (logicLanguage tag).Term (Fin 2) := impTerm hs (Term.var 0) (Term.var 1)
  let Sub := Term.setSubtermClosure (Φ ∪ Ψ)
  let S := Term.binSepSubtermClosure binC (Φ ∪ Ψ)
  have hSubS : Sub ⊆ S := Term.setSubtermClosure_subset_binSepSubtermClosure binC (Φ ∪ Ψ)
  have happlyBin : ∀ α β : (logicLanguage tag).Term P, binC.applyBin α β = impTerm hs α β :=
    fun α β ↦ by rw [Term.applyBin_def, subst_mkBinaryTerm]; rfl
  have hbinS : ∀ {α β}, α ∈ Sub → β ∈ Sub → impTerm hs α β ∈ S := fun hα hβ ↦
    Or.inr ⟨_, hα, _, hβ, (happlyBin _ _).symm⟩
  have hΦSub : Φ ⊆ Sub := Set.subset_union_left.trans (Term.subset_setSubtermClosure (Φ ∪ Ψ))
  have hΨSub : Ψ ⊆ Sub := Set.subset_union_right.trans (Term.subset_setSubtermClosure (Φ ∪ Ψ))
  by_contra hnot
  obtain ⟨T, _, hΦT, hΨF, hnotTF⟩ := exists_bounded_partition_of_not_provableIn hfin
    (hΦSub.trans hSubS) (hΨSub.trans hSubS) hnot
  obtain ⟨hsub1, hsub2, hsub0, hsubH⟩ := subst4_vars (L := logicLanguage tag) hinj
  have use_r1 : ∀ {φ ψ}, ψ ∈ T → impTerm hs φ ψ ∈ S → impTerm hs φ ψ ∈ T :=
    fun {φ ψ} hψT hS ↦ fire_1_1 hnotTF hr1 (subst4 p₁ p₂ q₀ qHalf φ ψ φ φ)
      (by simp only [subst_mkBinaryTerm, hsub1, hsub2, and_self]) hψT hS
  have use_r2 : ∀ {φ ψ}, impTerm hs φ ψ ∈ T → φ ∈ T → ψ ∈ S → ψ ∈ T :=
    fun {φ ψ} hχT hφT hψS ↦ fire_2_1 hnotTF hr2 (subst4 p₁ p₂ q₀ qHalf φ ψ φ φ)
      (by simp only [subst_mkBinaryTerm, hsub1, hsub2, and_self]) hχT hφT hψS
  suffices hex : ∃ valFmla : (logicLanguage tag).Term P → Fin 3,
      (∀ χ, valFmla χ = 2 ↔ χ ∈ T) ∧
      ∀ χ ∈ Sub, χ.realize (fun x ↦ valFmla (Term.var x)) = valFmla χ by
    obtain ⟨valFmla, hdes, hreal⟩ := hex
    rw [LogicalMatrix.setSetRel_iff, logicMatrix_designated, hD] at hM
    obtain ⟨δ, hδΨ, hδD⟩ := hM (fun x ↦ valFmla (Term.var x)) fun γ hγ ↦ by
      rw [hreal γ (hΦSub hγ), mem_desOne_iff, valOne_eq]; exact (hdes γ).mpr (hΦT hγ)
    rw [hreal δ (hΨSub hδΨ), mem_desOne_iff, valOne_eq, hdes δ] at hδD
    exact (hΨF hδΨ).2 hδD
  by_cases ha : ∀ α ∈ Sub, α ∉ T → ∀ β ∈ Sub, β ∉ T → impTerm hs α β ∈ T
  · let val₁ : (logicLanguage tag).Term P → Fin 3 := fun χ ↦ if χ ∈ T then 2 else 0
    refine ⟨val₁, fun χ ↦ by dsimp only [val₁]; split_ifs with h <;> simp [h], fun χ ↦ ?_⟩
    induction χ using impFragTerm_ind huni hbin hs with
    | hvar _ => intro _; rfl
    | himp φ ψ ihφ ihψ =>
      intro hχ; obtain ⟨hφ, hψ⟩ := mem_subtermClosure_of_impTerm hs hχ
      rw [realize_mkBinaryTerm, ihφ hφ, ihψ hψ,
        htab _ _ (by dsimp only [val₁]; split_ifs <;> decide)]
      by_cases hφT : φ ∈ T <;> by_cases hψT : ψ ∈ T
      · simp only [val₁, hφT, hψT, use_r1 hψT (hSubS hχ), ↓reduceIte]; decide
      · have hnT : impTerm hs φ ψ ∉ T := fun hT ↦ hψT (use_r2 hT hφT (hSubS hψ))
        simp only [val₁, hφT, hψT, hnT, ↓reduceIte]; decide
      · simp only [val₁, hφT, hψT, use_r1 hψT (hSubS hχ), ↓reduceIte]; decide
      · simp only [val₁, hφT, hψT, ha φ hφ hφT ψ hψ hψT, ↓reduceIte]; decide
  · push Not at ha
    obtain ⟨φu, hφuSub, hφuT, ψb, hψbSub, _, hφuψbT⟩ := ha
    let val₂ : (logicLanguage tag).Term P → Fin 3 :=
      fun χ ↦ if χ ∈ T then 2 else if impTerm hs χ ψb ∈ T then 0 else 1
    refine ⟨val₂, fun χ ↦ by dsimp only [val₂]; split_ifs with h₁ _ <;> simp [h₁], fun χ ↦ ?_⟩
    induction χ using impFragTerm_ind huni hbin hs with
    | hvar _ => intro _; rfl
    | himp φ ψ ihφ ihψ =>
      intro hχ; obtain ⟨hφ, hψ⟩ := mem_subtermClosure_of_impTerm hs hχ
      let σ := subst4 p₁ p₂ q₀ qHalf φ ψ ψb φu
      rw [realize_mkBinaryTerm, ihφ hφ, ihψ hψ]
      by_cases hψT : ψ ∈ T
      · have hvψ : val₂ ψ = 2 := by simp only [val₂, hψT, ↓reduceIte]
        have hvχ : val₂ (impTerm hs φ ψ) = 2 := by
          simp only [val₂, use_r1 hψT (hSubS hχ), ↓reduceIte]
        rw [hvψ, hvχ, htab _ _ (fun h ↦ by injection h with _ h2; revert h2; decide)]
        generalize val₂ φ = x; fin_cases x <;> decide
      · by_cases hφT : φ ∈ T
        · have hχnT : impTerm hs φ ψ ∉ T := fun hT ↦ hψT (use_r2 hT hφT (hSubS hψ))
          by_cases hψb' : impTerm hs ψ ψb ∈ T
          · have hχb := fire_2_1 hnotTF hr4 σ
              (by simp only [σ, subst_mkBinaryTerm, hsub1, hsub2, hsub0, and_self])
              hψb' hφT (hbinS hχ hψbSub)
            rw [htab _ _ (by simp [val₂, hφT])]
            simp only [val₂, hφT, hψT, hψb', hχnT, hχb, ↓reduceIte]; decide
          · have hχnb : impTerm hs (impTerm hs φ ψ) ψb ∉ T := fun hχb ↦
              hψb' (fire_1_1 hnotTF hr3 σ
                (by simp only [σ, subst_mkBinaryTerm, hsub1, hsub2, hsub0, and_self])
                hχb (hbinS hψ hψbSub))
            rw [htab _ _ (by simp [val₂, hφT])]
            simp only [val₂, hφT, hψT, hψb', hχnT, hχnb, ↓reduceIte]; decide
        · by_cases hφb' : impTerm hs φ ψb ∈ T
          · have hχT : impTerm hs φ ψ ∈ T := by
              rcases fire_1_3 hnotTF hr7 σ
                (by simp only [σ, subst_mkBinaryTerm, hsub1, hsub2, hsub0, hsubH, and_self])
                hφb' (hSubS hχ) (hbinS hφuSub hψbSub) (hSubS hφuSub) with h | h | h
              exacts [h, False.elim (hφuψbT h), False.elim (hφuT h)]
            have hvφ : val₂ φ = 0 := by simp only [val₂, hφT, hφb', ↓reduceIte]
            have hvχ : val₂ (impTerm hs φ ψ) = 2 := by simp only [val₂, hχT, ↓reduceIte]
            rw [hvφ, hvχ, htab _ _ (fun h ↦ by injection h with h0; revert h0; decide)]
            generalize val₂ ψ = y; fin_cases y <;> decide
          · by_cases hψb' : impTerm hs ψ ψb ∈ T
            · have hχnT : impTerm hs φ ψ ∉ T := fun hT ↦ hφb' (fire_2_1 hnotTF hr5 σ
                (by simp only [σ, subst_mkBinaryTerm, hsub1, hsub2, hsub0, and_self])
                hT hψb' (hbinS hφ hψbSub))
              rcases hr6 hnotTF (hbinS hχ hψbSub) (hbinS hφ hψbSub) (hSubS hφ)
                hφT hφb' hψb' with ⟨heval, hχnb⟩ | ⟨heval, hχb⟩ <;>
                simp only [val₂, *, ↓reduceIte]
            · have hχT : impTerm hs φ ψ ∈ T := by
                rcases fire_0_3 hnotTF hr8 σ
                  (by simp only [σ, subst_mkBinaryTerm, hsub1, hsub2, hsub0, and_self])
                  (hSubS hχ) (hbinS hψ hψbSub) (hSubS hφ) with h | h | h
                exacts [h, False.elim (hψb' h), False.elim (hφT h)]
              rw [htab _ _ (by simp [val₂, hψT, hψb'])]
              simp only [val₂, hφT, hφb', hψT, hψb', hχT, ↓reduceIte]; decide

private theorem impFrag_complete_and_analytic_of_provableIn {L : Language.{u, v}}
    {A : Type*} [L.Structure A] [Nonempty A] {P : Type*} {p₁ p₂ : P} (hp₁₂ : p₁ ≠ p₂)
    {R : SetSetCalculus L P} {M : LogicalMatrix L A} {C : L.Term (Fin 2)}
    (hsound : R.SoundForMatrix M)
    (hbd : ∀ Φ Ψ : Set (L.Term P), M.setSetRel P Φ Ψ →
      SetSetProvableIn R (Term.binSepSubtermClosure C (Φ ∪ Ψ)) Φ Ψ) :
    R.CompleteForMatrix M ∧ R.AdequateForMatrix M ∧
      R.IsGenThetaAnalytic {C.applyBin (Term.var p₁) (Term.var p₂)} ∧
      ∀ Φ Ψ : Set (L.Term P), M.setSetRel P Φ Ψ →
        SetSetProvableIn R (Term.binSepSubtermClosure C (Φ ∪ Ψ)) Φ Ψ := by
  have hcomp : R.CompleteForMatrix M := by
    rw [SetSetCalculus.completeForMatrix_iff]; intro Φ Ψ hM
    rw [setSetProvable_iff, ← setSetProvableIn_iff]
    exact (hbd Φ Ψ hM).weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl
  refine ⟨hcomp, (SetSetCalculus.adequateForMatrix_iff_sound_and_complete _ _).mpr ⟨hsound, hcomp⟩,
    ?_, hbd⟩
  rw [SetSetCalculus.isGenThetaAnalytic_iff]; intro Φ Ψ hprov
  exact (hbd Φ Ψ (SetSetCalculus.sound hsound hprov)).weaken
    (Term.binSepSubtermClosure_subset_genSepSubtermClosure C hp₁₂ (Φ ∪ Ψ))
    Set.Subset.rfl Set.Subset.rfl

end ImpFragShared

/-! ### Section 5.2.2: Implicative Fragment of Łukasiewicz's Logic -/

section LukImpFragment

/-- Implication formula constructor `t₁ → t₂` in `logicLanguage .lukImpFrag`. -/
@[expose] def lukImpFragT {α : Type*}
    (t₁ t₂ : (logicLanguage .lukImpFrag).Term α) : (logicLanguage .lukImpFrag).Term α :=
  mkBinaryTerm (tag := .lukImpFrag) .imp (by decide) t₁ t₂

/-- Definitional unfolding of `lukImpFragT`. -/
theorem lukImpFragT_def {α : Type*} (t₁ t₂ : (logicLanguage .lukImpFrag).Term α) :
    lukImpFragT t₁ t₂ = mkBinaryTerm (tag := .lukImpFrag) .imp (by decide) t₁ t₂ := rfl

/-- Realization of `lukImpFragT t₁ t₂` evaluates via `lukImp`. -/
@[simp, grind =]
theorem realize_lukImpFragT {α : Type*} (t₁ t₂ : (logicLanguage .lukImpFrag).Term α)
    (v : α → Fin 3) :
    (lukImpFragT t₁ t₂).realize v = lukImp (t₁.realize v) (t₂.realize v) := rfl

/-- Substitution distributes through `lukImpFragT`. -/
@[simp, grind =]
theorem subst_lukImpFragT {α β : Type*} (t₁ t₂ : (logicLanguage .lukImpFrag).Term α)
    (σ : α → (logicLanguage .lukImpFrag).Term β) :
    (lukImpFragT t₁ t₂).subst σ = lukImpFragT (t₁.subst σ) (t₂.subst σ) :=
  subst_mkBinaryTerm .imp (by decide) t₁ t₂ σ

/-- Binary analyticity schema `x₀ → x₁` in `logicLanguage .lukImpFrag`. -/
@[expose] def lukImpBinSchema : (logicLanguage .lukImpFrag).Term (Fin 2) :=
  lukImpFragT (Term.var 0) (Term.var 1)

/-- Definitional unfolding of `lukImpBinSchema`. -/
theorem lukImpBinSchema_def : lukImpBinSchema = lukImpFragT (Term.var 0) (Term.var 1) := rfl

/-- Instantiating `lukImpBinSchema` at `(φ, ψ)` yields `lukImpFragT φ ψ`. -/
@[simp, grind =]
theorem applyBin_lukImpBinSchema {α : Type*} (φ ψ : (logicLanguage .lukImpFrag).Term α) :
    lukImpBinSchema.applyBin φ ψ = lukImpFragT φ ψ := by
  rw [lukImpBinSchema_def, Term.applyBin_def, subst_lukImpFragT]; rfl

/-- Multiple-conclusion calculus $\mathsf{R}^{\to}_{\mathbf{\L_3}}$ for the implicative fragment of
Łukasiewicz's logic, consisting of $r^{1,\to}_{\mathbf{\L_3}}$ through $r^{8,\to}_{\mathbf{\L_3}}$.
-/
@[expose] def lukImpFragCalculus {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    SetSetCalculus (logicLanguage .lukImpFrag) P where
  schemas :=
    let vp₁ := Term.var p₁; let vp₂ := Term.var p₂
    let vq₀ := Term.var q₀; let vqH := Term.var qHalf
    { ⟨{vp₂}, {lukImpFragT vp₁ vp₂}⟩, ⟨{lukImpFragT vp₁ vp₂, vp₁}, {vp₂}⟩,
      ⟨{lukImpFragT (lukImpFragT vp₁ vp₂) vq₀}, {lukImpFragT vp₂ vq₀}⟩,
      ⟨{lukImpFragT vp₂ vq₀, vp₁}, {lukImpFragT (lukImpFragT vp₁ vp₂) vq₀}⟩,
      ⟨{lukImpFragT vp₁ vp₂, lukImpFragT vp₂ vq₀}, {lukImpFragT vp₁ vq₀}⟩,
      ⟨{lukImpFragT (lukImpFragT vp₁ vp₂) vq₀, lukImpFragT vp₂ vq₀}, {lukImpFragT vp₁ vq₀, vp₁}⟩,
      ⟨{lukImpFragT vp₁ vq₀}, {lukImpFragT vp₁ vp₂, lukImpFragT vqH vq₀, vqH}⟩,
      ⟨∅, {lukImpFragT vp₁ vp₂, lukImpFragT vp₂ vq₀, vp₁}⟩ }

/-- Explicit rule-schema set of `lukImpFragCalculus`. -/
theorem schemas_lukImpFragCalculus {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    (lukImpFragCalculus p₁ p₂ q₀ qHalf).schemas =
      let vp₁ := Term.var p₁; let vp₂ := Term.var p₂
      let vq₀ := Term.var q₀; let vqH := Term.var qHalf
      { ⟨{vp₂}, {lukImpFragT vp₁ vp₂}⟩, ⟨{lukImpFragT vp₁ vp₂, vp₁}, {vp₂}⟩,
        ⟨{lukImpFragT (lukImpFragT vp₁ vp₂) vq₀}, {lukImpFragT vp₂ vq₀}⟩,
        ⟨{lukImpFragT vp₂ vq₀, vp₁}, {lukImpFragT (lukImpFragT vp₁ vp₂) vq₀}⟩,
        ⟨{lukImpFragT vp₁ vp₂, lukImpFragT vp₂ vq₀}, {lukImpFragT vp₁ vq₀}⟩,
        ⟨{lukImpFragT (lukImpFragT vp₁ vp₂) vq₀, lukImpFragT vp₂ vq₀}, {lukImpFragT vp₁ vq₀, vp₁}⟩,
        ⟨{lukImpFragT vp₁ vq₀}, {lukImpFragT vp₁ vp₂, lukImpFragT vqH vq₀, vqH}⟩,
        ⟨∅, {lukImpFragT vp₁ vp₂, lukImpFragT vp₂ vq₀, vp₁}⟩ } := rfl

/-- The calculus $\mathsf{R}^{\to}_{\mathbf{\L_3}}$ has finitely many rule schemas. -/
theorem lukImpFragCalculus_finite {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    (lukImpFragCalculus p₁ p₂ q₀ qHalf).schemas.Finite := eightSet_finite _ _ _ _ _ _ _ _

/-- Every rule schema in $\mathsf{R}^{\to}_{\mathbf{\L_3}}$ is finitary. -/
theorem lukImpFragCalculus_isFinitary {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    (lukImpFragCalculus p₁ p₂ q₀ qHalf).IsFinitary := by
  rw [SetSetCalculus.isFinitary_iff]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by simp, by simp⟩

/-- Soundness of $\mathsf{R}^{\to}_{\mathbf{\L_3}}$ for the three-valued implicative Łukasiewicz
matrix $\mathbb{M}_{\mathbf{\L_3}}^{\to}$. -/
theorem lukImpFragCalculus_soundForMatrix {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    (lukImpFragCalculus p₁ p₂ q₀ qHalf).SoundForMatrix (logicMatrix .lukImpFrag) := by
  rw [SetSetCalculus.soundForMatrix_iff]; intro r hr
  rw [LogicalMatrix.setSetRel_iff, logicMatrix_designated, logicDesignated_lukImpFrag]; intro v
  generalize hx : v p₁ = x, hy : v p₂ = y, hz : v q₀ = z, hu : v qHalf = u
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, exists_eq_or_imp,
      exists_eq_left, Term.realize_var, realize_lukImpFragT, mem_desOne_iff, valOne_eq,
      hx, hy, hz, hu]
  case inr.inr.inr.inr.inr.inr.inl =>
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases u <;> decide
  all_goals fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Bounded $\{p_1 \to p_2\}$-analytic completeness of $\mathsf{R}^{\to}_{\mathbf{\L_3}}$ for
$\mathbb{M}_{\mathbf{\L_3}}^{\to}$: every semantic consecution
$\Phi \rhd_{\mathbb{M}_{\mathbf{\L_3}}^{\to}} \Psi$ admits a derivation bounded inside
`Term.binSepSubtermClosure lukImpBinSchema (Φ ∪ Ψ)`. -/
theorem lukImpFragCalculus_provableIn_of_setSetRel {P : Type*} {p₁ p₂ q₀ qHalf : P}
    (hinj : Function.Injective ![p₁, p₂, q₀, qHalf])
    {Φ Ψ : Set ((logicLanguage .lukImpFrag).Term P)}
    (hM : (logicMatrix .lukImpFrag).setSetRel P Φ Ψ) :
    SetSetProvableIn (lukImpFragCalculus p₁ p₂ q₀ qHalf)
      (Term.binSepSubtermClosure lukImpBinSchema (Φ ∪ Ψ)) Φ Ψ := by
  obtain ⟨hsub1, hsub2, hsub0, _⟩ := subst4_vars (L := logicLanguage .lukImpFrag) hinj
  refine impFrag_provableIn_of_setSetRel (tag := .lukImpFrag)
    logicDesignated_lukImpFrag (fun s ↦ by cases s <;> rfl)
    (fun s hs ↦ by cases s <;> first | rfl | cases hs) (by decide) (fun _ _ _ ↦ rfl) hinj
    (lukImpFragCalculus_isFinitary p₁ p₂ q₀ qHalf)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    (fun {S T} hnotTF {φ ψ ψb} _ hφbS hφS hφT hφb' hψb' ↦ Or.inl ⟨rfl, fun hχb ↦ ?_⟩) hM
  exact (fire_2_2 hnotTF (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (subst4 p₁ p₂ q₀ qHalf φ ψ ψb φ)
    (by simp only [subst_lukImpFragT, hsub1, hsub2, hsub0]; exact ⟨rfl, rfl, rfl, trivial⟩)
    hχb hψb' hφbS hφS).elim hφb' hφT

/-- Completeness, adequacy, and $\{p_1 \to p_2\}$-analyticity of
$\mathsf{R}^{\to}_{\mathbf{\L_3}}$ for the three-valued implicative Łukasiewicz matrix
$\mathbb{M}_{\mathbf{\L_3}}^{\to}$. -/
theorem lukImpFragCalculus_complete_and_analytic {P : Type*} {p₁ p₂ q₀ qHalf : P}
    (hinj : Function.Injective ![p₁, p₂, q₀, qHalf]) :
    (lukImpFragCalculus p₁ p₂ q₀ qHalf).CompleteForMatrix (logicMatrix .lukImpFrag) ∧
      (lukImpFragCalculus p₁ p₂ q₀ qHalf).AdequateForMatrix (logicMatrix .lukImpFrag) ∧
      (lukImpFragCalculus p₁ p₂ q₀ qHalf).IsGenThetaAnalytic
        {lukImpFragT (Term.var p₁) (Term.var p₂)} ∧
      ∀ Φ Ψ : Set ((logicLanguage .lukImpFrag).Term P),
        (logicMatrix .lukImpFrag).setSetRel P Φ Ψ →
        SetSetProvableIn (lukImpFragCalculus p₁ p₂ q₀ qHalf)
          (Term.binSepSubtermClosure lukImpBinSchema (Φ ∪ Ψ)) Φ Ψ := by
  have hp₁₂ : p₁ ≠ p₂ := ne_of_inj4 hinj (i := 0) (j := 1) (by decide)
  simpa only [applyBin_lukImpBinSchema] using
    impFrag_complete_and_analytic_of_provableIn hp₁₂
      (lukImpFragCalculus_soundForMatrix p₁ p₂ q₀ qHalf)
      (fun _ _ hM ↦ lukImpFragCalculus_provableIn_of_setSetRel hinj hM)

/-- Canonical instantiation of $\mathsf{R}^{\to}_{\mathbf{\L_3}}$ over any infinite propositional
variable alphabet `P`. -/
theorem lukImpFragCalculus_infinite_complete_and_analytic (P : Type*) [Infinite P] :
    let e := Infinite.natEmbedding P
    (lukImpFragCalculus (e 0) (e 1) (e 2) (e 3)).AdequateForMatrix (logicMatrix .lukImpFrag) ∧
      (lukImpFragCalculus (e 0) (e 1) (e 2) (e 3)).IsGenThetaAnalytic
        {lukImpFragT (Term.var (e 0)) (Term.var (e 1))} := by
  intro e; have h := lukImpFragCalculus_complete_and_analytic (inj4_natEmbedding P)
  exact ⟨h.2.1, h.2.2.1⟩

end LukImpFragment

/-! ### Section 5.2.3: Implicative Fragment of Gödel's Logic -/

section GodelImpFragment

/-- Implication formula constructor `t₁ → t₂` in `logicLanguage .godelImpFrag`. -/
@[expose] def godelImpFragT {α : Type*}
    (t₁ t₂ : (logicLanguage .godelImpFrag).Term α) : (logicLanguage .godelImpFrag).Term α :=
  mkBinaryTerm (tag := .godelImpFrag) .imp (by decide) t₁ t₂

/-- Definitional unfolding of `godelImpFragT`. -/
theorem godelImpFragT_def {α : Type*} (t₁ t₂ : (logicLanguage .godelImpFrag).Term α) :
    godelImpFragT t₁ t₂ = mkBinaryTerm (tag := .godelImpFrag) .imp (by decide) t₁ t₂ := rfl

/-- Realization of `godelImpFragT t₁ t₂` evaluates via `godelImp`. -/
@[simp, grind =]
theorem realize_godelImpFragT {α : Type*} (t₁ t₂ : (logicLanguage .godelImpFrag).Term α)
    (v : α → Fin 3) :
    (godelImpFragT t₁ t₂).realize v = godelImp (t₁.realize v) (t₂.realize v) := rfl

/-- Substitution distributes through `godelImpFragT`. -/
@[simp, grind =]
theorem subst_godelImpFragT {α β : Type*} (t₁ t₂ : (logicLanguage .godelImpFrag).Term α)
    (σ : α → (logicLanguage .godelImpFrag).Term β) :
    (godelImpFragT t₁ t₂).subst σ = godelImpFragT (t₁.subst σ) (t₂.subst σ) :=
  subst_mkBinaryTerm .imp (by decide) t₁ t₂ σ

/-- Binary analyticity schema `x₀ → x₁` in `logicLanguage .godelImpFrag`. -/
@[expose] def godelImpBinSchema : (logicLanguage .godelImpFrag).Term (Fin 2) :=
  godelImpFragT (Term.var 0) (Term.var 1)

/-- Definitional unfolding of `godelImpBinSchema`. -/
theorem godelImpBinSchema_def : godelImpBinSchema = godelImpFragT (Term.var 0) (Term.var 1) := rfl

/-- Instantiating `godelImpBinSchema` at `(φ, ψ)` yields `godelImpFragT φ ψ`. -/
@[simp, grind =]
theorem applyBin_godelImpBinSchema {α : Type*} (φ ψ : (logicLanguage .godelImpFrag).Term α) :
    godelImpBinSchema.applyBin φ ψ = godelImpFragT φ ψ := by
  rw [godelImpBinSchema_def, Term.applyBin_def, subst_godelImpFragT]; rfl

/-- Multiple-conclusion calculus $\mathsf{R}^{\to}_{\mathbf{G3}}$ for the implicative fragment of
Gödel's logic, replacing $r^{6,\to}_{\mathbf{\L_3}}$ with $r^{6,\to}_{\mathbf{G3}}$. -/
@[expose] def godelImpFragCalculus {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    SetSetCalculus (logicLanguage .godelImpFrag) P where
  schemas :=
    let vp₁ := Term.var p₁; let vp₂ := Term.var p₂
    let vq₀ := Term.var q₀; let vqH := Term.var qHalf
    { ⟨{vp₂}, {godelImpFragT vp₁ vp₂}⟩, ⟨{godelImpFragT vp₁ vp₂, vp₁}, {vp₂}⟩,
      ⟨{godelImpFragT (godelImpFragT vp₁ vp₂) vq₀}, {godelImpFragT vp₂ vq₀}⟩,
      ⟨{godelImpFragT vp₂ vq₀, vp₁}, {godelImpFragT (godelImpFragT vp₁ vp₂) vq₀}⟩,
      ⟨{godelImpFragT vp₁ vp₂, godelImpFragT vp₂ vq₀}, {godelImpFragT vp₁ vq₀}⟩,
      ⟨{godelImpFragT vp₂ vq₀}, {godelImpFragT (godelImpFragT vp₁ vp₂) vq₀, godelImpFragT vp₁ vq₀}⟩,
      ⟨{godelImpFragT vp₁ vq₀}, {godelImpFragT vp₁ vp₂, godelImpFragT vqH vq₀, vqH}⟩,
      ⟨∅, {godelImpFragT vp₁ vp₂, godelImpFragT vp₂ vq₀, vp₁}⟩ }

/-- Explicit rule-schema set of `godelImpFragCalculus`. -/
theorem schemas_godelImpFragCalculus {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    (godelImpFragCalculus p₁ p₂ q₀ qHalf).schemas =
      let vp₁ := Term.var p₁; let vp₂ := Term.var p₂
      let vq₀ := Term.var q₀; let vqH := Term.var qHalf
      { ⟨{vp₂}, {godelImpFragT vp₁ vp₂}⟩, ⟨{godelImpFragT vp₁ vp₂, vp₁}, {vp₂}⟩,
        ⟨{godelImpFragT (godelImpFragT vp₁ vp₂) vq₀}, {godelImpFragT vp₂ vq₀}⟩,
        ⟨{godelImpFragT vp₂ vq₀, vp₁}, {godelImpFragT (godelImpFragT vp₁ vp₂) vq₀}⟩,
        ⟨{godelImpFragT vp₁ vp₂, godelImpFragT vp₂ vq₀}, {godelImpFragT vp₁ vq₀}⟩,
        ⟨{godelImpFragT vp₂ vq₀},
          {godelImpFragT (godelImpFragT vp₁ vp₂) vq₀, godelImpFragT vp₁ vq₀}⟩,
        ⟨{godelImpFragT vp₁ vq₀}, {godelImpFragT vp₁ vp₂, godelImpFragT vqH vq₀, vqH}⟩,
        ⟨∅, {godelImpFragT vp₁ vp₂, godelImpFragT vp₂ vq₀, vp₁}⟩ } := rfl

/-- The calculus $\mathsf{R}^{\to}_{\mathbf{G3}}$ has finitely many rule schemas. -/
theorem godelImpFragCalculus_finite {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    (godelImpFragCalculus p₁ p₂ q₀ qHalf).schemas.Finite :=
  eightSet_finite _ _ _ _ _ _ _ _

/-- Every rule schema in $\mathsf{R}^{\to}_{\mathbf{G3}}$ is finitary. -/
theorem godelImpFragCalculus_isFinitary {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    (godelImpFragCalculus p₁ p₂ q₀ qHalf).IsFinitary := by
  rw [SetSetCalculus.isFinitary_iff]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by simp, by simp⟩

/-- Soundness of $\mathsf{R}^{\to}_{\mathbf{G3}}$ for the three-valued implicative Gödel matrix
$\mathbb{M}_{\mathbf{G3}}^{\to}$. -/
theorem godelImpFragCalculus_soundForMatrix {P : Type*} (p₁ p₂ q₀ qHalf : P) :
    (godelImpFragCalculus p₁ p₂ q₀ qHalf).SoundForMatrix (logicMatrix .godelImpFrag) := by
  rw [SetSetCalculus.soundForMatrix_iff]
  intro r hr
  rw [LogicalMatrix.setSetRel_iff, logicMatrix_designated, logicDesignated_godelImpFrag]
  intro v
  generalize hx : v p₁ = x, hy : v p₂ = y, hz : v q₀ = z, hu : v qHalf = u
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, exists_eq_or_imp,
      exists_eq_left, Term.realize_var, realize_godelImpFragT, mem_desOne_iff, valOne_eq,
      hx, hy, hz, hu]
  case inr.inr.inr.inr.inr.inr.inl =>
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases u <;> decide
  all_goals fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Bounded $\{p_1 \to p_2\}$-analytic completeness of $\mathsf{R}^{\to}_{\mathbf{G3}}$ for
$\mathbb{M}_{\mathbf{G3}}^{\to}$: every semantic consecution
$\Phi \rhd_{\mathbb{M}_{\mathbf{G3}}^{\to}} \Psi$ admits a derivation bounded inside
`Term.binSepSubtermClosure godelImpBinSchema (Φ ∪ Ψ)`. -/
theorem godelImpFragCalculus_provableIn_of_setSetRel {P : Type*} {p₁ p₂ q₀ qHalf : P}
    (hinj : Function.Injective ![p₁, p₂, q₀, qHalf])
    {Φ Ψ : Set ((logicLanguage .godelImpFrag).Term P)}
    (hM : (logicMatrix .godelImpFrag).setSetRel P Φ Ψ) :
    SetSetProvableIn (godelImpFragCalculus p₁ p₂ q₀ qHalf)
      (Term.binSepSubtermClosure godelImpBinSchema (Φ ∪ Ψ)) Φ Ψ := by
  obtain ⟨hsub1, hsub2, hsub0, _⟩ := subst4_vars (L := logicLanguage .godelImpFrag) hinj
  refine impFrag_provableIn_of_setSetRel (tag := .godelImpFrag)
    logicDesignated_godelImpFrag (fun s ↦ by cases s <;> rfl)
    (fun s hs ↦ by cases s <;> first | rfl | cases hs) (by decide)
    (fun x y hne ↦ by fin_cases x <;> fin_cases y <;> first | decide | exact absurd rfl hne) hinj
    (godelImpFragCalculus_isFinitary p₁ p₂ q₀ qHalf)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    (fun {S T} hnotTF {φ ψ ψb} hχbS hφbS _ _ hφb' hψb' ↦ Or.inr ⟨rfl, ?_⟩) hM
  exact (fire_1_2 hnotTF (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (subst4 p₁ p₂ q₀ qHalf φ ψ ψb φ)
    (by simp only [subst_godelImpFragT, hsub1, hsub2, hsub0]; exact ⟨rfl, rfl, rfl⟩)
    hψb' hχbS hφbS).resolve_right hφb'

/-- Completeness, adequacy, and $\{p_1 \to p_2\}$-analyticity of $\mathsf{R}^{\to}_{\mathbf{G3}}$
for the three-valued implicative Gödel matrix $\mathbb{M}_{\mathbf{G3}}^{\to}$. -/
theorem godelImpFragCalculus_complete_and_analytic {P : Type*} {p₁ p₂ q₀ qHalf : P}
    (hinj : Function.Injective ![p₁, p₂, q₀, qHalf]) :
    (godelImpFragCalculus p₁ p₂ q₀ qHalf).CompleteForMatrix (logicMatrix .godelImpFrag) ∧
      (godelImpFragCalculus p₁ p₂ q₀ qHalf).AdequateForMatrix (logicMatrix .godelImpFrag) ∧
      (godelImpFragCalculus p₁ p₂ q₀ qHalf).IsGenThetaAnalytic
        {godelImpFragT (Term.var p₁) (Term.var p₂)} ∧
      ∀ Φ Ψ : Set ((logicLanguage .godelImpFrag).Term P),
        (logicMatrix .godelImpFrag).setSetRel P Φ Ψ →
        SetSetProvableIn (godelImpFragCalculus p₁ p₂ q₀ qHalf)
          (Term.binSepSubtermClosure godelImpBinSchema (Φ ∪ Ψ)) Φ Ψ := by
  have hp₁₂ : p₁ ≠ p₂ := ne_of_inj4 hinj (i := 0) (j := 1) (by decide)
  simpa only [applyBin_godelImpBinSchema] using impFrag_complete_and_analytic_of_provableIn hp₁₂
    (godelImpFragCalculus_soundForMatrix p₁ p₂ q₀ qHalf)
    (fun _ _ hM ↦ godelImpFragCalculus_provableIn_of_setSetRel hinj hM)

/-- Canonical instantiation of $\mathsf{R}^{\to}_{\mathbf{G3}}$ over any infinite propositional
variable alphabet `P`. -/
theorem godelImpFragCalculus_infinite_complete_and_analytic (P : Type*) [Infinite P] :
    let e := Infinite.natEmbedding P
    (godelImpFragCalculus (e 0) (e 1) (e 2) (e 3)).AdequateForMatrix (logicMatrix .godelImpFrag) ∧
      (godelImpFragCalculus (e 0) (e 1) (e 2) (e 3)).IsGenThetaAnalytic
        {godelImpFragT (Term.var (e 0)) (Term.var (e 1))} := by
  intro e; have h := godelImpFragCalculus_complete_and_analytic (inj4_natEmbedding P)
  exact ⟨h.2.1, h.2.2.1⟩

end GodelImpFragment

end Papers.arxiv_2401_03274
