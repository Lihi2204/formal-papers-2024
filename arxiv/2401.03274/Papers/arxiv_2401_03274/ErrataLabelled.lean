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

public import Papers.arxiv_2401_03274.LabelledComparison

/-!
# Counterexamples for Labelled Calculi and Translation Discrepancies (Errata 3–5)

Formalizes compiling genuine-carrier counterexamples for the three discrepancies concerning
three-labelled calculi and proof translation documented in `Papers/arxiv_2401_03274/README.md`
(`## Formalization Notes`, `arXiv:2401.03274v1`), under standard Lean axioms (see `Errata.lean` for
items 1–2):

3. **Output label in `\label{thm:FullMultipleIFFFullLabelledCalcluli}`**
   (`ComparisonBetween3labelledAndMultipleConclusionCalculi.tex`, lines 20–59): instantiating
   with $\nu \neq c_{\mathbf{A}}(\nu_1,\dots,\nu_k)$ satisfies the literal condition
   `{yBar₁, yBar₂, c(νs)} = Set.univ` and yields both $\textsc{Set-Set}$ rules while failing
   membership and validity on the 3-labelled side (`fullMultipleIFF_missing_output_counterexample`).
4. **Non-subformula-closed $\Theta$ in proof translation**
   (`ComparisonBetween3labelledAndMultipleConclusionCalculi.tex`, lines 270–353): when
   $\Theta = \{p, \neg^2 p\}$ omits $\neg p$, a $\Theta$-analytic $\textsc{Set-Set}$ proof exists
   whose translated first-step sequent $x \mid x \mid \neg^2 x$ has no cut-enabled derivation
   bounded by $\mathrm{subf}^\Theta(\{x, x \lor y\})$ in `lukStreamlinedThreeCalculus`
   (`thetaNonSubfClosed_translation_counterexample`).
5. **Missing completeness and validity hypotheses in 3-labelled streamlining preservation**
   (`3LabelledCalculi.tex`, lines 463–470):
   - Without completeness of $G$, a single `(P2)` step from a valid, cut-admissible calculus $G$
     can introduce a rule not derivable in $G$ and break cut-elimination in $G'$
     (`threeLabelledStreamlining_without_completeness_counterexample`).
   - Without rule validity of $G$, a single `(P2)` step from a calculus $G$ that is sound and
     complete for a 3-valued matrix can yield a calculus $G'$ that is unsound for that matrix
     (`threeLabelledStreamlining_without_validity_counterexample`).
-/

public section

universe w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

private theorem subst_var_apply {L : Language.{_, _}} {α β : Type*} (x : α)
    (σ : α → L.Term β) : (Term.var x).subst σ = σ x := rfl

private theorem isClosedFor_subst {L : Language.{_, _}} {P : Type*} {R : SetSetCalculus L P}
    {Ψ Φ₁ Φ₂ : Set (L.Term P)} (h : Φ₁ = Φ₂) (t : RDerivTree R Φ₁) :
    (h ▸ t).IsClosedFor Ψ ↔ t.IsClosedFor Ψ := by
  subst h; rfl

private theorem fmlas_subst {L : Language.{_, _}} {P : Type*} {R : SetSetCalculus L P}
    {Φ₁ Φ₂ : Set (L.Term P)} (h : Φ₁ = Φ₂) (t : RDerivTree R Φ₁) :
    (h ▸ t).fmlas = t.fmlas := by
  subst h; rfl

/-! ### 3. Counterexample in `\label{thm:FullMultipleIFFFullLabelledCalcluli}` -/

section ErratumTheoremOne

/-- On `logicMatrix .lukasiewicz` (`D = desOne = {2}`) with unary negation at `0` (`¬_Ł3(0) = 2`),
taking `ν = 0`, `yBar₁ = 0`, `yBar₂ = 1` satisfies the literal condition
`{yBar₁, yBar₂, c_A(νs)} = Set.univ` and puts both `ndMonadicOpRule`s in `ndMonadicCalculus`,
while `baazLogicalRule ... c νs ν` is neither in `baazCalculus` nor valid. -/
theorem fullMultipleIFF_missing_output_counterexample :
    let M := logicMatrix .lukasiewicz
    let sep := lukNegT (Term.var ())
    let emb := Infinite.natEmbedding ℕ
    let c : (logicLanguage .lukasiewicz).Functions 1 := ⟨.neg, by decide⟩
    let νs : Fin 1 → Fin 3 := ![valZero]
    let ν : Fin 3 := valZero
    let yBar₁ : Fin 3 := valZero
    let yBar₂ : Fin 3 := valHalf
    ({yBar₁, yBar₂, Structure.funMap c νs} : Set (Fin 3)) = Set.univ ∧
      ndMonadicOpRule M valOne sep emb c νs yBar₁ ∈ (ndMonadicCalculus M valOne sep ℕ).schemas ∧
      ndMonadicOpRule M valOne sep emb c νs yBar₂ ∈ (ndMonadicCalculus M valOne sep ℕ).schemas ∧
      baazLogicalRule emb c νs ν ∉ baazCalculus (logicLanguage .lukasiewicz) ℕ ∧
      ¬ (baazLogicalRule emb c νs ν).Valid := by
  intro M sep emb c νs ν yBar₁ yBar₂
  have hD : M.designated = {valOne} :=
    (logicMatrix_designated .lukasiewicz).trans (logicDesignated_lukasiewicz.trans desOne_def)
  have hUV : ({valOne, valZero, valHalf} : Set (Fin 3)) = Set.univ := by
    ext z; fin_cases z <;> decide
  have hsep : M.IsSeparator sep valZero valHalf := by
    simpa only [sep, lukNegT_def] using lukasiewicz_and_godel_isMonadic.1.symm
  have hmem := fun y ↦ ndMonadicOpRule_mem_ndMonadicCalculus_iff hD hUV hsep (P := ℕ) c νs y
  have hf : Structure.funMap c νs = valOne := by
    rw [funMap_unary]; change evalUnarySym .lukasiewicz .neg valZero = valOne; decide
  have hne : Structure.funMap c νs ≠ ν := by rw [hf]; decide
  refine ⟨?_, (hmem yBar₁).mpr (by rw [hf]; decide), (hmem yBar₂).mpr (by rw [hf]; decide),
    fun hm ↦ hne ((baazLogicalRule_mem_baazCalculus_iff c νs ν).mp hm),
    fun hv ↦ hne ((baazLogicalRule_valid_iff emb c νs ν).mp hv)⟩
  ext z; rw [hf]; fin_cases z <;> simp [yBar₁, yBar₂, valZero_eq, valHalf_eq, valOne_eq]

end ErratumTheoremOne

/-! ### 4. Proof Translation Boundedness Counterexample for Non-Subformula-Closed `Θ` -/

section ErratumTranslation

private def skipNegDepth : (logicLanguage .lukasiewicz).Term ℕ → ℕ
  | .func (l := 1) ⟨.neg, _⟩ ts => skipNegDepth (ts 0) + 1
  | _ => 0

private def skipNegCore : (logicLanguage .lukasiewicz).Term ℕ → (logicLanguage .lukasiewicz).Term ℕ
  | .func (l := 1) ⟨.neg, _⟩ ts => skipNegCore (ts 0)
  | t => t

private theorem skipNegDepth_neg (t : (logicLanguage .lukasiewicz).Term ℕ) :
    skipNegDepth (lukNegT t) = skipNegDepth t + 1 := rfl

private theorem skipNegCore_neg (t : (logicLanguage .lukasiewicz).Term ℕ) :
    skipNegCore (lukNegT t) = skipNegCore t := rfl

/-- Two-rule sound calculus `R_skip = {({p₀}, {¬²p₀}), ({¬²p₀}, {p₀ ∨ q₀})}` on `Ł3`. -/
@[expose] def skipSubfCalculus : SetSetCalculus (logicLanguage .lukasiewicz) ℕ where
  schemas :=
    let vp : (logicLanguage .lukasiewicz).Term ℕ := Term.var 0
    let vq : (logicLanguage .lukasiewicz).Term ℕ := Term.var 1
    { ⟨{vp}, {lukNegT (lukNegT vp)}⟩, ⟨{lukNegT (lukNegT vp)}, {lukDisjT vp vq}⟩ }

private abbrev skipRuleOne : SetSetRule (logicLanguage .lukasiewicz) ℕ :=
  ⟨{Term.var 0}, {lukNegT (lukNegT (Term.var 0))}⟩

private abbrev skipRuleTwo : SetSetRule (logicLanguage .lukasiewicz) ℕ :=
  ⟨{lukNegT (lukNegT (Term.var 0))}, {lukDisjT (Term.var 0) (Term.var 1)}⟩

private theorem skipRuleOne_mem : skipRuleOne ∈ skipSubfCalculus.schemas := Or.inl rfl

private theorem skipRuleTwo_mem : skipRuleTwo ∈ skipSubfCalculus.schemas := Or.inr rfl

private theorem skipPremOne :
    (skipRuleOne.subst Term.var).premises ⊆ ({Term.var 0} : Set _) := by
  intro γ hγ
  rw [SetSetRule.subst_premises, Set.mem_image] at hγ
  obtain ⟨γ, hγ, rfl⟩ := hγ
  rw [Set.mem_singleton_iff.mp hγ, Term.subst_var]
  exact Set.mem_singleton _

private theorem skipNeOne : (skipRuleOne.subst Term.var).conclusions.Nonempty :=
  ⟨lukNegT (lukNegT (Term.var 0)), SetSetRule.subst_conclusions .. ▸ ⟨_, rfl, Term.subst_var _⟩⟩

private theorem skipPremTwo :
    (skipRuleTwo.subst Term.var).premises ⊆
      insert (lukNegT (lukNegT (Term.var 0))) ({Term.var 0} : Set _) := by
  intro γ hγ
  rw [SetSetRule.subst_premises, Set.mem_image] at hγ
  obtain ⟨a, ha, rfl⟩ := hγ
  rw [Set.mem_singleton_iff.mp ha, Term.subst_var]
  exact Set.mem_insert _ _

private theorem skipNeTwo : (skipRuleTwo.subst Term.var).conclusions.Nonempty :=
  ⟨lukDisjT (Term.var 0) (Term.var 1),
    SetSetRule.subst_conclusions .. ▸ ⟨_, rfl, Term.subst_var _⟩⟩

private theorem skipConcOne_eq {ψ : (logicLanguage .lukasiewicz).Term ℕ}
    (hψ : ψ ∈ (skipRuleOne.subst Term.var).conclusions) :
    ψ = lukNegT (lukNegT (Term.var 0)) := by
  rw [SetSetRule.subst_conclusions, Set.mem_image] at hψ
  obtain ⟨a, ha, rfl⟩ := hψ
  rw [Set.mem_singleton_iff.mp ha, Term.subst_var]

private theorem skipConcTwo_eq {χ : (logicLanguage .lukasiewicz).Term ℕ}
    (hχ : χ ∈ (skipRuleTwo.subst Term.var).conclusions) :
    χ = lukDisjT (Term.var 0) (Term.var 1) := by
  rw [SetSetRule.subst_conclusions, Set.mem_image] at hχ
  obtain ⟨a, ha, rfl⟩ := hχ
  rw [Set.mem_singleton_iff.mp ha, Term.subst_var]

/-- Explicit two-step `RDerivTree` for `{x} ▹ {x ∨ y}` in `skipSubfCalculus`. -/
def skipTree :
    RDerivTree skipSubfCalculus ({Term.var 0} : Set ((logicLanguage .lukasiewicz).Term ℕ)) :=
  .expand {Term.var 0} skipRuleOne skipRuleOne_mem Term.var skipPremOne skipNeOne
    fun _ hψ ↦
      (congrArg (fun t ↦ insert t ({Term.var 0} : Set _)) (skipConcOne_eq hψ).symm) ▸
        .expand (insert (lukNegT (lukNegT (Term.var 0))) {Term.var 0})
          skipRuleTwo skipRuleTwo_mem Term.var skipPremTwo skipNeTwo
          fun _ hχ ↦
            (congrArg (fun t ↦ insert t (insert (lukNegT (lukNegT (Term.var 0)))
              ({Term.var 0} : Set _))) (skipConcTwo_eq hχ).symm) ▸
              .leaf _

/-- When `Θ = {u, ¬²u}` omits `¬u`, `skipTree` is a `Θ`-analytic derivation of `{x} ▹ {x ∨ y}`
in the sound finitary calculus `skipSubfCalculus`, yet the translated first-step sequent
`x | x | ¬²x` has no cut-enabled derivation in `lukStreamlinedThreeCalculus` bounded by
`Term.sepSubtermClosure Θ ({x} ∪ {x ∨ y})`. -/
theorem thetaNonSubfClosed_translation_counterexample :
    let u : (logicLanguage .lukasiewicz).Term Unit := Term.var ()
    let Θ : Set ((logicLanguage .lukasiewicz).Term Unit) := {u, lukNegT (lukNegT u)}
    let x : (logicLanguage .lukasiewicz).Term ℕ := Term.var 0
    let y : (logicLanguage .lukasiewicz).Term ℕ := Term.var 1
    let S := Term.sepSubtermClosure Θ ({x} ∪ {lukDisjT x y})
    skipSubfCalculus.IsFinitary ∧
      skipSubfCalculus.SoundForMatrix (logicMatrix .lukasiewicz) ∧
      skipTree.IsClosedFor {lukDisjT x y} ∧
      skipTree.fmlas ⊆ S ∧
      ¬ ThreeProvable (lukStreamlinedThreeCalculus 0 1) true S
        (ThreeSequent.triple {x} {x} {lukNegT (lukNegT x)}) := by
  classical
  intro u Θ x y S
  have hfin : skipSubfCalculus.IsFinitary := by
    rintro r (rfl | rfl) <;> exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
  have hsound : skipSubfCalculus.SoundForMatrix (logicMatrix .lukasiewicz) := by
    rintro r (rfl | rfl) <;>
      rw [logicMatrix_def, logicDesignated_lukasiewicz, LogicalMatrix.setSetRel_iff] <;>
      intro v <;> generalize hx : v 0 = vx <;> generalize hy : v 1 = vy <;>
      simp only [lukNegT_def, lukDisjT_def, Set.mem_singleton_iff, forall_eq, exists_eq_left,
        realize_mkUnaryTerm, realize_mkBinaryTerm, Term.realize_var, mem_desOne_iff, hx, hy] <;>
      fin_cases vx <;> fin_cases vy <;> decide
  have hcl : skipTree.IsClosedFor {lukDisjT x y} := by
    dsimp only [skipTree]
    rw [RDerivTree.isClosedFor_expand]
    intro ψ _
    rw [isClosedFor_subst, RDerivTree.isClosedFor_expand]
    intro χ _
    rw [isClosedFor_subst, RDerivTree.isClosedFor_leaf]
    exact ⟨lukDisjT x y, Or.inl rfl, rfl⟩
  have hmemS (n : ℕ) (h : n = 0 ∨ n = 1) (k : ℕ) (hk : k = 0 ∨ k = 2) :
      (if k = 0 then Term.var n else lukNegT (lukNegT (Term.var n))) ∈ S := by
    have hvar : (Term.var n : (logicLanguage .lukasiewicz).Term ℕ) ∈
        Term.setSubtermClosure ({x} ∪ {lukDisjT x y}) := by
      refine Term.isSubterm_mem_setSubtermClosure ?_ (Term.subset_setSubtermClosure _ (Or.inr rfl))
      rcases h with rfl | rfl
      · exact (Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨0, Term.isSubterm_refl _⟩)
      · exact (Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨1, Term.isSubterm_refl _⟩)
    rcases hk with rfl | rfl
    · simp only [↓reduceIte]
      exact Term.setSubtermClosure_subset_sepSubtermClosure Θ _ hvar
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      refine Term.mem_sepSubtermClosure_iff.mpr
        (Or.inr ⟨lukNegT (lukNegT u), Or.inr rfl, _, hvar, ?_⟩)
      dsimp only [u]
      rw [Term.applyUnary_def, lukNegT_def, subst_mkUnaryTerm, subst_mkUnaryTerm, subst_var_apply]
  have hdisjS : lukDisjT x y ∈ S :=
    Term.setSubtermClosure_subset_sepSubtermClosure Θ _
      (Term.subset_setSubtermClosure _ (Or.inr rfl))
  have hfS : skipTree.fmlas ⊆ S := by
    intro ξ hξ
    dsimp only [skipTree] at hξ
    rw [RDerivTree.fmlas_expand] at hξ
    rw [Set.mem_union, Set.mem_iUnion] at hξ
    rcases hξ with hm | ⟨ψ, hξ⟩
    · exact (Set.mem_singleton_iff.mp hm).symm ▸ hmemS 0 (Or.inl rfl) 0 (Or.inl rfl)
    · rw [Set.mem_iUnion] at hξ
      rcases hξ with ⟨_, hξ⟩
      rw [fmlas_subst, RDerivTree.fmlas_expand] at hξ
      rw [Set.mem_union, Set.mem_iUnion] at hξ
      rcases hξ with hm' | ⟨χ, hξ⟩
      · rcases Set.mem_insert_iff.mp hm' with rfl | hm''
        · exact hmemS 0 (Or.inl rfl) 2 (Or.inr rfl)
        · exact (Set.mem_singleton_iff.mp hm'').symm ▸ hmemS 0 (Or.inl rfl) 0 (Or.inl rfl)
      · rw [Set.mem_iUnion] at hξ
        rcases hξ with ⟨_, hξ⟩
        rw [fmlas_subst, RDerivTree.fmlas_leaf] at hξ
        rcases Set.mem_insert_iff.mp hξ with rfl | hm''
        · exact hdisjS
        · rcases Set.mem_insert_iff.mp hm'' with rfl | hm3
          · exact hmemS 0 (Or.inl rfl) 2 (Or.inr rfl)
          · exact (Set.mem_singleton_iff.mp hm3).symm ▸ hmemS 0 (Or.inl rfl) 0 (Or.inl rfl)
  refine ⟨hfin, hsound, hcl, hfS, fun ⟨d⟩ ↦ ?_⟩
  let v0 : ℕ → Fin 3 := fun n ↦ if n = 0 then 2 else 0
  let pval (t : (logicLanguage .lukasiewicz).Term ℕ) : Fin 3 :=
    if t = lukNegT (lukNegT x) then 0 else t.realize v0
  let PseudoSat (X : ThreeSequent (logicLanguage .lukasiewicz) ℕ) : Prop :=
    ∃ (ν : Fin 3) (φ : (logicLanguage .lukasiewicz).Term ℕ), φ ∈ X.comp ν ∧ pval φ = ν
  have hS_cls : ∀ {ξ}, ξ ∈ S →
      (skipNegCore ξ = x ∨ skipNegCore ξ = y ∨ skipNegCore ξ = lukDisjT x y) ∧
        (skipNegDepth ξ = 0 ∨ skipNegDepth ξ = 2) := by
    intro ξ hξ
    have hsub : ∀ {ψ}, ψ ∈ Term.setSubtermClosure ({x} ∪ {lukDisjT x y}) →
        ψ = x ∨ ψ = y ∨ ψ = lukDisjT x y := by
      intro ψ hψ
      obtain ⟨χ, hχ, hs⟩ := Term.mem_setSubtermClosure_iff.mp hψ
      simp only [Set.mem_union, Set.mem_singleton_iff] at hχ
      rcases hχ with rfl | rfl
      · rw [Term.isSubterm_var_iff] at hs; exact Or.inl hs
      · rw [lukDisjT_def] at hs
        rcases (Term.isSubterm_func_iff _ _ _).mp hs with rfl | ⟨i, hi⟩
        · exact Or.inr (Or.inr rfl)
        · fin_cases i
          · dsimp [x, y] at hi; rw [Term.isSubterm_var_iff] at hi; exact Or.inl hi
          · dsimp [x, y] at hi; rw [Term.isSubterm_var_iff] at hi; exact Or.inr (Or.inl hi)
    have hbase : ∀ {ψ}, ψ ∈ Term.setSubtermClosure ({x} ∪ {lukDisjT x y}) →
        (skipNegCore ψ = x ∨ skipNegCore ψ = y ∨ skipNegCore ψ = lukDisjT x y) ∧
          skipNegDepth ψ = 0 := by
      intro ψ hψ
      rcases hsub hψ with rfl | rfl | rfl
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨Or.inr (Or.inr rfl), rfl⟩
    rcases Term.mem_sepSubtermClosure_iff.mp hξ with hφ | ⟨θ, hθ', φ', hφ', rfl⟩
    · have hb := hbase hφ; exact ⟨hb.1, Or.inl hb.2⟩
    · rw [Term.applyUnary_def]
      rcases hθ' with rfl | rfl
      · dsimp only [u]; rw [subst_var_apply]; have hb := hbase hφ'; exact ⟨hb.1, Or.inl hb.2⟩
      · dsimp only [u]
        rw [lukNegT_def, subst_mkUnaryTerm, subst_mkUnaryTerm, subst_var_apply]
        have hb := hbase hφ'
        change (skipNegCore (lukNegT (lukNegT φ')) = x ∨ _ ∨ _) ∧
          (skipNegDepth (lukNegT (lukNegT φ')) = 0 ∨ skipNegDepth (lukNegT (lukNegT φ')) = 2)
        rw [skipNegCore_neg, skipNegCore_neg, skipNegDepth_neg, skipNegDepth_neg, hb.2]
        exact ⟨hb.1, Or.inr rfl⟩
  have hpval_x : pval x = 2 := by
    have hne : x ≠ lukNegT (lukNegT x) := fun h ↦ by
      dsimp only [x] at h; rw [lukNegT_def] at h; cases h
    simp only [pval, hne, ↓reduceIte, x, Term.realize_var, v0]
  have hpval_disj : pval (lukDisjT x y) = 2 := by
    have hne : lukDisjT x y ≠ lukNegT (lukNegT x) := fun h ↦ by
      rw [lukDisjT_def, lukNegT_def] at h; cases h
    simp only [pval, hne, ↓reduceIte, lukDisjT_def, realize_mkBinaryTerm, Term.realize_var,
      v0, x, y]
    decide
  have hpval_nnx : pval (lukNegT (lukNegT x)) = 0 := by simp [pval]
  have hinv : ∀ {X}, ThreeDeriv (lukStreamlinedThreeCalculus 0 1) true S X → PseudoSat X := by
    intro X d'
    induction d' with
    | @id φ _ => exact ⟨pval φ, φ, Finset.mem_singleton_self φ, rfl⟩
    | weaken ν _ _ ih =>
      rcases ih with ⟨ν', φ', hφ', hv'⟩
      exact ⟨ν', φ', (ThreeSequent.mem_comp_insert_iff ..).mpr (Or.inr hφ'), hv'⟩
    | cut ν₁ ν₂ hneq _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨ν, φ₁, h1, hv1⟩
      rw [ThreeSequent.mem_comp_insert_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | h1
      · rcases ih₂ with ⟨ν', φ₂, h2, hv2⟩
        rw [ThreeSequent.mem_comp_insert_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | h2
        · exact False.elim (hneq (hv1.symm.trans hv2))
        · exact ⟨ν', φ₂, h2, hv2⟩
      · exact ⟨ν, φ₁, h1, hv1⟩
    | @rule ctx r σ hr hconc hprem ch ih =>
      rw [lukStreamlinedThreeCalculus_def] at hr
      have hneg_rule {ν₁ ν₂ : Fin 3}
          (heq : r = mkThreeRule [ThreeSequent.singleton ν₁ (.var 0)]
            (.singleton ν₂ (lukNegT (.var 0)))) : False := by
        subst heq
        have hP := hS_cls (hprem _ (mem_premises_mkThreeRule_iff.mpr (List.mem_singleton_self _))
          (Finset.mem_coe.mpr (ThreeSequent.mem_allFormulas_iff.mpr
            ⟨ν₁, ThreeSequent.mem_comp_mapSubst_iff.mpr ⟨.var 0,
              ThreeSequent.mem_comp_singleton_iff.mpr ⟨rfl, rfl⟩, rfl⟩⟩)))
        have hC := hS_cls (hconc (Finset.mem_coe.mpr (ThreeSequent.mem_allFormulas_iff.mpr
          ⟨ν₂, ThreeSequent.mem_comp_mapSubst_iff.mpr ⟨lukNegT (.var 0),
            ThreeSequent.mem_comp_singleton_iff.mpr ⟨rfl, rfl⟩, rfl⟩⟩)))
        rw [subst_var_apply] at hP
        rw [lukNegT_def, subst_mkUnaryTerm, subst_var_apply] at hC
        change _ ∧ (skipNegDepth (lukNegT (σ 0)) = 0 ∨ skipNegDepth (lukNegT (σ 0)) = 2) at hC
        rw [skipNegDepth_neg] at hC; omega
      have hnon_disj {ν₀ : Fin 3} {t : (logicLanguage .lukasiewicz).Term ℕ}
          (hc : r.conclusion = ThreeSequent.singleton ν₀ t)
          (ht : skipNegCore (t.subst σ) = t.subst σ)
          (hne1 : t.subst σ ≠ x) (hne2 : t.subst σ ≠ y)
          (hne3 : ∀ a b, t.subst σ ≠ lukDisjT a b) : False := by
        have hC := (hS_cls (hconc (Finset.mem_coe.mpr (ThreeSequent.mem_allFormulas_iff.mpr
          ⟨ν₀, by
            rw [hc]
            exact ThreeSequent.mem_comp_mapSubst_iff.mpr ⟨t,
              ThreeSequent.mem_comp_singleton_iff.mpr ⟨rfl, rfl⟩, rfl⟩⟩)))).1
        rw [ht] at hC
        rcases hC with h | h | h
        exacts [hne1 h, hne2 h, hne3 x y h]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hneg_rule (lukRuleNegT_def 0)).elim
      · exact (hneg_rule (lukRuleNegU_def 0)).elim
      · exact (hneg_rule (lukRuleNegF_def 0)).elim
      · exact (hnon_disj (by rw [lukRuleConjF_def, conclusion_mkThreeRule])
          (by rw [lukConjT_def, subst_mkBinaryTerm]; rfl)
          (fun h ↦ by dsimp only [x] at h; rw [lukConjT_def, subst_mkBinaryTerm] at h; cases h)
          (fun h ↦ by dsimp only [y] at h; rw [lukConjT_def, subst_mkBinaryTerm] at h; cases h)
          (fun a b h ↦ by rw [lukConjT_def, lukDisjT_def, subst_mkBinaryTerm] at h; cases h)).elim
      · exact (hnon_disj (by rw [lukRuleConjU_def, conclusion_mkThreeRule])
          (by rw [lukConjT_def, subst_mkBinaryTerm]; rfl)
          (fun h ↦ by dsimp only [x] at h; rw [lukConjT_def, subst_mkBinaryTerm] at h; cases h)
          (fun h ↦ by dsimp only [y] at h; rw [lukConjT_def, subst_mkBinaryTerm] at h; cases h)
          (fun a b h ↦ by rw [lukConjT_def, lukDisjT_def, subst_mkBinaryTerm] at h; cases h)).elim
      · exact (hnon_disj (by rw [lukRuleConjT_def, lukElemBinRule_def, conclusion_mkThreeRule])
          (by rw [subst_mkBinaryTerm]; rfl)
          (fun h ↦ by dsimp only [x] at h; rw [subst_mkBinaryTerm] at h; cases h)
          (fun h ↦ by dsimp only [y] at h; rw [subst_mkBinaryTerm] at h; cases h)
          (fun a b h ↦ by rw [lukDisjT_def, subst_mkBinaryTerm] at h; cases h)).elim
      · have hC := (hS_cls (hconc (Finset.mem_coe.mpr (ThreeSequent.mem_allFormulas_iff.mpr
          ⟨0, ThreeSequent.mem_comp_mapSubst_iff.mpr ⟨lukDisjT (.var 0) (.var 1),
            by rw [lukRuleDisjF_def, lukElemBinRule_def, conclusion_mkThreeRule]
               exact ThreeSequent.mem_comp_singleton_iff.mpr ⟨rfl, rfl⟩,
            by rw [lukDisjT_def, subst_mkBinaryTerm, subst_var_apply, subst_var_apply]⟩⟩)))).1
        change lukDisjT (σ 0) (σ 1) = x ∨
          lukDisjT (σ 0) (σ 1) = y ∨
          lukDisjT (σ 0) (σ 1) = lukDisjT x y at hC
        have hd_eq : lukDisjT (σ 0) (σ 1) = lukDisjT x y := by
          rcases hC with h | h | h
          · exact absurd h (fun h' ↦ by dsimp only [x] at h'; rw [lukDisjT_def] at h'; cases h')
          · exact absurd h (fun h' ↦ by dsimp only [y] at h'; rw [lukDisjT_def] at h'; cases h')
          · exact h
        have h0 : σ 0 = x := by
          have := congrFun (eq_of_heq (Term.func.inj hd_eq).2.2) 0; simpa using this
        have ih0 := ih (ThreeSequent.singleton 0 (.var 0))
          (by rw [lukRuleDisjF_def, lukElemBinRule_def, mem_premises_mkThreeRule_iff]; simp)
        rcases ih0 with ⟨ν, φ, hφ, hv⟩
        rw [ThreeSequent.mem_comp_sup_iff] at hφ
        rcases hφ with hφ | hφ
        · exact ⟨ν, φ, ThreeSequent.mem_comp_sup_iff.mpr (Or.inl hφ), hv⟩
        · rcases ThreeSequent.mem_comp_mapSubst_iff.mp hφ with ⟨ψ, hψ, rfl⟩
          rw [ThreeSequent.mem_comp_singleton_iff] at hψ
          rcases hψ with ⟨rfl, rfl⟩
          rw [subst_var_apply, h0, hpval_x] at hv
          exact absurd hv (by decide)
      · have hC := (hS_cls (hconc (Finset.mem_coe.mpr (ThreeSequent.mem_allFormulas_iff.mpr
          ⟨1, ThreeSequent.mem_comp_mapSubst_iff.mpr ⟨lukDisjT (.var 0) (.var 1),
            by rw [lukRuleDisjU_def, conclusion_mkThreeRule]
               exact ThreeSequent.mem_comp_singleton_iff.mpr ⟨rfl, rfl⟩,
            by rw [lukDisjT_def, subst_mkBinaryTerm, subst_var_apply, subst_var_apply]⟩⟩)))).1
        change lukDisjT (σ 0) (σ 1) = x ∨
          lukDisjT (σ 0) (σ 1) = y ∨
          lukDisjT (σ 0) (σ 1) = lukDisjT x y at hC
        have hd_eq : lukDisjT (σ 0) (σ 1) = lukDisjT x y := by
          rcases hC with h | h | h
          · exact absurd h (fun h' ↦ by dsimp only [x] at h'; rw [lukDisjT_def] at h'; cases h')
          · exact absurd h (fun h' ↦ by dsimp only [y] at h'; rw [lukDisjT_def] at h'; cases h')
          · exact h
        have h0 : σ 0 = x := by
          have := congrFun (eq_of_heq (Term.func.inj hd_eq).2.2) 0; simpa using this
        have ih0 := ih (ThreeSequent.singleton 0 (.var 0) ⊔ .singleton 1 (.var 0))
          (by rw [lukRuleDisjU_def, mem_premises_mkThreeRule_iff]; simp)
        rcases ih0 with ⟨ν, φ, hφ, hv⟩
        rw [ThreeSequent.mem_comp_sup_iff] at hφ
        rcases hφ with hφ | hφ
        · exact ⟨ν, φ, ThreeSequent.mem_comp_sup_iff.mpr (Or.inl hφ), hv⟩
        · rcases ThreeSequent.mem_comp_mapSubst_iff.mp hφ with ⟨ψ, hψ, rfl⟩
          rw [ThreeSequent.mem_comp_sup_iff] at hψ
          rcases hψ with hψ | hψ <;> rw [ThreeSequent.mem_comp_singleton_iff] at hψ <;>
            rcases hψ with ⟨rfl, rfl⟩ <;>
            (rw [subst_var_apply, h0, hpval_x] at hv; exact absurd hv (by decide))
      · have hC := (hS_cls (hconc (Finset.mem_coe.mpr (ThreeSequent.mem_allFormulas_iff.mpr
          ⟨2, ThreeSequent.mem_comp_mapSubst_iff.mpr ⟨lukDisjT (.var 0) (.var 1),
            by rw [lukRuleDisjT_def, conclusion_mkThreeRule]
               exact ThreeSequent.mem_comp_singleton_iff.mpr ⟨rfl, rfl⟩,
            by rw [lukDisjT_def, subst_mkBinaryTerm, subst_var_apply, subst_var_apply]⟩⟩)))).1
        change lukDisjT (σ 0) (σ 1) = x ∨
          lukDisjT (σ 0) (σ 1) = y ∨
          lukDisjT (σ 0) (σ 1) = lukDisjT x y at hC
        have hd_eq : lukDisjT (σ 0) (σ 1) = lukDisjT x y := by
          rcases hC with h | h | h
          · exact absurd h (fun h' ↦ by dsimp only [x] at h'; rw [lukDisjT_def] at h'; cases h')
          · exact absurd h (fun h' ↦ by dsimp only [y] at h'; rw [lukDisjT_def] at h'; cases h')
          · exact h
        exact ⟨2, lukDisjT x y, ThreeSequent.mem_comp_sup_iff.mpr (Or.inr
          (ThreeSequent.mem_comp_mapSubst_iff.mpr ⟨lukDisjT (.var 0) (.var 1),
            by rw [lukRuleDisjT_def, conclusion_mkThreeRule]
               exact ThreeSequent.mem_comp_singleton_iff.mpr ⟨rfl, rfl⟩,
            by rw [lukDisjT_def, subst_mkBinaryTerm, subst_var_apply, subst_var_apply]
               exact hd_eq⟩)), hpval_disj⟩
      · exact (hnon_disj (by rw [lukRuleImpF_def, lukElemBinRule_def, conclusion_mkThreeRule])
          (by rw [subst_mkBinaryTerm]; rfl)
          (fun h ↦ by dsimp only [x] at h; rw [subst_mkBinaryTerm] at h; cases h)
          (fun h ↦ by dsimp only [y] at h; rw [subst_mkBinaryTerm] at h; cases h)
          (fun a b h ↦ by rw [lukDisjT_def, subst_mkBinaryTerm] at h; cases h)).elim
      · exact (hnon_disj (by rw [lukRuleImpU_def, conclusion_mkThreeRule])
          (by rw [lukImpT_def, subst_mkBinaryTerm]; rfl)
          (fun h ↦ by dsimp only [x] at h; rw [lukImpT_def, subst_mkBinaryTerm] at h; cases h)
          (fun h ↦ by dsimp only [y] at h; rw [lukImpT_def, subst_mkBinaryTerm] at h; cases h)
          (fun a b h ↦ by rw [lukImpT_def, lukDisjT_def, subst_mkBinaryTerm] at h; cases h)).elim
      · exact (hnon_disj (by rw [lukRuleImpT_def, conclusion_mkThreeRule])
          (by rw [lukImpT_def, subst_mkBinaryTerm]; rfl)
          (fun h ↦ by dsimp only [x] at h; rw [lukImpT_def, subst_mkBinaryTerm] at h; cases h)
          (fun h ↦ by dsimp only [y] at h; rw [lukImpT_def, subst_mkBinaryTerm] at h; cases h)
          (fun a b h ↦ by rw [lukImpT_def, lukDisjT_def, subst_mkBinaryTerm] at h; cases h)).elim
  obtain ⟨ν, φ, hφ, hv⟩ := hinv d
  fin_cases ν
  · change φ ∈ (ThreeSequent.triple {x} {x} {lukNegT (lukNegT x)}).comp 0 at hφ
    rw [ThreeSequent.comp_triple_zero, Finset.mem_singleton] at hφ; subst hφ
    exact absurd (hpval_x.symm.trans hv) (by decide)
  · change φ ∈ (ThreeSequent.triple {x} {x} {lukNegT (lukNegT x)}).comp 1 at hφ
    rw [ThreeSequent.comp_triple_one, Finset.mem_singleton] at hφ; subst hφ
    exact absurd (hpval_x.symm.trans hv) (by decide)
  · change φ ∈ (ThreeSequent.triple {x} {x} {lukNegT (lukNegT x)}).comp 2 at hφ
    rw [ThreeSequent.comp_triple_two, Finset.mem_singleton] at hφ; subst hφ
    exact absurd (hpval_nnx.symm.trans hv) (by decide)

end ErratumTranslation

/-! ### 5. Missing Hypotheses in Three-Labelled Streamlining Preservation -/

section ErratumThreeLabelledStreamlining

private theorem lukImp_ne_lukDisj {α : Type*} (a b c d : (logicLanguage .lukasiewicz).Term α) :
    lukImpT a b ≠ lukDisjT c d := by
  intro h; rw [lukImpT_def, lukDisjT_def] at h; cases h

private theorem idSeq_le_of_le_insert_ne {L : Language.{_, _}} {P : Type*}
    {X : ThreeSequent L P} {ν : Fin 3} {φ ψ : L.Term P}
    (h : ThreeSequent.idSeq ψ ≤ X.insert ν φ) (hne : ψ ≠ φ) :
    ThreeSequent.idSeq ψ ≤ X := by
  rw [ThreeSequent.le_iff] at h ⊢
  intro μ ξ hξ
  rw [ThreeSequent.comp_idSeq, Finset.mem_singleton] at hξ; subst hξ
  have hm := h μ (by rw [ThreeSequent.comp_idSeq]; exact Finset.mem_singleton_self _)
  rw [ThreeSequent.mem_comp_insert_iff] at hm
  exact hm.resolve_left (fun ⟨_, heq⟩ ↦ hne heq)

private theorem mem_comp_of_idSeq_le_insert {L : Language.{_, _}} {P : Type*}
    {X : ThreeSequent L P} {ν μ : Fin 3} {φ : L.Term P}
    (h : ThreeSequent.idSeq φ ≤ X.insert ν φ) (hne : μ ≠ ν) :
    φ ∈ X.comp μ := by
  have hm := (ThreeSequent.le_iff.mp h μ)
    (by rw [ThreeSequent.comp_idSeq]; exact Finset.mem_singleton_self _)
  rw [ThreeSequent.mem_comp_insert_iff] at hm
  exact hm.resolve_left (fun ⟨heq, _⟩ ↦ hne heq)

/-- Without completeness of `G`, a single `(P2)` streamlining step from a valid, cut-admissible
3-labelled calculus `G` over `Ł3` can introduce a rule `r₁'` not derivable in `G` and yield a
calculus `G'` that fails cut-elimination. -/
theorem threeLabelledStreamlining_without_completeness_counterexample :
    let f₁ : (logicLanguage .lukasiewicz).Term ℕ := lukImpT (.var 0) (.var 0)
    let f₂ : (logicLanguage .lukasiewicz).Term ℕ := lukDisjT f₁ f₁
    let f₃ : (logicLanguage .lukasiewicz).Term ℕ := lukNegT f₁
    let r₁ : ThreeRuleSchema (logicLanguage .lukasiewicz) ℕ :=
      mkThreeRule [ThreeSequent.singleton 0 f₃, ThreeSequent.singleton 1 f₃]
        (ThreeSequent.singleton 2 f₁)
    let r₁' : ThreeRuleSchema (logicLanguage .lukasiewicz) ℕ :=
      mkThreeRule [] (ThreeSequent.singleton 2 f₁)
    let r₂ : ThreeRuleSchema (logicLanguage .lukasiewicz) ℕ :=
      mkThreeRule [ThreeSequent.singleton 2 f₁] (ThreeSequent.triple {f₁} ∅ {f₂})
    let G : Set (ThreeRuleSchema (logicLanguage .lukasiewicz) ℕ) := {r₁, r₂}
    let G' : Set (ThreeRuleSchema (logicLanguage .lukasiewicz) ℕ) := {r₁', r₂}
    ThreeStreamlines G G' ∧
      (∀ r ∈ G, r.Valid) ∧
      (∀ X : ThreeSequent (logicLanguage .lukasiewicz) ℕ,
        ThreeProvableUnbounded G true X ↔ ThreeProvableUnbounded G false X) ∧
      ¬ r₁'.Derivable G true ∧
      ¬ ThreeProvableUnbounded G true (ThreeSequent.singleton 2 f₁) ∧
      ThreeProvableUnbounded G' true (ThreeSequent.singleton 2 f₂) ∧
      ¬ ThreeProvableUnbounded G' false (ThreeSequent.singleton 2 f₂) := by
  intro f₁ f₂ f₃ r₁ r₁' r₂ G G'
  have hf₁_val (v : ℕ → Fin 3) : f₁.realize v = 2 := by
    dsimp only [f₁]; rw [lukImpT_def, realize_mkBinaryTerm, Term.realize_var]
    generalize v 0 = x; fin_cases x <;> decide
  have hf₂_val (v : ℕ → Fin 3) : f₂.realize v = 2 := by
    dsimp only [f₂]; rw [lukDisjT_def, realize_mkBinaryTerm, hf₁_val]; decide
  have hr₁'_valid : r₁'.Valid := mkThreeRule_valid fun v _ ↦ hf₁_val v
  have hr₁_valid : r₁.Valid := mkThreeRule_valid fun v _ ↦ hf₁_val v
  have hr₂_valid : r₂.Valid := fun v _ ↦ by
    rw [conclusion_mkThreeRule, ThreeSequent.satisfies_iff]
    exact ⟨2, f₂, by rw [ThreeSequent.comp_triple_two]; exact Finset.mem_singleton_self _,
      hf₂_val v⟩
  have hG_valid : ∀ r ∈ G, r.Valid := by
    rintro r (rfl | rfl)
    exacts [hr₁_valid, hr₂_valid]
  have hr₁_notMem : r₁ ∉ ({r₂} : Set (ThreeRuleSchema (logicLanguage .lukasiewicz) ℕ)) := by
    intro h
    have hc : r₁.conclusion = r₂.conclusion := congrArg ThreeRuleSchema.conclusion h
    exact false_of_seq_eq hc.symm 0 f₁
      (by rw [conclusion_mkThreeRule, ThreeSequent.comp_triple_zero]
          exact Finset.mem_singleton_self _)
      (by rw [conclusion_mkThreeRule, ThreeSequent.mem_comp_singleton_iff]
          rintro ⟨h0, _⟩; cases h0)
  have hssub : r₁'.premises ⊂ r₁.premises := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun Y hY ↦ absurd (mem_premises_mkThreeRule_iff.mp hY) (List.not_mem_nil), fun heq ↦ ?_⟩
    have hm : ThreeSequent.singleton 0 f₃ ∈ r₁'.premises :=
      heq ▸ mem_premises_mkThreeRule_iff.mpr (List.mem_cons_self)
    exact List.not_mem_nil (mem_premises_mkThreeRule_iff.mp hm)
  have hstream : ThreeStreamlines G G' :=
    stepP2_cons (r' := r₁') hr₁_notMem rfl hssub hr₁'_valid (.refl G')
  let InvG (X : ThreeSequent (logicLanguage .lukasiewicz) ℕ) : Prop :=
    (∃ ψ, ThreeSequent.idSeq ψ ≤ X) ∨
      ∃ t, lukImpT t t ∈ X.comp 0 ∧ lukImpT t t ∈ X.comp 1 ∧
        lukDisjT (lukImpT t t) (lukImpT t t) ∈ X.comp 2
  have hInvG_mono {X Y : ThreeSequent (logicLanguage .lukasiewicz) ℕ} (hle : X ≤ Y)
      (hX : InvG X) : InvG Y := by
    rcases hX with ⟨ψ, hψ⟩ | ⟨t, h0, h1, h2⟩
    · exact Or.inl ⟨ψ, hψ.trans hle⟩
    · exact Or.inr ⟨t, ThreeSequent.le_iff.mp hle 0 h0, ThreeSequent.le_iff.mp hle 1 h1,
        ThreeSequent.le_iff.mp hle 2 h2⟩
  have hInvG_cut {X : ThreeSequent (logicLanguage .lukasiewicz) ℕ} {ν₁ ν₂ : Fin 3}
      (hneq : ν₁ ≠ ν₂) {φ : (logicLanguage .lukasiewicz).Term ℕ}
      (h₁ : InvG (X.insert ν₁ φ)) (h₂ : InvG (X.insert ν₂ φ)) : InvG X := by
    rcases h₁ with ⟨ψ₁, hψ₁⟩ | ⟨t₁, ht₁0, ht₁1, ht₁2⟩
    · by_cases hne1 : ψ₁ = φ
      · subst hne1
        have hmem2 : ψ₁ ∈ X.comp ν₂ := mem_comp_of_idSeq_le_insert hψ₁ hneq.symm
        rwa [ThreeSequent.insert_of_mem hmem2] at h₂
      · exact Or.inl ⟨ψ₁, idSeq_le_of_le_insert_ne hψ₁ hne1⟩
    · rcases h₂ with ⟨ψ₂, hψ₂⟩ | ⟨t₂, ht₂0, ht₂1, ht₂2⟩
      · by_cases hne2 : ψ₂ = φ
        · subst hne2
          have hmem1 : ψ₂ ∈ X.comp ν₁ := mem_comp_of_idSeq_le_insert hψ₂ hneq
          exact (ThreeSequent.insert_of_mem hmem1 ▸ Or.inr ⟨t₁, ht₁0, ht₁1, ht₁2⟩)
        · exact Or.inl ⟨ψ₂, idSeq_le_of_le_insert_ne hψ₂ hne2⟩
      · rw [ThreeSequent.mem_comp_insert_iff] at ht₁0 ht₁1 ht₁2 ht₂0 ht₂1 ht₂2
        rcases ht₁0 with ⟨hν10, hφ1⟩ | h10
        · subst hν10; subst hφ1
          have h11 : lukImpT t₁ t₁ ∈ X.comp 1 :=
            ht₁1.resolve_left fun ⟨h, _⟩ ↦ by cases h
          have h12 : lukDisjT (lukImpT t₁ t₁) (lukImpT t₁ t₁) ∈ X.comp 2 :=
            ht₁2.resolve_left fun ⟨h, _⟩ ↦ by cases h
          have h20 : lukImpT t₂ t₂ ∈ X.comp 0 :=
            ht₂0.resolve_left fun ⟨h, _⟩ ↦ hneq h
          have h22 : lukDisjT (lukImpT t₂ t₂) (lukImpT t₂ t₂) ∈ X.comp 2 :=
            ht₂2.resolve_left fun ⟨_, h⟩ ↦ lukImp_ne_lukDisj t₁ t₁ _ _ h.symm
          rcases ht₂1 with ⟨_, heq⟩ | h21
          · exact Or.inr ⟨t₁, heq ▸ h20, h11, h12⟩
          · exact Or.inr ⟨t₂, h20, h21, h22⟩
        · rcases ht₁1 with ⟨hν11, hφ1⟩ | h11
          · subst hν11; subst hφ1
            have h12 : lukDisjT (lukImpT t₁ t₁) (lukImpT t₁ t₁) ∈ X.comp 2 :=
              ht₁2.resolve_left fun ⟨h, _⟩ ↦ by cases h
            have h21 : lukImpT t₂ t₂ ∈ X.comp 1 :=
              ht₂1.resolve_left fun ⟨h, _⟩ ↦ hneq h
            have h22 : lukDisjT (lukImpT t₂ t₂) (lukImpT t₂ t₂) ∈ X.comp 2 :=
              ht₂2.resolve_left fun ⟨_, h⟩ ↦ lukImp_ne_lukDisj t₁ t₁ _ _ h.symm
            rcases ht₂0 with ⟨_, heq⟩ | h20
            · exact Or.inr ⟨t₁, h10, heq ▸ h21, h12⟩
            · exact Or.inr ⟨t₂, h20, h21, h22⟩
          · rcases ht₁2 with ⟨hν12, hφ1⟩ | h12
            · subst hν12; subst hφ1
              have h20 : lukImpT t₂ t₂ ∈ X.comp 0 :=
                ht₂0.resolve_left fun ⟨_, h⟩ ↦ lukImp_ne_lukDisj t₂ t₂ _ _ h
              have h21 : lukImpT t₂ t₂ ∈ X.comp 1 :=
                ht₂1.resolve_left fun ⟨_, h⟩ ↦ lukImp_ne_lukDisj t₂ t₂ _ _ h
              have h22 : lukDisjT (lukImpT t₂ t₂) (lukImpT t₂ t₂) ∈ X.comp 2 :=
                ht₂2.resolve_left fun ⟨h, _⟩ ↦ hneq h
              exact Or.inr ⟨t₂, h20, h21, h22⟩
            · exact Or.inr ⟨t₁, h10, h11, h12⟩
  have hInvG_sound : ∀ {X}, ThreeDeriv G true Set.univ X → InvG X := by
    intro X d
    induction d with
    | @id φ _ => exact Or.inl ⟨φ, le_rfl⟩
    | weaken ν _ _ ih => exact hInvG_mono (ThreeSequent.le_insert _ _ _) ih
    | cut ν₁ ν₂ hneq _ _ _ _ ih₁ ih₂ => exact hInvG_cut hneq ih₁ ih₂
    | @rule ctx r σ hr _ _ _ ih =>
      have hf₁_sub : f₁.subst σ = lukImpT (σ 0) (σ 0) := by
        dsimp only [f₁]; rw [lukImpT_def, subst_mkBinaryTerm, subst_var_apply]
      have hf₂_sub : f₂.subst σ = lukDisjT (lukImpT (σ 0) (σ 0)) (lukImpT (σ 0) (σ 0)) := by
        dsimp only [f₂]; rw [lukDisjT_def, subst_mkBinaryTerm, hf₁_sub]
      have hf₃_sub : f₃.subst σ = lukNegT (lukImpT (σ 0) (σ 0)) := by
        dsimp only [f₃]; rw [lukNegT_def, subst_mkUnaryTerm, hf₁_sub]
      rcases hr with rfl | rfl
      · have ih0 := ih (ThreeSequent.singleton 0 f₃)
          (mem_premises_mkThreeRule_iff.mpr List.mem_cons_self)
        have ih1 := ih (ThreeSequent.singleton 1 f₃)
          (mem_premises_mkThreeRule_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [ThreeSequent.mapSubst_singleton, ← ThreeSequent.insert_eq_sup_singleton] at ih0 ih1
        exact hInvG_mono le_sup_left (hInvG_cut (by decide) ih0 ih1)
      · have ih0 := ih (ThreeSequent.singleton 2 f₁)
          (mem_premises_mkThreeRule_iff.mpr List.mem_cons_self)
        rw [ThreeSequent.mapSubst_singleton, hf₁_sub,
          ← ThreeSequent.insert_eq_sup_singleton] at ih0
        rcases ih0 with ⟨ψ, hψ⟩ | ⟨t, ht0, ht1, ht2⟩
        · by_cases heq : ψ = lukImpT (σ 0) (σ 0)
          · subst heq
            have hmem1 : lukImpT (σ 0) (σ 0) ∈ ctx.comp 1 :=
              mem_comp_of_idSeq_le_insert hψ (by decide)
            refine Or.inr ⟨σ 0, ThreeSequent.mem_comp_sup_iff.mpr (Or.inr ?_),
              ThreeSequent.mem_comp_sup_iff.mpr (Or.inl hmem1),
              ThreeSequent.mem_comp_sup_iff.mpr (Or.inr ?_)⟩
            · rw [conclusion_mkThreeRule, ThreeSequent.mem_comp_mapSubst_iff]
              exact ⟨f₁, by rw [ThreeSequent.comp_triple_zero]; exact Finset.mem_singleton_self _,
                hf₁_sub⟩
            · rw [conclusion_mkThreeRule, ThreeSequent.mem_comp_mapSubst_iff]
              exact ⟨f₂, by rw [ThreeSequent.comp_triple_two]; exact Finset.mem_singleton_self _,
                hf₂_sub⟩
          · exact hInvG_mono le_sup_left (Or.inl ⟨ψ, idSeq_le_of_le_insert_ne hψ heq⟩)
        · rw [ThreeSequent.mem_comp_insert_iff] at ht0 ht1 ht2
          have h0 : lukImpT t t ∈ ctx.comp 0 := ht0.resolve_left fun ⟨h, _⟩ ↦ by cases h
          have h1 : lukImpT t t ∈ ctx.comp 1 := ht1.resolve_left fun ⟨h, _⟩ ↦ by cases h
          have h2 : lukDisjT (lukImpT t t) (lukImpT t t) ∈ ctx.comp 2 :=
            ht2.resolve_left fun ⟨_, h⟩ ↦ lukImp_ne_lukDisj (σ 0) (σ 0) _ _ h.symm
          exact hInvG_mono le_sup_left (Or.inr ⟨t, h0, h1, h2⟩)
  have hInvG_comp : ∀ {X}, InvG X → ThreeProvableUnbounded G false X := by
    intro X hX
    rcases hX with ⟨ψ, hψ⟩ | ⟨t, h0, h1, h2⟩
    · exact ⟨(ThreeDeriv.id (Set.mem_univ ψ)).weakenSequent hψ (Set.subset_univ _)⟩
    · let φ := lukImpT t t
      let ψ := lukDisjT φ φ
      let ctx : ThreeSequent (logicLanguage .lukasiewicz) ℕ := ThreeSequent.triple {φ} {φ} ∅
      let σ : ℕ → (logicLanguage .lukasiewicz).Term ℕ := fun _ ↦ t
      have hf₁_sub : f₁.subst σ = φ := by
        dsimp only [f₁, φ, σ]; rw [lukImpT_def, subst_mkBinaryTerm, subst_var_apply]
      have hf₂_sub : f₂.subst σ = ψ := by
        dsimp only [f₂, ψ]; rw [lukDisjT_def, subst_mkBinaryTerm, hf₁_sub]
      have hprem_eq : ctx ⊔ (ThreeSequent.singleton 2 f₁).mapSubst σ = ThreeSequent.idSeq φ := by
        rw [ThreeSequent.ext_mem_iff]; intro ν ξ
        rw [ThreeSequent.mem_comp_sup_iff, ThreeSequent.mem_comp_mapSubst_iff,
          ThreeSequent.comp_idSeq, Finset.mem_singleton]
        fin_cases ν
        · change (ξ ∈ ({φ} : Finset _) ∨ ∃ a ∈ (ThreeSequent.singleton 2 f₁).comp 0,
            a.subst σ = ξ) ↔ ξ = φ
          simp [ThreeSequent.mem_comp_singleton_iff]
        · change (ξ ∈ ({φ} : Finset _) ∨ ∃ a ∈ (ThreeSequent.singleton 2 f₁).comp 1,
            a.subst σ = ξ) ↔ ξ = φ
          simp [ThreeSequent.mem_comp_singleton_iff]
        · change (ξ ∈ (∅ : Finset _) ∨ ∃ a ∈ (ThreeSequent.singleton 2 f₁).comp 2,
            a.subst σ = ξ) ↔ ξ = φ
          simp [ThreeSequent.mem_comp_singleton_iff, hf₁_sub, eq_comm]
      have hd_step : ThreeDeriv G false Set.univ (ctx ⊔ r₂.conclusion.mapSubst σ) :=
        ThreeDeriv.rule r₂ σ (Or.inr rfl) (Set.subset_univ _) (fun _ _ ↦ Set.subset_univ _)
          fun Y hY ↦ by
            have hYeq : Y = ThreeSequent.singleton 2 f₁ :=
              List.mem_singleton.mp (mem_premises_mkThreeRule_iff.mp hY)
            subst hYeq; rw [hprem_eq]; exact ThreeDeriv.id (Set.mem_univ φ)
      have hle : ctx ⊔ r₂.conclusion.mapSubst σ ≤ X := by
        rw [ThreeSequent.le_iff]; intro ν ξ hξ
        rw [ThreeSequent.mem_comp_sup_iff, conclusion_mkThreeRule,
          ThreeSequent.mem_comp_mapSubst_iff] at hξ
        fin_cases ν
        · rcases hξ with hξ | ⟨a, ha, rfl⟩
          · change ξ ∈ ({φ} : Finset _) at hξ
            rw [Finset.mem_singleton] at hξ; exact hξ ▸ h0
          · change a ∈ (ThreeSequent.triple {f₁} ∅ {f₂}).comp 0 at ha
            rw [ThreeSequent.comp_triple_zero, Finset.mem_singleton] at ha
            exact ha ▸ hf₁_sub ▸ h0
        · rcases hξ with hξ | ⟨a, ha, rfl⟩
          · change ξ ∈ ({φ} : Finset _) at hξ
            rw [Finset.mem_singleton] at hξ; exact hξ ▸ h1
          · change a ∈ (ThreeSequent.triple {f₁} ∅ {f₂}).comp 1 at ha
            rw [ThreeSequent.comp_triple_one] at ha; exact absurd ha (Finset.notMem_empty _)
        · rcases hξ with hξ | ⟨a, ha, rfl⟩
          · change ξ ∈ (∅ : Finset _) at hξ; exact absurd hξ (Finset.notMem_empty _)
          · change a ∈ (ThreeSequent.triple {f₁} ∅ {f₂}).comp 2 at ha
            rw [ThreeSequent.comp_triple_two, Finset.mem_singleton] at ha
            exact ha ▸ hf₂_sub ▸ h2
      exact ⟨hd_step.weakenSequent hle (Set.subset_univ _)⟩
  have hG_cutElim : ∀ X : ThreeSequent (logicLanguage .lukasiewicz) ℕ,
      ThreeProvableUnbounded G true X ↔ ThreeProvableUnbounded G false X :=
    fun X ↦ ⟨fun ⟨d⟩ ↦ hInvG_comp (hInvG_sound d), fun ⟨d⟩ ↦ ⟨d.monoCut (by simp)⟩⟩
  have hnot_f₁ : ¬ ThreeProvableUnbounded G true (ThreeSequent.singleton 2 f₁) := by
    rintro ⟨d⟩
    rcases hInvG_sound d with ⟨ψ, hψ⟩ | ⟨t, ht0, _, _⟩
    · have hm := (ThreeSequent.le_iff.mp hψ 0)
        (by rw [ThreeSequent.comp_idSeq]; exact Finset.mem_singleton_self _)
      rw [ThreeSequent.mem_comp_singleton_iff] at hm; exact absurd hm.1 (by decide)
    · rw [ThreeSequent.mem_comp_singleton_iff] at ht0; exact absurd ht0.1 (by decide)
  have hnot_der : ¬ r₁'.Derivable G true := by
    intro hder
    have hprov := hder.applyRule ⊥ Term.var fun Y hY ↦
      absurd (mem_premises_mkThreeRule_iff.mp hY) List.not_mem_nil
    rw [bot_sup_eq, conclusion_mkThreeRule, ThreeSequent.mapSubst_var] at hprov
    exact hnot_f₁ hprov
  have hG'_f₂_cut : ThreeProvableUnbounded G' true (ThreeSequent.singleton 2 f₂) := by
    have hd1 : ThreeDeriv G' true Set.univ (ThreeSequent.singleton 2 f₁) := by
      have h := ThreeDeriv.rule (R := G') (allowCut := true) (S := Set.univ) (ctx := ⊥)
        r₁' Term.var (Or.inl rfl) (Set.subset_univ _) (fun _ _ ↦ Set.subset_univ _)
        fun Y hY ↦ absurd (mem_premises_mkThreeRule_iff.mp hY) List.not_mem_nil
      rwa [bot_sup_eq, conclusion_mkThreeRule, ThreeSequent.mapSubst_var] at h
    have hd2 : ThreeDeriv G' true Set.univ (ThreeSequent.triple {f₁} ∅ {f₂}) := by
      have h := ThreeDeriv.rule (R := G') (allowCut := true) (S := Set.univ) (ctx := ⊥)
        r₂ Term.var (Or.inr rfl) (Set.subset_univ _) (fun _ _ ↦ Set.subset_univ _)
        fun Y hY ↦ by
          have hYeq : Y = ThreeSequent.singleton 2 f₁ :=
            List.mem_singleton.mp (mem_premises_mkThreeRule_iff.mp hY)
          subst hYeq; rwa [bot_sup_eq, ThreeSequent.mapSubst_var]
      rwa [bot_sup_eq, conclusion_mkThreeRule, ThreeSequent.mapSubst_var] at h
    have heq0 : ThreeSequent.triple {f₁} ∅ {f₂} = (ThreeSequent.singleton 2 f₂).insert 0 f₁ := by
      rw [ThreeSequent.ext_mem_iff]; intro ν ξ
      rw [ThreeSequent.mem_comp_insert_iff, ThreeSequent.mem_comp_singleton_iff]
      fin_cases ν <;> simp [ThreeSequent.comp_triple_zero, ThreeSequent.comp_triple_one,
        ThreeSequent.comp_triple_two]
    have hd2' : ThreeDeriv G' true Set.univ ((ThreeSequent.singleton 2 f₂).insert 0 f₁) :=
      heq0 ▸ hd2
    have hd1' : ThreeDeriv G' true Set.univ ((ThreeSequent.singleton 2 f₂).insert 2 f₁) :=
      hd1.weakenSequent (by
        rw [ThreeSequent.le_iff]; intro ν ξ hξ
        rw [ThreeSequent.mem_comp_singleton_iff] at hξ
        rw [ThreeSequent.mem_comp_insert_iff]; exact Or.inl hξ) (Set.subset_univ _)
    exact ⟨ThreeDeriv.cut 0 2 (by decide) rfl (Set.mem_univ f₁) hd2' hd1'⟩
  have hG'_f₂_nocut : ¬ ThreeProvableUnbounded G' false (ThreeSequent.singleton 2 f₂) := by
    let InvG' (X : ThreeSequent (logicLanguage .lukasiewicz) ℕ) : Prop :=
      (∃ ψ, ThreeSequent.idSeq ψ ≤ X) ∨
        (∃ t, lukImpT t t ∈ X.comp 2) ∨
        (∃ t, lukImpT t t ∈ X.comp 0 ∧ lukDisjT (lukImpT t t) (lukImpT t t) ∈ X.comp 2)
    have hInvG'_sound : ∀ {X}, ThreeDeriv G' false Set.univ X → InvG' X := by
      intro X d
      induction d with
      | @id φ _ => exact Or.inl ⟨φ, le_rfl⟩
      | @weaken X' ν φ _ _ ih =>
        have hle := ThreeSequent.le_insert X' ν φ
        rcases ih with ⟨ψ, hψ⟩ | ⟨t, ht⟩ | ⟨t, h0, h2⟩
        · exact Or.inl ⟨ψ, hψ.trans hle⟩
        · exact Or.inr (Or.inl ⟨t, ThreeSequent.le_iff.mp hle 2 ht⟩)
        · exact Or.inr (Or.inr ⟨t, ThreeSequent.le_iff.mp hle 0 h0,
            ThreeSequent.le_iff.mp hle 2 h2⟩)
      | cut _ _ _ hcut => cases hcut
      | @rule ctx r σ hr _ _ _ _ =>
        have hf₁_sub : f₁.subst σ = lukImpT (σ 0) (σ 0) := by
          dsimp only [f₁]; rw [lukImpT_def, subst_mkBinaryTerm, subst_var_apply]
        have hf₂_sub : f₂.subst σ = lukDisjT (lukImpT (σ 0) (σ 0)) (lukImpT (σ 0) (σ 0)) := by
          dsimp only [f₂]; rw [lukDisjT_def, subst_mkBinaryTerm, hf₁_sub]
        rcases hr with rfl | rfl
        · refine Or.inr (Or.inl ⟨σ 0, ThreeSequent.mem_comp_sup_iff.mpr (Or.inr ?_)⟩)
          rw [conclusion_mkThreeRule, ThreeSequent.mem_comp_mapSubst_iff]
          exact ⟨f₁, ThreeSequent.mem_comp_singleton_iff.mpr ⟨rfl, rfl⟩, hf₁_sub⟩
        · refine Or.inr (Or.inr ⟨σ 0, ThreeSequent.mem_comp_sup_iff.mpr (Or.inr ?_),
            ThreeSequent.mem_comp_sup_iff.mpr (Or.inr ?_)⟩)
          · rw [conclusion_mkThreeRule, ThreeSequent.mem_comp_mapSubst_iff]
            exact ⟨f₁, by rw [ThreeSequent.comp_triple_zero]; exact Finset.mem_singleton_self _,
              hf₁_sub⟩
          · rw [conclusion_mkThreeRule, ThreeSequent.mem_comp_mapSubst_iff]
            exact ⟨f₂, by rw [ThreeSequent.comp_triple_two]; exact Finset.mem_singleton_self _,
              hf₂_sub⟩
    rintro ⟨d⟩
    rcases hInvG'_sound d with ⟨ψ, hψ⟩ | ⟨t, ht2⟩ | ⟨t, ht0, _⟩
    · have hm := (ThreeSequent.le_iff.mp hψ 0)
        (by rw [ThreeSequent.comp_idSeq]; exact Finset.mem_singleton_self _)
      rw [ThreeSequent.mem_comp_singleton_iff] at hm; exact absurd hm.1 (by decide)
    · rw [ThreeSequent.mem_comp_singleton_iff] at ht2
      exact lukImp_ne_lukDisj t t f₁ f₁ ht2.2
    · rw [ThreeSequent.mem_comp_singleton_iff] at ht0; exact absurd ht0.1 (by decide)
  exact ⟨hstream, hG_valid, hG_cutElim, hnot_der, hnot_f₁, hG'_f₂_cut, hG'_f₂_nocut⟩

/-- Minimal propositional language with a single nullary constant and no other symbols. -/
@[expose] def oneConstLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | _ + 1 => Empty
  Relations _ := Empty

/-- Canonical `Fin 3`-algebra structure for `oneConstLang`, interpreting the constant as `1`. -/
instance instOneConstLangStructure : oneConstLang.Structure (Fin 3) where
  funMap {n} f _ :=
    match n, f with
    | 0, () => valHalf
    | _ + 1, e => nomatch e
  RelMap {_} r _ := Empty.elim r

/-- Three-valued logical matrix over `oneConstLang` with designated set `desOne = {2}`. -/
def oneConstMatrix : LogicalMatrix oneConstLang (Fin 3) where
  designated := desOne

/-- Definitional unfolding of `oneConstMatrix`. -/
theorem oneConstMatrix_def : oneConstMatrix = ⟨desOne⟩ := by rfl

/-- Designated truth-value set of `oneConstMatrix`. -/
@[simp, grind =]
theorem oneConstMatrix_designated : oneConstMatrix.designated = desOne := by rfl

private theorem oneConstTerm_cases (φ : oneConstLang.Term ℕ) :
    (∃ p : ℕ, φ = Term.var p) ∨
      φ = Term.func (L := oneConstLang) (l := 0) () Fin.elim0 := by
  cases φ with
  | var p => exact Or.inl ⟨p, rfl⟩
  | @func n f ts =>
    cases n with
    | zero =>
      cases f
      exact Or.inr (congrArg (Term.func (L := oneConstLang) (l := 0) ())
        (funext fun i ↦ Fin.elim0 i))
    | succ m => exact Empty.elim f

private theorem oneConst_subst (σ : ℕ → oneConstLang.Term ℕ) :
    (Term.func (L := oneConstLang) (l := 0) () Fin.elim0).subst σ =
      Term.func (L := oneConstLang) (l := 0) () Fin.elim0 := by
  dsimp only [Term.subst]
  exact congrArg (Term.func (L := oneConstLang) (l := 0) ()) (funext fun i ↦ Fin.elim0 i)

private theorem oneConst_realize (v : ℕ → Fin 3) :
    (Term.func (L := oneConstLang) (l := 0) () Fin.elim0).realize v = valHalf := rfl

/-- Without rule validity of `G`, a single `(P2)` streamlining step from a 3-labelled calculus
`G` that is sound and complete for `oneConstMatrix` can yield a calculus `G'` that derives
`∅ ▹ ∅` and therefore fails to axiomatize `oneConstMatrix`. -/
theorem threeLabelledStreamlining_without_validity_counterexample :
    let c : oneConstLang.Term ℕ := Term.func (L := oneConstLang) (l := 0) () Fin.elim0
    let r₁ : ThreeRuleSchema oneConstLang ℕ :=
      mkThreeRule [] (ThreeSequent.triple {c} {c} ∅)
    let r₂ : ThreeRuleSchema oneConstLang ℕ :=
      mkThreeRule [ThreeSequent.singleton 2 c] (ThreeSequent.singleton 1 c)
    let r₃ : ThreeRuleSchema oneConstLang ℕ :=
      mkThreeRule [ThreeSequent.singleton 1 c] ⊥
    let r₂' : ThreeRuleSchema oneConstLang ℕ :=
      mkThreeRule [] (ThreeSequent.singleton 1 c)
    let G : Set (ThreeRuleSchema oneConstLang ℕ) := {r₁, r₂, r₃}
    let G' : Set (ThreeRuleSchema oneConstLang ℕ) := {r₁, r₂', r₃}
    ThreeStreamlines G G' ∧
      ¬ r₃.Valid ∧
      threeLabelledConseq G oneConstMatrix.designated = oneConstMatrix.setSetRel ℕ ∧
      threeLabelledConseq G' oneConstMatrix.designated ∅ ∅ ∧
      ¬ oneConstMatrix.setSetRel ℕ ∅ ∅ ∧
      threeLabelledConseq G' oneConstMatrix.designated ≠ oneConstMatrix.setSetRel ℕ := by
  classical
  intro c r₁ r₂ r₃ r₂' G G'
  have hr₂'_valid : r₂'.Valid := mkThreeRule_valid fun v _ ↦ oneConst_realize v
  have hr₃_not_valid : ¬ r₃.Valid := by
    intro hv
    refine ThreeSequent.not_satisfies_bot (fun _ ↦ 0)
      (hv (fun _ ↦ 0) fun Y hY ↦ ?_)
    have hYeq : Y = ThreeSequent.singleton 1 c :=
      List.mem_singleton.mp (mem_premises_mkThreeRule_iff.mp hY)
    subst hYeq
    rw [ThreeSequent.satisfies_singleton_iff]
    exact oneConst_realize _
  have hr₂_notMem : r₂ ∉ ({r₁, r₃} : Set (ThreeRuleSchema oneConstLang ℕ)) := by
    rintro (h | h)
    · have hc := congrArg ThreeRuleSchema.conclusion h
      exact false_of_seq_eq hc.symm 0 c
        (by rw [conclusion_mkThreeRule, ThreeSequent.comp_triple_zero]
            exact Finset.mem_singleton_self _)
        (by rw [conclusion_mkThreeRule, ThreeSequent.mem_comp_singleton_iff]
            rintro ⟨h0, _⟩; cases h0)
    · have hc := congrArg ThreeRuleSchema.conclusion h
      exact false_of_seq_eq hc 1 c
        (by rw [conclusion_mkThreeRule, ThreeSequent.mem_comp_singleton_iff]; exact ⟨rfl, rfl⟩)
        (by rw [conclusion_mkThreeRule, ThreeSequent.comp_bot]; exact Finset.notMem_empty _)
  have hssub : r₂'.premises ⊂ r₂.premises := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun Y hY ↦ absurd (mem_premises_mkThreeRule_iff.mp hY) List.not_mem_nil, fun heq ↦ ?_⟩
    have hm : ThreeSequent.singleton 2 c ∈ r₂'.premises :=
      heq ▸ mem_premises_mkThreeRule_iff.mpr List.mem_cons_self
    exact List.not_mem_nil (mem_premises_mkThreeRule_iff.mp hm)
  have hstream : ThreeStreamlines G G' := by
    have hG_eq : G = insert r₂ {r₁, r₃} := Set.insert_comm r₁ r₂ {r₃}
    have hG'_eq : G' = insert r₂' {r₁, r₃} := Set.insert_comm r₁ r₂' {r₃}
    rw [hG_eq, hG'_eq]
    exact stepP2_cons (r' := r₂') hr₂_notMem rfl hssub hr₂'_valid (.refl _)
  let InvB (X : ThreeSequent oneConstLang ℕ) : Prop :=
    (∃ φ, ThreeSequent.idSeq φ ≤ X) ∨ c ∈ X.comp 0
  have hInvB_mono {X Y : ThreeSequent oneConstLang ℕ} (hle : X ≤ Y) (hX : InvB X) : InvB Y :=
    hX.elim (fun ⟨φ, hφ⟩ ↦ Or.inl ⟨φ, hφ.trans hle⟩)
      fun hc ↦ Or.inr (ThreeSequent.le_iff.mp hle 0 hc)
  have hInvB_sound : ∀ {X}, ThreeDeriv G true Set.univ X → InvB X := by
    intro X d
    induction d with
    | @id φ _ => exact Or.inl ⟨φ, le_rfl⟩
    | weaken ν _ _ ih => exact hInvB_mono (ThreeSequent.le_insert _ _ _) ih
    | @cut _ ν₁ ν₂ hneq φ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨ψ₁, hψ₁⟩ | hc₁
      · by_cases heq : ψ₁ = φ
        · subst heq; rwa [ThreeSequent.insert_of_mem (mem_comp_of_idSeq_le_insert hψ₁ hneq.symm)]
            at ih₂
        · exact Or.inl ⟨ψ₁, idSeq_le_of_le_insert_ne hψ₁ heq⟩
      · rcases ih₂ with ⟨ψ₂, hψ₂⟩ | hc₂
        · by_cases heq : ψ₂ = φ
          · subst heq
            exact Or.inr (ThreeSequent.insert_of_mem (mem_comp_of_idSeq_le_insert hψ₂ hneq) ▸ hc₁)
          · exact Or.inl ⟨ψ₂, idSeq_le_of_le_insert_ne hψ₂ heq⟩
        · rw [ThreeSequent.mem_comp_insert_iff] at hc₁ hc₂
          rcases hc₁ with ⟨h0, _⟩ | hc₁
          · exact Or.inr (hc₂.resolve_left fun ⟨h0', _⟩ ↦ hneq (h0.symm.trans h0'))
          · exact Or.inr hc₁
    | @rule ctx r σ hr _ _ _ ih =>
      have hdrop {ν : Fin 3} (hν : ν ≠ 0) (h : InvB (ctx.insert ν c)) : InvB ctx := by
        rcases h with ⟨ψ, hψ⟩ | hc
        · by_cases heq : ψ = c
          · subst heq; exact Or.inr (mem_comp_of_idSeq_le_insert hψ hν.symm)
          · exact Or.inl ⟨ψ, idSeq_le_of_le_insert_ne hψ heq⟩
        · rw [ThreeSequent.mem_comp_insert_iff] at hc
          exact Or.inr (hc.resolve_left fun ⟨h0, _⟩ ↦ hν h0.symm)
      rcases hr with rfl | rfl | rfl
      · refine Or.inr (ThreeSequent.mem_comp_sup_iff.mpr (Or.inr ?_))
        rw [conclusion_mkThreeRule, ThreeSequent.mem_comp_mapSubst_iff]
        exact ⟨c, by rw [ThreeSequent.comp_triple_zero]; exact Finset.mem_singleton_self _,
          oneConst_subst σ⟩
      · have ih0 := ih (ThreeSequent.singleton 2 c)
          (mem_premises_mkThreeRule_iff.mpr List.mem_cons_self)
        rw [ThreeSequent.mapSubst_singleton, oneConst_subst,
          ← ThreeSequent.insert_eq_sup_singleton] at ih0
        exact hInvB_mono le_sup_left (hdrop (by decide) ih0)
      · have ih0 := ih (ThreeSequent.singleton 1 c)
          (mem_premises_mkThreeRule_iff.mpr List.mem_cons_self)
        rw [ThreeSequent.mapSubst_singleton, oneConst_subst,
          ← ThreeSequent.insert_eq_sup_singleton] at ih0
        exact hInvB_mono le_sup_left (hdrop (by decide) ih0)
  have hG_ax : threeLabelledConseq G oneConstMatrix.designated = oneConstMatrix.setSetRel ℕ := by
    rw [oneConstMatrix_designated]; ext Γ Δ
    rw [threeLabelledConseq_desOne_iff, LogicalMatrix.setSetRel_iff, oneConstMatrix_designated]
    constructor
    · rintro ⟨Γ₀, Δ₀, hΓ₀, hΔ₀, ⟨d⟩⟩ v hv
      rcases hInvB_sound d with ⟨φ, hφ⟩ | hc
      · have hφΓ : φ ∈ Γ := hΓ₀ (Finset.mem_coe.mpr
          (by have hm := (ThreeSequent.le_iff.mp hφ 0)
                (by rw [ThreeSequent.comp_idSeq]; exact Finset.mem_singleton_self _)
              rwa [ThreeSequent.comp_triple_zero] at hm))
        have hφΔ : φ ∈ Δ := hΔ₀ (Finset.mem_coe.mpr
          (by have hm := (ThreeSequent.le_iff.mp hφ 2)
                (by rw [ThreeSequent.comp_idSeq]; exact Finset.mem_singleton_self _)
              rwa [ThreeSequent.comp_triple_two] at hm))
        exact ⟨φ, hφΔ, hv φ hφΓ⟩
      · rw [ThreeSequent.comp_triple_zero] at hc
        have hcv := hv c (hΓ₀ (Finset.mem_coe.mpr hc))
        rw [oneConst_realize, mem_desOne_iff] at hcv
        exact absurd hcv (by decide)
    · intro hsem
      by_cases hcΓ : c ∈ Γ
      · refine ⟨{c}, ∅, by simpa using hcΓ, by simp, ?_⟩
        have hd := ThreeDeriv.rule (R := G) (allowCut := true) (S := Set.univ) (ctx := ⊥)
          r₁ Term.var (Or.inl rfl) (Set.subset_univ _) (fun _ _ ↦ Set.subset_univ _)
          fun Y hY ↦ absurd (mem_premises_mkThreeRule_iff.mp hY) List.not_mem_nil
        rw [bot_sup_eq, conclusion_mkThreeRule, ThreeSequent.mapSubst_var] at hd
        exact ⟨hd⟩
      · by_cases hov : ∃ φ, φ ∈ Γ ∧ φ ∈ Δ
        · rcases hov with ⟨φ, hφΓ, hφΔ⟩
          refine ⟨{φ}, {φ}, by simpa using hφΓ, by simpa using hφΔ, ?_⟩
          have heq : ThreeSequent.triple {φ} {φ} {φ} = ThreeSequent.idSeq φ := by
            rw [ThreeSequent.ext_mem_iff]; intro ν ξ
            fin_cases ν <;> simp [ThreeSequent.comp_triple_zero, ThreeSequent.comp_triple_one,
              ThreeSequent.comp_triple_two, ThreeSequent.comp_idSeq]
          rw [heq]; exact ⟨ThreeDeriv.id (Set.mem_univ φ)⟩
        · push Not at hov
          let v : ℕ → Fin 3 := fun p ↦ if (Term.var p : oneConstLang.Term ℕ) ∈ Γ then valOne else 0
          obtain ⟨δ, hδΔ, hδD⟩ := hsem v fun γ hγ ↦ by
            rcases oneConstTerm_cases γ with ⟨p, rfl⟩ | rfl
            · simp [v, hγ]
            · exact absurd hγ hcΓ
          rcases oneConstTerm_cases δ with ⟨p, rfl⟩ | rfl
          · have hnp : (Term.var p : oneConstLang.Term ℕ) ∉ Γ := fun h ↦ hov _ h hδΔ
            simp [v, hnp, mem_desOne_iff, valOne_eq] at hδD
          · rw [oneConst_realize, mem_desOne_iff] at hδD
            exact absurd hδD (by decide)
  have hG'_empty : threeLabelledConseq G' oneConstMatrix.designated ∅ ∅ := by
    rw [oneConstMatrix_designated, threeLabelledConseq_desOne_iff]
    refine ⟨∅, ∅, by simp, by simp, ?_⟩
    rw [ThreeSequent.triple_empty]
    have hd2' : ThreeDeriv G' true Set.univ (ThreeSequent.singleton 1 c) := by
      have h := ThreeDeriv.rule (R := G') (allowCut := true) (S := Set.univ) (ctx := ⊥)
        r₂' Term.var (Or.inr (Or.inl rfl)) (Set.subset_univ _) (fun _ _ ↦ Set.subset_univ _)
        fun Y hY ↦ absurd (mem_premises_mkThreeRule_iff.mp hY) List.not_mem_nil
      rwa [bot_sup_eq, conclusion_mkThreeRule, ThreeSequent.mapSubst_var] at h
    have hd3 : ThreeDeriv G' true Set.univ ⊥ := by
      have h := ThreeDeriv.rule (R := G') (allowCut := true) (S := Set.univ) (ctx := ⊥)
        r₃ Term.var (Or.inr (Or.inr rfl)) (Set.subset_univ _) (fun _ _ ↦ Set.subset_univ _)
        fun Y hY ↦ by
          have hYeq : Y = ThreeSequent.singleton 1 c :=
            List.mem_singleton.mp (mem_premises_mkThreeRule_iff.mp hY)
          subst hYeq; rwa [bot_sup_eq, ThreeSequent.mapSubst_var]
      rwa [bot_sup_eq, conclusion_mkThreeRule, ThreeSequent.mapSubst_bot] at h
    exact ⟨hd3⟩
  have hM_not_empty : ¬ oneConstMatrix.setSetRel ℕ ∅ ∅ := fun h ↦
    let ⟨_, hδ, _⟩ := (LogicalMatrix.setSetRel_iff ..).mp h (fun _ ↦ 0) fun _ ↦ False.elim; hδ
  exact ⟨hstream, hr₃_not_valid, hG_ax, hG'_empty, hM_not_empty, fun heq ↦
    hM_not_empty (heq ▸ hG'_empty)⟩

end ErratumThreeLabelledStreamlining

end Papers.arxiv_2401_03274
