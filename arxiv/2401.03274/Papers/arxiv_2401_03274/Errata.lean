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

public import Papers.arxiv_2401_03274.MonadicThreeValued
public import Papers.arxiv_2401_03274.NonMonadicDisj

/-!
# Counterexamples and Sharp Repairs for Compiled-Source Discrepancies (Errata 1–2)

Formalizes compiling genuine-carrier counterexamples and sharp repairs for the first two
discrepancies documented in `Papers/arxiv_2401_03274/README.md` (`## Formalization Notes`,
`arXiv:2401.03274v1`), under standard Lean axioms (see `ErrataLabelled.lean` for items 3–5):

1. **Monadicity of $\mathbf{L_8}$** (`CaseStudies.tex`, lines 1224–1228): while depth-1
   $p \bullet_8 p$ fails to separate `0` and `1` (`l8_depthOne_not_separator`), the depth-2
   schema $(p \bullet_8 p) \bullet_8 p$ separates `1` and `0`, making `logicMatrix .l8` monadic
   and directly axiomatizable by `monadicThreeValCalculus` (`l8_monadicThreeValCalculus`).
2. **Streamlining `(S5)` substitution quantifier** (`MultipleConclusionCalculi.tex`, Theorem
   `\label{the:streamlining}`, lines 1093–1100): quantifying only over $\sigma : P \to
   \mathrm{subf}(\Delta)$ permits deleting $r_0 = (\{\neg^2 p\}, \{p\})$ while breaking
   $\Theta$-analyticity (`s5_literal_quantifier_satisfied`, `s5_erased_not_thetaAnalytic`).
-/

public section

universe w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

private theorem subst_var_apply {L : Language.{_, _}} {α β : Type*} (x : α)
    (σ : α → L.Term β) : (Term.var x).subst σ = σ x := rfl

/-! ### 1. Monadicity and Finite Analytic Axiomatization of Pałasińska's `L8` -/

section ErratumL8

/-- Binary connective term `φ •_8 ψ` in `logicLanguage .l8`. -/
abbrev l8Bullet {α : Type*} (t₁ t₂ : (logicLanguage .l8).Term α) :
    (logicLanguage .l8).Term α :=
  mkBinaryTerm (tag := .l8) .bullet (by decide) t₁ t₂

/-- The depth-1 unary term `p •_8 p` fails to separate `0` and `1` in `logicMatrix .l8`. -/
theorem l8_depthOne_not_separator :
    let sep₁ : (logicLanguage .l8).Term Unit := l8Bullet (Term.var ()) (Term.var ())
    ¬ (logicMatrix .l8).IsSeparator sep₁ valZero valHalf := by
  intro sep₁ hsep
  simp only [sep₁, LogicalMatrix.isSeparator_iff_not_iff, logicMatrix_designated,
    logicDesignated_l8, mem_desOne_iff, realize_mkBinaryTerm, Term.realize_var, valZero_eq,
    valHalf_eq, valOne_eq] at hsep
  exact hsep (by decide)

/-- The depth-2 unary separator `(p •_8 p) •_8 p` for `logicMatrix .l8`. -/
@[expose] def l8Separator : (logicLanguage .l8).Term Unit :=
  l8Bullet (l8Bullet (Term.var ()) (Term.var ())) (Term.var ())

/-- Definitional unfolding of `l8Separator`. -/
theorem l8Separator_def :
    l8Separator = l8Bullet (l8Bullet (Term.var ()) (Term.var ())) (Term.var ()) := rfl

/-- `l8Separator` separates `1` and `0` in `logicMatrix .l8`. -/
theorem l8Separator_isSeparator :
    (logicMatrix .l8).IsSeparator l8Separator valHalf valZero := by
  rw [LogicalMatrix.isSeparator_iff_not_iff, logicMatrix_designated, logicDesignated_l8,
    l8Separator_def]
  simp only [mem_desOne_iff, realize_mkBinaryTerm, Term.realize_var, valHalf_eq, valZero_eq,
    valOne_eq]
  decide

/-- Pałasińska's `logicMatrix .l8` is monadic, separated by `{p, (p •_8 p) •_8 p}`. -/
theorem l8_isMonadic :
    (logicMatrix .l8).Separates {Term.var (), l8Separator} ∧ (logicMatrix .l8).IsMonadic := by
  have hD : (logicMatrix .l8).designated = {valOne} :=
    (logicMatrix_designated .l8).trans (logicDesignated_l8.trans desOne_def)
  have hU : ({valOne, valHalf, valZero} : Set (Fin 3)) = Set.univ := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases x <;> decide
  have hiff := isMonadic_iff_exists_separator hD hU
  exact ⟨hiff.1 l8Separator l8Separator_isSeparator,
    hiff.2.mpr ⟨l8Separator, l8Separator_isSeparator⟩⟩

/-- Applying the Section 5.1 monadic recipe to `logicMatrix .l8` with `l8Separator` produces a
finite, finitary, adequate, `{p, (p •_8 p) •_8 p}`-analytic $\textsc{Set-Set}$ calculus. -/
theorem l8_monadicThreeValCalculus (P : Type w) [Infinite P] :
    let R := monadicThreeValCalculus (logicMatrix .l8) valOne l8Separator P
    R.schemas.Finite ∧ R.IsFinitary ∧ R.AdequateForMatrix (logicMatrix .l8) ∧
      R.IsThetaAnalytic {Term.var (), l8Separator} := by
  have hD : (logicMatrix .l8).designated = {valOne} :=
    (logicMatrix_designated .l8).trans (logicDesignated_l8.trans desOne_def)
  have hU : ({valOne, valHalf, valZero} : Set (Fin 3)) = Set.univ := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases x <;> decide
  have h := monadicThreeValCalculus_complete_analytic hD hU l8Separator_isSeparator P
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end ErratumL8

/-! ### 2. Streamlining `(S5)` Substitution Quantifier Counterexample -/

section ErratumS5

/-- Negation term constructor in `logicLanguage .skNegConjDisj`. -/
abbrev skNeg {α : Type*} (t : (logicLanguage .skNegConjDisj).Term α) :
    (logicLanguage .skNegConjDisj).Term α :=
  mkUnaryTerm (tag := .skNegConjDisj) .neg (by decide) t

/-- Conjunction term constructor in `logicLanguage .skNegConjDisj`. -/
abbrev skConj {α : Type*} (t₁ t₂ : (logicLanguage .skNegConjDisj).Term α) :
    (logicLanguage .skNegConjDisj).Term α :=
  mkBinaryTerm (tag := .skNegConjDisj) .conj (by decide) t₁ t₂

/-- Disjunction term constructor in `logicLanguage .skNegConjDisj`. -/
abbrev skDisj {α : Type*} (t₁ t₂ : (logicLanguage .skNegConjDisj).Term α) :
    (logicLanguage .skNegConjDisj).Term α :=
  mkBinaryTerm (tag := .skNegConjDisj) .disj (by decide) t₁ t₂

/-- The finite separator template set `Θ = {u, ¬u, ¬²u, ¬⁴u, ¬⁶u}` for the `(S5)`
counterexample. -/
@[expose] def s5Theta : Set ((logicLanguage .skNegConjDisj).Term Unit) :=
  let u : (logicLanguage .skNegConjDisj).Term Unit := Term.var ()
  {u, skNeg u, skNeg^[2] u, skNeg^[4] u, skNeg^[6] u}

/-- The rule `r₀ = ({¬²p₀}, {p₀})` whose erasure satisfies the literal `(S5)` substitution
condition over `subf(Δ)` yet breaks `s5Theta`-analyticity. -/
@[expose] def s5RuleZero : SetSetRule (logicLanguage .skNegConjDisj) ℕ :=
  ⟨{skNeg^[2] (Term.var 0)}, {Term.var 0}⟩

/-- A sound, finitary, adequate, and `s5Theta`-analytic 16-rule calculus for
`logicMatrix .skNegConjDisj`. -/
@[expose] def s5CounterCalculus : SetSetCalculus (logicLanguage .skNegConjDisj) ℕ where
  schemas :=
    let vp : (logicLanguage .skNegConjDisj).Term ℕ := Term.var 0
    let vq : (logicLanguage .skNegConjDisj).Term ℕ := Term.var 1
    { s5RuleZero,
      ⟨{vp}, {skNeg^[4] vp}⟩,
      ⟨{vp, skNeg vp}, ∅⟩,
      ⟨{skNeg^[6] vp}, {vp}⟩,
      ⟨{vp, vq}, {skConj vp vq}⟩,
      ⟨{skConj vp vq}, {skNeg^[4] vp}⟩,
      ⟨{skConj vp vq}, {vq}⟩,
      ⟨{skNeg (skConj vp vq)}, {skNeg vp, skNeg vq}⟩,
      ⟨{skNeg vp}, {skNeg (skConj vp vq)}⟩,
      ⟨{skNeg vq}, {skNeg (skConj vp vq)}⟩,
      ⟨{vp}, {skDisj vp vq}⟩,
      ⟨{vq}, {skDisj vp vq}⟩,
      ⟨{skDisj vp vq}, {vp, vq}⟩,
      ⟨{skNeg vp, skNeg vq}, {skNeg (skDisj vp vq)}⟩,
      ⟨{skNeg (skDisj vp vq)}, {skNeg vp}⟩,
      ⟨{skNeg (skDisj vp vq)}, {skNeg vq}⟩ }

private theorem sk_subst_neg {α β : Type*} (n : ℕ)
    (t : (logicLanguage .skNegConjDisj).Term α) (σ : α → (logicLanguage .skNegConjDisj).Term β) :
    (skNeg^[n] t).subst σ = skNeg^[n] (t.subst σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', subst_mkUnaryTerm, ih]

private theorem s5CounterCalculus_isFinitary : s5CounterCalculus.IsFinitary := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl) <;> first
    | exact ⟨Set.finite_singleton _, Set.finite_singleton _⟩
    | exact ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _⟩
    | exact ⟨(Set.finite_singleton _).insert _, Set.finite_empty⟩
    | exact ⟨Set.finite_singleton _, (Set.finite_singleton _).insert _⟩

private theorem s5CounterCalculus_soundForMatrix :
    s5CounterCalculus.SoundForMatrix (logicMatrix .skNegConjDisj) := by
  intro r hr
  rw [logicMatrix_def, logicDesignated_skNegConjDisj, LogicalMatrix.setSetRel_iff]
  intro v; generalize hx0 : v 0 = x0; generalize hx1 : v 1 = x1
  dsimp only [s5CounterCalculus, s5RuleZero] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, forall_eq_or_imp, forall_eq, false_and,
      exists_eq_or_imp, exists_eq_left, exists_false, realize_mkUnaryTerm, realize_mkBinaryTerm,
      Term.realize_var, mem_desOne_iff, hx0, hx1, valOne_eq] <;>
    (fin_cases x0 <;> fin_cases x1 <;> decide)

private noncomputable def s5Val (T : Set ((logicLanguage .skNegConjDisj).Term ℕ))
    (χ : (logicLanguage .skNegConjDisj).Term ℕ) : Fin 3 :=
  have := Classical.propDecidable
  if χ ∈ T then 2 else if skNeg χ ∈ T then 0 else 1

private theorem s5Val_mem {T : Set ((logicLanguage .skNegConjDisj).Term ℕ)}
    {χ : (logicLanguage .skNegConjDisj).Term ℕ} :
    s5Val T χ ∈ (logicMatrix .skNegConjDisj).designated ↔ χ ∈ T := by
  rw [logicMatrix_designated, logicDesignated_skNegConjDisj, mem_desOne_iff]
  dsimp only [s5Val]; by_cases h1 : χ ∈ T <;> by_cases h2 : skNeg χ ∈ T <;> simp [h1, h2]

private theorem s5_sub_mem {Ω : Set ((logicLanguage .skNegConjDisj).Term ℕ)}
    {χ : (logicLanguage .skNegConjDisj).Term ℕ} (hχ : χ ∈ Term.setSubtermClosure Ω) :
    χ ∈ Term.sepSubtermClosure s5Theta Ω ∧
      skNeg χ ∈ Term.sepSubtermClosure s5Theta Ω ∧
      skNeg^[2] χ ∈ Term.sepSubtermClosure s5Theta Ω ∧
      skNeg^[4] χ ∈ Term.sepSubtermClosure s5Theta Ω := by
  have mk (n : ℕ) (hn : skNeg^[n] (Term.var () : (logicLanguage .skNegConjDisj).Term Unit) ∈
      s5Theta) : skNeg^[n] χ ∈ Term.sepSubtermClosure s5Theta Ω := by
    refine Term.mem_sepSubtermClosure_iff.mpr (Or.inr ⟨_, hn, χ, hχ, ?_⟩)
    rw [Term.applyUnary_def, sk_subst_neg]; rfl
  exact ⟨Term.setSubtermClosure_subset_sepSubtermClosure s5Theta Ω hχ,
    mk 1 (Or.inr (Or.inl rfl)), mk 2 (Or.inr (Or.inr (Or.inl rfl))),
    mk 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

private theorem s5_mem_arg {n : ℕ} {f : (logicLanguage .skNegConjDisj).Functions n} {ts}
    (i : Fin n) {Ω : Set ((logicLanguage .skNegConjDisj).Term ℕ)}
    (h : Term.func f ts ∈ Term.setSubtermClosure Ω) : ts i ∈ Term.setSubtermClosure Ω :=
  Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, Term.isSubterm_refl _⟩)) h

private theorem s5_fire {S T : Set ((logicLanguage .skNegConjDisj).Term ℕ)}
    (hu : ¬ SetSetProvableIn s5CounterCalculus S T (S \ T))
    {r : SetSetRule (logicLanguage .skNegConjDisj) ℕ} (hr : r ∈ s5CounterCalculus.schemas)
    (σ : ℕ → (logicLanguage .skNegConjDisj).Term ℕ)
    (hp : ∀ γ ∈ r.premises, γ.subst σ ∈ T) (hc : ∀ δ ∈ r.conclusions, δ.subst σ ∈ S) :
    ∃ δ ∈ r.conclusions, δ.subst σ ∈ T :=
  mem_or_notMem_of_rule hu hr σ (fun _ ⟨_, h, e⟩ ↦ e ▸ hp _ h) (fun _ ⟨_, h, e⟩ ↦ e ▸ hc _ h)

/-- `s5CounterCalculus` is adequate and `s5Theta`-analytic for `logicMatrix .skNegConjDisj`. -/
theorem s5CounterCalculus_adequate_and_analytic :
    s5CounterCalculus.AdequateForMatrix (logicMatrix .skNegConjDisj) ∧
      s5CounterCalculus.IsThetaAnalytic s5Theta := by
  have hp ⦃Φ Ψ : Set ((logicLanguage .skNegConjDisj).Term ℕ)⦄
      (hM : (logicMatrix .skNegConjDisj).setSetRel ℕ Φ Ψ) :
      SetSetProvableIn s5CounterCalculus (Term.sepSubtermClosure s5Theta (Φ ∪ Ψ)) Φ Ψ := by
    classical
    let Ω := Φ ∪ Ψ
    have hΦ := Set.subset_union_left.trans (Term.subset_setSubtermClosure Ω)
    have hΨ := Set.subset_union_right.trans (Term.subset_setSubtermClosure Ω)
    by_contra hn
    obtain ⟨T, _, hT, hF, hu⟩ := exists_bounded_partition_of_not_provableIn
      s5CounterCalculus_isFinitary
      (hΦ.trans (Term.setSubtermClosure_subset_sepSubtermClosure s5Theta Ω))
      (hΨ.trans (Term.setSubtermClosure_subset_sepSubtermClosure s5Theta Ω)) hn
    have hsub : s5CounterCalculus.schemas ⊆ s5CounterCalculus.schemas := Set.Subset.rfl
    dsimp only [s5CounterCalculus] at hsub
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
    obtain ⟨hr0, hr1, hr2, _, hc1, hc2, hc3, hc4, hc5, hc6, hd1, hd2, hd3, hd4, hd5, hd6⟩ := hsub
    have hno {χ} (hχ : χ ∈ Term.setSubtermClosure Ω) : ¬ (χ ∈ T ∧ skNeg χ ∈ T) := by
      rintro ⟨h1, h2⟩
      obtain ⟨_, hmem, _⟩ := s5_fire hu hr2 (fun _ ↦ χ)
        (fun _ h ↦ by rcases h with rfl | rfl <;> simp [subst_mkUnaryTerm, Term.subst, h1, h2])
        (fun _ h ↦ absurd h (Set.notMem_empty _))
      exact Set.notMem_empty _ hmem
    have hbin (φ ψ : (logicLanguage .skNegConjDisj).Term ℕ) :
        ∃ σ : ℕ → (logicLanguage .skNegConjDisj).Term ℕ, σ 0 = φ ∧ σ 1 = ψ :=
      ⟨fun i ↦ if i = 0 then φ else ψ, rfl, rfl⟩
    have hreal : ∀ χ ∈ Term.setSubtermClosure Ω,
        χ.realize (s5Val T ∘ Term.var) = s5Val T χ := by
      intro χ hχ
      induction χ with
      | var _ => rfl
      | @func k c ts ih =>
        match k, c with
        | 0, e | _ + 3, e => exact nomatch e
        | 1, ⟨.diam, hs⟩ => cases hs
        | 1, ⟨.neg, hs⟩ =>
          have hφ : ts 0 ∈ Term.setSubtermClosure Ω := s5_mem_arg 0 hχ
          have heq : Term.func (L := logicLanguage .skNegConjDisj) (l := 1) ⟨.neg, hs⟩ ts =
              skNeg (ts 0) := congrArg _ (funext fun i ↦ by fin_cases i; rfl)
          rw [heq, realize_mkUnaryTerm, ih 0 hφ]
          obtain ⟨s0, _, s2, s4⟩ := s5_sub_mem hφ
          have hnn : skNeg^[2] (ts 0) ∈ T ↔ ts 0 ∈ T := by
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · obtain ⟨_, rfl, h'⟩ := s5_fire hu hr0 (fun _ ↦ ts 0)
                (fun _ h' ↦ by rcases h' with rfl; rw [sk_subst_neg]; exact h)
                (fun _ h' ↦ by rcases h' with rfl; exact s0)
              exact h'
            · obtain ⟨_, rfl, h4⟩ := s5_fire hu hr1 (fun _ ↦ ts 0)
                (fun _ h' ↦ by rcases h' with rfl; exact h)
                (fun _ h' ↦ by rcases h' with rfl; rw [sk_subst_neg]; exact s4)
              obtain ⟨_, rfl, h2⟩ := s5_fire hu hr0 (fun _ ↦ skNeg^[2] (ts 0))
                (fun _ h' ↦ by
                  rcases h' with rfl
                  rw [sk_subst_neg, subst_var_apply] at h4 ⊢
                  exact h4)
                (fun _ h' ↦ by rcases h' with rfl; exact s2)
              exact h2
          dsimp only [s5Val]
          by_cases ht : ts 0 ∈ T <;> by_cases hnt : skNeg (ts 0) ∈ T
          · exact False.elim (hno hφ ⟨ht, hnt⟩)
          · have h2 : skNeg (skNeg (ts 0)) ∈ T := hnn.mpr ht
            simp only [ht, hnt, h2, ↓reduceIte]; rfl
          · simp only [ht, hnt, ↓reduceIte]; rfl
          · have h2 : skNeg (skNeg (ts 0)) ∉ T := fun hm ↦ ht (hnn.mp hm)
            simp only [ht, hnt, h2, ↓reduceIte]; rfl
        | 2, ⟨.imp, hs⟩ | 2, ⟨.bullet, hs⟩ => cases hs
        | 2, ⟨.conj, hs⟩ =>
          have hφ := s5_mem_arg 0 hχ; have hψ := s5_mem_arg 1 hχ
          have heq : Term.func (L := logicLanguage .skNegConjDisj) (l := 2) ⟨.conj, hs⟩ ts =
              skConj (ts 0) (ts 1) := congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
          rw [heq, realize_mkBinaryTerm, ih 0 hφ, ih 1 hψ]
          obtain ⟨a0, a1, a2, a4⟩ := s5_sub_mem hφ
          obtain ⟨b0, b1, _, _⟩ := s5_sub_mem hψ
          obtain ⟨c0, c1, _, _⟩ := s5_sub_mem (heq ▸ hχ)
          obtain ⟨σ, hσ0, hσ1⟩ := hbin (ts 0) (ts 1)
          have h1 : skConj (ts 0) (ts 1) ∈ T ↔ ts 0 ∈ T ∧ ts 1 ∈ T := by
            refine ⟨fun hc ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
            · obtain ⟨_, rfl, h4⟩ := s5_fire hu hc2 σ
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, hσ0, hσ1]
                  exact hc)
                (fun _ h ↦ by rcases h with rfl; rw [sk_subst_neg, subst_var_apply, hσ0]; exact a4)
              obtain ⟨_, rfl, h2⟩ := s5_fire hu hr0 (fun _ ↦ skNeg^[2] (ts 0))
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [sk_subst_neg, subst_var_apply, hσ0] at h4
                  rw [sk_subst_neg, subst_var_apply]
                  exact h4)
                (fun _ h ↦ by rcases h with rfl; exact a2)
              obtain ⟨_, rfl, hx⟩ := s5_fire hu hr0 (fun _ ↦ ts 0)
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [subst_var_apply] at h2
                  rw [sk_subst_neg, subst_var_apply]
                  exact h2)
                (fun _ h ↦ by rcases h with rfl; exact a0)
              exact hx
            · obtain ⟨_, rfl, hy⟩ := s5_fire hu hc3 σ
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, hσ0, hσ1]
                  exact hc)
                (fun _ h ↦ by rcases h with rfl; rw [subst_var_apply, hσ1]; exact b0)
              rw [subst_var_apply, hσ1] at hy; exact hy
            · obtain ⟨_, rfl, hc⟩ := s5_fire hu hc1 σ
                (fun _ h ↦ by
                  rcases h with rfl | rfl
                  · rw [subst_var_apply, hσ0]; exact h1
                  · rw [subst_var_apply, hσ1]; exact h2)
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, hσ0, hσ1]
                  exact c0)
              rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, hσ0, hσ1] at hc
              exact hc
          have h2 : skNeg (skConj (ts 0) (ts 1)) ∈ T ↔
              skNeg (ts 0) ∈ T ∨ skNeg (ts 1) ∈ T := by
            refine ⟨fun hnc ↦ ?_, fun hn' ↦ ?_⟩
            · obtain ⟨_, rfl | rfl, hx⟩ := s5_fire hu hc4 σ
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
                    hσ0, hσ1]
                  exact hnc)
                (fun _ h ↦ by
                  rcases h with rfl | rfl
                  · rw [subst_mkUnaryTerm, subst_var_apply, hσ0]; exact a1
                  · rw [subst_mkUnaryTerm, subst_var_apply, hσ1]; exact b1)
              · rw [subst_mkUnaryTerm, subst_var_apply, hσ0] at hx; exact Or.inl hx
              · rw [subst_mkUnaryTerm, subst_var_apply, hσ1] at hx; exact Or.inr hx
            · rcases hn' with hx | hy
              · obtain ⟨_, rfl, hnc⟩ := s5_fire hu hc5 σ
                  (fun _ h ↦ by
                    rcases h with rfl; rw [subst_mkUnaryTerm, subst_var_apply, hσ0]; exact hx)
                  (fun _ h ↦ by
                    rcases h with rfl
                    rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
                      hσ0, hσ1]
                    exact c1)
                rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
                  hσ0, hσ1] at hnc
                exact hnc
              · obtain ⟨_, rfl, hnc⟩ := s5_fire hu hc6 σ
                  (fun _ h ↦ by
                    rcases h with rfl; rw [subst_mkUnaryTerm, subst_var_apply, hσ1]; exact hy)
                  (fun _ h ↦ by
                    rcases h with rfl
                    rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
                      hσ0, hσ1]
                    exact c1)
                rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
                  hσ0, hσ1] at hnc
                exact hnc
          dsimp only [s5Val]
          by_cases ha : ts 0 ∈ T
          · have hna' : skNeg (ts 0) ∉ T := fun h ↦ hno hφ ⟨ha, h⟩
            by_cases hb : ts 1 ∈ T
            · have hc : skConj (ts 0) (ts 1) ∈ T := h1.mpr ⟨ha, hb⟩
              simp only [ha, hb, hc, ↓reduceIte]; rfl
            · by_cases hnb' : skNeg (ts 1) ∈ T
              · have hc : skConj (ts 0) (ts 1) ∉ T := fun h ↦ hb (h1.mp h).2
                have hnc : skNeg (skConj (ts 0) (ts 1)) ∈ T := h2.mpr (Or.inr hnb')
                simp only [ha, hb, hnb', hc, hnc, ↓reduceIte]; rfl
              · have hc : skConj (ts 0) (ts 1) ∉ T := fun h ↦ hb (h1.mp h).2
                have hnc : skNeg (skConj (ts 0) (ts 1)) ∉ T := fun h ↦
                  (h2.mp h).elim hna' hnb'
                simp only [ha, hb, hnb', hc, hnc, ↓reduceIte]; rfl
          · by_cases hna' : skNeg (ts 0) ∈ T
            · have hc : skConj (ts 0) (ts 1) ∉ T := fun h ↦ ha (h1.mp h).1
              have hnc : skNeg (skConj (ts 0) (ts 1)) ∈ T := h2.mpr (Or.inl hna')
              by_cases hb : ts 1 ∈ T
              · simp only [ha, hna', hb, hc, hnc, ↓reduceIte]; rfl
              · by_cases hnb' : skNeg (ts 1) ∈ T
                · simp only [ha, hna', hb, hnb', hc, hnc, ↓reduceIte]; rfl
                · simp only [ha, hna', hb, hnb', hc, hnc, ↓reduceIte]; rfl
            · have hc : skConj (ts 0) (ts 1) ∉ T := fun h ↦ ha (h1.mp h).1
              by_cases hb : ts 1 ∈ T
              · have hnb' : skNeg (ts 1) ∉ T := fun h ↦ hno hψ ⟨hb, h⟩
                have hnc : skNeg (skConj (ts 0) (ts 1)) ∉ T := fun h ↦
                  (h2.mp h).elim hna' hnb'
                simp only [ha, hna', hb, hc, hnc, ↓reduceIte]; rfl
              · by_cases hnb' : skNeg (ts 1) ∈ T
                · have hnc : skNeg (skConj (ts 0) (ts 1)) ∈ T := h2.mpr (Or.inr hnb')
                  simp only [ha, hna', hb, hnb', hc, hnc, ↓reduceIte]; rfl
                · have hnc : skNeg (skConj (ts 0) (ts 1)) ∉ T := fun h ↦
                    (h2.mp h).elim hna' hnb'
                  simp only [ha, hna', hb, hnb', hc, hnc, ↓reduceIte]; rfl
        | 2, ⟨.disj, hs⟩ =>
          have hφ := s5_mem_arg 0 hχ; have hψ := s5_mem_arg 1 hχ
          have heq : Term.func (L := logicLanguage .skNegConjDisj) (l := 2) ⟨.disj, hs⟩ ts =
              skDisj (ts 0) (ts 1) := congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
          rw [heq, realize_mkBinaryTerm, ih 0 hφ, ih 1 hψ]
          obtain ⟨a0, a1, _, _⟩ := s5_sub_mem hφ
          obtain ⟨b0, b1, _, _⟩ := s5_sub_mem hψ
          obtain ⟨c0, c1, _, _⟩ := s5_sub_mem (heq ▸ hχ)
          obtain ⟨σ, hσ0, hσ1⟩ := hbin (ts 0) (ts 1)
          have h1 : skDisj (ts 0) (ts 1) ∈ T ↔ ts 0 ∈ T ∨ ts 1 ∈ T := by
            refine ⟨fun hd ↦ ?_, fun h' ↦ ?_⟩
            · obtain ⟨_, rfl | rfl, hx⟩ := s5_fire hu hd3 σ
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, hσ0, hσ1]
                  exact hd)
                (fun _ h ↦ by
                  rcases h with rfl | rfl
                  · rw [subst_var_apply, hσ0]; exact a0
                  · rw [subst_var_apply, hσ1]; exact b0)
              · rw [subst_var_apply, hσ0] at hx; exact Or.inl hx
              · rw [subst_var_apply, hσ1] at hx; exact Or.inr hx
            · rcases h' with hx | hy
              · obtain ⟨_, rfl, hd⟩ := s5_fire hu hd1 σ
                  (fun _ h ↦ by rcases h with rfl; rw [subst_var_apply, hσ0]; exact hx)
                  (fun _ h ↦ by
                    rcases h with rfl
                    rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, hσ0, hσ1]
                    exact c0)
                rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, hσ0, hσ1] at hd
                exact hd
              · obtain ⟨_, rfl, hd⟩ := s5_fire hu hd2 σ
                  (fun _ h ↦ by rcases h with rfl; rw [subst_var_apply, hσ1]; exact hy)
                  (fun _ h ↦ by
                    rcases h with rfl
                    rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, hσ0, hσ1]
                    exact c0)
                rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, hσ0, hσ1] at hd
                exact hd
          have h2 : skNeg (skDisj (ts 0) (ts 1)) ∈ T ↔
              skNeg (ts 0) ∈ T ∧ skNeg (ts 1) ∈ T := by
            refine ⟨fun hnd ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
            · obtain ⟨_, rfl, hx⟩ := s5_fire hu hd5 σ
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
                    hσ0, hσ1]
                  exact hnd)
                (fun _ h ↦ by
                  rcases h with rfl; rw [subst_mkUnaryTerm, subst_var_apply, hσ0]; exact a1)
              rw [subst_mkUnaryTerm, subst_var_apply, hσ0] at hx; exact hx
            · obtain ⟨_, rfl, hy⟩ := s5_fire hu hd6 σ
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
                    hσ0, hσ1]
                  exact hnd)
                (fun _ h ↦ by
                  rcases h with rfl; rw [subst_mkUnaryTerm, subst_var_apply, hσ1]; exact b1)
              rw [subst_mkUnaryTerm, subst_var_apply, hσ1] at hy; exact hy
            · obtain ⟨_, rfl, hnd⟩ := s5_fire hu hd4 σ
                (fun _ h ↦ by
                  rcases h with rfl | rfl
                  · rw [subst_mkUnaryTerm, subst_var_apply, hσ0]; exact hx
                  · rw [subst_mkUnaryTerm, subst_var_apply, hσ1]; exact hy)
                (fun _ h ↦ by
                  rcases h with rfl
                  rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
                    hσ0, hσ1]
                  exact c1)
              rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
                hσ0, hσ1] at hnd
              exact hnd
          dsimp only [s5Val]
          by_cases ha : ts 0 ∈ T
          · have hna' : skNeg (ts 0) ∉ T := fun h ↦ hno hφ ⟨ha, h⟩
            have hd : skDisj (ts 0) (ts 1) ∈ T := h1.mpr (Or.inl ha)
            by_cases hb : ts 1 ∈ T
            · simp only [ha, hb, hd, ↓reduceIte]; rfl
            · by_cases hnb' : skNeg (ts 1) ∈ T
              · simp only [ha, hb, hnb', hd, ↓reduceIte]; rfl
              · simp only [ha, hb, hnb', hd, ↓reduceIte]; rfl
          · by_cases hna' : skNeg (ts 0) ∈ T
            · by_cases hb : ts 1 ∈ T
              · have hd : skDisj (ts 0) (ts 1) ∈ T := h1.mpr (Or.inr hb)
                simp only [ha, hna', hb, hd, ↓reduceIte]; rfl
              · have hd : skDisj (ts 0) (ts 1) ∉ T := fun h ↦ (h1.mp h).elim ha hb
                by_cases hnb' : skNeg (ts 1) ∈ T
                · have hnd : skNeg (skDisj (ts 0) (ts 1)) ∈ T := h2.mpr ⟨hna', hnb'⟩
                  simp only [ha, hna', hb, hnb', hd, hnd, ↓reduceIte]; rfl
                · have hnd : skNeg (skDisj (ts 0) (ts 1)) ∉ T := fun h ↦ hnb' (h2.mp h).2
                  simp only [ha, hna', hb, hnb', hd, hnd, ↓reduceIte]; rfl
            · by_cases hb : ts 1 ∈ T
              · have hd : skDisj (ts 0) (ts 1) ∈ T := h1.mpr (Or.inr hb)
                simp only [ha, hna', hb, hd, ↓reduceIte]; rfl
              · have hd : skDisj (ts 0) (ts 1) ∉ T := fun h ↦ (h1.mp h).elim ha hb
                by_cases hnb' : skNeg (ts 1) ∈ T
                · have hnd : skNeg (skDisj (ts 0) (ts 1)) ∉ T := fun h ↦ hna' (h2.mp h).1
                  simp only [ha, hna', hb, hnb', hd, hnd, ↓reduceIte]; rfl
                · have hnd : skNeg (skDisj (ts 0) (ts 1)) ∉ T := fun h ↦ hna' (h2.mp h).1
                  simp only [ha, hna', hb, hnb', hd, hnd, ↓reduceIte]; rfl
    obtain ⟨δ, hδ, hD⟩ := (LogicalMatrix.setSetRel_iff ..).mp hM (s5Val T ∘ Term.var)
      fun γ hγ ↦ hreal γ (hΦ hγ) ▸ s5Val_mem.mpr (hT hγ)
    exact (hF hδ).2 (s5Val_mem.mp (hreal δ (hΨ hδ) ▸ hD))
  exact ⟨(SetSetCalculus.adequateForMatrix_iff_sound_and_complete ..).mpr
      ⟨s5CounterCalculus_soundForMatrix, fun _ _ hM ↦
        (hp hM).weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩,
    (SetSetCalculus.isThetaAnalytic_iff ..).mpr fun _ _ h ↦
      hp (SetSetCalculus.sound s5CounterCalculus_soundForMatrix h)⟩

private theorem isClosedFor_subst {L : Language.{_, _}} {P : Type*} {R : SetSetCalculus L P}
    {Ψ Φ₁ Φ₂ : Set (L.Term P)} (h : Φ₁ = Φ₂) (t : RDerivTree R Φ₁) :
    (h ▸ t).IsClosedFor Ψ ↔ t.IsClosedFor Ψ := by
  subst h; rfl

private theorem fmlas_subst {L : Language.{_, _}} {P : Type*} {R : SetSetCalculus L P}
    {Φ₁ Φ₂ : Set (L.Term P)} (h : Φ₁ = Φ₂) (t : RDerivTree R Φ₁) :
    (h ▸ t).fmlas = t.fmlas := by
  subst h; rfl

private abbrev s5RuleOne : SetSetRule (logicLanguage .skNegConjDisj) ℕ :=
  ⟨{Term.var 0}, {skNeg^[4] (Term.var 0)}⟩

private abbrev s5RuleSix : SetSetRule (logicLanguage .skNegConjDisj) ℕ :=
  ⟨{skNeg^[6] (Term.var 0)}, {Term.var 0}⟩

private theorem s5RuleOne_mem :
    s5RuleOne ∈ (s5CounterCalculus.erase s5RuleZero).schemas := by
  rw [SetSetCalculus.schemas_erase]
  refine ⟨Or.inr (Or.inl rfl), fun h ↦ ?_⟩
  rw [Set.mem_singleton_iff] at h
  have hm : (Term.var 0 : (logicLanguage .skNegConjDisj).Term ℕ) ∈ s5RuleZero.premises := by
    have := congrArg SetSetRule.premises h
    dsimp only at this; rw [← this]; exact Set.mem_singleton _
  rw [s5RuleZero, Set.mem_singleton_iff] at hm; cases hm

private theorem s5RuleSix_mem :
    s5RuleSix ∈ (s5CounterCalculus.erase s5RuleZero).schemas := by
  rw [SetSetCalculus.schemas_erase]
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun h ↦ ?_⟩
  rw [Set.mem_singleton_iff] at h
  have hm : skNeg^[6] (Term.var 0 : (logicLanguage .skNegConjDisj).Term ℕ) =
      skNeg^[2] (Term.var 0) := by
    simpa [s5RuleZero] using congrArg SetSetRule.premises h
  cases congrFun (eq_of_heq (Term.func.inj (congrFun (eq_of_heq
    (Term.func.inj hm).2.2) 0)).2.2) 0

private theorem s5PremOne :
    (s5RuleOne.subst (fun _ ↦ skNeg^[2] (Term.var 0))).premises ⊆ s5RuleZero.premises := by
  intro γ hγ
  rw [SetSetRule.subst_premises, Set.mem_image] at hγ
  obtain ⟨x, hx, rfl⟩ := hγ
  rw [Set.mem_singleton_iff.mp hx]
  exact Set.mem_singleton _

private theorem s5NeOne :
    (s5RuleOne.subst (fun _ ↦ skNeg^[2] (Term.var 0))).conclusions.Nonempty :=
  ⟨skNeg^[6] (Term.var 0), SetSetRule.subst_conclusions .. ▸
    ⟨_, rfl, by dsimp only; rw [sk_subst_neg]; rfl⟩⟩

private theorem s5PremSix :
    (s5RuleSix.subst Term.var).premises ⊆ insert (skNeg^[6] (Term.var 0)) s5RuleZero.premises := by
  intro γ hγ
  rw [SetSetRule.subst_premises, Set.mem_image] at hγ
  obtain ⟨x, hx, rfl⟩ := hγ
  rw [Set.mem_singleton_iff.mp hx, Term.subst_var]
  exact Set.mem_insert _ _

private theorem s5NeSix : (s5RuleSix.subst Term.var).conclusions.Nonempty :=
  ⟨Term.var 0, SetSetRule.subst_conclusions .. ▸ ⟨_, rfl, rfl⟩⟩

private theorem s5ConcOne_eq {ψ : (logicLanguage .skNegConjDisj).Term ℕ}
    (hψ : ψ ∈ (s5RuleOne.subst (fun _ ↦ skNeg^[2] (Term.var 0))).conclusions) :
    ψ = skNeg^[6] (Term.var 0) := by
  rw [SetSetRule.subst_conclusions, Set.mem_image] at hψ
  obtain ⟨x, hx, rfl⟩ := hψ
  rw [Set.mem_singleton_iff.mp hx, sk_subst_neg]; rfl

private theorem s5ConcSix_eq {χ : (logicLanguage .skNegConjDisj).Term ℕ}
    (hχ : χ ∈ (s5RuleSix.subst Term.var).conclusions) :
    χ = Term.var 0 := by
  rw [SetSetRule.subst_conclusions, Set.mem_image] at hχ
  obtain ⟨x, hx, rfl⟩ := hχ
  rw [Set.mem_singleton_iff.mp hx]; rfl

/-- Explicit two-step derivation tree for `s5RuleZero` inside `s5CounterCalculus.erase s5RuleZero`.
-/
def s5ProofTree :
    RDerivTree (s5CounterCalculus.erase s5RuleZero) s5RuleZero.premises :=
  .expand s5RuleZero.premises s5RuleOne s5RuleOne_mem (fun _ ↦ skNeg^[2] (Term.var 0))
    s5PremOne s5NeOne fun _ hψ ↦
      (congrArg (insert · s5RuleZero.premises) (s5ConcOne_eq hψ).symm) ▸
        .expand (insert (skNeg^[6] (Term.var 0)) s5RuleZero.premises)
          s5RuleSix s5RuleSix_mem Term.var s5PremSix s5NeSix fun _ hχ ↦
            (congrArg (insert · (insert (skNeg^[6] (Term.var 0)) s5RuleZero.premises))
              (s5ConcSix_eq hχ).symm) ▸ .leaf _

/-- The literal `(S5)` quantifier (`∀ Δ, ∀ σ : P → subf(Δ), ...`) is satisfied by `s5ProofTree`
for `s5RuleZero` in `s5CounterCalculus.erase s5RuleZero`. -/
theorem s5_literal_quantifier_satisfied :
    s5ProofTree.IsClosedFor s5RuleZero.conclusions ∧
      ∀ (Δ : Set ((logicLanguage .skNegConjDisj).Term ℕ))
        (σ : ℕ → (logicLanguage .skNegConjDisj).Term ℕ),
        (∀ x, σ x ∈ Term.setSubtermClosure Δ) →
        (fun χ ↦ χ.subst σ) '' s5ProofTree.fmlas ⊆ Term.sepSubtermClosure s5Theta Δ := by
  refine ⟨?_, ?_⟩
  · dsimp only [s5ProofTree]
    rw [RDerivTree.isClosedFor_expand]
    intro ψ _
    rw [isClosedFor_subst, RDerivTree.isClosedFor_expand]
    intro χ _
    rw [isClosedFor_subst, RDerivTree.isClosedFor_leaf]
    exact ⟨Term.var 0, Set.mem_insert _ _, rfl⟩
  · rintro Δ σ hσ _ ⟨χ, hχ, rfl⟩
    have mem_iter (n : ℕ) (hn : skNeg^[n] (Term.var () :
        (logicLanguage .skNegConjDisj).Term Unit) ∈ s5Theta) :
        (skNeg^[n] (Term.var 0)).subst σ ∈ Term.sepSubtermClosure s5Theta Δ := by
      rw [sk_subst_neg]
      refine Term.mem_sepSubtermClosure_iff.mpr (Or.inr ⟨_, hn, σ 0, hσ 0, ?_⟩)
      rw [Term.applyUnary_def, sk_subst_neg]; rfl
    dsimp only [s5ProofTree] at hχ
    rw [RDerivTree.fmlas_expand, Set.mem_union, Set.mem_iUnion] at hχ
    rcases hχ with hm | ⟨ψ, hχ⟩
    · have := Set.mem_singleton_iff.mp hm; subst this
      exact mem_iter 2 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [Set.mem_iUnion] at hχ
      rcases hχ with ⟨_, hχ⟩
      rw [fmlas_subst, RDerivTree.fmlas_expand, Set.mem_union, Set.mem_iUnion] at hχ
      rcases hχ with hm' | ⟨ξ, hχ⟩
      · rcases Set.mem_insert_iff.mp hm' with rfl | hm''
        · exact mem_iter 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · have := Set.mem_singleton_iff.mp hm''; subst this
          exact mem_iter 2 (Or.inr (Or.inr (Or.inl rfl)))
      · rw [Set.mem_iUnion] at hχ
        rcases hχ with ⟨_, hχ⟩
        rw [fmlas_subst, RDerivTree.fmlas_leaf] at hχ
        rcases Set.mem_insert_iff.mp hχ with rfl | hm''
        · exact mem_iter 0 (Or.inl rfl)
        · rcases Set.mem_insert_iff.mp hm'' with rfl | hm3
          · exact mem_iter 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · have := Set.mem_singleton_iff.mp hm3; subst this
            exact mem_iter 2 (Or.inr (Or.inr (Or.inl rfl)))

private def s5Depth : (logicLanguage .skNegConjDisj).Term ℕ → ℕ
  | .func (l := 1) ⟨.neg, _⟩ ts => s5Depth (ts 0) + 1
  | _ => 0

private def s5Core : (logicLanguage .skNegConjDisj).Term ℕ → (logicLanguage .skNegConjDisj).Term ℕ
  | .func (l := 1) ⟨.neg, _⟩ ts => s5Core (ts 0)
  | t => t

@[simp] private theorem s5Depth_skNeg (t : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Depth (skNeg t) = s5Depth t + 1 := rfl

@[simp] private theorem s5Core_skNeg (t : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Core (skNeg t) = s5Core t := rfl

@[simp] private theorem s5Depth_iter (n : ℕ) (t : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Depth (skNeg^[n] t) = s5Depth t + n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, Nat.add_assoc]

@[simp] private theorem s5Core_iter (n : ℕ) (t : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Core (skNeg^[n] t) = s5Core t := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih]

@[simp] private theorem s5Depth_var (n : ℕ) :
    s5Depth (Term.var n : (logicLanguage .skNegConjDisj).Term ℕ) = 0 := rfl

@[simp] private theorem s5Core_var (n : ℕ) :
    s5Core (Term.var n : (logicLanguage .skNegConjDisj).Term ℕ) = Term.var n := rfl

@[simp] private theorem s5Depth_conj (a b : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Depth (skConj a b) = 0 := rfl

@[simp] private theorem s5Core_conj (a b : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Core (skConj a b) = skConj a b := rfl

private theorem s5Depth_mkUnary (hs) (t : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Depth (mkUnaryTerm (tag := .skNegConjDisj) .neg hs t) = s5Depth t + 1 := rfl

private theorem s5Core_mkUnary (hs) (t : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Core (mkUnaryTerm (tag := .skNegConjDisj) .neg hs t) = s5Core t := rfl

private theorem s5Depth_mkBinary_conj (hs)
    (a b : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Depth (mkBinaryTerm (tag := .skNegConjDisj) .conj hs a b) = 0 := rfl

private theorem s5Core_mkBinary_conj (hs)
    (a b : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Core (mkBinaryTerm (tag := .skNegConjDisj) .conj hs a b) =
      mkBinaryTerm (tag := .skNegConjDisj) .conj hs a b := rfl

private theorem s5Depth_mkBinary_disj (hs)
    (a b : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Depth (mkBinaryTerm (tag := .skNegConjDisj) .disj hs a b) = 0 := rfl

private theorem s5Core_mkBinary_disj (hs)
    (a b : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Core (mkBinaryTerm (tag := .skNegConjDisj) .disj hs a b) =
      mkBinaryTerm (tag := .skNegConjDisj) .disj hs a b := rfl

@[simp] private theorem s5Depth_disj (a b : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Depth (skDisj a b) = 0 := rfl

@[simp] private theorem s5Core_disj (a b : (logicLanguage .skNegConjDisj).Term ℕ) :
    s5Core (skDisj a b) = skDisj a b := rfl

/-- Yet erasing `s5RuleZero` destroys `s5Theta`-analyticity: `{x ∧ y} ⊨ {x}` is valid and
provable in `s5CounterCalculus`, while unprovable inside `Term.sepSubtermClosure s5Theta {x ∧ y, x}`
in `s5CounterCalculus.erase s5RuleZero`. -/
theorem s5_erased_not_thetaAnalytic :
    let x : (logicLanguage .skNegConjDisj).Term ℕ := Term.var 0
    let y : (logicLanguage .skNegConjDisj).Term ℕ := Term.var 1
    SetSetProvable s5CounterCalculus {skConj x y} {x} ∧
      ¬ SetSetProvableIn (s5CounterCalculus.erase s5RuleZero)
        (Term.sepSubtermClosure s5Theta ({skConj x y} ∪ {x})) {skConj x y} {x} ∧
      ¬ (s5CounterCalculus.erase s5RuleZero).IsThetaAnalytic s5Theta := by
  intro x y
  have hprov : SetSetProvable s5CounterCalculus {skConj x y} {x} := by
    refine ((SetSetCalculus.adequateForMatrix_iff_sound_and_complete ..).mp
      s5CounterCalculus_adequate_and_analytic.1).2 ?_
    rw [logicMatrix_def, logicDesignated_skNegConjDisj, LogicalMatrix.setSetRel_iff]
    intro v hv
    refine ⟨x, rfl, ?_⟩
    have := hv (skConj x y) rfl
    simp only [x, y, realize_mkBinaryTerm, Term.realize_var, mem_desOne_iff] at this ⊢
    generalize hvx : v 0 = vx at this ⊢; generalize hvy : v 1 = vy at this ⊢
    revert this; fin_cases vx <;> fin_cases vy <;> decide
  let S := Term.sepSubtermClosure s5Theta ({skConj x y} ∪ {x})
  let InS (ξ : (logicLanguage .skNegConjDisj).Term ℕ) : Prop :=
    (s5Core ξ = x ∨ s5Core ξ = y ∨ s5Core ξ = skConj x y) ∧
      (s5Depth ξ = 0 ∨ s5Depth ξ = 1 ∨ s5Depth ξ = 2 ∨ s5Depth ξ = 4 ∨ s5Depth ξ = 6)
  let B : Set ((logicLanguage .skNegConjDisj).Term ℕ) :=
    {ξ | (s5Core ξ = y ∧ (s5Depth ξ = 0 ∨ s5Depth ξ = 2 ∨ s5Depth ξ = 4 ∨ s5Depth ξ = 6)) ∨
         (s5Core ξ = skConj x y ∧ (s5Depth ξ = 0 ∨ s5Depth ξ = 4)) ∨
         (s5Core ξ = x ∧ s5Depth ξ = 4)}
  have hsub_xy : ∀ {φ : (logicLanguage .skNegConjDisj).Term ℕ},
      φ ∈ Term.setSubtermClosure ({skConj x y} ∪ {x}) →
      φ = x ∨ φ = y ∨ φ = skConj x y := by
    intro φ hφ
    obtain ⟨ψ, hψ, hs⟩ := Term.mem_setSubtermClosure_iff.mp hφ
    simp only [Set.mem_union, Set.mem_singleton_iff] at hψ
    rcases hψ with rfl | rfl
    · rcases (Term.isSubterm_func_iff _ _ _).mp hs with rfl | ⟨i, hi⟩
      · exact Or.inr (Or.inr rfl)
      · fin_cases i
        · dsimp [x, y] at hi; rw [Term.isSubterm_var_iff] at hi; exact Or.inl hi
        · dsimp [x, y] at hi; rw [Term.isSubterm_var_iff] at hi; exact Or.inr (Or.inl hi)
    · rw [Term.isSubterm_var_iff] at hs; exact Or.inl hs
  have hbase_xy : ∀ {φ : (logicLanguage .skNegConjDisj).Term ℕ},
      φ ∈ Term.setSubtermClosure ({skConj x y} ∪ {x}) →
      s5Depth φ = 0 ∧ (s5Core φ = x ∨ s5Core φ = y ∨ s5Core φ = skConj x y) := fun hφ ↦ by
    rcases hsub_xy hφ with rfl | rfl | rfl <;> simp [x, y]
  have hSin : ∀ {ξ}, ξ ∈ S → InS ξ := by
    intro ξ hξ
    rcases Term.mem_sepSubtermClosure_iff.mp hξ with hφ | ⟨θ, hθ', φ', hφ', rfl⟩
    · have hb := hbase_xy hφ; exact ⟨hb.2, Or.inl hb.1⟩
    · have hb := hbase_xy hφ'
      rw [Term.applyUnary_def]
      dsimp only [InS]
      rcases hθ' with rfl | rfl | rfl | rfl | rfl
      · rw [subst_var_apply]
        exact ⟨hb.2, Or.inl hb.1⟩
      · rw [subst_mkUnaryTerm, subst_var_apply, s5Core_mkUnary, s5Depth_mkUnary, hb.1]
        exact ⟨hb.2, Or.inr (Or.inl rfl)⟩
      · rw [sk_subst_neg, subst_var_apply, s5Core_iter, s5Depth_iter, hb.1]
        exact ⟨hb.2, Or.inr (Or.inr (Or.inl rfl))⟩
      · rw [sk_subst_neg, subst_var_apply, s5Core_iter, s5Depth_iter, hb.1]
        exact ⟨hb.2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · rw [sk_subst_neg, subst_var_apply, s5Core_iter, s5Depth_iter, hb.1]
        exact ⟨hb.2, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hB_even : ∀ {ξ}, ξ ∈ B →
      s5Depth ξ = 0 ∨ s5Depth ξ = 2 ∨ s5Depth ξ = 4 ∨ s5Depth ξ = 6 := by
    rintro ξ (⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩)
    · exact h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
  have hxy_ne : ∀ a b, skConj a b ≠ x ∧ skConj a b ≠ y ∧ skDisj a b ≠ x ∧ skDisj a b ≠ y ∧
      ∀ c d, skDisj a b ≠ skConj c d := fun a b ↦
    ⟨(fun h ↦ by dsimp only [x] at h; cases h), (fun h ↦ by dsimp only [y] at h; cases h),
     (fun h ↦ by dsimp only [x] at h; cases h), (fun h ↦ by dsimp only [y] at h; cases h),
     (fun c d h ↦ by cases h)⟩
  have hstepB : ∀ {r} (hr : r ∈ (s5CounterCalculus.erase s5RuleZero).schemas) (σ)
      (hp : ∀ γ ∈ r.premises, γ.subst σ ∈ B) (hs : ∀ δ ∈ r.conclusions, δ.subst σ ∈ S),
      ∃ δ ∈ r.conclusions, δ.subst σ ∈ B := by
    intro r hr σ hp hs
    rw [SetSetCalculus.schemas_erase] at hr
    rcases hr with ⟨hr, hne0⟩
    dsimp only [s5CounterCalculus] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact absurd rfl hne0
    · have hP := hp _ (Set.mem_singleton _); have hC := hSin (hs _ (Set.mem_singleton _))
      dsimp only [B] at hP; rw [Set.mem_ofPred_eq] at hP
      dsimp only [InS] at hC
      rw [subst_var_apply] at hP
      rw [sk_subst_neg, subst_var_apply, s5Core_iter, s5Depth_iter] at hC
      rcases hC with ⟨_, hC⟩
      rcases hP with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
      · refine ⟨_, Set.mem_singleton _, Or.inl ⟨?_, ?_⟩⟩
        · rw [sk_subst_neg, subst_var_apply, s5Core_iter]; exact hc
        · rw [sk_subst_neg, subst_var_apply, s5Depth_iter]
          rcases hd with hd | hd | hd | hd <;> rw [hd] at hC ⊢ <;> omega
      · refine ⟨_, Set.mem_singleton _, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
        · rw [sk_subst_neg, subst_var_apply, s5Core_iter]; exact hc
        · rw [sk_subst_neg, subst_var_apply, s5Depth_iter]
          rcases hd with hd | hd <;> rw [hd] at hC ⊢ <;> omega
      · rw [hd] at hC; omega
    · have h1 := hB_even (hp _ (Set.mem_insert _ _))
      have h2 := hB_even (hp _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [subst_var_apply] at h1
      rw [subst_mkUnaryTerm, subst_var_apply, s5Depth_mkUnary] at h2
      omega
    · have hP := hp _ (Set.mem_singleton _)
      dsimp only [B] at hP; rw [Set.mem_ofPred_eq] at hP
      rw [sk_subst_neg, subst_var_apply, s5Core_iter, s5Depth_iter] at hP
      rcases hP with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
      · have h0 : s5Depth (σ 0) = 0 := by omega
        exact ⟨_, Set.mem_singleton _, Or.inl ⟨by rw [subst_var_apply]; exact hc,
          Or.inl (by rw [subst_var_apply]; exact h0)⟩⟩
      · omega
      · omega
    · have hC := hSin (hs _ (Set.mem_singleton _))
      dsimp only [InS] at hC
      rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, s5Core_mkBinary_conj] at hC
      rcases hC.1 with hc | hc | hc
      · exact absurd hc (hxy_ne _ _).1
      · exact absurd hc (hxy_ne _ _).2.1
      · exact ⟨_, Set.mem_singleton _, Or.inr (Or.inl
          ⟨by rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, s5Core_mkBinary_conj]
              exact hc,
           Or.inl (by rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
             s5Depth_mkBinary_conj])⟩)⟩
    · have hP := hp _ (Set.mem_singleton _)
      dsimp only [B] at hP; rw [Set.mem_ofPred_eq] at hP
      rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, s5Core_mkBinary_conj] at hP
      have hxy' : skConj (σ 0) (σ 1) = skConj x y := by
        rcases hP with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
        · exact absurd hc (hxy_ne _ _).2.1
        · exact hc
        · exact absurd hc (hxy_ne _ _).1
      have h0 : σ 0 = x := by
        have := congrFun (eq_of_heq (Term.func.inj hxy').2.2) 0; simpa using this
      refine ⟨_, Set.mem_singleton _, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · rw [sk_subst_neg, subst_var_apply, h0, s5Core_iter]; rfl
      · rw [sk_subst_neg, subst_var_apply, h0, s5Depth_iter]; rfl
    · have hP := hp _ (Set.mem_singleton _)
      dsimp only [B] at hP; rw [Set.mem_ofPred_eq] at hP
      rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, s5Core_mkBinary_conj] at hP
      have hxy' : skConj (σ 0) (σ 1) = skConj x y := by
        rcases hP with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
        · exact absurd hc (hxy_ne _ _).2.1
        · exact hc
        · exact absurd hc (hxy_ne _ _).1
      have h1 : σ 1 = y := by
        have := congrFun (eq_of_heq (Term.func.inj hxy').2.2) 1; simpa using this
      exact ⟨_, Set.mem_singleton _, Or.inl
        ⟨by rw [subst_var_apply, h1]; rfl, Or.inl (by rw [subst_var_apply, h1]; rfl)⟩⟩
    · have hP := hB_even (hp _ (Set.mem_singleton _))
      rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
        s5Depth_mkUnary, s5Depth_mkBinary_conj] at hP
      omega
    · have hC := hSin (hs _ (Set.mem_singleton _))
      dsimp only [InS] at hC
      rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
        s5Core_mkUnary, s5Core_mkBinary_conj] at hC
      have hP := hB_even (hp _ (Set.mem_singleton _))
      rw [subst_mkUnaryTerm, subst_var_apply, s5Depth_mkUnary] at hP
      rcases hC.1 with hc | hc | hc
      · exact absurd hc (hxy_ne _ _).1
      · exact absurd hc (hxy_ne _ _).2.1
      · have h0 : σ 0 = x := by
          have := congrFun (eq_of_heq (Term.func.inj hc).2.2) 0; simpa using this
        rw [h0, show s5Depth x = 0 from rfl] at hP
        omega
    · have hC := hSin (hs _ (Set.mem_singleton _))
      dsimp only [InS] at hC
      rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
        s5Core_mkUnary, s5Core_mkBinary_conj] at hC
      have hP := hB_even (hp _ (Set.mem_singleton _))
      rw [subst_mkUnaryTerm, subst_var_apply, s5Depth_mkUnary] at hP
      rcases hC.1 with hc | hc | hc
      · exact absurd hc (hxy_ne _ _).1
      · exact absurd hc (hxy_ne _ _).2.1
      · have h1 : σ 1 = y := by
          have := congrFun (eq_of_heq (Term.func.inj hc).2.2) 1; simpa using this
        rw [h1, show s5Depth y = 0 from rfl] at hP
        omega
    · have hC := hSin (hs _ (Set.mem_singleton _))
      dsimp only [InS] at hC
      rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, s5Core_mkBinary_disj] at hC
      rcases hC.1 with hc | hc | hc
      exacts [absurd hc (hxy_ne _ _).2.2.1, absurd hc (hxy_ne _ _).2.2.2.1,
        absurd hc ((hxy_ne _ _).2.2.2.2 _ _)]
    · have hC := hSin (hs _ (Set.mem_singleton _))
      dsimp only [InS] at hC
      rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, s5Core_mkBinary_disj] at hC
      rcases hC.1 with hc | hc | hc
      exacts [absurd hc (hxy_ne _ _).2.2.1, absurd hc (hxy_ne _ _).2.2.2.1,
        absurd hc ((hxy_ne _ _).2.2.2.2 _ _)]
    · have hP := hp _ (Set.mem_singleton _)
      dsimp only [B] at hP; rw [Set.mem_ofPred_eq] at hP
      rw [subst_mkBinaryTerm, subst_var_apply, subst_var_apply, s5Core_mkBinary_disj] at hP
      rcases hP with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
      exacts [absurd hc (hxy_ne _ _).2.2.2.1, absurd hc ((hxy_ne _ _).2.2.2.2 _ _),
        absurd hc (hxy_ne _ _).2.2.1]
    · have hC := hSin (hs _ (Set.mem_singleton _))
      dsimp only [InS] at hC
      rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
        s5Core_mkUnary, s5Core_mkBinary_disj] at hC
      rcases hC.1 with hc | hc | hc
      exacts [absurd hc (hxy_ne _ _).2.2.1, absurd hc (hxy_ne _ _).2.2.2.1,
        absurd hc ((hxy_ne _ _).2.2.2.2 _ _)]
    · have hP := hB_even (hp _ (Set.mem_singleton _))
      rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
        s5Depth_mkUnary, s5Depth_mkBinary_disj] at hP
      omega
    · have hP := hB_even (hp _ (Set.mem_singleton _))
      rw [subst_mkUnaryTerm, subst_mkBinaryTerm, subst_var_apply, subst_var_apply,
        s5Depth_mkUnary, s5Depth_mkBinary_disj] at hP
      omega
  have hnot : ¬ SetSetProvableIn (s5CounterCalculus.erase s5RuleZero) S {skConj x y} {x} := by
    rw [setSetProvableIn_iff]; rintro ⟨d⟩
    have haux : ∀ {Γ Δ}, SetSetDerivIn (s5CounterCalculus.erase s5RuleZero) S Γ Δ →
        Γ ⊆ B → ∃ δ ∈ Δ, δ ∈ B := by
      intro Γ Δ d'
      induction d' with
      | overlap h => exact fun hΓB ↦ let ⟨δ, hδΓ, hδΔ⟩ := h; ⟨δ, hδΔ, hΓB hδΓ⟩
      | @step Γ Δ r σ hr hpre hS _ ih =>
        intro hΓB
        obtain ⟨δ, hδ, hδB⟩ := hstepB hr σ (fun γ hγ ↦ hΓB (hpre γ hγ)) hS
        exact ih δ hδ (Set.insert_subset hδB hΓB)
    obtain ⟨δ, hδ, hδB⟩ := haux d (Set.singleton_subset_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
    rw [Set.mem_singleton_iff.mp hδ] at hδB
    dsimp only [B] at hδB; rw [Set.mem_ofPred_eq] at hδB
    dsimp only [s5Core, s5Depth, x, y] at hδB
    rcases hδB with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hd⟩
    · cases hc
    · cases hc
    · cases hd
  have hprov_eq :
      SetSetProvable (s5CounterCalculus.erase s5RuleZero) = SetSetProvable s5CounterCalculus := by
    classical
    have ht_in : SetSetProvableIn (s5CounterCalculus.erase s5RuleZero) s5ProofTree.fmlas
        s5RuleZero.premises s5RuleZero.conclusions :=
      (exists_rProof_fmlas_subset_iff_setSetProvableIn s5ProofTree.root_subset_fmlas).mp
        ⟨s5RuleZero.premises, Set.Subset.rfl, s5ProofTree,
          s5_literal_quantifier_satisfied.1, Set.Subset.rfl⟩
    exact setSetProvable_eq_of_mutual_derivable
      (fun _ hr ↦ SetSetProvable.rule_base ((SetSetCalculus.schemas_erase .. ▸ hr).1))
      fun r hr ↦ if heq : r = s5RuleZero then
        heq ▸ ht_in.weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl
      else SetSetProvable.rule_base ((SetSetCalculus.schemas_erase ..).symm ▸ ⟨hr, heq⟩)
  exact ⟨hprov, hnot, fun ha ↦ hnot (ha _ _ (hprov_eq.symm ▸ hprov))⟩

end ErratumS5

end Papers.arxiv_2401_03274
