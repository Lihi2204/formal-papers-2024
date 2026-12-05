module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, "Towards
   Proof-Theoretic Formulation of the General Theory of Term-Forming Operators",
   arXiv:2412.01414, https://arxiv.org/abs/2412.01414, DOI:
   https://doi.org/10.1007/978-3-031-43513-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01414.NFTRussellModel

/-!
# Congruence, Unstratification Guard, and `EquivVal` Preservation for `s3Eval`

Establishes congruence, stratification-versus-unstratification characterization, `EquivVal`
invariance, and `{0, 1}` extension closure for `semTerm`, `semFormula`, `s3EvalTerm`, and
`s3EvalFormula` in the Russell-parameter non-congruence model (`Theorem 5`,
`main.tex`, line 1107, `arXiv:2412.01414`).

## Main declarations

- `semTerm_congr`, `semFormula_congr`, `s3EvalTerm_congr`, `s3EvalFormula_congr`: parameter and
  environment congruence lemmas.
- `not_isUnstrat_s3EvalTerm_of_strat`, `not_isUnstrat_s3EvalTerm_lc_iff`: characterization of
  non-unstratified evaluated values on stratified and locally closed terms.
- `s3EvalTerm_equivVal`, `s3EvalFormula_equivVal`: invariance under `EquivVal`-equivalent
  environments.
- `s3ExtClosed_s3EvalTerm`: `{0, 1}` extension-closure preservation across term evaluation.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFTRussellProperties

variable {P : Type u} {ar : P → ℕ}

mutual
  /-- Congruence of `semTerm` on occurring parameters and non-`bound` free bound variables. -/
  theorem semTerm_congr {bound : Finset ℕ} {ρ₁ ρ₂ : ℕ → ℕ} {env₁ env₂ : ℕ → Val P ar}
      (t : TFOTerm P ar) (hp : ∀ a ∈ paramsTerm t, ρ₁ a = ρ₂ a)
      (he : ∀ z ∈ freeBVarsTerm t, z ∉ bound → env₁ z = env₂ z) :
      semTerm bound ρ₁ env₁ t = semTerm bound ρ₂ env₂ t := by
    cases t with
    | bvar z =>
      rw [semTerm_bvar, semTerm_bvar]; split_ifs with h
      · rfl
      · exact congrArg SemTerm.val (he z (Finset.mem_singleton_self z) h)
    | param a => rw [semTerm_param, semTerm_param, hp a (Finset.mem_singleton_self a)]
    | tfo x ψ =>
      rw [semTerm_tfo, semTerm_tfo, SemTerm.tfo.injEq]
      exact ⟨rfl, semFormula_congr ψ hp fun z hz hzx ↦
        he z (Finset.mem_erase.mpr ⟨fun h ↦ hzx (by simp [h]), hz⟩)
          (fun h ↦ hzx (Finset.mem_insert_of_mem h))⟩

  /-- Congruence of `semFormula` on occurring parameters and non-`bound` free bound variables. -/
  theorem semFormula_congr {bound : Finset ℕ} {ρ₁ ρ₂ : ℕ → ℕ} {env₁ env₂ : ℕ → Val P ar}
      (φ : TFOFormula P ar) (hp : ∀ a ∈ paramsFormula φ, ρ₁ a = ρ₂ a)
      (he : ∀ z ∈ freeBVarsFormula φ, z ∉ bound → env₁ z = env₂ z) :
      semFormula bound ρ₁ env₁ φ = semFormula bound ρ₂ env₂ φ := by
    cases φ with
    | pred p args =>
      simp only [semFormula_pred, SemFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact semTerm_congr (args i)
        (fun a ha ↦ hp a (mem_finUnion_iff.mpr ⟨i, ha⟩))
        (fun z hz hb ↦ he z (mem_finUnion_iff.mpr ⟨i, hz⟩) hb)
    | eq t₁ t₂ =>
      simp only [semFormula_eq, SemFormula.eq.injEq]
      exact ⟨semTerm_congr t₁ (fun a ha ↦ hp a (Finset.mem_union_left _ ha))
          (fun z hz ↦ he z (Finset.mem_union_left _ hz)),
        semTerm_congr t₂ (fun a ha ↦ hp a (Finset.mem_union_right _ ha))
          (fun z hz ↦ he z (Finset.mem_union_right _ hz))⟩
    | neg ψ =>
      rw [semFormula_neg, semFormula_neg]
      exact congrArg SemFormula.neg (semFormula_congr ψ hp he)
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [semFormula_and, semFormula_or, semFormula_imp, semFormula_iff]
      congr 1
      · exact semFormula_congr ψ₁ (fun a ha ↦ hp a (Finset.mem_union_left _ ha))
          (fun z hz ↦ he z (Finset.mem_union_left _ hz))
      · exact semFormula_congr ψ₂ (fun a ha ↦ hp a (Finset.mem_union_right _ ha))
          (fun z hz ↦ he z (Finset.mem_union_right _ hz))
    | all x ψ | ex x ψ =>
      simp only [semFormula_all, semFormula_ex]
      congr 1
      exact semFormula_congr ψ hp fun z hz hzx ↦
        he z (Finset.mem_erase.mpr ⟨fun h ↦ hzx (by simp [h]), hz⟩)
          (fun h ↦ hzx (Finset.mem_insert_of_mem h))
end

mutual
  /-- Congruence of `s3EvalTerm` on occurring parameters and free bound variables. -/
  theorem s3EvalTerm_congr (memPred : P) (hmem : ar memPred = 2)
      {ρ₁ ρ₂ : ℕ → ℕ} {env₁ env₂ : ℕ → Val P ar} (t : TFOTerm P ar)
      (hp : ∀ a ∈ paramsTerm t, ρ₁ a = ρ₂ a)
      (he : ∀ z ∈ freeBVarsTerm t, env₁ z = env₂ z) :
      s3EvalTerm memPred hmem ρ₁ env₁ t = s3EvalTerm memPred hmem ρ₂ env₂ t := by
    cases t with
    | bvar z => rw [s3EvalTerm_bvar, s3EvalTerm_bvar]; exact he z (Finset.mem_singleton_self z)
    | param a => rw [s3EvalTerm_param, s3EvalTerm_param, hp a (Finset.mem_singleton_self a)]
    | tfo x ψ =>
      have hfree : (∀ z ∈ freeBVarsTerm (.tfo x ψ), ¬ IsUnstrat (env₁ z)) ↔
          (∀ z ∈ freeBVarsTerm (.tfo x ψ), ¬ IsUnstrat (env₂ z)) :=
        forall_congr' fun z ↦ imp_congr_right fun hz ↦ by rw [he z hz]
      have hset : {d | s3EvalFormula memPred hmem ρ₁ (Function.update env₁ x (.par d)) ψ} =
          {d | s3EvalFormula memPred hmem ρ₂ (Function.update env₂ x (.par d)) ψ} := by
        ext d
        exact s3EvalFormula_congr memPred hmem ψ hp fun z hz ↦ by
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [Function.update, hzx, he z (Finset.mem_erase.mpr ⟨hzx, hz⟩)]
      have hsem : semFormula {x} ρ₁ env₁ ψ = semFormula {x} ρ₂ env₂ ψ :=
        semFormula_congr ψ hp fun z hz hzx ↦
          he z (Finset.mem_erase.mpr ⟨fun h ↦ hzx (by simp [h]), hz⟩)
      rw [s3EvalTerm_tfo_def, s3EvalTerm_tfo_def]
      split_ifs with h₁ h₂ h₂
      · rw [hset]
      · exact False.elim (h₂ ⟨h₁.1, hfree.mp h₁.2⟩)
      · exact False.elim (h₁ ⟨h₂.1, hfree.mpr h₂.2⟩)
      · rw [hsem]

  /-- Congruence of `s3EvalFormula` on occurring parameters and free bound variables. -/
  theorem s3EvalFormula_congr (memPred : P) (hmem : ar memPred = 2)
      {ρ₁ ρ₂ : ℕ → ℕ} {env₁ env₂ : ℕ → Val P ar} (φ : TFOFormula P ar)
      (hp : ∀ a ∈ paramsFormula φ, ρ₁ a = ρ₂ a)
      (he : ∀ z ∈ freeBVarsFormula φ, env₁ z = env₂ z) :
      s3EvalFormula memPred hmem ρ₁ env₁ φ ↔ s3EvalFormula memPred hmem ρ₂ env₂ φ := by
    cases φ with
    | pred p args =>
      rw [s3EvalFormula_pred_def, s3EvalFormula_pred_def]
      split_ifs with hpm
      · rw [s3EvalTerm_congr memPred hmem _
            (fun a ha ↦ hp a (mem_finUnion_iff.mpr ⟨_, ha⟩))
            (fun z hz ↦ he z (mem_finUnion_iff.mpr ⟨_, hz⟩)),
          s3EvalTerm_congr memPred hmem _
            (fun a ha ↦ hp a (mem_finUnion_iff.mpr ⟨_, ha⟩))
            (fun z hz ↦ he z (mem_finUnion_iff.mpr ⟨_, hz⟩))]
      · exact Iff.rfl
    | eq t₁ t₂ =>
      rw [s3EvalFormula_eq, s3EvalFormula_eq]
      rw [s3EvalTerm_congr memPred hmem t₁ (fun a ha ↦ hp a (Finset.mem_union_left _ ha))
          (fun z hz ↦ he z (Finset.mem_union_left _ hz)),
        s3EvalTerm_congr memPred hmem t₂ (fun a ha ↦ hp a (Finset.mem_union_right _ ha))
          (fun z hz ↦ he z (Finset.mem_union_right _ hz))]
    | neg ψ =>
      rw [s3EvalFormula_neg, s3EvalFormula_neg]
      exact not_congr (s3EvalFormula_congr memPred hmem ψ hp he)
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [s3EvalFormula_and, s3EvalFormula_or, s3EvalFormula_imp, s3EvalFormula_iff]
      rw [s3EvalFormula_congr memPred hmem ψ₁ (fun a ha ↦ hp a (Finset.mem_union_left _ ha))
          (fun z hz ↦ he z (Finset.mem_union_left _ hz)),
        s3EvalFormula_congr memPred hmem ψ₂ (fun a ha ↦ hp a (Finset.mem_union_right _ ha))
          (fun z hz ↦ he z (Finset.mem_union_right _ hz))]
    | all x ψ =>
      rw [s3EvalFormula_all, s3EvalFormula_all]
      exact forall_congr' fun d ↦ s3EvalFormula_congr memPred hmem ψ hp fun z hz ↦ by
        by_cases hzx : z = x
        · subst hzx; simp
        · simp [Function.update, hzx, he z (Finset.mem_erase.mpr ⟨hzx, hz⟩)]
    | ex x ψ =>
      rw [s3EvalFormula_ex, s3EvalFormula_ex]
      exact exists_congr fun d ↦ s3EvalFormula_congr memPred hmem ψ hp fun z hz ↦ by
        by_cases hzx : z = x
        · subst hzx; simp
        · simp [Function.update, hzx, he z (Finset.mem_erase.mpr ⟨hzx, hz⟩)]
end

/-- Bound-stratified terms evaluated in a non-unstratified environment yield non-unstratified
values. -/
theorem not_isUnstrat_s3EvalTerm_of_strat (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) {env : ℕ → Val P ar} {bound : Finset ℕ} {bL : ℕ → ℤ}
    {s : TFOTerm P ar} {l : ℤ}
    (hs : IsBoundStratifiedTermAt memPred hmem bound bL s l)
    (hnu : ∀ z ∈ freeBVarsTerm s, ¬ IsUnstrat (env z)) :
    ¬ IsUnstrat (s3EvalTerm memPred hmem ρ env s) := by
  cases s with
  | bvar z => rw [s3EvalTerm_bvar]; exact hnu z (Finset.mem_singleton_self z)
  | param _ => rw [s3EvalTerm_param]; exact isUnstrat_par _
  | tfo y ψ =>
    rw [isBoundStratifiedTermAt_tfo] at hs
    have hb : IsStratTfoBody memPred hmem y ψ := isStratTfoBody_of_bound hs
    rw [s3EvalTerm_tfo_def]
    split_ifs with h
    · exact isUnstrat_strat _
    · exact False.elim (h ⟨hb, hnu⟩)

/-- A locally closed term evaluates to a non-unstratified value iff it satisfies
`IsNonUnstratTerm`. -/
theorem not_isUnstrat_s3EvalTerm_lc_iff (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) {t : TFOTerm P ar} (ht : LocallyClosedTerm t) :
    ¬ IsUnstrat (s3EvalTerm memPred hmem ρ env t) ↔ IsNonUnstratTerm memPred hmem t := by
  cases t with
  | bvar x => exact absurd ht (not_locallyClosedTerm_bvar x)
  | param _ =>
    rw [s3EvalTerm_param, isNonUnstratTerm_iff, isBoundStratifiedTermAt_param]
    exact iff_of_true (isUnstrat_par _) trivial
  | tfo y ψ =>
    rw [locallyClosedTerm_def] at ht
    have hfree : ∀ z ∈ freeBVarsTerm (.tfo y ψ), ¬ IsUnstrat (env z) := fun z hz ↦
      False.elim (Finset.notMem_empty z (ht ▸ hz))
    have hstrat : IsStratTfoBody memPred hmem y ψ ↔
        IsNonUnstratTerm memPred hmem (.tfo y ψ) := by
      rw [isStratTfoBody_iff, isNonUnstratTerm_iff, isBoundStratifiedTermAt_tfo]
      constructor
      · intro h
        refine isBoundStratifiedAt_shift 0 ψ (fun z _ hz ↦ ?_) h
        have hzy : z = y := by simpa using hz
        subst hzy
        exact ⟨Finset.mem_singleton_self _, by simp [Function.update]⟩
      · intro h
        refine isBoundStratifiedAt_shift 0 ψ (fun z _ hz ↦ ?_) h
        rcases Finset.mem_singleton.mp hz with rfl
        exact ⟨Finset.mem_insert_self _ _, by simp [Function.update]⟩
    rw [s3EvalTerm_tfo_def]
    split_ifs with h
    · exact iff_of_true (isUnstrat_strat _) (hstrat.mp h.1)
    · constructor
      · intro hnu; exact False.elim (hnu (isUnstrat_unstrat _ _))
      · intro hs; exact False.elim (h ⟨hstrat.mpr hs, hfree⟩)

mutual
  /-- Term evaluation preserves `EquivVal` under `EquivVal`-equivalent environments. -/
  theorem s3EvalTerm_equivVal (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) {env₁ env₂ : ℕ → Val P ar}
      (he : ∀ z, EquivVal (env₁ z) (env₂ z)) (s : TFOTerm P ar) :
      EquivVal (s3EvalTerm memPred hmem ρ env₁ s) (s3EvalTerm memPred hmem ρ env₂ s) := by
    cases s with
    | bvar z => rw [s3EvalTerm_bvar, s3EvalTerm_bvar]; exact he z
    | param _ => rw [s3EvalTerm_param, s3EvalTerm_param]; exact equivVal_refl _
    | tfo y ψ =>
      rw [s3EvalTerm_tfo_def, s3EvalTerm_tfo_def]
      have hfree : (∀ z ∈ freeBVarsTerm (.tfo y ψ), ¬ IsUnstrat (env₁ z)) ↔
          (∀ z ∈ freeBVarsTerm (.tfo y ψ), ¬ IsUnstrat (env₂ z)) :=
        forall_congr' fun z ↦ imp_congr_right fun _ ↦ not_congr (equivVal_isUnstrat (he z))
      split_ifs with h₁ h₂ h₂
      · rw [equivVal_def]
        refine Or.inl ?_
        rw [toClass_strat, toClass_strat, Sum.inl.injEq]
        ext d
        exact s3EvalFormula_equivVal memPred hmem ρ (bound := {y}) (bL := fun _ ↦ -1)
          (fun z ↦ by
            by_cases hzy : z = y
            · subst hzy; simpa using equivVal_refl (.par d)
            · simpa [Function.update, hzy] using he z)
          ψ ((isStratTfoBody_iff memPred hmem y ψ).mp h₁.1) fun z hz ↦ by
            by_cases hzy : z = y
            · subst hzy; simp [isUnstrat_par]
            · rw [Function.update_of_ne hzy]
              exact h₁.2 z (Finset.mem_erase.mpr ⟨hzy, hz⟩)
      · exact False.elim (h₂ ⟨h₁.1, hfree.mp h₁.2⟩)
      · exact False.elim (h₁ ⟨h₂.1, hfree.mpr h₂.2⟩)
      · rw [equivVal_def]
        exact Or.inr ⟨isUnstrat_unstrat _ _, isUnstrat_unstrat _ _⟩

  /-- Formula evaluation preserves truth across `EquivVal`-equivalent environments whenever the
  formula is bound-stratified and all free bound variables avoid `.unstrat`. -/
  theorem s3EvalFormula_equivVal (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) {env₁ env₂ : ℕ → Val P ar}
      (he : ∀ z, EquivVal (env₁ z) (env₂ z))
      {bound : Finset ℕ} {bL : ℕ → ℤ} (φ : TFOFormula P ar)
      (hs : IsBoundStratifiedAt memPred hmem bound bL φ)
      (hnu : ∀ z ∈ freeBVarsFormula φ, ¬ IsUnstrat (env₁ z)) :
      s3EvalFormula memPred hmem ρ env₁ φ ↔ s3EvalFormula memPred hmem ρ env₂ φ := by
    cases φ with
    | pred p args =>
      rw [s3EvalFormula_pred_def, s3EvalFormula_pred_def]
      split_ifs with hpm
      · exact equivVal_memVal (s3EvalTerm_equivVal memPred hmem ρ he _)
          (s3EvalTerm_equivVal memPred hmem ρ he _)
      · exact Iff.rfl
    | eq t₁ t₂ =>
      rw [isBoundStratifiedAt_eq] at hs
      rcases hs with ⟨l, h1, h2⟩
      rw [s3EvalFormula_eq, s3EvalFormula_eq]
      have hnu₁ : ¬ IsUnstrat (s3EvalTerm memPred hmem ρ env₁ t₁) :=
        not_isUnstrat_s3EvalTerm_of_strat memPred hmem ρ h1 fun z hz ↦
          hnu z (Finset.mem_union_left _ hz)
      have hnu₂ : ¬ IsUnstrat (s3EvalTerm memPred hmem ρ env₁ t₂) :=
        not_isUnstrat_s3EvalTerm_of_strat memPred hmem ρ h2 fun z hz ↦
          hnu z (Finset.mem_union_right _ hz)
      have hnu₁' : ¬ IsUnstrat (s3EvalTerm memPred hmem ρ env₂ t₁) :=
        (equivVal_isUnstrat (s3EvalTerm_equivVal memPred hmem ρ he t₁)).not.mp hnu₁
      have hnu₂' : ¬ IsUnstrat (s3EvalTerm memPred hmem ρ env₂ t₂) :=
        (equivVal_isUnstrat (s3EvalTerm_equivVal memPred hmem ρ he t₂)).not.mp hnu₂
      exact eqVal_of_equivVal (s3EvalTerm_equivVal memPred hmem ρ he t₁)
        (s3EvalTerm_equivVal memPred hmem ρ he t₂) hnu₁' hnu₂'
    | neg ψ =>
      rw [isBoundStratifiedAt_neg] at hs
      rw [s3EvalFormula_neg, s3EvalFormula_neg]
      exact not_congr (s3EvalFormula_equivVal memPred hmem ρ he ψ hs hnu)
    | and ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_and] at hs
      rw [s3EvalFormula_and, s3EvalFormula_and,
        s3EvalFormula_equivVal memPred hmem ρ he ψ₁ hs.1
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_equivVal memPred hmem ρ he ψ₂ hs.2
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | or ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_or] at hs
      rw [s3EvalFormula_or, s3EvalFormula_or,
        s3EvalFormula_equivVal memPred hmem ρ he ψ₁ hs.1
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_equivVal memPred hmem ρ he ψ₂ hs.2
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | imp ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_imp] at hs
      rw [s3EvalFormula_imp, s3EvalFormula_imp,
        s3EvalFormula_equivVal memPred hmem ρ he ψ₁ hs.1
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_equivVal memPred hmem ρ he ψ₂ hs.2
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | iff ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_iff] at hs
      rw [s3EvalFormula_iff, s3EvalFormula_iff,
        s3EvalFormula_equivVal memPred hmem ρ he ψ₁ hs.1
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_equivVal memPred hmem ρ he ψ₂ hs.2
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | all x ψ =>
      rw [isBoundStratifiedAt_all] at hs
      rcases hs with ⟨l, hψ⟩
      rw [s3EvalFormula_all, s3EvalFormula_all]
      exact forall_congr' fun d ↦ s3EvalFormula_equivVal memPred hmem ρ (fun z ↦ by
        by_cases hzx : z = x
        · subst hzx; simpa using equivVal_refl (.par d)
        · simpa [Function.update, hzx] using he z) ψ hψ fun z hz ↦ by
        by_cases hzx : z = x
        · subst hzx; simp [isUnstrat_par]
        · rw [Function.update_of_ne hzx]
          exact hnu z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
    | ex x ψ =>
      rw [isBoundStratifiedAt_ex] at hs
      rcases hs with ⟨l, hψ⟩
      rw [s3EvalFormula_ex, s3EvalFormula_ex]
      exact exists_congr fun d ↦ s3EvalFormula_equivVal memPred hmem ρ (fun z ↦ by
        by_cases hzx : z = x
        · subst hzx; simpa using equivVal_refl (.par d)
        · simpa [Function.update, hzx] using he z) ψ hψ fun z hz ↦ by
        by_cases hzx : z = x
        · subst hzx; simp [isUnstrat_par]
        · rw [Function.update_of_ne hzx]
          exact hnu z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
end

/-- Evaluation of any term in an `s3ExtClosed` environment yields an `s3ExtClosed` value. -/
theorem s3ExtClosed_s3EvalTerm (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) {env : ℕ → Val P ar} (he : ∀ z, s3ExtClosed (env z)) (t : TFOTerm P ar) :
    s3ExtClosed (s3EvalTerm memPred hmem ρ env t) := by
  cases t with
  | bvar z => rw [s3EvalTerm_bvar]; exact he z
  | param a => rw [s3EvalTerm_param]; exact s3ExtClosed_par (ρ a)
  | tfo y ψ =>
    rw [s3EvalTerm_tfo_def]
    split_ifs with h
    · rw [s3ExtClosed_iff, extOf_strat, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      have heq : EquivVal (P := P) (ar := ar) (.par 1) (.par 0) := by
        rw [equivVal_def]
        exact Or.inl (by simp [toClass_par, parClass_zero, parClass_one])
      exact s3EvalFormula_equivVal memPred hmem ρ (bound := {y}) (bL := fun _ ↦ -1)
        (fun z ↦ by
          by_cases hzy : z = y
          · subst hzy; simpa using heq
          · simp [Function.update, hzy, equivVal_refl])
        ψ ((isStratTfoBody_iff memPred hmem y ψ).mp h.1) fun z hz ↦ by
          by_cases hzy : z = y
          · subst hzy; simp [isUnstrat_par]
          · rw [Function.update_of_ne hzy]
            exact h.2 z (Finset.mem_erase.mpr ⟨hzy, hz⟩)
    · exact s3ExtClosed_unstrat y _

end NFTRussellProperties

end Papers.arxiv_2412_01414
