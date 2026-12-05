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

public import Papers.arxiv_2412_01414.NFTRussellProperties

/-!
# Substitution and Alpha-Renaming Invariance for `s3Eval`

Proves bound-variable substitution lemmas for `semTerm`, `semFormula`, `s3EvalTerm`, and
`s3EvalFormula` used in the Russell-parameter non-congruence model (`Theorem 5`,
`main.tex`, line 1107, `arXiv:2412.01414`):

- instantiation by parameters (`instBVar* x (.param a)`),
- instantiation by fresh bound variables (`instBVar* y (.bvar x')`), and
- instantiation by arbitrary locally closed terms (`instBVar* x t`, up to `EquivVal`).

## Main declarations

- `semTerm_instBVar_param`, `semFormula_instBVar_param`: partial-evaluation substitution for
  parameters.
- `s3EvalTerm_instBVar_param`, `s3EvalFormula_instBVar_param`: semantic substitution for
  parameters.
- `semTerm_instBVar_fresh_bvar`, `semFormula_instBVar_fresh_bvar`: partial-evaluation renaming
  into a fresh bound variable.
- `s3EvalTerm_instBVar_fresh_bvar`, `s3EvalFormula_instBVar_fresh_bvar`: semantic renaming into a
  fresh bound variable.
- `s3EvalTerm_instBVar_lc`, `s3EvalFormula_instBVar_lc`: closed-term substitution lemmas up to
  `EquivVal` and under bound-stratification.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFTRussellInvariance

variable {P : Type u} {ar : P → ℕ}

mutual
  /-- Partial evaluation after substituting parameter `a` for free bound variable `x`. -/
  theorem semTerm_instBVar_param (bound : Finset ℕ) (ρ : ℕ → ℕ)
      (env : ℕ → Val P ar) {x : ℕ} (hx : x ∉ bound) (a : ℕ) (s : TFOTerm P ar) :
      semTerm bound ρ env (instBVarTerm x (.param a) s) =
        semTerm bound ρ (Function.update env x (.par (ρ a))) s := by
    cases s with
    | bvar z =>
      by_cases hzx : z = x
      · subst hzx
        simp only [instBVarTerm, ↓reduceIte, semTerm_param, semTerm_bvar, hx,
          Function.update_self]
      · simp only [instBVarTerm, hzx, ↓reduceIte, semTerm_bvar, Function.update_of_ne hzx]
    | param _ => simp only [instBVarTerm, semTerm_param]
    | tfo w ψ =>
      by_cases hwx : w = x
      · subst w
        simp only [instBVarTerm, ↓reduceIte, semTerm_tfo, SemTerm.tfo.injEq, true_and]
        exact semFormula_congr ψ (fun _ _ ↦ rfl) fun z _ hzb ↦ by
          have hzx : z ≠ x := fun h ↦ hzb (h ▸ Finset.mem_insert_self _ _)
          rw [Function.update_of_ne hzx]
      · have hxw : x ∉ insert w bound := by simp [hx, Ne.symm hwx]
        simp only [instBVarTerm, hwx, ↓reduceIte, semTerm_tfo, SemTerm.tfo.injEq, true_and]
        exact semFormula_instBVar_param (insert w bound) ρ env hxw a ψ

  /-- Partial formula evaluation after substituting parameter `a` for free bound variable `x`. -/
  theorem semFormula_instBVar_param (bound : Finset ℕ) (ρ : ℕ → ℕ)
      (env : ℕ → Val P ar) {x : ℕ} (hx : x ∉ bound) (a : ℕ) (φ : TFOFormula P ar) :
      semFormula bound ρ env (instBVarFormula x (.param a) φ) =
        semFormula bound ρ (Function.update env x (.par (ρ a))) φ := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, semFormula_pred, SemFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; exact semTerm_instBVar_param bound ρ env hx a (args i)
    | eq s₁ s₂ =>
      simp only [instBVarFormula, semFormula_eq, semTerm_instBVar_param bound ρ env hx a]
    | neg ψ =>
      simp only [instBVarFormula, semFormula_neg]
      exact congrArg SemFormula.neg (semFormula_instBVar_param bound ρ env hx a ψ)
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [instBVarFormula, semFormula_and, semFormula_or, semFormula_imp, semFormula_iff,
        semFormula_instBVar_param bound ρ env hx a ψ₁,
        semFormula_instBVar_param bound ρ env hx a ψ₂]
    | all w ψ | ex w ψ =>
      by_cases hwx : w = x
      · subst w
        simp only [instBVarFormula, ↓reduceIte, semFormula_all, semFormula_ex]
        congr 1
        exact semFormula_congr ψ (fun _ _ ↦ rfl) fun z _ hzb ↦ by
          have hzx : z ≠ x := fun h ↦ hzb (h ▸ Finset.mem_insert_self _ _)
          rw [Function.update_of_ne hzx]
      · have hxw : x ∉ insert w bound := by simp [hx, Ne.symm hwx]
        simp only [instBVarFormula, hwx, ↓reduceIte, semFormula_all, semFormula_ex,
          semFormula_instBVar_param (insert w bound) ρ env hxw a ψ]
end

mutual
  /-- Term evaluation after substituting parameter `a` for free bound variable `x`. -/
  theorem s3EvalTerm_instBVar_param (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (x a : ℕ) (s : TFOTerm P ar) :
      s3EvalTerm memPred hmem ρ env (instBVarTerm x (.param a) s) =
        s3EvalTerm memPred hmem ρ (Function.update env x (.par (ρ a))) s := by
    cases s with
    | bvar z =>
      by_cases hzx : z = x
      · subst hzx
        simp only [instBVarTerm, ↓reduceIte, s3EvalTerm_param, s3EvalTerm_bvar,
          Function.update_self]
      · simp only [instBVarTerm, hzx, ↓reduceIte, s3EvalTerm_bvar, Function.update_of_ne hzx]
    | param _ => simp only [instBVarTerm, s3EvalTerm_param]
    | tfo w ψ =>
      by_cases hwx : w = x
      · subst w
        simp only [instBVarTerm, ↓reduceIte]
        exact s3EvalTerm_congr memPred hmem (.tfo x ψ) (fun _ _ ↦ rfl) fun z hz ↦ by
          have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
          rw [Function.update_of_ne hzx]
      · have hstrat : IsStratTfoBody memPred hmem w (instBVarFormula x (.param a) ψ) ↔
            IsStratTfoBody memPred hmem w ψ := by
          have hx : x ∉ ({w} : Finset ℕ) := by simp [Ne.symm hwx]
          rw [isStratTfoBody_iff, isStratTfoBody_iff,
            isBoundStratifiedAt_instBVar hx (locallyClosedTerm_param a) ψ,
            isNonUnstratTerm_iff, isBoundStratifiedTermAt_param]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ trivial⟩⟩
        have hfree : (∀ z ∈ freeBVarsTerm (.tfo w (instBVarFormula x (.param a) ψ)),
              ¬ IsUnstrat (env z)) ↔
            ∀ z ∈ freeBVarsTerm (.tfo w ψ),
              ¬ IsUnstrat (Function.update env x (.par (ρ a)) z) := by
          simp only [freeBVarsTerm, freeBVarsFormula_instBVarFormula_lc x
            (locallyClosedTerm_param a) ψ]
          constructor
          · intro h z hz
            by_cases hzx : z = x
            · subst hzx; simp [isUnstrat_par]
            · rw [Function.update_of_ne hzx]
              exact h z (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
                Finset.mem_erase.mpr ⟨hzx, (Finset.mem_erase.mp hz).2⟩⟩)
          · intro h z hz
            rcases Finset.mem_erase.mp hz with ⟨hzw, hzx⟩
            rcases Finset.mem_erase.mp hzx with ⟨hzx', hzψ⟩
            simpa [Function.update_of_ne hzx'] using h z (Finset.mem_erase.mpr ⟨hzw, hzψ⟩)
        have hset : {d | s3EvalFormula memPred hmem ρ (Function.update env w (.par d))
              (instBVarFormula x (.param a) ψ)} =
            {d | s3EvalFormula memPred hmem ρ
              (Function.update (Function.update env x (.par (ρ a))) w (.par d)) ψ} := by
          ext d
          rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
            s3EvalFormula_instBVar_param memPred hmem ρ _ x a ψ,
            Function.update_comm (Ne.symm hwx)]
        have hsem := semFormula_instBVar_param {w} ρ env
          (Finset.notMem_singleton.mpr (Ne.symm hwx)) a ψ
        simp only [instBVarTerm, hwx, ↓reduceIte]
        rw [s3EvalTerm_tfo_def, s3EvalTerm_tfo_def]
        split_ifs with h₁ h₂ h₂
        · exact congrArg Val.strat hset
        · exact False.elim (h₂ ⟨hstrat.mp h₁.1, hfree.mp h₁.2⟩)
        · exact False.elim (h₁ ⟨hstrat.mpr h₂.1, hfree.mpr h₂.2⟩)
        · exact congrArg (Val.unstrat w) hsem

  /-- Formula evaluation after substituting parameter `a` for free bound variable `x`. -/
  theorem s3EvalFormula_instBVar_param (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (x a : ℕ) (φ : TFOFormula P ar) :
      s3EvalFormula memPred hmem ρ env (instBVarFormula x (.param a) φ) ↔
        s3EvalFormula memPred hmem ρ (Function.update env x (.par (ρ a))) φ := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula]
      rw [s3EvalFormula_pred_def, s3EvalFormula_pred_def]
      split_ifs with hp
      · rw [s3EvalTerm_instBVar_param memPred hmem ρ env x a,
          s3EvalTerm_instBVar_param memPred hmem ρ env x a]
      · exact Iff.rfl
    | eq s₁ s₂ =>
      simp only [instBVarFormula, s3EvalFormula_eq,
        s3EvalTerm_instBVar_param memPred hmem ρ env x a]
    | neg ψ =>
      simp only [instBVarFormula, s3EvalFormula_neg]
      exact not_congr (s3EvalFormula_instBVar_param memPred hmem ρ env x a ψ)
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [instBVarFormula, s3EvalFormula_and, s3EvalFormula_or, s3EvalFormula_imp,
        s3EvalFormula_iff]
      rw [s3EvalFormula_instBVar_param memPred hmem ρ env x a ψ₁,
        s3EvalFormula_instBVar_param memPred hmem ρ env x a ψ₂]
    | all w ψ =>
      by_cases hwx : w = x
      · subst hwx
        simp only [instBVarFormula, ↓reduceIte, s3EvalFormula_all, Function.update_idem]
      · simp only [instBVarFormula, hwx, ↓reduceIte, s3EvalFormula_all]
        refine forall_congr' fun d ↦ ?_
        rw [s3EvalFormula_instBVar_param memPred hmem ρ _ x a ψ,
          Function.update_comm (Ne.symm hwx)]
    | ex w ψ =>
      by_cases hwx : w = x
      · subst hwx
        simp only [instBVarFormula, ↓reduceIte, s3EvalFormula_ex, Function.update_idem]
      · simp only [instBVarFormula, hwx, ↓reduceIte, s3EvalFormula_ex]
        refine exists_congr fun d ↦ ?_
        rw [s3EvalFormula_instBVar_param memPred hmem ρ _ x a ψ,
          Function.update_comm (Ne.symm hwx)]
end

mutual
  /-- Partial evaluation after renaming non-`bound` `y` into fresh bound variable `x'`. -/
  theorem semTerm_instBVar_fresh_bvar (bound : Finset ℕ) (ρ : ℕ → ℕ)
      (env : ℕ → Val P ar) {y x' : ℕ} (hy : y ∉ bound) (hx : x' ∉ bound)
      (s : TFOTerm P ar) (hxf : x' ∉ nfAllBVarsTerm s) :
      semTerm bound ρ env (instBVarTerm y (.bvar x') s) =
        semTerm bound ρ (Function.update env y (env x')) s := by
    cases s with
    | bvar z =>
      by_cases hzy : z = y
      · subst hzy
        simp only [instBVarTerm, ↓reduceIte, semTerm_bvar, hx, hy, Function.update_self]
      · simp only [instBVarTerm, hzy, ↓reduceIte, semTerm_bvar, Function.update_of_ne hzy]
    | param _ => simp only [instBVarTerm, semTerm_param]
    | tfo w ψ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hxf
      by_cases hwy : w = y
      · subst w
        simp only [instBVarTerm, ↓reduceIte, semTerm_tfo, SemTerm.tfo.injEq, true_and]
        exact semFormula_congr ψ (fun _ _ ↦ rfl) fun z _ hzb ↦ by
          have hzy : z ≠ y := fun h ↦ hzb (h ▸ Finset.mem_insert_self _ _)
          rw [Function.update_of_ne hzy]
      · have hyw : y ∉ insert w bound := by simp [hy, Ne.symm hwy]
        have hxw : x' ∉ insert w bound := by simp [hx, hxf.1]
        simp only [instBVarTerm, hwy, ↓reduceIte, semTerm_tfo, SemTerm.tfo.injEq, true_and]
        exact semFormula_instBVar_fresh_bvar (insert w bound) ρ env hyw hxw ψ hxf.2

  /-- Partial formula evaluation after renaming non-`bound` `y` into fresh bound variable `x'`. -/
  theorem semFormula_instBVar_fresh_bvar (bound : Finset ℕ) (ρ : ℕ → ℕ)
      (env : ℕ → Val P ar) {y x' : ℕ} (hy : y ∉ bound) (hx : x' ∉ bound)
      (φ : TFOFormula P ar) (hxf : x' ∉ nfAllBVarsFormula φ) :
      semFormula bound ρ env (instBVarFormula y (.bvar x') φ) =
        semFormula bound ρ (Function.update env y (env x')) φ := by
    cases φ with
    | pred p args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hxf
      simp only [instBVarFormula, semFormula_pred, SemFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; exact semTerm_instBVar_fresh_bvar bound ρ env hy hx (args i) (hxf i)
    | eq s₁ s₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hxf
      simp only [instBVarFormula, semFormula_eq,
        semTerm_instBVar_fresh_bvar bound ρ env hy hx s₁ hxf.1,
        semTerm_instBVar_fresh_bvar bound ρ env hy hx s₂ hxf.2]
    | neg ψ =>
      simp only [instBVarFormula, semFormula_neg]
      exact congrArg SemFormula.neg
        (semFormula_instBVar_fresh_bvar bound ρ env hy hx ψ hxf)
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hxf
      simp only [instBVarFormula, semFormula_and, semFormula_or, semFormula_imp, semFormula_iff,
        semFormula_instBVar_fresh_bvar bound ρ env hy hx ψ₁ hxf.1,
        semFormula_instBVar_fresh_bvar bound ρ env hy hx ψ₂ hxf.2]
    | all w ψ | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hxf
      by_cases hwy : w = y
      · subst w
        simp only [instBVarFormula, ↓reduceIte, semFormula_all, semFormula_ex]
        congr 1
        exact semFormula_congr ψ (fun _ _ ↦ rfl) fun z _ hzb ↦ by
          have hzy : z ≠ y := fun h ↦ hzb (h ▸ Finset.mem_insert_self _ _)
          rw [Function.update_of_ne hzy]
      · have hyw : y ∉ insert w bound := by simp [hy, Ne.symm hwy]
        have hxw : x' ∉ insert w bound := by simp [hx, hxf.1]
        simp only [instBVarFormula, hwy, ↓reduceIte, semFormula_all, semFormula_ex,
          semFormula_instBVar_fresh_bvar (insert w bound) ρ env hyw hxw ψ hxf.2]
end

mutual
  /-- Term evaluation after renaming `y` into fresh bound variable `x'`. -/
  theorem s3EvalTerm_instBVar_fresh_bvar (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) (env : ℕ → Val P ar) {y x' : ℕ}
      (s : TFOTerm P ar) (hxf : x' ∉ nfAllBVarsTerm s) :
      s3EvalTerm memPred hmem ρ env (instBVarTerm y (.bvar x') s) =
        s3EvalTerm memPred hmem ρ (Function.update env y (env x')) s := by
    cases s with
    | bvar z =>
      by_cases hzy : z = y
      · subst hzy; simp only [instBVarTerm, ↓reduceIte, s3EvalTerm_bvar, Function.update_self]
      · simp only [instBVarTerm, hzy, ↓reduceIte, s3EvalTerm_bvar, Function.update_of_ne hzy]
    | param _ => simp only [instBVarTerm, s3EvalTerm_param]
    | tfo w ψ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hxf
      by_cases hwy : w = y
      · subst w
        simp only [instBVarTerm, ↓reduceIte]
        exact s3EvalTerm_congr memPred hmem (.tfo y ψ) (fun _ _ ↦ rfl) fun z hz ↦ by
          have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
          rw [Function.update_of_ne hzy]
      · have hyw : y ∉ ({w} : Finset ℕ) := Finset.notMem_singleton.mpr (Ne.symm hwy)
        have hxw : x' ∉ ({w} : Finset ℕ) := Finset.notMem_singleton.mpr hxf.1
        have hstrat : IsStratTfoBody memPred hmem w (instBVarFormula y (.bvar x') ψ) ↔
            IsStratTfoBody memPred hmem w ψ := by
          rw [isStratTfoBody_iff, isStratTfoBody_iff]
          exact isBoundStratifiedAt_instBVar_fresh_bvar hxw hyw ψ hxf.2
        have hfree : (∀ z ∈ freeBVarsTerm (.tfo w (instBVarFormula y (.bvar x') ψ)),
              ¬ IsUnstrat (env z)) ↔
            ∀ z ∈ freeBVarsTerm (.tfo w ψ),
              ¬ IsUnstrat (Function.update env y (env x') z) := by
          have hfx := freeBVarsTerm_instBVar_fresh_bvar (x' := x') (y := y) (.tfo w ψ)
            (by simp [nfAllBVarsTerm, hxf.1, hxf.2])
          simp only [instBVarTerm, hwy, ↓reduceIte] at hfx
          constructor
          · intro h z hz
            by_cases hzy : z = y
            · subst hzy
              simpa [Function.update] using h x' ((hfx x').mpr (Or.inr ⟨rfl, hz⟩))
            · simpa [Function.update, hzy] using h z ((hfx z).mpr (Or.inl ⟨hzy, hz⟩))
          · intro h z hz
            rcases (hfx z).mp hz with ⟨hzy, hmem'⟩ | ⟨rfl, hy'⟩
            · simpa [Function.update, hzy] using h z hmem'
            · simpa [Function.update] using h y hy'
        have hset : {d | s3EvalFormula memPred hmem ρ (Function.update env w (.par d))
              (instBVarFormula y (.bvar x') ψ)} =
            {d | s3EvalFormula memPred hmem ρ
              (Function.update (Function.update env y (env x')) w (.par d)) ψ} := by
          ext d
          rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
            s3EvalFormula_instBVar_fresh_bvar memPred hmem ρ _ ψ hxf.2,
            Function.update_of_ne hxf.1, Function.update_comm (Ne.symm hwy)]
        have hsem := semFormula_instBVar_fresh_bvar {w} ρ env hyw hxw ψ hxf.2
        simp only [instBVarTerm, hwy, ↓reduceIte]
        rw [s3EvalTerm_tfo_def, s3EvalTerm_tfo_def]
        split_ifs with h₁ h₂ h₂
        · exact congrArg Val.strat hset
        · exact False.elim (h₂ ⟨hstrat.mp h₁.1, hfree.mp h₁.2⟩)
        · exact False.elim (h₁ ⟨hstrat.mpr h₂.1, hfree.mpr h₂.2⟩)
        · exact congrArg (Val.unstrat w) hsem

  /-- Formula evaluation after renaming `y` into fresh bound variable `x'`. -/
  theorem s3EvalFormula_instBVar_fresh_bvar (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) (env : ℕ → Val P ar) {y x' : ℕ}
      (φ : TFOFormula P ar) (hxf : x' ∉ nfAllBVarsFormula φ) :
      s3EvalFormula memPred hmem ρ env (instBVarFormula y (.bvar x') φ) ↔
        s3EvalFormula memPred hmem ρ (Function.update env y (env x')) φ := by
    cases φ with
    | pred p args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hxf
      simp only [instBVarFormula]
      rw [s3EvalFormula_pred_def, s3EvalFormula_pred_def]
      split_ifs with hp
      · rw [s3EvalTerm_instBVar_fresh_bvar memPred hmem ρ env _ (hxf _),
          s3EvalTerm_instBVar_fresh_bvar memPred hmem ρ env _ (hxf _)]
      · exact Iff.rfl
    | eq s₁ s₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hxf
      simp only [instBVarFormula, s3EvalFormula_eq,
        s3EvalTerm_instBVar_fresh_bvar memPred hmem ρ env s₁ hxf.1,
        s3EvalTerm_instBVar_fresh_bvar memPred hmem ρ env s₂ hxf.2]
    | neg ψ =>
      simp only [instBVarFormula, s3EvalFormula_neg]
      exact not_congr (s3EvalFormula_instBVar_fresh_bvar memPred hmem ρ env ψ hxf)
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hxf
      simp only [instBVarFormula, s3EvalFormula_and, s3EvalFormula_or, s3EvalFormula_imp,
        s3EvalFormula_iff]
      rw [s3EvalFormula_instBVar_fresh_bvar memPred hmem ρ env ψ₁ hxf.1,
        s3EvalFormula_instBVar_fresh_bvar memPred hmem ρ env ψ₂ hxf.2]
    | all w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hxf
      by_cases hwy : w = y
      · subst hwy
        simp only [instBVarFormula, ↓reduceIte, s3EvalFormula_all, Function.update_idem]
      · simp only [instBVarFormula, hwy, ↓reduceIte, s3EvalFormula_all]
        refine forall_congr' fun d ↦ ?_
        rw [s3EvalFormula_instBVar_fresh_bvar memPred hmem ρ _ ψ hxf.2,
          Function.update_of_ne hxf.1, Function.update_comm (Ne.symm hwy)]
    | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hxf
      by_cases hwy : w = y
      · subst hwy
        simp only [instBVarFormula, ↓reduceIte, s3EvalFormula_ex, Function.update_idem]
      · simp only [instBVarFormula, hwy, ↓reduceIte, s3EvalFormula_ex]
        refine exists_congr fun d ↦ ?_
        rw [s3EvalFormula_instBVar_fresh_bvar memPred hmem ρ _ ψ hxf.2,
          Function.update_of_ne hxf.1, Function.update_comm (Ne.symm hwy)]
end

mutual
  /-- Closed-term substitution preserves term evaluation up to `EquivVal`. -/
  theorem s3EvalTerm_instBVar_lc (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (x : ℕ) {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
      (s : TFOTerm P ar) :
      EquivVal (s3EvalTerm memPred hmem ρ env (instBVarTerm x t s))
        (s3EvalTerm memPred hmem ρ
          (Function.update env x (s3EvalTerm memPred hmem ρ env t)) s) := by
    cases s with
    | bvar z =>
      by_cases hzx : z = x
      · subst hzx
        simp only [instBVarTerm, ↓reduceIte, s3EvalTerm_bvar, Function.update_self, equivVal_refl]
      · simp only [instBVarTerm, hzx, ↓reduceIte, s3EvalTerm_bvar, Function.update_of_ne hzx,
          equivVal_refl]
    | param _ => simp only [instBVarTerm, s3EvalTerm_param, equivVal_refl]
    | tfo y ψ =>
      by_cases hyx : y = x
      · subst y
        simp only [instBVarTerm, ↓reduceIte]
        have hcongr : s3EvalTerm memPred hmem ρ env (.tfo x ψ) =
            s3EvalTerm memPred hmem ρ
              (Function.update env x (s3EvalTerm memPred hmem ρ env t)) (.tfo x ψ) :=
          s3EvalTerm_congr memPred hmem (.tfo x ψ) (fun _ _ ↦ rfl) fun z hz ↦ by
            have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
            rw [Function.update_of_ne hzx]
        rw [hcongr]
        exact equivVal_refl _
      · let u := s3EvalTerm memPred hmem ρ env t
        have hxy : x ∉ ({y} : Finset ℕ) := Finset.notMem_singleton.mpr (Ne.symm hyx)
        have hcond :
            (IsStratTfoBody memPred hmem y (instBVarFormula x t ψ) ∧
              ∀ z ∈ freeBVarsTerm (.tfo y (instBVarFormula x t ψ)), ¬ IsUnstrat (env z)) ↔
            (IsStratTfoBody memPred hmem y ψ ∧
              ∀ z ∈ freeBVarsTerm (.tfo y ψ), ¬ IsUnstrat (Function.update env x u z)) := by
          have hbs := isBoundStratifiedAt_instBVar (memPred := memPred) (hmem := hmem)
            (bound := {y}) (bL := fun _ ↦ -1) hxy ht ψ
          have hnu : IsNonUnstratTerm memPred hmem t ↔ ¬ IsUnstrat u :=
            (not_isUnstrat_s3EvalTerm_lc_iff memPred hmem ρ env ht).symm
          have hfb := freeBVarsTerm_instBVarTerm_lc x ht (.tfo y ψ)
          simp only [instBVarTerm, hyx, ↓reduceIte] at hfb
          rw [isStratTfoBody_iff, isStratTfoBody_iff]
          constructor
          · rintro ⟨h1, h2⟩
            rcases hbs.mp h1 with ⟨hsψ, hnonun⟩
            refine ⟨hsψ, fun z hz ↦ ?_⟩
            by_cases hzx : z = x
            · subst hzx; simp only [Function.update_self]
              exact hnu.mp (hnonun (Finset.mem_erase.mp hz).2)
            · simp only [Function.update_of_ne hzx]
              exact h2 z (by rw [hfb]; exact Finset.mem_erase.mpr ⟨hzx, hz⟩)
          · rintro ⟨h1, h2⟩
            refine ⟨hbs.mpr ⟨h1, fun hxψ ↦ hnu.mpr ?_⟩, fun z hz ↦ ?_⟩
            · simpa [Function.update_self] using h2 x (Finset.mem_erase.mpr ⟨Ne.symm hyx, hxψ⟩)
            · rw [hfb] at hz
              rcases Finset.mem_erase.mp hz with ⟨hzx, hz'⟩
              simpa [Function.update_of_ne hzx] using h2 z hz'
        simp only [instBVarTerm, hyx, ↓reduceIte]
        rw [s3EvalTerm_tfo_def, s3EvalTerm_tfo_def]
        split_ifs with h₁ h₂ h₂
        · rw [equivVal_def]
          refine Or.inl ?_
          rw [toClass_strat, toClass_strat, Sum.inl.injEq]
          ext d
          have ht' : s3EvalTerm memPred hmem ρ (Function.update env y (.par d)) t = u :=
            s3EvalTerm_congr memPred hmem t (fun _ _ ↦ rfl) fun z hz ↦
              False.elim (Finset.notMem_empty z (ht ▸ hz))
          have hψ : IsBoundStratifiedAt memPred hmem {y} (fun _ ↦ -1) ψ :=
            (isStratTfoBody_iff memPred hmem y ψ).mp h₂.1
          have hiff := s3EvalFormula_instBVar_lc memPred hmem ρ (Function.update env y (.par d))
            x ht (bound := {y}) (bL := fun _ ↦ -1) ψ hψ hxy fun z hz ↦ by
              by_cases hzy : z = y
              · subst hzy
                simp only [ht', Function.update_of_ne hyx, Function.update_self, isUnstrat_par,
                  not_false_eq_true]
              · rw [ht', Function.update_comm hyx, Function.update_of_ne hzy]
                exact h₂.2 z (Finset.mem_erase.mpr ⟨hzy, hz⟩)
          rw [ht', Function.update_comm hyx] at hiff
          exact hiff
        · exact False.elim (h₂ (hcond.mp h₁))
        · exact False.elim (h₁ (hcond.mpr h₂))
        · rw [equivVal_def]
          exact Or.inr ⟨isUnstrat_unstrat _ _, isUnstrat_unstrat _ _⟩

  /-- Closed-term substitution preserves bound-stratified formula truth when all free bound
  variables evaluate to non-unstratified values. -/
  theorem s3EvalFormula_instBVar_lc (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (x : ℕ) {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
      {bound : Finset ℕ} {bL : ℕ → ℤ} (φ : TFOFormula P ar)
      (hs : IsBoundStratifiedAt memPred hmem bound bL φ) (hx : x ∉ bound)
      (hnu : ∀ z ∈ freeBVarsFormula φ,
        ¬ IsUnstrat (Function.update env x (s3EvalTerm memPred hmem ρ env t) z)) :
      s3EvalFormula memPred hmem ρ env (instBVarFormula x t φ) ↔
        s3EvalFormula memPred hmem ρ
          (Function.update env x (s3EvalTerm memPred hmem ρ env t)) φ := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula]
      rw [s3EvalFormula_pred_def, s3EvalFormula_pred_def]
      split_ifs with hp
      · exact equivVal_memVal (s3EvalTerm_instBVar_lc memPred hmem ρ env x ht _)
          (s3EvalTerm_instBVar_lc memPred hmem ρ env x ht _)
      · exact Iff.rfl
    | eq s₁ s₂ =>
      rw [isBoundStratifiedAt_eq] at hs
      rcases hs with ⟨l, hs₁, hs₂⟩
      simp only [instBVarFormula, s3EvalFormula_eq]
      have hnu₁ : ¬ IsUnstrat (s3EvalTerm memPred hmem ρ
          (Function.update env x (s3EvalTerm memPred hmem ρ env t)) s₁) :=
        not_isUnstrat_s3EvalTerm_of_strat memPred hmem ρ hs₁ fun z hz ↦
          hnu z (Finset.mem_union_left _ hz)
      have hnu₂ : ¬ IsUnstrat (s3EvalTerm memPred hmem ρ
          (Function.update env x (s3EvalTerm memPred hmem ρ env t)) s₂) :=
        not_isUnstrat_s3EvalTerm_of_strat memPred hmem ρ hs₂ fun z hz ↦
          hnu z (Finset.mem_union_right _ hz)
      exact eqVal_of_equivVal (s3EvalTerm_instBVar_lc memPred hmem ρ env x ht s₁)
        (s3EvalTerm_instBVar_lc memPred hmem ρ env x ht s₂) hnu₁ hnu₂
    | neg ψ =>
      rw [isBoundStratifiedAt_neg] at hs
      simp only [instBVarFormula, s3EvalFormula_neg]
      exact not_congr (s3EvalFormula_instBVar_lc memPred hmem ρ env x ht ψ hs hx hnu)
    | and ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_and] at hs
      simp only [instBVarFormula, s3EvalFormula_and]
      rw [s3EvalFormula_instBVar_lc memPred hmem ρ env x ht ψ₁ hs.1 hx
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_instBVar_lc memPred hmem ρ env x ht ψ₂ hs.2 hx
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | or ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_or] at hs
      simp only [instBVarFormula, s3EvalFormula_or]
      rw [s3EvalFormula_instBVar_lc memPred hmem ρ env x ht ψ₁ hs.1 hx
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_instBVar_lc memPred hmem ρ env x ht ψ₂ hs.2 hx
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | imp ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_imp] at hs
      simp only [instBVarFormula, s3EvalFormula_imp]
      rw [s3EvalFormula_instBVar_lc memPred hmem ρ env x ht ψ₁ hs.1 hx
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_instBVar_lc memPred hmem ρ env x ht ψ₂ hs.2 hx
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | iff ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_iff] at hs
      simp only [instBVarFormula, s3EvalFormula_iff]
      rw [s3EvalFormula_instBVar_lc memPred hmem ρ env x ht ψ₁ hs.1 hx
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_instBVar_lc memPred hmem ρ env x ht ψ₂ hs.2 hx
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | all w ψ =>
      rw [isBoundStratifiedAt_all] at hs
      rcases hs with ⟨l, hψ⟩
      by_cases hwx : w = x
      · subst hwx
        simp only [instBVarFormula, ↓reduceIte, s3EvalFormula_all, Function.update_idem]
      · simp only [instBVarFormula, hwx, ↓reduceIte, s3EvalFormula_all]
        refine forall_congr' fun d ↦ ?_
        have hxw : x ∉ insert w bound := by simp [hx, Ne.symm hwx]
        have ht' : s3EvalTerm memPred hmem ρ (Function.update env w (.par d)) t =
            s3EvalTerm memPred hmem ρ env t :=
          s3EvalTerm_congr memPred hmem t (fun _ _ ↦ rfl) fun z hz ↦
            False.elim (Finset.notMem_empty z (ht ▸ hz))
        have hiff := s3EvalFormula_instBVar_lc memPred hmem ρ (Function.update env w (.par d))
          x ht ψ hψ hxw fun z hz ↦ by
            by_cases hzw : z = w
            · subst hzw; simp [ht', Function.update_of_ne hwx, isUnstrat_par]
            · rw [ht', Function.update_comm hwx, Function.update_of_ne hzw]
              exact hnu z (Finset.mem_erase.mpr ⟨hzw, hz⟩)
        rw [ht', Function.update_comm hwx] at hiff
        exact hiff
    | ex w ψ =>
      rw [isBoundStratifiedAt_ex] at hs
      rcases hs with ⟨l, hψ⟩
      by_cases hwx : w = x
      · subst hwx
        simp only [instBVarFormula, ↓reduceIte, s3EvalFormula_ex, Function.update_idem]
      · simp only [instBVarFormula, hwx, ↓reduceIte, s3EvalFormula_ex]
        refine exists_congr fun d ↦ ?_
        have hxw : x ∉ insert w bound := by simp [hx, Ne.symm hwx]
        have ht' : s3EvalTerm memPred hmem ρ (Function.update env w (.par d)) t =
            s3EvalTerm memPred hmem ρ env t :=
          s3EvalTerm_congr memPred hmem t (fun _ _ ↦ rfl) fun z hz ↦
            False.elim (Finset.notMem_empty z (ht ▸ hz))
        have hiff := s3EvalFormula_instBVar_lc memPred hmem ρ (Function.update env w (.par d))
          x ht ψ hψ hxw fun z hz ↦ by
            by_cases hzw : z = w
            · subst hzw; simp [ht', Function.update_of_ne hwx, isUnstrat_par]
            · rw [ht', Function.update_comm hwx, Function.update_of_ne hzw]
              exact hnu z (Finset.mem_erase.mpr ⟨hzw, hz⟩)
        rw [ht', Function.update_comm hwx] at hiff
        exact hiff
end

end NFTRussellInvariance

end Papers.arxiv_2412_01414
