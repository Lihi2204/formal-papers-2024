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

public import Papers.arxiv_2412_01414.NFCloseBVars

/-!
# Cut-Free Parameter Substitution for `GSNF` on Locally Closed Sequents

Proves that cut-free `GSNF` (`GSNFCF`) is unconditionally closed under parameter substitution
`substParamSequent b₁ b₂` on every locally closed sequent (`LocallyClosedSequent s`), in support
of Section 4 (`main.tex`, line 1022) of Andrzej Indrzejczak, *"Towards Proof-Theoretic Formulation
of the General Theory of Term-Forming Operators"* (`arXiv:2412.01414`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `gsnf_substParam_cutFree_locallyClosed`: unconditional cut-free parameter substitution
  closure in `GSNF` on locally closed sequents, eliminating `(⇒Abs)` / `(Abs⇒)` parameter merges
  cut-free via `(3LL)` and `(⇒=)` against fresh universally quantified wrapper abstracts.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFGSNFSubstParam

variable {P : Type u} {ar : P → ℕ}

private def castSeqGS {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : TFODeriv spec s₂ :=
  h ▸ d

@[simp]
private theorem height_castSeqGS {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : (castSeqGS d h).height = d.height := by
  subst h; rfl

private theorem substParamSequent_mk (b₁ b₂ : ℕ) (Γ Δ : Multiset (TFOFormula P ar)) :
    substParamSequent b₁ b₂ ⟨Γ, Δ⟩ =
      ⟨substParamMultiset b₁ b₂ Γ, substParamMultiset b₁ b₂ Δ⟩ := rfl

/-! ### Cut-Free Parameter-to-Bound-Variable Helpers for `(Abs⇒)` and `(⇒Abs)` -/

mutual
  /-- Replace parameter `b₁` with bound variable `y` throughout a term. -/
  @[expose]
  def p2bTerm (b₁ y : ℕ) : TFOTerm P ar → TFOTerm P ar
    | .bvar w => .bvar w
    | .param a => if a = b₁ then .bvar y else .param a
    | .tfo x φ => .tfo x (p2bFormula b₁ y φ)

  /-- Replace parameter `b₁` with bound variable `y` throughout a formula. -/
  @[expose]
  def p2bFormula (b₁ y : ℕ) : TFOFormula P ar → TFOFormula P ar
    | .pred p args => .pred p fun i ↦ p2bTerm b₁ y (args i)
    | .eq t₁ t₂ => .eq (p2bTerm b₁ y t₁) (p2bTerm b₁ y t₂)
    | .neg φ => .neg (p2bFormula b₁ y φ)
    | .and φ ψ => .and (p2bFormula b₁ y φ) (p2bFormula b₁ y ψ)
    | .or φ ψ => .or (p2bFormula b₁ y φ) (p2bFormula b₁ y ψ)
    | .imp φ ψ => .imp (p2bFormula b₁ y φ) (p2bFormula b₁ y ψ)
    | .iff φ ψ => .iff (p2bFormula b₁ y φ) (p2bFormula b₁ y ψ)
    | .all x φ => .all x (p2bFormula b₁ y φ)
    | .ex x φ => .ex x (p2bFormula b₁ y φ)
end

mutual
  theorem allBVarsTerm_p2bTerm_subset (b₁ y : ℕ) (t : TFOTerm P ar) :
      allBVarsTerm (p2bTerm b₁ y t) ⊆ insert y (allBVarsTerm t) := by
    cases t with
    | bvar w => simp [p2bTerm, allBVarsTerm]
    | param a =>
      by_cases h : a = b₁ <;> simp [p2bTerm, h, allBVarsTerm]
    | tfo x φ =>
      intro w hw
      simp only [p2bTerm, allBVarsTerm, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · have hsub := allBVarsFormula_p2bFormula_subset b₁ y φ hw
        rcases Finset.mem_insert.mp hsub with rfl | hφ
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hφ)

  theorem allBVarsFormula_p2bFormula_subset (b₁ y : ℕ) (φ : TFOFormula P ar) :
      allBVarsFormula (p2bFormula b₁ y φ) ⊆ insert y (allBVarsFormula φ) := by
    cases φ with
    | pred p args =>
      intro w hw
      simp only [p2bFormula, allBVarsFormula, mem_finUnion_iff] at hw
      rcases hw with ⟨i, hi⟩
      have hsub := allBVarsTerm_p2bTerm_subset b₁ y (args i) hi
      rcases Finset.mem_insert.mp hsub with rfl | hmem
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (by simp only [allBVarsFormula, mem_finUnion_iff]; exact ⟨i, hmem⟩)
    | eq t₁ t₂ =>
      intro w hw
      simp only [p2bFormula, allBVarsFormula, Finset.mem_union] at hw
      rcases hw with h | h
      · have hsub := allBVarsTerm_p2bTerm_subset b₁ y t₁ h
        rcases Finset.mem_insert.mp hsub with rfl | hmem
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [allBVarsFormula, hmem])
      · have hsub := allBVarsTerm_p2bTerm_subset b₁ y t₂ h
        rcases Finset.mem_insert.mp hsub with rfl | hmem
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [allBVarsFormula, hmem])
    | neg ψ => exact allBVarsFormula_p2bFormula_subset b₁ y ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      intro w hw
      simp only [p2bFormula, allBVarsFormula, Finset.mem_union] at hw
      rcases hw with h | h
      · rcases Finset.mem_insert.mp (allBVarsFormula_p2bFormula_subset b₁ y ψ₁ h) with rfl | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [allBVarsFormula, hm])
      · rcases Finset.mem_insert.mp (allBVarsFormula_p2bFormula_subset b₁ y ψ₂ h) with rfl | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [allBVarsFormula, hm])
    | all x ψ | ex x ψ =>
      intro w hw
      simp only [p2bFormula, allBVarsFormula, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_insert.mp (allBVarsFormula_p2bFormula_subset b₁ y ψ hw) with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
end

mutual
  theorem freeBVarsTerm_p2bTerm_subset (b₁ y : ℕ) (t : TFOTerm P ar) :
      freeBVarsTerm (p2bTerm b₁ y t) ⊆ insert y (freeBVarsTerm t) := by
    cases t with
    | bvar w => simp [p2bTerm, freeBVarsTerm]
    | param a =>
      by_cases h : a = b₁ <;> simp [p2bTerm, h, freeBVarsTerm]
    | tfo x φ =>
      intro w hw
      simp only [p2bTerm, freeBVarsTerm, Finset.mem_erase] at hw
      have hsub := freeBVarsFormula_p2bFormula_subset b₁ y φ hw.2
      rcases Finset.mem_insert.mp hsub with rfl | hmem
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by simp [freeBVarsTerm, hw.1, hmem])

  theorem freeBVarsFormula_p2bFormula_subset (b₁ y : ℕ) (φ : TFOFormula P ar) :
      freeBVarsFormula (p2bFormula b₁ y φ) ⊆ insert y (freeBVarsFormula φ) := by
    cases φ with
    | pred p args =>
      intro w hw
      simp only [p2bFormula, freeBVarsFormula, mem_finUnion_iff] at hw
      rcases hw with ⟨i, hi⟩
      rcases Finset.mem_insert.mp (freeBVarsTerm_p2bTerm_subset b₁ y (args i) hi) with rfl | hm
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (by simp only [freeBVarsFormula, mem_finUnion_iff]; exact ⟨i, hm⟩)
    | eq t₁ t₂ =>
      intro w hw
      simp only [p2bFormula, freeBVarsFormula, Finset.mem_union] at hw
      rcases hw with h | h
      · rcases Finset.mem_insert.mp (freeBVarsTerm_p2bTerm_subset b₁ y t₁ h) with rfl | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [freeBVarsFormula, hm])
      · rcases Finset.mem_insert.mp (freeBVarsTerm_p2bTerm_subset b₁ y t₂ h) with rfl | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [freeBVarsFormula, hm])
    | neg ψ => exact freeBVarsFormula_p2bFormula_subset b₁ y ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      intro w hw
      simp only [p2bFormula, freeBVarsFormula, Finset.mem_union] at hw
      rcases hw with h | h
      · rcases Finset.mem_insert.mp (freeBVarsFormula_p2bFormula_subset b₁ y ψ₁ h) with rfl | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [freeBVarsFormula, hm])
      · rcases Finset.mem_insert.mp (freeBVarsFormula_p2bFormula_subset b₁ y ψ₂ h) with rfl | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [freeBVarsFormula, hm])
    | all x ψ | ex x ψ =>
      intro w hw
      simp only [p2bFormula, freeBVarsFormula, Finset.mem_erase] at hw
      rcases Finset.mem_insert.mp (freeBVarsFormula_p2bFormula_subset b₁ y ψ hw.2) with rfl | hm
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by simp [freeBVarsFormula, hw.1, hm])
end

mutual
  theorem paramsTerm_p2bTerm_subset (b₁ y : ℕ) (t : TFOTerm P ar) :
      paramsTerm (p2bTerm b₁ y t) ⊆ paramsTerm t := by
    cases t with
    | bvar _ => simp [p2bTerm, paramsTerm]
    | param a => by_cases h : a = b₁ <;> simp [p2bTerm, h, paramsTerm]
    | tfo _ φ => exact paramsFormula_p2bFormula_subset b₁ y φ

  theorem paramsFormula_p2bFormula_subset (b₁ y : ℕ) (φ : TFOFormula P ar) :
      paramsFormula (p2bFormula b₁ y φ) ⊆ paramsFormula φ := by
    cases φ with
    | pred p args =>
      intro a ha
      simp only [p2bFormula, paramsFormula, mem_finUnion_iff] at ha ⊢
      rcases ha with ⟨i, hi⟩
      exact ⟨i, paramsTerm_p2bTerm_subset b₁ y (args i) hi⟩
    | eq t₁ t₂ =>
      exact Finset.union_subset_union (paramsTerm_p2bTerm_subset b₁ y t₁)
        (paramsTerm_p2bTerm_subset b₁ y t₂)
    | neg ψ => exact paramsFormula_p2bFormula_subset b₁ y ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact Finset.union_subset_union (paramsFormula_p2bFormula_subset b₁ y ψ₁)
        (paramsFormula_p2bFormula_subset b₁ y ψ₂)
    | all _ ψ | ex _ ψ => exact paramsFormula_p2bFormula_subset b₁ y ψ
end

mutual
  theorem instBVarTerm_y_p2bTerm {b₁ y c : ℕ} (s : TFOTerm P ar)
      (hy : y ∉ allBVarsTerm s) :
      instBVarTerm y (.param c) (p2bTerm b₁ y s) = substParamTerm b₁ c s := by
    cases s with
    | bvar w =>
      simp only [allBVarsTerm, Finset.mem_singleton] at hy
      simp [p2bTerm, instBVarTerm, substParamTerm, Ne.symm hy]
    | param a =>
      by_cases h : a = b₁ <;> simp [p2bTerm, instBVarTerm, substParamTerm, h]
    | tfo w ψ =>
      simp only [allBVarsTerm, Finset.mem_insert, not_or] at hy
      simp only [p2bTerm, instBVarTerm, substParamTerm, Ne.symm hy.1, ↓reduceIte,
        TFOTerm.tfo.injEq, true_and]
      exact instBVarFormula_y_p2bFormula ψ hy.2

  theorem instBVarFormula_y_p2bFormula {b₁ y c : ℕ} (φ : TFOFormula P ar)
      (hy : y ∉ allBVarsFormula φ) :
      instBVarFormula y (.param c) (p2bFormula b₁ y φ) = substParamFormula b₁ c φ := by
    cases φ with
    | pred p args =>
      simp only [allBVarsFormula, mem_finUnion_iff, not_exists] at hy
      simp only [p2bFormula, instBVarFormula, substParamFormula, TFOFormula.pred.injEq,
        heq_eq_eq, true_and]
      funext i
      exact instBVarTerm_y_p2bTerm (args i) (hy i)
    | eq t₁ t₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      simp [p2bFormula, instBVarFormula, substParamFormula,
        instBVarTerm_y_p2bTerm t₁ hy.1, instBVarTerm_y_p2bTerm t₂ hy.2]
    | neg ψ =>
      simp only [p2bFormula, instBVarFormula, substParamFormula, TFOFormula.neg.injEq]
      exact instBVarFormula_y_p2bFormula ψ hy
    | and ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      simp [p2bFormula, instBVarFormula, substParamFormula,
        instBVarFormula_y_p2bFormula ψ₁ hy.1, instBVarFormula_y_p2bFormula ψ₂ hy.2]
    | or ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      simp [p2bFormula, instBVarFormula, substParamFormula,
        instBVarFormula_y_p2bFormula ψ₁ hy.1, instBVarFormula_y_p2bFormula ψ₂ hy.2]
    | imp ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      simp [p2bFormula, instBVarFormula, substParamFormula,
        instBVarFormula_y_p2bFormula ψ₁ hy.1, instBVarFormula_y_p2bFormula ψ₂ hy.2]
    | iff ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      simp [p2bFormula, instBVarFormula, substParamFormula,
        instBVarFormula_y_p2bFormula ψ₁ hy.1, instBVarFormula_y_p2bFormula ψ₂ hy.2]
    | all w ψ =>
      simp only [allBVarsFormula, Finset.mem_insert, not_or] at hy
      simp [p2bFormula, instBVarFormula, substParamFormula, Ne.symm hy.1,
        instBVarFormula_y_p2bFormula ψ hy.2]
    | ex w ψ =>
      simp only [allBVarsFormula, Finset.mem_insert, not_or] at hy
      simp [p2bFormula, instBVarFormula, substParamFormula, Ne.symm hy.1,
        instBVarFormula_y_p2bFormula ψ hy.2]
end

mutual
  theorem isStratifiedTermAt_p2bTerm {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl paramLvl : ℕ → ℤ) (b₁ y : ℕ) (t : TFOTerm P ar) (lvl : ℤ)
      (hy : y ∉ allBVarsTerm t)
      (h : IsStratifiedTermAt memPred hmem bvarLvl paramLvl t lvl) :
      IsStratifiedTermAt memPred hmem (Function.update bvarLvl y (paramLvl b₁)) paramLvl
        (p2bTerm b₁ y t) lvl := by
    cases t with
    | bvar w =>
      simp only [allBVarsTerm, Finset.mem_singleton] at hy
      simp only [p2bTerm, isStratifiedTermAt_bvar, Function.update_of_ne (Ne.symm hy)]
      exact h
    | param a =>
      by_cases hab : a = b₁
      · subst hab; simpa [p2bTerm] using h
      · simpa [p2bTerm, hab] using h
    | tfo w ψ =>
      simp only [allBVarsTerm, Finset.mem_insert, not_or] at hy
      simp only [p2bTerm, isStratifiedTermAt_tfo]
      rw [Function.update_comm hy.1]
      exact isStratifiedAt_p2bFormula (Function.update bvarLvl w (lvl - 1)) paramLvl b₁ y ψ hy.2 h

  theorem isStratifiedAt_p2bFormula {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl paramLvl : ℕ → ℤ) (b₁ y : ℕ) (φ : TFOFormula P ar)
      (hy : y ∉ allBVarsFormula φ)
      (h : IsStratifiedAt memPred hmem bvarLvl paramLvl φ) :
      IsStratifiedAt memPred hmem (Function.update bvarLvl y (paramLvl b₁)) paramLvl
        (p2bFormula b₁ y φ) := by
    cases φ with
    | pred p args =>
      simp only [allBVarsFormula, mem_finUnion_iff, not_exists] at hy
      rcases h with ⟨hp, l, h0, h1⟩
      refine ⟨hp, l, ?_, ?_⟩
      · exact isStratifiedTermAt_p2bTerm bvarLvl paramLvl b₁ y _ l (hy _) h0
      · exact isStratifiedTermAt_p2bTerm bvarLvl paramLvl b₁ y _ (l + 1) (hy _) h1
    | eq t₁ t₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      rcases h with ⟨l, h1, h2⟩
      exact ⟨l,
        isStratifiedTermAt_p2bTerm bvarLvl paramLvl b₁ y t₁ l hy.1 h1,
        isStratifiedTermAt_p2bTerm bvarLvl paramLvl b₁ y t₂ l hy.2 h2⟩
    | neg ψ => exact isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y ψ hy h
    | and ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      exact ⟨isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y ψ₁ hy.1 h.1,
        isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y ψ₂ hy.2 h.2⟩
    | or ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      exact ⟨isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y ψ₁ hy.1 h.1,
        isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y ψ₂ hy.2 h.2⟩
    | imp ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      exact ⟨isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y ψ₁ hy.1 h.1,
        isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y ψ₂ hy.2 h.2⟩
    | iff ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hy
      exact ⟨isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y ψ₁ hy.1 h.1,
        isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y ψ₂ hy.2 h.2⟩
    | all w ψ =>
      simp only [allBVarsFormula, Finset.mem_insert, not_or] at hy
      rcases h with ⟨l, hψ⟩
      refine ⟨l, ?_⟩
      rw [Function.update_comm hy.1]
      exact isStratifiedAt_p2bFormula (Function.update bvarLvl w l) paramLvl b₁ y ψ hy.2 hψ
    | ex w ψ =>
      simp only [allBVarsFormula, Finset.mem_insert, not_or] at hy
      rcases h with ⟨l, hψ⟩
      refine ⟨l, ?_⟩
      rw [Function.update_comm hy.1]
      exact isStratifiedAt_p2bFormula (Function.update bvarLvl w l) paramLvl b₁ y ψ hy.2 hψ
end

mutual
  theorem isStratifiedTermAt_congr_bvarLvl_loc {memPred : P} {hmem : ar memPred = 2}
      (b₁ b₂ paramLvl : ℕ → ℤ) (t : TFOTerm P ar) (lvl : ℤ)
      (h : ∀ y ∈ freeBVarsTerm t, b₁ y = b₂ y) :
      IsStratifiedTermAt memPred hmem b₁ paramLvl t lvl →
        IsStratifiedTermAt memPred hmem b₂ paramLvl t lvl := by
    cases t with
    | bvar x =>
      simp only [isStratifiedTermAt_bvar]
      intro hx; rw [← h x (by simp [freeBVarsTerm])]; exact hx
    | param _ => exact id
    | tfo x ψ =>
      apply isStratifiedAt_congr_bvarLvl_loc
      intro y hy
      by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, h y (by simp [freeBVarsTerm, hyx, hy])]

  theorem isStratifiedAt_congr_bvarLvl_loc {memPred : P} {hmem : ar memPred = 2}
      (b₁ b₂ paramLvl : ℕ → ℤ) (φ : TFOFormula P ar)
      (h : ∀ y ∈ freeBVarsFormula φ, b₁ y = b₂ y) :
      IsStratifiedAt memPred hmem b₁ paramLvl φ →
        IsStratifiedAt memPred hmem b₂ paramLvl φ := by
    cases φ with
    | pred p args =>
      intro ⟨hp, l, h0, h1⟩
      refine ⟨hp, l, ?_, ?_⟩
      · exact isStratifiedTermAt_congr_bvarLvl_loc b₁ b₂ paramLvl _ l
          (fun y hy ↦ h y (by simp only [freeBVarsFormula, mem_finUnion_iff]; exact ⟨_, hy⟩)) h0
      · exact isStratifiedTermAt_congr_bvarLvl_loc b₁ b₂ paramLvl _ (l + 1)
          (fun y hy ↦ h y (by simp only [freeBVarsFormula, mem_finUnion_iff]; exact ⟨_, hy⟩)) h1
    | eq t₁ t₂ =>
      intro ⟨l, h1, h2⟩
      exact ⟨l,
        isStratifiedTermAt_congr_bvarLvl_loc b₁ b₂ paramLvl t₁ l
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h1,
        isStratifiedTermAt_congr_bvarLvl_loc b₁ b₂ paramLvl t₂ l
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h2⟩
    | neg ψ => exact isStratifiedAt_congr_bvarLvl_loc b₁ b₂ paramLvl ψ h
    | and ψ₁ ψ₂ =>
      intro ⟨h1, h2⟩
      exact ⟨isStratifiedAt_congr_bvarLvl_loc b₁ b₂ paramLvl ψ₁
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h1,
        isStratifiedAt_congr_bvarLvl_loc b₁ b₂ paramLvl ψ₂
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h2⟩
    | or ψ₁ ψ₂ =>
      intro ⟨h1, h2⟩
      exact ⟨isStratifiedAt_congr_bvarLvl_loc b₁ b₂ paramLvl ψ₁
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h1,
        isStratifiedAt_congr_bvarLvl_loc b₁ b₂ paramLvl ψ₂
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h2⟩
    | imp ψ₁ ψ₂ =>
      intro ⟨h1, h2⟩
      exact ⟨isStratifiedAt_congr_bvarLvl_loc b₁ b₂ paramLvl ψ₁
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h1,
        isStratifiedAt_congr_bvarLvl_loc b₁ b₂ paramLvl ψ₂
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h2⟩
    | iff ψ₁ ψ₂ =>
      intro ⟨h1, h2⟩
      exact ⟨isStratifiedAt_congr_bvarLvl_loc b₁ b₂ paramLvl ψ₁
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h1,
        isStratifiedAt_congr_bvarLvl_loc b₁ b₂ paramLvl ψ₂
          (fun y hy ↦ h y (by simp [freeBVarsFormula, hy])) h2⟩
    | all x ψ =>
      intro ⟨l, hψ⟩
      refine ⟨l, isStratifiedAt_congr_bvarLvl_loc (Function.update b₁ x l)
        (Function.update b₂ x l) paramLvl ψ ?_ hψ⟩
      intro y hy
      by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, h y (by simp [freeBVarsFormula, hyx, hy])]
    | ex x ψ =>
      intro ⟨l, hψ⟩
      refine ⟨l, isStratifiedAt_congr_bvarLvl_loc (Function.update b₁ x l)
        (Function.update b₂ x l) paramLvl ψ ?_ hψ⟩
      intro y hy
      by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, h y (by simp [freeBVarsFormula, hyx, hy])]
end

mutual
  theorem isStratifiedTermAt_instBVar_bvar {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl paramLvl : ℕ → ℤ) {x z : ℕ} (hlvl : bvarLvl z = bvarLvl x)
      (t : TFOTerm P ar) (lvl : ℤ) (hz : z ∉ allBVarsTerm t)
      (h : IsStratifiedTermAt memPred hmem bvarLvl paramLvl t lvl) :
      IsStratifiedTermAt memPred hmem bvarLvl paramLvl (instBVarTerm x (.bvar z) t) lvl := by
    cases t with
    | bvar w =>
      by_cases hwx : w = x
      · subst hwx; simpa [instBVarTerm, hlvl] using h
      · simpa [instBVarTerm, hwx] using h
    | param _ => exact h
    | tfo w ψ =>
      simp only [allBVarsTerm, Finset.mem_insert, not_or] at hz
      by_cases hwx : w = x
      · subst hwx; simpa [instBVarTerm] using h
      · simp only [instBVarTerm, hwx, ↓reduceIte, isStratifiedTermAt_tfo]
        have hlvl' : Function.update bvarLvl w (lvl - 1) z =
            Function.update bvarLvl w (lvl - 1) x := by
          rw [Function.update_of_ne hz.1, Function.update_of_ne (Ne.symm hwx)]
          exact hlvl
        exact isStratifiedAt_instBVar_bvar (Function.update bvarLvl w (lvl - 1)) paramLvl
          hlvl' ψ hz.2 h

  theorem isStratifiedAt_instBVar_bvar {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl paramLvl : ℕ → ℤ) {x z : ℕ} (hlvl : bvarLvl z = bvarLvl x)
      (φ : TFOFormula P ar) (hz : z ∉ allBVarsFormula φ)
      (h : IsStratifiedAt memPred hmem bvarLvl paramLvl φ) :
      IsStratifiedAt memPred hmem bvarLvl paramLvl (instBVarFormula x (.bvar z) φ) := by
    cases φ with
    | pred p args =>
      simp only [allBVarsFormula, mem_finUnion_iff, not_exists] at hz
      rcases h with ⟨hp, l, h0, h1⟩
      refine ⟨hp, l, ?_, ?_⟩
      · exact isStratifiedTermAt_instBVar_bvar bvarLvl paramLvl hlvl _ l (hz _) h0
      · exact isStratifiedTermAt_instBVar_bvar bvarLvl paramLvl hlvl _ (l + 1) (hz _) h1
    | eq t₁ t₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hz
      rcases h with ⟨l, h1, h2⟩
      exact ⟨l,
        isStratifiedTermAt_instBVar_bvar bvarLvl paramLvl hlvl t₁ l hz.1 h1,
        isStratifiedTermAt_instBVar_bvar bvarLvl paramLvl hlvl t₂ l hz.2 h2⟩
    | neg ψ => exact isStratifiedAt_instBVar_bvar bvarLvl paramLvl hlvl ψ hz h
    | and ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hz
      exact ⟨isStratifiedAt_instBVar_bvar bvarLvl paramLvl hlvl ψ₁ hz.1 h.1,
        isStratifiedAt_instBVar_bvar bvarLvl paramLvl hlvl ψ₂ hz.2 h.2⟩
    | or ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hz
      exact ⟨isStratifiedAt_instBVar_bvar bvarLvl paramLvl hlvl ψ₁ hz.1 h.1,
        isStratifiedAt_instBVar_bvar bvarLvl paramLvl hlvl ψ₂ hz.2 h.2⟩
    | imp ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hz
      exact ⟨isStratifiedAt_instBVar_bvar bvarLvl paramLvl hlvl ψ₁ hz.1 h.1,
        isStratifiedAt_instBVar_bvar bvarLvl paramLvl hlvl ψ₂ hz.2 h.2⟩
    | iff ψ₁ ψ₂ =>
      simp only [allBVarsFormula, Finset.mem_union, not_or] at hz
      exact ⟨isStratifiedAt_instBVar_bvar bvarLvl paramLvl hlvl ψ₁ hz.1 h.1,
        isStratifiedAt_instBVar_bvar bvarLvl paramLvl hlvl ψ₂ hz.2 h.2⟩
    | all w ψ =>
      simp only [allBVarsFormula, Finset.mem_insert, not_or] at hz
      rcases h with ⟨l, hψ⟩
      by_cases hwx : w = x
      · subst hwx; simpa [instBVarFormula] using ⟨l, hψ⟩
      · simp only [instBVarFormula, hwx, ↓reduceIte]
        refine ⟨l, ?_⟩
        have hlvl' : Function.update bvarLvl w l z = Function.update bvarLvl w l x := by
          rw [Function.update_of_ne hz.1, Function.update_of_ne (Ne.symm hwx)]
          exact hlvl
        exact isStratifiedAt_instBVar_bvar (Function.update bvarLvl w l) paramLvl hlvl' ψ hz.2 hψ
    | ex w ψ =>
      simp only [allBVarsFormula, Finset.mem_insert, not_or] at hz
      rcases h with ⟨l, hψ⟩
      by_cases hwx : w = x
      · subst hwx; simpa [instBVarFormula] using ⟨l, hψ⟩
      · simp only [instBVarFormula, hwx, ↓reduceIte]
        refine ⟨l, ?_⟩
        have hlvl' : Function.update bvarLvl w l z = Function.update bvarLvl w l x := by
          rw [Function.update_of_ne hz.1, Function.update_of_ne (Ne.symm hwx)]
          exact hlvl
        exact isStratifiedAt_instBVar_bvar (Function.update bvarLvl w l) paramLvl hlvl' ψ hz.2 hψ
end

/-- Canonical closed stratified universal class term `{0 | 0 = 0}`. -/
@[expose]
def nfUniv : TFOTerm P ar :=
  .tfo 0 (.eq (.bvar 0) (.bvar 0))

theorem locallyClosedTerm_nfUniv : LocallyClosedTerm (nfUniv : TFOTerm P ar) := by
  simp [locallyClosedTerm_def, nfUniv, freeBVarsTerm, freeBVarsFormula]

theorem isStratified_nfUniv (memPred : P) (hmem : ar memPred = 2) :
    IsStratified memPred hmem (.eq (.bvar 0) (.bvar 0)) :=
  isStratified_eq_bvar_self memPred hmem 0

/-- Stratified helper formula `∀ y, (φ[b₁ := y])[x := z] → z ∈ {x | φ[b₁ := y]}`. -/
@[expose]
def psiR (memPred : P) (hmem : ar memPred = 2) (b₁ x y z : ℕ)
    (φ : TFOFormula P ar) : TFOFormula P ar :=
  let φ_y := p2bFormula b₁ y φ
  .all y (.imp (instBVarFormula x (.bvar z) φ_y) (memAtom memPred hmem (.bvar z) (.tfo x φ_y)))

/-- Stratified helper formula `∀ y, z ∈ {x | φ[b₁ := y]} → (φ[b₁ := y])[x := z]`. -/
@[expose]
def psiL (memPred : P) (hmem : ar memPred = 2) (b₁ x y z : ℕ)
    (φ : TFOFormula P ar) : TFOFormula P ar :=
  let φ_y := p2bFormula b₁ y φ
  .all y (.imp (memAtom memPred hmem (.bvar z) (.tfo x φ_y)) (instBVarFormula x (.bvar z) φ_y))

theorem isStratified_psiR_and_psiL {memPred : P} {hmem : ar memPred = 2}
    {b₁ x y z : ℕ} {φ : TFOFormula P ar}
    (hy : y ∉ allBVarsFormula φ) (hyx : y ≠ x)
    (hz : z ∉ allBVarsFormula φ) (hzx : z ≠ x) (hyz : y ≠ z)
    (hstrat : IsStratified memPred hmem φ) :
    IsStratified memPred hmem (psiR memPred hmem b₁ x y z φ) ∧
      IsStratified memPred hmem (psiL memPred hmem b₁ x y z φ) := by
  rcases hstrat with ⟨bvarLvl, paramLvl, hsat⟩
  let φ_y := p2bFormula b₁ y φ
  have hsat_y := isStratifiedAt_p2bFormula bvarLvl paramLvl b₁ y φ hy hsat
  have hz_y : z ∉ allBVarsFormula φ_y := by
    intro hmem'
    rcases Finset.mem_insert.mp (allBVarsFormula_p2bFormula_subset b₁ y φ hmem') with h1 | h2
    · exact hyz h1.symm
    · exact hz h2
  let bvarLvl' := Function.update bvarLvl z (bvarLvl x)
  let B := Function.update bvarLvl' y (paramLvl b₁)
  have hBz : B z = bvarLvl x := by
    dsimp [B, bvarLvl']
    rw [Function.update_of_ne (Ne.symm hyz), Function.update_self]
  have hBx : B x = bvarLvl x := by
    dsimp [B, bvarLvl']
    rw [Function.update_of_ne hyx.symm, Function.update_of_ne hzx.symm]
  have hsat_B : IsStratifiedAt memPred hmem B paramLvl φ_y := by
    refine isStratifiedAt_congr_bvarLvl_loc (Function.update bvarLvl y (paramLvl b₁)) B
      paramLvl φ_y ?_ hsat_y
    intro w hw
    by_cases hwy : w = y
    · subst hwy; simp [B]
    · have hwz : w ≠ z := fun heq ↦ hz_y (heq ▸ freeBVarsFormula_subset_allBVarsFormula φ_y hw)
      simp [B, bvarLvl', hwy, hwz]
  have hinst_B : IsStratifiedAt memPred hmem B paramLvl (instBVarFormula x (.bvar z) φ_y) :=
    isStratifiedAt_instBVar_bvar B paramLvl (by rw [hBz, hBx]) φ_y hz_y hsat_B
  have hmem_B : IsStratifiedAt memPred hmem B paramLvl
      (memAtom memPred hmem (.bvar z) (.tfo x φ_y)) := by
    rw [isStratifiedAt_memAtom]
    refine ⟨bvarLvl x, ?_, ?_⟩
    · simp only [isStratifiedTermAt_bvar]; exact hBz
    · simp only [isStratifiedTermAt_tfo]
      have heq_lvl : bvarLvl x + 1 - 1 = bvarLvl x := by omega
      rw [heq_lvl]
      refine isStratifiedAt_congr_bvarLvl_loc B (Function.update B x (bvarLvl x)) paramLvl φ_y
        ?_ hsat_B
      intro w _
      by_cases hwx : w = x
      · subst hwx; simp [hBx]
      · simp [hwx]
  exact ⟨⟨bvarLvl', paramLvl, paramLvl b₁, hinst_B, hmem_B⟩,
    ⟨bvarLvl', paramLvl, paramLvl b₁, hmem_B, hinst_B⟩⟩

theorem locallyClosed_tfo_psi {x y z : ℕ} {φ : TFOFormula P ar}
    (_htφ : LocallyClosedTerm (.tfo x φ)) (ψ_inner : TFOFormula P ar)
    (hsub : freeBVarsFormula ψ_inner ⊆ {z, y}) :
    LocallyClosedTerm (.tfo z (.all y ψ_inner)) := by
  rw [locallyClosedTerm_def, freeBVarsTerm]
  ext w
  simp only [Finset.mem_erase, freeBVarsFormula, Finset.notMem_empty, iff_false, not_and]
  intro hwz hwy hw
  have hmem := hsub hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact hwz rfl
  · exact hwy rfl

theorem freeBVars_psi_inner_subset {memPred : P} {hmem : ar memPred = 2}
    {b₁ x y z : ℕ} {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ)) :
    let φ_y := p2bFormula b₁ y φ
    freeBVarsFormula (.imp (instBVarFormula x (.bvar z) φ_y)
      (memAtom memPred hmem (.bvar z) (.tfo x φ_y))) ⊆ {z, y} := by
  intro φ_y w hw
  have hfree_φ : freeBVarsFormula φ ⊆ {x} := by
    intro u hu
    by_cases hux : u = x
    · simp [hux]
    · have : u ∈ freeBVarsTerm (.tfo x φ) := by simp [freeBVarsTerm, hux, hu]
      rw [htφ] at this
      simp at this
  have hfree_y : freeBVarsFormula φ_y ⊆ {y, x} := by
    intro u hu
    rcases Finset.mem_insert.mp (freeBVarsFormula_p2bFormula_subset b₁ y φ hu) with rfl | hm
    · simp
    · have hux := hfree_φ hm
      simp only [Finset.mem_singleton] at hux
      simp [hux]
  simp only [freeBVarsFormula, freeBVarsFormula_memAtom, freeBVarsTerm, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_erase] at hw
  rcases hw with h1 | rfl | ⟨hwx, hwy⟩
  · have hsub := freeBVarsFormula_instBVarFormula_subset x (.bvar z) φ_y h1
    simp only [freeBVarsTerm, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hsub
    rcases hsub with ⟨hwx, hm⟩ | rfl
    · have := hfree_y hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · simp
      · exact absurd rfl hwx
    · simp
  · simp
  · have := hfree_y hwy
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · simp
    · exact absurd rfl hwx

theorem freeBVars_psiL_inner_subset {memPred : P} {hmem : ar memPred = 2}
    {b₁ x y z : ℕ} {φ : TFOFormula P ar} (htφ : LocallyClosedTerm (.tfo x φ)) :
    let φ_y := p2bFormula b₁ y φ
    freeBVarsFormula (.imp (memAtom memPred hmem (.bvar z) (.tfo x φ_y))
      (instBVarFormula x (.bvar z) φ_y)) ⊆ {z, y} := by
  intro φ_y w hw
  apply freeBVars_psi_inner_subset (memPred := memPred) (hmem := hmem) (b₁ := b₁)
    (x := x) (y := y) (z := z) htφ
  simp only [freeBVarsFormula, Finset.union_comm] at hw ⊢
  exact hw

theorem inst_z_psiR {memPred : P} {hmem : ar memPred = 2}
    {b₁ x y z : ℕ} {φ : TFOFormula P ar} {t : TFOTerm P ar}
    (hyz : y ≠ z) (hzx : z ≠ x) (hz : z ∉ allBVarsFormula φ) :
    let φ_y := p2bFormula b₁ y φ
    instBVarFormula z t (psiR memPred hmem b₁ x y z φ) =
      .all y (.imp (instBVarFormula x t φ_y) (memAtom memPred hmem t (.tfo x φ_y))) := by
  intro φ_y
  dsimp only [φ_y]
  have hz_y : z ∉ allBVarsFormula (p2bFormula b₁ y φ) := by
    intro hmem'
    rcases Finset.mem_insert.mp (allBVarsFormula_p2bFormula_subset b₁ y φ hmem') with h1 | h2
    · exact hyz h1.symm
    · exact hz h2
  have hz_free : z ∉ freeBVarsFormula (p2bFormula b₁ y φ) :=
    fun h ↦ hz_y (freeBVarsFormula_subset_allBVarsFormula _ h)
  simp only [psiR, instBVarFormula, hyz, ↓reduceIte, instBVarFormula_memAtom, instBVarTerm,
    hzx.symm, instBVarFormula_not_mem hz_free]
  rw [instBVarFormula_bvar_subst hz_y]

theorem inst_z_psiL {memPred : P} {hmem : ar memPred = 2}
    {b₁ x y z : ℕ} {φ : TFOFormula P ar} {t : TFOTerm P ar}
    (hyz : y ≠ z) (hzx : z ≠ x) (hz : z ∉ allBVarsFormula φ) :
    let φ_y := p2bFormula b₁ y φ
    instBVarFormula z t (psiL memPred hmem b₁ x y z φ) =
      .all y (.imp (memAtom memPred hmem t (.tfo x φ_y)) (instBVarFormula x t φ_y)) := by
  intro φ_y
  dsimp only [φ_y]
  have hz_y : z ∉ allBVarsFormula (p2bFormula b₁ y φ) := by
    intro hmem'
    rcases Finset.mem_insert.mp (allBVarsFormula_p2bFormula_subset b₁ y φ hmem') with h1 | h2
    · exact hyz h1.symm
    · exact hz h2
  have hz_free : z ∉ freeBVarsFormula (p2bFormula b₁ y φ) :=
    fun h ↦ hz_y (freeBVarsFormula_subset_allBVarsFormula _ h)
  simp only [psiL, instBVarFormula, hyz, ↓reduceIte, instBVarFormula_memAtom, instBVarTerm,
    hzx.symm, instBVarFormula_not_mem hz_free]
  rw [instBVarFormula_bvar_subst hz_y]

theorem inst_y_after_inst_x {b₁ x y c : ℕ} {φ : TFOFormula P ar}
    {t : TFOTerm P ar} (ht : LocallyClosedTerm t) (hyx : y ≠ x) (hy : y ∉ allBVarsFormula φ) :
    instBVarFormula y (.param c) (instBVarFormula x t (p2bFormula b₁ y φ)) =
      instBVarFormula x t (substParamFormula b₁ c φ) := by
  rw [instBVarFormula_comm hyx (locallyClosedTerm_param c) ht,
    instBVarFormula_y_p2bFormula φ hy]

private noncomputable def gsnfMemUnivCutFree {memPred : P} {hmem : ar memPred = 2}
    (t : TFOTerm P ar) (ht : LocallyClosedTerm t) (Γ Δ : Multiset (TFOFormula P ar)) :
    TFODeriv (GSNFCF memPred hmem) ⟨Γ, memAtom memPred hmem t nfUniv ::ₘ Δ⟩ := by
  refine .nfAbsR rfl rfl 0 t ht (isStratified_nfUniv memPred hmem) ?_
  simpa [instBVarFormula, instBVarTerm] using gsnfReflEqCutFree t ht Γ Δ

private noncomputable def gsnfUnivEqSR_cutFree {memPred : P} {hmem : ar memPred = 2}
    (b₁ x y z : ℕ) {φ : TFOFormula P ar}
    (htφ : LocallyClosedTerm (.tfo x φ)) (hstrat : IsStratified memPred hmem φ)
    (hy : y ∉ allBVarsFormula φ) (hyx : y ≠ x)
    (hz : z ∉ allBVarsFormula φ) (hzx : z ≠ x) (hyz : y ≠ z)
    (Γ Δ : Multiset (TFOFormula P ar)) :
    TFODeriv (GSNFCF memPred hmem)
      ⟨Γ, .eq nfUniv (.tfo z (psiR memPred hmem b₁ x y z φ)) ::ₘ Δ⟩ := by
  let S₃ : TFOTerm P ar := .tfo z (psiR memPred hmem b₁ x y z φ)
  have hS₃_lc : LocallyClosedTerm S₃ :=
    locallyClosed_tfo_psi htφ _
      (freeBVars_psi_inner_subset (memPred := memPred) (hmem := hmem) (b₁ := b₁) htφ)
  have hstrat_psi := (isStratified_psiR_and_psiL (b₁ := b₁) hy hyx hz hzx hyz hstrat).1
  let c₁ := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪
    paramsTerm (nfUniv : TFOTerm P ar) ∪ paramsTerm S₃)
  have hc₁ : c₁ ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪
      paramsTerm (nfUniv : TFOTerm P ar) ∪ paramsTerm S₃ :=
    freshParam_not_mem _
  refine .quineEqR rfl rfl c₁ nfUniv S₃ locallyClosedTerm_nfUniv hS₃_lc hc₁ ?_ ?_
  · let Γ₁ := memAtom memPred hmem (.param c₁) nfUniv ::ₘ Γ
    let φ_y := p2bFormula b₁ y φ
    let c₂ := freshParam (paramsMultiset Γ₁ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {c₁})
    have hc₂ : c₂ ∉ paramsMultiset Γ₁ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {c₁} :=
      freshParam_not_mem _
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hc₂
    have hc₂_sub : c₂ ∉ paramsMultiset Γ₁ ∪ paramsMultiset Δ ∪
        paramsFormula (.imp (instBVarFormula x (.param c₁) φ_y)
          (memAtom memPred hmem (.param c₁) (.tfo x φ_y))) := by
      simp only [Finset.mem_union, not_or, paramsFormula, paramsFormula_memAtom, paramsTerm,
        Finset.mem_singleton]
      refine ⟨⟨hc₂.1.1.1, hc₂.1.1.2⟩, ⟨fun h ↦ ?_, hc₂.2, fun h ↦ hc₂.1.2
        (paramsFormula_p2bFormula_subset b₁ y φ h)⟩⟩
      have hsub := paramsFormula_instBVarFormula_subset x (.param c₁) φ_y h
      rcases Finset.mem_union.mp hsub with hmem1 | hmem2
      · exact hc₂.1.2 (paramsFormula_p2bFormula_subset b₁ y φ hmem1)
      · simp only [paramsTerm, Finset.mem_singleton] at hmem2
        exact hc₂.2 hmem2
    refine .nfAbsR rfl rfl z (.param c₁) (locallyClosedTerm_param c₁) hstrat_psi ?_
    rw [inst_z_psiR hyz hzx hz]
    refine .allR rfl y c₂ hc₂_sub ?_
    simp only [instBVarFormula, instBVarFormula_memAtom,
      inst_y_after_inst_x (locallyClosedTerm_param c₁) hyx hy,
      instBVarTerm, Ne.symm hyx, ↓reduceIte, instBVarFormula_y_p2bFormula φ hy]
    refine .impR ?_
    have hstrat_c₂ : IsStratified memPred hmem (substParamFormula b₁ c₂ φ) :=
      isStratified_substParam_fresh b₁ c₂ hc₂.1.2 hstrat
    refine .nfAbsR rfl rfl x (.param c₁) (locallyClosedTerm_param c₁) hstrat_c₂ ?_
    exact .ax _ _ _
  · exact gsnfMemUnivCutFree (.param c₁) (locallyClosedTerm_param c₁) _ Δ

private noncomputable def gsnfUnivEqSL_cutFree {memPred : P} {hmem : ar memPred = 2}
    (b₁ x y z : ℕ) {φ : TFOFormula P ar}
    (htφ : LocallyClosedTerm (.tfo x φ)) (hstrat : IsStratified memPred hmem φ)
    (hy : y ∉ allBVarsFormula φ) (hyx : y ≠ x)
    (hz : z ∉ allBVarsFormula φ) (hzx : z ≠ x) (hyz : y ≠ z)
    (Γ Δ : Multiset (TFOFormula P ar)) :
    TFODeriv (GSNFCF memPred hmem)
      ⟨Γ, .eq nfUniv (.tfo z (psiL memPred hmem b₁ x y z φ)) ::ₘ Δ⟩ := by
  let S₄ : TFOTerm P ar := .tfo z (psiL memPred hmem b₁ x y z φ)
  have hS₄_lc : LocallyClosedTerm S₄ :=
    locallyClosed_tfo_psi htφ _
      (freeBVars_psiL_inner_subset (memPred := memPred) (hmem := hmem) (b₁ := b₁) htφ)
  have hstrat_psi := (isStratified_psiR_and_psiL (b₁ := b₁) hy hyx hz hzx hyz hstrat).2
  let c₁ := freshParam (paramsMultiset Γ ∪ paramsMultiset Δ ∪
    paramsTerm (nfUniv : TFOTerm P ar) ∪ paramsTerm S₄)
  have hc₁ : c₁ ∉ paramsMultiset Γ ∪ paramsMultiset Δ ∪
      paramsTerm (nfUniv : TFOTerm P ar) ∪ paramsTerm S₄ :=
    freshParam_not_mem _
  refine .quineEqR rfl rfl c₁ nfUniv S₄ locallyClosedTerm_nfUniv hS₄_lc hc₁ ?_ ?_
  · let Γ₁ := memAtom memPred hmem (.param c₁) nfUniv ::ₘ Γ
    let φ_y := p2bFormula b₁ y φ
    let c₂ := freshParam (paramsMultiset Γ₁ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {c₁})
    have hc₂ : c₂ ∉ paramsMultiset Γ₁ ∪ paramsMultiset Δ ∪ paramsFormula φ ∪ {c₁} :=
      freshParam_not_mem _
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hc₂
    have hc₂_sub : c₂ ∉ paramsMultiset Γ₁ ∪ paramsMultiset Δ ∪
        paramsFormula (.imp (memAtom memPred hmem (.param c₁) (.tfo x φ_y))
          (instBVarFormula x (.param c₁) φ_y)) := by
      simp only [Finset.mem_union, not_or, paramsFormula, paramsFormula_memAtom, paramsTerm,
        Finset.mem_singleton]
      refine ⟨⟨hc₂.1.1.1, hc₂.1.1.2⟩, ⟨⟨hc₂.2, fun h ↦ hc₂.1.2
        (paramsFormula_p2bFormula_subset b₁ y φ h)⟩, fun h ↦ ?_⟩⟩
      have hsub := paramsFormula_instBVarFormula_subset x (.param c₁) φ_y h
      rcases Finset.mem_union.mp hsub with hmem1 | hmem2
      · exact hc₂.1.2 (paramsFormula_p2bFormula_subset b₁ y φ hmem1)
      · simp only [paramsTerm, Finset.mem_singleton] at hmem2
        exact hc₂.2 hmem2
    refine .nfAbsR rfl rfl z (.param c₁) (locallyClosedTerm_param c₁) hstrat_psi ?_
    rw [inst_z_psiL hyz hzx hz]
    refine .allR rfl y c₂ hc₂_sub ?_
    simp only [instBVarFormula, instBVarFormula_memAtom,
      inst_y_after_inst_x (locallyClosedTerm_param c₁) hyx hy,
      instBVarTerm, Ne.symm hyx, ↓reduceIte, instBVarFormula_y_p2bFormula φ hy]
    refine .impR ?_
    have hstrat_c₂ : IsStratified memPred hmem (substParamFormula b₁ c₂ φ) :=
      isStratified_substParam_fresh b₁ c₂ hc₂.1.2 hstrat
    refine .nfAbsL rfl rfl x (.param c₁) (locallyClosedTerm_param c₁) hstrat_c₂ ?_
    exact .ax _ _ _
  · exact gsnfMemUnivCutFree (.param c₁) (locallyClosedTerm_param c₁) _ Δ

/-! ### Cut-Free Parameter Substitution on Locally Closed Sequents -/

private theorem gsnf_substParam_nfAbsL_step {memPred : P} {hmem : ar memPred = 2}
    {x : ℕ} {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} (hstrat : IsStratified memPred hmem φ)
    {Γ₀ Δ₀ : Multiset (TFOFormula P ar)}
    (hlc_conc : LocallyClosedFormula (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ))
    (b₁ b₂ : ℕ)
    (d₁' : TFODeriv (GSNFCF memPred hmem)
      (substParamSequent b₁ b₂ ⟨instBVarFormula x t φ ::ₘ Γ₀, Δ₀⟩)) :
    CutFreeProves (GSNF memPred hmem)
      (substParamSequent b₁ b₂
        ⟨(.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ) ::ₘ Γ₀, Δ₀⟩) := by
  let Γ' := substParamMultiset b₁ b₂ Γ₀
  let Δ' := substParamMultiset b₁ b₂ Δ₀
  let t' := substParamTerm b₁ b₂ t
  let φ' := substParamFormula b₁ b₂ φ
  have ht' : LocallyClosedTerm t' := (locallyClosedTerm_substParam b₁ b₂ t).mpr ht
  have htφ : LocallyClosedTerm (.tfo x φ) := by
    rw [locallyClosedFormula_def, freeBVarsFormula] at hlc_conc
    rw [locallyClosedTerm_def]
    exact Finset.subset_empty.mp fun w hw ↦ by
      rw [← hlc_conc]
      exact mem_finUnion_iff.mpr ⟨Fin.cast hmem.symm 1, by simpa using hw⟩
  have hd₁' : TFODeriv (GSNFCF memPred hmem) ⟨instBVarFormula x t' φ' ::ₘ Γ', Δ'⟩ :=
    castSeqGS d₁' (by
      simp only [substParamSequent_mk, substParamMultiset_cons,
        substParamFormula_instBVarFormula]; rfl)
  have hconc_eq :
      substParamFormula b₁ b₂ (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ) =
        memAtom memPred hmem t' (.tfo x φ') := by
    simp only [memAtom_def, substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
    funext i; split_ifs <;> simp [t', φ', substParamTerm]
  let y := freshParam (allBVarsFormula φ ∪ {x})
  have hy_mem : y ∉ allBVarsFormula φ ∪ {x} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy_mem
  rcases hy_mem with ⟨hy, hyx⟩
  let z := freshParam (allBVarsFormula φ ∪ {x, y})
  have hz_mem : z ∉ allBVarsFormula φ ∪ {x, y} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
  rcases hz_mem with ⟨hz, hzx, hzy⟩
  have hyz : y ≠ z := Ne.symm hzy
  let S₄ : TFOTerm P ar := .tfo z (psiL memPred hmem b₁ x y z φ)
  have hS₄_lc : LocallyClosedTerm S₄ :=
    locallyClosed_tfo_psi htφ _
      (freeBVars_psiL_inner_subset (memPred := memPred) (hmem := hmem) (b₁ := b₁) htφ)
  have hstrat_psi := (isStratified_psiR_and_psiL (b₁ := b₁) hy hyx hz hzx hyz hstrat).2
  have hpair : IsThreeLLPair memPred hmem nfUniv S₄
      (memAtom memPred hmem t' nfUniv) (memAtom memPred hmem t' S₄) :=
    ⟨t', Or.inl ⟨rfl, rfl⟩⟩
  let Γfull := memAtom memPred hmem t' (.tfo x φ') ::ₘ Γ'
  have d_eq := gsnfUnivEqSL_cutFree b₁ x y z htφ hstrat hy hyx hz hzx hyz Γfull Δ'
  have d_memV := gsnfMemUnivCutFree (memPred := memPred) (hmem := hmem) t' ht' Γfull Δ'
  have d_main : TFODeriv (GSNFCF memPred hmem)
      ⟨memAtom memPred hmem t' S₄ ::ₘ Γfull, Δ'⟩ := by
    refine .nfAbsL rfl rfl z t' ht' hstrat_psi ?_
    rw [inst_z_psiL hyz hzx hz]
    refine .allL rfl y (.param b₂) (locallyClosedTerm_param b₂) (fun _ ↦ trivial) ?_
    simp only [instBVarFormula, instBVarFormula_memAtom,
      instBVarTerm_not_mem (by rw [ht']; exact Finset.notMem_empty y),
      inst_y_after_inst_x ht' hyx hy,
      instBVarTerm, Ne.symm hyx, ↓reduceIte, instBVarFormula_y_p2bFormula φ hy]
    refine .impL ?_ ?_
    · exact .ax _ Γ' Δ'
    · exact TFODeriv.castAnt (Multiset.cons_swap _ _ _) (.weakL _ hd₁')
  have d_res := TFODeriv.threeLL rfl rfl nfUniv S₄ locallyClosedTerm_nfUniv hS₄_lc hpair
    d_eq (by simpa only [memAtom_def] using d_memV) (by simpa only [memAtom_def] using d_main)
  exact ⟨castSeqGS d_res (by
    simp only [substParamSequent_mk, substParamMultiset_cons, hconc_eq, Γfull]; rfl)⟩

private theorem gsnf_substParam_nfAbsR_step {memPred : P} {hmem : ar memPred = 2}
    {x : ℕ} {t : TFOTerm P ar} (ht : LocallyClosedTerm t)
    {φ : TFOFormula P ar} (hstrat : IsStratified memPred hmem φ)
    {Γ₀ Δ₀ : Multiset (TFOFormula P ar)}
    (hlc_conc : LocallyClosedFormula (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ))
    (b₁ b₂ : ℕ)
    (d₁' : TFODeriv (GSNFCF memPred hmem)
      (substParamSequent b₁ b₂ ⟨Γ₀, instBVarFormula x t φ ::ₘ Δ₀⟩)) :
    CutFreeProves (GSNF memPred hmem)
      (substParamSequent b₁ b₂
        ⟨Γ₀, (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ) ::ₘ Δ₀⟩) := by
  let Γ' := substParamMultiset b₁ b₂ Γ₀
  let Δ' := substParamMultiset b₁ b₂ Δ₀
  let t' := substParamTerm b₁ b₂ t
  let φ' := substParamFormula b₁ b₂ φ
  have ht' : LocallyClosedTerm t' := (locallyClosedTerm_substParam b₁ b₂ t).mpr ht
  have htφ : LocallyClosedTerm (.tfo x φ) := by
    rw [locallyClosedFormula_def, freeBVarsFormula] at hlc_conc
    rw [locallyClosedTerm_def]
    exact Finset.subset_empty.mp fun w hw ↦ by
      rw [← hlc_conc]
      exact mem_finUnion_iff.mpr ⟨Fin.cast hmem.symm 1, by simpa using hw⟩
  have hd₁' : TFODeriv (GSNFCF memPred hmem) ⟨Γ', instBVarFormula x t' φ' ::ₘ Δ'⟩ :=
    castSeqGS d₁' (by
      simp only [substParamSequent_mk, substParamMultiset_cons,
        substParamFormula_instBVarFormula]; rfl)
  have hconc_eq :
      substParamFormula b₁ b₂ (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ) =
        memAtom memPred hmem t' (.tfo x φ') := by
    simp only [memAtom_def, substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
    funext i; split_ifs <;> simp [t', φ', substParamTerm]
  let y := freshParam (allBVarsFormula φ ∪ {x})
  have hy_mem : y ∉ allBVarsFormula φ ∪ {x} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy_mem
  rcases hy_mem with ⟨hy, hyx⟩
  let z := freshParam (allBVarsFormula φ ∪ {x, y})
  have hz_mem : z ∉ allBVarsFormula φ ∪ {x, y} := freshParam_not_mem _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
  rcases hz_mem with ⟨hz, hzx, hzy⟩
  have hyz : y ≠ z := Ne.symm hzy
  let S₃ : TFOTerm P ar := .tfo z (psiR memPred hmem b₁ x y z φ)
  have hS₃_lc : LocallyClosedTerm S₃ :=
    locallyClosed_tfo_psi htφ _
      (freeBVars_psi_inner_subset (memPred := memPred) (hmem := hmem) (b₁ := b₁) htφ)
  have hstrat_psi := (isStratified_psiR_and_psiL (b₁ := b₁) hy hyx hz hzx hyz hstrat).1
  have hpair : IsThreeLLPair memPred hmem nfUniv S₃
      (memAtom memPred hmem t' nfUniv) (memAtom memPred hmem t' S₃) :=
    ⟨t', Or.inl ⟨rfl, rfl⟩⟩
  let Δfull := memAtom memPred hmem t' (.tfo x φ') ::ₘ Δ'
  have d_eq := gsnfUnivEqSR_cutFree b₁ x y z htφ hstrat hy hyx hz hzx hyz Γ' Δfull
  have d_memV := gsnfMemUnivCutFree (memPred := memPred) (hmem := hmem) t' ht' Γ' Δfull
  have d_main : TFODeriv (GSNFCF memPred hmem)
      ⟨memAtom memPred hmem t' S₃ ::ₘ Γ', Δfull⟩ := by
    refine .nfAbsL rfl rfl z t' ht' hstrat_psi ?_
    rw [inst_z_psiR hyz hzx hz]
    refine .allL rfl y (.param b₂) (locallyClosedTerm_param b₂) (fun _ ↦ trivial) ?_
    simp only [instBVarFormula, instBVarFormula_memAtom,
      instBVarTerm_not_mem (by rw [ht']; exact Finset.notMem_empty y),
      inst_y_after_inst_x ht' hyx hy,
      instBVarTerm, Ne.symm hyx, ↓reduceIte, instBVarFormula_y_p2bFormula φ hy]
    refine .impL ?_ ?_
    · exact TFODeriv.castSuc (Multiset.cons_swap _ _ _) (.weakR _ hd₁')
    · exact .ax _ Γ' Δ'
  have d_res := TFODeriv.threeLL rfl rfl nfUniv S₃ locallyClosedTerm_nfUniv hS₃_lc hpair
    d_eq (by simpa only [memAtom_def] using d_memV) (by simpa only [memAtom_def] using d_main)
  exact ⟨castSeqGS d_res (by
    simp only [substParamSequent_mk, substParamMultiset_cons, hconc_eq, Δfull]; rfl)⟩

private theorem gsnf_substParam_cutFree_aux {memPred : P} {hmem : ar memPred = 2} :
    ∀ (k : ℕ) {s : Sequent P ar} (d : TFODeriv (GSNFCF memPred hmem) s),
      d.height ≤ k → AllLocallyClosedDeriv d →
      CutFreeProves (GSNF memPred hmem) s → ∀ (b₁ b₂ : ℕ),
        CutFreeProves (GSNF memPred hmem) (substParamSequent b₁ b₂ s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s d hk hlc _ b₁ b₂
    cases d with
    | ax φ Γ₀ Δ₀ =>
      exact ⟨castSeqGS (.ax (substParamFormula b₁ b₂ φ) (substParamMultiset b₁ b₂ Γ₀)
        (substParamMultiset b₁ b₂ Δ₀))
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | extraAx hs => cases hs
    | cut hcut => cases hcut
    | weakL φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      exact ⟨castSeqGS (.weakL (substParamFormula b₁ b₂ φ) d₁')
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | weakR φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      exact ⟨castSeqGS (.weakR (substParamFormula b₁ b₂ φ) d₁')
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | contrL φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.contrL (substParamFormula b₁ b₂ φ) hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | contrR φ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.contrR (substParamFormula b₁ b₂ φ) hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons])⟩
    | negL d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.negL hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | negR d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.negR hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | andL d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.andL hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | andR d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2.1 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) hlc.2.2 ⟨d₂⟩ b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqGS d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.andR hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | orL d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2.1 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) hlc.2.2 ⟨d₂⟩ b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqGS d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.orL hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | orR d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.orR hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | impL d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2.1 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) hlc.2.2 ⟨d₂⟩ b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqGS d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.impL hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | impR d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.impR hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | iffL d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2.1 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) hlc.2.2 ⟨d₂⟩ b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqGS d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.iffL hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | iffR d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2.1 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) hlc.2.2 ⟨d₂⟩ b₁ b₂ with ⟨d₂'⟩
      let hd₁c := castSeqGS d₁'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₂c := castSeqGS d₂'
        (by simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨castSeqGS (.iffR hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @allL hclass x t ht hpure φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqGS d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeqGS (.allL hclass x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun hp ↦ (isParamTerm_substParam b₁ b₂ t).mpr (hpure hp)) hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @allR hclass x a φ Γ₀ Δ₀ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨haΓ, haΔ⟩, haφ⟩
      let c := freshParam (paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂} :=
        freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      rcases exists_permParam_deriv (permParamClosed_GSNFCF memPred hmem)
        (Equiv.swap a c) d₁ with ⟨d₁c, hd₁c_h⟩
      let hd₁c := castSeqGS d₁c (by
        simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
          permParamTerm, Equiv.swap_apply_left,
          permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ,
          permParamFormula_swap_not_mem haφ hcφ]; rfl)
      have hlc_c : LocallyClosedSequent ⟨Γ₀, instBVarFormula x (.param c) φ ::ₘ Δ₀⟩ := by
        have hperm := locallyClosedSequent_permParam (Equiv.swap a c)
          (allLocallyClosedDeriv_conclusion hlc.2)
        simpa only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
          permParamTerm, Equiv.swap_apply_left,
          permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ,
          permParamFormula_swap_not_mem haφ hcφ] using hperm
      rcases gsnf_normalize_lc (hc := false) hd₁c hlc_c with ⟨d₁n, hd₁n_h, hd₁n_lc⟩
      have hd₁c_le : hd₁c.height ≤ d₁.height := by
        dsimp only [hd₁c]; rw [height_castSeqGS]; exact le_of_eq hd₁c_h
      have hd₁_le : d₁.height ≤ k - 1 := by omega
      rcases ih (k - 1) (by omega) d₁n (le_trans hd₁n_h (le_trans hd₁c_le hd₁_le))
        hd₁n_lc ⟨d₁n⟩ b₁ b₂ with ⟨d₁'⟩
      have hc_sub : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ₀) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ₀) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      have hcb₁' : c ≠ b₁ := hcb₁
      let hd₁'' := castSeqGS d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula, substParamTerm, hcb₁', ↓reduceIte]; rfl)
      exact ⟨castSeqGS (.allR hclass x c hc_sub hd₁'')
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @exL hclass x a φ Γ₀ Δ₀ hfresh d₁ =>
      change d₁.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨haΓ, haΔ⟩, haφ⟩
      let c := freshParam (paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsFormula φ ∪ {b₁, b₂} :=
        freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨hcΓ, hcΔ⟩, hcφ⟩, hcb₁, hcb₂⟩
      rcases exists_permParam_deriv (permParamClosed_GSNFCF memPred hmem)
        (Equiv.swap a c) d₁ with ⟨d₁c, hd₁c_h⟩
      let hd₁c := castSeqGS d₁c (by
        simp only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
          permParamTerm, Equiv.swap_apply_left,
          permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ,
          permParamFormula_swap_not_mem haφ hcφ]; rfl)
      have hlc_c : LocallyClosedSequent ⟨instBVarFormula x (.param c) φ ::ₘ Γ₀, Δ₀⟩ := by
        have hperm := locallyClosedSequent_permParam (Equiv.swap a c)
          (allLocallyClosedDeriv_conclusion hlc.2)
        simpa only [permParamSequent_mk, permParamMultiset_cons, permParamFormula_instBVarFormula,
          permParamTerm, Equiv.swap_apply_left,
          permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ,
          permParamFormula_swap_not_mem haφ hcφ] using hperm
      rcases gsnf_normalize_lc (hc := false) hd₁c hlc_c with ⟨d₁n, hd₁n_h, hd₁n_lc⟩
      have hd₁c_le : hd₁c.height ≤ d₁.height := by
        dsimp only [hd₁c]; rw [height_castSeqGS]; exact le_of_eq hd₁c_h
      have hd₁_le : d₁.height ≤ k - 1 := by omega
      rcases ih (k - 1) (by omega) d₁n (le_trans hd₁n_h (le_trans hd₁c_le hd₁_le))
        hd₁n_lc ⟨d₁n⟩ b₁ b₂ with ⟨d₁'⟩
      have hc_sub : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ₀) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ₀) ∪
          paramsFormula (substParamFormula b₁ b₂ φ) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsFormula_substParamFormula hcφ hcb₂⟩
      have hcb₁' : c ≠ b₁ := hcb₁
      let hd₁'' := castSeqGS d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula, substParamTerm, hcb₁', ↓reduceIte]; rfl)
      exact ⟨castSeqGS (.exL hclass x c hc_sub hd₁'')
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @exR hclass x t ht hpure φ Γ₀ Δ₀ d₁ =>
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      let hd₁c := castSeqGS d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons,
          substParamFormula_instBVarFormula]; rfl)
      exact ⟨castSeqGS (.exR hclass x (substParamTerm b₁ b₂ t)
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        (fun hp ↦ (isParamTerm_substParam b₁ b₂ t).mpr (hpure hp)) hd₁c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @quineEqR memPred' hmem' hnf hq a t t' ht ht' Γ₀ Δ₀ hfresh d₁ d₂ =>
      cases hnf
      change max d₁.height d₂.height + 1 ≤ k at hk
      simp only [Finset.mem_union, not_or] at hfresh
      rcases hfresh with ⟨⟨⟨haΓ, haΔ⟩, hat⟩, hat'⟩
      let c := freshParam (paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsTerm t ∪
        paramsTerm t' ∪ {b₁, b₂})
      have hc : c ∉ paramsMultiset Γ₀ ∪ paramsMultiset Δ₀ ∪ paramsTerm t ∪
          paramsTerm t' ∪ {b₁, b₂} := freshParam_not_mem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rcases hc with ⟨⟨⟨⟨hcΓ, hcΔ⟩, hct⟩, hct'⟩, hcb₁, hcb₂⟩
      rcases exists_permParam_deriv (permParamClosed_GSNFCF memPred hmem)
        (Equiv.swap a c) d₁ with ⟨d₁c, hd₁c_h⟩
      rcases exists_permParam_deriv (permParamClosed_GSNFCF memPred hmem)
        (Equiv.swap a c) d₂ with ⟨d₂c, hd₂c_h⟩
      have hswap_pred (u : TFOTerm P ar) (hau : a ∉ paramsTerm u) (hcu : c ∉ paramsTerm u) :
          permParamFormula (Equiv.swap a c)
              (.pred memPred fun i ↦ if i.val = 0 then .param a else u) =
            (.pred memPred fun i ↦ if i.val = 0 then .param c else u) := by
        simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs
        · simp [permParamTerm]
        · exact permParamTerm_swap_not_mem hau hcu
      let hd₁c := castSeqGS d₁c (by
        simp only [permParamSequent_mk, permParamMultiset_cons, hswap_pred t hat hct,
          hswap_pred t' hat' hct', permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ]; rfl)
      let hd₂c := castSeqGS d₂c (by
        simp only [permParamSequent_mk, permParamMultiset_cons, hswap_pred t hat hct,
          hswap_pred t' hat' hct', permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ]; rfl)
      have hlc₁ : LocallyClosedSequent
          ⟨(.pred memPred fun i ↦ if i.val = 0 then .param c else t) ::ₘ Γ₀,
            (.pred memPred fun i ↦ if i.val = 0 then .param c else t') ::ₘ Δ₀⟩ := by
        have hp := locallyClosedSequent_permParam (Equiv.swap a c)
          (allLocallyClosedDeriv_conclusion hlc.2.1)
        simpa only [permParamSequent_mk, permParamMultiset_cons, hswap_pred t hat hct,
          hswap_pred t' hat' hct', permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ] using hp
      have hlc₂ : LocallyClosedSequent
          ⟨(.pred memPred fun i ↦ if i.val = 0 then .param c else t') ::ₘ Γ₀,
            (.pred memPred fun i ↦ if i.val = 0 then .param c else t) ::ₘ Δ₀⟩ := by
        have hp := locallyClosedSequent_permParam (Equiv.swap a c)
          (allLocallyClosedDeriv_conclusion hlc.2.2)
        simpa only [permParamSequent_mk, permParamMultiset_cons, hswap_pred t hat hct,
          hswap_pred t' hat' hct', permParamMultiset_swap_not_mem haΓ hcΓ,
          permParamMultiset_swap_not_mem haΔ hcΔ] using hp
      rcases gsnf_normalize_lc (hc := false) hd₁c hlc₁ with ⟨d₁n, hd₁n_h, hd₁n_lc⟩
      rcases gsnf_normalize_lc (hc := false) hd₂c hlc₂ with ⟨d₂n, hd₂n_h, hd₂n_lc⟩
      have hd₁c_le : hd₁c.height ≤ d₁.height := by
        dsimp only [hd₁c]; rw [height_castSeqGS]; exact le_of_eq hd₁c_h
      have hd₂c_le : hd₂c.height ≤ d₂.height := by
        dsimp only [hd₂c]; rw [height_castSeqGS]; exact le_of_eq hd₂c_h
      have hd₁_le : d₁.height ≤ k - 1 := by omega
      have hd₂_le : d₂.height ≤ k - 1 := by omega
      rcases ih (k - 1) (by omega) d₁n (le_trans hd₁n_h (le_trans hd₁c_le hd₁_le))
        hd₁n_lc ⟨d₁n⟩ b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂n (le_trans hd₂n_h (le_trans hd₂c_le hd₂_le))
        hd₂n_lc ⟨d₂n⟩ b₁ b₂ with ⟨d₂'⟩
      have hmem_cb (u : TFOTerm P ar) :
          substParamFormula b₁ b₂ (.pred memPred fun i ↦ if i.val = 0 then .param c else u) =
            .pred memPred fun i ↦
              if i.val = 0 then .param c else substParamTerm b₁ b₂ u := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs
        · simp [substParamTerm, hcb₁]
        · rfl
      let hd₁'' := castSeqGS d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, hmem_cb t, hmem_cb t']; rfl)
      let hd₂'' := castSeqGS d₂' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, hmem_cb t', hmem_cb t]; rfl)
      have hfresh' : c ∉ paramsMultiset (substParamMultiset b₁ b₂ Γ₀) ∪
          paramsMultiset (substParamMultiset b₁ b₂ Δ₀) ∪
          paramsTerm (substParamTerm b₁ b₂ t) ∪ paramsTerm (substParamTerm b₁ b₂ t') := by
        simp only [Finset.mem_union, not_or]
        exact ⟨⟨⟨not_mem_paramsMultiset_substParamMultiset hcΓ hcb₂,
          not_mem_paramsMultiset_substParamMultiset hcΔ hcb₂⟩,
          not_mem_paramsTerm_substParamTerm hct hcb₂⟩,
          not_mem_paramsTerm_substParamTerm hct' hcb₂⟩
      exact ⟨castSeqGS (.quineEqR rfl hq c (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht') hfresh' hd₁'' hd₂'')
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @quineEqL memPred' hmem' hnf hq b t t' ht ht' Γ₀ Δ₀ d₁ d₂ =>
      change max d₁.height d₂.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2.1 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) hlc.2.2 ⟨d₂⟩ b₁ b₂ with ⟨d₂'⟩
      let b' := if b = b₁ then b₂ else b
      have hmem_b (u : TFOTerm P ar) :
          substParamFormula b₁ b₂ (.pred memPred' fun i ↦ if i.val = 0 then .param b else u) =
            .pred memPred' fun i ↦
              if i.val = 0 then .param b' else substParamTerm b₁ b₂ u := by
        simp only [substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
        funext i; split_ifs <;> simp only [substParamTerm, b', apply_ite TFOTerm.param]
      let hd₁c := castSeqGS d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, hmem_b t, hmem_b t']; rfl)
      let hd₂c := castSeqGS d₂' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, hmem_b t, hmem_b t']; rfl)
      exact ⟨castSeqGS (.quineEqL hnf hq b' (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht') hd₁c hd₂c)
        (by simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula])⟩
    | @nfAbsL memPred' hmem' hnf habs x t ht φ hstrat Γ₀ Δ₀ d₁ =>
      cases hnf
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      exact gsnf_substParam_nfAbsL_step ht hstrat
        (hlc.1.1 (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ)
          (Multiset.mem_cons_self _ _)) b₁ b₂ d₁'
    | @nfAbsR memPred' hmem' hnf habs x t ht φ hstrat Γ₀ Δ₀ d₁ =>
      cases hnf
      change d₁.height + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      exact gsnf_substParam_nfAbsR_step ht hstrat
        (hlc.1.2 (.pred memPred fun i ↦ if i.val = 0 then t else .tfo x φ)
          (Multiset.mem_cons_self _ _)) b₁ b₂ d₁'
    | threeLL hnf h3 t t' ht ht' hpair d₁ d₂ d₃ =>
      change max d₁.height (max d₂.height d₃.height) + 1 ≤ k at hk
      rcases ih (k - 1) (by omega) d₁ (by omega) hlc.2.1 ⟨d₁⟩ b₁ b₂ with ⟨d₁'⟩
      rcases ih (k - 1) (by omega) d₂ (by omega) hlc.2.2.1 ⟨d₂⟩ b₁ b₂ with ⟨d₂'⟩
      rcases ih (k - 1) (by omega) d₃ (by omega) hlc.2.2.2 ⟨d₃⟩ b₁ b₂ with ⟨d₃'⟩
      let hd₁c := castSeqGS d₁' (by
        simp only [substParamSequent_mk, substParamMultiset_cons, substParamFormula]; rfl)
      let hd₂c := castSeqGS d₂' (by
        simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      let hd₃c := castSeqGS d₃' (by
        simp only [substParamSequent_mk, substParamMultiset_cons]; rfl)
      exact ⟨.threeLL hnf h3 (substParamTerm b₁ b₂ t) (substParamTerm b₁ b₂ t')
        ((locallyClosedTerm_substParam b₁ b₂ t).mpr ht)
        ((locallyClosedTerm_substParam b₁ b₂ t').mpr ht')
        (isThreeLLPair_substParam b₁ b₂ hpair) hd₁c hd₂c hd₃c⟩
    | allLF h | allRF h | exLF h | exRF h | strict h | ref h | refPrime h | refN h
    | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
    | nfTennantR _ h | nfTennantL1 _ h | nfTennantL2 _ h | twoLLPrime _ h
    | threeLLPrime h | twoLLDoublePrime _ h | trRule h | eRule h
    | threeLLPrimeRestricted h => exact absurd h Bool.false_ne_true
    | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
    | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h =>
      rw [(permParamClosed_GSNFCF memPred hmem).core.freeTennant] at h; cases h
    | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
      rw [(permParamClosed_GSNFCF memPred hmem).core.classTennant] at h; cases h

/-- Unconditional cut-free parameter-substitution closure in `GSNF` on every locally closed
sequent (`LocallyClosedSequent s`). -/
theorem gsnf_substParam_cutFree_locallyClosed {memPred : P} {hmem : ar memPred = 2}
    (b₁ b₂ : ℕ) {s : Sequent P ar} (hs : LocallyClosedSequent s)
    (h : CutFreeProves (GSNF memPred hmem) s) :
    CutFreeProves (GSNF memPred hmem) (substParamSequent b₁ b₂ s) := by
  rcases h with ⟨d⟩
  rcases gsnf_normalize_lc (hc := false) d hs with ⟨d', _, hlc⟩
  exact gsnf_substParam_cutFree_aux d'.height d' le_rfl hlc ⟨d'⟩ b₁ b₂

end NFGSNFSubstParam
end Papers.arxiv_2412_01414
