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

public import Papers.arxiv_2412_01414.ParamSubst

/-!
# Set-Theoretic Language, Quine Stratification, and Parameter Permutations

Formalizes the set-theoretic preliminaries and syntactic Quine stratification condition from
Section 4 (*Application to Set-abstracts*, lines 850–903) of Andrzej Indrzejczak, *"Towards
Proof-Theoretic Formulation of the General Theory of Term-Forming Operators"* (`arXiv:2412.01414`),
under standard Lean axioms, together with parameter-permutation invariance (`Equiv.Perm ℕ`) and
disjoint/fresh parameter-substitution invariance of Quine stratification.

## Main declarations

- `memAtom`, `extAxFormula`, `leibnizEqFormula`, `quineEqFormula`, `extAxPrimeFormula`,
  `absFormula`: set-theoretic formulas, Leibnizian/Quinean identity (`=^L`, `=^Q`),
  extensionality (`ExtAx`, `ExtAx'`), and stratified abstraction (`ABS`).
- `IsStratifiedTermAt`, `IsStratifiedAt`, `IsStratified`, `isStratified_substParam_of_disjoint`,
  `isStratified_substParam_fresh`, `isStratified_permParam`, `isStratified_instBVar`,
  `isStratified_param_mem_param`, `not_isStratified_param_mem_self`, `isStratified_univ_mem_univ`,
  `not_isStratified_russell`: syntactic Quine stratification over both bound variables and free
  parameters.
- `permParamTerm`, `permParamFormula`, `permParamMultiset`, `permParamSequent`: bijective
  parameter permutations on terms, formulas, multisets, and sequents.

## Source correspondence

- `main.tex` (`\section{Application to Set-abstracts}`,
  lines 850–903, `arXiv:2412.01414`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFStratification

variable {P : Type u} {ar : P → ℕ}

/-! ### Membership Atoms and Bound-Variable Support -/

/-- Atomic membership formula $t_1 \in t_2$ over a binary membership predicate `memPred`. -/
@[expose]
def memAtom (memPred : P) (_hmem : ar memPred = 2) (t₁ t₂ : TFOTerm P ar) : TFOFormula P ar :=
  .pred memPred fun i ↦ if i.val = 0 then t₁ else t₂

/-- Definitional expansion of `memAtom`. -/
theorem memAtom_def (memPred : P) (hmem : ar memPred = 2) (t₁ t₂ : TFOTerm P ar) :
    memAtom memPred hmem t₁ t₂ =
      .pred memPred fun i ↦ if i.val = 0 then t₁ else t₂ := rfl

@[simp]
theorem instBVarFormula_memAtom (memPred : P) (hmem : ar memPred = 2) (x : ℕ)
    (t s₁ s₂ : TFOTerm P ar) :
    instBVarFormula x t (memAtom memPred hmem s₁ s₂) =
      memAtom memPred hmem (instBVarTerm x t s₁) (instBVarTerm x t s₂) := by
  simp only [memAtom, instBVarFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
  funext i; split_ifs <;> rfl

@[simp]
theorem substParamFormula_memAtom (memPred : P) (hmem : ar memPred = 2)
    (b₁ b₂ : ℕ) (s₁ s₂ : TFOTerm P ar) :
    substParamFormula b₁ b₂ (memAtom memPred hmem s₁ s₂) =
      memAtom memPred hmem (substParamTerm b₁ b₂ s₁) (substParamTerm b₁ b₂ s₂) := by
  simp only [memAtom, substParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
  funext i; split_ifs <;> rfl

private theorem finUnion_pair {n : ℕ} (hn : n = 2) (S₁ S₂ : Finset ℕ) :
    (finUnion fun i : Fin n ↦ if i.val = 0 then S₁ else S₂) = S₁ ∪ S₂ := by
  ext c; simp only [mem_finUnion_iff, Finset.mem_union]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte] at hi; exact Or.inl hi
    · simp only [h0, ↓reduceIte] at hi; exact Or.inr hi
  · rintro (h₁ | h₂)
    · exact ⟨⟨0, by omega⟩, by simp [h₁]⟩
    · exact ⟨⟨1, by omega⟩, by simp [h₂]⟩

@[simp]
theorem paramsFormula_memAtom (memPred : P) (hmem : ar memPred = 2) (s₁ s₂ : TFOTerm P ar) :
    paramsFormula (memAtom memPred hmem s₁ s₂) = paramsTerm s₁ ∪ paramsTerm s₂ := by
  have hfn : (fun i : Fin (ar memPred) ↦ paramsTerm (if i.val = 0 then s₁ else s₂)) =
      (fun i ↦ if i.val = 0 then paramsTerm s₁ else paramsTerm s₂) :=
    funext fun i ↦ by split_ifs <;> rfl
  rw [memAtom, paramsFormula, hfn]
  exact finUnion_pair hmem (paramsTerm s₁) (paramsTerm s₂)

@[simp]
theorem freeBVarsFormula_memAtom (memPred : P) (hmem : ar memPred = 2) (s₁ s₂ : TFOTerm P ar) :
    freeBVarsFormula (memAtom memPred hmem s₁ s₂) = freeBVarsTerm s₁ ∪ freeBVarsTerm s₂ := by
  have hfn : (fun i : Fin (ar memPred) ↦ freeBVarsTerm (if i.val = 0 then s₁ else s₂)) =
      (fun i ↦ if i.val = 0 then freeBVarsTerm s₁ else freeBVarsTerm s₂) :=
    funext fun i ↦ by split_ifs <;> rfl
  rw [memAtom, freeBVarsFormula, hfn]
  exact finUnion_pair hmem (freeBVarsTerm s₁) (freeBVarsTerm s₂)

mutual
  /-- Finset of all bound variable indices (free or bound) occurring in a term. -/
  @[expose]
  def nfAllBVarsTerm : TFOTerm P ar → Finset ℕ
    | .bvar x => {x}
    | .param _ => ∅
    | .tfo x φ => insert x (nfAllBVarsFormula φ)

  /-- Finset of all bound variable indices (free or bound) occurring in a formula. -/
  @[expose]
  def nfAllBVarsFormula : TFOFormula P ar → Finset ℕ
    | .pred _ args => finUnion fun i ↦ nfAllBVarsTerm (args i)
    | .eq t₁ t₂ => nfAllBVarsTerm t₁ ∪ nfAllBVarsTerm t₂
    | .neg φ => nfAllBVarsFormula φ
    | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => nfAllBVarsFormula φ ∪ nfAllBVarsFormula ψ
    | .all x φ | .ex x φ => insert x (nfAllBVarsFormula φ)
end

mutual
  private theorem freeBVarsTerm_subset_nfAllBVarsTerm (t : TFOTerm P ar) :
      freeBVarsTerm t ⊆ nfAllBVarsTerm t := by
    cases t with
    | bvar _ | param _ => exact Finset.Subset.refl _
    | tfo x φ =>
      intro z hz
      simp only [freeBVarsTerm, Finset.mem_erase] at hz
      exact Finset.mem_insert_of_mem (freeBVarsFormula_subset_nfAllBVarsFormula φ hz.2)

  private theorem freeBVarsFormula_subset_nfAllBVarsFormula (φ : TFOFormula P ar) :
      freeBVarsFormula φ ⊆ nfAllBVarsFormula φ := by
    cases φ with
    | pred _ args =>
      intro z hz
      simp only [freeBVarsFormula, nfAllBVarsFormula, mem_finUnion_iff] at hz ⊢
      rcases hz with ⟨i, hi⟩
      exact ⟨i, freeBVarsTerm_subset_nfAllBVarsTerm (args i) hi⟩
    | eq t₁ t₂ =>
      exact Finset.union_subset_union (freeBVarsTerm_subset_nfAllBVarsTerm t₁)
        (freeBVarsTerm_subset_nfAllBVarsTerm t₂)
    | neg φ => exact freeBVarsFormula_subset_nfAllBVarsFormula φ
    | and φ ψ | or φ ψ | imp φ ψ | iff φ ψ =>
      exact Finset.union_subset_union (freeBVarsFormula_subset_nfAllBVarsFormula φ)
        (freeBVarsFormula_subset_nfAllBVarsFormula ψ)
    | all x φ | ex x φ =>
      intro z hz
      simp only [freeBVarsFormula, Finset.mem_erase] at hz
      exact Finset.mem_insert_of_mem (freeBVarsFormula_subset_nfAllBVarsFormula φ hz.2)
end

mutual
  theorem instBVarTerm_instBVar_fresh_bvar {x y : ℕ} (t s : TFOTerm P ar)
      (hx : x ∉ nfAllBVarsTerm s) :
      instBVarTerm x t (instBVarTerm y (.bvar x) s) = instBVarTerm y t s := by
    cases s with
    | bvar z =>
      simp only [nfAllBVarsTerm, Finset.mem_singleton] at hx
      simp only [instBVarTerm]
      by_cases hzy : z = y <;> by_cases hzx : z = x
      · exact absurd hzx (Ne.symm hx)
      · subst hzy; simp [instBVarTerm]
      · exact absurd hzx (Ne.symm hx)
      · simp [hzy, hzx, instBVarTerm]
    | param _ => rfl
    | tfo w φ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hx
      simp only [instBVarTerm]
      by_cases hwy : w = y <;> by_cases hwx : w = x
      · exact absurd hwx (Ne.symm hx.1)
      · subst hwy; simp only [instBVarTerm, hwx, ↓reduceIte, TFOTerm.tfo.injEq, true_and]
        exact instBVarFormula_not_mem fun h ↦ hx.2 (freeBVarsFormula_subset_nfAllBVarsFormula φ h)
      · exact absurd hwx (Ne.symm hx.1)
      · simp [hwy, hwx, instBVarTerm, instBVarFormula_instBVar_fresh_bvar t φ hx.2]

  theorem instBVarFormula_instBVar_fresh_bvar {x y : ℕ} (t : TFOTerm P ar)
      (φ : TFOFormula P ar) (hx : x ∉ nfAllBVarsFormula φ) :
      instBVarFormula x t (instBVarFormula y (.bvar x) φ) = instBVarFormula y t φ := by
    cases φ with
    | pred _ args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hx
      simp only [instBVarFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; exact instBVarTerm_instBVar_fresh_bvar t (args i) (hx i)
    | eq s₁ s₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hx
      simp [instBVarFormula, instBVarTerm_instBVar_fresh_bvar t s₁ hx.1,
        instBVarTerm_instBVar_fresh_bvar t s₂ hx.2]
    | neg φ =>
      simp [instBVarFormula,
        instBVarFormula_instBVar_fresh_bvar t φ (by simpa [nfAllBVarsFormula] using hx)]
    | and φ ψ | or φ ψ | imp φ ψ | iff φ ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hx
      simp [instBVarFormula, instBVarFormula_instBVar_fresh_bvar t φ hx.1,
        instBVarFormula_instBVar_fresh_bvar t ψ hx.2]
    | all w φ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hx
      simp only [instBVarFormula]
      by_cases hwy : w = y <;> by_cases hwx : w = x
      · exact absurd hwx (Ne.symm hx.1)
      · subst hwy; simp only [instBVarFormula, hwx, ↓reduceIte, TFOFormula.all.injEq, true_and]
        exact instBVarFormula_not_mem fun h ↦ hx.2 (freeBVarsFormula_subset_nfAllBVarsFormula φ h)
      · exact absurd hwx (Ne.symm hx.1)
      · simp [hwy, hwx, instBVarFormula, instBVarFormula_instBVar_fresh_bvar t φ hx.2]
    | ex w φ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hx
      simp only [instBVarFormula]
      by_cases hwy : w = y <;> by_cases hwx : w = x
      · exact absurd hwx (Ne.symm hx.1)
      · subst hwy; simp only [instBVarFormula, hwx, ↓reduceIte, TFOFormula.ex.injEq, true_and]
        exact instBVarFormula_not_mem fun h ↦ hx.2 (freeBVarsFormula_subset_nfAllBVarsFormula φ h)
      · exact absurd hwx (Ne.symm hx.1)
      · simp [hwy, hwx, instBVarFormula, instBVarFormula_instBVar_fresh_bvar t φ hx.2]
end

/-! ### Set-Theoretic Preliminaries (`main.tex` lines 854–898) -/

/-- Extensionality axiom `ExtAx`: $\forall x y (\forall z (z \in x \leftrightarrow z \in y)
\rightarrow x = y)$ (`main.tex`, line 858). -/
@[expose]
def extAxFormula (memPred : P) (hmem : ar memPred = 2) : TFOFormula P ar :=
  .all 0 (.all 1 (.imp (.all 2 (.iff (memAtom memPred hmem (.bvar 2) (.bvar 0))
    (memAtom memPred hmem (.bvar 2) (.bvar 1)))) (.eq (.bvar 0) (.bvar 1))))

/-- Definitional expansion of `extAxFormula`. -/
theorem extAxFormula_def (memPred : P) (hmem : ar memPred = 2) :
    extAxFormula memPred hmem =
      .all 0 (.all 1 (.imp (.all 2 (.iff (memAtom memPred hmem (.bvar 2) (.bvar 0))
        (memAtom memPred hmem (.bvar 2) (.bvar 1)))) (.eq (.bvar 0) (.bvar 1)))) := rfl

/-- Term-instantiated extensionality implication $\forall z (z \in t_1 \leftrightarrow
z \in t_2) \rightarrow t_1 = t_2$. -/
@[expose]
def extAxInstanceFormula (memPred : P) (hmem : ar memPred = 2)
    (t₁ t₂ : TFOTerm P ar) : TFOFormula P ar :=
  let z := freshParam (freeBVarsTerm t₁ ∪ freeBVarsTerm t₂)
  .imp (.all z (.iff (memAtom memPred hmem (.bvar z) t₁) (memAtom memPred hmem (.bvar z) t₂)))
    (.eq t₁ t₂)

/-- Definitional expansion of `extAxInstanceFormula`. -/
theorem extAxInstanceFormula_def (memPred : P) (hmem : ar memPred = 2)
    (t₁ t₂ : TFOTerm P ar) :
    extAxInstanceFormula memPred hmem t₁ t₂ =
      let z := freshParam (freeBVarsTerm t₁ ∪ freeBVarsTerm t₂)
      .imp (.all z (.iff (memAtom memPred hmem (.bvar z) t₁) (memAtom memPred hmem (.bvar z) t₂)))
        (.eq t₁ t₂) := rfl

/-- Leibnizian defined identity $=^L$: $t =^L t' \coloneqq \forall z (t \in z \leftrightarrow
t' \in z)$ (`main.tex`, line 870). -/
@[expose]
def leibnizEqFormula (memPred : P) (hmem : ar memPred = 2)
    (t t' : TFOTerm P ar) : TFOFormula P ar :=
  let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm t')
  .all z (.iff (memAtom memPred hmem t (.bvar z)) (memAtom memPred hmem t' (.bvar z)))

/-- Quinean defined identity $=^Q$: $t =^Q t' \coloneqq \forall z (z \in t \leftrightarrow
z \in t')$ (`main.tex`, line 879). -/
@[expose]
def quineEqFormula (memPred : P) (hmem : ar memPred = 2)
    (t t' : TFOTerm P ar) : TFOFormula P ar :=
  let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm t')
  .all z (.iff (memAtom memPred hmem (.bvar z) t) (memAtom memPred hmem (.bvar z) t'))

/-- Definitional expansion of `quineEqFormula`. -/
theorem quineEqFormula_def (memPred : P) (hmem : ar memPred = 2)
    (t t' : TFOTerm P ar) :
    quineEqFormula memPred hmem t t' =
      let z := freshParam (freeBVarsTerm t ∪ freeBVarsTerm t')
      .all z (.iff (memAtom memPred hmem (.bvar z) t)
        (memAtom memPred hmem (.bvar z) t')) := rfl

/-- Object-language Quinean identity biconditional $t = t' \leftrightarrow \forall z
(z \in t \leftrightarrow z \in t')$. -/
@[expose]
def quineEqBicondFormula (memPred : P) (hmem : ar memPred = 2)
    (t t' : TFOTerm P ar) : TFOFormula P ar :=
  .iff (.eq t t') (quineEqFormula memPred hmem t t')

/-- Quinean extensionality axiom `ExtAx'`: $\forall x y z (x = y \rightarrow (x \in z \rightarrow
y \in z))$ (`main.tex`, line 887). -/
@[expose]
def extAxPrimeFormula (memPred : P) (hmem : ar memPred = 2) : TFOFormula P ar :=
  .all 0 (.all 1 (.all 2 (.imp (.eq (.bvar 0) (.bvar 1))
    (.imp (memAtom memPred hmem (.bvar 0) (.bvar 2))
      (memAtom memPred hmem (.bvar 1) (.bvar 2))))))

/-- Definitional expansion of `extAxPrimeFormula`. -/
theorem extAxPrimeFormula_def (memPred : P) (hmem : ar memPred = 2) :
    extAxPrimeFormula memPred hmem =
      .all 0 (.all 1 (.all 2 (.imp (.eq (.bvar 0) (.bvar 1))
        (.imp (memAtom memPred hmem (.bvar 0) (.bvar 2))
          (memAtom memPred hmem (.bvar 1) (.bvar 2)))))) := rfl

/-- Left-argument substitutivity instance of `ExtAx'`: $t = t' \rightarrow (t'' \in t \rightarrow
t'' \in t')$. -/
@[expose]
def extAxPrimeLeftInstance (memPred : P) (hmem : ar memPred = 2)
    (t t' t'' : TFOTerm P ar) : TFOFormula P ar :=
  .imp (.eq t t') (.imp (memAtom memPred hmem t'' t) (memAtom memPred hmem t'' t'))

/-- Right-argument substitutivity instance of `ExtAx'`: $t = t' \rightarrow (t \in t'' \rightarrow
t' \in t'')$. -/
@[expose]
def extAxPrimeRightInstance (memPred : P) (hmem : ar memPred = 2)
    (t t' t'' : TFOTerm P ar) : TFOFormula P ar :=
  .imp (.eq t t') (.imp (memAtom memPred hmem t t'') (memAtom memPred hmem t' t''))

/-- Set-abstraction comprehension axiom `ABS`: $\forall x (x \in \{y : \varphi(y)\}
\leftrightarrow \varphi[y/x])$ (`main.tex`, line 895), choosing `x` fresh for
`nfAllBVarsFormula φ`. -/
@[expose]
def absFormula (memPred : P) (hmem : ar memPred = 2) (y : ℕ)
    (φ : TFOFormula P ar) : TFOFormula P ar :=
  let x := freshParam (nfAllBVarsFormula φ ∪ {y})
  .all x (.iff (memAtom memPred hmem (.bvar x) (.tfo y φ)) (instBVarFormula y (.bvar x) φ))

/-- Term-instantiated set-abstraction biconditional $t \in \{y : \varphi(y)\} \leftrightarrow
\varphi[y/t]$. -/
@[expose]
def absInstanceFormula (memPred : P) (hmem : ar memPred = 2)
    (y : ℕ) (t : TFOTerm P ar) (φ : TFOFormula P ar) : TFOFormula P ar :=
  .iff (memAtom memPred hmem t (.tfo y φ)) (instBVarFormula y t φ)

/-- Definitional expansion of `absInstanceFormula`. -/
theorem absInstanceFormula_def (memPred : P) (hmem : ar memPred = 2)
    (y : ℕ) (t : TFOTerm P ar) (φ : TFOFormula P ar) :
    absInstanceFormula memPred hmem y t φ =
      .iff (memAtom memPred hmem t (.tfo y φ)) (instBVarFormula y t φ) := rfl

/-- Instantiating a fresh bound variable `z` in `z ∈ t₁ ↔ z ∈ t₂` with `.param a`. -/
theorem instBVarFormula_quine_fresh (memPred : P) (hmem : ar memPred = 2)
    {z a : ℕ} {t₁ t₂ : TFOTerm P ar} (hz : z ∉ freeBVarsTerm t₁ ∪ freeBVarsTerm t₂) :
    instBVarFormula z (.param a)
      (.iff (memAtom memPred hmem (.bvar z) t₁) (memAtom memPred hmem (.bvar z) t₂)) =
      .iff (memAtom memPred hmem (.param a) t₁) (memAtom memPred hmem (.param a) t₂) := by
  simp only [Finset.mem_union, not_or] at hz
  simp [instBVarFormula, instBVarTerm, instBVarTerm_not_mem hz.1, instBVarTerm_not_mem hz.2]

/-- Instantiating a fresh bound variable `x` in `x ∈ {y : φ} ↔ φ[y/x]` with `.param a`. -/
theorem instBVarFormula_abs_fresh (memPred : P) (hmem : ar memPred = 2)
    {x y a : ℕ} {φ : TFOFormula P ar} (hx : x ∉ nfAllBVarsFormula φ ∪ {y}) :
    instBVarFormula x (.param a)
      (.iff (memAtom memPred hmem (.bvar x) (.tfo y φ)) (instBVarFormula y (.bvar x) φ)) =
      .iff (memAtom memPred hmem (.param a) (.tfo y φ)) (instBVarFormula y (.param a) φ) := by
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
  have hfree : x ∉ freeBVarsFormula φ :=
    fun hmemf ↦ hx.1 (freeBVarsFormula_subset_nfAllBVarsFormula φ hmemf)
  rw [instBVarFormula, instBVarFormula_memAtom,
    instBVarFormula_instBVar_fresh_bvar (.param a) φ hx.1]
  simp [instBVarTerm, Ne.symm hx.2, instBVarFormula_not_mem hfree]

/-- Fresh parameter for instantiating `absFormula` is absent from its body. -/
theorem absFormula_param_fresh (memPred : P) (hmem : ar memPred = 2)
    (x y : ℕ) (φ : TFOFormula P ar) :
    freshParam (paramsFormula φ) ∉
      paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
        paramsMultiset (0 : Multiset (TFOFormula P ar)) ∪
        paramsFormula
          (.iff (memAtom memPred hmem (.bvar x) (.tfo y φ)) (instBVarFormula y (.bvar x) φ)) := by
  have ha : freshParam (paramsFormula φ) ∉ paramsFormula φ := freshParam_not_mem _
  simp only [paramsMultiset_zero, Finset.empty_union, paramsFormula, Finset.mem_union, not_or]
  refine ⟨by simpa [paramsTerm] using ha, fun hmemp ↦ ?_⟩
  have hsub := paramsFormula_instBVarFormula_subset y (.bvar x) φ hmemp
  simp [paramsTerm, ha] at hsub

/-! ### Parameter Permutations (`Equiv.Perm ℕ`) -/

mutual
  /-- Applies a parameter permutation `σ : Equiv.Perm ℕ` to a term. -/
  @[expose]
  def permParamTerm (σ : Equiv.Perm ℕ) : TFOTerm P ar → TFOTerm P ar
    | .bvar x => .bvar x
    | .param a => .param (σ a)
    | .tfo x φ => .tfo x (permParamFormula σ φ)

  /-- Applies a parameter permutation `σ : Equiv.Perm ℕ` to a formula. -/
  @[expose]
  def permParamFormula (σ : Equiv.Perm ℕ) : TFOFormula P ar → TFOFormula P ar
    | .pred p args => .pred p fun i ↦ permParamTerm σ (args i)
    | .eq t₁ t₂ => .eq (permParamTerm σ t₁) (permParamTerm σ t₂)
    | .neg φ => .neg (permParamFormula σ φ)
    | .and φ ψ => .and (permParamFormula σ φ) (permParamFormula σ ψ)
    | .or φ ψ => .or (permParamFormula σ φ) (permParamFormula σ ψ)
    | .imp φ ψ => .imp (permParamFormula σ φ) (permParamFormula σ ψ)
    | .iff φ ψ => .iff (permParamFormula σ φ) (permParamFormula σ ψ)
    | .all x φ => .all x (permParamFormula σ φ)
    | .ex x φ => .ex x (permParamFormula σ φ)
end

/-- Applies a parameter permutation `σ` to every formula in a multiset. -/
@[expose]
def permParamMultiset (σ : Equiv.Perm ℕ) (Γ : Multiset (TFOFormula P ar)) :
    Multiset (TFOFormula P ar) :=
  Γ.map (permParamFormula σ)

/-- Applies a parameter permutation `σ` to both sides of a sequent. -/
@[expose]
def permParamSequent (σ : Equiv.Perm ℕ) (s : Sequent P ar) : Sequent P ar where
  ant := permParamMultiset σ s.ant
  suc := permParamMultiset σ s.suc

/-- Action of `permParamSequent` on a literal sequent `⟨Γ, Δ⟩`. -/
theorem permParamSequent_mk (σ : Equiv.Perm ℕ) (Γ Δ : Multiset (TFOFormula P ar)) :
    permParamSequent σ ⟨Γ, Δ⟩ =
      ⟨permParamMultiset σ Γ, permParamMultiset σ Δ⟩ := rfl

@[simp]
theorem permParamMultiset_zero (σ : Equiv.Perm ℕ) :
    permParamMultiset σ (0 : Multiset (TFOFormula P ar)) = 0 := rfl

@[simp]
theorem permParamMultiset_cons (σ : Equiv.Perm ℕ) (φ : TFOFormula P ar)
    (Γ : Multiset (TFOFormula P ar)) :
    permParamMultiset σ (φ ::ₘ Γ) = permParamFormula σ φ ::ₘ permParamMultiset σ Γ :=
  Multiset.map_cons _ _ _

@[simp]
theorem permParamMultiset_add (σ : Equiv.Perm ℕ) (Γ Δ : Multiset (TFOFormula P ar)) :
    permParamMultiset σ (Γ + Δ) = permParamMultiset σ Γ + permParamMultiset σ Δ :=
  Multiset.map_add _ _ _

@[simp]
theorem permParamFormula_memAtom (σ : Equiv.Perm ℕ) (memPred : P) (hmem : ar memPred = 2)
    (s₁ s₂ : TFOTerm P ar) :
    permParamFormula σ (memAtom memPred hmem s₁ s₂) =
      memAtom memPred hmem (permParamTerm σ s₁) (permParamTerm σ s₂) := by
  simp only [memAtom, permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
  funext i; split_ifs <;> rfl

mutual
  @[simp]
  theorem permParamTerm_instBVarTerm (σ : Equiv.Perm ℕ) (x : ℕ) (t s : TFOTerm P ar) :
      permParamTerm σ (instBVarTerm x t s) =
        instBVarTerm x (permParamTerm σ t) (permParamTerm σ s) := by
    cases s with
    | bvar y => by_cases h : y = x <;> simp [instBVarTerm, permParamTerm, h]
    | param _ => rfl
    | tfo w ψ =>
      by_cases h : w = x <;>
        simp [instBVarTerm, permParamTerm, h, permParamFormula_instBVarFormula]

  @[simp]
  theorem permParamFormula_instBVarFormula (σ : Equiv.Perm ℕ) (x : ℕ) (t : TFOTerm P ar)
      (φ : TFOFormula P ar) :
      permParamFormula σ (instBVarFormula x t φ) =
        instBVarFormula x (permParamTerm σ t) (permParamFormula σ φ) := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; exact permParamTerm_instBVarTerm σ x t (args i)
    | eq t₁ t₂ => simp [instBVarFormula, permParamFormula, permParamTerm_instBVarTerm]
    | neg ψ => simp [instBVarFormula, permParamFormula, permParamFormula_instBVarFormula]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp [instBVarFormula, permParamFormula, permParamFormula_instBVarFormula]
    | all w ψ | ex w ψ =>
      by_cases h : w = x <;>
        simp [instBVarFormula, permParamFormula, h, permParamFormula_instBVarFormula]
end

mutual
  @[simp]
  theorem freeBVarsTerm_permParamTerm (σ : Equiv.Perm ℕ) (t : TFOTerm P ar) :
      freeBVarsTerm (permParamTerm σ t) = freeBVarsTerm t := by
    cases t with
    | bvar _ | param _ => rfl
    | tfo x ψ => simp [permParamTerm, freeBVarsTerm, freeBVarsFormula_permParamFormula]

  @[simp]
  theorem freeBVarsFormula_permParamFormula (σ : Equiv.Perm ℕ) (φ : TFOFormula P ar) :
      freeBVarsFormula (permParamFormula σ φ) = freeBVarsFormula φ := by
    cases φ with
    | pred _ args =>
      simp only [permParamFormula, freeBVarsFormula]
      congr 1; funext i; exact freeBVarsTerm_permParamTerm σ (args i)
    | eq t₁ t₂ => simp [permParamFormula, freeBVarsFormula, freeBVarsTerm_permParamTerm]
    | neg ψ => simp [permParamFormula, freeBVarsFormula, freeBVarsFormula_permParamFormula]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp [permParamFormula, freeBVarsFormula, freeBVarsFormula_permParamFormula]
    | all x ψ | ex x ψ =>
      simp [permParamFormula, freeBVarsFormula, freeBVarsFormula_permParamFormula]
end

@[simp]
theorem locallyClosedTerm_permParam (σ : Equiv.Perm ℕ) (t : TFOTerm P ar) :
    LocallyClosedTerm (permParamTerm σ t) ↔ LocallyClosedTerm t := by
  simp [locallyClosedTerm_def]

mutual
  theorem mem_paramsTerm_permParam (σ : Equiv.Perm ℕ) (t : TFOTerm P ar) (c : ℕ) :
      c ∈ paramsTerm (permParamTerm σ t) ↔ σ.symm c ∈ paramsTerm t := by
    cases t with
    | bvar _ => simp [permParamTerm, paramsTerm]
    | param a => simp [permParamTerm, paramsTerm, eq_comm, σ.eq_symm_apply]
    | tfo _ ψ => exact mem_paramsFormula_permParam σ ψ c

  theorem mem_paramsFormula_permParam (σ : Equiv.Perm ℕ) (φ : TFOFormula P ar) (c : ℕ) :
      c ∈ paramsFormula (permParamFormula σ φ) ↔ σ.symm c ∈ paramsFormula φ := by
    cases φ with
    | pred _ args =>
      simp only [permParamFormula, paramsFormula, mem_finUnion_iff]
      exact exists_congr fun i ↦ mem_paramsTerm_permParam σ (args i) c
    | eq t₁ t₂ =>
      simp only [permParamFormula, paramsFormula, Finset.mem_union]
      rw [mem_paramsTerm_permParam, mem_paramsTerm_permParam]
    | neg ψ => exact mem_paramsFormula_permParam σ ψ c
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [permParamFormula, paramsFormula, Finset.mem_union]
      rw [mem_paramsFormula_permParam, mem_paramsFormula_permParam]
    | all _ ψ | ex _ ψ => exact mem_paramsFormula_permParam σ ψ c
end

theorem mem_paramsMultiset_permParam (σ : Equiv.Perm ℕ) (Γ : Multiset (TFOFormula P ar))
    (c : ℕ) :
    c ∈ paramsMultiset (permParamMultiset σ Γ) ↔ σ.symm c ∈ paramsMultiset Γ := by
  rw [mem_paramsMultiset_iff, mem_paramsMultiset_iff]
  constructor
  · rintro ⟨ψ, hψ, hc⟩
    rcases Multiset.mem_map.mp hψ with ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, (mem_paramsFormula_permParam σ φ c).mp hc⟩
  · rintro ⟨φ, hφ, hc⟩
    exact ⟨permParamFormula σ φ, Multiset.mem_map.mpr ⟨φ, hφ, rfl⟩,
      (mem_paramsFormula_permParam σ φ c).mpr hc⟩

mutual
  theorem permParamTerm_eq_self_of_id {σ : Equiv.Perm ℕ} {t : TFOTerm P ar}
      (h : ∀ a ∈ paramsTerm t, σ a = a) : permParamTerm σ t = t := by
    cases t with
    | bvar _ => rfl
    | param a => simp [permParamTerm, h a (Finset.mem_singleton_self a)]
    | tfo x ψ => simp [permParamTerm, permParamFormula_eq_self_of_id h]

  theorem permParamFormula_eq_self_of_id {σ : Equiv.Perm ℕ} {φ : TFOFormula P ar}
      (h : ∀ a ∈ paramsFormula φ, σ a = a) : permParamFormula σ φ = φ := by
    cases φ with
    | pred p args =>
      simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact permParamTerm_eq_self_of_id (t := args i) fun a ha ↦
        h a (by simp only [paramsFormula, mem_finUnion_iff]; exact ⟨i, ha⟩)
    | eq t₁ t₂ =>
      simp only [permParamFormula, TFOFormula.eq.injEq]
      exact ⟨permParamTerm_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_left _ ha),
        permParamTerm_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_right _ ha)⟩
    | neg ψ =>
      simp only [permParamFormula, TFOFormula.neg.injEq]
      exact permParamFormula_eq_self_of_id h
    | and ψ₁ ψ₂ =>
      simp only [permParamFormula, TFOFormula.and.injEq]
      exact ⟨permParamFormula_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_left _ ha),
        permParamFormula_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_right _ ha)⟩
    | or ψ₁ ψ₂ =>
      simp only [permParamFormula, TFOFormula.or.injEq]
      exact ⟨permParamFormula_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_left _ ha),
        permParamFormula_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_right _ ha)⟩
    | imp ψ₁ ψ₂ =>
      simp only [permParamFormula, TFOFormula.imp.injEq]
      exact ⟨permParamFormula_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_left _ ha),
        permParamFormula_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_right _ ha)⟩
    | iff ψ₁ ψ₂ =>
      simp only [permParamFormula, TFOFormula.iff.injEq]
      exact ⟨permParamFormula_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_left _ ha),
        permParamFormula_eq_self_of_id fun a ha ↦ h a (Finset.mem_union_right _ ha)⟩
    | all x ψ =>
      simp only [permParamFormula, TFOFormula.all.injEq, true_and]
      exact permParamFormula_eq_self_of_id h
    | ex x ψ =>
      simp only [permParamFormula, TFOFormula.ex.injEq, true_and]
      exact permParamFormula_eq_self_of_id h
end

theorem permParamMultiset_eq_self_of_id {σ : Equiv.Perm ℕ} {Γ : Multiset (TFOFormula P ar)}
    (h : ∀ a ∈ paramsMultiset Γ, σ a = a) : permParamMultiset σ Γ = Γ := by
  induction Γ using Multiset.induction_on with
  | empty => rfl
  | cons φ Γ ih =>
    rw [permParamMultiset_cons,
      permParamFormula_eq_self_of_id fun a ha ↦
        h a (by rw [paramsMultiset_cons]; exact Finset.mem_union_left _ ha),
      ih fun a ha ↦ h a (by rw [paramsMultiset_cons]; exact Finset.mem_union_right _ ha)]

theorem permParamTerm_swap_not_mem {a c : ℕ} {t : TFOTerm P ar}
    (ha : a ∉ paramsTerm t) (hc : c ∉ paramsTerm t) :
    permParamTerm (Equiv.swap a c) t = t :=
  permParamTerm_eq_self_of_id fun _ hb ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hb)) (fun h ↦ hc (h ▸ hb))

theorem permParamFormula_swap_not_mem {a c : ℕ} {φ : TFOFormula P ar}
    (ha : a ∉ paramsFormula φ) (hc : c ∉ paramsFormula φ) :
    permParamFormula (Equiv.swap a c) φ = φ :=
  permParamFormula_eq_self_of_id fun _ hb ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hb)) (fun h ↦ hc (h ▸ hb))

theorem permParamMultiset_swap_not_mem {a c : ℕ} {Γ : Multiset (TFOFormula P ar)}
    (ha : a ∉ paramsMultiset Γ) (hc : c ∉ paramsMultiset Γ) :
    permParamMultiset (Equiv.swap a c) Γ = Γ :=
  permParamMultiset_eq_self_of_id fun _ hb ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hb)) (fun h ↦ hc (h ▸ hb))

@[simp]
theorem isAtomic_permParam (σ : Equiv.Perm ℕ) (φ : TFOFormula P ar) :
    IsAtomic (permParamFormula σ φ) ↔ IsAtomic φ := by
  cases φ <;> rfl

@[simp]
theorem isParamTerm_permParam (σ : Equiv.Perm ℕ) (t : TFOTerm P ar) :
    IsParamTerm (permParamTerm σ t) ↔ IsParamTerm t := by
  cases t <;> rfl

@[simp]
theorem atLeastTwoComplex_permParam (σ : Equiv.Perm ℕ) {t t' t'' : TFOTerm P ar}
    (h : AtLeastTwoComplex t t' t'') :
    AtLeastTwoComplex (permParamTerm σ t) (permParamTerm σ t') (permParamTerm σ t'') := by
  simpa only [atLeastTwoComplex_def, isParamTerm_permParam] using h

mutual
  @[simp]
  theorem permParamTerm_symm_apply (σ : Equiv.Perm ℕ) (t : TFOTerm P ar) :
      permParamTerm σ.symm (permParamTerm σ t) = t := by
    cases t with
    | bvar _ => rfl
    | param a => simp [permParamTerm]
    | tfo x ψ => simp [permParamTerm, permParamFormula_symm_apply]

  @[simp]
  theorem permParamFormula_symm_apply (σ : Equiv.Perm ℕ) (φ : TFOFormula P ar) :
      permParamFormula σ.symm (permParamFormula σ φ) = φ := by
    cases φ with
    | pred p args =>
      simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; exact permParamTerm_symm_apply σ (args i)
    | eq t₁ t₂ => simp [permParamFormula, permParamTerm_symm_apply]
    | neg ψ => simp [permParamFormula, permParamFormula_symm_apply]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp [permParamFormula, permParamFormula_symm_apply]
    | all x ψ | ex x ψ => simp [permParamFormula, permParamFormula_symm_apply]
end

theorem isOneLLAllowed_permParam_iff (σ : Equiv.Perm ℕ) (x : ℕ) (t₁ t₂ : TFOTerm P ar)
    (φ : TFOFormula P ar) :
    IsOneLLAllowed x (permParamTerm σ t₁) (permParamTerm σ t₂) (permParamFormula σ φ) ↔
      IsOneLLAllowed x t₁ t₂ φ := by
  constructor <;> rintro ⟨hatom, hparam, heq⟩ <;> refine ⟨?_, ?_, ?_⟩
  · exact (isAtomic_permParam σ φ).mp hatom
  · exact hparam.elim (fun h ↦ Or.inl ((isParamTerm_permParam σ t₁).mp h))
      (fun h ↦ Or.inr ((isParamTerm_permParam σ t₂).mp h))
  · intro s₁ s₂ hinst
    have hsub := congrArg (permParamFormula σ) hinst
    rw [permParamFormula_instBVarFormula] at hsub
    exact (heq _ _ hsub).elim (fun h ↦ Or.inl ((isParamTerm_permParam σ s₁).mp h))
      (fun h ↦ Or.inr ((isParamTerm_permParam σ s₂).mp h))
  · exact (isAtomic_permParam σ φ).mpr hatom
  · exact hparam.elim (fun h ↦ Or.inl ((isParamTerm_permParam σ t₁).mpr h))
      (fun h ↦ Or.inr ((isParamTerm_permParam σ t₂).mpr h))
  · intro s₁ s₂ hinst
    have hinv := congrArg (permParamFormula σ.symm) hinst
    rw [permParamFormula_instBVarFormula, permParamFormula_symm_apply,
      permParamTerm_symm_apply] at hinv
    rcases heq _ _ hinv with h | h
    · left; exact (isParamTerm_permParam σ.symm s₁).mp h
    · right; exact (isParamTerm_permParam σ.symm s₂).mp h

theorem isTwoLLRestricted_permParam (σ : Equiv.Perm ℕ) (x : ℕ) (t₁ t₂ : TFOTerm P ar)
    (φ : TFOFormula P ar) :
    IsTwoLLRestricted x (permParamTerm σ t₁) (permParamTerm σ t₂) (permParamFormula σ φ) ↔
      IsTwoLLRestricted x t₁ t₂ φ := by
  constructor
  · rintro ⟨ha, hnot⟩
    exact ⟨(isAtomic_permParam σ φ).mp ha,
      fun h ↦ hnot ((isOneLLAllowed_permParam_iff σ x t₁ t₂ φ).mpr h)⟩
  · rintro ⟨ha, hnot⟩
    exact ⟨(isAtomic_permParam σ φ).mpr ha,
      fun h ↦ hnot ((isOneLLAllowed_permParam_iff σ x t₁ t₂ φ).mp h)⟩

@[simp]
theorem isThreeLLPair_permParam {memPred : P} {hmem : ar memPred = 2}
    (σ : Equiv.Perm ℕ) {t t' : TFOTerm P ar} {φ₁ φ₂ : TFOFormula P ar}
    (h : IsThreeLLPair memPred hmem t t' φ₁ φ₂) :
    IsThreeLLPair memPred hmem (permParamTerm σ t) (permParamTerm σ t')
      (permParamFormula σ φ₁) (permParamFormula σ φ₂) := by
  rcases h with ⟨t'', ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · refine ⟨permParamTerm σ t'', Or.inl ⟨?_, ?_⟩⟩
    · rw [h₁]; simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
    · rw [h₂]; simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
  · refine ⟨permParamTerm σ t'', Or.inr ⟨?_, ?_⟩⟩
    · rw [h₁]; simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl
    · rw [h₂]; simp only [permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs <;> rfl

/-! ### Quine Stratification (`main.tex` line 899) -/

mutual
  /-- Term well-stratification at integer level `lvl` under `(bvarLvl, paramLvl)`, checking that
  every set-abstract `{x : ψ}` is stratified under `Function.update bvarLvl x (lvl - 1)`. -/
  @[expose]
  def IsStratifiedTermAt (memPred : P) (hmem : ar memPred = 2)
      (bvarLvl paramLvl : ℕ → ℤ) : TFOTerm P ar → ℤ → Prop
    | .bvar x, lvl => bvarLvl x = lvl
    | .param a, lvl => paramLvl a = lvl
    | .tfo x ψ, lvl =>
      IsStratifiedAt memPred hmem (Function.update bvarLvl x (lvl - 1)) paramLvl ψ

  /-- Formula stratification under `(bvarLvl, paramLvl)` (`main.tex`, line 899), introducing a
  shadowed local level for each bound variable at `.tfo x`, `.all x`, and `.ex x`. -/
  @[expose]
  def IsStratifiedAt (memPred : P) (hmem : ar memPred = 2)
      (bvarLvl paramLvl : ℕ → ℤ) : TFOFormula P ar → Prop
    | .pred p args => ∃ (hp : p = memPred) (l : ℤ),
        IsStratifiedTermAt memPred hmem bvarLvl paramLvl
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 0)) l ∧
        IsStratifiedTermAt memPred hmem bvarLvl paramLvl
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 1)) (l + 1)
    | .eq t₁ t₂ => ∃ l : ℤ,
        IsStratifiedTermAt memPred hmem bvarLvl paramLvl t₁ l ∧
        IsStratifiedTermAt memPred hmem bvarLvl paramLvl t₂ l
    | .neg φ => IsStratifiedAt memPred hmem bvarLvl paramLvl φ
    | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ =>
      IsStratifiedAt memPred hmem bvarLvl paramLvl φ ∧
        IsStratifiedAt memPred hmem bvarLvl paramLvl ψ
    | .all x φ | .ex x φ =>
      ∃ l : ℤ, IsStratifiedAt memPred hmem (Function.update bvarLvl x l) paramLvl φ
end

@[simp]
theorem isStratifiedTermAt_bvar (memPred : P) (hmem : ar memPred = 2)
    (bvarLvl paramLvl : ℕ → ℤ) (x : ℕ) (lvl : ℤ) :
    IsStratifiedTermAt memPred hmem bvarLvl paramLvl (.bvar x : TFOTerm P ar) lvl ↔
      bvarLvl x = lvl := Iff.rfl

@[simp]
theorem isStratifiedTermAt_param (memPred : P) (hmem : ar memPred = 2)
    (bvarLvl paramLvl : ℕ → ℤ) (a : ℕ) (lvl : ℤ) :
    IsStratifiedTermAt memPred hmem bvarLvl paramLvl (.param a : TFOTerm P ar) lvl ↔
      paramLvl a = lvl := Iff.rfl

@[simp]
theorem isStratifiedTermAt_tfo (memPred : P) (hmem : ar memPred = 2)
    (bvarLvl paramLvl : ℕ → ℤ) (x : ℕ) (ψ : TFOFormula P ar) (lvl : ℤ) :
    IsStratifiedTermAt memPred hmem bvarLvl paramLvl (.tfo x ψ) lvl ↔
      IsStratifiedAt memPred hmem (Function.update bvarLvl x (lvl - 1)) paramLvl ψ := Iff.rfl

@[simp]
theorem isStratifiedAt_eq (memPred : P) (hmem : ar memPred = 2)
    (bvarLvl paramLvl : ℕ → ℤ) (t₁ t₂ : TFOTerm P ar) :
    IsStratifiedAt memPred hmem bvarLvl paramLvl (.eq t₁ t₂) ↔
      ∃ l : ℤ, IsStratifiedTermAt memPred hmem bvarLvl paramLvl t₁ l ∧
        IsStratifiedTermAt memPred hmem bvarLvl paramLvl t₂ l := Iff.rfl

@[simp]
theorem isStratifiedAt_neg (memPred : P) (hmem : ar memPred = 2)
    (bvarLvl paramLvl : ℕ → ℤ) (φ : TFOFormula P ar) :
    IsStratifiedAt memPred hmem bvarLvl paramLvl (.neg φ) ↔
      IsStratifiedAt memPred hmem bvarLvl paramLvl φ := Iff.rfl

/-- Quine stratification predicate `IsStratified memPred hmem φ` (`main.tex`, line 899):
there exist integer stratifications `bvarLvl` for bound variables and `paramLvl` for free
parameters under which `φ` is stratified. -/
@[expose]
def IsStratified (memPred : P) (hmem : ar memPred = 2) (φ : TFOFormula P ar) : Prop :=
  ∃ bvarLvl paramLvl : ℕ → ℤ, IsStratifiedAt memPred hmem bvarLvl paramLvl φ

theorem isStratified_def (memPred : P) (hmem : ar memPred = 2) (φ : TFOFormula P ar) :
    IsStratified memPred hmem φ =
      (∃ bvarLvl paramLvl : ℕ → ℤ, IsStratifiedAt memPred hmem bvarLvl paramLvl φ) := rfl

@[simp]
theorem isStratifiedAt_memAtom (memPred : P) (hmem : ar memPred = 2)
    (bvarLvl paramLvl : ℕ → ℤ) (t₁ t₂ : TFOTerm P ar) :
    IsStratifiedAt memPred hmem bvarLvl paramLvl (memAtom memPred hmem t₁ t₂) ↔
      ∃ l : ℤ, IsStratifiedTermAt memPred hmem bvarLvl paramLvl t₁ l ∧
        IsStratifiedTermAt memPred hmem bvarLvl paramLvl t₂ (l + 1) := by
  simp [IsStratifiedAt, memAtom]

mutual
  private theorem isStratifiedTermAt_congr_paramLvl {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl paramLvl₁ paramLvl₂ : ℕ → ℤ) (t : TFOTerm P ar) (lvl : ℤ)
      (h : ∀ a ∈ paramsTerm t, paramLvl₁ a = paramLvl₂ a) :
      IsStratifiedTermAt memPred hmem bvarLvl paramLvl₁ t lvl →
        IsStratifiedTermAt memPred hmem bvarLvl paramLvl₂ t lvl := by
    cases t with
    | bvar _ => exact id
    | param a =>
      intro ha; exact (h a (Finset.mem_singleton_self a)).symm.trans ha
    | tfo x ψ =>
      exact isStratifiedAt_congr_paramLvl _ paramLvl₁ paramLvl₂ ψ h

  private theorem isStratifiedAt_congr_paramLvl {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl paramLvl₁ paramLvl₂ : ℕ → ℤ) (φ : TFOFormula P ar)
      (h : ∀ a ∈ paramsFormula φ, paramLvl₁ a = paramLvl₂ a) :
      IsStratifiedAt memPred hmem bvarLvl paramLvl₁ φ →
        IsStratifiedAt memPred hmem bvarLvl paramLvl₂ φ := by
    cases φ with
    | pred p args =>
      rintro ⟨hp, l, h0, h1⟩
      refine ⟨hp, l, ?_, ?_⟩
      · exact isStratifiedTermAt_congr_paramLvl bvarLvl paramLvl₁ paramLvl₂ _ l
          (fun a ha ↦ h a (mem_finUnion_iff.mpr ⟨_, ha⟩)) h0
      · exact isStratifiedTermAt_congr_paramLvl bvarLvl paramLvl₁ paramLvl₂ _ (l + 1)
          (fun a ha ↦ h a (mem_finUnion_iff.mpr ⟨_, ha⟩)) h1
    | eq t₁ t₂ =>
      rintro ⟨l, h1, h2⟩
      exact ⟨l,
        isStratifiedTermAt_congr_paramLvl bvarLvl paramLvl₁ paramLvl₂ t₁ l
          (fun a ha ↦ h a (Finset.mem_union_left _ ha)) h1,
        isStratifiedTermAt_congr_paramLvl bvarLvl paramLvl₁ paramLvl₂ t₂ l
          (fun a ha ↦ h a (Finset.mem_union_right _ ha)) h2⟩
    | neg ψ => exact isStratifiedAt_congr_paramLvl bvarLvl paramLvl₁ paramLvl₂ ψ h
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact fun ⟨h₁, h₂⟩ ↦
        ⟨isStratifiedAt_congr_paramLvl bvarLvl paramLvl₁ paramLvl₂ ψ₁
           (fun a ha ↦ h a (Finset.mem_union_left _ ha)) h₁,
         isStratifiedAt_congr_paramLvl bvarLvl paramLvl₁ paramLvl₂ ψ₂
           (fun a ha ↦ h a (Finset.mem_union_right _ ha)) h₂⟩
    | all x ψ | ex x ψ =>
      rintro ⟨l, hψ⟩
      exact ⟨l, isStratifiedAt_congr_paramLvl _ paramLvl₁ paramLvl₂ ψ h hψ⟩
end

mutual
  private theorem isStratifiedTermAt_substParam (memPred : P) (hmem : ar memPred = 2)
      (bvarLvl paramLvl : ℕ → ℤ) (b₁ b₂ : ℕ) (t : TFOTerm P ar) (lvl : ℤ) :
      IsStratifiedTermAt memPred hmem bvarLvl
        (fun a ↦ if a = b₁ then paramLvl b₂ else paramLvl a) t lvl ↔
        IsStratifiedTermAt memPred hmem bvarLvl paramLvl (substParamTerm b₁ b₂ t) lvl := by
    cases t with
    | bvar _ => rfl
    | param a => by_cases hab : a = b₁ <;> simp [IsStratifiedTermAt, substParamTerm, hab]
    | tfo x ψ => exact isStratifiedAt_substParam memPred hmem _ paramLvl b₁ b₂ ψ

  private theorem isStratifiedAt_substParam (memPred : P) (hmem : ar memPred = 2)
      (bvarLvl paramLvl : ℕ → ℤ) (b₁ b₂ : ℕ) (φ : TFOFormula P ar) :
      IsStratifiedAt memPred hmem bvarLvl
        (fun a ↦ if a = b₁ then paramLvl b₂ else paramLvl a) φ ↔
        IsStratifiedAt memPred hmem bvarLvl paramLvl (substParamFormula b₁ b₂ φ) := by
    cases φ with
    | pred p args =>
      simp only [IsStratifiedAt, substParamFormula]
      constructor
      · rintro ⟨hp, l, h0, h1⟩
        exact ⟨hp, l,
          (isStratifiedTermAt_substParam memPred hmem bvarLvl paramLvl b₁ b₂ _ l).mp h0,
          (isStratifiedTermAt_substParam memPred hmem bvarLvl paramLvl b₁ b₂ _ (l + 1)).mp h1⟩
      · rintro ⟨hp, l, h0, h1⟩
        exact ⟨hp, l,
          (isStratifiedTermAt_substParam memPred hmem bvarLvl paramLvl b₁ b₂ _ l).mpr h0,
          (isStratifiedTermAt_substParam memPred hmem bvarLvl paramLvl b₁ b₂ _ (l + 1)).mpr h1⟩
    | eq t₁ t₂ =>
      simp only [IsStratifiedAt, substParamFormula]
      exact exists_congr fun l ↦ and_congr
        (isStratifiedTermAt_substParam memPred hmem bvarLvl paramLvl b₁ b₂ t₁ l)
        (isStratifiedTermAt_substParam memPred hmem bvarLvl paramLvl b₁ b₂ t₂ l)
    | neg ψ => exact isStratifiedAt_substParam memPred hmem bvarLvl paramLvl b₁ b₂ ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [IsStratifiedAt, substParamFormula,
        isStratifiedAt_substParam memPred hmem bvarLvl paramLvl b₁ b₂ ψ₁,
        isStratifiedAt_substParam memPred hmem bvarLvl paramLvl b₁ b₂ ψ₂]
    | all x ψ | ex x ψ =>
      simp only [IsStratifiedAt, substParamFormula]
      exact exists_congr fun l ↦ isStratifiedAt_substParam memPred hmem _ paramLvl b₁ b₂ ψ
end

/-- Quine stratification is preserved by parameter substitution `substParamFormula b₁ b₂`
whenever `b₁ = b₂` or at least one of `b₁, b₂` does not occur in `φ`. -/
theorem isStratified_substParam_of_disjoint {memPred : P} {hmem : ar memPred = 2}
    (b₁ b₂ : ℕ) {φ : TFOFormula P ar}
    (hdisj : b₁ = b₂ ∨ b₁ ∉ paramsFormula φ ∨ b₂ ∉ paramsFormula φ)
    (h : IsStratified memPred hmem φ) :
    IsStratified memPred hmem (substParamFormula b₁ b₂ φ) := by
  rcases h with ⟨bvarLvl, paramLvl, hφ⟩
  rcases hdisj with rfl | hb₁ | hb₂
  · refine ⟨bvarLvl, paramLvl,
      (isStratifiedAt_substParam memPred hmem bvarLvl paramLvl _ _ φ).mp ?_⟩
    have hfun : (fun a ↦ if a = b₁ then paramLvl b₁ else paramLvl a) = paramLvl :=
      funext fun a ↦ by by_cases ha : a = b₁ <;> simp [ha]
    rwa [hfun]
  · rw [substParamFormula_not_mem hb₁]
    exact ⟨bvarLvl, paramLvl, hφ⟩
  · refine ⟨bvarLvl, Function.update paramLvl b₂ (paramLvl b₁),
      (isStratifiedAt_substParam memPred hmem bvarLvl _ b₁ b₂ φ).mp ?_⟩
    refine isStratifiedAt_congr_paramLvl bvarLvl paramLvl _ φ (fun a ha ↦ ?_) hφ
    have hab₂ : a ≠ b₂ := fun heq ↦ hb₂ (heq ▸ ha)
    by_cases hab₁ : a = b₁
    · simp [hab₁]
    · simp [hab₁, hab₂]

/-- Quine stratification is preserved when renaming a parameter to a fresh target `b₂ ∉
paramsFormula φ`. -/
theorem isStratified_substParam_fresh {memPred : P} {hmem : ar memPred = 2}
    (b₁ b₂ : ℕ) {φ : TFOFormula P ar} (hfresh : b₂ ∉ paramsFormula φ)
    (h : IsStratified memPred hmem φ) :
    IsStratified memPred hmem (substParamFormula b₁ b₂ φ) :=
  isStratified_substParam_of_disjoint b₁ b₂ (Or.inr (Or.inr hfresh)) h

mutual
  private theorem isStratifiedTermAt_permParam {memPred : P} {hmem : ar memPred = 2}
      (σ : Equiv.Perm ℕ) (bvarLvl paramLvl : ℕ → ℤ) (t : TFOTerm P ar) (lvl : ℤ) :
      IsStratifiedTermAt memPred hmem bvarLvl (fun a ↦ paramLvl (σ.symm a))
        (permParamTerm σ t) lvl ↔
        IsStratifiedTermAt memPred hmem bvarLvl paramLvl t lvl := by
    cases t with
    | bvar _ => rfl
    | param a => simp [IsStratifiedTermAt, permParamTerm]
    | tfo x ψ => exact isStratifiedAt_permParam σ _ paramLvl ψ

  private theorem isStratifiedAt_permParam {memPred : P} {hmem : ar memPred = 2}
      (σ : Equiv.Perm ℕ) (bvarLvl paramLvl : ℕ → ℤ) (φ : TFOFormula P ar) :
      IsStratifiedAt memPred hmem bvarLvl (fun a ↦ paramLvl (σ.symm a))
        (permParamFormula σ φ) ↔
        IsStratifiedAt memPred hmem bvarLvl paramLvl φ := by
    cases φ with
    | pred p args =>
      simp only [IsStratifiedAt, permParamFormula]
      exact exists_congr fun hp ↦ exists_congr fun l ↦ and_congr
        (isStratifiedTermAt_permParam σ bvarLvl paramLvl _ l)
        (isStratifiedTermAt_permParam σ bvarLvl paramLvl _ (l + 1))
    | eq t₁ t₂ =>
      simp only [IsStratifiedAt, permParamFormula]
      exact exists_congr fun l ↦ and_congr
        (isStratifiedTermAt_permParam σ bvarLvl paramLvl t₁ l)
        (isStratifiedTermAt_permParam σ bvarLvl paramLvl t₂ l)
    | neg ψ => exact isStratifiedAt_permParam σ bvarLvl paramLvl ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [IsStratifiedAt, permParamFormula,
        isStratifiedAt_permParam σ bvarLvl paramLvl ψ₁,
        isStratifiedAt_permParam σ bvarLvl paramLvl ψ₂]
    | all x ψ | ex x ψ =>
      simp only [IsStratifiedAt, permParamFormula]
      exact exists_congr fun l ↦ isStratifiedAt_permParam σ _ paramLvl ψ
end

/-- Quine stratification is invariant under bijective parameter permutations `σ : Equiv.Perm ℕ`. -/
theorem isStratified_permParam {memPred : P} {hmem : ar memPred = 2}
    (σ : Equiv.Perm ℕ) {φ : TFOFormula P ar} (h : IsStratified memPred hmem φ) :
    IsStratified memPred hmem (permParamFormula σ φ) := by
  rcases h with ⟨bvarLvl, paramLvl, hφ⟩
  exact ⟨bvarLvl, fun a ↦ paramLvl (σ.symm a),
    (isStratifiedAt_permParam σ bvarLvl paramLvl φ).mpr hφ⟩

mutual
  private theorem isStratifiedTermAt_congr_bvarLvl {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl₁ bvarLvl₂ paramLvl : ℕ → ℤ) (t : TFOTerm P ar) (lvl : ℤ)
      (h : ∀ y ∈ freeBVarsTerm t, bvarLvl₁ y = bvarLvl₂ y) :
      IsStratifiedTermAt memPred hmem bvarLvl₁ paramLvl t lvl →
        IsStratifiedTermAt memPred hmem bvarLvl₂ paramLvl t lvl := by
    cases t with
    | bvar x =>
      intro hx; exact (h x (Finset.mem_singleton_self x)).symm.trans hx
    | param _ => exact id
    | tfo x ψ =>
      exact isStratifiedAt_congr_bvarLvl _ _ paramLvl ψ fun y hy ↦ by
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [Function.update, hyx, h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)]

  private theorem isStratifiedAt_congr_bvarLvl {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl₁ bvarLvl₂ paramLvl : ℕ → ℤ) (φ : TFOFormula P ar)
      (h : ∀ y ∈ freeBVarsFormula φ, bvarLvl₁ y = bvarLvl₂ y) :
      IsStratifiedAt memPred hmem bvarLvl₁ paramLvl φ →
        IsStratifiedAt memPred hmem bvarLvl₂ paramLvl φ := by
    cases φ with
    | pred p args =>
      rintro ⟨hp, l, h0, h1⟩
      refine ⟨hp, l, ?_, ?_⟩
      · exact isStratifiedTermAt_congr_bvarLvl bvarLvl₁ bvarLvl₂ paramLvl _ l
          (fun y hy ↦ h y (mem_finUnion_iff.mpr ⟨_, hy⟩)) h0
      · exact isStratifiedTermAt_congr_bvarLvl bvarLvl₁ bvarLvl₂ paramLvl _ (l + 1)
          (fun y hy ↦ h y (mem_finUnion_iff.mpr ⟨_, hy⟩)) h1
    | eq t₁ t₂ =>
      rintro ⟨l, h1, h2⟩
      exact ⟨l,
        isStratifiedTermAt_congr_bvarLvl bvarLvl₁ bvarLvl₂ paramLvl t₁ l
          (fun y hy ↦ h y (Finset.mem_union_left _ hy)) h1,
        isStratifiedTermAt_congr_bvarLvl bvarLvl₁ bvarLvl₂ paramLvl t₂ l
          (fun y hy ↦ h y (Finset.mem_union_right _ hy)) h2⟩
    | neg ψ => exact isStratifiedAt_congr_bvarLvl bvarLvl₁ bvarLvl₂ paramLvl ψ h
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact fun ⟨h₁, h₂⟩ ↦
        ⟨isStratifiedAt_congr_bvarLvl bvarLvl₁ bvarLvl₂ paramLvl ψ₁
           (fun y hy ↦ h y (Finset.mem_union_left _ hy)) h₁,
         isStratifiedAt_congr_bvarLvl bvarLvl₁ bvarLvl₂ paramLvl ψ₂
           (fun y hy ↦ h y (Finset.mem_union_right _ hy)) h₂⟩
    | all x ψ | ex x ψ =>
      rintro ⟨l, hψ⟩
      refine ⟨l, isStratifiedAt_congr_bvarLvl _ _ paramLvl ψ (fun y hy ↦ ?_) hψ⟩
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [Function.update, hyx, h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)]
end

mutual
  private theorem isStratifiedTermAt_instBVarTerm {memPred : P} {hmem : ar memPred = 2}
      {bvarLvl paramLvl : ℕ → ℤ} {x : ℕ} {t : TFOTerm P ar}
      (ht_lc : LocallyClosedTerm t)
      (ht : IsStratifiedTermAt memPred hmem bvarLvl paramLvl t (bvarLvl x))
      (s : TFOTerm P ar) {lvl : ℤ}
      (hs : IsStratifiedTermAt memPred hmem bvarLvl paramLvl s lvl) :
      IsStratifiedTermAt memPred hmem bvarLvl paramLvl (instBVarTerm x t s) lvl := by
    cases s with
    | bvar y =>
      by_cases hy : y = x
      · subst hy; simp only [instBVarTerm, ↓reduceIte]; exact hs ▸ ht
      · simp only [instBVarTerm, hy, ↓reduceIte]; exact hs
    | param _ => exact hs
    | tfo w ψ =>
      simp only [instBVarTerm]
      by_cases hwx : w = x
      · subst hwx; simp only [↓reduceIte]; exact hs
      · simp only [hwx, ↓reduceIte]
        refine isStratifiedAt_instBVar ht_lc ?_ ψ hs
        rw [Function.update_of_ne (Ne.symm hwx)]
        exact isStratifiedTermAt_congr_bvarLvl bvarLvl _ paramLvl t (bvarLvl x)
          (fun y hy ↦ False.elim (Finset.notMem_empty y (ht_lc ▸ hy))) ht

  /-- Level-preserving bound-variable instantiation `instBVarFormula x t φ` for a locally closed
  term `t` preserves `IsStratifiedAt`. -/
  theorem isStratifiedAt_instBVar {memPred : P} {hmem : ar memPred = 2}
      {bvarLvl paramLvl : ℕ → ℤ} {x : ℕ} {t : TFOTerm P ar}
      (ht_lc : LocallyClosedTerm t)
      (ht : IsStratifiedTermAt memPred hmem bvarLvl paramLvl t (bvarLvl x))
      (φ : TFOFormula P ar)
      (hφ : IsStratifiedAt memPred hmem bvarLvl paramLvl φ) :
      IsStratifiedAt memPred hmem bvarLvl paramLvl (instBVarFormula x t φ) := by
    cases φ with
    | pred p args =>
      rcases hφ with ⟨hp, l, h0, h1⟩
      exact ⟨hp, l,
        isStratifiedTermAt_instBVarTerm ht_lc ht _ h0,
        isStratifiedTermAt_instBVarTerm ht_lc ht _ h1⟩
    | eq t₁ t₂ =>
      rcases hφ with ⟨l, h1, h2⟩
      exact ⟨l,
        isStratifiedTermAt_instBVarTerm ht_lc ht t₁ h1,
        isStratifiedTermAt_instBVarTerm ht_lc ht t₂ h2⟩
    | neg ψ => exact isStratifiedAt_instBVar ht_lc ht ψ hφ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact ⟨isStratifiedAt_instBVar ht_lc ht ψ₁ hφ.1,
        isStratifiedAt_instBVar ht_lc ht ψ₂ hφ.2⟩
    | all w ψ =>
      simp only [instBVarFormula]
      by_cases hwx : w = x
      · subst hwx; simp only [↓reduceIte]; exact hφ
      · simp only [hwx, ↓reduceIte]
        rcases hφ with ⟨l, hψ⟩
        refine ⟨l, isStratifiedAt_instBVar ht_lc ?_ ψ hψ⟩
        rw [Function.update_of_ne (Ne.symm hwx)]
        exact isStratifiedTermAt_congr_bvarLvl bvarLvl _ paramLvl t (bvarLvl x)
          (fun y hy ↦ False.elim (Finset.notMem_empty y (ht_lc ▸ hy))) ht
    | ex w ψ =>
      simp only [instBVarFormula]
      by_cases hwx : w = x
      · subst hwx; simp only [↓reduceIte]; exact hφ
      · simp only [hwx, ↓reduceIte]
        rcases hφ with ⟨l, hψ⟩
        refine ⟨l, isStratifiedAt_instBVar ht_lc ?_ ψ hψ⟩
        rw [Function.update_of_ne (Ne.symm hwx)]
        exact isStratifiedTermAt_congr_bvarLvl bvarLvl _ paramLvl t (bvarLvl x)
          (fun y hy ↦ False.elim (Finset.notMem_empty y (ht_lc ▸ hy))) ht
end

/-- Quine stratification is invariant under parameter instantiation `instBVarFormula x (.param b) φ`
when `bvarLvl x = paramLvl b`. -/
theorem isStratified_instBVar {memPred : P} {hmem : ar memPred = 2}
    (x b : ℕ) {bvarLvl paramLvl : ℕ → ℤ} {φ : TFOFormula P ar}
    (hlvl : bvarLvl x = paramLvl b)
    (hφ : IsStratifiedAt memPred hmem bvarLvl paramLvl φ) :
    IsStratified memPred hmem (instBVarFormula x (.param b) φ) :=
  ⟨bvarLvl, paramLvl, isStratifiedAt_instBVar (locallyClosedTerm_param b)
    (by simp [IsStratifiedTermAt, hlvl]) φ hφ⟩

/-- Concrete stratification witness: `x ∈ b` is stratified. -/
theorem isStratified_mem_bvar_param (memPred : P) (hmem : ar memPred = 2) (x b : ℕ) :
    IsStratified memPred hmem (memAtom memPred hmem (.bvar x) (.param b)) :=
  ⟨fun _ ↦ -1, fun _ ↦ 0, (isStratifiedAt_memAtom memPred hmem _ _ _ _).mpr ⟨-1, rfl, rfl⟩⟩

/-- Concrete stratification witness: `a ∈ b` is stratified whenever `a ≠ b`. -/
theorem isStratified_param_mem_param (memPred : P) (hmem : ar memPred = 2)
    {a b : ℕ} (hab : a ≠ b) :
    IsStratified memPred hmem (memAtom memPred hmem (.param a) (.param b)) :=
  ⟨fun _ ↦ 0, fun c ↦ if c = a then 0 else 1,
    (isStratifiedAt_memAtom memPred hmem _ _ _ _).mpr
      ⟨0, by simp, by simp [hab.symm]⟩⟩

/-- Concrete non-stratification witness: `a ∈ a` is not stratified. -/
theorem not_isStratified_param_mem_self (memPred : P) (hmem : ar memPred = 2) (a : ℕ) :
    ¬ IsStratified memPred hmem (memAtom memPred hmem (.param a) (.param a)) := by
  rintro ⟨bvarLvl, paramLvl, h⟩
  rw [isStratifiedAt_memAtom] at h
  rcases h with ⟨l, h0, h1⟩
  simp only [isStratifiedTermAt_param] at h0 h1; omega

/-- Concrete stratification witness: `x = x` is stratified. -/
theorem isStratified_eq_bvar_self (memPred : P) (hmem : ar memPred = 2) (x : ℕ) :
    IsStratified memPred hmem (.eq (.bvar x) (.bvar x)) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, 0, rfl, rfl⟩

/-- Concrete stratification witness: `V ∈ V` where `V := {0 : 0 = 0}` is stratified. -/
theorem isStratified_univ_mem_univ (memPred : P) (hmem : ar memPred = 2) :
    IsStratified memPred hmem
      (memAtom memPred hmem (.tfo 0 (.eq (.bvar 0) (.bvar 0)))
        (.tfo 0 (.eq (.bvar 0) (.bvar 0)))) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, (isStratifiedAt_memAtom memPred hmem _ _ _ _).mpr
    ⟨0, ⟨-1, by simp, by simp⟩, ⟨0, by simp, by simp⟩⟩⟩

/-- Concrete stratification witness: `(∃ 0 ∃ 1 (0 ∈ 1)) ∧ (∃ 0 ∃ 1 (1 ∈ 0))` is stratified even
with reused bound-variable indices. -/
theorem isStratified_shadowed_quantifiers (memPred : P) (hmem : ar memPred = 2) :
    IsStratified memPred hmem
      (.and (.ex 0 (.ex 1 (memAtom memPred hmem (.bvar 0) (.bvar 1))))
        (.ex 0 (.ex 1 (memAtom memPred hmem (.bvar 1) (.bvar 0))))) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0,
    ⟨0, 1, (isStratifiedAt_memAtom memPred hmem _ _ _ _).mpr ⟨0, rfl, rfl⟩⟩,
    ⟨1, 0, (isStratifiedAt_memAtom memPred hmem _ _ _ _).mpr ⟨0, rfl, rfl⟩⟩⟩

/-- Concrete non-stratification witness: Russell's formula `¬(x ∈ x)` is not stratified. -/
theorem not_isStratified_russell (memPred : P) (hmem : ar memPred = 2) (x : ℕ) :
    ¬ IsStratified memPred hmem (.neg (memAtom memPred hmem (.bvar x) (.bvar x))) := by
  rintro ⟨bvarLvl, paramLvl, h⟩
  rw [isStratifiedAt_neg, isStratifiedAt_memAtom] at h
  rcases h with ⟨l, h0, h1⟩
  simp only [isStratifiedTermAt_bvar] at h0 h1; omega

end NFStratification

end Papers.arxiv_2412_01414
