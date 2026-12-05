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

public import Papers.arxiv_2412_01414.NFStratification

/-!
# Bound-Variable Stratification and Instantiation Support for `ValidNFTwoLL` Separations

Defines bound-variable-only Quine stratification (`IsBoundStratifiedTermAt`,
`IsBoundStratifiedAt`, `IsStratTfoBody`, `IsNonUnstratTerm`) together with bound-variable
instantiation and `freeBVars` support lemmas used in the Russell-parameter non-congruence
model separating unrestricted `(2LL)` from `ValidNFTwoLL` (`Theorem 5`,
`main.tex`, line 1107, `arXiv:2412.01414`).

## Main declarations

- `IsBoundStratifiedTermAt`, `IsBoundStratifiedAt`, `IsStratTfoBody`, `IsNonUnstratTerm`:
  stratification tracking only bound variables in `bound` (leaving parameters unconstrained).
- `isBoundStratifiedTermAt_bvar`, `isBoundStratifiedTermAt_param`, `isBoundStratifiedTermAt_tfo`,
  `isBoundStratifiedAt_pred`, `isBoundStratifiedAt_eq`, `isBoundStratifiedAt_neg`,
  `isBoundStratifiedAt_and`, `isBoundStratifiedAt_or`, `isBoundStratifiedAt_imp`,
  `isBoundStratifiedAt_iff`, `isBoundStratifiedAt_all`, `isBoundStratifiedAt_ex`,
  `isStratTfoBody_iff`, `isNonUnstratTerm_iff`: definitional equation lemmas.
- `isBoundStratifiedTermAt_shift`, `isBoundStratifiedAt_shift`,
  `isBoundStratifiedTermAt_iff_isNonUnstratTerm`, `isStratTfoBody_of_bound`,
  `isStratTfoBody_of_isStratified`: level shifting and bridges from full `IsStratified`.
- `isBoundStratifiedTermAt_instBVar`, `isBoundStratifiedAt_instBVar`,
  `isBoundStratifiedTermAt_instBVar_fresh_bvar`, `isBoundStratifiedAt_instBVar_fresh_bvar`:
  preservation under closed-term and fresh bound-variable instantiation.
- `freeBVarsTerm_instBVarTerm_lc`, `freeBVarsFormula_instBVarFormula_lc`,
  `freeBVarsTerm_instBVar_fresh_bvar`, `freeBVarsFormula_instBVar_fresh_bvar`:
  free bound-variable invariance lemmas.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFTBoundStratification

variable {P : Type u} {ar : P → ℕ}

/-! ### Bound-Variable-Only Stratification -/

mutual
  /-- Stratification predicate on terms tracking only bound variables registered in `bound`,
  leaving parameters (`param`) and non-`bound` variables unconstrained. -/
  def IsBoundStratifiedTermAt (memPred : P) (hmem : ar memPred = 2)
      (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) : TFOTerm P ar → ℤ → Prop
    | .bvar x, l => x ∈ bound → bvarLvl x = l
    | .param _, _ => True
    | .tfo x φ, l =>
      IsBoundStratifiedAt memPred hmem (insert x bound) (Function.update bvarLvl x (l - 1)) φ

  /-- Stratification predicate on formulas tracking only bound variables registered in `bound`. -/
  def IsBoundStratifiedAt (memPred : P) (hmem : ar memPred = 2)
      (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) : TFOFormula P ar → Prop
    | .pred p args => ∃ (hp : p = memPred) (l : ℤ),
        IsBoundStratifiedTermAt memPred hmem bound bvarLvl
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 0)) l ∧
        IsBoundStratifiedTermAt memPred hmem bound bvarLvl
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 1)) (l + 1)
    | .eq t₁ t₂ => ∃ l : ℤ,
        IsBoundStratifiedTermAt memPred hmem bound bvarLvl t₁ l ∧
        IsBoundStratifiedTermAt memPred hmem bound bvarLvl t₂ l
    | .neg φ => IsBoundStratifiedAt memPred hmem bound bvarLvl φ
    | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ =>
      IsBoundStratifiedAt memPred hmem bound bvarLvl φ ∧
        IsBoundStratifiedAt memPred hmem bound bvarLvl ψ
    | .all x φ | .ex x φ =>
      ∃ l : ℤ, IsBoundStratifiedAt memPred hmem (insert x bound) (Function.update bvarLvl x l) φ
end

/-- A formula `ψ` can serve as a bound-stratified body of `{y : ψ}` at binder level `-1`. -/
def IsStratTfoBody (memPred : P) (hmem : ar memPred = 2)
    (y : ℕ) (ψ : TFOFormula P ar) : Prop :=
  IsBoundStratifiedAt memPred hmem {y} (fun _ ↦ -1) ψ

/-- A closed term `t` is bound-stratifiable at level `0` with empty bound-variable context. -/
def IsNonUnstratTerm (memPred : P) (hmem : ar memPred = 2)
    (t : TFOTerm P ar) : Prop :=
  IsBoundStratifiedTermAt memPred hmem ∅ (fun _ ↦ 0) t 0

/-- Equation lemma for `IsBoundStratifiedTermAt` on `.bvar`. -/
theorem isBoundStratifiedTermAt_bvar (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (x : ℕ) (l : ℤ) :
    IsBoundStratifiedTermAt memPred hmem bound bvarLvl (.bvar x) l ↔
      (x ∈ bound → bvarLvl x = l) := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedTermAt` on `.param`. -/
theorem isBoundStratifiedTermAt_param (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (a : ℕ) (l : ℤ) :
    IsBoundStratifiedTermAt memPred hmem bound bvarLvl (.param a) l ↔ True := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedTermAt` on `.tfo`. -/
theorem isBoundStratifiedTermAt_tfo (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (x : ℕ) (φ : TFOFormula P ar) (l : ℤ) :
    IsBoundStratifiedTermAt memPred hmem bound bvarLvl (.tfo x φ) l ↔
      IsBoundStratifiedAt memPred hmem (insert x bound)
        (Function.update bvarLvl x (l - 1)) φ := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedAt` on `.pred`. -/
theorem isBoundStratifiedAt_pred (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (p : P) (args : Fin (ar p) → TFOTerm P ar) :
    IsBoundStratifiedAt memPred hmem bound bvarLvl (.pred p args) ↔
      ∃ (hp : p = memPred) (l : ℤ),
        IsBoundStratifiedTermAt memPred hmem bound bvarLvl
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 0)) l ∧
        IsBoundStratifiedTermAt memPred hmem bound bvarLvl
          (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 1)) (l + 1) := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedAt` on `.eq`. -/
theorem isBoundStratifiedAt_eq (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (t₁ t₂ : TFOTerm P ar) :
    IsBoundStratifiedAt memPred hmem bound bvarLvl (.eq t₁ t₂) ↔
      ∃ l : ℤ,
        IsBoundStratifiedTermAt memPred hmem bound bvarLvl t₁ l ∧
        IsBoundStratifiedTermAt memPred hmem bound bvarLvl t₂ l := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedAt` on `.neg`. -/
theorem isBoundStratifiedAt_neg (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (φ : TFOFormula P ar) :
    IsBoundStratifiedAt memPred hmem bound bvarLvl (.neg φ) ↔
      IsBoundStratifiedAt memPred hmem bound bvarLvl φ := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedAt` on `.and`. -/
theorem isBoundStratifiedAt_and (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (φ ψ : TFOFormula P ar) :
    IsBoundStratifiedAt memPred hmem bound bvarLvl (.and φ ψ) ↔
      IsBoundStratifiedAt memPred hmem bound bvarLvl φ ∧
        IsBoundStratifiedAt memPred hmem bound bvarLvl ψ := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedAt` on `.or`. -/
theorem isBoundStratifiedAt_or (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (φ ψ : TFOFormula P ar) :
    IsBoundStratifiedAt memPred hmem bound bvarLvl (.or φ ψ) ↔
      IsBoundStratifiedAt memPred hmem bound bvarLvl φ ∧
        IsBoundStratifiedAt memPred hmem bound bvarLvl ψ := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedAt` on `.imp`. -/
theorem isBoundStratifiedAt_imp (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (φ ψ : TFOFormula P ar) :
    IsBoundStratifiedAt memPred hmem bound bvarLvl (.imp φ ψ) ↔
      IsBoundStratifiedAt memPred hmem bound bvarLvl φ ∧
        IsBoundStratifiedAt memPred hmem bound bvarLvl ψ := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedAt` on `.iff`. -/
theorem isBoundStratifiedAt_iff (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (φ ψ : TFOFormula P ar) :
    IsBoundStratifiedAt memPred hmem bound bvarLvl (.iff φ ψ) ↔
      IsBoundStratifiedAt memPred hmem bound bvarLvl φ ∧
        IsBoundStratifiedAt memPred hmem bound bvarLvl ψ := Iff.rfl

/-- Equation lemma for `IsBoundStratifiedAt` on `.all`. -/
theorem isBoundStratifiedAt_all (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (x : ℕ) (φ : TFOFormula P ar) :
    IsBoundStratifiedAt memPred hmem bound bvarLvl (.all x φ) ↔
      ∃ l : ℤ,
        IsBoundStratifiedAt memPred hmem (insert x bound) (Function.update bvarLvl x l) φ :=
  Iff.rfl

/-- Equation lemma for `IsBoundStratifiedAt` on `.ex`. -/
theorem isBoundStratifiedAt_ex (memPred : P) (hmem : ar memPred = 2)
    (bound : Finset ℕ) (bvarLvl : ℕ → ℤ) (x : ℕ) (φ : TFOFormula P ar) :
    IsBoundStratifiedAt memPred hmem bound bvarLvl (.ex x φ) ↔
      ∃ l : ℤ,
        IsBoundStratifiedAt memPred hmem (insert x bound) (Function.update bvarLvl x l) φ :=
  Iff.rfl

/-- Unfolding characterization of `IsStratTfoBody`. -/
theorem isStratTfoBody_iff (memPred : P) (hmem : ar memPred = 2)
    (y : ℕ) (ψ : TFOFormula P ar) :
    IsStratTfoBody memPred hmem y ψ ↔ IsBoundStratifiedAt memPred hmem {y} (fun _ ↦ -1) ψ :=
  Iff.rfl

/-- Unfolding characterization of `IsNonUnstratTerm`. -/
theorem isNonUnstratTerm_iff (memPred : P) (hmem : ar memPred = 2) (t : TFOTerm P ar) :
    IsNonUnstratTerm memPred hmem t ↔
      IsBoundStratifiedTermAt memPred hmem ∅ (fun _ ↦ 0) t 0 :=
  Iff.rfl

/-! ### Level Shifting and Connections with `IsStratified` -/

mutual
  /-- Uniform integer level shift invariance for `IsBoundStratifiedTermAt`. -/
  theorem isBoundStratifiedTermAt_shift {memPred : P} {hmem : ar memPred = 2}
      {b₁ b₂ : Finset ℕ} {bL₁ bL₂ : ℕ → ℤ} (k : ℤ) (t : TFOTerm P ar) (l : ℤ)
      (h : ∀ z ∈ freeBVarsTerm t, z ∈ b₁ → z ∈ b₂ ∧ bL₁ z = bL₂ z + k) :
      IsBoundStratifiedTermAt memPred hmem b₂ bL₂ t l →
        IsBoundStratifiedTermAt memPred hmem b₁ bL₁ t (l + k) := by
    cases t with
    | bvar z =>
      intro h2 hz1
      rcases h z (Finset.mem_singleton_self z) hz1 with ⟨hz2, hlk⟩
      rw [hlk, h2 hz2]
    | param _ => exact fun _ ↦ trivial
    | tfo x ψ =>
      refine isBoundStratifiedAt_shift k ψ fun z hz hz1 ↦ ?_
      by_cases hzx : z = x
      · subst hzx; simp; omega
      · simp only [Finset.mem_insert, hzx, false_or] at hz1 ⊢
        rcases h z (Finset.mem_erase.mpr ⟨hzx, hz⟩) hz1 with ⟨hz2, hlk⟩
        exact ⟨hz2, by simp [Function.update, hzx, hlk]⟩

  /-- Uniform integer level shift invariance for `IsBoundStratifiedAt`. -/
  theorem isBoundStratifiedAt_shift {memPred : P} {hmem : ar memPred = 2}
      {b₁ b₂ : Finset ℕ} {bL₁ bL₂ : ℕ → ℤ} (k : ℤ) (φ : TFOFormula P ar)
      (h : ∀ z ∈ freeBVarsFormula φ, z ∈ b₁ → z ∈ b₂ ∧ bL₁ z = bL₂ z + k) :
      IsBoundStratifiedAt memPred hmem b₂ bL₂ φ →
        IsBoundStratifiedAt memPred hmem b₁ bL₁ φ := by
    cases φ with
    | pred p args =>
      rintro ⟨hp, l, h0, h1⟩
      refine ⟨hp, l + k, ?_, ?_⟩
      · exact isBoundStratifiedTermAt_shift k _ l
          (fun z hz ↦ h z (mem_finUnion_iff.mpr ⟨_, hz⟩)) h0
      · have hk : (l + 1) + k = (l + k) + 1 := by omega
        exact hk ▸ isBoundStratifiedTermAt_shift k _ (l + 1)
          (fun z hz ↦ h z (mem_finUnion_iff.mpr ⟨_, hz⟩)) h1
    | eq t₁ t₂ =>
      rintro ⟨l, h1, h2⟩
      exact ⟨l + k,
        isBoundStratifiedTermAt_shift k t₁ l (fun z hz ↦ h z (Finset.mem_union_left _ hz)) h1,
        isBoundStratifiedTermAt_shift k t₂ l (fun z hz ↦ h z (Finset.mem_union_right _ hz)) h2⟩
    | neg ψ => exact isBoundStratifiedAt_shift k ψ h
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact fun ⟨h₁, h₂⟩ ↦
        ⟨isBoundStratifiedAt_shift k ψ₁ (fun z hz ↦ h z (Finset.mem_union_left _ hz)) h₁,
         isBoundStratifiedAt_shift k ψ₂ (fun z hz ↦ h z (Finset.mem_union_right _ hz)) h₂⟩
    | all x ψ | ex x ψ =>
      rintro ⟨l, hψ⟩
      refine ⟨l + k, isBoundStratifiedAt_shift k ψ (fun z hz hz1 ↦ ?_) hψ⟩
      by_cases hzx : z = x
      · subst hzx; simp
      · simp only [Finset.mem_insert, hzx, false_or] at hz1 ⊢
        rcases h z (Finset.mem_erase.mpr ⟨hzx, hz⟩) hz1 with ⟨hz2, hlk⟩
        exact ⟨hz2, by simp [Function.update, hzx, hlk]⟩
end

/-- On locally closed terms, `IsBoundStratifiedTermAt` is equivalent to `IsNonUnstratTerm`. -/
theorem isBoundStratifiedTermAt_iff_isNonUnstratTerm {memPred : P} {hmem : ar memPred = 2}
    {bound : Finset ℕ} {bL : ℕ → ℤ} {t : TFOTerm P ar} (ht : LocallyClosedTerm t) (l : ℤ) :
    IsBoundStratifiedTermAt memPred hmem bound bL t l ↔ IsNonUnstratTerm memPred hmem t := by
  constructor
  · intro h
    rw [isNonUnstratTerm_iff]
    have hres := isBoundStratifiedTermAt_shift (b₁ := ∅) (bL₁ := fun _ ↦ 0) (-l) t l
      (fun _ _ hx ↦ False.elim (Finset.notMem_empty _ hx)) h
    rwa [show l + -l = 0 by omega] at hres
  · intro h
    rw [isNonUnstratTerm_iff] at h
    rw [locallyClosedTerm_def] at ht
    have hres := isBoundStratifiedTermAt_shift (b₁ := bound) (bL₁ := bL) l t 0
      (fun z hz ↦ False.elim (Finset.notMem_empty z (ht ▸ hz))) h
    rwa [show (0 : ℤ) + l = l by omega] at hres

/-- Extracting `IsStratTfoBody` from bound stratification of a `.tfo` subterm at arbitrary
level `l`. -/
theorem isStratTfoBody_of_bound {memPred : P} {hmem : ar memPred = 2}
    {bound : Finset ℕ} {bL : ℕ → ℤ} {y : ℕ} {l : ℤ} {ψ : TFOFormula P ar}
    (h : IsBoundStratifiedAt memPred hmem (insert y bound) (Function.update bL y (l - 1)) ψ) :
    IsStratTfoBody memPred hmem y ψ :=
  isBoundStratifiedAt_shift (-l) ψ (fun z _ hz ↦ by
    rcases Finset.mem_singleton.mp hz with rfl
    exact ⟨Finset.mem_insert_self _ _, by simp [Function.update]; omega⟩) h

mutual
  /-- Full Quine stratification (`IsStratifiedTermAt`) implies bound-only stratification. -/
  theorem isBoundStratifiedTermAt_of_isStratifiedTermAt {memPred : P}
      {hmem : ar memPred = 2} {bL pL : ℕ → ℤ} (bound : Finset ℕ) (t : TFOTerm P ar) (l : ℤ)
      (h : IsStratifiedTermAt memPred hmem bL pL t l) :
      IsBoundStratifiedTermAt memPred hmem bound bL t l := by
    cases t with
    | bvar _ => exact fun _ ↦ h
    | param _ => trivial
    | tfo x ψ => exact isBoundStratifiedAt_of_isStratifiedAt (insert x bound) ψ h

  /-- Full Quine stratification (`IsStratifiedAt`) implies bound-only stratification. -/
  theorem isBoundStratifiedAt_of_isStratifiedAt {memPred : P}
      {hmem : ar memPred = 2} {bL pL : ℕ → ℤ} (bound : Finset ℕ) (φ : TFOFormula P ar)
      (h : IsStratifiedAt memPred hmem bL pL φ) :
      IsBoundStratifiedAt memPred hmem bound bL φ := by
    cases φ with
    | pred p args =>
      rcases h with ⟨hp, l, h0, h1⟩
      exact ⟨hp, l, isBoundStratifiedTermAt_of_isStratifiedTermAt bound _ l h0,
        isBoundStratifiedTermAt_of_isStratifiedTermAt bound _ (l + 1) h1⟩
    | eq t₁ t₂ =>
      rcases h with ⟨l, h1, h2⟩
      exact ⟨l, isBoundStratifiedTermAt_of_isStratifiedTermAt bound t₁ l h1,
        isBoundStratifiedTermAt_of_isStratifiedTermAt bound t₂ l h2⟩
    | neg ψ => exact isBoundStratifiedAt_of_isStratifiedAt bound ψ h
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact ⟨isBoundStratifiedAt_of_isStratifiedAt bound ψ₁ h.1,
        isBoundStratifiedAt_of_isStratifiedAt bound ψ₂ h.2⟩
    | all x ψ | ex x ψ =>
      rcases h with ⟨l, hψ⟩
      exact ⟨l, isBoundStratifiedAt_of_isStratifiedAt (insert x bound) ψ hψ⟩
end

/-- Every closed stratified set-abstract `{x : φ}` satisfies `IsStratTfoBody`. -/
theorem isStratTfoBody_of_isStratified {memPred : P} {hmem : ar memPred = 2}
    {x : ℕ} {φ : TFOFormula P ar} (_ht : LocallyClosedTerm (.tfo x φ))
    (hs : IsStratified memPred hmem φ) : IsStratTfoBody memPred hmem x φ := by
  rcases hs with ⟨bL, pL, hφ⟩
  exact isBoundStratifiedAt_shift (-1 - bL x) φ (fun z _ hzx ↦ by
    rcases Finset.mem_singleton.mp hzx with rfl
    exact ⟨Finset.mem_singleton_self _, by omega⟩)
    (isBoundStratifiedAt_of_isStratifiedAt {x} φ hφ)

/-! ### Instantiation Preservation and `freeBVars` Lemmas -/

private theorem pred_mem_freeBVarsFormula_iff {memPred : P} (hmem : ar memPred = 2)
    (args : Fin (ar memPred) → TFOTerm P ar) (x : ℕ) :
    x ∈ freeBVarsFormula (.pred memPred args) ↔
      x ∈ freeBVarsTerm (args (Fin.cast hmem.symm 0)) ∨
        x ∈ freeBVarsTerm (args (Fin.cast hmem.symm 1)) := by
  simp only [freeBVarsFormula, mem_finUnion_iff]
  constructor
  · rintro ⟨i, hi⟩
    have hfin : (Fin.cast hmem i).val = 0 ∨ (Fin.cast hmem i).val = 1 := by omega
    rcases hfin with h0 | h1
    · have hieq : i = Fin.cast hmem.symm 0 := by ext; exact h0
      exact Or.inl (hieq ▸ hi)
    · have hieq : i = Fin.cast hmem.symm 1 := by ext; exact h1
      exact Or.inr (hieq ▸ hi)
  · rintro (h0 | h1)
    · exact ⟨_, h0⟩
    · exact ⟨_, h1⟩

mutual
  /-- Characterization of `IsBoundStratifiedTermAt` under instantiating a non-`bound` variable
  with a locally closed term `t`. -/
  theorem isBoundStratifiedTermAt_instBVar {memPred : P} {hmem : ar memPred = 2}
      {bound : Finset ℕ} {bL : ℕ → ℤ} {x : ℕ} (hx : x ∉ bound)
      {t : TFOTerm P ar} (ht : LocallyClosedTerm t) (s : TFOTerm P ar) (l : ℤ) :
      IsBoundStratifiedTermAt memPred hmem bound bL (instBVarTerm x t s) l ↔
        IsBoundStratifiedTermAt memPred hmem bound bL s l ∧
          (x ∈ freeBVarsTerm s → IsNonUnstratTerm memPred hmem t) := by
    cases s with
    | bvar z =>
      by_cases hzx : z = x
      · subst hzx
        simp only [instBVarTerm, ↓reduceIte, freeBVarsTerm, Finset.mem_singleton, true_implies,
          isBoundStratifiedTermAt_iff_isNonUnstratTerm ht l]
        simp [isBoundStratifiedTermAt_bvar, hx]
      · simp [instBVarTerm, hzx, freeBVarsTerm, Ne.symm hzx]
    | param _ => simp [instBVarTerm, freeBVarsTerm, IsBoundStratifiedTermAt]
    | tfo w ψ =>
      by_cases hwx : w = x
      · subst hwx; simp [instBVarTerm, freeBVarsTerm]
      · have hxw' : x ∉ insert w bound := by simp [hx, Ne.symm hwx]
        simp only [instBVarTerm, hwx, ↓reduceIte, IsBoundStratifiedTermAt, freeBVarsTerm,
          Finset.mem_erase, ne_eq, Ne.symm hwx, not_false_eq_true, true_and]
        exact isBoundStratifiedAt_instBVar hxw' ht ψ

  /-- Characterization of `IsBoundStratifiedAt` under instantiating a non-`bound` variable with a
  locally closed term `t`. -/
  theorem isBoundStratifiedAt_instBVar {memPred : P} {hmem : ar memPred = 2}
      {bound : Finset ℕ} {bL : ℕ → ℤ} {x : ℕ} (hx : x ∉ bound)
      {t : TFOTerm P ar} (ht : LocallyClosedTerm t) (φ : TFOFormula P ar) :
      IsBoundStratifiedAt memPred hmem bound bL (instBVarFormula x t φ) ↔
        IsBoundStratifiedAt memPred hmem bound bL φ ∧
          (x ∈ freeBVarsFormula φ → IsNonUnstratTerm memPred hmem t) := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, IsBoundStratifiedAt]
      by_cases hp : p = memPred
      · subst hp
        constructor
        · rintro ⟨_, l, h0, h1⟩
          rw [isBoundStratifiedTermAt_instBVar hx ht] at h0 h1
          exact ⟨⟨rfl, l, h0.1, h1.1⟩, fun hm ↦ by
            rcases (pred_mem_freeBVarsFormula_iff hmem args x).mp hm with hmem0 | hmem1
            · exact h0.2 hmem0
            · exact h1.2 hmem1⟩
        · rintro ⟨⟨_, l, h0, h1⟩, hu⟩
          refine ⟨rfl, l, ?_, ?_⟩
          · rw [isBoundStratifiedTermAt_instBVar hx ht]
            exact ⟨h0,
              fun hmem0 ↦ hu ((pred_mem_freeBVarsFormula_iff hmem args x).mpr (Or.inl hmem0))⟩
          · rw [isBoundStratifiedTermAt_instBVar hx ht]
            exact ⟨h1,
              fun hmem1 ↦ hu ((pred_mem_freeBVarsFormula_iff hmem args x).mpr (Or.inr hmem1))⟩
      · simp [hp]
    | eq s₁ s₂ =>
      simp only [instBVarFormula, IsBoundStratifiedAt, freeBVarsFormula, Finset.mem_union]
      constructor
      · rintro ⟨l, h1, h2⟩
        rw [isBoundStratifiedTermAt_instBVar hx ht] at h1 h2
        exact ⟨⟨l, h1.1, h2.1⟩, (Or.elim · h1.2 h2.2)⟩
      · rintro ⟨⟨l, h1, h2⟩, hu⟩
        exact ⟨l, (isBoundStratifiedTermAt_instBVar hx ht s₁ l).mpr ⟨h1, fun h ↦ hu (Or.inl h)⟩,
          (isBoundStratifiedTermAt_instBVar hx ht s₂ l).mpr ⟨h2, fun h ↦ hu (Or.inr h)⟩⟩
    | neg ψ => exact isBoundStratifiedAt_instBVar hx ht ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [instBVarFormula, IsBoundStratifiedAt, freeBVarsFormula, Finset.mem_union]
      rw [isBoundStratifiedAt_instBVar hx ht ψ₁, isBoundStratifiedAt_instBVar hx ht ψ₂]
      tauto
    | all w ψ =>
      by_cases hwx : w = x
      · subst hwx; simp [instBVarFormula, freeBVarsFormula]
      · have hxw' : x ∉ insert w bound := by simp [hx, Ne.symm hwx]
        simp only [instBVarFormula, hwx, ↓reduceIte, IsBoundStratifiedAt, freeBVarsFormula,
          Finset.mem_erase, ne_eq, Ne.symm hwx, not_false_eq_true, true_and]
        constructor
        · rintro ⟨l, hl⟩
          rw [isBoundStratifiedAt_instBVar hxw' ht ψ] at hl
          exact ⟨⟨l, hl.1⟩, hl.2⟩
        · rintro ⟨⟨l, hl⟩, hu⟩
          exact ⟨l, (isBoundStratifiedAt_instBVar hxw' ht ψ).mpr ⟨hl, hu⟩⟩
    | ex w ψ =>
      by_cases hwx : w = x
      · subst hwx; simp [instBVarFormula, freeBVarsFormula]
      · have hxw' : x ∉ insert w bound := by simp [hx, Ne.symm hwx]
        simp only [instBVarFormula, hwx, ↓reduceIte, IsBoundStratifiedAt, freeBVarsFormula,
          Finset.mem_erase, ne_eq, Ne.symm hwx, not_false_eq_true, true_and]
        constructor
        · rintro ⟨l, hl⟩
          rw [isBoundStratifiedAt_instBVar hxw' ht ψ] at hl
          exact ⟨⟨l, hl.1⟩, hl.2⟩
        · rintro ⟨⟨l, hl⟩, hu⟩
          exact ⟨l, (isBoundStratifiedAt_instBVar hxw' ht ψ).mpr ⟨hl, hu⟩⟩
end

mutual
  /-- Renaming a non-`bound` variable `y` to a fresh bound variable `x` preserves
  `IsBoundStratifiedTermAt`. -/
  theorem isBoundStratifiedTermAt_instBVar_fresh_bvar {memPred : P}
      {hmem : ar memPred = 2} {bound : Finset ℕ} {bL : ℕ → ℤ} {x y : ℕ}
      (hx : x ∉ bound) (hy : y ∉ bound) (s : TFOTerm P ar) (hxf : x ∉ nfAllBVarsTerm s)
      (l : ℤ) :
      IsBoundStratifiedTermAt memPred hmem bound bL (instBVarTerm y (.bvar x) s) l ↔
        IsBoundStratifiedTermAt memPred hmem bound bL s l := by
    cases s with
    | bvar z =>
      by_cases hzy : z = y
      · subst hzy; simp [instBVarTerm, isBoundStratifiedTermAt_bvar, hx, hy]
      · simp [instBVarTerm, hzy]
    | param _ => rfl
    | tfo w ψ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hxf
      by_cases hwy : w = y
      · subst hwy; simp [instBVarTerm]
      · simp only [instBVarTerm, hwy, ↓reduceIte, IsBoundStratifiedTermAt]
        exact isBoundStratifiedAt_instBVar_fresh_bvar
          (by simp [hx, hxf.1]) (by simp [hy, Ne.symm hwy]) ψ hxf.2

  /-- Renaming a non-`bound` variable `y` to a fresh bound variable `x` preserves
  `IsBoundStratifiedAt`. -/
  theorem isBoundStratifiedAt_instBVar_fresh_bvar {memPred : P}
      {hmem : ar memPred = 2} {bound : Finset ℕ} {bL : ℕ → ℤ} {x y : ℕ}
      (hx : x ∉ bound) (hy : y ∉ bound) (φ : TFOFormula P ar) (hxf : x ∉ nfAllBVarsFormula φ) :
      IsBoundStratifiedAt memPred hmem bound bL (instBVarFormula y (.bvar x) φ) ↔
        IsBoundStratifiedAt memPred hmem bound bL φ := by
    cases φ with
    | pred p args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hxf
      simp only [instBVarFormula, IsBoundStratifiedAt]
      exact exists_congr fun _ ↦ exists_congr fun l ↦ and_congr
        (isBoundStratifiedTermAt_instBVar_fresh_bvar hx hy _ (hxf _) l)
        (isBoundStratifiedTermAt_instBVar_fresh_bvar hx hy _ (hxf _) (l + 1))
    | eq s₁ s₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hxf
      simp only [instBVarFormula, IsBoundStratifiedAt]
      exact exists_congr fun l ↦ and_congr
        (isBoundStratifiedTermAt_instBVar_fresh_bvar hx hy s₁ hxf.1 l)
        (isBoundStratifiedTermAt_instBVar_fresh_bvar hx hy s₂ hxf.2 l)
    | neg ψ => exact isBoundStratifiedAt_instBVar_fresh_bvar hx hy ψ hxf
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hxf
      simp only [instBVarFormula, IsBoundStratifiedAt,
        isBoundStratifiedAt_instBVar_fresh_bvar hx hy ψ₁ hxf.1,
        isBoundStratifiedAt_instBVar_fresh_bvar hx hy ψ₂ hxf.2]
    | all w ψ | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hxf
      by_cases hwy : w = y
      · subst hwy; simp [instBVarFormula]
      · simp only [instBVarFormula, hwy, ↓reduceIte, IsBoundStratifiedAt]
        exact exists_congr fun l ↦ isBoundStratifiedAt_instBVar_fresh_bvar
          (by simp [hx, hxf.1]) (by simp [hy, Ne.symm hwy]) ψ hxf.2
end

private theorem finset_erase_comm_loc (S : Finset ℕ) (a b : ℕ) :
    (S.erase a).erase b = (S.erase b).erase a := by
  ext z; simp only [Finset.mem_erase]; tauto

private theorem finset_erase_union_loc (S₁ S₂ : Finset ℕ) (a : ℕ) :
    (S₁ ∪ S₂).erase a = S₁.erase a ∪ S₂.erase a := by
  ext z; simp only [Finset.mem_erase, Finset.mem_union]; tauto

mutual
  /-- Free bound variables of a term after instantiating `x` with a locally closed term `t`. -/
  theorem freeBVarsTerm_instBVarTerm_lc (x : ℕ) {t : TFOTerm P ar}
      (ht : LocallyClosedTerm t) (s : TFOTerm P ar) :
      freeBVarsTerm (instBVarTerm x t s) = (freeBVarsTerm s).erase x := by
    rw [locallyClosedTerm_def] at ht
    cases s with
    | bvar z =>
      by_cases hzx : z = x
      · subst hzx; simp [instBVarTerm, freeBVarsTerm, ht]
      · simp [instBVarTerm, freeBVarsTerm, hzx, Ne.symm hzx]
    | param _ => simp [instBVarTerm, freeBVarsTerm]
    | tfo w ψ =>
      by_cases hwx : w = x
      · subst hwx; simp [instBVarTerm, freeBVarsTerm]
      · simp [instBVarTerm, hwx, freeBVarsTerm, freeBVarsFormula_instBVarFormula_lc x ht ψ,
          finset_erase_comm_loc]

  /-- Free bound variables of a formula after instantiating `x` with a locally closed term `t`. -/
  theorem freeBVarsFormula_instBVarFormula_lc (x : ℕ) {t : TFOTerm P ar}
      (ht : LocallyClosedTerm t) (φ : TFOFormula P ar) :
      freeBVarsFormula (instBVarFormula x t φ) = (freeBVarsFormula φ).erase x := by
    cases φ with
    | pred _ args =>
      ext z
      simp only [instBVarFormula, freeBVarsFormula, mem_finUnion_iff, Finset.mem_erase,
        freeBVarsTerm_instBVarTerm_lc x ht]
      exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨h1, i, h2⟩, fun ⟨h1, i, h2⟩ ↦ ⟨i, h1, h2⟩⟩
    | eq s₁ s₂ =>
      simp [instBVarFormula, freeBVarsFormula, finset_erase_union_loc,
        freeBVarsTerm_instBVarTerm_lc x ht]
    | neg ψ =>
      simp [instBVarFormula, freeBVarsFormula, freeBVarsFormula_instBVarFormula_lc x ht ψ]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp [instBVarFormula, freeBVarsFormula, finset_erase_union_loc,
        freeBVarsFormula_instBVarFormula_lc x ht ψ₁,
        freeBVarsFormula_instBVarFormula_lc x ht ψ₂]
    | all w ψ | ex w ψ =>
      by_cases hwx : w = x
      · subst hwx; simp [instBVarFormula, freeBVarsFormula]
      · simp [instBVarFormula, hwx, freeBVarsFormula,
          freeBVarsFormula_instBVarFormula_lc x ht ψ, finset_erase_comm_loc]
end

mutual
  /-- Membership characterization for `freeBVarsTerm` after renaming `y` to fresh `.bvar x'`. -/
  theorem freeBVarsTerm_instBVar_fresh_bvar {x' y : ℕ} (s : TFOTerm P ar)
      (hx : x' ∉ nfAllBVarsTerm s) (z : ℕ) :
      z ∈ freeBVarsTerm (instBVarTerm y (.bvar x') s) ↔
        (z ≠ y ∧ z ∈ freeBVarsTerm s) ∨ (z = x' ∧ y ∈ freeBVarsTerm s) := by
    cases s with
    | bvar v =>
      simp only [nfAllBVarsTerm, Finset.mem_singleton] at hx
      by_cases hvy : v = y
      · subst hvy; simp [instBVarTerm, freeBVarsTerm]
      · simp only [instBVarTerm, hvy, ↓reduceIte, freeBVarsTerm, Finset.mem_singleton]
        constructor
        · rintro rfl; exact Or.inl ⟨hvy, rfl⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact h
          · exact absurd h.symm hvy
    | param _ => simp [instBVarTerm, freeBVarsTerm]
    | tfo w ψ =>
      simp only [nfAllBVarsTerm, Finset.mem_insert, not_or] at hx
      by_cases hwy : w = y
      · subst hwy; simp [instBVarTerm, freeBVarsTerm]
      · simp only [instBVarTerm, hwy, ↓reduceIte, freeBVarsTerm, Finset.mem_erase, ne_eq,
          freeBVarsFormula_instBVar_fresh_bvar ψ hx.2]
        constructor
        · rintro ⟨hzw, (⟨hzy, hmem⟩ | ⟨rfl, hy⟩)⟩
          · exact Or.inl ⟨hzy, hzw, hmem⟩
          · exact Or.inr ⟨rfl, Ne.symm hwy, hy⟩
        · rintro (⟨hzy, hzw, hmem⟩ | ⟨rfl, _, hy⟩)
          · exact ⟨hzw, Or.inl ⟨hzy, hmem⟩⟩
          · exact ⟨hx.1, Or.inr ⟨rfl, hy⟩⟩

  /-- Membership characterization for `freeBVarsFormula` after renaming `y` to fresh `.bvar x'`. -/
  theorem freeBVarsFormula_instBVar_fresh_bvar {x' y : ℕ} (φ : TFOFormula P ar)
      (hx : x' ∉ nfAllBVarsFormula φ) (z : ℕ) :
      z ∈ freeBVarsFormula (instBVarFormula y (.bvar x') φ) ↔
        (z ≠ y ∧ z ∈ freeBVarsFormula φ) ∨ (z = x' ∧ y ∈ freeBVarsFormula φ) := by
    cases φ with
    | pred _ args =>
      simp only [nfAllBVarsFormula, mem_finUnion_iff, not_exists] at hx
      simp only [instBVarFormula, freeBVarsFormula, mem_finUnion_iff]
      constructor
      · rintro ⟨i, hi⟩
        rw [freeBVarsTerm_instBVar_fresh_bvar (args i) (hx i) z] at hi
        rcases hi with ⟨hzy, hi⟩ | ⟨rfl, hi⟩
        · exact Or.inl ⟨hzy, i, hi⟩
        · exact Or.inr ⟨rfl, i, hi⟩
      · rintro (⟨hzy, i, hi⟩ | ⟨hzx, i, hi⟩)
        · exact ⟨i, (freeBVarsTerm_instBVar_fresh_bvar (args i) (hx i) z).mpr (Or.inl ⟨hzy, hi⟩)⟩
        · exact ⟨i, (freeBVarsTerm_instBVar_fresh_bvar (args i) (hx i) z).mpr (Or.inr ⟨hzx, hi⟩)⟩
    | eq s₁ s₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hx
      simp only [instBVarFormula, freeBVarsFormula, Finset.mem_union,
        freeBVarsTerm_instBVar_fresh_bvar s₁ hx.1, freeBVarsTerm_instBVar_fresh_bvar s₂ hx.2]
      tauto
    | neg ψ => exact freeBVarsFormula_instBVar_fresh_bvar ψ hx z
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp only [nfAllBVarsFormula, Finset.mem_union, not_or] at hx
      simp only [instBVarFormula, freeBVarsFormula, Finset.mem_union,
        freeBVarsFormula_instBVar_fresh_bvar ψ₁ hx.1,
        freeBVarsFormula_instBVar_fresh_bvar ψ₂ hx.2]
      tauto
    | all w ψ | ex w ψ =>
      simp only [nfAllBVarsFormula, Finset.mem_insert, not_or] at hx
      by_cases hwy : w = y
      · subst hwy; simp [instBVarFormula, freeBVarsFormula]
      · simp only [instBVarFormula, hwy, ↓reduceIte, freeBVarsFormula, Finset.mem_erase, ne_eq,
          freeBVarsFormula_instBVar_fresh_bvar ψ hx.2]
        constructor
        · rintro ⟨hzw, (⟨hzy, hmem⟩ | ⟨rfl, hy⟩)⟩
          · exact Or.inl ⟨hzy, hzw, hmem⟩
          · exact Or.inr ⟨rfl, Ne.symm hwy, hy⟩
        · rintro (⟨hzy, hzw, hmem⟩ | ⟨rfl, _, hy⟩)
          · exact ⟨hzw, Or.inl ⟨hzy, hmem⟩⟩
          · exact ⟨hx.1, Or.inr ⟨rfl, hy⟩⟩
end

end NFTBoundStratification

end Papers.arxiv_2412_01414
