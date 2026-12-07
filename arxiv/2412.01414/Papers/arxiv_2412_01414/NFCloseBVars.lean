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

public import Papers.arxiv_2412_01414.NFCutStratified

/-!
# Local-Closure Normalization for `GSNF` Derivations

Defines `LocallyClosedMultiset`, `LocallyClosedSequent`, and `AllLocallyClosedDeriv`, and
proves height-preserving elimination of stray free bound variables inside cut/weakening/`(3LL)`
subderivations of `GSNF` and `GSNFCF` when the conclusion sequent is locally closed
(`gsnf_normalize_lc`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFCloseBVars

variable {P : Type u} {ar : P → ℕ}

/-- Transport a `TFODeriv` across a sequent equality. -/
@[expose]
def castSeqCB {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : TFODeriv spec s₂ :=
  h ▸ d

@[simp]
theorem height_castSeqCB {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : (castSeqCB d h).height = d.height := by
  subst h; rfl

/-! ### Locally Closed Multisets, Sequents, and Derivations -/

/-- Every formula in the multiset `M` is locally closed (`freeBVarsFormula φ = ∅`). -/
@[expose]
def LocallyClosedMultiset (M : Multiset (TFOFormula P ar)) : Prop :=
  ∀ φ ∈ M, LocallyClosedFormula φ

/-- Both antecedent and succedent of `s` consist exclusively of locally closed formulas. -/
@[expose]
def LocallyClosedSequent (s : Sequent P ar) : Prop :=
  LocallyClosedMultiset s.ant ∧ LocallyClosedMultiset s.suc

theorem locallyClosedMultiset_zero :
    LocallyClosedMultiset (0 : Multiset (TFOFormula P ar)) := by
  intro _ h; simp at h

theorem locallyClosedMultiset_cons {φ : TFOFormula P ar} {M : Multiset (TFOFormula P ar)} :
    LocallyClosedMultiset (φ ::ₘ M) ↔ LocallyClosedFormula φ ∧ LocallyClosedMultiset M := by
  simp only [LocallyClosedMultiset, Multiset.mem_cons]
  exact ⟨fun h ↦ ⟨h φ (Or.inl rfl), fun ψ hψ ↦ h ψ (Or.inr hψ)⟩,
    fun ⟨hφ, hM⟩ ψ hψ ↦ hψ.elim (fun heq ↦ heq ▸ hφ) (hM ψ)⟩

theorem locallyClosedMultiset_add {M₁ M₂ : Multiset (TFOFormula P ar)} :
    LocallyClosedMultiset (M₁ + M₂) ↔ LocallyClosedMultiset M₁ ∧ LocallyClosedMultiset M₂ := by
  simp only [LocallyClosedMultiset, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun φ hφ ↦ h φ (Or.inl hφ), fun φ hφ ↦ h φ (Or.inr hφ)⟩,
    fun ⟨h₁, h₂⟩ φ hφ ↦ hφ.elim (h₁ φ) (h₂ φ)⟩

theorem locallyClosedMultiset_of_le {M₁ M₂ : Multiset (TFOFormula P ar)} (hle : M₁ ≤ M₂)
    (h : LocallyClosedMultiset M₂) : LocallyClosedMultiset M₁ :=
  fun φ hφ ↦ h φ (Multiset.mem_of_le hle hφ)

theorem locallyClosedMultiset_nfEraseAll {φ : TFOFormula P ar}
    {M : Multiset (TFOFormula P ar)} (h : LocallyClosedMultiset M) :
    LocallyClosedMultiset (nfEraseAll φ M) :=
  locallyClosedMultiset_of_le (nfEraseAll_le φ M) h

theorem locallyClosedMultiset_permParam (σ : Equiv.Perm ℕ) {M : Multiset (TFOFormula P ar)}
    (h : LocallyClosedMultiset M) : LocallyClosedMultiset (permParamMultiset σ M) := by
  intro φ hφ
  rcases Multiset.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
  rw [locallyClosedFormula_def, freeBVarsFormula_permParamFormula]
  exact h ψ hψ

theorem locallyClosedSequent_permParam (σ : Equiv.Perm ℕ) {s : Sequent P ar}
    (h : LocallyClosedSequent s) : LocallyClosedSequent (permParamSequent σ s) :=
  ⟨locallyClosedMultiset_permParam σ h.1, locallyClosedMultiset_permParam σ h.2⟩

theorem locallyClosedMultiset_substParam (b₁ b₂ : ℕ) {M : Multiset (TFOFormula P ar)}
    (h : LocallyClosedMultiset M) : LocallyClosedMultiset (substParamMultiset b₁ b₂ M) := by
  intro φ hφ
  rcases Multiset.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
  rw [locallyClosedFormula_def, freeBVarsFormula_substParamFormula]
  exact h ψ hψ

theorem locallyClosedSequent_substParam (b₁ b₂ : ℕ) {s : Sequent P ar}
    (h : LocallyClosedSequent s) : LocallyClosedSequent (substParamSequent b₁ b₂ s) :=
  ⟨locallyClosedMultiset_substParam b₁ b₂ h.1, locallyClosedMultiset_substParam b₁ b₂ h.2⟩

/-- Conclusion sequent extracted from a derivation tree's type. -/
abbrev derivSequent {spec : CalcSpec P ar} {s : Sequent P ar}
    (_ : TFODeriv spec s) : Sequent P ar := s

/-- Subderivation local-closure predicate for `AllLocallyClosedDeriv`. -/
@[expose]
def AllLocallyClosedChildren {spec : CalcSpec P ar} :
    {s : Sequent P ar} → TFODeriv spec s → Prop
  | _, .ax _ _ _ | _, .extraAx _ => True
  | _, .cut _ d₁ d₂ =>
      (LocallyClosedSequent (derivSequent d₁) ∧ AllLocallyClosedChildren d₁) ∧
      (LocallyClosedSequent (derivSequent d₂) ∧ AllLocallyClosedChildren d₂)
  | _, .weakL _ d | _, .weakR _ d | _, .contrL _ d | _, .contrR _ d
  | _, .negL d | _, .negR d | _, .andL d | _, .orR d | _, .impR d
  | _, .allL _ _ _ _ _ d | _, .exR _ _ _ _ _ d
  | _, .allLF _ _ _ _ _ d | _, .exRF _ _ _ _ _ d
  | _, .allR _ _ _ _ d | _, .exL _ _ _ _ d
  | _, .allRF _ _ _ _ d | _, .exLF _ _ _ _ d
  | _, .strict _ _ _ _ d | _, .ref _ _ _ d | _, .refPrime _ _ d | _, .refN _ _ _ d
  | _, .oneLL _ _ _ _ _ _ _ d | _, .av _ _ _ _ _ _ d | _, .witnessParam _ _ _ _ _ d
  | _, .tennantFreeE2 _ _ _ _ d | _, .tennantFreeL2 _ _ _ _ d
  | _, .nfAbsL _ _ _ _ _ _ d | _, .nfAbsR _ _ _ _ _ _ d =>
      LocallyClosedSequent (derivSequent d) ∧ AllLocallyClosedChildren d
  | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂ | _, .iffL d₁ d₂ | _, .iffR d₁ d₂
  | _, .twoLL _ _ _ _ _ _ _ d₁ d₂ | _, .twoLLRestricted _ _ _ _ _ _ _ d₁ d₂
  | _, .ext _ _ _ _ _ _ d₁ d₂
  | _, .extAV _ _ _ _ _ _ _ _ _ _ d₁ d₂ | _, .tennantFreeE3 _ _ _ _ _ d₁ d₂
  | _, .tennantFreeL3 _ _ _ _ _ d₁ d₂ | _, .tennantClassR _ _ _ _ _ _ d₁ d₂
  | _, .tennantClassL1 _ _ _ _ _ d₁ d₂ | _, .tennantClassL2 _ _ _ _ _ d₁ d₂
  | _, .quineEqR _ _ _ _ _ _ _ _ d₁ d₂ | _, .quineEqL _ _ _ _ _ _ _ d₁ d₂
  | _, .nfTennantR _ _ _ _ _ _ _ _ _ d₁ d₂ | _, .nfTennantL1 _ _ _ _ _ _ _ _ d₁ d₂
  | _, .nfTennantL2 _ _ _ _ _ _ _ _ d₁ d₂ | _, .twoLLPrime _ _ _ _ _ _ _ _ d₁ d₂
  | _, .twoLLDoublePrime _ _ _ _ _ _ _ _ d₁ d₂ | _, .trRule _ _ _ _ _ d₁ d₂
  | _, .eRule _ _ _ _ _ d₁ d₂ =>
      (LocallyClosedSequent (derivSequent d₁) ∧ AllLocallyClosedChildren d₁) ∧
      (LocallyClosedSequent (derivSequent d₂) ∧ AllLocallyClosedChildren d₂)
  | _, .tennantFreeR _ _ _ _ _ _ d₁ d₂ d₃ | _, .tennantFreeE1 _ _ _ _ _ d₁ d₂ d₃
  | _, .tennantFreeL1 _ _ _ _ _ d₁ d₂ d₃ | _, .threeLL _ _ _ _ _ _ _ d₁ d₂ d₃
  | _, .threeLLPrime _ _ _ _ _ _ _ d₁ d₂ d₃
  | _, .threeLLPrimeRestricted _ _ _ _ _ _ _ _ d₁ d₂ d₃ =>
      (LocallyClosedSequent (derivSequent d₁) ∧ AllLocallyClosedChildren d₁) ∧
      (LocallyClosedSequent (derivSequent d₂) ∧ AllLocallyClosedChildren d₂) ∧
      (LocallyClosedSequent (derivSequent d₃) ∧ AllLocallyClosedChildren d₃)

/-- Every sequent occurring anywhere in the derivation tree `d` is locally closed. -/
abbrev AllLocallyClosedDeriv {spec : CalcSpec P ar} {s : Sequent P ar}
    (d : TFODeriv spec s) : Prop :=
  LocallyClosedSequent s ∧ AllLocallyClosedChildren d

theorem allLocallyClosedDeriv_conclusion {spec : CalcSpec P ar} {s : Sequent P ar}
    {d : TFODeriv spec s} (hd : AllLocallyClosedDeriv d) : LocallyClosedSequent s :=
  hd.1

theorem allLocallyClosedDeriv_castSeqCB {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) (hd : AllLocallyClosedDeriv d) :
    AllLocallyClosedDeriv (castSeqCB d h) := by
  subst h; exact hd

/-! ### Closing Stray Free Bound Variables Across Derivations -/

mutual
  /-- Replace each bound variable `x ∉ bound` in a term with fresh parameter `N + x`. -/
  @[expose]
  def closeBVarsTerm (N : ℕ) (bound : Finset ℕ) : TFOTerm P ar → TFOTerm P ar
    | .bvar x => if x ∈ bound then .bvar x else .param (N + x)
    | .param a => .param a
    | .tfo x φ => .tfo x (closeBVarsFormula N (insert x bound) φ)

  /-- Replace each bound variable `x ∉ bound` in a formula with fresh parameter `N + x`. -/
  @[expose]
  def closeBVarsFormula (N : ℕ) (bound : Finset ℕ) : TFOFormula P ar → TFOFormula P ar
    | .pred p args => .pred p fun i ↦ closeBVarsTerm N bound (args i)
    | .eq t₁ t₂ => .eq (closeBVarsTerm N bound t₁) (closeBVarsTerm N bound t₂)
    | .neg φ => .neg (closeBVarsFormula N bound φ)
    | .and φ ψ => .and (closeBVarsFormula N bound φ) (closeBVarsFormula N bound ψ)
    | .or φ ψ => .or (closeBVarsFormula N bound φ) (closeBVarsFormula N bound ψ)
    | .imp φ ψ => .imp (closeBVarsFormula N bound φ) (closeBVarsFormula N bound ψ)
    | .iff φ ψ => .iff (closeBVarsFormula N bound φ) (closeBVarsFormula N bound ψ)
    | .all x φ => .all x (closeBVarsFormula N (insert x bound) φ)
    | .ex x φ => .ex x (closeBVarsFormula N (insert x bound) φ)
end

/-- Close all stray free bound variables in every formula of a multiset using offset `N`. -/
@[expose]
def closeBVarsMultiset (N : ℕ) (M : Multiset (TFOFormula P ar)) :
    Multiset (TFOFormula P ar) :=
  M.map (closeBVarsFormula N ∅)

/-- Close all stray free bound variables in both sides of a sequent using offset `N`. -/
@[expose]
def closeBVarsSequent (N : ℕ) (s : Sequent P ar) : Sequent P ar :=
  ⟨closeBVarsMultiset N s.ant, closeBVarsMultiset N s.suc⟩

theorem closeBVarsSequent_mk (N : ℕ) (Γ Δ : Multiset (TFOFormula P ar)) :
    closeBVarsSequent N ⟨Γ, Δ⟩ = ⟨closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ := rfl

@[simp]
theorem closeBVarsMultiset_cons (N : ℕ) (φ : TFOFormula P ar)
    (M : Multiset (TFOFormula P ar)) :
    closeBVarsMultiset N (φ ::ₘ M) = closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N M :=
  Multiset.map_cons _ _ _

@[simp]
theorem closeBVarsMultiset_add (N : ℕ) (M₁ M₂ : Multiset (TFOFormula P ar)) :
    closeBVarsMultiset N (M₁ + M₂) = closeBVarsMultiset N M₁ + closeBVarsMultiset N M₂ :=
  Multiset.map_add _ _ _

mutual
  private theorem freeBVarsTerm_closeBVarsTerm_subset (N : ℕ) (bound : Finset ℕ)
      (t : TFOTerm P ar) :
      freeBVarsTerm (closeBVarsTerm N bound t) ⊆ bound := by
    match t with
    | .bvar x =>
      by_cases hx : x ∈ bound
      · simp [closeBVarsTerm, hx, freeBVarsTerm]
      · simp [closeBVarsTerm, hx, freeBVarsTerm]
    | .param _ => simp [closeBVarsTerm, freeBVarsTerm]
    | .tfo x φ =>
      intro y hy
      simp only [closeBVarsTerm, freeBVarsTerm, Finset.mem_erase] at hy
      have hsub := freeBVarsFormula_closeBVarsFormula_subset N (insert x bound) φ hy.2
      exact (Finset.mem_insert.mp hsub).resolve_left hy.1

  private theorem freeBVarsFormula_closeBVarsFormula_subset (N : ℕ) (bound : Finset ℕ)
      (φ : TFOFormula P ar) :
      freeBVarsFormula (closeBVarsFormula N bound φ) ⊆ bound := by
    match φ with
    | .pred p args =>
      intro y hy
      simp only [closeBVarsFormula, freeBVarsFormula, mem_finUnion_iff] at hy
      rcases hy with ⟨i, hi⟩
      exact freeBVarsTerm_closeBVarsTerm_subset N bound (args i) hi
    | .eq t₁ t₂ =>
      intro y hy
      simp only [closeBVarsFormula, freeBVarsFormula, Finset.mem_union] at hy
      rcases hy with h | h
      · exact freeBVarsTerm_closeBVarsTerm_subset N bound t₁ h
      · exact freeBVarsTerm_closeBVarsTerm_subset N bound t₂ h
    | .neg ψ =>
      exact freeBVarsFormula_closeBVarsFormula_subset N bound ψ
    | .and ψ₁ ψ₂ | .or ψ₁ ψ₂ | .imp ψ₁ ψ₂ | .iff ψ₁ ψ₂ =>
      intro y hy
      simp only [closeBVarsFormula, freeBVarsFormula, Finset.mem_union] at hy
      rcases hy with h | h
      · exact freeBVarsFormula_closeBVarsFormula_subset N bound ψ₁ h
      · exact freeBVarsFormula_closeBVarsFormula_subset N bound ψ₂ h
    | .all x ψ | .ex x ψ =>
      intro y hy
      simp only [closeBVarsFormula, freeBVarsFormula, Finset.mem_erase] at hy
      have hsub := freeBVarsFormula_closeBVarsFormula_subset N (insert x bound) ψ hy.2
      exact (Finset.mem_insert.mp hsub).resolve_left hy.1
end

private theorem locallyClosedFormula_closeBVarsFormula_empty (N : ℕ) (φ : TFOFormula P ar) :
    LocallyClosedFormula (closeBVarsFormula N ∅ φ) := by
  rw [locallyClosedFormula_def]
  exact Finset.subset_empty.mp (freeBVarsFormula_closeBVarsFormula_subset N ∅ φ)

private theorem locallyClosedMultiset_closeBVarsMultiset (N : ℕ) (M : Multiset (TFOFormula P ar)) :
    LocallyClosedMultiset (closeBVarsMultiset N M) := by
  intro φ hφ
  rcases Multiset.mem_map.mp hφ with ⟨ψ, _, rfl⟩
  exact locallyClosedFormula_closeBVarsFormula_empty N ψ

private theorem locallyClosedSequent_closeBVarsSequent (N : ℕ) (s : Sequent P ar) :
    LocallyClosedSequent (closeBVarsSequent N s) :=
  ⟨locallyClosedMultiset_closeBVarsMultiset N s.ant,
    locallyClosedMultiset_closeBVarsMultiset N s.suc⟩

mutual
  theorem closeBVarsTerm_eq_self {N : ℕ} {bound : Finset ℕ} {t : TFOTerm P ar}
      (ht : freeBVarsTerm t ⊆ bound) : closeBVarsTerm N bound t = t := by
    cases t with
    | bvar x =>
      have hx : x ∈ bound := ht (by simp [freeBVarsTerm])
      simp [closeBVarsTerm, hx]
    | param a => rfl
    | tfo x φ =>
      simp only [closeBVarsTerm, TFOTerm.tfo.injEq, true_and]
      apply closeBVarsFormula_eq_self
      intro y hy
      by_cases hyx : y = x
      · simp [hyx]
      · exact Finset.mem_insert_of_mem (ht (by simp [freeBVarsTerm, hyx, hy]))

  theorem closeBVarsFormula_eq_self {N : ℕ} {bound : Finset ℕ} {φ : TFOFormula P ar}
      (hφ : freeBVarsFormula φ ⊆ bound) : closeBVarsFormula N bound φ = φ := by
    cases φ with
    | pred p args =>
      simp only [closeBVarsFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact closeBVarsTerm_eq_self fun y hy ↦
        hφ (by simp only [freeBVarsFormula, mem_finUnion_iff]; exact ⟨i, hy⟩)
    | eq t₁ t₂ =>
      simp only [closeBVarsFormula, TFOFormula.eq.injEq]
      exact ⟨closeBVarsTerm_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy]),
        closeBVarsTerm_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy])⟩
    | neg ψ =>
      simp only [closeBVarsFormula, TFOFormula.neg.injEq]
      exact closeBVarsFormula_eq_self hφ
    | and ψ₁ ψ₂ =>
      simp only [closeBVarsFormula, TFOFormula.and.injEq]
      exact ⟨closeBVarsFormula_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy]),
        closeBVarsFormula_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy])⟩
    | or ψ₁ ψ₂ =>
      simp only [closeBVarsFormula, TFOFormula.or.injEq]
      exact ⟨closeBVarsFormula_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy]),
        closeBVarsFormula_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy])⟩
    | imp ψ₁ ψ₂ =>
      simp only [closeBVarsFormula, TFOFormula.imp.injEq]
      exact ⟨closeBVarsFormula_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy]),
        closeBVarsFormula_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy])⟩
    | iff ψ₁ ψ₂ =>
      simp only [closeBVarsFormula, TFOFormula.iff.injEq]
      exact ⟨closeBVarsFormula_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy]),
        closeBVarsFormula_eq_self fun y hy ↦ hφ (by simp [freeBVarsFormula, hy])⟩
    | all x ψ =>
      simp only [closeBVarsFormula, TFOFormula.all.injEq, true_and]
      apply closeBVarsFormula_eq_self
      intro y hy
      by_cases hyx : y = x
      · simp [hyx]
      · exact Finset.mem_insert_of_mem (hφ (by simp [freeBVarsFormula, hyx, hy]))
    | ex x ψ =>
      simp only [closeBVarsFormula, TFOFormula.ex.injEq, true_and]
      apply closeBVarsFormula_eq_self
      intro y hy
      by_cases hyx : y = x
      · simp [hyx]
      · exact Finset.mem_insert_of_mem (hφ (by simp [freeBVarsFormula, hyx, hy]))
end

theorem closeBVarsTerm_eq_self_of_lc (N : ℕ) (bound : Finset ℕ) {t : TFOTerm P ar}
    (ht : LocallyClosedTerm t) : closeBVarsTerm N bound t = t :=
  closeBVarsTerm_eq_self (by rw [ht]; exact Finset.empty_subset bound)

theorem closeBVarsMultiset_eq_self {N : ℕ} {M : Multiset (TFOFormula P ar)}
    (hM : LocallyClosedMultiset M) : closeBVarsMultiset N M = M := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | @cons φ M ih =>
    rcases locallyClosedMultiset_cons.mp hM with ⟨hφ, hM'⟩
    rw [closeBVarsMultiset_cons, closeBVarsFormula_eq_self (by rw [hφ]),
      ih hM']

theorem closeBVarsSequent_eq_self {N : ℕ} {s : Sequent P ar}
    (hs : LocallyClosedSequent s) : closeBVarsSequent N s = s := by
  rcases s with ⟨Γ, Δ⟩
  rw [closeBVarsSequent_mk, closeBVarsMultiset_eq_self hs.1, closeBVarsMultiset_eq_self hs.2]

mutual
  theorem closeBVarsTerm_instBVarTerm_lc (N : ℕ) (bound : Finset ℕ) (x : ℕ)
      {t : TFOTerm P ar} (ht : LocallyClosedTerm t) (s : TFOTerm P ar) :
      closeBVarsTerm N bound (instBVarTerm x t s) =
        instBVarTerm x t (closeBVarsTerm N (insert x bound) s) := by
    cases s with
    | bvar y =>
      by_cases hyx : y = x
      · subst hyx
        simp [instBVarTerm, closeBVarsTerm, closeBVarsTerm_eq_self_of_lc N bound ht]
      · by_cases hyb : y ∈ bound <;> simp [instBVarTerm, closeBVarsTerm, hyx, hyb]
    | param a => simp [instBVarTerm, closeBVarsTerm]
    | tfo w ψ =>
      by_cases hwx : w = x
      · subst hwx
        simp [instBVarTerm, closeBVarsTerm]
      · simp only [instBVarTerm, hwx, ↓reduceIte, closeBVarsTerm, TFOTerm.tfo.injEq, true_and]
        rw [closeBVarsFormula_instBVarFormula_lc N (insert w bound) x ht ψ,
          Finset.insert_comm]

  theorem closeBVarsFormula_instBVarFormula_lc (N : ℕ) (bound : Finset ℕ) (x : ℕ)
      {t : TFOTerm P ar} (ht : LocallyClosedTerm t) (φ : TFOFormula P ar) :
      closeBVarsFormula N bound (instBVarFormula x t φ) =
        instBVarFormula x t (closeBVarsFormula N (insert x bound) φ) := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, closeBVarsFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i
      exact closeBVarsTerm_instBVarTerm_lc N bound x ht (args i)
    | eq t₁ t₂ =>
      simp [instBVarFormula, closeBVarsFormula,
        closeBVarsTerm_instBVarTerm_lc N bound x ht t₁,
        closeBVarsTerm_instBVarTerm_lc N bound x ht t₂]
    | neg ψ =>
      simp only [instBVarFormula, closeBVarsFormula, TFOFormula.neg.injEq]
      exact closeBVarsFormula_instBVarFormula_lc N bound x ht ψ
    | and ψ₁ ψ₂ =>
      simp [instBVarFormula, closeBVarsFormula,
        closeBVarsFormula_instBVarFormula_lc N bound x ht ψ₁,
        closeBVarsFormula_instBVarFormula_lc N bound x ht ψ₂]
    | or ψ₁ ψ₂ =>
      simp [instBVarFormula, closeBVarsFormula,
        closeBVarsFormula_instBVarFormula_lc N bound x ht ψ₁,
        closeBVarsFormula_instBVarFormula_lc N bound x ht ψ₂]
    | imp ψ₁ ψ₂ =>
      simp [instBVarFormula, closeBVarsFormula,
        closeBVarsFormula_instBVarFormula_lc N bound x ht ψ₁,
        closeBVarsFormula_instBVarFormula_lc N bound x ht ψ₂]
    | iff ψ₁ ψ₂ =>
      simp [instBVarFormula, closeBVarsFormula,
        closeBVarsFormula_instBVarFormula_lc N bound x ht ψ₁,
        closeBVarsFormula_instBVarFormula_lc N bound x ht ψ₂]
    | all w ψ =>
      by_cases hwx : w = x
      · subst hwx
        simp [instBVarFormula, closeBVarsFormula]
      · simp only [instBVarFormula, hwx, ↓reduceIte, closeBVarsFormula, TFOFormula.all.injEq,
          true_and]
        rw [closeBVarsFormula_instBVarFormula_lc N (insert w bound) x ht ψ,
          Finset.insert_comm]
    | ex w ψ =>
      by_cases hwx : w = x
      · subst hwx
        simp [instBVarFormula, closeBVarsFormula]
      · simp only [instBVarFormula, hwx, ↓reduceIte, closeBVarsFormula, TFOFormula.ex.injEq,
          true_and]
        rw [closeBVarsFormula_instBVarFormula_lc N (insert w bound) x ht ψ,
          Finset.insert_comm]
end

mutual
  private theorem paramsTerm_closeBVarsTerm_subset {N : ℕ} (bound : Finset ℕ)
      (t : TFOTerm P ar) : ∀ {a : ℕ},
      a ∈ paramsTerm (closeBVarsTerm N bound t) →
      a ∈ paramsTerm t ∨ (N ≤ a ∧ a - N ∉ bound) := by
    cases t with
    | bvar x =>
      intro a ha
      by_cases hx : x ∈ bound
      · simp [closeBVarsTerm, hx, paramsTerm] at ha
      · simp only [closeBVarsTerm, hx, ↓reduceIte, paramsTerm, Finset.mem_singleton] at ha
        subst ha
        exact Or.inr ⟨Nat.le_add_right N x, by simpa using hx⟩
    | param b =>
      intro a ha
      simp only [closeBVarsTerm, paramsTerm, Finset.mem_singleton] at ha
      exact Or.inl (by simp [paramsTerm, ha])
    | tfo x φ =>
      intro a ha
      simp only [closeBVarsTerm, paramsTerm] at ha
      rcases paramsFormula_closeBVarsFormula_subset (insert x bound) φ ha with h | ⟨hle, hnot⟩
      · exact Or.inl h
      · exact Or.inr ⟨hle, fun hmem ↦ hnot (Finset.mem_insert_of_mem hmem)⟩

  private theorem paramsFormula_closeBVarsFormula_subset {N : ℕ} (bound : Finset ℕ)
      (φ : TFOFormula P ar) : ∀ {a : ℕ},
      a ∈ paramsFormula (closeBVarsFormula N bound φ) →
      a ∈ paramsFormula φ ∨ (N ≤ a ∧ a - N ∉ bound) := by
    cases φ with
    | pred p args =>
      intro a ha
      simp only [closeBVarsFormula, paramsFormula, mem_finUnion_iff] at ha
      rcases ha with ⟨i, hi⟩
      rcases paramsTerm_closeBVarsTerm_subset bound (args i) hi with h | h
      · exact Or.inl (by simp only [paramsFormula, mem_finUnion_iff]; exact ⟨i, h⟩)
      · exact Or.inr h
    | eq t₁ t₂ =>
      intro a ha
      simp only [closeBVarsFormula, paramsFormula, Finset.mem_union] at ha
      rcases ha with h | h
      · rcases paramsTerm_closeBVarsTerm_subset bound t₁ h with h' | h'
        · exact Or.inl (by simp [paramsFormula, h'])
        · exact Or.inr h'
      · rcases paramsTerm_closeBVarsTerm_subset bound t₂ h with h' | h'
        · exact Or.inl (by simp [paramsFormula, h'])
        · exact Or.inr h'
    | neg ψ =>
      intro a ha
      exact paramsFormula_closeBVarsFormula_subset bound ψ ha
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      intro a ha
      simp only [closeBVarsFormula, paramsFormula, Finset.mem_union] at ha
      rcases ha with h | h
      · rcases paramsFormula_closeBVarsFormula_subset bound ψ₁ h with h' | h'
        · exact Or.inl (by simp [paramsFormula, h'])
        · exact Or.inr h'
      · rcases paramsFormula_closeBVarsFormula_subset bound ψ₂ h with h' | h'
        · exact Or.inl (by simp [paramsFormula, h'])
        · exact Or.inr h'
    | all x ψ | ex x ψ =>
      intro a ha
      simp only [closeBVarsFormula, paramsFormula] at ha
      rcases paramsFormula_closeBVarsFormula_subset (insert x bound) ψ ha with h | ⟨hle, hnot⟩
      · exact Or.inl h
      · exact Or.inr ⟨hle, fun hmem ↦ hnot (Finset.mem_insert_of_mem hmem)⟩
end

theorem not_mem_paramsFormula_closeBVars {N a : ℕ} (ha : a < N)
    {bound : Finset ℕ} {φ : TFOFormula P ar} (hnot : a ∉ paramsFormula φ) :
    a ∉ paramsFormula (closeBVarsFormula N bound φ) := by
  intro ha'
  rcases paramsFormula_closeBVarsFormula_subset bound φ ha' with h | ⟨hle, _⟩
  · exact hnot h
  · omega

theorem not_mem_paramsMultiset_closeBVars {N a : ℕ} (ha : a < N)
    {M : Multiset (TFOFormula P ar)} (hnot : a ∉ paramsMultiset M) :
    a ∉ paramsMultiset (closeBVarsMultiset N M) := by
  intro ha'
  rcases mem_paramsMultiset_iff.mp ha' with ⟨ψ, hψ, hmem⟩
  rcases Multiset.mem_map.mp hψ with ⟨ψ₀, hψ₀, rfl⟩
  exact not_mem_paramsFormula_closeBVars ha
    (fun h ↦ hnot (mem_paramsMultiset_iff.mpr ⟨ψ₀, hψ₀, h⟩)) hmem

mutual
  private theorem isStratifiedTermAt_congr_paramLvl_cb {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl p₁ p₂ : ℕ → ℤ) (t : TFOTerm P ar) (lvl : ℤ)
      (h : ∀ a ∈ paramsTerm t, p₁ a = p₂ a) :
      IsStratifiedTermAt memPred hmem bvarLvl p₁ t lvl →
        IsStratifiedTermAt memPred hmem bvarLvl p₂ t lvl := by
    cases t with
    | bvar _ => exact id
    | param a =>
      simp only [isStratifiedTermAt_param]
      intro ha; rw [← h a (by simp [paramsTerm])]; exact ha
    | tfo x ψ =>
      exact isStratifiedAt_congr_paramLvl_cb (Function.update bvarLvl x (lvl - 1)) p₁ p₂ ψ h

  private theorem isStratifiedAt_congr_paramLvl_cb {memPred : P} {hmem : ar memPred = 2}
      (bvarLvl p₁ p₂ : ℕ → ℤ) (φ : TFOFormula P ar)
      (h : ∀ a ∈ paramsFormula φ, p₁ a = p₂ a) :
      IsStratifiedAt memPred hmem bvarLvl p₁ φ →
        IsStratifiedAt memPred hmem bvarLvl p₂ φ := by
    cases φ with
    | pred p args =>
      intro ⟨hp, l, h0, h1⟩
      refine ⟨hp, l, ?_, ?_⟩
      · exact isStratifiedTermAt_congr_paramLvl_cb bvarLvl p₁ p₂ _ l
          (fun a ha ↦ h a (by simp only [paramsFormula, mem_finUnion_iff]; exact ⟨_, ha⟩)) h0
      · exact isStratifiedTermAt_congr_paramLvl_cb bvarLvl p₁ p₂ _ (l + 1)
          (fun a ha ↦ h a (by simp only [paramsFormula, mem_finUnion_iff]; exact ⟨_, ha⟩)) h1
    | eq t₁ t₂ =>
      intro ⟨l, h1, h2⟩
      exact ⟨l,
        isStratifiedTermAt_congr_paramLvl_cb bvarLvl p₁ p₂ t₁ l
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h1,
        isStratifiedTermAt_congr_paramLvl_cb bvarLvl p₁ p₂ t₂ l
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h2⟩
    | neg ψ => exact isStratifiedAt_congr_paramLvl_cb bvarLvl p₁ p₂ ψ h
    | and ψ₁ ψ₂ =>
      intro ⟨h1, h2⟩
      exact ⟨isStratifiedAt_congr_paramLvl_cb bvarLvl p₁ p₂ ψ₁
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h1,
        isStratifiedAt_congr_paramLvl_cb bvarLvl p₁ p₂ ψ₂
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h2⟩
    | or ψ₁ ψ₂ =>
      intro ⟨h1, h2⟩
      exact ⟨isStratifiedAt_congr_paramLvl_cb bvarLvl p₁ p₂ ψ₁
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h1,
        isStratifiedAt_congr_paramLvl_cb bvarLvl p₁ p₂ ψ₂
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h2⟩
    | imp ψ₁ ψ₂ =>
      intro ⟨h1, h2⟩
      exact ⟨isStratifiedAt_congr_paramLvl_cb bvarLvl p₁ p₂ ψ₁
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h1,
        isStratifiedAt_congr_paramLvl_cb bvarLvl p₁ p₂ ψ₂
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h2⟩
    | iff ψ₁ ψ₂ =>
      intro ⟨h1, h2⟩
      exact ⟨isStratifiedAt_congr_paramLvl_cb bvarLvl p₁ p₂ ψ₁
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h1,
        isStratifiedAt_congr_paramLvl_cb bvarLvl p₁ p₂ ψ₂
          (fun a ha ↦ h a (by simp [paramsFormula, ha])) h2⟩
    | all x ψ =>
      intro ⟨l, hψ⟩
      exact ⟨l, isStratifiedAt_congr_paramLvl_cb (Function.update bvarLvl x l) p₁ p₂ ψ h hψ⟩
    | ex x ψ =>
      intro ⟨l, hψ⟩
      exact ⟨l, isStratifiedAt_congr_paramLvl_cb (Function.update bvarLvl x l) p₁ p₂ ψ h hψ⟩
end

mutual
  private theorem isStratifiedTermAt_closeBVars {memPred : P} {hmem : ar memPred = 2}
      {N : ℕ} (bvarLvl paramLvl : ℕ → ℤ) (bound : Finset ℕ) (t : TFOTerm P ar) (lvl : ℤ)
      (htp : ∀ a ∈ paramsTerm t, a < N)
      (h : IsStratifiedTermAt memPred hmem bvarLvl paramLvl t lvl) :
      IsStratifiedTermAt memPred hmem bvarLvl
        (fun a ↦ if a < N then paramLvl a else bvarLvl (a - N))
        (closeBVarsTerm N bound t) lvl := by
    cases t with
    | bvar x =>
      by_cases hx : x ∈ bound
      · simp only [closeBVarsTerm, hx, ↓reduceIte, isStratifiedTermAt_bvar]
        exact h
      · simp only [closeBVarsTerm, hx, ↓reduceIte, isStratifiedTermAt_param]
        split_ifs with hlt
        · exfalso; exact absurd hlt (by omega)
        · simpa using h
    | param a =>
      have ha : a < N := htp a (by simp [paramsTerm])
      simp only [closeBVarsTerm, isStratifiedTermAt_param, ha, ↓reduceIte]
      exact h
    | tfo x ψ =>
      simp only [closeBVarsTerm, isStratifiedTermAt_tfo]
      have ih := isStratifiedAt_closeBVars (Function.update bvarLvl x (lvl - 1)) paramLvl
        (insert x bound) ψ htp h
      refine isStratifiedAt_congr_paramLvl_cb (Function.update bvarLvl x (lvl - 1)) _ _ _ ?_ ih
      intro a ha
      split_ifs with hlt
      · rfl
      · rcases paramsFormula_closeBVarsFormula_subset (insert x bound) ψ ha with hmemp | ⟨_, hnot⟩
        · exfalso; exact absurd (htp a hmemp) hlt
        · have hne : a - N ≠ x := fun heq ↦ hnot (heq ▸ Finset.mem_insert_self x bound)
          exact Function.update_of_ne hne (lvl - 1) bvarLvl

  private theorem isStratifiedAt_closeBVars {memPred : P} {hmem : ar memPred = 2}
      {N : ℕ} (bvarLvl paramLvl : ℕ → ℤ) (bound : Finset ℕ) (φ : TFOFormula P ar)
      (hφp : ∀ a ∈ paramsFormula φ, a < N)
      (h : IsStratifiedAt memPred hmem bvarLvl paramLvl φ) :
      IsStratifiedAt memPred hmem bvarLvl
        (fun a ↦ if a < N then paramLvl a else bvarLvl (a - N))
        (closeBVarsFormula N bound φ) := by
    cases φ with
    | pred p args =>
      rcases h with ⟨hp, l, h0, h1⟩
      refine ⟨hp, l, ?_, ?_⟩
      · exact isStratifiedTermAt_closeBVars bvarLvl paramLvl bound _ l
          (fun a ha ↦ hφp a (by simp only [paramsFormula, mem_finUnion_iff]; exact ⟨_, ha⟩)) h0
      · exact isStratifiedTermAt_closeBVars bvarLvl paramLvl bound _ (l + 1)
          (fun a ha ↦ hφp a (by simp only [paramsFormula, mem_finUnion_iff]; exact ⟨_, ha⟩)) h1
    | eq t₁ t₂ =>
      rcases h with ⟨l, h1, h2⟩
      exact ⟨l,
        isStratifiedTermAt_closeBVars bvarLvl paramLvl bound t₁ l
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h1,
        isStratifiedTermAt_closeBVars bvarLvl paramLvl bound t₂ l
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h2⟩
    | neg ψ => exact isStratifiedAt_closeBVars bvarLvl paramLvl bound ψ hφp h
    | and ψ₁ ψ₂ =>
      exact ⟨isStratifiedAt_closeBVars bvarLvl paramLvl bound ψ₁
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h.1,
        isStratifiedAt_closeBVars bvarLvl paramLvl bound ψ₂
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h.2⟩
    | or ψ₁ ψ₂ =>
      exact ⟨isStratifiedAt_closeBVars bvarLvl paramLvl bound ψ₁
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h.1,
        isStratifiedAt_closeBVars bvarLvl paramLvl bound ψ₂
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h.2⟩
    | imp ψ₁ ψ₂ =>
      exact ⟨isStratifiedAt_closeBVars bvarLvl paramLvl bound ψ₁
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h.1,
        isStratifiedAt_closeBVars bvarLvl paramLvl bound ψ₂
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h.2⟩
    | iff ψ₁ ψ₂ =>
      exact ⟨isStratifiedAt_closeBVars bvarLvl paramLvl bound ψ₁
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h.1,
        isStratifiedAt_closeBVars bvarLvl paramLvl bound ψ₂
          (fun a ha ↦ hφp a (by simp [paramsFormula, ha])) h.2⟩
    | all x ψ =>
      rcases h with ⟨l, hψ⟩
      refine ⟨l, ?_⟩
      have ih := isStratifiedAt_closeBVars (Function.update bvarLvl x l) paramLvl
        (insert x bound) ψ hφp hψ
      refine isStratifiedAt_congr_paramLvl_cb (Function.update bvarLvl x l) _ _ _ ?_ ih
      intro a ha
      split_ifs with hlt
      · rfl
      · rcases paramsFormula_closeBVarsFormula_subset (insert x bound) ψ ha with hmemp | ⟨_, hnot⟩
        · exfalso; exact absurd (hφp a hmemp) hlt
        · have hne : a - N ≠ x := fun heq ↦ hnot (heq ▸ Finset.mem_insert_self x bound)
          exact Function.update_of_ne hne l bvarLvl
    | ex x ψ =>
      rcases h with ⟨l, hψ⟩
      refine ⟨l, ?_⟩
      have ih := isStratifiedAt_closeBVars (Function.update bvarLvl x l) paramLvl
        (insert x bound) ψ hφp hψ
      refine isStratifiedAt_congr_paramLvl_cb (Function.update bvarLvl x l) _ _ _ ?_ ih
      intro a ha
      split_ifs with hlt
      · rfl
      · rcases paramsFormula_closeBVarsFormula_subset (insert x bound) ψ ha with hmemp | ⟨_, hnot⟩
        · exfalso; exact absurd (hφp a hmemp) hlt
        · have hne : a - N ≠ x := fun heq ↦ hnot (heq ▸ Finset.mem_insert_self x bound)
          exact Function.update_of_ne hne l bvarLvl
end

theorem isStratified_closeBVars {memPred : P} {hmem : ar memPred = 2}
    {N : ℕ} (bound : Finset ℕ) {φ : TFOFormula P ar}
    (hφp : ∀ a ∈ paramsFormula φ, a < N) (h : IsStratified memPred hmem φ) :
    IsStratified memPred hmem (closeBVarsFormula N bound φ) := by
  rcases h with ⟨bvarLvl, paramLvl, hsat⟩
  exact ⟨bvarLvl, fun a ↦ if a < N then paramLvl a else bvarLvl (a - N),
    isStratifiedAt_closeBVars bvarLvl paramLvl bound φ hφp hsat⟩

/-- Strict upper bound (`a < maxParamFinset S` for all `a ∈ S`) on parameter indices in `S`. -/
@[expose]
noncomputable def maxParamFinset (S : Finset ℕ) : ℕ :=
  S.sup (· + 1)

theorem lt_maxParamFinset {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    a < maxParamFinset S :=
  Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) ha)

/-- Strict upper bound on all parameter indices appearing in proper subderivations of `d`. -/
@[expose]
noncomputable def derivChildrenBound {spec : CalcSpec P ar} :
    {s : Sequent P ar} → TFODeriv spec s → ℕ
  | _, .ax _ _ _ | _, .extraAx _ => 0
  | _, .cut _ d₁ d₂ =>
      max (max (maxParamFinset (paramsSequent (derivSequent d₁))) (derivChildrenBound d₁))
        (max (maxParamFinset (paramsSequent (derivSequent d₂))) (derivChildrenBound d₂))
  | _, .weakL _ d | _, .weakR _ d | _, .contrL _ d | _, .contrR _ d
  | _, .negL d | _, .negR d | _, .andL d | _, .orR d | _, .impR d
  | _, .allL _ _ _ _ _ d | _, .exR _ _ _ _ _ d
  | _, .allLF _ _ _ _ _ d | _, .exRF _ _ _ _ _ d
  | _, .strict _ _ _ _ d | _, .ref _ _ _ d | _, .refPrime _ _ d | _, .refN _ _ _ d
  | _, .oneLL _ _ _ _ _ _ _ d | _, .av _ _ _ _ _ _ d | _, .witnessParam _ _ _ _ _ d
  | _, .tennantFreeE2 _ _ _ _ d | _, .tennantFreeL2 _ _ _ _ d
  | _, .nfAbsL _ _ _ _ _ _ d | _, .nfAbsR _ _ _ _ _ _ d =>
      max (maxParamFinset (paramsSequent (derivSequent d))) (derivChildrenBound d)
  | _, .allR _ _ a _ d | _, .exL _ _ a _ d | _, .allRF _ _ a _ d | _, .exLF _ _ a _ d =>
      max (a + 1) (max (maxParamFinset (paramsSequent (derivSequent d))) (derivChildrenBound d))
  | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂ | _, .iffL d₁ d₂ | _, .iffR d₁ d₂
  | _, .twoLL _ _ _ _ _ _ _ d₁ d₂ | _, .twoLLRestricted _ _ _ _ _ _ _ d₁ d₂
  | _, .ext _ _ _ _ _ _ d₁ d₂ | _, .extAV _ _ _ _ _ _ _ _ _ _ d₁ d₂
  | _, .tennantFreeE3 _ _ _ _ _ d₁ d₂ | _, .tennantFreeL3 _ _ _ _ _ d₁ d₂
  | _, .tennantClassR _ _ _ _ _ _ d₁ d₂ | _, .tennantClassL1 _ _ _ _ _ d₁ d₂
  | _, .tennantClassL2 _ _ _ _ _ d₁ d₂ | _, .quineEqL _ _ _ _ _ _ _ d₁ d₂
  | _, .nfTennantR _ _ _ _ _ _ _ _ _ d₁ d₂ | _, .nfTennantL1 _ _ _ _ _ _ _ _ d₁ d₂
  | _, .nfTennantL2 _ _ _ _ _ _ _ _ d₁ d₂ | _, .twoLLPrime _ _ _ _ _ _ _ _ d₁ d₂
  | _, .twoLLDoublePrime _ _ _ _ _ _ _ _ d₁ d₂ | _, .trRule _ _ _ _ _ d₁ d₂
  | _, .eRule _ _ _ _ _ d₁ d₂ =>
      max (max (maxParamFinset (paramsSequent (derivSequent d₁))) (derivChildrenBound d₁))
        (max (maxParamFinset (paramsSequent (derivSequent d₂))) (derivChildrenBound d₂))
  | _, .quineEqR _ _ a _ _ _ _ _ d₁ d₂ =>
      max (a + 1)
        (max (max (maxParamFinset (paramsSequent (derivSequent d₁))) (derivChildrenBound d₁))
          (max (maxParamFinset (paramsSequent (derivSequent d₂))) (derivChildrenBound d₂)))
  | _, .tennantFreeR _ _ _ _ _ _ d₁ d₂ d₃ | _, .tennantFreeE1 _ _ _ _ _ d₁ d₂ d₃
  | _, .tennantFreeL1 _ _ _ _ _ d₁ d₂ d₃ | _, .threeLL _ _ _ _ _ _ _ d₁ d₂ d₃
  | _, .threeLLPrime _ _ _ _ _ _ _ d₁ d₂ d₃
  | _, .threeLLPrimeRestricted _ _ _ _ _ _ _ _ d₁ d₂ d₃ =>
      max (max (maxParamFinset (paramsSequent (derivSequent d₁))) (derivChildrenBound d₁))
        (max (max (maxParamFinset (paramsSequent (derivSequent d₂))) (derivChildrenBound d₂))
          (max (maxParamFinset (paramsSequent (derivSequent d₃))) (derivChildrenBound d₃)))

/-- Strict upper bound on all parameter indices appearing anywhere in the derivation `d`. -/
@[expose]
noncomputable def derivParamBound {spec : CalcSpec P ar} {s : Sequent P ar}
    (d : TFODeriv spec s) : ℕ :=
  max (maxParamFinset (paramsSequent s)) (derivChildrenBound d)

theorem param_lt_of_bound {spec : CalcSpec P ar} {s : Sequent P ar}
    {d : TFODeriv spec s} {N : ℕ} (hN : derivParamBound d ≤ N) {a : ℕ}
    (ha : a ∈ paramsSequent s) : a < N :=
  Nat.lt_of_lt_of_le (lt_maxParamFinset ha) (le_trans (le_max_left _ _) hN)

theorem locallyClosedSequent_of_closeBVars {N : ℕ} {s₁ s₂ : Sequent P ar}
    (h : s₂ = closeBVarsSequent N s₁) : LocallyClosedSequent s₂ :=
  h ▸ locallyClosedSequent_closeBVarsSequent N s₁

private theorem isThreeLLPair_closeBVars {N : ℕ} {memPred : P} {hmem : ar memPred = 2}
    {t t' : TFOTerm P ar} {φ₁ φ₂ : TFOFormula P ar}
    (ht : LocallyClosedTerm t) (ht' : LocallyClosedTerm t')
    (hpair : IsThreeLLPair memPred hmem t t' φ₁ φ₂) :
    IsThreeLLPair memPred hmem t t' (closeBVarsFormula N ∅ φ₁) (closeBVarsFormula N ∅ φ₂) := by
  rcases hpair with ⟨t'', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨closeBVarsTerm N ∅ t'', Or.inl ⟨?_, ?_⟩⟩
    · simp only [closeBVarsFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs
      · rfl
      · exact closeBVarsTerm_eq_self_of_lc N ∅ ht
    · simp only [closeBVarsFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs
      · rfl
      · exact closeBVarsTerm_eq_self_of_lc N ∅ ht'
  · refine ⟨closeBVarsTerm N ∅ t'', Or.inr ⟨?_, ?_⟩⟩
    · simp only [closeBVarsFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs
      · exact closeBVarsTerm_eq_self_of_lc N ∅ ht
      · rfl
    · simp only [closeBVarsFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
      funext i; split_ifs
      · exact closeBVarsTerm_eq_self_of_lc N ∅ ht'
      · rfl

private structure IsGSNFSpec (memPred : P) (hmem : ar memPred = 2)
    (spec : CalcSpec P ar) : Prop where
  pureQuant : spec.pureQuant = true
  freeLogic : spec.freeLogic = false
  strictPred : spec.strictPred = false
  hasRef : spec.hasRef = false
  hasRefPrime : spec.hasRefPrime = false
  hasRefN : spec.hasRefN = false
  has2LL : spec.has2LL = false
  has2LLRestricted : spec.has2LLRestricted = false
  has1LL : spec.has1LL = false
  hasExt : spec.hasExt = false
  hasAV : spec.hasAV = false
  hasExtAV : spec.hasExtAV = false
  hasWitnessParam : spec.hasWitnessParam = false
  freeTennantRel : spec.freeTennantRel = none
  classicalTennantRel : spec.classicalTennantRel = none
  nfSetData : spec.nfSetData = some ⟨memPred, hmem⟩
  isStratified : spec.isStratified = Set.ofPred (IsStratified memPred hmem)
  hasQuineEq : spec.hasQuineEq = true
  hasNFAbs : spec.hasNFAbs = true
  has3LL : spec.has3LL = true
  hasNFTennant : spec.hasNFTennant = false
  has2LLPrime : spec.has2LLPrime = false
  has3LLPrime : spec.has3LLPrime = false
  has2LLDoublePrime : spec.has2LLDoublePrime = false
  hasTr : spec.hasTr = false
  hasE : spec.hasE = false
  has3LLPrimeRestricted : spec.has3LLPrimeRestricted = false
  extraAxioms : spec.extraAxioms = ∅

private theorem isGSNFSpec_gsnf (memPred : P) (hmem : ar memPred = 2) (hc : Bool) :
    IsGSNFSpec memPred hmem { GSNF memPred hmem with allowCut := hc } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def closeBVarsDeriv {memPred : P} {hmem : ar memPred = 2}
    {spec : CalcSpec P ar} (hspec : IsGSNFSpec memPred hmem spec) (N : ℕ) :
    {s : Sequent P ar} →
    (d : TFODeriv spec s) →
    derivParamBound d ≤ N →
    { d' : TFODeriv spec (closeBVarsSequent N s) //
      d'.height ≤ d.height ∧ AllLocallyClosedDeriv d' }
  | _, .ax φ Γ Δ, _ =>
    let d₀ : TFODeriv spec ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
        closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      .ax (closeBVarsFormula N ∅ φ) (closeBVarsMultiset N Γ) (closeBVarsMultiset N Δ)
    have hseq : ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
        closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨φ ::ₘ Γ, φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB d₀ hseq,
      by rw [height_castSeqCB]; exact le_rfl,
      allLocallyClosedDeriv_castSeqCB d₀ hseq ⟨locallyClosedSequent_of_closeBVars hseq, trivial⟩⟩
  | _, .extraAx hs, _ =>
    False.elim (by rw [hspec.extraAxioms] at hs; exact hs)
  | _, .cut hcut (φ := φ) (Γ := Γ) (Δ := Δ) (Γ' := Γ') (Δ' := Δ') d₁ d₂, hN =>
    let r₁ := closeBVarsDeriv hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDeriv hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ', closeBVarsMultiset N Δ'⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ + closeBVarsMultiset N Γ',
        closeBVarsMultiset N Δ + closeBVarsMultiset N Δ'⟩ =
        closeBVarsSequent N ⟨Γ + Γ', Δ + Δ'⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_add]
    ⟨castSeqCB (.cut hcut d₁' d₂') hseq,
      by
        rw [height_castSeqCB]
        change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]
        exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .weakL φ (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec ⟨closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 rfl
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
        closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨φ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB (.weakL (closeBVarsFormula N ∅ φ) d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .weakR φ (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec ⟨closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 rfl
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB (.weakR (closeBVarsFormula N ∅ φ) d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .contrL φ (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨φ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB (.contrL (closeBVarsFormula N ∅ φ) d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .contrR φ (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB (.contrR (closeBVarsFormula N ∅ φ) d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .negL (φ := φ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).neg ::ₘ closeBVarsMultiset N Γ,
        closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.neg φ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.negL d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .negR (φ := φ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).neg ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .neg φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.negR d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .andL (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).and (closeBVarsFormula N ∅ ψ) ::ₘ
        closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.and φ ψ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.andL d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .andR (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDeriv hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDeriv hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).and (closeBVarsFormula N ∅ ψ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .and φ ψ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.andR d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .orL (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDeriv hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDeriv hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).or (closeBVarsFormula N ∅ ψ) ::ₘ
        closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.or φ ψ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.orL d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .orR (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).or (closeBVarsFormula N ∅ ψ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .or φ ψ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.orR d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .impL (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDeriv hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDeriv hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).imp (closeBVarsFormula N ∅ ψ) ::ₘ
        closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.imp φ ψ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.impL d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .impR (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).imp (closeBVarsFormula N ∅ ψ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .imp φ ψ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.impR d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .iffL (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDeriv hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDeriv hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).iff (closeBVarsFormula N ∅ ψ) ::ₘ
        closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.iff φ ψ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.iffL d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .iffR (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDeriv hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDeriv hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).iff (closeBVarsFormula N ∅ ψ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .iff φ ψ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.iffR d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .allL hclass x t ht hpure (φ := φ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨instBVarFormula x t (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Γ,
          closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x ht φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨TFOFormula.all x (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Γ,
        closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.all x φ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]; rfl
    ⟨castSeqCB (.allL hclass x t ht hpure d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .allR hclass x a (φ := φ) (Γ := Γ₀) (Δ := Δ₀) hfresh d, hN =>
    let r := closeBVarsDeriv hspec N d
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have ha_lt : a < N :=
      Nat.lt_of_succ_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hfresh' : a ∉ paramsMultiset (closeBVarsMultiset N Γ₀) ∪
        paramsMultiset (closeBVarsMultiset N Δ₀) ∪
        paramsFormula (closeBVarsFormula N {x} φ) := by
      simp only [Finset.mem_union, not_or] at hfresh ⊢
      exact ⟨⟨not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.1,
        not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.2⟩,
        not_mem_paramsFormula_closeBVars ha_lt hfresh.2⟩
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀,
          instBVarFormula x (.param a) (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x (locallyClosedTerm_param a) φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ₀,
        TFOFormula.all x (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨Γ₀, .all x φ ::ₘ Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]; rfl
    ⟨castSeqCB (.allR hclass x a hfresh' d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .exL hclass x a (φ := φ) (Γ := Γ₀) (Δ := Δ₀) hfresh d, hN =>
    let r := closeBVarsDeriv hspec N d
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have ha_lt : a < N :=
      Nat.lt_of_succ_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hfresh' : a ∉ paramsMultiset (closeBVarsMultiset N Γ₀) ∪
        paramsMultiset (closeBVarsMultiset N Δ₀) ∪
        paramsFormula (closeBVarsFormula N {x} φ) := by
      simp only [Finset.mem_union, not_or] at hfresh ⊢
      exact ⟨⟨not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.1,
        not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.2⟩,
        not_mem_paramsFormula_closeBVars ha_lt hfresh.2⟩
    let d' : TFODeriv spec
        ⟨instBVarFormula x (.param a) (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Γ₀,
          closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x (locallyClosedTerm_param a) φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨TFOFormula.ex x (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Γ₀,
        closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨.ex x φ ::ₘ Γ₀, Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]; rfl
    ⟨castSeqCB (.exL hclass x a hfresh' d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .exR hclass x t ht hpure (φ := φ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ,
          instBVarFormula x t (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x ht φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        TFOFormula.ex x (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .ex x φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]; rfl
    ⟨castSeqCB (.exR hclass x t ht hpure d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .quineEqR (memPred := memPred') (hmem := hmem') hnf hq a t t' ht ht'
      (Γ := Γ₀) (Δ := Δ₀) hfresh d₁ d₂, hN =>
    let r₁ := closeBVarsDeriv hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    let r₂ := closeBVarsDeriv hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    have ha_lt : a < N :=
      Nat.lt_of_succ_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hfresh' : a ∉ paramsMultiset (closeBVarsMultiset N Γ₀) ∪
        paramsMultiset (closeBVarsMultiset N Δ₀) ∪ paramsTerm t ∪ paramsTerm t' := by
      simp only [Finset.mem_union, not_or] at hfresh ⊢
      exact ⟨⟨⟨not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.1.1,
        not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.1.2⟩, hfresh.1.2⟩, hfresh.2⟩
    have hmem_cb (u : TFOTerm P ar) (hu : LocallyClosedTerm u) :
        closeBVarsFormula N ∅ (.pred memPred' fun i ↦ if i.val = 0 then .param a else u) =
          (.pred memPred' fun i ↦ if i.val = 0 then .param a else u) := by
      simp only [closeBVarsFormula]
      congr 1; funext i; split_ifs
      · rfl
      · exact closeBVarsTerm_eq_self_of_lc N ∅ hu
    let d₁' : TFODeriv spec
        ⟨(.pred memPred' fun i ↦ if i.val = 0 then .param a else t) ::ₘ closeBVarsMultiset N Γ₀,
          (.pred memPred' fun i ↦ if i.val = 0 then .param a else t') ::ₘ
            closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₁.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hmem_cb t ht, hmem_cb t' ht'])
    let d₂' : TFODeriv spec
        ⟨(.pred memPred' fun i ↦ if i.val = 0 then .param a else t') ::ₘ closeBVarsMultiset N Γ₀,
          (.pred memPred' fun i ↦ if i.val = 0 then .param a else t) ::ₘ
            closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₂.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hmem_cb t ht, hmem_cb t' ht'])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ₀, .eq t t' ::ₘ closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨Γ₀, .eq t t' ::ₘ Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula,
        closeBVarsTerm_eq_self_of_lc N ∅ ht, closeBVarsTerm_eq_self_of_lc N ∅ ht']
    ⟨castSeqCB (.quineEqR hnf hq a t t' ht ht' hfresh' d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .quineEqL (memPred := memPred') (hmem := hmem') hnf hq b t t' ht ht'
      (Γ := Γ₀) (Δ := Δ₀) d₁ d₂, hN =>
    let r₁ := closeBVarsDeriv hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDeriv hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have hmem_cb (u : TFOTerm P ar) (hu : LocallyClosedTerm u) :
        closeBVarsFormula N ∅ (.pred memPred' fun i ↦ if i.val = 0 then .param b else u) =
          (.pred memPred' fun i ↦ if i.val = 0 then .param b else u) := by
      simp only [closeBVarsFormula]
      congr 1; funext i; split_ifs
      · rfl
      · exact closeBVarsTerm_eq_self_of_lc N ∅ hu
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀,
          (.pred memPred' fun i ↦ if i.val = 0 then .param b else t) ::ₘ
            (.pred memPred' fun i ↦ if i.val = 0 then .param b else t') ::ₘ
            closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₁.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hmem_cb t ht, hmem_cb t' ht'])
    let d₂' : TFODeriv spec
        ⟨(.pred memPred' fun i ↦ if i.val = 0 then .param b else t) ::ₘ
            (.pred memPred' fun i ↦ if i.val = 0 then .param b else t') ::ₘ
            closeBVarsMultiset N Γ₀,
          closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₂.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hmem_cb t ht, hmem_cb t' ht'])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨.eq t t' ::ₘ closeBVarsMultiset N Γ₀, closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨.eq t t' ::ₘ Γ₀, Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula,
        closeBVarsTerm_eq_self_of_lc N ∅ ht, closeBVarsTerm_eq_self_of_lc N ∅ ht']
    ⟨castSeqCB (.quineEqL hnf hq b t t' ht ht' d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .nfAbsL (memPred := memPred') (hmem := hmem') hnf habs x t ht (φ := φ) hstrat
      (Γ := Γ₀) (Δ := Δ₀) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    have hnf_eq : some (⟨memPred', hmem'⟩ : Σ' p : P, ar p = 2) = some ⟨memPred, hmem⟩ :=
      hnf.symm.trans hspec.nfSetData
    have hnf' : memPred' = memPred := congrArg (fun o ↦ (Option.getD o ⟨memPred, hmem⟩).1) hnf_eq
    have hφp : ∀ a ∈ paramsFormula φ, a < N := by
      intro a ha
      refine param_lt_of_bound hN
        (Finset.mem_union.mpr (Or.inl (mem_paramsMultiset_iff.mpr ?_)))
      refine ⟨.pred memPred' (fun i ↦ if i.val = 0 then t else .tfo x φ),
        Multiset.mem_cons_self _ _, ?_⟩
      simp only [paramsFormula, mem_finUnion_iff]
      exact ⟨Fin.cast hmem'.symm 1, by simpa [paramsTerm] using ha⟩
    have hstrat' : closeBVarsFormula N {x} φ ∈ spec.isStratified := by
      rw [hspec.isStratified] at hstrat ⊢
      subst hnf'
      exact isStratified_closeBVars {x} hφp hstrat
    let d' : TFODeriv spec
        ⟨instBVarFormula x t (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Γ₀,
          closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x ht φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hconc_eq :
        closeBVarsFormula N ∅ (.pred memPred' fun i ↦ if i.val = 0 then t else .tfo x φ) =
          (.pred memPred' fun i ↦ if i.val = 0 then t else .tfo x (closeBVarsFormula N {x} φ)) := by
      simp only [closeBVarsFormula]
      congr 1; funext i; split_ifs
      · exact closeBVarsTerm_eq_self_of_lc N ∅ ht
      · simp [closeBVarsTerm]
    have hseq : ⟨(.pred memPred' fun i ↦
        if i.val = 0 then t else .tfo x (closeBVarsFormula N {x} φ)) ::ₘ closeBVarsMultiset N Γ₀,
        closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N
          ⟨(.pred memPred' fun i ↦ if i.val = 0 then t else .tfo x φ) ::ₘ Γ₀, Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hconc_eq]
    ⟨castSeqCB (.nfAbsL hnf habs x t ht hstrat' d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .nfAbsR (memPred := memPred') (hmem := hmem') hnf habs x t ht (φ := φ) hstrat
      (Γ := Γ₀) (Δ := Δ₀) d, hN =>
    let r := closeBVarsDeriv hspec N d (le_trans (le_max_right _ _) hN)
    have hnf_eq : some (⟨memPred', hmem'⟩ : Σ' p : P, ar p = 2) = some ⟨memPred, hmem⟩ :=
      hnf.symm.trans hspec.nfSetData
    have hnf' : memPred' = memPred := congrArg (fun o ↦ (Option.getD o ⟨memPred, hmem⟩).1) hnf_eq
    have hφp : ∀ a ∈ paramsFormula φ, a < N := by
      intro a ha
      refine param_lt_of_bound hN
        (Finset.mem_union.mpr (Or.inr (mem_paramsMultiset_iff.mpr ?_)))
      refine ⟨.pred memPred' (fun i ↦ if i.val = 0 then t else .tfo x φ),
        Multiset.mem_cons_self _ _, ?_⟩
      simp only [paramsFormula, mem_finUnion_iff]
      exact ⟨Fin.cast hmem'.symm 1, by simpa [paramsTerm] using ha⟩
    have hstrat' : closeBVarsFormula N {x} φ ∈ spec.isStratified := by
      rw [hspec.isStratified] at hstrat ⊢
      subst hnf'
      exact isStratified_closeBVars {x} hφp hstrat
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀,
          instBVarFormula x t (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x ht φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hconc_eq :
        closeBVarsFormula N ∅ (.pred memPred' fun i ↦ if i.val = 0 then t else .tfo x φ) =
          (.pred memPred' fun i ↦ if i.val = 0 then t else .tfo x (closeBVarsFormula N {x} φ)) := by
      simp only [closeBVarsFormula]
      congr 1; funext i; split_ifs
      · exact closeBVarsTerm_eq_self_of_lc N ∅ ht
      · simp [closeBVarsTerm]
    have hseq : ⟨closeBVarsMultiset N Γ₀,
        (.pred memPred' fun i ↦
          if i.val = 0 then t else .tfo x (closeBVarsFormula N {x} φ)) ::ₘ
          closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N
          ⟨Γ₀, (.pred memPred' fun i ↦ if i.val = 0 then t else .tfo x φ) ::ₘ Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hconc_eq]
    ⟨castSeqCB (.nfAbsR hnf habs x t ht hstrat' d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .threeLL (memPred := memPred') (hmem := hmem') hnf h3 t t' ht ht'
      (φ₁ := φ₁) (φ₂ := φ₂) hpair (Γ := Γ₀) (Δ := Δ₀) d₁ d₂ d₃, hN =>
    let r₁ := closeBVarsDeriv hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDeriv hspec N d₂
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    let r₃ := closeBVarsDeriv hspec N d₃
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    have heq_cb : closeBVarsFormula N ∅ (.eq t t') = .eq t t' := by
      simp [closeBVarsFormula, closeBVarsTerm_eq_self_of_lc N ∅ ht,
        closeBVarsTerm_eq_self_of_lc N ∅ ht']
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀, .eq t t' ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, heq_cb])
    let d₂' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀, closeBVarsFormula N ∅ φ₁ ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₃' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ₂ ::ₘ closeBVarsMultiset N Γ₀, closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₃.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have h₃h : d₃'.height = r₃.1.height := height_castSeqCB _ _
    ⟨.threeLL hnf h3 t t' ht ht' (isThreeLLPair_closeBVars ht ht' hpair) d₁' d₂' d₃',
      by
        change max d₁'.height (max d₂'.height d₃'.height) + 1 ≤
          max d₁.height (max d₂.height d₃.height) + 1
        rw [h₁h, h₂h, h₃h]
        exact Nat.add_le_add_right (max_le_max r₁.2.1 (max_le_max r₂.2.1 r₃.2.1)) 1,
      ⟨locallyClosedSequent_closeBVarsSequent N ⟨Γ₀, Δ₀⟩,
        And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
          (And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₃.2.2))⟩⟩
  | _, .allLF h .., _ | _, .allRF h .., _ | _, .exLF h .., _ | _, .exRF h .., _ =>
    False.elim (by rw [hspec.freeLogic] at h; cases h)
  | _, .strict h .., _ => False.elim (by rw [hspec.strictPred] at h; cases h)
  | _, .ref h .., _ => False.elim (by rw [hspec.hasRef] at h; cases h)
  | _, .refPrime h .., _ => False.elim (by rw [hspec.hasRefPrime] at h; cases h)
  | _, .refN h .., _ => False.elim (by rw [hspec.hasRefN] at h; cases h)
  | _, .twoLL h .., _ => False.elim (by rw [hspec.has2LL] at h; cases h)
  | _, .twoLLRestricted h .., _ => False.elim (by rw [hspec.has2LLRestricted] at h; cases h)
  | _, .oneLL h .., _ => False.elim (by rw [hspec.has1LL] at h; cases h)
  | _, .ext h .., _ => False.elim (by rw [hspec.hasExt] at h; cases h)
  | _, .av h .., _ => False.elim (by rw [hspec.hasAV] at h; cases h)
  | _, .extAV h .., _ => False.elim (by rw [hspec.hasExtAV] at h; cases h)
  | _, .witnessParam h .., _ => False.elim (by rw [hspec.hasWitnessParam] at h; cases h)
  | _, .nfTennantR _ h .., _ | _, .nfTennantL1 _ h .., _ | _, .nfTennantL2 _ h .., _ =>
    False.elim (by rw [hspec.hasNFTennant] at h; cases h)
  | _, .twoLLPrime _ h .., _ => False.elim (by rw [hspec.has2LLPrime] at h; cases h)
  | _, .threeLLPrime h .., _ => False.elim (by rw [hspec.has3LLPrime] at h; cases h)
  | _, .twoLLDoublePrime _ h .., _ => False.elim (by rw [hspec.has2LLDoublePrime] at h; cases h)
  | _, .trRule h .., _ => False.elim (by rw [hspec.hasTr] at h; cases h)
  | _, .eRule h .., _ => False.elim (by rw [hspec.hasE] at h; cases h)
  | _, .threeLLPrimeRestricted h .., _ =>
    False.elim (by rw [hspec.has3LLPrimeRestricted] at h; cases h)
  | _, .tennantFreeR h .., _ | _, .tennantFreeE1 h .., _ | _, .tennantFreeE2 h .., _
  | _, .tennantFreeE3 h .., _ | _, .tennantFreeL1 h .., _ | _, .tennantFreeL2 h .., _
  | _, .tennantFreeL3 h .., _ => False.elim (by rw [hspec.freeTennantRel] at h; cases h)
  | _, .tennantClassR h .., _ | _, .tennantClassL1 h .., _ | _, .tennantClassL2 h .., _ =>
    False.elim (by rw [hspec.classicalTennantRel] at h; cases h)

/-- Normalizes any `GSNF` or `GSNFCF` derivation of a locally closed sequent so that every sequent
throughout the derivation tree is locally closed, without increasing derivation height. -/
theorem gsnf_normalize_lc {memPred : P} {hmem : ar memPred = 2} {hc : Bool}
    {s : Sequent P ar} (d : TFODeriv { GSNF memPred hmem with allowCut := hc } s)
    (hs : LocallyClosedSequent s) :
    ∃ d' : TFODeriv { GSNF memPred hmem with allowCut := hc } s,
      d'.height ≤ d.height ∧ AllLocallyClosedDeriv d' := by
  let N := derivParamBound d
  rcases closeBVarsDeriv (isGSNFSpec_gsnf memPred hmem hc) N d le_rfl with ⟨d', hh, hlc⟩
  exact ⟨castSeqCB d' (closeBVarsSequent_eq_self (N := N) hs),
    by rw [height_castSeqCB]; exact hh,
    allLocallyClosedDeriv_castSeqCB d' (closeBVarsSequent_eq_self (N := N) hs) hlc⟩

end NFCloseBVars
end Papers.arxiv_2412_01414
