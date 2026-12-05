module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Yaroslav Petrukhin,
   "Bisequent Calculi for Neutral Free Logic with Definite Descriptions", arXiv:2412.01712,
   https://arxiv.org/abs/2412.01712. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01712.ContractionSoundness
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Finite Height-1 and Height-2 Analysis for the `(⇒ C |)` Counterexample

This module performs the finite syntactic closure analysis (`InS8`) at height `1` and rules out
height-2 derivations after an `(E ι)` step (`ContractionAux.not_derivableH_two_eIota`).
-/

public section

namespace Papers.arxiv_2412_01712

namespace ContractionAux

private theorem unpack_contrF_delta {Δ : Multiset Sentence} {c : ℕ} {ψ' : BaseFormula 1}
    (hD : contrF ::ₘ 0 = Formula.eq (.param c) (.iota ψ') ::ₘ Δ) :
    Δ = 0 ∧ c = 0 ∧ ψ' = ddCtrBody := by
  have hD0 : Δ = 0 := by
    have hsz := congrArg Multiset.card hD; simpa using hsz
  subst hD0
  have hF : Formula.eq (.param c) (.iota ψ') = contrF := (Multiset.cons_inj_left 0).mp hD.symm
  rw [contrF_eq] at hF
  simp only [Formula.eq.injEq, Term.param.injEq, Term.iota.injEq] at hF
  exact ⟨rfl, hF.1, hF.2⟩

/-- Small closed set of formulas derivable at height `1` from `Γ_base(a, χ)`. -/
private def InS8 (a : ℕ) (χ : BaseFormula 1) (φ : Sentence) : Prop :=
  φ = .eq (.param a) (.iota χ) ∨ φ = .eq (.iota χ) (.param a) ∨
  φ = .existsE (.iota χ) ∨ φ = .existsE (.param 0) ∨ φ = .existsE (.param a) ∨
  φ = .eq (.param 0) (.param 0) ∨ φ = .eq (.param a) (.param a) ∨
  φ = .eq (.iota χ) (.iota χ)

private theorem inS8_ne_contrF {a : ℕ} {χ : BaseFormula 1} (ha0 : a ≠ 0) {φ : Sentence}
    (h : InS8 a χ φ) : φ ≠ contrF := by
  intro heq; subst heq
  rcases h with h | h | h | h | h | h | h | h
  · simp only [contrF_eq, Formula.eq.injEq, Term.param.injEq] at h; exact ha0 h.1.symm
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h

private theorem inS8_subst {a : ℕ} {χ : BaseFormula 1} {A : Formula 1} {t s : ClosedTerm}
    {sym : Bool} (hA : A.IsAtomicTemplate)
    (hsym : InS8 a χ (symEq sym t s)) (hAt : InS8 a χ (A.open₀ t)) :
    InS8 a χ (A.open₀ s) := by
  have hts : t = s ∨ (t = .param a ∧ s = .iota χ) ∨ (t = .iota χ ∧ s = .param a) := by
    cases sym <;> simp only [symEq_false, symEq_true] at hsym <;>
      rcases hsym with h | h | h | h | h | h | h | h <;> cases h <;> tauto
  rcases hts with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hAt
  · cases A with
    | pred _ _ _ =>
        rcases hAt with h | h | h | h | h | h | h | h <;> simp at h
    | existsE v =>
        cases v with
        | param _ => simpa using hAt
        | bvar _ => simp [InS8]
        | iota _ => simpa using hAt
    | eq v₁ v₂ =>
        have htr : ∀ v : Term 1,
            (v.bind (fun _ ↦ (.param a : ClosedTerm)) = .param a ∨
              v.bind (fun _ ↦ (.param a : ClosedTerm)) = .iota χ) →
            v.bind (fun _ ↦ (.iota χ : ClosedTerm)) = .param a ∨
              v.bind (fun _ ↦ (.iota χ : ClosedTerm)) = .iota χ := by
          intro v hv; cases v with
          | param b => simpa using hv
          | bvar _ => simp
          | iota ψ => simpa using hv
        simp only [Formula.open₀_eq] at hAt ⊢
        rcases hAt with h | h | h | h | h | h | h | h
        · injection h with _ h1 h2
          rcases htr v₁ (Or.inl h1) with h1' | h1' <;> rcases htr v₂ (Or.inr h2) with h2' | h2' <;>
            simp [h1', h2', InS8]
        · injection h with _ h1 h2
          rcases htr v₁ (Or.inr h1) with h1' | h1' <;> rcases htr v₂ (Or.inl h2) with h2' | h2' <;>
            simp [h1', h2', InS8]
        · cases h
        · cases h
        · cases h
        · injection h with _ h1 h2
          have ha0_or : a = 0 ∨ a ≠ 0 := eq_or_ne a 0
          rcases ha0_or with rfl | hne
          · rcases htr v₁ (Or.inl h1) with h1' | h1' <;>
              rcases htr v₂ (Or.inl h2) with h2' | h2' <;> simp [h1', h2', InS8]
          · have h0 : ∀ v : Term 1, v.bind (fun _ ↦ (.param a : ClosedTerm)) = .param 0 →
                v = .param 0 := by
              intro v hv; cases v with
              | param _ => simp only [Term.bind_param, Term.param.injEq] at hv; rw [hv]
              | bvar _ =>
                  simp only [Term.bind_bvar, Term.param.injEq] at hv; exact False.elim (hne hv)
              | iota _ => simp at hv
            rw [h0 v₁ h1, h0 v₂ h2]; simp [InS8]
        · injection h with _ h1 h2
          rcases htr v₁ (Or.inl h1) with h1' | h1' <;> rcases htr v₂ (Or.inl h2) with h2' | h2' <;>
            simp [h1', h2', InS8]
        · injection h with _ h1 h2
          rcases htr v₁ (Or.inr h1) with h1' | h1' <;> rcases htr v₂ (Or.inr h2) with h2' | h2' <;>
            simp [h1', h2', InS8]
    | _ => exact False.elim hA
  · cases A with
    | pred _ _ _ =>
        rcases hAt with h | h | h | h | h | h | h | h <;> simp at h
    | existsE v =>
        cases v with
        | param _ => simpa using hAt
        | bvar _ => simp [InS8]
        | iota _ => simpa using hAt
    | eq v₁ v₂ =>
        have htr : ∀ v : Term 1,
            (v.bind (fun _ ↦ (.iota χ : ClosedTerm)) = .param a ∨
              v.bind (fun _ ↦ (.iota χ : ClosedTerm)) = .iota χ) →
            v.bind (fun _ ↦ (.param a : ClosedTerm)) = .param a ∨
              v.bind (fun _ ↦ (.param a : ClosedTerm)) = .iota χ := by
          intro v hv; cases v with
          | param b => simpa using hv
          | bvar _ => simp
          | iota ψ => simpa using hv
        simp only [Formula.open₀_eq] at hAt ⊢
        rcases hAt with h | h | h | h | h | h | h | h
        · injection h with _ h1 h2
          rcases htr v₁ (Or.inl h1) with h1' | h1' <;> rcases htr v₂ (Or.inr h2) with h2' | h2' <;>
            simp [h1', h2', InS8]
        · injection h with _ h1 h2
          rcases htr v₁ (Or.inr h1) with h1' | h1' <;> rcases htr v₂ (Or.inl h2) with h2' | h2' <;>
            simp [h1', h2', InS8]
        · cases h
        · cases h
        · cases h
        · injection h with _ h1 h2
          have h0 : ∀ v : Term 1, v.bind (fun _ ↦ (.iota χ : ClosedTerm)) = .param 0 →
              v = .param 0 := by
            intro v hv; cases v with
            | param _ => simp only [Term.bind_param, Term.param.injEq] at hv; rw [hv]
            | bvar _ => simp at hv
            | iota _ => simp at hv
          rw [h0 v₁ h1, h0 v₂ h2]; simp [InS8]
        · injection h with _ h1 h2
          rcases htr v₁ (Or.inl h1) with h1' | h1' <;> rcases htr v₂ (Or.inl h2) with h2' | h2' <;>
            simp [h1', h2', InS8]
        · injection h with _ h1 h2
          rcases htr v₁ (Or.inr h1) with h1' | h1' <;> rcases htr v₂ (Or.inr h2) with h2' | h2' <;>
            simp [h1', h2', InS8]
    | _ => exact False.elim hA

private theorem isAxiom_base_sigma_inS8 {a : ℕ} {χ : BaseFormula 1} (ha0 : a ≠ 0)
    {Γ : Multiset Sentence} (hΓ : ∀ φ ∈ Γ, φ = contrU ∨ InS8 a χ φ) {σ : Sentence}
    (hax : IsAxiom ⟨Γ, contrF ::ₘ 0, 0, σ ::ₘ 0⟩) : InS8 a χ σ := by
  rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
    rcases hΓ ψ h1 with rfl | hs
    · exact False.elim hat
    · exact hs
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
    rcases hΓ contrF h1 with h | hs
    · simp [contrF_eq, contrU_eq] at h
    · exact False.elim (inS8_ne_contrF ha0 hs rfl)
  · simp at h1
  · simp at h2

private theorem derivableH_one_sigma_inS8 {a : ℕ} {χ : BaseFormula 1} (ha0 : a ≠ 0)
    {σ : Sentence} (hσ_at : σ.IsAtomic)
    (h : DerivableH .strong 1
      ⟨.eq (.param a) (.iota χ) ::ₘ .existsE (.iota χ) ::ₘ .existsE (.param 0) ::ₘ contrU ::ₘ 0,
        contrF ::ₘ 0, 0, σ ::ₘ 0⟩) : InS8 a χ σ := by
  let Γ₀ : Multiset Sentence :=
    .eq (.param a) (.iota χ) ::ₘ .existsE (.iota χ) ::ₘ .existsE (.param 0) ::ₘ contrU ::ₘ 0
  have hΓ₀ : ∀ φ ∈ Γ₀, φ = contrU ∨ InS8 a χ φ := by
    intro φ hφ
    simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl rfl
  have hΓ₀_ne_not : ∀ φ, Formula.neg φ ∉ Γ₀ := by simp [Γ₀, contrU_eq]
  have hΓ₀_ne_and : ∀ φ ψ, Formula.and φ ψ ∉ Γ₀ := by simp [Γ₀, contrU_eq]
  have hΓ₀_ne_imp : ∀ φ ψ, Formula.imp φ ψ ∉ Γ₀ := by simp [Γ₀, contrU_eq]
  have hΓ₀_ne_reg : ∀ A, A.IsRegularAtom → A ∉ Γ₀ := by
    intro A hR hmem
    simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> exact hR
  generalize hB : (⟨Γ₀, contrF ::ₘ 0, 0, σ ::ₘ 0⟩ : Bisequent) = B at h
  cases h with
  | ax hax => subst hB; exact isAxiom_base_sigma_inS8 ha0 hΓ₀ hax
  | negGamma _ =>
      injection hB with hG _ _ _
      exact False.elim (hΓ₀_ne_not _ (hG.symm ▸ Multiset.mem_cons_self _ _))
  | negDelta _ =>
      injection hB with _ hD _ _
      have := (Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _))
      simp [contrF_eq] at this
  | negPi _ => injection hB with _ _ hP _; exact False.elim (Multiset.cons_ne_zero hP.symm)
  | @negSigma _ _ _ _ _ φ _ =>
      injection hB with _ _ _ hS
      have hmem : Formula.neg φ ∈ σ ::ₘ 0 := hS.symm ▸ Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rw [← hmem] at hσ_at; exact False.elim hσ_at
  | andGamma _ =>
      injection hB with hG _ _ _
      exact False.elim (hΓ₀_ne_and _ _ (hG.symm ▸ Multiset.mem_cons_self _ _))
  | andDelta _ _ =>
      injection hB with _ hD _ _
      have := (Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _))
      simp [contrF_eq] at this
  | andPiStrong _ _ => injection hB with _ _ hP _; exact False.elim (Multiset.cons_ne_zero hP.symm)
  | @andSigmaStrong _ _ _ _ _ φ ψ _ _ _ =>
      injection hB with _ _ _ hS
      have hmem : Formula.and φ ψ ∈ σ ::ₘ 0 := hS.symm ▸ Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rw [← hmem] at hσ_at; exact False.elim hσ_at
  | andPiWeak hv _ _ _ => cases hv
  | andSigmaWeak hv _ _ _ => cases hv
  | @impSigma _ _ _ _ _ φ ψ _ =>
      injection hB with _ _ _ hS
      have hmem : Formula.imp φ ψ ∈ σ ::ₘ 0 := hS.symm ▸ Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rw [← hmem] at hσ_at; exact False.elim hσ_at
  | impPi _ _ => injection hB with _ _ hP _; exact False.elim (Multiset.cons_ne_zero hP.symm)
  | impDeltaStrong _ _ =>
      injection hB with _ hD _ _
      have := (Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _))
      simp [contrF_eq] at this
  | impGammaStrong _ _ _ =>
      injection hB with hG _ _ _
      exact False.elim (hΓ₀_ne_imp _ _ (hG.symm ▸ Multiset.mem_cons_self _ _))
  | impDeltaWeak hv _ _ _ => cases hv
  | impGammaWeak hv _ _ _ => cases hv
  | allDelta _ _ =>
      injection hB with _ hD _ _
      have := (Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _))
      simp [contrF_eq] at this
  | @allSigma _ _ _ _ _ φ _ _ =>
      injection hB with _ _ _ hS
      have hmem : Formula.all φ ∈ σ ::ₘ 0 := hS.symm ▸ Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rw [← hmem] at hσ_at; exact False.elim hσ_at
  | @allGamma _ _ _ _ _ φ b _ hAll hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hax := derivableH_zero_iff.mp hp
      have hU : Formula.all φ = contrU := by
        simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hAll
        rcases hAll with h | h | h | h <;> first | exact h | cases h
      injection hU with _ hφ; subst hφ
      rcases hax with ⟨ψ', hat, h1, h2⟩ | ⟨ψ', hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
      · dsimp only at h1
        rcases Multiset.mem_cons.mp h1 with rfl | h1'
        · simp at hat
        · exact isAxiom_base_sigma_inS8 ha0 hΓ₀ (Or.inl ⟨ψ', hat, h1', h2⟩)
      · dsimp only at h1
        rcases Multiset.mem_cons.mp h1 with rfl | h1'
        · simp at hat
        · exact isAxiom_base_sigma_inS8 ha0 hΓ₀ (Or.inr (Or.inl ⟨ψ', hat, h1', h2⟩))
      · simp at h1
      · simp at h2
  | allPi _ hAll _ => injection hB with _ _ hP _; subst hP; simp at hAll
  | existsGamma hR hA _ _ =>
      injection hB with hG _ _ _; subst hG; exact False.elim (hΓ₀_ne_reg _ hR hA)
  | @existsSigma _ _ _ _ _ A t hR hA ht hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hAeq : A = σ := by simpa using hA
      subst hAeq
      have hax := derivableH_zero_iff.mp hp
      rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
        dsimp only at h1
        rcases Multiset.mem_cons.mp h1 with rfl | h1'
        · exact False.elim hR
        · exact isAxiom_base_sigma_inS8 ha0 hΓ₀ (Or.inl ⟨_, hat, h1', by simp⟩)
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
        dsimp only at h1
        rcases Multiset.mem_cons.mp h1 with h | h1'
        · simp [contrF_eq] at h
        · exact isAxiom_base_sigma_inS8 ha0 hΓ₀ (Or.inr (Or.inl ⟨_, hat, h1', by simp⟩))
      · simp at h1
      · simp at h2
  | existsPi _ _ _ => injection hB with _ _ hP _; exact False.elim (Multiset.cons_ne_zero hP.symm)
  | @existsDelta _ _ _ _ _ A hR _ _ =>
      injection hB with _ hD _ _
      have hmem : A ∈ contrF ::ₘ 0 := hD.symm ▸ Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      subst hmem; exact False.elim hR
  | eTr1 _ => injection hB with _ _ hP _; exact False.elim (Multiset.cons_ne_zero hP.symm)
  | eTr2 _ =>
      injection hB with _ hD _ _
      have := (Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _))
      simp [contrF_eq] at this
  | @idSubst _ _ _ _ _ A' t' s' sym' hA' h₁ h₂ h₃ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hax1 := derivableH_zero_iff.mp h₁
      have hax2 := derivableH_zero_iff.mp h₂
      have hax3 := derivableH_zero_iff.mp h₃
      have hno0 : ¬ IsAxiom ⟨Γ₀, contrF ::ₘ 0, 0, 0⟩ := by
        intro hax
        rcases hax with ⟨_, _, _, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
        · simp at h2
        · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
          rcases hΓ₀ contrF h1 with h | hs
          · simp [contrF_eq, contrU_eq] at h
          · exact inS8_ne_contrF ha0 hs rfl
        · simp at h1
        · simp at h2
      by_cases hσ_in : σ ∈ Γ₀
      · exact isAxiom_base_sigma_inS8 ha0 hΓ₀ (Or.inl ⟨σ, hσ_at, hσ_in, by simp⟩)
      · have hsym_in : symEq sym' t' s' ∈ Γ₀ := by
          rcases hax1 with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
          · dsimp only at h2
            rcases Multiset.mem_cons.mp h2 with rfl | h2'
            · exact h1
            · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2'; subst h2'
              exact False.elim (hσ_in h1)
          · exact False.elim (hno0 (Or.inr (Or.inl ⟨ψ, hat, h1, h2⟩)))
          · simp at h1
          · simp at h2
        have hAt_in : A'.open₀ t' ∈ Γ₀ := by
          rcases hax2 with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
          · dsimp only at h2
            rcases Multiset.mem_cons.mp h2 with rfl | h2'
            · exact h1
            · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2'; subst h2'
              exact False.elim (hσ_in h1)
          · exact False.elim (hno0 (Or.inr (Or.inl ⟨ψ, hat, h1, h2⟩)))
          · simp at h1
          · simp at h2
        have hAs_s8 : InS8 a χ (A'.open₀ s') := by
          have hs1 : InS8 a χ (symEq sym' t' s') := (hΓ₀ _ hsym_in).resolve_left (by
            cases sym' <;> simp [contrU_eq])
          have hs2 : InS8 a χ (A'.open₀ t') := (hΓ₀ _ hAt_in).resolve_left (fun h ↦ by
            cases A' with
            | pred _ _ _ => simp [contrU_eq] at h
            | existsE _ => simp [contrU_eq] at h
            | eq _ _ => simp [contrU_eq] at h
            | _ => exact hA')
          exact inS8_subst hA' hs1 hs2
        exact isAxiom_base_sigma_inS8 ha0 (fun φ hφ ↦ (Multiset.mem_cons.mp hφ).elim
          (fun h ↦ Or.inr (h.symm ▸ hAs_s8)) (hΓ₀ φ)) hax3
  | @idRefl _ _ _ _ _ t hEt hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hax := derivableH_zero_iff.mp hp
      have ht_s8 : InS8 a χ (.eq t t) := by
        simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEt
        rcases hEt with h | h | h | h <;> cases h <;> simp [InS8]
      exact isAxiom_base_sigma_inS8 ha0 (fun φ hφ ↦ (Multiset.mem_cons.mp hφ).elim
        (fun h ↦ Or.inr (h ▸ ht_s8)) (hΓ₀ φ)) hax
  | @eIota _ _ _ _ _ ψ' b hEd hfr hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hax := derivableH_zero_iff.mp hp
      rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
        dsimp only at h1
        rcases Multiset.mem_cons.mp h1 with rfl | h1'
        · exact False.elim (hfr.2.2.2 (.eq (.param b) (.iota ψ')) (by simp) (by simp))
        · exact isAxiom_base_sigma_inS8 ha0 hΓ₀ (Or.inl ⟨_, hat, h1', by simp⟩)
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
        dsimp only at h1
        rcases Multiset.mem_cons.mp h1 with h | h1'
        · exact False.elim (hfr.2.1 contrF (by simp) (by rw [h]; simp))
        · exact isAxiom_base_sigma_inS8 ha0 hΓ₀ (Or.inr (Or.inl ⟨_, hat, h1', by simp⟩))
      · simp at h1
      · simp at h2
  | @ddGamma1 _ _ _ _ _ ψ' c hEq hEc _ =>
      injection hB with hG _ _ _; subst hG
      simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEc hEq
      have hc0 : c = 0 := by rcases hEc with h | h | h | h <;> cases h; rfl
      subst hc0
      rcases hEq with h | h | h | h <;> cases h; exact False.elim (ha0 rfl)
  | ddPi1 _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | @ddGamma2 _ _ _ _ _ ψ' b c hEq _ hEc _ _ =>
      injection hB with hG _ _ _; subst hG
      simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEc hEq
      have hc0 : c = 0 := by rcases hEc with h | h | h | h <;> cases h; rfl
      subst hc0
      rcases hEq with h | h | h | h <;> cases h; exact False.elim (ha0 rfl)
  | ddPi2 _ _ _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | @ddSigma _ _ _ _ Θ ψ' b c hEc hfr hp₁ hp₂ =>
      injection hB with hG hD hP hS; subst hG hD hP
      have hS0 : Θ = 0 := by
        have hsz := congrArg Multiset.card hS; simpa using hsz
      subst hS0
      have hax1 := derivableH_zero_iff.mp hp₁
      have hax2 := derivableH_zero_iff.mp hp₂
      have hψc : (ψ'.openParam c).toFormula ∈ Γ₀ := by
        rcases hax1 with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
        · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2; exact h1
        · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
          rcases hΓ₀ contrF h1 with h | hs
          · simp [contrF_eq, contrU_eq] at h
          · exact False.elim (inS8_ne_contrF ha0 hs rfl)
        · simp at h1
        · simp at h2
      have hψ_isE : ∃ t, ψ' = .existsE t := by
        simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψc
        rcases hψc with h | h | h | h
        · cases ψ' with
          | eq t₁ t₂ => simp at h
                        cases t₂ <;> simp at h
          | _ => simp at h
        · cases ψ' with
          | existsE t => exact ⟨t, rfl⟩
          | _ => simp at h
        · cases ψ' with
          | existsE t => exact ⟨t, rfl⟩
          | _ => simp at h
        · cases ψ' with
          | all α =>
              simp only [BaseFormula.openParam_all, BaseFormula.toFormula_all, contrU_eq,
                Formula.all.injEq] at h
              cases α with
              | imp _ β =>
                  simp only [BaseFormula.bind_imp, BaseFormula.toFormula_imp,
                    Formula.imp.injEq] at h
                  have h2 := h.2
                  cases β with
                  | eq _ t₂ =>
                      simp only [BaseFormula.bind_eq, BaseFormula.toFormula_eq,
                        Formula.eq.injEq] at h2
                      cases t₂ with
                      | param _ => simp at h2
                      | bvar i =>
                          cases i using Fin.cases with
                          | zero =>
                              simp at h2
                          | succ j =>
                              simp at h2
                  | _ => simp at h2
              | _ => simp at h
          | _ => simp [contrU_eq] at h
      rcases hψ_isE with ⟨t, rfl⟩
      exfalso
      rcases hax2 with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
        dsimp only at h1
        rcases Multiset.mem_cons.mp h1 with h | h1'
        · cases h
        · rcases Multiset.mem_cons.mp h1' with h | h1''
          · simp at h
          · exact hfr.1 _ h1'' (by simp)
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
        dsimp only at h1
        rcases Multiset.mem_cons.mp h1 with h | h1'
        · simp [contrF_eq] at h
        · rcases Multiset.mem_cons.mp h1' with h | h1''
          · simp [contrF_eq] at h
          · rcases hΓ₀ contrF h1'' with h | hs
            · simp [contrF_eq, contrU_eq] at h
            · exact inS8_ne_contrF ha0 hs rfl
      · simp at h1
      · simp at h2
  | @ddDelta _ _ Δ _ _ ψ' b c _ _ hp₁ _ =>
      injection hB with hG hD hP hS; subst hG hP hS
      rcases unpack_contrF_delta hD with ⟨rfl, rfl, rfl⟩
      have hax1 := derivableH_zero_iff.mp hp₁
      rcases hax1 with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
      · exact isAxiom_base_sigma_inS8 ha0 hΓ₀ (Or.inl ⟨ψ, hat, h1, h2⟩)
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
        simp [ddCtrBody_eq] at hat
      · simp at h1
      · simp at h2

private theorem not_derivableH_one_gamma_inS8 {a : ℕ} {χ : BaseFormula 1} (ha0 : a ≠ 0)
    (hχ_none : evalT false (fun _ ↦ false) Fin.elim0 (.iota χ) = none) {φ : Sentence}
    (hφ : InS8 a χ φ)
    (h : DerivableH .strong 1
      ⟨φ ::ₘ .eq (.param a) (.iota χ) ::ₘ .existsE (.iota χ) ::ₘ .existsE (.param 0) ::ₘ
        contrU ::ₘ 0, contrF ::ₘ 0, 0, 0⟩) : False := by
  let Γ₁ : Multiset Sentence :=
    φ ::ₘ .eq (.param a) (.iota χ) ::ₘ .existsE (.iota χ) ::ₘ .existsE (.param 0) ::ₘ contrU ::ₘ 0
  have hΓ₁ : ∀ ψ ∈ Γ₁, ψ = contrU ∨ InS8 a χ ψ := by
    intro ψ hψ
    simp only [Γ₁, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr hφ
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl rfl
  have hno_contrF : ∀ Γ', (∀ ψ ∈ Γ', ψ ≠ contrF) → ¬ IsAxiom ⟨Γ', contrF ::ₘ 0, 0, 0⟩ := by
    intro Γ' hne hax
    rcases hax with ⟨_, _, _, h2⟩ | ⟨ψ, _, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
    · simp at h2
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
      exact hne _ h1 rfl
    · simp at h1
    · simp at h2
  have hΓ₁_ne_F : ∀ ψ ∈ Γ₁, ψ ≠ contrF := fun ψ hψ ↦ (hΓ₁ ψ hψ).elim
    (fun heq ↦ by rw [heq]; simp [contrU_eq, contrF_eq]) (inS8_ne_contrF ha0)
  have hΓ₁_ne_comp : ∀ ψ ∈ Γ₁, (∀ α, ψ ≠ .neg α) ∧ (∀ α β, ψ ≠ .and α β) ∧
      (∀ α β, ψ ≠ .imp α β) := by
    intro ψ hψ
    rcases hΓ₁ ψ hψ with rfl | hs
    · simp [contrU_eq]
    · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hBase_ne_contrF : ∀ (α : BaseFormula 0), α.toFormula ≠ contrF := by
    intro α heq
    cases α with
    | eq t₁ t₂ =>
        simp [contrF_eq] at heq
        cases t₂ <;> simp at heq
    | _ => simp [contrF_eq] at heq
  generalize hB : (⟨Γ₁, contrF ::ₘ 0, 0, 0⟩ : Bisequent) = B at h
  cases h with
  | ax hax => subst hB; exact hno_contrF Γ₁ hΓ₁_ne_F hax
  | negGamma _ =>
      injection hB with hG _ _ _
      exact (hΓ₁_ne_comp _ (hG.symm ▸ Multiset.mem_cons_self _ _)).1 _ rfl
  | negDelta _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | negPi _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | negSigma _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | andGamma _ =>
      injection hB with hG _ _ _
      exact (hΓ₁_ne_comp _ (hG.symm ▸ Multiset.mem_cons_self _ _)).2.1 _ _ rfl
  | andDelta _ _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | andPiStrong _ _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | andSigmaStrong _ _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | andPiWeak hv _ _ _ => cases hv
  | andSigmaWeak hv _ _ _ => cases hv
  | impSigma _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | impPi _ _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | impDeltaStrong _ _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | impGammaStrong _ _ _ =>
      injection hB with hG _ _ _
      exact (hΓ₁_ne_comp _ (hG.symm ▸ Multiset.mem_cons_self _ _)).2.2 _ _ rfl
  | impDeltaWeak hv _ _ _ => cases hv
  | impGammaWeak hv _ _ _ => cases hv
  | allDelta _ _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | allSigma _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | @allGamma _ _ _ _ _ α b _ hAll hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hU : Formula.all α = contrU := by
        rcases hΓ₁ _ hAll with h | hs
        · exact h
        · rcases hs with h | h | h | h | h | h | h | h <;> cases h
      injection hU with _ hα; subst hα
      exact hno_contrF _ (fun ψ hψ ↦ (Multiset.mem_cons.mp hψ).elim
        (fun h ↦ by rw [h]; simp [contrF_eq])
        (hΓ₁_ne_F ψ)) (derivableH_zero_iff.mp hp)
  | allPi _ hAll _ => injection hB with _ _ hP _; subst hP; simp at hAll
  | existsGamma _ _ _ hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact hno_contrF _ (fun ψ hψ ↦ (Multiset.mem_cons.mp hψ).elim
        (fun h ↦ by rw [h]; simp [contrF_eq]) (hΓ₁_ne_F ψ)) (derivableH_zero_iff.mp hp)
  | existsSigma _ hA _ _ => injection hB with _ _ _ hS; subst hS; simp at hA
  | existsPi _ _ _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | @existsDelta _ _ _ _ _ A hR _ _ =>
      injection hB with _ hD _ _
      have hmem : A ∈ contrF ::ₘ 0 := hD.symm ▸ Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      subst hmem; exact hR
  | eTr1 _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | eTr2 _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | @idSubst _ _ _ _ _ A' t' s' sym' hA' h₁ h₂ h₃ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hax1 := derivableH_zero_iff.mp h₁
      have hax2 := derivableH_zero_iff.mp h₂
      have hax3 := derivableH_zero_iff.mp h₃
      have hsym_s8 : InS8 a χ (symEq sym' t' s') := isAxiom_base_sigma_inS8 ha0 hΓ₁ hax1
      have hAt_s8 : InS8 a χ (A'.open₀ t') := isAxiom_base_sigma_inS8 ha0 hΓ₁ hax2
      have hAs_ne := inS8_ne_contrF ha0 (inS8_subst hA' hsym_s8 hAt_s8)
      exact hno_contrF _ (fun ψ hψ ↦ (Multiset.mem_cons.mp hψ).elim
        (fun h ↦ h ▸ hAs_ne) (hΓ₁_ne_F ψ)) hax3
  | @idRefl _ _ _ _ _ t _ hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact hno_contrF _ (fun ψ hψ ↦ (Multiset.mem_cons.mp hψ).elim
        (fun h ↦ by
          rw [h]; intro heq; simp only [contrF_eq] at heq
          injection heq with _ h1 h2; rw [h1] at h2; cases h2)
        (hΓ₁_ne_F ψ)) (derivableH_zero_iff.mp hp)
  | @eIota _ _ _ _ _ ψ' b _ hfr hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact hno_contrF _ (fun ψ hψ ↦ (Multiset.mem_cons.mp hψ).elim
        (fun h ↦ fun hc ↦ hfr.2.1 contrF (by simp) (by rw [← hc, h]; simp))
        (hΓ₁_ne_F ψ)) (derivableH_zero_iff.mp hp)
  | @ddGamma1 _ _ _ _ _ ψ' c _ _ hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact hno_contrF _ (fun ψ hψ ↦ (Multiset.mem_cons.mp hψ).elim
        (fun h ↦ h ▸ hBase_ne_contrF _) (hΓ₁_ne_F ψ)) (derivableH_zero_iff.mp hp)
  | ddPi1 _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | @ddGamma2 _ _ _ _ _ ψ' b c hEq _ _ hp₁ _ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hψ' : ψ' = χ := by
        rcases hΓ₁ _ hEq with h | hs
        · simp [contrU_eq] at h
        · rcases hs with h | h | h | h | h | h | h | h
          · simp only [Formula.eq.injEq, Term.iota.injEq] at h; exact h.2
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
      subst ψ'
      have hax1 := derivableH_zero_iff.mp hp₁
      have hmem : (χ.openParam b).toFormula ∈ Γ₁ := by
        rcases hax1 with ⟨ψ, _, h1, h2⟩ | ⟨ψ, _, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
        · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2; exact h1
        · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
          exact False.elim (hΓ₁_ne_F _ h1 rfl)
        · simp at h1
        · simp at h2
      have hbf_f : evalBF false (fun _ ↦ false) (fun _ ↦ false) χ = false := by
        simp only [evalT_iota] at hχ_none
        by_cases hdd : χ = ddCtrBody
        · exfalso; subst hdd
          rcases hΓ₁ _ hmem with h | hs
          · simp [ddCtrBody_eq, contrU_eq] at h
          · rcases hs with h | h | h | h | h | h | h | h <;>
              simp [ddCtrBody_eq] at h
        · simp only [hdd, ↓reduceIte, Bool.false_eq_true] at hχ_none
          split at hχ_none
          · cases hχ_none
          · exact Bool.eq_false_iff.mpr (by assumption)
      have hev_f : evalV false (fun _ ↦ false) Fin.elim0 (χ.openParam b).toFormula = .f := by
        rw [evalV_toFormula, BaseFormula.openParam_eq_bind, evalBF_bind]
        have hfn : (fun _ : Fin 1 ↦ evalBT false (fun _ ↦ false) Fin.elim0 (.param b)) =
            (fun _ ↦ false) := rfl
        rw [hfn, hbf_f]; rfl
      rcases hΓ₁ _ hmem with h | hs
      · rw [h] at hev_f; simp [contrU_eq] at hev_f
      · rcases hs with h | h | h | h | h | h | h | h
        · rw [h] at hev_f; simp [hχ_none] at hev_f
        · rw [h] at hev_f; simp [hχ_none] at hev_f
        · cases χ with
          | existsE t => cases t <;> simp at h
          | _ => simp at h
        · rw [h] at hev_f; simp at hev_f
        · rw [h] at hev_f; simp at hev_f
        · rw [h] at hev_f; simp at hev_f
        · rw [h] at hev_f; simp at hev_f
        · rw [h] at hev_f; simp [hχ_none] at hev_f
  | ddPi2 _ _ _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | ddSigma _ _ _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | @ddDelta _ _ Δ _ _ ψ' b c _ _ hp₁ _ =>
      injection hB with hG hD hP hS; subst hG hP hS
      rcases unpack_contrF_delta hD with ⟨rfl, rfl, rfl⟩
      have hax1 := derivableH_zero_iff.mp hp₁
      rcases hax1 with ⟨_, _, _, h2⟩ | ⟨_, hat, _, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h2⟩
      · simp at h2
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h2; subst h2
        simp [ddCtrBody_eq] at hat
      · simp at h1
      · simp at h2

private theorem bad_eIota_M1 {a : ℕ} {χ : BaseFormula 1} (ha0 : a ≠ 0) (haχ : a ∉ χ.params)
    (hχ_none : evalT false (fun _ ↦ false) Fin.elim0 (.iota χ) = none) :
    Bad false 1 (fun _ ↦ false)
      ⟨.eq (.param a) (.iota χ) ::ₘ .existsE (.iota χ) ::ₘ .existsE (.param 0) ::ₘ contrU ::ₘ 0,
        contrF ::ₘ 0, 0, 0⟩ := by
  refine ⟨by omega, fun φ hφ ↦ ?_, fun φ hφ ↦ by simp at hφ, fun φ hφ ↦ ?_,
    fun φ hφ ↦ by simp at hφ⟩
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · refine ⟨trivial, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, a, χ, rfl, hχ_none,
        by simp [contrF_eq, ha0], by simp, fun _ ↦ ⟨fun χ' hχ' ha' ↦ ?_, fun χ' hχ' ha' ↦ ?_,
          fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩⟩)))⟩
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ'
        rcases hχ' with rfl | rfl | rfl | rfl
        · rfl
        · exact False.elim (haχ (by simpa using ha'))
        · exact False.elim (ha0 (by simpa using ha'))
        · exact False.elim (by simp [contrU_eq, ddCtrBody_eq, ha0] at ha')
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ'; subst hχ'
        simp [contrF_eq, ddCtrBody_eq, ha0] at ha'
    · exact ⟨trivial, Or.inr (Or.inl ⟨by omega, χ, rfl, hχ_none⟩)⟩
    · exact ⟨trivial, Or.inl (by simp)⟩
    · exact ⟨⟨trivial, trivial⟩,
        Or.inl (by simp [contrU_eq])⟩
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
    exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
      Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩

/-- After an `(E ι)` step at height `2`, the resulting bisequent is not derivable at height `2`. -/
theorem not_derivableH_two_eIota {a : ℕ} {χ : BaseFormula 1} (ha0 : a ≠ 0)
    (haχ : a ∉ χ.params) (hχ_none : evalT false (fun _ ↦ false) Fin.elim0 (.iota χ) = none)
    (h : DerivableH .strong 2
      ⟨.eq (.param a) (.iota χ) ::ₘ .existsE (.iota χ) ::ₘ .existsE (.param 0) ::ₘ contrU ::ₘ 0,
        contrF ::ₘ 0, 0, 0⟩) : False := by
  let Γ₀ : Multiset Sentence :=
    .eq (.param a) (.iota χ) ::ₘ .existsE (.iota χ) ::ₘ .existsE (.param 0) ::ₘ contrU ::ₘ 0
  have hB1 := bad_eIota_M1 ha0 haχ hχ_none
  have hΓ₀_ne_comp : ∀ ψ ∈ Γ₀, (∀ α, ψ ≠ .neg α) ∧ (∀ α β, ψ ≠ .and α β) ∧
      (∀ α β, ψ ≠ .imp α β) ∧ ¬ ψ.IsRegularAtom := by
    intro ψ hψ
    simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl <;> simp [contrU_eq]
  generalize hB : (⟨Γ₀, contrF ::ₘ 0, 0, 0⟩ : Bisequent) = B at h
  cases h with
  | ax hax => subst hB; exact bad_not_axiom hB1 hax
  | negGamma _ =>
      injection hB with hG _ _ _
      exact (hΓ₀_ne_comp _ (hG.symm ▸ Multiset.mem_cons_self _ _)).1 _ rfl
  | negDelta _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | negPi _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | negSigma _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | andGamma _ =>
      injection hB with hG _ _ _
      exact (hΓ₀_ne_comp _ (hG.symm ▸ Multiset.mem_cons_self _ _)).2.1 _ _ rfl
  | andDelta _ _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | andPiStrong _ _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | andSigmaStrong _ _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | andPiWeak hv _ _ _ => cases hv
  | andSigmaWeak hv _ _ _ => cases hv
  | impSigma _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | impPi _ _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | impDeltaStrong _ _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | impGammaStrong _ _ _ =>
      injection hB with hG _ _ _
      exact (hΓ₀_ne_comp _ (hG.symm ▸ Multiset.mem_cons_self _ _)).2.2.1 _ _ rfl
  | impDeltaWeak hv _ _ _ => cases hv
  | impGammaWeak hv _ _ _ => cases hv
  | allDelta _ _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | allSigma _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | @allGamma _ _ _ _ _ α b hEb hAll hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hU : Formula.all α = contrU := by
        simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hAll
        rcases hAll with h | h | h | h <;> first | exact h | cases h
      have hb0 : b = 0 := by
        simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEb
        rcases hEb with h | h | h | h <;> cases h; rfl
      injection hU with _ hα; subst hα hb0
      refine bad_not_derivableH (isM2 := false) hp (by omega)
        (env := fun _ ↦ false) ⟨fun h ↦ by omega, fun φ hφ ↦ ?_, fun _ h ↦ by simp at h,
          fun φ hφ ↦ by
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
            exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
              Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩,
          fun _ h ↦ by simp at h⟩
      dsimp only at hφ
      rcases Multiset.mem_cons.mp hφ with rfl | hφ'
      · exact ⟨⟨trivial, trivial⟩, Or.inl (by
          simp)⟩
      have ⟨hn, hc⟩ := hB1.2.1 φ hφ'; refine ⟨hn, ?_⟩
      rcases hc with h1 | h2 | h3 | ⟨hk, a', ψ', rfl, htn, hnd, hns, hfrEq⟩ | ⟨_, rfl, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a', ψ', rfl, htn, hnd, hns, fun _ ↦
          ⟨fun χ' hχ' ha' ↦ by
            dsimp only at hχ'
            rcases Multiset.mem_cons.mp hχ' with rfl | hχ''
            · have ha'0 : a' = a := by
                simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ'
                rcases hφ' with h | h | h | h <;> cases h; rfl
              subst ha'0
              exact False.elim (by
                simp [ddCtrBody_eq, ha0] at ha')
            · exact (hfrEq rfl).1 χ' hχ'' ha',
          (hfrEq rfl).2⟩⟩)))
      · exact False.elim ((hΓ₀_ne_comp _ hφ').1 _ rfl)
  | allPi _ hAll _ => injection hB with _ _ hP _; subst hP; simp at hAll
  | existsGamma hR hA _ _ =>
      injection hB with hG _ _ _; subst hG; exact (hΓ₀_ne_comp _ hA).2.2.2 hR
  | existsSigma _ hA _ _ => injection hB with _ _ _ hS; subst hS; simp at hA
  | existsPi _ _ _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | @existsDelta _ _ _ _ _ A hR _ _ =>
      injection hB with _ hD _ _
      have hmem : A ∈ contrF ::ₘ 0 := hD.symm ▸ Multiset.mem_cons_self _ _
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      subst hmem; exact hR
  | eTr1 _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | eTr2 _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | @idSubst _ _ _ _ _ A t s sym hA h₁ h₂ h₃ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hAt_atom : (A.open₀ t).IsAtomic := by
        cases A with
        | pred _ _ _ => trivial
        | existsE _ => trivial
        | eq _ _ => trivial
        | _ => exact hA
      have hsym_s8 := derivableH_one_sigma_inS8 ha0 (by cases sym <;> trivial) h₁
      have hAt_s8 := derivableH_one_sigma_inS8 ha0 hAt_atom h₂
      exact not_derivableH_one_gamma_inS8 ha0 hχ_none (inS8_subst hA hsym_s8 hAt_s8) h₃
  | @idRefl _ _ _ _ _ t hEt hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have ht_cases : t = .iota χ ∨ t = .param 0 := by
        simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEt
        rcases hEt with h | h | h | h
        · cases h
        · simp only [Formula.existsE.injEq] at h; exact Or.inl h
        · simp only [Formula.existsE.injEq] at h; exact Or.inr h
        · cases h
      have hnew_noa : a ∉ (Formula.eq t t : Sentence).params := by
        rcases ht_cases with rfl | rfl
        · simp [haχ]
        · simp [ha0]
      refine bad_not_derivableH (isM2 := false) hp (by omega)
        (env := fun _ ↦ false) ⟨fun h ↦ by omega, fun φ hφ ↦ ?_, fun _ h ↦ by simp at h,
          fun φ hφ ↦ by
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
            exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
              Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩,
          fun _ h ↦ by simp at h⟩
      dsimp only at hφ
      rcases Multiset.mem_cons.mp hφ with rfl | hφ'
      · rcases ht_cases with rfl | rfl
        · exact ⟨trivial, Or.inr (Or.inr (Or.inl ⟨by omega, χ, rfl, hχ_none⟩))⟩
        · exact ⟨trivial, Or.inl (by simp)⟩
      have ⟨hn, hc⟩ := hB1.2.1 φ hφ'; refine ⟨hn, ?_⟩
      rcases hc with h1 | h2 | h3 | ⟨hk, a', ψ', rfl, htn, hnd, hns, hfrEq⟩ | ⟨_, rfl, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · have ha'a : a' = a := by
          simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ'
          rcases hφ' with h | h | h | h <;> cases h; rfl
        subst ha'a
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a', ψ', rfl, htn, hnd, hns, fun _ ↦
          ⟨fun χ' hχ' ha' ↦ by
            dsimp only at hχ'
            rcases Multiset.mem_cons.mp hχ' with rfl | hχ''
            · exact False.elim (hnew_noa ha')
            · exact (hfrEq rfl).1 χ' hχ'' ha',
           (hfrEq rfl).2⟩⟩)))
      · exact False.elim ((hΓ₀_ne_comp _ hφ').1 _ rfl)
  | @eIota _ _ _ _ _ ψ' b hEd hfr hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hψ' : ψ' = χ := by
        simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEd
        rcases hEd with h | h | h | h
        · cases h
        · simp only [Formula.existsE.injEq, Term.iota.injEq] at h; exact h
        · cases h
        · cases h
      subst ψ'
      have hba : b ≠ a := fun h ↦ hfr.1 (.eq (.param a) (.iota χ)) (by simp [Γ₀]) (by simp [h])
      have hb0 : b ≠ 0 := fun h ↦ hfr.2.1 contrF (by simp [contrF_eq]) (by simp [contrF_eq, h])
      refine bad_not_derivableH (isM2 := false) hp (by omega)
        (env := fun _ ↦ false) ⟨fun h ↦ by omega, fun φ hφ ↦ ?_, fun _ h ↦ by simp at h,
          fun φ hφ ↦ by
            simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
            exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
              Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩,
          fun _ h ↦ by simp at h⟩
      dsimp only at hφ
      rcases Multiset.mem_cons.mp hφ with rfl | hφ'
      · exact ⟨trivial, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, b, χ, rfl, hχ_none,
          by simp [contrF_eq, hb0], by simp, fun _ ↦
          ⟨fun χ' hχ' hb' ↦ (Multiset.mem_cons.mp hχ').elim id
            (fun h'' ↦ False.elim (hfr.1 χ' h'' hb')),
           hfr.2.1, hfr.2.2.1, hfr.2.2.2⟩⟩)))⟩
      have ⟨hn, hc⟩ := hB1.2.1 φ hφ'; refine ⟨hn, ?_⟩
      rcases hc with h1 | h2 | h3 | ⟨hk, a', ψ', rfl, htn, hnd, hns, hfrEq⟩ | ⟨_, rfl, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · have ha'a : a' = a := by
          simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ'
          rcases hφ' with h | h | h | h <;> cases h; rfl
        subst ha'a
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, a', ψ', rfl, htn, hnd, hns, fun _ ↦
          ⟨fun χ' hχ' ha' ↦ by
            dsimp only at hχ'
            rcases Multiset.mem_cons.mp hχ' with rfl | hχ''
            · exact False.elim (by simp [hba.symm, haχ] at ha')
            · exact (hfrEq rfl).1 χ' hχ'' ha',
           (hfrEq rfl).2⟩⟩)))
      · exact False.elim ((hΓ₀_ne_comp _ hφ').1 _ rfl)
  | @ddGamma1 _ _ _ _ _ ψ' c hEq hEc _ =>
      injection hB with hG _ _ _; subst hG
      simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEc hEq
      have hc0 : c = 0 := by rcases hEc with h | h | h | h <;> cases h; rfl
      subst hc0
      rcases hEq with h | h | h | h <;> cases h; exact ha0 rfl
  | ddPi1 _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | @ddGamma2 _ _ _ _ _ ψ' b c hEq _ hEc _ _ =>
      injection hB with hG _ _ _; subst hG
      simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEc hEq
      have hc0 : c = 0 := by rcases hEc with h | h | h | h <;> cases h; rfl
      subst hc0
      rcases hEq with h | h | h | h <;> cases h; exact ha0 rfl
  | ddPi2 _ _ _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | ddSigma _ _ _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | @ddDelta _ _ Δ _ _ ψ' b c _ hfr _ hp₂ =>
      injection hB with hG hD hP hS; subst hG hP hS
      rcases unpack_contrF_delta hD with ⟨rfl, rfl, rfl⟩
      have hb0 : b ≠ 0 := fun h ↦ hfr.2.1 contrF (by simp [contrF_eq]) (by simp [contrF_eq, h])
      have hba : b ≠ a := fun h ↦ hfr.1 (.eq (.param a) (.iota χ)) (by simp [Γ₀]) (by simp [h])
      let env0 : ℕ → Bool := fun x ↦ decide (x = b)
      cases htv : evalT true env0 Fin.elim0 (.iota χ) with
      | some d =>
          let env' := Function.update env0 a d
          have he0 : env' 0 = false := by
            simp [env', Function.update_of_ne ha0.symm, env0, hb0.symm]
          have heb : env' b = true := by
            simp [env', Function.update_of_ne hba, env0]
          have htv' : evalT true env' Fin.elim0 (.iota χ) = some d := by
            rw [evalT_congr (.iota χ) (fun x hx ↦
              Function.update_of_ne (fun h ↦ haχ (by subst h; simpa using hx)) d env0)]
            exact htv
          refine bad_not_derivableH (isM2 := true) hp₂ (by omega) (env := env')
            ⟨by omega, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ by simp at hφ⟩
          · simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ
            rcases hφ with rfl | rfl | rfl | rfl | rfl
            · exact ⟨trivial, Or.inl (by simp)⟩
            · exact ⟨trivial, Or.inl (by
                simp only [evalV_eq, htv']; simp [env'])⟩
            · exact ⟨trivial, Or.inl (by simp [htv'])⟩
            · exact ⟨trivial, Or.inl (by simp)⟩
            · exact ⟨⟨trivial, trivial⟩, Or.inl (by
                simp [contrU_eq, he0])⟩
          · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
            exact ⟨noIotaExists_toFormula _, Or.inl (by
              simp [ddCtrBody_eq])⟩
          · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
            exact ⟨trivial, (by rintro ⟨_, h, _⟩; cases h),
              Or.inl (by simp [heb, he0])⟩
      | none =>
          have he0 : env0 0 = false := decide_eq_false hb0.symm
          refine bad_not_derivableH (isM2 := true) hp₂ (by omega) (env := env0)
            ⟨by omega, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ by simp at hφ⟩
          · simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ
            rcases hφ with rfl | rfl | rfl | rfl | rfl
            · exact ⟨trivial, Or.inl (by simp)⟩
            · refine ⟨trivial, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, a, χ, rfl, htv,
                by simp, by simp, fun _ ↦ ⟨fun χ' hχ' ha' ↦ ?_, fun χ' hχ' ha' ↦ ?_,
                  fun χ' hχ' ha' ↦ ?_, fun _ h ↦ by simp at h⟩⟩)))⟩
              · simp only [Γ₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ'
                rcases hχ' with rfl | rfl | rfl | rfl | rfl
                · exact False.elim (hba (by simpa using ha' : a = b).symm)
                · rfl
                · exact False.elim (haχ (by simpa using ha'))
                · exact False.elim (ha0 (by simpa using ha'))
                · exact False.elim (by simp [contrU_eq, ddCtrBody_eq, ha0] at ha')
              · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ'; subst hχ'
                simp [hba.symm, ha0] at ha'
              · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ'; subst hχ'
                simp [ddCtrBody_eq, hba.symm] at ha'
            · exact ⟨trivial, Or.inr (Or.inl ⟨by omega, χ, rfl, htv⟩)⟩
            · exact ⟨trivial, Or.inl (by simp)⟩
            · exact ⟨⟨trivial, trivial⟩, Or.inl (by
                simp [contrU_eq, env0, he0])⟩
          · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
            exact ⟨noIotaExists_toFormula _, Or.inl (by
              simp [ddCtrBody_eq])⟩
          · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
            exact ⟨trivial, (by rintro ⟨_, h, _⟩; cases h),
              Or.inl (by simp [env0, he0])⟩

end ContractionAux

end Papers.arxiv_2412_01712

end
