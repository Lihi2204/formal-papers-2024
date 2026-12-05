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

public import Papers.arxiv_2412_01712.ContractionFinite
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Counterexample to Height-Preserving `(⇒ C |)` in Lemma 6

This module proves that height-preserving admissibility of the left-succedent contraction rule
`(⇒ C |)` claimed in Lemma 6 (`main.tex:731-733`) of Indrzejczak and Petrukhin
(`arXiv:2412.01712`) fails in strong Kleene (`K₃`): `contrB₂` is derivable at height `4`
(`derivableH_contrB₂`), while its contracted counterpart `contrB` is not derivable at height `4`.

## Main results

- `not_hp_contrDelta`: `DerivableH .strong 4 contrB₂ ∧ ¬ DerivableH .strong 4 contrB`.
-/

public section

namespace Papers.arxiv_2412_01712

open ContractionAux

private theorem not_derivableH_three_contrB_add {φ : Sentence}
    (hφ_cases : (∃ c, φ = selfEq c) ∨
      (∃ χ, φ = .existsE (.iota χ) ∧ evalT false (fun _ ↦ false) Fin.elim0 (.iota χ) = none) ∨
      (∃ χ, φ = .eq (.iota χ) (.iota χ) ∧ evalT false (fun _ ↦ false) Fin.elim0 (.iota χ) = none))
    (h : DerivableH .strong 3
      ⟨φ ::ₘ .existsE (.param 0) ::ₘ contrU ::ₘ 0, contrF ::ₘ 0, 0, 0⟩) : False := by
  let Γ₃ : Multiset Sentence := φ ::ₘ .existsE (.param 0) ::ₘ contrU ::ₘ 0
  have hB2 : Bad false 2 (fun _ ↦ false) ⟨Γ₃, contrF ::ₘ 0, 0, 0⟩ := by
    refine ⟨fun h ↦ by omega, fun ψ hψ ↦ ?_, fun _ h ↦ by simp at h, fun ψ hψ ↦ ?_,
      fun _ h ↦ by simp at h⟩
    · simp only [Γ₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · rcases hφ_cases with ⟨c, rfl⟩ | ⟨χ, rfl, htn⟩ | ⟨χ, rfl, htn⟩
        · exact ⟨trivial, Or.inl (by simp)⟩
        · exact ⟨trivial, Or.inr (Or.inl ⟨by omega, χ, rfl, htn⟩)⟩
        · exact ⟨trivial, Or.inr (Or.inr (Or.inl ⟨by omega, χ, rfl, htn⟩))⟩
      · exact ⟨trivial, Or.inl (by simp)⟩
      · exact ⟨⟨trivial, trivial⟩,
          Or.inl (by simp [contrU_eq])⟩
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ; subst hψ
      exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
        Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩
  have hC2 : StepClean false 2 (fun _ ↦ false) ⟨Γ₃, contrF ::ₘ 0, 0, 0⟩ := by
    refine ⟨by omega, fun h ↦ by omega, fun h ↦ by omega, fun _ c ↦ ⟨?_, by simp⟩,
      fun h ↦ by omega⟩
    simp [contrF_eq, nnSelfEq]
  have hΓ₃_ne_comp : ∀ ψ ∈ Γ₃, (∀ α, ψ ≠ .neg α) ∧ (∀ α β, ψ ≠ .and α β) ∧
      (∀ α β, ψ ≠ .imp α β) := by
    intro ψ hψ
    simp only [Γ₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · rcases hφ_cases with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp [selfEq_eq]
    · simp
    · simp [contrU_eq]
  generalize hB : (⟨Γ₃, contrF ::ₘ 0, 0, 0⟩ : Bisequent) = B at h
  cases h with
  | ax hax => subst hB; exact bad_not_axiom hB2 hax
  | negGamma _ =>
      injection hB with hG _ _ _
      exact (hΓ₃_ne_comp _ (hG.symm ▸ Multiset.mem_cons_self _ _)).1 _ rfl
  | negDelta _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | negPi _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | negSigma _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | andGamma _ =>
      injection hB with hG _ _ _
      exact (hΓ₃_ne_comp _ (hG.symm ▸ Multiset.mem_cons_self _ _)).2.1 _ _ rfl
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
      exact (hΓ₃_ne_comp _ (hG.symm ▸ Multiset.mem_cons_self _ _)).2.2 _ _ rfl
  | impDeltaWeak hv _ _ _ => cases hv
  | impGammaWeak hv _ _ _ => cases hv
  | allDelta _ _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | allSigma _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | @allGamma _ _ _ _ _ α b _ hAll hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have ⟨hno, hc⟩ := hB2.2.1 (.all α) hAll
      rcases hc with ht | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩
      · exact bad_not_derivableH (isM2 := false) hp (by omega)
          (bad_addGamma_t hB2 hC2 (noIotaExists_openParam b α hno) (evalV_all_eq_t b ht)).1
      · cases h
      · cases h
      · cases h
      · cases h
  | allPi _ hAll _ => injection hB with _ _ hP _; subst hP; simp at hAll
  | @existsGamma _ _ _ _ _ A t _ _ _ hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      cases htv : evalT false (fun _ ↦ false) Fin.elim0 t with
      | some d =>
          exact bad_not_derivableH (isM2 := false) hp (by omega)
            (bad_addGamma_t (φ := .existsE t) hB2 hC2 trivial (by simp [htv])).1
      | none =>
          cases t with
          | param _ => simp at htv
          | bvar i => exact Fin.elim0 i
          | iota ψ =>
              exact bad_not_derivableH (isM2 := false) hp (by omega)
                (bad_addGamma_existsIota (by omega) hB2 hC2 htv)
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
      have hno_true : ∀ u : ClosedTerm, NoIotaExists true (A.open₀ u) := fun u ↦ by
        cases A with
        | pred _ _ _ => trivial
        | existsE _ => trivial
        | eq _ _ => trivial
        | _ => exact False.elim hA
      have hno_u_G : ∀ ψ ∈ Γ₃,
          ¬ (∃ χ', ψ = .eq (.iota χ') (.iota χ') ∧
              evalT false (fun _ ↦ false) Fin.elim0 (.iota χ') = none) →
          evalV false (fun _ ↦ false) Fin.elim0 ψ ≠ .u := by
        intro ψ hψ hne'
        simp only [Γ₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
        rcases hψ with rfl | rfl | rfl
        · rcases hφ_cases with ⟨_, rfl⟩ | ⟨_, rfl, htn⟩ | ⟨χ', rfl, htn⟩
          · simp
          · simp [htn]
          · exact False.elim (hne' ⟨χ', rfl, htn⟩)
        · simp
        · simp [contrU_eq]
      have hhandle_eq : evalT false (fun _ ↦ false) Fin.elim0 t =
          evalT false (fun _ ↦ false) Fin.elim0 s →
          (t = s ∨ (evalT false (fun _ ↦ false) Fin.elim0 t).isSome = true) → False := by
        intro hts_val hts_or
        have hAeq := evalV_open₀_eq (isM2 := false) (fun _ ↦ false) hts_val A
        cases hevA : evalV false (fun _ ↦ false) Fin.elim0 (A.open₀ t) with
        | t =>
            exact bad_not_derivableH (isM2 := false) h₃ (by omega)
              (bad_addGamma_t hB2 hC2 (hno_true s) (hAeq.symm.trans hevA)).1
        | f =>
            cases hAt : A.open₀ t with
            | existsE u =>
                cases u with
                | param _ => rw [hAt] at hevA; simp at hevA
                | bvar i => exact Fin.elim0 i
                | iota ψ =>
                    have htn : evalT false (fun _ ↦ false) Fin.elim0 (.iota ψ) = none := by
                      rw [hAt] at hevA
                      cases h' : evalT false (fun _ ↦ false) Fin.elim0 (.iota ψ) <;>
                        simp [h'] at hevA; rfl
                    have hAs : A.open₀ s = .existsE (.iota ψ) := by
                      rcases hts_or with rfl | hts_some
                      · exact hAt
                      · cases A with
                        | existsE v =>
                            cases v with
                            | param _ => simp at hAt
                            | bvar _ =>
                                simp only [Formula.open₀_existsE, Term.bind_bvar] at hAt
                                injection hAt with _ htu; rw [htu, htn] at hts_some; cases hts_some
                            | iota _ =>
                                simp only [Formula.open₀_existsE, Term.bind_iota] at hAt ⊢
                                exact hAt
                        | _ => simp at hAt
                    have h3' := bad_addGamma_existsIota (by omega) hB2 hC2 htn
                    rw [← hAs] at h3'; exact bad_not_derivableH (isM2 := false) h₃ (by omega) h3'
            | pred _ _ _ =>
                exact bad_not_derivableH (isM2 := false) h₂ (by omega)
                  (bad_addSigma_f hB2 hC2 (by rw [hAt]; trivial) hevA).1
            | eq _ _ =>
                exact bad_not_derivableH (isM2 := false) h₂ (by omega)
                  (bad_addSigma_f hB2 hC2 (by rw [hAt]; trivial) hevA).1
            | _ => rw [hAt] at hAt_atom; exact hAt_atom
        | u =>
            by_cases hne : ∃ ψ, A.open₀ t = .eq (.iota ψ) (.iota ψ) ∧
                evalT false (fun _ ↦ false) Fin.elim0 (.iota ψ) = none
            · rcases hne with ⟨ψ, hAt, htn⟩
              have hAs : A.open₀ s = .eq (.iota ψ) (.iota ψ) := by
                rcases hts_or with rfl | hts_some
                · exact hAt
                · cases A with
                  | eq v₁ v₂ =>
                      simp only [Formula.open₀_eq] at hAt ⊢
                      injection hAt with _ hv1 hv2
                      have hfix : ∀ v : Term 1, v.bind (fun _ ↦ t) = .iota ψ → v = .iota ψ := by
                        intro v hv; cases v with
                        | param _ => simp at hv
                        | bvar _ =>
                            simp only [Term.bind_bvar] at hv
                            rw [hv, htn] at hts_some; cases hts_some
                        | iota _ => simp only [Term.bind_iota, Term.iota.injEq] at hv; rw [hv]
                      rw [hfix v₁ hv1, hfix v₂ hv2]; rfl
                  | _ => simp at hAt
              have h3' := bad_addGamma_eqIotaIota (by omega) hB2 hC2 htn
              rw [← hAs] at h3'; exact bad_not_derivableH (isM2 := false) h₃ (by omega) h3'
            · have hno : NoIotaExists false (A.open₀ t) := by
                cases hAt : A.open₀ t with
                | pred _ _ _ => trivial | eq _ _ => trivial
                | existsE u =>
                    rw [hAt] at hevA
                    cases h' : evalT false (fun _ ↦ false) Fin.elim0 u <;>
                      simp [h'] at hevA
                | _ => rw [hAt] at hAt_atom; exact False.elim hAt_atom
              exact bad_not_derivableH (isM2 := false) h₂ (by omega)
                (bad_addSigma_u hB2 hC2 hAt_atom hno hne hevA
                  (fun hm ↦ hno_u_G _ hm hne hevA) (by simp))
      by_cases hts_eq : t = s
      · exact hhandle_eq (by rw [hts_eq]) (Or.inl hts_eq)
      · have hsym_ne : ¬ (∃ ψ, symEq sym t s = .eq (.iota ψ) (.iota ψ) ∧
            evalT false (fun _ ↦ false) Fin.elim0 (.iota ψ) = none) := by
          rintro ⟨ψ, heq, _⟩
          cases sym <;> simp only [symEq_false, symEq_true, Formula.eq.injEq] at heq
          · exact hts_eq (heq.1.trans heq.2.symm)
          · exact hts_eq (heq.2.trans heq.1.symm)
        cases hev : evalV false (fun _ ↦ false) Fin.elim0 (symEq sym t s) with
        | f =>
            exact bad_not_derivableH (isM2 := false) h₁ (by omega)
              (bad_addSigma_f hB2 hC2 (by cases sym <;> trivial) hev).1
        | u =>
            exact bad_not_derivableH (isM2 := false) h₁ (by omega)
              (bad_addSigma_u hB2 hC2 (by cases sym <;> trivial) (by cases sym <;> trivial)
                hsym_ne hev (fun hm ↦ hno_u_G _ hm hsym_ne hev) (by simp))
        | t =>
            have hts_val : evalT false (fun _ ↦ false) Fin.elim0 t =
                evalT false (fun _ ↦ false) Fin.elim0 s := by
              cases sym <;> cases h1 : evalT false (fun _ ↦ false) Fin.elim0 t <;>
                cases h2 : evalT false (fun _ ↦ false) Fin.elim0 s <;>
                simp [h1, h2] at hev ⊢ <;> simp [hev]
            have ht_some : (evalT false (fun _ ↦ false) Fin.elim0 t).isSome = true := by
              cases sym <;> cases h1 : evalT false (fun _ ↦ false) Fin.elim0 t <;>
                cases h2 : evalT false (fun _ ↦ false) Fin.elim0 s <;>
                simp [h1, h2] at hev ⊢
            exact hhandle_eq hts_val (Or.inr ht_some)
  | @idRefl _ _ _ _ _ t _ hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      cases htv : evalT false (fun _ ↦ false) Fin.elim0 t with
      | some d =>
          exact bad_not_derivableH (isM2 := false) hp (by omega)
            (bad_addGamma_t (φ := .eq t t) hB2 hC2 trivial (by simp [htv])).1
      | none =>
          cases t with
          | param _ => simp at htv
          | bvar i => exact Fin.elim0 i
          | iota ψ =>
              exact bad_not_derivableH (isM2 := false) hp (by omega)
                (bad_addGamma_eqIotaIota (by omega) hB2 hC2 htv)
  | @eIota _ _ _ _ _ ψ' a hEd hfr hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rcases hφ_cases with ⟨c, rfl⟩ | ⟨χ, rfl, hχ_none⟩ | ⟨χ, rfl, _⟩
      · simp only [Γ₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEd
        rcases hEd with h | h | h <;> cases h
      · have hψ' : ψ' = χ := by
          simp only [Γ₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEd
          rcases hEd with h | h | h
          · simp only [Formula.existsE.injEq, Term.iota.injEq] at h; exact h
          · cases h
          · cases h
        subst ψ'
        have ha0 : a ≠ 0 := fun h ↦ hfr.2.1 contrF (by simp [contrF_eq]) (by simp [contrF_eq, h])
        have haχ : a ∉ χ.params := fun h ↦
          hfr.1 (.existsE (.iota χ)) (by simp [Γ₃]) (by simpa using h)
        exact not_derivableH_two_eIota ha0 haχ hχ_none hp
      · simp only [Γ₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEd
        rcases hEd with h | h | h <;> cases h
  | ddGamma1 hEq _ _ =>
      injection hB with hG _ _ _; subst hG
      simp only [Γ₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEq
      rcases hEq with h | h | h
      · rcases hφ_cases with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases h
      · cases h
      · cases h
  | ddPi1 _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | ddGamma2 hEq _ _ _ _ =>
      injection hB with hG _ _ _; subst hG
      simp only [Γ₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEq
      rcases hEq with h | h | h
      · rcases hφ_cases with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases h
      · cases h
      · cases h
  | ddPi2 _ _ _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | ddSigma _ _ _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | @ddDelta _ _ Δ _ _ ψ' a c _ hfr _ hp₂ =>
      injection hB with hG hD hP hS; subst hG hP hS
      have hD0 : Δ = 0 := by
        have hsz := congrArg Multiset.card hD; simpa using hsz
      subst hD0
      have hF : Formula.eq (.param c) (.iota ψ') = contrF := (Multiset.cons_inj_left 0).mp hD.symm
      simp only [contrF_eq, Formula.eq.injEq, Term.param.injEq, Term.iota.injEq] at hF
      rcases hF with ⟨rfl, rfl⟩
      have ha0 : a ≠ 0 := fun h ↦ hfr.2.1 contrF (by simp [contrF_eq]) (by simp [contrF_eq, h])
      let env : ℕ → Bool := fun x ↦ decide (x = a)
      have he0 : env 0 = false := decide_eq_false ha0.symm
      refine bad_not_derivableH (isM2 := true) hp₂ (by omega) (env := env)
        ⟨by omega, fun ψ hψ ↦ ?_, fun ψ hψ ↦ ?_, fun ψ hψ ↦ ?_, fun _ h ↦ by simp at h⟩
      · simp only [Γ₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
        rcases hψ with rfl | rfl | rfl | rfl
        · exact ⟨trivial, Or.inl (by simp)⟩
        · rcases hφ_cases with ⟨c', rfl⟩ | ⟨χ, rfl, _⟩ | ⟨χ, rfl, _⟩
          · exact ⟨trivial, Or.inl (by simp)⟩
          · cases htv : evalT true env Fin.elim0 (.iota χ) with
            | some _ => exact ⟨trivial, Or.inl (by simp [htv])⟩
            | none => exact ⟨trivial, Or.inr (Or.inl ⟨by omega, χ, rfl, htv⟩)⟩
          · cases htv : evalT true env Fin.elim0 (.iota χ) with
            | some _ => exact ⟨trivial, Or.inl (by simp [htv])⟩
            | none => exact ⟨trivial, Or.inr (Or.inr (Or.inl ⟨by omega, χ, rfl, htv⟩))⟩
        · exact ⟨trivial, Or.inl (by simp)⟩
        · exact ⟨⟨trivial, trivial⟩, Or.inl (by
            simp [contrU_eq, env, he0])⟩
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ; subst hψ
        exact ⟨noIotaExists_toFormula _, Or.inl (by
          simp [ddCtrBody_eq])⟩
      · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ; subst hψ
        exact ⟨trivial, (by rintro ⟨_, h, _⟩; cases h),
          Or.inl (by simp [env, he0])⟩

private theorem not_derivableH_contrB : ¬ DerivableH .strong 4 contrB := by
  intro h
  have hB3 := bad_contrB_M1 3
  have hC_no : ∀ ψ ∈ contrB.gamma, (∀ α, ψ ≠ .neg α) ∧ (∀ α β, ψ ≠ .and α β) ∧
      (∀ α β, ψ ≠ .imp α β) ∧ ¬ ψ.IsRegularAtom := by
    intro ψ hψ
    simp only [contrB_eq, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
    rcases hψ with rfl | rfl <;> simp [contrU_eq]
  generalize hB : contrB = B at h
  cases h with
  | ax hax => subst hB; exact bad_not_axiom hB3 hax
  | negGamma _ =>
      injection hB with hG _ _ _
      exact (hC_no _ (hG.symm ▸ Multiset.mem_cons_self _ _)).1 _ rfl
  | negDelta _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | negPi _ => injection hB with _ _ hP _; exact Multiset.cons_ne_zero hP.symm
  | negSigma _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | andGamma _ =>
      injection hB with hG _ _ _
      exact (hC_no _ (hG.symm ▸ Multiset.mem_cons_self _ _)).2.1 _ _ rfl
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
      exact (hC_no _ (hG.symm ▸ Multiset.mem_cons_self _ _)).2.2.1 _ _ rfl
  | impDeltaWeak hv _ _ _ => cases hv
  | impGammaWeak hv _ _ _ => cases hv
  | allDelta _ _ =>
      injection hB with _ hD _ _
      have := Multiset.mem_cons.mp (hD.symm ▸ Multiset.mem_cons_self _ _); simp [contrF_eq] at this
  | allSigma _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | @allGamma _ _ _ _ _ α b _ hAll hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have hU : Formula.all α = contrU := by
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hAll
        rcases hAll with h | h <;> first | exact h | cases h
      injection hU with _ hα; subst hα
      refine bad_not_derivableH (isM2 := false) hp (by omega)
        (env := fun _ ↦ false) ⟨fun _ c ↦ ⟨fun hm ↦ (Multiset.mem_cons.mp hm).elim
          (fun h ↦ by simp [selfEq_eq] at h)
          (hB3.1 rfl c).1, (hB3.1 rfl c).2⟩,
        fun φ hφ ↦ by
          dsimp only at hφ
          rcases Multiset.mem_cons.mp hφ with rfl | hφ'
          · exact ⟨⟨trivial, trivial⟩, Or.inl (by
              simp)⟩
          · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ'
            rcases hφ' with rfl | rfl
            · exact ⟨trivial, Or.inl (by simp)⟩
            · exact ⟨⟨trivial, trivial⟩,
                Or.inl (by simp [contrU_eq])⟩,
        fun _ h ↦ by simp at h, fun φ hφ ↦ by
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
          exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
            Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩,
        fun _ h ↦ by simp at h⟩
  | allPi _ hAll _ => injection hB with _ _ hP _; subst hP; simp at hAll
  | existsGamma hR hA _ _ =>
      injection hB with hG _ _ _; subst hG; exact (hC_no _ hA).2.2.2 hR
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
      have hno_true : ∀ u : ClosedTerm, NoIotaExists true (A.open₀ u) := fun u ↦ by
        cases A with
        | pred _ _ _ => trivial
        | existsE _ => trivial
        | eq _ _ => trivial
        | _ => exact False.elim hA
      have hno_u_G : ∀ ψ ∈ contrB.gamma, evalV false (fun _ ↦ false) Fin.elim0 ψ ≠ .u := by
        intro ψ hψ
        simp only [contrB_eq, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
        rcases hψ with rfl | rfl
        · simp
        · simp [contrU_eq]
      have hadd_sig_f : ∀ {φ : Sentence}, NoIotaExists false φ →
          evalV false (fun _ ↦ false) Fin.elim0 φ = .f →
          Bad false 3 (fun _ ↦ false) ⟨contrB.gamma, contrB.delta, 0, φ ::ₘ 0⟩ := by
        intro φ hno hf
        refine ⟨hB3.1, fun ψ hψ ↦ ?_, fun _ h ↦ by simp at h, fun ψ hψ ↦ ?_, fun χ hχ ↦ ?_⟩
        · simp only [contrB_eq, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
          rcases hψ with rfl | rfl
          · exact ⟨trivial, Or.inl (by simp)⟩
          · exact ⟨⟨trivial, trivial⟩,
              Or.inl (by simp [contrU_eq])⟩
        · simp only [contrB_eq, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ; subst hψ
          exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
            Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩
        · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ; subst hχ
          exact ⟨hno, (by rintro ⟨_, rfl, htn⟩; simp [htn] at hf), Or.inl hf⟩
      have hadd_sig_u : ∀ {φ : Sentence}, φ.IsAtomic → NoIotaExists false φ →
          ¬ (∃ ψ, φ = .eq (.iota ψ) (.iota ψ) ∧
            evalT false (fun _ ↦ false) Fin.elim0 (.iota ψ) = none) →
          evalV false (fun _ ↦ false) Fin.elim0 φ = .u →
          Bad false 3 (fun _ ↦ false) ⟨contrB.gamma, contrB.delta, 0, φ ::ₘ 0⟩ := by
        intro φ hat hno hne hu
        refine ⟨hB3.1, fun ψ hψ ↦ ?_, fun _ h ↦ by simp at h, fun ψ hψ ↦ ?_, fun χ hχ ↦ ?_⟩
        · simp only [contrB_eq, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ
          rcases hψ with rfl | rfl
          · exact ⟨trivial, Or.inl (by simp)⟩
          · exact ⟨⟨trivial, trivial⟩,
              Or.inl (by simp [contrU_eq])⟩
        · simp only [contrB_eq, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hψ; subst hψ
          exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
            Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩
        · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hχ; subst hχ
          exact ⟨hno, hne, Or.inr (Or.inl ⟨hat, hu, fun hm ↦ hno_u_G _ hm hu, by simp⟩)⟩
      have hhandle_eq : evalT false (fun _ ↦ false) Fin.elim0 t =
          evalT false (fun _ ↦ false) Fin.elim0 s →
          (t = s ∨ (evalT false (fun _ ↦ false) Fin.elim0 t).isSome = true) → False := by
        intro hts_val hts_or
        have hAeq := evalV_open₀_eq (isM2 := false) (fun _ ↦ false) hts_val A
        cases hevA : evalV false (fun _ ↦ false) Fin.elim0 (A.open₀ t) with
        | t =>
            by_cases hse : ∃ c, A.open₀ s = selfEq c
            · exact not_derivableH_three_contrB_add (Or.inl hse) h₃
            · exact bad_not_derivableH (isM2 := false) h₃ (by omega)
                (env := fun _ ↦ false)
                ⟨fun _ c ↦ ⟨fun hm ↦ (Multiset.mem_cons.mp hm).elim
                    (fun h ↦ hse ⟨c, h.symm⟩) (hB3.1 rfl c).1, (hB3.1 rfl c).2⟩,
                 fun φ hφ ↦ by
                   dsimp only at hφ
                   rcases Multiset.mem_cons.mp hφ with rfl | hφ'
                   · exact ⟨hno_true s, Or.inl (hAeq.symm.trans hevA)⟩
                   · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ'
                     rcases hφ' with rfl | rfl
                     · exact ⟨trivial, Or.inl (by simp)⟩
                     · exact ⟨⟨trivial, trivial⟩,
                         Or.inl (by simp [contrU_eq])⟩,
                 fun _ h ↦ by simp at h, fun φ hφ ↦ by
                   simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
                   exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
                     Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩,
                 fun _ h ↦ by simp at h⟩
        | f =>
            cases hAt : A.open₀ t with
            | existsE u =>
                cases u with
                | param _ => rw [hAt] at hevA; simp at hevA
                | bvar i => exact Fin.elim0 i
                | iota ψ =>
                    have htn : evalT false (fun _ ↦ false) Fin.elim0 (.iota ψ) = none := by
                      rw [hAt] at hevA
                      cases h' : evalT false (fun _ ↦ false) Fin.elim0 (.iota ψ) <;>
                        simp [h'] at hevA; rfl
                    have hAs : A.open₀ s = .existsE (.iota ψ) := by
                      rcases hts_or with rfl | hts_some
                      · exact hAt
                      · cases A with
                        | existsE v =>
                            cases v with
                            | param _ => simp at hAt
                            | bvar _ =>
                                simp only [Formula.open₀_existsE, Term.bind_bvar] at hAt
                                injection hAt with _ htu; rw [htu, htn] at hts_some; cases hts_some
                            | iota _ =>
                                simp only [Formula.open₀_existsE, Term.bind_iota] at hAt ⊢
                                exact hAt
                        | _ => simp at hAt
                    exact not_derivableH_three_contrB_add (Or.inr (Or.inl ⟨ψ, hAs, htn⟩)) h₃
            | pred _ _ _ =>
                exact bad_not_derivableH (isM2 := false) h₂ (by omega)
                  (hadd_sig_f (by rw [hAt]; trivial) hevA)
            | eq _ _ =>
                exact bad_not_derivableH (isM2 := false) h₂ (by omega)
                  (hadd_sig_f (by rw [hAt]; trivial) hevA)
            | _ => rw [hAt] at hAt_atom; exact hAt_atom
        | u =>
            by_cases hne : ∃ ψ, A.open₀ t = .eq (.iota ψ) (.iota ψ) ∧
                evalT false (fun _ ↦ false) Fin.elim0 (.iota ψ) = none
            · rcases hne with ⟨ψ, hAt, htn⟩
              have hAs : A.open₀ s = .eq (.iota ψ) (.iota ψ) := by
                rcases hts_or with rfl | hts_some
                · exact hAt
                · cases A with
                  | eq v₁ v₂ =>
                      simp only [Formula.open₀_eq] at hAt ⊢
                      injection hAt with _ hv1 hv2
                      have hfix : ∀ v : Term 1, v.bind (fun _ ↦ t) = .iota ψ → v = .iota ψ := by
                        intro v hv; cases v with
                        | param _ => simp at hv
                        | bvar _ =>
                            simp only [Term.bind_bvar] at hv
                            rw [hv, htn] at hts_some; cases hts_some
                        | iota _ => simp only [Term.bind_iota, Term.iota.injEq] at hv; rw [hv]
                      rw [hfix v₁ hv1, hfix v₂ hv2]; rfl
                  | _ => simp at hAt
              exact not_derivableH_three_contrB_add (Or.inr (Or.inr ⟨ψ, hAs, htn⟩)) h₃
            · have hno : NoIotaExists false (A.open₀ t) := by
                cases hAt : A.open₀ t with
                | pred _ _ _ => trivial | eq _ _ => trivial
                | existsE u =>
                    rw [hAt] at hevA
                    cases h' : evalT false (fun _ ↦ false) Fin.elim0 u <;>
                      simp [h'] at hevA
                | _ => rw [hAt] at hAt_atom; exact False.elim hAt_atom
              exact bad_not_derivableH (isM2 := false) h₂ (by omega)
                (hadd_sig_u hAt_atom hno hne hevA)
      by_cases hts_eq : t = s
      · exact hhandle_eq (by rw [hts_eq]) (Or.inl hts_eq)
      · have hsym_ne : ¬ (∃ ψ, symEq sym t s = .eq (.iota ψ) (.iota ψ) ∧
            evalT false (fun _ ↦ false) Fin.elim0 (.iota ψ) = none) := by
          rintro ⟨ψ, heq, _⟩
          cases sym <;> simp only [symEq_false, symEq_true, Formula.eq.injEq] at heq
          · exact hts_eq (heq.1.trans heq.2.symm)
          · exact hts_eq (heq.2.trans heq.1.symm)
        cases hev : evalV false (fun _ ↦ false) Fin.elim0 (symEq sym t s) with
        | f =>
            exact bad_not_derivableH (isM2 := false) h₁ (by omega)
              (hadd_sig_f (by cases sym <;> trivial) hev)
        | u =>
            exact bad_not_derivableH (isM2 := false) h₁ (by omega)
              (hadd_sig_u (by cases sym <;> trivial) (by cases sym <;> trivial) hsym_ne hev)
        | t =>
            have hts_val : evalT false (fun _ ↦ false) Fin.elim0 t =
                evalT false (fun _ ↦ false) Fin.elim0 s := by
              cases sym <;> cases h1 : evalT false (fun _ ↦ false) Fin.elim0 t <;>
                cases h2 : evalT false (fun _ ↦ false) Fin.elim0 s <;>
                simp [h1, h2] at hev ⊢ <;> simp [hev]
            have ht_some : (evalT false (fun _ ↦ false) Fin.elim0 t).isSome = true := by
              cases sym <;> cases h1 : evalT false (fun _ ↦ false) Fin.elim0 t <;>
                cases h2 : evalT false (fun _ ↦ false) Fin.elim0 s <;>
                simp [h1, h2] at hev ⊢
            exact hhandle_eq hts_val (Or.inr ht_some)
  | @idRefl _ _ _ _ _ t hEt hp =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      have ht0 : t = .param 0 := by
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEt
        rcases hEt with h | h <;> cases h; rfl
      subst ht0
      exact not_derivableH_three_contrB_add (Or.inl ⟨0, rfl⟩) hp
  | eIota hEd _ _ =>
      injection hB with hG _ _ _; subst hG
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEd
      rcases hEd with h | h <;> cases h
  | ddGamma1 hEq _ _ =>
      injection hB with hG _ _ _; subst hG
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEq
      rcases hEq with h | h <;> cases h
  | ddPi1 _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | ddGamma2 hEq _ _ _ _ =>
      injection hB with hG _ _ _; subst hG
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hEq
      rcases hEq with h | h <;> cases h
  | ddPi2 _ _ _ _ _ => injection hB with _ _ hP _; subst hP; simp at *
  | ddSigma _ _ _ _ => injection hB with _ _ _ hS; exact Multiset.cons_ne_zero hS.symm
  | @ddDelta _ _ Δ _ _ ψ' a c _ hfr _ hp₂ =>
      injection hB with hG hD hP hS; subst hG hP hS
      have hD0 : Δ = 0 := by
        have hsz := congrArg Multiset.card hD; simpa using hsz
      subst hD0
      have hF : Formula.eq (.param c) (.iota ψ') = contrF := (Multiset.cons_inj_left 0).mp hD.symm
      simp only [contrF_eq, Formula.eq.injEq, Term.param.injEq, Term.iota.injEq] at hF
      rcases hF with ⟨rfl, rfl⟩
      have ha0 : a ≠ 0 := fun h ↦ hfr.2.1 contrF (by simp [contrF_eq]) (by simp [contrF_eq, h])
      exact bad_not_derivableH (isM2 := true) hp₂ (by omega) (bad_contrB_ddDelta_M2 (k := 3) ha0)

/-- **Counterexample to height-preserving `(⇒ C |)` in Lemma 6 (`main.tex:731-733`)**:
in strong Kleene (`K₃`), `contrB₂` is derivable at height `4`, whereas its contracted counterpart
`contrB` is not derivable at height `4`. -/
theorem not_hp_contrDelta :
    DerivableH .strong 4 contrB₂ ∧ ¬ DerivableH .strong 4 contrB :=
  ⟨derivableH_contrB₂, not_derivableH_contrB⟩

end Papers.arxiv_2412_01712

end
