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

public import Papers.arxiv_2412_01712.ContractionModel
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Soundness of the Height-Bounded Contraction Countermodel (`n ≤ 3`)

This module proves `ContractionAux.bad_not_derivableH`, establishing that no bisequent satisfying
the 3-valued height-bounded invariant `ContractionAux.Bad` is derivable at height `≤ 3` in `K₃`,
together with the base countermodel instances for `contrB` (`bad_contrB_M1`,
`bad_contrB_ddDelta_M2`).
-/

public section

namespace Papers.arxiv_2412_01712

namespace ContractionAux

/-! ### Main semantic-height soundness theorem (`n ≤ 3`) -/

/-- No bisequent satisfying `Bad isM2 n env B` is derivable at height `n ≤ 3` in `K₃`. -/
theorem bad_not_derivableH {isM2 : Bool} :
    ∀ {n : ℕ} {B : Bisequent}, DerivableH .strong n B →
      n ≤ 3 → ∀ {env : ℕ → Bool}, Bad isM2 n env B → False := by
  intro n B h
  induction h with
  | ax hax => intro _ env hB; exact bad_not_axiom hB hax
  | @negGamma m Γ Δ Λ Θ φ _ ih =>
      intro hm env hB
      have ⟨hno, hc⟩ := hB.2.1 (.neg φ) (Multiset.mem_cons_self _ _)
      have hD := bad_dropGamma hB
      have ⟨hS, hC⟩ := bad_step hm hD
      rcases hc with ht | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨c, heq, h5⟩
      · have hf : evalV isM2 env Fin.elim0 φ = .f := by
          cases h : evalV isM2 env Fin.elim0 φ <;> simp [h] at ht; rfl
        exact ih (by omega) (bad_addSigma_f hS hC hno hf).1
      · cases h
      · cases h
      · cases h
      · injection heq with _ hφ; subst hφ
        rcases h5 with h0 | ⟨h1, hng, hnp⟩
        · omega
        · have hm0 : m = 0 := by omega
          have hng' : selfEq c ∉ Γ := fun h ↦ hng (Multiset.mem_cons_of_mem h)
          refine ih (by omega) ⟨fun h ↦ by omega, fun χ hχ ↦ ?_, hS.2.2.1, hS.2.2.2.1,
            fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
              (fun h ↦ h.symm ▸ ⟨trivial, (by rintro ⟨_, hc', _⟩; cases hc'),
                Or.inr (Or.inr (Or.inr ⟨hm0, c, rfl, hng', hnp⟩))⟩) (hS.2.2.2.2 χ)⟩
          have ⟨hn, hc'⟩ := hS.2.1 χ hχ; refine ⟨hn, ?_⟩
          rcases hc' with a | b | d | ⟨hk', a', ψ, rfl, htn, hnd, hns, _⟩ | e
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl d))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', a', ψ, rfl, htn, hnd,
              fun hm' ↦ (Multiset.mem_cons.mp hm').elim (fun h ↦ by cases h) hns,
              fun h ↦ by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
  | @negDelta m Γ Δ Λ Θ φ _ ih =>
      intro hm env hB
      have ⟨hno, _, hc⟩ := hB.2.2.2.1 (.neg φ) (Multiset.mem_cons_self _ _)
      have hD := bad_dropDelta hB
      have ⟨hS, hC⟩ := bad_step hm hD
      rcases hc with hf | ⟨hat, _⟩ | ⟨c, heq, h3⟩ | ⟨_, _, h, _⟩
      · have ht : evalV isM2 env Fin.elim0 φ = .t := by
          cases h : evalV isM2 env Fin.elim0 φ <;> simp [h] at hf; rfl
        exact ih (by omega) (bad_addPi_t hS hC hno ht).1
      · exact hat
      · injection heq with _ hφ; subst hφ
        have hcond : m = 0 ∨ (m = 1 ∧ selfEq c ∉ Γ ∧ selfEq c ∉ nSelfEq c ::ₘ Λ) := by
          rcases h3 with hm1 | ⟨hm2, hng, hnp⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, hng, fun hm' ↦ (Multiset.mem_cons.mp hm').elim
              (fun h ↦ by cases h) hnp⟩
        refine ih (by omega) ⟨fun h ↦ by omega, fun χ hχ ↦ ?_,
          fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (fun h ↦ by subst h; exact ⟨trivial, Or.inr ⟨c, rfl, hcond⟩⟩)
            (fun hχ' ↦ by
              have ⟨hn, hc'⟩ := hS.2.2.1 χ hχ'
              exact ⟨hn, hc'.elim Or.inl fun ⟨c', heq', h5⟩ ↦ Or.inr ⟨c', heq', Or.inl
                (h5.elim id (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c').2 (heq' ▸ hχ'))))⟩⟩),
          fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
        · have ⟨hn, hc'⟩ := hS.2.1 χ hχ; refine ⟨hn, ?_⟩
          rcases hc' with a | b | d | ⟨hk', a', ψ, heq', htn, hnd, hns, _⟩ | ⟨c', rfl, h5⟩
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl d))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', a', ψ, heq', htn, hnd, hns,
              fun hk1 ↦ False.elim (hC.2.1 hk1 χ hχ a' ψ heq' htn)⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c', rfl, Or.inl (h5.elim id
              (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c').1 hχ)))⟩)))
        · have ⟨hn, hne, hc'⟩ := hS.2.2.2.1 χ hχ; refine ⟨hn, hne, ?_⟩
          rcases hc' with a | b | ⟨c', rfl, h3'⟩ | ⟨hk0, c', rfl, _⟩
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl ⟨c', rfl, Or.inl (h3'.elim id
              (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c').1 hχ)))⟩))
          · exact False.elim ((hC.2.2.2.2 hk0 c').1 hχ)
        · have ⟨hn, hne, hc'⟩ := hS.2.2.2.2 χ hχ; refine ⟨hn, hne, ?_⟩
          rcases hc' with a | ⟨hat', hu, hng', hnp'⟩ | ⟨c', rfl, h3'⟩ | ⟨hk0, c', rfl, _⟩
          · exact Or.inl a
          · exact Or.inr (Or.inl ⟨hat', hu, hng',
              fun hm' ↦ (Multiset.mem_cons.mp hm').elim (fun h ↦ by subst h; exact hat') hnp'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨c', rfl, Or.inl (h3'.elim id
              (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c').2 hχ)))⟩))
          · exact False.elim ((hC.2.2.2.2 hk0 c').2 hχ)
      · cases h
  | @negPi m Γ Δ Λ Θ φ _ ih =>
      intro hm env hB
      have ⟨hno, hc⟩ := hB.2.2.1 (.neg φ) (Multiset.mem_cons_self _ _)
      have hD := bad_dropPi hB
      have ⟨hS, hC⟩ := bad_step hm hD
      rcases hc with ht | ⟨c, heq, h5⟩
      · have hf : evalV isM2 env Fin.elim0 φ = .f := by
          cases h : evalV isM2 env Fin.elim0 φ <;> simp [h] at ht; rfl
        exact ih (by omega) (bad_addDelta_f hS hC hno hf).1
      · injection heq with _ hφ; subst hφ
        rcases h5 with h0 | ⟨h1, hng, hnp⟩
        · omega
        · have hm0 : m = 0 := by omega
          have hnp' : selfEq c ∉ Λ := fun h ↦ hnp (Multiset.mem_cons_of_mem h)
          refine ih (by omega) ⟨fun h ↦ by omega, fun χ hχ ↦ ?_, hS.2.2.1,
            fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
              (fun h ↦ h.symm ▸ ⟨trivial, (by rintro ⟨_, hc', _⟩; cases hc'),
                Or.inr (Or.inr (Or.inr ⟨hm0, c, rfl, hng, hnp'⟩))⟩) (hS.2.2.2.1 χ), hS.2.2.2.2⟩
          have ⟨hn, hc'⟩ := hS.2.1 χ hχ; refine ⟨hn, ?_⟩
          rcases hc' with a | b | d | ⟨hk', a', ψ, rfl, htn, hnd, hns, _⟩ | e
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl d))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', a', ψ, rfl, htn,
              fun hm' ↦ (Multiset.mem_cons.mp hm').elim (fun h ↦ by cases h) hnd, hns,
              fun h ↦ by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
  | @negSigma m Γ Δ Λ Θ φ _ ih =>
      intro hm env hB
      have ⟨hno, _, hc⟩ := hB.2.2.2.2 (.neg φ) (Multiset.mem_cons_self _ _)
      have hD := bad_dropSigma hB
      have ⟨hS, hC⟩ := bad_step hm hD
      rcases hc with hf | ⟨hat, _⟩ | ⟨c, heq, h3⟩ | ⟨_, _, h, _⟩
      · have ht : evalV isM2 env Fin.elim0 φ = .t := by
          cases h : evalV isM2 env Fin.elim0 φ <;> simp [h] at hf; rfl
        exact ih (by omega) (bad_addGamma_t hS hC hno ht).1
      · exact hat
      · injection heq with _ hφ; subst hφ
        have hcond : m = 0 ∨ (m = 1 ∧ selfEq c ∉ nSelfEq c ::ₘ Γ ∧ selfEq c ∉ Λ) := by
          rcases h3 with hm1 | ⟨hm2, hng, hnp⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, fun hm' ↦ (Multiset.mem_cons.mp hm').elim
              (fun h ↦ by cases h) hng, hnp⟩
        refine ih (by omega) (env := env) ⟨fun h ↦ by omega,
          fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (fun h ↦ by subst h; exact ⟨trivial, Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, hcond⟩)))⟩)
            (fun hχ' ↦ ?_),
          fun χ hχ ↦ ?_, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
        · have ⟨hn, hc'⟩ := hS.2.1 χ hχ'; refine ⟨hn, ?_⟩
          rcases hc' with a | b | d | ⟨hk', a', ψ, heq', htn, hnd, hns, _⟩ | ⟨c', rfl, h5⟩
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl d))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', a', ψ, heq', htn, hnd, hns,
              fun hk1 ↦ False.elim (hC.2.1 hk1 χ hχ' a' ψ heq' htn)⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c', rfl, Or.inl (h5.elim id
              (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c').1 hχ')))⟩)))
        · have ⟨hn, hc'⟩ := hS.2.2.1 χ hχ
          exact ⟨hn, hc'.elim Or.inl fun ⟨c', heq', h5⟩ ↦ Or.inr ⟨c', heq', Or.inl
            (h5.elim id (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c').2 (heq' ▸ hχ))))⟩⟩
        · have ⟨hn, hne, hc'⟩ := hS.2.2.2.1 χ hχ; refine ⟨hn, hne, ?_⟩
          rcases hc' with a | b | ⟨c', rfl, h3'⟩ | ⟨hk0, c', rfl, _⟩
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl ⟨c', rfl, Or.inl (h3'.elim id
              (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c').1 hχ)))⟩))
          · exact False.elim ((hC.2.2.2.2 hk0 c').1 hχ)
        · have ⟨hn, hne, hc'⟩ := hS.2.2.2.2 χ hχ; refine ⟨hn, hne, ?_⟩
          rcases hc' with a | ⟨hat', hu, hng', hnp'⟩ | ⟨c', rfl, h3'⟩ | ⟨hk0, c', rfl, _⟩
          · exact Or.inl a
          · exact Or.inr (Or.inl ⟨hat', hu,
              fun hm' ↦ (Multiset.mem_cons.mp hm').elim
                (fun h ↦ by subst h; exact hat') hng', hnp'⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨c', rfl, Or.inl (h3'.elim id
              (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c').2 hχ)))⟩))
          · exact False.elim ((hC.2.2.2.2 hk0 c').2 hχ)
      · cases h
  | @andGamma m Γ Δ Λ Θ φ ψ _ ih =>
      intro hm env hB
      have ⟨⟨hno1, hno2⟩, hc⟩ := hB.2.1 (.and φ ψ) (Multiset.mem_cons_self _ _)
      rcases hc with ht | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩
      · have ⟨ht1, ht2⟩ : evalV isM2 env Fin.elim0 φ = .t ∧ evalV isM2 env Fin.elim0 ψ = .t := by
          cases h1 : evalV isM2 env Fin.elim0 φ <;> cases h2 : evalV isM2 env Fin.elim0 ψ <;>
            simp [h1, h2] at ht; exact ⟨rfl, rfl⟩
        have ⟨hS, hC⟩ := bad_step hm (bad_dropGamma hB)
        have ⟨h1, hC1⟩ := bad_addGamma_t hS hC hno2 ht2
        exact ih (by omega) (bad_addGamma_t h1 hC1 hno1 ht1).1
      · cases h
      · cases h
      · cases h
      · cases h
  | @andDelta m Γ Δ Λ Θ φ ψ _ _ ih₁ ih₂ =>
      intro hm env hB
      have ⟨⟨hno1, hno2⟩, _, hc⟩ := hB.2.2.2.1 (.and φ ψ) (Multiset.mem_cons_self _ _)
      rcases hc with hf | ⟨hat, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · have hsplit : evalV isM2 env Fin.elim0 φ = .f ∨ evalV isM2 env Fin.elim0 ψ = .f := by
          cases h1 : evalV isM2 env Fin.elim0 φ <;> cases h2 : evalV isM2 env Fin.elim0 ψ <;>
            simp [h1, h2] at hf <;> tauto
        have ⟨hS, hC⟩ := bad_step hm (bad_dropDelta hB)
        rcases hsplit with hf1 | hf2
        · exact ih₁ (by omega) (bad_addDelta_f hS hC hno1 hf1).1
        · exact ih₂ (by omega) (bad_addDelta_f hS hC hno2 hf2).1
      · exact hat
      · cases h
      · cases h
  | @andPiStrong m Γ Δ Λ Θ φ ψ _ _ ih =>
      intro hm env hB
      have ⟨⟨hno1, hno2⟩, hc⟩ := hB.2.2.1 (.and φ ψ) (Multiset.mem_cons_self _ _)
      rcases hc with ht | ⟨_, h, _⟩
      · have ⟨ht1, ht2⟩ : evalV isM2 env Fin.elim0 φ = .t ∧ evalV isM2 env Fin.elim0 ψ = .t := by
          cases h1 : evalV isM2 env Fin.elim0 φ <;> cases h2 : evalV isM2 env Fin.elim0 ψ <;>
            simp [h1, h2] at ht; exact ⟨rfl, rfl⟩
        have ⟨hS, hC⟩ := bad_step hm (bad_dropPi hB)
        have ⟨h1, hC1⟩ := bad_addPi_t hS hC hno2 ht2
        exact ih (by omega) (bad_addPi_t h1 hC1 hno1 ht1).1
      · cases h
  | @andSigmaStrong m Γ Δ Λ Θ φ ψ _ _ _ ih₁ ih₂ =>
      intro hm env hB
      have ⟨⟨hno1, hno2⟩, _, hc⟩ := hB.2.2.2.2 (.and φ ψ) (Multiset.mem_cons_self _ _)
      rcases hc with hf | ⟨hat, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · have hsplit : evalV isM2 env Fin.elim0 φ = .f ∨ evalV isM2 env Fin.elim0 ψ = .f := by
          cases h1 : evalV isM2 env Fin.elim0 φ <;> cases h2 : evalV isM2 env Fin.elim0 ψ <;>
            simp [h1, h2] at hf <;> tauto
        have ⟨hS, hC⟩ := bad_step hm (bad_dropSigma hB)
        rcases hsplit with hf1 | hf2
        · exact ih₁ (by omega) (bad_addSigma_f hS hC hno1 hf1).1
        · exact ih₂ (by omega) (bad_addSigma_f hS hC hno2 hf2).1
      · exact hat
      · cases h
      · cases h
  | andPiWeak hv _ _ _ => cases hv
  | andSigmaWeak hv _ _ _ => cases hv
  | @impSigma m Γ Δ Λ Θ φ ψ _ ih =>
      intro hm env hB
      have ⟨⟨hno1, hno2⟩, _, hc⟩ := hB.2.2.2.2 (.imp φ ψ) (Multiset.mem_cons_self _ _)
      rcases hc with hf | ⟨hat, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · have ⟨ht1, hf2⟩ : evalV isM2 env Fin.elim0 φ = .t ∧ evalV isM2 env Fin.elim0 ψ = .f := by
          cases h1 : evalV isM2 env Fin.elim0 φ <;> cases h2 : evalV isM2 env Fin.elim0 ψ <;>
            simp [h1, h2] at hf; exact ⟨rfl, rfl⟩
        have ⟨hS, hC⟩ := bad_step hm (bad_dropSigma hB)
        have ⟨h1, hC1⟩ := bad_addSigma_f hS hC hno2 hf2
        exact ih (by omega) (bad_addGamma_t h1 hC1 hno1 ht1).1
      · exact hat
      · cases h
      · cases h
  | @impPi m Γ Δ Λ Θ φ ψ _ _ ih₁ ih₂ =>
      intro hm env hB
      have ⟨⟨hno1, hno2⟩, hc⟩ := hB.2.2.1 (.imp φ ψ) (Multiset.mem_cons_self _ _)
      rcases hc with ht | ⟨_, h, _⟩
      · have hsplit : evalV isM2 env Fin.elim0 φ = .f ∨ evalV isM2 env Fin.elim0 ψ = .t := by
          cases h1 : evalV isM2 env Fin.elim0 φ <;> cases h2 : evalV isM2 env Fin.elim0 ψ <;>
            simp [h1, h2] at ht <;> tauto
        have ⟨hS, hC⟩ := bad_step hm (bad_dropPi hB)
        rcases hsplit with hf1 | ht2
        · exact ih₁ (by omega) (bad_addDelta_f hS hC hno1 hf1).1
        · exact ih₂ (by omega) (bad_addPi_t hS hC hno2 ht2).1
      · cases h
  | @impDeltaStrong m Γ Δ Λ Θ φ ψ _ _ ih =>
      intro hm env hB
      have ⟨⟨hno1, hno2⟩, _, hc⟩ := hB.2.2.2.1 (.imp φ ψ) (Multiset.mem_cons_self _ _)
      rcases hc with hf | ⟨hat, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · have ⟨ht1, hf2⟩ : evalV isM2 env Fin.elim0 φ = .t ∧ evalV isM2 env Fin.elim0 ψ = .f := by
          cases h1 : evalV isM2 env Fin.elim0 φ <;> cases h2 : evalV isM2 env Fin.elim0 ψ <;>
            simp [h1, h2] at hf; exact ⟨rfl, rfl⟩
        have ⟨hS, hC⟩ := bad_step hm (bad_dropDelta hB)
        have ⟨h1, hC1⟩ := bad_addDelta_f hS hC hno2 hf2
        exact ih (by omega) (bad_addPi_t h1 hC1 hno1 ht1).1
      · exact hat
      · cases h
      · cases h
  | @impGammaStrong m Γ Δ Λ Θ φ ψ _ _ _ ih₁ ih₂ =>
      intro hm env hB
      have ⟨⟨hno1, hno2⟩, hc⟩ := hB.2.1 (.imp φ ψ) (Multiset.mem_cons_self _ _)
      rcases hc with ht | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩
      · have hsplit : evalV isM2 env Fin.elim0 φ = .f ∨ evalV isM2 env Fin.elim0 ψ = .t := by
          cases h1 : evalV isM2 env Fin.elim0 φ <;> cases h2 : evalV isM2 env Fin.elim0 ψ <;>
            simp [h1, h2] at ht <;> tauto
        have ⟨hS, hC⟩ := bad_step hm (bad_dropGamma hB)
        rcases hsplit with hf1 | ht2
        · exact ih₁ (by omega) (bad_addSigma_f hS hC hno1 hf1).1
        · exact ih₂ (by omega) (bad_addGamma_t hS hC hno2 ht2).1
      · cases h
      · cases h
      · cases h
      · cases h
  | impDeltaWeak hv _ _ _ => cases hv
  | impGammaWeak hv _ _ _ => cases hv
  | @allDelta m Γ Δ Λ Θ φ a hfr _ ih =>
      intro hm env hB
      have ⟨hno, _, hc⟩ := hB.2.2.2.1 (.all φ) (Multiset.mem_cons_self _ _)
      rcases hc with hf | ⟨hat, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · have haφ : a ∉ φ.params := by
          simpa using hfr.2.1 (.all φ) (Multiset.mem_cons_self _ _)
        rcases evalV_all_eq_f haφ hf with ⟨d, hd⟩
        let env' := Function.update env a d
        have hB' := bad_congr hfr (fun x hx ↦ (Function.update_of_ne hx d env).symm) hB
        have ⟨hS, hC⟩ := bad_step hm (bad_dropDelta hB')
        have ⟨h1, hC1⟩ := bad_addDelta_f hS hC (noIotaExists_openParam a φ hno) hd
        exact ih (by omega) (bad_addGamma_t (φ := .existsE (.param a)) h1 hC1 trivial
          (by simp)).1
      · exact hat
      · cases h
      · cases h
  | @allSigma m Γ Δ Λ Θ φ a hfr _ ih =>
      intro hm env hB
      have ⟨hno, _, hc⟩ := hB.2.2.2.2 (.all φ) (Multiset.mem_cons_self _ _)
      rcases hc with hf | ⟨hat, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · have haφ : a ∉ φ.params := by
          simpa using hfr.2.2.2 (.all φ) (Multiset.mem_cons_self _ _)
        rcases evalV_all_eq_f haφ hf with ⟨d, hd⟩
        let env' := Function.update env a d
        have hB' := bad_congr hfr (fun x hx ↦ (Function.update_of_ne hx d env).symm) hB
        have ⟨hS, hC⟩ := bad_step hm (bad_dropSigma hB')
        have ⟨h1, hC1⟩ := bad_addSigma_f hS hC (noIotaExists_openParam a φ hno) hd
        exact ih (by omega) (bad_addGamma_t (φ := .existsE (.param a)) h1 hC1 trivial
          (by simp)).1
      · exact hat
      · cases h
      · cases h
  | @allGamma m Γ Δ Λ Θ φ b _ hAll _ ih =>
      intro hm env hB
      have ⟨hno, hc⟩ := hB.2.1 (.all φ) hAll
      rcases hc with ht | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩
      · have ⟨hS, hC⟩ := bad_step hm hB
        exact ih (by omega) (bad_addGamma_t hS hC (noIotaExists_openParam b φ hno)
          (evalV_all_eq_t b ht)).1
      · cases h
      · cases h
      · cases h
      · cases h
  | @allPi m Γ Δ Λ Θ φ b _ hAll _ ih =>
      intro hm env hB
      have ⟨hno, hc⟩ := hB.2.2.1 (.all φ) hAll
      rcases hc with ht | ⟨_, h, _⟩
      · have ⟨hS, hC⟩ := bad_step hm hB
        exact ih (by omega) (bad_addPi_t hS hC (noIotaExists_openParam b φ hno)
          (evalV_all_eq_t b ht)).1
      · cases h
  | @existsGamma m Γ Δ Λ Θ A t hR hA ht _ ih =>
      intro hm env hB
      have ⟨hS, hC⟩ := bad_step hm hB
      cases htv : evalT isM2 env Fin.elim0 t with
      | some d =>
          exact ih (by omega) (bad_addGamma_t (φ := .existsE t) hS hC trivial
            (by simp [htv])).1
      | none =>
          cases t with
          | param _ => simp at htv
          | bvar i => exact Fin.elim0 i
          | iota ψ => exact ih (by omega) (bad_addGamma_existsIota (by omega) hS hC htv)
  | @existsSigma m Γ Δ Λ Θ A t hR hA ht _ ih =>
      intro hm env hB
      have ⟨hS, hC⟩ := bad_step hm hB
      cases htv : evalT isM2 env Fin.elim0 t with
      | some d =>
          exact ih (by omega) (bad_addGamma_t (φ := .existsE t) hS hC trivial
            (by simp [htv])).1
      | none =>
          cases t with
          | param _ => simp at htv
          | bvar i => exact Fin.elim0 i
          | iota ψ => exact ih (by omega) (bad_addGamma_existsIota (by omega) hS hC htv)
  | @existsPi m Γ Δ Λ Θ A hR _ _ ih =>
      intro hm env hB
      have ⟨hno, hc⟩ := hB.2.2.1 A (Multiset.mem_cons_self _ _)
      rcases hc with ht | ⟨_, rfl, _⟩
      · have ⟨hS, hC⟩ := bad_step hm (bad_dropPi hB)
        exact ih (by omega) (bad_addGamma_t hS hC hno ht).1
      · exact False.elim hR
  | @existsDelta m Γ Δ Λ Θ A hR _ _ ih =>
      intro hm env hB
      have ⟨hno, hne, hc⟩ := hB.2.2.2.1 A (Multiset.mem_cons_self _ _)
      have ⟨hS, hC⟩ := bad_step hm (bad_dropDelta hB)
      rcases hc with hf | ⟨hat, hu⟩ | ⟨_, rfl, _⟩ | ⟨hk0, _⟩
      · exact ih (by omega) (bad_addSigma_f hS hC hno hf).1
      · have hng : A ∉ Γ := fun hmem ↦ by
          have ⟨_, hg⟩ := hB.2.1 A hmem
          rcases hg with ht | ⟨_, _, rfl, _⟩ | ⟨_, ψ, rfl, htn⟩ |
              ⟨_, _, _, rfl, _, hnd, _⟩ | ⟨_, rfl, _⟩
          · rw [ht] at hu; cases hu
          · exact False.elim hR
          · exact hne ⟨ψ, rfl, htn⟩
          · exact hnd (Multiset.mem_cons_self _ _)
          · exact False.elim hR
        have hnp : A ∉ Λ := fun hmem ↦ by
          have ⟨_, hp⟩ := hB.2.2.1 A hmem
          rcases hp with ht | ⟨_, rfl, _⟩
          · rw [ht] at hu; cases hu
          · exact False.elim hR
        exact ih (by omega) (bad_addSigma_u hS hC hat hno hne hu hng hnp)
      · exact False.elim hR
      · omega
  | @eTr1 m Γ Δ Λ Θ t _ ih =>
      intro hm env hB
      have ⟨hno, hc⟩ := hB.2.2.1 (.existsE t) (Multiset.mem_cons_self _ _)
      rcases hc with ht | ⟨_, h, _⟩
      · have ⟨hS, hC⟩ := bad_step hm (bad_dropPi hB)
        exact ih (by omega) (bad_addGamma_t hS hC hno ht).1
      · cases h
  | @eTr2 m Γ Δ Λ Θ t _ ih =>
      intro hm env hB
      have ⟨hno, _, hc⟩ := hB.2.2.2.1 (.existsE t) (Multiset.mem_cons_self _ _)
      rcases hc with hf | ⟨_, hu⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · have ⟨hS, hC⟩ := bad_step hm (bad_dropDelta hB)
        exact ih (by omega) (bad_addSigma_f hS hC hno hf).1
      · cases htv : evalT isM2 env Fin.elim0 t <;> simp [htv] at hu
      · cases h
      · cases h
  | @idSubst m Γ Δ Λ Θ A t s sym hA h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      intro hm env hB
      have ⟨hS, hC⟩ := bad_step hm hB
      have hAt_atom : (A.open₀ t).IsAtomic := by
        cases A with
        | pred _ _ _ => trivial
        | existsE _ => trivial
        | eq _ _ => trivial
        | _ => exact hA
      have hno_true : ∀ u : ClosedTerm, NoIotaExists true (A.open₀ u) := fun u ↦ by
        cases A with
        | pred _ _ _ => trivial | existsE _ => trivial | eq _ _ => trivial
        | _ => exact False.elim hA
      by_cases hts_eq : t = s
      · subst hts_eq
        by_cases hmemG : A.open₀ t ∈ Γ
        · have hG_lift : ∀ χ, χ ∈ Γ →
              NoIotaExists true χ ∧
              (evalV isM2 env Fin.elim0 χ = .t ∨
               (m ≤ 2 ∧ ∃ ψ, χ = .existsE (.iota ψ) ∧ evalT isM2 env Fin.elim0 (.iota ψ) = none) ∨
               (m ≤ 2 ∧ ∃ ψ, χ = .eq (.iota ψ) (.iota ψ) ∧
                 evalT isM2 env Fin.elim0 (.iota ψ) = none) ∨
               (m ≤ 1 ∧ ∃ a ψ, χ = .eq (.param a) (.iota ψ) ∧
                 evalT isM2 env Fin.elim0 (.iota ψ) = none ∧ χ ∉ Δ ∧ χ ∉ Θ ∧
                 (m = 1 → FreshEq a χ ⟨A.open₀ t ::ₘ Γ, Δ, Λ, Θ⟩)) ∨
               (∃ c, χ = nSelfEq c ∧ (m = 0 ∨
                 (m = 1 ∧ selfEq c ∉ A.open₀ t ::ₘ Γ ∧ selfEq c ∉ Λ)))) := by
            intro χ hχ'
            have ⟨hn, hc⟩ := hS.2.1 χ hχ'; refine ⟨hn, ?_⟩
            rcases hc with a | b | d | ⟨hk', a', ψ, heq', htn, hnd, hns, _⟩ | ⟨c, rfl, h5⟩
            · exact Or.inl a
            · exact Or.inr (Or.inl b)
            · exact Or.inr (Or.inr (Or.inl d))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', a', ψ, heq', htn, hnd, hns,
                fun hk1 ↦ False.elim (hC.2.1 hk1 χ hχ' a' ψ heq' htn)⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, Or.inl (h5.elim id
                (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c).1 hχ')))⟩)))
          exact ih₃ (by omega) ⟨fun h ↦ False.elim (hC.1 h),
            fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
              (fun h ↦ h.symm ▸ hG_lift _ hmemG) (hG_lift χ),
            fun χ hχ ↦ by
              have ⟨hn, hc⟩ := hS.2.2.1 χ hχ
              exact ⟨hn, hc.elim Or.inl fun ⟨c, heq, h5⟩ ↦ Or.inr ⟨c, heq, Or.inl
                (h5.elim id (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c).2 (heq ▸ hχ))))⟩⟩,
            fun χ hχ ↦ by
              have ⟨hn, hne, hc⟩ := hS.2.2.2.1 χ hχ; refine ⟨hn, hne, ?_⟩
              rcases hc with a | b | ⟨c, rfl, h3'⟩ | ⟨hk0, c, rfl, _⟩
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (h3'.elim id
                  (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c).1 hχ)))⟩))
              · exact False.elim ((hC.2.2.2.2 hk0 c).1 hχ),
            fun χ hχ ↦ by
              have ⟨hn, hne, hc⟩ := hS.2.2.2.2 χ hχ; refine ⟨hn, hne, ?_⟩
              rcases hc with a | ⟨hat, hu, hng, hnp⟩ | ⟨c, rfl, h3'⟩ | ⟨hk0, c, rfl, _⟩
              · exact Or.inl a
              · exact Or.inr (Or.inl ⟨hat, hu,
                  fun h' ↦ (Multiset.mem_cons.mp h').elim (fun heq ↦ hng (heq ▸ hmemG)) hng, hnp⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (h3'.elim id
                  (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c).2 hχ)))⟩))
              · exact False.elim ((hC.2.2.2.2 hk0 c).2 hχ)⟩
        · by_cases hmemP : A.open₀ t ∈ Λ
          · have ⟨hno, hc⟩ := hB.2.2.1 _ hmemP
            rcases hc with ht | ⟨_, heq, _⟩
            · exact ih₃ (by omega) (bad_addGamma_t hS hC hno ht).1
            · rw [heq] at hAt_atom; exact hAt_atom
          · cases hev : evalV isM2 env Fin.elim0 (A.open₀ t) with
            | t => exact ih₃ (by omega) (bad_addGamma_t hS hC (hno_true t) hev).1
            | f =>
                cases hAt : A.open₀ t with
                | existsE u =>
                    cases u with
                    | param _ => rw [hAt] at hev; simp at hev
                    | bvar i => exact Fin.elim0 i
                    | iota ψ =>
                        have htn : evalT isM2 env Fin.elim0 (.iota ψ) = none := by
                          rw [hAt] at hev
                          cases h : evalT isM2 env Fin.elim0 (.iota ψ) <;>
                            simp [h] at hev; rfl
                        have h3' := bad_addGamma_existsIota (by omega) hS hC htn
                        rw [← hAt] at h3'; exact ih₃ (by omega) h3'
                | pred _ _ _ =>
                    exact ih₂ (by omega) (bad_addSigma_f hS hC (by rw [hAt]; trivial) hev).1
                | eq _ _ => exact ih₂ (by omega) (bad_addSigma_f hS hC (by rw [hAt]; trivial) hev).1
                | _ => rw [hAt] at hAt_atom; exact hAt_atom
            | u =>
                by_cases hne : ∃ ψ, A.open₀ t = .eq (.iota ψ) (.iota ψ) ∧
                    evalT isM2 env Fin.elim0 (.iota ψ) = none
                · rcases hne with ⟨ψ, hAt, htn⟩
                  have h3' := bad_addGamma_eqIotaIota (by omega) hS hC htn
                  rw [← hAt] at h3'; exact ih₃ (by omega) h3'
                · have hno : NoIotaExists false (A.open₀ t) := by
                    cases hAt : A.open₀ t with
                    | pred _ _ _ => trivial | eq _ _ => trivial
                    | existsE u =>
                        rw [hAt] at hev
                        cases h' : evalT isM2 env Fin.elim0 u <;> simp [h'] at hev
                    | _ => rw [hAt] at hAt_atom; exact False.elim hAt_atom
                  exact ih₂ (by omega) (bad_addSigma_u hS hC hAt_atom hno hne hev hmemG hmemP)
      · -- `t ≠ s`
        have hsym_ne : ¬ (∃ ψ, symEq sym t s = .eq (.iota ψ) (.iota ψ) ∧
            evalT isM2 env Fin.elim0 (.iota ψ) = none) := by
          rintro ⟨ψ, heq, _⟩
          cases sym <;> simp only [symEq_false, symEq_true, Formula.eq.injEq] at heq
          · exact hts_eq (heq.1.trans heq.2.symm)
          · exact hts_eq (heq.2.trans heq.1.symm)
        have hsym_no : NoIotaExists false (symEq sym t s) := by cases sym <;> trivial
        have hsym_at : (symEq sym t s).IsAtomic := by cases sym <;> trivial
        cases hev : evalV isM2 env Fin.elim0 (symEq sym t s) with
        | f => exact ih₁ (by omega) (bad_addSigma_f hS hC hsym_no hev).1
        | u =>
            by_cases hmemG : symEq sym t s ∈ Γ
            · have ⟨_, hg⟩ := hB.2.1 _ hmemG
              rcases hg with ht | ⟨_, _, h, _⟩ | ⟨_, ψ, heq, htn⟩ |
                  ⟨hk, a, ψ, heq, htn, _, _, hfrEq⟩ | ⟨_, h, _⟩
              · rw [ht] at hev; cases hev
              · cases sym <;> simp at h
              · exact hsym_ne ⟨ψ, heq, htn⟩
              · have hm0 : m = 0 := by omega
                have hfr' := hfrEq (by omega)
                rw [hm0] at h₂ h₃
                have hax2 := derivableH_zero_iff.mp h₂
                have hax3 := derivableH_zero_iff.mp h₃
                have hm2 := isAxiom_addSigma_inv hB hax2
                have hm3 := isAxiom_addGamma_inv hB hax3
                by_cases hAeq : A.open₀ t = A.open₀ s
                · rw [← hAeq] at hm3
                  rcases hm2 with hg' | hp'
                  · rcases hm3 with hd' | hs'
                    · exact bad_not_axiom hB (Or.inr (Or.inl ⟨_, hAt_atom, hg', hd'⟩))
                    · exact bad_not_axiom hB (Or.inl ⟨_, hAt_atom, hg', hs'⟩)
                  · rcases hm3 with hd' | hs'
                    · have hd_c := (hB.2.2.2.1 _ hd').2.2; have hp_c := (hB.2.2.1 _ hp').2
                      rcases hp_c with ht' | ⟨_, h', _⟩
                      · rcases hd_c with hf' | ⟨_, hu'⟩ | ⟨_, h', _⟩ | ⟨_, _⟩
                        · rw [ht'] at hf'; cases hf'
                        · rw [ht'] at hu'; cases hu'
                        · rw [h'] at hAt_atom; exact hAt_atom
                        · omega
                      · rw [h'] at hAt_atom; exact hAt_atom
                    · exact bad_not_axiom hB (Or.inr (Or.inr (Or.inl ⟨_, hAt_atom, hp', hs'⟩)))
                · have hts_pair : (t = .param a ∧ s = .iota ψ) ∨ (t = .iota ψ ∧ s = .param a) := by
                    cases sym <;>
                      simp only [symEq_false, symEq_true, Formula.eq.injEq] at heq
                    · exact Or.inl heq
                    · exact Or.inr ⟨heq.2, heq.1⟩
                  have hpar := param_mem_open₀_of_ne (a := a) hA hAeq
                  rcases hts_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have hat_a : a ∈ (A.open₀ (.param a)).params := hpar.1 rfl
                    rcases hm2 with hg' | hp'
                    · have hAt_eq : A.open₀ (.param a) = .eq (.param a) (.iota ψ) :=
                        (hfr'.1 _ hg' hat_a).trans heq
                      have hAs_eq : A.open₀ (.iota ψ) = .eq (.iota ψ) (.iota ψ) := by
                        cases A with
                        | eq v₁ v₂ =>
                            simp only [Formula.open₀_eq] at hAt_eq hAeq ⊢
                            injection hAt_eq with _ hv1 hv2
                            have hv2' : v₂ = .iota ψ := by
                              cases v₂ with
                              | param _ => simp at hv2
                              | bvar _ => simp at hv2
                              | iota χ => simp only [Term.bind_iota,
                                Term.iota.injEq] at hv2; rw [hv2]
                            have hv1' : v₁ = .bvar 0 := by
                              cases v₁ with
                              | param b =>
                                  simp only [Term.bind_param, Term.param.injEq] at hv1
                                  subst hv1; subst hv2'
                                  exact False.elim (hAeq rfl)
                              | bvar i => exact congrArg Term.bvar (Subsingleton.elim i 0)
                              | iota _ => simp at hv1
                            rw [hv1', hv2']; rfl
                        | _ => simp at hAt_eq
                      rw [hAs_eq] at hm3
                      rcases hm3 with hd' | hs'
                      · exact (hB.2.2.2.1 _ hd').2.1 ⟨ψ, rfl, htn⟩
                      · exact (hB.2.2.2.2 _ hs').2.1 ⟨ψ, rfl, htn⟩
                    · exact hfr'.2.2.1 _ hp' hat_a
                  · have has_a : a ∈ (A.open₀ (.param a)).params := hpar.2 rfl
                    rcases hm3 with hd' | hs'
                    · exact hfr'.2.1 _ hd' has_a
                    · exact hfr'.2.2.2 _ hs' has_a
              · cases sym <;> simp at h
            · have hmemP : symEq sym t s ∉ Λ := fun hmem ↦ by
                have ⟨_, hp⟩ := hB.2.2.1 _ hmem
                rcases hp with ht | ⟨_, h, _⟩
                · rw [ht] at hev; cases hev
                · cases sym <;> simp at h
              exact ih₁ (by omega) (bad_addSigma_u hS hC hsym_at hsym_no hsym_ne hev hmemG hmemP)
        | t =>
            have hts_val : evalT isM2 env Fin.elim0 t = evalT isM2 env Fin.elim0 s := by
              cases sym <;> cases ht1 : evalT isM2 env Fin.elim0 t <;>
                cases hs1 : evalT isM2 env Fin.elim0 s <;>
                simp [ht1, hs1] at hev ⊢ <;> simp [hev]
            have ht_some : (evalT isM2 env Fin.elim0 t).isSome = true := by
              cases sym <;> cases h1 : evalT isM2 env Fin.elim0 t <;>
                cases h2 : evalT isM2 env Fin.elim0 s <;>
                simp [h1, h2] at hev ⊢
            have hAeq : evalV isM2 env Fin.elim0 (A.open₀ t) =
                evalV isM2 env Fin.elim0 (A.open₀ s) := evalV_open₀_eq env hts_val A
            cases hevA : evalV isM2 env Fin.elim0 (A.open₀ t) with
            | t => exact ih₃ (by omega) (bad_addGamma_t hS hC (hno_true s) (hAeq.symm.trans hevA)).1
            | f =>
                cases hAt : A.open₀ t with
                | existsE u =>
                    cases u with
                    | param _ => rw [hAt] at hevA; simp at hevA
                    | bvar i => exact Fin.elim0 i
                    | iota ψ =>
                        have htn : evalT isM2 env Fin.elim0 (.iota ψ) = none := by
                          rw [hAt] at hevA
                          cases h : evalT isM2 env Fin.elim0 (.iota ψ) <;>
                            simp [h] at hevA; rfl
                        have hAs : A.open₀ s = .existsE (.iota ψ) := by
                          cases A with
                          | existsE v =>
                              cases v with
                              | param _ => simp at hAt
                              | bvar _ =>
                                  simp only [Formula.open₀_existsE, Term.bind_bvar] at hAt
                                  injection hAt with _ htu; rw [htu, htn] at ht_some; cases ht_some
                              | iota _ =>
                                simp only [Formula.open₀_existsE, Term.bind_iota] at hAt ⊢
                                exact hAt
                          | _ => simp at hAt
                        have h3' := bad_addGamma_existsIota (by omega) hS hC htn
                        rw [← hAs] at h3'; exact ih₃ (by omega) h3'
                | pred _ _ _ =>
                    exact ih₂ (by omega) (bad_addSigma_f hS hC (by rw [hAt]; trivial) hevA).1
                | eq _ _ =>
                    exact ih₂ (by omega) (bad_addSigma_f hS hC (by rw [hAt]; trivial) hevA).1
                | _ => rw [hAt] at hAt_atom; exact hAt_atom
            | u =>
                by_cases hne : ∃ ψ, A.open₀ t = .eq (.iota ψ) (.iota ψ) ∧
                    evalT isM2 env Fin.elim0 (.iota ψ) = none
                · rcases hne with ⟨ψ, hAt, htn⟩
                  have hAs : A.open₀ s = .eq (.iota ψ) (.iota ψ) := by
                    cases A with
                    | eq v₁ v₂ =>
                        simp only [Formula.open₀_eq] at hAt ⊢
                        injection hAt with _ hv1 hv2
                        have hfix : ∀ v : Term 1, v.bind (fun _ ↦ t) = .iota ψ → v = .iota ψ := by
                          intro v hv; cases v with
                          | param _ => simp at hv
                          | bvar _ =>
                              simp only [Term.bind_bvar] at hv; rw [hv,
                                htn] at ht_some; cases ht_some
                          | iota _ => simp only [Term.bind_iota, Term.iota.injEq] at hv; rw [hv]
                        rw [hfix v₁ hv1, hfix v₂ hv2]; rfl
                    | _ => simp at hAt
                  have h3' := bad_addGamma_eqIotaIota (by omega) hS hC htn
                  rw [← hAs] at h3'; exact ih₃ (by omega) h3'
                · by_cases hmemG : A.open₀ t ∈ Γ
                  · have ⟨_, hg⟩ := hB.2.1 _ hmemG
                    rcases hg with ht' | ⟨_, _, h, _⟩ | ⟨_, ψ, heq', htn⟩ |
                        ⟨hk, a, ψ, hAt, htn, _, _, hfrEq⟩ | ⟨_, h, _⟩
                    · rw [ht'] at hevA; cases hevA
                    · rw [h] at hevA; simp only [evalV_existsE] at hevA
                      split at hevA <;> cases hevA
                    · exact hne ⟨ψ, heq', htn⟩
                    · have hm0 : m = 0 := by omega
                      have hfr' := hfrEq (by omega)
                      rw [hm0] at h₁ h₃
                      have hax1 := derivableH_zero_iff.mp h₁
                      have hax3 := derivableH_zero_iff.mp h₃
                      have hm1 := isAxiom_addSigma_inv hB hax1
                      have hm3 := isAxiom_addGamma_inv hB hax3
                      by_cases hAeq : A.open₀ t = A.open₀ s
                      · rw [← hAeq, hAt] at hm3
                        rcases hm3 with hd' | hs'
                        · exact hfr'.2.1 _ hd' (by simp)
                        · exact hfr'.2.2.2 _ hs' (by simp)
                      · have ht_pa : t = .param a := by
                          cases A with
                          | eq v₁ v₂ =>
                              simp only [Formula.open₀_eq] at hAt hAeq
                              injection hAt with _ hv1 hv2
                              have hv2' : v₂ = .iota ψ := by
                                cases v₂ with
                                | param _ => simp at hv2
                                | bvar _ =>
                                    simp only [Term.bind_bvar] at hv2
                                    rw [hv2, htn] at ht_some; cases ht_some
                                | iota _ =>
                                    simp only [Term.bind_iota, Term.iota.injEq] at hv2
                                    exact congrArg Term.iota hv2
                              cases v₁ with
                              | param _ =>
                                  simp only [Term.bind_param, Term.param.injEq] at hv1
                                  subst hv1; subst hv2'; exact False.elim (hAeq rfl)
                              | bvar _ => simp only [Term.bind_bvar] at hv1; exact hv1
                              | iota _ => simp at hv1
                          | _ => simp at hAt
                        have ha_sym : a ∈ (symEq sym t s).params := by
                          subst ht_pa; cases sym <;> simp
                        rcases hm1 with hg1 | hp1
                        · have heq_sym := hfr'.1 _ hg1 ha_sym
                          rw [heq_sym, hAt] at hev
                          simp only [evalV_eq, htn] at hev
                          cases evalT isM2 env Fin.elim0 (.param a) <;> cases hev
                        · exact hfr'.2.2.1 _ hp1 ha_sym
                    · rw [h] at hAt_atom; exact hAt_atom
                  · have hmemP : A.open₀ t ∉ Λ := fun hmem ↦ by
                      have ⟨_, hp⟩ := hB.2.2.1 _ hmem
                      rcases hp with ht' | ⟨_, h, _⟩
                      · rw [ht'] at hevA; cases hevA
                      · rw [h] at hAt_atom; exact hAt_atom
                    have hno : NoIotaExists false (A.open₀ t) := by
                      cases hAt : A.open₀ t with
                      | pred _ _ _ => trivial | eq _ _ => trivial
                      | existsE u =>
                          rw [hAt] at hevA
                          cases h' : evalT isM2 env Fin.elim0 u <;> simp [h'] at hevA
                      | _ => rw [hAt] at hAt_atom; exact False.elim hAt_atom
                    exact ih₂ (by omega) (bad_addSigma_u hS hC hAt_atom hno hne hevA hmemG hmemP)
  | @idRefl m Γ Δ Λ Θ t _ _ ih =>
      intro hm env hB
      have ⟨hS, hC⟩ := bad_step hm hB
      cases htv : evalT isM2 env Fin.elim0 t with
      | some d =>
          exact ih (by omega) (bad_addGamma_t (φ := .eq t t) hS hC trivial
            (by simp [htv])).1
      | none =>
          cases t with
          | param _ => simp at htv
          | bvar i => exact Fin.elim0 i
          | iota ψ => exact ih (by omega) (bad_addGamma_eqIotaIota (by omega) hS hC htv)
  | @eIota m Γ Δ Λ Θ ψ a hEd hfr _ ih =>
      intro hm env hB
      cases htv : evalT isM2 env Fin.elim0 (.iota ψ) with
      | some d =>
          let env' := Function.update env a d
          have hB' := bad_congr hfr (fun x hx ↦ (Function.update_of_ne hx d env).symm) hB
          have ⟨hS, hC⟩ := bad_step hm hB'
          have haψ : a ∉ ψ.params := fun h ↦ hfr.1 _ hEd (by simpa using h)
          have htv' : evalT isM2 env' Fin.elim0 (.iota ψ) = some d := by
            rw [evalT_congr (.iota ψ) (fun x hx ↦
              Function.update_of_ne (fun h ↦ haψ (by subst h; simpa using hx)) d env)]
            exact htv
          have hd_dom : domVal isM2 d = d := by
            cases isM2 with
            | true => rfl
            | false =>
                simp only [evalT_iota] at htv; split at htv
                · cases htv
                · simp only [Bool.false_eq_true, ↓reduceIte] at htv
                  split at htv
                  · cases htv; rfl
                  · cases htv
          exact ih (by omega) (bad_addGamma_t (φ := .eq (.param a) (.iota ψ)) hS hC trivial
            (by
              dsimp only [env'] at htv'
              simp only [evalV_eq, htv']; simp [hd_dom])).1
      | none =>
          have ⟨_, hg⟩ := hB.2.1 _ hEd
          have hm1 : m ≤ 1 := by
            rcases hg with ht | ⟨hk, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩
            · simp [htv] at ht
            · omega
            · cases h
            · cases h
            · cases h
          have ⟨hS, hC⟩ := bad_step hm hB
          have hnd : Formula.eq (.param a) (.iota ψ) ∉ Δ := fun h' ↦ hfr.2.1 _ h' (by simp)
          have hns : Formula.eq (.param a) (.iota ψ) ∉ Θ := fun h' ↦ hfr.2.2.2 _ h' (by simp)
          refine ih (by omega) (env := env) ⟨fun h ↦ False.elim (hC.1 h),
            fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
              (fun h ↦ by
                subst h
                exact ⟨trivial, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm1, a, ψ, rfl, htv, hnd, hns,
                  fun _ ↦ ⟨fun χ' hχ' ha' ↦ (Multiset.mem_cons.mp hχ').elim id
                    (fun h'' ↦ False.elim (hfr.1 χ' h'' ha')),
                    hfr.2.1, hfr.2.2.1, hfr.2.2.2⟩⟩)))⟩)
              (fun hχ' ↦ ?_),
            fun χ hχ ↦ ?_, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
          · have ⟨hn, hc'⟩ := hS.2.1 χ hχ'; refine ⟨hn, ?_⟩
            rcases hc' with a' | b | d | ⟨hk', a', ψ', heq', htn', hnd', hns', _⟩ | ⟨c, rfl, h5⟩
            · exact Or.inl a'
            · exact Or.inr (Or.inl b)
            · exact Or.inr (Or.inr (Or.inl d))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk', a', ψ', heq', htn', hnd', hns',
                fun hk1 ↦ False.elim (hC.2.1 hk1 χ hχ' a' ψ' heq' htn')⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, Or.inl (h5.elim id
                (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c).1 hχ')))⟩)))
          · have ⟨hn, hc'⟩ := hS.2.2.1 χ hχ
            exact ⟨hn, hc'.elim Or.inl fun ⟨c, heq, h5⟩ ↦ Or.inr ⟨c, heq, Or.inl
              (h5.elim id (fun ⟨hk1, _⟩ ↦ False.elim ((hC.2.2.1 hk1 c).2 (heq ▸ hχ))))⟩⟩
          · have ⟨hn, hne, hc'⟩ := hS.2.2.2.1 χ hχ; refine ⟨hn, hne, ?_⟩
            rcases hc' with a' | b | ⟨c, rfl, h3'⟩ | ⟨hk0, c, rfl, _⟩
            · exact Or.inl a'
            · exact Or.inr (Or.inl b)
            · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (h3'.elim id
                (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c).1 hχ)))⟩))
            · exact False.elim ((hC.2.2.2.2 hk0 c).1 hχ)
          · have ⟨hn, hne, hc'⟩ := hS.2.2.2.2 χ hχ; refine ⟨hn, hne, ?_⟩
            rcases hc' with a' | ⟨hat', hu, hng, hnp⟩ | ⟨c, rfl, h3'⟩ | ⟨hk0, c, rfl, _⟩
            · exact Or.inl a'
            · exact Or.inr (Or.inl ⟨hat', hu, fun hm' ↦ (Multiset.mem_cons.mp hm').elim
                (fun h ↦ hns (h ▸ hχ)) hng, hnp⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl (h3'.elim id
                (fun ⟨hk2, _⟩ ↦ False.elim ((hC.2.2.2.1 hk2 c).2 hχ)))⟩))
            · exact False.elim ((hC.2.2.2.2 hk0 c).2 hχ)
  | @ddGamma1 m Γ Δ Λ Θ ψ c hEq hEc _ ih =>
      intro hm env hB
      have ⟨_, hg⟩ := hB.2.1 _ hEq
      rcases hg with ht | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨hk, a, ψ', heq, _, _, _, hfrEq⟩ | ⟨_, h, _⟩
      · have ⟨hS, hC⟩ := bad_step hm hB
        exact ih (by omega) (bad_addGamma_t hS hC (noIotaExists_toFormula _) (evalV_dd_pos ht)).1
      · cases h
      · cases h
      · injection heq with _ hca _; cases hca
        have := (hfrEq (by omega)).1 (.existsE (.param c)) hEc (by simp); cases this
      · cases h
  | @ddPi1 m Γ Δ Λ Θ ψ c hEq _ _ ih =>
      intro hm env hB
      have ⟨_, hp⟩ := hB.2.2.1 _ hEq
      rcases hp with ht | ⟨_, h, _⟩
      · have ⟨hS, hC⟩ := bad_step hm hB
        exact ih (by omega) (bad_addPi_t hS hC (noIotaExists_toFormula _) (evalV_dd_pos ht)).1
      · cases h
  | @ddGamma2 m Γ Δ Λ Θ ψ b c hEq _ hEc _ _ ih₁ ih₂ =>
      intro hm env hB
      have ⟨_, hg⟩ := hB.2.1 _ hEq
      rcases hg with ht | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
          ⟨hk, a, ψ', heq, _, _, _, hfrEq⟩ | ⟨_, h, _⟩
      · have ⟨hS, hC⟩ := bad_step hm hB
        by_cases hbc : domVal isM2 (env b) = domVal isM2 (env c)
        · exact ih₂ (by omega) (bad_addGamma_t (φ := .eq (.param b) (.param c)) hS hC trivial
            (by simp [hbc])).1
        · by_cases hdd : ψ = ddCtrBody
          · subst hdd; exact ih₁ (by omega) (bad_addSigma_nnSelfEq hm hB)
          · exact ih₁ (by omega) (bad_addSigma_f hS hC (noIotaExists_toFormula _)
              (evalV_dd_neg ht hbc hdd)).1
      · cases h
      · cases h
      · injection heq with _ hca _; cases hca
        have := (hfrEq (by omega)).1 (.existsE (.param c)) hEc (by simp); cases this
      · cases h
  | @ddPi2 m Γ Δ Λ Θ ψ b c hEq _ _ _ _ ih₁ ih₂ =>
      intro hm env hB
      have ⟨_, hp⟩ := hB.2.2.1 _ hEq
      rcases hp with ht | ⟨_, h, _⟩
      · have ⟨hS, hC⟩ := bad_step hm hB
        by_cases hbc : domVal isM2 (env b) = domVal isM2 (env c)
        · exact ih₂ (by omega) (bad_addPi_t (φ := .eq (.param b) (.param c)) hS hC trivial
            (by simp [hbc])).1
        · by_cases hdd : ψ = ddCtrBody
          · subst hdd; exact ih₁ (by omega) (bad_addDelta_nnSelfEq hm hB)
          · exact ih₁ (by omega) (bad_addDelta_f hS hC (noIotaExists_toFormula _)
              (evalV_dd_neg ht hbc hdd)).1
      · cases h
  | @ddSigma m Γ Δ Λ Θ ψ a c _ hfr _ _ ih₁ ih₂ =>
      intro hm env hB
      have ⟨_, _, hc⟩ := hB.2.2.2.2 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _)
      have hD := bad_dropSigma hB
      have hnt : evalV isM2 env Fin.elim0 (.eq (.param c) (.iota ψ)) ≠ .t := by
        rcases hc with hf | ⟨_, hu, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
        · rw [hf]; decide
        · rw [hu]; decide
        · cases h
        · cases h
      cases hψc : evalBF isM2 env (fun _ ↦ domVal isM2 (env c)) ψ with
      | false =>
          have ⟨hS, hC⟩ := bad_step hm hD
          have hf : evalV isM2 env Fin.elim0 (ψ.openParam c).toFormula = .f := by
            rw [evalV_toFormula, BaseFormula.openParam_eq_bind, evalBF_bind]
            have hfn : (fun _ : Fin 1 ↦ evalBT isM2 env Fin.elim0 (.param c)) =
                (fun _ ↦ domVal isM2 (env c)) := rfl
            rw [hfn, hψc]; rfl
          exact ih₁ (by omega) (bad_addSigma_f hS hC (noIotaExists_toFormula _) hf).1
      | true =>
          cases isM2 with
          | false =>
              have hdd : ψ = ddCtrBody := by
                by_contra hne
                simp only [domVal_false] at hψc
                simp only [evalV_eq, evalT_param, evalT_iota, domVal_false, hne,
                  Bool.false_eq_true, ↓reduceIte, hψc] at hnt
                exact hnt rfl
              subst hdd; exact ih₁ (by omega) (bad_addSigma_nnSelfEq hm hD)
          | true =>
              have hψother := evalV_dd_other_true hnt hψc
              let env' := Function.update env a (!(env c))
              have hB' := bad_congr hfr
                (fun x hx ↦ (Function.update_of_ne hx (!(env c)) env).symm) hB
              have haψ : a ∉ ψ.params := fun h ↦
                hfr.2.2.2 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [h])
              have hac : c ≠ a := fun h ↦
                hfr.2.2.2 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [h])
              have hEqf : evalV true env' Fin.elim0 (.eq (.param a) (.param c)) = .f := by
                simp only [evalV_eq, evalT_param, domVal_true, env', Function.update_self,
                  Function.update_of_ne hac]
                cases env c <;> rfl
              have hψa : evalV true env' Fin.elim0 (ψ.openParam a).toFormula = .t := by
                rw [evalV_toFormula, BaseFormula.openParam_eq_bind, evalBF_bind]
                have hfn : (fun _ : Fin 1 ↦ evalBT true env' Fin.elim0 (.param a)) =
                    (fun _ ↦ !(env c)) := by funext _; simp [env']
                rw [hfn, evalBF_congr ψ (fun x hx ↦
                  Function.update_of_ne (fun h ↦ haψ (by subst h; exact hx)) (!(env c)) env),
                  hψother]; rfl
              have ⟨hS, hC⟩ := bad_step hm (bad_dropSigma hB')
              have ⟨h1, hC1⟩ := bad_addSigma_f (φ := .eq (.param a) (.param c)) hS hC trivial hEqf
              have ⟨h2, hC2⟩ := bad_addGamma_t h1 hC1 (noIotaExists_toFormula _) hψa
              exact ih₂ (by omega) (bad_addGamma_t (φ := .existsE (.param a)) h2 hC2 trivial
                (by simp)).1
  | @ddDelta m Γ Δ Λ Θ ψ a c _ hfr _ _ ih₁ ih₂ =>
      intro hm env hB
      have ⟨_, _, hc⟩ := hB.2.2.2.1 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _)
      have hD := bad_dropDelta hB
      have hnt : evalV isM2 env Fin.elim0 (.eq (.param c) (.iota ψ)) ≠ .t := by
        rcases hc with hf | ⟨_, hu⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
        · rw [hf]; decide
        · rw [hu]; decide
        · cases h
        · cases h
      cases hψc : evalBF isM2 env (fun _ ↦ domVal isM2 (env c)) ψ with
      | false =>
          have ⟨hS, hC⟩ := bad_step hm hD
          have hf : evalV isM2 env Fin.elim0 (ψ.openParam c).toFormula = .f := by
            rw [evalV_toFormula, BaseFormula.openParam_eq_bind, evalBF_bind]
            have hfn : (fun _ : Fin 1 ↦ evalBT isM2 env Fin.elim0 (.param c)) =
                (fun _ ↦ domVal isM2 (env c)) := rfl
            rw [hfn, hψc]; rfl
          exact ih₁ (by omega) (bad_addDelta_f hS hC (noIotaExists_toFormula _) hf).1
      | true =>
          cases isM2 with
          | false =>
              have hdd : ψ = ddCtrBody := by
                by_contra hne
                simp only [domVal_false] at hψc
                simp only [evalV_eq, evalT_param, evalT_iota, domVal_false, hne,
                  Bool.false_eq_true, ↓reduceIte, hψc] at hnt
                exact hnt rfl
              subst hdd; exact ih₁ (by omega) (bad_addDelta_nnSelfEq hm hD)
          | true =>
              have hψother := evalV_dd_other_true hnt hψc
              let env' := Function.update env a (!(env c))
              have hB' := bad_congr hfr
                (fun x hx ↦ (Function.update_of_ne hx (!(env c)) env).symm) hB
              have haψ : a ∉ ψ.params := fun h ↦
                hfr.2.1 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [h])
              have hac : c ≠ a := fun h ↦
                hfr.2.1 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [h])
              have hEqf : evalV true env' Fin.elim0 (.eq (.param a) (.param c)) = .f := by
                simp only [evalV_eq, evalT_param, domVal_true, env', Function.update_self,
                  Function.update_of_ne hac]
                cases env c <;> rfl
              have hψa : evalV true env' Fin.elim0 (ψ.openParam a).toFormula = .t := by
                rw [evalV_toFormula, BaseFormula.openParam_eq_bind, evalBF_bind]
                have hfn : (fun _ : Fin 1 ↦ evalBT true env' Fin.elim0 (.param a)) =
                    (fun _ ↦ !(env c)) := by funext _; simp [env']
                rw [hfn, evalBF_congr ψ (fun x hx ↦
                  Function.update_of_ne (fun h ↦ haψ (by subst h; exact hx)) (!(env c)) env),
                  hψother]; rfl
              have ⟨hS, hC⟩ := bad_step hm (bad_dropDelta hB')
              have ⟨h1, hC1⟩ := bad_addDelta_f (φ := .eq (.param a) (.param c)) hS hC trivial hEqf
              have ⟨h2, hC2⟩ := bad_addPi_t h1 hC1 (noIotaExists_toFormula _) hψa
              exact ih₂ (by omega) (bad_addGamma_t (φ := .existsE (.param a)) h2 hC2 trivial
                (by simp)).1

/-! ### Finite height-1/2/3 analysis for `contrB` and refutation of height-preserving `(⇒ C |)` -/

/-- The contracted bisequent `contrB` satisfies `Bad` in the 1-element model `M₁`. -/
theorem bad_contrB_M1 (k : ℕ) :
    Bad false k (fun _ ↦ false) contrB := by
  refine ⟨fun _ c ↦ ⟨?_, by simp [contrB_eq]⟩, fun φ hφ ↦ ?_, fun φ hφ ↦ by simp [contrB_eq] at hφ,
    fun φ hφ ↦ ?_, fun φ hφ ↦ by simp [contrB_eq] at hφ⟩
  · simp [contrB_eq, contrU_eq, selfEq_eq]
  · simp only [contrB_eq, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ
    rcases hφ with rfl | rfl
    · exact ⟨trivial, Or.inl (by simp)⟩
    · exact ⟨⟨trivial, trivial⟩,
        Or.inl (by simp [contrU_eq])⟩
  · simp only [contrB_eq, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ
    subst hφ
    exact ⟨trivial, (by rintro ⟨_, h, _⟩; simp [contrF_eq] at h),
      Or.inr (Or.inl ⟨trivial, by simp [contrF_eq]⟩)⟩

/-- The second `(⇒ ι |)` premise of `contrB` satisfies `Bad` in the 2-element model. -/
theorem bad_contrB_ddDelta_M2 {k : ℕ} {a : ℕ} (ha0 : a ≠ 0) :
    Bad true k (fun x ↦ decide (x = a))
      ⟨.existsE (.param a) ::ₘ .existsE (.param 0) ::ₘ contrU ::ₘ 0,
        .eq (.param a) (.param 0) ::ₘ 0,
        (ddCtrBody.openParam a).toFormula ::ₘ 0, 0⟩ := by
  let env : ℕ → Bool := fun x ↦ decide (x = a)
  have he0 : env 0 = false := decide_eq_false ha0.symm
  refine ⟨fun _ c ↦ ⟨?_, ?_⟩, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_,
    fun φ hφ ↦ by simp at hφ⟩
  · simp [contrU_eq, selfEq_eq]
  · simp [ddCtrBody_eq, selfEq_eq]
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact ⟨trivial, Or.inl (by simp)⟩
    · exact ⟨trivial, Or.inl (by simp)⟩
    · exact ⟨⟨trivial, trivial⟩, Or.inl (by
        simp [contrU_eq, env, he0])⟩
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
    exact ⟨noIotaExists_toFormula _, Or.inl (by
      simp [ddCtrBody_eq])⟩
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hφ; subst hφ
    exact ⟨trivial, (by rintro ⟨_, h, _⟩; cases h),
      Or.inl (by simp [env, he0])⟩

end ContractionAux

end Papers.arxiv_2412_01712

end
