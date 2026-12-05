module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.ConfigConnectivity

/-!
# Counterexample to `lem:irred-q-implies-exchangeable` Without Swap-Symmetry

Constructs an explicit 3-state interaction `nonSwapIrreqFinThree` showing that without the
unstated swap-invariance hypothesis on `Interaction`, `IsIrreduciblyQuantified` does not imply
`IsExchangeable` (`main.tex:144-148, 225-231, 325-340`).

## Main declarations

- `Papers.arxiv_2410_11292.nonSwapIrreqFinThree`: explicit 3-state interaction on `Fin 3`.
- `Papers.arxiv_2410_11292.nonSwapIrreqFinThree_not_isExchangeable`: failure of exchangeability.
- `Papers.arxiv_2410_11292.exists_fin_three_isIrreduciblyQuantified_not_isExchangeable`: proof
  that `nonSwapIrreqFinThree` is irreducibly quantified yet not exchangeable.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Finset Relation

/-- Three-state interaction with edges `(0,2) ↔ (1,1)`, `(0,1) ↔ (1,0)`, and `(1,2) ↔ (2,1)`.
It is irreducibly quantified (`def:irreq`) yet not exchangeable (`(2,0)` is isolated in `φ`). -/
def nonSwapIrreqFinThree : Interaction (Fin 3) where
  phi :=
    { Adj u v :=
        (u = (0, 2) ∧ v = (1, 1)) ∨ (u = (1, 1) ∧ v = (0, 2)) ∨
        (u = (0, 1) ∧ v = (1, 0)) ∨ (u = (1, 0) ∧ v = (0, 1)) ∨
        (u = (1, 2) ∧ v = (2, 1)) ∨ (u = (2, 1) ∧ v = (1, 2)) }
  symm _ _ h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      tauto
  loopless _ h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)

/-- `nonSwapIrreqFinThree` fails exchangeability because `(2, 0)` has no outgoing edges. -/
theorem nonSwapIrreqFinThree_not_isExchangeable : ¬ nonSwapIrreqFinThree.IsExchangeable := by
  rw [Interaction.isExchangeable_iff]
  intro h
  have hreach := h 2 0
  rw [ReflTransGen.cases_head_iff] at hreach
  rcases hreach with heq | ⟨b, hab, _⟩
  · exact absurd heq (by decide)
  · rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact absurd h1 (by decide)

private lemma nonSwapIrreqFinThree_swapClosure_sum {u v : Fin 3 × Fin 3}
    (h : nonSwapIrreqFinThree.swapClosure.phi.Adj u v) :
    (u.1 : ℕ) + u.2 = (v.1 : ℕ) + v.2 := by
  have hsum_adj : ∀ a b : Fin 3 × Fin 3,
      nonSwapIrreqFinThree.phi.Adj a b → (a.1 : ℕ) + a.2 = (b.1 : ℕ) + b.2 := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      decide
  rcases (Interaction.swapClosure_adj nonSwapIrreqFinThree u v).mp h with h1 | h2
  · exact hsum_adj u v h1
  · have := hsum_adj u.swap v.swap h2
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    omega

/-- Explicit `Fin 3` counterexample showing `def:irreq` does not imply `IsExchangeable` without
the missing swap-invariance hypothesis in `def:interaction` (`main.tex:146, 228, 337`). -/
theorem exists_fin_three_isIrreduciblyQuantified_not_isExchangeable :
    nonSwapIrreqFinThree.IsIrreduciblyQuantified ∧ ¬ nonSwapIrreqFinThree.IsExchangeable := by
  refine ⟨?_, nonSwapIrreqFinThree_not_isExchangeable⟩
  rw [← Interaction.isIrreduciblyQuantified_swapClosure_iff]
  intro X _ G hG η η' hsum
  rw [Interaction.configDigraph_toWCC_eq_iff nonSwapIrreqFinThree.swapClosure G]
  classical
  have hsumVal : ∑ x : X, ((η x : Fin 3) : ℝ) = ∑ x : X, ((η' x : Fin 3) : ℝ) := by
    have hmem : (fun s : Fin 3 ↦ ((s : ℕ) : ℝ)) ∈ nonSwapIrreqFinThree.swapClosure.mapPhi := by
      rw [Interaction.mem_mapPhi_iff, Interaction.isConserved_iff]
      intro s t s' t' hadj
      have hnat := nonSwapIrreqFinThree_swapClosure_sum hadj
      exact_mod_cast hnat
    simpa [Interaction.configSum_def] using hsum ⟨_, hmem⟩
  have hsumNat : ∑ x : X, (η x : ℕ) = ∑ x : X, (η' x : ℕ) := by
    exact_mod_cast hsumVal
  rcases le_or_gt (Fintype.card X) 1 with hcard | hcard
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hcard
    rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
    · have : η = η' := by ext x; exact hE.elim x
      subst this; exact .refl
    · have huniv : (Finset.univ : Finset X) = {x₀} := by
        ext x; simp [Subsingleton.elim x x₀]
      rw [huniv, Finset.sum_singleton, Finset.sum_singleton] at hsumNat
      have : η = η' := by
        ext x
        rw [Subsingleton.elim x x₀]
        exact hsumNat
      subst this
      exact .refl
  · have hex_edge : ∃ a b : X, G.Adj a b := by
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
      obtain ⟨w⟩ := hG.preconnected a b
      cases w with
      | nil => exact absurd rfl hab
      | @cons _ c _ hac _ => exact ⟨a, c, hac⟩
    obtain ⟨a₀, b₀, hab₀⟩ := hex_edge
    have hEx : nonSwapIrreqFinThree.swapClosure.IsExchangeable := by
      rw [Interaction.isExchangeable_iff]
      intro s t
      have h01 : nonSwapIrreqFinThree.swapClosure.phi.Adj (0, 1) (1, 0) :=
        Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have h10 : nonSwapIrreqFinThree.swapClosure.phi.Adj (1, 0) (0, 1) :=
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have h12 : nonSwapIrreqFinThree.swapClosure.phi.Adj (1, 2) (2, 1) :=
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      have h21 : nonSwapIrreqFinThree.swapClosure.phi.Adj (2, 1) (1, 2) :=
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
      have h02 : nonSwapIrreqFinThree.swapClosure.phi.Adj (0, 2) (1, 1) :=
        Or.inl (Or.inl ⟨rfl, rfl⟩)
      have h11 : nonSwapIrreqFinThree.swapClosure.phi.Adj (1, 1) (2, 0) :=
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have h20 : nonSwapIrreqFinThree.swapClosure.phi.Adj (2, 0) (1, 1) :=
        Or.inr (Or.inl ⟨rfl, rfl⟩)
      have h11' : nonSwapIrreqFinThree.swapClosure.phi.Adj (1, 1) (0, 2) :=
        Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      fin_cases s <;> fin_cases t
      · exact .refl
      · exact .single h01
      · exact .head h02 (.single h11)
      · exact .single h10
      · exact .refl
      · exact .single h12
      · exact .head h20 (.single h11')
      · exact .single h21
      · exact .refl
    let countVal (ζ : X → Fin 3) (v : Fin 3) : ℕ := #{x : X | ζ x = v}
    have hswapReach : ∀ ζ : X → Fin 3, ∀ x y : X,
        ReflTransGen (nonSwapIrreqFinThree.swapClosure.configDigraph G).Adj
          ζ (Interaction.configSwap ζ x y) :=
      fun ζ x y ↦ Interaction.configSwap_reachable_of_isExchangeable
        nonSwapIrreqFinThree.swapClosure hEx hG ζ x y
    have reduceAll : ∀ m : ℕ, ∀ ζ : X → Fin 3, countVal ζ 2 = m →
        ∃ ζ' : X → Fin 3,
          ReflTransGen (nonSwapIrreqFinThree.swapClosure.configDigraph G).Adj ζ ζ' ∧
          (∀ x y : X, x ≠ y → ¬ (ζ' x = 0 ∧ ζ' y = 2)) ∧
          ∑ x : X, (ζ' x : ℕ) = ∑ x : X, (ζ x : ℕ) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro ζ hm
        by_cases hex : ∃ x y : X, x ≠ y ∧ ζ x = 0 ∧ ζ y = 2
        · obtain ⟨x, y, hxy, hx0, hy2⟩ := hex
          have h1 : ReflTransGen (nonSwapIrreqFinThree.swapClosure.configDigraph G).Adj
              ζ (Interaction.configSwap ζ x a₀) := hswapReach ζ x a₀
          let ζ₁ := Interaction.configSwap ζ x a₀
          let y₁ := Equiv.swap x a₀ y
          have hy₁2 : ζ₁ y₁ = 2 := by simp [ζ₁, Interaction.configSwap_apply, y₁, hy2]
          have ha₀0 : ζ₁ a₀ = 0 := by simp [ζ₁, Interaction.configSwap_apply, hx0]
          have hy₁a₀ : y₁ ≠ a₀ := by
            intro heq
            have : y = x := (Equiv.swap x a₀).injective (by simpa [y₁] using heq)
            exact hxy this.symm
          have h2 : ReflTransGen (nonSwapIrreqFinThree.swapClosure.configDigraph G).Adj
              ζ₁ (Interaction.configSwap ζ₁ y₁ b₀) := hswapReach ζ₁ y₁ b₀
          let ζ₂ := Interaction.configSwap ζ₁ y₁ b₀
          have hb₀_ne_a₀ : b₀ ≠ a₀ := (G.ne_of_adj hab₀).symm
          have hζ₂a₀ : ζ₂ a₀ = 0 := by
            dsimp only [ζ₂]
            rw [Interaction.configSwap_apply,
              Equiv.swap_apply_of_ne_of_ne hy₁a₀.symm hb₀_ne_a₀.symm, ha₀0]
          have hζ₂b₀ : ζ₂ b₀ = 2 := by
            simp [ζ₂, Interaction.configSwap_apply, hy₁2]
          let ζ₃ : X → Fin 3 := fun z ↦ if z = a₀ then 1 else if z = b₀ then 1 else ζ₂ z
          have h3 : ReflTransGen (nonSwapIrreqFinThree.swapClosure.configDigraph G).Adj
              ζ₂ ζ₃ := by
            have hζ₃a₀ : ζ₃ a₀ = 1 := by simp [ζ₃]
            have hζ₃b₀ : ζ₃ b₀ = 1 := by simp [ζ₃, hb₀_ne_a₀]
            refine .single ⟨a₀, b₀, hab₀, Or.inl (Or.inl ⟨Prod.ext hζ₂a₀ hζ₂b₀,
              Prod.ext hζ₃a₀ hζ₃b₀⟩), fun z hza hzb ↦ by simp [ζ₃, hza, hzb]⟩
          have hζ_ζ₃ := h1.trans (h2.trans h3)
          have hsum₃ : ∑ x : X, (ζ₃ x : ℕ) = ∑ x : X, (ζ x : ℕ) := by
            have hsum_step : ∀ u v : X, ∀ σ : X → Fin 3,
                ∑ z : X, (Interaction.configSwap (S := Fin 3) σ u v z : ℕ) =
                  ∑ z : X, (σ z : ℕ) := by
              intro u v σ
              simp only [Interaction.configSwap_apply]
              exact Equiv.sum_comp (Equiv.swap u v) (fun z ↦ (σ z : ℕ))
            have h3sum : ∑ z : X, (ζ₃ z : ℕ) = ∑ z : X, (ζ₂ z : ℕ) := by
              have hsplit : ∀ σ : X → Fin 3,
                  ∑ z : X, (σ z : ℕ) = (σ a₀ : ℕ) + (σ b₀ : ℕ) +
                    ∑ z ∈ (Finset.univ.erase b₀).erase a₀, (σ z : ℕ) := by
                intro σ
                have ha₀_mem : a₀ ∈ Finset.univ.erase b₀ :=
                  Finset.mem_erase.mpr ⟨hb₀_ne_a₀.symm, Finset.mem_univ a₀⟩
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
                  ← Finset.add_sum_erase _ _ ha₀_mem]
                ring
              rw [hsplit ζ₃, hsplit ζ₂]
              have hr : ∑ z ∈ (Finset.univ.erase b₀).erase a₀, (ζ₃ z : ℕ) =
                  ∑ z ∈ (Finset.univ.erase b₀).erase a₀, (ζ₂ z : ℕ) := by
                refine Finset.sum_congr rfl fun z hz ↦ ?_
                have hza : z ≠ a₀ := (Finset.mem_erase.mp hz).1
                have hzb : z ≠ b₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
                simp [ζ₃, hza, hzb]
              simp only [ζ₃, ite_true, hb₀_ne_a₀, ite_self, Fin.val_one, hζ₂a₀, hζ₂b₀,
                Fin.val_zero, Fin.val_two, hr]
            rw [h3sum, hsum_step _ _ ζ₁, hsum_step _ _ ζ]
          have hcnt : countVal ζ₃ 2 < countVal ζ 2 := by
            have hcnt_swap : ∀ u v : X, ∀ σ : X → Fin 3,
                countVal (Interaction.configSwap σ u v) 2 = countVal σ 2 := by
              intro u v σ
              simp only [countVal, Finset.card_filter]
              exact Equiv.sum_comp (Equiv.swap u v) (fun z ↦ if σ z = 2 then 1 else 0)
            have hcnt₃ : countVal ζ₃ 2 + 1 = countVal ζ₂ 2 := by
              have hsplit : ∀ σ : X → Fin 3,
                  countVal σ 2 = (if σ a₀ = 2 then 1 else 0) + (if σ b₀ = 2 then 1 else 0) +
                    ∑ z ∈ (Finset.univ.erase b₀).erase a₀, if σ z = 2 then 1 else 0 := by
                intro σ
                have ha₀_mem : a₀ ∈ Finset.univ.erase b₀ :=
                  Finset.mem_erase.mpr ⟨hb₀_ne_a₀.symm, Finset.mem_univ a₀⟩
                simp only [countVal, Finset.card_filter]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
                  ← Finset.add_sum_erase _ _ ha₀_mem]
                omega
              rw [hsplit ζ₃, hsplit ζ₂]
              have hr : (∑ z ∈ (Finset.univ.erase b₀).erase a₀, if ζ₃ z = 2 then 1 else 0) =
                  ∑ z ∈ (Finset.univ.erase b₀).erase a₀, if ζ₂ z = 2 then 1 else 0 := by
                refine Finset.sum_congr rfl fun z hz ↦ ?_
                have hza : z ≠ a₀ := (Finset.mem_erase.mp hz).1
                have hzb : z ≠ b₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
                simp [ζ₃, hza, hzb]
              have ha1 : (if ζ₃ a₀ = 2 then 1 else 0) = 0 := by
                simp only [ζ₃, ↓reduceIte]; decide
              have hb1 : (if ζ₃ b₀ = 2 then 1 else 0) = 0 := by
                simp only [ζ₃, hb₀_ne_a₀, ↓reduceIte]; decide
              have ha2 : (if ζ₂ a₀ = 2 then 1 else 0) = 0 := by simp [hζ₂a₀]
              have hb2 : (if ζ₂ b₀ = 2 then 1 else 0) = 1 := by simp [hζ₂b₀]
              rw [hr, ha1, hb1, ha2, hb2]
              omega
            rw [hcnt_swap _ _ ζ₁, hcnt_swap _ _ ζ] at hcnt₃
            omega
          obtain ⟨ζ', hreach', hno, hsum'⟩ := ih (countVal ζ₃ 2) (hm ▸ hcnt) ζ₃ rfl
          exact ⟨ζ', hζ_ζ₃.trans hreach', hno, hsum'.trans hsum₃⟩
        · exact ⟨ζ, .refl, fun x y hxy ⟨hx, hy⟩ ↦ hex ⟨x, y, hxy, hx, hy⟩, rfl⟩
    obtain ⟨η₁, hreach₁, hno₁, hsum₁⟩ := reduceAll _ η rfl
    obtain ⟨η₂, hreach₂, hno₂, hsum₂⟩ := reduceAll _ η' rfl
    have hsum₁₂ : ∑ x : X, (η₁ x : ℕ) = ∑ x : X, (η₂ x : ℕ) := by linarith
    have hsum_eq_counts : ∀ ζ : X → Fin 3,
        (∀ x y : X, x ≠ y → ¬ (ζ x = 0 ∧ ζ y = 2)) →
        ∑ x : X, (ζ x : ℕ) = countVal ζ 1 + 2 * countVal ζ 2 ∧
        countVal ζ 0 + countVal ζ 1 + countVal ζ 2 = Fintype.card X := by
      intro ζ _
      constructor
      · have hval : ∀ x : X,
            (ζ x : ℕ) = (if ζ x = 1 then 1 else 0) + 2 * (if ζ x = 2 then 1 else 0) := by
          intro x
          generalize ζ x = v
          fin_cases v <;> simp
        simp only [countVal, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ hval x
      · have hpart : ∀ x : X,
            (if ζ x = 0 then 1 else 0) + (if ζ x = 1 then 1 else 0) +
              (if ζ x = 2 then 1 else 0) = 1 := by
          intro x
          generalize ζ x = v
          fin_cases v <;> simp
        simp only [countVal, Finset.card_filter, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun x _ ↦ hpart x]
        simp
    have h1_eq := hsum_eq_counts η₁ hno₁
    have h2_eq := hsum_eq_counts η₂ hno₂
    have hno_both : ∀ ζ : X → Fin 3, (∀ x y : X, x ≠ y → ¬ (ζ x = 0 ∧ ζ y = 2)) →
        countVal ζ 0 = 0 ∨ countVal ζ 2 = 0 := by
      intro ζ hno
      by_contra hne
      push Not at hne
      have h0 : (Finset.univ.filter fun x ↦ ζ x = 0).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hne.1)
      have h2 : (Finset.univ.filter fun x ↦ ζ x = 2).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hne.2)
      obtain ⟨x, hx⟩ := h0
      obtain ⟨y, hy⟩ := h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hxy : x ≠ y := fun heq ↦ by rw [heq, hy] at hx; contradiction
      exact hno x y hxy ⟨hx, hy⟩
    have hcounts : ∀ v : Fin 3, countVal η₁ v = countVal η₂ v := by
      have hc01 : countVal η₁ 0 = countVal η₂ 0 ∧ countVal η₁ 1 = countVal η₂ 1 ∧
          countVal η₁ 2 = countVal η₂ 2 := by
        rcases hno_both η₁ hno₁ with h₁0 | h₁2 <;> rcases hno_both η₂ hno₂ with h₂0 | h₂2 <;> omega
      intro v
      fin_cases v <;> tauto
    have hreach_perm : ∀ (k : ℕ) (ζ₁ ζ₂ : X → Fin 3),
        (∀ v : Fin 3, countVal ζ₁ v = countVal ζ₂ v) →
        #{x : X | ζ₁ x ≠ ζ₂ x} = k →
        ReflTransGen (nonSwapIrreqFinThree.swapClosure.configDigraph G).Adj ζ₁ ζ₂ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro ζ₁ ζ₂ hcnt hk
        by_cases hall : ∀ x, ζ₁ x = ζ₂ x
        · have : ζ₁ = ζ₂ := funext hall
          subst this; exact .refl
        · push Not at hall
          obtain ⟨x, hx⟩ := hall
          have hmem : ∃ y : X, y ≠ x ∧ ζ₁ y = ζ₂ x ∧ ζ₂ y ≠ ζ₁ y := by
            have hc := hcnt (ζ₂ x)
            have hne' : #{z : X | ζ₁ z = ζ₂ x ∧ ζ₂ z ≠ ζ₂ x} > 0 := by
              have hs₁ : countVal ζ₁ (ζ₂ x) =
                  #{z : X | ζ₁ z = ζ₂ x ∧ ζ₂ z = ζ₂ x} +
                  #{z : X | ζ₁ z = ζ₂ x ∧ ζ₂ z ≠ ζ₂ x} := by
                simp only [countVal, Finset.card_filter]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                by_cases h1 : ζ₁ z = ζ₂ x <;> by_cases h2 : ζ₂ z = ζ₂ x <;> simp [h1, h2]
              have hs₂ : countVal ζ₂ (ζ₂ x) =
                  #{z : X | ζ₁ z = ζ₂ x ∧ ζ₂ z = ζ₂ x} +
                  #{z : X | ζ₁ z ≠ ζ₂ x ∧ ζ₂ z = ζ₂ x} := by
                simp only [countVal, Finset.card_filter]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                by_cases h1 : ζ₁ z = ζ₂ x <;> by_cases h2 : ζ₂ z = ζ₂ x <;> simp [h1, h2]
              have hmemx : x ∈ Finset.univ.filter fun z ↦ ζ₁ z ≠ ζ₂ x ∧ ζ₂ z = ζ₂ x := by
                simp [hx]
              have hpos : 0 < #{z : X | ζ₁ z ≠ ζ₂ x ∧ ζ₂ z = ζ₂ x} := Finset.card_pos.mpr ⟨x, hmemx⟩
              omega
            obtain ⟨y, hy⟩ := Finset.card_pos.mp hne'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨y, ?_, hy.1, ?_⟩
            · intro hyx; subst hyx; exact hx hy.1
            · intro hyeq; exact hy.2 (hy.1 ▸ hyeq)
          obtain ⟨y, hyx, hy1, hy2⟩ := hmem
          let ζ₁' := Interaction.configSwap ζ₁ x y
          have hstep := hswapReach ζ₁ x y
          have hcnt' : ∀ v, countVal ζ₁' v = countVal ζ₂ v := by
            intro v
            rw [← hcnt v]
            simp only [countVal, Finset.card_filter, ζ₁', Interaction.configSwap_apply]
            exact Equiv.sum_comp (Equiv.swap x y) (fun z ↦ if ζ₁ z = v then 1 else 0)
          have hk' : #{z : X | ζ₁' z ≠ ζ₂ z} < #{z : X | ζ₁ z ≠ ζ₂ z} := by
            have hdiff : ∀ z : X, (if ζ₁' z ≠ ζ₂ z then 1 else 0) ≤
                (if ζ₁ z ≠ ζ₂ z then 1 else 0) := by
              intro z
              by_cases hzx : z = x
              · subst hzx
                have hzx' : ζ₁' z = ζ₂ z := by
                  simp [ζ₁', Interaction.configSwap_apply, Equiv.swap_apply_left, hy1]
                simp [hzx', hx]
              · by_cases hzy : z = y
                · subst hzy
                  have hswap_y : ζ₁' z = ζ₁ x := by
                    simp [ζ₁', Interaction.configSwap_apply, Equiv.swap_apply_right]
                  have hrhs : (if ζ₁ z ≠ ζ₂ z then 1 else 0) = 1 := by simp [hy2.symm]
                  rw [hswap_y, hrhs]
                  split_ifs <;> omega
                · simp [ζ₁', Interaction.configSwap_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy]
            have hlt_x : (if ζ₁' x ≠ ζ₂ x then 1 else 0) < (if ζ₁ x ≠ ζ₂ x then 1 else 0) := by
              have : ζ₁' x = ζ₂ x := by
                simp [ζ₁', Interaction.configSwap_apply, Equiv.swap_apply_left, hy1]
              simp [this, hx]
            simpa only [Finset.card_filter] using
              Finset.sum_lt_sum (fun z _ ↦ hdiff z) ⟨x, Finset.mem_univ x, hlt_x⟩
          exact hstep.trans (ih _ (hk ▸ hk') ζ₁' ζ₂ hcnt' rfl)
    have hreach₂' : ReflTransGen (nonSwapIrreqFinThree.swapClosure.configDigraph G).Adj η₂ η' := by
      rw [← Interaction.configDigraph_toWCC_eq_iff] at hreach₂ ⊢
      exact hreach₂.symm
    exact hreach₁.trans ((hreach_perm _ η₁ η₂ hcounts rfl).trans hreach₂')

end Papers.arxiv_2410_11292
