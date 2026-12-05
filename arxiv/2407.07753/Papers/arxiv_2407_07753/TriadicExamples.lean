module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Olatz Sanz Larrarte, Josu
   Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, Pedro Crespo Bofill,
   "Quantum CSS Duadic and Triadic Codes: New Insights and Properties", arXiv:2407.07753 (v1),
   https://arxiv.org/abs/2407.07753. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07753.DuadicCodes
public import Papers.arxiv_2407_07753.TriadicCodes

/-!
# Worked Triadic Code Examples (`n = 43` and `n = 31`)

This module formalizes the worked examples from Section 5 (`\label{S:Triadic}`) of Dastbasteh et
al., *Quantum CSS Duadic and Triadic Codes: New Insights and Properties* (`arXiv:2407.07753v1`):

1. **Length `n = 43` (lines 615–617)**: $(Z(0), Z(1), Z(3), Z(7))$ is a $3$-splitting of
   $\mathbb{Z}/43\mathbb{Z}$ given by $\mu_3$, whereas no $2$-splitting of
   $\mathbb{Z}/43\mathbb{Z}$ exists for any multiplier.
2. **Length `n = 31` (lines 638–642 and Table 2, line 654)**: the printed tuple
   $(Z(0), Z(1) \cup Z(15), Z(3) \cup Z(7), Z(5) \cup Z(15))$ in Example 5 repeats $Z(15)$ and
   omits $Z(11)$ so it is not a $3$-splitting, whereas the intended coset leaders \{1, 3\} under
   $\mu_5$ give the valid $3$-splitting $(Z(0), Z(1) \cup Z(3), Z(5) \cup Z(15), Z(7) \cup Z(11))$
   and a $[\![31, 11, 5]\!]_2$ quantum triadic code.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_07753

open Finset Polynomial TauCeti

/-! ### 5. Concrete Examples (`n = 43` and `n = 31`, lines 615–654) -/

private lemma cyclotomicCoset_43_eq (γ : ZMod 43) :
    ZMod.cyclotomicCoset 43 2 γ = (Finset.range 14).image (fun k ↦ γ * (2 : ZMod 43) ^ k) := by
  have h2_14 : (2 : ZMod 43) ^ 14 = 1 := by decide
  have hpow : ∀ k : ℕ, (2 : ZMod 43) ^ k = (2 : ZMod 43) ^ (k % 14) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 14, pow_add, pow_mul, h2_14, one_pow, one_mul]
  rw [ZMod.cyclotomicCoset_def]
  ext x; simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨k % 14, Nat.mod_lt k (by decide), by simp only [Nat.cast_ofNat, hpow k]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, by simp only [Nat.cast_ofNat]⟩

/-- Example (lines 615–617): `(Z(0), Z(1), Z(3), Z(7))` is a 3-splitting of `ZMod 43` given by the
multiplier `μ_3`. -/
theorem isThreeSplitting_43 :
    IsThreeSplitting 43 3
      (ZMod.cyclotomicCoset 43 2 0)
      (ZMod.cyclotomicCoset 43 2 1)
      (ZMod.cyclotomicCoset 43 2 3)
      (ZMod.cyclotomicCoset 43 2 7) where
  isTwoCosetUnion_XInf := isTwoCosetUnion_cyclotomicCoset (by decide : Odd 43) 0
  isTwoCosetUnion_X₀ := isTwoCosetUnion_cyclotomicCoset (by decide : Odd 43) 1
  isTwoCosetUnion_X₁ := isTwoCosetUnion_cyclotomicCoset (by decide : Odd 43) 3
  isTwoCosetUnion_X₂ := isTwoCosetUnion_cyclotomicCoset (by decide : Odd 43) 7
  covers := by simp only [cyclotomicCoset_43_eq]; decide
  disjoint_XInf_X₀ := by simp only [cyclotomicCoset_43_eq]; decide
  disjoint_XInf_X₁ := by simp only [cyclotomicCoset_43_eq]; decide
  disjoint_XInf_X₂ := by simp only [cyclotomicCoset_43_eq]; decide
  disjoint_X₀_X₁ := by simp only [cyclotomicCoset_43_eq]; decide
  disjoint_X₀_X₂ := by simp only [cyclotomicCoset_43_eq]; decide
  disjoint_X₁_X₂ := by simp only [cyclotomicCoset_43_eq]; decide
  nonempty_X₀ := by simp only [cyclotomicCoset_43_eq]; decide
  nonempty_X₁ := by simp only [cyclotomicCoset_43_eq]; decide
  nonempty_X₂ := by simp only [cyclotomicCoset_43_eq]; decide
  coprime := by decide
  image_X₀ := by simp only [cyclotomicCoset_43_eq]; decide
  image_X₁ := by simp only [cyclotomicCoset_43_eq]; decide
  image_X₂ := by simp only [cyclotomicCoset_43_eq]; decide
  fixes_XInf := by
    intro s hs
    rw [ZMod.cyclotomicCoset_zero, Finset.mem_singleton] at hs
    subst hs
    simp only [cyclotomicCoset_43_eq]
    decide

private lemma coset_43_mem_cases (x : ZMod 43) :
    x ∈ ZMod.cyclotomicCoset 43 2 0 ∨ x ∈ ZMod.cyclotomicCoset 43 2 1 ∨
      x ∈ ZMod.cyclotomicCoset 43 2 3 ∨ x ∈ ZMod.cyclotomicCoset 43 2 7 := by
  simp only [cyclotomicCoset_43_eq]
  revert x; decide

private lemma coset_43_subset_or_disjoint {A : Finset (ZMod 43)}
    (hA : IsTwoCosetUnion 43 A) (c : ZMod 43) :
    ZMod.cyclotomicCoset 43 2 c ⊆ A ∨ Disjoint (ZMod.cyclotomicCoset 43 2 c) A := by
  by_cases hne : (ZMod.cyclotomicCoset 43 2 c ∩ A).Nonempty
  · left
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_inter] at hx
    rw [← ZMod.cyclotomicCoset_eq_of_mem (by decide : Nat.Coprime 2 43) hx.1]
    exact (isTwoCosetUnion_def 43 A).mp hA x hx.2
  · right
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hne
    exact hne

private lemma card_43_coset_union {A : Finset (ZMod 43)} (hA : IsTwoCosetUnion 43 A) :
    (#A = 1 ∧ A = ZMod.cyclotomicCoset 43 2 0) ∨
      (#A = 15 ∧ (0 : ZMod 43) ∈ A) ∨
      #A = 0 ∨ #A = 14 ∨ #A = 28 ∨ #A = 29 ∨ #A = 42 ∨ #A = 43 := by
  let Z0 := ZMod.cyclotomicCoset 43 2 0
  let Z1 := ZMod.cyclotomicCoset 43 2 1
  let Z3 := ZMod.cyclotomicCoset 43 2 3
  let Z7 := ZMod.cyclotomicCoset 43 2 7
  have hdecomp : A = (A ∩ Z0) ∪ (A ∩ Z1) ∪ (A ∩ Z3) ∪ (A ∩ Z7) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    have hx := coset_43_mem_cases x
    tauto
  have hpiece : ∀ c : ZMod 43,
      A ∩ ZMod.cyclotomicCoset 43 2 c = ZMod.cyclotomicCoset 43 2 c ∨
        A ∩ ZMod.cyclotomicCoset 43 2 c = ∅ := fun c ↦ by
    rcases coset_43_subset_or_disjoint hA c with hsub | hdisj
    · exact Or.inl (Finset.inter_eq_right.mpr hsub)
    · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm)
  have hd01 : Disjoint (A ∩ Z0) (A ∩ Z1) :=
    (by simp only [Z0, Z1, cyclotomicCoset_43_eq]; decide : Disjoint Z0 Z1).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hd013 : Disjoint ((A ∩ Z0) ∪ (A ∩ Z1)) (A ∩ Z3) :=
    Finset.disjoint_union_left.mpr
      ⟨(by simp only [Z0, Z3, cyclotomicCoset_43_eq]; decide : Disjoint Z0 Z3).mono
          Finset.inter_subset_right Finset.inter_subset_right,
       (by simp only [Z1, Z3, cyclotomicCoset_43_eq]; decide : Disjoint Z1 Z3).mono
          Finset.inter_subset_right Finset.inter_subset_right⟩
  have hd0137 : Disjoint ((A ∩ Z0) ∪ (A ∩ Z1) ∪ (A ∩ Z3)) (A ∩ Z7) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨(by simp only [Z0, Z7, cyclotomicCoset_43_eq]; decide : Disjoint Z0 Z7).mono
          Finset.inter_subset_right Finset.inter_subset_right,
       (by simp only [Z1, Z7, cyclotomicCoset_43_eq]; decide : Disjoint Z1 Z7).mono
          Finset.inter_subset_right Finset.inter_subset_right⟩,
       (by simp only [Z3, Z7, cyclotomicCoset_43_eq]; decide : Disjoint Z3 Z7).mono
          Finset.inter_subset_right Finset.inter_subset_right⟩
  have hcard : #A = #(A ∩ Z0) + #(A ∩ Z1) + #(A ∩ Z3) + #(A ∩ Z7) := by
    conv_lhs => rw [hdecomp]
    rw [Finset.card_union_of_disjoint hd0137, Finset.card_union_of_disjoint hd013,
      Finset.card_union_of_disjoint hd01]
  have hc0 : #Z0 = 1 := by simp only [Z0, cyclotomicCoset_43_eq]; decide
  have hc1 : #Z1 = 14 := by simp only [Z1, cyclotomicCoset_43_eq]; decide
  have hc3 : #Z3 = 14 := by simp only [Z3, cyclotomicCoset_43_eq]; decide
  have hc7 : #Z7 = 14 := by simp only [Z7, cyclotomicCoset_43_eq]; decide
  have h0_in_Z0 : (0 : ZMod 43) ∈ Z0 := ZMod.self_mem_cyclotomicCoset 43 2 0
  dsimp only [Z0, Z1, Z3, Z7] at *
  have ha0 : #(A ∩ ZMod.cyclotomicCoset 43 2 0) = 1 ∨ #(A ∩ ZMod.cyclotomicCoset 43 2 0) = 0 := by
    rcases hpiece 0 with h | h
    · exact Or.inl (by rw [h, hc0])
    · exact Or.inr (by rw [h, Finset.card_empty])
  have ha1 : #(A ∩ ZMod.cyclotomicCoset 43 2 1) = 14 ∨ #(A ∩ ZMod.cyclotomicCoset 43 2 1) = 0 := by
    rcases hpiece 1 with h | h
    · exact Or.inl (by rw [h, hc1])
    · exact Or.inr (by rw [h, Finset.card_empty])
  have ha3 : #(A ∩ ZMod.cyclotomicCoset 43 2 3) = 14 ∨ #(A ∩ ZMod.cyclotomicCoset 43 2 3) = 0 := by
    rcases hpiece 3 with h | h
    · exact Or.inl (by rw [h, hc3])
    · exact Or.inr (by rw [h, Finset.card_empty])
  have ha7 : #(A ∩ ZMod.cyclotomicCoset 43 2 7) = 14 ∨ #(A ∩ ZMod.cyclotomicCoset 43 2 7) = 0 := by
    rcases hpiece 7 with h | h
    · exact Or.inl (by rw [h, hc7])
    · exact Or.inr (by rw [h, Finset.card_empty])
  by_cases h1 : #A = 1
  · left; refine ⟨h1, ?_⟩
    have h0_eq : A ∩ ZMod.cyclotomicCoset 43 2 0 = ZMod.cyclotomicCoset 43 2 0 := by
      rcases hpiece 0 with h | h; · exact h
      · rw [h, Finset.card_empty] at hcard; omega
    have h1_eq : A ∩ ZMod.cyclotomicCoset 43 2 1 = ∅ := by
      rcases hpiece 1 with h | h; · rw [h, hc1] at hcard; omega
      · exact h
    have h3_eq : A ∩ ZMod.cyclotomicCoset 43 2 3 = ∅ := by
      rcases hpiece 3 with h | h; · rw [h, hc3] at hcard; omega
      · exact h
    have h7_eq : A ∩ ZMod.cyclotomicCoset 43 2 7 = ∅ := by
      rcases hpiece 7 with h | h; · rw [h, hc7] at hcard; omega
      · exact h
    rw [hdecomp, h0_eq, h1_eq, h3_eq, h7_eq,
      Finset.union_empty, Finset.union_empty, Finset.union_empty]
  · by_cases h15 : #A = 15
    · right; left; refine ⟨h15, ?_⟩
      have h0_eq : A ∩ ZMod.cyclotomicCoset 43 2 0 = ZMod.cyclotomicCoset 43 2 0 := by
        rcases hpiece 0 with h | h; · exact h
        · rw [h, Finset.card_empty] at hcard; omega
      exact (Finset.inter_eq_right.mp h0_eq) h0_in_Z0
    · right; right; omega

private lemma mul_43_fixes_all_of_fixes_any (u : ZMod 43) (hu : u ≠ 0)
    (hfix : (ZMod.cyclotomicCoset 43 2 1).image (u * ·) = ZMod.cyclotomicCoset 43 2 1 ∨
      (ZMod.cyclotomicCoset 43 2 3).image (u * ·) = ZMod.cyclotomicCoset 43 2 3 ∨
      (ZMod.cyclotomicCoset 43 2 7).image (u * ·) = ZMod.cyclotomicCoset 43 2 7) :
    (ZMod.cyclotomicCoset 43 2 1).image (u * ·) = ZMod.cyclotomicCoset 43 2 1 ∧
      (ZMod.cyclotomicCoset 43 2 3).image (u * ·) = ZMod.cyclotomicCoset 43 2 3 ∧
      (ZMod.cyclotomicCoset 43 2 7).image (u * ·) = ZMod.cyclotomicCoset 43 2 7 := by
  simp only [cyclotomicCoset_43_eq] at hfix ⊢
  revert u; decide

/-- Example (lines 615–617): there is no 2-splitting `(X, S₁, S₂)` of `ZMod 43`. -/
theorem no_twoSplitting_43 :
    ¬ ∃ (b : ℕ) (X S₁ S₂ : Finset (ZMod 43)),
      IsTwoCosetUnion 43 X ∧ IsTwoCosetUnion 43 S₁ ∧ IsTwoCosetUnion 43 S₂ ∧
      X ∪ S₁ ∪ S₂ = Finset.univ ∧
      Disjoint X S₁ ∧ Disjoint X S₂ ∧ Disjoint S₁ S₂ ∧
      X.Nonempty ∧ S₁.Nonempty ∧ S₂.Nonempty ∧
      Nat.Coprime 43 b ∧
      S₁.image ((b : ZMod 43) * ·) = S₂ ∧
      S₂.image ((b : ZMod 43) * ·) = S₁ ∧
      (∀ s ∈ X, (ZMod.cyclotomicCoset 43 2 s).image ((b : ZMod 43) * ·) =
        ZMod.cyclotomicCoset 43 2 s) := by
  rintro ⟨b, X, S₁, S₂, hX, hS₁, hS₂, huniv, hdX1, hdX2, hd12, _, hne1, hne2, hnb, h12, _, hfix⟩
  have : Nontrivial (ZMod 43) := ⟨⟨0, 1, by decide⟩⟩
  have hu : IsUnit (b : ZMod 43) := (ZMod.isUnit_iff_coprime b 43).mpr hnb.symm
  have hb_ne : (b : ZMod 43) ≠ 0 := hu.ne_zero
  have hcard_eq : #S₁ = #S₂ := by
    rw [← h12, Finset.card_image_of_injective _ hu.mul_right_injective]
  have hdX1_2 : Disjoint (X ∪ S₁) S₂ := Finset.disjoint_union_left.mpr ⟨hdX2, hd12⟩
  have hpart : #X + #S₁ + #S₂ = 43 := by
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdX1_2, Finset.card_union_of_disjoint hdX1,
      Finset.card_univ, ZMod.card] at hc
    exact hc
  have hpos1 : 0 < #S₁ := Finset.card_pos.mpr hne1
  have hpos2 : 0 < #S₂ := Finset.card_pos.mpr hne2
  rcases card_43_coset_union hS₁ with ⟨_, hS1_eq⟩ | ⟨_, h0_S1⟩ | hS1_c
  · rcases card_43_coset_union hS₂ with ⟨_, hS2_eq⟩ | ⟨_, _⟩ | hS2_c
    · rw [hS1_eq, hS2_eq] at hd12
      exact absurd hd12 (by simp only [cyclotomicCoset_43_eq]; decide)
    · omega
    · omega
  · have h0_S2 : (0 : ZMod 43) ∈ S₂ := by
      rw [← h12]; exact Finset.mem_image.mpr ⟨0, h0_S1, mul_zero _⟩
    exact Finset.disjoint_left.mp hd12 h0_S1 h0_S2
  · rcases hS1_c with h0 | h14 | h28 | h29 | h42 | h43 <;> try omega
    have hX_card : #X = 15 := by omega
    have hhas_coset : ∃ c ∈ ({1, 3, 7} : Finset (ZMod 43)),
        ZMod.cyclotomicCoset 43 2 c ⊆ X := by
      by_contra hnone; push Not at hnone
      have hsub0 : X ⊆ ZMod.cyclotomicCoset 43 2 0 := by
        intro x hx
        rcases coset_43_mem_cases x with h0' | h1' | h3' | h7'
        · exact h0'
        · rcases coset_43_subset_or_disjoint hX 1 with hs | hd
          · exact absurd hs (hnone 1 (by decide))
          · exact absurd hx (Finset.disjoint_left.mp hd h1')
        · rcases coset_43_subset_or_disjoint hX 3 with hs | hd
          · exact absurd hs (hnone 3 (by decide))
          · exact absurd hx (Finset.disjoint_left.mp hd h3')
        · rcases coset_43_subset_or_disjoint hX 7 with hs | hd
          · exact absurd hs (hnone 7 (by decide))
          · exact absurd hx (Finset.disjoint_left.mp hd h7')
      have hle1 := Finset.card_le_card hsub0
      have hc0 : #(ZMod.cyclotomicCoset 43 2 0) = 1 := by simp only [cyclotomicCoset_43_eq]; decide
      omega
    obtain ⟨c, hc_mem, hc_sub⟩ := hhas_coset
    have hc_fix := hfix c (hc_sub (ZMod.self_mem_cyclotomicCoset 43 2 c))
    have hfix_any : (ZMod.cyclotomicCoset 43 2 1).image ((b : ZMod 43) * ·) =
          ZMod.cyclotomicCoset 43 2 1 ∨
        (ZMod.cyclotomicCoset 43 2 3).image ((b : ZMod 43) * ·) =
          ZMod.cyclotomicCoset 43 2 3 ∨
        (ZMod.cyclotomicCoset 43 2 7).image ((b : ZMod 43) * ·) =
          ZMod.cyclotomicCoset 43 2 7 := by
      fin_cases hc_mem
      · exact Or.inl hc_fix
      · exact Or.inr (Or.inl hc_fix)
      · exact Or.inr (Or.inr hc_fix)
    obtain ⟨hf1, hf3, hf7⟩ := mul_43_fixes_all_of_fixes_any (b : ZMod 43) hb_ne hfix_any
    have hf0 : (ZMod.cyclotomicCoset 43 2 0).image ((b : ZMod 43) * ·) =
        ZMod.cyclotomicCoset 43 2 0 := by rw [ZMod.cyclotomicCoset_zero]; simp
    have hfix_all : ∀ c : ZMod 43,
        (ZMod.cyclotomicCoset 43 2 c).image ((b : ZMod 43) * ·) = ZMod.cyclotomicCoset 43 2 c := by
      intro c
      rcases coset_43_mem_cases c with hc | hc | hc | hc
      · rwa [ZMod.cyclotomicCoset_eq_of_mem (by decide : Nat.Coprime 2 43) hc]
      · rwa [ZMod.cyclotomicCoset_eq_of_mem (by decide : Nat.Coprime 2 43) hc]
      · rwa [ZMod.cyclotomicCoset_eq_of_mem (by decide : Nat.Coprime 2 43) hc]
      · rwa [ZMod.cyclotomicCoset_eq_of_mem (by decide : Nat.Coprime 2 43) hc]
    have hS1_fix : S₁.image ((b : ZMod 43) * ·) = S₁ := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
        (by rw [Finset.card_image_of_injective _ hu.mul_right_injective])
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      have hm : (b : ZMod 43) * s ∈ (ZMod.cyclotomicCoset 43 2 s).image ((b : ZMod 43) * ·) :=
        Finset.mem_image_of_mem _ (ZMod.self_mem_cyclotomicCoset 43 2 s)
      rw [hfix_all s] at hm
      exact (isTwoCosetUnion_def 43 S₁).mp hS₁ s hs hm
    rw [h12] at hS1_fix
    obtain ⟨s, hs⟩ := hne1
    exact Finset.disjoint_left.mp hd12 hs (hS1_fix ▸ hs)

private lemma cyclotomicCoset_31_eq (γ : ZMod 31) :
    ZMod.cyclotomicCoset 31 2 γ = (Finset.range 5).image (fun k ↦ γ * (2 : ZMod 31) ^ k) := by
  have h2_5 : (2 : ZMod 31) ^ 5 = 1 := by decide
  have hpow : ∀ k : ℕ, (2 : ZMod 31) ^ k = (2 : ZMod 31) ^ (k % 5) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, h2_5, one_pow, one_mul]
  rw [ZMod.cyclotomicCoset_def]
  ext x; simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨k % 5, Nat.mod_lt k (by decide), by simp only [Nat.cast_ofNat, hpow k]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, by simp only [Nat.cast_ofNat]⟩

/-- Example (line 640): the literal tuple `(Z(0), Z(1) ∪ Z(15), Z(3) ∪ Z(7), Z(5) ∪ Z(15))` in
`ZMod 31` is not a 3-splitting because `15` belongs to both `X₀` and `X₂`. -/
theorem not_isThreeSplitting_31_paper_typo :
    ¬ ∃ b : ℕ, IsThreeSplitting 31 b
      (ZMod.cyclotomicCoset 31 2 0)
      (ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 15)
      (ZMod.cyclotomicCoset 31 2 3 ∪ ZMod.cyclotomicCoset 31 2 7)
      (ZMod.cyclotomicCoset 31 2 5 ∪ ZMod.cyclotomicCoset 31 2 15) := by
  rintro ⟨_, h⟩
  exact absurd h.disjoint_X₀_X₂ (by simp only [cyclotomicCoset_31_eq]; decide)

/-- Example (lines 639–642 & Table 2 line 654): `(Z(0), Z(1) ∪ Z(3), Z(5) ∪ Z(15), Z(7) ∪ Z(11))`
is a 3-splitting of `ZMod 31` given by the multiplier `μ_5`. -/
theorem isThreeSplitting_31 :
    IsThreeSplitting 31 5
      (ZMod.cyclotomicCoset 31 2 0)
      (ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 3)
      (ZMod.cyclotomicCoset 31 2 5 ∪ ZMod.cyclotomicCoset 31 2 15)
      (ZMod.cyclotomicCoset 31 2 7 ∪ ZMod.cyclotomicCoset 31 2 11) where
  isTwoCosetUnion_XInf := isTwoCosetUnion_cyclotomicCoset (by decide : Odd 31) 0
  isTwoCosetUnion_X₀ := (isTwoCosetUnion_cyclotomicCoset (by decide : Odd 31) 1).union
    (isTwoCosetUnion_cyclotomicCoset (by decide : Odd 31) 3)
  isTwoCosetUnion_X₁ := (isTwoCosetUnion_cyclotomicCoset (by decide : Odd 31) 5).union
    (isTwoCosetUnion_cyclotomicCoset (by decide : Odd 31) 15)
  isTwoCosetUnion_X₂ := (isTwoCosetUnion_cyclotomicCoset (by decide : Odd 31) 7).union
    (isTwoCosetUnion_cyclotomicCoset (by decide : Odd 31) 11)
  covers := by simp only [cyclotomicCoset_31_eq]; decide
  disjoint_XInf_X₀ := by simp only [cyclotomicCoset_31_eq]; decide
  disjoint_XInf_X₁ := by simp only [cyclotomicCoset_31_eq]; decide
  disjoint_XInf_X₂ := by simp only [cyclotomicCoset_31_eq]; decide
  disjoint_X₀_X₁ := by simp only [cyclotomicCoset_31_eq]; decide
  disjoint_X₀_X₂ := by simp only [cyclotomicCoset_31_eq]; decide
  disjoint_X₁_X₂ := by simp only [cyclotomicCoset_31_eq]; decide
  nonempty_X₀ := by simp only [cyclotomicCoset_31_eq]; decide
  nonempty_X₁ := by simp only [cyclotomicCoset_31_eq]; decide
  nonempty_X₂ := by simp only [cyclotomicCoset_31_eq]; decide
  coprime := by decide
  image_X₀ := by simp only [cyclotomicCoset_31_eq]; decide
  image_X₁ := by simp only [cyclotomicCoset_31_eq]; decide
  image_X₂ := by simp only [cyclotomicCoset_31_eq]; decide
  fixes_XInf := by
    intro s hs
    rw [ZMod.cyclotomicCoset_zero, Finset.mem_singleton] at hs
    subst hs
    simp only [cyclotomicCoset_31_eq]
    decide

private lemma two_eq_zero_of_alg (E : Type*) [Ring E] [Algebra (ZMod 2) E] : (2 : E) = 0 := by
  have h : ((2 : ℕ) : E) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) E)]
    exact map_zero (algebraMap (ZMod 2) E)
  exact_mod_cast h

private lemma aeval_poly_char2_pow_two_pow {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (p : (ZMod 2)[X]) (x : E) (hx : Polynomial.aeval x p = 0) (k : ℕ) :
    Polynomial.aeval (x ^ (2 ^ k)) p = 0 := by
  have htwo : (2 : E) = 0 := two_eq_zero_of_alg E
  have hsq : ∀ a b : E, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by linear_combination htwo * a * b
  have hstep : ∀ y : E, Polynomial.aeval y p = 0 → Polynomial.aeval (y ^ 2) p = 0 := by
    intro y hy
    have hev : (Polynomial.aeval y p) ^ 2 = Polynomial.aeval (y ^ 2) p := by
      refine Polynomial.induction_on' p (fun q r ihq ihr ↦ ?_) (fun m c ↦ ?_)
      · rw [map_add, map_add, hsq, ihq, ihr]
      · simp only [Polynomial.aeval_monomial, mul_pow, ← pow_mul, mul_comm m 2]
        have hc : c ^ 2 = c := by fin_cases c <;> rfl
        rw [← map_pow, hc]
    rw [← hev, hy, zero_pow two_ne_zero]
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ, pow_mul]; exact hstep _ ih

private lemma exists_primitiveRoot_31_root_p1 {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α 31) :
    ∃ (s : ℕ), Nat.Coprime 31 s ∧
      Polynomial.aeval (α ^ s) (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]) = 0 := by
  let p1 : (ZMod 2)[X] := X ^ 5 + X ^ 2 + 1
  let p3 : (ZMod 2)[X] := X ^ 5 + X ^ 3 + 1
  let p31 : (ZMod 2)[X] := X ^ 5 + X ^ 3 + X ^ 2 + X + 1
  let p33 : (ZMod 2)[X] := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1
  let p35 : (ZMod 2)[X] := X ^ 5 + X ^ 4 + X ^ 3 + X + 1
  let p37 : (ZMod 2)[X] := X ^ 5 + X ^ 4 + X ^ 2 + X + 1
  have hfact : X ^ 31 - (1 : (ZMod 2)[X]) =
      (X + 1) * p1 * p3 * p31 * p33 * p35 * p37 := by
    dsimp only [p1, p3, p31, p33, p35, p37]; ring_nf; grind
  have hroot31 : Polynomial.aeval α (X ^ 31 - (1 : (ZMod 2)[X])) = 0 := by
    simp [hα.pow_eq_one]
  rw [hfact, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at hroot31
  have hne1 : Polynomial.aeval α (X + (1 : (ZMod 2)[X])) ≠ 0 := by
    simp only [map_add, Polynomial.aeval_X, map_one]
    intro h0
    have hα1 : α = 1 := by
      have htwo : (2 : E) = 0 := two_eq_zero_of_alg E
      linear_combination h0 - htwo
    exact hα.ne_one (by decide) hα1
  have hp1_pow : ∀ s : ℕ, Polynomial.aeval (α ^ s) p1 =
      Polynomial.aeval α (X ^ (5 * s) + X ^ (2 * s) + 1 : (ZMod 2)[X]) := fun s ↦ by
    simp [p1, ← pow_mul, mul_comm]
  rcases mul_eq_zero.mp hroot31 with h0 | h_p37
  · rcases mul_eq_zero.mp h0 with h0 | h_p35
    · rcases mul_eq_zero.mp h0 with h0 | h_p33
      · rcases mul_eq_zero.mp h0 with h0 | h_p31
        · rcases mul_eq_zero.mp h0 with h0 | h_p3
          · rcases mul_eq_zero.mp h0 with h1 | h_p1
            · exact absurd h1 hne1
            · exact ⟨1, by decide, by simpa [p1] using h_p1⟩
          · refine ⟨29, by decide, ?_⟩
            rw [hp1_pow]
            have hid : (X ^ 145 + X ^ 58 + 1 : (ZMod 2)[X]) =
                (X ^ 31 - 1) * (X ^ 114 + X ^ 83 + X ^ 52 + X ^ 27 + X ^ 21) +
                  p3 * (X ^ 22 + X ^ 20 + X ^ 18 + X ^ 17 + X ^ 13 + X ^ 12 + X ^ 11 +
                    X ^ 10 + X ^ 9 + X ^ 6 + X ^ 5 + X ^ 3 + 1) := by
              dsimp only [p3]; ring_nf; grind
            rw [hid, map_add, map_mul, map_mul, h_p3, zero_mul, add_zero]
            simp [hα.pow_eq_one]
        · refine ⟨5, by decide, ?_⟩
          rw [hp1_pow]
          have hid : (X ^ 25 + X ^ 10 + 1 : (ZMod 2)[X]) =
              p31 * (X ^ 20 + X ^ 18 + X ^ 17 + X ^ 15 + X ^ 13 + X ^ 9 + X ^ 8 +
                X ^ 7 + X ^ 4 + X + 1) := by
            dsimp only [p31]; ring_nf; grind
          rw [hid, map_mul, h_p31, zero_mul]
      · refine ⟨21, by decide, ?_⟩
        rw [hp1_pow]
        have hid : (X ^ 105 + X ^ 42 + 1 : (ZMod 2)[X]) =
            (X ^ 31 - 1) * (X ^ 74 + X ^ 43 + X ^ 12 + X ^ 11) +
              p33 * (X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + 1) := by
          dsimp only [p33]; ring_nf; grind
        rw [hid, map_add, map_mul, map_mul, h_p33, zero_mul, add_zero]
        simp [hα.pow_eq_one]
    · refine ⟨17, by decide, ?_⟩
      rw [hp1_pow]
      have hid : (X ^ 85 + X ^ 34 + 1 : (ZMod 2)[X]) =
          (X ^ 31 - 1) * (X ^ 54 + X ^ 23 + X ^ 3) +
            p35 * (X ^ 18 + X ^ 17 + X ^ 15 + X ^ 13 + X ^ 10 + X ^ 6 + X ^ 4 +
              X ^ 3 + X ^ 2 + X + 1) := by
        dsimp only [p35]; ring_nf; grind
      rw [hid, map_add, map_mul, map_mul, h_p35, zero_mul, add_zero]
      simp [hα.pow_eq_one]
  · refine ⟨7, by decide, ?_⟩
    rw [hp1_pow]
    have hid : (X ^ 35 + X ^ 14 + 1 : (ZMod 2)[X]) =
        (X ^ 31 - 1) * X ^ 4 + p37 * (X ^ 9 + X ^ 8 + X ^ 7 + X ^ 4 + X ^ 3 + X + 1) := by
      dsimp only [p37]; ring_nf; grind
    rw [hid, map_add, map_mul, map_mul, h_p37, zero_mul, add_zero]
    simp [hα.pow_eq_one]

private lemma bch31_weight5_codeword_mem {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α 31) :
    ∃ c : Fin 31 → ZMod 2,
      c ∈ cyclicCodeOfDefiningSet α
        (ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 3) ∧
      hammingNorm c = 5 := by
  obtain ⟨s, hs_cop, hβ_p1⟩ := exists_primitiveRoot_31_root_p1 hα
  let β : E := α ^ s
  have hβ : IsPrimitiveRoot β 31 := hα.pow_of_coprime s hs_cop.symm
  let p1 : (ZMod 2)[X] := X ^ 5 + X ^ 2 + 1
  let p33 : (ZMod 2)[X] := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1
  let R : (ZMod 2)[X] := X ^ 26 + X ^ 25 + X ^ 22 + X ^ 19 + X ^ 18 + X ^ 17 +
    X ^ 16 + X ^ 15 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + 1
  let A : (ZMod 2)[X] := X ^ 24 + X ^ 19 + X ^ 14 + X ^ 10 + X ^ 6 + X ^ 5 + X
  let B : (ZMod 2)[X] := X ^ 22 + X ^ 21 + X ^ 18 + X ^ 17 + X ^ 16 + X ^ 15 +
    X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 7 + X ^ 5 + X ^ 2 + X + 1
  have hβ3_24 : Polynomial.aeval (β ^ 3) (X ^ 24 + X ^ 22 + 1 : (ZMod 2)[X]) = 0 := by
    have h72 : (β ^ 3) ^ 24 = β ^ 10 := by
      rw [← pow_mul]
      calc β ^ (3 * 24) = (β ^ 31) ^ 2 * β ^ 10 := by ring
        _ = β ^ 10 := by rw [hβ.pow_eq_one]; ring
    have h66 : (β ^ 3) ^ 22 = β ^ 4 := by
      rw [← pow_mul]
      calc β ^ (3 * 22) = (β ^ 31) ^ 2 * β ^ 4 := by ring
        _ = β ^ 4 := by rw [hβ.pow_eq_one]; ring
    simp only [map_add, map_pow, Polynomial.aeval_X, map_one, h72, h66]
    have hp1_val : β ^ 5 + β ^ 2 + 1 = 0 := by simpa [p1] using hβ_p1
    have hp1_sq : (β ^ 5 + β ^ 2 + 1) ^ 2 = 0 := by rw [hp1_val, zero_pow two_ne_zero]
    have htwo : (2 : E) = 0 := two_eq_zero_of_alg E
    linear_combination hp1_sq + (1 - β ^ 7 - (β ^ 5 + β ^ 2 + 1)) * htwo
  have hbez : A * (X ^ 24 + X ^ 22 + 1) + B * R = 1 := by
    dsimp only [A, B, R]; ring_nf; grind
  have hR_ne : Polynomial.aeval (β ^ 3) R ≠ 0 := by
    intro hR0
    have h1 := congrArg (Polynomial.aeval (β ^ 3)) hbez
    simp only [map_add, map_mul, hβ3_24, mul_zero, hR0, zero_add, map_one] at h1
    exact zero_ne_one h1
  have hX31_R : X ^ 31 - (1 : (ZMod 2)[X]) = p33 * R := by
    dsimp only [p33, R]; ring_nf; grind
  have hβ3_p33 : Polynomial.aeval (β ^ 3) p33 = 0 := by
    have h0 : Polynomial.aeval (β ^ 3) (X ^ 31 - (1 : (ZMod 2)[X])) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
      rw [← pow_mul, mul_comm 3 31, pow_mul, hβ.pow_eq_one, one_pow, sub_self]
    rw [hX31_R, map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right hR_ne
  let w₀ : (ZMod 2)[X] := X ^ 13 + X ^ 8 + X ^ 7 + X ^ 2 + 1
  have hw₀_fac : w₀ = p1 * p33 * (X ^ 3 + X ^ 2 + 1) := by
    dsimp only [w₀, p1, p33]; ring_nf; grind
  have hw₀_β : Polynomial.aeval β w₀ = 0 := by
    rw [hw₀_fac, map_mul, map_mul, hβ_p1, zero_mul, zero_mul]
  have hw₀_β3 : Polynomial.aeval (β ^ 3) w₀ = 0 := by
    rw [hw₀_fac, map_mul, map_mul, hβ3_p33, mul_zero, zero_mul]
  let c₀ : Fin 31 → ZMod 2 := TauCeti.polyToCodeword 31 w₀
  have hw₀_deg : w₀.natDegree < 31 := by
    dsimp only [w₀]
    compute_degree!
  have hc₀_poly : TauCeti.codewordToPoly c₀ = w₀ :=
    TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hw₀_deg
  have hc₀_mem_β : c₀ ∈ cyclicCodeOfDefiningSet β
      (ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 3) := by
    rw [mem_cyclicCodeOfDefiningSet, hc₀_poly]
    intro t ht
    have hp1_k : ∀ k : ℕ, Polynomial.aeval (β ^ (2 ^ k)) w₀ = 0 := fun k ↦ by
      simpa using aeval_poly_char2_pow_two_pow w₀ β hw₀_β k
    have hp3_k : ∀ k : ℕ, Polynomial.aeval (β ^ (3 * 2 ^ k)) w₀ = 0 := fun k ↦ by
      rw [pow_mul]
      simpa using aeval_poly_char2_pow_two_pow w₀ (β ^ 3) hw₀_β3 k
    have hcases_t : t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 8 ∨ t = 16 ∨
        t = 3 ∨ t = 6 ∨ t = 12 ∨ t = 24 ∨ t = 17 := by
      simp only [cyclotomicCoset_31_eq] at ht
      revert t; decide
    rcases hcases_t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (1 : ZMod 31).val = 1 by decide]; simpa using hp1_k 0
    · rw [show (2 : ZMod 31).val = 2 by decide]; simpa using hp1_k 1
    · rw [show (4 : ZMod 31).val = 4 by decide]; simpa using hp1_k 2
    · rw [show (8 : ZMod 31).val = 8 by decide]; simpa using hp1_k 3
    · rw [show (16 : ZMod 31).val = 16 by decide]; simpa using hp1_k 4
    · rw [show (3 : ZMod 31).val = 3 by decide]; simpa using hp3_k 0
    · rw [show (6 : ZMod 31).val = 6 by decide]; simpa using hp3_k 1
    · rw [show (12 : ZMod 31).val = 12 by decide]; simpa using hp3_k 2
    · rw [show (24 : ZMod 31).val = 24 by decide]; simpa using hp3_k 3
    · have h48 : β ^ 48 = β ^ 17 := by
        calc β ^ 48 = β ^ 31 * β ^ 17 := by ring
          _ = β ^ 17 := by rw [hβ.pow_eq_one, one_mul]
      rw [show (17 : ZMod 31).val = 17 by decide, ← h48]; simpa using hp3_k 4
  have hβ_eq : cyclicCodeOfDefiningSet β
      (ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 3) =
      cyclicCodeOfDefiningSet α
        ((ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 3).image
          ((s : ZMod 31) * ·)) := by
    ext v
    simp only [mem_cyclicCodeOfDefiningSet, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun t _ ↦ ?_
    have hpow : β ^ t.val = α ^ ((s : ZMod 31) * t).val := by
      simp only [β, ← pow_mul]
      have hdiv := Nat.mod_add_div (s * t.val) 31
      have hmod : (s * t.val) % 31 = ((s : ZMod 31) * t).val := by
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      rw [← hdiv, hmod, pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
    rw [hpow]
  rw [hβ_eq] at hc₀_mem_β
  have hmap_back := map_multiplierLinearEquiv_cyclicCodeOfDefiningSet hs_cop hα
    ((ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 3).image ((s : ZMod 31) * ·))
  have himg_back : ((ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 3).image
      ((s : ZMod 31) * ·)).image
        ((((ZMod.unitOfCoprime s hs_cop.symm)⁻¹ : (ZMod 31)ˣ) : ZMod 31) * ·) =
      ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 3 := by
    let u := ZMod.unitOfCoprime s hs_cop.symm
    have hinv_mul : ∀ t : ZMod 31, (((u⁻¹ : (ZMod 31)ˣ) : ZMod 31) * ((s : ZMod 31) * t)) = t := by
      intro t
      have hs' : (s : ZMod 31) = (u : ZMod 31) := (ZMod.coe_unitOfCoprime s hs_cop.symm).symm
      rw [hs', ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    ext t; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rw [hinv_mul]; exact ha,
      fun ht ↦ ⟨(s : ZMod 31) * t, ⟨t, ht, rfl⟩, hinv_mul t⟩⟩
  rw [himg_back] at hmap_back
  refine ⟨multiplierLinearEquiv 31 hs_cop c₀, ?_, ?_⟩
  · rw [← hmap_back]
    exact Submodule.mem_map_of_mem hc₀_mem_β
  · rw [hammingNorm_multiplierLinearEquiv]
    have hc₀_eq : c₀ = fun i : Fin 31 ↦
        if i.val = 0 ∨ i.val = 2 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 13 then 1 else 0 := by
      ext i
      simp only [c₀, TauCeti.polyToCodeword_apply, w₀, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.coeff_one]
      fin_cases i <;> decide
    rw [hc₀_eq]
    decide

/-- Example (lines 639–642 & Table 2 line 654): for `n = 31`, the 3-splitting
`(Z(0), Z(1) ∪ Z(3), Z(5) ∪ Z(15), Z(7) ∪ Z(11))` produces classical triadic codes `C₁` and `C₂`
of dimensions `21` and `10` and a `[[31, 11, 5]]_2` binary quantum CSS triadic code. -/
theorem quantumTriadicCode_31_parameters {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α 31) :
    let X₃₁ := triadicBranch
      (ZMod.cyclotomicCoset 31 2 1 ∪ ZMod.cyclotomicCoset 31 2 3)
      (ZMod.cyclotomicCoset 31 2 5 ∪ ZMod.cyclotomicCoset 31 2 15)
      (ZMod.cyclotomicCoset 31 2 7 ∪ ZMod.cyclotomicCoset 31 2 11)
    let C₁ := oddLikeTriadicCode α X₃₁ 0
    let C₂ := evenLikeTriadicCode α (ZMod.cyclotomicCoset 31 2 0) X₃₁ 0 1
    Module.finrank (ZMod 2) C₁ = 21 ∧
      Module.finrank (ZMod 2) C₂ = 10 ∧
      IsQuantumStabilizerCode (cssStabilizerGroup C₁ C₂) 11 5 := by
  intro X₃₁ C₁ C₂
  have hn31 : Odd 31 := by decide
  have hsp : IsThreeSplitting 31 5 (ZMod.cyclotomicCoset 31 2 0) (X₃₁ 0) (X₃₁ 1) (X₃₁ 2) :=
    isThreeSplitting_31
  have hc0 : #(ZMod.cyclotomicCoset 31 2 0) = 1 := by simp only [cyclotomicCoset_31_eq]; decide
  have hdim₁ : Module.finrank (ZMod 2) C₁ = 21 := by
    simpa [hc0] using (finrank_oddLikeTriadicCode hn31 hα hsp 0).2
  have hdim₂ : Module.finrank (ZMod 2) C₂ = 10 := by
    simpa [hc0] using (finrank_evenLikeTriadicCode hn31 hα hsp (by decide : (0 : Fin 3) ≠ 1)).2
  have hq := triadic_isQuantumStabilizerCode hn31 hα hsp (by decide : (0 : Fin 3) ≠ 1)
  rw [hc0] at hq
  have hd_ge : 5 ≤ relMinWeight (C₁ : Set (Fin 31 → ZMod 2)) (C₂ : Set (Fin 31 → ZMod 2)) := by
    have hlt := evenLikeTriadicCode_lt_oddLikeTriadicCode hn31 hα hsp 0 1
    have hne : C₁ ≠ ⊥ := fun hbot ↦ by
      change C₂ < C₁ at hlt
      rw [hbot] at hlt
      exact not_lt_of_ge bot_le hlt
    have hbch := bch_bound_cyclicCodeOfDefiningSet hn31 hα hsp.isTwoCosetUnion_X₀
      (a := 1) (b := 4) (by decide) (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        simp only [X₃₁, triadicBranch_zero, cyclotomicCoset_31_eq]
        rcases hk_cases with rfl | rfl | rfl | rfl <;> decide) hne
    exact hbch.trans (hammingMinDist_le_relMinWeight hlt)
  obtain ⟨c, hc₁, hwt5⟩ := bch31_weight5_codeword_mem hα
  have hc₂ : c ∉ C₂ := by
    intro hc₂
    have hev := even_hammingNorm_of_mem_evenLikeTriadicCode hn31 hsp 0 1 hc₂
    rw [hwt5] at hev
    exact (by decide : ¬ Even 5) hev
  have hd_le : relMinWeight (C₁ : Set (Fin 31 → ZMod 2)) (C₂ : Set (Fin 31 → ZMod 2)) ≤ 5 :=
    hwt5 ▸ relMinWeight_le hc₁ hc₂
  have hd_eq : relMinWeight (C₁ : Set (Fin 31 → ZMod 2)) (C₂ : Set (Fin 31 → ZMod 2)) = 5 :=
    le_antisymm hd_le hd_ge
  rw [hd_eq] at hq
  exact ⟨hdim₁, hdim₂, hq⟩

end Papers.arxiv_2407_07753
