module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2408_15648.QuadraticResultantLoci

/-!
# Exact Closed-Form Degree-`2` Resultant Counts and Small-Prime Local Factors

Formalizes the exact closed-form cardinalities `|Ā_p| = p^3 (p^2 - 1)(p - 1)` and
`|B̄_p| = p (p^2 - 1)^2` for every prime `p`, the rational local factor formula
`quadLocalFactor p = (p^4 - p^2 - p + 1) / (p^4 + p^2 + 1)`, all eight rows of the `p < 20` table
(`p ∈ {2, 3, 5, 7, 11, 13, 17, 19}`), and the exact rational bounds on their product
`0.33843144838...` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.card_quadBarBp`, `Papers.arxiv_2408_15648.card_quadBarApCompl`,
  `Papers.arxiv_2408_15648.card_quadBarAp`: exact closed-form formulas for `|B̄_p|`, `|Ā_p'|`,
  and `|Ā_p|` at every prime `p`.
* `Papers.arxiv_2408_15648.quadLocalFactor`, `Papers.arxiv_2408_15648.quadLocalFactor_eq`:
  degree-`2` squarefree-resultant local factor and its simplified rational formula.
* `Papers.arxiv_2408_15648.quadSmallPrimeTable`,
  `Papers.arxiv_2408_15648.quadSmallPrimeProd_gt`: complete `p < 20` table and product bounds.

## Source correspondence

* `arXiv:2408.15648v3`, Section 5 (`v5_Submitted.tex:1098-1125`): exact values of `|Ā_p|`, `|B̄_p|`,
  and `π(S_p)` for `p < 20` and product `∏_{p < 20} π(S_p) = 0.33843144838...`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

private lemma fin6_ext_counts {α : Type*} {x y : Fin 6 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) (h5 : x 5 = y 5) : x = y := by
  ext i
  fin_cases i <;> assumption

private lemma card_gl2_tuples {p : ℕ} [NeZero p] (hp : p.Prime) :
    (Finset.univ.filter fun M : ZMod p × ZMod p × ZMod p × ZMod p ↦
      M.1 * M.2.2.2 - M.2.1 * M.2.2.1 ≠ 0).card = p * (p - 1) * (p ^ 2 - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let S := Finset.univ.filter fun M : ZMod p × ZMod p × ZMod p × ZMod p ↦
    M.1 * M.2.2.2 - M.2.1 * M.2.2.1 ≠ 0
  let S0 := Finset.univ.filter fun M : ZMod p × ZMod p × ZMod p × ZMod p ↦
    M.1 * M.2.2.2 - M.2.1 * M.2.2.1 = 0
  have hsum : S0.card + S.card = p ^ 4 := by
    have h := Finset.card_filter_add_card_filter_not
      (fun M : ZMod p × ZMod p × ZMod p × ZMod p ↦ M.1 * M.2.2.2 - M.2.1 * M.2.2.1 = 0)
      (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      ZMod.card] at h
    convert h using 1
    ring
  let S0a := S0.filter fun M ↦ M.1 = 0 ∧ M.2.1 = 0
  let S0b := S0.filter fun M ↦ ¬ (M.1 = 0 ∧ M.2.1 = 0)
  have hS0_split : S0.card = S0a.card + S0b.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hS0a : S0a.card = p ^ 2 := by
    have hp2 : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
      simp only [Fintype.card_prod, ZMod.card]; ring
    rw [← hp2, ← Finset.card_univ]
    refine Finset.card_bij (fun M _ ↦ (M.2.2.1, M.2.2.2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · rintro ⟨a₁, b₁, c₁, d₁⟩ h₁ ⟨a₂, b₂, c₂, d₂⟩ h₂ heq
      rcases (Finset.mem_filter.mp h₁).2 with ⟨rfl, rfl⟩
      rcases (Finset.mem_filter.mp h₂).2 with ⟨rfl, rfl⟩
      simpa using heq
    · rintro ⟨c, d⟩ _
      refine ⟨(0, 0, c, d), ?_, rfl⟩
      simp [S0a, S0]
  have hS0b : S0b.card = p * (p ^ 2 - 1) := by
    let V2 : Finset (ZMod p × ZMod p) := Finset.univ.erase (0, 0)
    have hV2 : V2.card = p ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        ZMod.card]
      congr 1
      ring
    have hprod2 : (V2 ×ˢ (Finset.univ : Finset (ZMod p))).card = p * (p ^ 2 - 1) := by
      rw [Finset.card_product, hV2, Finset.card_univ, ZMod.card, mul_comm]
    rw [← hprod2]
    refine (Finset.card_bij (fun u _ ↦ (u.1.1, u.1.2, u.2 * u.1.1, u.2 * u.1.2)) ?_ ?_ ?_).symm
    · rintro ⟨⟨a, b⟩, t⟩ hu
      have hne : (a, b) ≠ (0, 0) := (Finset.mem_erase.mp (Finset.mem_product.mp hu).1).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ring⟩, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    · rintro ⟨⟨a₁, b₁⟩, t₁⟩ hu₁ ⟨⟨a₂, b₂⟩, t₂⟩ _ heq
      have hne : (a₁, b₁) ≠ (0, 0) := (Finset.mem_erase.mp (Finset.mem_product.mp hu₁).1).1
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, hc, hd⟩
      have ht : t₁ = t₂ := by
        by_cases ha0 : a₁ ≠ 0
        · exact mul_right_cancel₀ ha0 hc
        · have hb0 : b₁ ≠ 0 := fun hb0 ↦ hne (by simp [not_not.mp ha0, hb0])
          exact mul_right_cancel₀ hb0 hd
      subst ht
      rfl
    · rintro ⟨a, b, c, d⟩ hM
      rcases Finset.mem_filter.mp hM with ⟨hS0, hnz⟩
      have hdet : a * d - b * c = 0 := (Finset.mem_filter.mp hS0).2
      have hv_mem : (a, b) ∈ V2 :=
        Finset.mem_erase.mpr ⟨fun h0 ↦ hnz (Prod.mk.injEq _ _ _ _ ▸ h0), Finset.mem_univ _⟩
      by_cases ha0 : a ≠ 0
      · refine ⟨((a, b), c / a), Finset.mem_product.mpr ⟨hv_mem, Finset.mem_univ _⟩, ?_⟩
        have hc : c / a * a = c := div_mul_cancel₀ _ ha0
        have hd : c / a * b = d := by
          rw [div_mul_eq_mul_div, div_eq_iff ha0]
          linear_combination -hdet
        simp [hc, hd]
      · rw [not_not] at ha0
        have hb0 : b ≠ 0 := fun hb0 ↦ hnz ⟨ha0, hb0⟩
        refine ⟨((a, b), d / b), Finset.mem_product.mpr ⟨hv_mem, Finset.mem_univ _⟩, ?_⟩
        have hc : c = 0 := by
          rw [ha0, zero_mul, zero_sub, neg_eq_zero] at hdet
          exact (mul_eq_zero.mp hdet).resolve_left hb0
        have hd : d / b * b = d := div_mul_cancel₀ _ hb0
        simp [ha0, hc, hd]
  change S.card = _
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  zify [hp1, hp2]
  have hsum_z : (S0.card : ℤ) + (S.card : ℤ) = (p : ℤ) ^ 4 := by exact_mod_cast hsum
  have hS0_z : (S0.card : ℤ) = (p : ℤ) ^ 2 + (p : ℤ) * ((p : ℤ) ^ 2 - 1) := by
    rw [hS0_split, hS0a, hS0b]
    push_cast [hp2]
    rfl
  have hcalc : (p : ℤ) ^ 4 - ((p : ℤ) ^ 2 + (p : ℤ) * ((p : ℤ) ^ 2 - 1)) =
      (p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) ^ 2 - 1) := by ring
  linarith

/-- Exact closed-form cardinality `|B̄_p| = p (p^2 - 1)^2` for every prime `p`
(`v5_Submitted.tex:1100-1121`). -/
theorem card_quadBarBp {p : ℕ} [NeZero p] (hp : p.Prime) :
    (quadBarBp p).card = p * (p ^ 2 - 1) ^ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hBp_eq : quadBarBp p = quadBarApCompl p \ quadBarCp p := by
    rw [← quadBarBpCompl_eq_quadBarCp hp]
    ext P
    simp only [mem_barBp_iff, Finset.mem_sdiff, mem_quadBarApCompl_iff, mem_quadBarBpCompl_iff]
    constructor
    · rintro ⟨hR, i, hi⟩
      exact ⟨hR, fun ⟨_, hall⟩ ↦ hi (hall i)⟩
    · rintro ⟨hR, hnot⟩
      refine ⟨hR, ?_⟩
      by_contra hno
      push Not at hno
      exact hnot ⟨hR, hno⟩
  rw [hBp_eq]
  let S := quadBarApCompl p \ quadBarCp p
  let B0 := S.filter fun P ↦ P 1 * P 3 - P 0 * P 4 = 0
  let B1 := S.filter fun P ↦ P 1 * P 3 - P 0 * P 4 ≠ 0
  have hsplit : S.card = B0.card + B1.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  let GL2Set := Finset.univ.filter fun M : ZMod p × ZMod p × ZMod p × ZMod p ↦
    M.1 * M.2.2.2 - M.2.1 * M.2.2.1 ≠ 0
  have hB0 : B0.card = p * (p - 1) * (p ^ 2 - 1) := by
    rw [← card_gl2_tuples hp]
    refine (Finset.card_bij (fun M _ ↦
        (![0, -M.2.2.1, -M.2.2.2, 0, M.1, M.2.1] : Fin 6 → ZMod p)) ?_ ?_ ?_).symm
    · rintro ⟨u0, u1, v0, v1⟩ hM
      have hdet : u0 * v1 - u1 * v0 ≠ 0 := (Finset.mem_filter.mp hM).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_quadBarApCompl_iff.mpr ?_,
        fun hCp ↦ hdet ?_⟩, ?_⟩
      · simp only [aeval_quadResultant, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      · rcases mem_quadBarCp_iff.mp hCp with ⟨hg1, _, _⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg1
        linear_combination -hg1
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
    · rintro ⟨u0₁, u1₁, v0₁, v1₁⟩ _ ⟨u0₂, u1₂, v0₂, v1₂⟩ _ heq
      have h1 := neg_inj.mp (congr_fun heq 1)
      have h2 := neg_inj.mp (congr_fun heq 2)
      have h4 := congr_fun heq 4
      have h5 := congr_fun heq 5
      subst h1 h2 h4 h5
      rfl
    · intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hS, hg3⟩
      rcases Finset.mem_sdiff.mp hS with ⟨hAp, hnCp⟩
      rw [mem_quadBarApCompl_iff, aeval_quadResultant] at hAp
      rw [mem_quadBarCp_iff] at hnCp
      have hg2 : P 2 * P 3 - P 0 * P 5 = 0 :=
        sq_eq_zero_iff.mp (by linear_combination hAp + (P 2 * P 4 - P 1 * P 5) * hg3)
      have hg1 : P 2 * P 4 - P 1 * P 5 ≠ 0 := fun hg1 ↦ hnCp ⟨hg1, hg2, hg3⟩
      have ha0 : P 0 = 0 := by
        have hmul : P 0 * (P 2 * P 4 - P 1 * P 5) = 0 := by
          linear_combination P 1 * hg2 - P 2 * hg3
        exact (mul_eq_zero.mp hmul).resolve_right hg1
      have hd0 : P 3 = 0 := by
        have hmul : P 3 * (P 2 * P 4 - P 1 * P 5) = 0 := by
          linear_combination P 4 * hg2 - P 5 * hg3
        exact (mul_eq_zero.mp hmul).resolve_right hg1
      refine ⟨(P 4, P 5, -P 1, -P 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro h0
        apply hg1
        linear_combination -h0
      · exact fin6_ext_counts ha0.symm (neg_neg _) (neg_neg _) hd0.symm rfl rfl
  have hB1 : B1.card = p * (p * (p - 1) * (p ^ 2 - 1)) := by
    have hprod1 : ((Finset.univ : Finset (ZMod p)) ×ˢ GL2Set).card =
        p * (p * (p - 1) * (p ^ 2 - 1)) := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card, card_gl2_tuples hp]
    rw [← hprod1]
    let φ : ZMod p × (ZMod p × ZMod p × ZMod p × ZMod p) → (Fin 6 → ZMod p) :=
      fun ⟨t, u0, u1, v0, v1⟩ ↦ ![-v0, -v0 * t - v1, -v1 * t, u0, u0 * t + u1, u1 * t]
    let ψ : (Fin 6 → ZMod p) → ZMod p × (ZMod p × ZMod p × ZMod p × ZMod p) := fun P ↦
      let t := (P 2 * P 3 - P 0 * P 5) / (P 1 * P 3 - P 0 * P 4)
      (t, P 3, P 4 - P 3 * t, -P 0, -P 1 + P 0 * t)
    have hleft : ∀ x ∈ (Finset.univ : Finset (ZMod p)) ×ˢ GL2Set, ψ (φ x) = x := by
      rintro ⟨t, u0, u1, v0, v1⟩ hx
      have hdet : u0 * v1 - u1 * v0 ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
      have hg3 : (-v0 * t - v1) * u0 - -v0 * (u0 * t + u1) = -(u0 * v1 - u1 * v0) := by ring
      have hg3_ne : (-v0 * t - v1) * u0 - -v0 * (u0 * t + u1) ≠ 0 := by
        rw [hg3]; exact neg_ne_zero.mpr hdet
      have hg2 : -v1 * t * u0 - -v0 * (u1 * t) =
          ((-v0 * t - v1) * u0 - -v0 * (u0 * t + u1)) * t := by ring
      have ht : (-v1 * t * u0 - -v0 * (u1 * t)) /
          ((-v0 * t - v1) * u0 - -v0 * (u0 * t + u1)) = t := by
        rw [hg2, mul_div_cancel_left₀ t hg3_ne]
      dsimp only [φ, ψ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ht]
      ext <;> simp
    refine (Finset.card_bij (fun x _ ↦ φ x) ?_ ?_ ?_).symm
    · rintro ⟨t, u0, u1, v0, v1⟩ hx
      have hdet : u0 * v1 - u1 * v0 ≠ 0 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
      have hg3_ne : (-v0 * t - v1) * u0 - -v0 * (u0 * t + u1) ≠ 0 := by
        intro h0; apply hdet; linear_combination -h0
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_quadBarApCompl_iff.mpr ?_,
        fun hCp ↦ hg3_ne (mem_quadBarCp_iff.mp hCp).2.2⟩, hg3_ne⟩
      simp only [φ, aeval_quadResultant, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [← hleft x₁ hx₁, ← hleft x₂ hx₂, heq]
    · intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hS, hg3⟩
      rcases Finset.mem_sdiff.mp hS with ⟨hAp, _⟩
      rw [mem_quadBarApCompl_iff, aeval_quadResultant] at hAp
      refine ⟨ψ P, ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp only [ψ]
        intro h0
        apply hg3
        linear_combination -h0
      · let g2 := P 2 * P 3 - P 0 * P 5
        let g3 := P 1 * P 3 - P 0 * P 4
        have htg3 : g2 / g3 * g3 = g2 := div_mul_cancel₀ g2 hg3
        have hc_eq : -(-P 1 + P 0 * (g2 / g3)) * (g2 / g3) = P 2 := by
          apply mul_right_cancel₀ (pow_ne_zero 2 hg3)
          have h1 : -(-P 1 + P 0 * (g2 / g3)) * (g2 / g3) * g3 ^ 2 =
              (P 1 * g3 - P 0 * (g2 / g3 * g3)) * (g2 / g3 * g3) := by ring
          rw [h1, htg3]
          dsimp only [g2, g3]
          linear_combination -P 0 * hAp
        have hf_eq : (P 4 - P 3 * (g2 / g3)) * (g2 / g3) = P 5 := by
          apply mul_right_cancel₀ (pow_ne_zero 2 hg3)
          have h1 : (P 4 - P 3 * (g2 / g3)) * (g2 / g3) * g3 ^ 2 =
              (P 4 * g3 - P 3 * (g2 / g3 * g3)) * (g2 / g3 * g3) := by ring
          rw [h1, htg3]
          dsimp only [g2, g3]
          linear_combination -P 3 * hAp
        dsimp only [ψ, φ]
        refine fin6_ext_counts ?_ ?_ ?_ ?_ ?_ ?_
        · simp
        · simp
        · exact hc_eq
        · rfl
        · simp
        · exact hf_eq
  change S.card = _
  rw [hsplit, hB0, hB1]
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  zify [hp1, hp2]
  ring

/-- Exact closed-form cardinality `|Ā_p'| = p^5 + p^4 - p^3` for every prime `p`. -/
theorem card_quadBarApCompl {p : ℕ} [NeZero p] (hp : p.Prime) :
    (quadBarApCompl p).card = p ^ 5 + p ^ 4 - p ^ 3 := by
  have hleB : (quadBarBpCompl p).card ≤ (quadBarApCompl p).card :=
    Finset.card_le_card fun P hP ↦ mem_quadBarApCompl_iff.mpr (mem_quadBarBpCompl_iff.mp hP).1
  have hBp := card_quadBarBp_eq_sub p
  have hadd : (quadBarApCompl p).card = (quadBarBp p).card + (quadBarBpCompl p).card := by omega
  rw [hadd, card_quadBarBp hp, quadBarBpCompl_eq_quadBarCp hp, card_quadBarCp hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  have hp35 : p ^ 3 ≤ p ^ 5 + p ^ 4 := by
    calc p ^ 3 ≤ p ^ 3 * p := Nat.le_mul_of_pos_right _ hp.pos
      _ = p ^ 4 := by ring
      _ ≤ p ^ 5 + p ^ 4 := Nat.le_add_left _ _
  zify [hp1, hp2, hp3, hp35]
  ring

/-- Exact closed-form cardinality `|Ā_p| = p^3 (p^2 - 1)(p - 1)` for every prime `p`
(`v5_Submitted.tex:1100-1121`). -/
theorem card_quadBarAp {p : ℕ} [NeZero p] (hp : p.Prime) :
    (quadBarAp p).card = p ^ 3 * (p ^ 2 - 1) * (p - 1) := by
  rw [card_quadBarAp_eq_sub, card_quadBarApCompl hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hp35 : p ^ 3 ≤ p ^ 5 + p ^ 4 := by
    calc p ^ 3 ≤ p ^ 3 * p := Nat.le_mul_of_pos_right _ hp.pos
      _ = p ^ 4 := by ring
      _ ≤ p ^ 5 + p ^ 4 := Nat.le_add_left _ _
  have hle6 : p ^ 5 + p ^ 4 - p ^ 3 ≤ p ^ 6 := by
    have h2 : 2 ≤ p := hp.two_le
    have hcalc : p ^ 5 + p ^ 4 ≤ p ^ 6 + p ^ 3 := by
      calc p ^ 5 + p ^ 4 ≤ p ^ 5 + p ^ 5 :=
            Nat.add_le_add_left (Nat.pow_le_pow_right hp.pos (by decide : 4 ≤ 5)) _
        _ = 2 * p ^ 5 := by ring
        _ ≤ p * p ^ 5 := Nat.mul_le_mul_right _ h2
        _ = p ^ 6 := by ring
        _ ≤ p ^ 6 + p ^ 3 := Nat.le_add_right _ _
    omega
  zify [hp1, hp2, hp35, hle6]
  ring

/-- Rational local density factor
`(p^6 |Ā_p| + (p^6 - p^5) |B̄_p|) / (p^{12} - p^6)` for degree-`2` squarefree resultant at a prime
`p` (`v5_Submitted.tex:1080`). -/
noncomputable def quadLocalFactor (p : ℕ) [NeZero p] : ℚ :=
  ((p : ℚ) ^ 6 * (quadBarAp p).card + ((p : ℚ) ^ 6 - (p : ℚ) ^ 5) * (quadBarBp p).card) /
    ((p : ℚ) ^ 12 - (p : ℚ) ^ 6)

theorem quadLocalFactor_def (p : ℕ) [NeZero p] :
    quadLocalFactor p =
      ((p : ℚ) ^ 6 * (quadBarAp p).card + ((p : ℚ) ^ 6 - (p : ℚ) ^ 5) * (quadBarBp p).card) /
        ((p : ℚ) ^ 12 - (p : ℚ) ^ 6) :=
  rfl

/-- Closed-form rational expression `(p^4 - p^2 - p + 1) / (p^4 + p^2 + 1)` for `quadLocalFactor p`
at every prime `p`. -/
theorem quadLocalFactor_eq {p : ℕ} [NeZero p] (hp : p.Prime) :
    quadLocalFactor p =
      ((p : ℚ) ^ 4 - (p : ℚ) ^ 2 - (p : ℚ) + 1) / ((p : ℚ) ^ 4 + (p : ℚ) ^ 2 + 1) := by
  rw [quadLocalFactor_def, card_quadBarAp hp, card_quadBarBp hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  push_cast [hp1, hp2]
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hden1 : (p : ℚ) ^ 12 - (p : ℚ) ^ 6 ≠ 0 := by
    have : (p : ℚ) ^ 6 < (p : ℚ) ^ 12 := pow_lt_pow_right₀ hp_gt1 (by decide)
    linarith
  have hden2 : (p : ℚ) ^ 4 + (p : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  ring

/-- Complete exact table of `|Ā_p|`, `|B̄_p|`, and `quadLocalFactor p` for all eight primes
`p < 20` (`v5_Submitted.tex:1100-1121`). -/
theorem quadSmallPrimeTable :
    ((quadBarAp 2).card = 24 ∧ (quadBarBp 2).card = 18 ∧ quadLocalFactor 2 = 11 / 21) ∧
    ((quadBarAp 3).card = 432 ∧ (quadBarBp 3).card = 192 ∧ quadLocalFactor 3 = 10 / 13) ∧
    ((quadBarAp 5).card = 12000 ∧ (quadBarBp 5).card = 2880 ∧ quadLocalFactor 5 = 596 / 651) ∧
    ((quadBarAp 7).card = 98784 ∧ (quadBarBp 7).card = 16128 ∧ quadLocalFactor 7 = 782 / 817) ∧
    ((quadBarAp 11).card = 1597200 ∧ (quadBarBp 11).card = 158400 ∧
      quadLocalFactor 11 = 14510 / 14763) ∧
    ((quadBarAp 13).card = 4429152 ∧ (quadBarBp 13).card = 366912 ∧
      quadLocalFactor 13 = 9460 / 9577) ∧
    ((quadBarAp 17).card = 22639104 ∧ (quadBarBp 17).card = 1410048 ∧
      quadLocalFactor 17 = 11888 / 11973) ∧
    ((quadBarAp 19).card = 44446320 ∧ (quadBarBp 19).card = 2462400 ∧
      quadLocalFactor 19 = 43314 / 43561) := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp19 : Nat.Prime 19 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [card_quadBarAp hp2]; norm_num
  · rw [card_quadBarBp hp2]; norm_num
  · rw [quadLocalFactor_eq hp2]; norm_num
  · rw [card_quadBarAp hp3]; norm_num
  · rw [card_quadBarBp hp3]; norm_num
  · rw [quadLocalFactor_eq hp3]; norm_num
  · rw [card_quadBarAp hp5]; norm_num
  · rw [card_quadBarBp hp5]; norm_num
  · rw [quadLocalFactor_eq hp5]; norm_num
  · rw [card_quadBarAp hp7]; norm_num
  · rw [card_quadBarBp hp7]; norm_num
  · rw [quadLocalFactor_eq hp7]; norm_num
  · rw [card_quadBarAp hp11]; norm_num
  · rw [card_quadBarBp hp11]; norm_num
  · rw [quadLocalFactor_eq hp11]; norm_num
  · rw [card_quadBarAp hp13]; norm_num
  · rw [card_quadBarBp hp13]; norm_num
  · rw [quadLocalFactor_eq hp13]; norm_num
  · rw [card_quadBarAp hp17]; norm_num
  · rw [card_quadBarBp hp17]; norm_num
  · rw [quadLocalFactor_eq hp17]; norm_num
  · rw [card_quadBarAp hp19]; norm_num
  · rw [card_quadBarBp hp19]; norm_num
  · rw [quadLocalFactor_eq hp19]; norm_num

/-- Product of the small-prime local factors for `p < 20` (`p ∈ Nat.primesBelow 20`), matching
`0.33843144838...` (`v5_Submitted.tex:1124`). -/
theorem quadSmallPrimeProd_gt :
    let prod : ℚ := ∏ p ∈ Nat.primesBelow 20,
      ((p : ℚ) ^ 4 - (p : ℚ) ^ 2 - (p : ℚ) + 1) / ((p : ℚ) ^ 4 + (p : ℚ) ^ 2 + 1)
    (33843144838 : ℚ) / 100000000000 < prod ∧
      prod < (33843144839 : ℚ) / 100000000000 := by
  have hset : Nat.primesBelow 20 = ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by decide
  dsimp only
  rw [hset]
  norm_num

end Papers.arxiv_2408_15648
