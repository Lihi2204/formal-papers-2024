module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Tuvi Etzion, Ron M.
   Roth, "On Nearly Perfect Covering Codes", arXiv:2405.00258, https://arxiv.org/abs/2405.00258,
   DOI: https://doi.org/10.1109/tit.2025.3528303. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00258.Extended
public import Papers.arxiv_2405_00258.BalancedExamples

/-!
# Extended NP1CC Punctured Type Families and Erratum 3 (`\label{lem:PE_AB}`–`\label{lem:PE_ABC}`)

Formalizes the punctured-type constructions, converses, and Erratum 3 of Section VI
(`\label{sec:equiv}`, lines 1895–1997) of Boruchovsky, Etzion, and Roth, *On Nearly Perfect
Covering Codes* (`main.tex`), under standard Lean axioms:

1. **Erratum 3 (`\label{lem:PE_AB}`, lines 1895–1920)**:
   * `erratum_lem_PE_AB_disproof`: refutes `\label{lem:PE_AB}` for general nonlinear extended
     zeroed perfect codes `C₁` via a length-`16` (`r = 4`) Vasil'ev code whose odd translate
     produces a Type C punctured code in `C*`.
   * `lem_PE_AB` and `lem_PE_AB_linear`: repaired theorem when `C₂` is a weight-`1` translate of
     `C₁` (automatically satisfied whenever `C₁` is linear).
   * `lem_PE_AB_converse`: converse characterization showing every ENP1CC with only Type A and
     Type B puncturings arises (up to codeword translation and coordinate permutation) from
     `lem_PE_AB`.
2. **Type A/C and Type A/B/C ENP1CC constructions**:
   `lem_PE_AC`, `exists_ENP1CC_typeA_typeC` (using balanced NP1CCs from
   `BalancedExamples`), `lem_PE_AC_converse` (converse characterization for Type A/C puncturings),
   `lem_cond_ABC`, and `lem_PE_ABC` (`\label{lem:PE_ABC}` via
   Etzion–Vardy switching).

## Formalization Notes

* **Erratum 3 (`\label{lem:PE_AB}`, lines 1895–1916)**: The lemma states that if `C = C₁ ∪ C₂`
  where `C₁` is an extended zeroed `1`-perfect code and `C₂` is an odd translate of `C₁`, then
  all punctured codes of `C*` are of Type A and Type B. The proof assumes `C₂ = e + C₁` with
  `wt(e) = 1` (line 1905), which holds when `C₁` is linear but fails for nonlinear `C₁` (e.g., at
  length `16` from a Vasil'ev code: `erratum_lem_PE_AB_disproof`), where `C*` can admit a Type C
  punctured code. Adding `hammingNorm e = 1` (or linearity of `C₁`) repairs the claim.
-/

public section

namespace Papers.arxiv_2405_00258

open InformationTheory TauCeti Finset Function Set

section Helpers

private lemma z2_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma z2_pi_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ z2_self (x i)
private lemma z2_cancel {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, ← add_assoc, z2_self, zero_add]

private lemma hdist_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm]; congr 1; ext i; simp [Pi.add_apply, Pi.neg_apply]

private lemma even_hnorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingNorm (x + y)) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  have := hammingNorm_add_add_two_mul_card_support_inter x y; simp only [Nat.even_iff] at *; omega

private lemma even_hdist {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingDist x y) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  rw [hdist_add, even_hnorm_add]

private lemma hnorm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single i (1 : ZMod 2) : ι → ZMod 2) = 1 := by
  simpa using (hammingDist_eq_one_iff_exists_single (0 : ι → ZMod 2)
    (Pi.single i (1 : ZMod 2))).mpr ⟨i, by simp⟩

private def optionComplNoneC {κ : Type*} : ({(none : Option κ)}ᶜ : Set (Option κ)) ≃ κ where
  toFun j := Option.get j.1 (Option.isSome_iff_ne_none.mpr j.2)
  invFun a := ⟨some a, by simp⟩
  left_inv j := by
    ext; cases hj : j.1 with
    | none => exact False.elim (j.2 hj)
    | some a => simp [hj]
  right_inv _ := rfl

private lemma punctureCodeAt_none_bpe {κ : Type*} [Fintype κ] (C : Set (κ → ZMod 2)) :
    punctureCodeAt (none : Option κ) (binaryParityExtension C) =
      (fun x : κ → ZMod 2 ↦ x ∘ (optionComplNoneC (κ := κ))) '' C := by
  ext y; simp only [mem_punctureCodeAt, mem_binaryParityExtension, Set.mem_image]
  refine ⟨fun ⟨z, ⟨hzC, _⟩, h⟩ ↦ ⟨z ∘ some, hzC, h ▸ funext fun j ↦ ?_⟩,
    fun ⟨x, hxC, h⟩ ↦ ⟨binaryParityExtend x, ⟨by simpa [Function.comp_def] using hxC,
      sum_binaryParityExtend x⟩, h ▸ funext fun j ↦ ?_⟩⟩ <;>
    · cases hj : j.1 with
      | none => exact False.elim (j.2 hj)
      | some a => simp [optionComplNoneC, punctureWordAt_apply, hj]

private noncomputable def optionComplEquiv {ι : Type*} (j₀ : ι) :
    Option ({j₀}ᶜ : Set ι) ≃ ι where
  toFun o := o.elim j₀ Subtype.val
  invFun i := by classical exact if h : i = j₀ then none else some ⟨i, h⟩
  left_inv o := by
    classical
    cases o with
    | none => simp
    | some k => simp [show k.1 ≠ j₀ from k.2]
  right_inv i := by
    classical
    by_cases h : i = j₀ <;> simp [h]

private lemma image_optionComplEquiv_eq_binaryParityExtension {ι : Type*} [Fintype ι]
    (j₀ : ι) {S : Set (ι → ZMod 2)} (hS : ∀ x ∈ S, Even (hammingNorm x)) :
    let _ := Classical.decEq ι
    ((fun c : ι → ZMod 2 ↦ c ∘ optionComplEquiv j₀) '' S) =
      binaryParityExtension (punctureCodeAt j₀ S) := by
  intro _
  ext y; simp only [Set.mem_image, mem_binaryParityExtension, mem_punctureCodeAt]
  have hsum_even : ∀ x ∈ S, ∑ k : Option ({j₀}ᶜ : Set ι), (x ∘ optionComplEquiv j₀) k = 0 := by
    intro x hx
    change ∑ k : Option ({j₀}ᶜ : Set ι), x (optionComplEquiv j₀ k) = 0
    rw [Equiv.sum_comp (optionComplEquiv j₀) x, sum_eq_cast_hammingNorm,
      ZMod.natCast_eq_zero_iff_even]
    exact hS x hx
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx, funext fun k ↦ rfl⟩, hsum_even x hx⟩
  · rintro ⟨⟨x, hx, hxy⟩, hysum⟩
    refine ⟨x, hx, funext fun o ↦ ?_⟩
    cases o with
    | some k => exact congrFun hxy k
    | none =>
      have hx0 := hsum_even x hx
      rw [Fintype.sum_option] at hx0 hysum
      have htail : (∑ k : ({j₀}ᶜ : Set ι), (x ∘ optionComplEquiv j₀) (some k)) =
          ∑ k : ({j₀}ᶜ : Set ι), y (some k) :=
        Finset.sum_congr rfl fun k _ ↦ congrFun hxy k
      rw [htail] at hx0
      exact add_right_cancel (hx0.trans hysum.symm)

end Helpers

section PuncturedTypeFamiliesAndErratum

/-- **Erratum 3 counterexample**: There exists a length-`16` (`r = 4`)
extended zeroed `1`-perfect code `C₁` (from a nonlinear Vasil'ev code) and an odd translate `C₂` of
`C₁` such that `C = C₁ ∪ C₂` is a zeroed Type A NP1CC, `C* = binaryParityExtension C` is an ENP1CC,
and yet `punctureCodeAt (some j₀) C*` is of Type C (not Type A or Type B). -/
theorem erratum_lem_PE_AB_disproof :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (C₁ C₂ : Set (κ → ZMod 2)) (j₀ : Option κ),
      Fintype.card κ = 2 ^ 4 ∧ IsExtendedZeroedPerfect C₁ ∧ IsOddTranslateOf C₁ C₂ ∧
      IsNP1CC (C₁ ∪ C₂) ∧ IsENP1CC (binaryParityExtension (C₁ ∪ C₂)) ∧
      IsTypeC (punctureCodeAt j₀ (binaryParityExtension (C₁ ∪ C₂))) := by
  classical
  let ι₀ := NonzeroBitVec 3
  let κ₀ := Option (ι₀ ⊕ ι₀)
  let κ := Option κ₀
  have hcard_κ₀ : Fintype.card κ₀ = 15 := by
    simp only [κ₀, ι₀, Fintype.card_option, Fintype.card_sum, card_nonzeroBitVec]; decide
  have hcard_κ : Fintype.card κ = 2 ^ 4 := by
    rw [Fintype.card_option, hcard_κ₀]; decide
  let H3 : Set (ι₀ → ZMod 2) := (binaryHammingCode 3 : Set _)
  have hH3_card : Nat.card H3 = 16 := by
    have hcard_ι₀ : Fintype.card ι₀ = 7 := card_nonzeroBitVec 3
    have hmul := (isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp
      (isPerfectCode_binaryHammingCode 3)).2
    have hvol : hammingBallVolume 2 (Fintype.card ι₀) 1 = 8 := by
      rw [hcard_ι₀]; simp [hammingBallVolume_def, hammingSphereVolume_def]
    have hmul' : Nat.card H3 * 8 = 2 ^ 7 := by
      rw [ZMod.card, hvol, hcard_ι₀] at hmul; exact hmul
    omega
  have hc₀_ex : ∃ c₀ ∈ H3, c₀ ≠ 0 :=
    ((binaryHammingCode 3).toAddSubgroup.bot_or_exists_ne_zero).resolve_left
      (fun h ↦ binaryHammingCode_ne_bot (by decide : 2 ≤ 3) (Submodule.toAddSubgroup_injective h))
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := hc₀_ex
  have hc₁_ex : ∃ c₁ ∈ H3, c₁ ≠ 0 ∧ c₁ ≠ c₀ := by
    by_contra hall; push Not at hall
    have hsub : H3 ⊆ ({0, c₀} : Finset (ι₀ → ZMod 2)) := fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr (hall x hx hx0)
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq, hH3_card] at hle
    have := Finset.card_insert_le (0 : ι₀ → ZMod 2) {c₀}; simp at this; omega
  obtain ⟨c₁, hc₁, hc₁_ne0, hc₁_nec₀⟩ := hc₁_ex
  let f : (ι₀ → ZMod 2) → ZMod 2 := fun v ↦ if v = c₀ then 1 else 0
  let P := vasilievCode H3 f
  have hP0 : IsZeroedCode P :=
    (zero_mem_vasilievCode_iff H3 f).mpr ⟨(binaryHammingCode 3).zero_mem, by simp [f, hc₀_ne.symm]⟩
  have hP_perf : IsPerfectCode P 1 :=
    isPerfectCode_vasilievCode (isPerfectCode_binaryHammingCode 3) f
  let C₁ : Set (κ → ZMod 2) := binaryParityExtension P
  have hC₁ : IsExtendedZeroedPerfect C₁ := isExtendedZeroedPerfect_binaryParityExtension hP_perf hP0
  let w₁ : κ₀ → ZMod 2 := vasilievWord 0 c₀ 1
  let w₂ : κ₀ → ZMod 2 := vasilievWord 0 c₁ 0
  have hw₁P : w₁ ∈ P := ⟨0, c₀, hc₀, by simp [w₁, f]⟩
  have hw₂P : w₂ ∈ P := ⟨0, c₁, hc₁, by simp [w₂, f, hc₁_nec₀]⟩
  let a : κ → ZMod 2 := binaryParityExtend w₁
  let b : κ → ZMod 2 := binaryParityExtend w₂
  have haC₁ : a ∈ C₁ := ⟨w₁, hw₁P, rfl⟩
  have hbC₁ : b ∈ C₁ := ⟨w₂, hw₂P, rfl⟩
  have hab_not : a + b ∉ C₁ := fun hab ↦ by
    obtain ⟨w, hwP, hw_eq⟩ := hab
    have hw_val : w = w₁ + w₂ := funext fun j ↦ by
      simpa [a, b, binaryParityExtend_add] using congrFun hw_eq (some j)
    rw [hw_val, mem_vasilievCode] at hwP
    have hnone := hwP.2
    have hinl : (fun i : ι₀ ↦ (w₁ + w₂) (some (Sum.inl i))) = 0 := by ext i; simp [w₁, w₂]
    have hinr : (fun i : ι₀ ↦ (w₁ + w₂) (some (Sum.inl i)) + (w₁ + w₂) (some (Sum.inr i))) =
        c₀ + c₁ := by ext i; simp [w₁, w₂]
    rw [hinl, hinr] at hnone
    have h01 : (w₁ + w₂) none = 1 := by simp [w₁, w₂]
    have hf0 : f (c₀ + c₁) = 0 := by
      simp only [f, ite_eq_right_iff]; intro heq
      exact absurd (by simpa using heq) hc₁_ne0
    simp [h01, hf0] at hnone
  let e : κ → ZMod 2 := a + Pi.single (none : κ) 1
  have he_odd : Odd (hammingNorm e) := by
    rw [← Nat.not_even_iff_odd, even_hnorm_add]
    have hs1 : Odd (hammingNorm (Pi.single (none : κ) 1 : κ → ZMod 2)) := by
      rw [hnorm_single]; exact odd_one
    exact fun hiff ↦ (Nat.not_even_iff_odd.mpr hs1) (hiff.mp (hC₁.even_hammingNorm haC₁))
  let C₂ : Set (κ → ZMod 2) := translateCode e C₁
  let C : Set (κ → ZMod 2) := C₁ ∪ C₂
  have hC₂_odd : IsOddTranslateOf C₁ C₂ := ⟨e, he_odd, rfl⟩
  obtain ⟨_, hTypeA⟩ := (thm_typeA_twoEx (by decide : 1 ≤ 4) hcard_κ C).mpr
    ⟨C₁, C₂, hC₁, ⟨C₁, hC₁, hC₂_odd⟩, rfl⟩
  let Cstar := binaryParityExtension C
  have hENP : IsENP1CC Cstar := (isENP1CC_binaryParityExtension_iff C).mpr hTypeA.isNP1CC
  have hp0 : IsPartner C 0 (Pi.single (none : κ) 1) := by
    have hmem2 : Pi.single (none : κ) (1 : ZMod 2) ∈ C₂ := by
      rw [mem_translateCode]; dsimp [e]; rw [add_assoc, z2_pi_self, add_zero]; exact haC₁
    refine ⟨Or.inl hC₁.zero_mem, Or.inr hmem2, fun h ↦ by
      have h0n := congrFun h none; simp at h0n, ?_⟩
    rw [hammingDist_zero_left, hnorm_single]; decide
  have hpb_ne : partner C b ≠ b + Pi.single (none : κ) 1 := fun hpb ↦ by
    have hmem : b + Pi.single (none : κ) 1 ∈ C := hpb ▸ partner_mem hTypeA.isNP1CC (Or.inl hbC₁)
    rcases hmem with h1 | h2
    · have hev : Even (hammingNorm (b + Pi.single (none : κ) 1)) := hC₁.even_hammingNorm h1
      rw [even_hnorm_add] at hev
      have h1_ev := hev.mp (hC₁.even_hammingNorm hbC₁)
      rw [hnorm_single] at h1_ev; exact Nat.not_even_one h1_ev
    · rw [mem_translateCode] at h2
      have heq : e + (b + Pi.single (none : κ) 1) = a + b := by
        dsimp [e]; ext j; simp only [Pi.add_apply]
        generalize a j = u; generalize b j = v
        generalize (Pi.single (none : κ) (1 : ZMod 2) : κ → ZMod 2) j = s
        revert u v s; decide
      rw [heq] at h2; exact hab_not h2
  have hp1 : IsExtendedPartner Cstar (binaryParityExtend (0 : κ → ZMod 2))
      (binaryParityExtend (Pi.single (none : κ) 1)) := by
    refine ⟨⟨0, Or.inl hC₁.zero_mem, rfl⟩, ⟨_, hp0.2.1, rfl⟩,
      fun h ↦ hp0.2.2.1 (binaryParityExtend_injective h), ?_⟩
    rw [hammingDist_binaryParityExtend, show hammingDist (0 : κ → ZMod 2) (Pi.single none 1) = 1
      from by rw [hammingDist_zero_left, hnorm_single]]
    decide
  have hp2 : IsExtendedPartner Cstar (binaryParityExtend b) (binaryParityExtend (partner C b)) := by
    have hpb := partner_spec hTypeA.isNP1CC (Or.inl hbC₁)
    refine ⟨⟨b, Or.inl hbC₁, rfl⟩, ⟨_, hpb.2.1, rfl⟩,
      fun h ↦ hpb.2.2.1 (binaryParityExtend_injective h), ?_⟩
    rw [hammingDist_binaryParityExtend, hTypeA.hammingDist_eq_one hpb]; simp
  have hTypeC : IsTypeC (punctureCodeAt (some (none : κ)) Cstar) := by
    have hTypeC' : let _ := Classical.decEq (Option κ)
        IsTypeC (punctureCodeAt (some (none : κ)) Cstar) := by
      refine (lem_punctABC hENP (some (none : κ))).2.2.mpr ⟨⟨_, _, hp2, ?_⟩, ⟨_, _, hp1, ?_⟩⟩
      · simp only [binaryParityExtend_some]; by_contra hne
        have hd1 : hammingDist b (partner C b) = 1 :=
          hTypeA.hammingDist_eq_one (partner_spec hTypeA.isNP1CC (Or.inl hbC₁))
        have hunq : Finset.univ.filter (fun j : κ ↦ b j ≠ partner C b j) = {none} := by
          rw [Finset.eq_singleton_iff_unique_mem]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, fun j hj ↦ ?_⟩
          by_contra hj0
          have hsub : ({none, j} : Finset κ) ⊆ Finset.univ.filter (fun t ↦ b t ≠ partner C b t) :=
            fun t ht ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              · exact hj
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hj0)] at hc; change 2 ≤ hammingDist b (partner C b) at hc
          omega
        exact hpb_ne <| funext fun j ↦ by
          by_cases hj : j = none
          · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
            generalize b none = u at hne ⊢; generalize partner C b none = v at hne ⊢
            revert u v hne; decide
          · have hjf : j ∉ Finset.univ.filter (fun t : κ ↦ b t ≠ partner C b t) := by
              rw [hunq, Finset.mem_singleton]; exact hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjf
            simp [Pi.single_eq_of_ne hj, hjf]
      · simp only [binaryParityExtend_some, Pi.zero_apply, Pi.single_eq_same]; decide
    convert hTypeC'
  exact ⟨κ, inferInstance, inferInstance, C₁, C₂, some none, hcard_κ, hC₁, hC₂_odd,
    hTypeA.isNP1CC, hENP, hTypeC⟩

/-- **Repaired `\label{lem:PE_AB}`**: If `C₁` is an extended zeroed `1`-perfect code and
`C₂ = translateCode e C₁` with `hammingNorm e = 1`, then `C* = binaryParityExtension (C₁ ∪ C₂)` is
an ENP1CC with exactly `2` Type A punctured codes, `2^r - 1` Type B punctured codes, and no Type C
punctured code. -/
theorem lem_PE_AB {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r) {C₁ : Set (ι → ZMod 2)} (hC₁ : IsExtendedZeroedPerfect C₁)
    {e : ι → ZMod 2} (he : hammingNorm e = 1) :
    let C := C₁ ∪ translateCode e C₁
    let Cstar := binaryParityExtension C
    IsENP1CC Cstar ∧
      (∃ i₀ : ι, e = Pi.single i₀ 1 ∧
        IsTypeA (punctureCodeAt (none : Option ι) Cstar) ∧
        IsTypeA (punctureCodeAt (some i₀) Cstar) ∧
        (∀ j : ι, j ≠ i₀ → IsTypeB (punctureCodeAt (some j) Cstar)) ∧
        (∀ k : Option ι, ¬ IsTypeC (punctureCodeAt k Cstar))) := by
  classical
  obtain ⟨i₀, rfl⟩ := eq_single_of_hammingNorm_eq_one he
  intro C Cstar
  have he_odd : Odd (hammingNorm (Pi.single i₀ (1 : ZMod 2) : ι → ZMod 2)) := by
    rw [hnorm_single]; exact odd_one
  obtain ⟨_, hTypeA⟩ := (thm_typeA_twoEx hr hn C).mpr
    ⟨C₁, translateCode (Pi.single i₀ 1) C₁, hC₁, ⟨C₁, hC₁, _, he_odd, rfl⟩, rfl⟩
  have hENP : IsENP1CC Cstar := (isENP1CC_binaryParityExtension_iff C).mpr hTypeA.isNP1CC
  have hp_single (c : ι → ZMod 2) (hc : c ∈ C) : partner C c = c + Pi.single i₀ 1 := by
    refine ((isPartner_iff_eq_partner hTypeA.isNP1CC hc).mp ⟨hc, ?_, fun h ↦ ?_, ?_⟩).symm
    · rcases hc with hc₁ | hc₂
      · right; rw [mem_translateCode, add_comm c, z2_cancel]; exact hc₁
      · left; rw [mem_translateCode, add_comm] at hc₂; exact hc₂
    · have h0i := congrFun h i₀; simp only [Pi.add_apply, Pi.single_eq_same] at h0i
      generalize c i₀ = u at h0i; exact (by decide : ∀ u : ZMod 2, u ≠ u + 1) u h0i
    · rw [hdist_add, z2_cancel, hnorm_single]; decide
  have hpart_eq : ∀ u v : Option ι → ZMod 2, IsExtendedPartner Cstar u v →
      (u none ≠ v none ∧ u (some i₀) ≠ v (some i₀) ∧
        ∀ j : ι, j ≠ i₀ → u (some j) = v (some j)) := by
    rintro _ _ ⟨⟨x, hxC, rfl⟩, ⟨y, hyC, rfl⟩, hne, hd2⟩
    have hpxy : IsPartner C x y := by
      refine ⟨hxC, hyC, fun h ↦ hne (h ▸ rfl), ?_⟩
      have hle := hammingDist_le_hammingDist_binaryParityExtend x y; omega
    have hy_eq : y = x + Pi.single i₀ 1 :=
      ((isPartner_iff_eq_partner hTypeA.isNP1CC hxC).mp hpxy).trans (hp_single x hxC)
    subst hy_eq
    have hsum1 : ∑ i : ι, (x + (Pi.single i₀ 1 : ι → ZMod 2)) i = (∑ i, x i) + 1 := by
      simp [Finset.sum_add_distrib]
    refine ⟨?_, ?_, fun j hj ↦ ?_⟩
    · simp only [binaryParityExtend_none, hsum1]
      generalize ∑ i, x i = s; revert s; decide
    · simp only [binaryParityExtend_some, Pi.add_apply, Pi.single_eq_same]
      generalize x i₀ = s; revert s; decide
    · simp [binaryParityExtend_some, Pi.single_eq_of_ne hj]
  have hA_none : IsTypeA (punctureCodeAt (none : Option ι) Cstar) := by
    convert (lem_punctABC hENP none).1.mpr fun u v huv ↦ (hpart_eq u v huv).1
  have hA_i₀ : IsTypeA (punctureCodeAt (some i₀) Cstar) := by
    convert (lem_punctABC hENP (some i₀)).1.mpr fun u v huv ↦ (hpart_eq u v huv).2.1
  have hB_other : ∀ j : ι, j ≠ i₀ → IsTypeB (punctureCodeAt (some j) Cstar) := fun j hj ↦ by
    convert (lem_punctABC hENP (some j)).2.1.mpr fun u v huv ↦ (hpart_eq u v huv).2.2 j hj
  refine ⟨hENP, i₀, rfl, hA_none, hA_i₀, hB_other, fun k hkC ↦ ?_⟩
  cases k with
  | none => exact hkC.not_isTypeA hA_none
  | some j =>
    by_cases hj : j = i₀
    · subst hj; exact hkC.not_isTypeA hA_i₀
    · exact hkC.not_isTypeB (hB_other j hj)

/-- **Linear specialization of `\label{lem:PE_AB}`**: whenever `C₁` is a linear extended zeroed
`1`-perfect code, *any* odd translate `C₂` of `C₁` equals a weight-`1` translate, so
`\label{lem:PE_AB}` holds verbatim. -/
theorem lem_PE_AB_linear {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r) (C₁ : AddSubgroup (ι → ZMod 2))
    (hC₁ : IsExtendedZeroedPerfect (C₁ : Set (ι → ZMod 2)))
    {C₂ : Set (ι → ZMod 2)} (hC₂ : IsOddTranslateOf (C₁ : Set (ι → ZMod 2)) C₂) :
    let Cstar := binaryParityExtension ((C₁ : Set (ι → ZMod 2)) ∪ C₂)
    IsENP1CC Cstar ∧
      let _ := Classical.decEq (Option ι)
      (∃ i₀ : ι,
        IsTypeA (punctureCodeAt (none : Option ι) Cstar) ∧
        IsTypeA (punctureCodeAt (some i₀) Cstar) ∧
        (∀ j : ι, j ≠ i₀ → IsTypeB (punctureCodeAt (some j) Cstar)) ∧
        (∀ k : Option ι, ¬ IsTypeC (punctureCodeAt k Cstar))) := by
  let _ := Classical.decEq ι
  obtain ⟨e, he_odd, rfl⟩ := hC₂
  obtain ⟨c, ⟨hcC₁, hce⟩, -⟩ := existsUnique_hammingDist_one_of_isExtendedZeroedPerfect hC₁ he_odd
  have heq : translateCode e (C₁ : Set (ι → ZMod 2)) =
      translateCode (c + e) (C₁ : Set (ι → ZMod 2)) := by
    ext x; simp only [mem_translateCode]
    constructor
    · intro hex
      have h1 : (c + e) + x = c + (e + x) := by abel
      rw [h1]; exact C₁.add_mem hcC₁ hex
    · intro hcex
      have h1 : e + x = c + ((c + e) + x) := by
        rw [add_comm c e, add_assoc, add_left_comm c, z2_cancel]
      rw [h1]; exact C₁.add_mem hcC₁ hcex
  have hwt : hammingNorm (c + e) = 1 := by rwa [← hdist_add]
  obtain ⟨hENP, i₀, _, hA1, hA2, hB, hnoC⟩ := lem_PE_AB hr hn hC₁ hwt
  rw [← heq] at hENP hA1 hA2 hB hnoC
  refine ⟨hENP, ?_⟩
  let _ := Classical.decEq (Option ι)
  refine ⟨i₀, ?_, ?_, fun j hj ↦ ?_, fun k ↦ ?_⟩
  · convert hA1
  · convert hA2
  · convert hB j hj
  · convert hnoC k

/-- **Converse of `\label{lem:PE_AB}` (`lines 1918–1920`)**: every ENP1CC `C*` whose punctured
codes are all of Type A or Type B arises (up to codeword translation and coordinate permutation)
from `lem_PE_AB`, namely as `binaryParityExtension (C₁ ∪ translateCode e C₁)` for an extended
zeroed `1`-perfect code `C₁` and a weight-`1` word `e`. -/
theorem lem_PE_AB_converse {ι : Type*} [Fintype ι] {Cstar : Set (ι → ZMod 2)}
    (h : IsENP1CC Cstar)
    (hAB : ∀ j : ι, let _ := Classical.decEq ι;
      IsTypeA (punctureCodeAt j Cstar) ∨ IsTypeB (punctureCodeAt j Cstar)) :
    ∃ (c₀ : ι → ZMod 2) (j₀ : ι) (σ : Option ({j₀}ᶜ : Set ι) ≃ ι)
      (C₁ : Set (({j₀}ᶜ : Set ι) → ZMod 2)) (e : ({j₀}ᶜ : Set ι) → ZMod 2),
      c₀ ∈ Cstar ∧ (IsZeroedCode Cstar → c₀ = 0) ∧ σ none = j₀ ∧
      let _ := Classical.decEq ι
      IsExtendedZeroedPerfect C₁ ∧ hammingNorm e = 1 ∧
      ((fun c ↦ c ∘ σ) '' translateCode c₀ Cstar) =
        binaryParityExtension (C₁ ∪ translateCode e C₁) := by
  let _ := Classical.decEq ι
  classical
  let c₀ : ι → ZMod 2 := if (0 : ι → ZMod 2) ∈ Cstar then 0 else h.nonempty.some
  have hc₀ : c₀ ∈ Cstar := by
    by_cases h0 : (0 : ι → ZMod 2) ∈ Cstar <;> simp [c₀, h0, h.nonempty.some_mem]
  have hz₀ : IsZeroedCode Cstar → c₀ = 0 := fun h0 ↦ by simp [c₀, isZeroedCode_iff.mp h0]
  let Cstar' : Set (ι → ZMod 2) := translateCode c₀ Cstar
  have hENP' : IsENP1CC Cstar' := (isENP1CC_translateCode_iff (h.1 c₀ hc₀) Cstar).mpr h
  have h0' : (0 : ι → ZMod 2) ∈ Cstar' := isZeroedCode_translateCode_iff.mpr hc₀
  have hpunct_tr (j : ι) :
      punctureCodeAt j Cstar' = translateCode (punctureWordAt j c₀) (punctureCodeAt j Cstar) := by
    ext y; simp only [Cstar', mem_punctureCodeAt, mem_translateCode]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨c₀ + x, hx, by rw [← hy, ← punctureWordAt_add]⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨c₀ + x, by simpa [z2_cancel] using hx,
        by rw [punctureWordAt_add, hy, z2_cancel]⟩⟩
  have htype_tr (j : ι) :
      (IsTypeA (punctureCodeAt j Cstar') ↔ IsTypeA (punctureCodeAt j Cstar)) ∧
      (IsTypeB (punctureCodeAt j Cstar') ↔ IsTypeB (punctureCodeAt j Cstar)) := by
    simp only [hpunct_tr, isTypeA_translateCode_iff, isTypeB_translateCode_iff, and_self]
  have hj₀_ex : ∃ j₀ : ι, ¬ IsTypeB (punctureCodeAt j₀ Cstar') := by
    by_contra hall; push Not at hall; exact (cor_no_Punct_AB hENP').2 hall
  obtain ⟨j₀, hj₀nB⟩ := hj₀_ex
  have hj₀A : IsTypeA (punctureCodeAt j₀ Cstar') :=
    (hAB j₀).elim (fun hA ↦ (htype_tr j₀).1.mpr hA)
      (fun hB ↦ absurd ((htype_tr j₀).2.mpr hB) hj₀nB)
  let C : Set (({j₀}ᶜ : Set ι) → ZMod 2) := punctureCodeAt j₀ Cstar'
  have h0C : IsZeroedCode C := zero_mem_punctureCodeAt_of_mem h0'
  obtain ⟨r, hr, hn, _⟩ := hENP'.exists_params
  have hn_compl : Fintype.card ({j₀}ᶜ : Set ι) = 2 ^ r := by
    rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton, hn,
      Nat.add_sub_cancel]
  let p := partner C 0
  have hp0 : IsPartner C 0 p := partner_spec hj₀A.isNP1CC (isZeroedCode_iff.mp h0C)
  have hnorm_p : hammingNorm p = 1 := by
    simpa [hammingDist_zero_left] using hj₀A.hammingDist_eq_one hp0
  obtain ⟨i₁, hi₁⟩ := eq_single_of_hammingNorm_eq_one hnorm_p
  obtain ⟨p', hp'C, hp'eq⟩ := hp0.2.1
  have hex0p' : IsExtendedPartner Cstar' 0 p' :=
    (isExtendedPartner_puncture_iff hENP'.1 j₀ h0' hp'C).mpr
      (by rw [punctureWordAt_zero, hp'eq]; exact hp0)
  have hp'_dis : (0 : ι → ZMod 2) i₁.1 ≠ p' i₁.1 := by
    have h1 : p' i₁.1 = p i₁ := by rw [← hp'eq, punctureWordAt_apply]
    simp [h1, hi₁]
  have hi₁nB : ¬ IsTypeB (punctureCodeAt i₁.1 Cstar') := fun hB ↦
    hp'_dis ((lem_punctABC hENP' i₁.1).2.1.mp hB 0 p' hex0p')
  have hi₁A : IsTypeA (punctureCodeAt i₁.1 Cstar') :=
    (hAB i₁.1).elim (fun hA ↦ (htype_tr i₁.1).1.mpr hA)
      (fun hB ↦ absurd ((htype_tr i₁.1).2.mpr hB) hi₁nB)
  have hpart_single : ∀ x ∈ C, partner C x = x + Pi.single i₁ 1 := fun x hx ↦ by
    obtain ⟨u, huC, rfl⟩ := hx
    have hp_mem : partner C (punctureWordAt j₀ u) ∈ C :=
      partner_mem hj₀A.isNP1CC ⟨u, huC, rfl⟩
    obtain ⟨v, hvC, hv_eq⟩ := hp_mem
    have hpxv : IsPartner C (punctureWordAt j₀ u) (punctureWordAt j₀ v) := by
      rw [hv_eq]; exact partner_spec hj₀A.isNP1CC ⟨u, huC, rfl⟩
    have huv : IsExtendedPartner Cstar' u v :=
      (isExtendedPartner_puncture_iff hENP'.1 j₀ huC hvC).mpr hpxv
    have hdj₀ : u j₀ ≠ v j₀ := (lem_punctABC hENP' j₀).1.mp hj₀A u v huv
    have hdi₁ : u i₁.1 ≠ v i₁.1 := (lem_punctABC hENP' i₁.1).1.mp hi₁A u v huv
    have hsub : ({j₀, i₁.1} : Finset ι) ⊆ Finset.univ.filter (fun k : ι ↦ u k ≠ v k) :=
      fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj₀⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi₁⟩
    have heq_f : ({j₀, i₁.1} : Finset ι) = Finset.univ.filter (fun k : ι ↦ u k ≠ v k) :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair (Ne.symm i₁.2)]; exact huv.2.2.2.le)
    rw [← hv_eq]; ext k
    by_cases hk : k = i₁
    · subst hk
      have hne_z : punctureWordAt j₀ u k ≠ punctureWordAt j₀ v k := hdi₁
      simp only [Pi.add_apply, Pi.single_eq_same, punctureWordAt_apply] at hne_z ⊢
      generalize u k.1 = a at hne_z ⊢; generalize v k.1 = b at hne_z ⊢
      revert a b hne_z; decide
    · have hk_not : k.1 ∉ Finset.univ.filter (fun t : ι ↦ u t ≠ v t) := by
        rw [← heq_f, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨k.2, fun heq ↦ hk (Subtype.ext heq)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk_not
      simp [Pi.single_eq_of_ne hk, hk_not]
  obtain ⟨C₁, C₂, hC₁, ⟨E₂, hE₂, hC₂⟩, hC_eq⟩ := (thm_typeA_twoEx hr hn_compl C).mp ⟨h0C, hj₀A⟩
  have hC₂_eq : C₂ = translateCode (Pi.single i₁ 1) C₁ := by
    ext y; rw [mem_translateCode]; constructor
    · intro hy₂
      have hyC : y ∈ C := hC_eq ▸ Or.inr hy₂
      have hy_odd : Odd (hammingNorm y) :=
        odd_hammingNorm_of_mem_isOddTranslateOf (fun _ hc ↦ hE₂.even_hammingNorm hc) hC₂ hy₂
      have hp_mem : y + Pi.single i₁ 1 ∈ C := hpart_single y hyC ▸ partner_mem hj₀A.isNP1CC hyC
      have hp_ev : Even (hammingNorm (y + Pi.single i₁ 1)) := by
        rw [even_hnorm_add]
        refine iff_of_false (Nat.not_even_iff_odd.mpr hy_odd) ?_
        rw [hnorm_single]; exact Nat.not_even_one
      rw [hC_eq] at hp_mem
      rcases hp_mem with h1 | h2
      · simpa [add_comm y] using h1
      · exact absurd hp_ev (Nat.not_even_iff_odd.mpr
          (odd_hammingNorm_of_mem_isOddTranslateOf (fun _ hc ↦ hE₂.even_hammingNorm hc) hC₂ h2))
    · intro hy₁
      have hyC : Pi.single i₁ 1 + y ∈ C := hC_eq ▸ Or.inl hy₁
      have hy_ev : Even (hammingNorm (Pi.single i₁ 1 + y)) := hC₁.even_hammingNorm hy₁
      have hp_eq : partner C (Pi.single i₁ 1 + y) = y := by
        rw [hpart_single _ hyC, add_comm (Pi.single i₁ 1) y, add_assoc, z2_pi_self, add_zero]
      have hp_mem : y ∈ C := hp_eq ▸ partner_mem hj₀A.isNP1CC hyC
      have hy_odd : Odd (hammingNorm y) := by
        rw [← Nat.not_even_iff_odd]; intro hevy
        have hev1 : Even (hammingNorm (Pi.single i₁ 1 : ({j₀}ᶜ : Set ι) → ZMod 2)) :=
          ((even_hnorm_add (Pi.single i₁ 1) y).mp hy_ev).mpr hevy
        rw [hnorm_single] at hev1; exact Nat.not_even_one hev1
      rw [hC_eq] at hp_mem
      exact hp_mem.resolve_left fun h1 ↦ (Nat.not_even_iff_odd.mpr hy_odd) (hC₁.even_hammingNorm h1)
  refine ⟨c₀, j₀, optionComplEquiv j₀, C₁, Pi.single i₁ 1, hc₀, hz₀, rfl, hC₁,
    hnorm_single i₁, ?_⟩
  rw [image_optionComplEquiv_eq_binaryParityExtension j₀ hENP'.1, ← hC₂_eq, ← hC_eq]

/-- **`\label{lem:PE_AC}`**: If `C` is a Type A NP1CC in which every coordinate has a disagreeing
partner pair, then `C* = binaryParityExtension C` is an ENP1CC with `none` of Type A and every
`some i` of Type C. -/
theorem lem_PE_AC {ι : Type*} [Fintype ι] {C : Set (ι → ZMod 2)} (hA : IsTypeA C)
    (hdis : ∀ i : ι, ∃ c c', IsPartner C c c' ∧ c i ≠ c' i) :
    let Cstar := binaryParityExtension C
    IsENP1CC Cstar ∧
      let _ := Classical.decEq (Option ι)
      IsTypeA (punctureCodeAt (none : Option ι) Cstar) ∧
      (∀ i : ι, IsTypeC (punctureCodeAt (some i) Cstar)) := by
  let _ := Classical.decEq ι
  let _ := Classical.decEq (Option ι)
  classical
  intro Cstar
  have hENP : IsENP1CC Cstar := (isENP1CC_binaryParityExtension_iff C).mpr hA.isNP1CC
  have hpart (c c' : ι → ZMod 2) (hp : IsPartner C c c') :
      IsExtendedPartner Cstar (binaryParityExtend c) (binaryParityExtend c') := by
    refine ⟨⟨c, hp.1, rfl⟩, ⟨c', hp.2.1, rfl⟩,
      fun h ↦ hp.2.2.1 (binaryParityExtend_injective h), ?_⟩
    rw [hammingDist_binaryParityExtend, hA.hammingDist_eq_one hp]; simp
  have hA_none : IsTypeA (punctureCodeAt (none : Option ι) Cstar) := by
    rw [punctureCodeAt_none_bpe, isTypeA_equiv]; exact hA
  have h4 : 4 ≤ Fintype.card ι := by
    obtain ⟨r, hr, hn, -⟩ := hA.isNP1CC.exists_params
    by_cases hr1 : r = 1
    · exfalso; subst hr1; rw [pow_one] at hn
      obtain ⟨c, hc⟩ := hA.isNP1CC.nonempty
      let c' := partner C c; have hpc := partner_spec hA.isNP1CC hc
      have hd1 := hA.hammingDist_eq_one hpc
      obtain ⟨i₀, hi₀⟩ := (hammingDist_eq_one_iff_exists_single c c').mp hd1
      have hnot : ∀ j : ι, j ≠ i₀ → c j = c' j := fun j hj ↦ by rw [hi₀]; simp [hj]
      obtain ⟨j₀, hj₀⟩ : ∃ j : ι, j ≠ i₀ := by
        by_contra hnone; push Not at hnone
        have hle : Fintype.card ι ≤ 1 := by
          rw [← Finset.card_univ, show (Finset.univ : Finset ι) = {i₀} from by
            ext x; simp [hnone x], Finset.card_singleton]
        omega
      obtain ⟨a, b, hab, habj⟩ := hdis j₀
      have hcard_C : Nat.card C = 2 := by
        have := hA.isNP1CC.card_mul_eq_two_pow; rw [hn] at this; omega
      have hsub : ({c, c'} : Finset (ι → ZMod 2)) = C.toFinset := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Set.mem_toFinset.mpr hc
          · exact Set.mem_toFinset.mpr hpc.2.1
        · rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hcard_C,
            Finset.card_pair hpc.2.2.1]
      have ha_in : a ∈ ({c, c'} : Finset _) := hsub ▸ Set.mem_toFinset.mpr hab.1
      have hb_in : b ∈ ({c, c'} : Finset _) := hsub ▸ Set.mem_toFinset.mpr hab.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
      rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
      · exact habj rfl
      · exact habj (hnot j₀ hj₀)
      · exact habj (hnot j₀ hj₀).symm
      · exact habj rfl
    · have hr2 : 2 ≤ r := by omega
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr2
      rw [hn]; omega
  refine ⟨hENP, hA_none, fun i ↦ ?_⟩
  have hC' : (let _ := Classical.decEq (Option ι); IsTypeC (punctureCodeAt (some i) Cstar)) := by
    refine (lem_punctABC hENP (some i)).2.2.mpr ⟨?_, ?_⟩
    · obtain ⟨j, hj⟩ : ∃ j : ι, j ≠ i := by
        by_contra hnone; push Not at hnone
        have hle : Fintype.card ι ≤ 1 := by
          rw [← Finset.card_univ, show (Finset.univ : Finset ι) = {i} from by
            ext x; simp [hnone x], Finset.card_singleton]
        omega
      obtain ⟨c, c', hpc, hne⟩ := hdis j
      refine ⟨binaryParityExtend c, binaryParityExtend c', hpart c c' hpc, ?_⟩
      simp only [binaryParityExtend_some]
      obtain ⟨k, hk⟩ := (hammingDist_eq_one_iff_exists_single c c').mp (hA.hammingDist_eq_one hpc)
      have hkj : k = j := by_contra fun h ↦ hne (by rw [hk]; simp [h])
      subst hkj; rw [hk]; simp [hj.symm]
    · obtain ⟨c, c', hpc, hne⟩ := hdis i
      exact ⟨binaryParityExtend c, binaryParityExtend c', hpart c c' hpc, by simpa using hne⟩
  convert hC'

/-- Unlabelled consequence (`lines 1940–1941`): for every `r ≥ 3`, the balanced NP1CCs of
Section V yield an ENP1CC whose punctured codes are of Type A (`none`) and Type C
(`some i`). -/
theorem exists_ENP1CC_typeA_typeC {r : ℕ} (hr : 3 ≤ r) :
    ∃ Cstar : Set (Option (Fin (2 ^ r)) → ZMod 2),
      IsENP1CC Cstar ∧
      IsTypeA (punctureCodeAt (none : Option (Fin (2 ^ r))) Cstar) ∧
      (∀ i : Fin (2 ^ r), IsTypeC (punctureCodeAt (some i) Cstar)) ∧
      (∀ k : Option (Fin (2 ^ r)), ¬ IsTypeB (punctureCodeAt k Cstar)) := by
  let P := balancedSeedFamily r hr
  have hP := isBalancedSeedFamily_balancedSeedFamily hr
  let C := seedWindowCode r P
  have hBal : IsBalancedNP1CC C := hP.2.2.2.2
  obtain ⟨hENP, hA', hC'⟩ := lem_PE_AC hBal.isTypeA fun i ↦ hBal.exists_disagreeing_partner i
  have hA : IsTypeA (punctureCodeAt (none : Option (Fin (2 ^ r))) (binaryParityExtension C)) := by
    convert hA'
  have hC : ∀ i : Fin (2 ^ r),
      IsTypeC (punctureCodeAt (some i) (binaryParityExtension C)) := fun i ↦ by
    convert hC' i
  refine ⟨binaryParityExtension C, hENP, hA, hC, fun k hB ↦ ?_⟩
  cases k with
  | none => exact hB.not_isTypeA hA
  | some i => exact (hC i).not_isTypeB hB

/-- **Converse of `\label{lem:PE_AC}` (`lines 1942–1944`)**: every ENP1CC `C*` whose punctured
codes are of Type A and Type C has a unique coordinate `jA` producing a Type A punctured code
(every other coordinate yields Type C), every coordinate of `punctureCodeAt jA C*` admits a
disagreeing partner pair, and `C*` permutes onto `binaryParityExtension (punctureCodeAt jA C*)`. -/
theorem lem_PE_AC_converse {ι : Type*} [Fintype ι] {Cstar : Set (ι → ZMod 2)}
    (h : IsENP1CC Cstar)
    (hA : ∃ jA : ι, let _ := Classical.decEq ι; IsTypeA (punctureCodeAt jA Cstar))
    (hAC : ∀ j : ι, let _ := Classical.decEq ι;
      IsTypeA (punctureCodeAt j Cstar) ∨ IsTypeC (punctureCodeAt j Cstar)) :
    ∃ jA : ι,
      (∀ j : ι, let _ := Classical.decEq ι;
        IsTypeA (punctureCodeAt j Cstar) ↔ j = jA) ∧
      (∀ j : ι, j ≠ jA → let _ := Classical.decEq ι;
        IsTypeC (punctureCodeAt j Cstar)) ∧
      ∃ σ : Option ({jA}ᶜ : Set ι) ≃ ι,
        σ none = jA ∧
        let _ := Classical.decEq ι
        IsTypeA (punctureCodeAt jA Cstar) ∧
        (∀ k : ({jA}ᶜ : Set ι),
          ∃ c c', IsPartner (punctureCodeAt jA Cstar) c c' ∧ c k ≠ c' k) ∧
        ((fun c ↦ c ∘ σ) '' Cstar) = binaryParityExtension (punctureCodeAt jA Cstar) := by
  let _ := Classical.decEq ι
  obtain ⟨jA, hjA⟩ := hA
  have huniq : ∀ j : ι, IsTypeA (punctureCodeAt j Cstar) ↔ j = jA := fun j ↦ by
    refine ⟨fun hj ↦ ?_, fun heq ↦ heq ▸ hjA⟩
    by_contra hne
    have hexC : ∃ jC : ι, ¬ IsTypeA (punctureCodeAt jC Cstar) := by
      by_contra hall; push Not at hall; exact (cor_no_Punct_AB h).1 hall
    obtain ⟨jC, hjCnA⟩ := hexC
    have hjC : IsTypeC (punctureCodeAt jC Cstar) := (hAC jC).resolve_left hjCnA
    have hjCA : jC ≠ jA := fun heq ↦ hjCnA (heq ▸ hjA)
    have hjCj : jC ≠ j := fun heq ↦ hjCnA (heq ▸ hj)
    obtain ⟨_, c₂, c₂', h2, hne_jC⟩ := (lem_punctABC h jC).2.2.mp hjC
    have hne_jA := (lem_punctABC h jA).1.mp hjA c₂ c₂' h2
    have hne_j := (lem_punctABC h j).1.mp hj c₂ c₂' h2
    have hsub : ({jA, j, jC} : Finset ι) ⊆ Finset.univ.filter (fun t : ι ↦ c₂ t ≠ c₂' t) :=
      fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have hc3 : ({jA, j, jC} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hjCj)]
      simp [Ne.symm hne, Ne.symm hjCA]
    have hle := Finset.card_le_card hsub
    change _ ≤ hammingDist c₂ c₂' at hle
    have := h2.2.2.2; omega
  have hC_other : ∀ j : ι, j ≠ jA → IsTypeC (punctureCodeAt j Cstar) := fun j hj ↦
    (hAC j).resolve_left fun hAj ↦ hj ((huniq j).mp hAj)
  refine ⟨jA, huniq, hC_other, optionComplEquiv jA, rfl, hjA, fun k ↦ ?_, ?_⟩
  · obtain ⟨_, c₂, c₂', h2, hnek⟩ := (lem_punctABC h k.1).2.2.mp (hC_other k.1 k.2)
    exact ⟨punctureWordAt jA c₂, punctureWordAt jA c₂',
      (isExtendedPartner_puncture_iff h.1 jA h2.1 h2.2.1).mp h2, hnek⟩
  · exact image_optionComplEquiv_eq_binaryParityExtension jA h.1

/-- **`\label{lem:cond_ABC}`**: Any ENP1CC having punctured codes of all three types A, B, and C
possesses a unique coordinate on which all partner pairs disagree and at least one coordinate on
which all partner pairs agree. -/
theorem lem_cond_ABC {ι : Type*} [Fintype ι] {Cstar : Set (ι → ZMod 2)}
    (h : IsENP1CC Cstar)
    (hA : ∃ jA : ι, let _ := Classical.decEq ι; IsTypeA (punctureCodeAt jA Cstar))
    (hB : ∃ jB : ι, let _ := Classical.decEq ι; IsTypeB (punctureCodeAt jB Cstar))
    (hC : ∃ jC : ι, let _ := Classical.decEq ι; IsTypeC (punctureCodeAt jC Cstar)) :
    (∃! jA : ι, ∀ c c', IsExtendedPartner Cstar c c' → c jA ≠ c' jA) ∧
    (∃ jB : ι, ∀ c c', IsExtendedPartner Cstar c c' → c jB = c' jB) := by
  let _ := Classical.decEq ι
  obtain ⟨jA, hjA⟩ := hA; obtain ⟨jB, hjB⟩ := hB; obtain ⟨jC, hjC⟩ := hC
  refine ⟨⟨jA, (lem_punctABC h jA).1.mp hjA, fun j hj ↦ ?_⟩, jB, (lem_punctABC h jB).2.1.mp hjB⟩
  by_contra hne
  obtain ⟨⟨c₁, c₁', h1, heq1⟩, ⟨c₂, c₂', h2, hne2⟩⟩ := (lem_punctABC h jC).2.2.mp hjC
  have hdis_jA := (lem_punctABC h jA).1.mp hjA c₂ c₂' h2
  have hdis_j := hj c₂ c₂' h2
  have hsub : ({jA, j} : Finset ι) ⊆ Finset.univ.filter (fun k : ι ↦ c₂ k ≠ c₂' k) :=
    fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdis_jA⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdis_j⟩
  have heq_s : ({jA, j} : Finset ι) = Finset.univ.filter (fun k : ι ↦ c₂ k ≠ c₂' k) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (Ne.symm hne)]; exact h2.2.2.2.le)
  have hjC_in : jC ∈ ({jA, j} : Finset ι) := by
    rw [heq_s]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hjC_in
  rcases hjC_in with rfl | rfl
  · exact absurd hjC hjA.not_isTypeC
  · exact (hj c₁ c₁' h1) heq1

/-- **`\label{lem:PE_ABC}`**: For every `r ≥ 3`, the Etzion–Vardy switching construction yields an
ENP1CC `C*` whose punctured codes comprise `1` Type A code (`none`), `2` Type C codes
(`some none`, `some (some i₀)`), and `2^r - 2` Type B codes (`some (some j)` for `j ≠ i₀`). -/
theorem lem_PE_ABC {r : ℕ} (hr : 3 ≤ r) :
    ∃ (Cstar : Set (Option (Option (Fin (2 ^ r - 1))) → ZMod 2))
      (i₀ : Fin (2 ^ r - 1)),
      IsENP1CC Cstar ∧
      IsTypeA (punctureCodeAt (none : Option (Option (Fin (2 ^ r - 1)))) Cstar) ∧
      IsTypeC (punctureCodeAt (some none) Cstar) ∧
      IsTypeC (punctureCodeAt (some (some i₀)) Cstar) ∧
      (∀ j : Fin (2 ^ r - 1), j ≠ i₀ → IsTypeB (punctureCodeAt (some (some j)) Cstar)) := by
  classical
  obtain ⟨P₁, P₂, i₀, h0₁, hP₁, h0₂, hP₂, _, hinter, hcard_diff, h12, _⟩ :=
    exists_two_zeroed_perfect_codes_diff_single_coord hr
  let κ := Option (Fin (2 ^ r - 1))
  let C₁ : Set (κ → ZMod 2) := binaryParityExtension P₁
  let C₂ : Set (κ → ZMod 2) := translateCode (Pi.single none 1) (binaryParityExtension P₂)
  let C : Set (κ → ZMod 2) := C₁ ∪ C₂
  let Cstar := binaryParityExtension C
  have hC₁ : IsExtendedZeroedPerfect C₁ := isExtendedZeroedPerfect_binaryParityExtension hP₁ h0₁
  have hC₂_base : IsExtendedZeroedPerfect (binaryParityExtension P₂) :=
    isExtendedZeroedPerfect_binaryParityExtension hP₂ h0₂
  have hodd : Odd (hammingNorm (Pi.single (none : κ) 1 : κ → ZMod 2)) := by
    rw [hnorm_single]; exact odd_one
  have hn_κ : Fintype.card κ = 2 ^ r := by
    have hp1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [Fintype.card_option, Fintype.card_fin]; omega
  obtain ⟨_, hTypeA⟩ := (thm_typeA_twoEx (by omega : 1 ≤ r) hn_κ C).mpr
    ⟨C₁, C₂, hC₁, ⟨binaryParityExtension P₂, hC₂_base, _, hodd, rfl⟩, rfl⟩
  have hENP : IsENP1CC Cstar := (isENP1CC_binaryParityExtension_iff C).mpr hTypeA.isNP1CC
  have hp_of_inter (c : Fin (2 ^ r - 1) → ZMod 2) (hc1 : c ∈ P₁) (hc2 : c ∈ P₂) :
      let x := binaryParityExtend c
      partner C x = x + Pi.single (none : κ) 1 := by
    intro x
    have hxC₁ : x ∈ C₁ := ⟨c, hc1, rfl⟩
    have hx'C₂ : x + Pi.single (none : κ) 1 ∈ C₂ := by
      rw [mem_translateCode, add_comm x, z2_cancel]; exact ⟨c, hc2, rfl⟩
    exact ((isPartner_iff_eq_partner hTypeA.isNP1CC (Or.inl hxC₁)).mp
      ⟨Or.inl hxC₁, Or.inr hx'C₂, fun h ↦ by
        have h0n := congrFun h none; simp only [Pi.add_apply, Pi.single_eq_same] at h0n
        generalize x none = u at h0n; exact (by decide : ∀ u : ZMod 2, u ≠ u + 1) u h0n,
        by rw [hdist_add, z2_cancel, hnorm_single]; decide⟩).symm
  have hp_of_sdiff (c : Fin (2 ^ r - 1) → ZMod 2) (hc : c ∈ P₁ \ P₂) :
      let x := binaryParityExtend c
      partner C x = x + Pi.single (some i₀) 1 := by
    intro x
    have hc₂ : c + Pi.single i₀ 1 ∈ P₂ := (h12 c hc).1
    have hxC₁ : x ∈ C₁ := ⟨c, hc.1, rfl⟩
    have hx'eq : x + Pi.single (some i₀) 1 =
        binaryParityExtend (c + Pi.single i₀ 1) + Pi.single (none : κ) 1 := by
      ext k; cases k with
      | none =>
        simp only [Pi.add_apply, Pi.single_eq_of_ne (by simp : (none : κ) ≠ some i₀),
          Pi.single_eq_same, binaryParityExtend_none, add_zero, Finset.sum_add_distrib,
          Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, x]
        generalize ∑ i, c i = s; revert s; decide
      | some j => simp [x, Pi.single_apply]
    have hx'C₂ : x + Pi.single (some i₀) 1 ∈ C₂ := by
      rw [hx'eq, mem_translateCode, add_comm _ (Pi.single none 1), z2_cancel]
      exact ⟨c + Pi.single i₀ 1, hc₂, rfl⟩
    exact ((isPartner_iff_eq_partner hTypeA.isNP1CC (Or.inl hxC₁)).mp
      ⟨Or.inl hxC₁, Or.inr hx'C₂, fun h ↦ by
        have h0s := congrFun h (some i₀); simp only [Pi.add_apply, Pi.single_eq_same] at h0s
        generalize x (some i₀) = u at h0s; exact (by decide : ∀ u : ZMod 2, u ≠ u + 1) u h0s,
        by rw [hdist_add, z2_cancel, hnorm_single]; decide⟩).symm
  have hpart_ext (x : κ → ZMod 2) (hx : x ∈ C) :
      IsExtendedPartner Cstar (binaryParityExtend x) (binaryParityExtend (partner C x)) := by
    have hpx := partner_spec hTypeA.isNP1CC hx
    refine ⟨⟨x, hx, rfl⟩, ⟨_, hpx.2.1, rfl⟩, fun h ↦ hpx.2.2.1 (binaryParityExtend_injective h), ?_⟩
    rw [hammingDist_binaryParityExtend, hTypeA.hammingDist_eq_one hpx]; simp
  obtain ⟨c_int, hc_int1, hc_int2⟩ := hinter
  have hsdiff_ne : (P₁ \ P₂).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hcard_diff
    rw [Nat.card_coe_set_eq, Set.ncard_empty] at hcard_diff
    exact (pow_pos (by decide : 0 < 2) _).ne hcard_diff
  obtain ⟨c_sd, hc_sd⟩ := hsdiff_ne
  refine ⟨Cstar, i₀, hENP, ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · rw [punctureCodeAt_none_bpe, isTypeA_equiv]; exact hTypeA
  · have hC1' : let _ := Classical.decEq (Option κ)
        IsTypeC (punctureCodeAt (some none) Cstar) := by
      refine (lem_punctABC hENP (some none)).2.2.mpr ⟨⟨binaryParityExtend (binaryParityExtend c_sd),
          binaryParityExtend (partner C (binaryParityExtend c_sd)),
          hpart_ext _ (Or.inl ⟨c_sd, hc_sd.1, rfl⟩), ?_⟩,
        ⟨binaryParityExtend (binaryParityExtend c_int),
          binaryParityExtend (partner C (binaryParityExtend c_int)),
          hpart_ext _ (Or.inl ⟨c_int, hc_int1, rfl⟩), ?_⟩⟩
      · simp [hp_of_sdiff c_sd hc_sd]
      · simp only [binaryParityExtend_some, hp_of_inter c_int hc_int1 hc_int2, Pi.add_apply,
          Pi.single_eq_same]
        generalize binaryParityExtend c_int none = s; revert s; decide
    convert hC1'
  · have hC2' : let _ := Classical.decEq (Option κ)
        IsTypeC (punctureCodeAt (some (some i₀)) Cstar) := by
      refine (lem_punctABC hENP (some (some i₀))).2.2.mpr
        ⟨⟨binaryParityExtend (binaryParityExtend c_int),
          binaryParityExtend (partner C (binaryParityExtend c_int)),
          hpart_ext _ (Or.inl ⟨c_int, hc_int1, rfl⟩), ?_⟩,
        ⟨binaryParityExtend (binaryParityExtend c_sd),
          binaryParityExtend (partner C (binaryParityExtend c_sd)),
          hpart_ext _ (Or.inl ⟨c_sd, hc_sd.1, rfl⟩), ?_⟩⟩
      · simp [hp_of_inter c_int hc_int1 hc_int2]
      · simp only [binaryParityExtend_some, hp_of_sdiff c_sd hc_sd, Pi.add_apply, Pi.single_eq_same]
        generalize c_sd i₀ = s; revert s; decide
    convert hC2'
  · have hBj' : let _ := Classical.decEq (Option κ)
        IsTypeB (punctureCodeAt (some (some j)) Cstar) := by
      refine (lem_punctABC hENP (some (some j))).2.1.mpr ?_
      rintro _ _ ⟨⟨x, hxC, rfl⟩, ⟨y, hyC, rfl⟩, hne, hd2⟩
      have hpxy : IsPartner C x y := ⟨hxC, hyC, fun h ↦ hne (h ▸ rfl),
        (hammingDist_le_hammingDist_binaryParityExtend x y).trans hd2.le⟩
      have hy_eq : y = partner C x := (isPartner_iff_eq_partner hTypeA.isNP1CC hxC).mp hpxy
      subst hy_eq
      have step (z : κ → ZMod 2) (hz1 : z ∈ C₁) : z (some j) = partner C z (some j) := by
        obtain ⟨c, hc₁, rfl⟩ := hz1
        by_cases hc₂ : c ∈ P₂
        · rw [hp_of_inter c hc₁ hc₂]; simp
        · rw [hp_of_sdiff c ⟨hc₁, hc₂⟩]; simp [hj.symm]
      simp only [binaryParityExtend_some]
      rcases hxC with hx1 | hx2
      · exact step x hx1
      · have hp1 : partner C x ∈ C₁ := by
          have hdp := hTypeA.hammingDist_eq_one (partner_spec hTypeA.isNP1CC (Or.inr hx2))
          have hodd_x : Odd (hammingNorm x) :=
            odd_hammingNorm_of_mem_isOddTranslateOf (fun _ hc ↦ hC₂_base.even_hammingNorm hc)
              ⟨_, hodd, rfl⟩ hx2
          have hev_p : Even (hammingNorm (partner C x)) := by_contra fun hn_p ↦ by
            have := (even_hdist x (partner C x)).mpr
              (iff_of_false (Nat.not_even_iff_odd.mpr hodd_x) hn_p)
            rw [hdp] at this; exact Nat.not_even_one this
          exact (partner_mem hTypeA.isNP1CC (Or.inr hx2)).resolve_right fun h ↦
            (Nat.not_even_iff_odd.mpr (odd_hammingNorm_of_mem_isOddTranslateOf
              (fun _ hc ↦ hC₂_base.even_hammingNorm hc) ⟨_, hodd, rfl⟩ h)) hev_p
        have hsym := step (partner C x) hp1
        rw [partner_partner hTypeA.isNP1CC (Or.inr hx2)] at hsym
        exact hsym.symm
    convert hBj'

end PuncturedTypeFamiliesAndErratum

end Papers.arxiv_2405_00258
