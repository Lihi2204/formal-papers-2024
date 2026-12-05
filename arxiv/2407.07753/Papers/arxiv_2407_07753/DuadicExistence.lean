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
public import Papers.arxiv_2407_07753.QuantumCSS

import PaperLib.InformationTheory.Coding.CyclicEvaluation

/-!
# Existence of Binary Duadic Codes and Quantum CSS Duadic Codes

This module formalizes Section 3 (`\label{S:Existence}`) of Dastbasteh et al., *Quantum CSS
Duadic and Triadic Codes: New Insights and Properties* (`arXiv:2407.07753v1`), establishing:

1. **Optimality among dual-containing binary cyclic codes (Proposition 1, `\label{E:Optimally}`)**:
   every proper Euclidean dual-containing binary cyclic code $C$ of odd length $n$ traps an
   even-like/odd-like duadic pair $C^\perp \subseteq D_1 \subseteq C_1 = D_1^\perp \subseteq C$
   associated to a $\mu_{-1}$-splitting (`exists_duadic_between_dual_and_self`), whereas for $n = 3$
   and $C = \mathbb{F}_2^3$ no $\mu_{-1}$-splitting exists (`not_exists_negOne_twoSplitting_three`).
2. **Cyclotomic cosets invariant under a multiplier $\mu_b$ (Lemmas 1 and 2, `\label{L:1}`,
   `\label{L:2}`)**: characterization of when $Z(bs) = Z(s)$ for all $s \in \mathbb{Z}/n\mathbb{Z}$
   (`forall_cyclotomicCoset_mul_eq_iff`) and for individual $s \in \mathbb{Z}/n\mathbb{Z}$
   (`cyclotomicCoset_mul_eq_iff`).
3. **The fixed-coset set $\mathrm{Fix}_b(n)$ and existence theorem (`fixSet`, Theorem 3.1)**:
   characterization of dual-containing binary duadic codes of
   odd length $n$ via $\mathrm{Fix}_{-1}(n) \subsetneq \mathbb{Z}/n\mathbb{Z}$, uniqueness of the
   fixed part $X = \mathrm{Fix}_b(n)$, and negation invariance $-\mathrm{Fix}_b(n) =
   \mathrm{Fix}_b(n)$.
4. **Quantum CSS duadic codes (Theorem 3.2) and BCH bound**: every
   $2$-splitting $(\mathrm{Fix}_b(n), S_1, S_2)$ yields an
   $[\![n, |\mathrm{Fix}_b(n)|, d \ge \sqrt{d(C)}]\!]_2$ quantum stabilizer code (`D₁ ≤ C₁`),
   together with the BCH lower bound from consecutive elements outside $\mathrm{Fix}_b(n)$ and the
   explicit $[\![21, 3, d \ge \sqrt{7}]\!]_2$ witness with $\mathrm{Fix}_{20}(21) = \{0, 7, 14\}$
   and $d(C) = 7$.

All results are proved under standard Lean axioms.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2407_07753

/-! ### 1. Optimality of dual-containing duadic codes (Proposition 1, `\label{E:Optimally}`) -/

/-- Boundary check for Proposition 1 (`\label{E:Optimally}`): for `n = 3`, the full space
`⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3)` is a dual-containing binary cyclic code, yet there is no
$2$-splitting of `ZMod 3` given by `μ_{-1}` (as `Z(0) = {0}` and `Z(1) = {1, 2}` are both fixed
by `-1`). -/
theorem not_exists_negOne_twoSplitting_three :
    TauCeti.IsCyclicCode (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3)) ∧
    Submodule.euclideanDual (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 3)) ≤ ⊤ ∧
    ¬ ∃ T : TwoSplitting 3, (T.b : ZMod 3) = -1 := by
  refine ⟨?_, le_top, ?_⟩
  · obtain ⟨E, _, _, _, α, hα⟩ := exists_primitiveRoot_zmod_two (by decide : Odd 3)
    rw [← cyclicCodeOfDefiningSet_empty α]
    exact isCyclicCode_cyclicCodeOfDefiningSet (by decide : Odd 3) hα (isTwoCosetUnion_empty 3)
  · rintro ⟨T, hb⟩
    obtain ⟨s, hs⟩ := T.nonempty_S₁
    have hmem_coset : (-1 : ZMod 3) * s ∈ ZMod.cyclotomicCoset 3 2 s := by
      rw [ZMod.cyclotomicCoset_def]
      fin_cases s <;> decide
    have hmem_S₁ : (-1 : ZMod 3) * s ∈ T.S₁ :=
      (isTwoCosetUnion_def 3 T.S₁).mp T.isTwoCosetUnion_S₁ s hs hmem_coset
    have hmem_S₂ : (-1 : ZMod 3) * s ∈ T.S₂ := by
      rw [← T.image_S₁, ← hb]
      exact Finset.mem_image_of_mem _ hs
    exact Finset.disjoint_left.mp T.disjoint_S₁_S₂ hmem_S₁ hmem_S₂

private noncomputable def cosetMinVal (n : ℕ) [NeZero n] (s : ZMod n) : ℕ :=
  ((ZMod.cyclotomicCoset n 2 s).image ZMod.val).min'
    ((ZMod.cyclotomicCoset_nonempty n 2 s).image ZMod.val)

private lemma cosetMinVal_mem_image (n : ℕ) [NeZero n] (s : ZMod n) :
    cosetMinVal n s ∈ (ZMod.cyclotomicCoset n 2 s).image ZMod.val :=
  Finset.min'_mem _ _

private lemma cosetMinVal_congr {n : ℕ} [NeZero n] {s t : ZMod n}
    (hst : ZMod.cyclotomicCoset n 2 s = ZMod.cyclotomicCoset n 2 t) :
    cosetMinVal n s = cosetMinVal n t := by
  simp only [cosetMinVal, hst]

private lemma cosetMinVal_neg_ne {n : ℕ} [NeZero n] (hn : Odd n) {s : ZMod n}
    (hne : ZMod.cyclotomicCoset n 2 (-s) ≠ ZMod.cyclotomicCoset n 2 s) :
    cosetMinVal n (-s) ≠ cosetMinVal n s := by
  have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have hdisj : Disjoint (ZMod.cyclotomicCoset n 2 (-s)) (ZMod.cyclotomicCoset n 2 s) := by
    rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop2 (-s) s with heq | hdisj
    · exact absurd heq hne
    · exact hdisj
  intro heq
  have hm₁ := cosetMinVal_mem_image n (-s)
  rw [heq] at hm₁
  rcases Finset.mem_image.mp hm₁ with ⟨x, hx₁, hval₁⟩
  rcases Finset.mem_image.mp (cosetMinVal_mem_image n s) with ⟨y, hy₂, hval₂⟩
  have hxy : x = y := ZMod.val_injective n (hval₁.trans hval₂.symm)
  exact Finset.disjoint_left.mp hdisj hx₁ (hxy ▸ hy₂)

private lemma natCast_sub_one_eq_neg_one {n : ℕ} [NeZero n] : ((n - 1 : ℕ) : ZMod n) = -1 := by
  have h1le : 1 ≤ n := NeZero.one_le
  have h0 : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
    norm_cast; rw [Nat.sub_add_cancel h1le]; exact ZMod.natCast_self n
  exact eq_neg_of_add_eq_zero_left h0

private lemma coprime_self_sub_one {n : ℕ} (h1le : 1 ≤ n) : Nat.Coprime n (n - 1) := by
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel h1le).symm
  conv_lhs => rw [hn_eq]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (n - 1))

private lemma exists_negOne_twoSplitting_of_nonempty {n : ℕ} [NeZero n] (hn : Odd n)
    {A : Finset (ZMod n)} (hA : IsTwoCosetUnion n A) (hAne : A.Nonempty)
    (hdisjA : Disjoint A (A.image (-·))) :
    ∃ T : TwoSplitting n, (T.b : ZMod n) = -1 ∧ A ⊆ T.S₁ := by
  have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have hb_cast : ((n - 1 : ℕ) : ZMod n) = -1 := natCast_sub_one_eq_neg_one
  have hcop_b : Nat.Coprime n (n - 1) := coprime_self_sub_one hn.pos
  let X : Finset (ZMod n) := Finset.univ.filter fun s : ZMod n ↦
    ZMod.cyclotomicCoset n 2 (-s) = ZMod.cyclotomicCoset n 2 s
  have hX_mem : ∀ s : ZMod n,
      s ∈ X ↔ ZMod.cyclotomicCoset n 2 (-s) = ZMod.cyclotomicCoset n 2 s :=
    fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hX_union : IsTwoCosetUnion n X := by
    rw [isTwoCosetUnion_def]
    intro s hs x hx
    rw [hX_mem] at hs ⊢
    have hcx : ZMod.cyclotomicCoset n 2 x = ZMod.cyclotomicCoset n 2 s :=
      ZMod.cyclotomicCoset_eq_of_mem hcop2 hx
    have hnegx : -x ∈ ZMod.cyclotomicCoset n 2 (-s) := by
      rw [ZMod.cyclotomicCoset_neg]; exact Finset.mem_image_of_mem _ hx
    rw [ZMod.cyclotomicCoset_eq_of_mem hcop2 hnegx, hs, hcx]
  have hX_neg : X.image (-·) = X := by
    ext x; simp only [Finset.mem_image, hX_mem]
    refine ⟨?_, fun hx ↦ ⟨-x, by rwa [neg_neg, eq_comm], neg_neg x⟩⟩
    rintro ⟨y, hy, rfl⟩; rw [neg_neg, ← hy]
  have hX_disj_A : Disjoint X A := by
    rw [Finset.disjoint_left]; intro s hsX hsA
    have hnegs : -s ∈ A := by
      apply (isTwoCosetUnion_def n A).mp hA s hsA
      rw [← (hX_mem s).mp hsX]
      exact ZMod.self_mem_cyclotomicCoset n 2 (-s)
    exact Finset.disjoint_left.mp hdisjA hnegs (Finset.mem_image_of_mem _ hsA)
  have hX_disj_negA : Disjoint X (A.image (-·)) := by
    rw [Finset.disjoint_left]; intro x hxX hxA
    rcases Finset.mem_image.mp hxA with ⟨s, hsA, rfl⟩
    have hsX : s ∈ X := by
      rw [← hX_neg] at hxX
      rcases Finset.mem_image.mp hxX with ⟨y, hyX, hy⟩
      exact neg_injective hy ▸ hyX
    exact Finset.disjoint_left.mp hX_disj_A hsX hsA
  let R : Finset (ZMod n) := (Finset.univ \ X) \ (A ∪ A.image (-·))
  have hR_mem : ∀ s : ZMod n, s ∈ R ↔ s ∉ X ∧ s ∉ A ∧ s ∉ A.image (-·) :=
    fun s ↦ by simp [R, not_or]
  have hR_union : IsTwoCosetUnion n R :=
    ((isTwoCosetUnion_univ n).sdiff hn hX_union).sdiff hn (hA.union (hA.neg hn))
  have hR_neg : ∀ s : ZMod n, s ∈ R ↔ -s ∈ R := by
    have haux : ∀ s : ZMod n, s ∈ R → -s ∈ R := by
      intro s hs
      rw [hR_mem] at hs ⊢
      refine ⟨fun hnegX ↦ hs.1 ?_,
        fun hnegA ↦ hs.2.2 (Finset.mem_image.mpr ⟨-s, hnegA, neg_neg s⟩), ?_⟩
      · rw [← hX_neg] at hnegX
        rcases Finset.mem_image.mp hnegX with ⟨y, hyX, hy⟩
        exact neg_injective hy ▸ hyX
      · intro hneg2A
        rcases Finset.mem_image.mp hneg2A with ⟨a, haA, ha⟩
        exact hs.2.1 (neg_injective ha ▸ haA)
    exact fun s ↦ ⟨haux s, fun h ↦ neg_neg s ▸ haux (-s) h⟩
  let R₁ : Finset (ZMod n) := R.filter fun s ↦ cosetMinVal n s < cosetMinVal n (-s)
  have hR₁_mem : ∀ s : ZMod n, s ∈ R₁ ↔ s ∈ R ∧ cosetMinVal n s < cosetMinVal n (-s) :=
    fun s ↦ by simp [R₁]
  have hR₁_union : IsTwoCosetUnion n R₁ := by
    rw [isTwoCosetUnion_def]
    intro s hs x hx
    rw [hR₁_mem] at hs ⊢
    refine ⟨(isTwoCosetUnion_def n R).mp hR_union s hs.1 hx, ?_⟩
    have hcx : ZMod.cyclotomicCoset n 2 x = ZMod.cyclotomicCoset n 2 s :=
      ZMod.cyclotomicCoset_eq_of_mem hcop2 hx
    have hnegx : -x ∈ ZMod.cyclotomicCoset n 2 (-s) := by
      rw [ZMod.cyclotomicCoset_neg]; exact Finset.mem_image_of_mem _ hx
    have hcnegx : ZMod.cyclotomicCoset n 2 (-x) = ZMod.cyclotomicCoset n 2 (-s) :=
      ZMod.cyclotomicCoset_eq_of_mem hcop2 hnegx
    rw [cosetMinVal_congr hcx, cosetMinVal_congr hcnegx]
    exact hs.2
  let S₁ : Finset (ZMod n) := A ∪ R₁
  let S₂ : Finset (ZMod n) := S₁.image (-·)
  have himg_b : ∀ B : Finset (ZMod n),
      B.image (((n - 1 : ℕ) : ZMod n) * ·) = B.image (-·) := by
    intro B; ext x; simp [hb_cast]
  refine ⟨{
    X := X
    S₁ := S₁
    S₂ := S₂
    b := n - 1
    isTwoCosetUnion_X := hX_union
    isTwoCosetUnion_S₁ := hA.union hR₁_union
    isTwoCosetUnion_S₂ := (hA.union hR₁_union).neg hn
    union_eq_univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hxX : x ∈ X
      · exact Or.inl (Or.inl hxX)
      · by_cases hxA : x ∈ A
        · exact Or.inl (Or.inr (Finset.mem_union_left _ hxA))
        · by_cases hxnegA : x ∈ A.image (-·)
          · rcases Finset.mem_image.mp hxnegA with ⟨a, haA, rfl⟩
            exact Or.inr (Finset.mem_image.mpr
              ⟨a, Finset.mem_union_left _ haA, rfl⟩)
          · have hxR : x ∈ R := (hR_mem x).mpr ⟨hxX, hxA, hxnegA⟩
            have hne_cos : ZMod.cyclotomicCoset n 2 (-x) ≠ ZMod.cyclotomicCoset n 2 x :=
              (hX_mem x).not.mp hxX
            rcases lt_or_gt_of_ne (cosetMinVal_neg_ne hn hne_cos) with hlt | hgt
            · refine Or.inr (Finset.mem_image.mpr ⟨-x, Finset.mem_union_right _ ?_, neg_neg x⟩)
              rw [hR₁_mem, neg_neg]; exact ⟨(hR_neg x).mp hxR, hlt⟩
            · refine Or.inl (Or.inr (Finset.mem_union_right _ ?_))
              rw [hR₁_mem]; exact ⟨hxR, hgt⟩
    nonempty_X := ⟨0, (hX_mem 0).mpr (by simp)⟩
    nonempty_S₁ := hAne.mono Finset.subset_union_left
    nonempty_S₂ := (hAne.mono Finset.subset_union_left).image _
    disjoint_X_S₁ := by
      refine Finset.disjoint_union_right.mpr ⟨hX_disj_A, ?_⟩
      rw [Finset.disjoint_left]; intro x hxX hxR₁
      exact ((hR_mem x).mp ((hR₁_mem x).mp hxR₁).1).1 hxX
    disjoint_X_S₂ := by
      rw [Finset.disjoint_left]; intro x hxX hxS₂
      rcases Finset.mem_image.mp hxS₂ with ⟨y, hyS₁, rfl⟩
      have hyX : y ∈ X := by
        rw [← hX_neg] at hxX
        rcases Finset.mem_image.mp hxX with ⟨z, hzX, hz⟩
        exact neg_injective hz ▸ hzX
      rcases Finset.mem_union.mp hyS₁ with hyA | hyR₁
      · exact Finset.disjoint_left.mp hX_disj_A hyX hyA
      · exact ((hR_mem y).mp ((hR₁_mem y).mp hyR₁).1).1 hyX
    disjoint_S₁_S₂ := by
      rw [Finset.disjoint_left]; intro x hxS₁ hxS₂
      rcases Finset.mem_image.mp hxS₂ with ⟨y, hyS₁, rfl⟩
      rcases Finset.mem_union.mp hxS₁ with hxA | hxR₁ <;>
        rcases Finset.mem_union.mp hyS₁ with hyA | hyR₁
      · exact Finset.disjoint_left.mp hdisjA hxA (Finset.mem_image_of_mem _ hyA)
      · exact ((hR_mem (-y)).mp ((hR_neg y).mp ((hR₁_mem y).mp hyR₁).1)).2.1 hxA
      · exact ((hR_mem (-y)).mp ((hR₁_mem (-y)).mp hxR₁).1).2.2
          (Finset.mem_image_of_mem _ hyA)
      · have h1 := ((hR₁_mem (-y)).mp hxR₁).2
        have h2 := ((hR₁_mem y).mp hyR₁).2
        rw [neg_neg] at h1; omega
    coprime_b := hcop_b
    image_S₁ := himg_b S₁
    image_S₂ := by
      rw [himg_b]; ext x; simp only [S₂, Finset.mem_image]
      exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
        fun hx ↦ ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩⟩
    image_coset_X := fun s hs ↦ by
      rw [himg_b, ← ZMod.cyclotomicCoset_neg, (hX_mem s).mp hs]
  }, hb_cast, Finset.subset_union_left⟩

/-- **Proposition 1 (`\label{E:Optimally}`)**: for odd `n` and any proper Euclidean dual-containing
binary cyclic code `C = cyclicCodeOfDefiningSet α A`, there exists a $2$-splitting `T` of `ZMod n`
given by `μ_{-1}` with `A ⊆ T.S₁` such that `D₁ = evenLikeDuadicCode₁ T α` and
`C₁ = oddLikeDuadicCode₁ T α` satisfy `C⊥ ≤ D₁ ≤ C₁ = D₁⊥ ≤ C`. -/
theorem exists_duadic_between_dual_and_self {n : ℕ} [NeZero n] (hn : Odd n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {A : Finset (ZMod n)} (hA : IsTwoCosetUnion n A)
    (hdual : Submodule.euclideanDual (cyclicCodeOfDefiningSet α A) ≤ cyclicCodeOfDefiningSet α A)
    (hne : cyclicCodeOfDefiningSet α A ≠ ⊤) :
    ∃ T : TwoSplitting n,
      (T.b : ZMod n) = -1 ∧
      A ⊆ T.S₁ ∧
      Submodule.euclideanDual (cyclicCodeOfDefiningSet α A) ≤ evenLikeDuadicCode₁ T α ∧
      evenLikeDuadicCode₁ T α ≤ oddLikeDuadicCode₁ T α ∧
      oddLikeDuadicCode₁ T α = Submodule.euclideanDual (evenLikeDuadicCode₁ T α) ∧
      oddLikeDuadicCode₁ T α ≤ cyclicCodeOfDefiningSet α A := by
  have hdisjA : Disjoint A (A.image (-·)) :=
    (dual_le_cyclicCodeOfDefiningSet_iff hn hα hA).mp hdual
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hne (cyclicCodeOfDefiningSet_empty α)
  obtain ⟨T, hb, hAS₁⟩ := exists_negOne_twoSplitting_of_nonempty hn hA hAne hdisjA
  have hC₁_le : oddLikeDuadicCode₁ T α ≤ cyclicCodeOfDefiningSet α A := by
    rw [oddLikeDuadicCode₁_def]
    exact cyclicCodeOfDefiningSet_anti α hAS₁
  have hD₁_le : evenLikeDuadicCode₁ T α ≤ oddLikeDuadicCode₁ T α := by
    rw [evenLikeDuadicCode₁_def, oddLikeDuadicCode₁_def]
    exact cyclicCodeOfDefiningSet_anti α Finset.subset_union_left
  have hS₁_neg : T.S₁.image (-·) = T.S₂ := by
    rw [← T.image_S₁]; ext x; simp [hb]
  have hC₁_eq_dual :
      oddLikeDuadicCode₁ T α = Submodule.euclideanDual (evenLikeDuadicCode₁ T α) :=
    ((neg_S₁_eq_S₂_iff_euclideanDual_eq hn T hα).mp hS₁_neg).1.symm
  have hdual_le_D₁ :
      Submodule.euclideanDual (cyclicCodeOfDefiningSet α A) ≤ evenLikeDuadicCode₁ T α := by
    have h1 := Submodule.euclideanDual_antitone hC₁_le
    rw [hC₁_eq_dual, Submodule.euclideanDual_euclideanDual] at h1
    exact h1
  exact ⟨T, hb, hAS₁, hdual_le_D₁, hD₁_le, hC₁_eq_dual, hC₁_le⟩

/-! ### 2. Fixed cyclotomic cosets under multipliers (Lemmas 1 and 2, `\label{L:1}`, `\label{L:2}`)
-/

private lemma orderOf_two_zmod_pos {n : ℕ} (hn : Odd n) : 0 < orderOf (2 : ZMod n) := by
  have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have h2 : ((2 : ℕ) : ZMod n) = (2 : ZMod n) := by norm_num
  rw [← h2, ← ZMod.coe_unitOfCoprime 2 hcop2, orderOf_units]
  exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime 2 hcop2)).orderOf_pos

/-- **Lemma 1 (`\label{L:1}`)**: for odd `n` and `Nat.Coprime n b`, a multiplier `μ_b` fixes every
$2$-cyclotomic coset modulo `n` if and only if `n ∣ 2 ^ r - b` for some
`1 ≤ r ≤ orderOf (2 : ZMod n)`. -/
theorem forall_cyclotomicCoset_mul_eq_iff {n b : ℕ} (hn : Odd n) (hnb : Nat.Coprime n b) :
    (∀ s : ZMod n, ZMod.cyclotomicCoset n 2 ((b : ZMod n) * s) = ZMod.cyclotomicCoset n 2 s) ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ orderOf (2 : ZMod n) ∧ (n : ℤ) ∣ ((2 : ℤ) ^ r - (b : ℤ)) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have h2 : ((2 : ℕ) : ZMod n) = (2 : ZMod n) := by norm_num
  have hord_pos : 0 < orderOf (2 : ZMod n) := orderOf_two_zmod_pos hn
  have hb_unit : IsUnit (b : ZMod n) := (ZMod.isUnit_iff_coprime b n).mpr hnb.symm
  refine ⟨fun hall ↦ ?_, ?_⟩
  · have h1 := hall 1
    rw [mul_one] at h1
    have hb_mem : (b : ZMod n) ∈ ZMod.cyclotomicCoset n 2 1 := by
      rw [← h1]; exact ZMod.self_mem_cyclotomicCoset n 2 (b : ZMod n)
    rw [ZMod.cyclotomicCoset_eq_image_range_orderOf hcop2 1, Finset.mem_image] at hb_mem
    obtain ⟨k, hk_lt, hk_eq⟩ := hb_mem
    rw [Finset.mem_range, h2] at hk_lt
    rw [one_mul, h2] at hk_eq
    let r : ℕ := if k = 0 then orderOf (2 : ZMod n) else k
    have hr1 : 1 ≤ r := by
      dsimp only [r]; split_ifs with hk0
      · exact hord_pos
      · omega
    have hr2 : r ≤ orderOf (2 : ZMod n) := by
      dsimp only [r]; split_ifs with hk0
      · exact le_rfl
      · omega
    have hr_pow : (2 : ZMod n) ^ r = (b : ZMod n) := by
      dsimp only [r]; split_ifs with hk0
      · subst hk0; rw [pow_orderOf_eq_one, ← hk_eq, pow_zero]
      · exact hk_eq
    refine ⟨r, hr1, hr2, (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp ?_⟩
    push_cast
    exact sub_eq_zero.mpr hr_pow
  · rintro ⟨r, _, _, hdvd⟩ s
    have hcast0 : (((2 : ℤ) ^ r - (b : ℤ) : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hdvd
    push_cast at hcast0
    have hbr : (b : ZMod n) = (2 : ZMod n) ^ r := (sub_eq_zero.mp hcast0).symm
    have hbu_mul : (b : ZMod n) * s = s * ((2 : ℕ) : ZMod n) ^ r := by
      rw [hbr, h2]; ring
    exact ZMod.cyclotomicCoset_eq_of_mem hcop2
      (ZMod.mem_cyclotomicCoset.mpr ⟨r, hb_unit.mul_right_injective.eq_iff.mp (by rw [hbu_mul])⟩)

/-- **Lemma 2 (`\label{L:2}`)**: for odd `n`, `Nat.Coprime n b`, and `s : ZMod n`, we have
`Z(b * s) = Z(s)` if and only if `(n / Nat.gcd n (2 ^ r - b)) ∣ s.val` for some
`1 ≤ r ≤ orderOf (2 : ZMod n)`. -/
theorem cyclotomicCoset_mul_eq_iff {n b : ℕ} (hn : Odd n) (hnb : Nat.Coprime n b) (s : ZMod n) :
    ZMod.cyclotomicCoset n 2 ((b : ZMod n) * s) = ZMod.cyclotomicCoset n 2 s ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ orderOf (2 : ZMod n) ∧
        (n / Nat.gcd n ((2 : ℤ) ^ r - (b : ℤ)).natAbs) ∣ s.val := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  have h2 : ((2 : ℕ) : ZMod n) = (2 : ZMod n) := by norm_num
  have hord_pos : 0 < orderOf (2 : ZMod n) := orderOf_two_zmod_pos hn
  have hb_unit : IsUnit (b : ZMod n) := (ZMod.isUnit_iff_coprime b n).mpr hnb.symm
  have hdvd_eq : ∀ r : ℕ,
      (2 : ZMod n) ^ r * s = (b : ZMod n) * s ↔
        (n / Nat.gcd n ((2 : ℤ) ^ r - (b : ℤ)).natAbs) ∣ s.val := by
    intro r
    let a : ℤ := (2 : ℤ) ^ r - (b : ℤ)
    let d : ℕ := Nat.gcd n a.natAbs
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hn.pos
    have hcast_eq : (((a * (s.val : ℤ)) : ℤ) : ZMod n) =
        (2 : ZMod n) ^ r * s - (b : ZMod n) * s := by
      dsimp only [a]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [← sub_eq_zero, ← hcast_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd_left,
      Int.natAbs_mul, Int.natAbs_natCast]
    have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n a.natAbs)).symm
    have ha_eq : a.natAbs = d * (a.natAbs / d) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right n a.natAbs)).symm
    have hcop_div : Nat.Coprime (n / d) (a.natAbs / d) :=
      Nat.coprime_div_gcd_div_gcd hd_pos
    calc n ∣ a.natAbs * s.val
      _ ↔ d * (n / d) ∣ (d * (a.natAbs / d)) * s.val := by
          nth_rw 1 [hn_eq]
          conv_lhs => rw [ha_eq]
      _ ↔ d * (n / d) ∣ d * ((a.natAbs / d) * s.val) := by rw [mul_assoc]
      _ ↔ (n / d) ∣ (a.natAbs / d) * s.val := Nat.mul_dvd_mul_iff_left hd_pos
      _ ↔ (n / d) ∣ s.val :=
          ⟨fun h ↦ hcop_div.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h _⟩
  rw [ZMod.cyclotomicCoset_eq_iff_mem hcop2,
    ZMod.cyclotomicCoset_eq_image_range_orderOf hcop2 s, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk_lt, hk_eq⟩
    rw [Finset.mem_range, h2] at hk_lt
    rw [h2] at hk_eq
    let r : ℕ := if k = 0 then orderOf (2 : ZMod n) else k
    have hr1 : 1 ≤ r := by
      dsimp only [r]; split_ifs with hk0
      · exact hord_pos
      · omega
    have hr2 : r ≤ orderOf (2 : ZMod n) := by
      dsimp only [r]; split_ifs with hk0
      · exact le_rfl
      · omega
    have hr_eq : (2 : ZMod n) ^ r * s = (b : ZMod n) * s := by
      dsimp only [r]; split_ifs with hk0
      · subst hk0; rw [pow_orderOf_eq_one, one_mul, ← hk_eq, pow_zero, mul_one]
      · rw [mul_comm, hk_eq]
    exact ⟨r, hr1, hr2, (hdvd_eq r).mp hr_eq⟩
  · rintro ⟨r, hr1, hr2, hdvd⟩
    have hr_eq : (2 : ZMod n) ^ r * s = (b : ZMod n) * s := (hdvd_eq r).mpr hdvd
    by_cases hr_top : r = orderOf (2 : ZMod n)
    · refine ⟨0, Finset.mem_range.mpr (h2.symm ▸ hord_pos), ?_⟩
      have h1 : (2 : ZMod n) ^ orderOf (2 : ZMod n) * s = (b : ZMod n) * s := hr_top ▸ hr_eq
      rw [h2, pow_zero, mul_one]
      conv_lhs => rw [← one_mul s, ← pow_orderOf_eq_one (2 : ZMod n)]
      exact hb_unit.mul_right_injective.eq_iff.mp (by rw [h1])
    · refine ⟨r, Finset.mem_range.mpr (by rw [h2]; omega), ?_⟩
      rw [h2, mul_comm, hr_eq]

/-! ### 3. The fixed-coset set `\mathrm{Fix}_b(n)` and existence criterion (Theorem 3.1) -/

/-- The fixed-coset set `\mathrm{Fix}_b(n)` (`\label{E:fix}`): all elements `s : ZMod n` such that
`(n / Nat.gcd n (2 ^ r - b)) ∣ s.val` for some `1 ≤ r ≤ orderOf (2 : ZMod n)`. -/
noncomputable def fixSet (b n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun s : ZMod n ↦
    ∃ r ∈ Finset.Icc 1 (orderOf (2 : ZMod n)),
      (n / Nat.gcd n ((2 : ℤ) ^ r - (b : ℤ)).natAbs) ∣ s.val

/-- Membership characterization for `fixSet b n`. -/
@[simp]
theorem mem_fixSet_iff {b n : ℕ} [NeZero n] {s : ZMod n} :
    s ∈ fixSet b n ↔
      ∃ r ∈ Finset.Icc 1 (orderOf (2 : ZMod n)),
        (n / Nat.gcd n ((2 : ℤ) ^ r - (b : ℤ)).natAbs) ∣ s.val := by
  simp [fixSet]

/-- For odd `n` and `Nat.Coprime n b`, `s ∈ fixSet b n` if and only if
`ZMod.cyclotomicCoset n 2 ((b : ZMod n) * s) = ZMod.cyclotomicCoset n 2 s`. -/
theorem mem_fixSet_iff_cyclotomicCoset_eq {b n : ℕ} [NeZero n] (hn : Odd n)
    (hnb : Nat.Coprime n b) (s : ZMod n) :
    s ∈ fixSet b n ↔
      ZMod.cyclotomicCoset n 2 ((b : ZMod n) * s) = ZMod.cyclotomicCoset n 2 s := by
  rw [mem_fixSet_iff, cyclotomicCoset_mul_eq_iff hn hnb s]
  simp [Finset.mem_Icc, and_assoc]

/-- For odd `n` and `Nat.Coprime n b`, `fixSet b n` is a union of $2$-cyclotomic cosets. -/
theorem isTwoCosetUnion_fixSet {b n : ℕ} [NeZero n] (hn : Odd n)
    (hnb : Nat.Coprime n b) : IsTwoCosetUnion n (fixSet b n) := by
  have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  rw [isTwoCosetUnion_def]
  intro s hs x hx
  rw [mem_fixSet_iff_cyclotomicCoset_eq hn hnb] at hs ⊢
  have hcx : ZMod.cyclotomicCoset n 2 x = ZMod.cyclotomicCoset n 2 s :=
    ZMod.cyclotomicCoset_eq_of_mem hcop2 hx
  have hbx : (b : ZMod n) * x ∈ ZMod.cyclotomicCoset n 2 x := by
    rw [hcx, ← hs, ZMod.cyclotomicCoset_mul_left]
    exact Finset.mem_image_of_mem _ hx
  exact ZMod.cyclotomicCoset_eq_of_mem hcop2 hbx

/-- `0` always belongs to `fixSet b n` for odd `n`. -/
theorem zero_mem_fixSet {b n : ℕ} [NeZero n] (hn : Odd n) : (0 : ZMod n) ∈ fixSet b n := by
  rw [mem_fixSet_iff]
  exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, orderOf_two_zmod_pos hn⟩, by simp⟩

/-- `fixSet b n = Finset.univ` if and only if `n ∣ 2 ^ r - b` for some
`1 ≤ r ≤ orderOf (2 : ZMod n)`. -/
theorem fixSet_eq_univ_iff {b n : ℕ} [NeZero n] (hn : Odd n) (hnb : Nat.Coprime n b) :
    fixSet b n = Finset.univ ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ orderOf (2 : ZMod n) ∧ (n : ℤ) ∣ ((2 : ℤ) ^ r - (b : ℤ)) := by
  rw [Finset.eq_univ_iff_forall]
  simp_rw [mem_fixSet_iff_cyclotomicCoset_eq hn hnb]
  exact forall_cyclotomicCoset_mul_eq_iff hn hnb

/-- **Theorem 3.1 (1)**: for odd `n`, Euclidean dual-containing
binary duadic codes of length `n` exist if and only if `fixSet (n - 1) n ⊂ Finset.univ`. -/
theorem exists_dual_containing_duadic_iff {n : ℕ} [NeZero n] (hn : Odd n) :
    (∃ (T : TwoSplitting n) (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (α : E),
        IsPrimitiveRoot α n ∧
          Submodule.euclideanDual (oddLikeDuadicCode₁ T α) ≤ oddLikeDuadicCode₁ T α) ↔
      fixSet (n - 1) n ⊂ Finset.univ := by
  have hb_cast : ((n - 1 : ℕ) : ZMod n) = -1 := natCast_sub_one_eq_neg_one
  have hcop_b : Nat.Coprime n (n - 1) := coprime_self_sub_one hn.pos
  have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
  refine ⟨?_, ?_⟩
  · rintro ⟨T, E, _, _, α, hα, hdual⟩
    rw [oddLikeDuadicCode₁_def] at hdual
    have hdisj : Disjoint T.S₁ (T.S₁.image (-·)) :=
      (dual_le_cyclicCodeOfDefiningSet_iff hn hα T.isTwoCosetUnion_S₁).mp hdual
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun huniv ↦ ?_⟩
    obtain ⟨s, hs⟩ := T.nonempty_S₁
    have hs_fix : s ∈ fixSet (n - 1) n := by rw [huniv]; exact Finset.mem_univ s
    have hcos_eq := (mem_fixSet_iff_cyclotomicCoset_eq hn hcop_b s).mp hs_fix
    rw [hb_cast, neg_one_mul, ZMod.cyclotomicCoset_neg] at hcos_eq
    have hneg_mem : -s ∈ T.S₁ := by
      apply (isTwoCosetUnion_def n T.S₁).mp T.isTwoCosetUnion_S₁ s hs
      rw [← hcos_eq]
      exact Finset.mem_image_of_mem _ (ZMod.self_mem_cyclotomicCoset n 2 s)
    exact Finset.disjoint_left.mp hdisj hneg_mem (Finset.mem_image_of_mem _ hs)
  · intro hssub
    have hne_univ : fixSet (n - 1) n ≠ Finset.univ :=
      (Finset.ssubset_iff_subset_ne.mp hssub).2
    have hex_not : ∃ s : ZMod n, s ∉ fixSet (n - 1) n := by
      by_contra hall; push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨s₀, hs₀⟩ := hex_not
    have hcos_ne : ZMod.cyclotomicCoset n 2 (-s₀) ≠ ZMod.cyclotomicCoset n 2 s₀ := by
      have h1 : ZMod.cyclotomicCoset n 2 (((n - 1 : ℕ) : ZMod n) * s₀) ≠
          ZMod.cyclotomicCoset n 2 s₀ :=
        (mem_fixSet_iff_cyclotomicCoset_eq hn hcop_b s₀).not.mp hs₀
      rwa [hb_cast, neg_one_mul] at h1
    let A₀ : Finset (ZMod n) := ZMod.cyclotomicCoset n 2 s₀
    have hA₀_disj : Disjoint A₀ (A₀.image (-·)) := by
      rw [← ZMod.cyclotomicCoset_neg]
      rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop2 s₀ (-s₀) with heq | hdisj
      · exact absurd heq.symm hcos_ne
      · exact hdisj
    obtain ⟨E, _, _, _, α, hα⟩ := exists_primitiveRoot_zmod_two hn
    have hdual₀ :
        Submodule.euclideanDual (cyclicCodeOfDefiningSet α A₀) ≤ cyclicCodeOfDefiningSet α A₀ :=
      (dual_le_cyclicCodeOfDefiningSet_iff hn hα (isTwoCosetUnion_cyclotomicCoset hn s₀)).mpr
        hA₀_disj
    have hne₀ : cyclicCodeOfDefiningSet α A₀ ≠ ⊤ := by
      intro htop
      have hdim := congrArg (fun C : TauCeti.LinearCode (ZMod 2) (Fin n) ↦
        Module.finrank (ZMod 2) C) htop
      rw [finrank_cyclicCodeOfDefiningSet hn hα (isTwoCosetUnion_cyclotomicCoset hn s₀),
        finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
      have hpos_card : 0 < #A₀ := (ZMod.cyclotomicCoset_nonempty n 2 s₀).card_pos
      have hle_n : #A₀ ≤ n := (Finset.card_le_univ A₀).trans (by simp [ZMod.card])
      dsimp only [A₀] at hpos_card hle_n
      omega
    obtain ⟨T, _, _, _, hD₁C₁, hC₁_dual, _⟩ :=
      exists_duadic_between_dual_and_self hn hα (isTwoCosetUnion_cyclotomicCoset hn s₀) hdual₀ hne₀
    refine ⟨T, E, inferInstance, inferInstance, α, hα, ?_⟩
    have h1 := Submodule.euclideanDual_antitone hD₁C₁
    refine le_trans h1 ?_
    rw [← hC₁_dual]

/-- **Theorem 3.1 (2)**: for every $2$-splitting `T` of `ZMod n`
given by `μ_b` (with `n` odd), `T.X = fixSet T.b n`. -/
theorem twoSplitting_X_eq_fixSet {n : ℕ} [NeZero n] (hn : Odd n) (T : TwoSplitting n) :
    T.X = fixSet T.b n := by
  ext s
  rw [mem_fixSet_iff_cyclotomicCoset_eq hn T.coprime_b s, ZMod.cyclotomicCoset_mul_left]
  refine ⟨fun hsX ↦ T.image_coset_X s hsX, fun hcos ↦ ?_⟩
  by_contra hsX
  have hmem_univ : s ∈ T.X ∪ T.S₁ ∪ T.S₂ := by rw [T.union_eq_univ]; exact Finset.mem_univ s
  simp only [Finset.mem_union] at hmem_univ
  have hbs_mem : (T.b : ZMod n) * s ∈ ZMod.cyclotomicCoset n 2 s := by
    rw [← hcos]
    exact Finset.mem_image_of_mem _ (ZMod.self_mem_cyclotomicCoset n 2 s)
  rcases hmem_univ with (hX | hS₁) | hS₂
  · exact hsX hX
  · exact Finset.disjoint_left.mp T.disjoint_S₁_S₂
      ((isTwoCosetUnion_def n T.S₁).mp T.isTwoCosetUnion_S₁ s hS₁ hbs_mem)
      (T.image_S₁ ▸ Finset.mem_image_of_mem _ hS₁)
  · exact Finset.disjoint_left.mp T.disjoint_S₁_S₂
      (T.image_S₂ ▸ Finset.mem_image_of_mem _ hS₂)
      ((isTwoCosetUnion_def n T.S₂).mp T.isTwoCosetUnion_S₂ s hS₂ hbs_mem)

/-- **Theorem 3.1 (3)**: for odd `n` and `Nat.Coprime n b`,
`(fixSet b n).image (-·) = fixSet b n`. -/
theorem neg_fixSet_eq {n b : ℕ} [NeZero n] (hn : Odd n) (hnb : Nat.Coprime n b) :
    (fixSet b n).image (-·) = fixSet b n := by
  have hneg_mem : ∀ s : ZMod n, -s ∈ fixSet b n ↔ s ∈ fixSet b n := by
    intro s
    rw [mem_fixSet_iff_cyclotomicCoset_eq hn hnb, mem_fixSet_iff_cyclotomicCoset_eq hn hnb,
      show (b : ZMod n) * -s = -((b : ZMod n) * s) by ring,
      ZMod.cyclotomicCoset_neg, ZMod.cyclotomicCoset_neg]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    ext x
    have hmem := congrArg (fun S : Finset (ZMod n) ↦ -x ∈ S) h
    simp only [Finset.mem_image] at hmem
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have : ∃ y ∈ ZMod.cyclotomicCoset n 2 s, -y = -x := hmem.mp ⟨x, hx, rfl⟩
      rcases this with ⟨y, hy, hyx⟩
      exact neg_injective hyx ▸ hy
    · have : ∃ y ∈ ZMod.cyclotomicCoset n 2 ((b : ZMod n) * s), -y = -x :=
        hmem.mpr ⟨x, hx, rfl⟩
      rcases this with ⟨y, hy, hyx⟩
      exact neg_injective hyx ▸ hy
  ext x; simp only [Finset.mem_image]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact (hneg_mem y).mpr hy,
    fun hx ↦ ⟨-x, (hneg_mem x).mpr hx, neg_neg x⟩⟩

/-! ### 4. Quantum CSS duadic codes and BCH distance bound (Theorem 3.2)
-/

/-- **Theorem 3.2**: for odd `n`, a primitive `n`-th root of unity `α`,
and a $2$-splitting `T` of `ZMod n` given by `μ_b`, the CSS stabilizer code from
`D₁ = evenLikeDuadicCode₁ T α ≤ C₁ = oddLikeDuadicCode₁ T α` has parameters
`[[n, #(fixSet T.b n), d]]_2` with `d(C) ≤ d ^ 2` (equivalently `√(d(C)) ≤ d`), where `C` is the
binary cyclic code of length `n` with defining set `Finset.univ \ fixSet T.b n`. -/
theorem quantum_duadic_code_params {n : ℕ} [NeZero n] (hn : Odd n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    (T : TwoSplitting n) :
    let C₁ := oddLikeDuadicCode₁ T α
    let D₁ := evenLikeDuadicCode₁ T α
    let C := cyclicCodeOfDefiningSet α (Finset.univ \ fixSet T.b n)
    IsQuantumStabilizerCode (cssStabilizerGroup C₁ D₁) #(fixSet T.b n)
        (stabilizerMinDist (cssStabilizerGroup C₁ D₁) #(fixSet T.b n)) ∧
      Set.hammingMinDist (C : Set (Fin n → ZMod 2)) ≤
        (stabilizerMinDist (cssStabilizerGroup C₁ D₁) #(fixSet T.b n)) ^ 2 ∧
      Real.sqrt (Set.hammingMinDist (C : Set (Fin n → ZMod 2))) ≤
        stabilizerMinDist (cssStabilizerGroup C₁ D₁) #(fixSet T.b n) := by
  intro C₁ D₁ C
  have hD₁C₁ : D₁ < C₁ := evenLikeDuadicCode₁_lt_oddLikeDuadicCode₁ hn T hα
  have hX_fix : T.X = fixSet T.b n := twoSplitting_X_eq_fixSet hn T
  have hdim_diff :
      Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) D₁ = #(fixSet T.b n) := by
    change Module.finrank (ZMod 2) (oddLikeDuadicCode₁ T α) -
      Module.finrank (ZMod 2) (evenLikeDuadicCode₁ T α) = #(fixSet T.b n)
    rw [finrank_oddLikeDuadicCode₁ hn T hα, finrank_evenLikeDuadicCode₁ hn T hα, hX_fix]
    have hsum := T.card_X_add_two_mul_card_S₁
    have hadd := T.two_dvd_add_card_X hn
    have hsub := T.two_dvd_sub_card_X hn
    rw [hX_fix] at hsum hadd hsub
    omega
  have hqsc := css_isQuantumStabilizerCode hD₁C₁
  rw [hdim_diff] at hqsc
  have hqsc' : IsQuantumStabilizerCode (cssStabilizerGroup C₁ D₁) #(fixSet T.b n)
      (stabilizerMinDist (cssStabilizerGroup C₁ D₁) #(fixSet T.b n)) :=
    { le_length := hqsc.le_length
      isCommutative := hqsc.isCommutative
      avoidsNontrivialScalars := hqsc.avoidsNontrivialScalars
      card_eq := hqsc.card_eq
      finrank_codeSpace := hqsc.finrank_codeSpace
      minDist_eq := rfl }
  have hC_eq_inf :
      oddLikeDuadicCode₁ T α ⊓ oddLikeDuadicCode₂ T α = C := by
    rw [inf_oddLikeDuadicCodes_eq_cyclicCodeOfDefiningSet_compl_X, hX_fix]
  have hbound₁ : Set.hammingMinDist (C : Set (Fin n → ZMod 2)) ≤
      (relMinWeight (C₁ : Set (Fin n → ZMod 2)) (D₁ : Set (Fin n → ZMod 2))) ^ 2 := by
    have hmin_eq : minOddLikeWeightWrt α T.X C₁ =
        relMinWeight (C₁ : Set (Fin n → ZMod 2)) (D₁ : Set (Fin n → ZMod 2)) := by
      change minOddLikeWeightWrt α T.X (oddLikeDuadicCode₁ T α) =
        relMinWeight (oddLikeDuadicCode₁ T α : Set (Fin n → ZMod 2))
          (evenLikeDuadicCode₁ T α : Set (Fin n → ZMod 2))
      rw [oddLikeDuadicCode₁_def, evenLikeDuadicCode₁_def, minOddLikeWeightWrt_eq_sInf_sdiff,
        relMinWeight_def]
      simp only [SetLike.mem_coe]
    have h1 := hammingMinDist_inf_le_sq_minOddLikeWeight_one hn T hα
    rwa [hC_eq_inf, hmin_eq] at h1
  have hb_cast : ((n - 1 : ℕ) : ZMod n) = -1 := natCast_sub_one_eq_neg_one
  have hcop_neg1 : Nat.Coprime n (n - 1) := coprime_self_sub_one hn.pos
  have hinv_neg1 :
      (((ZMod.unitOfCoprime (n - 1) hcop_neg1.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) = -1 := by
    have hmul : (ZMod.unitOfCoprime (n - 1) hcop_neg1.symm : ZMod n) *
        (((ZMod.unitOfCoprime (n - 1) hcop_neg1.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [ZMod.coe_unitOfCoprime, hb_cast] at hmul
    calc (((ZMod.unitOfCoprime (n - 1) hcop_neg1.symm)⁻¹ : (ZMod n)ˣ) : ZMod n)
      _ = -((-1 : ZMod n) *
          (((ZMod.unitOfCoprime (n - 1) hcop_neg1.symm)⁻¹ : (ZMod n)ˣ) : ZMod n)) := by ring
      _ = -1 := by rw [hmul]
  have hmap_neg : ∀ B : Finset (ZMod n),
      (cyclicCodeOfDefiningSet α B).map (multiplierLinearEquiv n hcop_neg1).toLinearMap =
        cyclicCodeOfDefiningSet α (B.image (-·)) := by
    intro B
    rw [map_multiplierLinearEquiv_cyclicCodeOfDefiningSet hcop_neg1 hα B]
    congr 1; ext x; simp [hinv_neg1]
  have hmap_C₂ : (oddLikeDuadicCode₂ T α).map
      (multiplierLinearEquiv n hcop_neg1).toLinearMap = Submodule.euclideanDual D₁ := by
    change (oddLikeDuadicCode₂ T α).map (multiplierLinearEquiv n hcop_neg1).toLinearMap =
      Submodule.euclideanDual (evenLikeDuadicCode₁ T α)
    rw [oddLikeDuadicCode₂_def, hmap_neg, euclideanDual_evenLikeDuadicCode₁ hn T hα]
  have hmap_D₂ : (evenLikeDuadicCode₂ T α).map
      (multiplierLinearEquiv n hcop_neg1).toLinearMap = Submodule.euclideanDual C₁ := by
    change (evenLikeDuadicCode₂ T α).map (multiplierLinearEquiv n hcop_neg1).toLinearMap =
      Submodule.euclideanDual (oddLikeDuadicCode₁ T α)
    rw [evenLikeDuadicCode₂_def, hmap_neg, oddLikeDuadicCode₁_def,
      euclideanDual_cyclicCodeOfDefiningSet hn hα T.isTwoCosetUnion_S₁]
    congr 1
    ext x; simp only [Finset.mem_image, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hyS₂ | hyX, rfl⟩ ⟨s₁, hs₁, h12⟩
      · exact Finset.disjoint_left.mp T.disjoint_S₁_S₂ (neg_injective h12 ▸ hs₁) hyS₂
      · exact Finset.disjoint_left.mp T.disjoint_X_S₁ hyX (neg_injective h12 ▸ hs₁)
    · have hmem : -x ∈ T.X ∪ T.S₁ ∪ T.S₂ := by rw [T.union_eq_univ]; exact Finset.mem_univ (-x)
      simp only [Finset.mem_union] at hmem
      rcases hmem with (hX | hS₁) | hS₂
      · exact ⟨-x, Or.inr hX, neg_neg x⟩
      · exact absurd ⟨-x, hS₁, neg_neg x⟩ hx
      · exact ⟨-x, Or.inl hS₂, neg_neg x⟩
  have hrel_perm :
      relMinWeight (oddLikeDuadicCode₂ T α : Set (Fin n → ZMod 2))
        (evenLikeDuadicCode₂ T α : Set (Fin n → ZMod 2)) =
      relMinWeight (Submodule.euclideanDual D₁ : Set (Fin n → ZMod 2))
        (Submodule.euclideanDual C₁ : Set (Fin n → ZMod 2)) :=
    relMinWeight_eq_of_perm (multiplierPerm n hcop_neg1) hmap_C₂ hmap_D₂
  have hbound₂ : Set.hammingMinDist (C : Set (Fin n → ZMod 2)) ≤
      (relMinWeight (Submodule.euclideanDual D₁ : Set (Fin n → ZMod 2))
        (Submodule.euclideanDual C₁ : Set (Fin n → ZMod 2))) ^ 2 := by
    have hmin_eq : minOddLikeWeightWrt α T.X (oddLikeDuadicCode₂ T α) =
        relMinWeight (oddLikeDuadicCode₂ T α : Set (Fin n → ZMod 2))
          (evenLikeDuadicCode₂ T α : Set (Fin n → ZMod 2)) := by
      rw [oddLikeDuadicCode₂_def, evenLikeDuadicCode₂_def, minOddLikeWeightWrt_eq_sInf_sdiff,
        relMinWeight_def]
      simp only [SetLike.mem_coe]
    have h2 := hammingMinDist_inf_le_sq_minOddLikeWeight_two hn T hα
    rwa [hC_eq_inf, hmin_eq, hrel_perm] at h2
  have hsq : Set.hammingMinDist (C : Set (Fin n → ZMod 2)) ≤
      (stabilizerMinDist (cssStabilizerGroup C₁ D₁) #(fixSet T.b n)) ^ 2 := by
    rw [← hdim_diff, cssStabilizerMinDist_eq hD₁C₁]
    rcases min_cases
        (relMinWeight (C₁ : Set (Fin n → ZMod 2)) (D₁ : Set (Fin n → ZMod 2)))
        (relMinWeight (Submodule.euclideanDual D₁ : Set (Fin n → ZMod 2))
          (Submodule.euclideanDual C₁ : Set (Fin n → ZMod 2))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; exact hbound₁
    · rw [hmin]; exact hbound₂
  have hsqrt : Real.sqrt (Set.hammingMinDist (C : Set (Fin n → ZMod 2))) ≤
      stabilizerMinDist (cssStabilizerGroup C₁ D₁) #(fixSet T.b n) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast hsq⟩
  exact ⟨hqsc', hsq, hsqrt⟩

/-- **BCH lower bound on the auxiliary cyclic code `C` in Theorem 3.2** (line 388): if `0 < s` and
no residue `1, ..., s - 1` lies in `fixSet T.b n`, then `s ≤ d(C)`. -/
theorem bch_bound_fixSet_compl {n : ℕ} [NeZero n] (hn : Odd n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    (T : TwoSplitting n) {s : ℕ} (hs : 0 < s)
    (havoid : ∀ j ∈ Finset.Icc 1 (s - 1), (j : ZMod n) ∉ fixSet T.b n) :
    s ≤ Set.hammingMinDist
      ((cyclicCodeOfDefiningSet α (Finset.univ \ fixSet T.b n) :
        TauCeti.LinearCode (ZMod 2) (Fin n)) : Set (Fin n → ZMod 2)) := by
  let A : Finset (ZMod n) := Finset.univ \ fixSet T.b n
  let C : TauCeti.LinearCode (ZMod 2) (Fin n) := cyclicCodeOfDefiningSet α A
  have hA : IsTwoCosetUnion n A := (isTwoCosetUnion_fixSet hn T.coprime_b).compl hn
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have hdim := congrArg (fun M : TauCeti.LinearCode (ZMod 2) (Fin n) ↦
      Module.finrank (ZMod 2) M) hbot
    rw [finrank_cyclicCodeOfDefiningSet hn hα hA, finrank_bot] at hdim
    have hfix_le : #(fixSet T.b n) ≤ n :=
      (Finset.card_le_univ (fixSet T.b n)).trans (by simp [ZMod.card])
    have hcard_A : #A = n - #(fixSet T.b n) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
    have hfix_ne : (fixSet T.b n).Nonempty := ⟨0, zero_mem_fixSet hn⟩
    have hpos_fix : 0 < #(fixSet T.b n) := hfix_ne.card_pos
    omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with rfl | hs2
  · have hC_ne' : C.toAddSubgroup ≠ ⊥ := fun hbot ↦
      hC_ne (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp hbot x)
    obtain ⟨x, _, hx0, hwt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC_ne'
    have hwt' : hammingNorm x = Set.hammingMinDist (C : Set (Fin n → ZMod 2)) := hwt
    rw [← hwt']
    exact Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hx0)
  · have hbch := bch_bound_cyclicCodeOfDefiningSet hn hα hA (a := 1) (b := ((s - 1 : ℕ) : ℤ))
      (by omega) (fun k hk ↦ ?_) hC_ne
    · have hnat : (((s - 1 : ℕ) : ℤ) - 1).toNat + 2 = s := by omega
      rwa [hnat] at hbch
    · simp only [Finset.mem_Icc] at hk
      have hk_mem : k.toNat ∈ Finset.Icc 1 (s - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcast_k : ((k.toNat : ℕ) : ZMod n) = (k : ZMod n) := by
        have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
        rw [← hk_eq]; simp
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hcast_k]
      exact havoid k.toNat hk_mem

/-! ### 5. Length-21 quantum CSS duadic code witness -/

private lemma orderOf_two_zmod_twentyOne : orderOf (2 : ZMod 21) = 6 := by
  have hpow6 : (2 : ZMod 21) ^ 6 = 1 := by decide
  have hdvd : orderOf (2 : ZMod 21) ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr hpow6
  have hpos : 0 < orderOf (2 : ZMod 21) := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf (2 : ZMod 21) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  have hpow_ord : (2 : ZMod 21) ^ orderOf (2 : ZMod 21) = 1 := pow_orderOf_eq_one _
  interval_cases hord : orderOf (2 : ZMod 21)
  · exfalso; exact (by decide : (2 : ZMod 21) ^ 1 ≠ 1) hpow_ord
  · exfalso; exact (by decide : (2 : ZMod 21) ^ 2 ≠ 1) hpow_ord
  · exfalso; exact (by decide : (2 : ZMod 21) ^ 3 ≠ 1) hpow_ord
  · exfalso; exact (by decide : (2 : ZMod 21) ^ 4 ≠ 1) hpow_ord
  · exfalso; exact (by decide : (2 : ZMod 21) ^ 5 ≠ 1) hpow_ord
  · rfl

/-- **Length-21 example** (line 389): `fixSet 20 21 = {0, 7, 14}` has cardinality `3`, and for any
primitive `21`-st root of unity `α` in characteristic `2`, the binary cyclic code of length `21`
with defining set `Finset.univ \ fixSet 20 21` has minimum Hamming distance `7`. -/
theorem fixSet_twentyOne :
    fixSet 20 21 = ({0, 7, 14} : Finset (ZMod 21)) ∧
    #(fixSet 20 21) = 3 ∧
    ∀ {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}, IsPrimitiveRoot α 21 →
      Set.hammingMinDist
        ((cyclicCodeOfDefiningSet α (Finset.univ \ fixSet 20 21) :
          TauCeti.LinearCode (ZMod 2) (Fin 21)) : Set (Fin 21 → ZMod 2)) = 7 := by
  have hfix : fixSet 20 21 = ({0, 7, 14} : Finset (ZMod 21)) := by
    ext s
    rw [mem_fixSet_iff, orderOf_two_zmod_twentyOne]
    revert s
    decide
  have hcard : #(fixSet 20 21) = 3 := by rw [hfix]; decide
  refine ⟨hfix, hcard, fun {E} _ _ {α} hα ↦ ?_⟩
  let A : Finset (ZMod 21) := Finset.univ \ fixSet 20 21
  let C : TauCeti.LinearCode (ZMod 2) (Fin 21) := cyclicCodeOfDefiningSet α A
  have hA : IsTwoCosetUnion 21 A :=
    (isTwoCosetUnion_fixSet (by decide : Odd 21) (by decide : Nat.Coprime 21 20)).compl
      (by decide : Odd 21)
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have hdim := congrArg (fun M : TauCeti.LinearCode (ZMod 2) (Fin 21) ↦
      Module.finrank (ZMod 2) M) hbot
    rw [finrank_cyclicCodeOfDefiningSet (by decide : Odd 21) hα hA, finrank_bot] at hdim
    have hcard_A : #A = 18 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hcard]
    omega
  have hlb : 7 ≤ Set.hammingMinDist (C : Set (Fin 21 → ZMod 2)) := by
    have hbch := bch_bound_cyclicCodeOfDefiningSet (by decide : Odd 21) hα hA
      (a := 1) (b := 6) (by decide) (fun k hk ↦ ?_) hC_ne
    · simpa using hbch
    · simp only [A, hfix]
      fin_cases hk <;> decide
  let w : Fin 21 → ZMod 2 := fun i ↦ if (i : ℕ) % 3 = 0 then 1 else 0
  have hw_mem : w ∈ C := by
    rw [mem_cyclicCodeOfDefiningSet]
    intro s hs
    simp only [A, hfix, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hs
    rw [TauCeti.aeval_codewordToPoly]
    have hsum_eq : (∑ i : Fin 21,
        algebraMap (ZMod 2) E (w i) * (α ^ s.val) ^ (i : ℕ)) =
        1 + (α ^ s.val) ^ 3 + (α ^ s.val) ^ 6 + (α ^ s.val) ^ 9 +
          (α ^ s.val) ^ 12 + (α ^ s.val) ^ 15 + (α ^ s.val) ^ 18 := by
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, w]
      norm_num [pow_zero, pow_one]
      ring
    rw [hsum_eq]
    have hne1 : (α ^ s.val) ^ 3 ≠ 1 := by
      rw [← pow_mul]
      intro hpow1
      have hdvd21 : 21 ∣ s.val * 3 := (hα.pow_eq_one_iff_dvd (s.val * 3)).mp hpow1
      rcases hs with ⟨hs0, hs7, hs14⟩
      have hs0' : s.val ≠ 0 := fun h ↦ hs0 (ZMod.val_injective 21 h)
      have hs7' : s.val ≠ 7 := fun h ↦ hs7 (ZMod.val_injective 21 h)
      have hs14' : s.val ≠ 14 := fun h ↦ hs14 (ZMod.val_injective 21 h)
      have hslt : s.val < 21 := s.val_lt
      omega
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne1)
    rw [mul_zero]
    have hprod : ((α ^ s.val) ^ 3 - 1) *
        (1 + (α ^ s.val) ^ 3 + (α ^ s.val) ^ 6 + (α ^ s.val) ^ 9 +
          (α ^ s.val) ^ 12 + (α ^ s.val) ^ 15 + (α ^ s.val) ^ 18) =
        (α ^ 21) ^ s.val - 1 := by
      calc ((α ^ s.val) ^ 3 - 1) *
            (1 + (α ^ s.val) ^ 3 + (α ^ s.val) ^ 6 + (α ^ s.val) ^ 9 +
              (α ^ s.val) ^ 12 + (α ^ s.val) ^ 15 + (α ^ s.val) ^ 18)
        _ = ((α ^ s.val) ^ 3) ^ 7 - 1 := by ring
        _ = (α ^ 21) ^ s.val - 1 := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [hprod, hα.pow_eq_one, one_pow, sub_self]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h0 := congrFun hw0 0
    simp [w] at h0
  have hw_norm : hammingNorm w = 7 := by decide
  have hub : Set.hammingMinDist (C : Set (Fin 21 → ZMod 2)) ≤ 7 := by
    rw [← hw_norm, ← hammingDist_zero_right]
    exact Set.hammingMinDist_le hw_mem C.zero_mem hw_ne
  exact le_antisymm hub hlb

end Papers.arxiv_2407_07753
