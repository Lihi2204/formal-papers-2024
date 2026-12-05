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

public import Papers.arxiv_2405_00258.Balanced

/-!
# Balanced NP1CC Examples (`r = 3`, `r = 4`) and Existence for All `r ≥ 3`

Formalizes the concrete constructions, decimation examples, and recursive existence proof in
Section V (`\label{sec:balanced}`, lines 1574–1607 and 1776–1802) of Boruchovsky, Etzion, and
Roth, *On Nearly Perfect Covering Codes* (`main.tex`), under
standard Lean axioms:

1. **Base `r = 3` sequence pair and three decimation examples** (`lines 1574–1607`):
   `baseSeqPair0`, `decimationExamplePair1`, `decimationExamplePair2`, `decimationExamplePair3`,
   verifying that each yields a balanced NP1CC of length `8`, that their four window codes are
   pairwise disjoint, and that Pairs 1–3 arise from `baseSeqPair0` by affine decimations mod `16`.
2. **Existence of zeroed and non-zeroed balanced NP1CCs for all `r ≥ 3`**:
   `balancedSeedFamily`, `isBalancedSeedFamily_balancedSeedFamily`, and `exists_balancedNP1CC`.
3. **Explicit `r = 4` doubling example** (`lines 1776–1802`): verifies `(nextBalancedSeedFamily 3
   {baseSeqPair0}).card = 64` and checks `P₁..P₈`, `P₆₀`, `P₆₂..P₆₄` against `doublePowPair` and
   their exact lexicographic ranks in `evenPrefixZeroSet 8`.

## Formalization Notes

* **Minor index typo in the `r = 4` Example (lines 1796–1799)**: The unlabelled example lists
  `64` pairs ordered lexicographically by their first `8` bits `V ∈ evenPrefixZeroSet 8`,
  writing `\cP_{61} = ([01110111 01101100 ...], [01110111 01101101 ...])` before `\cP_{62}`
  (`01111011...`). In strict lexicographic order on `evenPrefixZeroSet 8`, `01110111` has
  `1`-based index `60` (skipping the `61`st entry `01111000`). Both the membership of all listed
  pairs in `nextBalancedSeedFamily 3 {baseSeqPair0}` and their exact lexicographic ranks (`1..8`,
  `60`, `62..64`) are verified in `r4_example_entries`.
-/

public section

namespace Papers.arxiv_2405_00258

open InformationTheory TauCeti Finset Function Set Matrix

section Helpers

private lemma z2_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma z2_cancel {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, ← add_assoc, z2_self, zero_add]

private lemma even_hnorm_iff_sum {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    Even (hammingNorm x) ↔ ∑ i, x i = 0 := by
  rw [TauCeti.sum_eq_cast_hammingNorm, ZMod.natCast_eq_zero_iff_even]

private lemma odd_hnorm_iff_sum {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    Odd (hammingNorm x) ↔ ∑ i, x i = 1 := by
  rw [← Nat.not_even_iff_odd, even_hnorm_iff_sum]
  generalize ∑ i, x i = s; revert s; decide

private lemma isExtendedZeroedPerfect_of_card_eq {ι : Type*} [Fintype ι]
    {r : ℕ} (hn : Fintype.card ι = 2 ^ r) {S : Set (ι → ZMod 2)}
    (h0 : (0 : ι → ZMod 2) ∈ S) (heven : ∀ x ∈ S, Even (hammingNorm x))
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 4 ≤ hammingDist x y)
    (hcard : Nat.card S = 2 ^ (2 ^ r - 1 - r)) : IsExtendedZeroedPerfect S := by
  let _ := Classical.decEq ι
  have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
  refine ⟨j, ?_, h0, heven⟩
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hpne
    have h4 := hdist x hx y hy (fun h ↦ hpne (h ▸ rfl))
    have hle := hammingDist_le_hammingDist_punctureWordAt_add_one j x y; dsimp only at hle
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [mem_hammingBall] at hz₁ hz₂
    have htri := hammingDist_triangle (punctureWordAt j x) z (punctureWordAt j y)
    rw [hammingDist_comm z (punctureWordAt j y)] at htri
    omega
  · have hcard_j : Fintype.card ({j}ᶜ : Set ι) = 2 ^ r - 1 := by
      rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton, hn]
    have hvol : hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card ({j}ᶜ : Set ι)) 1 =
        2 ^ r := by
      rw [ZMod.card, hcard_j, hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]
      omega
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    have hr_le : r ≤ 2 ^ r - 1 := by omega
    rw [natCard_punctureCodeAt_of_even heven, hcard, hvol, ZMod.card, hcard_j, ← pow_add,
      Nat.sub_add_cancel hr_le]

private lemma isExtZeroedPerf_of_matrix {w : Fin 16 → (Fin 8 → ZMod 2)}
    {H : Matrix (Fin 3) (Fin 8) (ZMod 2)} {coords : Fin 4 → Fin 8}
    (hcols : ∀ a b : Fin 8, a ≠ b → ∃ i : Fin 3, H i a ≠ H i b)
    (heven : ∀ k : Fin 16, ∑ j, (w k + w 0) j = 0)
    (hH : ∀ k : Fin 16, H *ᵥ (w k + w 0) = 0)
    (hproj : ∀ k : Fin 16,
      (w k (coords 0)).val + 2 * (w k (coords 1)).val + 4 * (w k (coords 2)).val +
        8 * (w k (coords 3)).val = k.val) :
    IsExtendedZeroedPerfect (translateCode (w 0) (Set.range w)) := by
  have hinj : Function.Injective w := fun k₁ k₂ h ↦ Fin.ext <| by
    have h1 := hproj k₁; have h2 := hproj k₂; rw [h] at h1; omega
  have hcard : Nat.card (translateCode (w 0) (Set.range w)) = 2 ^ (2 ^ 3 - 1 - 3) := by
    rw [natCard_translateCode, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_fin]; decide
  have h0 : (0 : Fin 8 → ZMod 2) ∈ translateCode (w 0) (Set.range w) := by
    rw [← isZeroedCode_iff, isZeroedCode_translateCode_iff]; exact ⟨0, rfl⟩
  have hpar : ∀ x ∈ translateCode (w 0) (Set.range w), Even (hammingNorm x) := by
    rintro x hx
    obtain ⟨k, hk⟩ := mem_translateCode.mp hx
    have hxk : x = w k + w 0 := funext fun i ↦ by
      have hki := congrFun hk i; simp only [Pi.add_apply] at hki ⊢
      generalize w 0 i = a at hki ⊢; generalize w k i = b at hki ⊢
      generalize x i = c at hki ⊢; revert a b c hki; decide
    rw [even_hnorm_iff_sum, hxk]; exact heven k
  have hdist4 : ∀ x ∈ translateCode (w 0) (Set.range w),
      ∀ y ∈ translateCode (w 0) (Set.range w), x ≠ y → 4 ≤ hammingDist x y := by
    rintro x hx y hy hne
    obtain ⟨k₁, hk₁⟩ := mem_translateCode.mp hx
    obtain ⟨k₂, hk₂⟩ := mem_translateCode.mp hy
    have hxy : x + y = (w k₁ + w 0) + (w k₂ + w 0) := by
      ext i; have h1 := congrFun hk₁ i; have h2 := congrFun hk₂ i
      simp only [Pi.add_apply] at h1 h2 ⊢
      generalize w 0 i = a at h1 h2 ⊢; generalize w k₁ i = b at h1 h2 ⊢
      generalize w k₂ i = c at h1 h2 ⊢; generalize x i = ux at h1 ⊢
      generalize y i = uy at h2 ⊢; revert a b c ux uy h1 h2; decide
    have hsum : ∑ i, (x + y) i = 0 := by
      have he1 := heven k₁; have he2 := heven k₂
      simp only [Pi.add_apply, Finset.sum_add_distrib] at he1 he2
      rw [hxy]; simp only [Pi.add_apply, Finset.sum_add_distrib, he1, he2, add_zero]
    have hev : Even (hammingDist x y) := by
      rw [hammingDist_eq_hammingNorm, show -x + y = x + y from by
        ext i; simp only [Pi.add_apply, Pi.neg_apply]; exact congrArg (· + y i) (by
          generalize x i = a; revert a; decide), even_hnorm_iff_sum]; exact hsum
    have hpos : 1 ≤ hammingDist x y := hammingDist_pos.mpr hne
    have hne2 : hammingDist x y ≠ 2 := fun h2 ↦ by
      rw [hammingDist_eq_hammingNorm, show -x + y = x + y from by
        ext i; simp only [Pi.add_apply, Pi.neg_apply]; exact congrArg (· + y i) (by
          generalize x i = a; revert a; decide)] at h2
      obtain ⟨a, b, hab, heq⟩ := eq_single_add_single_of_hammingNorm_eq_two h2
      have hmul : H *ᵥ (x + y) = 0 := by
        rw [hxy, Matrix.mulVec_add, hH k₁, hH k₂, add_zero]
      rw [heq, Matrix.mulVec_add] at hmul
      obtain ⟨i, hi⟩ := hcols a b hab
      have h0i := congrFun hmul i
      have hvec : ∀ c : Fin 8, (H *ᵥ Pi.single c (1 : ZMod 2)) i = H i c := fun c ↦ by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single c (fun j hj ↦ by simp [hj])]; simp
      simp only [Pi.add_apply, Pi.zero_apply, hvec] at h0i
      exact hi ((by decide : ∀ u v : ZMod 2, u + v = 0 → u = v) _ _ h0i)
    obtain ⟨t, _⟩ := hev; omega
  exact isExtendedZeroedPerfect_of_card_eq (by decide : Fintype.card (Fin 8) = 2 ^ 3)
    h0 hpar hdist4 hcard

private def win32 (S₁ S₂ : Fin 16 → ZMod 2) (t : Fin 32) : Fin 8 → ZMod 2 :=
  cyclicWindow 8 16 (if t.val < 16 then S₁ else S₂) ⟨t.val % 16, Nat.mod_lt _ (by decide)⟩

private def pack4 (coords : Fin 4 → Fin 8) (x : Fin 8 → ZMod 2) : Fin 16 :=
  ⟨(x (coords 0)).val + 2 * (x (coords 1)).val + 4 * (x (coords 2)).val +
      8 * (x (coords 3)).val, by
    have h0 := (x (coords 0)).val_lt; have h1 := (x (coords 1)).val_lt
    have h2 := (x (coords 2)).val_lt; have h3 := (x (coords 3)).val_lt; omega⟩

private lemma pair3_window_properties {S₁ S₂ : Fin 16 → ZMod 2}
    {Hev Hod : Matrix (Fin 3) (Fin 8) (ZMod 2)} {coords : Fin 4 → Fin 8}
    {evIdx odIdx : Fin 16 → Fin 32}
    (hX0 : S₁ 0 = 0) (hX'0 : S₂ 0 = 0)
    (hSD₁ : IsSelfDualSeq (n := 8) S₁) (hSD₂ : IsSelfDualSeq (n := 8) S₂)
    (hdiff : ∀ j : Fin 8,
      S₂ ⟨j.val, by omega⟩ = S₁ ⟨j.val, by omega⟩ + if j.val = 7 then 1 else 0)
    (hcolsEv : ∀ a b : Fin 8, a ≠ b → ∃ i : Fin 3, Hev i a ≠ Hev i b)
    (hcolsOd : ∀ a b : Fin 8, a ≠ b → ∃ i : Fin 3, Hod i a ≠ Hod i b)
    (hsumEv : ∀ k : Fin 16, ∑ j, win32 S₁ S₂ (evIdx k) j = 0)
    (hsumOd : ∀ k : Fin 16, ∑ j, win32 S₁ S₂ (odIdx k) j = 1)
    (hMEv : ∀ k : Fin 16, Hev *ᵥ (win32 S₁ S₂ (evIdx k) + win32 S₁ S₂ (evIdx 0)) = 0)
    (hMOd : ∀ k : Fin 16, Hod *ᵥ (win32 S₁ S₂ (odIdx k) + win32 S₁ S₂ (odIdx 0)) = 0)
    (hpEv : ∀ k : Fin 16, pack4 coords (win32 S₁ S₂ (evIdx k)) = k)
    (hpOd : ∀ k : Fin 16, pack4 coords (win32 S₁ S₂ (odIdx k)) = k)
    (hsplit : ∀ t : Fin 32,
      (if ∑ j, win32 S₁ S₂ t j = 0 then evIdx else odIdx) (pack4 coords (win32 S₁ S₂ t)) = t) :
    IsBalancedSeedFamily 3 {(S₁, S₂)} ∧ Function.Injective (win32 S₁ S₂) := by
  classical
  have hev0 : ∀ k : Fin 16, ∑ j, (win32 S₁ S₂ (evIdx k) + win32 S₁ S₂ (evIdx 0)) j = 0 :=
    fun k ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib, hsumEv k, hsumEv 0, add_zero]
  have hod0 : ∀ k : Fin 16, ∑ j, (win32 S₁ S₂ (odIdx k) + win32 S₁ S₂ (odIdx 0)) j = 0 :=
    fun k ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib, hsumOd k, hsumOd 0]; decide
  have hE₁ := isExtZeroedPerf_of_matrix hcolsEv hev0 hMEv fun k ↦ congrArg Fin.val (hpEv k)
  have hE₂ := isExtZeroedPerf_of_matrix hcolsOd hod0 hMOd fun k ↦ congrArg Fin.val (hpOd k)
  let e₀ := win32 S₁ S₂ (evIdx 0); let e₁ := win32 S₁ S₂ (odIdx 0)
  have hinj32 : Function.Injective (win32 S₁ S₂) := fun t₁ t₂ h ↦ by
    have hs₁ := hsplit t₁; have hs₂ := hsplit t₂; rw [h] at hs₁; exact hs₁.symm.trans hs₂
  have hC_eq : seedWindowCode 3 {(S₁, S₂)} = Set.range (win32 S₁ S₂) := by
    ext w; simp only [seedWindowCode_def, Set.mem_range]
    refine ⟨fun ⟨⟨p, b, s⟩, hw⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
    · have hp : p.1 = (S₁, S₂) := Finset.mem_singleton.mp p.2
      have hs16 : s.val < 16 := s.isLt
      let idx : Fin 32 := ⟨(if b then 0 else 16) + s.val, by cases b <;> simp <;> omega⟩
      refine ⟨idx, ?_⟩
      rw [← hw]; ext j
      by_cases hb : b = true
      · simp only [idx, hb, ↓reduceIte, zero_add, win32, seedWindowMap_apply, hp, hs16,
          Nat.mod_eq_of_lt hs16]; rfl
      · simp only [idx, hb, Bool.false_eq_true, ↓reduceIte, win32, seedWindowMap_apply, hp]
        rw [ite_eq_right_iff.mpr (by intro h; omega)]
        exact congrArg S₂ (Fin.ext (by dsimp; congr 1; omega))
    · refine ⟨(⟨(S₁, S₂), Finset.mem_singleton_self _⟩, decide (t.val < 16),
        ⟨t.val % 16, Nat.mod_lt _ (by decide)⟩), ?_⟩
      rw [← ht]; ext j; simp only [seedWindowMap_apply, win32]
      by_cases ht16 : t.val < 16 <;> simp [ht16]
  have hunion : translateCode e₀ (Set.range (win32 S₁ S₂)) =
      translateCode e₀ (Set.range (win32 S₁ S₂ ∘ evIdx)) ∪
        translateCode (e₀ + e₁) (translateCode e₁ (Set.range (win32 S₁ S₂ ∘ odIdx))) := by
    rw [translateCode_translateCode,
      show e₀ + e₁ + e₁ = e₀ from funext fun i ↦ by
        simp only [Pi.add_apply]; rw [add_assoc, z2_self, add_zero],
      show Set.range (win32 S₁ S₂) =
        Set.range (win32 S₁ S₂ ∘ evIdx) ∪ Set.range (win32 S₁ S₂ ∘ odIdx) from by
        ext w; simp only [Set.mem_range, Set.mem_union, Function.comp_apply]
        refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ ⟨evIdx k, hk⟩)
          (fun ⟨k, hk⟩ ↦ ⟨odIdx k, hk⟩)⟩
        by_cases hs : ∑ j, win32 S₁ S₂ t j = 0
        · left; refine ⟨pack4 coords (win32 S₁ S₂ t), ?_⟩
          have hsp := hsplit t; simp only [hs, ↓reduceIte] at hsp; rwa [hsp]
        · right; refine ⟨pack4 coords (win32 S₁ S₂ t), ?_⟩
          have hsp := hsplit t; simp only [hs, ↓reduceIte] at hsp; rwa [hsp],
      translateCode_def, Set.image_union]; rfl
  have hodd12 : Odd (hammingNorm (e₀ + e₁)) := by
    rw [odd_hnorm_iff_sum]
    simp only [Pi.add_apply, Finset.sum_add_distrib, e₀, e₁, hsumEv 0, hsumOd 0, zero_add]
  have hTypeA0 := (thm_typeA_twoEx (by decide : 1 ≤ 3) (by simp : Fintype.card (Fin 8) = 2 ^ 3)
    (translateCode e₀ (Set.range (win32 S₁ S₂)))).mpr
    ⟨_, _, hE₁, ⟨_, hE₂, e₀ + e₁, hodd12, rfl⟩, hunion⟩
  have hTypeA : IsTypeA (seedWindowCode 3 {(S₁, S₂)}) := by
    rw [hC_eq]; exact (isTypeA_translateCode_iff e₀ _).mp hTypeA0.2
  have hinjMap : Function.Injective (seedWindowMap 3 {(S₁, S₂)}) := by
    rintro ⟨⟨p₁, hp₁⟩, b₁, s₁⟩ ⟨⟨p₂, hp₂⟩, b₂, s₂⟩ h
    obtain rfl : p₁ = (S₁, S₂) := Finset.mem_singleton.mp hp₁
    obtain rfl : p₂ = (S₁, S₂) := Finset.mem_singleton.mp hp₂
    let toIdx (b : Bool) (s : Fin 16) : Fin 32 := ⟨(if b then 0 else 16) + s.val, by
      have hs16 : s.val < 16 := s.isLt; cases b <;> simp <;> omega⟩
    have hw (b : Bool) (s : Fin 16) :
        seedWindowMap 3 {(S₁, S₂)} (⟨(S₁, S₂), hp₁⟩, b, s) = win32 S₁ S₂ (toIdx b s) := by
      ext j; have hs16 : s.val < 16 := s.isLt
      cases b
      · simp only [seedWindowMap_apply, win32, toIdx, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (by intro h; omega)]
        exact congrArg S₂ (Fin.ext (by dsimp; congr 1; omega))
      · simp only [seedWindowMap_apply, win32, toIdx, ↓reduceIte, zero_add, hs16,
          Nat.mod_eq_of_lt hs16]; rfl
    have ht := hinj32 ((hw b₁ s₁).symm.trans (h.trans (hw b₂ s₂)))
    have hval := congrArg Fin.val ht
    have hb : b₁ = b₂ := by
      dsimp [toIdx] at hval; cases b₁ <;> cases b₂ <;> simp at hval <;> first | rfl | omega
    subst hb
    have hs : s₁ = s₂ := Fin.ext (by
      dsimp [toIdx] at hval; cases b₁ <;> simp at hval <;> omega)
    subst hs; exact rfl
  let X : Fin 8 → ZMod 2 := prefixHalf 3 S₁
  let X' : Fin 8 → ZMod 2 := prefixHalf 3 S₂
  have hS₁ : S₁ = powSelfDualSeq 3 X := by
    obtain ⟨Y, rfl⟩ := (isSelfDualSeq_iff_exists_selfDualSeq (m := 8) S₁).mp hSD₁
    have hY : X = Y := funext fun k ↦ by simp [X, prefixHalf_apply, selfDualSeq_apply_lt]
    rw [hY]; ext j; simp [powSelfDualSeq_apply]
  have hS₂ : S₂ = powSelfDualSeq 3 X' := by
    obtain ⟨Y, rfl⟩ := (isSelfDualSeq_iff_exists_selfDualSeq (m := 8) S₂).mp hSD₂
    have hY : X' = Y := funext fun k ↦ by simp [X', prefixHalf_apply, selfDualSeq_apply_lt]
    rw [hY]; ext j; simp [powSelfDualSeq_apply]
  have hXX' : ∀ j : Fin 8, j ≠ 7 → X' j = X j := fun j hj ↦ by
    have hne : j.val ≠ 7 := fun h ↦ hj (Fin.ext h)
    simpa [X, X', prefixHalf_apply, hne] using hdiff j
  have hXlast : X' 7 = X 7 + 1 := by simpa [X, X', prefixHalf_apply] using hdiff 7
  have hpartner (b : Bool) (s : Fin 16) :
      let q : ↥({(S₁, S₂)} : Finset _) := ⟨(S₁, S₂), Finset.mem_singleton_self _⟩
      IsTypeIPair (seedWindowCode 3 {(S₁, S₂)})
        (seedWindowMap 3 {(S₁, S₂)} (q, b, s)) (seedWindowMap 3 {(S₁, S₂)} (q, !b, s)) ∧
      (∀ γ : Fin 8, (seedWindowMap 3 {(S₁, S₂)} (q, b, s) γ ≠
        seedWindowMap 3 {(S₁, S₂)} (q, !b, s) γ) ↔ (s.val + γ.val) % 8 = 7) := by
    intro q
    let u := seedWindowMap 3 {(S₁, S₂)} (q, b, s)
    let v := seedWindowMap 3 {(S₁, S₂)} (q, !b, s)
    have hne : u ≠ v := fun h ↦ by
      have hb := congrArg (fun x ↦ x.2.1) (hinjMap h); cases b <;> cases hb
    have hcoord (j : Fin 8) : u j ≠ v j ↔ (s.val + j.val) % 8 = 7 := by
      have hd (k : ℕ) (f : Fin 8 → ZMod 2) :
          powSelfDualSeq 3 f ⟨k % 16, Nat.mod_lt _ (by decide)⟩ =
            f ⟨k % 8, Nat.mod_lt _ (by decide)⟩ + ((k / 8 : ℕ) : ZMod 2) := by
        rw [powSelfDualSeq_apply]
        by_cases hk : k % 16 < 8
        · have h1 : (⟨(⟨k % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16).val, hk⟩ : Fin 8) =
              ⟨k % 8, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp; omega)
          have h0 : ((k / 8 : ℕ) : ZMod 2) = 0 := by
            rw [ZMod.natCast_eq_zero_iff_even]; exact Nat.even_iff.mpr (by omega)
          rw [selfDualSeq_apply_lt _ _ hk, h1, h0, add_zero]
        · have hge : 8 ≤ (⟨k % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16).val := by dsimp; omega
          have h2 : (⟨(⟨k % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16).val - 8, by omega⟩ : Fin 8) =
              ⟨k % 8, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp; omega)
          have h1 : ((k / 8 : ℕ) : ZMod 2) = 1 := by
            have : k / 8 % 2 = 1 := by omega
            rw [← ZMod.natCast_mod, this]; rfl
          rw [selfDualSeq_apply_ge _ _ hge, h2, h1]
      have hm (t : ℕ) : S₁ ⟨t % 16, Nat.mod_lt _ (by decide)⟩ +
          S₂ ⟨t % 16, Nat.mod_lt _ (by decide)⟩ =
          X ⟨t % 8, Nat.mod_lt _ (by decide)⟩ + X' ⟨t % 8, Nat.mod_lt _ (by decide)⟩ := by
        rw [hS₁, hS₂, hd t X, hd t X']
        generalize X ⟨t % 8, Nat.mod_lt _ (by decide)⟩ = x1
        generalize X' ⟨t % 8, Nat.mod_lt _ (by decide)⟩ = x2
        generalize ((t / 8 : ℕ) : ZMod 2) = c; revert x1 x2 c; decide
      have huv : u j + v j =
          X ⟨(s.val + j.val) % 8, Nat.mod_lt _ (by decide)⟩ +
            X' ⟨(s.val + j.val) % 8, Nat.mod_lt _ (by decide)⟩ := by
        cases b <;> simp only [u, v, seedWindowMap_apply, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, Bool.not_true]
        · rw [add_comm]; exact hm _
        · exact hm _
      have hne1 : u j ≠ v j ↔ u j + v j = 1 := by
        generalize u j = a; generalize v j = b'; revert a b'; decide
      rw [hne1, huv]
      by_cases hl : (⟨(s.val + j.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 7
      · rw [hl, hXlast, ← add_assoc, z2_self, zero_add]
        exact ⟨fun _ ↦ congrArg Fin.val hl, fun _ ↦ rfl⟩
      · rw [hXX' _ hl, z2_self]
        exact ⟨fun h0 ↦ absurd h0 (by decide), fun h ↦ absurd (Fin.ext h) hl⟩
    have huniq : Finset.univ.filter (fun j : Fin 8 ↦ u j ≠ v j) =
        {⟨(7 + (8 - s.val % 8)) % 8, Nat.mod_lt _ (by decide)⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, hcoord j]
      have hsm := Nat.mod_lt s.val (by decide : 0 < 8); omega
    have hdist1 : hammingDist u v = 1 := by
      rw [hammingDist, Finset.card_eq_one]
      refine ⟨⟨(7 + (8 - s.val % 8)) % 8, Nat.mod_lt _ (by decide)⟩, ?_⟩
      simpa using huniq
    exact ⟨⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩, hne, by rw [hdist1]; decide⟩, hdist1⟩, hcoord⟩
  refine ⟨⟨le_rfl, by simp, fun p hp ↦ ?_, hinjMap, hTypeA, 2, fun γ ↦ ?_⟩, hinj32⟩
  · obtain rfl := Finset.mem_singleton.mp hp
    exact ⟨X, X', hX0, hX'0, hXX', hXlast, hS₁, hS₂⟩
  · let C := seedWindowCode 3 {(S₁, S₂)}
    have htwo := two_mul_typeIPairDisagreeCount hTypeA.isNP1CC γ
    let q : ↥({(S₁, S₂)} : Finset _) := ⟨(S₁, S₂), Finset.mem_singleton_self _⟩
    have hp_eq (b : Bool) (s : Fin 16) :
        partner C (seedWindowMap 3 {(S₁, S₂)} (q, b, s)) =
          seedWindowMap 3 {(S₁, S₂)} (q, !b, s) :=
      ((isPartner_iff_eq_partner hTypeA.isNP1CC ⟨_, rfl⟩).mp (hpartner b s).1.1).symm
    let rem : ℕ := (7 + (8 - γ.val)) % 8
    let φ : Bool × Bool → ↥({(S₁, S₂)} : Finset _) × Bool × Fin 16 :=
      fun ⟨b, high⟩ ↦ (q, b, ⟨rem + if high then 8 else 0, by split_ifs <;> omega⟩)
    have hφ_inj : Function.Injective (seedWindowMap 3 {(S₁, S₂)} ∘ φ) :=
      fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ heq ↦ by
        have hidx := hinjMap heq
        have hb : b₁ = b₂ := congrArg (fun z ↦ z.2.1) hidx
        have hs : (φ (b₁, h₁)).2.2.val = (φ (b₂, h₂)).2.2.val :=
          congrArg (fun z ↦ z.2.2.val) hidx
        have hh : h₁ = h₂ := by
          dsimp [φ] at hs; cases h₁ <;> cases h₂ <;> simp at hs <;> rfl
        subst hb hh; rfl
    have hfilt : ((Set.toFinite C).toFinset.filter fun c ↦
        hammingDist c (partner C c) = 1 ∧ c γ ≠ partner C c γ) =
        Finset.univ.image (seedWindowMap 3 {(S₁, S₂)} ∘ φ) := by
      ext w; simp only [Finset.mem_filter, (Set.toFinite C).mem_toFinset, Finset.mem_image,
        Finset.mem_univ, true_and, Function.comp_apply]
      refine ⟨fun ⟨⟨⟨p, b, s⟩, hw⟩, _, hdis⟩ ↦ ?_, fun ⟨⟨b, high⟩, hw⟩ ↦ ?_⟩
      · obtain rfl : p = q := Subtype.ext (Finset.mem_singleton.mp p.2)
        have hmod : (s.val + γ.val) % 8 = 7 := by
          rw [← (hpartner b s).2 γ, ← hp_eq b s]; rwa [hw]
        have hs_mod : s.val % 8 = rem := by have := γ.isLt; dsimp [rem]; omega
        refine ⟨(b, decide (8 ≤ s.val)), ?_⟩
        rw [← hw]; congr 1; refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
        dsimp [φ]; split_ifs with h8 <;> simp only [decide_eq_true_eq] at h8
        · have hs16 : s.val < 16 := s.isLt
          have hsub := (Nat.mod_eq_sub_mod h8).trans (Nat.mod_eq_of_lt (by omega))
          rw [hs_mod] at hsub; omega
        · have hs16 : s.val < 16 := s.isLt
          rw [← hs_mod, Nat.mod_eq_of_lt (by omega), add_zero]
      · rw [← hw]
        obtain ⟨hI, hcoord⟩ := hpartner b (φ (b, high)).2.2
        have hmod : ((φ (b, high)).2.2.val + γ.val) % 8 = 7 := by
          dsimp [φ, rem]; have := γ.isLt; split_ifs <;> omega
        exact ⟨⟨_, rfl⟩, (hp_eq b _).symm ▸ hI.2, (hp_eq b _).symm ▸ (hcoord γ).mpr hmod⟩
    rw [hfilt, Finset.card_image_of_injOn (fun x _ y _ h ↦ hφ_inj h), Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool] at htwo
    omega

end Helpers

/-! ### 1. Base `r = 3` pair and three decimation examples (`lines 1574–1607`) -/

section BaseAndDecimationExamples

private def vecOfList (l : List (ZMod 2)) (hl : l.length = 16) : Fin 16 → ZMod 2 :=
  fun j ↦ l[j.val]'(by omega)

/-- Base self-dual sequence pair at `r = 3`:
`S₁ = [00011011 11100100]`, `S₂ = [00011010 11100101]`. -/
def baseSeqPair0 : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2) :=
  (vecOfList [0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0] rfl,
   vecOfList [0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1] rfl)

/-- First decimation example pair at `r = 3` (`k ↦ 15 * k + 14 mod 16`):
`S₁ = [01001111 10110000]`, `S₂ = [01001110 10110001]`. -/
def decimationExamplePair1 : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2) :=
  (vecOfList [0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0] rfl,
   vecOfList [0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1] rfl)

/-- Second decimation example pair at `r = 3` (`k ↦ 13 * k + 12 mod 16`):
`S₁ = [01110111 10001000]`, `S₂ = [01110110 10001001]`. -/
def decimationExamplePair2 : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2) :=
  (vecOfList [0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0] rfl,
   vecOfList [0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1] rfl)

/-- Third decimation example pair at `r = 3` (`k ↦ 5 * k + 12 mod 16`):
`S₁ = [00100010 11011101]`, `S₂ = [00100011 11011100]`. -/
def decimationExamplePair3 : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2) :=
  (vecOfList [0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1] rfl,
   vecOfList [0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0] rfl)

private def H_ev01 : Matrix (Fin 3) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦ match i with
    | 0 => vecOfList [1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩
    | 1 => vecOfList [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩
    | 2 => vecOfList [1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩

private def H_od01 : Matrix (Fin 3) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦ match i with
    | 0 => vecOfList [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩
    | 1 => vecOfList [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩
    | 2 => vecOfList [1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩

private def H_ev23 : Matrix (Fin 3) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦ match i with
    | 0 => vecOfList [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩
    | 1 => vecOfList [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩
    | 2 => vecOfList [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩

private def H_od23 : Matrix (Fin 3) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦ match i with
    | 0 => vecOfList [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩
    | 1 => vecOfList [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩
    | 2 => vecOfList [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl ⟨j.val, by omega⟩

private def coords01 : Fin 4 → Fin 8 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
private def coords23 : Fin 4 → Fin 8 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4

private def fin32OfList (l : List ℕ) (hl : l.length = 16)
    (hb : ∀ n ∈ l, n < 32 := by decide) : Fin 16 → Fin 32 :=
  fun k ↦ ⟨l[k.val]'(by omega), hb _ (List.getElem_mem _)⟩

private def evIdx0 : Fin 16 → Fin 32 :=
  fin32OfList [14, 31, 12, 25, 27, 29, 2, 8, 0, 10, 21, 19, 17, 4, 23, 6] rfl
private def odIdx0 : Fin 16 → Fin 32 :=
  fin32OfList [15, 13, 30, 9, 11, 20, 18, 24, 16, 26, 28, 3, 1, 22, 5, 7] rfl
private def evIdx1 : Fin 16 → Fin 32 :=
  fin32OfList [13, 11, 16, 26, 15, 22, 9, 20, 28, 1, 30, 7, 18, 24, 3, 5] rfl
private def odIdx1 : Fin 16 → Fin 32 :=
  fin32OfList [12, 27, 0, 10, 29, 31, 25, 6, 14, 17, 23, 21, 2, 8, 19, 4] rfl
private def evIdx2 : Fin 16 → Fin 32 :=
  fin32OfList [25, 12, 23, 21, 10, 19, 0, 6, 14, 8, 27, 2, 29, 31, 4, 17] rfl
private def odIdx2 : Fin 16 → Fin 32 :=
  fin32OfList [9, 28, 11, 7, 26, 22, 16, 5, 13, 24, 30, 18, 15, 3, 20, 1] rfl
private def evIdx3 : Fin 16 → Fin 32 :=
  fin32OfList [31, 29, 17, 12, 0, 6, 10, 27, 19, 2, 14, 8, 4, 25, 21, 23] rfl
private def odIdx3 : Fin 16 → Fin 32 :=
  fin32OfList [3, 15, 1, 28, 16, 13, 26, 22, 30, 18, 5, 24, 20, 9, 7, 11] rfl

private lemma hcols_Hev01 : ∀ a b : Fin 8, a ≠ b → ∃ i : Fin 3, H_ev01 i a ≠ H_ev01 i b := by
  decide
private lemma hcols_Hod01 : ∀ a b : Fin 8, a ≠ b → ∃ i : Fin 3, H_od01 i a ≠ H_od01 i b := by
  decide
private lemma hcols_Hev23 : ∀ a b : Fin 8, a ≠ b → ∃ i : Fin 3, H_ev23 i a ≠ H_ev23 i b := by
  decide
private lemma hcols_Hod23 : ∀ a b : Fin 8, a ≠ b → ∃ i : Fin 3, H_od23 i a ≠ H_od23 i b := by
  decide

private lemma pair0_props :
    IsBalancedSeedFamily 3 {baseSeqPair0} ∧
      Function.Injective (win32 baseSeqPair0.1 baseSeqPair0.2) :=
  pair3_window_properties (S₁ := baseSeqPair0.1) (S₂ := baseSeqPair0.2)
    (Hev := H_ev01) (Hod := H_od01) (coords := coords01) (evIdx := evIdx0) (odIdx := odIdx0)
    (by decide) (by decide) (by rw [isSelfDualSeq_iff]; decide)
    (by rw [isSelfDualSeq_iff]; decide) (by decide) hcols_Hev01 hcols_Hod01
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma pair1_props :
    IsBalancedSeedFamily 3 {decimationExamplePair1} ∧
      Function.Injective (win32 decimationExamplePair1.1 decimationExamplePair1.2) :=
  pair3_window_properties (S₁ := decimationExamplePair1.1) (S₂ := decimationExamplePair1.2)
    (Hev := H_ev01) (Hod := H_od01) (coords := coords01) (evIdx := evIdx1) (odIdx := odIdx1)
    (by decide) (by decide) (by rw [isSelfDualSeq_iff]; decide)
    (by rw [isSelfDualSeq_iff]; decide) (by decide) hcols_Hev01 hcols_Hod01
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma pair2_props :
    IsBalancedSeedFamily 3 {decimationExamplePair2} ∧
      Function.Injective (win32 decimationExamplePair2.1 decimationExamplePair2.2) :=
  pair3_window_properties (S₁ := decimationExamplePair2.1) (S₂ := decimationExamplePair2.2)
    (Hev := H_ev23) (Hod := H_od23) (coords := coords23) (evIdx := evIdx2) (odIdx := odIdx2)
    (by decide) (by decide) (by rw [isSelfDualSeq_iff]; decide)
    (by rw [isSelfDualSeq_iff]; decide) (by decide) hcols_Hev23 hcols_Hod23
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma pair3_props :
    IsBalancedSeedFamily 3 {decimationExamplePair3} ∧
      Function.Injective (win32 decimationExamplePair3.1 decimationExamplePair3.2) :=
  pair3_window_properties (S₁ := decimationExamplePair3.1) (S₂ := decimationExamplePair3.2)
    (Hev := H_ev23) (Hod := H_od23) (coords := coords23) (evIdx := evIdx3) (odIdx := odIdx3)
    (by decide) (by decide) (by rw [isSelfDualSeq_iff]; decide)
    (by rw [isSelfDualSeq_iff]; decide) (by decide) hcols_Hev23 hcols_Hod23
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The base `r = 3` pair `{baseSeqPair0}` is a valid balanced seed family of level `3`. -/
theorem isBalancedSeedFamily_baseSeqPair0 : IsBalancedSeedFamily 3 {baseSeqPair0} :=
  pair0_props.1

/-- The length-`8` window code of `baseSeqPair0` is a balanced NP1CC. -/
theorem isBalancedNP1CC_baseSeqPair0 : IsBalancedNP1CC (seedWindowCode 3 {baseSeqPair0}) :=
  pair0_props.1.2.2.2.2

/-- The three decimation example pairs each yield a balanced NP1CC of length `8`. -/
theorem isBalancedNP1CC_decimationExamples :
    IsBalancedNP1CC (seedWindowCode 3 {decimationExamplePair1}) ∧
    IsBalancedNP1CC (seedWindowCode 3 {decimationExamplePair2}) ∧
    IsBalancedNP1CC (seedWindowCode 3 {decimationExamplePair3}) :=
  ⟨pair1_props.1.2.2.2.2, pair2_props.1.2.2.2.2, pair3_props.1.2.2.2.2⟩

private lemma win32_code_eq (p : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2)) :
    seedWindowCode 3 {p} = Set.range (win32 p.1 p.2) := by
  ext w; simp only [seedWindowCode_def, Set.mem_range]
  refine ⟨fun ⟨⟨q, b, s⟩, hw⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · have hq : q.1 = p := Finset.mem_singleton.mp q.2
    have hs16 : s.val < 16 := s.isLt
    let idx : Fin 32 := ⟨(if b then 0 else 16) + s.val, by cases b <;> simp <;> omega⟩
    refine ⟨idx, ?_⟩
    rw [← hw]; ext j
    by_cases hb : b = true
    · simp [idx, hb, win32, seedWindowMap_apply, hq, hs16, Nat.mod_eq_of_lt hs16]
    · simp only [idx, hb, Bool.false_eq_true, ↓reduceIte, win32, seedWindowMap_apply, hq]
      rw [ite_eq_right_iff.mpr (by intro h; omega)]
      exact congrArg p.2 (Fin.ext (by dsimp; congr 1; omega))
  · refine ⟨(⟨p, Finset.mem_singleton_self _⟩, decide (t.val < 16),
      ⟨t.val % 16, Nat.mod_lt _ (by decide)⟩), ?_⟩
    rw [← ht]; ext j; simp only [seedWindowMap_apply, win32]
    by_cases ht16 : t.val < 16 <;> simp [ht16]

private lemma win32_disjoint {p q : (Fin 16 → ZMod 2) × (Fin 16 → ZMod 2)}
    (coords : Fin 4 → Fin 8) (evIdx odIdx : Fin 16 → Fin 32)
    (hsplit : ∀ s : Fin 32,
      (if ∑ j, win32 q.1 q.2 s j = 0 then evIdx else odIdx) (pack4 coords (win32 q.1 q.2 s)) = s)
    (hne : ∀ t : Fin 32, win32 p.1 p.2 t ≠
      win32 q.1 q.2 ((if ∑ j, win32 p.1 p.2 t j = 0 then evIdx else odIdx)
        (pack4 coords (win32 p.1 p.2 t)))) :
    Disjoint (seedWindowCode 3 {p}) (seedWindowCode 3 {q}) := by
  rw [win32_code_eq, win32_code_eq, Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
  have hsp := hsplit s; rw [hs] at hsp; exact hne t (hsp ▸ hs.symm)

/-- **Disjointness and affine decimation identities for the four `r = 3` examples**
(`main.tex` lines 1593–1607). -/
theorem decimationExamples_disjoint_and_decimation :
    Disjoint (seedWindowCode 3 {baseSeqPair0}) (seedWindowCode 3 {decimationExamplePair1}) ∧
    Disjoint (seedWindowCode 3 {baseSeqPair0}) (seedWindowCode 3 {decimationExamplePair2}) ∧
    Disjoint (seedWindowCode 3 {baseSeqPair0}) (seedWindowCode 3 {decimationExamplePair3}) ∧
    Disjoint (seedWindowCode 3 {decimationExamplePair1})
      (seedWindowCode 3 {decimationExamplePair2}) ∧
    Disjoint (seedWindowCode 3 {decimationExamplePair1})
      (seedWindowCode 3 {decimationExamplePair3}) ∧
    Disjoint (seedWindowCode 3 {decimationExamplePair2})
      (seedWindowCode 3 {decimationExamplePair3}) ∧
    (∀ k : Fin 16,
      decimationExamplePair1.1 k =
        baseSeqPair0.1 ⟨(15 * k.val + 14) % 16, Nat.mod_lt _ (by decide)⟩ ∧
      decimationExamplePair1.2 k =
        baseSeqPair0.2 ⟨(15 * k.val + 14) % 16, Nat.mod_lt _ (by decide)⟩) ∧
    (∀ k : Fin 16,
      decimationExamplePair2.1 k =
        baseSeqPair0.1 ⟨(13 * k.val + 12) % 16, Nat.mod_lt _ (by decide)⟩ ∧
      decimationExamplePair2.2 k =
        baseSeqPair0.2 ⟨(13 * k.val + 12) % 16, Nat.mod_lt _ (by decide)⟩) ∧
    (∀ k : Fin 16,
      decimationExamplePair3.1 k =
        baseSeqPair0.1 ⟨(5 * k.val + 12) % 16, Nat.mod_lt _ (by decide)⟩ ∧
      decimationExamplePair3.2 k =
        baseSeqPair0.2 ⟨(5 * k.val + 12) % 16, Nat.mod_lt _ (by decide)⟩) :=
  ⟨win32_disjoint coords01 evIdx1 odIdx1 (by decide) (by decide),
   win32_disjoint coords23 evIdx2 odIdx2 (by decide) (by decide),
   win32_disjoint coords23 evIdx3 odIdx3 (by decide) (by decide),
   win32_disjoint coords23 evIdx2 odIdx2 (by decide) (by decide),
   win32_disjoint coords23 evIdx3 odIdx3 (by decide) (by decide),
   win32_disjoint coords23 evIdx3 odIdx3 (by decide) (by decide),
   by decide, by decide, by decide⟩

end BaseAndDecimationExamples

/-! ### 2. Recursive family and existence of balanced NP1CCs for all `r ≥ 3` -/

section ExistenceForAllR

/-- Recursive family of self-dual sequence pairs at depth `d` (length `2 ^ (d + 4)`). -/
def balancedSeedFamilyAux : (d : ℕ) →
    Finset ((Fin (2 ^ (d + 4)) → ZMod 2) × (Fin (2 ^ (d + 4)) → ZMod 2))
  | 0 => {baseSeqPair0}
  | d + 1 => nextBalancedSeedFamily (d + 3) (balancedSeedFamilyAux d)

theorem isBalancedSeedFamily_balancedSeedFamilyAux (d : ℕ) :
    IsBalancedSeedFamily (d + 3) (balancedSeedFamilyAux d) := by
  induction d with
  | zero => exact isBalancedSeedFamily_baseSeqPair0
  | succ d ih => exact lem_balanced_code ih

private lemma isBalancedSeedFamily_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {P : Finset ((Fin (2 ^ (k₁ + 1)) → ZMod 2) × (Fin (2 ^ (k₁ + 1)) → ZMod 2))}
    (hP : IsBalancedSeedFamily k₁ P) :
    IsBalancedSeedFamily k₂ (P.image fun p ↦
      (p.1 ∘ Fin.cast (by rw [hk]), p.2 ∘ Fin.cast (by rw [hk]))) := by
  classical
  subst hk
  have hid : (P.image fun p ↦ (p.1 ∘ Fin.cast rfl, p.2 ∘ Fin.cast rfl)) = P := by
    ext p; simp only [Finset.mem_image]
    refine ⟨fun ⟨q, hq, h⟩ ↦ ?_, fun hp ↦ ⟨p, hp, rfl⟩⟩
    have hq' : (q.1 ∘ Fin.cast rfl, q.2 ∘ Fin.cast rfl) = q := rfl
    rwa [← h, hq']
  rwa [hid]

/-- Balanced seed family of length-`2 ^ (r + 1)` self-dual sequence pairs for any `r ≥ 3`. -/
def balancedSeedFamily (r : ℕ) (hr : 3 ≤ r) :
    Finset ((Fin (2 ^ (r + 1)) → ZMod 2) × (Fin (2 ^ (r + 1)) → ZMod 2)) :=
  let h : 2 ^ (r + 1) = 2 ^ ((r - 3) + 4) := by congr 1; omega
  (balancedSeedFamilyAux (r - 3)).image fun p ↦
    (p.1 ∘ Fin.cast h, p.2 ∘ Fin.cast h)

/-- `balancedSeedFamily r hr` is a valid balanced seed family of level `r`. -/
theorem isBalancedSeedFamily_balancedSeedFamily {r : ℕ} (hr : 3 ≤ r) :
    IsBalancedSeedFamily r (balancedSeedFamily r hr) :=
  isBalancedSeedFamily_cast (by omega : r - 3 + 3 = r)
    (isBalancedSeedFamily_balancedSeedFamilyAux (r - 3))

/-- **Existence of balanced NP1CCs for all `r ≥ 3`**: for every `r ≥ 3`, there exist both
zeroed and non-zeroed balanced NP1CCs of length `2 ^ r`. -/
theorem exists_balancedNP1CC {r : ℕ} (hr : 3 ≤ r) :
    (∃ C₀ : Set (Fin (2 ^ r) → ZMod 2), IsZeroedCode C₀ ∧ IsBalancedNP1CC C₀) ∧
      (∃ C₁ : Set (Fin (2 ^ r) → ZMod 2), ¬ IsZeroedCode C₁ ∧ IsBalancedNP1CC C₁) := by
  let P := balancedSeedFamily r hr
  have hP : IsBalancedSeedFamily r P := isBalancedSeedFamily_balancedSeedFamily hr
  have hC : IsBalancedNP1CC (seedWindowCode r P) := hP.2.2.2.2
  obtain ⟨c, hc⟩ := hC.isNP1CC.nonempty
  let C₀ := translateCode c (seedWindowCode r P)
  have hC₀_zero : IsZeroedCode C₀ := isZeroedCode_translateCode_iff.mpr hc
  have hC₀_bal : IsBalancedNP1CC C₀ := (isBalancedNP1CC_translateCode_iff c _).mpr hC
  have hex_not : ∃ e : Fin (2 ^ r) → ZMod 2, e ∉ C₀ := by
    by_contra hall; push Not at hall
    have huniv : C₀ = Set.univ := Set.eq_univ_iff_forall.mpr hall
    obtain ⟨r', _, hn', hcard'⟩ := hC₀_bal.isNP1CC.exists_params
    have hrr' : r' = r := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (hn'.symm.trans (Fintype.card_fin (2 ^ r)))
    rw [hrr', huniv, Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard'
    have hpow := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard'
    have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
    omega
  obtain ⟨e, he⟩ := hex_not
  exact ⟨⟨C₀, hC₀_zero, hC₀_bal⟩,
    ⟨translateCode e C₀, fun h0 ↦ he (isZeroedCode_translateCode_iff.mp h0),
      (isBalancedNP1CC_translateCode_iff e C₀).mpr hC₀_bal⟩⟩

end ExistenceForAllR

/-! ### 3. Explicit `r = 4` doubling example (`lines 1776–1802`) -/

section R4Example

private def vec32OfList (l : List (ZMod 2)) (hl : l.length = 32) : Fin 32 → ZMod 2 :=
  fun j ↦ l[j.val]'(by omega)

private def vec8OfList (l : List (ZMod 2)) (hl : l.length = 8) : Fin 8 → ZMod 2 :=
  fun j ↦ l[j.val]'(by omega)

private def pair32OfLists (l₁ l₂ : List (ZMod 2)) (h₁ : l₁.length = 32)
    (h₂ : l₂.length = 32) : (Fin 32 → ZMod 2) × (Fin 32 → ZMod 2) :=
  (vec32OfList l₁ h₁, vec32OfList l₂ h₂)

/-- Lexicographic-prefix test vector `V₁` for the `r = 4` doubling example
(`main.tex` lines 1787–1799). -/
def r4_V1 : Fin 8 → ZMod 2 := vec8OfList [0, 0, 0, 0, 0, 0, 0, 0] rfl
/-- Lexicographic-prefix test vector `V₂` for the `r = 4` doubling example. -/
def r4_V2 : Fin 8 → ZMod 2 := vec8OfList [0, 0, 0, 0, 0, 0, 1, 1] rfl
/-- Lexicographic-prefix test vector `V₃` for the `r = 4` doubling example. -/
def r4_V3 : Fin 8 → ZMod 2 := vec8OfList [0, 0, 0, 0, 0, 1, 0, 1] rfl
/-- Lexicographic-prefix test vector `V₄` for the `r = 4` doubling example. -/
def r4_V4 : Fin 8 → ZMod 2 := vec8OfList [0, 0, 0, 0, 0, 1, 1, 0] rfl
/-- Lexicographic-prefix test vector `V₅` for the `r = 4` doubling example. -/
def r4_V5 : Fin 8 → ZMod 2 := vec8OfList [0, 0, 0, 0, 1, 0, 0, 1] rfl
/-- Lexicographic-prefix test vector `V₆` for the `r = 4` doubling example. -/
def r4_V6 : Fin 8 → ZMod 2 := vec8OfList [0, 0, 0, 0, 1, 0, 1, 0] rfl
/-- Lexicographic-prefix test vector `V₇` for the `r = 4` doubling example. -/
def r4_V7 : Fin 8 → ZMod 2 := vec8OfList [0, 0, 0, 0, 1, 1, 0, 0] rfl
/-- Lexicographic-prefix test vector `V₈` for the `r = 4` doubling example. -/
def r4_V8 : Fin 8 → ZMod 2 := vec8OfList [0, 0, 0, 0, 1, 1, 1, 1] rfl
/-- Lexicographic-prefix test vector `V₆₀` for the `r = 4` doubling example. -/
def r4_V60 : Fin 8 → ZMod 2 := vec8OfList [0, 1, 1, 1, 0, 1, 1, 1] rfl
/-- Lexicographic-prefix test vector `V₆₂` for the `r = 4` doubling example. -/
def r4_V62 : Fin 8 → ZMod 2 := vec8OfList [0, 1, 1, 1, 1, 0, 1, 1] rfl
/-- Lexicographic-prefix test vector `V₆₃` for the `r = 4` doubling example. -/
def r4_V63 : Fin 8 → ZMod 2 := vec8OfList [0, 1, 1, 1, 1, 1, 0, 1] rfl
/-- Lexicographic-prefix test vector `V₆₄` for the `r = 4` doubling example. -/
def r4_V64 : Fin 8 → ZMod 2 := vec8OfList [0, 1, 1, 1, 1, 1, 1, 0] rfl

/-- Displayed `r = 4` sequence pair `P₁` (`main.tex` lines 1787–1799). -/
def r4_P1 := pair32OfLists
  [0,0,0,0,0,0,0,0, 0,0,0,1,1,0,1,1, 1,1,1,1,1,1,1,1, 1,1,1,0,0,1,0,0]
  [0,0,0,0,0,0,0,0, 0,0,0,1,1,0,1,0, 1,1,1,1,1,1,1,1, 1,1,1,0,0,1,0,1] rfl rfl
/-- Displayed `r = 4` sequence pair `P₂`. -/
def r4_P2 := pair32OfLists
  [0,0,0,0,0,0,1,1, 0,0,0,1,1,0,0,0, 1,1,1,1,1,1,0,0, 1,1,1,0,0,1,1,1]
  [0,0,0,0,0,0,1,1, 0,0,0,1,1,0,0,1, 1,1,1,1,1,1,0,0, 1,1,1,0,0,1,1,0] rfl rfl
/-- Displayed `r = 4` sequence pair `P₃`. -/
def r4_P3 := pair32OfLists
  [0,0,0,0,0,1,0,1, 0,0,0,1,1,1,1,0, 1,1,1,1,1,0,1,0, 1,1,1,0,0,0,0,1]
  [0,0,0,0,0,1,0,1, 0,0,0,1,1,1,1,1, 1,1,1,1,1,0,1,0, 1,1,1,0,0,0,0,0] rfl rfl
/-- Displayed `r = 4` sequence pair `P₄`. -/
def r4_P4 := pair32OfLists
  [0,0,0,0,0,1,1,0, 0,0,0,1,1,1,0,1, 1,1,1,1,1,0,0,1, 1,1,1,0,0,0,1,0]
  [0,0,0,0,0,1,1,0, 0,0,0,1,1,1,0,0, 1,1,1,1,1,0,0,1, 1,1,1,0,0,0,1,1] rfl rfl
/-- Displayed `r = 4` sequence pair `P₅`. -/
def r4_P5 := pair32OfLists
  [0,0,0,0,1,0,0,1, 0,0,0,1,0,0,1,0, 1,1,1,1,0,1,1,0, 1,1,1,0,1,1,0,1]
  [0,0,0,0,1,0,0,1, 0,0,0,1,0,0,1,1, 1,1,1,1,0,1,1,0, 1,1,1,0,1,1,0,0] rfl rfl
/-- Displayed `r = 4` sequence pair `P₆`. -/
def r4_P6 := pair32OfLists
  [0,0,0,0,1,0,1,0, 0,0,0,1,0,0,0,1, 1,1,1,1,0,1,0,1, 1,1,1,0,1,1,1,0]
  [0,0,0,0,1,0,1,0, 0,0,0,1,0,0,0,0, 1,1,1,1,0,1,0,1, 1,1,1,0,1,1,1,1] rfl rfl
/-- Displayed `r = 4` sequence pair `P₇`. -/
def r4_P7 := pair32OfLists
  [0,0,0,0,1,1,0,0, 0,0,0,1,0,1,1,1, 1,1,1,1,0,0,1,1, 1,1,1,0,1,0,0,0]
  [0,0,0,0,1,1,0,0, 0,0,0,1,0,1,1,0, 1,1,1,1,0,0,1,1, 1,1,1,0,1,0,0,1] rfl rfl
/-- Displayed `r = 4` sequence pair `P₈`. -/
def r4_P8 := pair32OfLists
  [0,0,0,0,1,1,1,1, 0,0,0,1,0,1,0,0, 1,1,1,1,0,0,0,0, 1,1,1,0,1,0,1,1]
  [0,0,0,0,1,1,1,1, 0,0,0,1,0,1,0,1, 1,1,1,1,0,0,0,0, 1,1,1,0,1,0,1,0] rfl rfl
/-- Displayed `r = 4` sequence pair `P₆₀` (`\cP_{61}` in `main.tex`). -/
def r4_P60 := pair32OfLists
  [0,1,1,1,0,1,1,1, 0,1,1,0,1,1,0,0, 1,0,0,0,1,0,0,0, 1,0,0,1,0,0,1,1]
  [0,1,1,1,0,1,1,1, 0,1,1,0,1,1,0,1, 1,0,0,0,1,0,0,0, 1,0,0,1,0,0,1,0] rfl rfl
/-- Displayed `r = 4` sequence pair `P₆₂`. -/
def r4_P62 := pair32OfLists
  [0,1,1,1,1,0,1,1, 0,1,1,0,0,0,0,0, 1,0,0,0,0,1,0,0, 1,0,0,1,1,1,1,1]
  [0,1,1,1,1,0,1,1, 0,1,1,0,0,0,0,1, 1,0,0,0,0,1,0,0, 1,0,0,1,1,1,1,0] rfl rfl
/-- Displayed `r = 4` sequence pair `P₆₃`. -/
def r4_P63 := pair32OfLists
  [0,1,1,1,1,1,0,1, 0,1,1,0,0,1,1,0, 1,0,0,0,0,0,1,0, 1,0,0,1,1,0,0,1]
  [0,1,1,1,1,1,0,1, 0,1,1,0,0,1,1,1, 1,0,0,0,0,0,1,0, 1,0,0,1,1,0,0,0] rfl rfl
/-- Displayed `r = 4` sequence pair `P₆₄`. -/
def r4_P64 := pair32OfLists
  [0,1,1,1,1,1,1,0, 0,1,1,0,0,1,0,1, 1,0,0,0,0,0,0,1, 1,0,0,1,1,0,1,0]
  [0,1,1,1,1,1,1,0, 0,1,1,0,0,1,0,0, 1,0,0,0,0,0,0,1, 1,0,0,1,1,0,1,1] rfl rfl

private def vec64ToE (u : Fin 64) : Fin 8 → ZMod 2 :=
  let b (k : ℕ) : ZMod 2 := ((u.val / 2 ^ (5 - k)) % 2 : ℕ)
  fun j ↦ match j with
    | 0 => 0
    | 1 => b 0 | 2 => b 1 | 3 => b 2 | 4 => b 3 | 5 => b 4 | 6 => b 5
    | 7 => b 0 + b 1 + b 2 + b 3 + b 4 + b 5

/-- Binary integer encoding of an `8`-bit prefix word (MSB at index `0`) for lexicographic order. -/
def lexBitVal (V : Fin 8 → ZMod 2) : ℕ :=
  ∑ j : Fin 8, (V j).val * 2 ^ (7 - j.val)

private lemma lexBitVal_vec64ToE :
    ∀ u : Fin 64, lexBitVal (vec64ToE u) = 2 * u.val + (vec64ToE u 7).val := by
  decide

private lemma lexBitVal_strictMono :
    ∀ u₁ u₂ : Fin 64, u₁ < u₂ → lexBitVal (vec64ToE u₁) < lexBitVal (vec64ToE u₂) := by
  intro u₁ u₂ hu
  have h1 := lexBitVal_vec64ToE u₁; have h2 := lexBitVal_vec64ToE u₂
  have hlt := (vec64ToE u₁ 7).val_lt; have hlt2 := (vec64ToE u₂ 7).val_lt; omega

private lemma vec64_surj {V : Fin 8 → ZMod 2} (hV : V ∈ evenPrefixZeroSet 8) :
    ∃ u : Fin 64, vec64ToE u = V := by
  let u : Fin 64 := ⟨(V 1).val * 32 + (V 2).val * 16 + (V 3).val * 8 +
    (V 4).val * 4 + (V 5).val * 2 + (V 6).val, by
    have := (V 1).val_lt; have := (V 2).val_lt; have := (V 3).val_lt
    have := (V 4).val_lt; have := (V 5).val_lt; have := (V 6).val_lt; omega⟩
  have hcast : ∀ a : ZMod 2, ((a.val : ℕ) : ZMod 2) = a := by decide
  have hsum := (even_hnorm_iff_sum V).mp hV.2
  rw [Fin.sum_univ_eight, hV.1, zero_add] at hsum
  have h7 : V 7 = V 1 + V 2 + V 3 + V 4 + V 5 + V 6 := by
    generalize V 1 = a₁ at hsum ⊢; generalize V 2 = a₂ at hsum ⊢
    generalize V 3 = a₃ at hsum ⊢; generalize V 4 = a₄ at hsum ⊢
    generalize V 5 = a₅ at hsum ⊢; generalize V 6 = a₆ at hsum ⊢
    generalize V 7 = a₇ at hsum ⊢
    revert a₁ a₂ a₃ a₄ a₅ a₆ a₇ hsum; decide
  have hlt1 := (V 1).val_lt; have hlt2 := (V 2).val_lt; have hlt3 := (V 3).val_lt
  have hlt4 := (V 4).val_lt; have hlt5 := (V 5).val_lt; have hlt6 := (V 6).val_lt
  have hb1 : (u.val / 32) % 2 = (V 1).val := by dsimp [u]; omega
  have hb2 : (u.val / 16) % 2 = (V 2).val := by dsimp [u]; omega
  have hb3 : (u.val / 8) % 2 = (V 3).val := by dsimp [u]; omega
  have hb4 : (u.val / 4) % 2 = (V 4).val := by dsimp [u]; omega
  have hb5 : (u.val / 2) % 2 = (V 5).val := by dsimp [u]; omega
  have hb6 : (u.val / 1) % 2 = (V 6).val := by dsimp [u]; omega
  refine ⟨u, funext fun j ↦ ?_⟩
  fin_cases j
  · exact hV.1.symm
  · dsimp [vec64ToE]; rw [hb1]; exact hcast (V 1)
  · dsimp [vec64ToE]; rw [hb2]; exact hcast (V 2)
  · dsimp [vec64ToE]; rw [hb3]; exact hcast (V 3)
  · dsimp [vec64ToE]; rw [hb4]; exact hcast (V 4)
  · dsimp [vec64ToE]; rw [hb5]; exact hcast (V 5)
  · dsimp [vec64ToE]; rw [hb6]; exact hcast (V 6)
  · dsimp [vec64ToE]
    rw [hb1, hb2, hb3, hb4, hb5, hb6, hcast, hcast, hcast, hcast, hcast, hcast]; exact h7.symm

private lemma vec64_mem {u : Fin 64} : vec64ToE u ∈ evenPrefixZeroSet 8 := by
  refine ⟨rfl, (even_hnorm_iff_sum _).mpr ?_⟩
  rw [Fin.sum_univ_eight]; dsimp [vec64ToE]
  have hz : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ZMod 2,
      0 + a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) = 0 := by decide
  exact hz _ _ _ _ _ _

private lemma lexRank_eq {V : Fin 8 → ZMod 2} {k : Fin 64} (hVk : V = vec64ToE k) :
    Nat.card ↥{W ∈ evenPrefixZeroSet 8 | lexBitVal W ≤ lexBitVal V} = k.val + 1 := by
  classical
  subst hVk
  have heq : {W ∈ evenPrefixZeroSet 8 | lexBitVal W ≤ lexBitVal (vec64ToE k)} =
      Set.range (fun i : Fin (k.val + 1) ↦ vec64ToE ⟨i.1, by omega⟩) := by
    ext W; simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun ⟨hW, hle⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := vec64_surj hW
      have hu : u ≤ k := by
        by_contra hgt; exact absurd (lexBitVal_strictMono k u (not_le.mp hgt)) (not_lt.mpr hle)
      exact ⟨⟨u.val, by omega⟩, rfl⟩
    · subst hi; refine ⟨vec64_mem, ?_⟩
      rcases (show i.val < k.val ∨ i.val = k.val by omega) with hlt | heq
      · exact (lexBitVal_strictMono ⟨i.val, by omega⟩ k hlt).le
      · rw [show (⟨i.val, by omega⟩ : Fin 64) = k from Fin.ext heq]
  rw [heq, Nat.card_range_of_injective (fun i₁ i₂ h ↦ Fin.ext <| by
    have hlt := i₁.isLt; have hlt2 := i₂.isLt
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h12 | h21
    · exact (lexBitVal_strictMono ⟨i₁.1, by omega⟩ ⟨i₂.1, by omega⟩ h12).ne (congrArg lexBitVal h)
    · exact (lexBitVal_strictMono ⟨i₂.1, by omega⟩ ⟨i₁.1, by omega⟩ h21).ne
        (congrArg lexBitVal h.symm)), Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma mem_next_of_V {V : Fin 8 → ZMod 2} (hV0 : V 0 = 0) (hVs : ∑ j, V j = 0) :
    doublePowPair 3 baseSeqPair0 V ∈ nextBalancedSeedFamily 3 {baseSeqPair0} :=
  mem_nextBalancedSeedFamily.mpr ⟨baseSeqPair0, Finset.mem_singleton_self _, V,
    ⟨hV0, (even_hnorm_iff_sum V).mpr hVs⟩, rfl⟩

/-- **Verification of the `r = 4` example (`main.tex` lines 1776–1802)**:
`nextBalancedSeedFamily 3 {baseSeqPair0}` has cardinality `64` and contains all twelve displayed
pairs `P₁..P₈, P₆₀, P₆₂..P₆₄` at their exact lexicographic ranks (`P₆₀` matching the paper's
`\cP_{61}` display). -/
theorem r4_example_entries :
    (nextBalancedSeedFamily 3 {baseSeqPair0}).card = 64 ∧
    r4_P1 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P2 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P3 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P4 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P5 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P6 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P7 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P8 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P60 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P62 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P63 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    r4_P64 ∈ nextBalancedSeedFamily 3 {baseSeqPair0} ∧
    Nat.card ↥{W ∈ evenPrefixZeroSet 8 | lexBitVal W ≤ lexBitVal r4_V1} = 1 ∧
    Nat.card ↥{W ∈ evenPrefixZeroSet 8 | lexBitVal W ≤ lexBitVal r4_V8} = 8 ∧
    Nat.card ↥{W ∈ evenPrefixZeroSet 8 | lexBitVal W ≤ lexBitVal r4_V60} = 60 ∧
    Nat.card ↥{W ∈ evenPrefixZeroSet 8 | lexBitVal W ≤ lexBitVal r4_V62} = 62 ∧
    Nat.card ↥{W ∈ evenPrefixZeroSet 8 | lexBitVal W ≤ lexBitVal r4_V63} = 63 ∧
    Nat.card ↥{W ∈ evenPrefixZeroSet 8 | lexBitVal W ≤ lexBitVal r4_V64} = 64 := by
  have hcard : (nextBalancedSeedFamily 3 {baseSeqPair0}).card = 64 := by
    simpa using card_nextBalancedSeedFamily isBalancedSeedFamily_baseSeqPair0
  have hP1 : doublePowPair 3 baseSeqPair0 r4_V1 = r4_P1 := by decide
  have hP2 : doublePowPair 3 baseSeqPair0 r4_V2 = r4_P2 := by decide
  have hP3 : doublePowPair 3 baseSeqPair0 r4_V3 = r4_P3 := by decide
  have hP4 : doublePowPair 3 baseSeqPair0 r4_V4 = r4_P4 := by decide
  have hP5 : doublePowPair 3 baseSeqPair0 r4_V5 = r4_P5 := by decide
  have hP6 : doublePowPair 3 baseSeqPair0 r4_V6 = r4_P6 := by decide
  have hP7 : doublePowPair 3 baseSeqPair0 r4_V7 = r4_P7 := by decide
  have hP8 : doublePowPair 3 baseSeqPair0 r4_V8 = r4_P8 := by decide
  have hP60 : doublePowPair 3 baseSeqPair0 r4_V60 = r4_P60 := by decide
  have hP62 : doublePowPair 3 baseSeqPair0 r4_V62 = r4_P62 := by decide
  have hP63 : doublePowPair 3 baseSeqPair0 r4_V63 = r4_P63 := by decide
  have hP64 : doublePowPair 3 baseSeqPair0 r4_V64 = r4_P64 := by decide
  exact ⟨hcard,
    hP1 ▸ mem_next_of_V (by decide) (by decide),
    hP2 ▸ mem_next_of_V (by decide) (by decide),
    hP3 ▸ mem_next_of_V (by decide) (by decide),
    hP4 ▸ mem_next_of_V (by decide) (by decide),
    hP5 ▸ mem_next_of_V (by decide) (by decide),
    hP6 ▸ mem_next_of_V (by decide) (by decide),
    hP7 ▸ mem_next_of_V (by decide) (by decide),
    hP8 ▸ mem_next_of_V (by decide) (by decide),
    hP60 ▸ mem_next_of_V (by decide) (by decide),
    hP62 ▸ mem_next_of_V (by decide) (by decide),
    hP63 ▸ mem_next_of_V (by decide) (by decide),
    hP64 ▸ mem_next_of_V (by decide) (by decide),
    lexRank_eq (k := 0) (by decide),
    lexRank_eq (k := 7) (by decide),
    lexRank_eq (k := 59) (by decide),
    lexRank_eq (k := 61) (by decide),
    lexRank_eq (k := 62) (by decide),
    lexRank_eq (k := 63) (by decide)⟩

end R4Example

end Papers.arxiv_2405_00258
