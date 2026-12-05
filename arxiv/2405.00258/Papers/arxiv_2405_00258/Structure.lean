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

public import Papers.arxiv_2405_00258.Basic

/-!
# Structure of Nearly Perfect 1-Covering Codes

This module formalizes Section II and Erratum 1 of Boruchovsky, Etzion, and
Roth, *On Nearly Perfect Covering Codes* (`main.tex`), on canonical
`TauCeti` and `PaperLib` carriers:

1. **Over-covering equality, midwords, and radius-`1` covering counts**:
   `lem_cover_ball_x`, `cor_cover_nonC`, and `IsMidword`.
2. **Radius-`2` ball intersections at non-codewords and codewords**:
   `thm_radius2`, `two_mul_card_hammingBall_two_inter`,
   `thm_cov_pairs_tri`, `thm_cov_pairs_tri_nat`,
   `lem_noD3`, and `thm_adjacent_codewords`.
3. **Unique partners, capsules, partner partitions, and doubly covered words**:
   `existsUnique_partner`, `partner`,
   `capsule`, `existsUnique_partner_partition`,
   `cor_pair_parts`, `thm_covered_twice`, and
   `covered_twice_iff_isMidword_or_typeI`.
4. **Sufficient conditions for NP1CCs and Erratum 1**:
   `erratum_cor_nearly_part_disproof`, `cor_nearly_part`,
   `cor_sufficient`, and concrete intended-domain witnesses
   `structure_witness_linearTypeACode_two` and
   `structure_witness_linearTypeBCode_two`.

## Main declarations

* `lem_cover_ball_x`, `cor_cover_nonC`,
  `IsMidword`, `isMidword_def`, `isMidword_iff`,
  `isMidword_translateCode_iff`.
* `two_mul_card_hammingBall_two_inter`, `thm_radius2`,
  `thm_cov_pairs_tri`, `thm_cov_pairs_tri_nat`,
  `lem_noD3`, `thm_adjacent_codewords`.
* `existsUnique_partner`, `partner`, `partner_def`,
  `partner_spec`, `partner_mem`, `partner_ne`,
  `hammingDist_partner_le_two`, `partner_partner`,
  `isPartner_iff_eq_partner`, `partner_translateCode`.
* `capsule`, `capsule_def`, `mem_capsule`,
  `capsule_comm`, `biUnion_pair_hammingBall_one`,
  `card_capsule`, `capsule_partner_disjoint`.
* `existsUnique_partner_partition`, `cor_pair_parts`,
  `thm_covered_twice`, `covered_twice_iff_isMidword_or_typeI`,
  `isMidword_iff_exists_typeIIPair`.
* `erratum_cor_nearly_part_disproof`, `cor_nearly_part`,
  `cor_sufficient`, `structure_witness_linearTypeACode_two`,
  `structure_witness_linearTypeBCode_two`.

## Source correspondence

* `main.tex` (`\label{sec:struct}`, lines 404–760):
  * `\label{lem:cover_ball_x}`, `\label{cor:cover_nonC}` (lines 432–463):
    `lem_cover_ball_x`, `cor_cover_nonC`, `IsMidword`.
  * `\label{thm:radius2}` (lines 472–533): `thm_radius2`, `two_mul_card_hammingBall_two_inter`.
  * `\label{thm:cov_pairs_tri}` (lines 539–548): `thm_cov_pairs_tri`, `thm_cov_pairs_tri_nat`.
  * `\label{lem:noD3}` (lines 550–592): `lem_noD3`.
  * `\label{thm:adjacent_codewords}` (lines 597–643): `thm_adjacent_codewords`.
  * `\label{cor:pair_parts}` (lines 645–669): `existsUnique_partner`, `partner`, `capsule`,
    `cor_pair_parts`.
  * `\label{thm:covered_twice}` (lines 671–697): `thm_covered_twice`,
    `covered_twice_iff_isMidword_or_typeI`.
  * `\label{cor:nearly_part}` (lines 702–716): `erratum_cor_nearly_part_disproof`,
    `cor_nearly_part` (with Erratum 1 repair).
  * `\label{cor:sufficient}` (lines 718–760): `cor_sufficient`.

## Formalization Notes

* **Erratum 1 (`\label{cor:nearly_part}`, lines 702–716)**: The source statement omits the
  hypothesis `n ≥ 2` (equivalently `Even n` or `n = 2 ^ r` with `r ≥ 1`, required in the van Wee
  bound and in the definition of an NP1CC). At length `n = 1`, the full code
  `C = Set.univ : Set (Fin 1 → ZMod 2)` has even size `M = 2`, admits a partition
  `P = {({0, 1} : Finset (Fin 1 → ZMod 2))}` into `M / 2 = 1` pair at Hamming distance `1 ≤ 2`,
  and its single capsule covers and partitions `Fin 1 → ZMod 2`, yet `C` is not an NP1CC
  (`erratum_cor_nearly_part_disproof`). The repaired `cor_nearly_part` adds `2 ≤ Fintype.card ι`.
* **Minor typographical typo (line 662)**: The capsule of a partner pair `{c, c'}` is written
  `\Ball_1(\bldc) \cup \Ball_2(\bldc')` instead of `\Ball_1(\bldc) \cup \Ball_1(\bldc')`
  (cf. line 743 and its cardinality `2n`).
-/

@[expose] public section

namespace Papers.arxiv_2405_00258

open InformationTheory TauCeti Finset Function Set

/-! ### Elementary binary and counting helpers -/

section Helpers

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by revert a; decide
private lemma zmod2_ne_zero_iff {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by revert a; decide
private lemma zmod2_pi_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)
private lemma zmod2_pi_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmod2_add_self, zero_add]

private lemma hammingDist_zmod2_eq_hammingNorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm]; congr 1; ext i
  rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, zmod2_neg_eq]

private lemma hammingDist_add_left_zmod2 {ι : Type*} [Fintype ι] (e x y : ι → ZMod 2) :
    hammingDist (e + x) (e + y) = hammingDist x y := by
  rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]; congr 1; abel

private lemma hammingNorm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single i (1 : ZMod 2) : ι → ZMod 2) = 1 := by
  simpa using (hammingDist_eq_one_iff_exists_single (0 : ι → ZMod 2)
    (Pi.single i (1 : ZMod 2))).mpr ⟨i, by simp⟩

private lemma hammingNorm_single_add_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    hammingNorm ((Pi.single i (1 : ZMod 2) : ι → ZMod 2) + Pi.single j 1) = 2 := by
  let v : ι → ZMod 2 := Pi.single i 1 + Pi.single j 1
  have hfilt : (Finset.univ.filter fun k : ι ↦ v k ≠ 0) = {i, j} := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [v, Pi.single_apply, hki, hkj, hij, hij.symm]
  change hammingNorm v = 2; rw [hammingNorm, hfilt, Finset.card_pair hij]

private lemma card_univ_pi_zmod2 {ι : Type*} [Fintype ι] [Fintype (ι → ZMod 2)] :
    (Finset.univ : Finset (ι → ZMod 2)).card = 2 ^ Fintype.card ι := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card]

private lemma card_hammingBall_one {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    (hammingBall x 1).card = Fintype.card ι + 1 := by
  rw [card_hammingBall, ZMod.card, hammingBallVolume_def, Finset.sum_range_succ,
    Finset.sum_range_one]; simp [add_comm]

private lemma natCard_inter_hammingBall_eq {ι : Type*} [Fintype ι] {C : Set (ι → ZMod 2)}
    {CF : Finset (ι → ZMod 2)} (hCF : (CF : Set (ι → ZMod 2)) = C) (x : ι → ZMod 2) (r : ℕ) :
    Nat.card ↥((hammingBall x r : Set (ι → ZMod 2)) ∩ C) = (hammingBall x r ∩ CF).card := by
  rw [← hCF, ← Finset.coe_inter, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma two_le_natCard_of_pair {α : Type*} [Finite α] {S : Set α} {a b : α}
    (hne : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) : 2 ≤ Nat.card S := by
  classical
  have := Fintype.ofFinite α
  have hsub : ({a, b} : Finset α) ⊆ S.toFinset := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Set.mem_toFinset.mpr ‹_›
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

private lemma sum_card_inter_hammingBall {ι : Type*} [Fintype ι] (r : ℕ)
    (S T : Finset (ι → ZMod 2)) :
    ∑ y ∈ S, (hammingBall y r ∩ T).card = ∑ c ∈ T, (S ∩ hammingBall c r).card := by
  calc ∑ y ∈ S, (hammingBall y r ∩ T).card
      = ∑ y ∈ S, ∑ c ∈ T, if c ∈ hammingBall y r then 1 else 0 := Finset.sum_congr rfl fun y _ ↦
        by rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    _ = ∑ c ∈ T, ∑ y ∈ S, if c ∈ hammingBall y r then 1 else 0 := Finset.sum_comm
    _ = ∑ c ∈ T, (S ∩ hammingBall c r).card := Finset.sum_congr rfl fun c _ ↦ by
        rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [mem_hammingBall, hammingDist_comm]

private lemma overCovering_coe_finset {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2))
    (S : Finset (ι → ZMod 2)) :
    overCovering C (S : Set (ι → ZMod 2)) =
      ∑ y ∈ S, ((Nat.card ↥((hammingBall y 1 : Set (ι → ZMod 2)) ∩ C) : ℤ) - 1) := by
  classical
  rw [overCovering_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  · exact Finset.sum_congr (by ext z; simp) fun y _ ↦ by
      rw [natCard_inter_hammingBall_eq (CF := C.toFinset) (by ext z; simp)]
  · congr 2; ext z; simp

private lemma card_inter_hammingBall_one_eq_two_of_dist_one_or_two {ι : Type*} [Fintype ι]
    {x c : ι → ZMod 2} (hdc : hammingDist x c = 1 ∨ hammingDist x c = 2) :
    (hammingBall x 1 ∩ hammingBall c 1).card = 2 := by
  classical
  rcases hdc with h1 | h2
  · obtain ⟨i, rfl⟩ := (hammingDist_eq_one_iff_exists_single x c).mp h1
    have hinter : hammingBall x 1 ∩ hammingBall (x + Pi.single i 1) 1 = {x, x + Pi.single i 1} := by
      ext y; simp only [Finset.mem_inter, mem_hammingBall, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hyx, hyc⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos (hammingDist x y) with h0 | _
        · exact Or.inl (hammingDist_eq_zero.mp h0).symm
        · obtain ⟨j, rfl⟩ := (hammingDist_eq_one_iff_exists_single x y).mp (by omega)
          by_cases hji : j = i; · exact Or.inr (hji ▸ rfl)
          have hd2 : hammingDist (x + Pi.single i 1) (x + Pi.single j 1) = 2 := by
            rw [hammingDist_add_left_zmod2, hammingDist_zmod2_eq_hammingNorm_add]
            exact hammingNorm_single_add_single (Ne.symm hji)
          omega
      · rcases h with rfl | rfl
        · refine ⟨by simp, ?_⟩
          rw [hammingDist_comm]; exact ((hammingDist_eq_one_iff_exists_single _ _).mpr ⟨i, rfl⟩).le
        · exact ⟨((hammingDist_eq_one_iff_exists_single _ _).mpr ⟨i, rfl⟩).le, by simp⟩
    have hne : x ≠ x + Pi.single i (1 : ZMod 2) := fun h ↦ by
      have hi := congrFun h i; simp only [Pi.add_apply, Pi.single_eq_same] at hi
      generalize x i = a at hi; fin_cases a <;> cases hi
    rw [hinter, Finset.card_pair hne]
  · rw [hammingDist_zmod2_eq_hammingNorm_add] at h2
    obtain ⟨i₁, i₂, hi₁₂, hsum⟩ := eq_single_add_single_of_hammingNorm_eq_two h2
    have hc_eq : c = x + (Pi.single i₁ (1 : ZMod 2) + Pi.single i₂ 1) := by
      have h' := congrArg (x + ·) hsum; rwa [zmod2_pi_add_cancel_left] at h'
    subst hc_eq
    have hinter : hammingBall x 1 ∩ hammingBall (x + (Pi.single i₁ 1 + Pi.single i₂ 1)) 1 =
        {x + Pi.single i₁ 1, x + Pi.single i₂ 1} := by
      ext y; simp only [Finset.mem_inter, mem_hammingBall, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hyx, hyc⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hxy_ne : x ≠ y := by
          rintro rfl
          have hd : hammingDist (x + (Pi.single i₁ 1 + Pi.single i₂ 1)) x = 2 := by
            rw [hammingDist_zmod2_eq_hammingNorm_add, add_comm, ← add_assoc, zmod2_pi_add_self,
              zero_add]; exact hammingNorm_single_add_single hi₁₂
          omega
        obtain ⟨j, rfl⟩ := (hammingDist_eq_one_iff_exists_single x y).mp
          (by have := hammingDist_pos.mpr hxy_ne; omega)
        by_cases hj1 : j = i₁; · exact Or.inl (hj1 ▸ rfl)
        by_cases hj2 : j = i₂; · exact Or.inr (hj2 ▸ rfl)
        let w : ι → ZMod 2 := Pi.single i₁ 1 + Pi.single i₂ 1 + Pi.single j 1
        have h3 : hammingNorm w = 3 := by
          have hfilt : (Finset.univ.filter fun k : ι ↦ w k ≠ 0) = {i₁, i₂, j} := by
            ext k; by_cases hk1 : k = i₁ <;> by_cases hk2 : k = i₂ <;> by_cases hk3 : k = j <;>
              simp [w, Pi.single_apply, hk1, hk2, hk3, hi₁₂, hi₁₂.symm, hj1, hj2,
                Ne.symm hj1, Ne.symm hj2]
          rw [hammingNorm, hfilt, Finset.card_insert_of_notMem (by simp [hi₁₂, Ne.symm hj1]),
            Finset.card_pair (Ne.symm hj2)]
        have hd3 : hammingDist (x + (Pi.single i₁ 1 + Pi.single i₂ 1)) (x + Pi.single j 1) = 3 := by
          rw [hammingDist_add_left_zmod2, hammingDist_zmod2_eq_hammingNorm_add]; exact h3
        omega
      · rcases h with rfl | rfl
        · refine ⟨((hammingDist_eq_one_iff_exists_single _ _).mpr ⟨i₁, rfl⟩).le, ?_⟩
          rw [hammingDist_add_left_zmod2, hammingDist_zmod2_eq_hammingNorm_add, add_right_comm,
            zmod2_pi_add_self, zero_add]; exact (hammingNorm_single_one i₂).le
        · refine ⟨((hammingDist_eq_one_iff_exists_single _ _).mpr ⟨i₂, rfl⟩).le, ?_⟩
          rw [hammingDist_add_left_zmod2, hammingDist_zmod2_eq_hammingNorm_add, add_assoc,
            zmod2_pi_add_self, add_zero]; exact (hammingNorm_single_one i₁).le
    rw [hinter, Finset.card_pair fun h ↦
      hi₁₂ (by simpa [Pi.single_apply] using congrFun (add_left_cancel h) i₁)]

private lemma sum_nat_eq_one_iff {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, f x = 1 ↔ ∃ x ∈ s, f x = 1 ∧ ∀ y ∈ s, y ≠ x → f y = 0 := by
  classical
  refine ⟨fun hsum ↦ ?_, fun ⟨x, hx, hfx1, hrest⟩ ↦ ?_⟩
  · obtain ⟨x, hx, _⟩ := (by_contra fun hno ↦ by
      push Not at hno; rw [Finset.sum_eq_zero hno] at hsum; omega : ∃ x ∈ s, f x ≠ 0)
    have hsplit := Finset.add_sum_erase s f hx; rw [hsum] at hsplit
    exact ⟨x, hx, by omega, fun y hy hne ↦ Finset.sum_eq_zero_iff.mp
      (by omega : ∑ z ∈ s.erase x, f z = 0) y (Finset.mem_erase.mpr ⟨hne, hy⟩)⟩
  · rw [← Finset.add_sum_erase s f hx, hfx1, Finset.sum_eq_zero fun y hy ↦
      hrest y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1, add_zero]

end Helpers

/-! ### 1. Over-covering equality, and midwords -/

section CoverBallAndMidwords

variable {ι : Type*} [Fintype ι]

private lemma np1cc_overCovering_eq_one_and_card_mem {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    (∀ x : ι → ZMod 2, x ∉ C → overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) = 1) ∧
    (∀ y : ι → ZMod 2,
      Nat.card ↥((hammingBall y 1 : Set (ι → ZMod 2)) ∩ C) ∈ ({1, 2} : Set ℕ)) := by
  classical
  let CF : Finset (ι → ZMod 2) := C.toFinset
  have hCF : (CF : Set (ι → ZMod 2)) = C := Set.coe_toFinset C
  have hCF_card : CF.card = Nat.card C := by rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hmul : CF.card * Fintype.card ι = 2 ^ Fintype.card ι := hCF_card ▸ hC.card_mul_eq_two_pow
  have hk_ge1 : ∀ y : ι → ZMod 2, 1 ≤ (hammingBall y 1 ∩ CF).card := fun y ↦ by
    obtain ⟨c, hc, hy⟩ := (coveringRadius_le_iff hC.nonempty).mp hC.coveringRadius_le_one y
    exact Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨mem_hammingBall.mpr
      (by simpa [hammingDist_comm] using mem_hammingBall.mp hy), Set.mem_toFinset.mpr hc⟩⟩
  have hle_univ : CF.card ≤ 2 ^ Fintype.card ι := by
    simpa [card_univ_pi_zmod2] using Finset.card_le_univ CF
  have hswap :
      ∑ x ∈ (Finset.univ \ CF), overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) =
        ∑ y : ι → ZMod 2, ((hammingBall y 1 \ CF).card : ℤ) *
          (((hammingBall y 1 ∩ CF).card : ℤ) - 1) := by
    simp_rw [overCovering_coe_finset, natCard_inter_hammingBall_eq hCF]
    calc ∑ x ∈ (Finset.univ \ CF), ∑ y ∈ hammingBall x 1, (((hammingBall y 1 ∩ CF).card : ℤ) - 1)
        = ∑ x ∈ (Finset.univ \ CF), ∑ y : ι → ZMod 2,
            if x ∈ hammingBall y 1 then (((hammingBall y 1 ∩ CF).card : ℤ) - 1) else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext y; simp [mem_hammingBall, hammingDist_comm]
      _ = ∑ y : ι → ZMod 2, ∑ x ∈ (Finset.univ \ CF),
            if x ∈ hammingBall y 1 then (((hammingBall y 1 ∩ CF).card : ℤ) - 1) else 0 :=
          Finset.sum_comm
      _ = ∑ y : ι → ZMod 2, ((hammingBall y 1 \ CF).card : ℤ) *
            (((hammingBall y 1 ∩ CF).card : ℤ) - 1) :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
              show (Finset.univ \ CF) ∩ hammingBall y 1 = hammingBall y 1 \ CF from by
                ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
                tauto]
  have hsum_upper :
      ∑ y : ι → ZMod 2, ((Fintype.card ι : ℤ) - 1) * (((hammingBall y 1 ∩ CF).card : ℤ) - 1) =
        ((Fintype.card ι : ℤ) - 1) *
          ((CF.card : ℤ) * ((Fintype.card ι : ℤ) + 1) - (2 : ℤ) ^ Fintype.card ι) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ_pi_zmod2, nsmul_eq_mul, mul_one]
    have hnat : ∑ y : ι → ZMod 2, (hammingBall y 1 ∩ CF).card = CF.card * (Fintype.card ι + 1) := by
      rw [sum_card_inter_hammingBall 1 Finset.univ CF]
      simp_rw [Finset.univ_inter, card_hammingBall_one]; rw [Finset.sum_const, smul_eq_mul]
    have hint := congrArg (Nat.cast : ℕ → ℤ) hnat
    push_cast at hint; rw [hint]; push_cast; rfl
  have hsum_lower :
      ∑ x ∈ (Finset.univ \ CF), (overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) - 1) =
        ∑ x ∈ (Finset.univ \ CF), overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) -
          ((2 : ℤ) ^ Fintype.card ι - CF.card) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ CF), card_univ_pi_zmod2,
      Int.ofNat_sub hle_univ, Nat.cast_pow, Nat.cast_ofNat]
  have hdiff_y :
      ∑ y : ι → ZMod 2, (((hammingBall y 1 ∩ CF).card : ℤ) - 2) *
          (((hammingBall y 1 ∩ CF).card : ℤ) - 1) =
        ∑ y : ι → ZMod 2, ((Fintype.card ι : ℤ) - 1) * (((hammingBall y 1 ∩ CF).card : ℤ) - 1) -
          ∑ x ∈ (Finset.univ \ CF), overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) := by
    rw [hswap, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsum_z : ((hammingBall y 1 \ CF).card : ℤ) + ((hammingBall y 1 ∩ CF).card : ℤ) =
        (Fintype.card ι : ℤ) + 1 := by
      exact_mod_cast (Finset.card_sdiff_add_card_inter (hammingBall y 1) CF).trans
        (card_hammingBall_one y)
    linear_combination (((hammingBall y 1 ∩ CF).card : ℤ) - 1) * hsum_z
  have hmul_z : (CF.card : ℤ) * (Fintype.card ι : ℤ) = (2 : ℤ) ^ Fintype.card ι := by
    have h' := congrArg (Nat.cast : ℕ → ℤ) hmul; push_cast at h'; exact h'
  have hzero_total :
      ∑ x ∈ (Finset.univ \ CF), (overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) - 1) +
        ∑ y : ι → ZMod 2, (((hammingBall y 1 ∩ CF).card : ℤ) - 2) *
          (((hammingBall y 1 ∩ CF).card : ℤ) - 1) = 0 := by
    rw [hsum_lower, hdiff_y, hsum_upper, ← hmul_z]; ring
  have hnonneg_x : ∀ x ∈ (Finset.univ \ CF),
      (0 : ℤ) ≤ overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) - 1 := fun x hx ↦ by
    have := (odd_overCovering_hammingBall_of_notMem hC.even_card hC.nonempty
      hC.coveringRadius_le_one (fun h ↦ (Finset.mem_sdiff.mp hx).2 (Set.mem_toFinset.mpr h))).1
    omega
  have hnonneg_y : ∀ y ∈ (Finset.univ : Finset (ι → ZMod 2)),
      (0 : ℤ) ≤ (((hammingBall y 1 ∩ CF).card : ℤ) - 2) *
        (((hammingBall y 1 ∩ CF).card : ℤ) - 1) := fun y _ ↦ by
    rcases eq_or_lt_of_le (hk_ge1 y) with h1 | h2
    · simp [← h1]
    · exact mul_nonneg (by omega) (by omega)
  have hx_all := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_x).mp
    (by have := Finset.sum_nonneg hnonneg_x; have := Finset.sum_nonneg hnonneg_y; omega)
  have hy_all := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_y).mp
    (by have := Finset.sum_nonneg hnonneg_x; have := Finset.sum_nonneg hnonneg_y; omega)
  refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have h0 := hx_all x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      fun h ↦ hx (Set.mem_toFinset.mp h)⟩); omega
  · have h0 := hy_all y (Finset.mem_univ y); rw [mul_eq_zero] at h0
    rw [natCard_inter_hammingBall_eq hCF]
    rcases h0 with h2 | h1
    · right; exact_mod_cast (by omega : ((hammingBall y 1 ∩ CF).card : ℤ) = 2)
    · left; exact_mod_cast (by omega : ((hammingBall y 1 ∩ CF).card : ℤ) = 1)

/-- For any NP1CC `C` and non-codeword `x ∉ C`, the ball `hammingBall x 1` contains a unique word
covered by two codewords of `C`, and every word in `ι → ZMod 2` is covered by either `1` or `2`
codewords of `C`. -/
theorem lem_cover_ball_x {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {x : ι → ZMod 2} (hx : x ∉ C) :
    (∃! y ∈ (hammingBall x 1 : Set (ι → ZMod 2)),
      Nat.card ↥((hammingBall y 1 : Set (ι → ZMod 2)) ∩ C) = 2) ∧
    (∀ y : ι → ZMod 2,
      Nat.card ↥((hammingBall y 1 : Set (ι → ZMod 2)) ∩ C) ∈ ({1, 2} : Set ℕ)) := by
  classical
  obtain ⟨hOC, hmem⟩ := np1cc_overCovering_eq_one_and_card_mem hC
  refine ⟨?_, hmem⟩
  have h1 := hOC x hx; rw [overCovering_coe_finset] at h1
  have hge1 : ∀ y : ι → ZMod 2, 1 ≤ Nat.card ↥((hammingBall y 1 : Set (ι → ZMod 2)) ∩ C) :=
    fun y ↦ by rcases hmem y with hy1 | hy2 <;> simp_all
  have hnat_sum :
      ∑ y ∈ hammingBall x 1, (Nat.card ↥((hammingBall y 1 : Set (ι → ZMod 2)) ∩ C) - 1) = 1 := by
    have hcast : ((∑ y ∈ hammingBall x 1,
        (Nat.card ↥((hammingBall y 1 : Set (ι → ZMod 2)) ∩ C) - 1) : ℕ) : ℤ) = 1 := by
      push_cast; rw [← h1]; exact Finset.sum_congr rfl fun y _ ↦ by have := hge1 y; omega
    exact_mod_cast hcast
  obtain ⟨y, hy_mem, hy1, hy_uniq⟩ := (sum_nat_eq_one_iff _ _).mp hnat_sum
  refine ⟨y, ⟨hy_mem, by omega⟩, fun z ⟨hz_mem, hz2⟩ ↦ by_contra fun hne ↦ ?_⟩
  have := hy_uniq z hz_mem hne; have := hge1 z; omega

/-- Every non-codeword `x ∉ C` in an NP1CC `C` is covered by at most two codewords of `C`. -/
theorem cor_cover_nonC {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {x : ι → ZMod 2} (hx : x ∉ C) :
    Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) ≤ 2 := by
  have hmem := (lem_cover_ball_x hC hx).2 x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; rcases hmem with h1 | h2 <;> omega

/-- A non-codeword `x ∉ C` is a *midword* of `C` if it is covered by exactly two codewords of
`C`. -/
def IsMidword (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) : Prop :=
  x ∉ C ∧ Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) = 2

/-- Definitional expansion of `IsMidword`. -/
theorem isMidword_def (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) :
    IsMidword C x = (x ∉ C ∧ Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) = 2) := rfl

/-- Equivalence characterization of `IsMidword`. -/
@[simp, grind =]
theorem isMidword_iff {C : Set (ι → ZMod 2)} {x : ι → ZMod 2} :
    IsMidword C x ↔
      x ∉ C ∧ Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) = 2 := Iff.rfl

/-- Every midword of `C` is a non-codeword. -/
theorem IsMidword.notMem {C : Set (ι → ZMod 2)} {x : ι → ZMod 2} (hx : IsMidword C x) :
    x ∉ C := hx.1

/-- Every midword of `C` is covered by exactly two codewords of `C`. -/
theorem IsMidword.card_inter_eq_two {C : Set (ι → ZMod 2)} {x : ι → ZMod 2}
    (hx : IsMidword C x) : Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) = 2 := hx.2

/-- Coset translation preserves and reflects midwords. -/
theorem isMidword_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) (x : ι → ZMod 2) :
    IsMidword (translateCode e C) x ↔ IsMidword C (e + x) := by
  simp only [isMidword_iff, mem_translateCode]
  refine and_congr_right fun _ ↦ ?_
  have himg : (e + ·) '' ((hammingBall x 1 : Set (ι → ZMod 2)) ∩ translateCode e C) =
      (hammingBall (e + x) 1 : Set (ι → ZMod 2)) ∩ C := by
    ext y; simp only [Set.mem_image, Set.mem_inter_iff, Finset.mem_coe, mem_hammingBall,
      mem_translateCode]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hzx, hzeC⟩, hyz⟩; subst hyz
      exact ⟨by simpa [hammingDist_add_left_zmod2] using hzx, hzeC⟩
    · rintro ⟨hy, hyC⟩
      refine ⟨e + y, ⟨?_, by simpa [zmod2_pi_add_cancel_left] using hyC⟩,
        zmod2_pi_add_cancel_left e y⟩
      rwa [← hammingDist_add_left_zmod2 e x (e + y), zmod2_pi_add_cancel_left]
  rw [← himg, Nat.card_image_of_injective (add_right_injective e)]

end CoverBallAndMidwords

/-! ### 2. Radius-`2` ball intersections, Fort–Hedlund bound, and adjacent codewords -/

section RadiusTwoAndAdjacent

variable {ι : Type*} [Fintype ι]

/-- Double-size radius-`2` ball count at a non-codeword `x ∉ C` in an NP1CC `C`. -/
theorem two_mul_card_hammingBall_two_inter {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {x : ι → ZMod 2} (hx : x ∉ C) :
    2 * Nat.card ↥((hammingBall x 2 : Set (ι → ZMod 2)) ∩ C) = Fintype.card ι + 2 := by
  classical
  let CF := C.toFinset
  have hCF : (CF : Set (ι → ZMod 2)) = C := Set.coe_toFinset C
  have h1 := (np1cc_overCovering_eq_one_and_card_mem hC).1 x hx
  rw [overCovering_coe_finset, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_hammingBall_one] at h1
  simp_rw [natCard_inter_hammingBall_eq hCF] at h1
  have hsum_y : ∑ y ∈ hammingBall x 1, (hammingBall y 1 ∩ CF).card = Fintype.card ι + 2 := by
    have hcast : ((∑ y ∈ hammingBall x 1, (hammingBall y 1 ∩ CF).card : ℕ) : ℤ) =
        Fintype.card ι + 2 := by push_cast; omega
    exact_mod_cast hcast
  rw [sum_card_inter_hammingBall 1 (hammingBall x 1) CF] at hsum_y
  have hterm : ∀ c ∈ CF, (hammingBall x 1 ∩ hammingBall c 1).card =
      if c ∈ hammingBall x 2 then 2 else 0 := fun c hc ↦ by
    have hpos : 1 ≤ hammingDist x c := hammingDist_pos.mpr fun h ↦ hx (h ▸ Set.mem_toFinset.mp hc)
    by_cases hball : c ∈ hammingBall x 2
    · simp only [hball, ↓reduceIte]
      exact card_inter_hammingBall_one_eq_two_of_dist_one_or_two
        (by have := mem_hammingBall.mp hball; omega)
    · simp only [hball, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy; rw [Finset.mem_inter, mem_hammingBall, mem_hammingBall] at hy
      rw [mem_hammingBall] at hball
      have htri := hammingDist_triangle x y c; rw [hammingDist_comm y c] at htri; omega
  have hsum_c : ∑ c ∈ CF, (hammingBall x 1 ∩ hammingBall c 1).card =
      2 * (hammingBall x 2 ∩ CF).card := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.inter_comm CF,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [natCard_inter_hammingBall_eq hCF, ← hsum_c, hsum_y]

/-- Every radius-`2` ball centered at a non-codeword `x ∉ C` in an NP1CC `C` contains exactly
`Fintype.card ι / 2 + 1` codewords of `C`. -/
theorem thm_radius2 {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {x : ι → ZMod 2} (hx : x ∉ C) :
    Nat.card ↥((hammingBall x 2 : Set (ι → ZMod 2)) ∩ C) = Fintype.card ι / 2 + 1 := by
  have h2 := two_mul_card_hammingBall_two_inter hC hx; obtain ⟨k, hk⟩ := hC.even_card; omega

private lemma cov_pairs_tri_toFinset {X : Set (ι → ZMod 2)} [Fintype ↥X]
    (hw : ∀ x ∈ X, x ∈ (hammingSphere (0 : ι → ZMod 2) 3 : Set (ι → ZMod 2)))
    (hcov : ∀ y ∈ (hammingSphere (0 : ι → ZMod 2) 2 : Set (ι → ZMod 2)),
      ∃ x ∈ X, x ∈ (hammingBall y 1 : Set (ι → ZMod 2))) :
    (∀ x ∈ X.toFinset, hammingNorm x = 3) ∧
      (∀ y ∈ hammingSphere (0 : ι → ZMod 2) 2, ∃ x ∈ X.toFinset, hammingDist x y = 1) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hmem := hw x (Set.mem_toFinset.mp hx)
    rwa [Finset.mem_coe, mem_hammingSphere, hammingDist_zero_left] at hmem
  · obtain ⟨x, hxX, hxy⟩ := hcov y hy
    have hmem := hw x hxX; rw [Finset.mem_coe, mem_hammingSphere, hammingDist_zero_left] at hmem
    have hy2 : hammingNorm y = 2 := by simpa [mem_hammingSphere] using hy
    have hle1 : hammingDist x y ≤ 1 := by simpa [mem_hammingBall, hammingDist_comm] using hxy
    have htri := hammingDist_triangle (0 : ι → ZMod 2) y x
    simp only [hammingDist_zero_left, hammingDist_comm y x] at htri
    exact ⟨x, Set.mem_toFinset.mpr hxX, by omega⟩

/-- **Fort–Hedlund covering lower bound** (ceiling form on `Set (ι → ZMod 2)`): if every
weight-`2` word is covered at radius `1` by a subset `X` of weight-`3` words, then
`⌈(n / 3) * ⌈(n - 1) / 2⌉⌉ ≤ Nat.card X`. -/
theorem thm_cov_pairs_tri {X : Set (ι → ZMod 2)}
    (hw : ∀ x ∈ X, x ∈ (hammingSphere (0 : ι → ZMod 2) 3 : Set (ι → ZMod 2)))
    (hcov : ∀ y ∈ (hammingSphere (0 : ι → ZMod 2) 2 : Set (ι → ZMod 2)),
      ∃ x ∈ X, x ∈ (hammingBall y 1 : Set (ι → ZMod 2))) :
    ⌈(Fintype.card ι : ℚ) / 3 * (⌈((Fintype.card ι : ℚ) - 1) / 2⌉ : ℚ)⌉ ≤ (Nat.card X : ℤ) := by
  classical
  obtain ⟨hwF, hcovF⟩ := cov_pairs_tri_toFinset hw hcov
  simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using fortHedlund_lower_bound_ceil hwF hcovF

/-- **Fort–Hedlund covering lower bound** (integer form on `Set (ι → ZMod 2)`). -/
theorem thm_cov_pairs_tri_nat {X : Set (ι → ZMod 2)}
    (hw : ∀ x ∈ X, x ∈ (hammingSphere (0 : ι → ZMod 2) 3 : Set (ι → ZMod 2)))
    (hcov : ∀ y ∈ (hammingSphere (0 : ι → ZMod 2) 2 : Set (ι → ZMod 2)),
      ∃ x ∈ X, x ∈ (hammingBall y 1 : Set (ι → ZMod 2))) :
    (Fintype.card ι * ((Fintype.card ι - 1 + 1) / 2) + 2) / 3 ≤ Nat.card X := by
  classical
  obtain ⟨hwF, hcovF⟩ := cov_pairs_tri_toFinset hw hcov
  simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using fortHedlund_lower_bound hwF hcovF

private lemma card_sphere_two_inter_ball_one_of_norm_three {x : ι → ZMod 2}
    (hx : hammingNorm x = 3) : 3 ≤ (hammingSphere (0 : ι → ZMod 2) 2 ∩ hammingBall x 1).card := by
  classical
  let supp : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
  let f : ι → (ι → ZMod 2) := fun i ↦ x + Pi.single i 1
  have hfinj : Set.InjOn f supp := fun i₁ _ i₂ _ heq ↦ by
    have h0 := congrArg (x + ·) heq; rw [zmod2_pi_add_cancel_left, zmod2_pi_add_cancel_left] at h0
    by_contra hne; have hv := congrFun h0 i₁; simp [hne] at hv
  have hfsub : supp.image f ⊆ hammingSphere (0 : ι → ZMod 2) 2 ∩ hammingBall x 1 := fun y hy ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hxi : x i = 1 := zmod2_ne_zero_iff.mp (Finset.mem_filter.mp hi).2
    have hnorm : hammingNorm (f i) = 2 := by
      have hfilt : (Finset.univ.filter fun k : ι ↦ f i k ≠ 0) = supp.erase i := by
        ext k; by_cases hki : k = i <;> simp [f, supp, hki, hxi, zmod2_add_self]
      have hsupp : supp.card = 3 := hx
      rw [hammingNorm, hfilt, Finset.card_erase_of_mem hi, hsupp]
    refine Finset.mem_inter.mpr ⟨mem_hammingSphere.mpr (by rwa [hammingDist_zero_left]),
      mem_hammingBall.mpr ?_⟩
    rw [hammingDist_zmod2_eq_hammingNorm_add, zmod2_pi_add_cancel_left]
    exact (hammingNorm_single_one i).le
  have hsupp : supp.card = 3 := hx
  rw [← hsupp, ← Finset.card_image_of_injOn hfinj]; exact Finset.card_le_card hfsub

private lemma natCard_ball_translateCode (C : Set (ι → ZMod 2)) (c : ι → ZMod 2) (r : ℕ) :
    Nat.card ↥((hammingBall (0 : ι → ZMod 2) r : Set (ι → ZMod 2)) ∩ translateCode c C) =
      Nat.card ↥((hammingBall c r : Set (ι → ZMod 2)) ∩ C) := by
  have himg : (c + ·) '' ((hammingBall (0 : ι → ZMod 2) r : Set (ι → ZMod 2)) ∩
      translateCode c C) = (hammingBall c r : Set (ι → ZMod 2)) ∩ C := by
    ext y; simp only [Set.mem_image, Set.mem_inter_iff, Finset.mem_coe, mem_hammingBall,
      mem_translateCode]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hz0, hzc⟩, hyz⟩; subst hyz
      refine ⟨?_, hzc⟩; rw [hammingDist_zmod2_eq_hammingNorm_add, zmod2_pi_add_cancel_left]
      simpa [hammingDist_zero_left] using hz0
    · rintro ⟨hyc, hyC⟩
      refine ⟨c + y, ⟨?_, by simpa [zmod2_pi_add_cancel_left] using hyC⟩,
        zmod2_pi_add_cancel_left c y⟩
      rw [hammingDist_zero_left, ← hammingDist_zmod2_eq_hammingNorm_add]; exact hyc
  rw [← himg, Nat.card_image_of_injective (add_right_injective c)]

private lemma lem_noD3_zeroed_aux {C₀ : Set (ι → ZMod 2)} (hC₀ : IsNP1CC C₀)
    {r : ℕ} (hr2 : 2 ≤ r) (hn : Fintype.card ι = 2 ^ r)
    (hball_eq_zero : ∀ u ∈ C₀, hammingNorm u ≤ 2 → u = 0) : False := by
  classical
  let XF : Finset (ι → ZMod 2) := C₀.toFinset.filter fun x ↦ hammingNorm x = 3
  have hwX : ∀ x ∈ (XF : Set (ι → ZMod 2)),
      x ∈ (hammingSphere (0 : ι → ZMod 2) 3 : Set (ι → ZMod 2)) := fun x hx ↦ by
    rw [Finset.mem_coe, mem_hammingSphere, hammingDist_zero_left]; exact (Finset.mem_filter.mp hx).2
  have hcovX : ∀ y ∈ (hammingSphere (0 : ι → ZMod 2) 2 : Set (ι → ZMod 2)),
      ∃ x ∈ (XF : Set (ι → ZMod 2)), x ∈ (hammingBall y 1 : Set (ι → ZMod 2)) := fun y hy ↦ by
    obtain ⟨x, hxC₀, hxy⟩ := (coveringRadius_le_iff hC₀.nonempty).mp hC₀.coveringRadius_le_one y
    have hy2 : hammingNorm y = 2 := by simpa [mem_hammingSphere] using hy
    have hle1 : hammingDist x y ≤ 1 := mem_hammingBall.mp hxy
    have htri1 := hammingDist_triangle (0 : ι → ZMod 2) x y
    have htri2 := hammingDist_triangle (0 : ι → ZMod 2) y x
    simp only [hammingDist_zero_left, hammingDist_comm y x] at htri1 htri2
    have hx_pos : 1 ≤ hammingNorm x := by omega
    have hx_gt2 : 2 < hammingNorm x := by
      by_contra hle2
      exact absurd (hball_eq_zero x hxC₀ (by omega)) (fun h0 ↦ by simp [h0] at hx_pos)
    exact ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hxC₀, by omega⟩),
      mem_hammingBall.mpr (by rw [hammingDist_comm]; exact hle1)⟩
  let k : ℕ := 2 ^ (r - 1)
  have hk_eq : Fintype.card ι = 2 * k := by
    rw [hn, ← Nat.succ_pred_eq_of_pos (by omega : 0 < r), pow_succ', Nat.pred_eq_sub_one]
  have hfh := thm_cov_pairs_tri_nat hwX hcovX
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,
    show (Fintype.card ι - 1 + 1) / 2 = k by omega] at hfh
  have hndvd : ¬ 3 ∣ Fintype.card ι * k := by
    rw [hn, show (2 ^ r * k : ℕ) = 2 ^ (r + (r - 1)) by rw [pow_add]]
    intro hdvd; have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) hdvd; omega
  have h3X_gt : 2 * k * k + 1 ≤ 3 * XF.card := by
    rw [← hk_eq]; have : Fintype.card ι * k ≤ 3 * XF.card := by omega
    have : Fintype.card ι * k ≠ 3 * XF.card := fun h ↦ hndvd ⟨XF.card, h⟩; omega
  let S₂ : Finset (ι → ZMod 2) := hammingSphere (0 : ι → ZMod 2) 2
  have hS₂_nonC : ∀ y ∈ S₂, y ∉ C₀ := fun y hy hyC₀ ↦ by
    have hy2 : hammingNorm y = 2 := by simpa [S₂, mem_hammingSphere] using hy
    have hy0 := hball_eq_zero y hyC₀ (by omega); simp [hy0] at hy2
  have hC₀_to : (C₀.toFinset : Set (ι → ZMod 2)) = C₀ := Set.coe_toFinset C₀
  have h1 : 3 * XF.card ≤ ∑ x ∈ XF, (S₂ ∩ hammingBall x 1).card := by
    rw [show 3 * XF.card = ∑ _x ∈ XF, 3 from by rw [Finset.sum_const, smul_eq_mul, mul_comm]]
    exact Finset.sum_le_sum fun x hx ↦
      card_sphere_two_inter_ball_one_of_norm_three (Finset.mem_filter.mp hx).2
  have h2 : ∑ y ∈ S₂, (hammingBall y 1 ∩ XF).card ≤
      ∑ y ∈ S₂, (hammingBall y 1 ∩ C₀.toFinset).card :=
    Finset.sum_le_sum fun y _ ↦ Finset.card_le_card fun z hz ↦ Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hz).1, (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).1⟩
  have hsum_X : 3 * XF.card ≤ ∑ y ∈ S₂, (hammingBall y 1 ∩ C₀.toFinset).card :=
    h1.trans ((sum_card_inter_hammingBall 1 S₂ XF).symm ▸ h2)
  let M₂ : Finset (ι → ZMod 2) := S₂.filter fun y ↦ (hammingBall y 1 ∩ C₀.toFinset).card = 2
  have hsum_M₂ : ∑ y ∈ S₂, (hammingBall y 1 ∩ C₀.toFinset).card = S₂.card + M₂.card := by
    have hval : ∀ y ∈ S₂, (hammingBall y 1 ∩ C₀.toFinset).card =
        1 + if y ∈ M₂ then 1 else 0 := fun y hy ↦ by
      have hmem := (lem_cover_ball_x hC₀ (hS₂_nonC y hy)).2 y
      rw [natCard_inter_hammingBall_eq hC₀_to] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1' | h2'
      · simp [M₂, h1']
      · have hin : y ∈ M₂ := Finset.mem_filter.mpr ⟨hy, h2'⟩; simp [h2', hin]
    have hfilt_M₂ : S₂.filter (· ∈ M₂) = M₂ := by ext y; simp [M₂]
    rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.sum_boole, hfilt_M₂, Nat.cast_id]
  have hS₂_add : S₂.card + k = 2 * k * k := by
    have hkpos : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
    have hc2 : (Fintype.card ι).choose 2 = k * (2 * k - 1) := by
      rw [Nat.choose_two_right, hk_eq, show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [show S₂.card = (Fintype.card ι).choose 2 by
      simp [S₂, card_hammingSphere, hammingSphereVolume_def, ZMod.card], hc2]
    zify [show 1 ≤ 2 * k by omega]; ring
  have hM₂_ge : k + 1 ≤ M₂.card := by omega
  have hdouble : ∑ i : ι, (M₂.filter fun y ↦ y i = 1).card = 2 * M₂.card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    calc ∑ y ∈ M₂, ∑ i : ι, (if y i = 1 then 1 else 0)
        = ∑ y ∈ M₂, hammingNorm y := Finset.sum_congr rfl fun y _ ↦ by
          simp only [hammingNorm, Finset.card_filter, zmod2_ne_zero_iff]
      _ = ∑ _y ∈ M₂, 2 := Finset.sum_congr rfl fun y hy ↦ by
          simpa [S₂, mem_hammingSphere] using (Finset.mem_filter.mp hy).1
      _ = 2 * M₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hlt_sum : ∑ _i : ι, 1 < ∑ i : ι, (M₂.filter fun y ↦ y i = 1).card := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hdouble]; omega
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hlt_sum
  obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := Finset.one_lt_card.mp hi
  obtain ⟨hy₁M, hy₁i⟩ := Finset.mem_filter.mp hy₁
  obtain ⟨hy₂M, hy₂i⟩ := Finset.mem_filter.mp hy₂
  let x₀ : ι → ZMod 2 := Pi.single i (1 : ZMod 2)
  have hx₀_notMem : x₀ ∉ C₀ := fun hx₀C ↦ by
    have hx0 := hball_eq_zero x₀ hx₀C (by rw [hammingNorm_single_one]; decide)
    simpa [x₀] using congrFun hx0 i
  have hball_mem : ∀ y ∈ S₂, y i = 1 → y ∈ (hammingBall x₀ 1 : Set (ι → ZMod 2)) :=
    fun y hyS hyi ↦ by
      obtain ⟨j₁, j₂, _, rfl⟩ := eq_single_add_single_of_hammingNorm_eq_two
        (by simpa [S₂, mem_hammingSphere] using hyS)
      have hi_mem : i = j₁ ∨ i = j₂ := by_contra fun hno ↦ by
        push Not at hno; simp [hno.1, hno.2] at hyi
      rw [Finset.mem_coe, mem_hammingBall, hammingDist_zmod2_eq_hammingNorm_add]
      rcases hi_mem with rfl | rfl
      · rw [← add_assoc, zmod2_pi_add_self, zero_add]; exact (hammingNorm_single_one j₂).le
      · rw [add_left_comm x₀ (Pi.single j₁ (1 : ZMod 2)) (Pi.single i 1), zmod2_pi_add_self,
          add_zero]; exact (hammingNorm_single_one j₁).le
  exact hy₁₂ ((lem_cover_ball_x hC₀ hx₀_notMem).1.unique
    ⟨hball_mem y₁ (Finset.mem_filter.mp hy₁M).1 hy₁i,
      by rw [natCard_inter_hammingBall_eq hC₀_to]; exact (Finset.mem_filter.mp hy₁M).2⟩
    ⟨hball_mem y₂ (Finset.mem_filter.mp hy₂M).1 hy₂i,
      by rw [natCard_inter_hammingBall_eq hC₀_to]; exact (Finset.mem_filter.mp hy₂M).2⟩)

/-- Every codeword `c ∈ C` in an NP1CC `C` has at least one other codeword in `hammingBall c 2`. -/
theorem lem_noD3 {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) {c : ι → ZMod 2} (hc : c ∈ C) :
    2 ≤ Nat.card ↥((hammingBall c 2 : Set (ι → ZMod 2)) ∩ C) := by
  classical
  obtain ⟨r, hr, hn, hcard⟩ := hC.exists_params
  rcases Nat.eq_or_lt_of_le hr with rfl | hr2
  · have hn2 : Fintype.card ι = 2 := by simpa using hn
    have hM2 : Nat.card C = 2 := by simpa using hcard
    rw [hammingBall_eq_univ_of_le c (by omega), Finset.coe_univ, Set.univ_inter, hM2]
  · let C₀ : Set (ι → ZMod 2) := translateCode c C
    have hC₀ : IsNP1CC C₀ := (isNP1CC_translateCode_iff c C).mpr hC
    have h0C₀ : (0 : ι → ZMod 2) ∈ C₀ := mem_translateCode.mpr (by simpa using hc)
    rw [← natCard_ball_translateCode C c 2]
    by_contra hlt
    exact lem_noD3_zeroed_aux hC₀ hr2 hn fun u hu hnu ↦ by_contra fun hu0 ↦
      hlt (two_le_natCard_of_pair (Ne.symm hu0) ⟨by simp, h0C₀⟩
        ⟨by simpa [mem_hammingBall, hammingDist_zero_left] using hnu, hu⟩)

/-- Every codeword `c ∈ C` in an NP1CC `C` has exactly two codewords in `hammingBall c 2`
(namely `c` itself and its unique partner). -/
theorem thm_adjacent_codewords {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {c : ι → ZMod 2} (hc : c ∈ C) :
    Nat.card ↥((hammingBall c 2 : Set (ι → ZMod 2)) ∩ C) = 2 := by
  classical
  let CF : Finset (ι → ZMod 2) := C.toFinset
  have hCF : (CF : Set (ι → ZMod 2)) = C := Set.coe_toFinset C
  have hCF_card : CF.card = Nat.card C := by rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  let ρ : ℕ := ∑ x : ι → ZMod 2, (hammingBall x 2 ∩ CF).card
  let σ : ℕ := ∑ x ∈ (Finset.univ \ CF), (hammingBall x 2 ∩ CF).card
  let τ : ℕ := ∑ d ∈ CF, (hammingBall d 2 ∩ CF).card
  have hsplit : ρ = σ + τ := by
    simp only [ρ, σ, τ]; rw [← Finset.sum_union disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ _)]
  have hn2 : 2 ≤ Fintype.card ι := hC.two_le_card
  have hball2_card : 2 * (hammingBall (0 : ι → ZMod 2) 2).card =
      Fintype.card ι * Fintype.card ι + Fintype.card ι + 2 := by
    rw [card_hammingBall, ZMod.card, hammingBallVolume_def, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, mul_one, Nat.choose_one_right, pow_zero, pow_one,
      Nat.choose_two_right, pow_two]
    have hdiv : 2 ∣ Fintype.card ι * (Fintype.card ι - 1) := by
      obtain ⟨k, hk⟩ := hC.even_card; exact ⟨k * (Fintype.card ι - 1), by rw [hk]; ring⟩
    have hmul_div := Nat.mul_div_cancel' hdiv
    zify [show 1 ≤ Fintype.card ι by omega] at hmul_div ⊢; linear_combination hmul_div
  have h2ρ : 2 * ρ = CF.card * (Fintype.card ι * Fintype.card ι + Fintype.card ι + 2) := by
    have hρ : ρ = CF.card * (hammingBall (0 : ι → ZMod 2) 2).card := by
      simp only [ρ]; rw [sum_card_inter_hammingBall 2 Finset.univ CF]
      calc ∑ d ∈ CF, (Finset.univ ∩ hammingBall d 2).card
          = ∑ _d ∈ CF, (hammingBall (0 : ι → ZMod 2) 2).card :=
            Finset.sum_congr rfl fun d _ ↦ by
              rw [Finset.univ_inter]; exact (card_hammingBall d 2).trans (card_hammingBall 0 2).symm
        _ = CF.card * (hammingBall (0 : ι → ZMod 2) 2).card := by rw [Finset.sum_const, smul_eq_mul]
    rw [hρ, mul_left_comm, hball2_card]
  have h2σ :
      2 * σ = CF.card * (Fintype.card ι * Fintype.card ι + Fintype.card ι - 2) := by
    have hterm : ∀ x ∈ (Finset.univ \ CF),
        2 * (hammingBall x 2 ∩ CF).card = Fintype.card ι + 2 := fun x hx ↦ by
      rw [← natCard_inter_hammingBall_eq hCF]
      exact two_mul_card_hammingBall_two_inter hC
        (fun h ↦ (Finset.mem_sdiff.mp hx).2 (Set.mem_toFinset.mpr h))
    have h2σ_sum : 2 * σ = (Finset.univ \ CF).card * (Fintype.card ι + 2) := by
      simp only [σ, Finset.mul_sum]; rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hsdiff : (Finset.univ \ CF).card = CF.card * (Fintype.card ι - 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ CF), card_univ_pi_zmod2,
        ← hC.card_mul_eq_two_pow, ← hCF_card]
      zify [show 1 ≤ Fintype.card ι by omega,
        show CF.card ≤ CF.card * Fintype.card ι from Nat.le_mul_of_pos_right _ (by omega)]; ring
    rw [h2σ_sum, hsdiff]; zify [show 1 ≤ Fintype.card ι by omega,
      show 2 ≤ Fintype.card ι * Fintype.card ι + Fintype.card ι by nlinarith]; ring
  have hτ : τ = 2 * CF.card := by
    have h2τ : 2 * τ = 4 * CF.card := by
      have h2split : 2 * ρ = 2 * σ + 2 * τ := by omega
      rw [h2ρ, h2σ] at h2split
      zify [show 2 ≤ Fintype.card ι * Fintype.card ι + Fintype.card ι by nlinarith] at h2split ⊢
      linear_combination -h2split
    omega
  have hge2 : ∀ d ∈ CF, 2 ≤ (hammingBall d 2 ∩ CF).card := fun d hd ↦ by
    rw [← natCard_inter_hammingBall_eq hCF]; exact lem_noD3 hC (Set.mem_toFinset.mp hd)
  have hsum_eq : ∑ _d ∈ CF, 2 = ∑ d ∈ CF, (hammingBall d 2 ∩ CF).card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm, ← hτ]
  rw [natCard_inter_hammingBall_eq hCF]
  exact ((Finset.sum_eq_sum_iff_of_le hge2).mp hsum_eq c (Set.mem_toFinset.mpr hc)).symm

end RadiusTwoAndAdjacent

/-! ### 3. Partners, capsules, and `\label{thm:covered_twice}` -/

section PartnersCapsulesAndCoveredTwice

variable {ι : Type*} [Fintype ι]

private lemma existsUnique_partner_of_card_two {C : Set (ι → ZMod 2)}
    (hadj : ∀ c ∈ C, Nat.card ↥((hammingBall c 2 : Set (ι → ZMod 2)) ∩ C) = 2)
    {c : ι → ZMod 2} (hc : c ∈ C) : ∃! c', IsPartner C c c' := by
  classical
  have h2 := hadj c hc
  rw [natCard_inter_hammingBall_eq (CF := C.toFinset) (Set.coe_toFinset C)] at h2
  have hc_mem : c ∈ hammingBall c 2 ∩ C.toFinset :=
    Finset.mem_inter.mpr ⟨self_mem_hammingBall c 2, Set.mem_toFinset.mpr hc⟩
  obtain ⟨c', hc'⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hc_mem, h2])
  have hmem_iff : ∀ y, y ∈ (hammingBall c 2 ∩ C.toFinset).erase c ↔ IsPartner C c y := fun y ↦ by
    simp only [Finset.mem_erase, Finset.mem_inter, mem_hammingBall, Set.mem_toFinset, isPartner_iff]
    exact ⟨fun ⟨hne, hd, hyC⟩ ↦ ⟨hc, hyC, hne.symm, hd⟩,
      fun ⟨_, hyC, hne, hd⟩ ↦ ⟨hne.symm, hd, hyC⟩⟩
  refine ⟨c', (hmem_iff c').mp (by rw [hc']; simp), fun y hy ↦ ?_⟩
  have hy_mem := (hmem_iff y).mpr hy; rw [hc', Finset.mem_singleton] at hy_mem; exact hy_mem

/-- Every codeword `c ∈ C` in an NP1CC `C` has a unique partner codeword `c'`. -/
theorem existsUnique_partner {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {c : ι → ZMod 2} (hc : c ∈ C) : ∃! c', IsPartner C c c' :=
  existsUnique_partner_of_card_two (fun _ hc' ↦ thm_adjacent_codewords hC hc') hc

/-- The unique partner codeword of `c` in `C` when one exists (defaulting to `c` otherwise). -/
noncomputable def partner (C : Set (ι → ZMod 2)) (c : ι → ZMod 2) : ι → ZMod 2 := by
  classical exact if h : ∃ c', IsPartner C c c' then h.choose else c

/-- Definitional expansion of `partner`. -/
theorem partner_def (C : Set (ι → ZMod 2)) (c : ι → ZMod 2) :
    partner C c = by
      classical exact if h : ∃ c', IsPartner C c c' then h.choose else c := rfl

private lemma partner_spec_of_exists {C : Set (ι → ZMod 2)} {c : ι → ZMod 2}
    (h : ∃ c', IsPartner C c c') : IsPartner C c (partner C c) := by
  classical rw [partner_def, dite_eq_left_of_eq_true (eq_true h)]; exact h.choose_spec

/-- For a codeword `c ∈ C` in an NP1CC `C`, `partner C c` is a partner of `c`. -/
theorem partner_spec {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) {c : ι → ZMod 2} (hc : c ∈ C) :
    IsPartner C c (partner C c) :=
  partner_spec_of_exists (existsUnique_partner hC hc).exists

/-- For a codeword `c ∈ C` in an NP1CC `C`, `partner C c ∈ C`. -/
theorem partner_mem {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) {c : ι → ZMod 2} (hc : c ∈ C) :
    partner C c ∈ C := (partner_spec hC hc).2.1

/-- For a codeword `c ∈ C` in an NP1CC `C`, `partner C c ≠ c`. -/
theorem partner_ne {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) {c : ι → ZMod 2} (hc : c ∈ C) :
    partner C c ≠ c := (partner_spec hC hc).2.2.1.symm

/-- For a codeword `c ∈ C` in an NP1CC `C`, `hammingDist c (partner C c) ≤ 2`. -/
theorem hammingDist_partner_le_two {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {c : ι → ZMod 2} (hc : c ∈ C) : hammingDist c (partner C c) ≤ 2 :=
  (partner_spec hC hc).2.2.2

/-- Partnering is an involution on codewords of an NP1CC `C`. -/
theorem partner_partner {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {c : ι → ZMod 2} (hc : c ∈ C) : partner C (partner C c) = c :=
  (existsUnique_partner hC (partner_mem hC hc)).unique
    (partner_spec hC (partner_mem hC hc)) (partner_spec hC hc).symm

/-- In an NP1CC `C`, `c'` is a partner of `c ∈ C` if and only if `c' = partner C c`. -/
theorem isPartner_iff_eq_partner {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {c c' : ι → ZMod 2} (hc : c ∈ C) : IsPartner C c c' ↔ c' = partner C c :=
  ⟨fun h ↦ (existsUnique_partner hC hc).unique h (partner_spec hC hc),
   fun h ↦ h ▸ partner_spec hC hc⟩

/-- Coset translation commutes with `partner` on codewords of an NP1CC. -/
theorem partner_translateCode {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) (e : ι → ZMod 2)
    {c : ι → ZMod 2} (hc : c ∈ C) :
    partner (translateCode e C) (e + c) = e + partner C c :=
  ((isPartner_iff_eq_partner ((isNP1CC_translateCode_iff e C).mpr hC) ⟨c, hc, rfl⟩).mp
    ((partner_spec hC hc).translateCode e)).symm

/-- The *capsule* of a pair of words `c, c'` is the union `hammingBall c 1 ∪ hammingBall c' 1`. -/
noncomputable def capsule (c c' : ι → ZMod 2) : Finset (ι → ZMod 2) :=
  hammingBall c 1 ∪ hammingBall c' 1

/-- Definitional expansion of `capsule`. -/
theorem capsule_def (c c' : ι → ZMod 2) :
    capsule c c' = hammingBall c 1 ∪ hammingBall c' 1 := rfl

/-- Membership characterization of `capsule`. -/
@[simp, grind =]
theorem mem_capsule {c c' x : ι → ZMod 2} :
    x ∈ capsule c c' ↔ x ∈ hammingBall c 1 ∨ x ∈ hammingBall c' 1 := by
  rw [capsule_def, Finset.mem_union]

/-- Capsules are symmetric in their two centers. -/
theorem capsule_comm (c c' : ι → ZMod 2) : capsule c c' = capsule c' c := by
  rw [capsule_def, capsule_def, Finset.union_comm]

/-- Taking the union of radius-`1` balls over `{c, c'}` yields `capsule c c'`. -/
theorem biUnion_pair_hammingBall_one (c c' : ι → ZMod 2) :
    ({c, c'} : Finset (ι → ZMod 2)).biUnion (fun w ↦ hammingBall w 1) = capsule c c' := by
  ext x; simp

/-- Any pair of distinct words `c ≠ c'` at distance at most `2` has capsule cardinality
`2 * Fintype.card ι`. -/
theorem card_capsule {c c' : ι → ZMod 2} (hne : c ≠ c') (hd : hammingDist c c' ≤ 2) :
    (capsule c c').card = 2 * Fintype.card ι := by
  have h1 : 1 ≤ hammingDist c c' := hammingDist_pos.mpr hne
  have hinter : (hammingBall c 1 ∩ hammingBall c' 1).card = 2 :=
    card_inter_hammingBall_one_eq_two_of_dist_one_or_two (by omega)
  have hsum := Finset.card_union_add_card_inter (hammingBall c 1) (hammingBall c' 1)
  rw [← capsule_def, hinter, card_hammingBall_one, card_hammingBall_one] at hsum; omega

/-- Capsules of distinct partner pairs in an NP1CC `C` are disjoint. -/
theorem capsule_partner_disjoint {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    {c₁ c₁' c₂ c₂' : ι → ZMod 2} (hp₁ : IsPartner C c₁ c₁') (hp₂ : IsPartner C c₂ c₂')
    (hne : ({c₁, c₁'} : Finset (ι → ZMod 2)) ≠ {c₂, c₂'}) :
    Disjoint (capsule c₁ c₁') (capsule c₂ c₂') := by
  classical
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [mem_capsule] at hx₁ hx₂
  have step : ∀ {a₁ b₁ a₂ b₂ : ι → ZMod 2}, IsPartner C a₁ b₁ → IsPartner C a₂ b₂ →
      ({c₁, c₁'} : Finset (ι → ZMod 2)) = {a₁, partner C a₁} →
      ({c₂, c₂'} : Finset (ι → ZMod 2)) = {a₂, partner C a₂} →
      x ∈ hammingBall a₁ 1 → x ∈ hammingBall a₂ 1 → False :=
    fun {a₁ _ a₂ _} ha₁ ha₂ he₁ he₂ hxa₁ hxa₂ ↦ by
      by_cases heq : a₁ = a₂
      · exact hne (he₁.trans (heq ▸ he₂.symm))
      · have htri := hammingDist_triangle a₁ x a₂
        have h1 : hammingDist a₁ x ≤ 1 := mem_hammingBall.mp hxa₁
        have h2 : hammingDist x a₂ ≤ 1 := by rw [hammingDist_comm]; exact mem_hammingBall.mp hxa₂
        have ha₂_eq : a₂ = partner C a₁ :=
          (isPartner_iff_eq_partner hC ha₁.1).mp ⟨ha₁.1, ha₂.1, heq, by omega⟩
        have he₂' : ({c₂, c₂'} : Finset (ι → ZMod 2)) = {a₁, partner C a₁} := by
          rw [he₂, ha₂_eq, partner_partner hC ha₁.1, Finset.pair_comm]
        exact hne (he₁.trans he₂'.symm)
  have peq : ∀ {a b : ι → ZMod 2}, IsPartner C a b →
      ({a, b} : Finset (ι → ZMod 2)) = {a, partner C a} := fun hab ↦ by
    rw [(isPartner_iff_eq_partner hC hab.1).mp hab]
  rcases hx₁ with h₁ | h₁ <;> rcases hx₂ with h₂ | h₂
  · exact step hp₁ hp₂ (peq hp₁) (peq hp₂) h₁ h₂
  · exact step hp₁ hp₂.symm (peq hp₁) (Finset.pair_comm c₂ c₂' ▸ peq hp₂.symm) h₁ h₂
  · exact step hp₁.symm hp₂ (Finset.pair_comm c₁ c₁' ▸ peq hp₁.symm) (peq hp₂) h₁ h₂
  · exact step hp₁.symm hp₂.symm (Finset.pair_comm c₁ c₁' ▸ peq hp₁.symm)
      (Finset.pair_comm c₂ c₂' ▸ peq hp₂.symm) h₁ h₂

private lemma partner_partition_of_forall_existsUnique {C : Set (ι → ZMod 2)}
    (hex : ∀ c ∈ C, ∃! c', IsPartner C c c') :
    ∃! P : Finset (Finset (ι → ZMod 2)),
      (∀ p ∈ P, p.card = 2 ∧ ∃ c c', IsPartner C c c' ∧ p = {c, c'}) ∧
      (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint id ∧
      (P.biUnion id : Set (ι → ZMod 2)) = C := by
  classical
  have hp_spec : ∀ c ∈ C, IsPartner C c (partner C c) :=
    fun c hc ↦ partner_spec_of_exists (hex c hc).exists
  have hp_iff : ∀ {c c' : ι → ZMod 2}, c ∈ C → (IsPartner C c c' ↔ c' = partner C c) :=
    fun {c c'} hc ↦ ⟨fun h ↦ (hex c hc).unique h (hp_spec c hc), fun h ↦ h ▸ hp_spec c hc⟩
  have hp_inv : ∀ c ∈ C, partner C (partner C c) = c := fun c hc ↦
    (hex _ (hp_spec c hc).2.1).unique (hp_spec _ (hp_spec c hc).2.1) (hp_spec c hc).symm
  let P₀ : Finset (Finset (ι → ZMod 2)) :=
    C.toFinset.image fun c ↦ ({c, partner C c} : Finset (ι → ZMod 2))
  have hpair_mem : ∀ c ∈ C, ∀ d ∈ ({c, partner C c} : Finset (ι → ZMod 2)),
      ({d, partner C d} : Finset (ι → ZMod 2)) = {c, partner C c} := fun c hc d hd ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · rfl
    · rw [hp_inv c hc, Finset.pair_comm]
  refine ⟨P₀, ⟨?_, ?_, ?_⟩, fun Q ⟨hQ_pairs, _, hQ_union⟩ ↦ ?_⟩
  · intro p hp; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    have hpc := hp_spec c (Set.mem_toFinset.mp hc)
    exact ⟨Finset.card_pair hpc.2.2.1, c, partner C c, hpc, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hp₂
    refine Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦ hne ?_
    exact (hpair_mem c₁ (Set.mem_toFinset.mp hc₁) d hd₁).symm.trans
      (hpair_mem c₂ (Set.mem_toFinset.mp hc₂) d hd₂)
  · ext x
    simp only [Finset.mem_coe, Finset.mem_biUnion, id_eq, P₀, Finset.mem_image, Set.mem_toFinset]
    refine ⟨?_, fun hx ↦ ⟨{x, partner C x}, ⟨x, hx, rfl⟩, by simp⟩⟩
    rintro ⟨_, ⟨c, hc, rfl⟩, hxc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxc
    rcases hxc with rfl | rfl
    · exact hc
    · exact (hp_spec c hc).2.1
  · ext p; refine ⟨fun hpQ ↦ ?_, fun hpP₀ ↦ ?_⟩
    · obtain ⟨_, c, c', hcc', rfl⟩ := hQ_pairs p hpQ
      rw [(hp_iff hcc'.1).mp hcc']; exact Finset.mem_image.mpr ⟨c, Set.mem_toFinset.mpr hcc'.1, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hpP₀
      have hcC : c ∈ C := Set.mem_toFinset.mp hc
      obtain ⟨q, hqQ, hcq⟩ := Finset.mem_biUnion.mp
        (show c ∈ (Q.biUnion id : Set (ι → ZMod 2)) by rwa [hQ_union])
      obtain ⟨_, a, b, hab, rfl⟩ := hQ_pairs q hqQ
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hcq
      rcases hcq with rfl | rfl
      · rwa [← (hp_iff hcC).mp hab]
      · rw [← (hp_iff hcC).mp hab.symm, Finset.pair_comm]; exact hqQ

/-- The codewords of any NP1CC `C` admit a unique partition into 2-element partner pairs. -/
theorem existsUnique_partner_partition {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    ∃! P : Finset (Finset (ι → ZMod 2)),
      (∀ p ∈ P, p.card = 2 ∧ ∃ c c', IsPartner C c c' ∧ p = {c, c'}) ∧
      (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint id ∧
      (P.biUnion id : Set (ι → ZMod 2)) = C :=
  partner_partition_of_forall_existsUnique fun _ hc ↦ existsUnique_partner hC hc

private lemma natCard_eq_two_mul_of_pair_partition {C : Set (ι → ZMod 2)}
    {P : Finset (Finset (ι → ZMod 2))} (hP_pairs : ∀ p ∈ P, p.card = 2)
    (hP_disj : (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint id)
    (hP_union : (P.biUnion id : Set (ι → ZMod 2)) = C) : Nat.card C = 2 * P.card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hto : C.toFinset = P.biUnion id := by
    ext x; rw [Set.mem_toFinset, ← hP_union, Finset.mem_coe]
  rw [hto, Finset.card_biUnion hP_disj]; simp_rw [id_eq]
  rw [Finset.sum_congr rfl fun p hp ↦ hP_pairs p hp, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The codewords of an NP1CC `C` of length `2 ^ r` partition uniquely into `2 ^ (2 ^ r - r - 1)`
unordered partner pairs `{c, c'}`. -/
theorem cor_pair_parts {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) {r : ℕ}
    (hn : Fintype.card ι = 2 ^ r) :
    ∃! P : Finset (Finset (ι → ZMod 2)),
      (∀ p ∈ P, p.card = 2 ∧ ∃ c c', IsPartner C c c' ∧ p = {c, c'}) ∧
      (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint id ∧
      (P.biUnion id : Set (ι → ZMod 2)) = C ∧
      P.card = 2 ^ (2 ^ r - r - 1) := by
  obtain ⟨r', _, hn', hcard'⟩ := hC.exists_params
  have hr_eq : r' = r := Nat.pow_right_injective (by decide : 2 ≤ 2) (hn'.symm.trans hn)
  rw [hr_eq] at hcard'
  obtain ⟨P, ⟨hP_pairs, hP_disj, hP_union⟩, hP_uniq⟩ := existsUnique_partner_partition hC
  have hP_card : P.card = 2 ^ (2 ^ r - r - 1) := by
    have hcard_eq := natCard_eq_two_mul_of_pair_partition (fun p hp ↦ (hP_pairs p hp).1)
      hP_disj hP_union
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    have hpow : 2 * 2 ^ (2 ^ r - r - 1) = 2 ^ (2 ^ r - r) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 0 < 2 ^ r - r)]
    rw [hcard'] at hcard_eq; omega
  refine ⟨P, ⟨hP_pairs, hP_disj, hP_union, hP_card⟩, fun Q ⟨hQ1, hQ2, hQ3, _⟩ ↦
    hP_uniq Q ⟨hQ1, hQ2, hQ3⟩⟩

/-- In any NP1CC `C`, every word is covered by at most two codewords, and the number of words
covered by two codewords equals `Nat.card C`. -/
theorem thm_covered_twice {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    Nat.card ↥{x : ι → ZMod 2 |
      Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) = 2} = Nat.card C ∧
    ∀ x : ι → ZMod 2, Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) ≤ 2 := by
  classical
  have hmem := (np1cc_overCovering_eq_one_and_card_mem hC).2
  have hCF : (C.toFinset : Set (ι → ZMod 2)) = C := Set.coe_toFinset C
  have hle2 : ∀ x : ι → ZMod 2, Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) ≤ 2 :=
    fun x ↦ by
      have hx := hmem x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h1 | h2 <;> omega
  let S₂ : Finset (ι → ZMod 2) :=
    Finset.univ.filter fun x ↦ (hammingBall x 1 ∩ C.toFinset).card = 2
  have hS₂_card : S₂.card =
      Nat.card ↥{x : ι → ZMod 2 |
        Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) = 2} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext x
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      Set.mem_ofPred_eq, natCard_inter_hammingBall_eq hCF]
  have hsum_all : ∑ x : ι → ZMod 2, (hammingBall x 1 ∩ C.toFinset).card =
      2 ^ Fintype.card ι + C.toFinset.card := by
    rw [sum_card_inter_hammingBall 1 Finset.univ C.toFinset, Finset.sum_congr rfl fun c _ ↦ by
      rw [Finset.univ_inter, card_hammingBall_one], Finset.sum_const, smul_eq_mul, mul_add,
      mul_one, Set.toFinset_card, ← Nat.card_eq_fintype_card, hC.card_mul_eq_two_pow]
  have hsum_split : ∑ x : ι → ZMod 2, (hammingBall x 1 ∩ C.toFinset).card =
      2 ^ Fintype.card ι + S₂.card := by
    have hval : ∀ x ∈ (Finset.univ : Finset (ι → ZMod 2)),
        (hammingBall x 1 ∩ C.toFinset).card = 1 + if x ∈ S₂ then 1 else 0 := fun x _ ↦ by
      have hx := hmem x; rw [natCard_inter_hammingBall_eq hCF] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h1 | h2
      · simp [S₂, h1]
      · have hin : x ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩; simp [h2, hin]
    rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const, card_univ_pi_zmod2,
      smul_eq_mul, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
  have hCF_card : C.toFinset.card = Nat.card C := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  refine ⟨?_, hle2⟩; rw [← hS₂_card, ← hCF_card]; omega

/-- A word `x` is covered by two codewords of an NP1CC `C` if and only if `x` is a midword or
belongs to a Type I pair. -/
theorem covered_twice_iff_isMidword_or_typeI {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    (x : ι → ZMod 2) :
    Nat.card ↥((hammingBall x 1 : Set (ι → ZMod 2)) ∩ C) = 2 ↔
      IsMidword C x ∨ ∃ c' ∈ C, IsTypeIPair C x c' := by
  classical
  constructor
  · intro h2
    by_cases hxC : x ∈ C
    · right; rw [natCard_inter_hammingBall_eq (CF := C.toFinset) (Set.coe_toFinset C)] at h2
      have hx_mem : x ∈ hammingBall x 1 ∩ C.toFinset :=
        Finset.mem_inter.mpr ⟨self_mem_hammingBall x 1, Set.mem_toFinset.mpr hxC⟩
      obtain ⟨c', hc'⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx_mem, h2])
      obtain ⟨hne, hc'_ball⟩ := Finset.mem_erase.mp (by rw [hc']; simp :
        c' ∈ (hammingBall x 1 ∩ C.toFinset).erase x)
      obtain ⟨hc'_dist, hc'_C⟩ := Finset.mem_inter.mp hc'_ball
      have hc'C : c' ∈ C := Set.mem_toFinset.mp hc'_C
      have hdist1 : hammingDist x c' = 1 := by
        have := hammingDist_pos.mpr hne.symm; have := mem_hammingBall.mp hc'_dist; omega
      exact ⟨c', hc'C, ⟨hxC, hc'C, hne.symm, by omega⟩, hdist1⟩
    · left; exact ⟨hxC, h2⟩
  · rintro (hm | ⟨c', _, hI⟩)
    · exact hm.card_inter_eq_two
    · have hge2 := two_le_natCard_of_pair (S := (hammingBall x 1 : Set (ι → ZMod 2)) ∩ C)
        hI.1.2.2.1 ⟨by simp, hI.1.1⟩ ⟨by simpa [mem_hammingBall] using hI.2.le, hI.1.2.1⟩
      have hle2 := (thm_covered_twice hC).2 x; omega

/-- A word `x` is a midword of an NP1CC `C` if and only if it lies in the intersection
`hammingBall c 1 ∩ hammingBall c' 1` of the radius-`1` balls of some Type II pair `{c, c'}`. -/
theorem isMidword_iff_exists_typeIIPair {C : Set (ι → ZMod 2)} (hC : IsNP1CC C)
    (x : ι → ZMod 2) :
    IsMidword C x ↔
      ∃ c c' : ι → ZMod 2, IsTypeIIPair C c c' ∧ x ∈ hammingBall c 1 ∩ hammingBall c' 1 := by
  classical
  constructor
  · intro hm
    have h2 := hm.card_inter_eq_two
    rw [natCard_inter_hammingBall_eq (CF := C.toFinset) (Set.coe_toFinset C)] at h2
    obtain ⟨c, c', hne, hset⟩ := Finset.card_eq_two.mp h2
    have hmem : ∀ z, z ∈ ({c, c'} : Finset (ι → ZMod 2)) ↔
        z ∈ hammingBall x 1 ∩ C.toFinset := fun z ↦ by rw [← hset]
    have hc_ball := mem_hammingBall.mp (Finset.mem_inter.mp ((hmem c).mp (by simp))).1
    have hc'_ball := mem_hammingBall.mp (Finset.mem_inter.mp ((hmem c').mp (by simp))).1
    have hcC : c ∈ C := Set.mem_toFinset.mp (Finset.mem_inter.mp ((hmem c).mp (by simp))).2
    have hc'C : c' ∈ C := Set.mem_toFinset.mp (Finset.mem_inter.mp ((hmem c').mp (by simp))).2
    have hne_xc : x ≠ c := fun h ↦ by subst h; exact hm.notMem hcC
    have hne_xc' : x ≠ c' := fun h ↦ by subst h; exact hm.notMem hc'C
    have hxc : hammingDist x c = 1 := by have := hammingDist_pos.mpr hne_xc; omega
    have hxc' : hammingDist x c' = 1 := by have := hammingDist_pos.mpr hne_xc'; omega
    obtain ⟨i, hci⟩ := (hammingDist_eq_one_iff_exists_single x c).mp hxc
    obtain ⟨j, hc'j⟩ := (hammingDist_eq_one_iff_exists_single x c').mp hxc'
    have hij : i ≠ j := fun h ↦ hne (hci.trans (h ▸ hc'j.symm))
    have hdist2 : hammingDist c c' = 2 := by
      rw [hci, hc'j, hammingDist_add_left_zmod2, hammingDist_zmod2_eq_hammingNorm_add]
      exact hammingNorm_single_add_single hij
    exact ⟨c, c', ⟨⟨hcC, hc'C, hne, by omega⟩, hdist2⟩,
      Finset.mem_inter.mpr ⟨mem_hammingBall.mpr (by rw [hammingDist_comm]; exact hc_ball),
        mem_hammingBall.mpr (by rw [hammingDist_comm]; exact hc'_ball)⟩⟩
  · rintro ⟨c, c', hII, hx⟩
    rw [Finset.mem_inter, mem_hammingBall, mem_hammingBall] at hx
    have hdx1 : hammingDist x c ≤ 1 := by rw [hammingDist_comm]; exact hx.1
    have hdx2 : hammingDist x c' ≤ 1 := by rw [hammingDist_comm]; exact hx.2
    have hx_notMem : x ∉ C := fun hxC ↦ by
      have hcx : c ≠ x := fun h ↦ by
        have hd := hII.2; rw [h, hammingDist_comm] at hd; have := hx.2; omega
      have hc'x : c' ≠ x := fun h ↦ by
        have hd := hII.2; rw [h] at hd; have := hx.1; omega
      have hx_eq1 : x = partner C c :=
        (isPartner_iff_eq_partner hC hII.1.1).mp ⟨hII.1.1, hxC, hcx, by have := hx.1; omega⟩
      have hc'_eq : c' = partner C c := (isPartner_iff_eq_partner hC hII.1.1).mp hII.1
      exact hc'x (hc'_eq.trans hx_eq1.symm)
    have hge2 := two_le_natCard_of_pair (S := (hammingBall x 1 : Set (ι → ZMod 2)) ∩ C)
      hII.1.2.2.1 ⟨mem_hammingBall.mpr hdx1, hII.1.1⟩ ⟨mem_hammingBall.mpr hdx2, hII.1.2.1⟩
    exact ⟨hx_notMem, le_antisymm (cor_cover_nonC hC hx_notMem) hge2⟩

end PartnersCapsulesAndCoveredTwice

/-! ### 4. Erratum 1, and witnesses -/

section SufficientConditionsAndErratum

variable {ι : Type*} [Fintype ι]

/-- **Erratum 1 counterexample**: at length `n = 1`, the full code
`C = Set.univ : Set (Fin 1 → ZMod 2)` has even cardinality `2`, partitions into the single pair
`{0, 1}` at distance `1 ≤ 2`, and its capsule partitions `Fin 1 → ZMod 2`, yet `¬ IsNP1CC C`. -/
theorem erratum_cor_nearly_part_disproof :
    let C : Set (Fin 1 → ZMod 2) := Set.univ
    let P : Finset (Finset (Fin 1 → ZMod 2)) := {({0, 1} : Finset (Fin 1 → ZMod 2))}
    Even (Nat.card C) ∧ Nat.card C = 2 ∧ P.card = Nat.card C / 2 ∧
      (∀ p ∈ P, p.card = 2 ∧ ∃ c c', p = {c, c'} ∧ hammingDist c c' ≤ 2) ∧
      (P : Set (Finset (Fin 1 → ZMod 2))).PairwiseDisjoint id ∧
      (P.biUnion id : Set (Fin 1 → ZMod 2)) = C ∧
      (P : Set (Finset (Fin 1 → ZMod 2))).PairwiseDisjoint
        (fun p ↦ p.biUnion fun c ↦ hammingBall c 1) ∧
      P.biUnion (fun p ↦ p.biUnion fun c ↦ hammingBall c 1) = Finset.univ ∧
      ¬ IsNP1CC C := by
  intro C P
  have hcardC : Nat.card C = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_setUniv, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ZMod.card]; decide
  have h01 : (0 : Fin 1 → ZMod 2) ≠ 1 := fun h ↦ by simpa using congrFun h 0
  have hP_union : (P.biUnion id : Set (Fin 1 → ZMod 2)) = C := by
    ext x; simp only [P, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_singleton, id_eq, C,
      Set.mem_univ, iff_true]
    refine ⟨{0, 1}, rfl, ?_⟩
    rcases (by revert x; decide : x 0 = 0 ∨ x 0 = 1) with hx | hx
    · have : x = 0 := funext fun i ↦ by fin_cases i; exact hx
      subst this; simp
    · have : x = 1 := funext fun i ↦ by fin_cases i; exact hx
      subst this; simp
  have hCap_union : P.biUnion (fun p ↦ p.biUnion fun c ↦ hammingBall c 1) = Finset.univ := by
    ext x; simp only [P, Finset.mem_biUnion, Finset.mem_singleton, mem_hammingBall, Finset.mem_univ,
      iff_true]
    exact ⟨{0, 1}, rfl, 0, by simp, hammingDist_le_card_fintype.trans (by simp)⟩
  refine ⟨⟨1, by omega⟩, hcardC, by rw [hcardC]; decide, fun p hp ↦ ?_,
    by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _, hP_union,
    by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _, hCap_union,
    fun hNP ↦ by have := hNP.two_le_card; simp at this⟩
  rw [Finset.mem_singleton] at hp; subst hp
  exact ⟨Finset.card_pair h01, 0, 1, rfl, hammingDist_le_card_fintype.trans (by simp)⟩

private lemma card_biUnion_capsules {P : Finset (Finset (ι → ZMod 2))}
    (hP_pairs : ∀ p ∈ P, p.card = 2 ∧ ∃ c c', p = {c, c'} ∧ hammingDist c c' ≤ 2)
    (hCap_disj : (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint
      (fun p ↦ p.biUnion fun c ↦ hammingBall c 1)) :
    (P.biUnion fun p ↦ p.biUnion fun c ↦ hammingBall c 1).card = P.card * (2 * Fintype.card ι) := by
  classical
  have hcap : ∀ p ∈ P, (p.biUnion fun c ↦ hammingBall c 1).card = 2 * Fintype.card ι :=
    fun p hp ↦ by
      obtain ⟨hcard2, c, c', rfl, hd⟩ := hP_pairs p hp
      rw [biUnion_pair_hammingBall_one, card_capsule (fun h ↦ by simp [h] at hcard2) hd]
  rw [Finset.card_biUnion hCap_disj, Finset.sum_congr rfl hcap, Finset.sum_const, smul_eq_mul]

/-- **Repaired `\label{cor:nearly_part}`**: if `2 ≤ Fintype.card ι` and a code `C` admits a
partition `P` into unordered pairs `{c, c'}` at distance at most `2` whose capsules partition
`ι → ZMod 2`, then `C` is an NP1CC. -/
theorem cor_nearly_part {C : Set (ι → ZMod 2)} (hn : 2 ≤ Fintype.card ι)
    {P : Finset (Finset (ι → ZMod 2))}
    (hP_pairs : ∀ p ∈ P, p.card = 2 ∧ ∃ c c', p = {c, c'} ∧ hammingDist c c' ≤ 2)
    (hP_disj : (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint id)
    (hP_union : (P.biUnion id : Set (ι → ZMod 2)) = C)
    (hCap_disj : (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint
      (fun p ↦ p.biUnion fun c ↦ hammingBall c 1))
    (hCap_union :
      (P.biUnion (fun p ↦ p.biUnion fun c ↦ hammingBall c 1) : Set (ι → ZMod 2)) = Set.univ) :
    IsNP1CC C := by
  classical
  have hC_card := natCard_eq_two_mul_of_pair_partition (fun p hp ↦ (hP_pairs p hp).1)
    hP_disj hP_union
  have hCap_univ : P.biUnion (fun p ↦ p.biUnion fun c ↦ hammingBall c 1) = Finset.univ :=
    Finset.coe_eq_univ.mp hCap_union
  have hmul : Nat.card C * Fintype.card ι = 2 ^ Fintype.card ι := by
    have h2 := card_biUnion_capsules hP_pairs hCap_disj
    rw [hCap_univ, card_univ_pi_zmod2] at h2; rw [hC_card, h2]; ring
  have hC_pos : 0 < Nat.card C := by
    have hpow : 0 < 2 ^ Fintype.card ι := by positivity
    rw [← hmul] at hpow; exact Nat.pos_of_mul_pos_right hpow
  have hC_ne : C.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hC_pos; simp at hC_pos
  have hcov : coveringRadius C ≤ 1 := by
    rw [coveringRadius_le_iff hC_ne]; intro y
    obtain ⟨p, hpP, hy_cap⟩ := Finset.mem_biUnion.mp (hCap_univ ▸ Finset.mem_univ y)
    obtain ⟨c, hc_p, hy_ball⟩ := Finset.mem_biUnion.mp hy_cap
    exact ⟨c, hP_union ▸ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hpP, hc_p⟩), hy_ball⟩
  obtain ⟨r, -, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ⟨Nat.card C, by rw [mul_comm] at hmul; exact hmul.symm⟩
  have hr1 : 1 ≤ r := by
    by_contra hr0; have : r = 0 := by omega
    rw [this, pow_zero] at hr_eq; omega
  have heven : Even (Fintype.card ι) := by
    rw [hr_eq, ← Nat.succ_pred_eq_of_pos hr1, pow_succ', Nat.pred_eq_sub_one]
    exact even_two_mul _
  exact isNP1CC_iff_even_card_mul_eq.mpr ⟨hC_ne, hcov, heven, by omega, hmul⟩

/-- A binary code `C` of length `2 ^ r` (`1 ≤ r`) and size `2 ^ (2 ^ r - r)` is an NP1CC if and
only if every codeword has exactly two codewords in its radius-`2` Hamming ball. -/
theorem cor_sufficient {C : Set (ι → ZMod 2)} {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card ι = 2 ^ r) (hcard : Nat.card C = 2 ^ (2 ^ r - r)) :
    IsNP1CC C ↔ ∀ c ∈ C, Nat.card ↥((hammingBall c 2 : Set (ι → ZMod 2)) ∩ C) = 2 := by
  classical
  refine ⟨fun hNP c hc ↦ thm_adjacent_codewords hNP hc, fun hadj ↦ ?_⟩
  have hex : ∀ c ∈ C, ∃! c', IsPartner C c c' :=
    fun c hc ↦ existsUnique_partner_of_card_two hadj hc
  obtain ⟨P, ⟨hP_pairs', hP_disj, hP_union⟩, _⟩ := partner_partition_of_forall_existsUnique hex
  have hP_pairs : ∀ p ∈ P, p.card = 2 ∧ ∃ c c', p = {c, c'} ∧ hammingDist c c' ≤ 2 :=
    fun p hp ↦ let ⟨hc, c, c', hcc', heq⟩ := hP_pairs' p hp; ⟨hc, c, c', heq, hcc'.2.2.2⟩
  have hCap_disj : (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint
      (fun p ↦ p.biUnion fun c ↦ hammingBall c 1) := fun p₁ hp₁ p₂ hp₂ hne ↦ by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨a, ha₁, hxa⟩ := Finset.mem_biUnion.mp hx₁
    obtain ⟨b, hb₂, hxb⟩ := Finset.mem_biUnion.mp hx₂
    have haC : a ∈ C := hP_union ▸ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p₁, hp₁, ha₁⟩)
    have hbC : b ∈ C := hP_union ▸ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p₂, hp₂, hb₂⟩)
    obtain ⟨_, c₁, c₁', hc₁, rfl⟩ := hP_pairs' p₁ hp₁
    by_cases hab : a = b
    · subst hab; exact Finset.disjoint_left.mp (hP_disj hp₁ hp₂ hne) ha₁ hb₂
    · have htri := hammingDist_triangle a x b
      rw [mem_hammingBall] at hxa hxb; rw [hammingDist_comm b x] at hxb
      have huniq : ∀ {y : ι → ZMod 2}, IsPartner C a y → b = y :=
        fun hy ↦ (hex a haC).unique ⟨haC, hbC, hab, by omega⟩ hy
      have hb_in_p₁ : b ∈ ({c₁, c₁'} : Finset (ι → ZMod 2)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁
        rcases ha₁ with rfl | rfl
        · rw [huniq hc₁]; simp
        · rw [huniq hc₁.symm]; simp
      exact Finset.disjoint_left.mp (hP_disj hp₁ hp₂ hne) hb_in_p₁ hb₂
  have hP_card : 2 * P.card = 2 ^ (2 ^ r - r) := by
    rw [← natCard_eq_two_mul_of_pair_partition (fun p hp ↦ (hP_pairs p hp).1) hP_disj hP_union,
      hcard]
  have hCap_union :
      (P.biUnion (fun p ↦ p.biUnion fun c ↦ hammingBall c 1) : Set (ι → ZMod 2)) = Set.univ := by
    rw [Finset.coe_eq_univ]; refine Finset.eq_univ_of_card _ ?_
    have hcard_univ : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
      rw [← Finset.card_univ, card_univ_pi_zmod2]
    rw [card_biUnion_capsules hP_pairs hCap_disj, hcard_univ]
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    calc P.card * (2 * Fintype.card ι) = (2 * P.card) * Fintype.card ι := by ring
      _ = 2 ^ (2 ^ r - r) * 2 ^ r := by rw [hP_card, hn]
      _ = 2 ^ Fintype.card ι := by rw [← pow_add, Nat.sub_add_cancel hlt.le, ← hn]
  have hn2 : 2 ≤ Fintype.card ι := by
    rw [hn]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr)
  exact cor_nearly_part hn2 hP_pairs hP_disj hP_union hCap_disj hCap_union

/-- Intended-domain verification on `linearTypeACode 2`: verifies `thm_radius2`,
`thm_adjacent_codewords`, `thm_covered_twice`, and `partner` at length `4`. -/
theorem structure_witness_linearTypeACode_two :
    let C : Set (Option (NonzeroBitVec 2) → ZMod 2) := (linearTypeACode 2 : Set _)
    let v₀ : NonzeroBitVec 2 := ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun h 0⟩
    let x : Option (NonzeroBitVec 2) → ZMod 2 := Pi.single (some v₀) 1
    x ∉ C ∧
      Nat.card ↥((hammingBall x 2 : Set _) ∩ C) = 3 ∧
      Nat.card ↥((hammingBall (0 : Option (NonzeroBitVec 2) → ZMod 2) 2 : Set _) ∩ C) = 2 ∧
      Nat.card ↥{w : Option (NonzeroBitVec 2) → ZMod 2 |
        Nat.card ↥((hammingBall w 1 : Set _) ∩ C) = 2} = 4 ∧
      partner C 0 = Pi.single (none : Option (NonzeroBitVec 2)) 1 := by
  intro C v₀ x
  have hNP : IsNP1CC C := (isTypeA_linearTypeACode (by decide : 1 ≤ 2)).isNP1CC
  have hx_not : x ∉ C := fun hxC ↦ v₀.2 <| by
    have hsum := mem_linearTypeACode_iff.mp hxC
    rw [Fintype.sum_eq_single v₀ (fun v hv ↦ by simp [x, hv])] at hsum; simpa [x] using hsum
  have hr2 := thm_radius2 hNP hx_not
  rw [show Fintype.card (Option (NonzeroBitVec 2)) = 4 by
    rw [Fintype.card_option, card_nonzeroBitVec]; decide] at hr2
  have hcov := (thm_covered_twice hNP).1
  rw [show Nat.card C = 4 by
    change Nat.card (linearTypeACode 2) = 4; rw [natCard_linearTypeACode]; decide] at hcov
  have hp_single : IsPartner C 0 (Pi.single (none : Option (NonzeroBitVec 2)) 1) := by
    refine ⟨(linearTypeACode 2).zero_mem, ?_, fun h ↦ by simpa using congrFun h none, ?_⟩
    · change Pi.single (none : Option (NonzeroBitVec 2)) (1 : ZMod 2) ∈ linearTypeACode 2
      rw [mem_linearTypeACode_iff]; simp
    · rw [hammingDist_zero_left, hammingNorm_single_one]; decide
  exact ⟨hx_not, hr2, thm_adjacent_codewords hNP (linearTypeACode 2).zero_mem, hcov,
    ((isPartner_iff_eq_partner hNP (linearTypeACode 2).zero_mem).mp hp_single).symm⟩

/-- Intended-domain verification on `linearTypeBCode 2`: verifies `thm_radius2`,
`thm_adjacent_codewords`, `thm_covered_twice`, `IsMidword`, and `partner` at length `4`. -/
theorem structure_witness_linearTypeBCode_two :
    let v₀ : NonzeroBitVec 2 := ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun h 0⟩
    let C : Set (Option (NonzeroBitVec 2) → ZMod 2) := (linearTypeBCode 2 v₀ : Set _)
    let x : Option (NonzeroBitVec 2) → ZMod 2 := Pi.single none 1
    x ∉ C ∧
      Nat.card ↥((hammingBall x 2 : Set _) ∩ C) = 3 ∧
      Nat.card ↥((hammingBall (0 : Option (NonzeroBitVec 2) → ZMod 2) 2 : Set _) ∩ C) = 2 ∧
      Nat.card ↥{w : Option (NonzeroBitVec 2) → ZMod 2 |
        Nat.card ↥((hammingBall w 1 : Set _) ∩ C) = 2} = 4 ∧
      partner C 0 = Pi.single (none : Option (NonzeroBitVec 2)) 1 + Pi.single (some v₀) 1 ∧
      IsMidword C x := by
  intro v₀ C x
  have hNP : IsNP1CC C := (isTypeB_linearTypeBCode (by decide : 1 ≤ 2) v₀).isNP1CC
  have hx_not : x ∉ C := fun hxC ↦ v₀.2 <| by
    have hsum := mem_linearTypeBCode_iff.mp hxC; simpa [x] using hsum
  have hr2 := thm_radius2 hNP hx_not
  rw [show Fintype.card (Option (NonzeroBitVec 2)) = 4 by
    rw [Fintype.card_option, card_nonzeroBitVec]; decide] at hr2
  have hcov := (thm_covered_twice hNP).1
  rw [show Nat.card C = 4 by
    change Nat.card (linearTypeBCode 2 v₀) = 4; rw [natCard_linearTypeBCode]; decide] at hcov
  let p0 : Option (NonzeroBitVec 2) → ZMod 2 :=
    Pi.single (none : Option (NonzeroBitVec 2)) 1 + Pi.single (some v₀) 1
  have hp_mem : p0 ∈ C := by
    change p0 ∈ linearTypeBCode 2 v₀; rw [mem_linearTypeBCode_iff]
    have hsum : ∑ v : NonzeroBitVec 2, p0 (some v) • v.1 = v₀.1 := by
      rw [Fintype.sum_eq_single v₀ (fun v hv ↦ by simp [p0, hv])]; simp [p0]
    have hnone_val : p0 none = 1 := by simp [p0]
    rw [hsum, hnone_val, one_smul]; exact zmod2_pi_add_self v₀.1
  have hne_none : (none : Option (NonzeroBitVec 2)) ≠ some v₀ := by simp
  have hp_single : IsPartner C 0 p0 :=
    ⟨(linearTypeBCode 2 v₀).zero_mem, hp_mem, fun h ↦ by
      have h0 := congrFun h none; simp [p0] at h0,
      by rw [hammingDist_zero_left]; exact (hammingNorm_single_add_single hne_none).le⟩
  have hmid : IsMidword C x := by
    refine (isMidword_iff_exists_typeIIPair hNP x).mpr ⟨0, p0, ⟨hp_single, ?_⟩, ?_⟩
    · rw [hammingDist_zero_left]; exact hammingNorm_single_add_single hne_none
    · refine Finset.mem_inter.mpr ⟨mem_hammingBall.mpr ?_, mem_hammingBall.mpr ?_⟩
      · rw [hammingDist_zero_left]
        exact (hammingNorm_single_one (none : Option (NonzeroBitVec 2))).le
      · rw [hammingDist_zmod2_eq_hammingNorm_add, add_comm, ← add_assoc, zmod2_pi_add_self,
          zero_add]
        exact (hammingNorm_single_one (some v₀)).le
  exact ⟨hx_not, hr2, thm_adjacent_codewords hNP (linearTypeBCode 2 v₀).zero_mem, hcov,
    ((isPartner_iff_eq_partner hNP (linearTypeBCode 2 v₀).zero_mem).mp hp_single).symm, hmid⟩

end SufficientConditionsAndErratum

end Papers.arxiv_2405_00258
