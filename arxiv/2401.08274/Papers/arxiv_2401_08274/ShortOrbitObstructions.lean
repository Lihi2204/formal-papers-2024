module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hetman, "Steiner systems
   S(2,6,121/126), S(2,7,169) based on difference families", arXiv:2401.08274,
   https://arxiv.org/abs/2401.08274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceFamily.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-Orbit Relative Difference Family Non-Existence Obstructions

Deductive cyclic non-existence proofs for two of the `k ∣ v` parameter triples listed in
Section 3 (`main.tex` line 37, `arXiv:2401.08274`, source dated 2025-04-09):

1. `not_isRelativeDifferenceFamily_120_8`: no `(120, 8, 8, 1)` short-orbit relative difference
   family exists in `ZMod 120` relative to `ZMod.zmodOrderSubgroup 120 8`.
   Projecting modulo `8` yields a `2`-block fiber correlation identity over `ZMod 8`; quadratic
   character relations at orders `2`, `4`, and `8` force `c₁(0) + c₁(1) ≡ 2 (mod 4)`,
   contradicting `c₁(0) + c₁(1) = 0`.
2. `not_isRelativeDifferenceFamily_153_9`: no `(153, 9, 9, 1)` short-orbit relative difference
   family exists in `ZMod 153` relative to `ZMod.zmodOrderSubgroup 153 9`.
   Projecting modulo `9` forces both blocks to have mod-`3` quadratic character `χ₃ = 9`, whence
   their mod-`3` fiber sums satisfy `u ≡ v ≡ w ≢ 0 (mod 3)` and their mod-`9` difference skew
   `d₂ - d₄` satisfies `d₂ - d₄ ≡ w² ≡ 1 (mod 3)`, contradicting `∑ (d₂ - d₄) = 0`.

## Main declarations

- `not_isRelativeDifferenceFamily_120_8`, `not_isRelativeDifferenceFamily_120_8_all`,
  `not_isRelativeDifferenceFamily_153_9`, `not_isRelativeDifferenceFamily_153_9_all`.

## Source correspondence

Anchored to Section 3 (`main.tex` line 37, `arXiv:2401.08274`, source dated 2025-04-09).

## Formalization Notes

Among the `12` negative search claims on `main.tex` line 37, this module deductively rules out
cyclic short-orbit relative difference families in `ZMod 120` (`(120, 8, 8, 1)`) and `ZMod 153`
(`(153, 9, 9, 1)`) relative to any subgroup `H`, while `ShortOrbit231.lean` deductively rules out
`(231, 11, 11, 1)` in `ZMod 231`. The remaining `9` negative line-37 search reports reflect
external Java program execution with no deductive proof in the preprint (`main.tex` line 21);
see `README.md` (`## Formalization Notes` §3).
-/

public section

namespace Papers.arxiv_2401_08274

open ZMod
open scoped Finset

section ShortOrbitObstructions

private lemma sq_ne_of_between {a n k : ℤ} (hn : 0 ≤ n) (h1 : n ^ 2 < k) (h2 : k < (n + 1) ^ 2) :
    a ^ 2 ≠ k := by
  intro ha
  have hcas : a ≤ -(n + 1) ∨ (-n ≤ a ∧ a ≤ n) ∨ n + 1 ≤ a := by omega
  rcases hcas with h | ⟨hlo, hhi⟩ | h
  · have : (n + 1) ^ 2 ≤ a ^ 2 := by nlinarith
    linarith
  · have : a ^ 2 ≤ n ^ 2 := by nlinarith
    linarith
  · have : (n + 1) ^ 2 ≤ a ^ 2 := by nlinarith
    linarith

private lemma zmod_relDiffFamily_mod_eq {m k : ℕ} [NeZero m] [NeZero k]
    (hcop : Nat.Coprime m k) {ι : Type*} [Fintype ι] {F : ι → Finset (ZMod (m * k))}
    (hF : Finset.IsRelativeDifferenceFamily (m * k) k k 1 (zmodOrderSubgroup (m * k) k) F) :
    let π := ZMod.castHom (dvd_mul_left k m) (ZMod k)
    let cnt : ι → ZMod k → ℤ := fun i r ↦ ((F i).filter fun x ↦ π x = r).card
    (∀ i : ι, ∑ r : ZMod k, cnt i r = (k : ℤ)) ∧
    (∀ s : ZMod k,
      ∑ i : ι, ∑ r : ZMod k, cnt i (r + s) * cnt i r =
        (m - 1 : ℤ) + if s = 0 then ((Fintype.card ι * k : ℕ) : ℤ) else 0) := by
  classical
  intro π cnt
  have hm0 : 0 < m := NeZero.pos m
  have hk0 : 0 < k := NeZero.pos k
  have hv0 : 0 < m * k := Nat.mul_pos hm0 hk0
  have hdvd : k ∣ m * k := dvd_mul_left k m
  let H := zmodOrderSubgroup (m * k) k
  constructor
  · intro i
    have hsum :
        ∑ r : ZMod k, ((F i).filter fun x ↦ π x = r).card = #(F i) := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := π) (s := F i)
        (t := (Finset.univ : Finset (ZMod k))) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [hF.card_block i] at hsum
    simpa [cnt] using congrArg (Nat.cast : ℕ → ℤ) hsum
  · have hbij : Function.Bijective (fun x : H ↦ π x.1) := by
      have hinj : Function.Injective (fun x : H ↦ π x.1) := by
        intro x y hxy
        dsimp only at hxy
        have hsub_mem : x.1 - y.1 ∈ H := H.sub_mem x.2 y.2
        have hsub_zero : π (x.1 - y.1) = 0 := by rw [map_sub, hxy, sub_self]
        have hm_dvd : m ∣ (x.1 - y.1).val := by
          have hm_eq : (m * k) / k = m := Nat.mul_div_cancel m hk0
          simpa [H, hm_eq] using (ZMod.mem_zmodOrderSubgroup_iff hv0 hk0 hdvd).mp hsub_mem
        have hk_dvd : k ∣ (x.1 - y.1).val := by
          have h0 : π (((x.1 - y.1).val : ℕ) : ZMod (m * k)) = 0 := by
            simpa [ZMod.natCast_zmod_val] using hsub_zero
          rw [map_natCast] at h0
          exact (ZMod.natCast_eq_zero_iff _ k).mp h0
        have hv_dvd : m * k ∣ (x.1 - y.1).val := hcop.mul_dvd_of_dvd_of_dvd hm_dvd hk_dvd
        have hv_lt : (x.1 - y.1).val < m * k := ZMod.val_lt _
        have hval0 : (x.1 - y.1).val = 0 := Nat.eq_zero_of_dvd_of_lt hv_dvd hv_lt
        have hdiff0 : x.1 - y.1 = 0 := by
          rw [← ZMod.natCast_zmod_val (x.1 - y.1), hval0, Nat.cast_zero]
        exact Subtype.ext (sub_eq_zero.mp hdiff0)
      have hcard : Fintype.card H = Fintype.card (ZMod k) := by
        rw [← Nat.card_eq_fintype_card, ZMod.card_zmodOrderSubgroup hv0 hk0 hdvd, ZMod.card]
      exact (Fintype.bijective_iff_injective_and_card (fun x : H ↦ π x.1)).mpr ⟨hinj, hcard⟩
    have hfib_card :
        ∀ s : ZMod k, #(Finset.univ.filter fun g : ZMod (m * k) ↦ π g = s) = m := by
      have hconst : ∀ s : ZMod k,
          #(Finset.univ.filter fun g : ZMod (m * k) ↦ π g = s) =
            #(Finset.univ.filter fun g : ZMod (m * k) ↦ π g = 0) := by
        intro s
        refine Finset.card_bij (fun g _ ↦ g - (s.val : ZMod (m * k))) ?_ ?_ ?_
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          rw [map_sub, hg, map_natCast, ZMod.natCast_zmod_val, sub_self]
        · intro a _ b _ hab
          exact sub_left_injective hab
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          refine ⟨g + (s.val : ZMod (m * k)), ?_, by ring⟩
          rw [map_add, hg, zero_add, map_natCast, ZMod.natCast_zmod_val]
      have htot :
          ∑ s : ZMod k, #(Finset.univ.filter fun g : ZMod (m * k) ↦ π g = s) = m * k := by
        have h := Finset.card_eq_sum_card_fiberwise (f := π)
          (s := (Finset.univ : Finset (ZMod (m * k))))
          (t := (Finset.univ : Finset (ZMod k))) (fun _ _ ↦ Finset.mem_univ _)
        simpa [ZMod.card] using h.symm
      intro s
      have hmul : k * #(Finset.univ.filter fun g : ZMod (m * k) ↦ π g = 0) = m * k := by
        calc
          k * #(Finset.univ.filter fun g : ZMod (m * k) ↦ π g = 0)
              = ∑ _ : ZMod k, #(Finset.univ.filter fun g : ZMod (m * k) ↦ π g = 0) := by
                simp [ZMod.card]
          _ = ∑ s' : ZMod k, #(Finset.univ.filter fun g : ZMod (m * k) ↦ π g = s') := by
                refine Finset.sum_congr rfl fun s' _ ↦ (hconst s').symm
          _ = m * k := htot
      rw [hconst s]
      exact mul_left_cancel₀ hk0.ne' (hmul.trans (mul_comm m k))
    intro s
    let S : Finset (ZMod (m * k)) := Finset.univ.filter fun g ↦ π g = s
    have hnat :
        ∑ i : ι, ∑ r : ZMod k,
            ((F i).filter fun x ↦ π x = r + s).card * ((F i).filter fun y ↦ π y = r).card =
          (m - 1) + if s = 0 then Fintype.card ι * k else 0 := by
      have hblock : ∀ A : Finset (ZMod (m * k)),
          ∑ r : ZMod k,
              ((A.filter fun x ↦ π x = r + s).card * (A.filter fun y ↦ π y = r).card) =
            ∑ g ∈ S, Finset.addDiffCount A A g := by
        intro A
        let P := (A ×ˢ A).filter fun p : ZMod (m * k) × ZMod (m * k) ↦ π (p.1 - p.2) = s
        have h1 :
            ∑ r : ZMod k,
                ((A.filter fun x ↦ π x = r + s).card * (A.filter fun y ↦ π y = r).card) =
              #P := by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (f := fun p : ZMod (m * k) × ZMod (m * k) ↦ π p.2)
            (s := P) (t := (Finset.univ : Finset (ZMod k))) (fun _ _ ↦ Finset.mem_univ _)
          rw [hfib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.card_product]
          congr 1
          ext p
          simp only [P, Finset.mem_filter, Finset.mem_product, map_sub]
          constructor
          · rintro ⟨⟨hp1, hr1⟩, ⟨hp2, hr2⟩⟩
            exact ⟨⟨⟨hp1, hp2⟩, by rw [hr1, hr2, add_sub_cancel_left]⟩, hr2⟩
          · rintro ⟨⟨⟨hp1, hp2⟩, hs⟩, hr2⟩
            exact ⟨⟨hp1, by rw [← hs, hr2]; ring⟩, ⟨hp2, hr2⟩⟩
        have h2 : ∑ g ∈ S, Finset.addDiffCount A A g = #P := by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (f := fun p : ZMod (m * k) × ZMod (m * k) ↦ p.1 - p.2)
            (s := P) (t := S) (fun p hp ↦ by
              rw [Finset.mem_coe, Finset.mem_filter] at hp
              rw [Finset.mem_coe, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hp.2⟩)
          rw [hfib]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          rw [Finset.addDiffCount_def]
          congr 1
          ext p
          simp only [P, Finset.mem_filter, Finset.mem_product, sub_eq_add_neg]
          constructor
          · intro hp
            exact ⟨⟨hp.1, by rw [hp.2, hg]⟩, hp.2⟩
          · intro hp
            exact ⟨hp.1.1, hp.2⟩
        exact h1.trans h2.symm
      calc
        ∑ i : ι, ∑ r : ZMod k,
              ((F i).filter fun x ↦ π x = r + s).card * ((F i).filter fun y ↦ π y = r).card
            = ∑ i : ι, ∑ g ∈ S, Finset.addDiffCount (F i) (F i) g :=
              Finset.sum_congr rfl fun i _ ↦ hblock (F i)
        _ = ∑ g ∈ S, ∑ i : ι, Finset.addDiffCount (F i) (F i) g := Finset.sum_comm
        _ = (m - 1) + if s = 0 then Fintype.card ι * k else 0 := by
              obtain ⟨h₀, hh₀, hh₀_uniq⟩ := hbij.existsUnique s
              have hS_split :
                  ∑ g ∈ S, (∑ i : ι, Finset.addDiffCount (F i) (F i) g) =
                    (∑ g ∈ S.filter (fun g ↦ g ∈ H),
                      ∑ i : ι, Finset.addDiffCount (F i) (F i) g) +
                    (∑ g ∈ S.filter (fun g ↦ g ∉ H),
                      ∑ i : ι, Finset.addDiffCount (F i) (F i) g) := by
                rw [← Finset.sum_filter_add_sum_filter_not S (fun g ↦ g ∈ H)]
              have hSH : S.filter (fun g ↦ g ∈ H) = {h₀.1} := by
                ext g
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · rintro ⟨hgπ, hgH⟩
                  exact congrArg Subtype.val (hh₀_uniq ⟨g, hgH⟩ hgπ)
                · rintro rfl
                  exact ⟨hh₀, h₀.2⟩
              have hS_notH_card : #(S.filter (fun g ↦ g ∉ H)) = m - 1 := by
                have hadd := Finset.card_filter_add_card_filter_not (s := S) (fun g ↦ g ∈ H)
                rw [hSH, Finset.card_singleton, hfib_card s] at hadd
                omega
              have hsum_notH :
                  ∑ g ∈ S.filter (fun g ↦ g ∉ H),
                      ∑ i : ι, Finset.addDiffCount (F i) (F i) g = m - 1 := by
                calc
                  ∑ g ∈ S.filter (fun g ↦ g ∉ H),
                        ∑ i : ι, Finset.addDiffCount (F i) (F i) g
                      = ∑ _ ∈ S.filter (fun g ↦ g ∉ H), 1 := by
                        refine Finset.sum_congr rfl fun g hg ↦ ?_
                        simp only [Finset.mem_filter] at hg
                        exact hF.sum_diffCount_eq_of_notMem hg.2
                  _ = m - 1 := by simp [hS_notH_card]
              have hsum_H :
                  ∑ g ∈ S.filter (fun g ↦ g ∈ H),
                      ∑ i : ι, Finset.addDiffCount (F i) (F i) g =
                    if s = 0 then Fintype.card ι * k else 0 := by
                rw [hSH, Finset.sum_singleton]
                by_cases hs0 : s = 0
                · have hh0_zero : h₀.1 = 0 := by
                    have huniq0 := hh₀_uniq 0 (by simp [hs0])
                    exact (congrArg Subtype.val huniq0).symm
                  simp [hs0, hh0_zero, Finset.addDiffCount_self_zero, hF.card_block]
                · have hh0_ne : h₀.1 ≠ 0 := by
                    intro h0
                    apply hs0
                    rw [← hh₀, h0, map_zero]
                  simp only [hs0, ↓reduceIte]
                  exact hF.sum_diffCount_eq_zero hh0_ne h₀.2
              rw [hS_split, hsum_H, hsum_notH, add_comm]
    have hnat_z :
        ((∑ i : ι, ∑ r : ZMod k,
            ((F i).filter fun x ↦ π x = r + s).card *
              ((F i).filter fun y ↦ π y = r).card : ℕ) : ℤ) =
          (((m - 1) + if s = 0 then Fintype.card ι * k else 0 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hnat_z
    rw [hnat_z]
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    split_ifs <;> simp [hm1]

private lemma sum_zmod8 (f : ZMod 8 → ℤ) :
    ∑ r : ZMod 8, f r = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  have hu : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sum_zmod9 (f : ZMod 9 → ℤ) :
    ∑ r : ZMod 9, f r = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have hu : (Finset.univ : Finset (ZMod 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

private lemma int_sum_sq_eq_four_cases {d0 d1 : ℤ} (hev0 : d0 % 2 = 0) (hev1 : d1 % 2 = 0)
    (hsq : d0 ^ 2 + d1 ^ 2 = 16) :
    (d0 ^ 2 = 0 ∧ d1 ^ 2 = 16) ∨ (d0 ^ 2 = 16 ∧ d1 ^ 2 = 0) := by
  rcases Int.dvd_of_emod_eq_zero hev0 with ⟨k, rfl⟩
  rcases Int.dvd_of_emod_eq_zero hev1 with ⟨l, rfl⟩
  have hkl : k ^ 2 + l ^ 2 = 4 := by linarith
  have hk_bd : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by
    have : k ≤ -3 ∨ (-2 ≤ k ∧ k ≤ 2) ∨ 3 ≤ k := by omega
    rcases this with h | h | h
    · have : k ^ 2 ≥ 9 := by nlinarith
      nlinarith [sq_nonneg l]
    · omega
    · have : k ^ 2 ≥ 9 := by nlinarith
      nlinarith [sq_nonneg l]
  rcases hk_bd with rfl | rfl | rfl | rfl | rfl
  · right; have : l = 0 := by nlinarith
    subst this; norm_num
  · exfalso
    exact absurd (by linarith : l ^ 2 = 3)
      (sq_ne_of_between (by decide : (0 : ℤ) ≤ 1) (by decide) (by decide))
  · left; have hl2 : l ^ 2 = 4 := by linarith
    norm_num; linarith
  · exfalso
    exact absurd (by linarith : l ^ 2 = 3)
      (sq_ne_of_between (by decide : (0 : ℤ) ≤ 1) (by decide) (by decide))
  · right; have : l = 0 := by nlinarith
    subst this; norm_num

private lemma int_pair_sq_ne_three {x y : ℤ} : x ^ 2 + y ^ 2 ≠ 3 := by
  intro h3
  have hx_bd : x = -1 ∨ x = 0 ∨ x = 1 := by
    have : x ≤ -2 ∨ (-1 ≤ x ∧ x ≤ 1) ∨ 2 ≤ x := by omega
    rcases this with h | h | h
    · have : x ^ 2 ≥ 4 := by nlinarith
      nlinarith [sq_nonneg y]
    · omega
    · have : x ^ 2 ≥ 4 := by nlinarith
      nlinarith [sq_nonneg y]
  rcases hx_bd with rfl | rfl | rfl
  · exact absurd (by linarith : y ^ 2 = 2)
      (sq_ne_of_between (by decide : (0 : ℤ) ≤ 1) (by decide) (by decide))
  · exact absurd (by linarith : y ^ 2 = 3)
      (sq_ne_of_between (by decide : (0 : ℤ) ≤ 1) (by decide) (by decide))
  · exact absurd (by linarith : y ^ 2 = 2)
      (sq_ne_of_between (by decide : (0 : ℤ) ≤ 1) (by decide) (by decide))

private lemma eo_even_of_sq {e o : ℤ} (hsum : e + o = 8)
    (hsq : (e - o) ^ 2 = 0 ∨ (e - o) ^ 2 = 16) : 2 ∣ e ∧ 2 ∣ o := by
  rcases hsq with h | h
  · have : e - o = 0 := sq_eq_zero_iff.mp h
    refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩⟩ <;> omega
  · have hmul : (e - o - 4) * (e - o + 4) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with h1 | h1
    · refine ⟨⟨3, ?_⟩, ⟨1, ?_⟩⟩ <;> omega
    · refine ⟨⟨1, ?_⟩, ⟨3, ?_⟩⟩ <;> omega

private lemma mod8_sq_mod4 {e o e' o' xi yi : ℤ} (hsum : e + o = 8)
    (he : e = 2 * e') (ho : o = 2 * o') (hpar : (xi - yi) % 2 = 0)
    (hsq : (e - o) ^ 2 = 0 ∨ (e - o) ^ 2 = 16) :
    (2 * (xi + e') * (yi + o')) % 4 =
      ((if (e - o) ^ 2 = 0 then 0 else 2) + (xi ^ 2 + yi ^ 2)) % 4 := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hpar
  have hyk : yi = xi - 2 * k := by omega
  rcases hsq with h | h
  · have heo : e - o = 0 := sq_eq_zero_iff.mp h
    have he0 : e' = 2 := by omega
    have ho0 : o' = 2 := by omega
    simp only [h, ↓reduceIte]
    rw [he0, ho0, hyk]
    have hpol : 2 * (xi + 2) * (xi - 2 * k + 2) - (0 + (xi ^ 2 + (xi - 2 * k) ^ 2)) =
        4 * (2 + 2 * xi - 2 * k - k ^ 2) := by ring
    omega
  · have hmul : (e - o - 4) * (e - o + 4) = 0 := by linear_combination h
    have hne : (e - o) ^ 2 ≠ 0 := by rw [h]; decide
    simp only [hne, ↓reduceIte]
    rw [hyk]
    rcases mul_eq_zero.mp hmul with h1 | h1
    · have he1 : e' = 3 := by omega
      have ho1 : o' = 1 := by omega
      rw [he1, ho1]
      have hpol : 2 * (xi + 3) * (xi - 2 * k + 1) - (2 + (xi ^ 2 + (xi - 2 * k) ^ 2)) =
          4 * (1 + 2 * xi - 3 * k - k ^ 2) := by ring
      omega
    · have he1 : e' = 1 := by omega
      have ho1 : o' = 3 := by omega
      rw [he1, ho1]
      have hpol : 2 * (xi + 1) * (xi - 2 * k + 3) - (2 + (xi ^ 2 + (xi - 2 * k) ^ 2)) =
          4 * (1 + 2 * xi - k - k ^ 2) := by ring
      omega

private lemma mod8_obstruction (cnt : Fin 2 → ZMod 8 → ℤ)
    (hsum' : ∀ i : Fin 2, ∑ r : ZMod 8, cnt i r = 8)
    (hcorr' : ∀ s : ZMod 8,
      ∑ i : Fin 2, ∑ r : ZMod 8, cnt i (r + s) * cnt i r =
        14 + if s = 0 then 16 else 0) : False := by
  have hcorr'' : ∀ s : ZMod 8,
      (cnt 0 (0 + s) * cnt 0 0 + cnt 0 (1 + s) * cnt 0 1 + cnt 0 (2 + s) * cnt 0 2 +
        cnt 0 (3 + s) * cnt 0 3 + cnt 0 (4 + s) * cnt 0 4 + cnt 0 (5 + s) * cnt 0 5 +
        cnt 0 (6 + s) * cnt 0 6 + cnt 0 (7 + s) * cnt 0 7) +
      (cnt 1 (0 + s) * cnt 1 0 + cnt 1 (1 + s) * cnt 1 1 + cnt 1 (2 + s) * cnt 1 2 +
        cnt 1 (3 + s) * cnt 1 3 + cnt 1 (4 + s) * cnt 1 4 + cnt 1 (5 + s) * cnt 1 5 +
        cnt 1 (6 + s) * cnt 1 6 + cnt 1 (7 + s) * cnt 1 7) =
        14 + if s = 0 then 16 else 0 := by
    intro s
    simpa only [Fin.sum_univ_two, sum_zmod8] using hcorr' s
  have hc0 :
      (cnt 0 0 * cnt 0 0 + cnt 0 1 * cnt 0 1 + cnt 0 2 * cnt 0 2 + cnt 0 3 * cnt 0 3 +
        cnt 0 4 * cnt 0 4 + cnt 0 5 * cnt 0 5 + cnt 0 6 * cnt 0 6 + cnt 0 7 * cnt 0 7) +
      (cnt 1 0 * cnt 1 0 + cnt 1 1 * cnt 1 1 + cnt 1 2 * cnt 1 2 + cnt 1 3 * cnt 1 3 +
        cnt 1 4 * cnt 1 4 + cnt 1 5 * cnt 1 5 + cnt 1 6 * cnt 1 6 + cnt 1 7 * cnt 1 7) = 30 := by
    have h := hcorr'' 0
    simp only [↓reduceIte] at h
    exact h.trans (by norm_num)
  have hc1 :
      (cnt 0 1 * cnt 0 0 + cnt 0 2 * cnt 0 1 + cnt 0 3 * cnt 0 2 + cnt 0 4 * cnt 0 3 +
        cnt 0 5 * cnt 0 4 + cnt 0 6 * cnt 0 5 + cnt 0 7 * cnt 0 6 + cnt 0 0 * cnt 0 7) +
      (cnt 1 1 * cnt 1 0 + cnt 1 2 * cnt 1 1 + cnt 1 3 * cnt 1 2 + cnt 1 4 * cnt 1 3 +
        cnt 1 5 * cnt 1 4 + cnt 1 6 * cnt 1 5 + cnt 1 7 * cnt 1 6 + cnt 1 0 * cnt 1 7) = 14 := by
    have h := hcorr'' 1
    simp only [show (1 : ZMod 8) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc2 :
      (cnt 0 2 * cnt 0 0 + cnt 0 3 * cnt 0 1 + cnt 0 4 * cnt 0 2 + cnt 0 5 * cnt 0 3 +
        cnt 0 6 * cnt 0 4 + cnt 0 7 * cnt 0 5 + cnt 0 0 * cnt 0 6 + cnt 0 1 * cnt 0 7) +
      (cnt 1 2 * cnt 1 0 + cnt 1 3 * cnt 1 1 + cnt 1 4 * cnt 1 2 + cnt 1 5 * cnt 1 3 +
        cnt 1 6 * cnt 1 4 + cnt 1 7 * cnt 1 5 + cnt 1 0 * cnt 1 6 + cnt 1 1 * cnt 1 7) = 14 := by
    have h := hcorr'' 2
    simp only [show (2 : ZMod 8) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc3 :
      (cnt 0 3 * cnt 0 0 + cnt 0 4 * cnt 0 1 + cnt 0 5 * cnt 0 2 + cnt 0 6 * cnt 0 3 +
        cnt 0 7 * cnt 0 4 + cnt 0 0 * cnt 0 5 + cnt 0 1 * cnt 0 6 + cnt 0 2 * cnt 0 7) +
      (cnt 1 3 * cnt 1 0 + cnt 1 4 * cnt 1 1 + cnt 1 5 * cnt 1 2 + cnt 1 6 * cnt 1 3 +
        cnt 1 7 * cnt 1 4 + cnt 1 0 * cnt 1 5 + cnt 1 1 * cnt 1 6 + cnt 1 2 * cnt 1 7) = 14 := by
    have h := hcorr'' 3
    simp only [show (3 : ZMod 8) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc4 :
      (cnt 0 4 * cnt 0 0 + cnt 0 5 * cnt 0 1 + cnt 0 6 * cnt 0 2 + cnt 0 7 * cnt 0 3 +
        cnt 0 0 * cnt 0 4 + cnt 0 1 * cnt 0 5 + cnt 0 2 * cnt 0 6 + cnt 0 3 * cnt 0 7) +
      (cnt 1 4 * cnt 1 0 + cnt 1 5 * cnt 1 1 + cnt 1 6 * cnt 1 2 + cnt 1 7 * cnt 1 3 +
        cnt 1 0 * cnt 1 4 + cnt 1 1 * cnt 1 5 + cnt 1 2 * cnt 1 6 + cnt 1 3 * cnt 1 7) = 14 := by
    have h := hcorr'' 4
    simp only [show (4 : ZMod 8) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc5 :
      (cnt 0 5 * cnt 0 0 + cnt 0 6 * cnt 0 1 + cnt 0 7 * cnt 0 2 + cnt 0 0 * cnt 0 3 +
        cnt 0 1 * cnt 0 4 + cnt 0 2 * cnt 0 5 + cnt 0 3 * cnt 0 6 + cnt 0 4 * cnt 0 7) +
      (cnt 1 5 * cnt 1 0 + cnt 1 6 * cnt 1 1 + cnt 1 7 * cnt 1 2 + cnt 1 0 * cnt 1 3 +
        cnt 1 1 * cnt 1 4 + cnt 1 2 * cnt 1 5 + cnt 1 3 * cnt 1 6 + cnt 1 4 * cnt 1 7) = 14 := by
    have h := hcorr'' 5
    simp only [show (5 : ZMod 8) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc6 :
      (cnt 0 6 * cnt 0 0 + cnt 0 7 * cnt 0 1 + cnt 0 0 * cnt 0 2 + cnt 0 1 * cnt 0 3 +
        cnt 0 2 * cnt 0 4 + cnt 0 3 * cnt 0 5 + cnt 0 4 * cnt 0 6 + cnt 0 5 * cnt 0 7) +
      (cnt 1 6 * cnt 1 0 + cnt 1 7 * cnt 1 1 + cnt 1 0 * cnt 1 2 + cnt 1 1 * cnt 1 3 +
        cnt 1 2 * cnt 1 4 + cnt 1 3 * cnt 1 5 + cnt 1 4 * cnt 1 6 + cnt 1 5 * cnt 1 7) = 14 := by
    have h := hcorr'' 6
    simp only [show (6 : ZMod 8) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc7 :
      (cnt 0 7 * cnt 0 0 + cnt 0 0 * cnt 0 1 + cnt 0 1 * cnt 0 2 + cnt 0 2 * cnt 0 3 +
        cnt 0 3 * cnt 0 4 + cnt 0 4 * cnt 0 5 + cnt 0 5 * cnt 0 6 + cnt 0 6 * cnt 0 7) +
      (cnt 1 7 * cnt 1 0 + cnt 1 0 * cnt 1 1 + cnt 1 1 * cnt 1 2 + cnt 1 2 * cnt 1 3 +
        cnt 1 3 * cnt 1 4 + cnt 1 4 * cnt 1 5 + cnt 1 5 * cnt 1 6 + cnt 1 6 * cnt 1 7) = 14 := by
    have h := hcorr'' 7
    simp only [show (7 : ZMod 8) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  let ev : Fin 2 → ℤ := fun i ↦ cnt i 0 + cnt i 2 + cnt i 4 + cnt i 6
  let od : Fin 2 → ℤ := fun i ↦ cnt i 1 + cnt i 3 + cnt i 5 + cnt i 7
  have h_eo : ∀ i : Fin 2, ev i + od i = 8 := by
    intro i
    have hi := hsum' i
    rw [sum_zmod8] at hi
    dsimp [ev, od]
    linarith [hi]
  have hχ2 : (ev 0 - od 0) ^ 2 + (ev 1 - od 1) ^ 2 = 16 := by
    dsimp [ev, od]
    linear_combination hc0 - hc1 + hc2 - hc3 + hc4 - hc5 + hc6 - hc7
  have hχ2_cases :
      ((ev 0 - od 0) ^ 2 = 0 ∧ (ev 1 - od 1) ^ 2 = 16) ∨
      ((ev 0 - od 0) ^ 2 = 16 ∧ (ev 1 - od 1) ^ 2 = 0) :=
    int_sum_sq_eq_four_cases (by have := h_eo 0; omega) (by have := h_eo 1; omega) hχ2
  let X : Fin 2 → ℤ := fun i ↦ (cnt i 0 + cnt i 4) - (cnt i 2 + cnt i 6)
  let Y : Fin 2 → ℤ := fun i ↦ (cnt i 1 + cnt i 5) - (cnt i 3 + cnt i 7)
  have hχ4 : X 0 ^ 2 + Y 0 ^ 2 + (X 1 ^ 2 + Y 1 ^ 2) = 16 := by
    dsimp [X, Y]
    linear_combination hc0 - hc2 + hc4 - hc6
  have h_eo_sq : ∀ i : Fin 2, (ev i - od i) ^ 2 = 0 ∨ (ev i - od i) ^ 2 = 16 := by
    intro i
    rcases hχ2_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> fin_cases i
    · exact Or.inl h0
    · exact Or.inr h1
    · exact Or.inr h0
    · exact Or.inl h1
  have h_eo_even : ∀ i : Fin 2, 2 ∣ ev i ∧ 2 ∣ od i :=
    fun i ↦ eo_even_of_sq (h_eo i) (h_eo_sq i)
  let x : Fin 2 → ℤ := fun i ↦ X i / 2
  let y : Fin 2 → ℤ := fun i ↦ Y i / 2
  have hXY_even : ∀ i : Fin 2, X i = 2 * x i ∧ Y i = 2 * y i := by
    intro i
    rcases h_eo_even i with ⟨⟨e', he'⟩, ⟨o', ho'⟩⟩
    have hX : X i = 2 * (cnt i 0 + cnt i 4 - e') := by
      dsimp [X, ev] at *; linarith
    have hY : Y i = 2 * (cnt i 1 + cnt i 5 - o') := by
      dsimp [Y, od] at *; linarith
    exact ⟨by dsimp [x]; omega, by dsimp [y]; omega⟩
  have hxy_sum : (x 0 ^ 2 + y 0 ^ 2) + (x 1 ^ 2 + y 1 ^ 2) = 4 := by
    rcases hXY_even 0 with ⟨hx0, hy0⟩
    rcases hXY_even 1 with ⟨hx1, hy1⟩
    rw [hx0, hy0, hx1, hy1] at hχ4
    linarith
  have hxy_even : ∀ i : Fin 2, (x i ^ 2 + y i ^ 2) % 2 = 0 := by
    have hnonneg0 : 0 ≤ x 0 ^ 2 + y 0 ^ 2 := by positivity
    have hnonneg1 : 0 ≤ x 1 ^ 2 + y 1 ^ 2 := by positivity
    have hne0 : x 0 ^ 2 + y 0 ^ 2 ≠ 3 := int_pair_sq_ne_three
    have hne1 : x 1 ^ 2 + y 1 ^ 2 ≠ 3 := int_pair_sq_ne_three
    have hsum := hxy_sum
    have hs0 : (x 0 ^ 2 + y 0 ^ 2) % 2 = 0 := by
      generalize x 0 ^ 2 + y 0 ^ 2 = s0 at hnonneg0 hne0 hsum ⊢
      generalize x 1 ^ 2 + y 1 ^ 2 = s1 at hnonneg1 hne1 hsum
      omega
    have hs1 : (x 1 ^ 2 + y 1 ^ 2) % 2 = 0 := by
      generalize x 0 ^ 2 + y 0 ^ 2 = s0 at hnonneg0 hne0 hsum
      generalize x 1 ^ 2 + y 1 ^ 2 = s1 at hnonneg1 hne1 hsum ⊢
      omega
    intro i; fin_cases i
    · exact hs0
    · exact hs1
  have hc1_sum :
      let a0 := cnt 0 0 - cnt 0 4
      let b0 := cnt 0 1 - cnt 0 5
      let c0 := cnt 0 2 - cnt 0 6
      let d0 := cnt 0 3 - cnt 0 7
      let a1 := cnt 1 0 - cnt 1 4
      let b1 := cnt 1 1 - cnt 1 5
      let c1 := cnt 1 2 - cnt 1 6
      let d1 := cnt 1 3 - cnt 1 7
      (a0 * b0 + b0 * c0 + c0 * d0 - d0 * a0) +
        (a1 * b1 + b1 * c1 + c1 * d1 - d1 * a1) = 0 := by
    have h2 :
        2 * (((cnt 0 0 - cnt 0 4) * (cnt 0 1 - cnt 0 5) +
            (cnt 0 1 - cnt 0 5) * (cnt 0 2 - cnt 0 6) +
            (cnt 0 2 - cnt 0 6) * (cnt 0 3 - cnt 0 7) -
            (cnt 0 3 - cnt 0 7) * (cnt 0 0 - cnt 0 4)) +
          ((cnt 1 0 - cnt 1 4) * (cnt 1 1 - cnt 1 5) +
            (cnt 1 1 - cnt 1 5) * (cnt 1 2 - cnt 1 6) +
            (cnt 1 2 - cnt 1 6) * (cnt 1 3 - cnt 1 7) -
            (cnt 1 3 - cnt 1 7) * (cnt 1 0 - cnt 1 4))) = 0 := by
      linear_combination hc1 - hc3 - hc5 + hc7
    linarith
  have hc1_mod4 : ∀ i : Fin 2,
      let a := cnt i 0 - cnt i 4
      let b := cnt i 1 - cnt i 5
      let c := cnt i 2 - cnt i 6
      let d := cnt i 3 - cnt i 7
      (a * b + b * c + c * d - d * a) % 4 =
        ((if (ev i - od i) ^ 2 = 0 then 0 else 2) + (x i ^ 2 + y i ^ 2)) % 4 := by
    intro i a b c d
    rcases h_eo_even i with ⟨⟨e', he'⟩, ⟨o', ho'⟩⟩
    rcases hXY_even i with ⟨hx, hy⟩
    have ha_c : (c - a) % 2 = 0 := by dsimp [a, c, ev] at *; omega
    have hb_d : (d - b) % 2 = 0 := by dsimp [b, d, od] at *; omega
    obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero ha_c
    obtain ⟨s, hs⟩ := Int.dvd_of_emod_eq_zero hb_d
    have hcr : c = a + 2 * r := by omega
    have hds : d = b + 2 * s := by omega
    have hpoly : a * b + b * c + c * d - d * a = 2 * a * b + 4 * (b * r + r * s) := by
      rw [hcr, hds]; ring
    have hxy_parity : (x i - y i) % 2 = 0 := by
      have hsq := hxy_even i
      have hx2 : x i ^ 2 % 2 = x i % 2 := by
        rcases Int.emod_two_eq_zero_or_one (x i) with h | h <;> simp [sq, Int.mul_emod, h]
      have hy2 : y i ^ 2 % 2 = y i % 2 := by
        rcases Int.emod_two_eq_zero_or_one (y i) with h | h <;> simp [sq, Int.mul_emod, h]
      omega
    have hax : (a - (x i + e')) % 2 = 0 := by dsimp [a, X, ev] at *; omega
    have hby : (b - (y i + o')) % 2 = 0 := by dsimp [b, Y, od] at *; omega
    have h2ab_eq : (2 * a * b) % 4 = (2 * (x i + e') * (y i + o')) % 4 := by
      obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hax
      obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero hby
      have ha' : a = x i + e' + 2 * u := by omega
      have hb' : b = y i + o' + 2 * v := by omega
      rw [ha', hb']
      have : 2 * (x i + e' + 2 * u) * (y i + o' + 2 * v) =
          2 * (x i + e') * (y i + o') + 4 * (u * (y i + o') + v * (x i + e') + 2 * u * v) := by
        ring
      omega
    have hsq_mod := mod8_sq_mod4 (h_eo i) he' ho' hxy_parity (h_eo_sq i)
    omega
  have hc0_mod := hc1_mod4 0
  have hc1_mod := hc1_mod4 1
  rcases hχ2_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [h0, ↓reduceIte, h1, OfNat.ofNat_ne_zero] at hc0_mod hc1_mod
    omega
  · simp only [h0, OfNat.ofNat_ne_zero, ↓reduceIte, h1] at hc0_mod hc1_mod
    omega

private lemma zmod_addSubgroup_eq_zmodOrderSubgroup {v k : ℕ} (hv : 0 < v) (hk0 : 0 < k)
    (hk : k ∣ v) {H : AddSubgroup (ZMod v)} (hH : Nat.card H = k) :
    H = zmodOrderSubgroup v k := by
  have : NeZero v := ⟨hv.ne'⟩
  have hle : H ≤ zmodOrderSubgroup v k := by
    intro x hx
    rw [mem_zmodOrderSubgroup_iff_nsmul_eq_zero hv hk0 hk]
    have hpow : Nat.card H • (⟨x, hx⟩ : H) = 0 := by
      have : Fintype H := Fintype.ofFinite H
      rw [Nat.card_eq_fintype_card, card_nsmul_eq_zero]
    have hcoe := congrArg (fun y : H ↦ (y : ZMod v)) hpow
    simpa [hH] using hcoe
  have hcard : Nat.card (zmodOrderSubgroup v k) ≤ Nat.card H := by
    rw [card_zmodOrderSubgroup hv hk0 hk, hH]
  exact AddSubgroup.eq_of_le_of_card_ge hle hcard

/-- No short-orbit `(120, 8, 8, 1)` relative difference family exists in `ZMod 120` relative to
`ZMod.zmodOrderSubgroup 120 8` (`main.tex` line 37). -/
theorem not_isRelativeDifferenceFamily_120_8 {ι : Type*} [Fintype ι]
    (F : ι → Finset (ZMod 120)) :
    ¬ Finset.IsRelativeDifferenceFamily 120 8 8 1 (zmodOrderSubgroup 120 8) F := by
  intro hF
  have hcnt := hF.counting_eq
  rw [one_mul] at hcnt
  have hcard : Fintype.card ι = 2 := by omega
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hFe : Finset.IsRelativeDifferenceFamily 120 8 8 1 (zmodOrderSubgroup 120 8) (F ∘ e) := by
    rcases Finset.isRelativeDifferenceFamily_iff.mp hF with ⟨hG, hU, hB, hD⟩
    refine Finset.isRelativeDifferenceFamily_iff.mpr ⟨hG, hU, fun i ↦ hB (e i), fun g hg ↦ ?_⟩
    have hsum : ∑ i : Fin 2, Finset.addDiffCount (F (e i)) (F (e i)) g =
        ∑ i : ι, Finset.addDiffCount (F i) (F i) g :=
      Fintype.sum_equiv e _ (fun i ↦ Finset.addDiffCount (F i) (F i) g) (fun _ ↦ rfl)
    exact ⟨fun hgH ↦ hsum.trans ((hD g hg).1 hgH), fun hgH ↦ hsum.trans ((hD g hg).2 hgH)⟩
  have hmod := zmod_relDiffFamily_mod_eq (m := 15) (k := 8) (by decide) hFe
  exact mod8_obstruction _ hmod.1 hmod.2

/-- No short-orbit `(120, 8, 8, 1)` relative difference family exists in `ZMod 120` relative to
any subgroup `H : AddSubgroup (ZMod 120)` (`main.tex` line 37). -/
theorem not_isRelativeDifferenceFamily_120_8_all {ι : Type*} [Fintype ι]
    (H : AddSubgroup (ZMod 120)) (F : ι → Finset (ZMod 120)) :
    ¬ Finset.IsRelativeDifferenceFamily 120 8 8 1 H F := by
  intro hF
  have hH : H = zmodOrderSubgroup 120 8 :=
    zmod_addSubgroup_eq_zmodOrderSubgroup (by decide) (by decide) (by decide) hF.2.1
  subst hH
  exact not_isRelativeDifferenceFamily_120_8 F hF

private lemma chi3_nonneg_and_ne (u v w : ℤ) :
    let χ := u ^ 2 + v ^ 2 + w ^ 2 - (u * v + v * w + w * u)
    0 ≤ χ ∧ χ ≠ 6 ∧ χ ≠ 15 ∧ χ ≠ 18 := by
  intro χ
  have hpoly : 2 * χ = (u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2 := by dsimp [χ]; ring
  have hnn : 0 ≤ χ := Int.nonneg_of_mul_nonneg_right (by rw [hpoly]; positivity) (by decide)
  have h4 : (2 * u - v - w) ^ 2 + 3 * (v - w) ^ 2 = 4 * χ := by dsimp [χ]; ring
  generalize ha : 2 * u - v - w = a at h4
  generalize hb : v - w = b at h4
  refine ⟨hnn, fun h6 ↦ ?_, fun h15 ↦ ?_, fun h18 ↦ ?_⟩
  · rw [h6] at h4
    have hb1 : -2 ≤ b := by nlinarith [sq_nonneg a]
    have hb2 : b ≤ 2 := by nlinarith [sq_nonneg a]
    interval_cases b
    · exact absurd (by linarith : a ^ 2 = 12)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 3) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 21)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 4) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 24)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 4) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 21)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 4) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 12)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 3) (by decide) (by decide))
  · rw [h15] at h4
    have hb1 : -4 ≤ b := by nlinarith [sq_nonneg a]
    have hb2 : b ≤ 4 := by nlinarith [sq_nonneg a]
    interval_cases b
    · exact absurd (by linarith : a ^ 2 = 12)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 3) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 33)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 5) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 48)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 6) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 57)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 7) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 60)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 7) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 57)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 7) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 48)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 6) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 33)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 5) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 12)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 3) (by decide) (by decide))
  · rw [h18] at h4
    have hb1 : -4 ≤ b := by nlinarith [sq_nonneg a]
    have hb2 : b ≤ 4 := by nlinarith [sq_nonneg a]
    interval_cases b
    · exact absurd (by linarith : a ^ 2 = 24)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 4) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 45)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 6) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 60)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 7) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 69)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 8) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 72)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 8) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 69)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 8) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 60)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 7) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 45)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 6) (by decide) (by decide))
    · exact absurd (by linarith : a ^ 2 = 24)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 4) (by decide) (by decide))

private lemma chi3_eq_nine_congr {u v w : ℤ}
    (h9 : u ^ 2 + v ^ 2 + w ^ 2 - (u * v + v * w + w * u) = 9)
    (hsum : u + v + w = 9) :
    u % 3 = w % 3 ∧ v % 3 = w % 3 ∧ w % 3 ≠ 0 := by
  have h2 : (u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2 = 18 := by linarith
  have h4 : (2 * (u - v) + (v - w)) ^ 2 + 3 * (v - w) ^ 2 = 36 := by
    have : (w - u) = -(u - v) - (v - w) := by ring
    rw [this] at h2
    linarith
  have hzero : u - v = 0 ∨ v - w = 0 ∨ w - u = 0 := by
    have hbd1 : -3 ≤ v - w := by nlinarith [sq_nonneg (2 * (u - v) + (v - w))]
    have hbd2 : v - w ≤ 3 := by nlinarith [sq_nonneg (2 * (u - v) + (v - w))]
    generalize hdx : u - v = dx at h4
    generalize hdy : v - w = dy at h4 hbd1 hbd2
    interval_cases dy
    · have hsq : (2 * dx - 3) ^ 2 = 9 := by linear_combination h4
      have hmul : (2 * dx - 3 - 3) * (2 * dx - 3 + 3) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hmul with h | h <;> omega
    · exact absurd (by linear_combination h4 : (2 * dx - 2) ^ 2 = 24)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 4) (by decide) (by decide))
    · exact absurd (by linear_combination h4 : (2 * dx - 1) ^ 2 = 33)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 5) (by decide) (by decide))
    · right; left; rfl
    · exact absurd (by linear_combination h4 : (2 * dx + 1) ^ 2 = 33)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 5) (by decide) (by decide))
    · exact absurd (by linear_combination h4 : (2 * dx + 2) ^ 2 = 24)
        (sq_ne_of_between (by decide : (0 : ℤ) ≤ 4) (by decide) (by decide))
    · have hsq : (2 * dx + 3) ^ 2 = 9 := by linear_combination h4
      have hmul : (2 * dx + 3 - 3) * (2 * dx + 3 + 3) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hmul with h | h <;> omega
  have hmod : u % 3 = w % 3 ∧ v % 3 = w % 3 := by
    rcases hzero with h | h | h
    · have huv : u = v := by omega
      have hs : (v - w) ^ 2 = 9 := by
        have h2' : 2 * (v - w) ^ 2 = 18 := by rw [huv] at h2; linear_combination h2
        linarith only [h2']
      have hmul : (v - w - 3) * (v - w + 3) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hmul with h' | h' <;> omega
    · have hvw : v = w := by omega
      have hs : (u - w) ^ 2 = 9 := by
        have h2' : 2 * (u - w) ^ 2 = 18 := by rw [hvw] at h2; linear_combination h2
        linarith only [h2']
      have hmul : (u - w - 3) * (u - w + 3) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hmul with h' | h' <;> omega
    · have hwu : w = u := by omega
      have hs : (u - v) ^ 2 = 9 := by
        have h2' : 2 * (u - v) ^ 2 = 18 := by rw [hwu] at h2; linear_combination h2
        linarith only [h2']
      have hmul : (u - v - 3) * (u - v + 3) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hmul with h' | h' <;> omega
  refine ⟨hmod.1, hmod.2, fun hw0 ↦ ?_⟩
  have hu0 : 3 ∣ u := Int.dvd_of_emod_eq_zero (hmod.1.trans hw0)
  have hv0 : 3 ∣ v := Int.dvd_of_emod_eq_zero (hmod.2.trans hw0)
  have hw0' : 3 ∣ w := Int.dvd_of_emod_eq_zero hw0
  rcases hu0 with ⟨a, rfl⟩
  rcases hv0 with ⟨b, rfl⟩
  rcases hw0' with ⟨c, rfl⟩
  have hmod3 : (2 * (a - b) + (c - a)) % 3 = 0 := by omega
  have habc' : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 := by
    have hmul9 : 9 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 - 2) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp hmul9 with h9z | h9z
    · norm_num at h9z
    · linarith only [h9z]
  have hbc : b - c = -(a - b) - (c - a) := by ring
  have hab1 : -1 ≤ a - b := by
    have hsq : (a - b) ^ 2 ≤ 2 := by
      linarith only [habc', sq_nonneg (b - c), sq_nonneg (c - a)]
    nlinarith only [hsq]
  have hab2 : a - b ≤ 1 := by
    have hsq : (a - b) ^ 2 ≤ 2 := by
      linarith only [habc', sq_nonneg (b - c), sq_nonneg (c - a)]
    nlinarith only [hsq]
  have hca1 : -1 ≤ c - a := by
    have hsq : (c - a) ^ 2 ≤ 2 := by
      linarith only [habc', sq_nonneg (a - b), sq_nonneg (b - c)]
    nlinarith only [hsq]
  have hca2 : c - a ≤ 1 := by
    have hsq : (c - a) ^ 2 ≤ 2 := by
      linarith only [habc', sq_nonneg (a - b), sq_nonneg (b - c)]
    nlinarith only [hsq]
  generalize hda : a - b = da at habc' hab1 hab2 hbc hmod3
  generalize hdc : c - a = dc at habc' hca1 hca2 hbc hmod3
  rw [hbc] at habc'
  interval_cases da <;> interval_cases dc <;>
    first | exact absurd habc' (by decide) | exact absurd hmod3 (by decide)

private lemma mod9_obstruction (cnt : Fin 2 → ZMod 9 → ℤ)
    (hsum' : ∀ i : Fin 2, ∑ r : ZMod 9, cnt i r = 9)
    (hcorr' : ∀ s : ZMod 9,
      ∑ i : Fin 2, ∑ r : ZMod 9, cnt i (r + s) * cnt i r =
        16 + if s = 0 then 18 else 0) : False := by
  have hcorr'' : ∀ s : ZMod 9,
      (cnt 0 (0 + s) * cnt 0 0 + cnt 0 (1 + s) * cnt 0 1 + cnt 0 (2 + s) * cnt 0 2 +
        cnt 0 (3 + s) * cnt 0 3 + cnt 0 (4 + s) * cnt 0 4 + cnt 0 (5 + s) * cnt 0 5 +
        cnt 0 (6 + s) * cnt 0 6 + cnt 0 (7 + s) * cnt 0 7 + cnt 0 (8 + s) * cnt 0 8) +
      (cnt 1 (0 + s) * cnt 1 0 + cnt 1 (1 + s) * cnt 1 1 + cnt 1 (2 + s) * cnt 1 2 +
        cnt 1 (3 + s) * cnt 1 3 + cnt 1 (4 + s) * cnt 1 4 + cnt 1 (5 + s) * cnt 1 5 +
        cnt 1 (6 + s) * cnt 1 6 + cnt 1 (7 + s) * cnt 1 7 + cnt 1 (8 + s) * cnt 1 8) =
        16 + if s = 0 then 18 else 0 := by
    intro s
    simpa only [Fin.sum_univ_two, sum_zmod9] using hcorr' s
  have hc0 :
      (cnt 0 0 * cnt 0 0 + cnt 0 1 * cnt 0 1 + cnt 0 2 * cnt 0 2 + cnt 0 3 * cnt 0 3 +
        cnt 0 4 * cnt 0 4 + cnt 0 5 * cnt 0 5 + cnt 0 6 * cnt 0 6 + cnt 0 7 * cnt 0 7 +
        cnt 0 8 * cnt 0 8) +
      (cnt 1 0 * cnt 1 0 + cnt 1 1 * cnt 1 1 + cnt 1 2 * cnt 1 2 + cnt 1 3 * cnt 1 3 +
        cnt 1 4 * cnt 1 4 + cnt 1 5 * cnt 1 5 + cnt 1 6 * cnt 1 6 + cnt 1 7 * cnt 1 7 +
        cnt 1 8 * cnt 1 8) = 34 := by
    have h := hcorr'' 0
    simp only [↓reduceIte] at h
    exact h.trans (by norm_num)
  have hc1 :
      (cnt 0 1 * cnt 0 0 + cnt 0 2 * cnt 0 1 + cnt 0 3 * cnt 0 2 + cnt 0 4 * cnt 0 3 +
        cnt 0 5 * cnt 0 4 + cnt 0 6 * cnt 0 5 + cnt 0 7 * cnt 0 6 + cnt 0 8 * cnt 0 7 +
        cnt 0 0 * cnt 0 8) +
      (cnt 1 1 * cnt 1 0 + cnt 1 2 * cnt 1 1 + cnt 1 3 * cnt 1 2 + cnt 1 4 * cnt 1 3 +
        cnt 1 5 * cnt 1 4 + cnt 1 6 * cnt 1 5 + cnt 1 7 * cnt 1 6 + cnt 1 8 * cnt 1 7 +
        cnt 1 0 * cnt 1 8) = 16 := by
    have h := hcorr'' 1
    simp only [show (1 : ZMod 9) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc2 :
      (cnt 0 2 * cnt 0 0 + cnt 0 3 * cnt 0 1 + cnt 0 4 * cnt 0 2 + cnt 0 5 * cnt 0 3 +
        cnt 0 6 * cnt 0 4 + cnt 0 7 * cnt 0 5 + cnt 0 8 * cnt 0 6 + cnt 0 0 * cnt 0 7 +
        cnt 0 1 * cnt 0 8) +
      (cnt 1 2 * cnt 1 0 + cnt 1 3 * cnt 1 1 + cnt 1 4 * cnt 1 2 + cnt 1 5 * cnt 1 3 +
        cnt 1 6 * cnt 1 4 + cnt 1 7 * cnt 1 5 + cnt 1 8 * cnt 1 6 + cnt 1 0 * cnt 1 7 +
        cnt 1 1 * cnt 1 8) = 16 := by
    have h := hcorr'' 2
    simp only [show (2 : ZMod 9) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc3 :
      (cnt 0 3 * cnt 0 0 + cnt 0 4 * cnt 0 1 + cnt 0 5 * cnt 0 2 + cnt 0 6 * cnt 0 3 +
        cnt 0 7 * cnt 0 4 + cnt 0 8 * cnt 0 5 + cnt 0 0 * cnt 0 6 + cnt 0 1 * cnt 0 7 +
        cnt 0 2 * cnt 0 8) +
      (cnt 1 3 * cnt 1 0 + cnt 1 4 * cnt 1 1 + cnt 1 5 * cnt 1 2 + cnt 1 6 * cnt 1 3 +
        cnt 1 7 * cnt 1 4 + cnt 1 8 * cnt 1 5 + cnt 1 0 * cnt 1 6 + cnt 1 1 * cnt 1 7 +
        cnt 1 2 * cnt 1 8) = 16 := by
    have h := hcorr'' 3
    simp only [show (3 : ZMod 9) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc4 :
      (cnt 0 4 * cnt 0 0 + cnt 0 5 * cnt 0 1 + cnt 0 6 * cnt 0 2 + cnt 0 7 * cnt 0 3 +
        cnt 0 8 * cnt 0 4 + cnt 0 0 * cnt 0 5 + cnt 0 1 * cnt 0 6 + cnt 0 2 * cnt 0 7 +
        cnt 0 3 * cnt 0 8) +
      (cnt 1 4 * cnt 1 0 + cnt 1 5 * cnt 1 1 + cnt 1 6 * cnt 1 2 + cnt 1 7 * cnt 1 3 +
        cnt 1 8 * cnt 1 4 + cnt 1 0 * cnt 1 5 + cnt 1 1 * cnt 1 6 + cnt 1 2 * cnt 1 7 +
        cnt 1 3 * cnt 1 8) = 16 := by
    have h := hcorr'' 4
    simp only [show (4 : ZMod 9) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc6 :
      (cnt 0 6 * cnt 0 0 + cnt 0 7 * cnt 0 1 + cnt 0 8 * cnt 0 2 + cnt 0 0 * cnt 0 3 +
        cnt 0 1 * cnt 0 4 + cnt 0 2 * cnt 0 5 + cnt 0 3 * cnt 0 6 + cnt 0 4 * cnt 0 7 +
        cnt 0 5 * cnt 0 8) +
      (cnt 1 6 * cnt 1 0 + cnt 1 7 * cnt 1 1 + cnt 1 8 * cnt 1 2 + cnt 1 0 * cnt 1 3 +
        cnt 1 1 * cnt 1 4 + cnt 1 2 * cnt 1 5 + cnt 1 3 * cnt 1 6 + cnt 1 4 * cnt 1 7 +
        cnt 1 5 * cnt 1 8) = 16 := by
    have h := hcorr'' 6
    simp only [show (6 : ZMod 9) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  have hc7 :
      (cnt 0 7 * cnt 0 0 + cnt 0 8 * cnt 0 1 + cnt 0 0 * cnt 0 2 + cnt 0 1 * cnt 0 3 +
        cnt 0 2 * cnt 0 4 + cnt 0 3 * cnt 0 5 + cnt 0 4 * cnt 0 6 + cnt 0 5 * cnt 0 7 +
        cnt 0 6 * cnt 0 8) +
      (cnt 1 7 * cnt 1 0 + cnt 1 8 * cnt 1 1 + cnt 1 0 * cnt 1 2 + cnt 1 1 * cnt 1 3 +
        cnt 1 2 * cnt 1 4 + cnt 1 3 * cnt 1 5 + cnt 1 4 * cnt 1 6 + cnt 1 5 * cnt 1 7 +
        cnt 1 6 * cnt 1 8) = 16 := by
    have h := hcorr'' 7
    simp only [show (7 : ZMod 9) ≠ 0 by decide, ↓reduceIte] at h
    exact h
  let u : Fin 2 → ℤ := fun i ↦ cnt i 0 + cnt i 3 + cnt i 6
  let v : Fin 2 → ℤ := fun i ↦ cnt i 1 + cnt i 4 + cnt i 7
  let w : Fin 2 → ℤ := fun i ↦ cnt i 2 + cnt i 5 + cnt i 8
  have huvw_sum : ∀ i : Fin 2, u i + v i + w i = 9 := by
    intro i
    have hi := hsum' i
    rw [sum_zmod9] at hi
    dsimp [u, v, w]
    linarith [hi]
  let χ3 : Fin 2 → ℤ :=
    fun i ↦ u i ^ 2 + v i ^ 2 + w i ^ 2 - (u i * v i + v i * w i + w i * u i)
  have hχ3_sum : χ3 0 + χ3 1 = 18 := by
    dsimp [χ3, u, v, w]
    linear_combination hc0 + hc3 + hc6 - hc1 - hc4 - hc7
  have hχ3_mod3 : ∀ i : Fin 2, χ3 i % 3 = 0 := by
    intro i
    have hs := huvw_sum i
    have hpoly : χ3 i = (u i + v i + w i) ^ 2 - 3 * (u i * v i + v i * w i + w i * u i) := by
      dsimp [χ3]; ring
    rw [hpoly, hs]
    omega
  have hχ3_nine : ∀ i : Fin 2, χ3 i = 9 := by
    have hm0 := hχ3_mod3 0; have hm1 := hχ3_mod3 1
    have hc0' : 0 ≤ χ3 0 ∧ χ3 0 ≠ 6 ∧ χ3 0 ≠ 15 ∧ χ3 0 ≠ 18 :=
      chi3_nonneg_and_ne (u 0) (v 0) (w 0)
    have hc1' : 0 ≤ χ3 1 ∧ χ3 1 ≠ 6 ∧ χ3 1 ≠ 15 ∧ χ3 1 ≠ 18 :=
      chi3_nonneg_and_ne (u 1) (v 1) (w 1)
    have hsum_v := hχ3_sum
    have hx0 : χ3 0 = 9 := by
      generalize h_c0 : χ3 0 = x0 at hm0 hc0' hsum_v ⊢
      generalize h_c1 : χ3 1 = x1 at hm1 hc1' hsum_v
      omega
    have hx1 : χ3 1 = 9 := by linarith [hχ3_sum, hx0]
    intro i; fin_cases i
    · exact hx0
    · exact hx1
  have huvw_congr : ∀ i : Fin 2,
      u i % 3 = w i % 3 ∧ v i % 3 = w i % 3 ∧ w i % 3 ≠ 0 :=
    fun i ↦ chi3_eq_nine_congr (hχ3_nine i) (huvw_sum i)
  have hd24_sum :
      ((cnt 0 2 * cnt 0 0 + cnt 0 3 * cnt 0 1 + cnt 0 4 * cnt 0 2 + cnt 0 5 * cnt 0 3 +
          cnt 0 6 * cnt 0 4 + cnt 0 7 * cnt 0 5 + cnt 0 8 * cnt 0 6 + cnt 0 0 * cnt 0 7 +
          cnt 0 1 * cnt 0 8) -
        (cnt 0 4 * cnt 0 0 + cnt 0 5 * cnt 0 1 + cnt 0 6 * cnt 0 2 + cnt 0 7 * cnt 0 3 +
          cnt 0 8 * cnt 0 4 + cnt 0 0 * cnt 0 5 + cnt 0 1 * cnt 0 6 + cnt 0 2 * cnt 0 7 +
          cnt 0 3 * cnt 0 8)) +
      ((cnt 1 2 * cnt 1 0 + cnt 1 3 * cnt 1 1 + cnt 1 4 * cnt 1 2 + cnt 1 5 * cnt 1 3 +
          cnt 1 6 * cnt 1 4 + cnt 1 7 * cnt 1 5 + cnt 1 8 * cnt 1 6 + cnt 1 0 * cnt 1 7 +
          cnt 1 1 * cnt 1 8) -
        (cnt 1 4 * cnt 1 0 + cnt 1 5 * cnt 1 1 + cnt 1 6 * cnt 1 2 + cnt 1 7 * cnt 1 3 +
          cnt 1 8 * cnt 1 4 + cnt 1 0 * cnt 1 5 + cnt 1 1 * cnt 1 6 + cnt 1 2 * cnt 1 7 +
          cnt 1 3 * cnt 1 8)) = 0 := by
    linear_combination hc2 - hc4
  have hd24_mod3 : ∀ i : Fin 2,
      (((cnt i 2 * cnt i 0 + cnt i 3 * cnt i 1 + cnt i 4 * cnt i 2 + cnt i 5 * cnt i 3 +
          cnt i 6 * cnt i 4 + cnt i 7 * cnt i 5 + cnt i 8 * cnt i 6 + cnt i 0 * cnt i 7 +
          cnt i 1 * cnt i 8 : ℤ) : ZMod 3) -
        ((cnt i 4 * cnt i 0 + cnt i 5 * cnt i 1 + cnt i 6 * cnt i 2 + cnt i 7 * cnt i 3 +
          cnt i 8 * cnt i 4 + cnt i 0 * cnt i 5 + cnt i 1 * cnt i 6 + cnt i 2 * cnt i 7 +
          cnt i 3 * cnt i 8 : ℤ) : ZMod 3)) = ((w i : ZMod 3)) ^ 2 := by
    intro i
    rcases huvw_congr i with ⟨huw, hvw, _⟩
    let n0 : ZMod 3 := (cnt i 0 : ZMod 3)
    let n1 : ZMod 3 := (cnt i 1 : ZMod 3)
    let n2 : ZMod 3 := (cnt i 2 : ZMod 3)
    let n3 : ZMod 3 := (cnt i 3 : ZMod 3)
    let n4 : ZMod 3 := (cnt i 4 : ZMod 3)
    let n5 : ZMod 3 := (cnt i 5 : ZMod 3)
    let n6 : ZMod 3 := (cnt i 6 : ZMod 3)
    let n7 : ZMod 3 := (cnt i 7 : ZMod 3)
    let n8 : ZMod 3 := (cnt i 8 : ZMod 3)
    let wz : ZMod 3 := (w i : ZMod 3)
    have hn0 : n0 = wz - n3 - n6 := by
      have h : ((u i : ℤ) : ZMod 3) = ((w i : ℤ) : ZMod 3) :=
        (ZMod.intCast_eq_intCast_iff _ _ 3).mpr huw
      have h' : n0 + n3 + n6 = wz := by
        dsimp [n0, n3, n6, wz, u] at *; push_cast at h ⊢; exact h
      linear_combination h'
    have hn1 : n1 = wz - n4 - n7 := by
      have h : ((v i : ℤ) : ZMod 3) = ((w i : ℤ) : ZMod 3) :=
        (ZMod.intCast_eq_intCast_iff _ _ 3).mpr hvw
      have h' : n1 + n4 + n7 = wz := by
        dsimp [n1, n4, n7, wz, v] at *; push_cast at h ⊢; exact h
      linear_combination h'
    have hn2 : n2 = wz - n5 - n8 := by
      have h' : n2 + n5 + n8 = wz := by
        dsimp [n2, n5, n8, wz, w] at *; push_cast; rfl
      linear_combination h'
    push_cast
    change (n2 * n0 + n3 * n1 + n4 * n2 + n5 * n3 + n6 * n4 + n7 * n5 + n8 * n6 + n0 * n7 +
        n1 * n8) -
      (n4 * n0 + n5 * n1 + n6 * n2 + n7 * n3 + n8 * n4 + n0 * n5 + n1 * n6 + n2 * n7 +
        n3 * n8) = wz ^ 2
    rw [hn0, hn1, hn2]
    ring_nf
    simp [show (3 : ZMod 3) = 0 by decide]
  have hzero3 : (((w 0 : ZMod 3)) ^ 2 + ((w 1 : ZMod 3)) ^ 2) = 0 := by
    have hcast := congrArg (Int.cast (R := ZMod 3)) hd24_sum
    have h0 := hd24_mod3 0
    have h1 := hd24_mod3 1
    push_cast at hcast h0 h1
    rw [← h0, ← h1]
    exact hcast
  have hw0_sq : (w 0 : ZMod 3) ^ 2 = 1 := by
    have hne : (w 0 : ZMod 3) ≠ 0 := by
      intro h
      exact (huvw_congr 0).2.2
        (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h))
    generalize hz : (w 0 : ZMod 3) = z at hne ⊢
    fin_cases z
    · exact absurd rfl hne
    · rfl
    · rfl
  have hw1_sq : (w 1 : ZMod 3) ^ 2 = 1 := by
    have hne : (w 1 : ZMod 3) ≠ 0 := by
      intro h
      exact (huvw_congr 1).2.2
        (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h))
    generalize hz : (w 1 : ZMod 3) = z at hne ⊢
    fin_cases z
    · exact absurd rfl hne
    · rfl
    · rfl
  rw [hw0_sq, hw1_sq] at hzero3
  exact absurd hzero3 (by decide)

/-- No short-orbit `(153, 9, 9, 1)` relative difference family exists in `ZMod 153` relative to
`ZMod.zmodOrderSubgroup 153 9` (`main.tex` line 37). -/
theorem not_isRelativeDifferenceFamily_153_9 {ι : Type*} [Fintype ι]
    (F : ι → Finset (ZMod 153)) :
    ¬ Finset.IsRelativeDifferenceFamily 153 9 9 1 (zmodOrderSubgroup 153 9) F := by
  intro hF
  have hcnt := hF.counting_eq
  rw [one_mul] at hcnt
  have hcard : Fintype.card ι = 2 := by omega
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hFe : Finset.IsRelativeDifferenceFamily 153 9 9 1 (zmodOrderSubgroup 153 9) (F ∘ e) := by
    rcases Finset.isRelativeDifferenceFamily_iff.mp hF with ⟨hG, hU, hB, hD⟩
    refine Finset.isRelativeDifferenceFamily_iff.mpr ⟨hG, hU, fun i ↦ hB (e i), fun g hg ↦ ?_⟩
    have hsum : ∑ i : Fin 2, Finset.addDiffCount (F (e i)) (F (e i)) g =
        ∑ i : ι, Finset.addDiffCount (F i) (F i) g :=
      Fintype.sum_equiv e _ (fun i ↦ Finset.addDiffCount (F i) (F i) g) (fun _ ↦ rfl)
    exact ⟨fun hgH ↦ hsum.trans ((hD g hg).1 hgH), fun hgH ↦ hsum.trans ((hD g hg).2 hgH)⟩
  have hmod := zmod_relDiffFamily_mod_eq (m := 17) (k := 9) (by decide) hFe
  exact mod9_obstruction _ hmod.1 hmod.2

/-- No short-orbit `(153, 9, 9, 1)` relative difference family exists in `ZMod 153` relative to
any subgroup `H : AddSubgroup (ZMod 153)` (`main.tex` line 37). -/
theorem not_isRelativeDifferenceFamily_153_9_all {ι : Type*} [Fintype ι]
    (H : AddSubgroup (ZMod 153)) (F : ι → Finset (ZMod 153)) :
    ¬ Finset.IsRelativeDifferenceFamily 153 9 9 1 H F := by
  intro hF
  have hH : H = zmodOrderSubgroup 153 9 :=
    zmod_addSubgroup_eq_zmodOrderSubgroup (by decide) (by decide) (by decide) hF.2.1
  subst hH
  exact not_isRelativeDifferenceFamily_153_9 F hF

end ShortOrbitObstructions

end Papers.arxiv_2401_08274
