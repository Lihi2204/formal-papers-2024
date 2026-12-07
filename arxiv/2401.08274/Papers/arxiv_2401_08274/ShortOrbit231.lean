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
import Papers.arxiv_2401_08274.ShortOrbit231Mod11
import Papers.arxiv_2401_08274.ShortOrbit231Mod33
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deductive Cyclic Obstruction for Short-Orbit `(231, 11, 11, 1)` Relative Difference Families

Deductive non-existence proof for the `(231, 11, 11, 1)` short-orbit parameter triple listed in
Section 3 (`main.tex` line 37, `arXiv:2401.08274`, source dated 2025-04-09):

1. Projecting modulo `11` (`231 = 21 * 11`) and normalizing via `AGL(1, 11)` reduces the
   `2`-block autocorrelation identity `c₀ + c₁ = (42, 20, 20, 20, 20, 20)` to the unique balanced
   quadratic-residue profile `21, 10, 10, 10, 10, 10` for both blocks (`mod11_classification` in
   `ShortOrbit231Mod11`), forcing each mod-`11` projection to be a translate of `v1Base` or `v2Neg`.
2. Aligning each block modulo `33` (`231 = 7 * 33`) by negation and translation places its unique
   weight-`1` residue class at `0 : ZMod 33` while preserving all autocorrelation values.
3. Projecting modulo `3` forces the mod-`3` fiber sums `(u₀, u₁, u₂)` of the two blocks to have
   sum of squares `{43, 45}`, and matching the `ZMod 33` autocorrelation bounds on shifts `0..9`
   (`mod33_aligned_pair_false` in `ShortOrbit231Mod33`) yields no compatible pair of lifts.

## Main declarations

- `not_isRelativeDifferenceFamily_231_11`
- `not_isRelativeDifferenceFamily_231_11_all`

## Source correspondence

Anchored to Section 3 (`main.tex` line 37, `arXiv:2401.08274`, source dated 2025-04-09).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08274

open ZMod
open scoped Finset

section ShortOrbit231Obstruction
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

private lemma fiber_corr_eq {d : ℕ} (hd : d ∣ 231) [NeZero d] (A : Finset (ZMod 231))
    (s : ZMod d) :
    let π := ZMod.castHom hd (ZMod d)
    ∑ r : ZMod d, ((A.filter fun x ↦ π x = r + s).card * (A.filter fun y ↦ π y = r).card) =
      ∑ g ∈ Finset.univ.filter fun g : ZMod 231 ↦ π g = s, Finset.addDiffCount A A g := by
  intro π
  let S : Finset (ZMod 231) := Finset.univ.filter fun g ↦ π g = s
  let P := (A ×ˢ A).filter fun p : ZMod 231 × ZMod 231 ↦ π (p.1 - p.2) = s
  have h1 :
      ∑ r : ZMod d, ((A.filter fun x ↦ π x = r + s).card * (A.filter fun y ↦ π y = r).card) =
        #P := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ZMod 231 × ZMod 231 ↦ π p.2)
      (s := P) (t := (Finset.univ : Finset (ZMod d))) (fun _ _ ↦ Finset.mem_univ _)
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
      (f := fun p : ZMod 231 × ZMod 231 ↦ p.1 - p.2)
      (s := P) (t := S) (fun p hp ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, hp.2⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [Finset.addDiffCount_def]
    congr 1
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_product, sub_eq_add_neg]
    constructor
    · intro hp; exact ⟨⟨hp.1, by rw [hp.2, hg]⟩, hp.2⟩
    · intro hp; exact ⟨hp.1.1, hp.2⟩
  exact h1.trans h2.symm

private lemma zmod231_fiber_card {d m : ℕ} (hd : d ∣ 231) [NeZero d] (hm : m * d = 231)
    (s : ZMod d) :
    #(Finset.univ.filter fun g : ZMod 231 ↦ ZMod.castHom hd (ZMod d) g = s) = m := by
  let π := ZMod.castHom hd (ZMod d)
  have hconst : ∀ s' : ZMod d,
      #(Finset.univ.filter fun g : ZMod 231 ↦ π g = s') =
        #(Finset.univ.filter fun g : ZMod 231 ↦ π g = 0) := by
    intro s'
    refine Finset.card_bij (fun g _ ↦ g - (s'.val : ZMod 231)) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_sub, hg, map_natCast, ZMod.natCast_zmod_val, sub_self]
    · intro a _ b _ hab; exact sub_left_injective hab
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      refine ⟨g + (s'.val : ZMod 231), ?_, by ring⟩
      rw [map_add, hg, zero_add, map_natCast, ZMod.natCast_zmod_val]
  have htot : ∑ s' : ZMod d, #(Finset.univ.filter fun g : ZMod 231 ↦ π g = s') = 231 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := π)
      (s := (Finset.univ : Finset (ZMod 231))) (t := (Finset.univ : Finset (ZMod d)))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [ZMod.card] using h.symm
  have hmul : d * #(Finset.univ.filter fun g : ZMod 231 ↦ π g = 0) = m * d := by
    calc
      d * #(Finset.univ.filter fun g : ZMod 231 ↦ π g = 0)
          = ∑ _ : ZMod d, #(Finset.univ.filter fun g : ZMod 231 ↦ π g = 0) := by
            simp [ZMod.card]
      _ = ∑ s' : ZMod d, #(Finset.univ.filter fun g : ZMod 231 ↦ π g = s') :=
            Finset.sum_congr rfl fun s' _ ↦ (hconst s').symm
      _ = 231 := htot
      _ = m * d := hm.symm
  rw [hconst s]
  exact mul_left_cancel₀ (NeZero.pos d).ne' (hmul.trans (mul_comm m d))

private lemma zmod231_mod11_eq {F : Fin 2 → Finset (ZMod 231)}
    (hF : Finset.IsRelativeDifferenceFamily 231 11 11 1 (zmodOrderSubgroup 231 11) F) :
    let π := ZMod.castHom (show 11 ∣ 231 by decide) (ZMod 11)
    let f : Fin 2 → ZMod 11 → ℕ := fun i r ↦ ((F i).filter fun x ↦ π x = r).card
    (∀ i : Fin 2, ∑ r : ZMod 11, f i r = 11) ∧
    (∀ s : ZMod 11, ∑ i : Fin 2, cs11 (f i) s = 20 + if s = 0 then 22 else 0) := by
  classical
  intro π f
  let H := zmodOrderSubgroup 231 11
  constructor
  · intro i
    have hsum : ∑ r : ZMod 11, f i r = #(F i) :=
      (Finset.card_eq_sum_card_fiberwise (f := π) (s := F i)
        (t := (Finset.univ : Finset (ZMod 11))) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [hF.card_block i] at hsum
    exact hsum
  · have hinj : Function.Injective (fun x : H ↦ π x.1) := by
      intro x y hxy
      dsimp only at hxy
      have hsub_mem : x.1 - y.1 ∈ H := H.sub_mem x.2 y.2
      have hsub_zero : π (x.1 - y.1) = 0 := by rw [map_sub, hxy, sub_self]
      have h21 : 21 ∣ (x.1 - y.1).val := by
        simpa [H] using
          (ZMod.mem_zmodOrderSubgroup_iff (by decide) (by decide) (by decide)).mp hsub_mem
      have h11 : 11 ∣ (x.1 - y.1).val := by
        have h0 : π (((x.1 - y.1).val : ℕ) : ZMod 231) = 0 := by
          simpa [ZMod.natCast_zmod_val] using hsub_zero
        rw [map_natCast] at h0
        exact (ZMod.natCast_eq_zero_iff _ 11).mp h0
      have h231 : 231 ∣ (x.1 - y.1).val :=
        (show Nat.Coprime 21 11 by decide).mul_dvd_of_dvd_of_dvd h21 h11
      have hval0 : (x.1 - y.1).val = 0 := Nat.eq_zero_of_dvd_of_lt h231 (ZMod.val_lt _)
      have hdiff0 : x.1 - y.1 = 0 := by
        rw [← ZMod.natCast_zmod_val (x.1 - y.1), hval0, Nat.cast_zero]
      exact Subtype.ext (sub_eq_zero.mp hdiff0)
    have hcard : Fintype.card H = Fintype.card (ZMod 11) := by
      rw [← Nat.card_eq_fintype_card,
        ZMod.card_zmodOrderSubgroup (by decide) (by decide) (by decide),
        ZMod.card]
    have hbij : Function.Bijective (fun x : H ↦ π x.1) :=
      (Fintype.bijective_iff_injective_and_card (fun x : H ↦ π x.1)).mpr ⟨hinj, hcard⟩
    intro s
    let S : Finset (ZMod 231) := Finset.univ.filter fun g ↦ π g = s
    calc
      ∑ i : Fin 2, cs11 (f i) s
          = ∑ i : Fin 2, ∑ g ∈ S, Finset.addDiffCount (F i) (F i) g :=
            Finset.sum_congr rfl fun i _ ↦
              (cs11_def (f i) s).trans (fiber_corr_eq (show 11 ∣ 231 by decide) (F i) s)
      _ = ∑ g ∈ S, ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g := Finset.sum_comm
      _ = 20 + if s = 0 then 22 else 0 := by
            obtain ⟨h₀, hh₀, hh₀_uniq⟩ := hbij.existsUnique s
            have hS_split :
                ∑ g ∈ S, ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g =
                  (∑ g ∈ S.filter (· ∈ H), ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g) +
                  (∑ g ∈ S.filter (· ∉ H), ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g) :=
              (Finset.sum_filter_add_sum_filter_not S (fun g ↦ g ∈ H)
                (fun g ↦ ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g)).symm
            have hSH : S.filter (· ∈ H) = {h₀.1} := by
              ext g
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun ⟨hgπ, hgH⟩ ↦ congrArg Subtype.val (hh₀_uniq ⟨g, hgH⟩ hgπ),
                fun h ↦ h ▸ ⟨hh₀, h₀.2⟩⟩
            have hS_notH_card : #(S.filter (· ∉ H)) = 20 := by
              have hadd := Finset.card_filter_add_card_filter_not (s := S) (· ∈ H)
              rw [hSH, Finset.card_singleton,
                zmod231_fiber_card (m := 21) (by decide) (by decide) s] at hadd
              omega
            have hsum_notH : ∑ g ∈ S.filter (· ∉ H),
                ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g = 20 := by
              calc
                ∑ g ∈ S.filter (· ∉ H), ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g
                    = ∑ _ ∈ S.filter (· ∉ H), 1 :=
                      Finset.sum_congr rfl fun g hg ↦
                        hF.sum_diffCount_eq_of_notMem (Finset.mem_filter.mp hg).2
                _ = 20 := by simp [hS_notH_card]
            have hsum_H : ∑ g ∈ S.filter (· ∈ H),
                ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g = if s = 0 then 22 else 0 := by
              rw [hSH, Finset.sum_singleton]
              by_cases hs0 : s = 0
              · have hh0_zero : h₀.1 = 0 :=
                  (congrArg Subtype.val (hh₀_uniq 0 (by simp [hs0]))).symm
                simp [hs0, hh0_zero, Finset.addDiffCount_self_zero, hF.card_block]
              · have hh0_ne : h₀.1 ≠ 0 := fun h0 ↦ hs0 (by rw [← hh₀, h0, map_zero])
                simp only [hs0, ↓reduceIte]
                exact hF.sum_diffCount_eq_zero hh0_ne h₀.2
            rw [hS_split, hsum_H, hsum_notH, add_comm]

private lemma zmod231_mod33_eq {F : Fin 2 → Finset (ZMod 231)}
    (hF : Finset.IsRelativeDifferenceFamily 231 11 11 1 (zmodOrderSubgroup 231 11) F) :
    let π := ZMod.castHom (show 33 ∣ 231 by decide) (ZMod 33)
    let f : Fin 2 → ZMod 33 → ℕ := fun i x ↦ ((F i).filter fun y ↦ π y = x).card
    (∀ i : Fin 2, ∑ x : ZMod 33, f i x = 11) ∧
    (∀ s : ZMod 33,
      ∑ i : Fin 2, ∑ x : ZMod 33, f i (x + s) * f i x =
        (if 3 ∣ s.val then 6 else 7) + if s = 0 then 22 else 0) := by
  classical
  intro π f
  let H := zmodOrderSubgroup 231 11
  constructor
  · intro i
    have hsum : ∑ x : ZMod 33, f i x = #(F i) :=
      (Finset.card_eq_sum_card_fiberwise (f := π) (s := F i)
        (t := (Finset.univ : Finset (ZMod 33))) (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [hF.card_block i] at hsum
    exact hsum
  · intro s
    let S : Finset (ZMod 231) := Finset.univ.filter fun g ↦ π g = s
    have hcorr_fib :
        ∑ i : Fin 2, ∑ x : ZMod 33, f i (x + s) * f i x =
          ∑ g ∈ S, ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g := by
      calc
        ∑ i : Fin 2, ∑ x : ZMod 33, f i (x + s) * f i x
            = ∑ i : Fin 2, ∑ g ∈ S, Finset.addDiffCount (F i) (F i) g :=
              Finset.sum_congr rfl fun i _ ↦ fiber_corr_eq (show 33 ∣ 231 by decide) (F i) s
        _ = ∑ g ∈ S, ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g := Finset.sum_comm
    rw [hcorr_fib]
    have hS_split :
        ∑ g ∈ S, ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g =
          (∑ g ∈ S.filter (· ∈ H), ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g) +
          (∑ g ∈ S.filter (· ∉ H), ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g) :=
      (Finset.sum_filter_add_sum_filter_not S (fun g ↦ g ∈ H)
        (fun g ↦ ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g)).symm
    by_cases h3 : 3 ∣ s.val
    · let h₀ : ZMod 231 := ((s.val / 3 : ℕ) : ZMod 231) * 168
      have hh₀_H : h₀ ∈ H := by
        rw [ZMod.mem_zmodOrderSubgroup_iff_nsmul_eq_zero (by decide) (by decide) (by decide)]
        dsimp [h₀]
        rw [nsmul_eq_mul, Nat.cast_ofNat]
        have hmul : (11 : ZMod 231) * (((s.val / 3 : ℕ) : ZMod 231) * 168) =
            ((s.val / 3 : ℕ) : ZMod 231) * ((11 * 168 : ℕ) : ZMod 231) := by
          push_cast; ring
        have hz : ((11 * 168 : ℕ) : ZMod 231) = 0 := by decide
        rw [hmul, hz, mul_zero]
      have hh₀_π : π h₀ = s := by
        dsimp [h₀]
        rw [map_mul, map_natCast]
        have h168 : π 168 = ((3 : ℕ) : ZMod 33) := by decide
        rw [h168, ← Nat.cast_mul, Nat.div_mul_cancel h3, ZMod.natCast_zmod_val]
      have hSH : S.filter (· ∈ H) = {h₀} := by
        ext g
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hgπ, hgH⟩
          have hsub_mem : g - h₀ ∈ H := H.sub_mem hgH hh₀_H
          have hsub_zero : π (g - h₀) = 0 := by rw [map_sub, hgπ, hh₀_π, sub_self]
          have h21 : 21 ∣ (g - h₀).val := by
            simpa [H] using
              (ZMod.mem_zmodOrderSubgroup_iff (by decide) (by decide) (by decide)).mp hsub_mem
          have h7 : 7 ∣ (g - h₀).val := dvd_trans (by decide) h21
          have h33 : 33 ∣ (g - h₀).val := by
            have h0 : π (((g - h₀).val : ℕ) : ZMod 231) = 0 := by
              simpa [ZMod.natCast_zmod_val] using hsub_zero
            rw [map_natCast] at h0
            exact (ZMod.natCast_eq_zero_iff _ 33).mp h0
          have h231 : 231 ∣ (g - h₀).val :=
            (show Nat.Coprime 7 33 by decide).mul_dvd_of_dvd_of_dvd h7 h33
          have hval0 : (g - h₀).val = 0 := Nat.eq_zero_of_dvd_of_lt h231 (ZMod.val_lt _)
          have hdiff0 : g - h₀ = 0 := by
            rw [← ZMod.natCast_zmod_val (g - h₀), hval0, Nat.cast_zero]
          exact sub_eq_zero.mp hdiff0
        · intro h; subst h; exact ⟨hh₀_π, hh₀_H⟩
      have hS_notH_card : #(S.filter (· ∉ H)) = 6 := by
        have hadd := Finset.card_filter_add_card_filter_not (s := S) (· ∈ H)
        rw [hSH, Finset.card_singleton,
          zmod231_fiber_card (m := 7) (by decide) (by decide) s] at hadd
        omega
      have hsum_notH : ∑ g ∈ S.filter (· ∉ H),
          ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g = 6 := by
        calc
          ∑ g ∈ S.filter (· ∉ H), ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g
              = ∑ _ ∈ S.filter (· ∉ H), 1 :=
                Finset.sum_congr rfl fun g hg ↦
                  hF.sum_diffCount_eq_of_notMem (Finset.mem_filter.mp hg).2
          _ = 6 := by simp [hS_notH_card]
      have hsum_H : ∑ g ∈ S.filter (· ∈ H),
          ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g = if s = 0 then 22 else 0 := by
        rw [hSH, Finset.sum_singleton]
        by_cases hs0 : s = 0
        · have hh0_zero : h₀ = 0 := by
            have hsval : s.val = 0 := by simp [hs0]
            simp [h₀, hsval]
          simp [hs0, hh0_zero, Finset.addDiffCount_self_zero, hF.card_block]
        · have hh0_ne : h₀ ≠ 0 := fun h0 ↦ hs0 (by rw [← hh₀_π, h0, map_zero])
          simp only [hs0, ↓reduceIte]
          exact hF.sum_diffCount_eq_zero hh0_ne hh₀_H
      rw [hS_split, hsum_H, hsum_notH, ite_eq_left h3, add_comm]
    · have hSH_empty : S.filter (· ∈ H) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g hg hgH
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        have h11g : 11 • g = 0 :=
          (ZMod.mem_zmodOrderSubgroup_iff_nsmul_eq_zero (by decide) (by decide) (by decide)).mp hgH
        have h11s : 11 • s = 0 := by rw [← hg, ← map_nsmul, h11g, map_zero]
        have h33 : 33 ∣ 11 * s.val := by
          have h0 : ((11 * s.val : ℕ) : ZMod 33) = 0 := by
            simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using h11s
          exact (ZMod.natCast_eq_zero_iff _ 33).mp h0
        have : 3 ∣ s.val := by
          rcases h33 with ⟨q, hq⟩
          exact ⟨q, by omega⟩
        exact h3 this
      have hS_notH_card : #(S.filter (· ∉ H)) = 7 := by
        have hadd := Finset.card_filter_add_card_filter_not (s := S) (· ∈ H)
        rw [hSH_empty, Finset.card_empty,
          zmod231_fiber_card (m := 7) (by decide) (by decide) s] at hadd
        omega
      have hsum_notH : ∑ g ∈ S.filter (· ∉ H),
          ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g = 7 := by
        calc
          ∑ g ∈ S.filter (· ∉ H), ∑ i : Fin 2, Finset.addDiffCount (F i) (F i) g
              = ∑ _ ∈ S.filter (· ∉ H), 1 :=
                Finset.sum_congr rfl fun g hg ↦
                  hF.sum_diffCount_eq_of_notMem (Finset.mem_filter.mp hg).2
          _ = 7 := by simp [hS_notH_card]
      have hs_ne0 : s ≠ 0 := fun hs0 ↦ h3 (by simp [hs0])
      rw [hS_split, hSH_empty, Finset.sum_empty, zero_add, hsum_notH, ite_eq_right h3,
        ite_eq_right hs_ne0, add_zero]

private lemma mod33_u3_sum_sq (w : ZMod 33 → ℕ) :
    let π₃ := ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
    let u3 : ZMod 3 → ℕ := fun a ↦ ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a), w y
    u3 0 * u3 0 + u3 1 * u3 1 + u3 2 * u3 2 =
      ∑ s ∈ Finset.univ.filter (fun s : ZMod 33 ↦ 3 ∣ s.val),
        ∑ y : ZMod 33, w (y + s) * w y := by
  intro π₃ u3
  have h3_eq : ∀ s : ZMod 33, 3 ∣ s.val ↔ π₃ s = 0 := by
    intro s
    have : π₃ s = (s.val : ZMod 3) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val s, map_natCast]
    rw [this, (ZMod.natCast_eq_zero_iff s.val 3).symm]
  have hu3_sum : u3 0 * u3 0 + u3 1 * u3 1 + u3 2 * u3 2 = ∑ a : ZMod 3, u3 a * u3 a := by
    have h3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hu3_sum]
  have hL : ∑ a : ZMod 3, u3 a * u3 a =
      ∑ x : ZMod 33, ∑ y : ZMod 33, if π₃ (x - y) = 0 then w x * w y else 0 := by
    have hu_ite : ∀ a : ZMod 3,
        u3 a = ∑ x : ZMod 33, if π₃ x = a then w x else 0 := fun a ↦ by
      simp [u3, Finset.sum_filter]
    calc
      ∑ a : ZMod 3, u3 a * u3 a
          = ∑ a : ZMod 3, (∑ x : ZMod 33, if π₃ x = a then w x else 0) *
              (∑ y : ZMod 33, if π₃ y = a then w y else 0) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hu_ite a]
      _ = ∑ a : ZMod 3, ∑ x : ZMod 33, ∑ y : ZMod 33,
            if π₃ x = a ∧ π₃ y = a then w x * w y else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hx : π₃ x = a <;> by_cases hy : π₃ y = a <;> simp [hx, hy]
      _ = ∑ x : ZMod 33, ∑ y : ZMod 33, ∑ a : ZMod 3,
            if π₃ x = a ∧ π₃ y = a then w x * w y else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ x : ZMod 33, ∑ y : ZMod 33, if π₃ (x - y) = 0 then w x * w y else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          have hxy : π₃ (x - y) = 0 ↔ π₃ x = π₃ y := by rw [map_sub, sub_eq_zero]
          simp only [hxy]
          by_cases h : π₃ x = π₃ y
          · have h1 : (fun a : ZMod 3 ↦ if π₃ x = a ∧ π₃ y = a then w x * w y else 0) =
                fun a : ZMod 3 ↦ if a = π₃ x then w x * w y else 0 := by
              ext a; simp only [h, and_self, eq_comm]
            rw [h1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left h]
          · rw [Finset.sum_eq_zero, ite_eq_right h]
            intro a _
            simp only [ite_eq_right_iff]
            rintro ⟨h1, h2⟩
            exact absurd (h1.trans h2.symm) h
  have hR : ∑ s ∈ Finset.univ.filter (fun s : ZMod 33 ↦ 3 ∣ s.val),
        ∑ y : ZMod 33, w (y + s) * w y =
      ∑ x : ZMod 33, ∑ y : ZMod 33, if π₃ (x - y) = 0 then w x * w y else 0 := by
    have hfilt : Finset.univ.filter (fun s : ZMod 33 ↦ 3 ∣ s.val) =
        Finset.univ.filter (fun s : ZMod 33 ↦ π₃ s = 0) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h3_eq s
    rw [hfilt, Finset.sum_filter]
    calc
      ∑ s : ZMod 33, (if π₃ s = 0 then ∑ y : ZMod 33, w (y + s) * w y else 0)
          = ∑ s : ZMod 33, ∑ y : ZMod 33, if π₃ s = 0 then w (y + s) * w y else 0 :=
            Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
      _ = ∑ y : ZMod 33, ∑ s : ZMod 33, if π₃ s = 0 then w (y + s) * w y else 0 := Finset.sum_comm
      _ = ∑ y : ZMod 33, ∑ x : ZMod 33, if π₃ (x - y) = 0 then w x * w y else 0 :=
            Finset.sum_congr rfl fun y _ ↦
              Fintype.sum_equiv (Equiv.addLeft y)
                (fun s ↦ if π₃ s = 0 then w (y + s) * w y else 0)
                (fun x ↦ if π₃ (x - y) = 0 then w x * w y else 0)
                (fun s ↦ by simp)
      _ = ∑ x : ZMod 33, ∑ y : ZMod 33, if π₃ (x - y) = 0 then w x * w y else 0 := Finset.sum_comm
  exact hL.trans hR.symm

private lemma mod3_sum_sq_allowed {a b c a' b' c' : ℕ}
    (hs1 : a + b + c = 11) (hs2 : a' + b' + c' = 11)
    (hsum : (a * a + b * b + c * c) + (a' * a' + b' * b' + c' * c') = 88) :
    (a * a + b * b + c * c = 43 ∨ a * a + b * b + c * c = 45) ∧
    (a' * a' + b' * b' + c' * c' = 43 ∨ a' * a' + b' * b' + c' * c' = 45) := by
  have hprop : ∀ x y z : ℕ, x + y + z = 11 →
      41 ≤ x * x + y * y + z * z ∧ (x * x + y * y + z * z) % 2 = 1 ∧
      (x * x + y * y + z * z) % 8 ≠ 7 := by
    intro x y z hxyz
    have hge : 41 ≤ x * x + y * y + z * z := by
      have h3 : 3 * ((x : ℤ) * x + y * y + z * z) ≥ (x + y + z) ^ 2 := by
        have hid : 3 * ((x : ℤ) * x + y * y + z * z) - (x + y + z) ^ 2 =
            ((x : ℤ) - y) ^ 2 + ((y : ℤ) - z) ^ 2 + ((z : ℤ) - x) ^ 2 := by ring
        nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((y : ℤ) - z), sq_nonneg ((z : ℤ) - x)]
      have hz : ((x : ℤ) + y + z) = 11 := by exact_mod_cast hxyz
      rw [hz] at h3
      omega
    have hpar : (x * x + y * y + z * z) % 2 = 1 := by
      have hp : ∀ n : ℕ, (n * n) % 2 = n % 2 := fun n ↦ by
        rw [Nat.mul_mod]
        have h := Nat.mod_lt n (by decide : 0 < 2)
        generalize n % 2 = r at h
        interval_cases r <;> decide
      have := hp x; have := hp y; have := hp z
      omega
    have hmod8 : (x * x + y * y + z * z) % 8 ≠ 7 := by
      have hm8 : ∀ n : ℕ, (n * n) % 8 = 0 ∨ (n * n) % 8 = 1 ∨ (n * n) % 8 = 4 := by
        intro n
        have h := Nat.mod_lt n (by decide : 0 < 8)
        have hsq : (n * n) % 8 = ((n % 8) * (n % 8)) % 8 := by
          simp [Nat.mul_mod]
        rw [hsq]
        generalize n % 8 = r at h
        interval_cases r <;> omega
      rcases hm8 x with hx | hx | hx <;> rcases hm8 y with hy | hy | hy <;>
        rcases hm8 z with hz | hz | hz <;> omega
    exact ⟨hge, hpar, hmod8⟩
  have p1 := hprop a b c hs1
  have p2 := hprop a' b' c' hs2
  omega

private lemma mod33_obstruction (f : Fin 2 → ZMod 33 → ℕ)
    (_hsum33 : ∀ i : Fin 2, ∑ x : ZMod 33, f i x = 11)
    (hcorr33 : ∀ s : ZMod 33,
      ∑ i : Fin 2, ∑ x : ZMod 33, f i (x + s) * f i x =
        (if 3 ∣ s.val then 6 else 7) + if s = 0 then 22 else 0)
    (hmod11 : ∀ i : Fin 2, ∃ t : ZMod 11,
      (∀ r : ZMod 11,
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦
          ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11) x = r), f i x = v1Base (r + t)) ∨
      (∀ r : ZMod 11,
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦
          ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11) x = r), f i x = v2Neg (r + t))) :
    False := by
  classical
  let π₁₁ := ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11)
  have halign : ∀ i : Fin 2, ∃ w : ZMod 33 → ℕ,
      w 0 = 1 ∧
      (∀ r : ZMod 11, ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₁₁ y = r), w y = v1Base r) ∧
      (∀ s : ZMod 33, ∑ y : ZMod 33, w (y + s) * w y = ∑ x : ZMod 33, f i (x + s) * f i x) := by
    intro i
    obtain ⟨t, ht1 | ht2⟩ := hmod11 i
    · have hg : ∃ g : ZMod 33 → ℕ,
          (∀ r : ZMod 11, ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = r), g x =
            v1Base (r + t)) ∧
          (∀ s : ZMod 33, ∑ x : ZMod 33, g (x + s) * g x = ∑ x : ZMod 33, f i (x + s) * f i x) :=
        ⟨f i, ht1, fun _ ↦ rfl⟩
      rcases hg with ⟨g, hgf, hgc⟩
      have hfib0 : ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = -t), g x = 1 := by
        rw [hgf (-t), neg_add_cancel, v1Base_zero]
      have hne0 : ∃ x₀ ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = -t), g x₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        rw [Finset.sum_eq_zero hall] at hfib0
        omega
      obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hne0
      have hx₀_le : g x₀ ≤ 1 := by
        rw [← hfib0]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx₀_mem
      have hx₀_eq1 : g x₀ = 1 := by omega
      have hpi_x0 : π₁₁ x₀ = -t := (Finset.mem_filter.mp hx₀_mem).2
      refine ⟨fun y ↦ g (y + x₀), by simpa using hx₀_eq1, fun r ↦ ?_, fun s ↦ ?_⟩
      · have he : ∀ y : ZMod 33,
            (y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₁₁ y = r)) ↔
            (y + x₀ ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = r - t)) := by
          intro y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hpi_x0]
          constructor <;> intro h <;> linear_combination h
        have hsum_bij : ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₁₁ y = r), g (y + x₀) =
            ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = r - t), g x :=
          Finset.sum_bij (fun y _ ↦ y + x₀) (fun y hy ↦ (he y).mp hy)
            (fun a _ b _ hab ↦ add_right_cancel hab)
            (fun x hx ↦ ⟨x - x₀, (he (x - x₀)).mpr (by simpa using hx), by ring⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_bij, hgf (r - t), sub_add_cancel]
      · rw [← hgc s]
        exact Fintype.sum_equiv (Equiv.addRight x₀)
          (fun y ↦ g (y + s + x₀) * g (y + x₀)) (fun x ↦ g (x + s) * g x)
          (fun y ↦ by simp [add_right_comm])
    · have hg : ∃ g : ZMod 33 → ℕ,
          (∀ r : ZMod 11, ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = r), g x =
            v1Base (r - t)) ∧
          (∀ s : ZMod 33, ∑ x : ZMod 33, g (x + s) * g x = ∑ x : ZMod 33, f i (x + s) * f i x) := by
        refine ⟨fun x ↦ f i (-x), fun r ↦ ?_, fun s ↦ ?_⟩
        · have he : ∀ x : ZMod 33,
              (x ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = r)) ↔
              (-x ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = -r)) := by
            intro x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_neg]
            constructor <;> intro h <;> linear_combination -h
          have hsum_bij : ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = r), f i (-x) =
              ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₁₁ y = -r), f i y :=
            Finset.sum_bij (fun x _ ↦ -x) (fun x hx ↦ (he x).mp hx)
              (fun _ _ _ _ h ↦ neg_inj.mp h)
              (fun y hy ↦ ⟨-y, (he (-y)).mpr (by simpa using hy), neg_neg y⟩)
              (fun _ _ ↦ rfl)
          rw [hsum_bij, ht2 (-r), ← v2Neg_neg_eq_v1Base (r - t)]
          congr 1; ring
        · calc
            ∑ x : ZMod 33, f i (-(x + s)) * f i (-x)
                = ∑ y : ZMod 33, f i (y + (-s)) * f i y :=
                  Fintype.sum_equiv (Equiv.neg (ZMod 33))
                    (fun x ↦ f i (-(x + s)) * f i (-x)) (fun y ↦ f i (y + -s) * f i y)
                    (fun x ↦ by simp [add_comm])
            _ = ∑ y : ZMod 33, f i y * f i (y + s) :=
                  Fintype.sum_equiv (Equiv.addRight (-s))
                    (fun y ↦ f i (y + -s) * f i y) (fun y ↦ f i y * f i (y + s))
                    (fun y ↦ by simp)
            _ = ∑ x : ZMod 33, f i (x + s) * f i x :=
                  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rcases hg with ⟨g, hgf, hgc⟩
      have hfib0 : ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = t), g x = 1 := by
        rw [hgf t, sub_self, v1Base_zero]
      have hne0 : ∃ x₀ ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = t), g x₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        rw [Finset.sum_eq_zero hall] at hfib0
        omega
      obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hne0
      have hx₀_le : g x₀ ≤ 1 := by
        rw [← hfib0]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx₀_mem
      have hx₀_eq1 : g x₀ = 1 := by omega
      have hpi_x0 : π₁₁ x₀ = t := (Finset.mem_filter.mp hx₀_mem).2
      refine ⟨fun y ↦ g (y + x₀), by simpa using hx₀_eq1, fun r ↦ ?_, fun s ↦ ?_⟩
      · have he : ∀ y : ZMod 33,
            (y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₁₁ y = r)) ↔
            (y + x₀ ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = r + t)) := by
          intro y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hpi_x0, add_left_inj]
        have hsum_bij : ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₁₁ y = r), g (y + x₀) =
            ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁ x = r + t), g x :=
          Finset.sum_bij (fun y _ ↦ y + x₀) (fun y hy ↦ (he y).mp hy)
            (fun a _ b _ hab ↦ add_right_cancel hab)
            (fun x hx ↦ ⟨x - x₀, (he (x - x₀)).mpr (by simpa using hx), by ring⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_bij, hgf (r + t), add_sub_cancel_right]
      · rw [← hgc s]
        exact Fintype.sum_equiv (Equiv.addRight x₀)
          (fun y ↦ g (y + s + x₀) * g (y + x₀)) (fun x ↦ g (x + s) * g x)
          (fun y ↦ by simp [add_right_comm])
  choose w hw0 hwfib hwcorr using halign
  have hcorr_w : ∀ s : ZMod 33,
      ∑ i : Fin 2, ∑ y : ZMod 33, w i (y + s) * w i y =
        (if 3 ∣ s.val then 6 else 7) + if s = 0 then 22 else 0 := by
    intro s
    calc
      ∑ i : Fin 2, ∑ y : ZMod 33, w i (y + s) * w i y
          = ∑ i : Fin 2, ∑ x : ZMod 33, f i (x + s) * f i x :=
            Finset.sum_congr rfl fun i _ ↦ hwcorr i s
      _ = (if 3 ∣ s.val then 6 else 7) + if s = 0 then 22 else 0 := hcorr33 s
  let π₃ := ZMod.castHom (show 3 ∣ 33 by decide) (ZMod 3)
  let u3 : Fin 2 → ZMod 3 → ℕ :=
    fun i a ↦ ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a), w i y
  have hu3_sq_sum :
      (u3 0 0 * u3 0 0 + u3 0 1 * u3 0 1 + u3 0 2 * u3 0 2) +
      (u3 1 0 * u3 1 0 + u3 1 1 * u3 1 1 + u3 1 2 * u3 1 2) = 88 := by
    rw [mod33_u3_sum_sq (w 0), mod33_u3_sum_sq (w 1), ← Finset.sum_add_distrib]
    have hsum2 : ∀ g : Fin 2 → ℕ, ∑ i : Fin 2, g i = g 0 + g 1 := fun g ↦ by
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    have hswap :
        ∑ s ∈ Finset.univ.filter (fun s : ZMod 33 ↦ 3 ∣ s.val),
          ((∑ y : ZMod 33, w 0 (y + s) * w 0 y) + (∑ y : ZMod 33, w 1 (y + s) * w 1 y)) =
        ∑ s ∈ Finset.univ.filter (fun s : ZMod 33 ↦ 3 ∣ s.val),
          ((if 3 ∣ s.val then 6 else 7) + if s = 0 then 22 else 0) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs := hcorr_w s
      rw [hsum2] at hs
      exact hs
    rw [hswap]
    decide
  have hu3_sum11 : ∀ i : Fin 2, u3 i 0 + u3 i 1 + u3 i 2 = 11 := by
    intro i
    have h3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    have hsum_w : ∑ y : ZMod 33, w i y = 11 := by
      calc
        ∑ y : ZMod 33, w i y
            = ∑ r : ZMod 11, ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₁₁ y = r), w i y := by
              rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod 33)) π₁₁ (w i)]
        _ = ∑ r : ZMod 11, v1Base r := Finset.sum_congr rfl fun r _ ↦ hwfib i r
        _ = 11 := v1Base_sum
    calc
      u3 i 0 + u3 i 1 + u3 i 2
          = ∑ a : ZMod 3, ∑ y ∈ Finset.univ.filter (fun y : ZMod 33 ↦ π₃ y = a), w i y := by
            rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_singleton]
            ring
      _ = ∑ y : ZMod 33, w i y := Finset.sum_fiberwise Finset.univ π₃ (w i)
      _ = 11 := hsum_w
  have husq := mod3_sum_sq_allowed (hu3_sum11 0) (hu3_sum11 1) hu3_sq_sum
  exact mod33_aligned_pair_false w hw0 hwfib hcorr_w hu3_sum11 husq

/-- No short-orbit `(231, 11, 11, 1)` relative difference family exists in `ZMod 231` relative to
`ZMod.zmodOrderSubgroup 231 11` (`main.tex` line 37). -/
theorem not_isRelativeDifferenceFamily_231_11 {ι : Type*} [Fintype ι]
    (F : ι → Finset (ZMod 231)) :
    ¬ Finset.IsRelativeDifferenceFamily 231 11 11 1 (zmodOrderSubgroup 231 11) F := by
  intro hF
  have hcnt := hF.counting_eq
  rw [one_mul] at hcnt
  have hcard : Fintype.card ι = 2 := by omega
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hFe : Finset.IsRelativeDifferenceFamily 231 11 11 1 (zmodOrderSubgroup 231 11) (F ∘ e) := by
    rcases Finset.isRelativeDifferenceFamily_iff.mp hF with ⟨hG, hU, hB, hD⟩
    refine Finset.isRelativeDifferenceFamily_iff.mpr ⟨hG, hU, fun i ↦ hB (e i), fun g hg ↦ ?_⟩
    have hsum : ∑ i : Fin 2, Finset.addDiffCount (F (e i)) (F (e i)) g =
        ∑ i : ι, Finset.addDiffCount (F i) (F i) g :=
      Fintype.sum_equiv e _ (fun i ↦ Finset.addDiffCount (F i) (F i) g) (fun _ ↦ rfl)
    exact ⟨fun hgH ↦ hsum.trans ((hD g hg).1 hgH), fun hgH ↦ hsum.trans ((hD g hg).2 hgH)⟩
  have h11 := zmod231_mod11_eq hFe
  have h33 := zmod231_mod33_eq hFe
  have hclass := mod11_classification _ h11.1 h11.2
  have hfib_link : ∀ i : Fin 2, ∀ r : ZMod 11,
      ∑ x ∈ Finset.univ.filter (fun x : ZMod 33 ↦
        ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11) x = r),
          ((F (e i)).filter fun y : ZMod 231 ↦
            ZMod.castHom (show 33 ∣ 231 by decide) (ZMod 33) y = x).card =
        ((F (e i)).filter fun y : ZMod 231 ↦
          ZMod.castHom (show 11 ∣ 231 by decide) (ZMod 11) y = r).card := by
    intro i r
    let π₁₁ := ZMod.castHom (show 11 ∣ 231 by decide) (ZMod 11)
    let π₃₃ := ZMod.castHom (show 33 ∣ 231 by decide) (ZMod 33)
    let π₁₁_₃₃ := ZMod.castHom (show 11 ∣ 33 by decide) (ZMod 11)
    have hcomp : ∀ y : ZMod 231, π₁₁_₃₃ (π₃₃ y) = π₁₁ y := fun y ↦ by
      rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast, map_natCast]
    rw [Finset.card_eq_sum_card_fiberwise (f := π₃₃)
      (s := (F (e i)).filter (fun y ↦ π₁₁ y = r))
      (t := Finset.univ.filter (fun x : ZMod 33 ↦ π₁₁_₃₃ x = r))
      (fun y hy ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
        exact ⟨Finset.mem_univ _, (hcomp y).trans hy.2⟩)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    congr 1
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hyF, hyx⟩; exact ⟨⟨hyF, (hcomp y).symm.trans (hyx ▸ hx)⟩, hyx⟩
    · rintro ⟨⟨hyF, _⟩, hyx⟩; exact ⟨hyF, hyx⟩
  refine mod33_obstruction _ h33.1 h33.2 (fun i ↦ ?_)
  obtain ⟨t, ht1 | ht2⟩ := hclass i
  · exact ⟨t, Or.inl fun r ↦ (hfib_link i r).trans (ht1 r)⟩
  · exact ⟨t, Or.inr fun r ↦ (hfib_link i r).trans (ht2 r)⟩

/-- No short-orbit `(231, 11, 11, 1)` relative difference family exists in `ZMod 231` relative to
any subgroup `H : AddSubgroup (ZMod 231)` (`main.tex` line 37). -/
theorem not_isRelativeDifferenceFamily_231_11_all {ι : Type*} [Fintype ι]
    (H : AddSubgroup (ZMod 231)) (F : ι → Finset (ZMod 231)) :
    ¬ Finset.IsRelativeDifferenceFamily 231 11 11 1 H F := by
  intro hF
  have hH : H = zmodOrderSubgroup 231 11 :=
    zmod_addSubgroup_eq_zmodOrderSubgroup (by decide) (by decide) (by decide) hF.2.1
  subst hH
  exact not_isRelativeDifferenceFamily_231_11 F hF

end ShortOrbit231Obstruction

end Papers.arxiv_2401_08274
