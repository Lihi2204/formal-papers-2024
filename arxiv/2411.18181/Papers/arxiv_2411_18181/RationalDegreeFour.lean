module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18181.RationalSeparation

import Mathlib.GroupTheory.Perm.Fin

/-!
# Intermediate Supergroups (`autC ℚ`, `autS ℚ`) and Degree-4 Pattern Classification

Formalizes the intermediate supergroup classification lemmas (`eq_autC_of_le`,
`patternSubgroup_three_eq_top`, `eq_autS_of_le`) and the degree-4 full-symmetry theorem
`patternSubgroup_four_eq_top_of_not_le_autS` for pointwise-closed supergroups of `autOrder ℚ`
in `Equiv.Perm ℚ`, supporting Proposition 2 (`q-sen`, `main.tex:274-280`) from Semenov and
Soprunov (*On a lattice of relational spaces (reducts) for the order of integers*,
`arXiv:2411.18181`).

## Main declarations

- `eq_autC_of_le`: every pointwise-closed proper supergroup of `autOrder ℚ` inside `autC ℚ`
  equals `autC ℚ`.
- `patternSubgroup_three_eq_top`: if `autOrder ℚ ≤ G`, `¬ G ≤ autB ℚ`, and `¬ G ≤ autC ℚ`, then
  `patternSubgroup G 3 = ⊤`.
- `eq_autS_of_le`: if `G` is pointwise closed with `autOrder ℚ ≤ G ≤ autS ℚ` and
  `patternSubgroup G 3 = ⊤`, then `G = autS ℚ`.
- `patternSubgroup_four_eq_top_of_not_le_autS`: if `autOrder ℚ ≤ G` and `¬ G ≤ autS ℚ`, then
  `patternSubgroup G 4 = ⊤`.

## Source correspondence

- `main.tex:274-280`: Proposition 2 (`q-sen`), classification steps for degrees 2, 3, and 4.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2411_18181

open Set

/-! ### 1. Intermediate Supergroups (`autC ℚ`, `autS ℚ`) -/

section IntermediateCases

/-- Any pointwise-closed proper supergroup of `autOrder ℚ` inside `autC ℚ` equals `autC ℚ`. -/
theorem eq_autC_of_le {G : Subgroup (Equiv.Perm ℚ)} (hG : IsPointwiseClosed G)
    (hO : autOrder ℚ ≤ G) (hne : G ≠ autOrder ℚ) (hC : G ≤ autC ℚ) :
    G = autC ℚ := by
  refine le_antisymm hC ?_
  have hex : ∃ g ∈ G, g ∉ autOrder ℚ := by
    by_contra hnone; push Not at hnone; exact hne (le_antisymm hnone hO)
  obtain ⟨g, hg, hgno⟩ := hex
  obtain ⟨J₁, J₂, hJcut, hJm₁, hJm₂, hJrev⟩ := mem_autC_rat_iff.mp (hC hg)
  obtain ⟨hJuniv, hJlt⟩ := isRatCut_iff.mp hJcut
  have hJmem : ∀ q : ℚ, q ∈ J₁ ∨ q ∈ J₂ := fun q ↦
    (hJuniv.symm ▸ Set.mem_univ q : q ∈ J₁ ∪ J₂)
  have hJ1ne : J₁.Nonempty := by
    by_contra hEmp; rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have hJ2u : J₂ = Set.univ := by simpa [hEmp] using hJuniv
    exact hgno (mem_autOrder_iff.mpr fun a b hab ↦
      hJm₂ (hJ2u ▸ Set.mem_univ a) (hJ2u ▸ Set.mem_univ b) hab)
  have hJ2ne : J₂.Nonempty := by
    by_contra hEmp; rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have hJ1u : J₁ = Set.univ := by simpa [hEmp] using hJuniv
    exact hgno (mem_autOrder_iff.mpr fun a b hab ↦
      hJm₁ (hJ1u ▸ Set.mem_univ a) (hJ1u ▸ Set.mem_univ b) hab)
  obtain ⟨u₀, hu₀⟩ := hJ1ne
  obtain ⟨v₀, hv₀⟩ := hJ2ne
  have huv₀ : u₀ < v₀ := hJlt u₀ hu₀ v₀ hv₀
  have hle_u₀ : ∀ q : ℚ, q ≤ u₀ → q ∈ J₁ := fun q hq ↦
    (hJmem q).resolve_right fun hq2 ↦ hq.not_gt (hJlt u₀ hu₀ q hq2)
  have hv₀_le : ∀ q : ℚ, v₀ ≤ q → q ∈ J₂ := fun q hq ↦
    (hJmem q).resolve_left fun hq1 ↦ hq.not_gt (hJlt q hq1 v₀ hv₀)
  intro h hh
  obtain ⟨I₁, I₂, hIcut, hIm₁, hIm₂, hIrev⟩ := mem_autC_rat_iff.mp hh
  obtain ⟨hIuniv, hIlt⟩ := isRatCut_iff.mp hIcut
  have hImem : ∀ q : ℚ, q ∈ I₁ ∨ q ∈ I₂ := fun q ↦
    (hIuniv.symm ▸ Set.mem_univ q : q ∈ I₁ ∪ I₂)
  rw [isPointwiseClosed_iff_forall_finset] at hG
  refine hG h fun F ↦ ?_
  classical
  let k := F.card
  let a : Fin k → ℚ := F.orderEmbOfFin rfl
  have ha : StrictMono a := (F.orderEmbOfFin rfl).strictMono
  let c : Fin k → ℚ := fun i ↦ if a i ∈ I₁ then u₀ - (k : ℚ) + (i : ℚ) else v₀ + (i : ℚ)
  have hc_J1 : ∀ {i : Fin k}, a i ∈ I₁ → c i ∈ J₁ := fun {i} hi ↦ by
    have hik : (i : ℚ) < (k : ℚ) := Nat.cast_lt.mpr i.2
    simp only [c, hi, ↓reduceIte]; exact hle_u₀ _ (by linarith)
  have hc_J2 : ∀ {i : Fin k}, a i ∉ I₁ → c i ∈ J₂ := fun {i} hi ↦ by
    have hi0 : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i.1
    simp only [c, hi, ↓reduceIte]; exact hv₀_le _ (by linarith)
  have hc_sm : StrictMono c := fun i j hij ↦ by
    have hijQ : (i : ℚ) < (j : ℚ) := Nat.cast_lt.mpr hij
    have ik : (i : ℚ) < (k : ℚ) := Nat.cast_lt.mpr i.2
    have hj0 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j.1
    by_cases hi : a i ∈ I₁ <;> by_cases hj : a j ∈ I₁
    · simp only [c, hi, hj, ↓reduceIte]; linarith
    · simp only [c, hi, hj, ↓reduceIte]; linarith
    · exact absurd (hIlt (a j) hj (a i) ((hImem (a i)).resolve_left hi)) (ha hij).asymm
    · simp only [c, hi, hj, ↓reduceIte]; linarith
  obtain ⟨g₁, hg₁, hmap₁⟩ := exists_autOrder_rat_map ha hc_sm
  have hord : ∀ i j : Fin k, (g * g₁) (a i) < (g * g₁) (a j) ↔ h (a i) < h (a j) := by
    intro i j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hmap₁ i, hmap₁ j]
    by_cases hi : a i ∈ I₁ <;> by_cases hj : a j ∈ I₁
    · rw [hJm₁.lt_iff_lt (hc_J1 hi) (hc_J1 hj), hIm₁.lt_iff_lt hi hj,
        hc_sm.lt_iff_lt, ha.lt_iff_lt]
    · exact iff_of_false (hJrev (c i) (hc_J1 hi) (c j) (hc_J2 hj)).asymm
        (hIrev (a i) hi (a j) ((hImem (a j)).resolve_left hj)).asymm
    · exact iff_of_true (hJrev (c j) (hc_J1 hj) (c i) (hc_J2 hi))
        (hIrev (a j) hj (a i) ((hImem (a i)).resolve_left hi))
    · rw [hJm₂.lt_iff_lt (hc_J2 hi) (hc_J2 hj),
        hIm₂.lt_iff_lt ((hImem (a i)).resolve_left hi) ((hImem (a j)).resolve_left hj),
        hc_sm.lt_iff_lt, ha.lt_iff_lt]
  obtain ⟨g', hg', hmap'⟩ := exists_mem_of_same_order hO (h.injective.comp ha.injective)
    (G.mul_mem hg (hO hg₁)) hord
  refine ⟨g', hg', fun q hq ↦ ?_⟩
  have hmem : q ∈ Set.range a := by
    change q ∈ Set.range (F.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]; exact hq
  obtain ⟨i, rfl⟩ := hmem
  exact hmap' i

private lemma eq_top_of_adj_swaps {n : ℕ} {H : Subgroup (Equiv.Perm (Fin (n + 1)))}
    (hsw : ∀ i : Fin n, Equiv.swap i.castSucc i.succ ∈ H) :
    H = ⊤ := by
  refine eq_top_iff.mpr fun π _ ↦ ?_
  have hsub : Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) ≤
      H.toSubmonoid := by
    rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hsw i
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hsub
  exact hsub (Submonoid.mem_top π)

private lemma exists_not_cycleRel_of_notMem_autC {g : Equiv.Perm ℚ} (hg : g ∉ autC ℚ) :
    ∃ x y z : ℚ, x < y ∧ y < z ∧ ¬ cycleRel (g x) (g y) (g z) := by
  rw [mem_autC_iff] at hg
  push Not at hg
  obtain ⟨a, b, c, hnot⟩ := hg
  have hcase : ∃ p q r : ℚ, cycleRel p q r ∧ ¬ cycleRel (g p) (g q) (g r) := by
    rcases hnot with ⟨hgc, hc⟩ | ⟨hngc, hc⟩
    · have hne : g a ≠ g b ∧ g b ≠ g c ∧ g c ≠ g a := by
        rcases cycleRel_iff.mp hgc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      have hab : a ≠ b := fun h ↦ hne.1 (congrArg g h)
      have hbc : b ≠ c := fun h ↦ hne.2.1 (congrArg g h)
      have hca : c ≠ a := fun h ↦ hne.2.2 (congrArg g h)
      have hcb : cycleRel a c b := by
        rcases lt_or_gt_of_ne hab with h1 | h1 <;>
          rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
          rcases lt_or_gt_of_ne hca with h3 | h3
        · exfalso; linarith
        · exact absurd (cycleRel_iff.mpr (Or.inl ⟨h1, h2⟩)) hc
        · exact absurd (cycleRel_iff.mpr (Or.inr (Or.inr ⟨h3, h1⟩))) hc
        · exact cycleRel_iff.mpr (Or.inl ⟨h3, h2⟩)
        · exact absurd (cycleRel_iff.mpr (Or.inr (Or.inl ⟨h2, h3⟩))) hc
        · exact cycleRel_iff.mpr (Or.inr (Or.inr ⟨h1, h3⟩))
        · exact cycleRel_iff.mpr (Or.inr (Or.inl ⟨h2, h1⟩))
        · exfalso; linarith
      refine ⟨a, c, b, hcb, fun hgc' ↦ ?_⟩
      rcases cycleRel_iff.mp hgc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases cycleRel_iff.mp hgc' with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · exact ⟨a, b, c, hc, hngc⟩
  obtain ⟨p, q, r, hpqr, hng⟩ := hcase
  rcases cycleRel_iff.mp hpqr with ⟨hpq, hqr⟩ | ⟨hqr, hrp⟩ | ⟨hrp, hpq⟩
  · exact ⟨p, q, r, hpq, hqr, hng⟩
  · exact ⟨q, r, p, hqr, hrp, fun h ↦ hng (cycleRel_rot.mpr h)⟩
  · exact ⟨r, p, q, hrp, hpq, fun h ↦ hng (cycleRel_rot.mp h)⟩

private lemma exists_not_betweenRel_of_notMem_autB {g : Equiv.Perm ℚ} (hg : g ∉ autB ℚ) :
    ∃ x y z : ℚ, x < y ∧ y < z ∧ ¬ betweenRel (g x) (g y) (g z) := by
  by_contra hnone; push Not at hnone; apply hg
  have hrev : ∀ a b c : ℚ, betweenRel a b c → betweenRel (g a) (g b) (g c) := fun a b c h ↦ by
    rcases betweenRel_iff.mp h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
    · exact hnone a b c hab hbc
    · exact betweenRel_comm.mp (hnone c b a hcb hba)
  rw [mem_autB_iff]
  intro a b c
  refine ⟨fun hgb ↦ ?_, hrev a b c⟩
  by_contra hnb
  have hne : g a ≠ g b ∧ g b ≠ g c ∧ g a ≠ g c := by
    rcases betweenRel_iff.mp hgb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  have hab : a ≠ b := fun h ↦ hne.1 (congrArg g h)
  have hbc : b ≠ c := fun h ↦ hne.2.1 (congrArg g h)
  have hac : a ≠ c := fun h ↦ hne.2.2 (congrArg g h)
  have hother : betweenRel b a c ∨ betweenRel a c b := by
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
      rcases lt_or_gt_of_ne hac with h3 | h3
    · exact absurd (betweenRel_iff.mpr (Or.inl ⟨h1, h2⟩)) hnb
    · exact absurd (h1.trans h2) h3.asymm
    · exact Or.inr (betweenRel_iff.mpr (Or.inl ⟨h3, h2⟩))
    · exact Or.inl (betweenRel_iff.mpr (Or.inr ⟨h3, h1⟩))
    · exact Or.inl (betweenRel_iff.mpr (Or.inl ⟨h1, h3⟩))
    · exact Or.inr (betweenRel_iff.mpr (Or.inr ⟨h2, h3⟩))
    · exact absurd (h2.trans h1) h3.asymm
    · exact absurd (betweenRel_iff.mpr (Or.inr ⟨h2, h1⟩)) hnb
  rcases hother with h1 | h2
  · have h1' := hrev b a c h1
    rcases betweenRel_iff.mp hgb with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases betweenRel_iff.mp h1' with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · have h2' := hrev a c b h2
    rcases betweenRel_iff.mp hgb with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases betweenRel_iff.mp h2' with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- If `autOrder ℚ ≤ G`, `¬ G ≤ autB ℚ`, and `¬ G ≤ autC ℚ`, then `patternSubgroup G 3 = ⊤`. -/
theorem patternSubgroup_three_eq_top {G : Subgroup (Equiv.Perm ℚ)} (hO : autOrder ℚ ≤ G)
    (hnB : ¬ G ≤ autB ℚ) (hnC : ¬ G ≤ autC ℚ) :
    patternSubgroup G 3 = ⊤ := by
  let H := patternSubgroup G 3
  have hfin3 : ∀ σ : Equiv.Perm (Fin 3),
      σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    intro σ
    have h0 : (σ 0).1 = 0 ∨ (σ 0).1 = 1 ∨ (σ 0).1 = 2 := by omega
    have h1 : (σ 1).1 = 0 ∨ (σ 1).1 = 1 ∨ (σ 1).1 = 2 := by omega
    have h2 : (σ 2).1 = 0 ∨ (σ 2).1 = 1 ∨ (σ 2).1 = 2 := by omega
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 <;>
      first
      | exact absurd (σ.injective (Fin.ext (h0.trans h1.symm))) (by decide)
      | exact absurd (σ.injective (Fin.ext (h0.trans h2.symm))) (by decide)
      | exact absurd (σ.injective (Fin.ext (h1.trans h2.symm))) (by decide)
      | (left; ext i; fin_cases i <;> simp [h0, h1, h2]; done)
      | (right; left; ext i; fin_cases i <;>
          simp [Equiv.swap_apply_def, Fin.ext_iff, h0, h1, h2]; done)
      | (right; right; left; ext i; fin_cases i <;>
          simp [Equiv.swap_apply_def, Fin.ext_iff, h0, h1, h2]; done)
      | (right; right; right; left; ext i; fin_cases i <;>
          simp [Equiv.swap_apply_def, Fin.ext_iff, h0, h1, h2]; done)
      | (right; right; right; right; left; ext i; fin_cases i <;>
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, h0, h1, h2]; done)
      | (right; right; right; right; right; ext i; fin_cases i <;>
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, h0, h1, h2])
  have eq_top_of_s01 : Equiv.swap (0 : Fin 3) 1 ∈ H → H = ⊤ := by
    intro hs01
    obtain ⟨h, hh, hord⟩ := (mem_patternSubgroup_iff.mp hs01) ![0, 1, 2]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    have h10 : h 1 < h 0 := (hord 1 0).mp (by simp)
    let a : Fin 3 → ℚ := ![-1, 0, 1]
    have ha : StrictMono a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a]
    let σ := rankPerm (h ∘ a) (h.injective.comp ha.injective)
    have hσH : σ ∈ H := rankPerm_mem_patternSubgroup hO ha hh
    have h21 : σ 2 < σ 1 := (rankPerm_lt_iff_lt _ 2 1).mpr h10
    have hs12 : Equiv.swap (1 : Fin 3) 2 ∈ H := by
      rcases hfin3 σ with hσ | hσ | hσ | hσ | hσ | hσ
      · rw [hσ] at h21; exact absurd h21 (by decide)
      · rw [hσ] at h21; exact absurd h21 (by decide)
      · exact hσ ▸ hσH
      · have hc : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 * Equiv.swap 0 1 =
            Equiv.swap 1 2 := by ext i; fin_cases i <;> rfl
        exact hc ▸ H.mul_mem (H.mul_mem hs01 (hσ ▸ hσH)) hs01
      · have hm : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) =
            Equiv.swap 1 2 := by ext i; fin_cases i <;> rfl
        exact hm ▸ H.mul_mem hs01 (hσ ▸ hσH)
      · rw [hσ] at h21; exact absurd h21 (by decide)
    exact eq_top_of_adj_swaps fun i ↦ by fin_cases i <;> assumption
  have eq_top_of_s12 : Equiv.swap (1 : Fin 3) 2 ∈ H → H = ⊤ := by
    intro hs12
    obtain ⟨h, hh, hord⟩ := (mem_patternSubgroup_iff.mp hs12) ![0, 1, 2]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    have h21 : h 2 < h 1 := (hord 2 1).mp (by simp)
    let a : Fin 3 → ℚ := ![1, 2, 3]
    have ha : StrictMono a := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [a]; norm_num
    let σ := rankPerm (h ∘ a) (h.injective.comp ha.injective)
    have hσH : σ ∈ H := rankPerm_mem_patternSubgroup hO ha hh
    have h10 : σ 1 < σ 0 := (rankPerm_lt_iff_lt _ 1 0).mpr h21
    have hs01 : Equiv.swap (0 : Fin 3) 1 ∈ H := by
      rcases hfin3 σ with hσ | hσ | hσ | hσ | hσ | hσ
      · rw [hσ] at h10; exact absurd h10 (by decide)
      · exact hσ ▸ hσH
      · rw [hσ] at h10; exact absurd h10 (by decide)
      · have hc : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 2 * Equiv.swap 1 2 =
            Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
        exact hc ▸ H.mul_mem (H.mul_mem hs12 (hσ ▸ hσH)) hs12
      · rw [hσ] at h10; exact absurd h10 (by decide)
      · have hm : Equiv.swap (1 : Fin 3) 2 * (Equiv.swap 1 2 * Equiv.swap 0 1) =
            Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
        exact hm ▸ H.mul_mem hs12 (hσ ▸ hσH)
    exact eq_top_of_adj_swaps fun i ↦ by fin_cases i <;> assumption
  have hexC : ∃ g ∈ G, g ∉ autC ℚ := by by_contra hnone; push Not at hnone; exact hnC hnone
  obtain ⟨g₁, hg₁, hg₁C⟩ := hexC
  obtain ⟨x, y, z, hxy, hyz, hnc⟩ := exists_not_cycleRel_of_notMem_autC hg₁C
  let a₁ : Fin 3 → ℚ := ![x, y, z]
  have ha₁ : StrictMono a₁ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a₁, hxy.trans hyz]
  let π := rankPerm (g₁ ∘ a₁) (g₁.injective.comp ha₁.injective)
  have hπH : π ∈ H := rankPerm_mem_patternSubgroup hO ha₁ hg₁
  have hnπ : ¬ cycleRel (π 0) (π 1) (π 2) := fun hcyc ↦ hnc (by
    have hlt := fun i j ↦ rankPerm_lt_iff_lt (g₁.injective.comp ha₁.injective) i j
    simpa [π, a₁, cycleRel_iff, hlt] using hcyc)
  rcases hfin3 π with h | h | h | h | h | h
  · rw [h] at hnπ
    exact absurd (cycleRel_iff.mpr (Or.inl ⟨by decide, by decide⟩)) hnπ
  · exact eq_top_of_s01 (h ▸ hπH)
  · exact eq_top_of_s12 (h ▸ hπH)
  · have hs02 : Equiv.swap (0 : Fin 3) 2 ∈ H := h ▸ hπH
    have hexB : ∃ g ∈ G, g ∉ autB ℚ := by by_contra hnone; push Not at hnone; exact hnB hnone
    obtain ⟨g₂, hg₂, hg₂B⟩ := hexB
    obtain ⟨u, v, w, huv, hvw, hnb⟩ := exists_not_betweenRel_of_notMem_autB hg₂B
    let a₂ : Fin 3 → ℚ := ![u, v, w]
    have ha₂ : StrictMono a₂ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [a₂, huv.trans hvw]
    let τ := rankPerm (g₂ ∘ a₂) (g₂.injective.comp ha₂.injective)
    have hτH : τ ∈ H := rankPerm_mem_patternSubgroup hO ha₂ hg₂
    have hnτ : ¬ betweenRel (τ 0) (τ 1) (τ 2) := fun hbtw ↦ hnb (by
      have hlt := fun i j ↦ rankPerm_lt_iff_lt (g₂.injective.comp ha₂.injective) i j
      simpa [τ, a₂, betweenRel_iff, hlt] using hbtw)
    rcases hfin3 τ with hτ | hτ | hτ | hτ | hτ | hτ
    · rw [hτ] at hnτ
      exact absurd (betweenRel_iff.mpr (Or.inl ⟨by decide, by decide⟩)) hnτ
    · exact eq_top_of_s01 (hτ ▸ hτH)
    · exact eq_top_of_s12 (hτ ▸ hτH)
    · rw [hτ] at hnτ
      exact absurd (betweenRel_iff.mpr (Or.inr ⟨by decide, by decide⟩)) hnτ
    · have hm : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * Equiv.swap 0 2 =
          Equiv.swap 1 2 := by ext i; fin_cases i <;> rfl
      exact eq_top_of_s12 (hm ▸ H.mul_mem (hτ ▸ hτH) hs02)
    · have hm : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) * Equiv.swap 0 2 =
          Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
      exact eq_top_of_s01 (hm ▸ H.mul_mem (hτ ▸ hτH) hs02)
  · rw [h] at hnπ
    exact absurd (cycleRel_iff.mpr (Or.inr (Or.inr ⟨by decide, by decide⟩))) hnπ
  · rw [h] at hnπ
    exact absurd (cycleRel_iff.mpr (Or.inr (Or.inl ⟨by decide, by decide⟩))) hnπ

/-- Any pointwise-closed subgroup `G` satisfying `autOrder ℚ ≤ G ≤ autS ℚ` and
`patternSubgroup G 3 = ⊤` equals `autS ℚ`. -/
theorem eq_autS_of_le {G : Subgroup (Equiv.Perm ℚ)} (hG : IsPointwiseClosed G)
    (hO : autOrder ℚ ≤ G) (hS : G ≤ autS ℚ) (h3 : patternSubgroup G 3 = ⊤) :
    G = autS ℚ := by
  refine le_antisymm hS ?_
  let a : Fin 3 → ℚ := ![0, 1, 2]
  have ha : StrictMono a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a]
  have hrot : finRotate 3 ∈ patternSubgroup G 3 := h3 ▸ Subgroup.mem_top _
  obtain ⟨g₁, hg₁, hord₁⟩ := (mem_patternSubgroup_iff.mp hrot) a ha
  have hg₁C : g₁ ∈ autC ℚ := by
    rcases mem_autS_rat_iff_autC_or_neg.mp (hS hg₁) with hc | hnc
    · exact hc
    · exfalso
      have hcyc := (mem_autC_iff.mp hnc 0 1 2).mpr
        (cycleRel_iff.mpr (Or.inl ⟨zero_lt_one, one_lt_two⟩))
      have h01 : g₁ 0 < g₁ 1 := (hord₁ 0 1).mp (by decide)
      have h20 : g₁ 2 < g₁ 0 := (hord₁ 2 0).mp (by decide)
      simp only [cycleRel_iff, Equiv.Perm.mul_apply, Equiv.neg_apply, neg_lt_neg_iff] at hcyc
      rcases hcyc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hg₁_nO : g₁ ∉ autOrder ℚ := fun hmem ↦
    (mem_autOrder_iff.mp hmem 0 2 (by norm_num)).asymm ((hord₁ 2 0).mp (by decide))
  have hGC_ne : G ⊓ autC ℚ ≠ autOrder ℚ := fun heq ↦
    hg₁_nO (heq ▸ Subgroup.mem_inf.mpr ⟨hg₁, hg₁C⟩)
  have hCG : autC ℚ ≤ G :=
    (eq_autC_of_le (isPointwiseClosed_inf hG isPointwiseClosed_autC)
      (le_inf hO autOrder_rat_le_autC) hGC_ne inf_le_right) ▸ inf_le_left
  have hsw : Equiv.swap (0 : Fin 3) 2 ∈ patternSubgroup G 3 := h3 ▸ Subgroup.mem_top _
  obtain ⟨g₂, hg₂, hord₂⟩ := (mem_patternSubgroup_iff.mp hsw) a ha
  have hg₂_negC : Equiv.neg ℚ * g₂ ∈ autC ℚ := by
    rcases mem_autS_rat_iff_autC_or_neg.mp (hS hg₂) with hc | hnc
    · exfalso
      have hcyc := (mem_autC_iff.mp hc 0 1 2).mpr
        (cycleRel_iff.mpr (Or.inl ⟨zero_lt_one, one_lt_two⟩))
      have h21 : g₂ 2 < g₂ 1 := (hord₂ 2 1).mp (by decide)
      have h10 : g₂ 1 < g₂ 0 := (hord₂ 1 0).mp (by decide)
      rcases cycleRel_iff.mp hcyc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · exact hnc
  have hnegG : Equiv.neg ℚ ∈ G := by
    have heq : Equiv.neg ℚ = (Equiv.neg ℚ * g₂) * g₂⁻¹ := by simp
    rw [heq]
    exact G.mul_mem (hCG hg₂_negC) (G.inv_mem hg₂)
  intro h hh
  rcases mem_autS_rat_iff_autC_or_neg.mp hh with hc | hnc
  · exact hCG hc
  · have heq : h = Equiv.neg ℚ * (Equiv.neg ℚ * h) := by ext q; simp
    rw [heq]
    exact G.mul_mem hnegG (hCG hnc)

end IntermediateCases

/-! ### 2. Pattern Subgroup of Degree 4 Outside `autS ℚ` -/

section PatternSubgroupFour

private lemma sepRel_rot {α : Type*} [LinearOrder α] {a b c d : α} :
    sepRel a b c d ↔ sepRel b c d a := by
  simp only [sepRel_iff, betweenRel_comm]; tauto

private lemma sepRel_swap_bd {α : Type*} [LinearOrder α] {a b c d : α} :
    sepRel a b c d ↔ sepRel a d c b := by
  simp only [sepRel_iff, betweenRel_comm]; tauto

private lemma sepRel_disj_12 {a b c d : ℚ} : ¬ (sepRel a b c d ∧ sepRel a c b d) := by
  rintro ⟨h1, h2⟩
  simp only [sepRel_iff, betweenRel_iff] at h1 h2
  rcases h1 with ⟨(⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩),
      (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)⟩ <;>
    rcases h2 with ⟨(⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩),
      (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)⟩ <;> linarith

private lemma sepRel_disj_34 {a b c d : ℚ} : ¬ (sepRel a b c d ∧ sepRel a b d c) := by
  rintro ⟨h1, h2⟩
  simp only [sepRel_iff, betweenRel_iff] at h1 h2
  rcases h1 with ⟨(⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩),
      (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)⟩ <;>
    rcases h2 with ⟨(⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩),
      (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)⟩ <;> linarith

private lemma sepRel_trichotomy_min {a b c d : ℚ} (h1 : a < b) (h2 : a < c) (h3 : a < d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    sepRel a b c d ∨ sepRel a c b d ∨ sepRel a b d c := by
  rcases lt_or_gt_of_ne hbc with hbc | hcb <;>
    rcases lt_or_gt_of_ne hbd with hbd | hdb <;>
    rcases lt_or_gt_of_ne hcd with hcd | hdc
  · exact Or.inl (sepRel_iff.mpr ⟨Or.inl (betweenRel_iff.mpr (Or.inl ⟨h1, hbc⟩)),
      Or.inr (betweenRel_iff.mpr (Or.inl ⟨hbc, hcd⟩))⟩)
  · exact Or.inr (Or.inr (sepRel_iff.mpr ⟨Or.inl (betweenRel_iff.mpr (Or.inl ⟨h1, hbd⟩)),
      Or.inr (betweenRel_iff.mpr (Or.inl ⟨hbd, hdc⟩))⟩))
  · exfalso; linarith
  · exact Or.inr (Or.inl (sepRel_iff.mpr ⟨Or.inr (betweenRel_iff.mpr (Or.inl ⟨h3, hdb⟩)),
      Or.inr (betweenRel_iff.mpr (Or.inr ⟨hdb, hbc⟩))⟩))
  · exact Or.inr (Or.inl (sepRel_iff.mpr ⟨Or.inl (betweenRel_iff.mpr (Or.inl ⟨h2, hcb⟩)),
      Or.inr (betweenRel_iff.mpr (Or.inl ⟨hcb, hbd⟩))⟩))
  · exfalso; linarith
  · exact Or.inr (Or.inr (sepRel_iff.mpr ⟨Or.inr (betweenRel_iff.mpr (Or.inl ⟨h2, hcd⟩)),
      Or.inr (betweenRel_iff.mpr (Or.inr ⟨hcd, hdb⟩))⟩))
  · exact Or.inl (sepRel_iff.mpr ⟨Or.inr (betweenRel_iff.mpr (Or.inl ⟨h3, hdc⟩)),
      Or.inr (betweenRel_iff.mpr (Or.inr ⟨hdc, hcb⟩))⟩)

private lemma sepRel_trichotomy_of_ne {a b c d : ℚ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    sepRel a b c d ∨ sepRel a c b d ∨ sepRel a b d c := by
  rcases le_total (min a b) (min c d) with hmin | hmin
  · rcases le_total a b with hab' | hba'
    · have hm : a ≤ min c d := (min_eq_left hab') ▸ hmin
      exact sepRel_trichotomy_min (lt_of_le_of_ne hab' hab)
        (lt_of_le_of_ne (le_min_iff.mp hm).1 hac)
        (lt_of_le_of_ne (le_min_iff.mp hm).2 had) hbc hbd hcd
    · have hm : b ≤ min c d := (min_eq_right hba') ▸ hmin
      rcases sepRel_trichotomy_min (lt_of_le_of_ne (le_min_iff.mp hm).1 hbc)
          (lt_of_le_of_ne (le_min_iff.mp hm).2 hbd)
          (lt_of_le_of_ne hba' hab.symm) hcd hac.symm had.symm with h | h | h
      · exact Or.inl (sepRel_rot.mpr h)
      · exact Or.inr (Or.inr (sepRel_rot.mpr h))
      · exact Or.inr (Or.inl (by simp only [sepRel_iff, betweenRel_comm] at h ⊢; tauto))
  · rcases le_total c d with hcd' | hdc'
    · have hm : c ≤ min a b := (min_eq_left hcd') ▸ hmin
      rcases sepRel_trichotomy_min (lt_of_le_of_ne hcd' hcd)
          (lt_of_le_of_ne (le_min_iff.mp hm).1 hac.symm)
          (lt_of_le_of_ne (le_min_iff.mp hm).2 hbc.symm) had.symm hbd.symm hab with h | h | h
      · exact Or.inl (sepRel_rot.mp (sepRel_rot.mp h))
      · exact Or.inr (Or.inl (by simp only [sepRel_iff] at h ⊢; tauto))
      · exact Or.inr (Or.inr (by simp only [sepRel_iff, betweenRel_comm] at h ⊢; tauto))
    · have hm : d ≤ min a b := (min_eq_right hdc') ▸ hmin
      rcases sepRel_trichotomy_min (lt_of_le_of_ne (le_min_iff.mp hm).1 had.symm)
          (lt_of_le_of_ne (le_min_iff.mp hm).2 hbd.symm)
          (lt_of_le_of_ne hdc' hcd.symm) hab hac hbc with h | h | h
      · exact Or.inl (sepRel_rot.mp h)
      · exact Or.inr (Or.inr (sepRel_swap_bd.mp (sepRel_rot.mp (sepRel_rot.mp h))))
      · exact Or.inr (Or.inl (sepRel_rot.mp h))

private lemma exists_not_sepRel_of_notMem_autS {g : Equiv.Perm ℚ} (hg : g ∉ autS ℚ) :
    ∃ a b c d : ℚ, a < b ∧ b < c ∧ c < d ∧ ¬ sepRel (g a) (g b) (g c) (g d) := by
  by_contra hnone; push Not at hnone; apply hg
  have h4_lt : ∀ p q r s : ℚ, p < q → p < r → p < s → q < s → sepRel p q r s →
      sepRel (g p) (g q) (g r) (g s) := by
    intro p q r s hpq hpr hps hqs hs
    have hqr : q < r := by
      simp only [sepRel_iff, betweenRel_iff] at hs
      rcases hs with ⟨_, (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)⟩ <;> linarith
    have hrs : r < s := by
      simp only [sepRel_iff, betweenRel_iff] at hs
      rcases hs with ⟨_, (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)⟩ <;> linarith
    exact hnone p q r s hpq hqr hrs
  have h4 : ∀ p q r s : ℚ, p < q → p < r → p < s → sepRel p q r s →
      sepRel (g p) (g q) (g r) (g s) := by
    intro p q r s hpq hpr hps hs
    rcases lt_or_gt_of_ne (show q ≠ s by
        simp only [sepRel_iff, betweenRel_iff] at hs
        rcases hs with ⟨_, (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)⟩ <;> linarith) with hqs | hsq
    · exact h4_lt p q r s hpq hpr hps hqs hs
    · exact sepRel_swap_bd.mpr (h4_lt p s r q hps hpr hpq hsq (sepRel_swap_bd.mp hs))
  have hfwd : ∀ p q r s : ℚ, sepRel p q r s → sepRel (g p) (g q) (g r) (g s) := by
    intro p q r s hs
    have hne : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
      simp only [sepRel_iff, betweenRel_iff] at hs
      rcases hs with ⟨(⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩),
          (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    rcases le_total (min p q) (min r s) with hmin | hmin
    · rcases le_total p q with hpq | hqp
      · have hm : p ≤ min r s := (min_eq_left hpq) ▸ hmin
        exact h4 p q r s (lt_of_le_of_ne hpq hne.1)
          (lt_of_le_of_ne (le_min_iff.mp hm).1 hne.2.1)
          (lt_of_le_of_ne (le_min_iff.mp hm).2 hne.2.2.1) hs
      · have hm : q ≤ min r s := (min_eq_right hqp) ▸ hmin
        exact sepRel_rot.mpr (h4 q r s p (lt_of_le_of_ne (le_min_iff.mp hm).1 hne.2.2.2.1)
          (lt_of_le_of_ne (le_min_iff.mp hm).2 hne.2.2.2.2.1)
          (lt_of_le_of_ne hqp hne.1.symm) (sepRel_rot.mp hs))
    · rcases le_total r s with hrs | hsr
      · have hm : r ≤ min p q := (min_eq_left hrs) ▸ hmin
        exact sepRel_rot.mp (sepRel_rot.mp (h4 r s p q (lt_of_le_of_ne hrs hne.2.2.2.2.2)
          (lt_of_le_of_ne (le_min_iff.mp hm).1 hne.2.1.symm)
          (lt_of_le_of_ne (le_min_iff.mp hm).2 hne.2.2.2.1.symm)
          (sepRel_rot.mp (sepRel_rot.mp hs))))
      · have hm : s ≤ min p q := (min_eq_right hsr) ▸ hmin
        exact sepRel_rot.mp (h4 s p q r (lt_of_le_of_ne (le_min_iff.mp hm).1 hne.2.2.1.symm)
          (lt_of_le_of_ne (le_min_iff.mp hm).2 hne.2.2.2.2.1.symm)
          (lt_of_le_of_ne hsr hne.2.2.2.2.2.symm) (sepRel_rot.mpr hs))
  rw [mem_autS_iff]
  intro p q r s
  refine ⟨fun hgs ↦ ?_, hfwd p q r s⟩
  have hne : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
    have hgne : g p ≠ g q ∧ g p ≠ g r ∧ g p ≠ g s ∧ g q ≠ g r ∧ g q ≠ g s ∧ g r ≠ g s := by
      simp only [sepRel_iff, betweenRel_iff] at hgs
      rcases hgs with ⟨(⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩),
          (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    exact ⟨fun h ↦ hgne.1 (congrArg g h), fun h ↦ hgne.2.1 (congrArg g h),
      fun h ↦ hgne.2.2.1 (congrArg g h), fun h ↦ hgne.2.2.2.1 (congrArg g h),
      fun h ↦ hgne.2.2.2.2.1 (congrArg g h), fun h ↦ hgne.2.2.2.2.2 (congrArg g h)⟩
  rcases sepRel_trichotomy_of_ne hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
      with h | h | h
  · exact h
  · exact absurd ⟨hgs, hfwd p r q s h⟩ sepRel_disj_12
  · exact absurd ⟨hgs, hfwd p q s r h⟩ sepRel_disj_34

private def mkPerm4 (f g : Fin 4 → Fin 4) (hl : ∀ i : Fin 4, g (f i) = i)
    (hr : ∀ i : Fin 4, f (g i) = i) : Equiv.Perm (Fin 4) :=
  ⟨f, g, fun i ↦ by fin_cases i <;> exact hl _, fun i ↦ by fin_cases i <;> exact hr _⟩

private def perm4_1203 : Equiv.Perm (Fin 4) :=
  mkPerm4 ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)
private def perm4_2130 : Equiv.Perm (Fin 4) :=
  mkPerm4 ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)
private def perm4_2310 : Equiv.Perm (Fin 4) :=
  mkPerm4 ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide)
private def perm4_3102 : Equiv.Perm (Fin 4) :=
  mkPerm4 ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)
private def perm4_3201 : Equiv.Perm (Fin 4) :=
  mkPerm4 ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)
private def perm4_2301 : Equiv.Perm (Fin 4) :=
  mkPerm4 ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)
private def perm4_1032 : Equiv.Perm (Fin 4) :=
  mkPerm4 ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)

private noncomputable def gap3 (a b c q : ℚ) : Fin 4 :=
  if q < a then 0 else if q < b then 1 else if q < c then 2 else 3

private lemma gap3_neg {a b c q : ℚ} (hab : a < b) (hbc : b < c)
    (hqa : q ≠ a) (hqb : q ≠ b) (hqc : q ≠ c) :
    (gap3 (-c) (-b) (-a) (-q) : ℕ) = 3 - (gap3 a b c q : ℕ) := by
  dsimp [gap3]; split_ifs <;> first
    | omega | linarith [hab, hbc]
    | exact absurd (by linarith [hab, hbc]) hqa
    | exact absurd (by linarith [hab, hbc]) hqb
    | exact absurd (by linarith [hab, hbc]) hqc

private def ref5Nat (v : Fin 4) (d : Bool) : Fin 5 → ℕ
  | 0 => 10 * v.1 + 5
  | 1 => 10 * v.1 + if d then 6 else 4
  | 2 => 20
  | 3 => 10
  | 4 => 30

private lemma pigeonhole_four_of_swap01 {H : Subgroup (Equiv.Perm (Fin 4))}
    {z : Fin 5 → ℚ} (hz : Function.Injective z) (hz32 : z 3 < z 2) (hz24 : z 2 < z 4)
    (hv : gap3 (z 3) (z 2) (z 4) (z 0) = gap3 (z 3) (z 2) (z 4) (z 1))
    (h0 : rankPerm (z ∘ (0 : Fin 5).succAbove) (hz.comp (0 : Fin 5).succAbove_right_injective)
      ∈ H)
    (h2 : rankPerm (z ∘ (2 : Fin 5).succAbove) (hz.comp (2 : Fin 5).succAbove_right_injective)
      ∈ H)
    (h3 : rankPerm (z ∘ (3 : Fin 5).succAbove) (hz.comp (3 : Fin 5).succAbove_right_injective)
      ∈ H)
    (h4 : rankPerm (z ∘ (4 : Fin 5).succAbove) (hz.comp (4 : Fin 5).succAbove_right_injective)
      ∈ H) :
    (Equiv.swap (0 : Fin 4) 1 ∈ H ∧ Equiv.swap (1 : Fin 4) 2 ∈ H ∧
        Equiv.swap (2 : Fin 4) 3 ∈ H) ∨
      (Equiv.swap (1 : Fin 4) 2 ∈ H ∧ Equiv.swap (2 : Fin 4) 3 ∈ H) ∨
      (Equiv.swap (0 : Fin 4) 2 ∈ H ∧ (Fin.revPerm : Equiv.Perm (Fin 4)) ∈ H) := by
  let v := gap3 (z 3) (z 2) (z 4) (z 0)
  let d := decide (z 0 < z 1)
  have hgap_ne : ∀ (m : Fin 2) (k : Fin 3), z (m.castAdd 3) ≠ z (k.natAdd 2) := fun m k heq ↦ by
    have hidx := hz heq; fin_cases m <;> fin_cases k <;> simp at hidx
  have hgap_lt : ∀ m : Fin 2, gap3 (z 3) (z 2) (z 4) (z (m.castAdd 3)) = v →
      (v = 0 → z (m.castAdd 3) < z 3) ∧
      (v = 1 → z 3 < z (m.castAdd 3) ∧ z (m.castAdd 3) < z 2) ∧
      (v = 2 → z 2 < z (m.castAdd 3) ∧ z (m.castAdd 3) < z 4) ∧
      (v = 3 → z 4 < z (m.castAdd 3)) := fun m hm ↦ by
    have hn3 : z (m.castAdd 3) ≠ z 3 := hgap_ne m 1
    have hn2 : z (m.castAdd 3) ≠ z 2 := hgap_ne m 0
    have hn4 : z (m.castAdd 3) ≠ z 4 := hgap_ne m 2
    dsimp [gap3] at hm
    split_ifs at hm with hlt3 hlt2 hlt4
    · exact ⟨fun _ ↦ hlt3, fun h ↦ by simp [← hm] at h,
        fun h ↦ by simp [← hm] at h, fun h ↦ by simp [← hm] at h⟩
    · exact ⟨fun h ↦ by simp [← hm] at h,
        fun _ ↦ ⟨lt_of_le_of_ne (not_lt.mp hlt3) hn3.symm, hlt2⟩,
        fun h ↦ by simp [← hm] at h, fun h ↦ by simp [← hm] at h⟩
    · exact ⟨fun h ↦ by simp [← hm] at h, fun h ↦ by simp [← hm] at h,
        fun _ ↦ ⟨lt_of_le_of_ne (not_lt.mp hlt2) hn2.symm, hlt4⟩,
        fun h ↦ by simp [← hm] at h⟩
    · exact ⟨fun h ↦ by simp [← hm] at h, fun h ↦ by simp [← hm] at h,
        fun h ↦ by simp [← hm] at h,
        fun _ ↦ lt_of_le_of_ne (not_lt.mp hlt4) hn4.symm⟩
  have hgap0 : (v = 0 → z 0 < z 3) ∧ (v = 1 → z 3 < z 0 ∧ z 0 < z 2) ∧
      (v = 2 → z 2 < z 0 ∧ z 0 < z 4) ∧ (v = 3 → z 4 < z 0) := hgap_lt 0 rfl
  have hgap1 : (v = 0 → z 1 < z 3) ∧ (v = 1 → z 3 < z 1 ∧ z 1 < z 2) ∧
      (v = 2 → z 2 < z 1 ∧ z 1 < z 4) ∧ (v = 3 → z 4 < z 1) := hgap_lt 1 hv.symm
  have hd_iff : z 0 < z 1 ↔ (if d then (6 : ℕ) else 4) > 5 := by
    dsimp [d]; by_cases h01 : z 0 < z 1 <;> simp [h01]
  have hd_gt : z 1 < z 0 ↔ (if d then (6 : ℕ) else 4) < 5 := by
    have h01ne : z 0 ≠ z 1 := fun h ↦ by have := hz h; simp at this
    dsimp [d]; by_cases h01 : z 0 < z 1
    · simp [h01, h01.asymm]
    · simp [h01, lt_of_le_of_ne (not_lt.mp h01) h01ne.symm]
  have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
    have hvlt : v.1 < 4 := v.2
    rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3) with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have hord : ∀ i j : Fin 5, z i < z j ↔ ref5Nat v d i < ref5Nat v d j := by
    have hmem5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := fun x ↦ by
      fin_cases x <;> simp
    have hd_bnd : (4 ≤ if d then 6 else 4) ∧ (if d then 6 else 4) ≤ 6 := by
      by_cases hd0 : d = true <;> simp [hd0]
    intro i j
    rcases hmem5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases hmem5 j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      | (simp only [ref5Nat, Nat.add_lt_add_iff_left]; simpa using hd_iff)
      | (simp only [ref5Nat, Nat.add_lt_add_iff_left]; simpa using hd_gt)
      | (rcases hv_cases with hv0 | hv0 | hv0 | hv0 <;> simp only [ref5Nat, hv0] <;>
          first
          | exact iff_of_true (by linarith [hz32, hz24]) (by omega)
          | exact iff_of_false (by linarith [hz32, hz24]) (by omega)
          | (have p0 := hgap0.1 hv0; have p1 := hgap1.1 hv0;
              first
              | exact iff_of_true (by linarith [hz32, hz24, p0, p1]) (by omega)
              | exact iff_of_false (by linarith [hz32, hz24, p0, p1]) (by omega))
          | (have p0 := hgap0.2.1 hv0; have p1 := hgap1.2.1 hv0;
              first
              | exact iff_of_true (by linarith [hz32, hz24, p0.1, p0.2, p1.1, p1.2]) (by omega)
              | exact iff_of_false (by linarith [hz32, hz24, p0.1, p0.2, p1.1, p1.2]) (by omega))
          | (have p0 := hgap0.2.2.1 hv0; have p1 := hgap1.2.2.1 hv0;
              first
              | exact iff_of_true (by linarith [hz32, hz24, p0.1, p0.2, p1.1, p1.2]) (by omega)
              | exact iff_of_false (by linarith [hz32, hz24, p0.1, p0.2, p1.1, p1.2]) (by omega))
          | (have p0 := hgap0.2.2.2 hv0; have p1 := hgap1.2.2.2 hv0;
              first
              | exact iff_of_true (by linarith [hz32, hz24, p0, p1]) (by omega)
              | exact iff_of_false (by linarith [hz32, hz24, p0, p1]) (by omega)))
  let s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let s23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let sw02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let rev4 : Equiv.Perm (Fin 4) := Fin.revPerm
  let rot4 : Equiv.Perm (Fin 4) := finRotate 4
  have mk_p : ∀ (v₀ : Fin 4) (d₀ : Bool) (u : Fin 5) (π : Equiv.Perm (Fin 4)),
      v = v₀ → d = d₀ →
      (∀ i j : Fin 4, π i < π j ↔
        ref5Nat v₀ d₀ (u.succAbove i) < ref5Nat v₀ d₀ (u.succAbove j)) →
      rankPerm (z ∘ u.succAbove) (hz.comp u.succAbove_right_injective) = π := by
    intro v₀ d₀ u π hv₀ hd₀ hchk
    refine rankPerm_eq_of_lt_iff_lt (hz.comp u.succAbove_right_injective) fun i j ↦ ?_
    exact (hchk i j).trans
      (by rw [← hv₀, ← hd₀]; exact (hord (u.succAbove i) (u.succAbove j)).symm)
  rcases hv_cases with hv0 | hv0 | hv0 | hv0 <;> by_cases hd0 : d = true
  · have hp0 : _ = s12 := mk_p 0 true 0 s12 hv0 hd0 (by decide)
    have hp4 : _ = s23 := mk_p 0 true 4 s23 hv0 hd0 (by decide)
    exact Or.inr (Or.inl ⟨by change s12 ∈ H; rw [← hp0]; exact h0,
      by change s23 ∈ H; rw [← hp4]; exact h4⟩)
  · have hd0' : d = false := Bool.eq_false_iff.mpr hd0
    have hp0 : _ = s12 := mk_p 0 false 0 s12 hv0 hd0' (by decide)
    have hp2 : _ = s01 := mk_p 0 false 2 s01 hv0 hd0' (by decide)
    have hp4 : _ = perm4_1032 := mk_p 0 false 4 perm4_1032 hv0 hd0' (by decide)
    have hs01 : s01 ∈ H := by rw [← hp2]; exact h2
    have hm : s01 * perm4_1032 = s23 := by ext i; fin_cases i <;> rfl
    exact Or.inl ⟨hs01, by change s12 ∈ H; rw [← hp0]; exact h0,
      by change s23 ∈ H; rw [← hm]; exact H.mul_mem hs01 (by rw [← hp4]; exact h4)⟩
  · have hp0 : _ = perm4_1203 := mk_p 1 true 0 perm4_1203 hv0 hd0 (by decide)
    have hp4 : _ = rot4 := mk_p 1 true 4 rot4 hv0 hd0 (by decide)
    have hp0H : perm4_1203 ∈ H := by rw [← hp0]; exact h0
    have hp4H : rot4 ∈ H := by rw [← hp4]; exact h4
    have hm1 : rot4 * perm4_1203 * rot4 * rot4 = s01 := by ext i; fin_cases i <;> rfl
    have hm2 : rot4 * rot4 * perm4_1203 * rot4 = s12 := by ext i; fin_cases i <;> rfl
    have hm3 : perm4_1203⁻¹ * rot4 = s23 := by ext i; fin_cases i <;> rfl
    exact Or.inl ⟨(by
        change s01 ∈ H; rw [← hm1]
        exact H.mul_mem (H.mul_mem (H.mul_mem hp4H hp0H) hp4H) hp4H),
      (by
        change s12 ∈ H; rw [← hm2]
        exact H.mul_mem (H.mul_mem (H.mul_mem hp4H hp4H) hp0H) hp4H),
      (by change s23 ∈ H; rw [← hm3]; exact H.mul_mem (H.inv_mem hp0H) hp4H)⟩
  · have hd0' : d = false := Bool.eq_false_iff.mpr hd0
    have hp0 : _ = perm4_1203 := mk_p 1 false 0 perm4_1203 hv0 hd0' (by decide)
    have hp2 : _ = sw02 := mk_p 1 false 2 sw02 hv0 hd0' (by decide)
    have hp3 : _ = s01 := mk_p 1 false 3 s01 hv0 hd0' (by decide)
    have hp4 : _ = perm4_2130 := mk_p 1 false 4 perm4_2130 hv0 hd0' (by decide)
    have hp0H : perm4_1203 ∈ H := by rw [← hp0]; exact h0
    have hp2H : sw02 ∈ H := by rw [← hp2]; exact h2
    have hm1 : perm4_1203 * sw02 = s12 := by ext i; fin_cases i <;> rfl
    have hm2 : sw02 * perm4_2130 = s23 := by ext i; fin_cases i <;> rfl
    exact Or.inl ⟨by change s01 ∈ H; rw [← hp3]; exact h3,
      by change s12 ∈ H; rw [← hm1]; exact H.mul_mem hp0H hp2H,
      by change s23 ∈ H; rw [← hm2]; exact H.mul_mem hp2H (by rw [← hp4]; exact h4)⟩
  · have hp0 : _ = sw02 := mk_p 2 true 0 sw02 hv0 hd0 (by decide)
    have hp2 : _ = perm4_1203 := mk_p 2 true 2 perm4_1203 hv0 hd0 (by decide)
    have hp4 : _ = perm4_2310 := mk_p 2 true 4 perm4_2310 hv0 hd0 (by decide)
    have hp0H : sw02 ∈ H := by rw [← hp0]; exact h0
    have hp2H : perm4_1203 ∈ H := by rw [← hp2]; exact h2
    have hp4H : perm4_2310 ∈ H := by rw [← hp4]; exact h4
    have hm1 : sw02 * perm4_1203 = s01 := by ext i; fin_cases i <;> rfl
    have hm2 : sw02 * perm4_1203⁻¹ = s12 := by ext i; fin_cases i <;> rfl
    have hm3 : perm4_1203 * perm4_2310⁻¹ * perm4_1203 = s23 := by ext i; fin_cases i <;> rfl
    exact Or.inl ⟨by change s01 ∈ H; rw [← hm1]; exact H.mul_mem hp0H hp2H,
      by change s12 ∈ H; rw [← hm2]; exact H.mul_mem hp0H (H.inv_mem hp2H),
      by change s23 ∈ H; rw [← hm3]; exact H.mul_mem (H.mul_mem hp2H (H.inv_mem hp4H)) hp2H⟩
  · have hd0' : d = false := Bool.eq_false_iff.mpr hd0
    have hp0 : _ = sw02 := mk_p 2 false 0 sw02 hv0 hd0' (by decide)
    have hp4 : _ = rev4 := mk_p 2 false 4 rev4 hv0 hd0' (by decide)
    exact Or.inr (Or.inr ⟨by change sw02 ∈ H; rw [← hp0]; exact h0,
      by change rev4 ∈ H; rw [← hp4]; exact h4⟩)
  · have hp0 : _ = perm4_3102 := mk_p 3 true 0 perm4_3102 hv0 hd0 (by decide)
    have hp2 : _ = perm4_2301 := mk_p 3 true 2 perm4_2301 hv0 hd0 (by decide)
    have hp4 : _ = perm4_2310 := mk_p 3 true 4 perm4_2310 hv0 hd0 (by decide)
    have hp0H : perm4_3102 ∈ H := by rw [← hp0]; exact h0
    have hp2H : perm4_2301 ∈ H := by rw [← hp2]; exact h2
    have hp4H : perm4_2310 ∈ H := by rw [← hp4]; exact h4
    have hm1 : perm4_2301 * perm4_2310⁻¹ = s01 := by ext i; fin_cases i <;> rfl
    have hm2 : perm4_3102 * perm4_2310 = s12 := by ext i; fin_cases i <;> rfl
    have hm3 : perm4_2301 * perm4_2310 = s23 := by ext i; fin_cases i <;> rfl
    exact Or.inl ⟨by change s01 ∈ H; rw [← hm1]; exact H.mul_mem hp2H (H.inv_mem hp4H),
      by change s12 ∈ H; rw [← hm2]; exact H.mul_mem hp0H hp4H,
      by change s23 ∈ H; rw [← hm3]; exact H.mul_mem hp2H hp4H⟩
  · have hd0' : d = false := Bool.eq_false_iff.mpr hd0
    have hp0 : _ = perm4_3102 := mk_p 3 false 0 perm4_3102 hv0 hd0' (by decide)
    have hp2 : _ = perm4_3201 := mk_p 3 false 2 perm4_3201 hv0 hd0' (by decide)
    have hp4 : _ = rev4 := mk_p 3 false 4 rev4 hv0 hd0' (by decide)
    have hp0H : perm4_3102 ∈ H := by rw [← hp0]; exact h0
    have hp2H : perm4_3201 ∈ H := by rw [← hp2]; exact h2
    have hp4H : rev4 ∈ H := by rw [← hp4]; exact h4
    have hm1 : perm4_3201 * rev4 = s01 := by ext i; fin_cases i <;> rfl
    have hm2 : perm4_3102 * perm4_3201⁻¹ = s12 := by ext i; fin_cases i <;> rfl
    have hm3 : perm4_3201⁻¹ * rev4 = s23 := by ext i; fin_cases i <;> rfl
    exact Or.inl ⟨by change s01 ∈ H; rw [← hm1]; exact H.mul_mem hp2H hp4H,
      by change s12 ∈ H; rw [← hm2]; exact H.mul_mem hp0H (H.inv_mem hp2H),
      by change s23 ∈ H; rw [← hm3]; exact H.mul_mem (H.inv_mem hp2H) hp4H⟩

private lemma rankPerm_neg_rev_succAbove_mem {G : Subgroup (Equiv.Perm ℚ)}
    (hO : autOrder ℚ ≤ G) {n : ℕ} {a : Fin (n + 2) → ℚ} (ha : StrictMono a)
    {g : Equiv.Perm ℚ} (hg : g ∈ G) {z : Fin (n + 2) → ℚ} (hz : Function.Injective z)
    (hz_def : ∀ m : Fin (n + 2), z m = -g (a (Fin.revPerm m))) (u : Fin (n + 2)) :
    rankPerm (z ∘ u.succAbove) (hz.comp u.succAbove_right_injective) ∈
      (patternSubgroup G (n + 1)).map
        (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin (n + 1)))).toMonoidHom := by
  have hcomp : z ∘ u.succAbove =
      fun m ↦ -(g ∘ a ∘ (Fin.revPerm u).succAbove) (Fin.revPerm m) := by
    ext m; dsimp; rw [hz_def, Fin.revPerm_apply, Fin.rev_succAbove]; rfl
  have hf' : Function.Injective
      (fun m ↦ -(g ∘ a ∘ (Fin.revPerm u).succAbove) (Fin.revPerm m)) := by
    simpa only [← hcomp] using hz.comp u.succAbove_right_injective
  have h1 := rankPerm_neg_rev
    (g.injective.comp (ha.injective.comp (Fin.revPerm u).succAbove_right_injective)) hf'
  have hrm : rankPerm (z ∘ u.succAbove) (hz.comp u.succAbove_right_injective) =
      Fin.revPerm * rankPerm (g ∘ a ∘ (Fin.revPerm u).succAbove)
        (g.injective.comp (ha.injective.comp (Fin.revPerm u).succAbove_right_injective)) *
      Fin.revPerm :=
    (rankPerm_eq_of_lt_iff_lt (hz.comp u.succAbove_right_injective) fun p q ↦ by
      simp only [hcomp, rankPerm_lt_iff_lt]).trans h1
  have hr2 : (Fin.revPerm : Equiv.Perm (Fin (n + 1))) * Fin.revPerm = 1 := by ext m; simp
  have hinv : (Fin.revPerm : Equiv.Perm (Fin (n + 1)))⁻¹ = Fin.revPerm :=
    inv_eq_iff_mul_eq_one.mpr hr2
  rw [hrm]
  refine ⟨_, rankPerm_mem_patternSubgroup hO
    (ha.comp (Fin.revPerm u).strictMono_succAbove) hg, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hinv, mul_assoc]

private lemma mem_of_mem_conj_revPerm {m : ℕ} {H : Subgroup (Equiv.Perm (Fin m))}
    {x y : Equiv.Perm (Fin m)}
    (hx : x ∈ H.map (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin m))).toMonoidHom)
    (hxy : (Fin.revPerm : Equiv.Perm (Fin m)) * x * Fin.revPerm = y) : y ∈ H := by
  rcases hx with ⟨z, hzH, rfl⟩
  have hr2 : (Fin.revPerm : Equiv.Perm (Fin m)) * Fin.revPerm = 1 := by ext i; simp
  have hinv : (Fin.revPerm : Equiv.Perm (Fin m))⁻¹ = Fin.revPerm :=
    inv_eq_iff_mul_eq_one.mpr hr2
  rw [← hxy]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hinv, mul_assoc]
  rw [hr2, mul_one, ← mul_assoc, hr2, one_mul]
  exact hzH

/-- If `autOrder ℚ ≤ G` and `¬ G ≤ autS ℚ`, then `patternSubgroup G 4 = ⊤`. -/
theorem patternSubgroup_four_eq_top_of_not_le_autS {G : Subgroup (Equiv.Perm ℚ)}
    (hO : autOrder ℚ ≤ G) (hnS : ¬ G ≤ autS ℚ) :
    patternSubgroup G 4 = ⊤ := by
  have hnB : ¬ G ≤ autB ℚ := fun h ↦ hnS (h.trans autB_rat_le_autS)
  have hnC : ¬ G ≤ autC ℚ := fun h ↦ hnS (h.trans autC_rat_le_autS)
  have h3 : patternSubgroup G 3 = ⊤ := patternSubgroup_three_eq_top hO hnB hnC
  let H := patternSubgroup G 4
  let s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let s23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let sw02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let sw13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let rev4 : Equiv.Perm (Fin 4) := Fin.revPerm
  let rot4 : Equiv.Perm (Fin 4) := finRotate 4
  have h1 : (s01 ∈ H ∧ s12 ∈ H ∧ s23 ∈ H) ∨ (s12 ∈ H ∧ s23 ∈ H) ∨
      (sw02 ∈ H ∧ rev4 ∈ H) := by
    have hsw : Equiv.swap (0 : Fin 3) 1 ∈ patternSubgroup G 3 := h3 ▸ Subgroup.mem_top _
    obtain ⟨g₁, hg₁, hord₁⟩ := (mem_patternSubgroup_iff.mp hsw) ![0, 1, 2]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    let f₁ : Fin 5 → Fin 4 := fun i ↦ gap3 (g₁ 1) (g₁ 0) (g₁ 2) (g₁ (-5 + (i : ℚ)))
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f₁ (by simp)
    wlog hij_lt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
    let x₁ : ℚ := -5 + (i : ℚ)
    let y₁ : ℚ := -5 + (j : ℚ)
    have hxy₁ : x₁ < y₁ := by dsimp [x₁, y₁]; linarith [Nat.cast_lt (α := ℚ).mpr hij_lt]
    have hy0₁ : y₁ < 0 := by have hj5 : (j : ℚ) < 5 := Nat.cast_lt.mpr j.2; dsimp [y₁]; linarith
    let a₁ : Fin 5 → ℚ := ![x₁, y₁, 0, 1, 2]
    have ha₁ : StrictMono a₁ := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> simp_all [a₁] <;> linarith
    let z₁ : Fin 5 → ℚ := g₁ ∘ a₁
    have hz₁ : Function.Injective z₁ := g₁.injective.comp ha₁.injective
    have hz32 : z₁ 3 < z₁ 2 := (hord₁ 1 0).mp (by decide)
    have hz24 : z₁ 2 < z₁ 4 := (hord₁ 0 2).mp (by decide)
    have hm : ∀ u : Fin 5,
        rankPerm (z₁ ∘ u.succAbove) (hz₁.comp u.succAbove_right_injective) ∈ H := fun u ↦ by
      change rankPerm (g₁ ∘ (a₁ ∘ u.succAbove)) _ ∈ H
      exact rankPerm_mem_patternSubgroup hO (ha₁.comp u.strictMono_succAbove) hg₁
    exact pigeonhole_four_of_swap01 hz₁ hz32 hz24 heq (hm 0) (hm 2) (hm 3) (hm 4)
  have h2 : (s01 ∈ H ∧ s12 ∈ H ∧ s23 ∈ H) ∨ (s12 ∈ H ∧ s01 ∈ H) ∨
      (sw13 ∈ H ∧ rev4 ∈ H) := by
    have hsw : Equiv.swap (1 : Fin 3) 2 ∈ patternSubgroup G 3 := h3 ▸ Subgroup.mem_top _
    obtain ⟨g₂, hg₂, hord₂⟩ := (mem_patternSubgroup_iff.mp hsw) ![0, 1, 2]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    let f₂ : Fin 5 → Fin 4 := fun i ↦ gap3 (g₂ 0) (g₂ 2) (g₂ 1) (g₂ (3 + (i : ℚ)))
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f₂ (by simp)
    wlog hij_lt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
    let x₂ : ℚ := 3 + (i : ℚ)
    let y₂ : ℚ := 3 + (j : ℚ)
    have hxy₂ : x₂ < y₂ := by dsimp [x₂, y₂]; linarith [Nat.cast_lt (α := ℚ).mpr hij_lt]
    have h2x₂ : 2 < x₂ := by
      have hi0 : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i.1; dsimp [x₂]; linarith
    let a₂ : Fin 5 → ℚ := ![0, 1, 2, x₂, y₂]
    have ha₂ : StrictMono a₂ := fun p q hpq ↦ by
      fin_cases p <;> fin_cases q <;> simp_all [a₂] <;> linarith
    let z₂ : Fin 5 → ℚ := fun m ↦ -g₂ (a₂ (Fin.revPerm m))
    have hz₂ : Function.Injective z₂ :=
      neg_injective.comp (g₂.injective.comp (ha₂.injective.comp Fin.revPerm.injective))
    have hg02 : g₂ 0 < g₂ 2 := (hord₂ 0 2).mp (by decide)
    have hg21 : g₂ 2 < g₂ 1 := (hord₂ 2 1).mp (by decide)
    have hz32 : z₂ 3 < z₂ 2 := by change -g₂ 1 < -g₂ 2; exact neg_lt_neg hg21
    have hz24 : z₂ 2 < z₂ 4 := by change -g₂ 2 < -g₂ 0; exact neg_lt_neg hg02
    have hv₂ : gap3 (z₂ 3) (z₂ 2) (z₂ 4) (z₂ 0) = gap3 (z₂ 3) (z₂ 2) (z₂ 4) (z₂ 1) := by
      have hne_fn : ∀ q : ℚ, q = x₂ ∨ q = y₂ →
          g₂ q ≠ g₂ 0 ∧ g₂ q ≠ g₂ 2 ∧ g₂ q ≠ g₂ 1 := fun q hq ↦ by
        rcases hq with rfl | rfl <;>
          exact ⟨g₂.injective.ne (by linarith), g₂.injective.ne (by linarith),
            g₂.injective.ne (by linarith)⟩
      have hxne := hne_fn x₂ (Or.inl rfl)
      have hyne := hne_fn y₂ (Or.inr rfl)
      change gap3 (-g₂ 1) (-g₂ 2) (-g₂ 0) (-g₂ y₂) = gap3 (-g₂ 1) (-g₂ 2) (-g₂ 0) (-g₂ x₂)
      ext1
      rw [gap3_neg hg02 hg21 hyne.1 hyne.2.1 hyne.2.2,
        gap3_neg hg02 hg21 hxne.1 hxne.2.1 hxne.2.2]
      have heq_val : (f₂ j : ℕ) = (f₂ i : ℕ) := (congrArg Fin.val heq).symm
      dsimp [f₂] at heq_val
      change (gap3 (g₂ 0) (g₂ 2) (g₂ 1) (g₂ y₂) : ℕ) =
        (gap3 (g₂ 0) (g₂ 2) (g₂ 1) (g₂ x₂) : ℕ) at heq_val
      omega
    have hH'_mem : ∀ u : Fin 5,
        rankPerm (z₂ ∘ u.succAbove) (hz₂.comp u.succAbove_right_injective) ∈
          H.map (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin 4))).toMonoidHom :=
      rankPerm_neg_rev_succAbove_mem hO ha₂ hg₂ hz₂ fun _ ↦ rfl
    rcases pigeonhole_four_of_swap01 hz₂ hz32 hz24 hv₂
        (hH'_mem 0) (hH'_mem 2) (hH'_mem 3) (hH'_mem 4) with
      ⟨a, b, c⟩ | ⟨b, c⟩ | ⟨a, b⟩
    · exact Or.inl ⟨mem_of_mem_conj_revPerm c (by ext k; fin_cases k <;> rfl),
        mem_of_mem_conj_revPerm b (by ext k; fin_cases k <;> rfl),
        mem_of_mem_conj_revPerm a (by ext k; fin_cases k <;> rfl)⟩
    · exact Or.inr (Or.inl ⟨mem_of_mem_conj_revPerm b (by ext k; fin_cases k <;> rfl),
        mem_of_mem_conj_revPerm c (by ext k; fin_cases k <;> rfl)⟩)
    · exact Or.inr (Or.inr ⟨mem_of_mem_conj_revPerm a (by ext k; fin_cases k <;> rfl),
        mem_of_mem_conj_revPerm b (by ext k; fin_cases k <;> rfl)⟩)
  have eq_top_of_swaps : s01 ∈ H → s12 ∈ H → s23 ∈ H → H = ⊤ := fun a b c ↦
    eq_top_of_adj_swaps fun i ↦ by fin_cases i <;> assumption
  rcases h1 with ⟨a, b, c⟩ | ⟨b, c⟩ | ⟨hsw02, hrev⟩
  · exact eq_top_of_swaps a b c
  · rcases h2 with ⟨a, _, _⟩ | ⟨_, a⟩ | ⟨_, hrev⟩
    · exact eq_top_of_swaps a b c
    · exact eq_top_of_swaps a b c
    · have ha : rev4 * s23 * rev4 = s01 := by ext i; fin_cases i <;> rfl
      exact eq_top_of_swaps (ha ▸ H.mul_mem (H.mul_mem hrev c) hrev) b c
  · rcases h2 with ⟨a, b, c⟩ | ⟨b, a⟩ | ⟨hsw13, _⟩
    · exact eq_top_of_swaps a b c
    · have hc : rev4 * s01 * rev4 = s23 := by ext i; fin_cases i <;> rfl
      exact eq_top_of_swaps a b (hc ▸ H.mul_mem (H.mul_mem hrev a) hrev)
    · have hrot : rot4 ∈ H := by
        have hm : (sw02 * rev4)⁻¹ = rot4 := by ext i; fin_cases i <;> rfl
        exact hm ▸ H.inv_mem (H.mul_mem hsw02 hrev)
      have eq_top_of_s12 : s12 ∈ H → H = ⊤ := fun hs12 ↦ by
        have hs23 : rot4 * s12 * rot4⁻¹ = s23 := by ext i; fin_cases i <;> rfl
        have hs01 : rot4⁻¹ * s12 * rot4 = s01 := by ext i; fin_cases i <;> rfl
        exact eq_top_of_swaps (hs01 ▸ H.mul_mem (H.mul_mem (H.inv_mem hrot) hs12) hrot) hs12
          (hs23 ▸ H.mul_mem (H.mul_mem hrot hs12) (H.inv_mem hrot))
      have eq_top_of_s23 : s23 ∈ H → H = ⊤ := fun hs23 ↦ by
        have hs12 : rot4⁻¹ * s23 * rot4 = s12 := by ext i; fin_cases i <;> rfl
        exact eq_top_of_s12 (hs12 ▸ H.mul_mem (H.mul_mem (H.inv_mem hrot) hs23) hrot)
      have hexS : ∃ g ∈ G, g ∉ autS ℚ := by by_contra hnone; push Not at hnone; exact hnS hnone
      obtain ⟨g₃, hg₃, hg₃S⟩ := hexS
      obtain ⟨a, b, c, d, hab, hbc, hcd, hns⟩ := exists_not_sepRel_of_notMem_autS hg₃S
      let a₃ : Fin 4 → ℚ := ![a, b, c, d]
      have ha₃ : StrictMono a₃ := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [a₃, hab.trans hbc, hbc.trans hcd]; linarith
      let π₀ := rankPerm (g₃ ∘ a₃) (g₃.injective.comp ha₃.injective)
      have hπ₀H : π₀ ∈ H := rankPerm_mem_patternSubgroup hO ha₃ hg₃
      have hnπ₀ : ¬ sepRel (π₀ 0) (π₀ 1) (π₀ 2) (π₀ 3) := fun hs ↦ by
        apply hns
        have hlt : ∀ i j : Fin 4, π₀ i < π₀ j ↔ g₃ (a₃ i) < g₃ (a₃ j) :=
          fun i j ↦ rankPerm_lt_iff_lt (g₃.injective.comp ha₃.injective) i j
        simp only [sepRel_iff, betweenRel_iff, hlt] at hs
        simpa [a₃, sepRel_iff, betweenRel_iff] using hs
      have hsep4 : sepRel (0 : Fin 4) 1 2 3 ∧ sepRel (1 : Fin 4) 2 3 0 ∧
          sepRel (2 : Fin 4) 3 0 1 ∧ sepRel (3 : Fin 4) 0 1 2 ∧
          sepRel (0 : Fin 4) 3 2 1 ∧ sepRel (1 : Fin 4) 0 3 2 ∧
          sepRel (2 : Fin 4) 1 0 3 ∧ sepRel (3 : Fin 4) 2 1 0 := by
        simp [sepRel_iff, betweenRel_iff]
      have hshift : ∃ σ ∈ H, σ 0 = 0 ∧ σ ≠ 1 ∧ σ ≠ sw13 := by
        match h0 : (π₀ 0).1 with
        | 0 =>
          refine ⟨π₀, hπ₀H, Fin.ext h0, fun h ↦ hnπ₀ ?_, fun h ↦ hnπ₀ ?_⟩
          · rw [h]; exact hsep4.1
          · rw [h]; exact hsep4.2.2.2.2.1
        | 1 =>
          have h0' : π₀ 0 = 1 := Fin.ext h0
          refine ⟨rot4⁻¹ * π₀, H.mul_mem (H.inv_mem hrot) hπ₀H, by simp [h0']; rfl,
            fun h ↦ hnπ₀ ?_, fun h ↦ hnπ₀ ?_⟩
          · have hπ : π₀ = rot4 := by rw [← mul_inv_cancel_left rot4 π₀, h, mul_one]
            rw [hπ]; exact hsep4.2.1
          · have hπ : π₀ = rot4 * sw13 := by rw [← mul_inv_cancel_left rot4 π₀, h]
            rw [hπ]; exact hsep4.2.2.2.2.2.1
        | 2 =>
          have h0' : π₀ 0 = 2 := Fin.ext h0
          have hr4 : (rot4 * rot4) * (rot4 * rot4) = 1 := by ext i; fin_cases i <;> rfl
          refine ⟨rot4 * rot4 * π₀, H.mul_mem (H.mul_mem hrot hrot) hπ₀H,
            by simp [h0']; rfl, fun h ↦ hnπ₀ ?_, fun h ↦ hnπ₀ ?_⟩
          · have hπ : π₀ = rot4 * rot4 := by
              calc π₀ = (rot4 * rot4) * (rot4 * rot4 * π₀) := by rw [← mul_assoc, hr4, one_mul]
                _ = rot4 * rot4 := by rw [h, mul_one]
            rw [hπ]; exact hsep4.2.2.1
          · have hπ : π₀ = rot4 * rot4 * sw13 := by
              calc π₀ = (rot4 * rot4) * (rot4 * rot4 * π₀) := by rw [← mul_assoc, hr4, one_mul]
                _ = rot4 * rot4 * sw13 := by rw [h, mul_assoc]
            rw [hπ]; exact hsep4.2.2.2.2.2.2.1
        | 3 =>
          have h0' : π₀ 0 = 3 := Fin.ext h0
          refine ⟨rot4 * π₀, H.mul_mem hrot hπ₀H, by simp [h0']; rfl,
            fun h ↦ hnπ₀ ?_, fun h ↦ hnπ₀ ?_⟩
          · have hπ : π₀ = rot4⁻¹ := by rw [← inv_mul_cancel_left rot4 π₀, h, mul_one]
            rw [hπ]; exact hsep4.2.2.2.1
          · have hπ : π₀ = rot4⁻¹ * sw13 := by rw [← inv_mul_cancel_left rot4 π₀, h]
            rw [hπ]; exact hsep4.2.2.2.2.2.2.2
        | _ + 4 => omega
      obtain ⟨σ, hσH, hσ0, hnot1, hnot_sw13⟩ := hshift
      match hσ1 : (σ 1).1, hσ2 : (σ 2).1, hσ3 : (σ 3).1 with
      | 1, 2, 3 =>
        exact absurd (by ext i; fin_cases i <;> simp [hσ0, hσ1, hσ2, hσ3]) hnot1
      | 3, 2, 1 =>
        exact absurd (by
          ext i; fin_cases i <;>
            simp [Fin.ext_iff, Equiv.swap_apply_def, hσ0, hσ1, hσ2, hσ3, sw13]) hnot_sw13
      | 2, 1, 3 =>
        have heq : σ = s12 := by
          ext i; fin_cases i <;>
            simp [Fin.ext_iff, Equiv.swap_apply_def, hσ0, hσ1, hσ2, hσ3, s12]
        exact eq_top_of_s12 (heq ▸ hσH)
      | 1, 3, 2 =>
        have heq : σ = s23 := by
          ext i; fin_cases i <;>
            simp [Fin.ext_iff, Equiv.swap_apply_def, hσ0, hσ1, hσ2, hσ3, s23]
        exact eq_top_of_s23 (heq ▸ hσH)
      | 2, 3, 1 =>
        have hm : σ * sw13 = s23 := by
          ext i; fin_cases i <;>
            simp [Fin.ext_iff, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hσ0, hσ1, hσ2, hσ3,
              sw13, s23]
        exact eq_top_of_s23 (hm ▸ H.mul_mem hσH hsw13)
      | 3, 1, 2 =>
        have hm : σ * sw13 = s12 := by
          ext i; fin_cases i <;>
            simp [Fin.ext_iff, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hσ0, hσ1, hσ2, hσ3,
              sw13, s12]
        exact eq_top_of_s12 (hm ▸ H.mul_mem hσH hsw13)
      | 0, _, _ =>
        exact absurd (σ.injective (Fin.ext ((congrArg Fin.val hσ0).trans hσ1.symm))) (by decide)
      | _, 0, _ =>
        exact absurd (σ.injective (Fin.ext ((congrArg Fin.val hσ0).trans hσ2.symm))) (by decide)
      | _, _, 0 =>
        exact absurd (σ.injective (Fin.ext ((congrArg Fin.val hσ0).trans hσ3.symm))) (by decide)
      | 1, 1, _ | 2, 2, _ | 3, 3, _ =>
        exact absurd (σ.injective (Fin.ext (hσ1.trans hσ2.symm))) (by decide)
      | 1, _, 1 | 2, _, 2 | 3, _, 3 =>
        exact absurd (σ.injective (Fin.ext (hσ1.trans hσ3.symm))) (by decide)
      | _, 1, 1 | _, 2, 2 | _, 3, 3 =>
        exact absurd (σ.injective (Fin.ext (hσ2.trans hσ3.symm))) (by decide)
      | _ + 4, _, _ | _, _ + 4, _ | _, _, _ + 4 => omega

end PatternSubgroupFour

end Papers.arxiv_2411_18181
