module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Gong, "Minimizing Monochromatic
   Subgraphs of $K_{n,n}$", arXiv:2410.19076, https://arxiv.org/abs/2410.19076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19076.ColoringProblem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_19076.AreaBounds

/-!
# Exact Asymptotic Values $g^*(7) = \frac{7}{9}$ and $g^*(8) = \frac{13}{18}$

Formalizes the exact evaluations of the asymptotic monochromatic subgraph touch constant $g^*(r)$
for $r = 7$ and $r = 8$ colors under standard Lean axioms, combining explicit coloring-square
constructions for the upper bounds with the structural, upward-closure, and area-bound arguments
for the lower bounds.

## Main declarations

- **Seven colors ($r = 7$)**: `bipartiteAsymptoticMonoTouch_seven_le`, `prop5_claim1`,
  `prop5_claim2`, `le_bipartiteAsymptoticMonoTouch_seven`, and
  `bipartiteAsymptoticMonoTouch_seven`.
- **Eight colors ($r = 8$)**: `bipartiteAsymptoticMonoTouch_eight_le`,
  `le_bipartiteAsymptoticMonoTouch_eight`, and `bipartiteAsymptoticMonoTouch_eight`.

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 5, Proposition 5 (lines 1274–1424): `bipartiteAsymptoticMonoTouch_seven_le`,
  `prop5_claim1` (Claim 1, lines 1365–1401), `prop5_claim2` (Claim 2, lines 1403–1419),
  `le_bipartiteAsymptoticMonoTouch_seven`, and `bipartiteAsymptoticMonoTouch_seven`.
- Section 5, Proposition 6 (lines 1426–1532): `bipartiteAsymptoticMonoTouch_eight_le`,
  `le_bipartiteAsymptoticMonoTouch_eight`, and `bipartiteAsymptoticMonoTouch_eight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19076

/-! ### Private Algebraic, Combinatorial, and Support Helpers -/

private lemma sqrt_lt_of_lt_sq {x y : ℝ} (hy : 0 < y) (h : x < y ^ 2) : Real.sqrt x < y := by
  by_cases hx : 0 ≤ x
  · nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
    exact hy

private lemma exists_ge_of_card_mul_le_sum {r : ℕ} {S : Finset (Fin r)} (hS : S.Nonempty)
    {f : Fin r → ℝ} {c : ℝ} (hsum : (S.card : ℝ) * c ≤ ∑ i ∈ S, f i) :
    ∃ i ∈ S, c ≤ f i := by
  by_contra h
  push Not at h
  have hlt : ∑ i ∈ S, f i < (S.card : ℝ) * c := by
    calc
      ∑ i ∈ S, f i < ∑ _i ∈ S, c := Finset.sum_lt_sum_of_nonempty hS h
      _ = (S.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma sum_colorMarginal_subset_eq {r : ℕ} (a : Finset (Fin r) → ℝ) (S : Finset (Fin r)) :
    ∑ i ∈ S, colorMarginal a i = ∑ R : Finset (Fin r), ((R ∩ S).card : ℝ) * a R := by
  simp_rw [colorMarginal_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : S.filter (fun i : Fin r ↦ i ∈ R) = R ∩ S := by
    ext i
    simp [and_comm]
  rw [hfilt]

private lemma sum_compl_mul_le {r : ℕ} {a b : Finset (Fin r) → ℝ} {k : ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin r, colorMarginal a i + colorMarginal b i ≤ k) (S : Finset (Fin r)) :
    ∑ i ∈ Sᶜ, colorMarginal b i * colorMarginal a i ≤
      ((r - S.card : ℕ) : ℝ) * (k ^ 2 / 4) := by
  calc
    ∑ i ∈ Sᶜ, colorMarginal b i * colorMarginal a i ≤ ∑ _i ∈ Sᶜ, (k ^ 2 / 4) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb := hsol.colorMarginal_nonneg_right i
      have hsq : 0 ≤ (colorMarginal b i - k / 2) ^ 2 := sq_nonneg _
      have hba : colorMarginal b i * colorMarginal a i ≤
          colorMarginal b i * (k - colorMarginal b i) :=
        mul_le_mul_of_nonneg_left (by linarith [hm i]) hb
      linarith
    _ = ((r - S.card : ℕ) : ℝ) * (k ^ 2 / 4) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]

private lemma three_le_sum_colorMarginal_of_card_ge_three {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) (hb3 : ∀ R : Finset (Fin r), 0 < b R → 3 ≤ R.card) :
    3 ≤ ∑ i : Fin r, colorMarginal b i := by
  rw [sum_colorMarginal_eq_sum_card_mul]
  have hbsum : ∑ R : Finset (Fin r), b R = 1 := (isColoringSolution_iff.mp hsol).2.2.2.1
  calc
    (3 : ℝ) = ∑ R : Finset (Fin r), 3 * b R := by rw [← Finset.mul_sum, hbsum, mul_one]
    _ ≤ ∑ R : Finset (Fin r), (R.card : ℝ) * b R := by
      refine Finset.sum_le_sum fun R _ ↦ ?_
      rcases lt_or_eq_of_le ((isColoringSolution_iff.mp hsol).2.1 R).1 with hpos | h0
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb3 R hpos) hpos.le
      · simp [← h0]

private lemma split_pair_and_ge_three {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) (h1 : ∀ R : Finset (Fin r), R.card ≤ 1 → a R = 0) :
    (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ R.card = 2), a R) +
        (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ 3 ≤ R.card), a R) = 1 ∧
      2 * (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ R.card = 2), a R) +
        3 * (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ 3 ≤ R.card), a R) ≤
        ∑ i : Fin r, colorMarginal a i := by
  have ha0 : ∀ R, 0 ≤ a R := fun R ↦ ((isColoringSolution_iff.mp hsol).1 R).1
  have hasum : ∑ R : Finset (Fin r), a R = 1 := (isColoringSolution_iff.mp hsol).2.2.1
  have hsum_eq :
      (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ R.card = 2), a R) +
        (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ 3 ≤ R.card), a R) = 1 := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← hasum]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    by_cases h2 : R.card = 2
    · simp [h2]
    · by_cases h3 : 3 ≤ R.card
      · simp [h2, h3]
      · have hle1 : R.card ≤ 1 := by omega
        simp [h2, h3, h1 R hle1]
  refine ⟨hsum_eq, ?_⟩
  rw [sum_colorMarginal_eq_sum_card_mul, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun R _ ↦ ?_
  by_cases h2 : R.card = 2
  · simp [h2]
  · by_cases h3 : 3 ≤ R.card
    · simp only [h2, ↓reduceIte, h3, zero_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (ha0 R)
    · have hle1 : R.card ≤ 1 := by omega
      simp [h2, h3, h1 R hle1]

private lemma card_inter_sdiff_of_card_two_ne {r : ℕ} {R₁ R₂ : Finset (Fin r)}
    (h1 : R₁.card = 2) (h2 : R₂.card = 2) (hne : R₁ ≠ R₂) (hnd : ¬ Disjoint R₁ R₂) :
    (R₁ ∩ R₂).card = 1 ∧ (R₁ \ R₂).card = 1 ∧ (R₁ ∪ R₂).card = 3 := by
  have hinter_pos : 0 < (R₁ ∩ R₂).card := by
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
  have hinter_lt : (R₁ ∩ R₂).card < 2 := by
    by_contra hge
    have heq : (R₁ ∩ R₂).card = R₁.card :=
      le_antisymm (Finset.card_le_card Finset.inter_subset_left) (by omega)
    have hsub1 : R₁ ⊆ R₂ := by
      have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq.ge
      rw [← this]
      exact Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hsub1 (by omega))
  have hinter : (R₁ ∩ R₂).card = 1 := by omega
  have hsdiff : (R₁ \ R₂).card = 1 := by
    have := Finset.card_inter_add_card_sdiff R₁ R₂
    omega
  have hunion : (R₁ ∪ R₂).card = 3 := by
    have := Finset.card_union_add_card_inter R₁ R₂
    omega
  exact ⟨hinter, hsdiff, hunion⟩

private lemma exists_other_of_card_two {r : ℕ} {R : Finset (Fin r)} {x : Fin r}
    (hcard : R.card = 2) (hx : x ∈ R) : ∃ y : Fin r, y ≠ x ∧ R = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, Finset.pair_comm u x⟩

private lemma exists_perm_four_of_distinct {x y z w : Fin 7}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∃ σ : Equiv.Perm (Fin 7), σ 0 = x ∧ σ 1 = y ∧ σ 2 = z ∧ σ 3 = w := by
  let σ₁ : Equiv.Perm (Fin 7) := Equiv.swap 0 x
  have hσ₁0 : σ₁ 0 = x := Equiv.swap_apply_left 0 x
  let y₁ : Fin 7 := σ₁.symm y
  have hy₁0 : y₁ ≠ 0 := fun h ↦ hxy (by rw [← hσ₁0, ← h, Equiv.apply_symm_apply])
  let σ₂ : Equiv.Perm (Fin 7) := σ₁ * Equiv.swap 1 y₁
  have hσ₂0 : σ₂ 0 = x := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hy₁0.symm, hσ₁0]
  have hσ₂1 : σ₂ 1 = y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  let z₂ : Fin 7 := σ₂.symm z
  have hz₂0 : z₂ ≠ 0 := fun h ↦ hxz (by rw [← hσ₂0, ← h, Equiv.apply_symm_apply])
  have hz₂1 : z₂ ≠ 1 := fun h ↦ hyz (by rw [← hσ₂1, ← h, Equiv.apply_symm_apply])
  let σ₃ : Equiv.Perm (Fin 7) := σ₂ * Equiv.swap 2 z₂
  have hσ₃0 : σ₃ 0 = x := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hz₂0.symm, hσ₂0]
  have hσ₃1 : σ₃ 1 = y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hz₂1.symm, hσ₂1]
  have hσ₃2 : σ₃ 2 = z := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  let w₃ : Fin 7 := σ₃.symm w
  have hw₃0 : w₃ ≠ 0 := fun h ↦ hxw (by rw [← hσ₃0, ← h, Equiv.apply_symm_apply])
  have hw₃1 : w₃ ≠ 1 := fun h ↦ hyw (by rw [← hσ₃1, ← h, Equiv.apply_symm_apply])
  have hw₃2 : w₃ ≠ 2 := fun h ↦ hzw (by rw [← hσ₃2, ← h, Equiv.apply_symm_apply])
  let σ : Equiv.Perm (Fin 7) := σ₃ * Equiv.swap 3 w₃
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hw₃0.symm, hσ₃0]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hw₃1.symm, hσ₃1]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hw₃2.symm, hσ₃2]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

private def listWeight {r : ℕ} (L : List (Finset (Fin r) × ℝ)) (R : Finset (Fin r)) : ℝ :=
  (L.map fun p ↦ if R = p.1 then p.2 else 0).sum

private lemma sum_listWeight {r : ℕ} (L : List (Finset (Fin r) × ℝ)) :
    ∑ R : Finset (Fin r), listWeight L R = (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [listWeight]
  | cons p ps ih =>
    simp only [listWeight, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    simp only [listWeight] at ih
    rw [ih]
    simp

private lemma colorMarginal_listWeight {r : ℕ} (L : List (Finset (Fin r) × ℝ)) (i : Fin r) :
    colorMarginal (listWeight L) i = (L.map fun p ↦ if i ∈ p.1 then p.2 else 0).sum := by
  rw [colorMarginal_eq_sum_ite]
  induction L with
  | nil => simp [listWeight]
  | cons p ps ih =>
    simp only [listWeight, List.map_cons, List.sum_cons]
    have hsplit : ∀ R : Finset (Fin r),
        (if i ∈ R then
          (if R = p.1 then p.2 else 0) + (ps.map fun q ↦ if R = q.1 then q.2 else 0).sum
          else 0) =
        (if R = p.1 then (if i ∈ p.1 then p.2 else 0) else 0) +
          (if i ∈ R then (ps.map fun q ↦ if R = q.1 then q.2 else 0).sum else 0) := by
      intro R
      by_cases hR : R = p.1
      · subst hR
        by_cases hi : i ∈ p.1 <;> simp [hi]
      · by_cases hi : i ∈ R <;> simp [hR, hi]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [listWeight] at ih
    rw [ih]
    simp

private lemma listWeight_nonneg {r : ℕ} {L : List (Finset (Fin r) × ℝ)}
    (hL : ∀ p ∈ L, 0 ≤ p.2) (R : Finset (Fin r)) : 0 ≤ listWeight L R := by
  induction L with
  | nil => simp [listWeight]
  | cons p ps ih =>
    simp only [listWeight, List.map_cons, List.sum_cons]
    have hp : 0 ≤ p.2 := hL p (List.mem_cons_self ..)
    have hps : 0 ≤ listWeight ps R := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    simp only [listWeight] at hps
    have h1 : 0 ≤ if R = p.1 then p.2 else 0 := by split_ifs <;> linarith
    linarith

private lemma listWeight_eq_zero_of_not_mem {r : ℕ} {L : List (Finset (Fin r) × ℝ)}
    {R : Finset (Fin r)} (hR : ∀ p ∈ L, R ≠ p.1) : listWeight L R = 0 := by
  induction L with
  | nil => simp [listWeight]
  | cons p ps ih =>
    simp only [listWeight, List.map_cons, List.sum_cons]
    have hp : R ≠ p.1 := hR p (List.mem_cons_self ..)
    have hps : listWeight ps R = 0 := ih fun q hq ↦ hR q (List.mem_cons_of_mem _ hq)
    simp only [listWeight] at hps
    simp [hp, hps]

private lemma isColoringSolution_listWeight {r : ℕ}
    {L₁ L₂ : List (Finset (Fin r) × ℝ)}
    (h1 : ∀ p ∈ L₁, 0 ≤ p.2) (h2 : ∀ p ∈ L₂, 0 ≤ p.2)
    (hs1 : (L₁.map Prod.snd).sum = 1) (hs2 : (L₂.map Prod.snd).sum = 1)
    (hnd : ∀ p ∈ L₁, ∀ q ∈ L₂, ¬ Disjoint p.1 q.1) :
    IsColoringSolution (listWeight L₁) (listWeight L₂) := by
  refine isColoringSolution_of_nonneg (listWeight_nonneg h1) (listWeight_nonneg h2)
    (by rw [sum_listWeight, hs1]) (by rw [sum_listWeight, hs2]) ?_
  intro R₁ R₂ hdisj
  by_cases hR₁ : ∃ p ∈ L₁, R₁ = p.1
  · obtain ⟨p, hp, rfl⟩ := hR₁
    right
    refine listWeight_eq_zero_of_not_mem fun q hq heq ↦ ?_
    exact hnd p hp q hq (heq ▸ hdisj)
  · left
    push Not at hR₁
    exact listWeight_eq_zero_of_not_mem hR₁

private lemma sum_four_fin7 (f : Fin 7 → ℝ) :
    ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 7)), f i = f 0 + f 1 + (f 2 + f 3) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-! ### Seven Colors: $g^*(7) = \frac{7}{9}$ -/

/-- Upper bound for seven colors: $g^*(7) \le \frac{7}{9}$, witnessed by a 3-column, 4-row
coloring solution. -/
theorem bipartiteAsymptoticMonoTouch_seven_le : bipartiteAsymptoticMonoTouch 7 ≤ 7 / 9 := by
  let L₁ : List (Finset (Fin 7) × ℝ) :=
    [({0, 2}, 5 / 18), ({1, 3}, 5 / 18), ({4, 5, 6}, 4 / 9)]
  let L₂ : List (Finset (Fin 7) × ℝ) :=
    [({0, 1, 4}, 1 / 3), ({0, 1, 5}, 1 / 6), ({2, 3, 5}, 1 / 6), ({2, 3, 6}, 1 / 3)]
  have hsol : IsColoringSolution (listWeight L₁) (listWeight L₂) := by
    refine isColoringSolution_listWeight ?_ ?_ (by norm_num [L₁]) (by norm_num [L₂]) ?_
    · intro p hp
      simp only [L₁, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · intro p hp
      simp only [L₂, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    · intro p hp q hq
      simp only [L₁, L₂, List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
        exact Finset.not_disjoint_iff.mpr (by first
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
          | exact ⟨3, by decide, by decide⟩
          | exact ⟨4, by decide, by decide⟩
          | exact ⟨5, by decide, by decide⟩
          | exact ⟨6, by decide, by decide⟩)
  refine bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ ?_
  rw [colorMarginal_listWeight, colorMarginal_listWeight]
  fin_cases i <;> norm_num [L₁, L₂]

private lemma prop5_no_cross_pairs {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9)
    {R₁ R₂ : Finset (Fin 7)} (h1 : R₁.card = 2) (h2 : R₂.card = 2)
    (ha : 0 < a R₁) (hb : 0 < b R₂) : False := by
  have hnd : ¬ Disjoint R₁ R₂ := fun hdisj ↦ by
    rcases (isColoringSolution_iff.mp hsol).2.2.2.2 R₁ R₂ hdisj with h0 | h0 <;> linarith
  have hb_sum : 1 ≤ ∑ i ∈ R₁, colorMarginal b i := hsol.one_le_sum_colorMarginal_right_of_pos ha
  have ha_sum : 1 ≤ ∑ i ∈ R₂, colorMarginal a i := hsol.one_le_sum_colorMarginal_left_of_pos hb
  by_cases heq : R₁ = R₂
  · subst heq
    have hsum : 2 ≤ ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) := by
      rw [Finset.sum_add_distrib]
      linarith
    have hle : ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) ≤ 2 * (7 / 9 : ℝ) := by
      calc
        ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) ≤ ∑ _i ∈ R₁, (7 / 9 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hm i
        _ = 2 * (7 / 9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, h1]; norm_num
    linarith
  · obtain ⟨hinter, hsdiff, hunion⟩ := card_inter_sdiff_of_card_two_ne h1 h2 heq hnd
    have hdiff_ne : (R₁ \ R₂).Nonempty := Finset.card_pos.mp (by omega)
    have hcross := sum_union_mul_le_cross (c := colorMarginal b) (d := colorMarginal a)
      (k := 7 / 9) (h1.trans h2.symm) hdiff_ne
      (fun i _ ↦ hsol.colorMarginal_nonneg_right i)
      (fun i _ ↦ by linarith [hm i])
      (by rw [h1]; norm_num) hb_sum ha_sum
    have hbound_union : ∑ i ∈ R₁ ∪ R₂, colorMarginal b i * colorMarginal a i ≤ 115 / 324 := by
      rw [hinter, hsdiff] at hcross
      norm_num at hcross ⊢
      exact hcross
    have hbound_compl : ∑ i ∈ (R₁ ∪ R₂)ᶜ, colorMarginal b i * colorMarginal a i ≤ 49 / 81 := by
      have h := sum_compl_mul_le hsol hm (R₁ ∪ R₂)
      rw [hunion] at h
      exact h.trans (by norm_num)
    have htotal : 1 ≤ ∑ i : Fin 7, colorMarginal b i * colorMarginal a i :=
      hsol.swap.one_le_sum_mul_colorMarginal
    rw [← Finset.sum_add_sum_compl (R₁ ∪ R₂)] at htotal
    linarith

private lemma prop5_sum_six_lt_three {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9)
    {S : Finset (Fin 7)} (hcard : S.card = 6) :
    ∑ i ∈ S, colorMarginal b i < 3 := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hbound := sum_subset_le_of_sum_mul_ge_one (c := colorMarginal b) (d := colorMarginal a)
    (k := 7 / 9) hS (fun i ↦ hsol.colorMarginal_nonneg_right i)
    (fun i ↦ by linarith [hm i]) hsol.swap.one_le_sum_mul_colorMarginal
  rw [hcard] at hbound
  have hsqrt : Real.sqrt ((7 : ℝ) * (7 / 9 : ℝ) ^ 2 / (4 * (6 : ℝ)) - 1 / (6 : ℝ)) < 1 / 9 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  linarith

private lemma prop5_marginal_lt_bound {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9) (u : Fin 7) :
    colorMarginal b u < 142 / 225 := by
  have hbound := sum_subset_le_of_sum_mul_ge_one (S := {u}) (c := colorMarginal b)
    (d := colorMarginal a) (k := 7 / 9) (Finset.singleton_nonempty u)
    (fun i ↦ hsol.colorMarginal_nonneg_right i)
    (fun i ↦ by linarith [hm i]) hsol.swap.one_le_sum_mul_colorMarginal
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hbound
  have hsqrt : Real.sqrt ((7 : ℝ) * (7 / 9 : ℝ) ^ 2 / (4 * (1 : ℝ)) - 1 / (1 : ℝ)) < 109 / 450 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  linarith

private lemma prop5_claim1_case1 {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9)
    (ha01 : 0 < a {0, 1}) (ha23 : 0 < a {2, 3})
    {x y : Fin 7} (hx : x ∈ ({4, 5, 6} : Finset (Fin 7)))
    (hy : y ∈ ({4, 5, 6} : Finset (Fin 7))) (hxy : x ≠ y) (haxy : 0 < a {x, y}) : False := by
  have h01 : 1 ≤ colorMarginal b 0 + colorMarginal b 1 := by
    simpa [Finset.sum_pair (show (0 : Fin 7) ≠ 1 by decide)] using
      hsol.one_le_sum_colorMarginal_right_of_pos ha01
  have h23 : 1 ≤ colorMarginal b 2 + colorMarginal b 3 := by
    simpa [Finset.sum_pair (show (2 : Fin 7) ≠ 3 by decide)] using
      hsol.one_le_sum_colorMarginal_right_of_pos ha23
  have hxy_sum : 1 ≤ colorMarginal b x + colorMarginal b y := by
    simpa [Finset.sum_pair hxy] using hsol.one_le_sum_colorMarginal_right_of_pos haxy
  let S : Finset (Fin 7) := ({0, 1, 2, 3} : Finset (Fin 7)) ∪ {x, y}
  have hx03 : x ∉ ({0, 1, 2, 3} : Finset (Fin 7)) := by
    fin_cases x <;> simp_all
  have hy03 : y ∉ ({0, 1, 2, 3} : Finset (Fin 7)) := by
    fin_cases y <;> simp_all
  have hdisj : Disjoint ({0, 1, 2, 3} : Finset (Fin 7)) {x, y} := by
    rw [Finset.disjoint_right]
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hcard : S.card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxy]
    decide
  have hsum : 3 ≤ ∑ i ∈ S, colorMarginal b i := by
    rw [Finset.sum_union hdisj, Finset.sum_pair hxy, sum_four_fin7]
    linarith
  linarith [prop5_sum_six_lt_three hsol hm hcard]

private lemma prop5_claim1_case2 {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9)
    (hb3 : ∀ R : Finset (Fin 7), 0 < b R → 3 ≤ R.card)
    {u u' w₁ w₂ i j : Fin 7}
    (huu' : u ≠ u') (hui : u ≠ i) (huj : u ≠ j) (hu'i : u' ≠ i) (hu'j : u' ≠ j) (hij : i ≠ j)
    (hw₁u' : w₁ ≠ u') (hw₁i : w₁ ≠ i) (hw₁j : w₁ ≠ j)
    (hw₂u' : w₂ ≠ u') (hw₂i : w₂ ≠ i) (hw₂j : w₂ ≠ j)
    (h1 : 0 < a {u, u'}) (h2 : 0 < a {u, i}) (h3 : 0 < a {u, j}) (h4 : 0 < a {w₁, w₂}) :
    False := by
  have hcard4 : ∀ R : Finset (Fin 7), 0 < b R → u ∉ R → 4 ≤ R.card := by
    intro R hbR huR
    have hdisj := (isColoringSolution_iff.mp hsol).2.2.2.2
    have mem_of_pair : ∀ {x y : Fin 7}, 0 < a {x, y} → x ∈ R ∨ y ∈ R := by
      intro x y hpos
      have hnd : ¬ Disjoint ({x, y} : Finset (Fin 7)) R := fun hd ↦ by
        rcases hdisj _ _ hd with h0 | h0 <;> linarith
      obtain ⟨t, ht1, ht2⟩ := Finset.not_disjoint_iff.mp hnd
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
      rcases ht1 with rfl | rfl
      · exact Or.inl ht2
      · exact Or.inr ht2
    have hu'R : u' ∈ R := (mem_of_pair h1).resolve_left huR
    have hiR : i ∈ R := (mem_of_pair h2).resolve_left huR
    have hjR : j ∈ R := (mem_of_pair h3).resolve_left huR
    rcases mem_of_pair h4 with hwR | hwR
    · have hsub : ({u', i, j, w₁} : Finset (Fin 7)) ⊆ R := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      have hcard_eq : ({u', i, j, w₁} : Finset (Fin 7)).card = 4 := by
        simp [Finset.card_insert_of_notMem, hu'i, hu'j, hw₁u'.symm, hij, hw₁i.symm, hw₁j.symm]
      exact hcard_eq ▸ Finset.card_le_card hsub
    · have hsub : ({u', i, j, w₂} : Finset (Fin 7)) ⊆ R := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      have hcard_eq : ({u', i, j, w₂} : Finset (Fin 7)).card = 4 := by
        simp [Finset.card_insert_of_notMem, hu'i, hu'j, hw₂u'.symm, hij, hw₂i.symm, hw₂j.symm]
      exact hcard_eq ▸ Finset.card_le_card hsub
  have hsum_ge : 4 - colorMarginal b u ≤ ∑ k : Fin 7, colorMarginal b k := by
    rw [sum_colorMarginal_eq_sum_card_mul]
    have hbsum : ∑ R : Finset (Fin 7), b R = 1 := (isColoringSolution_iff.mp hsol).2.2.2.1
    have hnot : ∑ R : Finset (Fin 7), (if u ∉ R then b R else 0) = 1 - colorMarginal b u := by
      rw [colorMarginal_eq_sum_ite, ← hbsum]
      have hadd : (∑ R : Finset (Fin 7), if u ∈ R then b R else 0) +
          (∑ R : Finset (Fin 7), if u ∉ R then b R else 0) = ∑ R : Finset (Fin 7), b R := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun R _ ↦ by by_cases h : u ∈ R <;> simp [h]
      linarith
    have hstep : ∑ R : Finset (Fin 7), (3 * b R + if u ∉ R then b R else 0) ≤
        ∑ R : Finset (Fin 7), (R.card : ℝ) * b R := by
      refine Finset.sum_le_sum fun R _ ↦ ?_
      rcases lt_or_eq_of_le ((isColoringSolution_iff.mp hsol).2.1 R).1 with hpos | h0
      · by_cases huR : u ∈ R
        · simp only [huR, not_true_eq_false, ↓reduceIte, add_zero]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb3 R hpos) hpos.le
        · simp only [huR, not_false_eq_true, ↓reduceIte]
          have h4' : (4 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hcard4 R hpos huR
          nlinarith
      · simp [← h0]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbsum, hnot] at hstep
    linarith
  have hbu_lt : colorMarginal b u < 142 / 225 := prop5_marginal_lt_bound hsol hm u
  have hall := sum_subset_le_of_sum_mul_ge_one (S := (Finset.univ : Finset (Fin 7)))
    (c := colorMarginal b) (d := colorMarginal a) (k := 7 / 9) Finset.univ_nonempty
    (fun k ↦ hsol.colorMarginal_nonneg_right k) (fun k ↦ by linarith [hm k])
    hsol.swap.one_le_sum_mul_colorMarginal
  simp only [Finset.card_univ, Fintype.card_fin] at hall
  have hsqrt : Real.sqrt ((7 : ℝ) * (7 / 9 : ℝ) ^ 2 / (4 * (7 : ℝ)) - 1 / (7 : ℝ)) < 577 / 6300 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  linarith

private lemma prop5_claim1_case3 {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9)
    {u v w₁ w₂ i j : Fin 7}
    (huv : u ≠ v) (huw₁ : u ≠ w₁) (huw₂ : u ≠ w₂) (hui : u ≠ i) (huj : u ≠ j)
    (hvw₁ : v ≠ w₁) (hvw₂ : v ≠ w₂) (hvi : v ≠ i) (hvj : v ≠ j)
    (hw₁w₂ : w₁ ≠ w₂) (hw₁i : w₁ ≠ i) (hw₁j : w₁ ≠ j) (hw₂i : w₂ ≠ i) (hw₂j : w₂ ≠ j)
    (hij : i ≠ j)
    (h1 : 0 < a {u, v}) (h2 : 0 < a {w₁, w₂}) (h3 : 0 < a {u, i}) (h4 : 0 < a {v, j}) :
    False := by
  have hdisj := (isColoringSolution_iff.mp hsol).2.2.2.2
  have hbsum : ∑ R : Finset (Fin 7), b R = 1 := (isColoringSolution_iff.mp hsol).2.2.2.1
  have mem_of_pair : ∀ {x y : Fin 7} {R : Finset (Fin 7)},
      0 < a {x, y} → 0 < b R → x ∈ R ∨ y ∈ R := by
    intro x y R haR hbR
    have hnd : ¬ Disjoint ({x, y} : Finset (Fin 7)) R := fun hd ↦ by
      rcases hdisj _ _ hd with h0 | h0 <;> linarith
    obtain ⟨t, ht1, ht2⟩ := Finset.not_disjoint_iff.mp hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
    rcases ht1 with rfl | rfl
    · exact Or.inl ht2
    · exact Or.inr ht2
  have huv_eq : colorMarginal b u + colorMarginal b v =
      1 + familyWeight b (upwardClosure {u, v}) := by
    rw [← familyWeight_upwardClosure_singleton, ← familyWeight_upwardClosure_singleton,
      familyWeight_def, familyWeight_def, familyWeight_def,
      upwardClosure_def, upwardClosure_def, upwardClosure_def,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← hbsum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rcases lt_or_eq_of_le ((isColoringSolution_iff.mp hsol).2.1 R).1 with hpos | h0
    · have huvR := mem_of_pair h1 hpos
      by_cases huR : u ∈ R <;> by_cases hvR : v ∈ R
      · simp [huR, hvR, Finset.insert_subset_iff]
      · simp [huR, hvR, Finset.insert_subset_iff]
      · simp [huR, hvR, Finset.insert_subset_iff]
      · exact False.elim (huvR.elim huR hvR)
    · simp [← h0]
  have hij_ge : 1 - familyWeight b (upwardClosure {u, v}) ≤
      colorMarginal b i + colorMarginal b j := by
    rw [familyWeight_def, upwardClosure_def, colorMarginal_eq_sum_ite, colorMarginal_eq_sum_ite,
      Finset.sum_filter, ← hbsum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun R _ ↦ ?_
    rcases lt_or_eq_of_le ((isColoringSolution_iff.mp hsol).2.1 R).1 with hpos | h0
    · by_cases hsub : ({u, v} : Finset (Fin 7)) ⊆ R
      · simp only [hsub, ↓reduceIte, sub_self]
        split_ifs <;> linarith
      · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, not_and_or] at hsub
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        have hnot : ¬ (u ∈ R ∧ v ∈ R) := by tauto
        simp only [hnot, ↓reduceIte, sub_zero]
        rcases hsub with huR | hvR
        · have hiR : i ∈ R := (mem_of_pair h3 hpos).resolve_left huR
          simp only [hiR, ↓reduceIte]
          split_ifs <;> linarith
        · have hjR : j ∈ R := (mem_of_pair h4 hpos).resolve_left hvR
          simp only [hjR, ↓reduceIte]
          split_ifs <;> linarith
    · simp [← h0]
  have hw_ge : 1 ≤ colorMarginal b w₁ + colorMarginal b w₂ := by
    simpa [Finset.sum_pair hw₁w₂] using hsol.one_le_sum_colorMarginal_right_of_pos h2
  let S : Finset (Fin 7) := {u, v, w₁, w₂, i, j}
  have hcard : S.card = 6 := by
    simp [S, Finset.card_insert_of_notMem, huv, huw₁, huw₂, hui, huj, hvw₁, hvw₂, hvi, hvj,
      hw₁w₂, hw₁i, hw₁j, hw₂i, hw₂j, hij]
  have hsum : 3 ≤ ∑ k ∈ S, colorMarginal b k := by
    have hS_sum : ∑ k ∈ S, colorMarginal b k =
        colorMarginal b u + colorMarginal b v + colorMarginal b w₁ + colorMarginal b w₂ +
          colorMarginal b i + colorMarginal b j := by
      simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, not_or, huv, huw₁, huw₂, hui, huj, hvw₁, hvw₂, hvi, hvj,
        hw₁w₂, hw₁i, hw₁j, hw₂i, hw₂j, hij, not_false_eq_true, and_self]
      ring
    linarith
  linarith [prop5_sum_six_lt_three hsol hm hcard]

private lemma prop5_triple_same_bound {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9)
    {u u' i : Fin 7} (huu' : u ≠ u') (hui : u ≠ i) (hu'i : u' ≠ i)
    (h1 : 0 < a {u, u'}) (h2 : 0 < a {u, i}) :
    ∑ k ∈ ({u, u', i} : Finset (Fin 7)), colorMarginal b k * colorMarginal a k ≤ 409 / 972 := by
  have hR1 : ({u, u'} : Finset (Fin 7)).card = 2 := Finset.card_pair huu'
  have hR2 : ({u, i} : Finset (Fin 7)).card = 2 := Finset.card_pair hui
  have hne : ({u, u'} : Finset (Fin 7)) ≠ {u, i} := by
    intro heq
    have : u' ∈ ({u, i} : Finset (Fin 7)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim huu'.symm hu'i
  have hnd : ¬ Disjoint ({u, u'} : Finset (Fin 7)) {u, i} :=
    Finset.not_disjoint_iff.mpr ⟨u, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
  obtain ⟨hinter, hsdiff, _⟩ := card_inter_sdiff_of_card_two_ne hR1 hR2 hne hnd
  have hunion : ({u, u'} : Finset (Fin 7)) ∪ {u, i} = {u, u', i} := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hsame := sum_union_mul_le_same (c := colorMarginal b) (d := colorMarginal a) (k := 7 / 9)
    (hR1.trans hR2.symm) hne
    (fun k _ ↦ hsol.colorMarginal_nonneg_right k)
    (fun k _ ↦ by linarith [hm k])
    (by rw [hR1]; norm_num)
    (hsol.one_le_sum_colorMarginal_right_of_pos h1)
    (hsol.one_le_sum_colorMarginal_right_of_pos h2)
  rw [hinter, hsdiff, hunion] at hsame
  norm_num at hsame ⊢
  exact hsame

private lemma prop5_claim1_case4 {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9)
    {u u' v v' i j : Fin 7}
    (huu' : u ≠ u') (hui : u ≠ i) (hu'i : u' ≠ i)
    (hvv' : v ≠ v') (hvj : v ≠ j) (hv'j : v' ≠ j)
    (huv : u ≠ v) (huv' : u ≠ v') (huj : u ≠ j)
    (hu'v : u' ≠ v) (hu'v' : u' ≠ v') (hu'j : u' ≠ j)
    (hiv : i ≠ v) (hiv' : i ≠ v') (hij : i ≠ j)
    (h1 : 0 < a {u, u'}) (h2 : 0 < a {u, i}) (h3 : 0 < a {v, v'}) (h4 : 0 < a {v, j}) :
    False := by
  let T₁ : Finset (Fin 7) := {u, u', i}
  let T₂ : Finset (Fin 7) := {v, v', j}
  have hT₁ := prop5_triple_same_bound hsol hm huu' hui hu'i h1 h2
  have hT₂ := prop5_triple_same_bound hsol hm hvv' hvj hv'j h3 h4
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [T₁, T₂, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
    rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl <;> contradiction
  have hcard : (T₁ ∪ T₂).card = 6 := by
    have h1c : T₁.card = 3 := by simp [T₁, Finset.card_insert_of_notMem, huu', hui, hu'i]
    have h2c : T₂.card = 3 := by simp [T₂, Finset.card_insert_of_notMem, hvv', hvj, hv'j]
    rw [Finset.card_union_of_disjoint hdisj, h1c, h2c]
  have hcompl : ∑ k ∈ (T₁ ∪ T₂)ᶜ, colorMarginal b k * colorMarginal a k ≤ 49 / 324 := by
    have h := sum_compl_mul_le hsol hm (T₁ ∪ T₂)
    rw [hcard] at h
    exact h.trans (by norm_num)
  have htotal : 1 ≤ ∑ k : Fin 7, colorMarginal b k * colorMarginal a k :=
    hsol.swap.one_le_sum_mul_colorMarginal
  rw [← Finset.sum_add_sum_compl (T₁ ∪ T₂), Finset.sum_union hdisj] at htotal
  linarith

/-- For a 7-color solution with `a_i + b_i ≤ 7 / 9`, every row weight supported on sets of size
at least `3`, and positive column weights on `{0, 1}` and `{2, 3}`, no two distinct colors in
`{4, 5, 6}` belong to 2-element sets carrying positive column weight. -/
theorem prop5_claim1 {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9)
    (hb3 : ∀ R : Finset (Fin 7), 0 < b R → 3 ≤ R.card)
    (ha01 : 0 < a {0, 1}) (ha23 : 0 < a {2, 3}) :
    ¬ ∃ i ∈ ({4, 5, 6} : Finset (Fin 7)), ∃ j ∈ ({4, 5, 6} : Finset (Fin 7)), i ≠ j ∧
      ∃ R₁ R₂ : Finset (Fin 7), R₁.card = 2 ∧ R₂.card = 2 ∧ i ∈ R₁ ∧ j ∈ R₂ ∧
        0 < a R₁ ∧ 0 < a R₂ := by
  rintro ⟨i, hi, j, hj, hij, R₁, R₂, hR₁, hR₂, hiR₁, hjR₂, haR₁, haR₂⟩
  obtain ⟨u, hui, rfl⟩ := exists_other_of_card_two hR₁ hiR₁
  obtain ⟨v, hvj, rfl⟩ := exists_other_of_card_two hR₂ hjR₂
  rw [Finset.pair_comm] at haR₁ haR₂
  have ha10 : 0 < a {1, 0} := by rwa [Finset.pair_comm]
  have ha32 : 0 < a {3, 2} := by rwa [Finset.pair_comm]
  by_cases hu : u ∈ ({4, 5, 6} : Finset (Fin 7))
  · exact prop5_claim1_case1 hsol hm ha01 ha23 hu hi hui haR₁
  by_cases hv : v ∈ ({4, 5, 6} : Finset (Fin 7))
  · exact prop5_claim1_case1 hsol hm ha01 ha23 hv hj hvj haR₂
  have hi03 : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 := by fin_cases i <;> simp_all
  have hj03 : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 := by fin_cases j <;> simp_all
  fin_cases u
  · fin_cases v
    · exact prop5_claim1_case2 hsol hm hb3 (by decide) hi03.1.symm hj03.1.symm hi03.2.1.symm
        hj03.2.1.symm hij (by decide) hi03.2.2.1.symm hj03.2.2.1.symm (by decide) hi03.2.2.2.symm
        hj03.2.2.2.symm ha01 haR₁ haR₂ ha23
    · exact prop5_claim1_case3 hsol hm (by decide) (by decide) (by decide) hi03.1.symm hj03.1.symm
        (by decide) (by decide) hi03.2.1.symm hj03.2.1.symm (by decide) hi03.2.2.1.symm
        hj03.2.2.1.symm hi03.2.2.2.symm hj03.2.2.2.symm hij ha01 ha23 haR₁ haR₂
    · exact prop5_claim1_case4 hsol hm (by decide) hi03.1.symm hi03.2.1.symm (by decide)
        hj03.2.2.1.symm hj03.2.2.2.symm (by decide) (by decide) hj03.1.symm (by decide)
        (by decide) hj03.2.1.symm hi03.2.2.1 hi03.2.2.2 hij ha01 haR₁ ha23 haR₂
    · exact prop5_claim1_case4 hsol hm (by decide) hi03.1.symm hi03.2.1.symm (by decide)
        hj03.2.2.2.symm hj03.2.2.1.symm (by decide) (by decide) hj03.1.symm (by decide)
        (by decide) hj03.2.1.symm hi03.2.2.2 hi03.2.2.1 hij ha01 haR₁ ha32 haR₂
    · simp at hv
    · simp at hv
    · simp at hv
  · fin_cases v
    · exact prop5_claim1_case3 hsol hm (by decide) (by decide) (by decide) hi03.2.1.symm
        hj03.2.1.symm (by decide) (by decide) hi03.1.symm hj03.1.symm (by decide) hi03.2.2.1.symm
        hj03.2.2.1.symm hi03.2.2.2.symm hj03.2.2.2.symm hij ha10 ha23 haR₁ haR₂
    · exact prop5_claim1_case2 hsol hm hb3 (by decide) hi03.2.1.symm hj03.2.1.symm hi03.1.symm
        hj03.1.symm hij (by decide) hi03.2.2.1.symm hj03.2.2.1.symm (by decide) hi03.2.2.2.symm
        hj03.2.2.2.symm ha10 haR₁ haR₂ ha23
    · exact prop5_claim1_case4 hsol hm (by decide) hi03.2.1.symm hi03.1.symm (by decide)
        hj03.2.2.1.symm hj03.2.2.2.symm (by decide) (by decide) hj03.2.1.symm (by decide)
        (by decide) hj03.1.symm hi03.2.2.1 hi03.2.2.2 hij ha10 haR₁ ha23 haR₂
    · exact prop5_claim1_case4 hsol hm (by decide) hi03.2.1.symm hi03.1.symm (by decide)
        hj03.2.2.2.symm hj03.2.2.1.symm (by decide) (by decide) hj03.2.1.symm (by decide)
        (by decide) hj03.1.symm hi03.2.2.2 hi03.2.2.1 hij ha10 haR₁ ha32 haR₂
    · simp at hv
    · simp at hv
    · simp at hv
  · fin_cases v
    · exact prop5_claim1_case4 hsol hm (by decide) hi03.2.2.1.symm hi03.2.2.2.symm (by decide)
        hj03.1.symm hj03.2.1.symm (by decide) (by decide) hj03.2.2.1.symm (by decide)
        (by decide) hj03.2.2.2.symm hi03.1 hi03.2.1 hij ha23 haR₁ ha01 haR₂
    · exact prop5_claim1_case4 hsol hm (by decide) hi03.2.2.1.symm hi03.2.2.2.symm (by decide)
        hj03.2.1.symm hj03.1.symm (by decide) (by decide) hj03.2.2.1.symm (by decide)
        (by decide) hj03.2.2.2.symm hi03.2.1 hi03.1 hij ha23 haR₁ ha10 haR₂
    · exact prop5_claim1_case2 hsol hm hb3 (by decide) hi03.2.2.1.symm hj03.2.2.1.symm
        hi03.2.2.2.symm hj03.2.2.2.symm hij (by decide) hi03.1.symm hj03.1.symm (by decide)
        hi03.2.1.symm hj03.2.1.symm ha23 haR₁ haR₂ ha01
    · exact prop5_claim1_case3 hsol hm (by decide) (by decide) (by decide) hi03.2.2.1.symm
        hj03.2.2.1.symm (by decide) (by decide) hi03.2.2.2.symm hj03.2.2.2.symm (by decide)
        hi03.1.symm hj03.1.symm hi03.2.1.symm hj03.2.1.symm hij ha23 ha01 haR₁ haR₂
    · simp at hv
    · simp at hv
    · simp at hv
  · fin_cases v
    · exact prop5_claim1_case4 hsol hm (by decide) hi03.2.2.2.symm hi03.2.2.1.symm (by decide)
        hj03.1.symm hj03.2.1.symm (by decide) (by decide) hj03.2.2.2.symm (by decide)
        (by decide) hj03.2.2.1.symm hi03.1 hi03.2.1 hij ha32 haR₁ ha01 haR₂
    · exact prop5_claim1_case4 hsol hm (by decide) hi03.2.2.2.symm hi03.2.2.1.symm (by decide)
        hj03.2.1.symm hj03.1.symm (by decide) (by decide) hj03.2.2.2.symm (by decide)
        (by decide) hj03.2.2.1.symm hi03.2.1 hi03.1 hij ha32 haR₁ ha10 haR₂
    · exact prop5_claim1_case3 hsol hm (by decide) (by decide) (by decide) hi03.2.2.2.symm
        hj03.2.2.2.symm (by decide) (by decide) hi03.2.2.1.symm hj03.2.2.1.symm (by decide)
        hi03.1.symm hj03.1.symm hi03.2.1.symm hj03.2.1.symm hij ha32 ha01 haR₁ haR₂
    · exact prop5_claim1_case2 hsol hm hb3 (by decide) hi03.2.2.2.symm hj03.2.2.2.symm
        hi03.2.2.1.symm hj03.2.2.1.symm hij (by decide) hi03.1.symm hj03.1.symm (by decide)
        hi03.2.1.symm hj03.2.1.symm ha32 haR₁ haR₂ ha01
    · simp at hv
    · simp at hv
    · simp at hv
  · simp at hu
  · simp at hu
  · simp at hu

/-- For a 7-color solution with `a_i + b_i ≤ 7 / 9`, every row weight supported on sets of size
at least `3`, and positive column weights on `{0, 1}` and `{2, 3}`, no color in `{4, 5, 6}`
belongs to a 2-element set carrying positive column weight. -/
theorem prop5_claim2 {a b : Finset (Fin 7) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 7, colorMarginal a i + colorMarginal b i ≤ 7 / 9)
    (hb3 : ∀ R : Finset (Fin 7), 0 < b R → 3 ≤ R.card)
    (ha01 : 0 < a {0, 1}) (ha23 : 0 < a {2, 3}) :
    ¬ ∃ i ∈ ({4, 5, 6} : Finset (Fin 7)), ∃ R : Finset (Fin 7),
      R.card = 2 ∧ i ∈ R ∧ 0 < a R := by
  rintro ⟨i, hi, R, hR, hiR, haR⟩
  obtain ⟨u, hui, rfl⟩ := exists_other_of_card_two hR hiR
  have hu456 : u ∉ ({4, 5, 6} : Finset (Fin 7)) := fun hu ↦
    prop5_claim1 hsol hm hb3 ha01 ha23 ⟨i, hi, u, hu, hui.symm, {i, u}, {i, u}, hR, hR,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      haR, haR⟩
  have ha1 : ∀ T : Finset (Fin 7), T.card ≤ 1 → a T = 0 := fun T hT ↦
    (hsol.eq_zero_of_card_le_of_add_lt_inv (t := 1) (by norm_num)
      (fun k ↦ by linarith [hm k]) hT).1
  have hb_sum : 3 ≤ ∑ k : Fin 7, colorMarginal b k :=
    three_le_sum_colorMarginal_of_card_ge_three hsol hb3
  have ha_sum_le : ∑ k : Fin 7, colorMarginal a k ≤ 22 / 9 := by
    have htot : ∑ k : Fin 7, (colorMarginal a k + colorMarginal b k) ≤ 49 / 9 := by
      calc
        ∑ k : Fin 7, (colorMarginal a k + colorMarginal b k) ≤ ∑ _k : Fin 7, (7 / 9 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hm k
        _ = 49 / 9 := by norm_num
    rw [Finset.sum_add_distrib] at htot
    linarith
  obtain ⟨hsplit_eq, hsplit_le⟩ := split_pair_and_ge_three hsol ha1
  have hpairs_ge : 5 / 9 ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 7) ↦ T.card = 2), a T := by
    linarith
  have hi03 : i ∉ ({0, 1, 2, 3} : Finset (Fin 7)) := by fin_cases i <;> simp_all
  let S : Finset (Fin 7) := insert i {0, 1, 2, 3}
  have hS_card : S.card = 5 := by
    rw [Finset.card_insert_of_notMem hi03]
    decide
  have h01 : 1 ≤ colorMarginal b 0 + colorMarginal b 1 := by
    simpa [Finset.sum_pair (show (0 : Fin 7) ≠ 1 by decide)] using
      hsol.one_le_sum_colorMarginal_right_of_pos ha01
  have h23 : 1 ≤ colorMarginal b 2 + colorMarginal b 3 := by
    simpa [Finset.sum_pair (show (2 : Fin 7) ≠ 3 by decide)] using
      hsol.one_le_sum_colorMarginal_right_of_pos ha23
  have hiu : 1 ≤ colorMarginal b i + colorMarginal b u := by
    simpa [Finset.sum_pair hui.symm] using hsol.one_le_sum_colorMarginal_right_of_pos haR
  have hbu_lt : colorMarginal b u < 142 / 225 := prop5_marginal_lt_bound hsol hm u
  have hbS_gt : 533 / 225 < ∑ k ∈ S, colorMarginal b k := by
    rw [Finset.sum_insert hi03, sum_four_fin7]
    linarith
  have haS_lt : ∑ k ∈ S, colorMarginal a k < 14 / 9 := by
    have htot : ∑ k ∈ S, (colorMarginal a k + colorMarginal b k) ≤ 35 / 9 := by
      calc
        ∑ k ∈ S, (colorMarginal a k + colorMarginal b k) ≤ ∑ _k ∈ S, (7 / 9 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hm k
        _ = 35 / 9 := by rw [Finset.sum_const, nsmul_eq_mul, hS_card]; norm_num
    rw [Finset.sum_add_distrib] at htot
    linarith
  have haS_ge : 14 / 9 ≤ ∑ k ∈ S, colorMarginal a k := by
    rw [sum_colorMarginal_subset_eq]
    have hstep :
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 7) ↦ T.card = 2), 2 * a T) +
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 7) ↦ 3 ≤ T.card), a T) ≤
          ∑ T : Finset (Fin 7), ((T ∩ S).card : ℝ) * a T := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      rcases lt_or_eq_of_le ((isColoringSolution_iff.mp hsol).1 T).1 with hpos | h0
      · by_cases h2 : T.card = 2
        · have h3 : ¬ 3 ≤ T.card := by omega
          simp only [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h2),
            ite_eq_right_iff.mpr fun hc ↦ False.elim (h3 hc), add_zero]
          have hsub : T ⊆ S := by
            intro j hjT
            by_contra hjS
            have hj456 : j ∈ ({4, 5, 6} : Finset (Fin 7)) := by
              fin_cases j <;> simp_all [S]
            have hji : j ≠ i := fun h ↦ hjS (h ▸ Finset.mem_insert_self _ _)
            exact prop5_claim1 hsol hm hb3 ha01 ha23 ⟨i, hi, j, hj456, hji.symm, {i, u}, T,
              hR, h2, Finset.mem_insert_self _ _, hjT, haR, hpos⟩
          rw [Finset.inter_eq_left.mpr hsub, h2]
          norm_num
        · by_cases h3 : 3 ≤ T.card
          · simp only [ite_eq_right_iff.mpr fun hc ↦ False.elim (h2 hc),
              ite_eq_left_iff.mpr fun hc ↦ False.elim (hc h3), zero_add]
            have hinter_pos : 1 ≤ (T ∩ S).card := by
              by_contra hlt
              have hemp : T ∩ S = ∅ := Finset.card_eq_zero.mp (by omega)
              have hsub : T ⊆ Sᶜ := Finset.subset_compl_iff_disjoint_right.mpr
                (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
              have hcard_c : Sᶜ.card = 2 := by
                rw [Finset.card_compl, Fintype.card_fin, hS_card]
              have := Finset.card_le_card hsub
              omega
            have h1' : (1 : ℝ) ≤ ((T ∩ S).card : ℝ) := by exact_mod_cast hinter_pos
            nlinarith
          · have hle1 : T.card ≤ 1 := by omega
            linarith [ha1 T hle1]
      · simp [← h0]
    rw [← Finset.mul_sum] at hstep
    linarith
  linarith

/-- Lower bound for seven colors: $\frac{7}{9} \le g^*(7)$. -/
theorem le_bipartiteAsymptoticMonoTouch_seven : 7 / 9 ≤ bipartiteAsymptoticMonoTouch 7 := by
  refine le_bipartiteAsymptoticMonoTouch_of_le_imp (by norm_num) fun a b hsol hm ↦ ?_
  have hmain : ∀ (u v : Finset (Fin 7) → ℝ), IsColoringSolution u v →
      (∀ i : Fin 7, colorMarginal u i + colorMarginal v i ≤ 7 / 9) →
      (∀ R : Finset (Fin 7), 0 < v R → 3 ≤ R.card) →
      ∃ i : Fin 7, 7 / 9 ≤ colorMarginal u i + colorMarginal v i := by
    intro u v hsuv hmuv hv3
    have hu1 : ∀ R : Finset (Fin 7), R.card ≤ 1 → u R = 0 := fun R hR ↦
      (hsuv.eq_zero_of_card_le_of_add_lt_inv (t := 1) (by norm_num)
        (fun i ↦ by linarith [hmuv i]) hR).1
    have hv_sum : 3 ≤ ∑ i : Fin 7, colorMarginal v i :=
      three_le_sum_colorMarginal_of_card_ge_three hsuv hv3
    have hu_sum_le : ∑ i : Fin 7, colorMarginal u i ≤ 22 / 9 := by
      have htot : ∑ i : Fin 7, (colorMarginal u i + colorMarginal v i) ≤ 49 / 9 := by
        calc
          ∑ i : Fin 7, (colorMarginal u i + colorMarginal v i) ≤ ∑ _i : Fin 7, (7 / 9 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hmuv i
          _ = 49 / 9 := by norm_num
      rw [Finset.sum_add_distrib] at htot
      linarith
    obtain ⟨hsplit_eq, hsplit_le⟩ := split_pair_and_ge_three hsuv hu1
    have hpairs_ge :
        5 / 9 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 7) ↦ R.card = 2), u R := by
      linarith
    have hex1 : ∃ R₁ : Finset (Fin 7), R₁.card = 2 ∧ 0 < u R₁ := by
      by_contra h
      push Not at h
      have h0 : ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 7) ↦ R.card = 2), u R = 0 :=
        Finset.sum_eq_zero fun R hR ↦ le_antisymm (h R (Finset.mem_filter.mp hR).2)
          ((isColoringSolution_iff.mp hsuv).1 R).1
      linarith
    obtain ⟨R₁, hR₁, huR₁⟩ := hex1
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hR₁
    have hvxy : 1 ≤ colorMarginal v x + colorMarginal v y := by
      simpa [Finset.sum_pair hxy] using hsuv.one_le_sum_colorMarginal_right_of_pos huR₁
    have huxy : colorMarginal u x + colorMarginal u y ≤ 5 / 9 := by
      linarith [hmuv x, hmuv y]
    have htouch_lt :
        familyWeight u (upwardClosure {x} ∪ upwardClosure {y}) < 5 / 9 := by
      have hle : familyWeight u (upwardClosure {x} ∪ upwardClosure {y}) ≤
          colorMarginal u x + colorMarginal u y - u {x, y} := by
        have hstep : familyWeight u (upwardClosure {x} ∪ upwardClosure {y}) + u {x, y} ≤
            colorMarginal u x + colorMarginal u y := by
          have hmem_inter : ({x, y} : Finset (Fin 7)) ∈ upwardClosure {x} ∩ upwardClosure {y} := by
            simp [Finset.singleton_subset_iff]
          have hsingle : u {x, y} ≤ familyWeight u (upwardClosure {x} ∩ upwardClosure {y}) := by
            rw [familyWeight_def]
            exact Finset.single_le_sum
              (fun R _ ↦ ((isColoringSolution_iff.mp hsuv).1 R).1) hmem_inter
          have hincl : familyWeight u (upwardClosure {x} ∪ upwardClosure {y}) +
              familyWeight u (upwardClosure {x} ∩ upwardClosure {y}) =
              colorMarginal u x + colorMarginal u y := by
            rw [← familyWeight_upwardClosure_singleton, ← familyWeight_upwardClosure_singleton,
              familyWeight_def, familyWeight_def, familyWeight_def, familyWeight_def,
              Finset.sum_union_inter]
          linarith
        linarith
      linarith
    have hex2 : ∃ R₂ : Finset (Fin 7), R₂.card = 2 ∧ Disjoint ({x, y} : Finset (Fin 7)) R₂ ∧
        0 < u R₂ := by
      by_contra h
      push Not at h
      have hle : ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 7) ↦ R.card = 2), u R ≤
          familyWeight u (upwardClosure {x} ∪ upwardClosure {y}) := by
        rw [familyWeight_def, Finset.sum_filter,
          show ∑ R ∈ upwardClosure {x} ∪ upwardClosure {y}, u R =
            ∑ R : Finset (Fin 7), if R ∈ upwardClosure {x} ∪ upwardClosure {y} then u R else 0 by
            rw [Finset.sum_ite_mem, Finset.univ_inter]]
        refine Finset.sum_le_sum fun R _ ↦ ?_
        by_cases hR2 : R.card = 2
        · rcases lt_or_eq_of_le ((isColoringSolution_iff.mp hsuv).1 R).1 with huR | h0
          · have hnd : ¬ Disjoint ({x, y} : Finset (Fin 7)) R := fun hd ↦ by linarith [h R hR2 hd]
            obtain ⟨t, ht1, ht2⟩ := Finset.not_disjoint_iff.mp hnd
            have hmem : R ∈ upwardClosure {x} ∪ upwardClosure {y} := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
              rcases ht1 with rfl | rfl
              · exact Finset.mem_union_left _
                  (mem_upwardClosure_iff.mpr (Finset.singleton_subset_iff.mpr ht2))
              · exact Finset.mem_union_right _
                  (mem_upwardClosure_iff.mpr (Finset.singleton_subset_iff.mpr ht2))
            simp [hR2, hmem]
          · split_ifs <;> linarith
        · split_ifs
          · exact ((isColoringSolution_iff.mp hsuv).1 R).1
          · exact le_rfl
      linarith
    obtain ⟨R₂, hR₂, hdisj12, huR₂⟩ := hex2
    obtain ⟨z, w, hzw, rfl⟩ := Finset.card_eq_two.mp hR₂
    have hxz : x ≠ z := fun h ↦ Finset.disjoint_left.mp hdisj12 (Finset.mem_insert_self _ _)
      (h ▸ Finset.mem_insert_self _ _)
    have hxw : x ≠ w := fun h ↦ Finset.disjoint_left.mp hdisj12 (Finset.mem_insert_self _ _)
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hyz : y ≠ z := fun h ↦ Finset.disjoint_left.mp hdisj12
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (h ▸ Finset.mem_insert_self _ _)
    have hyw : y ≠ w := fun h ↦ Finset.disjoint_left.mp hdisj12
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := exists_perm_four_of_distinct hxy hxz hxw hyz hyw hzw
    let u' : Finset (Fin 7) → ℝ := fun R ↦ u (R.map σ.toEmbedding)
    let v' : Finset (Fin 7) → ℝ := fun R ↦ v (R.map σ.toEmbedding)
    have hsol' : IsColoringSolution u' v' := hsuv.perm σ
    have hm' : ∀ i : Fin 7, colorMarginal u' i + colorMarginal v' i ≤ 7 / 9 := fun i ↦ by
      rw [colorMarginal_perm, colorMarginal_perm]
      exact hmuv (σ i)
    have hv3' : ∀ R : Finset (Fin 7), 0 < v' R → 3 ≤ R.card := fun R hR ↦ by
      have := hv3 (R.map σ.toEmbedding) hR
      simpa using this
    have hu'01 : 0 < u' {0, 1} := by
      have hmap : ({0, 1} : Finset (Fin 7)).map σ.toEmbedding = {x, y} := by
        simp [hσ0, hσ1]
      simpa [u', hmap] using huR₁
    have hu'23 : 0 < u' {2, 3} := by
      have hmap : ({2, 3} : Finset (Fin 7)).map σ.toEmbedding = {z, w} := by
        simp [hσ2, hσ3]
      simpa [u', hmap] using huR₂
    have hclaim2 := prop5_claim2 hsol' hm' hv3' hu'01 hu'23
    have hu'1 : ∀ R : Finset (Fin 7), R.card ≤ 1 → u' R = 0 := fun R hR ↦
      (hsol'.eq_zero_of_card_le_of_add_lt_inv (t := 1) (by norm_num)
        (fun i ↦ by linarith [hm' i]) hR).1
    have hv'_sum : 3 ≤ ∑ i : Fin 7, colorMarginal v' i :=
      three_le_sum_colorMarginal_of_card_ge_three hsol' hv3'
    have hu'_sum_le : ∑ i : Fin 7, colorMarginal u' i ≤ 22 / 9 := by
      have htot : ∑ i : Fin 7, (colorMarginal u' i + colorMarginal v' i) ≤ 49 / 9 := by
        calc
          ∑ i : Fin 7, (colorMarginal u' i + colorMarginal v' i) ≤ ∑ _i : Fin 7, (7 / 9 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hm' i
          _ = 49 / 9 := by norm_num
      rw [Finset.sum_add_distrib] at htot
      linarith
    obtain ⟨hsp'_eq, hsp'_le⟩ := split_pair_and_ge_three hsol' hu'1
    have hpairs'_ge :
        5 / 9 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 7) ↦ R.card = 2), u' R := by
      linarith
    have hu'4_ge : 10 / 9 ≤ ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 7)), colorMarginal u' i := by
      rw [sum_colorMarginal_subset_eq]
      have hstep :
          2 * (∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 7) ↦ R.card = 2), u' R) ≤
            ∑ R : Finset (Fin 7), ((R ∩ {0, 1, 2, 3}).card : ℝ) * u' R := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun R _ ↦ ?_
        rcases lt_or_eq_of_le ((isColoringSolution_iff.mp hsol').1 R).1 with hpos | h0
        · by_cases h2 : R.card = 2
          · simp only [h2, ↓reduceIte]
            have hsub : R ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := by
              intro j hjR
              by_contra hj03
              have hj456 : j ∈ ({4, 5, 6} : Finset (Fin 7)) := by fin_cases j <;> simp_all
              exact hclaim2 ⟨j, hj456, R, h2, hjR, hpos⟩
            rw [Finset.inter_eq_left.mpr hsub, h2]
            norm_num
          · simp only [h2, ↓reduceIte]
            positivity
        · simp [← h0]
      linarith
    have hv'01 : 1 ≤ colorMarginal v' 0 + colorMarginal v' 1 := by
      simpa [Finset.sum_pair (show (0 : Fin 7) ≠ 1 by decide)] using
        hsol'.one_le_sum_colorMarginal_right_of_pos hu'01
    have hv'23 : 1 ≤ colorMarginal v' 2 + colorMarginal v' 3 := by
      simpa [Finset.sum_pair (show (2 : Fin 7) ≠ 3 by decide)] using
        hsol'.one_le_sum_colorMarginal_right_of_pos hu'23
    have hv'4_ge : 2 ≤ ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 7)), colorMarginal v' i := by
      rw [sum_four_fin7]
      linarith
    have hcard03 : (({0, 1, 2, 3} : Finset (Fin 7)).card : ℝ) = 4 := by
      rw [show ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 by decide]
      norm_num
    have htot4 : (({0, 1, 2, 3} : Finset (Fin 7)).card : ℝ) * (7 / 9 : ℝ) ≤
        ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 7)), (colorMarginal u' i + colorMarginal v' i) := by
      rw [hcard03, Finset.sum_add_distrib]
      linarith
    obtain ⟨i, -, hi⟩ := exists_ge_of_card_mul_le_sum (by decide) htot4
    refine ⟨σ i, ?_⟩
    rw [← colorMarginal_perm u σ i, ← colorMarginal_perm v σ i]
    exact hi
  have h1 : ∀ R : Finset (Fin 7), R.card ≤ 1 → a R = 0 ∧ b R = 0 := fun R hR ↦
    hsol.eq_zero_of_card_le_of_add_lt_inv (t := 1) (by norm_num) (fun i ↦ by linarith [hm i]) hR
  by_cases hb2 : ∃ R : Finset (Fin 7), R.card = 2 ∧ 0 < b R
  · obtain ⟨R₂, hR₂, hbR₂⟩ := hb2
    have ha3 : ∀ R : Finset (Fin 7), 0 < a R → 3 ≤ R.card := by
      intro R haR
      by_contra hlt
      by_cases h2 : R.card = 2
      · exact prop5_no_cross_pairs hsol hm h2 hR₂ haR hbR₂
      · have hle1 : R.card ≤ 1 := by omega
        linarith [(h1 R hle1).1]
    obtain ⟨i, hi⟩ := hmain b a hsol.swap (fun i ↦ by linarith [hm i]) ha3
    exact ⟨i, by linarith⟩
  · push Not at hb2
    have hb3 : ∀ R : Finset (Fin 7), 0 < b R → 3 ≤ R.card := by
      intro R hbR
      by_contra hlt
      by_cases h2 : R.card = 2
      · linarith [hb2 R h2]
      · have hle1 : R.card ≤ 1 := by omega
        linarith [(h1 R hle1).2]
    exact hmain a b hsol hm hb3

/-- Exact evaluation for seven colors: $g^*(7) = \frac{7}{9}$. -/
theorem bipartiteAsymptoticMonoTouch_seven : bipartiteAsymptoticMonoTouch 7 = 7 / 9 :=
  le_antisymm bipartiteAsymptoticMonoTouch_seven_le le_bipartiteAsymptoticMonoTouch_seven

/-! ### Eight Colors: $g^*(8) = \frac{13}{18}$ -/

/-- Upper bound for eight colors: $g^*(8) \le \frac{13}{18}$, witnessed by a 3-column, 4-row
coloring solution. -/
theorem bipartiteAsymptoticMonoTouch_eight_le : bipartiteAsymptoticMonoTouch 8 ≤ 13 / 18 := by
  let L₁ : List (Finset (Fin 8) × ℝ) :=
    [({0, 2, 4}, 7 / 18), ({1, 3, 5}, 7 / 18), ({6, 7}, 2 / 9)]
  let L₂ : List (Finset (Fin 8) × ℝ) :=
    [({0, 1, 6}, 1 / 3), ({2, 3, 6}, 1 / 6), ({2, 3, 7}, 1 / 6), ({4, 5, 7}, 1 / 3)]
  have hsol : IsColoringSolution (listWeight L₁) (listWeight L₂) := by
    refine isColoringSolution_listWeight ?_ ?_ (by norm_num [L₁]) (by norm_num [L₂]) ?_
    · intro p hp
      simp only [L₁, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · intro p hp
      simp only [L₂, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    · intro p hp q hq
      simp only [L₁, L₂, List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
        exact Finset.not_disjoint_iff.mpr (by first
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
          | exact ⟨3, by decide, by decide⟩
          | exact ⟨4, by decide, by decide⟩
          | exact ⟨5, by decide, by decide⟩
          | exact ⟨6, by decide, by decide⟩
          | exact ⟨7, by decide, by decide⟩)
  refine bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ ?_
  rw [colorMarginal_listWeight, colorMarginal_listWeight]
  fin_cases i <;> norm_num [L₁, L₂]

private lemma prop6_no_cross_pairs {a b : Finset (Fin 8) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 8, colorMarginal a i + colorMarginal b i ≤ 13 / 18)
    {R₁ R₂ : Finset (Fin 8)} (h1 : R₁.card = 2) (h2 : R₂.card = 2)
    (ha : 0 < a R₁) (hb : 0 < b R₂) : False := by
  have hnd : ¬ Disjoint R₁ R₂ := fun hdisj ↦ by
    rcases (isColoringSolution_iff.mp hsol).2.2.2.2 R₁ R₂ hdisj with h0 | h0 <;> linarith
  have hb_sum : 1 ≤ ∑ i ∈ R₁, colorMarginal b i := hsol.one_le_sum_colorMarginal_right_of_pos ha
  have ha_sum : 1 ≤ ∑ i ∈ R₂, colorMarginal a i := hsol.one_le_sum_colorMarginal_left_of_pos hb
  by_cases heq : R₁ = R₂
  · subst heq
    have hsum : 2 ≤ ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) := by
      rw [Finset.sum_add_distrib]
      linarith
    have hle : ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) ≤ 2 * (13 / 18 : ℝ) := by
      calc
        ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) ≤ ∑ _i ∈ R₁, (13 / 18 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hm i
        _ = 2 * (13 / 18 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, h1]; norm_num
    linarith
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨y, hyx, rfl⟩ := exists_other_of_card_two h1 hx1
    obtain ⟨z, hzx, rfl⟩ := exists_other_of_card_two h2 hx2
    have hyz : y ≠ z := fun h ↦ heq (by rw [h])
    rw [Finset.sum_pair hyx.symm] at hb_sum
    rw [Finset.sum_pair hzx.symm] at ha_sum
    have hge : 23 / 18 ≤ colorMarginal b y + colorMarginal a z := by linarith [hm x]
    have hmax_le : colorMarginal b y + colorMarginal a z ≤
        ∑ i ∈ ({y, z} : Finset (Fin 8)), max (colorMarginal a i) (colorMarginal b i) := by
      rw [Finset.sum_pair hyz]
      linarith [le_max_right (colorMarginal a y) (colorMarginal b y),
        le_max_left (colorMarginal a z) (colorMarginal b z)]
    have hcor := (sum_min_and_sum_max_subset_bounds (S := ({y, z} : Finset (Fin 8)))
      (c := colorMarginal a) (d := colorMarginal b) (k := 13 / 18)
      (Finset.insert_nonempty y {z})
      (fun i ↦ hsol.colorMarginal_nonneg_left i)
      (fun i ↦ hsol.colorMarginal_nonneg_right i)
      hm hsol.one_le_sum_mul_colorMarginal).2.2
    rw [Finset.card_pair hyz] at hcor
    have hsqrt : Real.sqrt ((8 : ℝ) * (13 / 18 : ℝ) ^ 2 / (4 * (2 : ℝ)) - 1 / (2 : ℝ)) < 5 / 18 :=
      sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    linarith

private lemma prop6_unique_pair {a b : Finset (Fin 8) → ℝ}
    (hsol : IsColoringSolution a b)
    (hm : ∀ i : Fin 8, colorMarginal a i + colorMarginal b i ≤ 13 / 18)
    {R₁ R₂ : Finset (Fin 8)} (h1 : R₁.card = 2) (h2 : R₂.card = 2)
    (ha1 : 0 < a R₁) (ha2 : 0 < a R₂) : R₁ = R₂ := by
  by_contra hne
  have hb1 : 1 ≤ ∑ i ∈ R₁, colorMarginal b i := hsol.one_le_sum_colorMarginal_right_of_pos ha1
  have hb2 : 1 ≤ ∑ i ∈ R₂, colorMarginal b i := hsol.one_le_sum_colorMarginal_right_of_pos ha2
  by_cases hdisj : Disjoint R₁ R₂
  · have hcard : (R₁ ∪ R₂).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, h1, h2]
    have hsum_ge : 2 ≤ ∑ i ∈ R₁ ∪ R₂, colorMarginal b i := by
      rw [Finset.sum_union hdisj]
      linarith
    have hcor := sum_subset_le_of_sum_mul_ge_one (S := R₁ ∪ R₂)
      (c := colorMarginal b) (d := colorMarginal a) (k := 13 / 18)
      (Finset.card_pos.mp (by omega))
      (fun i ↦ hsol.colorMarginal_nonneg_right i)
      (fun i ↦ by linarith [hm i]) hsol.swap.one_le_sum_mul_colorMarginal
    rw [hcard] at hcor
    have hsqrt : Real.sqrt ((8 : ℝ) * (13 / 18 : ℝ) ^ 2 / (4 * (4 : ℝ)) - 1 / (4 : ℝ)) < 5 / 36 :=
      sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    linarith
  · obtain ⟨hinter, hsdiff, hunion⟩ := card_inter_sdiff_of_card_two_ne h1 h2 hne hdisj
    have hsame := sum_union_mul_le_same (c := colorMarginal b) (d := colorMarginal a)
      (k := 13 / 18) (h1.trans h2.symm) hne
      (fun i _ ↦ hsol.colorMarginal_nonneg_right i)
      (fun i _ ↦ by linarith [hm i])
      (by rw [h1]; norm_num) hb1 hb2
    have hbound_union : ∑ i ∈ R₁ ∪ R₂, colorMarginal b i * colorMarginal a i ≤ 1321 / 3888 := by
      rw [hinter, hsdiff] at hsame
      norm_num at hsame ⊢
      exact hsame
    have hcompl : ∑ i ∈ (R₁ ∪ R₂)ᶜ, colorMarginal b i * colorMarginal a i ≤ 845 / 1296 := by
      have h := sum_compl_mul_le hsol hm (R₁ ∪ R₂)
      rw [hunion] at h
      exact h.trans (by norm_num)
    have htotal : 1 ≤ ∑ i : Fin 8, colorMarginal b i * colorMarginal a i :=
      hsol.swap.one_le_sum_mul_colorMarginal
    rw [← Finset.sum_add_sum_compl (R₁ ∪ R₂)] at htotal
    linarith

/-- Lower bound for eight colors: $\frac{13}{18} \le g^*(8)$. -/
theorem le_bipartiteAsymptoticMonoTouch_eight : 13 / 18 ≤ bipartiteAsymptoticMonoTouch 8 := by
  refine le_bipartiteAsymptoticMonoTouch_of_le_imp (by norm_num) fun a b hsol hm ↦ ?_
  have hmain : ∀ (u v : Finset (Fin 8) → ℝ), IsColoringSolution u v →
      (∀ i : Fin 8, colorMarginal u i + colorMarginal v i ≤ 13 / 18) →
      (∀ R : Finset (Fin 8), 0 < v R → 3 ≤ R.card) →
      ∃ i : Fin 8, 13 / 18 ≤ colorMarginal u i + colorMarginal v i := by
    intro u v hsuv hmuv hv3
    have hu1 : ∀ R : Finset (Fin 8), R.card ≤ 1 → u R = 0 := fun R hR ↦
      (hsuv.eq_zero_of_card_le_of_add_lt_inv (t := 1) (by norm_num)
        (fun i ↦ by linarith [hmuv i]) hR).1
    have hv_sum : 3 ≤ ∑ i : Fin 8, colorMarginal v i :=
      three_le_sum_colorMarginal_of_card_ge_three hsuv hv3
    have hu_sum_le : ∑ i : Fin 8, colorMarginal u i ≤ 25 / 9 := by
      have htot : ∑ i : Fin 8, (colorMarginal u i + colorMarginal v i) ≤ 52 / 9 := by
        calc
          ∑ i : Fin 8, (colorMarginal u i + colorMarginal v i) ≤ ∑ _i : Fin 8, (13 / 18 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hmuv i
          _ = 52 / 9 := by norm_num
      rw [Finset.sum_add_distrib] at htot
      linarith
    obtain ⟨hsplit_eq, hsplit_le⟩ := split_pair_and_ge_three hsuv hu1
    have hpairs_ge :
        2 / 9 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 8) ↦ R.card = 2), u R := by
      linarith
    have hex : ∃ R₀ : Finset (Fin 8), R₀.card = 2 ∧ 0 < u R₀ := by
      by_contra h
      push Not at h
      have h0 : ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 8) ↦ R.card = 2), u R = 0 :=
        Finset.sum_eq_zero fun R hR ↦ le_antisymm (h R (Finset.mem_filter.mp hR).2)
          ((isColoringSolution_iff.mp hsuv).1 R).1
      linarith
    obtain ⟨R₀, hR₀, huR₀⟩ := hex
    have huniq : ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 8) ↦ R.card = 2), u R = u R₀ := by
      rw [Finset.sum_eq_single R₀]
      · intro R hR hne
        have hR2 : R.card = 2 := (Finset.mem_filter.mp hR).2
        rcases lt_or_eq_of_le ((isColoringSolution_iff.mp hsuv).1 R).1 with hpos | h0
        · exact False.elim (hne (prop6_unique_pair hsuv hmuv hR2 hR₀ hpos huR₀))
        · exact h0.symm
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR₀⟩))
    have huR₀_ge : 2 / 9 ≤ u R₀ := by linarith
    have hu_R₀_ge : 4 / 9 ≤ ∑ i ∈ R₀, colorMarginal u i := by
      have hterm : ∀ i ∈ R₀, 2 / 9 ≤ colorMarginal u i := by
        intro i hi
        rw [colorMarginal_def]
        calc
          (2 / 9 : ℝ) ≤ u R₀ := huR₀_ge
          _ ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 8) ↦ i ∈ R), u R :=
            Finset.single_le_sum (fun R _ ↦ ((isColoringSolution_iff.mp hsuv).1 R).1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      calc
        (4 / 9 : ℝ) = ∑ _i ∈ R₀, (2 / 9 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hR₀]; norm_num
        _ ≤ ∑ i ∈ R₀, colorMarginal u i := Finset.sum_le_sum hterm
    have hv_R₀_ge : 1 ≤ ∑ i ∈ R₀, colorMarginal v i :=
      hsuv.one_le_sum_colorMarginal_right_of_pos huR₀
    have htot : (R₀.card : ℝ) * (13 / 18 : ℝ) ≤
        ∑ i ∈ R₀, (colorMarginal u i + colorMarginal v i) := by
      rw [Finset.sum_add_distrib, hR₀]
      norm_num
      linarith
    obtain ⟨i, -, hi⟩ := exists_ge_of_card_mul_le_sum (Finset.card_pos.mp (by omega)) htot
    exact ⟨i, hi⟩
  have h1 : ∀ R : Finset (Fin 8), R.card ≤ 1 → a R = 0 ∧ b R = 0 := fun R hR ↦
    hsol.eq_zero_of_card_le_of_add_lt_inv (t := 1) (by norm_num) (fun i ↦ by linarith [hm i]) hR
  by_cases hb2 : ∃ R : Finset (Fin 8), R.card = 2 ∧ 0 < b R
  · obtain ⟨R₂, hR₂, hbR₂⟩ := hb2
    have ha3 : ∀ R : Finset (Fin 8), 0 < a R → 3 ≤ R.card := by
      intro R haR
      by_contra hlt
      by_cases h2 : R.card = 2
      · exact prop6_no_cross_pairs hsol hm h2 hR₂ haR hbR₂
      · have hle1 : R.card ≤ 1 := by omega
        linarith [(h1 R hle1).1]
    obtain ⟨i, hi⟩ := hmain b a hsol.swap (fun i ↦ by linarith [hm i]) ha3
    exact ⟨i, by linarith⟩
  · push Not at hb2
    have hb3 : ∀ R : Finset (Fin 8), 0 < b R → 3 ≤ R.card := by
      intro R hbR
      by_contra hlt
      by_cases h2 : R.card = 2
      · linarith [hb2 R h2]
      · have hle1 : R.card ≤ 1 := by omega
        linarith [(h1 R hle1).2]
    exact hmain a b hsol hm hb3

/-- Exact evaluation for eight colors: $g^*(8) = \frac{13}{18}$. -/
theorem bipartiteAsymptoticMonoTouch_eight : bipartiteAsymptoticMonoTouch 8 = 13 / 18 :=
  le_antisymm bipartiteAsymptoticMonoTouch_eight_le le_bipartiteAsymptoticMonoTouch_eight

end Papers.arxiv_2410_19076

end
