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
public import Papers.arxiv_2410_19076.TargetInequalities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_19076.AreaBounds

/-!
# Exact Asymptotic Extremal Value $g^*(t^2 - 1) = \frac{1}{t} - \frac{1}{t^2} + \frac{1}{t - 1}$

Formalizes the exact determination of $g^*(t^2 - 1)$ for all integers $t \ge 3$ under standard
Lean axioms, via the explicit two-rectangle coloring solution for the upper bound and the
three-claim structural elimination argument for the matching lower bound.

## Main declarations

- **Upper bound construction**: `exists_sq_sub_one_coloringSolution` and
  `bipartiteAsymptoticMonoTouch_sq_sub_one_le`.
- **Structural elimination claims**: `thm6_claim1`, `thm6_claim2`, and `thm6_claim3`.
- **Lower bound and exact value**: `le_bipartiteAsymptoticMonoTouch_sq_sub_one`,
  `bipartiteAsymptoticMonoTouch_sq_sub_one`,
  `bipartiteAsymptoticMonoTouch_sq_sub_one_eq_target`, and
  `bipartiteAsymptoticMonoTouch_twentyfour`.

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 1, Theorem 6 (lines 92–94) and Section 6 (lines 1535–1996):
  - Two-rectangle construction (lines 1540, 1875–1885): `exists_sq_sub_one_coloringSolution`,
    `bipartiteAsymptoticMonoTouch_sq_sub_one_le`.
  - Concrete $t = 5$ case $g^*(24) = \frac{41}{100}$ (lines 1542–1870):
    `bipartiteAsymptoticMonoTouch_twentyfour`.
  - Claim 1 (lines 1889–1901): `thm6_claim1`.
  - Claim 2 (lines 1903–1927): `thm6_claim2`.
  - Claim 3 (lines 1929–1950): `thm6_claim3`.
  - Lower bound and Theorem 6 (lines 1952–1996): `le_bipartiteAsymptoticMonoTouch_sq_sub_one`,
    `bipartiteAsymptoticMonoTouch_sq_sub_one`,
    `bipartiteAsymptoticMonoTouch_sq_sub_one_eq_target`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19076

/-! ### Upper Bound Construction for $t^2 - 1$ Colors -/

private lemma sq_sub_one_eq_mul_add {t : ℕ} (ht : 2 ≤ t) :
    (t - 1) * t + (t - 1) = t ^ 2 - 1 := by
  have h1 : (t - 1) * t + (t - 1) = (t - 1) * (t + 1) := by ring
  have h2 : (t - 1) * (t + 1) + 1 = t ^ 2 := by
    zify [show 1 ≤ t by omega]
    ring
  omega

private def sqSubOneColorEquiv {t : ℕ} (ht : 2 ≤ t) :
    (Fin (t - 1) × Fin t) ⊕ Fin (t - 1) ≃ Fin (t ^ 2 - 1) where
  toFun
    | Sum.inl (c, j) =>
      ⟨c.1 * t + j.1, by
        have heq := sq_sub_one_eq_mul_add ht
        have hc : c.1 + 1 ≤ t - 1 := c.2
        have hmul : (c.1 + 1) * t ≤ (t - 1) * t := Nat.mul_le_mul_right t hc
        have hlt : c.1 * t + j.1 < (c.1 + 1) * t := by
          rw [Nat.add_mul, one_mul]
          exact Nat.add_lt_add_left j.2 (c.1 * t)
        omega⟩
    | Sum.inr k =>
      ⟨(t - 1) * t + k.1, by
        have heq := sq_sub_one_eq_mul_add ht
        have hk : k.1 < t - 1 := k.2
        omega⟩
  invFun x :=
    if h : x.1 < (t - 1) * t then
      Sum.inl (⟨x.1 / t, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
        ⟨x.1 % t, Nat.mod_lt x.1 (by omega)⟩)
    else
      Sum.inr ⟨x.1 - (t - 1) * t, by
        have heq := sq_sub_one_eq_mul_add ht
        have hx : x.1 < t ^ 2 - 1 := x.2
        omega⟩
  left_inv y := by
    rcases y with ⟨c, j⟩ | k
    · have hc : c.1 + 1 ≤ t - 1 := c.2
      have hmul : (c.1 + 1) * t ≤ (t - 1) * t := Nat.mul_le_mul_right t hc
      have hlt : c.1 * t + j.1 < (t - 1) * t := by
        have hstep : c.1 * t + j.1 < (c.1 + 1) * t := by
          rw [Nat.add_mul, one_mul]
          exact Nat.add_lt_add_left j.2 (c.1 * t)
        omega
      simp only [hlt, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      refine ⟨?_, ?_⟩
      · rw [mul_comm c.1 t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt j.2, add_zero]
      · rw [mul_comm c.1 t, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    · have hge : ¬ (t - 1) * t + k.1 < (t - 1) * t := by omega
      simp only [hge, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv x := by
    by_cases h : x.1 < (t - 1) * t
    · simp only [h, ↓reduceDIte, Fin.ext_iff]
      exact Nat.div_add_mod' x.1 t
    · simp only [h, ↓reduceDIte, Fin.ext_iff]
      omega

/-- For every `2 ≤ t`, there exists a valid coloring solution `(a, b)` on `t ^ 2 - 1` colors
whose column-plus-row marginal equals `squareMinusOneTarget t` on every color and whose
supported column and row color sets intersect in exact singletons. -/
theorem exists_sq_sub_one_coloringSolution {t : ℕ} (ht : 2 ≤ t) :
    ∃ a b : Finset (Fin (t ^ 2 - 1)) → ℝ,
      IsColoringSolution a b ∧
      (∀ i : Fin (t ^ 2 - 1),
        colorMarginal a i + colorMarginal b i = squareMinusOneTarget t) ∧
      (∀ R₁ R₂ : Finset (Fin (t ^ 2 - 1)),
        a R₁ ≠ 0 → b R₂ ≠ 0 → (R₁ ∩ R₂).card = 1) := by
  let e : (Fin (t - 1) × Fin t) ⊕ Fin (t - 1) ≃ Fin (t ^ 2 - 1) := sqSubOneColorEquiv ht
  let c₀ : Fin (t - 1) := ⟨0, by omega⟩
  let j₀ : Fin t := ⟨0, by omega⟩
  let colL : Fin (t - 1) → Finset (Fin (t ^ 2 - 1)) :=
    fun c ↦ Finset.univ.image fun j : Fin t ↦ e (Sum.inl (c, j))
  let colR : Finset (Fin (t ^ 2 - 1)) :=
    Finset.univ.image fun k : Fin (t - 1) ↦ e (Sum.inr k)
  let rowSet : Fin t × Fin (t - 1) → Finset (Fin (t ^ 2 - 1)) :=
    fun p ↦ (Finset.univ.image fun c : Fin (t - 1) ↦ e (Sum.inl (c, p.1))) ∪ {e (Sum.inr p.2)}
  have hmem_colL_inl : ∀ c c' j, e (Sum.inl (c', j)) ∈ colL c ↔ c' = c := by
    intro c c' j
    simp only [colL, Finset.mem_image, Finset.mem_univ, true_and, e.apply_eq_iff_eq,
      Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨_, hc, _⟩ ↦ hc.symm, fun h ↦ ⟨j, h.symm, rfl⟩⟩
  have hnotmem_colL_inr : ∀ c k, e (Sum.inr k) ∉ colL c := by
    intro c k hmem
    simp [colL] at hmem
  have hnotmem_colR_inl : ∀ c j, e (Sum.inl (c, j)) ∉ colR := by
    intro c j hmem
    simp [colR] at hmem
  have hmem_colR_inr : ∀ k, e (Sum.inr k) ∈ colR := by
    intro k
    simp [colR]
  have hmem_row_inl : ∀ (p : Fin t × Fin (t - 1)) c j,
      e (Sum.inl (c, j)) ∈ rowSet p ↔ j = p.1 := by
    intro p c j
    simp only [rowSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, e.apply_eq_iff_eq, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
      or_false]
    exact ⟨fun ⟨_, _, hj⟩ ↦ hj.symm, fun h ↦ ⟨c, rfl, h.symm⟩⟩
  have hmem_row_inr : ∀ (p : Fin t × Fin (t - 1)) k, e (Sum.inr k) ∈ rowSet p ↔ k = p.2 := by
    intro p k
    simp [rowSet]
  have hcolL_inj : Function.Injective colL := by
    intro c₁ c₂ h
    have hmem : e (Sum.inl (c₁, j₀)) ∈ colL c₂ := by
      rw [← h]
      exact (hmem_colL_inl c₁ c₁ j₀).mpr rfl
    exact (hmem_colL_inl c₂ c₁ j₀).mp hmem
  have hrow_inj : Function.Injective rowSet := by
    intro p₁ p₂ h
    have hj : p₁.1 = p₂.1 := by
      have hmem : e (Sum.inl (c₀, p₁.1)) ∈ rowSet p₂ := by
        rw [← h]
        exact (hmem_row_inl p₁ c₀ p₁.1).mpr rfl
      exact (hmem_row_inl p₂ c₀ p₁.1).mp hmem
    have hk : p₁.2 = p₂.2 := by
      have hmem : e (Sum.inr p₁.2) ∈ rowSet p₂ := by
        rw [← h]
        exact (hmem_row_inr p₁ p₁.2).mpr rfl
      exact (hmem_row_inr p₂ p₁.2).mp hmem
    exact Prod.ext hj hk
  have hinter_colL : ∀ c (p : Fin t × Fin (t - 1)),
      colL c ∩ rowSet p = {e (Sum.inl (c, p.1))} := by
    intro c p
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Finset.mem_inter, Finset.mem_singleton]
    rcases y with ⟨c', j'⟩ | k'
    · rw [hmem_colL_inl, hmem_row_inl, e.apply_eq_iff_eq, Sum.inl.injEq, Prod.mk.injEq]
    · simp [hnotmem_colL_inr]
  have hinter_colR : ∀ (p : Fin t × Fin (t - 1)), colR ∩ rowSet p = {e (Sum.inr p.2)} := by
    intro p
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Finset.mem_inter, Finset.mem_singleton]
    rcases y with ⟨c', j'⟩ | k'
    · simp [hnotmem_colR_inl]
    · simp [hmem_colR_inr, hmem_row_inr]
  let S_L : Finset (Finset (Fin (t ^ 2 - 1))) := Finset.univ.image colL
  let S_row : Finset (Finset (Fin (t ^ 2 - 1))) := Finset.univ.image rowSet
  let wL : ℝ := 1 / ((t : ℝ) - 1) - 1 / (t : ℝ) ^ 2
  let wR : ℝ := 1 / (t : ℝ) - 1 / (t : ℝ) ^ 2
  let wRow : ℝ := 1 / ((t : ℝ) * ((t : ℝ) - 1))
  let a : Finset (Fin (t ^ 2 - 1)) → ℝ :=
    fun R ↦ (if R = colR then wR else 0) + (if R ∈ S_L then wL else 0)
  let b : Finset (Fin (t ^ 2 - 1)) → ℝ :=
    fun R ↦ if R ∈ S_row then wRow else 0
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  have hcast_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have hwL_nonneg : 0 ≤ wL := by
    have hden : 0 < ((t : ℝ) - 1) * (t : ℝ) ^ 2 := mul_pos (by linarith) (by positivity)
    have heq : wL = ((t : ℝ) ^ 2 - (t : ℝ) + 1) / (((t : ℝ) - 1) * (t : ℝ) ^ 2) := by
      dsimp only [wL]
      field_simp [ht0, ht1]
      ring
    rw [heq]
    exact div_nonneg (by nlinarith) hden.le
  have hwR_nonneg : 0 ≤ wR := by
    have heq : wR = ((t : ℝ) - 1) / (t : ℝ) ^ 2 := by
      dsimp only [wR]
      field_simp [ht0]
    rw [heq]
    exact div_nonneg (by linarith) (by positivity)
  have hwRow_nonneg : 0 ≤ wRow := by
    dsimp only [wRow]
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  have hcard_SL : S_L.card = t - 1 := by
    rw [Finset.card_image_of_injective _ hcolL_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_Srow : S_row.card = t * (t - 1) := by
    rw [Finset.card_image_of_injective _ hrow_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hinter_card : ∀ R₁ R₂ : Finset (Fin (t ^ 2 - 1)),
      a R₁ ≠ 0 → b R₂ ≠ 0 → (R₁ ∩ R₂).card = 1 := by
    intro R₁ R₂ haR₁ hbR₂
    have hR₂ : R₂ ∈ S_row := by
      by_contra hnot
      exact hbR₂ (by simp [b, hnot])
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hR₂
    by_cases hR₁ : R₁ = colR
    · subst hR₁
      rw [hinter_colR p, Finset.card_singleton]
    · have hR₁L : R₁ ∈ S_L := by
        by_contra hnot
        exact haR₁ (by simp [a, hR₁, hnot])
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hR₁L
      rw [hinter_colL c p, Finset.card_singleton]
  have hsol : IsColoringSolution a b := by
    refine isColoringSolution_of_nonneg
      (fun R ↦ add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
      (fun R ↦ by dsimp only [b]; split_ifs <;> linarith) ?_ ?_ ?_
    · simp only [a, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, hcard_SL, hcast_sub]
      dsimp only [wR, wL]
      field_simp [ht0, ht1]
      ring
    · simp only [b, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, hcard_Srow, Nat.cast_mul, hcast_sub]
      dsimp only [wRow]
      field_simp [ht0, ht1]
    · intro R₁ R₂ hdisj
      by_contra h
      push Not at h
      have hcard1 := hinter_card R₁ R₂ h.1 h.2
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hcard1
      omega
  refine ⟨a, b, hsol, fun i ↦ ?_, hinter_card⟩
  obtain ⟨y, rfl⟩ := e.surjective i
  rw [colorMarginal_eq_sum_ite, colorMarginal_eq_sum_ite, squareMinusOneTarget_def]
  rcases y with ⟨c, j⟩ | k
  · have ha_i : (∑ R : Finset (Fin (t ^ 2 - 1)), if e (Sum.inl (c, j)) ∈ R then a R else 0) =
        wL := by
      have hterm : ∀ R : Finset (Fin (t ^ 2 - 1)),
          (if e (Sum.inl (c, j)) ∈ R then a R else 0) = if R = colL c then wL else 0 := by
        intro R
        by_cases hmem : e (Sum.inl (c, j)) ∈ R
        · have hneR : R ≠ colR := by
            rintro rfl
            exact hnotmem_colR_inl c j hmem
          by_cases hRL : R ∈ S_L
          · obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hRL
            have hceq : c = c' := (hmem_colL_inl c' c j).mp hmem
            subst hceq
            simp [a, hmem, hneR, hRL]
          · have hneL : R ≠ colL c := by
              rintro rfl
              exact hRL (Finset.mem_image_of_mem colL (Finset.mem_univ c))
            simp [a, hmem, hneR, hRL, hneL]
        · have hneL : R ≠ colL c := by
            rintro rfl
            exact hmem ((hmem_colL_inl c c j).mpr rfl)
          simp [hmem, hneL]
      simp [hterm]
    have hb_i : (∑ R : Finset (Fin (t ^ 2 - 1)), if e (Sum.inl (c, j)) ∈ R then b R else 0) =
        1 / (t : ℝ) := by
      have hfilt : Finset.univ.filter
          (fun R : Finset (Fin (t ^ 2 - 1)) ↦ e (Sum.inl (c, j)) ∈ R ∧ R ∈ S_row) =
          Finset.univ.image (fun k' : Fin (t - 1) ↦ rowSet (j, k')) := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S_row]
        constructor
        · rintro ⟨hmem, ⟨p, -, rfl⟩⟩
          have hj : j = p.1 := (hmem_row_inl p c j).mp hmem
          exact ⟨p.2, by rw [hj]⟩
        · rintro ⟨k', rfl⟩
          exact ⟨(hmem_row_inl (j, k') c j).mpr rfl, ⟨(j, k'), rfl⟩⟩
      have hsum : (∑ R : Finset (Fin (t ^ 2 - 1)), if e (Sum.inl (c, j)) ∈ R then b R else 0) =
          ∑ _R ∈ Finset.univ.filter
            (fun R : Finset (Fin (t ^ 2 - 1)) ↦ e (Sum.inl (c, j)) ∈ R ∧ R ∈ S_row), wRow := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        dsimp only [b]
        by_cases h1 : e (Sum.inl (c, j)) ∈ R <;> by_cases h2 : R ∈ S_row <;> simp [h1, h2]
      have hinj_k : Function.Injective (fun k' : Fin (t - 1) ↦ rowSet (j, k')) :=
        fun k₁ k₂ h ↦ congrArg Prod.snd (hrow_inj h)
      rw [hsum, hfilt, Finset.sum_const, nsmul_eq_mul,
        Finset.card_image_of_injective _ hinj_k, Finset.card_univ, Fintype.card_fin, hcast_sub]
      dsimp only [wRow]
      field_simp [ht0, ht1]
    rw [ha_i, hb_i]
    dsimp only [wL]
    ring
  · have ha_i : (∑ R : Finset (Fin (t ^ 2 - 1)), if e (Sum.inr k) ∈ R then a R else 0) = wR := by
      have hterm : ∀ R : Finset (Fin (t ^ 2 - 1)),
          (if e (Sum.inr k) ∈ R then a R else 0) = if R = colR then wR else 0 := by
        intro R
        by_cases hmem : e (Sum.inr k) ∈ R
        · have hnotL : R ∉ S_L := by
            intro hRL
            obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hRL
            exact hnotmem_colL_inr c' k hmem
          by_cases hEq : R = colR
          · subst hEq
            simp [a, hmem, hnotL]
          · simp [a, hmem, hEq, hnotL]
        · have hneR : R ≠ colR := by
            rintro rfl
            exact hmem (hmem_colR_inr k)
          simp [hmem, hneR]
      simp [hterm]
    have hb_i : (∑ R : Finset (Fin (t ^ 2 - 1)), if e (Sum.inr k) ∈ R then b R else 0) =
        1 / ((t : ℝ) - 1) := by
      have hfilt : Finset.univ.filter
          (fun R : Finset (Fin (t ^ 2 - 1)) ↦ e (Sum.inr k) ∈ R ∧ R ∈ S_row) =
          Finset.univ.image (fun j' : Fin t ↦ rowSet (j', k)) := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S_row]
        constructor
        · rintro ⟨hmem, ⟨p, -, rfl⟩⟩
          have hk : k = p.2 := (hmem_row_inr p k).mp hmem
          exact ⟨p.1, by rw [hk]⟩
        · rintro ⟨j', rfl⟩
          exact ⟨(hmem_row_inr (j', k) k).mpr rfl, ⟨(j', k), rfl⟩⟩
      have hsum : (∑ R : Finset (Fin (t ^ 2 - 1)), if e (Sum.inr k) ∈ R then b R else 0) =
          ∑ _R ∈ Finset.univ.filter
            (fun R : Finset (Fin (t ^ 2 - 1)) ↦ e (Sum.inr k) ∈ R ∧ R ∈ S_row), wRow := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        dsimp only [b]
        by_cases h1 : e (Sum.inr k) ∈ R <;> by_cases h2 : R ∈ S_row <;> simp [h1, h2]
      have hinj_j : Function.Injective (fun j' : Fin t ↦ rowSet (j', k)) :=
        fun j₁ j₂ h ↦ congrArg Prod.fst (hrow_inj h)
      rw [hsum, hfilt, Finset.sum_const, nsmul_eq_mul,
        Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
      dsimp only [wRow]
      field_simp [ht0, ht1]
    rw [ha_i, hb_i]

/-- Upper bound for `t ^ 2 - 1` colors (`3 ≤ t`):
`bipartiteAsymptoticMonoTouch (t ^ 2 - 1) ≤ 1 / t - 1 / t ^ 2 + 1 / (t - 1)`. -/
theorem bipartiteAsymptoticMonoTouch_sq_sub_one_le {t : ℕ} (ht : 3 ≤ t) :
    bipartiteAsymptoticMonoTouch (t ^ 2 - 1) ≤
      1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 + 1 / ((t : ℝ) - 1) := by
  obtain ⟨a, b, hsol, hmarg, _⟩ := exists_sq_sub_one_coloringSolution (by omega : 2 ≤ t)
  rw [← squareMinusOneTarget_def]
  exact bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ (hmarg i).le

/-! ### Structural Elimination Claims -/

private lemma sum_compl_mul_colorMarginal_le {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) {k : ℝ}
    (hle : ∀ i : Fin r, colorMarginal a i + colorMarginal b i ≤ k) (S : Finset (Fin r)) :
    ∑ i ∈ Sᶜ, colorMarginal a i * colorMarginal b i ≤
      ((r - S.card : ℕ) : ℝ) * (k ^ 2 / 4) := by
  have hle_sum : ∑ i ∈ Sᶜ, colorMarginal a i * colorMarginal b i ≤
      ∑ _i ∈ Sᶜ, (k ^ 2 / 4) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have ha0 := hsol.colorMarginal_nonneg_left i
    have hsum := hle i
    have hprod : colorMarginal a i * colorMarginal b i ≤
        colorMarginal a i * (k - colorMarginal a i) :=
      mul_le_mul_of_nonneg_left (by linarith) ha0
    have hsq : 0 ≤ (colorMarginal a i - k / 2) ^ 2 := sq_nonneg _
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin] at hle_sum
  exact hle_sum

private lemma card_union_sdiff_eq {ι : Type*} [DecidableEq ι] {R₁ R₂ : Finset ι} {m : ℕ}
    (hcard₁ : R₁.card = m) (hcard₂ : R₂.card = m) (hne : R₁ ≠ R₂) :
    1 ≤ (R₁ \ R₂).card ∧
    (R₁ ∩ R₂).card + (R₁ \ R₂).card = m ∧
    (R₁ \ R₂).card = m - (R₁ ∩ R₂).card ∧
    (R₁ ∪ R₂).card = (R₁ ∩ R₂).card + 2 * (R₁ \ R₂).card := by
  have hadd : (R₁ ∩ R₂).card + (R₁ \ R₂).card = m := by
    rw [Finset.card_inter_add_card_sdiff, hcard₁]
  have hq_pos : 1 ≤ (R₁ \ R₂).card := by
    have hne_sdiff : (R₁ \ R₂).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    exact hne_sdiff.card_pos
  have hunion : (R₁ ∪ R₂).card + (R₁ ∩ R₂).card = m + m := by
    rw [Finset.card_union_add_card_inter, hcard₁, hcard₂]
  exact ⟨hq_pos, hadd, by omega, by omega⟩

/-- For `3 ≤ t`, in any coloring solution on `t ^ 2 - 1` colors with
`colorMarginal a i + colorMarginal b i ≤ squareMinusOneTarget t` for all `i`, every color set
`R` of cardinality at most `t - 2` satisfies `a R = 0 ∧ b R = 0`. -/
theorem thm6_claim1 {t : ℕ} (ht : 3 ≤ t)
    {a b : Finset (Fin (t ^ 2 - 1)) → ℝ} (hsol : IsColoringSolution a b)
    (hle : ∀ i : Fin (t ^ 2 - 1),
      colorMarginal a i + colorMarginal b i ≤ squareMinusOneTarget t)
    {R : Finset (Fin (t ^ 2 - 1))} (hcard : R.card ≤ t - 2) :
    a R = 0 ∧ b R = 0 := by
  have hside : ∀ (u v : Finset (Fin (t ^ 2 - 1)) → ℝ), IsColoringSolution u v →
      (∀ i : Fin (t ^ 2 - 1), colorMarginal u i + colorMarginal v i ≤ squareMinusOneTarget t) →
      u R = 0 := by
    intro u v hsuv hleuv
    rcases Nat.eq_zero_or_pos R.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]
      exact hsuv.apply_empty_eq_zero.1
    · by_contra hne
      have hu_pos : 0 < u R :=
        lt_of_le_of_ne ((isColoringSolution_iff.mp hsuv).1 R).1 (Ne.symm hne)
      have hsum_v : 1 ≤ ∑ i ∈ R, colorMarginal v i :=
        hsuv.one_le_sum_colorMarginal_right_of_pos hu_pos
      have hk_le : squareMinusOneTarget t ≤ 2 / (R.card : ℝ) := by
        have h1 : squareMinusOneTarget t ≤ 2 / ((t - 2 : ℕ) : ℝ) :=
          squareMinusOneTarget_le_two_div_sub_two ht
        have h2 : 2 / ((t - 2 : ℕ) : ℝ) ≤ 2 / (R.card : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hcard)
        exact h1.trans h2
      have hR_bound : ∑ i ∈ R, colorMarginal u i * colorMarginal v i ≤
          squareMinusOneTarget t - 1 / (R.card : ℝ) := by
        have hlem := sum_mul_le_sub_inv_card (Finset.card_pos.mp hpos)
          (fun i _ ↦ hsuv.colorMarginal_nonneg_right i)
          (fun i _ ↦ by rw [add_comm]; exact hleuv i) hsum_v hk_le
        have hcomm : ∑ i ∈ R, colorMarginal u i * colorMarginal v i =
            ∑ i ∈ R, colorMarginal v i * colorMarginal u i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        linarith
      have hcompl := sum_compl_mul_colorMarginal_le hsuv hleuv R
      have hstrict := squareMinusOneTarget_claim_one_lt ht hpos hcard
      have htot := hsuv.one_le_sum_mul_colorMarginal
      have hsplit : ∑ i : Fin (t ^ 2 - 1), colorMarginal u i * colorMarginal v i =
          (∑ i ∈ R, colorMarginal u i * colorMarginal v i) +
            ∑ i ∈ Rᶜ, colorMarginal u i * colorMarginal v i :=
        (Finset.sum_add_sum_compl R _).symm
      linarith
  exact ⟨hside a b hsol hle, hside b a hsol.swap fun i ↦ by rw [add_comm]; exact hle i⟩

/-- For `3 ≤ t`, in any coloring solution on `t ^ 2 - 1` colors with
`colorMarginal a i + colorMarginal b i ≤ squareMinusOneTarget t` for all `i`, there do not
exist sets `R₁, R₂` of cardinality `t - 1` with `0 < a R₁` and `0 < b R₂`. -/
theorem thm6_claim2 {t : ℕ} (ht : 3 ≤ t)
    {a b : Finset (Fin (t ^ 2 - 1)) → ℝ} (hsol : IsColoringSolution a b)
    (hle : ∀ i : Fin (t ^ 2 - 1),
      colorMarginal a i + colorMarginal b i ≤ squareMinusOneTarget t) :
    ¬ ∃ R₁ R₂ : Finset (Fin (t ^ 2 - 1)),
      R₁.card = t - 1 ∧ R₂.card = t - 1 ∧ 0 < a R₁ ∧ 0 < b R₂ := by
  rintro ⟨R₁, R₂, hcard₁, hcard₂, ha_pos, hb_pos⟩
  have hnd : ¬ Disjoint R₁ R₂ := by
    intro hdisj
    rcases (isColoringSolution_iff.mp hsol).2.2.2.2 R₁ R₂ hdisj with ha0 | hb0 <;> linarith
  have hsum_b : 1 ≤ ∑ i ∈ R₁, colorMarginal b i :=
    hsol.one_le_sum_colorMarginal_right_of_pos ha_pos
  have hsum_a : 1 ≤ ∑ i ∈ R₂, colorMarginal a i :=
    hsol.one_le_sum_colorMarginal_left_of_pos hb_pos
  have hk_lt : squareMinusOneTarget t < 2 / ((t - 1 : ℕ) : ℝ) :=
    squareMinusOneTarget_lt_two_div_sub_one ht
  by_cases hEq : R₁ = R₂
  · subst hEq
    have hsum_ge : 2 ≤ ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) := by
      rw [Finset.sum_add_distrib]
      linarith
    have hsum_le : ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) ≤
        ((t - 1 : ℕ) : ℝ) * squareMinusOneTarget t := by
      calc
        ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) ≤
            ∑ _i ∈ R₁, squareMinusOneTarget t := Finset.sum_le_sum fun i _ ↦ hle i
        _ = ((t - 1 : ℕ) : ℝ) * squareMinusOneTarget t := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard₁]
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul_lt : ((t - 1 : ℕ) : ℝ) * squareMinusOneTarget t < 2 := by
      have hlt := (lt_div_iff₀ ht1_pos).mp hk_lt
      linarith
    linarith
  · obtain ⟨hq_pos, hadd, hq_eq, hunion_card⟩ := card_union_sdiff_eq hcard₁ hcard₂ hEq
    set p : ℕ := (R₁ ∩ R₂).card
    set q : ℕ := (R₁ \ R₂).card
    have hp_pos : 1 ≤ p := by
      obtain ⟨i, hi₁, hi₂⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hi₁, hi₂⟩⟩
    have hp_le : p ≤ t - 2 := by omega
    have hcross := sum_union_mul_le_cross (hcard₁.trans hcard₂.symm)
      (Finset.card_pos.mp hq_pos)
      (fun i _ ↦ hsol.colorMarginal_nonneg_right i)
      (fun i _ ↦ by rw [add_comm]; exact hle i)
      (by rwa [hcard₁]) hsum_b hsum_a
    have hcomm : ∑ i ∈ R₁ ∪ R₂, colorMarginal a i * colorMarginal b i =
        ∑ i ∈ R₁ ∪ R₂, colorMarginal b i * colorMarginal a i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hcompl := sum_compl_mul_colorMarginal_le hsol hle (R₁ ∪ R₂)
    have hrem_eq : t ^ 2 - 1 - (R₁ ∪ R₂).card = t ^ 2 - 1 - p - 2 * q := by omega
    have hstrict := squareMinusOneTarget_claim_two_lt ht hp_pos hp_le
    dsimp only at hcross hstrict
    rw [hrem_eq] at hcompl
    rw [← hq_eq] at hstrict
    have htot := hsol.one_le_sum_mul_colorMarginal
    have hsplit : ∑ i : Fin (t ^ 2 - 1), colorMarginal a i * colorMarginal b i =
        (∑ i ∈ R₁ ∪ R₂, colorMarginal a i * colorMarginal b i) +
          ∑ i ∈ (R₁ ∪ R₂)ᶜ, colorMarginal a i * colorMarginal b i :=
      (Finset.sum_add_sum_compl (R₁ ∪ R₂) _).symm
    linarith

/-- For `3 ≤ t`, in any coloring solution on `t ^ 2 - 1` colors with
`colorMarginal a i + colorMarginal b i ≤ squareMinusOneTarget t` for all `i`, there do not
exist distinct sets `R₁ ≠ R₂` of cardinality `t - 1` receiving positive weight on the same
side (`0 < a R₁ ∧ 0 < a R₂` or `0 < b R₁ ∧ 0 < b R₂`). -/
theorem thm6_claim3 {t : ℕ} (ht : 3 ≤ t)
    {a b : Finset (Fin (t ^ 2 - 1)) → ℝ} (hsol : IsColoringSolution a b)
    (hle : ∀ i : Fin (t ^ 2 - 1),
      colorMarginal a i + colorMarginal b i ≤ squareMinusOneTarget t) :
    ¬ ∃ R₁ R₂ : Finset (Fin (t ^ 2 - 1)),
      R₁.card = t - 1 ∧ R₂.card = t - 1 ∧ R₁ ≠ R₂ ∧
      ((0 < a R₁ ∧ 0 < a R₂) ∨ (0 < b R₁ ∧ 0 < b R₂)) := by
  have hside : ∀ (u v : Finset (Fin (t ^ 2 - 1)) → ℝ), IsColoringSolution u v →
      (∀ i : Fin (t ^ 2 - 1), colorMarginal u i + colorMarginal v i ≤ squareMinusOneTarget t) →
      ∀ R₁ R₂ : Finset (Fin (t ^ 2 - 1)),
        R₁.card = t - 1 → R₂.card = t - 1 → R₁ ≠ R₂ → 0 < u R₁ → 0 < u R₂ → False := by
    intro u v hsuv hleuv R₁ R₂ hcard₁ hcard₂ hne hu₁ hu₂
    obtain ⟨hq_pos, hadd, hq_eq, hunion_card⟩ := card_union_sdiff_eq hcard₁ hcard₂ hne
    set p : ℕ := (R₁ ∩ R₂).card
    set q : ℕ := (R₁ \ R₂).card
    have hp_le : p ≤ t - 2 := by omega
    have hsum₁ : 1 ≤ ∑ i ∈ R₁, colorMarginal v i :=
      hsuv.one_le_sum_colorMarginal_right_of_pos hu₁
    have hsum₂ : 1 ≤ ∑ i ∈ R₂, colorMarginal v i :=
      hsuv.one_le_sum_colorMarginal_right_of_pos hu₂
    have hk_lt : squareMinusOneTarget t < 2 / (R₁.card : ℝ) := by
      rw [hcard₁]
      exact squareMinusOneTarget_lt_two_div_sub_one ht
    have hsame := sum_union_mul_le_same (hcard₁.trans hcard₂.symm) hne
      (fun i _ ↦ hsuv.colorMarginal_nonneg_right i)
      (fun i _ ↦ by rw [add_comm]; exact hleuv i) hk_lt hsum₁ hsum₂
    have hcomm : ∑ i ∈ R₁ ∪ R₂, colorMarginal u i * colorMarginal v i =
        ∑ i ∈ R₁ ∪ R₂, colorMarginal v i * colorMarginal u i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hcompl := sum_compl_mul_colorMarginal_le hsuv hleuv (R₁ ∪ R₂)
    have hrem_eq : t ^ 2 - 1 - (R₁ ∪ R₂).card = t ^ 2 - 1 - p - 2 * q := by omega
    have hstrict := squareMinusOneTarget_claim_three_lt ht hp_le
    dsimp only at hsame hstrict
    rw [hrem_eq] at hcompl
    rw [← hq_eq] at hstrict
    have htot := hsuv.one_le_sum_mul_colorMarginal
    have hsplit : ∑ i : Fin (t ^ 2 - 1), colorMarginal u i * colorMarginal v i =
        (∑ i ∈ R₁ ∪ R₂, colorMarginal u i * colorMarginal v i) +
          ∑ i ∈ (R₁ ∪ R₂)ᶜ, colorMarginal u i * colorMarginal v i :=
      (Finset.sum_add_sum_compl (R₁ ∪ R₂) _).symm
    linarith
  rintro ⟨R₁, R₂, hcard₁, hcard₂, hne, ⟨ha₁, ha₂⟩ | ⟨hb₁, hb₂⟩⟩
  · exact hside a b hsol hle R₁ R₂ hcard₁ hcard₂ hne ha₁ ha₂
  · exact hside b a hsol.swap (fun i ↦ by rw [add_comm]; exact hle i) R₁ R₂ hcard₁ hcard₂ hne
      hb₁ hb₂

/-! ### Lower Bound and Main Theorem -/

private lemma exists_marginal_ge_of_right_card_ge {t : ℕ} (ht : 3 ≤ t)
    {a b : Finset (Fin (t ^ 2 - 1)) → ℝ} (hsol : IsColoringSolution a b)
    (hle : ∀ i : Fin (t ^ 2 - 1),
      colorMarginal a i + colorMarginal b i ≤ squareMinusOneTarget t)
    (hb_ge : ∀ R : Finset (Fin (t ^ 2 - 1)), 0 < b R → t ≤ R.card) :
    ∃ i : Fin (t ^ 2 - 1),
      squareMinusOneTarget t ≤ colorMarginal a i + colorMarginal b i := by
  have hsol' := isColoringSolution_iff.mp hsol
  have ht_real : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  have hcast_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  set k : ℝ := squareMinusOneTarget t
  have hb_card_sum : (t : ℝ) ≤ ∑ R : Finset (Fin (t ^ 2 - 1)), (R.card : ℝ) * b R := by
    calc
      (t : ℝ) = (t : ℝ) * ∑ R : Finset (Fin (t ^ 2 - 1)), b R := by rw [hsol'.2.2.2.1, mul_one]
      _ = ∑ R : Finset (Fin (t ^ 2 - 1)), (t : ℝ) * b R := Finset.mul_sum ..
      _ ≤ ∑ R : Finset (Fin (t ^ 2 - 1)), (R.card : ℝ) * b R := by
        refine Finset.sum_le_sum fun R _ ↦ ?_
        rcases eq_or_lt_of_le (hsol'.2.1 R).1 with h0 | hpos
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb_ge R hpos)) hpos.le
  have htotal_card : ∑ R : Finset (Fin (t ^ 2 - 1)), (R.card : ℝ) * (a R + b R) ≤
      ((t ^ 2 - 1 : ℕ) : ℝ) * k := by
    rw [← sum_add_colorMarginal_eq]
    calc
      ∑ i : Fin (t ^ 2 - 1), (colorMarginal a i + colorMarginal b i) ≤
          ∑ _i : Fin (t ^ 2 - 1), k := Finset.sum_le_sum fun i _ ↦ hle i
      _ = ((t ^ 2 - 1 : ℕ) : ℝ) * k := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have ha_card_le : ∑ R : Finset (Fin (t ^ 2 - 1)), (R.card : ℝ) * a R ≤
      ((t ^ 2 - 1 : ℕ) : ℝ) * k - (t : ℝ) := by
    have hsplit : ∑ R : Finset (Fin (t ^ 2 - 1)), (R.card : ℝ) * (a R + b R) =
        (∑ R : Finset (Fin (t ^ 2 - 1)), (R.card : ℝ) * a R) +
          ∑ R : Finset (Fin (t ^ 2 - 1)), (R.card : ℝ) * b R := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun R _ ↦ by ring
    linarith
  let S_eq : Finset (Finset (Fin (t ^ 2 - 1))) :=
    Finset.univ.filter fun R : Finset (Fin (t ^ 2 - 1)) ↦ R.card = t - 1
  let S_ge : Finset (Finset (Fin (t ^ 2 - 1))) :=
    Finset.univ.filter fun R : Finset (Fin (t ^ 2 - 1)) ↦ t ≤ R.card
  have ha_card_ge : ((t : ℝ) - 1) + ∑ R ∈ S_ge, a R ≤
      ∑ R : Finset (Fin (t ^ 2 - 1)), (R.card : ℝ) * a R := by
    have hpt : ∀ R : Finset (Fin (t ^ 2 - 1)),
        ((t : ℝ) - 1) * a R + (if t ≤ R.card then a R else 0) ≤ (R.card : ℝ) * a R := by
      intro R
      by_cases hge : t ≤ R.card
      · have hcr : (t : ℝ) ≤ (R.card : ℝ) := Nat.cast_le.mpr hge
        simp only [hge, ↓reduceIte]
        nlinarith [(hsol'.1 R).1]
      · simp only [hge, ↓reduceIte, add_zero]
        by_cases heq : R.card = t - 1
        · rw [heq, hcast_sub]
        · have ha0 : a R = 0 := (thm6_claim1 ht hsol hle (by omega)).1
          simp [ha0]
    have hsum := Finset.sum_le_sum fun R (_ : R ∈ Finset.univ) ↦ hpt R
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsol'.2.2.1, mul_one,
      ← Finset.sum_filter] at hsum
    exact hsum
  have hsum_part : (∑ R ∈ S_eq, a R) + ∑ R ∈ S_ge, a R = 1 := by
    rw [← hsol'.2.2.1, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    by_cases hge : t ≤ R.card
    · have hne : R.card ≠ t - 1 := by omega
      simp [hge, hne]
    · by_cases heq : R.card = t - 1
      · simp only [hge, ↓reduceIte, add_zero]
        simp [heq]
      · have ha0 : a R = 0 := (thm6_claim1 ht hsol hle (by omega)).1
        simp [hge, heq, ha0]
  have hsum_eq_ge : 1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 ≤ ∑ R ∈ S_eq, a R := by
    have hmul := squareMinusOneTarget_mul_sq_sub_one ht
    dsimp only [k] at ha_card_le
    linarith
  have hdiff_pos : 0 < 1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 := by
    have heq : 1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 = ((t : ℝ) - 1) / (t : ℝ) ^ 2 := by
      field_simp [ht0]
    rw [heq]
    exact div_pos (by linarith) (by positivity)
  have hex_pos : ∃ R₀ ∈ S_eq, 0 < a R₀ := by
    by_contra h
    push Not at h
    have hzero : ∑ R ∈ S_eq, a R ≤ 0 := Finset.sum_nonpos fun R hR ↦ h R hR
    linarith
  obtain ⟨R₀, hR₀_mem, hR₀_pos⟩ := hex_pos
  have hR₀_card : R₀.card = t - 1 := (Finset.mem_filter.mp hR₀_mem).2
  have hsum_single : ∑ R ∈ S_eq, a R = a R₀ := by
    refine Finset.sum_eq_single R₀ (fun R hR hne ↦ ?_) (fun hnot ↦ False.elim (hnot hR₀_mem))
    by_contra ha_ne
    have ha_pos : 0 < a R := lt_of_le_of_ne (hsol'.1 R).1 (Ne.symm ha_ne)
    exact thm6_claim3 ht hsol hle
      ⟨R₀, R, hR₀_card, (Finset.mem_filter.mp hR).2, hne.symm, Or.inl ⟨hR₀_pos, ha_pos⟩⟩
  have haR₀_ge : 1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 ≤ a R₀ := by
    linarith
  have hsum_a_R₀ : ((t - 1 : ℕ) : ℝ) * (1 / (t : ℝ) - 1 / (t : ℝ) ^ 2) ≤
      ∑ i ∈ R₀, colorMarginal a i := by
    calc
      ((t - 1 : ℕ) : ℝ) * (1 / (t : ℝ) - 1 / (t : ℝ) ^ 2) =
          ∑ _i ∈ R₀, (1 / (t : ℝ) - 1 / (t : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hR₀_card]
      _ ≤ ∑ i ∈ R₀, colorMarginal a i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hle_marg : a R₀ ≤ colorMarginal a i := by
          rw [colorMarginal_def]
          exact Finset.single_le_sum (fun R _ ↦ (hsol'.1 R).1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ R₀, hi⟩)
        exact haR₀_ge.trans hle_marg
  have hsum_b_R₀ : 1 ≤ ∑ i ∈ R₀, colorMarginal b i :=
    hsol.one_le_sum_colorMarginal_right_of_pos hR₀_pos
  have hsum_target : (R₀.card : ℝ) * k ≤
      ∑ i ∈ R₀, (colorMarginal a i + colorMarginal b i) := by
    have hmul_k : (R₀.card : ℝ) * k =
        ((t - 1 : ℕ) : ℝ) * (1 / (t : ℝ) - 1 / (t : ℝ) ^ 2) + 1 := by
      rw [hR₀_card, hcast_sub]
      dsimp only [k]
      rw [squareMinusOneTarget_def]
      field_simp [ht0, ht1]
    rw [Finset.sum_add_distrib]
    linarith
  have hR₀_ne : R₀.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hall
  push Not at hall
  have hlt_sum : ∑ i ∈ R₀, (colorMarginal a i + colorMarginal b i) < (R₀.card : ℝ) * k := by
    calc
      ∑ i ∈ R₀, (colorMarginal a i + colorMarginal b i) < ∑ _i ∈ R₀, k :=
        Finset.sum_lt_sum_of_nonempty hR₀_ne fun i _ ↦ hall i
      _ = (R₀.card : ℝ) * k := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Lower bound for `t ^ 2 - 1` colors (`3 ≤ t`):
`1 / t - 1 / t ^ 2 + 1 / (t - 1) ≤ bipartiteAsymptoticMonoTouch (t ^ 2 - 1)`. -/
theorem le_bipartiteAsymptoticMonoTouch_sq_sub_one {t : ℕ} (ht : 3 ≤ t) :
    1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 + 1 / ((t : ℝ) - 1) ≤
      bipartiteAsymptoticMonoTouch (t ^ 2 - 1) := by
  rw [← squareMinusOneTarget_def]
  have hpos : 0 < t ^ 2 - 1 := by
    have hsq : 9 ≤ t ^ 2 := by nlinarith
    omega
  refine le_bipartiteAsymptoticMonoTouch_of_le_imp hpos fun a b hsol hle ↦ ?_
  have hor : (∀ R : Finset (Fin (t ^ 2 - 1)), 0 < b R → t ≤ R.card) ∨
      (∀ R : Finset (Fin (t ^ 2 - 1)), 0 < a R → t ≤ R.card) := by
    by_contra h
    push Not at h
    obtain ⟨⟨R₂, hb₂, hlt₂⟩, ⟨R₁, ha₁, hlt₁⟩⟩ := h
    have hcard₁ : R₁.card = t - 1 := by
      by_contra hne
      have ha0 := (thm6_claim1 ht hsol hle (R := R₁) (by omega)).1
      linarith
    have hcard₂ : R₂.card = t - 1 := by
      by_contra hne
      have hb0 := (thm6_claim1 ht hsol hle (R := R₂) (by omega)).2
      linarith
    exact thm6_claim2 ht hsol hle ⟨R₁, R₂, hcard₁, hcard₂, ha₁, hb₂⟩
  rcases hor with hb_ge | ha_ge
  · exact exists_marginal_ge_of_right_card_ge ht hsol hle hb_ge
  · obtain ⟨i, hi⟩ := exists_marginal_ge_of_right_card_ge ht hsol.swap
      (fun i ↦ by rw [add_comm]; exact hle i) ha_ge
    exact ⟨i, by rw [add_comm]; exact hi⟩

/-- Exact asymptotic extremal value for `t ^ 2 - 1` colors (`3 ≤ t`):
`bipartiteAsymptoticMonoTouch (t ^ 2 - 1) = 1 / t - 1 / t ^ 2 + 1 / (t - 1)`. -/
theorem bipartiteAsymptoticMonoTouch_sq_sub_one {t : ℕ} (ht : 3 ≤ t) :
    bipartiteAsymptoticMonoTouch (t ^ 2 - 1) =
      1 / (t : ℝ) - 1 / (t : ℝ) ^ 2 + 1 / ((t : ℝ) - 1) :=
  le_antisymm (bipartiteAsymptoticMonoTouch_sq_sub_one_le ht)
    (le_bipartiteAsymptoticMonoTouch_sq_sub_one ht)

/-- Equivalent form of `bipartiteAsymptoticMonoTouch_sq_sub_one` written in terms of
`squareMinusOneTarget`. -/
theorem bipartiteAsymptoticMonoTouch_sq_sub_one_eq_target {t : ℕ} (ht : 3 ≤ t) :
    bipartiteAsymptoticMonoTouch (t ^ 2 - 1) = squareMinusOneTarget t := by
  rw [bipartiteAsymptoticMonoTouch_sq_sub_one ht, squareMinusOneTarget_def]

/-- Exact asymptotic extremal value for `24 = 5 ^ 2 - 1` colors:
`bipartiteAsymptoticMonoTouch 24 = 41 / 100`. -/
theorem bipartiteAsymptoticMonoTouch_twentyfour :
    bipartiteAsymptoticMonoTouch 24 = 41 / 100 := by
  have h := bipartiteAsymptoticMonoTouch_sq_sub_one (t := 5) (by norm_num)
  norm_num at h
  exact h

end Papers.arxiv_2410_19076

end
