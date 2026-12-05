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

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7: Universal Upper Bounds on $g^*(r)$

Formalizes Section 7 of Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*:
the general two-block rectangle-tiling construction giving universal upper bounds on $g^*(r)$ for
all $r \ge 1$ (Theorems 7 and 8, their exhaustiveness, and the $r = 28$ worked example).

## Main declarations

- **Two-block coloring construction**: `twoBlockColoringA`, `twoBlockColoringB`,
  `isColoringSolution_twoBlockColoring`, `twoBlockColoring_no_double_overlap`,
  `twoBlockColoring_add_marginal_eq`.
- **Section 7 universal upper bounds**: `bipartiteAsymptoticMonoTouch_le_of_sq_le_le_mul_succ`
  (Theorem 7), `bipartiteAsymptoticMonoTouch_twenty_eight_le` ($r = 28, t = 5$ example),
  `bipartiteAsymptoticMonoTouch_le_of_mul_succ_le_le_sq_succ` (Theorem 8), and
  `exists_universal_upper_bound_regime` (exhaustiveness of Theorems 7 and 8).

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 7, $r = 28$ example and construction (lines 2002–2108):
  `twoBlockColoringA`, `twoBlockColoringB`, `bipartiteAsymptoticMonoTouch_twenty_eight_le`.
- Section 7, Theorem 7 (lines 99–103, 2109–2129):
  `bipartiteAsymptoticMonoTouch_le_of_sq_le_le_mul_succ`.
- Section 7, Theorem 8 (lines 105–109, 2131–2150):
  `bipartiteAsymptoticMonoTouch_le_of_mul_succ_le_le_sq_succ`.
- Section 1 / Section 7 exhaustiveness remark (line 112):
  `exists_universal_upper_bound_regime`.
- Section 8 remark on Conjecture 1 holding for the constructions (line 2159):
  `twoBlockColoring_no_double_overlap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19076

/-! ### Pushforward Weights and Two-Block Rectangle-Tiling Solutions -/

private noncomputable def pushWeight {α : Type*} [Fintype α] {r : ℕ}
    (f : α → Finset (Fin r)) (w : α → ℝ) (R : Finset (Fin r)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ f x = R), w x

private lemma pushWeight_nonneg {α : Type*} [Fintype α] {r : ℕ}
    (f : α → Finset (Fin r)) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (R : Finset (Fin r)) :
    0 ≤ pushWeight f w R := by
  unfold pushWeight
  exact Finset.sum_nonneg fun x _ ↦ hw x

private lemma sum_pushWeight {α : Type*} [Fintype α] {r : ℕ}
    (f : α → Finset (Fin r)) (w : α → ℝ) :
    ∑ R : Finset (Fin r), pushWeight f w R = ∑ x : α, w x := by
  unfold pushWeight
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) w

private lemma colorMarginal_pushWeight {α : Type*} [Fintype α] {r : ℕ}
    (f : α → Finset (Fin r)) (w : α → ℝ) (i : Fin r) :
    colorMarginal (pushWeight f w) i = ∑ x ∈ Finset.univ.filter (fun x ↦ i ∈ f x), w x := by
  classical
  rw [colorMarginal_def]
  unfold pushWeight
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp
  · intro R₁ _ R₂ _ hne
    exact Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ hne (h1.symm.trans h2)

private lemma exists_of_pushWeight_pos {α : Type*} [Fintype α] {r : ℕ}
    {f : α → Finset (Fin r)} {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {R : Finset (Fin r)}
    (hpos : 0 < pushWeight f w R) : ∃ x : α, f x = R ∧ 0 < w x := by
  by_contra h
  push Not at h
  have hzero : pushWeight f w R = 0 := by
    unfold pushWeight
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    exact le_antisymm (h x hx.2) (hw x)
  linarith

private def twoBlockLeftColor {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (c : Fin p) (j : Fin h₁) : Fin r :=
  ⟨c.1 * h₁ + j.1, by
    have hlt : c.1 * h₁ + j.1 < p * h₁ := by nlinarith [c.2, j.2]
    omega⟩

private def twoBlockRightColor {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (d : Fin q) (k : Fin h₂) : Fin r :=
  ⟨p * h₁ + d.1 * h₂ + k.1, by
    have hlt : d.1 * h₂ + k.1 < q * h₂ := by nlinarith [d.2, k.2]
    omega⟩

private lemma twoBlockLeftColor_inj {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    {c₁ c₂ : Fin p} {j₁ j₂ : Fin h₁}
    (h : twoBlockLeftColor hr c₁ j₁ = twoBlockLeftColor hr c₂ j₂) :
    c₁ = c₂ ∧ j₁ = j₂ := by
  have hv : c₁.1 * h₁ + j₁.1 = c₂.1 * h₁ + j₂.1 := congrArg Fin.val h
  have hc : c₁.1 = c₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [j₁.2]
    · nlinarith [j₂.2]
  exact ⟨Fin.ext hc, Fin.ext (by nlinarith)⟩

private lemma twoBlockRightColor_inj {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    {d₁ d₂ : Fin q} {k₁ k₂ : Fin h₂}
    (h : twoBlockRightColor hr d₁ k₁ = twoBlockRightColor hr d₂ k₂) :
    d₁ = d₂ ∧ k₁ = k₂ := by
  have hv : d₁.1 * h₂ + k₁.1 = d₂.1 * h₂ + k₂.1 := by
    have := congrArg Fin.val h
    dsimp only [twoBlockRightColor] at this
    omega
  have hd : d₁.1 = d₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [k₁.2]
    · nlinarith [k₂.2]
  exact ⟨Fin.ext hd, Fin.ext (by nlinarith)⟩

private lemma twoBlockLeftColor_ne_rightColor {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (c : Fin p) (j : Fin h₁) (d : Fin q) (k : Fin h₂) :
    twoBlockLeftColor hr c j ≠ twoBlockRightColor hr d k := by
  intro h
  have hv : c.1 * h₁ + j.1 = p * h₁ + d.1 * h₂ + k.1 := congrArg Fin.val h
  have hlt : c.1 * h₁ + j.1 < p * h₁ := by nlinarith [c.2, j.2]
  omega

private lemma twoBlockColor_cases {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (i : Fin r) :
    (∃ c : Fin p, ∃ j : Fin h₁, i = twoBlockLeftColor hr c j) ∨
      (∃ d : Fin q, ∃ k : Fin h₂, i = twoBlockRightColor hr d k) := by
  by_cases hi : i.1 < p * h₁
  · left
    refine ⟨⟨i.1 / h₁, (Nat.div_lt_iff_lt_mul hh₁).mpr hi⟩, ⟨i.1 % h₁, Nat.mod_lt _ hh₁⟩, ?_⟩
    apply Fin.ext
    dsimp only [twoBlockLeftColor]
    have hdiv := Nat.div_add_mod i.1 h₁
    linarith [mul_comm (i.1 / h₁) h₁]
  · right
    have hsub : i.1 - p * h₁ < q * h₂ := by omega
    refine ⟨⟨(i.1 - p * h₁) / h₂, (Nat.div_lt_iff_lt_mul hh₂).mpr hsub⟩,
      ⟨(i.1 - p * h₁) % h₂, Nat.mod_lt _ hh₂⟩, ?_⟩
    apply Fin.ext
    dsimp only [twoBlockRightColor]
    have hdiv := Nat.div_add_mod (i.1 - p * h₁) h₂
    have hcomm : h₂ * ((i.1 - p * h₁) / h₂) = (i.1 - p * h₁) / h₂ * h₂ := mul_comm _ _
    omega

private def twoBlockColSet {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r) :
    Fin p ⊕ Fin q → Finset (Fin r)
  | Sum.inl c => Finset.univ.image (fun j : Fin h₁ ↦ twoBlockLeftColor hr c j)
  | Sum.inr d => Finset.univ.image (fun k : Fin h₂ ↦ twoBlockRightColor hr d k)

private def twoBlockRowBandLeft {h₁ h₂ : ℕ} (hh₂ : 0 < h₂) (m : Fin (h₁ * h₂)) : Fin h₁ :=
  ⟨m.1 / h₂, (Nat.div_lt_iff_lt_mul hh₂).mpr m.2⟩

private def twoBlockRowBandRight {h₁ h₂ : ℕ} (hh₁ : 0 < h₁) (m : Fin (h₁ * h₂)) : Fin h₂ :=
  ⟨m.1 / h₁, (Nat.div_lt_iff_lt_mul hh₁).mpr (lt_of_lt_of_eq m.2 (mul_comm h₁ h₂))⟩

private def twoBlockRowSet {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (m : Fin (h₁ * h₂)) : Finset (Fin r) :=
  Finset.univ.image (fun c : Fin p ↦ twoBlockLeftColor hr c (twoBlockRowBandLeft hh₂ m)) ∪
    Finset.univ.image (fun d : Fin q ↦ twoBlockRightColor hr d (twoBlockRowBandRight hh₁ m))

private lemma twoBlockColSet_inter_rowSet_inl {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (c : Fin p) (m : Fin (h₁ * h₂)) :
    twoBlockColSet hr (Sum.inl c) ∩ twoBlockRowSet hr hh₁ hh₂ m =
      {twoBlockLeftColor hr c (twoBlockRowBandLeft hh₂ m)} := by
  ext i
  simp only [twoBlockColSet, twoBlockRowSet, Finset.mem_inter, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, rfl⟩, ⟨c', hc'⟩ | ⟨d, hd⟩⟩
    · obtain ⟨rfl, rfl⟩ := twoBlockLeftColor_inj hr hc'.symm
      rfl
    · exact False.elim (twoBlockLeftColor_ne_rightColor hr c j d _ hd.symm)
  · rintro rfl
    exact ⟨⟨twoBlockRowBandLeft hh₂ m, rfl⟩, Or.inl ⟨c, rfl⟩⟩

private lemma twoBlockColSet_inter_rowSet_inr {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (d : Fin q) (m : Fin (h₁ * h₂)) :
    twoBlockColSet hr (Sum.inr d) ∩ twoBlockRowSet hr hh₁ hh₂ m =
      {twoBlockRightColor hr d (twoBlockRowBandRight hh₁ m)} := by
  ext i
  simp only [twoBlockColSet, twoBlockRowSet, Finset.mem_inter, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨k, rfl⟩, ⟨c, hc⟩ | ⟨d', hd'⟩⟩
    · exact False.elim (twoBlockLeftColor_ne_rightColor hr c _ d k hc)
    · obtain ⟨rfl, rfl⟩ := twoBlockRightColor_inj hr hd'.symm
      rfl
  · rintro rfl
    exact ⟨⟨twoBlockRowBandRight hh₁ m, rfl⟩, Or.inr ⟨d, rfl⟩⟩

private lemma card_filter_div_left {h₁ h₂ : ℕ} (hh₂ : 0 < h₂) (j : Fin h₁) :
    (Finset.univ.filter (fun m : Fin (h₁ * h₂) ↦ twoBlockRowBandLeft hh₂ m = j)).card = h₂ := by
  have hbij :
      Finset.univ.filter (fun m : Fin (h₁ * h₂) ↦ twoBlockRowBandLeft hh₂ m = j) =
        Finset.univ.image (fun s : Fin h₂ ↦
          (⟨j.1 * h₂ + s.1, by nlinarith [j.2, s.2]⟩ : Fin (h₁ * h₂))) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      twoBlockRowBandLeft, Fin.ext_iff]
    constructor
    · intro hm
      refine ⟨⟨m.1 % h₂, Nat.mod_lt _ hh₂⟩, ?_⟩
      dsimp only
      have hdiv := Nat.div_add_mod m.1 h₂
      have hcomm : h₂ * (m.1 / h₂) = m.1 / h₂ * h₂ := mul_comm _ _
      rw [← hm]
      omega
    · rintro ⟨s, hs⟩
      rw [← hs]
      have hmul : (j.1 * h₂ + s.1) / h₂ = j.1 + s.1 / h₂ := by
        rw [add_comm, Nat.add_mul_div_right _ _ hh₂, add_comm]
      rw [hmul, Nat.div_eq_of_lt s.2, add_zero]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro s₁ s₂ hs
    have hv : j.1 * h₂ + s₁.1 = j.1 * h₂ + s₂.1 := congrArg Fin.val hs
    exact Fin.ext (by omega)

private lemma card_filter_div_right {h₁ h₂ : ℕ} (hh₁ : 0 < h₁) (k : Fin h₂) :
    (Finset.univ.filter (fun m : Fin (h₁ * h₂) ↦ twoBlockRowBandRight hh₁ m = k)).card = h₁ := by
  have hbij :
      Finset.univ.filter (fun m : Fin (h₁ * h₂) ↦ twoBlockRowBandRight hh₁ m = k) =
        Finset.univ.image (fun s : Fin h₁ ↦
          (⟨k.1 * h₁ + s.1, by nlinarith [k.2, s.2]⟩ : Fin (h₁ * h₂))) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      twoBlockRowBandRight, Fin.ext_iff]
    constructor
    · intro hm
      refine ⟨⟨m.1 % h₁, Nat.mod_lt _ hh₁⟩, ?_⟩
      dsimp only
      have hdiv := Nat.div_add_mod m.1 h₁
      have hcomm : h₁ * (m.1 / h₁) = m.1 / h₁ * h₁ := mul_comm _ _
      rw [← hm]
      omega
    · rintro ⟨s, hs⟩
      rw [← hs]
      have hmul : (k.1 * h₁ + s.1) / h₁ = k.1 + s.1 / h₁ := by
        rw [add_comm, Nat.add_mul_div_right _ _ hh₁, add_comm]
      rw [hmul, Nat.div_eq_of_lt s.2, add_zero]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro s₁ s₂ hs
    have hv : k.1 * h₁ + s₁.1 = k.1 * h₁ + s₂.1 := congrArg Fin.val hs
    exact Fin.ext (by omega)

/-- Column-weight distribution `a : Finset (Fin r) → ℝ` of the two-block rectangle tiling with `p`
columns of width `w₁` (each split into `h₁` equal rows) and `q` columns of width `w₂` (each split
into `h₂` equal rows), where `p * h₁ + q * h₂ = r`. -/
noncomputable def twoBlockColoringA {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (w₁ w₂ : ℝ) : Finset (Fin r) → ℝ :=
  pushWeight (twoBlockColSet hr) (Sum.elim (fun _ ↦ w₁) (fun _ ↦ w₂))

/-- Row-weight distribution `b : Finset (Fin r) → ℝ` of the two-block rectangle tiling with `p`
columns subdivided into `h₁` bands and `q` columns subdivided into `h₂` bands. -/
noncomputable def twoBlockColoringB {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) : Finset (Fin r) → ℝ :=
  pushWeight (twoBlockRowSet hr hh₁ hh₂) (fun _ : Fin (h₁ * h₂) ↦ (1 : ℝ) / ((h₁ * h₂ : ℕ) : ℝ))

/-- The two-block rectangle tiling yields a valid coloring solution whenever the column widths
`w₁, w₂` are nonnegative and satisfy `p * w₁ + q * w₂ = 1`. -/
theorem isColoringSolution_twoBlockColoring {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : (p : ℝ) * w₁ + (q : ℝ) * w₂ = 1) :
    IsColoringSolution (twoBlockColoringA hr w₁ w₂) (twoBlockColoringB hr hh₁ hh₂) := by
  have hwA : ∀ x : Fin p ⊕ Fin q, 0 ≤ Sum.elim (fun _ ↦ w₁) (fun _ ↦ w₂) x := by
    rintro (c | d) <;> assumption
  have hwB : ∀ _ : Fin (h₁ * h₂), (0 : ℝ) ≤ 1 / ((h₁ * h₂ : ℕ) : ℝ) := fun _ ↦ by positivity
  refine isColoringSolution_of_nonneg
    (pushWeight_nonneg _ hwA) (pushWeight_nonneg _ hwB) ?_ ?_ ?_
  · rw [twoBlockColoringA, sum_pushWeight, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum]
  · rw [twoBlockColoringB, sum_pushWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hpos : ((h₁ * h₂ : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · intro R₁ R₂ hdisj
    by_contra hboth
    push Not at hboth
    have ha_pos : 0 < twoBlockColoringA hr w₁ w₂ R₁ :=
      lt_of_le_of_ne (pushWeight_nonneg _ hwA R₁) (Ne.symm hboth.1)
    have hb_pos : 0 < twoBlockColoringB hr hh₁ hh₂ R₂ :=
      lt_of_le_of_ne (pushWeight_nonneg _ hwB R₂) (Ne.symm hboth.2)
    obtain ⟨x, hx, _⟩ := exists_of_pushWeight_pos hwA ha_pos
    obtain ⟨m, hm, _⟩ := exists_of_pushWeight_pos hwB hb_pos
    rw [← hx, ← hm] at hdisj
    rcases x with c | d
    · have hinter := twoBlockColSet_inter_rowSet_inl hr hh₁ hh₂ c m
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj] at hinter
      exact (Finset.singleton_ne_empty _).symm hinter
    · have hinter := twoBlockColSet_inter_rowSet_inr hr hh₁ hh₂ d m
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj] at hinter
      exact (Finset.singleton_ne_empty _).symm hinter

/-- Every pair of positively weighted column and row sets in the two-block tiling intersects in a
single color (hence never in two or more colors). -/
theorem twoBlockColoring_no_double_overlap {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    ¬ ∃ R₁ R₂ : Finset (Fin r), 2 ≤ (R₁ ∩ R₂).card ∧
      0 < twoBlockColoringA hr w₁ w₂ R₁ ∧ 0 < twoBlockColoringB hr hh₁ hh₂ R₂ := by
  rintro ⟨R₁, R₂, hcard, ha, hb⟩
  have hwA : ∀ x : Fin p ⊕ Fin q, 0 ≤ Sum.elim (fun _ ↦ w₁) (fun _ ↦ w₂) x := by
    rintro (c | d) <;> assumption
  have hwB : ∀ _ : Fin (h₁ * h₂), (0 : ℝ) ≤ 1 / ((h₁ * h₂ : ℕ) : ℝ) := fun _ ↦ by positivity
  obtain ⟨x, hx, _⟩ := exists_of_pushWeight_pos hwA ha
  obtain ⟨m, hm, _⟩ := exists_of_pushWeight_pos hwB hb
  rw [← hx, ← hm] at hcard
  rcases x with c | d
  · rw [twoBlockColSet_inter_rowSet_inl, Finset.card_singleton] at hcard
    omega
  · rw [twoBlockColSet_inter_rowSet_inr, Finset.card_singleton] at hcard
    omega

/-- When `w₁ + 1 / h₁ = w₂ + 1 / h₂ = M`, every color in the two-block tiling has identical
touching sum `a_i + b_i = M`. -/
theorem twoBlockColoring_add_marginal_eq {p q h₁ h₂ r : ℕ} (hr : p * h₁ + q * h₂ = r)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {w₁ w₂ M : ℝ}
    (hM₁ : w₁ + 1 / (h₁ : ℝ) = M) (hM₂ : w₂ + 1 / (h₂ : ℝ) = M) (i : Fin r) :
    colorMarginal (twoBlockColoringA hr w₁ w₂) i +
      colorMarginal (twoBlockColoringB hr hh₁ hh₂) i = M := by
  have h1ne : (h₁ : ℝ) ≠ 0 := by positivity
  have h2ne : (h₂ : ℝ) ≠ 0 := by positivity
  rcases twoBlockColor_cases hr hh₁ hh₂ i with ⟨c, j, rfl⟩ | ⟨d, k, rfl⟩
  · have hA : colorMarginal (twoBlockColoringA hr w₁ w₂) (twoBlockLeftColor hr c j) = w₁ := by
      rw [twoBlockColoringA, colorMarginal_pushWeight]
      have hfilt : Finset.univ.filter (fun x : Fin p ⊕ Fin q ↦
          twoBlockLeftColor hr c j ∈ twoBlockColSet hr x) = {Sum.inl c} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases x with c' | d'
        · simp only [twoBlockColSet, Finset.mem_image, Finset.mem_univ, true_and,
            Sum.inl.injEq]
          constructor
          · rintro ⟨j', hj'⟩
            exact (twoBlockLeftColor_inj hr hj').1
          · rintro rfl
            exact ⟨j, rfl⟩
        · simp only [twoBlockColSet, Finset.mem_image, Finset.mem_univ, true_and,
            reduceCtorEq, iff_false, not_exists]
          intro k' hk'
          exact twoBlockLeftColor_ne_rightColor hr c j d' k' hk'.symm
      rw [hfilt, Finset.sum_singleton, Sum.elim_inl]
    have hB : colorMarginal (twoBlockColoringB hr hh₁ hh₂) (twoBlockLeftColor hr c j) =
        1 / (h₁ : ℝ) := by
      rw [twoBlockColoringB, colorMarginal_pushWeight]
      have hfilt : Finset.univ.filter (fun m : Fin (h₁ * h₂) ↦
          twoBlockLeftColor hr c j ∈ twoBlockRowSet hr hh₁ hh₂ m) =
          Finset.univ.filter (fun m : Fin (h₁ * h₂) ↦ twoBlockRowBandLeft hh₂ m = j) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoBlockRowSet,
          Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨c', hc'⟩ | ⟨d', hd'⟩)
          · exact (twoBlockLeftColor_inj hr hc').2
          · exact False.elim (twoBlockLeftColor_ne_rightColor hr c j d' _ hd'.symm)
        · intro hm
          exact Or.inl ⟨c, by rw [hm]⟩
      rw [hfilt, Finset.sum_const, card_filter_div_left hh₂ j, nsmul_eq_mul, Nat.cast_mul]
      field_simp
    rw [hA, hB, hM₁]
  · have hA : colorMarginal (twoBlockColoringA hr w₁ w₂) (twoBlockRightColor hr d k) = w₂ := by
      rw [twoBlockColoringA, colorMarginal_pushWeight]
      have hfilt : Finset.univ.filter (fun x : Fin p ⊕ Fin q ↦
          twoBlockRightColor hr d k ∈ twoBlockColSet hr x) = {Sum.inr d} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases x with c' | d'
        · simp only [twoBlockColSet, Finset.mem_image, Finset.mem_univ, true_and,
            reduceCtorEq, iff_false, not_exists]
          intro j' hj'
          exact twoBlockLeftColor_ne_rightColor hr c' j' d k hj'
        · simp only [twoBlockColSet, Finset.mem_image, Finset.mem_univ, true_and,
            Sum.inr.injEq]
          constructor
          · rintro ⟨k', hk'⟩
            exact (twoBlockRightColor_inj hr hk').1
          · rintro rfl
            exact ⟨k, rfl⟩
      rw [hfilt, Finset.sum_singleton, Sum.elim_inr]
    have hB : colorMarginal (twoBlockColoringB hr hh₁ hh₂) (twoBlockRightColor hr d k) =
        1 / (h₂ : ℝ) := by
      rw [twoBlockColoringB, colorMarginal_pushWeight]
      have hfilt : Finset.univ.filter (fun m : Fin (h₁ * h₂) ↦
          twoBlockRightColor hr d k ∈ twoBlockRowSet hr hh₁ hh₂ m) =
          Finset.univ.filter (fun m : Fin (h₁ * h₂) ↦ twoBlockRowBandRight hh₁ m = k) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoBlockRowSet,
          Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨c', hc'⟩ | ⟨d', hd'⟩)
          · exact False.elim (twoBlockLeftColor_ne_rightColor hr c' _ d k hc')
          · exact (twoBlockRightColor_inj hr hd').2
        · intro hm
          exact Or.inr ⟨d, by rw [hm]⟩
      rw [hfilt, Finset.sum_const, card_filter_div_right hh₁ k, nsmul_eq_mul, Nat.cast_mul]
      field_simp
    rw [hA, hB, hM₂]

/-! ### Section 7: Theorems 7 and 8 (Universal Upper Bounds) -/

/-- Universal upper bound in the lower regime: for `t ≥ 1` and `t^2 ≤ r ≤ t(t+1)`,
$g^*(r) \le \frac{2}{t} + \frac{1}{t+1} + \frac{r}{t(t+1)} - \frac{r}{t^2}$. -/
theorem bipartiteAsymptoticMonoTouch_le_of_sq_le_le_mul_succ {r t : ℕ}
    (ht : 0 < t) (h1 : t ^ 2 ≤ r) (h2 : r ≤ t * (t + 1)) :
    bipartiteAsymptoticMonoTouch r ≤
      2 / (t : ℝ) + 1 / ((t : ℝ) + 1) + (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) -
        (r : ℝ) / ((t : ℝ) ^ 2) := by
  let p : ℕ := t * (t + 1) - r
  let q : ℕ := r - t ^ 2
  have hpq_nat : p + q = t := by
    have hsq : t ^ 2 + t = t * (t + 1) := by ring
    omega
  have hr_eq : p * t + q * (t + 1) = r := by
    have hmul : p * t + q * (t + 1) = (p + q) * t + q := by ring
    rw [hmul, hpq_nat]
    have hsq : t * t = t ^ 2 := by ring
    omega
  have hp_cast : (p : ℝ) = (t : ℝ) * ((t : ℝ) + 1) - (r : ℝ) := by
    have h := Nat.cast_sub (R := ℝ) h2
    push_cast at h
    exact h
  have hq_cast : (q : ℝ) = (r : ℝ) - (t : ℝ) ^ 2 := by
    have h := Nat.cast_sub (R := ℝ) h1
    push_cast at h
    exact h
  let w₁ : ℝ := (p : ℝ) / ((t : ℝ) ^ 2) + (q : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))
  let w₂ : ℝ := w₁ + 1 / ((t : ℝ) * ((t : ℝ) + 1))
  let M : ℝ := 2 / (t : ℝ) + 1 / ((t : ℝ) + 1) + (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) -
    (r : ℝ) / ((t : ℝ) ^ 2)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hsum : (p : ℝ) * w₁ + (q : ℝ) * w₂ = 1 := by
    dsimp only [w₁, w₂]
    rw [hp_cast, hq_cast]
    field_simp
    ring
  have hM₁ : w₁ + 1 / (t : ℝ) = M := by
    dsimp only [w₁, M]
    rw [hp_cast, hq_cast]
    field_simp
    ring
  have hM₂ : w₂ + 1 / ((t + 1 : ℕ) : ℝ) = M := by
    rw [← hM₁]
    dsimp only [w₂]
    push_cast
    field_simp
    ring
  have hsol := isColoringSolution_twoBlockColoring hr_eq ht (Nat.succ_pos t) hw₁ hw₂ hsum
  refine bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ ?_
  exact (twoBlockColoring_add_marginal_eq hr_eq ht (Nat.succ_pos t) hM₁ hM₂ i).le

/-- Concrete specialization at `r = 28, t = 5`: the `(5, 5, 6, 6, 6)` two-block rectangle tiling
yields $g^*(28) \le \frac{19}{50}$. -/
theorem bipartiteAsymptoticMonoTouch_twenty_eight_le :
    bipartiteAsymptoticMonoTouch 28 ≤ 19 / 50 := by
  have h := bipartiteAsymptoticMonoTouch_le_of_sq_le_le_mul_succ (r := 28) (t := 5)
    (by omega) (by omega) (by omega)
  norm_num at h
  exact h

/-- Universal upper bound in the upper regime: for `t ≥ 1` and `t(t+1) ≤ r ≤ (t+1)^2`,
$g^*(r) \le \frac{2}{t+1} + \frac{1}{t} + \frac{r}{(t+1)^2} - \frac{r}{t(t+1)}$. -/
theorem bipartiteAsymptoticMonoTouch_le_of_mul_succ_le_le_sq_succ {r t : ℕ}
    (ht : 0 < t) (h1 : t * (t + 1) ≤ r) (h2 : r ≤ (t + 1) ^ 2) :
    bipartiteAsymptoticMonoTouch r ≤
      2 / ((t : ℝ) + 1) + 1 / (t : ℝ) + (r : ℝ) / (((t : ℝ) + 1) ^ 2) -
        (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) := by
  let p : ℕ := r - t * (t + 1)
  let q : ℕ := (t + 1) ^ 2 - r
  have hpq_nat : p + q = t + 1 := by
    have hsq : t * (t + 1) + (t + 1) = (t + 1) ^ 2 := by ring
    omega
  have hr_eq : p * (t + 1) + q * t = r := by
    have hmul : p * (t + 1) + q * t = p + (p + q) * t := by ring
    rw [hmul, hpq_nat]
    have hcomm : (t + 1) * t = t * (t + 1) := mul_comm _ _
    omega
  have hp_cast : (p : ℝ) = (r : ℝ) - (t : ℝ) * ((t : ℝ) + 1) := by
    have h := Nat.cast_sub (R := ℝ) h1
    push_cast at h
    exact h
  have hq_cast : (q : ℝ) = ((t : ℝ) + 1) ^ 2 - (r : ℝ) := by
    have h := Nat.cast_sub (R := ℝ) h2
    push_cast at h
    exact h
  let w₁ : ℝ := (p : ℝ) / (((t : ℝ) + 1) ^ 2) + (q : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))
  let w₂ : ℝ := w₁ - 1 / ((t : ℝ) * ((t : ℝ) + 1))
  let M : ℝ := 2 / ((t : ℝ) + 1) + 1 / (t : ℝ) + (r : ℝ) / (((t : ℝ) + 1) ^ 2) -
    (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by
    have hnum : 0 ≤ (t : ℝ) ^ 2 + (t : ℝ) - (p : ℝ) := by
      have hp_le : (p : ℝ) ≤ (t : ℝ) + 1 := by
        have : p ≤ t + 1 := by omega
        exact_mod_cast this
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      nlinarith
    have heq : w₂ = ((t : ℝ) ^ 2 + (t : ℝ) - (p : ℝ)) / ((t : ℝ) * ((t : ℝ) + 1) ^ 2) := by
      dsimp only [w₂, w₁]
      rw [hp_cast, hq_cast]
      field_simp
      ring
    rw [heq]
    positivity
  have hsum : (p : ℝ) * w₁ + (q : ℝ) * w₂ = 1 := by
    dsimp only [w₁, w₂]
    rw [hp_cast, hq_cast]
    field_simp
    ring
  have hM₁ : w₁ + 1 / ((t + 1 : ℕ) : ℝ) = M := by
    dsimp only [w₁, M]
    rw [hp_cast, hq_cast]
    push_cast
    field_simp
    ring
  have hM₂ : w₂ + 1 / (t : ℝ) = M := by
    rw [← hM₁]
    dsimp only [w₂]
    push_cast
    field_simp
    ring
  have hsol := isColoringSolution_twoBlockColoring hr_eq (Nat.succ_pos t) ht hw₁ hw₂ hsum
  refine bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ ?_
  exact (twoBlockColoring_add_marginal_eq hr_eq (Nat.succ_pos t) ht hM₁ hM₂ i).le

/-- Every positive integer `r` falls into at least one of the two regimes `t^2 ≤ r ≤ t(t+1)` or
`t(t+1) ≤ r ≤ (t+1)^2` for some positive integer `t`. -/
theorem exists_universal_upper_bound_regime {r : ℕ} (hr : 0 < r) :
    ∃ t : ℕ, 0 < t ∧
      ((t ^ 2 ≤ r ∧ r ≤ t * (t + 1)) ∨ (t * (t + 1) ≤ r ∧ r ≤ (t + 1) ^ 2)) := by
  let t : ℕ := Nat.sqrt r
  have ht_pos : 0 < t := Nat.sqrt_pos.mpr hr
  have hlo : t ^ 2 ≤ r := by
    rw [sq]
    exact Nat.sqrt_le r
  have hhi : r ≤ (t + 1) ^ 2 := by
    have hlt := Nat.lt_succ_sqrt r
    rw [sq]
    exact Nat.le_of_lt hlt
  refine ⟨t, ht_pos, ?_⟩
  rcases le_total r (t * (t + 1)) with hle | hge
  · exact Or.inl ⟨hlo, hle⟩
  · exact Or.inr ⟨hge, hhi⟩

end Papers.arxiv_2410_19076
