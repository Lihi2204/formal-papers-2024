module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Inamdar, "A Ramsey theorem for the
   reals", arXiv:2405.18431, https://arxiv.org/abs/2405.18431. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Metrizable.DenseMetrizable
public import PaperLib.Topology.Metrizable.SierpinskiRat
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Topology.Compactness.Michael
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Sort
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.PiLex
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Metric-Space Pair Colorings and Real-Line Subspace Lemmas

This module establishes pair-coloring optimality results for metric spaces together with real-line
dense-in-itself and order-isomorphic extraction lemmas, formalized under standard Lean axioms.

## Main declarations

- `pairImage`, `pairImage_def`, `mem_pairImage_iff`: image of a pair coloring on unordered pairs
  of distinct elements from a subset.
- `exists_coloring_infinite_of_not_discrete`: every metric space admits a natural-number pair
  coloring taking infinitely many colors on every non-discrete subset.
- `exists_coloring_two_of_preperfect`, `exists_coloring_two_of_homeomorph_rat`: metric
  Sierpiński coloring showing every metric space admits a 2-coloring hitting both colors on every
  nonempty dense-in-itself subset (and in particular every subset homeomorphic to $\mathbb{Q}$).
- `exists_coloring_nat_of_isSigmaDiscreteSubspace`: Todorčević–Weiss coloring showing every
  $\sigma$-discrete metric space admits a $\mathbb{N}$-coloring hitting all colors on every
  subset homeomorphic to $\mathbb{Q}$.
- `exists_uncountable_preperfect_subset_real`, `exists_homeomorph_rat_subset_of_preperfect`,
  `exists_homeomorph_rat_subset_of_uncountable_real`,
  `exists_orderIso_rat_subset_of_homeomorph_rat`: real-line lemmas extracting uncountable
  dense-in-itself subsets, countable subsets homeomorphic to $\mathbb{Q}$, and subsets
  order-isomorphic to $\mathbb{Q}$.

## Source correspondence

- `main.tex` (`arXiv:2405.18431`, Section 1.1 and Section 2):
  - `\label{lemma13}` (`main.tex:248-257`): `exists_coloring_infinite_of_not_discrete`.
  - Metric Sierpiński coloring (`main.tex:259-265`): `exists_coloring_two_of_preperfect`,
    `exists_coloring_two_of_homeomorph_rat`.
  - Todorčević–Weiss lemma (`main.tex:267-268`): `exists_coloring_nat_of_isSigmaDiscreteSubspace`.
  - Real-line extraction lemmas (`main.tex:327-329`): `exists_uncountable_preperfect_subset_real`,
    `exists_homeomorph_rat_subset_of_preperfect`,
    `exists_homeomorph_rat_subset_of_uncountable_real`,
    `exists_orderIso_rat_subset_of_homeomorph_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18431

open Filter Function Set TopologicalSpace Topology

/-! ### Pair-coloring image helpers -/

section PairImage

/-- Image of a pair coloring `c` on unordered pairs of distinct elements from `Y`. -/
def pairImage {X α : Type*} (c : {s : Sym2 X // ¬ s.IsDiag} → α) (Y : Set X) : Set α :=
  c '' {p : {s : Sym2 X // ¬ s.IsDiag} | ∀ z ∈ p.1, z ∈ Y}

/-- Definitional unfolding of `pairImage`. -/
lemma pairImage_def {X α : Type*} (c : {s : Sym2 X // ¬ s.IsDiag} → α) (Y : Set X) :
    pairImage c Y = c '' {p : {s : Sym2 X // ¬ s.IsDiag} | ∀ z ∈ p.1, z ∈ Y} := by
  rfl

/-- Membership in `pairImage c Y` characterized via ordered pairs of distinct elements of `Y`. -/
@[simp]
theorem mem_pairImage_iff {X α : Type*} (c : {s : Sym2 X // ¬ s.IsDiag} → α)
    (Y : Set X) (a : α) :
    a ∈ pairImage c Y ↔
      ∃ x ∈ Y, ∃ y ∈ Y, ∃ hne : x ≠ y,
        c ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ = a := by
  constructor
  · rintro ⟨⟨p, hp⟩, hmem, rfl⟩
    induction p using Sym2.ind with
    | _ x y =>
      have hne : x ≠ y := Sym2.mk_isDiag_iff.not.mp hp
      exact ⟨x, hmem x (by simp), y, hmem y (by simp), hne, rfl⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    refine ⟨⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩, fun z hz ↦ ?_, rfl⟩
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl <;> assumption

end PairImage

/-! ### Inverse-distance coloring on non-discrete subsets -/

section InverseDistance

/-- Every metric space admits an `ℕ`-valued pair coloring that takes infinitely many values on
every subset whose subspace topology is not discrete. -/
theorem exists_coloring_infinite_of_not_discrete (X : Type*) [MetricSpace X] :
    ∃ c : {s : Sym2 X // ¬ s.IsDiag} → ℕ,
      ∀ Y : Set X, ¬ DiscreteTopology Y →
        (c '' {p : {s : Sym2 X // ¬ s.IsDiag} | ∀ z ∈ p.1, z ∈ Y}).Infinite := by
  let f : {g : X → X → ℕ // ∀ x y, g x y = g y x} :=
    ⟨fun x y ↦ if dist x y ≤ 1 then Nat.floor (1 / dist x y) else 0,
      fun x y ↦ by simp only [dist_comm]⟩
  let c : {s : Sym2 X // ¬ s.IsDiag} → ℕ := fun s ↦ Sym2.lift f s.1
  refine ⟨c, fun Y hnd ↦ ?_⟩
  rw [discreteTopology_iff_isOpen_singleton] at hnd
  push Not at hnd
  obtain ⟨⟨y₀, hy₀⟩, hy₀_not⟩ := hnd
  have hunbdd : ∀ n : ℕ, ∃ m ∈ c '' {p : {s : Sym2 X // ¬ s.IsDiag} | ∀ z ∈ p.1, z ∈ Y},
      n < m := by
    intro n
    let r : ℝ := 1 / ((n : ℝ) + 2)
    have hr_pos : 0 < r := by positivity
    have hball_open : IsOpen (Subtype.val ⁻¹' Metric.ball y₀ r : Set Y) :=
      Metric.isOpen_ball.preimage continuous_subtype_val
    have hne : (Subtype.val ⁻¹' Metric.ball y₀ r : Set Y) ≠ {⟨y₀, hy₀⟩} :=
      fun heq ↦ hy₀_not (heq ▸ hball_open)
    have hsub : ({⟨y₀, hy₀⟩} : Set Y) ⊆ Subtype.val ⁻¹' Metric.ball y₀ r := by
      simp only [singleton_subset_iff, mem_preimage, Metric.mem_ball, dist_self]
      exact hr_pos
    obtain ⟨⟨z, hz⟩, hz_ball, hz_ne⟩ :=
      exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
    have hzne : y₀ ≠ z := fun heq ↦ hz_ne (Subtype.ext heq.symm)
    have hdist_pos : 0 < dist y₀ z := dist_pos.mpr hzne
    have hdist_lt : dist y₀ z < r := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hz_ball
    have hdist_le_one : dist y₀ z ≤ 1 := by
      have hr_le_one : r ≤ 1 := by
        dsimp [r]
        rw [div_le_one (by positivity)]
        linarith
      exact hdist_lt.le.trans hr_le_one
    have hdiv_gt : (n : ℝ) + 2 < 1 / dist y₀ z := by
      dsimp [r] at hdist_lt
      rwa [lt_div_iff₀ hdist_pos, ← lt_div_iff₀' (by positivity)]
    have hfloor_ge : n + 2 ≤ Nat.floor (1 / dist y₀ z) := by
      apply Nat.le_floor
      push_cast
      exact hdiv_gt.le
    refine ⟨c ⟨s(y₀, z), Sym2.mk_isDiag_iff.not.mpr hzne⟩, ?_, ?_⟩
    · refine ⟨⟨s(y₀, z), Sym2.mk_isDiag_iff.not.mpr hzne⟩, ?_, rfl⟩
      intro w hw
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> assumption
    · have hval : c ⟨s(y₀, z), Sym2.mk_isDiag_iff.not.mpr hzne⟩ = Nat.floor (1 / dist y₀ z) := by
        simp [c, Sym2.lift_mk, f, hdist_le_one]
      rw [hval]
      omega
  by_contra hfin
  exact (not_bddAbove_iff.mpr hunbdd) (not_not.mp hfin).bddAbove

end InverseDistance

/-! ### Metric Sierpiński coloring -/

section MetricSierpinski

/-- Metric Sierpiński lemma: every metric space admits a 2-coloring of pairs taking both colors
on every nonempty dense-in-itself (`Preperfect`) subset. -/
theorem exists_coloring_two_of_preperfect (X : Type*) [MetricSpace X] :
    ∃ c : {s : Sym2 X // ¬ s.IsDiag} → Fin 2,
      ∀ Y : Set X, Y.Nonempty → Preperfect Y →
        c '' {p : {s : Sym2 X // ¬ s.IsDiag} | ∀ z ∈ p.1, z ∈ Y} = Set.univ := by
  classical
  obtain ⟨linX, wfX, _⟩ := Cardinal.exists_ord_eq_type_lt X
  let _ : LinearOrder X := linX
  have _ : WellFoundedLT X := wfX
  have hwf : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
  let Φ : X → Lex (X → ℝ) := fun x ↦ toLex (fun i ↦ min 1 (dist x i))
  have hΦ_inj : Injective Φ := by
    intro x y hxy
    have hmin : min (1 : ℝ) (dist x y) = min 1 (dist y y) :=
      congr_fun (congr_arg ofLex hxy) y
    simp only [dist_self, min_eq_right zero_le_one] at hmin
    rcases le_total (1 : ℝ) (dist x y) with h | h
    · rw [min_eq_left h] at hmin
      linarith
    · exact dist_eq_zero.mp (by rwa [min_eq_right h] at hmin)
  let f : {g : X → X → Fin 2 // ∀ x y, g x y = g y x} :=
    ⟨fun x y ↦ if (Φ x < Φ y ∧ x < y) ∨ (Φ y < Φ x ∧ y < x) then 0 else 1,
      fun x y ↦ by simp only [or_comm]⟩
  let c : {s : Sym2 X // ¬ s.IsDiag} → Fin 2 := fun s ↦ Sym2.lift f s.1
  refine ⟨c, fun Y hYne hYp ↦ ?_⟩
  have hsplit : ∀ V : Set X, IsOpen V → (Y ∩ V).Nonempty →
      ∃ V₀ V₁ : Set X, IsOpen V₀ ∧ IsOpen V₁ ∧ V₀ ⊆ V ∧ V₁ ⊆ V ∧
        (Y ∩ V₀).Nonempty ∧ (Y ∩ V₁).Nonempty ∧
        ∀ u ∈ Y ∩ V₀, ∀ v ∈ Y ∩ V₁, Φ u < Φ v := by
    intro V hVo ⟨y, hyY, hyV⟩
    obtain ⟨z, ⟨hzV, hzY⟩, hzy⟩ := preperfect_iff_nhds.mp hYp y hyY V (hVo.mem_nhds hyV)
    have hΦne : Φ y ≠ Φ z := hΦ_inj.ne hzy.symm
    have hcoord : ∃ i : X, ofLex (Φ y) i ≠ ofLex (Φ z) i := by
      by_contra hall
      push Not at hall
      exact hΦne (ofLex.injective (funext hall))
    let S : Set X := {i : X | ∃ u ∈ Y ∩ V, ∃ v ∈ Y ∩ V, ofLex (Φ u) i ≠ ofLex (Φ v) i}
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hcoord
      exact ⟨i, y, ⟨hyY, hyV⟩, z, ⟨hzY, hzV⟩, hi⟩
    let i₀ : X := hwf.min S hSne
    have hi₀_mem : i₀ ∈ S := hwf.min_mem S hSne
    have hi₀_min : ∀ j, j < i₀ → j ∉ S := fun j hj hmem ↦ hwf.not_lt_min S hmem hj
    obtain ⟨a, ha, b, hb, hab⟩ := hi₀_mem
    have hex_lt : ∃ a' ∈ Y ∩ V, ∃ b' ∈ Y ∩ V, ofLex (Φ a') i₀ < ofLex (Φ b') i₀ := by
      rcases lt_trichotomy (ofLex (Φ a) i₀) (ofLex (Φ b) i₀) with hlt | heq | hgt
      · exact ⟨a, ha, b, hb, hlt⟩
      · exact (hab heq).elim
      · exact ⟨b, hb, a, ha, hgt⟩
    obtain ⟨a', ha', b', hb', hlt⟩ := hex_lt
    let m : ℝ := (ofLex (Φ a') i₀ + ofLex (Φ b') i₀) / 2
    have hlt' : min (1 : ℝ) (dist a' i₀) < min (1 : ℝ) (dist b' i₀) := hlt
    have hm_eq : m = (min (1 : ℝ) (dist a' i₀) + min (1 : ℝ) (dist b' i₀)) / 2 := rfl
    have hcont : Continuous (fun x : X ↦ min (1 : ℝ) (dist x i₀)) :=
      continuous_const.min (continuous_id.dist continuous_const)
    let V₀ : Set X := V ∩ {x : X | min (1 : ℝ) (dist x i₀) < m}
    let V₁ : Set X := V ∩ {x : X | m < min (1 : ℝ) (dist x i₀)}
    refine ⟨V₀, V₁, hVo.inter (isOpen_lt hcont continuous_const),
      hVo.inter (isOpen_lt continuous_const hcont), inter_subset_left, inter_subset_left,
      ⟨a', ha'.1, ha'.2, by change min (1 : ℝ) (dist a' i₀) < m; rw [hm_eq]; linarith⟩,
      ⟨b', hb'.1, hb'.2, by change m < min (1 : ℝ) (dist b' i₀); rw [hm_eq]; linarith⟩,
      fun u hu v hv ↦ ?_⟩
    refine ⟨i₀, fun j hj ↦ ?_, ?_⟩
    · by_contra hne
      exact hi₀_min j hj ⟨u, ⟨hu.1, hu.2.1⟩, v, ⟨hv.1, hv.2.1⟩, hne⟩
    · have hu_lt : ofLex (Φ u) i₀ < m := hu.2.2
      have hv_gt : m < ofLex (Φ v) i₀ := hv.2.2
      exact hu_lt.trans hv_gt
  let State := {V : Set X // IsOpen V ∧ (Y ∩ V).Nonempty}
  let init : State := ⟨Set.univ, isOpen_univ, by simpa using hYne⟩
  have hhit1 : ∃ x ∈ Y, ∃ y ∈ Y, ∃ hne : x ≠ y,
      c ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ = 1 := by
    have hstep1 : ∀ W : State,
        ∃ p : State × X, p.2 ∈ Y ∩ W.1 ∧ ∀ u ∈ Y ∩ p.1.1, Φ u < Φ p.2 := by
      intro W
      obtain ⟨V₀, V₁, hV₀o, _, _, hV₁sub, hV₀ne, ⟨x, hxY, hxV₁⟩, hΦ⟩ := hsplit W.1 W.2.1 W.2.2
      exact ⟨(⟨V₀, hV₀o, hV₀ne⟩, x), ⟨hxY, hV₁sub hxV₁⟩, fun u hu ↦ hΦ u hu x ⟨hxY, hxV₁⟩⟩
    choose step1 hstep1_mem hstep1_lt using hstep1
    let seq : ℕ → State × X := Nat.rec (step1 init) (fun _ s ↦ step1 s.1)
    let x : ℕ → X := fun n ↦ (seq n).2
    have hx_mem : ∀ n, x n ∈ Y := fun n ↦ by
      cases n with
      | zero => exact (hstep1_mem init).1
      | succ k => exact (hstep1_mem (seq k).1).1
    have hΦ_dec : ∀ n, Φ (x (n + 1)) < Φ (x n) := fun n ↦ by
      have hsucc : x (n + 1) ∈ Y ∩ (seq n).1.1 := hstep1_mem (seq n).1
      cases n with
      | zero => exact hstep1_lt init (x 1) hsucc
      | succ k => exact hstep1_lt (seq k).1 (x (k + 2)) hsucc
    have hnot_dec : ∃ n, ¬ x (n + 1) < x n := by
      by_contra hall
      push Not at hall
      obtain ⟨y, ⟨n, rfl⟩, hy_min⟩ := hwf.has_min (Set.range x) ⟨x 0, 0, rfl⟩
      exact hy_min (x (n + 1)) ⟨n + 1, rfl⟩ (hall n)
    obtain ⟨n, hn⟩ := hnot_dec
    have hne : x n ≠ x (n + 1) := fun heq ↦ lt_irrefl (Φ (x n)) (heq ▸ hΦ_dec n)
    have hlt : x n < x (n + 1) := lt_of_le_of_ne (not_lt.mp hn) hne
    have hc : c ⟨s(x n, x (n + 1)), Sym2.mk_isDiag_iff.not.mpr hne⟩ = 1 := by
      simp only [c, Sym2.lift_mk, f]
      rw [ite_eq_right_iff]
      intro hcond
      exfalso
      rcases hcond with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hΦ_dec n).asymm h1
      · exact hlt.asymm h2
    exact ⟨x n, hx_mem n, x (n + 1), hx_mem (n + 1), hne, hc⟩
  have hhit0 : ∃ x ∈ Y, ∃ y ∈ Y, ∃ hne : x ≠ y,
      c ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ = 0 := by
    have hstep0 : ∀ W : State,
        ∃ p : State × X, p.2 ∈ Y ∩ W.1 ∧ ∀ v ∈ Y ∩ p.1.1, Φ p.2 < Φ v := by
      intro W
      obtain ⟨V₀, V₁, _, hV₁o, hV₀sub, _, ⟨x, hxY, hxV₀⟩, hV₁ne, hΦ⟩ := hsplit W.1 W.2.1 W.2.2
      exact ⟨(⟨V₁, hV₁o, hV₁ne⟩, x), ⟨hxY, hV₀sub hxV₀⟩, fun v hv ↦ hΦ x ⟨hxY, hxV₀⟩ v hv⟩
    choose step0 hstep0_mem hstep0_lt using hstep0
    let seq : ℕ → State × X := Nat.rec (step0 init) (fun _ s ↦ step0 s.1)
    let x : ℕ → X := fun n ↦ (seq n).2
    have hx_mem : ∀ n, x n ∈ Y := fun n ↦ by
      cases n with
      | zero => exact (hstep0_mem init).1
      | succ k => exact (hstep0_mem (seq k).1).1
    have hΦ_inc : ∀ n, Φ (x n) < Φ (x (n + 1)) := fun n ↦ by
      have hsucc : x (n + 1) ∈ Y ∩ (seq n).1.1 := hstep0_mem (seq n).1
      cases n with
      | zero => exact hstep0_lt init (x 1) hsucc
      | succ k => exact hstep0_lt (seq k).1 (x (k + 2)) hsucc
    have hnot_dec : ∃ n, ¬ x (n + 1) < x n := by
      by_contra hall
      push Not at hall
      obtain ⟨y, ⟨n, rfl⟩, hy_min⟩ := hwf.has_min (Set.range x) ⟨x 0, 0, rfl⟩
      exact hy_min (x (n + 1)) ⟨n + 1, rfl⟩ (hall n)
    obtain ⟨n, hn⟩ := hnot_dec
    have hne : x n ≠ x (n + 1) := fun heq ↦ lt_irrefl (Φ (x n)) (heq ▸ hΦ_inc n)
    have hlt : x n < x (n + 1) := lt_of_le_of_ne (not_lt.mp hn) hne
    have hc : c ⟨s(x n, x (n + 1)), Sym2.mk_isDiag_iff.not.mpr hne⟩ = 0 := by
      simp only [c, Sym2.lift_mk, f]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inl ⟨hΦ_inc n, hlt⟩)).elim
    exact ⟨x n, hx_mem n, x (n + 1), hx_mem (n + 1), hne, hc⟩
  rw [← pairImage_def, eq_univ_iff_forall]
  intro k
  fin_cases k
  · exact (mem_pairImage_iff c Y 0).mpr hhit0
  · exact (mem_pairImage_iff c Y 1).mpr hhit1

/-- Metric Sierpiński corollary for subspaces homeomorphic to `ℚ`: every metric space admits a
2-coloring of pairs taking both colors on every subset homeomorphic to `ℚ`. -/
theorem exists_coloring_two_of_homeomorph_rat (X : Type*) [MetricSpace X] :
    ∃ c : {s : Sym2 X // ¬ s.IsDiag} → Fin 2,
      ∀ Y : Set X, Nonempty (Y ≃ₜ ℚ) →
        c '' {p : {s : Sym2 X // ¬ s.IsDiag} | ∀ z ∈ p.1, z ∈ Y} = Set.univ := by
  obtain ⟨c, hc⟩ := exists_coloring_two_of_preperfect X
  refine ⟨c, fun Y hY ↦ ?_⟩
  obtain ⟨hYne, _, hYp⟩ := (nonempty_subtype_homeomorph_rat_iff_preperfect Y).mp hY
  exact hc Y hYne hYp

end MetricSierpinski

/-! ### Todorčević–Weiss coloring for σ-discrete metric spaces -/

section TodorcevicWeiss

private lemma exists_closed_discrete_cover {X : Type*} [MetricSpace X]
    (hσ : IsSigmaDiscreteSubspace (Set.univ : Set X)) :
    ∃ E : ℕ → Set X,
      Monotone E ∧ (∀ k, IsClosed (E k)) ∧ (∀ k, DiscreteTopology (E k)) ∧
        (⋃ k, E k = Set.univ) := by
  obtain ⟨F, hFcov, hFdisc⟩ := isSigmaDiscreteSubspace_iff.mp hσ
  let C : ℕ → ℕ → Set X := fun n m ↦
    {x ∈ F n | ∀ y ∈ F n, y ≠ x → 1 / ((m : ℝ) + 1) ≤ dist x y}
  have hC_cov : ∀ n, ⋃ m, C n m = F n := by
    intro n
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, C]
    constructor
    · rintro ⟨m, hx, _⟩
      exact hx
    · intro hx
      have hopen : IsOpen ({⟨x, hx⟩} : Set (F n)) := isOpen_discrete _
      obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp hopen
      have hxU : x ∈ U := by
        change (⟨x, hx⟩ : F n) ∈ Subtype.val ⁻¹' U
        rw [hUeq]
        exact mem_singleton _
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine ⟨m, hx, fun y hy hne ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_comm]
        exact hlt.trans hm
      have hy_pre : (⟨y, hy⟩ : F n) ∈ Subtype.val ⁻¹' U := hball hy_ball
      rw [hUeq, mem_singleton_iff] at hy_pre
      exact hne (congrArg Subtype.val hy_pre)
  have hC_closed : ∀ n m, IsClosed (C n m) := by
    intro n m
    rw [← closure_eq_iff_isClosed]
    apply Subset.antisymm _ subset_closure
    intro x hx
    let r : ℝ := 1 / ((m : ℝ) + 1)
    have hr : 0 < r := by positivity
    obtain ⟨z, hzC, hxz⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
    have hzx : dist z x < r / 2 := by rwa [dist_comm]
    have huniq : ∀ w ∈ C n m, dist x w < r / 2 → w = z := by
      intro w hw hxw
      by_contra hne
      have hzw : r ≤ dist z w := hzC.2 w hw.1 hne
      have htri : dist z w ≤ dist z x + dist x w := dist_triangle z x w
      linarith
    have hxz_eq : x = z := by
      by_contra hne
      let δ : ℝ := min (r / 2) (dist x z)
      have hδ : 0 < δ := lt_min (half_pos hr) (dist_pos.mpr hne)
      obtain ⟨w, hwC, hxw⟩ := Metric.mem_closure_iff.mp hx δ hδ
      have hwz : w = z := huniq w hwC (hxw.trans_le (min_le_left _ _))
      have hlt : dist x w < dist x z := hxw.trans_le (min_le_right _ _)
      rw [hwz] at hlt
      exact lt_irrefl _ hlt
    exact hxz_eq ▸ hzC
  have hC_disc : ∀ n m, DiscreteTopology (C n m) := by
    intro n m
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, hx⟩
    let r : ℝ := 1 / ((m : ℝ) + 1)
    have hr : 0 < r := by positivity
    have hpre : (Subtype.val ⁻¹' Metric.ball x r : Set (C n m)) = {⟨x, hx⟩} := by
      ext ⟨y, hy⟩
      simp only [mem_preimage, Metric.mem_ball, mem_singleton_iff, Subtype.mk.injEq]
      constructor
      · intro hyx
        by_contra hne
        have hle : r ≤ dist x y := hx.2 y hy.1 hne
        rw [dist_comm] at hyx
        linarith
      · rintro rfl
        simpa [dist_self] using hr
    rw [← hpre]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  let D : ℕ → Set X := fun k ↦ C (Nat.unpair k).1 (Nat.unpair k).2
  let E : ℕ → Set X := fun k ↦ ⋃ j ≤ k, D j
  refine ⟨E, fun _ _ hij _ hx ↦
      let ⟨l, hl, hxl⟩ := mem_iUnion₂.mp hx; mem_iUnion₂.mpr ⟨l, le_trans hl hij, hxl⟩,
    fun k ↦ (finite_le_nat k).isClosed_biUnion fun j _ ↦ hC_closed _ _, fun k ↦ ?_, ?_⟩
  · rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, hx⟩
    have hopen_j : ∀ j ≤ k, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ D j ⊆ {x} := by
      intro j _
      by_cases hxj : x ∈ D j
      · have hopen_sub : IsOpen ({⟨x, hxj⟩} : Set (D j)) := by
          have _ := hC_disc (Nat.unpair j).1 (Nat.unpair j).2
          exact isOpen_discrete _
        obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp hopen_sub
        refine ⟨U, hUo, ?_, ?_⟩
        · change (⟨x, hxj⟩ : D j) ∈ Subtype.val ⁻¹' U
          rw [hUeq]
          exact mem_singleton _
        · intro y ⟨hyU, hyD⟩
          have hy_pre : (⟨y, hyD⟩ : D j) ∈ Subtype.val ⁻¹' U := hyU
          rw [hUeq, mem_singleton_iff] at hy_pre
          exact mem_singleton_iff.mpr (congrArg Subtype.val hy_pre)
      · exact ⟨(D j)ᶜ, (hC_closed _ _).isOpen_compl, hxj, by simp⟩
    choose U hUo hxU hUsub using fun j : {j : ℕ // j ≤ k} ↦ hopen_j j.1 j.2
    let W : Set X := ⋂ j : {j : ℕ // j ≤ k}, U j
    have hWo : IsOpen W := isOpen_iInter_of_finite fun j ↦ hUo j
    have hW_pre : (Subtype.val ⁻¹' W : Set (E k)) = {⟨x, hx⟩} := by
      ext ⟨y, hy⟩
      simp only [mem_preimage, mem_iInter, mem_singleton_iff, Subtype.mk.injEq, W]
      constructor
      · intro hyW
        simp only [E, mem_iUnion] at hy
        obtain ⟨j, hjle, hyDj⟩ := hy
        exact mem_singleton_iff.mp (hUsub ⟨j, hjle⟩ ⟨hyW ⟨j, hjle⟩, hyDj⟩)
      · rintro rfl j
        exact hxU j
    rw [← hW_pre]
    exact hWo.preimage continuous_subtype_val
  · rw [eq_univ_iff_forall]
    intro x
    have hx_univ : x ∈ (Set.univ : Set X) := mem_univ x
    rw [hFcov, mem_iUnion] at hx_univ
    obtain ⟨n, hxn⟩ := hx_univ
    rw [← hC_cov n, mem_iUnion] at hxn
    obtain ⟨m, hxm⟩ := hxn
    refine mem_iUnion.mpr ⟨Nat.pair n m, mem_iUnion₂.mpr ⟨Nat.pair n m, le_rfl, ?_⟩⟩
    simpa [D, Nat.unpair_pair] using hxm

private lemma isClosed_of_subset_closed_discrete {X : Type*} [TopologicalSpace X]
    {E S : Set X} (hEc : IsClosed E) (hEd : DiscreteTopology E) (hSE : S ⊆ E) :
    IsClosed S := by
  have hsub : IsClosed (Subtype.val ⁻¹' S : Set E) := isClosed_discrete _
  have himg : S = Subtype.val '' (Subtype.val ⁻¹' S : Set E) := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun hx ↦ ⟨hSE hx, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  rw [himg]
  exact hEc.isClosedEmbedding_subtypeVal.isClosedMap _ hsub

private lemma exists_isClopen_sep {X : Type*} [MetricSpace X]
    {E : ℕ → Set X} (hEc : ∀ k, IsClosed (E k)) (hEd : ∀ k, DiscreteTopology (E k))
    (hEcov : ⋃ k, E k = Set.univ)
    {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B) (hAB : Disjoint A B) :
    ∃ W : Set X, IsClopen W ∧ A ⊆ W ∧ Disjoint B W := by
  have _ : T4Space X := Metric.t4Space
  have hbase : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧
      Disjoint (closure U) (closure V) := by
    obtain ⟨U, hUo, hAU, hUcB⟩ :=
      normal_exists_closure_subset hAc hBc.isOpen_compl hAB.subset_compl_right
    have hBsub : B ⊆ (closure U)ᶜ := subset_compl_comm.mp hUcB
    obtain ⟨V, hVo, hBV, hVcU⟩ :=
      normal_exists_closure_subset hBc isClosed_closure.isOpen_compl hBsub
    exact ⟨U, V, hUo, hVo, hAU, hBV, disjoint_compl_right.mono_right hVcU⟩
  have hstep : ∀ n : ℕ, ∀ U V : Set X, IsOpen U → IsOpen V →
      Disjoint (closure U) (closure V) →
      ∃ U' V' : Set X, IsOpen U' ∧ IsOpen V' ∧ U ⊆ U' ∧ V ⊆ V' ∧
        Disjoint (closure U') (closure V') ∧ E n ⊆ U' ∪ V' := by
    intro n U V _ _ hUV
    let A' : Set X := closure U
    let B' : Set X := closure V ∪ (E n \ closure U)
    have hA'c : IsClosed A' := isClosed_closure
    have hB'c : IsClosed B' :=
      isClosed_closure.union (isClosed_of_subset_closed_discrete (hEc n) (hEd n) sdiff_subset)
    have hA'B' : Disjoint A' B' := disjoint_union_right.mpr ⟨hUV, disjoint_sdiff_self_right⟩
    obtain ⟨U', hU'o, hA'U', hU'B'⟩ :=
      normal_exists_closure_subset hA'c hB'c.isOpen_compl hA'B'.subset_compl_right
    have hB'sub : B' ⊆ (closure U')ᶜ := subset_compl_comm.mp hU'B'
    obtain ⟨V', hV'o, hB'V', hV'U'⟩ :=
      normal_exists_closure_subset hB'c isClosed_closure.isOpen_compl hB'sub
    refine ⟨U', V', hU'o, hV'o, subset_closure.trans hA'U',
      subset_closure.trans (subset_union_left.trans hB'V'),
      disjoint_compl_right.mono_right hV'U', fun x hxE ↦ ?_⟩
    by_cases hxU : x ∈ closure U
    · exact Or.inl (hA'U' hxU)
    · exact Or.inr (hB'V' (Or.inr ⟨hxE, hxU⟩))
  let State := {p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint (closure p.1) (closure p.2)}
  let s₀ : State :=
    ⟨(hbase.choose, hbase.choose_spec.choose), hbase.choose_spec.choose_spec.1,
      hbase.choose_spec.choose_spec.2.1, hbase.choose_spec.choose_spec.2.2.2.2⟩
  let adv : ℕ → State → State := fun n s ↦
    let h := hstep n s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2
    ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.2.2.1⟩
  let seq : ℕ → State := Nat.rec s₀ adv
  have hseq_mono : ∀ n, (seq n).1.1 ⊆ (seq (n + 1)).1.1 ∧ (seq n).1.2 ⊆ (seq (n + 1)).1.2 := by
    intro n
    let h := hstep n (seq n).1.1 (seq n).1.2 (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2
    exact ⟨h.choose_spec.choose_spec.2.2.1, h.choose_spec.choose_spec.2.2.2.1⟩
  have hseq_le : ∀ {n m}, n ≤ m → (seq n).1.1 ⊆ (seq m).1.1 ∧ (seq n).1.2 ⊆ (seq m).1.2 := by
    intro n m hnm
    induction hnm with
    | refl => exact ⟨Subset.rfl, Subset.rfl⟩
    | step _ ih => exact ⟨ih.1.trans (hseq_mono _).1, ih.2.trans (hseq_mono _).2⟩
  have hseq_E : ∀ n, E n ⊆ (seq (n + 1)).1.1 ∪ (seq (n + 1)).1.2 := fun n ↦
    (hstep n (seq n).1.1 (seq n).1.2 (seq n).2.1 (seq n).2.2.1
      (seq n).2.2.2).choose_spec.choose_spec.2.2.2.2.2
  let W : Set X := ⋃ n, (seq n).1.1
  let W' : Set X := ⋃ n, (seq n).1.2
  have hWo : IsOpen W := isOpen_iUnion fun n ↦ (seq n).2.1
  have hW'o : IsOpen W' := isOpen_iUnion fun n ↦ (seq n).2.2.1
  have hdisj : Disjoint W W' := by
    rw [disjoint_left]
    rintro x hxW hxW'
    rw [mem_iUnion] at hxW hxW'
    obtain ⟨n, hxn⟩ := hxW
    obtain ⟨m, hxm⟩ := hxW'
    have hxU : x ∈ (seq (max n m)).1.1 := (hseq_le (le_max_left n m)).1 hxn
    have hxV : x ∈ (seq (max n m)).1.2 := (hseq_le (le_max_right n m)).2 hxm
    exact disjoint_left.mp (seq (max n m)).2.2.2 (subset_closure hxU) (subset_closure hxV)
  have hcov : W ∪ W' = Set.univ := by
    rw [eq_univ_iff_forall]
    intro x
    have hx_univ : x ∈ (Set.univ : Set X) := mem_univ x
    rw [← hEcov, mem_iUnion] at hx_univ
    obtain ⟨n, hxn⟩ := hx_univ
    rcases hseq_E n hxn with h1 | h2
    · exact Or.inl (mem_iUnion.mpr ⟨n + 1, h1⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨n + 1, h2⟩)
  have hW_compl : Wᶜ = W' := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ W ∪ W' := hcov ▸ mem_univ x
      rcases hmem with hxW | hxW'
      · exact (hx hxW).elim
      · exact hxW'
    · intro hxW' hxW
      exact disjoint_left.mp hdisj hxW hxW'
  have hWc : IsClosed W := by
    rw [← isOpen_compl_iff, hW_compl]
    exact hW'o
  refine ⟨W, ⟨hWc, hWo⟩, ?_, ?_⟩
  · exact hbase.choose_spec.choose_spec.2.2.1.trans (subset_iUnion (fun n ↦ (seq n).1.1) 0)
  · refine disjoint_left.mpr fun x hxB hxW ↦ ?_
    have hxW' : x ∈ W' :=
      mem_iUnion.mpr ⟨0, hbase.choose_spec.choose_spec.2.2.2.1 hxB⟩
    exact disjoint_left.mp hdisj hxW hxW'

private lemma exists_clopen_partition {X : Type*} [MetricSpace X]
    {E : ℕ → Set X} (hEc : ∀ k, IsClosed (E k)) (hEd : ∀ k, DiscreteTopology (E k))
    (hEcov : ⋃ k, E k = Set.univ) (k : ℕ) :
    ∃ cell : X → Set X,
      (∀ x, x ∈ cell x) ∧ (∀ x, IsClopen (cell x)) ∧
        (∀ x y, y ∈ cell x → cell y = cell x) ∧
        (∀ x, (cell x ∩ E k).Subsingleton) ∧
        (∀ x, ∀ a ∈ cell x, ∀ b ∈ cell x, dist a b < 1 / ((k : ℝ) + 1)) := by
  classical
  have _ : ParacompactSpace X := paracompactSpace_of_metricSpace X
  have hball_spec : ∀ x : X, ∃ r > (0 : ℝ), 2 * r < 1 / ((k : ℝ) + 1) ∧
      (Metric.ball x r ∩ E k).Subsingleton := by
    intro x
    let r₀ : ℝ := 1 / (3 * ((k : ℝ) + 1))
    have hr₀ : 0 < r₀ := by positivity
    have h2r₀ : 2 * r₀ < 1 / ((k : ℝ) + 1) := by
      dsimp [r₀]
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) hkpos]
      linarith
    by_cases hxk : x ∈ E k
    · have hopen : IsOpen ({⟨x, hxk⟩} : Set (E k)) := by
        have _ := hEd k
        exact isOpen_discrete _
      obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp hopen
      have hxU : x ∈ U := by
        change (⟨x, hxk⟩ : E k) ∈ Subtype.val ⁻¹' U
        rw [hUeq]
        exact mem_singleton _
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
      let r : ℝ := min ε r₀
      have hr : 0 < r := lt_min hε hr₀
      refine ⟨r, hr, (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans_lt h2r₀,
        ?_⟩
      intro a ha b hb
      have haU : a ∈ U := hball ((Metric.ball_subset_ball (min_le_left _ _)) ha.1)
      have hbU : b ∈ U := hball ((Metric.ball_subset_ball (min_le_left _ _)) hb.1)
      have ha_eq : (⟨a, ha.2⟩ : E k) = ⟨x, hxk⟩ := by
        have hmem : (⟨a, ha.2⟩ : E k) ∈ Subtype.val ⁻¹' U := haU
        rwa [hUeq, mem_singleton_iff] at hmem
      have hb_eq : (⟨b, hb.2⟩ : E k) = ⟨x, hxk⟩ := by
        have hmem : (⟨b, hb.2⟩ : E k) ∈ Subtype.val ⁻¹' U := hbU
        rwa [hUeq, mem_singleton_iff] at hmem
      exact (congrArg Subtype.val ha_eq).trans (congrArg Subtype.val hb_eq).symm
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hEc k).isOpen_compl x hxk
      let r : ℝ := min ε r₀
      have hr : 0 < r := lt_min hε hr₀
      refine ⟨r, hr, (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans_lt h2r₀,
        ?_⟩
      intro a ha
      exfalso
      exact hball ((Metric.ball_subset_ball (min_le_left _ _)) ha.1) ha.2
  choose r hr_pos hr_diam hr_sub using hball_spec
  let U : X → Set X := fun x ↦ Metric.ball x (r x)
  have hUo : ∀ x, IsOpen (U x) := fun _ ↦ Metric.isOpen_ball
  have hUcov : ⋃ x, U x = Set.univ := by
    rw [eq_univ_iff_forall]
    intro x
    exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨v, hvo, hvcov, hvlf, hvU⟩ := precise_refinement U hUo hUcov
  obtain ⟨β, F, hFc, hFcov, hFlf, hFv⟩ :=
    closed_locallyFinite_refinement_of_metricSpace X v hvo hvcov
  choose idx hFsub using hFv
  let K : X → Set X := fun x ↦ ⋃ (b : β) (_ : idx b = x), F b
  have hKc : ∀ x, IsClosed (K x) := by
    intro x
    have hKeq : K x = ⋃ b : {b : β // idx b = x}, F b.1 := by
      ext z
      simp [K]
    rw [hKeq]
    exact (hFlf.comp_injective Subtype.val_injective).isClosed_iUnion fun b ↦ hFc b.1
  have hKv : ∀ x, K x ⊆ v x := by
    intro x z hz
    simp only [K, mem_iUnion] at hz
    obtain ⟨b, rfl, hzb⟩ := hz
    exact hFsub b hzb
  have hKcov : ⋃ x, K x = Set.univ := by
    rw [eq_univ_iff_forall]
    intro z
    have hz : z ∈ ⋃ b, F b := hFcov ▸ mem_univ z
    rw [mem_iUnion] at hz
    obtain ⟨b, hzb⟩ := hz
    exact mem_iUnion.mpr ⟨idx b, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨rfl, hzb⟩⟩⟩
  have hW_exists : ∀ x : X, ∃ W : Set X, IsClopen W ∧ K x ⊆ W ∧ W ⊆ v x := by
    intro x
    obtain ⟨W, hWc, hKW, hdisj⟩ :=
      exists_isClopen_sep hEc hEd hEcov (hKc x) (hvo x).isClosed_compl
        (disjoint_compl_right.mono_left (hKv x))
    refine ⟨W, hWc, hKW, fun z hzW ↦ ?_⟩
    by_contra hzv
    exact disjoint_left.mp hdisj hzv hzW
  choose W hWc hKW hWv using hW_exists
  have hWcov : ⋃ x, W x = Set.univ := by
    rw [eq_univ_iff_forall]
    intro z
    have hz : z ∈ ⋃ x, K x := hKcov ▸ mem_univ z
    rw [mem_iUnion] at hz
    obtain ⟨x, hzx⟩ := hz
    exact mem_iUnion.mpr ⟨x, hKW x hzx⟩
  have hWlf : LocallyFinite W := hvlf.subset hWv
  obtain ⟨linX, wfX, _⟩ := Cardinal.exists_ord_eq_type_lt X
  let _ : LinearOrder X := linX
  have _ : WellFoundedLT X := wfX
  have hwf : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
  let Q : X → Set X := fun x ↦ W x \ ⋃ y : {y : X // y < x}, W y.1
  have hQc : ∀ x, IsClopen (Q x) := by
    intro x
    have hunion_closed : IsClosed (⋃ y : {y : X // y < x}, W y.1) :=
      (hWlf.comp_injective Subtype.val_injective).isClosed_iUnion fun y ↦ (hWc y.1).isClosed
    have hunion_open : IsOpen (⋃ y : {y : X // y < x}, W y.1) :=
      isOpen_iUnion fun y ↦ (hWc y.1).isOpen
    exact (hWc x).diff ⟨hunion_closed, hunion_open⟩
  have hQdisj : Pairwise (fun x y ↦ Disjoint (Q x) (Q y)) := by
    intro x y hxy
    rw [disjoint_left]
    intro z hzx hzy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact hzy.2 (mem_iUnion.mpr ⟨⟨x, hlt⟩, hzx.1⟩)
    · exact hxy heq
    · exact hzx.2 (mem_iUnion.mpr ⟨⟨y, hgt⟩, hzy.1⟩)
  have hQcov : ⋃ x, Q x = Set.univ := by
    rw [eq_univ_iff_forall]
    intro z
    have hne : {x : X | z ∈ W x}.Nonempty := by
      have hz : z ∈ ⋃ x, W x := hWcov ▸ mem_univ z
      rwa [mem_iUnion] at hz
    let x₀ : X := hwf.min {x : X | z ∈ W x} hne
    have hx₀ : z ∈ W x₀ := hwf.min_mem _ hne
    have hmin : ∀ y : X, y < x₀ → z ∉ W y :=
      fun y hy hmem ↦ hwf.not_lt_min {x : X | z ∈ W x} hmem hy
    refine mem_iUnion.mpr ⟨x₀, hx₀, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro ⟨y, hy⟩
    exact hmin y hy
  choose idxQ hidxQ using fun z : X ↦ mem_iUnion.mp (hQcov ▸ mem_univ z)
  let cell : X → Set X := fun z ↦ Q (idxQ z)
  refine ⟨cell, fun z ↦ hidxQ z, fun z ↦ hQc (idxQ z), fun x y hy ↦ ?_, fun x ↦ ?_,
    fun x a ha b hb ↦ ?_⟩
  · have heq : idxQ y = idxQ x := by
      by_contra hne
      exact disjoint_left.mp (hQdisj hne) (hidxQ y) hy
    simp only [cell, heq]
  · have hsub : cell x ⊆ U (idxQ x) := (sdiff_subset.trans (hWv _)).trans (hvU _)
    exact (hr_sub (idxQ x)).anti (inter_subset_inter_left (E k) hsub)
  · have hsub : cell x ⊆ U (idxQ x) := (sdiff_subset.trans (hWv _)).trans (hvU _)
    have haU : a ∈ Metric.ball (idxQ x) (r (idxQ x)) := hsub ha
    have hbU : b ∈ Metric.ball (idxQ x) (r (idxQ x)) := hsub hb
    calc
      dist a b ≤ dist a (idxQ x) + dist b (idxQ x) := dist_triangle_right a b (idxQ x)
      _ < r (idxQ x) + r (idxQ x) := add_lt_add (Metric.mem_ball.mp haU) (Metric.mem_ball.mp hbU)
      _ = 2 * r (idxQ x) := (two_mul _).symm
      _ < 1 / ((k : ℝ) + 1) := hr_diam (idxQ x)

private def runs : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if a = b then 0 else 1) + runs (b :: t)

private lemma runs_map_not (l : List Bool) : runs (l.map (!·)) = runs l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    have ih := runs_map_not (b :: t)
    simp only [List.map_cons, runs] at ih ⊢
    simp [ih]

private lemma runs_append_of_ne {xs ys : List Bool} (hxs : xs ≠ []) (hys : ys ≠ [])
    (hne : xs.getLast hxs ≠ ys.head hys) :
    runs (xs ++ ys) = runs xs + runs ys := by
  match xs, ys with
  | [], _ => contradiction
  | _, [] => contradiction
  | [a], b :: t =>
    simp only [List.getLast_singleton, List.head_cons] at hne
    simp [runs, hne]
  | a :: c :: t, b :: u =>
    have htail : (c :: t) ≠ [] := List.cons_ne_nil c t
    have hlast : (c :: t).getLast htail = (a :: c :: t).getLast hxs := by
      simp [List.getLast_cons htail]
    have ih := runs_append_of_ne htail hys (hlast.symm ▸ hne)
    change (if a = c then 0 else 1) + runs ((c :: t) ++ b :: u) =
      ((if a = c then 0 else 1) + runs (c :: t)) + runs (b :: u)
    rw [ih, add_assoc]

private lemma runs_of_const {xs : List Bool} (hxs : xs ≠ []) (b : Bool)
    (hb : ∀ x ∈ xs, x = b) :
    runs xs = 1 := by
  match xs with
  | [] => contradiction
  | [a] => rfl
  | a :: d :: t =>
    have ha : a = b := hb a (by simp)
    have hd : d = b := hb d (by simp)
    have ih := runs_of_const (List.cons_ne_nil d t) b fun x hx ↦ hb x (by simp [hx])
    rw [hd] at ih
    simp only [runs, ha, hd, ↓reduceIte, zero_add]
    exact ih

private lemma finset_sort_union_of_lt {S₁ S₂ : Finset ℕ}
    (hlt : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b) :
    (S₁ ∪ S₂).sort = S₁.sort ++ S₂.sort := by
  let l := S₁.sort ++ S₂.sort
  have hnodup : l.Nodup := by
    refine List.nodup_append.mpr ⟨S₁.sort_nodup _, S₂.sort_nodup _, fun a ha b hb hab ↦ ?_⟩
    rw [Finset.mem_sort] at ha hb
    exact (hlt a ha b hb).ne (hab ▸ rfl)
  have hto : l.toFinset = S₁ ∪ S₂ := by
    ext x
    simp [l]
  have hpair : l.Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨S₁.pairwise_sort _, S₂.pairwise_sort _, fun a ha b hb ↦ ?_⟩
    rw [Finset.mem_sort] at ha hb
    exact (hlt a ha b hb).le
  have heq := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  simpa [hto] using heq

private def osc (A B : Finset ℕ) : ℕ :=
  runs ((symmDiff A B).sort.map (fun k ↦ decide (k ∈ A)))

private lemma osc_comm (A B : Finset ℕ) : osc A B = osc B A := by
  have hcomm : symmDiff A B = symmDiff B A := symmDiff_comm A B
  have hmap : (symmDiff A B).sort.map (fun k ↦ decide (k ∈ B)) =
      ((symmDiff A B).sort.map (fun k ↦ decide (k ∈ A))).map (!·) := by
    rw [List.map_map]
    refine List.map_congr_left fun k hk ↦ ?_
    rw [Finset.mem_sort, Finset.mem_symmDiff] at hk
    rcases hk with ⟨hkA, hkB⟩ | ⟨hkB, hkA⟩
    · simp [hkA, hkB]
    · simp [hkA, hkB]
  calc
    osc A B = runs ((symmDiff A B).sort.map (fun k ↦ decide (k ∈ A))) := rfl
    _ = runs (((symmDiff A B).sort.map (fun k ↦ decide (k ∈ A))).map (!·)) :=
      (runs_map_not _).symm
    _ = runs ((symmDiff A B).sort.map (fun k ↦ decide (k ∈ B))) := by rw [← hmap]
    _ = osc B A := by rw [osc, hcomm]

/-- Todorčević–Weiss lemma: if a metric space $X$ is $\sigma$-discrete, then there is an
`ℕ`-valued coloring of `[X]^2` that takes every natural-number color on every subset homeomorphic
to `ℚ`. -/
theorem exists_coloring_nat_of_isSigmaDiscreteSubspace (X : Type*) [MetricSpace X]
    (hσ : IsSigmaDiscreteSubspace (Set.univ : Set X)) :
    ∃ c : {s : Sym2 X // ¬ s.IsDiag} → ℕ,
      ∀ Y : Set X, Nonempty (Y ≃ₜ ℚ) →
        c '' {p : {s : Sym2 X // ¬ s.IsDiag} | ∀ z ∈ p.1, z ∈ Y} = Set.univ := by
  classical
  obtain ⟨E, hEmono, hEc, hEd, hEcov⟩ := exists_closed_discrete_cover hσ
  have hpart : ∀ k : ℕ, ∃ cell : X → Set X,
      (∀ x, x ∈ cell x) ∧ (∀ x, IsClopen (cell x)) ∧
        (∀ x y, y ∈ cell x → cell y = cell x) ∧
        (∀ x, (cell x ∩ E k).Subsingleton) ∧
        (∀ x, ∀ a ∈ cell x, ∀ b ∈ cell x, dist a b < 1 / ((k : ℝ) + 1)) :=
    fun k ↦ exists_clopen_partition hEc hEd hEcov k
  choose cell hcell_mem hcell_clopen hcell_eq hcell_sub hcell_diam using hpart
  let P : ℕ → X → Set X := fun k z ↦ ⋂ j ≤ k, cell j z
  have hP_mem : ∀ k z, z ∈ P k z := fun k z ↦ mem_iInter₂.mpr fun j _ ↦ hcell_mem j z
  have hP_open : ∀ k z, IsOpen (P k z) := fun k z ↦
    (finite_le_nat k).isOpen_biInter fun j _ ↦ (hcell_clopen j z).isOpen
  have hP_anti : ∀ {k m : ℕ}, k ≤ m → ∀ z, P m z ⊆ P k z :=
    fun hkm z _ hz ↦ mem_iInter₂.mpr fun j hj ↦ mem_iInter₂.mp hz j (hj.trans hkm)
  have hP_eq : ∀ {k m : ℕ} {w z : X}, k ≤ m → w ∈ P m z → P k w = P k z := by
    intro k m w z hkm hw
    ext u
    simp only [P, mem_iInter]
    constructor
    · intro hu j hj
      have hwj : w ∈ cell j z := mem_iInter₂.mp hw j (hj.trans hkm)
      rw [← hcell_eq j z w hwj]
      exact hu j hj
    · intro hu j hj
      have hwj : w ∈ cell j z := mem_iInter₂.mp hw j (hj.trans hkm)
      rw [hcell_eq j z w hwj]
      exact hu j hj
  have hP_sep : ∀ {w z : X}, w ≠ z → ∃ k : ℕ, w ∉ P k z := by
    intro w z hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    refine ⟨k, fun hw ↦ ?_⟩
    have hw_cell : w ∈ cell k z := mem_iInter₂.mp hw k le_rfl
    have hlt := hcell_diam k z w hw_cell z (hcell_mem k z)
    exact lt_irrefl _ (hk.trans hlt)
  have hex_E : ∀ z : X, ∃ k : ℕ, z ∈ E k := fun z ↦ mem_iUnion.mp (hEcov ▸ mem_univ z)
  let n : X → ℕ := fun z ↦ Nat.find (hex_E z)
  have hn_mem : ∀ z, z ∈ E (n z) := fun z ↦ Nat.find_spec (hex_E z)
  let J : X → Finset ℕ := fun z ↦
    (Finset.range (n z)).filter fun k ↦ ¬ (P (k + 1) z ∩ E k).Nonempty
  have hJ_iff : ∀ z k, k ∈ J z ↔ ¬ (P (k + 1) z ∩ E k).Nonempty := by
    intro z k
    simp only [J, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h ↦ h.2, fun hne ↦ ⟨?_, hne⟩⟩
    by_contra hge
    push Not at hge
    exact hne ⟨z, hP_mem (k + 1) z, hEmono hge (hn_mem z)⟩
  have hJ_lt : ∀ {z k}, k ∈ J z → k < n z := by
    intro z k hk
    simp only [J, Finset.mem_filter, Finset.mem_range] at hk
    exact hk.1
  have hJ_cong : ∀ {w z : X} {m k : ℕ}, w ∈ P m z → k < m → (k ∈ J w ↔ k ∈ J z) := by
    intro w z m k hw hk
    rw [hJ_iff, hJ_iff, hP_eq hk hw]
  have hJ_jump : ∀ {x z : X} {M : ℕ}, z ∈ P (max M (n x)) x → z ≠ x →
      ∃ d ≥ max M (n x), d ∈ J z ∧ d ∉ J x := by
    intro x z M hzP hne
    let K := max M (n x)
    have hnot : ∃ k : ℕ, z ∉ P k x := hP_sep hne
    let k₁ := Nat.find hnot
    have hk₁_not : z ∉ P k₁ x := Nat.find_spec hnot
    have hK_lt : K < k₁ := by
      by_contra hle
      push Not at hle
      exact hk₁_not (hP_anti hle x hzP)
    let d := k₁ - 1
    have hd_succ : d + 1 = k₁ := Nat.sub_add_cancel (Nat.zero_lt_of_lt hK_lt)
    have hd_ge : K ≤ d := Nat.le_pred_of_lt hK_lt
    have hzd : z ∈ P d x :=
      not_not.mp (Nat.find_min hnot (Nat.sub_lt (Nat.zero_lt_of_lt hK_lt) zero_lt_one))
    refine ⟨d, hd_ge, ?_, ?_⟩
    · rw [hJ_iff]
      rintro ⟨w, hwPz, hwEd⟩
      have hwPd : w ∈ P d x := by
        rw [← hP_eq le_rfl hzd]
        exact hP_anti (Nat.le_succ d) z hwPz
      have hw_cell : w ∈ cell d x := mem_iInter₂.mp hwPd d le_rfl
      have hx_cell : x ∈ cell d x := hcell_mem d x
      have hx_Ed : x ∈ E d := hEmono ((le_max_right M (n x)).trans hd_ge) (hn_mem x)
      have hwx : w = x := hcell_sub d x ⟨hw_cell, hwEd⟩ ⟨hx_cell, hx_Ed⟩
      have hxPz : x ∈ P (d + 1) z := hwx ▸ hwPz
      have hz_succ : z ∈ P (d + 1) x := by
        rw [mem_iInter₂]
        intro j hj
        have hxj : x ∈ cell j z := mem_iInter₂.mp hxPz j hj
        rw [hcell_eq j z x hxj]
        exact hcell_mem j z
      exact hk₁_not (hd_succ ▸ hz_succ)
    · rw [hJ_iff, not_not]
      exact ⟨x, hP_mem (d + 1) x, hEmono ((le_max_right M (n x)).trans hd_ge) (hn_mem x)⟩
  let f : {g : X → X → ℕ // ∀ x y, g x y = g y x} :=
    ⟨fun x y ↦ osc (J x) (J y) - 1, fun x y ↦ by dsimp only; rw [osc_comm]⟩
  let c : {s : Sym2 X // ¬ s.IsDiag} → ℕ := fun s ↦ Sym2.lift f s.1
  refine ⟨c, fun Y hY ↦ ?_⟩
  obtain ⟨hYne, _, hYp⟩ := (nonempty_subtype_homeomorph_rat_iff_preperfect Y).mp hY
  have hind : ∀ r : ℕ, ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ osc (J x) (J y) = r + 1 := by
    intro r
    induction r with
    | zero =>
      obtain ⟨x₀, hx₀⟩ := hYne
      let K := max 0 (n x₀)
      obtain ⟨z₀, ⟨hz₀P, hz₀Y⟩, hne⟩ :=
        preperfect_iff_nhds.mp hYp x₀ hx₀ (P K x₀) ((hP_open K x₀).mem_nhds (hP_mem K x₀))
      obtain ⟨d, hdK, hdJz₀, _⟩ := hJ_jump hz₀P hne
      have hsymm_eq : symmDiff (J x₀) (J z₀) = (J z₀).filter (fun k ↦ K ≤ k) := by
        ext k
        simp only [Finset.mem_symmDiff, Finset.mem_filter]
        constructor
        · rintro (⟨hkx, hkz⟩ | ⟨hkz, hkx⟩)
          · have hkK : k < K := (hJ_lt hkx).trans_le (le_max_right 0 (n x₀))
            exact (hkz ((hJ_cong hz₀P hkK).mpr hkx)).elim
          · refine ⟨hkz, ?_⟩
            by_contra hlt
            push Not at hlt
            exact hkx ((hJ_cong hz₀P hlt).mp hkz)
        · rintro ⟨hkz, hkK⟩
          refine Or.inr ⟨hkz, fun hkx ↦ ?_⟩
          exact (lt_of_lt_of_le (hJ_lt hkx) (le_max_right 0 (n x₀))).not_ge hkK
      have hne_symm : (symmDiff (J x₀) (J z₀)).sort ≠ [] := by
        intro hnil
        have hmem : d ∈ (symmDiff (J x₀) (J z₀)).sort := by
          rw [Finset.mem_sort, hsymm_eq, Finset.mem_filter]
          exact ⟨hdJz₀, hdK⟩
        rw [hnil] at hmem
        simp at hmem
      have hmap_ne : ((symmDiff (J x₀) (J z₀)).sort.map (fun k ↦ decide (k ∈ J x₀))) ≠ [] := by
        simpa using hne_symm
      have hconst : ∀ b ∈ (symmDiff (J x₀) (J z₀)).sort.map (fun k ↦ decide (k ∈ J x₀)),
          b = false := by
        intro b hb
        rw [List.mem_map] at hb
        obtain ⟨k, hk, rfl⟩ := hb
        rw [Finset.mem_sort, hsymm_eq, Finset.mem_filter] at hk
        simp only [decide_eq_false_iff_not]
        intro hkx
        exact (lt_of_lt_of_le (hJ_lt hkx) (le_max_right 0 (n x₀))).not_ge hk.2
      refine ⟨x₀, hx₀, z₀, hz₀Y, Ne.symm hne, ?_⟩
      exact runs_of_const hmap_ne false hconst
    | succ r ih =>
      obtain ⟨x, hxY, y, hyY, _, hosc⟩ := ih
      have hne_symm : (symmDiff (J x) (J y)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [osc, hemp, Finset.sort_empty] at hosc
        simp [runs] at hosc
      let l := (symmDiff (J x) (J y)).sort
      have hl_ne : l ≠ [] := by
        intro hnil
        obtain ⟨k, hk⟩ := hne_symm
        have hmem : k ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hk
        rw [hnil] at hmem
        simp at hmem
      have hstep_gen : ∀ u ∈ Y, ∀ v ∈ Y, ∀ (hosc_uv : osc (J u) (J v) = r + 1),
          (symmDiff (J u) (J v)).sort.getLast
            (fun hnil ↦ by rw [osc, hnil] at hosc_uv; simp [runs] at hosc_uv) ∈ J u →
          ∃ z ∈ Y, u ≠ z ∧ osc (J u) (J z) = r + 2 := by
        intro u huY v hvY hosc_uv hlast_mem
        let K := max (n u) (n v)
        obtain ⟨z, ⟨hzP, hzY⟩, hzne⟩ :=
          preperfect_iff_nhds.mp hYp v hvY (P K v) ((hP_open K v).mem_nhds (hP_mem K v))
        have huz : u ≠ z := by
          rintro rfl
          have hJeq : J u = J v := by
            ext k
            by_cases hk : k < K
            · exact hJ_cong hzP hk
            · push Not at hk
              constructor <;> intro hmem
              · exact ((hJ_lt hmem).trans_le (le_max_left _ _) |>.not_ge hk).elim
              · exact ((hJ_lt hmem).trans_le (le_max_right _ _) |>.not_ge hk).elim
          rw [osc, hJeq, symmDiff_self, Finset.bot_eq_empty, Finset.sort_empty] at hosc_uv
          simp [runs] at hosc_uv
        obtain ⟨d, hdK, hdJz, _⟩ := hJ_jump (M := n u) hzP hzne
        let R : Finset ℕ := (J z).filter (fun k ↦ K ≤ k)
        have hsymm_eq : symmDiff (J u) (J z) = symmDiff (J u) (J v) ∪ R := by
          ext k
          simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_filter, R]
          constructor
          · rintro (⟨hku, hkz⟩ | ⟨hkz, hku⟩)
            · have hkK : k < K := (hJ_lt hku).trans_le (le_max_left _ _)
              exact Or.inl (Or.inl ⟨hku, fun hkv ↦ hkz ((hJ_cong hzP hkK).mpr hkv)⟩)
            · by_cases hkK : k < K
              · exact Or.inl (Or.inr ⟨(hJ_cong hzP hkK).mp hkz, hku⟩)
              · exact Or.inr ⟨hkz, not_lt.mp hkK⟩
          · rintro ((⟨hku, hkv⟩ | ⟨hkv, hku⟩) | ⟨hkz, hkK⟩)
            · have hkK : k < K := (hJ_lt hku).trans_le (le_max_left _ _)
              exact Or.inl ⟨hku, fun hkz ↦ hkv ((hJ_cong hzP hkK).mp hkz)⟩
            · have hkK : k < K := (hJ_lt hkv).trans_le (le_max_right _ _)
              exact Or.inr ⟨(hJ_cong hzP hkK).mpr hkv, hku⟩
            · refine Or.inr ⟨hkz, fun hku ↦ ?_⟩
              exact (lt_of_lt_of_le (hJ_lt hku) (le_max_left _ _)).not_ge hkK
        have hlt_split : ∀ a ∈ symmDiff (J u) (J v), ∀ b ∈ R, a < b := by
          intro a ha b hb
          have haK : a < K := by
            rw [Finset.mem_symmDiff] at ha
            rcases ha with ⟨hau, _⟩ | ⟨hav, _⟩
            · exact (hJ_lt hau).trans_le (le_max_left _ _)
            · exact (hJ_lt hav).trans_le (le_max_right _ _)
          exact haK.trans_le (Finset.mem_filter.mp hb).2
        have hsort_eq : (symmDiff (J u) (J z)).sort =
            (symmDiff (J u) (J v)).sort ++ R.sort := by
          rw [hsymm_eq]
          exact finset_sort_union_of_lt hlt_split
        let bs₁ := (symmDiff (J u) (J v)).sort.map (fun k ↦ decide (k ∈ J u))
        let bs₂ := R.sort.map (fun k ↦ decide (k ∈ J u))
        have hbs₁_ne : bs₁ ≠ [] := by
          intro hnil
          have hlnil : (symmDiff (J u) (J v)).sort = [] := List.map_eq_nil_iff.mp hnil
          rw [osc, hlnil] at hosc_uv
          simp [runs] at hosc_uv
        have hR_ne : R.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hdJz, hdK⟩⟩
        have hRsort_ne : R.sort ≠ [] := by
          intro hnil
          obtain ⟨k, hk⟩ := hR_ne
          have hmem : k ∈ R.sort := (Finset.mem_sort (· ≤ ·)).mpr hk
          rw [hnil] at hmem
          simp at hmem
        have hbs₂_ne : bs₂ ≠ [] := by
          simpa [bs₂] using hRsort_ne
        have hbs₂_const : ∀ b ∈ bs₂, b = false := by
          intro b hb
          rw [List.mem_map] at hb
          obtain ⟨k, hk, rfl⟩ := hb
          rw [Finset.mem_sort, Finset.mem_filter] at hk
          simp only [decide_eq_false_iff_not]
          intro hku
          exact (lt_of_lt_of_le (hJ_lt hku) (le_max_left _ _)).not_ge hk.2
        have hbs₁_last : bs₁.getLast hbs₁_ne = true := by
          simp only [bs₁, List.getLast_map, decide_eq_true_eq]
          exact hlast_mem
        have hbs₂_head : bs₂.head hbs₂_ne = false :=
          hbs₂_const _ (List.head_mem hbs₂_ne)
        have hruns_uz : osc (J u) (J z) = r + 2 := by
          rw [osc, hsort_eq, List.map_append]
          change runs (bs₁ ++ bs₂) = r + 2
          rw [runs_append_of_ne hbs₁_ne hbs₂_ne (by rw [hbs₁_last, hbs₂_head]; decide)]
          have hr1 : runs bs₁ = r + 1 := hosc_uv
          have hr2 : runs bs₂ = 1 := runs_of_const hbs₂_ne false hbs₂_const
          omega
        exact ⟨z, hzY, huz, hruns_uz⟩
      by_cases hlast : l.getLast hl_ne ∈ J x
      · obtain ⟨z, hzY, hxz, hosc_xz⟩ := hstep_gen x hxY y hyY hosc hlast
        exact ⟨x, hxY, z, hzY, hxz, hosc_xz⟩
      · have hlast_mem_symm : l.getLast hl_ne ∈ symmDiff (J x) (J y) :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hl_ne)
        have hlast_y : l.getLast hl_ne ∈ J y := by
          rw [Finset.mem_symmDiff] at hlast_mem_symm
          rcases hlast_mem_symm with ⟨hx, _⟩ | ⟨hy, _⟩
          · exact (hlast hx).elim
          · exact hy
        have hsort_last : ∀ {s₁ s₂ : Finset ℕ} (h1 : s₁.sort ≠ []) (h2 : s₂.sort ≠ []),
            s₁ = s₂ → s₁.sort.getLast h1 = s₂.sort.getLast h2 := by
          rintro s₁ s₂ h1 h2 rfl
          rfl
        have hcomm_sort : (symmDiff (J y) (J x)).sort = l := by
          simp only [l, symmDiff_comm]
        have hlast_y' :
            (symmDiff (J y) (J x)).sort.getLast (by rw [hcomm_sort]; exact hl_ne) ∈ J y := by
          rwa [hsort_last _ hl_ne (symmDiff_comm (J y) (J x))]
        obtain ⟨z, hzY, hyz, hosc_yz⟩ :=
          hstep_gen y hyY x hxY ((osc_comm (J x) (J y) ▸ hosc) : osc (J y) (J x) = r + 1)
            hlast_y'
        exact ⟨y, hyY, z, hzY, hyz, hosc_yz⟩
  rw [← pairImage_def, eq_univ_iff_forall]
  intro r
  obtain ⟨x, hx, y, hy, hne, hosc⟩ := hind r
  refine (mem_pairImage_iff c Y r).mpr ⟨x, hx, y, hy, hne, ?_⟩
  simp only [c, Sym2.lift_mk, f, hosc]
  omega

end TodorcevicWeiss

/-! ### Real-line extraction lemmas -/

section RealLine

/-- Every uncountable set of reals contains an uncountable dense-in-itself (`Preperfect`)
subset, obtained by removing all rational open intervals that meet the set countably. -/
theorem exists_uncountable_preperfect_subset_real {X : Set ℝ} (hX : ¬ X.Countable) :
    ∃ Y ⊆ X, ¬ Y.Countable ∧ Preperfect Y := by
  let ℐ : Set (ℚ × ℚ) := {pq | (Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ∩ X).Countable}
  let Y : Set ℝ := X \ ⋃ pq ∈ ℐ, Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ)
  have hY_sub : Y ⊆ X := sdiff_subset
  have hdiff_cnt : (X \ Y).Countable := by
    have hsub : X \ Y ⊆ ⋃ pq ∈ ℐ, (Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) ∩ X) := by
      intro x ⟨hxX, hxnY⟩
      have hxU : x ∈ ⋃ pq ∈ ℐ, Set.Ioo (pq.1 : ℝ) (pq.2 : ℝ) := by
        by_contra hnot
        exact hxnY ⟨hxX, hnot⟩
      rw [mem_iUnion₂] at hxU ⊢
      obtain ⟨pq, hpq, hxI⟩ := hxU
      exact ⟨pq, hpq, hxI, hxX⟩
    exact ((to_countable ℐ).biUnion fun pq hpq ↦ hpq).mono hsub
  have hY_unc : ¬ Y.Countable := by
    intro hY_cnt
    have hX_sub : X ⊆ Y ∪ (X \ Y) := fun x hx ↦ by
      by_cases hxY : x ∈ Y <;> simp [hx, hxY]
    exact hX ((hY_cnt.union hdiff_cnt).mono hX_sub)
  refine ⟨Y, hY_sub, hY_unc, preperfect_iff_nhds.mpr fun y hyY U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨p, hpy_lo, hpy_hi⟩ := exists_rat_btwn (sub_lt_self y hε)
  obtain ⟨q, hyq_lo, hyq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right y hε)
  have hpq_not : (p, q) ∉ ℐ := by
    intro hmem
    apply hyY.2
    exact mem_iUnion₂.mpr ⟨(p, q), hmem, hpy_hi, hyq_lo⟩
  have hIoo_sub : Set.Ioo (p : ℝ) (q : ℝ) ⊆ U := by
    intro z ⟨hzp, hzq⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hnonempty : ((Set.Ioo (p : ℝ) (q : ℝ) ∩ Y) \ {y}).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hsub : Set.Ioo (p : ℝ) (q : ℝ) ∩ X ⊆ {y} ∪ (X \ Y) := by
      intro z ⟨hzI, hzX⟩
      by_cases hzY : z ∈ Y
      · exact Or.inl (hemp ⟨hzI, hzY⟩)
      · exact Or.inr ⟨hzX, hzY⟩
    exact hpq_not (((countable_singleton y).union hdiff_cnt).mono hsub)
  obtain ⟨z, ⟨hzI, hzY⟩, hzy⟩ := hnonempty
  exact ⟨z, ⟨hIoo_sub hzI, hzY⟩, hzy⟩

/-- In a second-countable metric space, every nonempty `Preperfect` subset contains a subset
homeomorphic to `ℚ`. -/
theorem exists_homeomorph_rat_subset_of_preperfect {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] {Y : Set X} (hYne : Y.Nonempty) (hYp : Preperfect Y) :
    ∃ Z ⊆ Y, Nonempty (Z ≃ₜ ℚ) := by
  have _ : Nonempty Y := hYne.to_subtype
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := exists_countable_dense Y
  let Z : Set X := Subtype.val '' D₀
  have hZY : Z ⊆ Y := by
    rintro _ ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  have hZ_cnt : Z.Countable := hD₀_cnt.image _
  have hZ_ne : Z.Nonempty := by
    obtain ⟨d, hd⟩ := hD₀_dense.nonempty
    exact ⟨d.1, d, hd, rfl⟩
  have hZ_prep : Preperfect Z := by
    rw [preperfect_iff_nhds]
    intro z hzZ U hU
    obtain ⟨V, hVU, hVo, hzV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, ⟨hyV, hyY⟩, hyz⟩ := preperfect_iff_nhds.mp hYp z (hZY hzZ) V (hVo.mem_nhds hzV)
    have hopen_sub : IsOpen (Subtype.val ⁻¹' (V \ {z}) : Set Y) :=
      (hVo.sdiff isClosed_singleton).preimage continuous_subtype_val
    have hne_sub : (Subtype.val ⁻¹' (V \ {z}) : Set Y).Nonempty := ⟨⟨y, hyY⟩, hyV, hyz⟩
    obtain ⟨⟨w, hwY⟩, hw_sub, hw_D₀⟩ := hD₀_dense.inter_open_nonempty _ hopen_sub hne_sub
    exact ⟨w, ⟨hVU hw_sub.1, ⟨⟨w, hwY⟩, hw_D₀, rfl⟩⟩, hw_sub.2⟩
  exact ⟨Z, hZY, (nonempty_subtype_homeomorph_rat_iff_preperfect Z).mpr ⟨hZ_ne, hZ_cnt, hZ_prep⟩⟩

/-- Every uncountable subset of `ℝ` contains a subset homeomorphic to `ℚ`. -/
theorem exists_homeomorph_rat_subset_of_uncountable_real {X : Set ℝ} (hX : ¬ X.Countable) :
    ∃ Z ⊆ X, Nonempty (Z ≃ₜ ℚ) := by
  obtain ⟨Y, hYX, hYunc, hYp⟩ := exists_uncountable_preperfect_subset_real hX
  have hYne : Y.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hYunc (hemp ▸ countable_empty)
  obtain ⟨Z, hZY, hZ⟩ := exists_homeomorph_rat_subset_of_preperfect hYne hYp
  exact ⟨Z, hZY.trans hYX, hZ⟩

/-- Every subset of `ℝ` homeomorphic to `ℚ` contains a subset order-isomorphic to `ℚ`. -/
theorem exists_orderIso_rat_subset_of_homeomorph_rat {X : Set ℝ} (hX : Nonempty (X ≃ₜ ℚ)) :
    ∃ Z ⊆ X, Nonempty (Z ≃o ℚ) := by
  obtain ⟨e⟩ := hX
  have _ : Infinite X := Infinite.of_injective e.symm e.symm.injective
  have _ : Countable X := e.injective.countable
  have _ : PerfectSpace X := (e.perfectSpace_iff).mpr perfectSpace_rat
  let r : X → X → Prop := fun x y ↦ Set.Ioo (min x.1 y.1) (max x.1 y.1) ∩ X = ∅
  have hr_open_absurd : ∀ a b c : X, a.1 < b.1 → b.1 < c.1 →
      (Set.Ioo a.1 b.1 ∩ X = ∅) → (Set.Ioo b.1 c.1 ∩ X = ∅) → False := by
    intro a b c hab hbc h1 h2
    have hpre : (Subtype.val ⁻¹' Set.Ioo a.1 c.1 : Set X) = {b} := by
      ext x
      simp only [mem_preimage, Set.mem_Ioo, mem_singleton_iff]
      constructor
      · intro ⟨hax, hxc⟩
        rcases lt_trichotomy x.1 b.1 with hlt | heq | hgt
        · exfalso
          have hx1 : x.1 ∈ Set.Ioo a.1 b.1 ∩ X := ⟨⟨hax, hlt⟩, x.2⟩
          rw [h1] at hx1
          exact hx1
        · exact Subtype.ext heq
        · exfalso
          have hx2 : x.1 ∈ Set.Ioo b.1 c.1 ∩ X := ⟨⟨hgt, hxc⟩, x.2⟩
          rw [h2] at hx2
          exact hx2
      · rintro rfl
        exact ⟨hab, hbc⟩
    have hopen : IsOpen ({b} : Set X) :=
      hpre ▸ isOpen_Ioo.preimage continuous_subtype_val
    exact PerfectSpace.not_isOpen_singleton b hopen
  have hr_not_between : ∀ {u v w : X}, u.1 < v.1 → v.1 < w.1 → ¬ r u w := by
    intro u v w huv hvw huw
    have hmem : v.1 ∈ Set.Ioo (min u.1 w.1) (max u.1 w.1) ∩ X := by
      rw [min_eq_left (huv.trans hvw).le, max_eq_right (huv.trans hvw).le]
      exact ⟨⟨huv, hvw⟩, v.2⟩
    rw [huw] at hmem
    exact hmem
  have hr_refl : ∀ x : X, r x x := fun x ↦ by
    dsimp [r]
    simp
  have hr_symm : ∀ x y : X, r x y → r y x := fun x y h ↦ by
    simpa [r, min_comm, max_comm] using h
  have hr_trans : ∀ x y z : X, r x y → r y z → r x z := by
    intro x y z hxy hyz
    by_cases heq : x = y ∨ y = z ∨ x = z
    · rcases heq with rfl | rfl | rfl
      · exact hyz
      · exact hxy
      · exact hr_refl x
    push Not at heq
    rcases heq with ⟨hxy_ne, hyz_ne, hxz_ne⟩
    exfalso
    rcases lt_trichotomy x.1 y.1 with hxy_lt | hxy_eq | hyx_lt
    · rcases lt_trichotomy y.1 z.1 with hyz_lt | hyz_eq | hzy_lt
      · exact hr_open_absurd x y z hxy_lt hyz_lt
          (by simpa [r, min_eq_left hxy_lt.le, max_eq_right hxy_lt.le] using hxy)
          (by simpa [r, min_eq_left hyz_lt.le, max_eq_right hyz_lt.le] using hyz)
      · exact hyz_ne (Subtype.ext hyz_eq)
      · rcases lt_trichotomy x.1 z.1 with hxz_lt | hxz_eq | hzx_lt
        · exact hr_not_between hxz_lt hzy_lt hxy
        · exact hxz_ne (Subtype.ext hxz_eq)
        · exact hr_not_between hzx_lt hxy_lt (hr_symm y z hyz)
    · exact hxy_ne (Subtype.ext hxy_eq)
    · rcases lt_trichotomy y.1 z.1 with hyz_lt | hyz_eq | hzy_lt
      · rcases lt_trichotomy x.1 z.1 with hxz_lt | hxz_eq | hzx_lt
        · exact hr_not_between hyx_lt hxz_lt hyz
        · exact hxz_ne (Subtype.ext hxz_eq)
        · exact hr_not_between hyz_lt hzx_lt (hr_symm x y hxy)
      · exact hyz_ne (Subtype.ext hyz_eq)
      · exact hr_open_absurd z y x hzy_lt hyx_lt
          (by simpa [r, min_eq_right hzy_lt.le, max_eq_left hzy_lt.le] using hyz)
          (by simpa [r, min_eq_right hyx_lt.le, max_eq_left hyx_lt.le] using hxy)
  let s : Setoid X := ⟨r, ⟨hr_refl, @hr_symm, @hr_trans⟩⟩
  have hclass_fin : ∀ x : X, {y : X | s.r x y}.Finite := by
    intro x
    have hlt_sub : {y : X | s.r x y ∧ y.1 < x.1}.Subsingleton := by
      intro a ⟨hxa, hax⟩ b ⟨hxb, hbx⟩
      rcases lt_trichotomy a.1 b.1 with hab | heq | hba
      · exact (hr_not_between hab hbx (hr_symm x a hxa)).elim
      · exact Subtype.ext heq
      · exact (hr_not_between hba hax (hr_symm x b hxb)).elim
    have hgt_sub : {y : X | s.r x y ∧ x.1 < y.1}.Subsingleton := by
      intro a ⟨hxa, hax⟩ b ⟨hxb, hbx⟩
      rcases lt_trichotomy a.1 b.1 with hab | heq | hba
      · exact (hr_not_between hax hab hxb).elim
      · exact Subtype.ext heq
      · exact (hr_not_between hbx hba hxa).elim
    have hcov : {y : X | s.r x y} ⊆
        {x} ∪ {y : X | s.r x y ∧ y.1 < x.1} ∪ {y : X | s.r x y ∧ x.1 < y.1} := by
      intro y hy
      rcases lt_trichotomy y.1 x.1 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hy, hlt⟩)
      · exact Or.inl (Or.inl (Subtype.ext heq))
      · exact Or.inr ⟨hy, hgt⟩
    exact (((finite_singleton x).union hlt_sub.finite).union hgt_sub.finite).subset hcov
  let Y : Set ℝ := Set.range (fun q : Quotient s ↦ (Quotient.out q).1)
  have hYX : Y ⊆ X := by
    rintro _ ⟨q, rfl⟩
    exact (Quotient.out q).2
  have hY_inf : Y.Infinite := by
    intro hY_fin
    have hX_cov : (Set.univ : Set X) ⊆ ⋃ y ∈ Y, {x : X | ∃ hy : y ∈ X, s.r ⟨y, hy⟩ x} := by
      intro x _
      let y : X := Quotient.out (Quotient.mk s x)
      refine mem_iUnion₂.mpr ⟨y.1, ⟨Quotient.mk s x, rfl⟩, y.2, ?_⟩
      exact Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    have hX_fin : (Set.univ : Set X).Finite := by
      refine (hY_fin.biUnion fun y _ ↦ ?_).subset hX_cov
      by_cases hyX : y ∈ X
      · exact (hclass_fin ⟨y, hyX⟩).subset fun x ⟨_, hx⟩ ↦ hx
      · simp [hyX]
    exact Set.infinite_univ hX_fin
  have hY_dense : ∀ x ∈ Y, ∀ z ∈ Y, x < z → ∃ y ∈ Y, x < y ∧ y < z := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hxz
    let x₀ : X := Quotient.out q₁
    let z₀ : X := Quotient.out q₂
    have hne_q : q₁ ≠ q₂ := fun heq ↦ hxz.ne (by simp [heq])
    have hnot_r : ¬ s.r x₀ z₀ := fun hr ↦
      hne_q ((Quotient.out_eq q₁).symm.trans ((Quotient.sound hr).trans (Quotient.out_eq q₂)))
    have hIoo_ne : (Subtype.val ⁻¹' Set.Ioo x₀.1 z₀.1 : Set X).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      apply hnot_r
      change Set.Ioo (min x₀.1 z₀.1) (max x₀.1 z₀.1) ∩ X = ∅
      rw [min_eq_left hxz.le, max_eq_right hxz.le]
      ext a
      simp only [mem_inter_iff, Set.mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro ha haX
      have : (⟨a, haX⟩ : X) ∈ (Subtype.val ⁻¹' Set.Ioo x₀.1 z₀.1 : Set X) := ha
      rw [hemp] at this
      exact this
    have hIoo_inf : (Subtype.val ⁻¹' Set.Ioo x₀.1 z₀.1 : Set X).Infinite :=
      IsOpen.infinite_of_nonempty (isOpen_Ioo.preimage continuous_subtype_val) hIoo_ne
    have hdiff_ne : ((Subtype.val ⁻¹' Set.Ioo x₀.1 z₀.1 : Set X) \
        ({w : X | s.r x₀ w} ∪ {w : X | s.r z₀ w})).Nonempty :=
      (hIoo_inf.sdiff ((hclass_fin x₀).union (hclass_fin z₀))).nonempty
    obtain ⟨w, hwIoo, hwn⟩ := hdiff_ne
    have hwx : ¬ s.r x₀ w := fun h ↦ hwn (Or.inl h)
    have hwz : ¬ s.r z₀ w := fun h ↦ hwn (Or.inr h)
    let y₀ : X := Quotient.out (Quotient.mk s w)
    have hyw : s.r y₀ w := Quotient.exact (Quotient.out_eq (Quotient.mk s w))
    have hxy_le : x₀.1 ≤ y₀.1 := by
      by_contra hlt
      push Not at hlt
      exact hr_not_between hlt hwIoo.1 hyw
    have hyz_le : y₀.1 ≤ z₀.1 := by
      by_contra hlt
      push Not at hlt
      exact hr_not_between hwIoo.2 hlt (hr_symm y₀ w hyw)
    have hxy_ne : y₀.1 ≠ x₀.1 := fun heq ↦ by
      apply hwx
      have hyeq : y₀ = x₀ := Subtype.ext heq
      exact hr_symm y₀ w (hyeq ▸ hyw) |> fun _ ↦ hr_symm w x₀ (hyeq ▸ hr_symm y₀ w hyw)
    have hyz_ne : y₀.1 ≠ z₀.1 := fun heq ↦ by
      apply hwz
      have hyeq : y₀ = z₀ := Subtype.ext heq
      exact hr_symm w z₀ (hyeq ▸ hr_symm y₀ w hyw)
    refine ⟨y₀.1, ⟨Quotient.mk s w, rfl⟩, ?_, ?_⟩
    · exact lt_of_le_of_ne hxy_le (Ne.symm hxy_ne)
    · exact lt_of_le_of_ne hyz_le hyz_ne
  let Z : Set ℝ := {y ∈ Y | (∃ a ∈ Y, a < y) ∧ (∃ b ∈ Y, y < b)}
  have hZY : Z ⊆ Y := fun _ hy ↦ hy.1
  have hZ_cnt : Countable Z :=
    ((countable_coe_iff.mp ‹Countable X›).mono (hZY.trans hYX)).to_subtype
  have hZ_ne : Nonempty Z := by
    have hmin_sub : {y ∈ Y | ¬ ∃ a ∈ Y, a < y}.Subsingleton := by
      intro y₁ ⟨hy₁, h1⟩ y₂ ⟨hy₂, h2⟩
      push Not at h1 h2
      exact le_antisymm (h1 y₂ hy₂) (h2 y₁ hy₁)
    have hmax_sub : {y ∈ Y | ¬ ∃ b ∈ Y, y < b}.Subsingleton := by
      intro y₁ ⟨hy₁, h1⟩ y₂ ⟨hy₂, h2⟩
      push Not at h1 h2
      exact le_antisymm (h2 y₁ hy₁) (h1 y₂ hy₂)
    have hdiff_sub : Y \ Z ⊆ {y ∈ Y | ¬ ∃ a ∈ Y, a < y} ∪ {y ∈ Y | ¬ ∃ b ∈ Y, y < b} := by
      rintro y ⟨hyY, hynZ⟩
      by_cases h1 : ∃ a ∈ Y, a < y
      · right; refine ⟨hyY, fun h2 ↦ hynZ ⟨hyY, h1, h2⟩⟩
      · left; exact ⟨hyY, h1⟩
    have hdiff_fin : (Y \ Z).Finite := (hmin_sub.finite.union hmax_sub.finite).subset hdiff_sub
    obtain ⟨z, hz⟩ := (hY_inf.sdiff hdiff_fin).nonempty
    refine ⟨⟨z, hz.1, ?_⟩⟩
    by_contra hnot
    exact hz.2 ⟨hz.1, fun hzZ ↦ hnot hzZ.2⟩
  have hZ_dense : DenselyOrdered Z := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ by
    obtain ⟨y, hyY, huy, hyv⟩ := hY_dense u hu.1 v hv.1 huv
    exact ⟨⟨y, hyY, ⟨u, hu.1, huy⟩, ⟨v, hv.1, hyv⟩⟩, huy, hyv⟩⟩
  have hZ_noMin : NoMinOrder Z := ⟨fun ⟨y, hyY, ⟨a, haY, hay⟩, hy_max⟩ ↦ by
    obtain ⟨b, hbY, hab, hby⟩ := hY_dense a haY y hyY hay
    exact ⟨⟨b, hbY, ⟨a, haY, hab⟩, ⟨y, hyY, hby⟩⟩, hby⟩⟩
  have hZ_noMax : NoMaxOrder Z := ⟨fun ⟨y, hyY, hy_min, ⟨c, hcY, hyc⟩⟩ ↦ by
    obtain ⟨b, hbY, hyb, hbc⟩ := hY_dense y hyY c hcY hyc
    exact ⟨⟨b, hbY, ⟨y, hyY, hyb⟩, ⟨c, hcY, hbc⟩⟩, hyb⟩⟩
  obtain ⟨iso⟩ := Order.iso_of_countable_dense Z ℚ
  exact ⟨Z, hZY.trans hYX, ⟨iso⟩⟩

end RealLine

end Papers.arxiv_2405_18431
