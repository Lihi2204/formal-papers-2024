module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.HilbertFunction

/-!
# Algebraic, Lattice-Counting, and Convex Analytic Foundations

This module formalizes the standalone combinatorial, algebraic, and analytic building blocks used
in the study of tropical Hilbert functions and tropical degrees of 1-dimensional tropical
prevarieties.

## Main declarations

* `Papers.«arxiv-2404.06440».IsCoOrdered`, `Papers.«arxiv-2404.06440».coOrdered_sum_dot_lt`:
  co-ordered vector families have strictly minimal diagonal matching sum, making their Gram matrix
  tropically nonsingular.
* `Papers.«arxiv-2404.06440».lineOrbitCount`, `Papers.«arxiv-2404.06440».card_image_line_eq`,
  `Papers.«arxiv-2404.06440».lineOrbitCount_eq`: exact sharp count of equivalence classes of
  degree-at-most-`k` bivariate monomials along a rational line `{p X₁ + q X₂ = r}` with
  `Int.gcd p q = 1`.
* `Papers.«arxiv-2404.06440».exists_polynomial_card_not_above`,
  `Papers.«arxiv-2404.06440».exists_polynomial_card_semigroup_grade`,
  `Papers.«arxiv-2404.06440».exists_polynomial_card_linear_image_le`: eventual polynomiality of
  graded standard-monomial and finitely generated submonoid Hilbert functions.
* `Papers.«arxiv-2404.06440».exists_mem_ball_forall_ne_zero`: hyperplane avoidance in an open box
  around any point in `ℝ^s`.
* `Papers.«arxiv-2404.06440».tendsto_div_ereal_of_supermult`,
  `Papers.«arxiv-2404.06440».exists_tendsto_div_of_supermult_bddAbove`: convergence of `a q / q`
  for monotone, weakly supermultiplicative sequences.
* `Papers.«arxiv-2404.06440».strictlyConvex_piecewise_min_breakpoints`: all slopes occur and the
  breakpoints are strictly separated for a tropical univariate polynomial with strictly convex
  coefficients.
* `Papers.«arxiv-2404.06440».concave_tail_halving_strict_min`,
  `Papers.«arxiv-2404.06440».concave_tail_halving`: halving-tail lemma isolating the active
  initial slopes above a cutoff on `[0, ∞)`.

## Source correspondence

Results correspond to `min-plus_Hilbert-2.tex` (arXiv:2404.06440):
* `IsCoOrdered`, `coOrdered_sum_dot_lt`: Lemma 2.1 (`\label{co-ordered}`) and Remark 2.2
  (`\label{Gram}`).
* `exists_polynomial_card_not_above`, `exists_polynomial_card_linear_image_le`: Remark 2.4
  (`\label{semigroup}`).
* `lineOrbitCount`, `card_image_line_eq`: Proposition 2.5 (`\label{line}`, repaired sharp count).
* `exists_mem_ball_forall_ne_zero`: perturbation step in Theorem 3.1 (`\label{degree}`) and
  higher-dimensional star constructions.
* `tendsto_div_ereal_of_supermult`, `exists_tendsto_div_of_supermult_bddAbove`: Lemma 3.2
  (`\label{subadditivity}`).
* `strictlyConvex_piecewise_min_breakpoints`: unlabelled univariate convex-sequence lemma in
  Section 3.
* `concave_tail_halving_strict_min`, `concave_tail_halving`: Lemma 4.6 (`\label{concave}`).

-/

@[expose] public section

namespace Papers.arxiv_2404_06440

open scoped BigOperators Topology

/-! ### Co-ordered vector families -/

/-- Two families of vectors `u v : Fin s → Fin m → ℝ` are *co-ordered* if in every coordinate `j`,
`u i₁ j ≤ u i₂ j` holds if and only if `v i₂ j ≤ v i₁ j`. -/
def IsCoOrdered {s m : ℕ} (u v : Fin s → Fin m → ℝ) : Prop :=
  ∀ i₁ i₂ j, (u i₁ j ≤ u i₂ j ↔ v i₂ j ≤ v i₁ j)

/-- Unfolding lemma for `IsCoOrdered`. -/
theorem isCoOrdered_iff {s m : ℕ} (u v : Fin s → Fin m → ℝ) :
    IsCoOrdered u v ↔ ∀ i₁ i₂ j, (u i₁ j ≤ u i₂ j ↔ v i₂ j ≤ v i₁ j) :=
  Iff.rfl

private def stepPairs : List ℝ → List (ℝ × ℝ)
  | a :: b :: rest => (a, b) :: stepPairs (b :: rest)
  | _ => []

private theorem stepPairs_lt :
    ∀ {L : List ℝ}, L.Pairwise (· < ·) → ∀ ab ∈ stepPairs L, ab.1 < ab.2
  | a :: b :: rest, hpw, ab, hab => by
    rcases List.mem_cons.1 (by simpa [stepPairs] using hab) with rfl | hmem
    · exact (List.pairwise_cons.1 hpw).1 b (by simp)
    · exact stepPairs_lt (List.pairwise_cons.1 hpw).2 ab hmem
  | [], _, _, h | [_], _, _, h => by simp [stepPairs] at h

private theorem stepPairs_snd_mem : ∀ {L : List ℝ}, ∀ ab ∈ stepPairs L, ab.2 ∈ L
  | a :: b :: rest, ab, hab =>
    (List.mem_cons.1 (by simpa [stepPairs] using hab)).elim (fun h ↦ by subst h; simp)
      fun h ↦ List.mem_cons_of_mem a (stepPairs_snd_mem (L := b :: rest) ab h)
  | [], _, h | [_], _, h => by simp [stepPairs] at h

private theorem eq_head_add_sum_stepPairs :
    ∀ (a₀ : ℝ) (t : List ℝ), (a₀ :: t).Pairwise (· < ·) → ∀ x ∈ a₀ :: t,
      x = a₀ + ((stepPairs (a₀ :: t)).map fun ab ↦ if ab.2 ≤ x then ab.2 - ab.1 else 0).sum
  | a₀, [], _, x, hx => by simp only [List.mem_singleton] at hx; simp [hx, stepPairs]
  | a₀, b :: rest, hpw, x, hx => by
    have hpw_tail := (List.pairwise_cons.1 hpw).2
    have ha₀_lt := (List.pairwise_cons.1 hpw).1
    rcases List.mem_cons.1 hx with rfl | hx_tail
    · have hzero : ((stepPairs (b :: rest)).map fun ab ↦
          if ab.2 ≤ x then ab.2 - ab.1 else 0).sum = 0 := List.sum_eq_zero fun r hr ↦ by
        obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 hr
        exact ite_eq_right (not_le.2 (ha₀_lt ab.2 (stepPairs_snd_mem (L := b :: rest) ab hab)))
      simp [stepPairs, not_le.2 (ha₀_lt b (by simp)), hzero]
    · have hb_le : b ≤ x := (List.mem_cons.1 hx_tail).elim (fun h ↦ h ▸ le_rfl)
        fun hx_rest ↦ ((List.pairwise_cons.1 hpw_tail).1 x hx_rest).le
      have ih := eq_head_add_sum_stepPairs b rest hpw_tail x hx_tail
      simp only [stepPairs, List.map_cons, List.sum_cons, ite_eq_left hb_le]; linarith

private theorem exists_mem_stepPairs_snd :
    ∀ (a₀ : ℝ) (t : List ℝ), (a₀ :: t).Pairwise (· < ·) → ∀ x ∈ a₀ :: t, x ≠ a₀ →
      ∃ ab ∈ stepPairs (a₀ :: t), ab.2 = x
  | a₀, [], _, x, hx, hne => absurd (List.mem_singleton.1 hx) hne
  | a₀, b :: rest, hpw, x, hx, hne => by
    have hpw_tail := (List.pairwise_cons.1 hpw).2
    rcases List.mem_cons.1 hx with rfl | hx_tail
    · exact absurd rfl hne
    · rcases List.mem_cons.1 hx_tail with rfl | hx_rest
      · exact ⟨(a₀, x), by simp [stepPairs], rfl⟩
      · obtain ⟨ab, hab, h2⟩ := exists_mem_stepPairs_snd b rest hpw_tail x hx_tail
          ((List.pairwise_cons.1 hpw_tail).1 x hx_rest).ne'
        exact ⟨ab, by simp [stepPairs, hab], h2⟩

private theorem list_sum_map_le {α : Type*} (L : List α) (f g : α → ℝ)
    (hle : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hle x (by simp)) (ih fun y hy ↦ hle y (by simp [hy]))

private theorem list_sum_map_lt {α : Type*} (L : List α) (f g : α → ℝ)
    (hle : ∀ x ∈ L, f x ≤ g x) {x₀ : α} (hx₀ : x₀ ∈ L) (hlt : f x₀ < g x₀) :
    (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => simp at hx₀
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx₀ with rfl | hxs
    · exact add_lt_add_of_lt_of_le hlt (list_sum_map_le xs f g fun y hy ↦ hle y (by simp [hy]))
    · exact add_lt_add_of_le_of_lt (hle x (by simp)) (ih (fun y hy ↦ hle y (by simp [hy])) hxs)

private theorem sum_filter_le_sum_filter_perm {s : ℕ} (p q : Fin s → ℝ)
    (hpq : ∀ i₁ i₂, p i₁ ≤ p i₂ ↔ q i₂ ≤ q i₁) (π : Equiv.Perm (Fin s)) (b : ℝ) :
    let S := Finset.univ.filter (fun i ↦ b ≤ p i)
    (∑ i ∈ S, q i ≤ ∑ i ∈ S, q (π i)) ∧
      ((∃ i, (b ≤ p i) ≠ (b ≤ p (π i))) → ∑ i ∈ S, q i < ∑ i ∈ S, q (π i)) := by
  intro S
  have hcard : S.card = (S.image π).card := (Finset.card_image_of_injective S π.injective).symm
  rw [← Finset.sum_image (fun x _ y _ h ↦ π.injective h)]
  let A := S \ S.image π; let B := S.image π \ S
  have hA_eq : ∑ i ∈ S, q i = (∑ i ∈ S ∩ S.image π, q i) + ∑ i ∈ A, q i := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₂ := S.image π)),
      show S \ (S ∩ S.image π) = A by ext x; simp [A], add_comm]
  have hB_eq : ∑ j ∈ S.image π, q j = (∑ j ∈ S ∩ S.image π, q j) + ∑ j ∈ B, q j := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := S.image π)),
      show S.image π \ (S ∩ S.image π) = B by ext x; simp [B], add_comm]
  have hAB_card : A.card = B.card := by
    have h1 := Finset.card_sdiff_add_card_inter S (S.image π)
    have h2 := Finset.card_sdiff_add_card_inter (S.image π) S
    rw [Finset.inter_comm (S.image π) S, ← hcard] at h2; dsimp only [A, B]; omega
  have hAB_lt : ∀ i ∈ A, ∀ j ∈ B, q i < q j := fun i hi j hj ↦ by
    simp only [A, B, S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact not_le.1 fun hq ↦ (not_le.2 (lt_of_lt_of_le (not_le.1 hj.2) hi.1)) ((hpq i j).2 hq)
  have hsum_lt : A.Nonempty → ∑ i ∈ A, q i < ∑ j ∈ B, q j := fun hAne ↦ by
    have hBne : B.Nonempty := Finset.card_pos.1 (hAB_card ▸ hAne.card_pos)
    obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image A q hAne
    have hleA : ∑ i ∈ A, q i ≤ (A.card : ℝ) * q i₁ :=
      (Finset.sum_le_sum hmax).trans_eq (by simp)
    have hltB : (B.card : ℝ) * q i₁ < ∑ j ∈ B, q j :=
      (by simp : (B.card : ℝ) * q i₁ = ∑ _j ∈ B, q i₁).symm ▸
        Finset.sum_lt_sum (fun j hj ↦ (hAB_lt i₁ hi₁ j hj).le)
          (let ⟨j₀, hj₀⟩ := hBne; ⟨j₀, hj₀, hAB_lt i₁ hi₁ j₀ hj₀⟩)
    rw [← hAB_card] at hltB; exact hleA.trans_lt hltB
  refine ⟨?_, ?_⟩
  · rw [hA_eq, hB_eq]
    by_cases hAne : A.Nonempty
    · linarith [hsum_lt hAne]
    · have hAemp := Finset.not_nonempty_iff_eq_empty.1 hAne
      have hBemp : B = ∅ := Finset.card_eq_zero.1 (hAB_card ▸ Finset.card_eq_zero.2 hAemp)
      simp [hAemp, hBemp]
  · rintro ⟨i, hne⟩
    have hAne : A.Nonempty := by
      by_contra hAne
      have hSeq : S.image π = S :=
        (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.1
          (Finset.not_nonempty_iff_eq_empty.1 hAne)) hcard.ge).symm
      by_cases hi : b ≤ p i
      · have hpi : π i ∈ S := hSeq ▸ Finset.mem_image_of_mem π
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        exact hne (eq_iff_iff.2 ⟨fun _ ↦ (Finset.mem_filter.1 hpi).2, fun _ ↦ hi⟩)
      · have hpi_n : ¬ b ≤ p (π i) := fun hpi ↦ by
          have hmem : π i ∈ S.image π := hSeq.symm ▸ (by simpa [S] using hpi)
          obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.1 hmem
          have hji : j = i := π.injective hj_eq
          exact hi (hji ▸ (Finset.mem_filter.1 hj).2)
        exact hne (eq_iff_iff.2 ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hpi_n⟩)
    rw [hA_eq, hB_eq]; linarith [hsum_lt hAne]

private theorem coOrdered_1d_sum_mul_decomp {s : ℕ} (hs : 0 < s) (p : Fin s → ℝ) :
    ∃ (a₀ : ℝ) (t : List ℝ), (a₀ :: t).Pairwise (· < ·) ∧ (∀ x ∈ a₀ :: t, a₀ ≤ x) ∧
      (∀ i : Fin s, p i ∈ a₀ :: t) ∧
      (∀ f : Fin s → ℝ, ∑ i, p i * f i = a₀ * ∑ i, f i +
        ((stepPairs (a₀ :: t)).map fun ab ↦
          (ab.2 - ab.1) * ∑ i ∈ Finset.univ.filter (fun i ↦ ab.2 ≤ p i), f i).sum) := by
  classical
  let P := Finset.univ.image p
  have hPne : P.Nonempty := ⟨p ⟨0, hs⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let L := P.sort (· ≤ ·)
  have hLne : L ≠ [] := fun h ↦ hPne.ne_empty (Finset.card_eq_zero.1
    (by simpa [L, Finset.length_sort] using congrArg List.length h))
  rcases List.exists_cons_of_ne_nil hLne with ⟨a₀, t, hL⟩
  have hpw : (a₀ :: t).Pairwise (· < ·) := by rw [← hL]; exact (Finset.sortedLT_sort P).pairwise
  have hp_mem : ∀ i : Fin s, p i ∈ a₀ :: t := fun i ↦ by
    rw [← hL]; exact (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨a₀, t, hpw, fun x hx ↦ ?_, hp_mem, fun f ↦ ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx_tail
    · exact le_rfl
    · exact ((List.pairwise_cons.1 hpw).1 x hx_tail).le
  · have hp_eq (i : Fin s) :
        p i = a₀ + ((stepPairs (a₀ :: t)).map fun ab ↦
          if ab.2 ≤ p i then ab.2 - ab.1 else 0).sum :=
      eq_head_add_sum_stepPairs a₀ t hpw (p i) (hp_mem i)
    calc
      ∑ i, p i * f i = ∑ i, (a₀ + ((stepPairs (a₀ :: t)).map fun ab ↦
          if ab.2 ≤ p i then ab.2 - ab.1 else 0).sum) * f i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← hp_eq i]
      _ = ∑ i, a₀ * f i + ∑ i, ((stepPairs (a₀ :: t)).map fun ab ↦
          (if ab.2 ≤ p i then ab.2 - ab.1 else 0) * f i).sum := by
        simp_rw [add_mul, Finset.sum_add_distrib, List.sum_map_mul_right]
      _ = a₀ * ∑ i, f i + ((stepPairs (a₀ :: t)).map fun ab ↦
          (ab.2 - ab.1) * ∑ i ∈ Finset.univ.filter (fun i ↦ ab.2 ≤ p i), f i).sum := by
        rw [Finset.mul_sum]; congr 1
        induction stepPairs (a₀ :: t) with
        | nil => simp
        | cons ab rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]; rw [ih]; congr 1
          simp only [ite_mul, zero_mul, Finset.mul_sum, ← Finset.sum_filter]

/-- One-dimensional rearrangement inequality for co-ordered sequences: if `p, q : Fin s → ℝ`
satisfy `p i₁ ≤ p i₂ ↔ q i₂ ≤ q i₁` for all `i₁, i₂`, then the identity permutation minimizes
`∑ i, p i * q (π i)`. -/
theorem coOrdered_1d_sum_mul_le {s : ℕ} (p q : Fin s → ℝ)
    (hpq : ∀ i₁ i₂, p i₁ ≤ p i₂ ↔ q i₂ ≤ q i₁) (π : Equiv.Perm (Fin s)) :
    ∑ i, p i * q i ≤ ∑ i, p i * q (π i) := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · obtain ⟨a₀, t, hpw, _, _, hdecomp⟩ := coOrdered_1d_sum_mul_decomp hs p
    rw [hdecomp q, hdecomp (fun i ↦ q (π i)), Equiv.sum_comp π q]
    gcongr
    exact list_sum_map_le (stepPairs (a₀ :: t)) _ _ fun ab hab ↦
      mul_le_mul_of_nonneg_left (sum_filter_le_sum_filter_perm p q hpq π ab.2).1
        (sub_pos.2 (stepPairs_lt hpw ab hab)).le

/-- Strict 1D rearrangement inequality: if `p, q : Fin s → ℝ` satisfy
`p i₁ ≤ p i₂ ↔ q i₂ ≤ q i₁` and `p (π i) ≠ p i` for some `i`, then
`∑ i, p i * q i < ∑ i, p i * q (π i)`. -/
theorem coOrdered_1d_sum_mul_lt {s : ℕ} (p q : Fin s → ℝ)
    (hpq : ∀ i₁ i₂, p i₁ ≤ p i₂ ↔ q i₂ ≤ q i₁) (π : Equiv.Perm (Fin s))
    (hne : ∃ i, p (π i) ≠ p i) :
    ∑ i, p i * q i < ∑ i, p i * q (π i) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨a₀, t, hpw, ha₀_le, hp_mem, hdecomp⟩ := coOrdered_1d_sum_mul_decomp i₀.pos p
  rw [hdecomp q, hdecomp (fun i ↦ q (π i)), Equiv.sum_comp π q]
  gcongr
  let b := max (p i₀) (p (π i₀))
  have hb_mem : b ∈ a₀ :: t :=
    (le_total (p i₀) (p (π i₀))).elim (fun h ↦ by simpa [b, h] using hp_mem (π i₀))
      fun h ↦ by simpa [b, h] using hp_mem i₀
  have hb_ne : b ≠ a₀ := by
    have hmin_lt : min (p i₀) (p (π i₀)) < b := min_lt_max.2 hi₀.symm
    have hmin_mem : min (p i₀) (p (π i₀)) ∈ a₀ :: t :=
      (le_total (p i₀) (p (π i₀))).elim (fun h ↦ by simpa [h] using hp_mem i₀)
        fun h ↦ by simpa [h] using hp_mem (π i₀)
    exact ((ha₀_le _ hmin_mem).trans_lt hmin_lt).ne'
  obtain ⟨ab₀, hab₀_mem, hab₀_snd⟩ := exists_mem_stepPairs_snd a₀ t hpw b hb_mem hb_ne
  refine list_sum_map_lt (stepPairs (a₀ :: t)) _ _ (fun ab hab ↦
    mul_le_mul_of_nonneg_left (sum_filter_le_sum_filter_perm p q hpq π ab.2).1
      (sub_pos.2 (stepPairs_lt hpw ab hab)).le) hab₀_mem ?_
  refine mul_lt_mul_of_pos_left ((sum_filter_le_sum_filter_perm p q hpq π ab₀.2).2 ⟨i₀, ?_⟩)
    (sub_pos.2 (stepPairs_lt hpw ab₀ hab₀_mem))
  rw [hab₀_snd]; dsimp only [b]
  rcases lt_or_gt_of_ne hi₀ with hlt | hlt
  · rw [max_eq_left hlt.le]; intro heq; exact hlt.not_ge (by simpa using heq.symm)
  · rw [max_eq_right hlt.le]; intro heq; exact hlt.not_ge (by simpa using heq)

/-- Non-strict multidimensional rearrangement inequality for co-ordered vector families. -/
theorem coOrdered_sum_dot_le {s m : ℕ} {u v : Fin s → Fin m → ℝ} (huv : IsCoOrdered u v)
    (π : Equiv.Perm (Fin s)) :
    ∑ i, ∑ j, u i j * v i j ≤ ∑ i, ∑ j, u i j * v (π i) j := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ u i j * v (π i) j)]
  exact Finset.sum_le_sum fun j _ ↦
    coOrdered_1d_sum_mul_le (fun i ↦ u i j) (fun i ↦ v i j) (fun i₁ i₂ ↦ huv i₁ i₂ j) π

/-- **Co-ordered Gram matching inequality.** If two families of vectors `u, v : Fin s → Fin m → ℝ`
are co-ordered and `u` is injective, then the diagonal matching sum `∑ i, ⟨u i, v i⟩` is strictly
smaller than `∑ i, ⟨u i, v (π i)⟩` for every non-identity permutation `π ≠ 1`. -/
theorem coOrdered_sum_dot_lt {s m : ℕ} {u v : Fin s → Fin m → ℝ}
    (hu : Function.Injective u) (huv : IsCoOrdered u v) (π : Equiv.Perm (Fin s)) (hπ : π ≠ 1) :
    ∑ i, ∑ j, u i j * v i j < ∑ i, ∑ j, u i j * v (π i) j := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, π i ≠ i := by by_contra h; push Not at h; exact hπ (Equiv.ext h)
  obtain ⟨j₀, hj₀⟩ : ∃ j, u (π i₀) j ≠ u i₀ j := by
    by_contra h; push Not at h; exact hi₀ (hu (funext h))
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ u i j * v (π i) j)]
  refine Finset.sum_lt_sum
    (fun j _ ↦ coOrdered_1d_sum_mul_le (fun i ↦ u i j) (fun i ↦ v i j)
      (fun i₁ i₂ ↦ huv i₁ i₂ j) π)
    ⟨j₀, Finset.mem_univ _, coOrdered_1d_sum_mul_lt (fun i ↦ u i j₀) (fun i ↦ v i j₀)
      (fun i₁ i₂ ↦ huv i₁ i₂ j₀) π ⟨i₀, hj₀⟩⟩

/-! ### Lattice point counts along a rational line -/

/-- The number of distinct integer values `q * α₀ - p * α₁` attained by degree-at-most-`k`
exponents `α : Fin 2 → ℕ` (`α 0 + α 1 ≤ k`). -/
def lineOrbitCount (p q : ℤ) (k : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (k + 1)).filter
    (fun α ↦ α 0 + α 1 ≤ k) |>.image fun α ↦ q * (α 0 : ℤ) - p * (α 1 : ℤ)).card

/-- Unfolding lemma for `lineOrbitCount`. -/
theorem lineOrbitCount_def (p q : ℤ) (k : ℕ) :
    lineOrbitCount p q k =
      ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (k + 1)).filter
        (fun α ↦ α 0 + α 1 ≤ k) |>.image fun α ↦ q * (α 0 : ℤ) - p * (α 1 : ℤ)).card :=
  rfl

/-- `lineOrbitCount p q k` equals `Nat.card` of the range of `q * α₀ - p * α₁` over the subtype
`{α : Fin 2 → ℕ // α 0 + α 1 ≤ k}`. -/
theorem lineOrbitCount_eq_natCard_range (p q : ℤ) (k : ℕ) :
    lineOrbitCount p q k =
      Nat.card (Set.range fun α : {α : Fin 2 → ℕ // α 0 + α 1 ≤ k} ↦
        q * (α.1 0 : ℤ) - p * (α.1 1 : ℤ)) := by
  classical
  let S : Finset (Fin 2 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (k + 1)).filter (fun α ↦ α 0 + α 1 ≤ k)
  let I : Finset ℤ := S.image fun α ↦ q * (α 0 : ℤ) - p * (α 1 : ℤ)
  have hI : (I : Set ℤ) =
      Set.range fun α : {α : Fin 2 → ℕ // α 0 + α 1 ≤ k} ↦
        q * (α.1 0 : ℤ) - p * (α.1 1 : ℤ) := by
    ext z
    simp only [I, S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_range, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨α, ⟨_, hsum⟩, rfl⟩; exact ⟨α, hsum, rfl⟩
    · rintro ⟨α, hsum, rfl⟩
      exact ⟨α, ⟨fun i ↦ by fin_cases i <;> dsimp <;> omega, hsum⟩, rfl⟩
  rw [lineOrbitCount_def, ← hI, Nat.card_eq_fintype_card]
  exact (Fintype.card_coe I).symm

private theorem int_gcd_add_left (a b : ℤ) : Int.gcd (a + b) b = Int.gcd a b := by
  refine Nat.dvd_antisymm (Int.dvd_gcd ?_ (Int.gcd_dvd_right (a + b) b))
    (Int.dvd_gcd (Int.dvd_add (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b))
      (Int.gcd_dvd_right a b))
  have h := Int.dvd_sub (Int.gcd_dvd_left (a + b) b) (Int.gcd_dvd_right (a + b) b)
  rwa [add_sub_cancel_right] at h

private theorem int_gcd_neg_left (a b : ℤ) : Int.gcd (-a) b = Int.gcd a b := by simp [Int.gcd]

private theorem card_image_affine_coprime {u m : ℕ} (hm : 1 ≤ m) (hum : u ≤ m)
    (hgcd : Nat.gcd u m = 1) (k : ℕ) :
    (((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
        (fun bc ↦ bc.1 + bc.2 ≤ k)).image fun bc ↦ u * bc.1 + m * bc.2).card =
      if k ≤ m - 1 then (k + 1) * (k + 2) / 2 else m * k + 1 - (m - 1) * (m - 2) / 2 := by
  classical
  let B := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun bc ↦ bc.1 + bc.2 ≤ k)
  let B₀ := (Finset.range m ×ˢ Finset.range (k + 1)).filter (fun bc ↦ bc.1 + bc.2 ≤ k)
  have himg_eq : B.image (fun bc ↦ u * bc.1 + m * bc.2) =
      B₀.image (fun bc ↦ u * bc.1 + m * bc.2) := by
    ext z
    simp only [B, B₀, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨b, c⟩, ⟨⟨_, _⟩, hbc⟩, rfl⟩
      dsimp only at hbc
      have h1 : u * (b / m) ≤ m * (b / m) := Nat.mul_le_mul_right _ hum
      have h2 := Nat.div_add_mod b m
      refine ⟨(b % m, c + u * (b / m)), ⟨⟨Nat.mod_lt b hm, by omega⟩, by dsimp; omega⟩, ?_⟩
      calc u * (b % m) + m * (c + u * (b / m))
          = u * (m * (b / m) + b % m) + m * c := by ring
        _ = u * b + m * c := by rw [h2]
    · rintro ⟨⟨b₀, c₀⟩, ⟨⟨_, _⟩, hbc⟩, rfl⟩
      dsimp only at hbc
      exact ⟨(b₀, c₀), ⟨⟨by omega, by omega⟩, hbc⟩, rfl⟩
  have hinj : Set.InjOn (fun bc : ℕ × ℕ ↦ u * bc.1 + m * bc.2) B₀ := by
    intro ⟨b₀, c₀⟩ h₀ ⟨b₁, c₁⟩ h₁ heq
    dsimp only [B₀] at h₀ h₁
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_range] at h₀ h₁
    have hdvd : (m : ℤ) ∣ (u : ℤ) * ((b₀ : ℤ) - b₁) := ⟨(c₁ : ℤ) - c₀, by zify at heq; linarith⟩
    have hbez : (1 : ℤ) = u * Nat.gcdA u m + m * Nat.gcdB u m := by
      have h := Nat.gcd_eq_gcd_ab u m; rw [hgcd, Nat.cast_one] at h; exact h
    have hdvd_b : (m : ℤ) ∣ (b₀ : ℤ) - b₁ := by
      have hmul : (b₀ : ℤ) - b₁ = Nat.gcdA u m * ((u : ℤ) * ((b₀ : ℤ) - b₁)) +
          (m : ℤ) * (Nat.gcdB u m * ((b₀ : ℤ) - b₁)) := by
        calc (b₀ : ℤ) - b₁ = ((b₀ : ℤ) - b₁) * 1 := (mul_one _).symm
          _ = ((b₀ : ℤ) - b₁) * (u * Nat.gcdA u m + m * Nat.gcdB u m) := by rw [← hbez]
          _ = Nat.gcdA u m * ((u : ℤ) * ((b₀ : ℤ) - b₁)) +
              (m : ℤ) * (Nat.gcdB u m * ((b₀ : ℤ) - b₁)) := by ring
      rw [hmul]; exact dvd_add (dvd_mul_of_dvd_right hdvd _) (dvd_mul_right _ _)
    obtain ⟨t, ht⟩ := hdvd_b
    have hlt1 : -(m : ℤ) < (b₀ : ℤ) - b₁ := by omega
    have hlt2 : (b₀ : ℤ) - b₁ < m := by omega
    have ht0 : t = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with htneg | htpos
      · have hle : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
        linarith
      · have hge : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
        linarith
    have hb_eq : b₀ = b₁ := by rw [ht0, mul_zero] at ht; omega
    have hc_eq : c₀ = c₁ := by subst hb_eq; exact Nat.mul_left_cancel hm (Nat.add_left_cancel heq)
    exact Prod.ext hb_eq hc_eq
  rw [show ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
      (fun bc ↦ bc.1 + bc.2 ≤ k)).image (fun bc ↦ u * bc.1 + m * bc.2) =
      B.image (fun bc ↦ u * bc.1 + m * bc.2) from rfl,
    himg_eq, Finset.card_image_of_injOn hinj]
  have hB₀_eq : B₀ = Finset.map
      ⟨fun p : Σ _ : ℕ, ℕ ↦ (p.1, p.2), fun p q h ↦ by cases p; cases q; cases h; rfl⟩
      ((Finset.range (min m (k + 1))).sigma fun b₀ ↦ Finset.range (k + 1 - b₀)) := by
    ext ⟨b₀, c₀⟩
    simp only [B₀, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_map,
      Finset.mem_sigma]
    constructor
    · rintro ⟨⟨hm_lt, _⟩, hbc⟩
      refine ⟨⟨b₀, c₀⟩, ⟨lt_min hm_lt ?_, ?_⟩, rfl⟩ <;> dsimp only at hbc ⊢ <;> omega
    · rintro ⟨⟨a, b⟩, ⟨hab, hbc⟩, heq⟩
      change (a, b) = (b₀, c₀) at heq
      rw [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      dsimp only at hab hbc; simp only [lt_min_iff] at hab hbc
      exact ⟨⟨hab.1, by omega⟩, by omega⟩
  rw [hB₀_eq, Finset.card_map, Finset.card_sigma]
  simp_rw [Finset.card_range]
  split_ifs with hkm
  · rw [min_eq_right (by omega)]
    clear hB₀_eq hinj himg_eq B₀ B hkm
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun x _ ↦ show n + 1 + 1 - (x + 1) =
          n + 1 - x by omega), ih, Nat.sub_zero]
      have h2 := (Nat.even_mul_succ_self (n + 1)).two_dvd
      have h2' := (Nat.even_mul_succ_self (n + 2)).two_dvd
      refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
      rw [mul_add, Nat.mul_div_cancel' h2, Nat.mul_div_cancel' h2']; ring
  · rw [min_eq_left (by omega)]
    have hsum : ∑ b₀ ∈ Finset.range m, (k + 1 - b₀) = m * (k + 1) - ∑ b₀ ∈ Finset.range m, b₀ := by
      have hadd : ∑ b₀ ∈ Finset.range m, (k + 1 - b₀) + ∑ b₀ ∈ Finset.range m, b₀ =
          ∑ _b₀ ∈ Finset.range m, (k + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b₀ hb₀ ↦ by rw [Finset.mem_range] at hb₀; omega
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hadd; omega
    have hstep : m * (m - 1) / 2 = (m - 1) * (m - 2) / 2 + (m - 1) := by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp
      · have h2a : 2 ∣ m * (m - 1) := by
          rw [mul_comm, show m = (m - 1) + 1 by omega]
          exact (Nat.even_mul_succ_self (m - 1)).two_dvd
        have h2b : 2 ∣ (m - 1) * (m - 2) := by
          rw [mul_comm, show m - 1 = (m - 2) + 1 by omega]
          exact (Nat.even_mul_succ_self (m - 2)).two_dvd
        refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
        rw [mul_add, Nat.mul_div_cancel' h2a, Nat.mul_div_cancel' h2b]
        zify [show 1 ≤ m by omega, show 2 ≤ m by omega]; ring
    have hmk : m ≤ k := by omega
    have hle_sum : m * (m - 1) / 2 ≤ m * (k + 1) :=
      (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left m (by omega))
    have hmul_k : m * (k + 1) = m * k + m := by ring
    rw [hsum, Finset.sum_range_id, hstep] at *; omega

private theorem perm3_of_swap {P : ℤ → ℤ → ℤ → Prop}
    (h01 : ∀ x₀ x₁ x₂, P x₀ x₁ x₂ → P x₁ x₀ x₂)
    (h12 : ∀ x₀ x₁ x₂, P x₀ x₁ x₂ → P x₀ x₂ x₁) (x₀ x₁ x₂ : ℤ) :
    let a := min x₀ (min x₁ x₂)
    let c := max x₀ (max x₁ x₂)
    let b := x₀ + x₁ + x₂ - a - c
    (P x₀ x₁ x₂ → P a b c) ∧ (P a b c → P x₀ x₁ x₂) := by
  intro a c b
  have h10 : ∀ y₀ y₁ y₂, P y₁ y₀ y₂ → P y₀ y₁ y₂ := fun y₀ y₁ y₂ h ↦ h01 y₁ y₀ y₂ h
  have h21 : ∀ y₀ y₁ y₂, P y₀ y₂ y₁ → P y₀ y₁ y₂ := fun y₀ y₁ y₂ h ↦ h12 y₀ y₂ y₁ h
  rcases le_total x₀ x₁ with hle01 | hle10 <;>
    rcases le_total x₁ x₂ with hle12 | hle21 <;>
    rcases le_total x₀ x₂ with hle02 | hle20
  all_goals
    have habc : (a, b, c) = (x₀, x₁, x₂) ∨ (a, b, c) = (x₁, x₀, x₂) ∨
        (a, b, c) = (x₀, x₂, x₁) ∨ (a, b, c) = (x₂, x₀, x₁) ∨
        (a, b, c) = (x₁, x₂, x₀) ∨ (a, b, c) = (x₂, x₁, x₀) := by
      dsimp only [a, b, c]; simp only [Prod.mk.injEq]; omega
    rcases habc with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨ha, hb, hc⟩ <;>
      rw [ha, hb, hc]
    · exact ⟨id, id⟩
    · exact ⟨h01 _ _ _, h10 _ _ _⟩
    · exact ⟨h12 _ _ _, h21 _ _ _⟩
    · exact ⟨fun hx ↦ h01 _ _ _ (h12 _ _ _ hx), fun ha ↦ h21 _ _ _ (h10 _ _ _ ha)⟩
    · exact ⟨fun hx ↦ h12 _ _ _ (h01 _ _ _ hx), fun ha ↦ h10 _ _ _ (h21 _ _ _ ha)⟩
    · exact ⟨fun hx ↦ h01 _ _ _ (h12 _ _ _ (h01 _ _ _ hx)),
        fun ha ↦ h10 _ _ _ (h21 _ _ _ (h10 _ _ _ ha))⟩

private theorem image_three_sort_iff (x₀ x₁ x₂ z : ℤ) (k : ℕ) :
    let a := min x₀ (min x₁ x₂)
    let c := max x₀ (max x₁ x₂)
    let b := x₀ + x₁ + x₂ - a - c
    (∃ i j : ℕ, i + j ≤ k ∧ x₀ * i + x₁ * j + x₂ * (k - (i + j) : ℕ) = z) ↔
      (∃ p q : ℕ, p + q ≤ k ∧ a * k + (b - a) * p + (c - a) * q = z) := by
  intro a c b
  let P : ℤ → ℤ → ℤ → Prop := fun y₀ y₁ y₂ ↦
    ∃ i j r : ℕ, i + j + r = k ∧ y₀ * i + y₁ * j + y₂ * r = z
  have h01 : ∀ y₀ y₁ y₂, P y₀ y₁ y₂ → P y₁ y₀ y₂ := by
    rintro y₀ y₁ y₂ ⟨i, j, r, hsum, hz⟩; exact ⟨j, i, r, by omega, by rw [← hz]; ring⟩
  have h12 : ∀ y₀ y₁ y₂, P y₀ y₁ y₂ → P y₀ y₂ y₁ := by
    rintro y₀ y₁ y₂ ⟨i, j, r, hsum, hz⟩; exact ⟨i, r, j, by omega, by rw [← hz]; ring⟩
  have hperm := perm3_of_swap h01 h12 x₀ x₁ x₂
  dsimp only at hperm
  have hlhs : (∃ i j : ℕ, i + j ≤ k ∧ x₀ * i + x₁ * j + x₂ * (k - (i + j) : ℕ) = z) ↔
      P x₀ x₁ x₂ :=
    ⟨fun ⟨i, j, hij, hz⟩ ↦ ⟨i, j, k - (i + j), by omega, hz⟩,
      fun ⟨i, j, r, hsum, hz⟩ ↦ ⟨i, j, by omega, by rwa [show k - (i + j) = r by omega]⟩⟩
  have hrhs : P a b c ↔ ∃ p q : ℕ, p + q ≤ k ∧ a * k + (b - a) * p + (c - a) * q = z :=
    ⟨fun ⟨i, p, q, hsum, hz⟩ ↦ ⟨p, q, by omega, by
        have hk : (k : ℤ) = (i : ℤ) + p + q := by exact_mod_cast hsum.symm
        rw [hk, ← hz]; ring⟩,
      fun ⟨p, q, hpq, hz⟩ ↦ ⟨k - (p + q), p, q, by omega, by
        have hk : ((k - (p + q) : ℕ) : ℤ) = (k : ℤ) - p - q := by omega
        rw [hk, ← hz]; ring⟩⟩
  exact hlhs.trans ⟨fun h ↦ hrhs.1 (hperm.1 h), fun h ↦ hperm.2 (hrhs.2 h)⟩

private theorem gcd_three_diff_eq_one {x₀ x₁ x₂ : ℤ} (h01 : Int.gcd (x₀ - x₁) (x₁ - x₂) = 1)
    (a b c : ℤ) (ha : a = min x₀ (min x₁ x₂)) (hc : c = max x₀ (max x₁ x₂))
    (hb : b = x₀ + x₁ + x₂ - a - c) : Int.gcd (b - a) (c - a) = 1 := by
  let P : ℤ → ℤ → ℤ → Prop := fun y₀ y₁ y₂ ↦ Int.gcd (y₁ - y₀) (y₂ - y₀) = 1
  have hswap01 : ∀ y₀ y₁ y₂, P y₀ y₁ y₂ → P y₁ y₀ y₂ := fun y₀ y₁ y₂ hy ↦ by
    dsimp only [P] at hy ⊢; rw [← int_gcd_neg_left (y₀ - y₁), Int.neg_sub]
    have hsplit : y₂ - y₀ = (y₂ - y₁) + (y₁ - y₀) := by ring
    rwa [hsplit, Int.gcd_comm (y₁ - y₀) (y₂ - y₁ + (y₁ - y₀)), int_gcd_add_left,
      Int.gcd_comm] at hy
  have hswap12 : ∀ y₀ y₁ y₂, P y₀ y₁ y₂ → P y₀ y₂ y₁ := fun y₀ y₁ y₂ hy ↦ by
    dsimp only [P] at hy ⊢; rwa [Int.gcd_comm]
  have hx : P x₀ x₁ x₂ := by
    dsimp only [P]
    have hsplit : x₂ - x₀ = (x₂ - x₁) + (x₁ - x₀) := by ring
    rw [hsplit, Int.gcd_comm, int_gcd_add_left, Int.gcd_comm, ← int_gcd_neg_left (x₁ - x₀),
      Int.neg_sub, ← Int.gcd_neg, Int.neg_sub]
    exact h01
  simpa only [P, ← ha, ← hb, ← hc] using (perm3_of_swap hswap01 hswap12 x₀ x₁ x₂).1 hx

/-- **Repaired sharp lattice-class count on a line.** For any coprime integers `p, q : ℤ`
(`Int.gcd p q = 1`), the number of distinct values of `q * α 0 - p * α 1` over `α 0 + α 1 ≤ k`
is `(k + 1) * (k + 2) / 2` for `k ≤ m - 1` and `m * k + 1 - (m - 1) * (m - 2) / 2` for
`k ≥ m`, where `m = max p.natAbs (max q.natAbs (p + q).natAbs)`. -/
theorem card_image_line_eq {p q : ℤ} (hpq : Int.gcd p q = 1) (k : ℕ) :
    ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (k + 1)).filter
        (fun α ↦ α 0 + α 1 ≤ k) |>.image
        fun α ↦ q * (α 0 : ℤ) - p * (α 1 : ℤ)).card =
      let m := max p.natAbs (max q.natAbs (p + q).natAbs)
      if k ≤ m - 1 then (k + 1) * (k + 2) / 2 else m * k + 1 - (m - 1) * (m - 2) / 2 := by
  classical
  let x₀ : ℤ := q; let x₁ : ℤ := -p; let x₂ : ℤ := 0
  let a := min x₀ (min x₁ x₂); let c := max x₀ (max x₁ x₂); let b := x₀ + x₁ + x₂ - a - c
  let m := max p.natAbs (max q.natAbs (p + q).natAbs)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    dsimp only [m] at hm0
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    simp [hp0, hq0] at hpq
  have hca : c - a = (m : ℤ) := by
    have h1 := Int.natCast_natAbs p; have h2 := Int.natCast_natAbs q
    have h3 := Int.natCast_natAbs (p + q); omega
  have hba_nonneg : 0 ≤ b - a := by omega
  let u := (b - a).toNat
  have hu_cast : (u : ℤ) = b - a := Int.toNat_of_nonneg hba_nonneg
  have hum : u ≤ m := by zify; omega
  have h01_gcd : Int.gcd (x₀ - x₁) (x₁ - x₂) = 1 := by
    rw [show x₀ - x₁ = q + p by simp [x₀, x₁, sub_eq_add_neg],
      show x₁ - x₂ = -p by simp [x₁, x₂], Int.gcd_neg, int_gcd_add_left, Int.gcd_comm]
    exact hpq
  have hgcd_nat : Nat.gcd u m = 1 := by
    have hgcd_int := gcd_three_diff_eq_one h01_gcd a b c rfl rfl rfl
    rw [← hu_cast, hca] at hgcd_int; simpa [Int.gcd] using hgcd_int
  let S_line := (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (k + 1)).filter
    (fun α ↦ α 0 + α 1 ≤ k)
  let S_bc := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun bc ↦ bc.1 + bc.2 ≤ k)
  have himg : S_line.image (fun α ↦ q * (α 0 : ℤ) - p * (α 1 : ℤ)) =
      (S_bc.image (fun bc ↦ u * bc.1 + m * bc.2)).image (fun n : ℕ ↦ a * (k : ℤ) + (n : ℤ)) := by
    ext z
    simp only [S_line, S_bc, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_product, Finset.mem_range]
    have hiff := image_three_sort_iff x₀ x₁ x₂ z k; dsimp only at hiff
    constructor
    · rintro ⟨α, ⟨_, hsum⟩, rfl⟩
      obtain ⟨r, s, hrs, hval⟩ := hiff.1
        ⟨α 0, α 1, hsum, by simp [x₀, x₁, x₂, sub_eq_add_neg]⟩
      refine ⟨u * r + m * s, ⟨(r, s), ⟨⟨by omega, by omega⟩, hrs⟩, rfl⟩, ?_⟩
      push_cast; rw [hu_cast, ← hca]; dsimp only [a, b, c]; rw [← hval]; ring
    · rintro ⟨n, ⟨⟨r, s⟩, ⟨⟨_, _⟩, hrs⟩, rfl⟩, rfl⟩
      obtain ⟨i, j, hij, hval⟩ := hiff.2 ⟨r, s, hrs, by
        push_cast; rw [hu_cast, ← hca]; dsimp only [a, b, c]; ring⟩
      refine ⟨![i, j], ⟨fun t ↦ by fin_cases t <;> simp <;> omega, by simpa using hij⟩, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc q * (i : ℤ) - p * (j : ℤ) = x₀ * i + x₁ * j + x₂ * (k - (i + j) : ℕ) := by
            simp [x₀, x₁, x₂, sub_eq_add_neg]
        _ = a * k + ((u * r + m * s : ℕ) : ℤ) := hval
  have hinj_shift : Function.Injective (fun n : ℕ ↦ a * (k : ℤ) + (n : ℤ)) := fun _ _ h ↦
    Int.ofNat.inj (add_left_cancel h)
  rw [show ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (k + 1)).filter
      (fun α ↦ α 0 + α 1 ≤ k) |>.image fun α ↦ q * (α 0 : ℤ) - p * (α 1 : ℤ)) =
      S_line.image (fun α ↦ q * (α 0 : ℤ) - p * (α 1 : ℤ)) from rfl,
    himg, Finset.card_image_of_injective _ hinj_shift]
  exact card_image_affine_coprime hm_pos hum hgcd_nat k

/-- Repaired sharp formula for `lineOrbitCount`. -/
theorem lineOrbitCount_eq {p q : ℤ} (hpq : Int.gcd p q = 1) (k : ℕ) :
    lineOrbitCount p q k =
      let m := max p.natAbs (max q.natAbs (p + q).natAbs)
      if k ≤ m - 1 then (k + 1) * (k + 2) / 2 else m * k + 1 - (m - 1) * (m - 2) / 2 :=
  card_image_line_eq hpq k

/-! ### Eventual polynomiality of standard-monomial and semigroup counts -/

private noncomputable def compFinset (d k : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
    (fun f ↦ ∑ i, f i = k)).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

private theorem mem_compFinset_iff {d k : ℕ} {c : Fin d →₀ ℕ} :
    c ∈ compFinset d k ↔ ∑ i, c i = k := by
  simp only [compFinset, Finset.mem_map, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, ⟨_, hf⟩, rfl⟩; simpa using hf
  · intro hc
    refine ⟨Finsupp.equivFunOnFinite c, ⟨fun i ↦ ?_, by simpa using hc⟩, by simp⟩
    have hle := Finset.single_le_sum (f := fun j ↦ c j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.equivFunOnFinite_apply]; omega

private theorem card_compFinset (d' k : ℕ) :
    (compFinset (d' + 1) k).card = Nat.choose (k + d') d' := by
  induction d' generalizing k with
  | zero =>
    have h1 : compFinset 1 k = {Finsupp.single 0 k} := by
      ext c; rw [mem_compFinset_iff, Finset.mem_singleton]
      exact ⟨fun hc ↦ Finsupp.ext fun i ↦ by fin_cases i; simpa using hc, by rintro rfl; simp⟩
    rw [h1, Finset.card_singleton]; simp
  | succ d' ih =>
    let emb (j : ℕ) : (Fin (d' + 1) →₀ ℕ) ↪ (Fin (d' + 2) →₀ ℕ) :=
      ⟨fun c ↦ c.embDomain Fin.castSuccEmb + Finsupp.single (Fin.last (d' + 1)) j,
        fun c₁ c₂ h ↦ Finsupp.ext fun i ↦ by
          have := congrArg (fun f : Fin (d' + 2) →₀ ℕ ↦ f i.castSucc) h
          simpa [Finsupp.embDomain_apply, Fin.castSucc_ne_last] using this⟩
    let F := (Finset.range (k + 1)).biUnion fun j ↦ (compFinset (d' + 1) (k - j)).map (emb j)
    have hnot : Fin.last (d' + 1) ∉ Set.range Fin.castSuccEmb := by
      rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
    have hF_eq : compFinset (d' + 2) k = F := by
      ext c; rw [mem_compFinset_iff]
      simp only [F, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, mem_compFinset_iff]
      constructor
      · intro hc
        have hj_le : c (Fin.last (d' + 1)) ≤ k :=
          hc ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
        let c₀ : Fin (d' + 1) →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun i : Fin (d' + 1) ↦ c i.castSucc)
        have hsum_split : (∑ i : Fin (d' + 1), c i.castSucc) + c (Fin.last (d' + 1)) = k :=
          (Fin.sum_univ_castSucc c).symm.trans hc
        have hc₀_sum : ∑ i : Fin (d' + 1), c₀ i = ∑ i : Fin (d' + 1), c i.castSucc :=
          Finset.sum_congr rfl fun i _ ↦ by simp [c₀]
        have hc₀_eq : ∑ i : Fin (d' + 1), c₀ i = k - c (Fin.last (d' + 1)) := by omega
        refine ⟨c (Fin.last (d' + 1)), by omega, c₀, hc₀_eq, Finsupp.ext fun i ↦ ?_⟩
        change (c₀.embDomain Fin.castSuccEmb +
          Finsupp.single (Fin.last (d' + 1)) (c (Fin.last (d' + 1)))) i = c i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
        · have hemb : (c₀.embDomain Fin.castSuccEmb) i'.castSucc = c₀ i' :=
            Finsupp.embDomain_apply_self Fin.castSuccEmb c₀ i'
          rw [Finsupp.add_apply, hemb, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i'), add_zero]
          simp [c₀]
      · rintro ⟨j, hj, c₀, hc₀, rfl⟩
        change ∑ i : Fin (d' + 2),
          (c₀.embDomain Fin.castSuccEmb + Finsupp.single (Fin.last (d' + 1)) j) i = k
        rw [Fin.sum_univ_castSucc]
        have hsum₀ : ∑ i : Fin (d' + 1),
            (c₀.embDomain Fin.castSuccEmb + Finsupp.single (Fin.last (d' + 1)) j) i.castSucc =
            ∑ i : Fin (d' + 1), c₀ i :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hemb : (c₀.embDomain Fin.castSuccEmb) i.castSucc = c₀ i :=
              Finsupp.embDomain_apply_self Fin.castSuccEmb c₀ i
            rw [Finsupp.add_apply, hemb, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
        rw [hsum₀, hc₀, Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hnot,
          Finsupp.single_eq_same, zero_add]
        omega
    have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) fun j ↦
        (compFinset (d' + 1) (k - j)).map (emb j) := by
      intro j₁ _ j₂ _ hne S hS₁ hS₂ c hc; exfalso
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 (hS₁ hc))
      obtain ⟨c₂, _, hceq⟩ := Finset.mem_map.1 (Finset.mem_coe.1 (hS₂ hc))
      have hlast := congrArg (fun f : Fin (d' + 2) →₀ ℕ ↦ f (Fin.last (d' + 1))) hceq
      change (c₂.embDomain Fin.castSuccEmb + Finsupp.single (Fin.last (d' + 1)) j₂)
          (Fin.last (d' + 1)) =
        (c₁.embDomain Fin.castSuccEmb + Finsupp.single (Fin.last (d' + 1)) j₁)
          (Fin.last (d' + 1)) at hlast
      simp only [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ hnot,
        Finsupp.single_eq_same, zero_add] at hlast
      exact hne hlast.symm
    rw [hF_eq, Finset.card_biUnion hdisj]; simp_rw [Finset.card_map, ih]
    have hcongr : ∑ j ∈ Finset.range (k + 1), Nat.choose (k - j + d') d' =
        ∑ j ∈ Finset.range (k + 1), Nat.choose (k + 1 - 1 - j + d') d' :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; exact congrArg (fun x ↦ Nat.choose (x + d') d') (by omega)
    rw [hcongr, Finset.sum_range_reflect (fun r ↦ Nat.choose (r + d') d') (k + 1)]
    simpa [add_assoc, add_left_comm, add_comm] using Nat.sum_range_add_choose k d'

private theorem card_compFinset_filter_ge {d' k : ℕ} (e : Fin (d' + 1) →₀ ℕ)
    (he : ∑ i, e i ≤ k) :
    ((compFinset (d' + 1) k).filter fun c ↦ e ≤ c).card =
      Nat.choose (k - ∑ i, e i + d') d' := by
  have hbij : (compFinset (d' + 1) k).filter (fun c ↦ e ≤ c) =
      (compFinset (d' + 1) (k - ∑ i, e i)).map
        ⟨fun c' ↦ e + c', fun _ _ h ↦ add_left_cancel h⟩ := by
    ext c; simp only [Finset.mem_filter, Finset.mem_map, mem_compFinset_iff]
    constructor
    · rintro ⟨hc, hec⟩; refine ⟨c - e, ?_, add_tsub_cancel_of_le hec⟩
      have hadd : ∑ i, (e + (c - e)) i = ∑ i, e i + ∑ i, (c - e) i := by
        simp_rw [Finsupp.add_apply]; exact Finset.sum_add_distrib
      rw [add_tsub_cancel_of_le hec, hc] at hadd; omega
    · rintro ⟨c', hc', rfl⟩; refine ⟨?_, le_self_add⟩
      change ∑ i, (e + c') i = k
      simp_rw [Finsupp.add_apply]; rw [Finset.sum_add_distrib, hc']; omega
  rw [hbij, Finset.card_map, card_compFinset]

/-- **Eventual polynomiality of standard monomial counts.** For any `d ≥ 1` and any finite set
`E : Finset (Fin d →₀ ℕ)` of monomial ideals' minimal/leading exponents, the count of exponent
tuples of total degree `k` not divisible by any `e ∈ E` coincides with a polynomial in `ℚ[X]` for
all sufficiently large `k`. -/
theorem exists_polynomial_card_not_above {d : ℕ} (hd : 1 ≤ d) (E : Finset (Fin d →₀ ℕ)) :
    ∃ (K : ℕ) (P : Polynomial ℚ), ∀ k ≥ K,
      (Nat.card {c : Fin d →₀ ℕ // (∑ i, c i = k) ∧ ∀ e ∈ E, ¬ e ≤ c} : ℚ) =
        P.eval (k : ℚ) := by
  classical
  cases d with
  | zero => exact absurd hd (by omega)
  | succ d' =>
    let K := E.powerset.sup fun T ↦ ∑ i, (T.sup id) i
    let P : Polynomial ℚ := ∑ T ∈ E.powerset,
      Polynomial.C ((-1 : ℚ) ^ T.card / (Nat.factorial d' : ℚ)) * (descPochhammer ℚ d').comp
        (Polynomial.X + Polynomial.C ((d' : ℚ) - ((∑ i, (T.sup id) i : ℕ) : ℚ)))
    refine ⟨K, P, fun k hk ↦ ?_⟩
    let S := (compFinset (d' + 1) k).filter (fun c ↦ ∀ e ∈ E, ¬ e ≤ c)
    have hcard_eq : Nat.card {c : Fin (d' + 1) →₀ ℕ // (∑ i, c i = k) ∧ ∀ e ∈ E, ¬ e ≤ c} =
        S.card := by
      have heqv := Equiv.subtypeEquivRight fun c : Fin (d' + 1) →₀ ℕ ↦
        (by simp [S, mem_compFinset_iff] : (∑ i, c i = k) ∧ (∀ e ∈ E, ¬e ≤ c) ↔ c ∈ S)
      rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hind : (S.card : ℚ) = ∑ c ∈ compFinset (d' + 1) k,
        ∏ e ∈ E, (1 - if e ≤ c then (1 : ℚ) else 0) := by
      rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : ∀ e ∈ E, ¬ e ≤ c
      · rw [ite_eq_left hc]; symm; exact Finset.prod_eq_one fun e he ↦ by simp [hc e he]
      · rw [ite_eq_right hc]; push Not at hc; obtain ⟨e₀, he₀, hle⟩ := hc
        symm; exact Finset.prod_eq_zero he₀ (by simp [hle])
    rw [hcard_eq, hind]
    simp_rw [Finset.prod_sub, Finset.prod_const_one, mul_one]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hprod_eq (c : Fin (d' + 1) →₀ ℕ) :
        (∏ e ∈ T, if e ≤ c then (1 : ℚ) else 0) = if T.sup id ≤ c then 1 else 0 := by
      by_cases hTc : T.sup id ≤ c
      · rw [ite_eq_left hTc]; exact Finset.prod_eq_one fun e he ↦ by
          have hec : e ≤ c := (Finset.le_sup (f := id) he).trans hTc; simp [hec]
      · rw [ite_eq_right hTc]
        obtain ⟨e₀, he₀, hnot⟩ : ∃ e ∈ T, ¬ e ≤ c := by
          by_contra h; push Not at h; exact hTc (Finset.sup_le fun e he ↦ h e he)
        exact Finset.prod_eq_zero he₀ (by simp [hnot])
    simp_rw [hprod_eq]
    have hsum_c : (∑ c ∈ compFinset (d' + 1) k, if T.sup id ≤ c then (1 : ℚ) else 0) =
        (((compFinset (d' + 1) k).filter fun c ↦ T.sup id ≤ c).card : ℚ) := by
      rw [Finset.card_filter]; push_cast; rfl
    have hsT_le : ∑ i, (T.sup id) i ≤ k :=
      (Finset.le_sup (f := fun U : Finset (Fin (d' + 1) →₀ ℕ) ↦ ∑ i, (U.sup id) i) hT).trans hk
    rw [hsum_c, card_compFinset_filter_ge (T.sup id) hsT_le,
      Nat.cast_choose_eq_descPochhammer_div ℚ (k - ∑ i, (T.sup id) i + d') d']
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    have hcast : (((k - ∑ i, (T.sup id) i + d' : ℕ) : ℚ)) =
        (k : ℚ) + ((d' : ℚ) - ((∑ i, (T.sup id) i : ℕ) : ℚ)) := by zify [hsT_le]; ring
    rw [hcast]; ring

/-- **Eventual polynomiality of finitely generated graded semigroup counts.** For any linear map
`ψ : Fin n → Fin m → ℤ`, the graded component cardinality of the submonoid generated by
`(ψ i, 1)` and `(0, 1)` in `(Fin m → ℤ) × ℕ` coincides with a rational polynomial for all
sufficiently large degrees `k`. -/
theorem exists_polynomial_card_semigroup_grade {n m : ℕ} (ψ : Fin n → Fin m → ℤ) :
    let g : Fin (n + 1) → (Fin m → ℤ) × ℕ := Fin.snoc (fun i ↦ (ψ i, 1)) (0, 1)
    let deg : (Fin m → ℤ) × ℕ →+ ℕ := AddMonoidHom.snd (Fin m → ℤ) ℕ
    ∃ (K : ℕ) (P : Polynomial ℚ), ∀ k ≥ K,
      (Nat.card {s : AddSubmonoid.closure (Set.range g) // deg s = k} : ℚ) = P.eval (k : ℚ) := by
  classical
  intro g deg
  let mo : MonomialOrder (Fin (n + 1)) := MonomialOrder.lex
  obtain ⟨G, hGmonic, hG⟩ := mo.exists_finset_monic_isGroebnerBasis (TauCeti.toricIdeal ℚ g)
  let E := G.image mo.degree
  obtain ⟨K, P, hP⟩ := exists_polynomial_card_not_above (d := n + 1) (by omega) E
  refine ⟨K, P, fun k hk ↦ ?_⟩
  rw [← MonomialOrder.card_standardMonomials_toricIdeal (k := ℚ) mo g deg k]
  have hw (c : Fin (n + 1) →₀ ℕ) : Finsupp.weight (deg ∘ g) c = ∑ i, c i := by
    have hg_deg : ∀ i : Fin (n + 1), deg (g i) = 1 := fun i ↦
      Fin.lastCases (by simp [deg, g]) (fun _ ↦ by simp [deg, g]) i
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp [hg_deg]
  have heqv : ↥(mo.standardMonomials (TauCeti.toricIdeal ℚ g) ∩
      {c | Finsupp.weight (deg ∘ g) c = k}) ≃
      {c : Fin (n + 1) →₀ ℕ // (∑ i, c i = k) ∧ ∀ e ∈ E, ¬ e ≤ c} :=
    Equiv.subtypeEquivRight fun c ↦ by
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq,
        hG.mem_standardMonomials_iff, hw c]
      rw [and_comm]
      exact and_congr_right fun _ ↦
        ⟨fun hc e he ↦ by
            obtain ⟨p, hpG, rfl⟩ := Finset.mem_image.1 he
            exact hc p hpG (hGmonic p hpG).ne_zero,
          fun hc p hpG _ ↦ hc (mo.degree p) (Finset.mem_image_of_mem _ hpG)⟩
  rw [Nat.card_congr heqv]; exact hP k hk

/-- **Eventual polynomiality of lattice-projected degree-bounded counts.** Given `n, m : ℕ` and
`ψ : Fin n → Fin m → ℤ`, the number of lattice points `∑ i, (a i : ℤ) • ψ i` attained by
nonnegative integer vectors `a : Fin n → ℕ` with `∑ i, a i ≤ k` coincides with a rational
polynomial for all sufficiently large `k`. -/
theorem exists_polynomial_card_linear_image_le {n m : ℕ} (ψ : Fin n → Fin m → ℤ) :
    ∃ (K : ℕ) (P : Polynomial ℚ), ∀ k ≥ K,
      (Nat.card {y : Fin m → ℤ // ∃ a : Fin n → ℕ,
        (∑ i, a i ≤ k) ∧ (∑ i, (a i : ℤ) • ψ i) = y} : ℚ) = P.eval (k : ℚ) := by
  classical
  let g : Fin (n + 1) → (Fin m → ℤ) × ℕ := Fin.snoc (fun i ↦ (ψ i, 1)) (0, 1)
  let deg : (Fin m → ℤ) × ℕ →+ ℕ := AddMonoidHom.snd (Fin m → ℤ) ℕ
  obtain ⟨K, P, hP⟩ := exists_polynomial_card_semigroup_grade ψ
  refine ⟨K, P, fun k hk ↦ ?_⟩
  have heqv : {y : Fin m → ℤ // ∃ a : Fin n → ℕ, (∑ i, a i ≤ k) ∧ (∑ i, (a i : ℤ) • ψ i) = y} ≃
      {s : AddSubmonoid.closure (Set.range g) // deg s = k} :=
    { toFun := fun ⟨y, hy⟩ ↦ by
        let a := Classical.choose hy
        have ha : (∑ i, a i ≤ k) ∧ (∑ i, (a i : ℤ) • ψ i) = y := Classical.choose_spec hy
        let c : Fin (n + 1) → ℕ := Fin.snoc a (k - ∑ i, a i)
        have hmem : (y, k) ∈ AddSubmonoid.closure (Set.range g) := by
          have hsum_g : (∑ j : Fin (n + 1), c j • g j) = (y, k) := by
            rw [Fin.sum_univ_castSucc]
            ext1
            · rw [Prod.fst_add, Prod.fst_sum]
              simp only [Prod.smul_fst, Fin.snoc_castSucc, Fin.snoc_last, c, g, smul_zero,
                add_zero]
              rw [← ha.2]; exact Finset.sum_congr rfl fun i _ ↦ natCast_zsmul (ψ i) (a i)
            · rw [Prod.snd_add, Prod.snd_sum]
              simp only [Prod.smul_snd, Fin.snoc_castSucc, Fin.snoc_last, c, g, smul_eq_mul,
                mul_one]
              have ha1 : ∑ i, a i ≤ k := ha.1; omega
          rw [← hsum_g]
          exact AddSubmonoid.sum_mem _ fun j _ ↦ AddSubmonoid.nsmul_mem _
            (AddSubmonoid.subset_closure (Set.mem_range_self j)) _
        exact ⟨⟨(y, k), hmem⟩, rfl⟩
      invFun := fun ⟨⟨⟨y, k'⟩, hs⟩, hk'⟩ ↦ by
        have hk_eq : k' = k := hk'; subst hk_eq; refine ⟨y, ?_⟩
        obtain ⟨u, hu⟩ := AddSubmonoid.mem_closure_range_iff.1 hs
        have hsum_eq : (∑ j : Fin (n + 1), u j • g j) = (y, k') := by
          simpa [Finsupp.sum_fintype] using hu.symm
        have hu1 : (∑ i : Fin n, (u (Fin.castSucc i) : ℤ) • ψ i) = y := by
          have hfst := congrArg Prod.fst hsum_eq
          rw [Fin.sum_univ_castSucc, Prod.fst_add, Prod.fst_sum] at hfst
          simpa [g, natCast_zsmul] using hfst
        have hu2 : ∑ i : Fin n, u (Fin.castSucc i) ≤ k' := by
          have hsnd := congrArg Prod.snd hsum_eq
          rw [Fin.sum_univ_castSucc, Prod.snd_add, Prod.snd_sum] at hsnd
          simp only [Prod.smul_snd, Fin.snoc_castSucc, Fin.snoc_last, g, smul_eq_mul,
            mul_one] at hsnd
          omega
        exact ⟨fun i ↦ u (Fin.castSucc i), hu2, hu1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, k'⟩, _⟩, hk'⟩ ↦ by have hk_eq : k' = k := hk'; subst hk_eq; rfl }
  rw [Nat.card_congr heqv]; exact hP k hk

/-! ### Hyperplane avoidance in an open box -/

/-- **Hyperplane avoidance in an open box.** Given any center `a : Fin s → ℝ`, radius `δ > 0`, and
finitely many non-zero linear functionals `c k ≠ 0` with constants `d k`, there exists a point `a'`
with `|a' i - a i| < δ` for all `i` avoiding all affine hyperplanes `∑ i, c k i * a' i = d k`. -/
theorem exists_mem_ball_forall_ne_zero {s r : ℕ} (a : Fin s → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (c : Fin r → Fin s → ℝ) (d : Fin r → ℝ) (hc : ∀ k, c k ≠ 0) :
    ∃ a' : Fin s → ℝ, (∀ i, |a' i - a i| < δ) ∧ ∀ k, ∑ i, c k i * a' i ≠ d k := by
  classical
  let P : Fin r → Polynomial ℝ := fun k ↦
    (∑ i : Fin s, Polynomial.C (c k i * (δ / 2)) * Polynomial.X ^ ((i : ℕ) + 1)) +
      Polynomial.C ((∑ i : Fin s, c k i * a i) - d k)
  have hP_ne : ∀ k, P k ≠ 0 := by
    intro k
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, c k i ≠ 0 := by
      by_contra h; push Not at h; exact hc k (funext h)
    intro hzero
    have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff ((i₀ : ℕ) + 1)) hzero
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
    have hC0 : (if (i₀ : ℕ) + 1 = 0 then (∑ i : Fin s, c k i * a i) - d k else 0) = 0 := by simp
    have hsum : (∑ i : Fin s, if (i₀ : ℕ) + 1 = (i : ℕ) + 1 then c k i * (δ / 2) else 0) =
        c k i₀ * (δ / 2) := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; exact ite_eq_right fun h ↦ hne (Fin.ext (by omega))
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hC0, add_zero, hsum] at hcoeff
    exact mul_ne_zero hi₀ (by linarith) hcoeff
  obtain ⟨t, ht_Ioo, ht_not⟩ := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).exists_notMem_finset
    (Finset.univ.biUnion fun k ↦ (P k).roots.toFinset)
  refine ⟨fun i ↦ a i + (δ / 2) * t ^ ((i : ℕ) + 1), fun i ↦ ?_, fun k heq ↦ ?_⟩
  · have hpow_nonneg := pow_nonneg ht_Ioo.1.le ((i : ℕ) + 1)
    have hpow_le := pow_le_one₀ ht_Ioo.1.le ht_Ioo.2.le (n := (i : ℕ) + 1)
    rw [show a i + (δ / 2) * t ^ ((i : ℕ) + 1) - a i = (δ / 2) * t ^ ((i : ℕ) + 1) by ring,
      abs_of_nonneg (mul_nonneg (by positivity) hpow_nonneg)]; nlinarith
  · have heval : (P k).eval t = 0 := by
      rw [Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hsum_eq : ∑ i : Fin s, c k i * (a i + (δ / 2) * t ^ ((i : ℕ) + 1)) =
          ∑ i : Fin s, c k i * a i + ∑ i : Fin s, c k i * (δ / 2) * t ^ ((i : ℕ) + 1) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    exact ht_not (Finset.mem_biUnion.2
      ⟨k, Finset.mem_univ _, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hP_ne k)).2 heval)⟩)

/-! ### Supermultiplicative sequences -/

/-- **Extended supermultiplicativity limit.** If `a : ℕ → ℝ` is nonnegative and nondecreasing for
`i ≥ 1`, and satisfies `r * (a k - c) ≤ a (k * r)` for all `k, r ≥ 1`, then `a q / q` converges in
`EReal` to its `limsup`. -/
theorem tendsto_div_ereal_of_supermult (a : ℕ → ℝ) (ha_nonneg : ∀ i ≥ 1, 0 ≤ a i)
    (ha_mono : ∀ i j, 1 ≤ i → i ≤ j → a i ≤ a j) (c : ℝ)
    (ha_super : ∀ k r, 1 ≤ k → 1 ≤ r → r * (a k - c) ≤ a (k * r)) :
    Filter.Tendsto (fun q : ℕ ↦ ((a q / (q : ℝ) : ℝ) : EReal)) Filter.atTop
      (𝓝 (Filter.limsup (fun q : ℕ ↦ ((a q / (q : ℝ) : ℝ) : EReal)) Filter.atTop)) := by
  let u : ℕ → EReal := fun q ↦ ((a q / (q : ℝ) : ℝ) : EReal)
  have hu_nonneg : ∀ᶠ q in Filter.atTop, (0 : EReal) ≤ u q := by
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    exact EReal.coe_nonneg.2 (div_nonneg (ha_nonneg q hq) (Nat.cast_nonneg q))
  have hliminf_nonneg : 0 ≤ Filter.liminf u Filter.atTop := Filter.le_liminf_of_le (h := hu_nonneg)
  have hlimsup_le_liminf : Filter.limsup u Filter.atTop ≤ Filter.liminf u Filter.atTop := by
    by_cases h0 : Filter.limsup u Filter.atTop ≤ 0
    · exact h0.trans hliminf_nonneg
    · have hpos : 0 < Filter.limsup u Filter.atTop := lt_of_not_ge h0
      have hbelow : ∀ M : ℝ, 0 < M → (M : EReal) < Filter.limsup u Filter.atTop →
          (M : EReal) ≤ Filter.liminf u Filter.atTop := by
        intro M hM_pos hM_lt
        have hex_M₁ : ∃ M₁ : ℝ, M < M₁ ∧ (M₁ : EReal) < Filter.limsup u Filter.atTop := by
          by_cases htop : Filter.limsup u Filter.atTop = ⊤
          · exact ⟨M + 1, by linarith, by rw [htop]; exact EReal.coe_lt_top _⟩
          · have hbot : Filter.limsup u Filter.atTop ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hpos.le
            let L := (Filter.limsup u Filter.atTop).toReal
            have hL : Filter.limsup u Filter.atTop = (L : EReal) :=
              (EReal.coe_toReal htop hbot).symm
            rw [hL, EReal.coe_lt_coe_iff] at hM_lt
            exact ⟨(M + L) / 2, by linarith, by rw [hL, EReal.coe_lt_coe_iff]; linarith⟩
        obtain ⟨M₁, hM_lt_M₁, hM₁_lt⟩ := hex_M₁
        have hM₁_pos : 0 < M₁ := hM_pos.trans hM_lt_M₁
        let e := (M₁ - M) / 3
        have he_pos : 0 < e := by simp only [e]; linarith
        have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hM₁_lt
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c / e)
        obtain ⟨k, hk_ge, hk_gt⟩ := hfreq.forall_exists_of_atTop (max 1 N₀)
        have hk1 : 1 ≤ k := (le_max_left 1 N₀).trans hk_ge
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
        have hck : c / (k : ℝ) < e := by
          have hk_gt_ce : c / e < (k : ℝ) :=
            hN₀.trans_le (Nat.cast_le.2 ((le_max_right 1 N₀).trans hk_ge))
          exact (div_lt_iff₀ hk_pos).2
            ((div_lt_iff₀ he_pos).1 hk_gt_ce |>.trans_eq (mul_comm (k : ℝ) e))
        have hak_gt : M₁ < a k / (k : ℝ) := EReal.coe_lt_coe_iff.1 hk_gt
        obtain ⟨P₀, hP₀⟩ := exists_nat_gt (M₁ / e); let P := max 1 P₀
        refine Filter.le_liminf_of_le (h := ?_)
        filter_upwards [Filter.eventually_ge_atTop (k * P)] with q hq
        rw [EReal.coe_le_coe_iff]
        let p := q / k
        have hp_ge : P ≤ p := (Nat.le_div_iff_mul_le hk1).2 (by simpa [mul_comm] using hq)
        have hp1 : 1 ≤ p := (le_max_left 1 P₀).trans hp_ge
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
        have hp_gt : M₁ / e < (p : ℝ) :=
          hP₀.trans_le (Nat.cast_le.2 ((le_max_right 1 P₀).trans hp_ge))
        have hkp_le : k * p ≤ q := Nat.mul_div_le q k
        have hq_lt : q < k * (p + 1) := by
          have hmod := Nat.mod_lt q hk1; have hdiv := Nat.div_add_mod q k
          change q < k * (q / k + 1); rw [mul_add, mul_one]; omega
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 ((Nat.mul_pos hk1 hp1).trans_le hkp_le)
        have ha_ge : (p : ℝ) * (a k - c) ≤ a q :=
          (ha_super k p hk1 hp1).trans (ha_mono (k * p) q (Nat.mul_pos hk1 hp1) hkp_le)
        have hak_c_pos : 0 < a k - c := by
          have h1 := (lt_div_iff₀ hk_pos).1 hak_gt; have h2 := (div_lt_iff₀ hk_pos).1 hck
          have h3 : e < M₁ := by simp only [e]; linarith
          nlinarith
        have hdiv_ge : (p : ℝ) * (a k - c) / (k * (p + 1 : ℝ)) < a q / (q : ℝ) :=
          (div_lt_div_of_pos_left (mul_pos hp_pos hak_c_pos) hq_pos
            (by exact_mod_cast hq_lt)).trans_le (div_le_div_of_nonneg_right ha_ge hq_pos.le)
        have hsplit : (p : ℝ) * (a k - c) / (k * (p + 1 : ℝ)) =
            (p : ℝ) / (p + 1 : ℝ) * (a k / k) - (p : ℝ) / (p + 1 : ℝ) * (c / k) := by field_simp
        have hp1_pos : (0 : ℝ) < p + 1 := by positivity
        have hterm1 : M₁ - e < (p : ℝ) / (p + 1 : ℝ) * (a k / k) := by
          have hp_mul := (div_lt_iff₀ he_pos).1 hp_gt
          have hfrac : M₁ - e < (p : ℝ) / (p + 1 : ℝ) * M₁ := by
            rw [div_mul_eq_mul_div, lt_div_iff₀ hp1_pos]; nlinarith
          exact hfrac.trans (mul_lt_mul_of_pos_left hak_gt (div_pos hp_pos hp1_pos))
        have hterm2 : (p : ℝ) / (p + 1 : ℝ) * (c / k) < e := by
          have hfrac_lt : (p : ℝ) / (p + 1 : ℝ) < 1 := (div_lt_one hp1_pos).2 (by linarith)
          exact (mul_lt_mul_of_pos_left hck (div_pos hp_pos hp1_pos)).trans
            ((mul_lt_mul_of_pos_right hfrac_lt he_pos).trans_eq (one_mul e))
        have : M = M₁ - 3 * e := by simp only [e]; ring
        linarith
      by_contra! hlt
      let x := (Filter.liminf u Filter.atTop).toReal
      have hli : Filter.liminf u Filter.atTop = (x : EReal) :=
        (EReal.coe_toReal (ne_top_of_lt hlt) (ne_bot_of_le_ne_bot (by simp) hliminf_nonneg)).symm
      by_cases htop : Filter.limsup u Filter.atTop = ⊤
      · have hM_le := hbelow (max 1 (x + 1)) (by positivity) (htop ▸ EReal.coe_lt_top _)
        rw [hli, EReal.coe_le_coe_iff] at hM_le; linarith [le_max_right (1 : ℝ) (x + 1)]
      · let L := (Filter.limsup u Filter.atTop).toReal
        have hls : Filter.limsup u Filter.atTop = (L : EReal) :=
          (EReal.coe_toReal htop (ne_bot_of_le_ne_bot (by simp) hpos.le)).symm
        have hL_pos : 0 < L := by rw [hls] at hpos; exact EReal.coe_pos.1 hpos
        rw [hli, hls, EReal.coe_lt_coe_iff] at hlt
        let M := max (L / 2) ((x + L) / 2)
        have hM_le := hbelow M (lt_of_lt_of_le (by positivity) (le_max_left _ _))
          (by rw [hls, EReal.coe_lt_coe_iff]; exact max_lt (by linarith) (by linarith))
        rw [hli, EReal.coe_le_coe_iff] at hM_le; linarith [le_max_right (L / 2) ((x + L) / 2)]
  exact tendsto_of_le_liminf_of_limsup_le hlimsup_le_liminf le_rfl

/-- **Bounded supermultiplicativity limit in `ℝ`.** If in addition `a k ≤ C * k` for all `k ≥ 1`,
then `a q / q` converges to a finite real limit `L`. -/
theorem exists_tendsto_div_of_supermult_bddAbove (a : ℕ → ℝ) (ha_nonneg : ∀ i ≥ 1, 0 ≤ a i)
    (ha_mono : ∀ i j, 1 ≤ i → i ≤ j → a i ≤ a j) (c : ℝ)
    (ha_super : ∀ k r, 1 ≤ k → 1 ≤ r → r * (a k - c) ≤ a (k * r))
    (ha_bdd : ∃ C : ℝ, ∀ k ≥ 1, a k ≤ C * k) :
    ∃ L : ℝ, Filter.Tendsto (fun q : ℕ ↦ a q / (q : ℝ)) Filter.atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := ha_bdd
  let u : ℕ → EReal := fun q ↦ ((a q / (q : ℝ) : ℝ) : EReal)
  have htend := tendsto_div_ereal_of_supermult a ha_nonneg ha_mono c ha_super
  have hle_C : Filter.limsup u Filter.atTop ≤ (C : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    exact EReal.coe_le_coe_iff.2 ((div_le_iff₀ (Nat.cast_pos.2 (by omega))).2 (hC q hq))
  have hge_0 : (0 : EReal) ≤ Filter.limsup u Filter.atTop := by
    refine le_trans (Filter.le_liminf_of_le (h := ?_)) Filter.liminf_le_limsup
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    exact EReal.coe_nonneg.2 (div_nonneg (ha_nonneg q hq) (Nat.cast_nonneg q))
  let L := (Filter.limsup u Filter.atTop).toReal
  have hL : Filter.limsup u Filter.atTop = (L : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (by simp) hle_C)
      (ne_bot_of_le_ne_bot (by simp) hge_0)).symm
  refine ⟨L, EReal.tendsto_coe.1 ?_⟩
  simpa [u, hL] using htend

/-! ### Univariate strictly convex sequences -/

private def diffSeq {r : ℕ} (a : Fin (r + 1) → ℝ) (m : ℕ) : ℝ :=
  if _ : m < r then a ⟨m + 1, by omega⟩ - a ⟨m, by omega⟩ else 0

private theorem diffSeq_strictMono {r : ℕ} {a : Fin (r + 1) → ℝ}
    (ha : ∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlr : l < r),
      2 * a ⟨l, by omega⟩ < a ⟨l - 1, by omega⟩ + a ⟨l + 1, by omega⟩)
    {m₁ m₂ : ℕ} (h12 : m₁ < m₂) (hm₂ : m₂ < r) :
    diffSeq a m₁ < diffSeq a m₂ := by
  have hsucc : ∀ m : ℕ, m + 1 < r → diffSeq a m < diffSeq a (m + 1) := fun m hm ↦ by
    have hlt := ha (m + 1) (by omega) hm
    have heq : a ⟨m + 1 - 1, by omega⟩ = a ⟨m, by omega⟩ :=
      congrArg a (Fin.ext (Nat.add_sub_cancel m 1))
    rw [heq] at hlt
    simp only [diffSeq, hm, dite_true, show m < r by omega]; linarith
  have hstep : ∀ k m₁ : ℕ, m₁ + k + 1 < r → diffSeq a m₁ < diffSeq a (m₁ + k + 1) := by
    intro k; induction k with
    | zero => intro m₁ hm; exact hsucc m₁ hm
    | succ k ih =>
      intro m₁ hm; simpa [add_assoc] using (ih m₁ (by omega)).trans (hsucc (m₁ + k + 1) (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h12
  exact hstep k m₁ hm₂

private theorem sub_eq_sum_diffSeq {r : ℕ} (a : Fin (r + 1) → ℝ) {u v : ℕ}
    (huv : u ≤ v) (hvr : v ≤ r) :
    a ⟨v, by omega⟩ - a ⟨u, by omega⟩ = ∑ m ∈ Finset.Ico u v, diffSeq a m := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    rw [Finset.sum_Ico_succ_top huv, ← ih (by omega)]
    simp only [diffSeq, show v < r by omega, dite_true]; ring

private theorem strictlyConvex_lt_left {r : ℕ} (a : Fin (r + 1) → ℝ) (x : ℝ)
    {p q : Fin (r + 1)} (hqp : q.1 < p.1)
    (hm_lt : ∀ m ∈ Finset.Ico q.1 p.1, diffSeq a m < -x) :
    a p + (p.1 : ℝ) * x < a q + (q.1 : ℝ) * x := by
  have hsum := Finset.sum_lt_sum (fun m hm ↦ (hm_lt m hm).le)
    ⟨q.1, Finset.mem_Ico.2 ⟨le_rfl, hqp⟩, hm_lt q.1 (Finset.mem_Ico.2 ⟨le_rfl, hqp⟩)⟩
  rw [← sub_eq_sum_diffSeq a hqp.le (by omega), Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul] at hsum
  have hcast : ((p.1 - q.1 : ℕ) : ℝ) = (p.1 : ℝ) - (q.1 : ℝ) := by zify [hqp.le]
  rw [hcast] at hsum; linarith

private theorem strictlyConvex_lt_right {r : ℕ} (a : Fin (r + 1) → ℝ) (x : ℝ)
    {p q : Fin (r + 1)} (hpq : p.1 < q.1)
    (hm_lt : ∀ m ∈ Finset.Ico p.1 q.1, -x < diffSeq a m) :
    a p + (p.1 : ℝ) * x < a q + (q.1 : ℝ) * x := by
  have hsum := Finset.sum_lt_sum (fun m hm ↦ (hm_lt m hm).le)
    ⟨p.1, Finset.mem_Ico.2 ⟨le_rfl, hpq⟩, hm_lt p.1 (Finset.mem_Ico.2 ⟨le_rfl, hpq⟩)⟩
  rw [← sub_eq_sum_diffSeq a hpq.le (by omega), Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul] at hsum
  have hcast : ((q.1 - p.1 : ℕ) : ℝ) = (q.1 : ℝ) - (p.1 : ℝ) := by zify [hpq.le]
  rw [hcast] at hsum; linarith

private theorem diffSeq_mono {r : ℕ} {a : Fin (r + 1) → ℝ}
    (ha : ∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlr : l < r),
      2 * a ⟨l, by omega⟩ < a ⟨l - 1, by omega⟩ + a ⟨l + 1, by omega⟩)
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ < r) : diffSeq a m₁ ≤ diffSeq a m₂ :=
  (eq_or_lt_of_le h12).elim (fun h ↦ by rw [h]) fun h ↦ (diffSeq_strictMono ha h hm₂).le

/-- **All slopes occur for a strictly convex univariate sequence.** If
`2 * a l < a (l - 1) + a (l + 1)` for all `1 ≤ l < r`, then every slope `p : Fin (r + 1)` is
uniquely minimal at some `x : ℝ`. -/
theorem strictlyConvex_exists_strict_min {r : ℕ} (a : Fin (r + 1) → ℝ)
    (ha : ∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlr : l < r),
      2 * a ⟨l, by omega⟩ < a ⟨l - 1, by omega⟩ + a ⟨l + 1, by omega⟩)
    (p : Fin (r + 1)) :
    ∃ x : ℝ, ∀ q : Fin (r + 1), q ≠ p →
      a p + (p.1 : ℝ) * x < a q + (q.1 : ℝ) * x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨0, fun q hq ↦ absurd (Fin.ext (by omega)) hq⟩
  · by_cases hp0 : p.1 = 0
    · refine ⟨-diffSeq a 0 + 1, fun q hq ↦ ?_⟩
      have hpq : p.1 < q.1 := by have : q.1 ≠ p.1 := fun h ↦ hq (Fin.ext h); omega
      refine strictlyConvex_lt_right a _ hpq fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      linarith [diffSeq_mono ha (show 0 ≤ m by omega) (by omega)]
    · by_cases hpr : p.1 = r
      · refine ⟨-diffSeq a (r - 1) - 1, fun q hq ↦ ?_⟩
        have hqp : q.1 < p.1 := by have : q.1 ≠ p.1 := fun h ↦ hq (Fin.ext h); omega
        refine strictlyConvex_lt_left a _ hqp fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        linarith [diffSeq_mono ha (show m ≤ r - 1 by omega) (by omega)]
      · let x := -(diffSeq a (p.1 - 1) + diffSeq a p.1) / 2
        have hd_lt := diffSeq_strictMono ha (show p.1 - 1 < p.1 by omega) (by omega)
        refine ⟨x, fun q hq ↦ ?_⟩
        rcases lt_trichotomy q.1 p.1 with hqp | hqp | hpq
        · refine strictlyConvex_lt_left a x hqp fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          have hle := diffSeq_mono ha (show m ≤ p.1 - 1 by omega) (by omega)
          simp only [x]; linarith
        · exact absurd (Fin.ext hqp) hq
        · refine strictlyConvex_lt_right a x hpq fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          have hle := diffSeq_mono ha hm.1 (by omega)
          simp only [x]; linarith

/-- **Breakpoints and slope occurrence for strictly convex sequences.** For
`a : Fin (r + 1) → ℝ` with `2 * a l < a (l - 1) + a (l + 1)` for `1 ≤ l < r`:
1) every slope `p : Fin (r + 1)` attains a strict minimum at some `x : ℝ`;
2) at each breakpoint `x_l = a (l - 1) - a l` (`1 ≤ l ≤ r`), the adjacent lines `l - 1` and `l`
   tie strictly below all other lines `q`, and these `r` breakpoints are strictly decreasing. -/
theorem strictlyConvex_piecewise_min_breakpoints {r : ℕ} (a : Fin (r + 1) → ℝ)
    (ha : ∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlr : l < r),
      2 * a ⟨l, by omega⟩ < a ⟨l - 1, by omega⟩ + a ⟨l + 1, by omega⟩) :
    (∀ p : Fin (r + 1), ∃ x : ℝ, ∀ q : Fin (r + 1), q ≠ p →
      a p + (p.1 : ℝ) * x < a q + (q.1 : ℝ) * x) ∧
    (∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlr : l ≤ r),
      let x := a ⟨l - 1, by omega⟩ - a ⟨l, by omega⟩
      a ⟨l - 1, by omega⟩ + ((l - 1 : ℕ) : ℝ) * x = a ⟨l, by omega⟩ + (l : ℝ) * x ∧
      ∀ q : Fin (r + 1), q.1 ≠ l - 1 → q.1 ≠ l →
        a ⟨l, by omega⟩ + (l : ℝ) * x < a q + (q.1 : ℝ) * x) ∧
    (∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlr : l < r),
      a ⟨l, by omega⟩ - a ⟨l + 1, by omega⟩ < a ⟨l - 1, by omega⟩ - a ⟨l, by omega⟩) := by
  refine ⟨strictlyConvex_exists_strict_min a ha, fun l hl1 hlr ↦ ?_, fun l hl1 hlr ↦ ?_⟩
  · intro x
    have hx_eq : -x = diffSeq a (l - 1) := by
      simp only [x, diffSeq, show l - 1 < r by omega, dite_true, Nat.sub_add_cancel hl1]; ring
    have htie : a ⟨l - 1, by omega⟩ + ((l - 1 : ℕ) : ℝ) * x = a ⟨l, by omega⟩ + (l : ℝ) * x := by
      have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by zify [hl1]
      rw [hcast]; dsimp only [x]; ring
    refine ⟨htie, fun q hq1 hq2 ↦ ?_⟩
    rcases lt_or_gt_of_ne hq2 with hql | hlq
    · rw [← htie]
      refine strictlyConvex_lt_left a x (show q.1 < l - 1 by omega) fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm; rw [hx_eq]
      exact diffSeq_strictMono ha hm.2 (by omega)
    · refine strictlyConvex_lt_right a x hlq fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm; dsimp only at hm; rw [hx_eq]
      exact diffSeq_strictMono ha (show l - 1 < m by omega) (by omega)
  · linarith [ha l hl1 hlr]

/-! ### Halving-tail univariate tropical polynomials -/

private theorem nat_le_two_pow_pred (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hpow : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    rw [Nat.add_sub_cancel, show m = (m - 1) + 1 by omega, pow_succ']; omega

private theorem halving_ge_mul_pow {t : ℕ} (v : ℕ → ℝ)
    (hv_halv : ∀ i, 1 ≤ i → i ≤ t → 2 * v i ≤ v (i - 1)) :
    ∀ {j i : ℕ}, j ≤ i → i ≤ t → v i * (2 : ℝ) ^ (i - j) ≤ v j := by
  intro j i hji hit
  induction i, hji using Nat.le_induction with
  | base => simp
  | succ i hji ih =>
    rw [show i + 1 - j = (i - j) + 1 by omega, pow_succ']
    have h2 : 2 * v (i + 1) ≤ v i := by simpa using hv_halv (i + 1) (by omega) hit
    calc v (i + 1) * (2 * (2 : ℝ) ^ (i - j)) = (2 * v (i + 1)) * (2 : ℝ) ^ (i - j) := by ring
      _ ≤ v i * (2 : ℝ) ^ (i - j) := by gcongr
      _ ≤ v j := ih (by omega)

private theorem halving_strict_below {t : ℕ} (v : ℕ → ℝ) (hv_pos : ∀ i ≤ t, 0 < v i)
    (hv_halv : ∀ i, 1 ≤ i → i ≤ t → 2 * v i ≤ v (i - 1))
    {i j : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ t) (hji : j < i) :
    ((i - j : ℕ) : ℝ) * (v (i - 1) - v i) ≤ v j - v i := by
  rcases eq_or_lt_of_le (show j ≤ i - 1 by omega) with rfl | hjlt
  · rw [show ((i - (i - 1) : ℕ) : ℝ) = 1 by rw [show i - (i - 1) = 1 by omega, Nat.cast_one],
      one_mul]
  · have hge := halving_ge_mul_pow v hv_halv (show j ≤ i - 1 by omega) (by omega)
    have hpow_nat : i - j ≤ 2 ^ (i - 1 - j) := by
      have h := nat_le_two_pow_pred (i - j) (by omega)
      rwa [show i - j - 1 = i - 1 - j by omega] at h
    have hmul : v (i - 1) * ((i - j : ℕ) : ℝ) ≤ v j :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpow_nat)
        (hv_pos (i - 1) (by omega)).le).trans hge
    have hij_ge2 : (2 : ℝ) ≤ ((i - j : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ i - j by omega)
    have hvi_pos := hv_pos i hit; have h2vi := hv_halv i hi1 hit; nlinarith

private theorem halving_antitone {t : ℕ} (v : ℕ → ℝ) (hv_pos : ∀ i ≤ t, 0 < v i)
    (hv_halv : ∀ i, 1 ≤ i → i ≤ t → 2 * v i ≤ v (i - 1))
    {i j : ℕ} (hij : i ≤ j) (hjt : j ≤ t) : v j ≤ v i := by
  have h := halving_ge_mul_pow v hv_halv hij hjt
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - i) := one_le_pow₀ (by norm_num)
  nlinarith [hv_pos j hjt]

private theorem withTop_coe_mul_add_lt {i j : ℕ} {z r : ℝ} {b : WithTop ℝ}
    (hb : ∀ s : ℝ, b = (s : WithTop ℝ) → (i : ℝ) * z + r < (j : ℝ) * z + s) :
    ((i : ℝ) * z : WithTop ℝ) + (r : WithTop ℝ) < ((j : ℝ) * z : WithTop ℝ) + b := by
  cases b with
  | top =>
    simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.add_top]
    exact WithTop.coe_lt_top _
  | coe s => simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_lt_coe]; exact hb s rfl

private theorem withTop_coe_mul_add_le {i j : ℕ} {z r : ℝ} {b : WithTop ℝ}
    (hb : ∀ s : ℝ, b = (s : WithTop ℝ) → (i : ℝ) * z + r ≤ (j : ℝ) * z + s) :
    ((i : ℝ) * z : WithTop ℝ) + (r : WithTop ℝ) ≤ ((j : ℝ) * z : WithTop ℝ) + b := by
  cases b with
  | top => simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.add_top]; exact le_top
  | coe s => simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe]; exact hb s rfl

/-- **Halving-tail cutoff lemma.** Assume `1 ≤ t ≤ n`, `0 < a j` for `j > t`, `a i` is a
positive finite real for `i ≤ t`, and `a i + a i ≤ a (i - 1)` for `1 ≤ i ≤ t`. Then there exists a
cutoff `0 ≤ z₀` strictly below `val (a (t - 1)) - val (a t)` such that for all `z ≥ z₀`, the
infimum over `Fin (n + 1)` equals the infimum over `{i // i.1 ≤ t}`, and every slope `0 ≤ i ≤ t`
attains a strict minimum at some point `z ≥ z₀`. -/
theorem concave_tail_halving {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (a : Fin (n + 1) → WithTop ℝ)
    (hpos : ∀ j : Fin (n + 1), t + 1 ≤ j.1 → 0 < a j)
    (hfin : ∀ i : Fin (n + 1), i.1 ≤ t → ∃ r : ℝ, 0 < r ∧ a i = (r : WithTop ℝ))
    (hhalv : ∀ (i : ℕ) (_hi1 : 1 ≤ i) (_hit : i ≤ t),
      a ⟨i, by omega⟩ + a ⟨i, by omega⟩ ≤ a ⟨i - 1, by omega⟩) :
    ∃ z₀ : ℝ, 0 ≤ z₀ ∧ (z₀ : WithTop ℝ) + a ⟨t, by omega⟩ < a ⟨t - 1, by omega⟩ ∧
      (∀ z ≥ z₀, (⨅ j : Fin (n + 1), ((j.1 : ℝ) * z : WithTop ℝ) + a j) =
        ⨅ i : {i : Fin (n + 1) // i.1 ≤ t}, ((i.1.1 : ℝ) * z : WithTop ℝ) + a i.1) ∧
      (∀ i : Fin (n + 1), i.1 ≤ t → ∃ z ≥ z₀, ∀ j : Fin (n + 1), j ≠ i →
        ((i.1 : ℝ) * z : WithTop ℝ) + a i < ((j.1 : ℝ) * z : WithTop ℝ) + a j) := by
  classical
  let v : ℕ → ℝ := fun i ↦ if h : i ≤ t then (a ⟨i, by omega⟩).untopD 0 else 0
  have hv_eq : ∀ (i : ℕ) (hi : i ≤ t), a ⟨i, by omega⟩ = (v i : WithTop ℝ) := fun i hi ↦ by
    obtain ⟨r, _, hr⟩ := hfin ⟨i, by omega⟩ hi; simp [v, hi, hr]
  have hv_pos : ∀ i ≤ t, 0 < v i := fun i hi ↦ by
    obtain ⟨r, hr_pos, hr⟩ := hfin ⟨i, by omega⟩ hi; simpa [v, hi, hr] using hr_pos
  have hv_halv : ∀ i, 1 ≤ i → i ≤ t → 2 * v i ≤ v (i - 1) := fun i hi1 hit ↦ by
    have h := hhalv i hi1 hit
    rw [hv_eq i hit, hv_eq (i - 1) (by omega), ← WithTop.coe_add, WithTop.coe_le_coe] at h
    linarith
  let zTerm : Fin (n + 1) → ℝ := fun j ↦
    if _ : t + 1 ≤ j.1 then
      match a j with | ⊤ => 0 | (rj : ℝ) => max 0 ((v t - rj) / ((j.1 - t : ℕ) : ℝ))
    else 0
  let z₀ := Finset.univ.sup' Finset.univ_nonempty zTerm
  have hz₀_nonneg : 0 ≤ z₀ :=
    le_trans (by simp [zTerm]) (Finset.le_sup' zTerm (Finset.mem_univ (0 : Fin (n + 1))))
  have hz₀_lt_zt : z₀ < v (t - 1) - v t := by
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun j _ ↦ ?_
    have hvt := hv_pos t le_rfl; have h2t := hv_halv t ht1 le_rfl
    by_cases hj : t + 1 ≤ j.1
    · have hjpos := hpos j hj
      cases haj : a j with
      | top => simp only [zTerm, hj, dite_true, haj]; linarith
      | coe rj =>
        simp only [zTerm, hj, dite_true, haj]
        have hrj : 0 < rj := by simpa [haj] using hjpos
        refine max_lt (by linarith) ?_
        have hden : (1 : ℝ) ≤ ((j.1 - t : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j.1 - t by omega)
        rcases le_or_gt (v t - rj) 0 with hle | hpos_diff
        · have := div_nonpos_of_nonpos_of_nonneg hle (by linarith : (0 : ℝ) ≤ ((j.1 - t : ℕ) : ℝ))
          linarith
        · have := div_le_self hpos_diff.le hden; linarith
    · simp only [zTerm, hj, dite_false]; linarith
  have hz₀_withTop : (z₀ : WithTop ℝ) + a ⟨t, by omega⟩ < a ⟨t - 1, by omega⟩ := by
    rw [hv_eq t le_rfl, hv_eq (t - 1) (by omega), ← WithTop.coe_add, WithTop.coe_lt_coe]; linarith
  have htail_diff : ∀ j : Fin (n + 1), t + 1 ≤ j.1 → ∀ s : ℝ, a j = (s : WithTop ℝ) →
      v t - s ≤ ((j.1 : ℝ) - (t : ℝ)) * z₀ ∧ (0 : ℝ) < (j.1 : ℝ) - (t : ℝ) := by
    intro j hj s hs
    have hzj := Finset.le_sup' zTerm (Finset.mem_univ j)
    simp only [zTerm, hj, dite_true, hs] at hzj
    have hden : (0 : ℝ) < ((j.1 - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < j.1 - t by omega)
    have hcast : ((j.1 - t : ℕ) : ℝ) = (j.1 : ℝ) - (t : ℝ) := by zify [show t ≤ j.1 by omega]
    rw [hcast] at hden hzj
    have hmul := (div_le_iff₀ hden).1 ((le_max_right _ _).trans hzj)
    exact ⟨by linarith, hden⟩
  have htail_ge : ∀ z ≥ z₀, ∀ j : Fin (n + 1), t + 1 ≤ j.1 →
      ((t : ℝ) * z : WithTop ℝ) + a ⟨t, by omega⟩ ≤
        ((j.1 : ℝ) * z : WithTop ℝ) + a j := fun z hz j hj ↦
    hv_eq t le_rfl ▸ withTop_coe_mul_add_le fun s hs ↦ by
      obtain ⟨h1, h2⟩ := htail_diff j hj s hs; nlinarith
  have htail_gt : ∀ z > z₀, ∀ j : Fin (n + 1), t + 1 ≤ j.1 →
      ((t : ℝ) * z : WithTop ℝ) + a ⟨t, by omega⟩ <
        ((j.1 : ℝ) * z : WithTop ℝ) + a j := fun z hz j hj ↦
    hv_eq t le_rfl ▸ withTop_coe_mul_add_lt fun s hs ↦ by
      obtain ⟨h1, h2⟩ := htail_diff j hj s hs; nlinarith
  have hiInf : ∀ z ≥ z₀, (⨅ j : Fin (n + 1), ((j.1 : ℝ) * z : WithTop ℝ) + a j) =
      ⨅ i : {i : Fin (n + 1) // i.1 ≤ t}, ((i.1.1 : ℝ) * z : WithTop ℝ) + a i.1 := by
    intro z hz
    have hne : Nonempty {i : Fin (n + 1) // i.1 ≤ t} := ⟨⟨⟨0, Nat.zero_lt_succ n⟩, Nat.zero_le t⟩⟩
    refine le_antisymm (le_ciInf fun i ↦ ciInf_le (Set.finite_range _).bddBelow i.1)
      (le_ciInf fun j ↦ ?_)
    by_cases hj : j.1 ≤ t
    · exact ciInf_le (Set.finite_range _).bddBelow (⟨j, hj⟩ : {i : Fin (n + 1) // i.1 ≤ t})
    · exact (ciInf_le (Set.finite_range _).bddBelow
        (⟨⟨t, by omega⟩, le_rfl⟩ : {i : Fin (n + 1) // i.1 ≤ t})).trans (htail_ge z hz j (by omega))
  refine ⟨z₀, hz₀_nonneg, hz₀_withTop, hiInf, fun i hit ↦ ?_⟩
  have ha_i : a i = (v i.1 : WithTop ℝ) := by simpa using hv_eq i.1 hit
  by_cases hi0 : i.1 = 0
  · let z := v 0 + 1
    have hz_gt : z₀ < z := by
      have := halving_antitone v hv_pos hv_halv (show 0 ≤ t - 1 by omega) (by omega)
      linarith [hv_pos t le_rfl]
    refine ⟨z, hz_gt.le, fun j hji ↦ ?_⟩
    have hj_pos : 1 ≤ j.1 := by have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); omega
    have hjp : 0 < a j :=
      if hjt : j.1 ≤ t then let ⟨_, hr, hre⟩ := hfin j hjt; hre ▸ WithTop.coe_pos.2 hr
      else hpos j (by omega)
    rw [ha_i, hi0]
    refine withTop_coe_mul_add_lt fun s hs ↦ ?_
    have hs_pos : 0 < s := by simpa [hs] using hjp
    have hmz : z ≤ (j.1 : ℝ) * z := le_mul_of_one_le_left
      (by positivity [hv_pos 0 (by omega)]) (by exact_mod_cast hj_pos)
    simp only [z, Nat.cast_zero, zero_mul, zero_add] at hmz ⊢; linarith
  · by_cases hit_eq : i.1 = t
    · let z := (z₀ + (v (t - 1) - v t)) / 2
      have hz_gt : z₀ < z := by simp only [z]; linarith
      have hz_lt : z < v (t - 1) - v t := by simp only [z]; linarith
      refine ⟨z, hz_gt.le, fun j hji ↦ ?_⟩
      by_cases hjt : j.1 ≤ t
      · have hjl : j.1 < t := by have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); omega
        have hi_eq : (i.1 : ℝ) = t := by simp [hit_eq]
        rw [ha_i, hv_eq j.1 hjt, hi_eq]
        simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_lt_coe, hit_eq]
        have hsub := halving_strict_below v hv_pos hv_halv ht1 le_rfl hjl
        have hcast : ((t - j.1 : ℕ) : ℝ) = (t : ℝ) - (j.1 : ℝ) := by zify [hjl.le]
        have hmul := mul_lt_mul_of_pos_left hz_lt (by exact_mod_cast (by omega : 0 < t - j.1) :
          (0 : ℝ) < ((t - j.1 : ℕ) : ℝ))
        rw [hcast] at hmul hsub; linarith
      · have hti : i = ⟨t, by omega⟩ := Fin.ext hit_eq
        rw [hti]; exact htail_gt z hz_gt j (by omega)
    · have hi1 : 1 ≤ i.1 := by omega
      have hilt : i.1 < t := by omega
      let z_hi := v (i.1 - 1) - v i.1; let z_lo := v i.1 - v (i.1 + 1)
      have hz_lo_lt_hi : z_lo < z_hi := by
        have := hv_halv i.1 hi1 hilt.le; have := hv_pos (i.1 + 1) (by omega)
        simp only [z_lo, z_hi]; linarith
      have hz₀_lt_lo : z₀ < z_lo := by
        rcases eq_or_lt_of_le (show i.1 + 1 ≤ t by omega) with hi1_t | hi1_lt
        · have heq : i.1 = t - 1 := by omega
          simpa [z_lo, heq, Nat.sub_add_cancel ht1] using hz₀_lt_zt
        · have h2 : 2 * v (i.1 + 1) ≤ v i.1 := by simpa using hv_halv (i.1 + 1) (by omega) hilt
          have := hv_pos t le_rfl
          have := halving_antitone v hv_pos hv_halv (show i.1 + 1 ≤ t - 1 by omega) (by omega)
          simp only [z_lo]; linarith
      let z := (z_lo + z_hi) / 2
      have hz_gt_lo : z_lo < z := by simp only [z]; linarith
      have hz_lt_hi : z < z_hi := by simp only [z]; linarith
      have hz_gt : z₀ < z := hz₀_lt_lo.trans hz_gt_lo
      refine ⟨z, hz_gt.le, fun j hji ↦ ?_⟩
      have h_below_t : ∀ k : Fin (n + 1), k.1 ≤ t → k ≠ i →
          ((i.1 : ℝ) * z : WithTop ℝ) + a i < ((k.1 : ℝ) * z : WithTop ℝ) + a k := by
        intro k hkt hki; rw [ha_i, hv_eq k.1 hkt]
        simp only [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_lt_coe]
        rcases lt_trichotomy k.1 i.1 with hki_lt | hki_eq | hik_lt
        · have hsub := halving_strict_below v hv_pos hv_halv hi1 hilt.le hki_lt
          have hcast : ((i.1 - k.1 : ℕ) : ℝ) = (i.1 : ℝ) - (k.1 : ℝ) := by zify [hki_lt.le]
          have hmul := mul_lt_mul_of_pos_left hz_lt_hi
            (by exact_mod_cast (by omega : 0 < i.1 - k.1) : (0 : ℝ) < ((i.1 - k.1 : ℕ) : ℝ))
          rw [hcast] at hmul hsub; simp only [z_hi] at hmul; linarith
        · exact absurd (Fin.ext hki_eq) hki
        · have h2 : 2 * v (i.1 + 1) ≤ v i.1 := by simpa using hv_halv (i.1 + 1) (by omega) hilt
          have hvk := hv_pos k.1 hkt
          have hlo_nonneg : 0 ≤ z_lo := by
            have := hv_pos (i.1 + 1) (by omega); simp only [z_lo]; linarith
          rcases eq_or_lt_of_le (show i.1 + 1 ≤ k.1 by omega) with hk1 | hk2
          · have hvk_eq : v k.1 = v (i.1 + 1) := congrArg v hk1.symm
            have hk_cast : (k.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast hk1.symm
            simp only [z_lo] at hz_gt_lo; rw [hk_cast, hvk_eq]; linarith
          · have hki2 : (2 : ℝ) ≤ (k.1 : ℝ) - (i.1 : ℝ) := by
              have hcast : ((i.1 + 2 : ℕ) : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk2
              push_cast at hcast; linarith
            have hmul := (mul_le_mul_of_nonneg_right hki2 hlo_nonneg).trans_lt
              (mul_lt_mul_of_pos_left hz_gt_lo (by linarith))
            rw [sub_mul] at hmul; simp only [z_lo] at hmul; linarith
      exact if hjt : j.1 ≤ t then h_below_t j hjt hji
      else (h_below_t ⟨t, by omega⟩ le_rfl (fun h ↦ hit_eq (congrArg Fin.val h).symm)).trans
        (htail_gt z hz_gt j (by omega))

/-- **Strict slope attainment for halving-tail tropical polynomials.** Holds for all `t ≤ n`,
including `t = 0`. -/
theorem concave_tail_halving_strict_min {n t : ℕ} (htn : t ≤ n)
    (a : Fin (n + 1) → WithTop ℝ)
    (hpos : ∀ j : Fin (n + 1), t + 1 ≤ j.1 → 0 < a j)
    (hfin : ∀ i : Fin (n + 1), i.1 ≤ t → ∃ r : ℝ, 0 < r ∧ a i = (r : WithTop ℝ))
    (hhalv : ∀ (i : ℕ) (_hi1 : 1 ≤ i) (_hit : i ≤ t),
      a ⟨i, by omega⟩ + a ⟨i, by omega⟩ ≤ a ⟨i - 1, by omega⟩)
    (i : Fin (n + 1)) (hit : i.1 ≤ t) :
    ∃ z : ℝ, 0 ≤ z ∧ ∀ j : Fin (n + 1), j ≠ i →
      ((i.1 : ℝ) * z : WithTop ℝ) + a i < ((j.1 : ℝ) * z : WithTop ℝ) + a j := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · have hi0 : i.1 = 0 := by omega
    obtain ⟨r, hr_pos, hr⟩ := hfin i hit
    refine ⟨r + 1, by linarith, fun j hji ↦ ?_⟩
    have hj1 : 1 ≤ j.1 := by have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); omega
    have hj_pos := hpos j (by omega); rw [hi0, hr]
    refine withTop_coe_mul_add_lt fun s hs ↦ ?_
    have hs_pos : 0 < s := by simpa [hs] using hj_pos
    have hmul : r + 1 ≤ (j.1 : ℝ) * (r + 1) :=
      le_mul_of_one_le_left (by linarith) (by exact_mod_cast hj1)
    simp only [Nat.cast_zero, zero_mul, zero_add]; linarith
  · obtain ⟨z₀, hz₀_nonneg, _, _, hstrict⟩ := concave_tail_halving ht1 htn a hpos hfin hhalv
    obtain ⟨z, hz, hmin⟩ := hstrict i hit; exact ⟨z, hz₀_nonneg.trans hz, hmin⟩

end Papers.arxiv_2404_06440
