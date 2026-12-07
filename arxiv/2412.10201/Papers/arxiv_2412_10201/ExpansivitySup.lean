module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10201.NonstandardMetric
public import PaperLib.Dynamics.Topological.Expansivity

/-!
# Expansivity Supremum and Nonstandard Transfer

This module formalizes the expansivity supremum `γ(f)` (`expansivitySup`) from Section 1
Eq. (1) and its nonstandard extension `γ(^*f^N)` (`starExpansivitySup`) from
Section 6 of Alfonso Artigue, Luis Ferrari, and Jorge Groisman, *Nonstandard analysis of asymptotic
points of expansive systems* (`arXiv:2412.10201v1`, CC0 1.0).

## Main declarations

- `Papers.arxiv_2412_10201.expansivitySup`, `expansivitySup_def`, `expansivitySup_nonneg`,
  `expansivitySup_le_of_exists_forall_dist_le`, `bddAbove_isTwoSidedExpansiveWith`,
  `expansivitySup_pos`, `le_expansivitySup_of_isTwoSidedExpansiveWith`,
  `isTwoSidedExpansiveWith_of_pos_of_lt_expansivitySup`, `expansivitySup_pow_le`,
  `exists_forall_dist_le_of_expansivitySup_lt`:
  the supremum `γ(f)` of two-sided expansivity constants, positivity, upper boundedness on
  nontrivial compact spaces, power monotonicity `γ(f^n) ≤ γ(f)`, and separation witnesses below
  `γ(f)`.
- `Papers.arxiv_2412_10201.starExpansivitySup`, `starExpansivitySup_def`,
  `starExpansivitySup_coe`, `starExpansivitySup_const`, `starExpansivitySup_nonneg`,
  `starExpansivitySup_le_of_exists_forall_starDist_le`, `starExpansivitySup_pos_of_isInfiniteNat`,
  `starExpansivitySup_le_const`, `exists_forall_starDist_le_of_starExpansivitySup_lt`:
  the nonstandard expansivity supremum `γ(^*f^N)` along `N : StarNat` and its transfer
  characterization.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §1 Eq. (1) (lines 164–170): `expansivitySup`,
  `bddAbove_isTwoSidedExpansiveWith`, `expansivitySup_pos`, `expansivitySup_pow_le`.
- §6 Remark 6.1 (lines 800–802): `starExpansivitySup`,
  `exists_forall_starDist_le_of_starExpansivitySup_lt`,
  `starExpansivitySup_le_of_exists_forall_starDist_le`.
-/

public section

namespace Papers.arxiv_2412_10201

open Filter Dynamics Hyperreal Metric

noncomputable section

/-! ### Expansivity supremum `expansivitySup` and `starExpansivitySup` -/

/-- The supremum `\gamma(f) = \sup \{c > 0 : c \text{ is an expansivity constant of } f\}` of
all two-sided expansivity constants of `f : X ≃ₜ X`. -/
@[expose] def expansivitySup {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) : ℝ :=
  sSup {c : ℝ | IsTwoSidedExpansiveWith c f}

lemma expansivitySup_def {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) :
    expansivitySup f = sSup {c : ℝ | IsTwoSidedExpansiveWith c f} := rfl

/-- On any pseudometric space, `0 ≤ expansivitySup f`. -/
theorem expansivitySup_nonneg {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) :
    0 ≤ expansivitySup f := by
  rw [expansivitySup_def]
  exact Real.sSup_nonneg fun c hc ↦ (isTwoSidedExpansiveWith_iff.mp hc).1.le

/-- If `0 < r` and distinct points `x ≠ y` remain within distance `r` along their orbits, then
`expansivitySup f ≤ r`. -/
theorem expansivitySup_le_of_exists_forall_dist_le {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} {r : ℝ} (hr : 0 < r)
    (h : ∃ x y : X, x ≠ y ∧ ∀ k : ℤ, dist ((f ^ k) x) ((f ^ k) y) ≤ r) :
    expansivitySup f ≤ r := by
  obtain ⟨x, y, hne, hxy⟩ := h
  rw [expansivitySup_def]
  refine Real.sSup_le (fun c hc ↦ ?_) hr.le
  change IsTwoSidedExpansiveWith c f at hc
  by_contra! hrc
  exact hne ((isTwoSidedExpansiveWith_iff.mp hc).2 fun k ↦ (hxy k).trans hrc.le)

section ExpansivitySupCompact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]

/-- On a nontrivial compact metric space, the set of two-sided expansivity constants of any
homeomorphism `f : X ≃ₜ X` is bounded above (by `Metric.diam Set.univ`). -/
theorem bddAbove_isTwoSidedExpansiveWith (f : X ≃ₜ X) :
    BddAbove {c : ℝ | IsTwoSidedExpansiveWith c f} := by
  refine ⟨Metric.diam (Set.univ : Set X), fun c hc ↦ ?_⟩
  obtain ⟨x, y, hne⟩ := exists_pair_ne X
  obtain ⟨_, hn⟩ := (isTwoSidedExpansiveWith_iff_exists_gt.mp hc).2 hne
  exact hn.le.trans (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _)
    (Set.mem_univ _))

/-- On a nontrivial compact metric space, if `f` is two-sided expansive, then
`0 < expansivitySup f`. -/
theorem expansivitySup_pos {f : X ≃ₜ X} (hf : IsTwoSidedExpansive f) :
    0 < expansivitySup f := by
  obtain ⟨c, hc⟩ := isTwoSidedExpansive_iff.mp hf
  exact (isTwoSidedExpansiveWith_iff.mp hc).1.trans_le
    (le_csSup (bddAbove_isTwoSidedExpansiveWith f) hc)

/-- Every two-sided expansivity constant `c` of `f` satisfies `c ≤ expansivitySup f`. -/
theorem le_expansivitySup_of_isTwoSidedExpansiveWith {c : ℝ} {f : X ≃ₜ X}
    (hc : IsTwoSidedExpansiveWith c f) : c ≤ expansivitySup f :=
  le_csSup (bddAbove_isTwoSidedExpansiveWith f) hc

/-- Every `c ∈ (0, expansivitySup f)` is a two-sided expansivity constant of `f`. -/
theorem isTwoSidedExpansiveWith_of_pos_of_lt_expansivitySup {c : ℝ} {f : X ≃ₜ X}
    (hc0 : 0 < c) (hc : c < expansivitySup f) : IsTwoSidedExpansiveWith c f := by
  have hne : {d : ℝ | IsTwoSidedExpansiveWith d f}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [expansivitySup_def, hempty, Real.sSup_empty] at hc; linarith
  obtain ⟨d, hd, hcd⟩ := (lt_csSup_iff (bddAbove_isTwoSidedExpansiveWith f) hne).mp hc
  change IsTwoSidedExpansiveWith d f at hd
  rw [isTwoSidedExpansiveWith_iff] at hd ⊢
  exact ⟨hc0, fun x y hxy ↦ hd.2 fun n ↦ (hxy n).trans hcd.le⟩

/-- For every `n : ℕ`, `expansivitySup (f ^ n) ≤ expansivitySup f`. -/
theorem expansivitySup_pow_le (f : X ≃ₜ X) (n : ℕ) :
    expansivitySup (f ^ n) ≤ expansivitySup f := by
  rw [expansivitySup_def]
  refine Real.sSup_le (fun c hc ↦ ?_) (expansivitySup_nonneg f)
  change IsTwoSidedExpansiveWith c (f ^ n) at hc
  rw [isTwoSidedExpansiveWith_iff] at hc
  have hcf : IsTwoSidedExpansiveWith c f := by
    rw [isTwoSidedExpansiveWith_iff]
    refine ⟨hc.1, fun x y hxy ↦ hc.2 fun q ↦ ?_⟩
    rw [← zpow_natCast, ← zpow_mul]; exact hxy ((n : ℤ) * q)
  exact le_expansivitySup_of_isTwoSidedExpansiveWith hcf

/-- If `expansivitySup f < r`, then there exist distinct points `x ≠ y` whose full orbits
remain within distance `r`. -/
theorem exists_forall_dist_le_of_expansivitySup_lt {f : X ≃ₜ X} {r : ℝ}
    (hr : expansivitySup f < r) :
    ∃ x y : X, x ≠ y ∧ ∀ k : ℤ, dist ((f ^ k) x) ((f ^ k) y) ≤ r := by
  have hr_pos : 0 < r := (expansivitySup_nonneg f).trans_lt hr
  have hnot : ¬ IsTwoSidedExpansiveWith r f :=
    fun h ↦ not_le_of_gt hr (le_expansivitySup_of_isTwoSidedExpansiveWith h)
  rw [isTwoSidedExpansiveWith_iff] at hnot; push Not at hnot
  obtain ⟨x, y, hxy, hne⟩ := hnot hr_pos
  exact ⟨x, y, hne, hxy⟩

end ExpansivitySupCompact

/-- The nonstandard expansivity supremum `\gamma(^*f^N) ∈ ℝ*` evaluated along `N : StarNat`. -/
@[expose]
def starExpansivitySup {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) (N : StarNat) : ℝ* :=
  N.map fun n ↦ expansivitySup (f ^ n)

lemma starExpansivitySup_def {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) (N : StarNat) :
    starExpansivitySup f N = N.map fun n ↦ expansivitySup (f ^ n) := rfl
@[simp, grind =]
lemma starExpansivitySup_coe {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) (fn : ℕ → ℕ) :
    starExpansivitySup f (fn : StarNat) = ofSeq (fun i ↦ expansivitySup (f ^ (fn i))) := rfl
@[simp, grind =]
lemma starExpansivitySup_const {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) (n : ℕ) :
    starExpansivitySup f (n : StarNat) = (expansivitySup (f ^ n) : ℝ*) := rfl

/-- On any pseudometric space, `0 ≤ starExpansivitySup f N`. -/
theorem starExpansivitySup_nonneg {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) (N : StarNat) :
    0 ≤ starExpansivitySup f N :=
  Germ.inductionOn N fun fn ↦
    ofSeq_le_ofSeq.mpr (Eventually.of_forall fun i ↦ expansivitySup_nonneg (f ^ (fn i)))

/-- **Remark (converse direction)**: if `0 < r` and there exist distinct nonstandard points `x ≠ y`
in `StarSpace X` whose `N * k`-th iterates stay within hyperreal distance `r` for all `k : StarInt`,
then `starExpansivitySup f N ≤ r`. -/
theorem starExpansivitySup_le_of_exists_forall_starDist_le {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} {N : StarNat} {r : ℝ*} (hr : 0 < r)
    (h : ∃ x y : StarSpace X, x ≠ y ∧
      ∀ k : StarInt, starDist (starZPow f (N.toStarInt * k) x)
        (starZPow f (N.toStarInt * k) y) ≤ r) :
    starExpansivitySup f N ≤ r := by
  classical
  obtain ⟨x, y, hne, hdist⟩ := h
  induction N using Germ.inductionOn with | h fn =>
  induction x using Germ.inductionOn with | h fx =>
  induction y using Germ.inductionOn with | h fy =>
  rcases ofSeq_surjective r with ⟨fr, rfl⟩
  have hpos : ∀ᶠ i in hyperfilter ℕ, 0 < fr i := ofSeq_lt_ofSeq.mp hr
  have hne_ev : ∀ᶠ i in hyperfilter ℕ, fx i ≠ fy i := by
    rw [ne_eq, Germ.coe_eq] at hne
    exact Ultrafilter.eventually_not.mpr hne
  have hall : ∀ᶠ i in hyperfilter ℕ,
      ∀ k : ℤ, dist (((f ^ (fn i)) ^ k) (fx i)) (((f ^ (fn i)) ^ k) (fy i)) ≤ fr i := by
    by_contra hnot
    have hex_ev : ∀ᶠ i in hyperfilter ℕ,
        ∃ k : ℤ, fr i < dist (((f ^ (fn i)) ^ k) (fx i)) (((f ^ (fn i)) ^ k) (fy i)) := by
      rw [← Ultrafilter.eventually_not] at hnot
      exact hnot.mono fun _ hi ↦ by push Not at hi; exact hi
    have hch : ∀ i : ℕ, ∃ k : ℤ,
        (∃ k₀ : ℤ, fr i < dist (((f ^ (fn i)) ^ k₀) (fx i)) (((f ^ (fn i)) ^ k₀) (fy i))) →
          fr i < dist (((f ^ (fn i)) ^ k) (fx i)) (((f ^ (fn i)) ^ k) (fy i)) := fun i ↦ by
      by_cases hi : ∃ k₀ : ℤ,
          fr i < dist (((f ^ (fn i)) ^ k₀) (fx i)) (((f ^ (fn i)) ^ k₀) (fy i))
      · obtain ⟨k₀, hk₀⟩ := hi; exact ⟨k₀, fun _ ↦ hk₀⟩
      · exact ⟨0, fun h' ↦ (hi h').elim⟩
    choose fk hfk using hch
    have hlt_star : ofSeq fr <
        starDist (starZPow f (StarNat.toStarInt (fn : StarNat) * (fk : StarInt)) (fx : StarSpace X))
          (starZPow f (StarNat.toStarInt (fn : StarNat) * (fk : StarInt)) (fy : StarSpace X)) := by
      change ofSeq fr < starDist (starZPow f ((fun i ↦ (fn i : ℤ) * fk i) : StarInt) _)
        (starZPow f ((fun i ↦ (fn i : ℤ) * fk i) : StarInt) _)
      rw [starZPow_coe, starZPow_coe, starDist_coe]
      refine ofSeq_lt_ofSeq.mpr (hex_ev.mono fun i hi ↦ ?_)
      have hbad := hfk i hi; rwa [← zpow_natCast, ← zpow_mul] at hbad
    exact (hlt_star.trans_le (hdist (fk : StarInt))).false
  rw [starExpansivitySup_coe]
  refine ofSeq_le_ofSeq.mpr ((hpos.and (hne_ev.and hall)).mono fun i ⟨hpi, hnei, halli⟩ ↦ ?_)
  exact expansivitySup_le_of_exists_forall_dist_le hpi ⟨fx i, fy i, hnei, halli⟩

section StarExpansivitySupCompact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]

/-- If `f` is two-sided expansive and `N` is infinite, then `0 < starExpansivitySup f N`. -/
theorem starExpansivitySup_pos_of_isInfiniteNat {f : X ≃ₜ X} (hf : IsTwoSidedExpansive f)
    {N : StarNat} (hN : IsInfiniteNat N) : 0 < starExpansivitySup f N := by
  have h1 : (1 : StarNat) ≤ N := (hN 1).le
  induction N using Germ.inductionOn with | h fn =>
  rw [starExpansivitySup_coe]
  refine ofSeq_lt_ofSeq.mpr ((Germ.coe_le.mp h1).mono fun i hi ↦ ?_)
  exact expansivitySup_pos ((isTwoSidedExpansive_pow_iff_of_compactSpace (f := f) hi).mpr hf)

/-- For every `N : StarNat`, `starExpansivitySup f N ≤ (expansivitySup f : ℝ*)`. -/
theorem starExpansivitySup_le_const (f : X ≃ₜ X) (N : StarNat) :
    starExpansivitySup f N ≤ (expansivitySup f : ℝ*) :=
  Germ.inductionOn N fun fn ↦
    ofSeq_le_ofSeq.mpr (Eventually.of_forall fun i ↦ expansivitySup_pow_le f (fn i))

/-- **Remark (forward direction)**: if `starExpansivitySup f N < r`, there exist distinct
nonstandard points `x ≠ y` in `StarSpace X` whose `N * k`-th iterates stay within hyperreal
distance `r` for all `k : StarInt`. -/
theorem exists_forall_starDist_le_of_starExpansivitySup_lt {f : X ≃ₜ X} {N : StarNat} {r : ℝ*}
    (hr : starExpansivitySup f N < r) :
    ∃ x y : StarSpace X, x ≠ y ∧
      ∀ k : StarInt, starDist (starZPow f (N.toStarInt * k) x)
        (starZPow f (N.toStarInt * k) y) ≤ r := by
  classical
  obtain ⟨x₀, y₀, _⟩ := exists_pair_ne X
  induction N using Germ.inductionOn with | h fn =>
  rcases ofSeq_surjective r with ⟨fr, rfl⟩
  have hlt : ∀ᶠ i in hyperfilter ℕ, expansivitySup (f ^ (fn i)) < fr i :=
    ofSeq_lt_ofSeq.mp (by simpa [starExpansivitySup_coe] using hr)
  have hex : ∀ i : ℕ, ∃ p : X × X,
      (expansivitySup (f ^ (fn i)) < fr i →
        p.1 ≠ p.2 ∧ ∀ k : ℤ, dist (((f ^ (fn i)) ^ k) p.1) (((f ^ (fn i)) ^ k) p.2) ≤ fr i) := by
    intro i; by_cases hi : expansivitySup (f ^ (fn i)) < fr i
    · obtain ⟨x, y, hne, hdist⟩ := exists_forall_dist_le_of_expansivitySup_lt hi
      exact ⟨(x, y), fun _ ↦ ⟨hne, hdist⟩⟩
    · exact ⟨(x₀, y₀), fun h ↦ (hi h).elim⟩
  choose p hp using hex
  refine ⟨((fun i ↦ (p i).1) : StarSpace X), ((fun i ↦ (p i).2) : StarSpace X), ?_, fun k ↦ ?_⟩
  · intro heq
    have hpeq : ∀ᶠ i in hyperfilter ℕ, (p i).1 = (p i).2 := Germ.coe_eq.mp heq
    exact Ultrafilter.empty_notMem ((hlt.and hpeq).mono fun i ⟨hi, heq_i⟩ ↦ (hp i hi).1 heq_i)
  · induction k using Germ.inductionOn with | h fk =>
    change starDist (starZPow f ((fun i ↦ (fn i : ℤ) * fk i) : StarInt) _)
      (starZPow f ((fun i ↦ (fn i : ℤ) * fk i) : StarInt) _) ≤ ofSeq fr
    rw [starZPow_coe, starZPow_coe, starDist_coe]
    refine ofSeq_le_ofSeq.mpr (hlt.mono fun i hi ↦ ?_)
    have hpow := (hp i hi).2 (fk i); rwa [← zpow_natCast, ← zpow_mul] at hpow

end StarExpansivitySupCompact

end

end Papers.arxiv_2412_10201
