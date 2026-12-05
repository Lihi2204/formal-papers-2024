module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Equivalent Characterizations of Upper and Lower Box-Counting Dimensions

This module formalizes the equivalence of standard box-counting functions on totally bounded metric
spaces and the Minkowski-content (Lebesgue thickening volume) characterization of upper and lower
box-counting dimensions in Euclidean spaces.

## Main declarations

* `Papers.arxiv_2401_08479.HasOpenBallCover`,
  `Papers.arxiv_2401_08479.openBallCoveringNumber`,
  `Papers.arxiv_2401_08479.IsStrictSeparated`,
  `Papers.arxiv_2401_08479.separatedCardNumber`,
  `Papers.arxiv_2401_08479.IsDisjointClosedBallFamily`,
  `Papers.arxiv_2401_08479.disjointClosedBallNumber`: counting functions $N_r^{(1)}$,
  $N_r^{(2)}$, and $N_r^{(3)}$ alongside `Metric.diamCoveringNumber` ($N_r$).
* `Papers.arxiv_2401_08479.boxDim_counting_chain`,
  `Papers.arxiv_2401_08479.upperBoxDim_eq_limsup_diamCoveringNumber`,
  `Papers.arxiv_2401_08479.lowerBoxDim_eq_liminf_diamCoveringNumber`,
  `Papers.arxiv_2401_08479.upperBoxDim_eq_limsup_openBallCoveringNumber`,
  `Papers.arxiv_2401_08479.lowerBoxDim_eq_liminf_openBallCoveringNumber`,
  `Papers.arxiv_2401_08479.upperBoxDim_eq_limsup_separatedCardNumber`,
  `Papers.arxiv_2401_08479.lowerBoxDim_eq_liminf_separatedCardNumber`,
  `Papers.arxiv_2401_08479.upperBoxDim_eq_limsup_disjointClosedBallNumber`,
  `Papers.arxiv_2401_08479.lowerBoxDim_eq_liminf_disjointClosedBallNumber`: comparison chain
  $N_{3r}^{(1)}(S) \le N_r^{(3)}(S) \le N_r^{(2)}(S) \le N_{r/2}(S) \le N_{r/4}^{(1)}(S)$ and
  equivalence of the resulting upper and lower box-counting dimensions.
* `Papers.arxiv_2401_08479.upperBoxDim_eq_sInf_limsup_thickening`,
  `Papers.arxiv_2401_08479.lowerBoxDim_eq_sInf_liminf_thickening`: Euclidean Minkowski-content
  infimum characterizations via Lebesgue volume of `Metric.thickening r F`.

## Source correspondence

* `ContinuumTreeDuals.tex` (Section 2.2):
  * Proposition 2.8 (`N_r`, `N_r^{(1)}`, `N_r^{(2)}`, `N_r^{(3)}` equivalence).
  * Proposition 2.9 (Minkowski content / Lebesgue thickening volume characterization in
    $\mathbb{R}^d$).
-/

public section

namespace Papers.arxiv_2401_08479

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Counting Numbers on Metric Spaces -/

section CountingNumbers

variable {X : Type*} [MetricSpace X]

/-- A subset `S ⊆ X` admits an internal open `r`-ball cover of cardinality `n` if `S` is covered
by `n` open balls of radius `r` centered at points of `S`. -/
@[expose] def HasOpenBallCover (r : ℝ) (S : Set X) (n : ℕ) : Prop :=
  ∃ c : Fin n → X, (∀ i, c i ∈ S) ∧ S ⊆ ⋃ i, Metric.ball (c i) r

/-- Definitional unfolding of `HasOpenBallCover`. -/
lemma hasOpenBallCover_def (r : ℝ) (S : Set X) (n : ℕ) :
    HasOpenBallCover r S n =
      ∃ c : Fin n → X, (∀ i, c i ∈ S) ∧ S ⊆ ⋃ i, Metric.ball (c i) r :=
  rfl

/-- Logical characterization of `HasOpenBallCover`. -/
@[simp, grind =]
lemma hasOpenBallCover_iff {r : ℝ} {S : Set X} {n : ℕ} :
    HasOpenBallCover r S n ↔
      ∃ c : Fin n → X, (∀ i, c i ∈ S) ∧ S ⊆ ⋃ i, Metric.ball (c i) r :=
  Iff.rfl

/-- The minimal cardinality `N_r^{(1)}(S)` of an open `r`-ball cover of `S ⊆ X` with centers in
`S`. -/
@[expose] noncomputable def openBallCoveringNumber (r : ℝ) (S : Set X) : ℕ :=
  sInf {n : ℕ | HasOpenBallCover r S n}

/-- Explicit `sInf` formula for `openBallCoveringNumber`. -/
lemma openBallCoveringNumber_def (r : ℝ) (S : Set X) :
    openBallCoveringNumber r S = sInf {n : ℕ | HasOpenBallCover r S n} :=
  rfl

/-- A subset `A ⊆ X` is strictly `r`-separated if any two distinct points `x, y ∈ A` satisfy
`r < dist x y`. -/
@[expose] def IsStrictSeparated (r : ℝ) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < dist x y

/-- Definitional unfolding of `IsStrictSeparated`. -/
lemma isStrictSeparated_def (r : ℝ) (A : Set X) :
    IsStrictSeparated r A = ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < dist x y :=
  rfl

/-- Logical characterization of `IsStrictSeparated`. -/
@[simp, grind =]
lemma isStrictSeparated_iff {r : ℝ} {A : Set X} :
    IsStrictSeparated r A ↔ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < dist x y :=
  Iff.rfl

/-- The maximal cardinality `N_r^{(2)}(S)` of a finite strictly `r`-separated subset of
`S ⊆ X`. -/
@[expose] noncomputable def separatedCardNumber (r : ℝ) (S : Set X) : ℕ :=
  sSup {n : ℕ | ∃ A : Finset X, (A : Set X) ⊆ S ∧ IsStrictSeparated r (A : Set X) ∧ A.card = n}

/-- Explicit `sSup` formula for `separatedCardNumber`. -/
lemma separatedCardNumber_def (r : ℝ) (S : Set X) :
    separatedCardNumber r S =
      sSup {n : ℕ | ∃ A : Finset X, (A : Set X) ⊆ S ∧
        IsStrictSeparated r (A : Set X) ∧ A.card = n} :=
  rfl

/-- A subset `C ⊆ X` has pairwise disjoint closed `r`-balls if distinct centers `x, y ∈ C`
satisfy `Disjoint (Metric.closedBall x r) (Metric.closedBall y r)`. -/
@[expose] def IsDisjointClosedBallFamily (r : ℝ) (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (Metric.closedBall x r) (Metric.closedBall y r)

/-- Definitional unfolding of `IsDisjointClosedBallFamily`. -/
lemma isDisjointClosedBallFamily_def (r : ℝ) (C : Set X) :
    IsDisjointClosedBallFamily r C =
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (Metric.closedBall x r) (Metric.closedBall y r) :=
  rfl

/-- Logical characterization of `IsDisjointClosedBallFamily`. -/
@[simp, grind =]
lemma isDisjointClosedBallFamily_iff {r : ℝ} {C : Set X} :
    IsDisjointClosedBallFamily r C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (Metric.closedBall x r) (Metric.closedBall y r) :=
  Iff.rfl

/-- The maximal cardinality `N_r^{(3)}(S)` of a finite family of centers `C ⊆ S` whose closed
`r`-balls in `X` are pairwise disjoint. -/
@[expose] noncomputable def disjointClosedBallNumber (r : ℝ) (S : Set X) : ℕ :=
  sSup {n : ℕ | ∃ C : Finset X, (C : Set X) ⊆ S ∧
    IsDisjointClosedBallFamily r (C : Set X) ∧ C.card = n}

/-- Explicit `sSup` formula for `disjointClosedBallNumber`. -/
lemma disjointClosedBallNumber_def (r : ℝ) (S : Set X) :
    disjointClosedBallNumber r S =
      sSup {n : ℕ | ∃ C : Finset X, (C : Set X) ⊆ S ∧
        IsDisjointClosedBallFamily r (C : Set X) ∧ C.card = n} :=
  rfl

end CountingNumbers

/-! ### Counting-Number Chain and Box-Dimension Equivalences -/

section BoxDimEquivalence

variable {X : Type*} [MetricSpace X]

private lemma openBallCoveringNumber_le_of_hasOpenBallCover {r : ℝ} {S : Set X} {n : ℕ}
    (h : HasOpenBallCover r S n) : openBallCoveringNumber r S ≤ n :=
  Nat.sInf_le h

/-- Selecting a point in each nonempty `U i ∩ S` of a bounded-diameter cover of diameter at most
`r / 2` yields an open `r`-ball cover of `S` with centers in `S`. -/
theorem openBallCoveringNumber_le_diamCoveringNumber_half {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    openBallCoveringNumber r S ≤ Metric.diamCoveringNumber (r / 2) S := by
  rcases Metric.hasDiamCover_diamCoveringNumber_of_totallyBounded hS (half_pos hr) with
    ⟨U, hU_cov, hU_diam⟩
  classical
  let m := Metric.diamCoveringNumber (r / 2) S
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ (U i ∩ S).Nonempty
  have hpt : ∀ i ∈ I, (U i ∩ S).Nonempty := fun i hi ↦ (Finset.mem_filter.mp hi).2
  let e := I.equivFin
  refine openBallCoveringNumber_le_of_hasOpenBallCover
    ⟨fun k ↦ (hpt (e.symm k).1 (e.symm k).2).some,
      fun k ↦ (hpt (e.symm k).1 (e.symm k).2).some_mem.2, fun x hx ↦ ?_⟩ |>.trans
    ((Finset.card_le_card (Finset.subset_univ I)).trans_eq (Finset.card_fin m))
  rcases mem_iUnion.mp (hU_cov hx) with ⟨i, hxi⟩
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxi, hx⟩⟩
  refine mem_iUnion.mpr ⟨e ⟨i, hiI⟩, Metric.mem_ball.mpr ?_⟩
  simp only [e.symm_apply_apply]
  have hmem := (hpt i hiI).some_mem.1
  exact ((Metric.dist_le_diam_of_mem (hU_diam i).1 hxi hmem).trans (hU_diam i).2).trans_lt
    (half_lt_self hr)

private lemma exists_hasOpenBallCover_of_totallyBounded {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    HasOpenBallCover r S (openBallCoveringNumber r S) := by
  have hex : ∃ n : ℕ, HasOpenBallCover r S n := by
    rcases Metric.hasDiamCover_diamCoveringNumber_of_totallyBounded hS (half_pos hr) with
      ⟨U, hU_cov, hU_diam⟩
    classical
    let m := Metric.diamCoveringNumber (r / 2) S
    let I : Finset (Fin m) := Finset.univ.filter fun i ↦ (U i ∩ S).Nonempty
    have hpt : ∀ i ∈ I, (U i ∩ S).Nonempty := fun i hi ↦ (Finset.mem_filter.mp hi).2
    let e := I.equivFin
    refine ⟨I.card, fun k ↦ (hpt (e.symm k).1 (e.symm k).2).some,
      fun k ↦ (hpt (e.symm k).1 (e.symm k).2).some_mem.2, fun x hx ↦ ?_⟩
    rcases mem_iUnion.mp (hU_cov hx) with ⟨i, hxi⟩
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxi, hx⟩⟩
    refine mem_iUnion.mpr ⟨e ⟨i, hiI⟩, Metric.mem_ball.mpr ?_⟩
    simp only [e.symm_apply_apply]
    have hmem := (hpt i hiI).some_mem.1
    exact ((Metric.dist_le_diam_of_mem (hU_diam i).1 hxi hmem).trans (hU_diam i).2).trans_lt
      (half_lt_self hr)
  exact Nat.sInf_mem (s := {n : ℕ | HasOpenBallCover r S n}) hex

private lemma separated_card_le_diamCoveringNumber_half {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) {A : Finset X} (hAS : (A : Set X) ⊆ S)
    (hAsep : IsStrictSeparated r (A : Set X)) :
    A.card ≤ Metric.diamCoveringNumber (r / 2) S := by
  let m := Metric.diamCoveringNumber (r / 2) S
  rcases Metric.hasDiamCover_diamCoveringNumber_of_totallyBounded hS (half_pos hr) with
    ⟨U, hU_cov, hU_diam⟩
  have hex_idx : ∀ a : A, ∃ i : Fin m, a.1 ∈ U i := fun a ↦ mem_iUnion.mp (hU_cov (hAS a.2))
  choose f hf using hex_idx
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hne
    have hlt : r < dist a.1 b.1 := hAsep a.1 a.2 b.1 b.2 hne'
    have hle : dist a.1 b.1 ≤ r / 2 :=
      (Metric.dist_le_diam_of_mem (hU_diam (f a)).1 (hf a) (hab ▸ hf b)).trans (hU_diam (f a)).2
    linarith
  simpa using Fintype.card_le_of_injective f hinj

private lemma bddAbove_separatedCardSet {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    BddAbove {n : ℕ | ∃ A : Finset X, (A : Set X) ⊆ S ∧
      IsStrictSeparated r (A : Set X) ∧ A.card = n} :=
  ⟨Metric.diamCoveringNumber (r / 2) S, by
    rintro _ ⟨A, hAS, hAsep, rfl⟩
    exact separated_card_le_diamCoveringNumber_half hS hr hAS hAsep⟩

private lemma nonempty_separatedCardSet (r : ℝ) (S : Set X) :
    {n : ℕ | ∃ A : Finset X, (A : Set X) ⊆ S ∧
      IsStrictSeparated r (A : Set X) ∧ A.card = n}.Nonempty :=
  ⟨0, ⟨∅, by simp, by simp, rfl⟩⟩

private lemma exists_finset_isStrictSeparated_card_eq {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    ∃ A : Finset X, (A : Set X) ⊆ S ∧ IsStrictSeparated r (A : Set X) ∧
      A.card = separatedCardNumber r S :=
  Nat.sSup_mem (nonempty_separatedCardSet r S) (bddAbove_separatedCardSet hS hr)

/-- Any strictly `r`-separated finite subset of `S` has cardinality at most
`Metric.diamCoveringNumber (r / 2) S`. -/
theorem separatedCardNumber_le_diamCoveringNumber_half {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    separatedCardNumber r S ≤ Metric.diamCoveringNumber (r / 2) S :=
  csSup_le (nonempty_separatedCardSet r S) fun _ ⟨_, hAS, hAsep, hcard⟩ ↦
    hcard ▸ separated_card_le_diamCoveringNumber_half hS hr hAS hAsep

private lemma isStrictSeparated_of_isDisjointClosedBallFamily {r : ℝ} (hr : 0 < r) {C : Set X}
    (hC : IsDisjointClosedBallFamily r C) :
    IsStrictSeparated r C := by
  intro x hx y hy hne
  by_contra! hle
  refine Set.disjoint_left.mp (hC x hx y hy hne) (Metric.mem_closedBall.mpr ?_)
    (Metric.mem_closedBall_self hr.le)
  rwa [dist_comm]

private lemma bddAbove_disjointClosedBallSet {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    BddAbove {n : ℕ | ∃ C : Finset X, (C : Set X) ⊆ S ∧
      IsDisjointClosedBallFamily r (C : Set X) ∧ C.card = n} :=
  ⟨separatedCardNumber r S, by
    rintro _ ⟨C, hCS, hCdisj, rfl⟩
    exact le_csSup (bddAbove_separatedCardSet hS hr)
      ⟨C, hCS, isStrictSeparated_of_isDisjointClosedBallFamily hr hCdisj, rfl⟩⟩

private lemma nonempty_disjointClosedBallSet (r : ℝ) (S : Set X) :
    {n : ℕ | ∃ C : Finset X, (C : Set X) ⊆ S ∧
      IsDisjointClosedBallFamily r (C : Set X) ∧ C.card = n}.Nonempty :=
  ⟨0, ⟨∅, by simp, by simp, rfl⟩⟩

/-- Centers of pairwise disjoint closed `r`-balls are strictly `r`-separated, so
`disjointClosedBallNumber r S ≤ separatedCardNumber r S`. -/
theorem disjointClosedBallNumber_le_separatedCardNumber {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    disjointClosedBallNumber r S ≤ separatedCardNumber r S :=
  csSup_le (nonempty_disjointClosedBallSet r S) fun _ ⟨C, hCS, hCdisj, hcard⟩ ↦
    hcard ▸ le_csSup (bddAbove_separatedCardSet hS hr)
      ⟨C, hCS, isStrictSeparated_of_isDisjointClosedBallFamily hr hCdisj, rfl⟩

/-- Enlarging the balls of a maximal disjoint closed `r`-ball packing to open `3 * r`-balls
covers `S`, yielding `openBallCoveringNumber (3 * r) S ≤ disjointClosedBallNumber r S`. -/
theorem openBallCoveringNumber_three_mul_le_disjointClosedBallNumber {S : Set X}
    (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    openBallCoveringNumber (3 * r) S ≤ disjointClosedBallNumber r S := by
  rcases Nat.sSup_mem (nonempty_disjointClosedBallSet r S)
    (bddAbove_disjointClosedBallSet hS hr) with ⟨C, hCS, hCdisj, hcard⟩
  classical
  let e := C.equivFin
  rw [disjointClosedBallNumber_def, ← hcard]
  refine openBallCoveringNumber_le_of_hasOpenBallCover
    ⟨fun i ↦ (e.symm i).1, fun i ↦ hCS (e.symm i).2, fun x hx ↦ ?_⟩
  by_cases hxC : x ∈ C
  · exact mem_iUnion.mpr ⟨e ⟨x, hxC⟩, by simp [mul_pos (by norm_num : (0 : ℝ) < 3) hr]⟩
  · have hins_not : ¬ IsDisjointClosedBallFamily r ((insert x C : Finset X) : Set X) := by
      intro hins
      have hle : (insert x C).card ≤ disjointClosedBallNumber r S :=
        le_csSup (bddAbove_disjointClosedBallSet hS hr)
          ⟨insert x C, by rw [Finset.coe_insert]; exact insert_subset hx hCS, hins, rfl⟩
      rw [Finset.card_insert_of_notMem hxC, disjointClosedBallNumber_def, hcard] at hle
      omega
    simp only [IsDisjointClosedBallFamily, Finset.coe_insert, mem_insert_iff,
      not_forall] at hins_not
    rcases hins_not with ⟨a, ha, b, hb, hab, hnot_disj⟩
    rcases Set.not_disjoint_iff.mp hnot_disj with ⟨z, hza, hzb⟩
    rw [Metric.mem_closedBall] at hza hzb
    have htri : dist a b ≤ 2 * r := by
      calc dist a b ≤ dist a z + dist z b := dist_triangle a z b
        _ = dist z a + dist z b := by rw [dist_comm a z]
        _ ≤ r + r := add_le_add hza hzb
        _ = 2 * r := by ring
    rcases ha with rfl | haC
    · rcases hb with rfl | hbC
      · exact (hab rfl).elim
      · refine mem_iUnion.mpr ⟨e ⟨b, hbC⟩, Metric.mem_ball.mpr ?_⟩
        simp only [e.symm_apply_apply]; linarith
    · rcases hb with rfl | hbC
      · refine mem_iUnion.mpr ⟨e ⟨a, haC⟩, Metric.mem_ball.mpr ?_⟩
        simp only [e.symm_apply_apply, dist_comm]; linarith
      · exact (hnot_disj (hCdisj a haC b hbC hab)).elim

/-- Every open `(r / 2)`-ball has diameter at most `r`, so
`Metric.diamCoveringNumber r S ≤ openBallCoveringNumber (r / 2) S`. -/
theorem diamCoveringNumber_le_openBallCoveringNumber_half {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    Metric.diamCoveringNumber r S ≤ openBallCoveringNumber (r / 2) S := by
  rcases exists_hasOpenBallCover_of_totallyBounded hS (half_pos hr) with ⟨c, _, hcov⟩
  refine Metric.diamCoveringNumber_le_of_hasDiamCover ⟨fun i ↦ Metric.ball (c i) (r / 2), hcov,
    fun i ↦ ⟨Metric.isBounded_ball, ?_⟩⟩
  exact (Metric.diam_ball (half_pos hr).le).trans_eq (by ring)

/-- Rescaled diameter-covering bound `Metric.diamCoveringNumber (r / 2) S ≤
openBallCoveringNumber (r / 4) S`. -/
theorem diamCoveringNumber_half_le_openBallCoveringNumber_quarter {S : Set X}
    (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    Metric.diamCoveringNumber (r / 2) S ≤ openBallCoveringNumber (r / 4) S := by
  have h := diamCoveringNumber_le_openBallCoveringNumber_half hS (half_pos hr)
  rwa [show r / 2 / 2 = r / 4 by ring] at h

/-- The full five-term counting-number inequality chain for `r > 0` on a totally bounded set
`S ⊆ X`:
`N_{3r}^{(1)}(S) ≤ N_r^{(3)}(S) ≤ N_r^{(2)}(S) ≤ N_{r/2}(S) ≤ N_{r/4}^{(1)}(S)`. -/
theorem boxDim_counting_chain {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    openBallCoveringNumber (3 * r) S ≤ disjointClosedBallNumber r S ∧
      disjointClosedBallNumber r S ≤ separatedCardNumber r S ∧
      separatedCardNumber r S ≤ Metric.diamCoveringNumber (r / 2) S ∧
      Metric.diamCoveringNumber (r / 2) S ≤ openBallCoveringNumber (r / 4) S :=
  ⟨openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hS hr,
    disjointClosedBallNumber_le_separatedCardNumber hS hr,
    separatedCardNumber_le_diamCoveringNumber_half hS hr,
    diamCoveringNumber_half_le_openBallCoveringNumber_quarter hS hr⟩

private lemma coveringNumber_le_openBallCoveringNumber {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    Metric.coveringNumber r.toNNReal S ≤ (openBallCoveringNumber r S : ℕ∞) := by
  rcases exists_hasOpenBallCover_of_totallyBounded hS hr with ⟨c, hcS, hcov⟩
  let C : Set X := Set.range c
  have hCS : C ⊆ S := by rintro _ ⟨i, rfl⟩; exact hcS i
  have hCcov : Metric.IsCover r.toNNReal S C := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    rcases mem_iUnion.mp (hcov hx) with ⟨i, hxi⟩
    refine mem_iUnion₂.mpr ⟨c i, ⟨i, rfl⟩, Metric.mem_closedBall.mpr ?_⟩
    rw [Real.coe_toNNReal r hr.le]
    exact (Metric.mem_ball.mp hxi).le
  refine (hCcov.coveringNumber_le_encard hCS).trans ?_
  calc (Set.range c).encard = (c '' Set.univ).encard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin (openBallCoveringNumber r S))).encard := Set.encard_image_le c _
    _ = (openBallCoveringNumber r S : ℕ∞) := by simp

private lemma separatedCardNumber_le_packingNumber_half {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    (separatedCardNumber r S : ℕ∞) ≤ Metric.packingNumber (r / 2).toNNReal S := by
  rcases exists_finset_isStrictSeparated_card_eq hS hr with ⟨A, hAS, hAsep, hcard⟩
  have hAsep' : Metric.IsSeparated (r / 2).toNNReal (A : Set X) := by
    intro x hx y hy hne
    have hlt : r / 2 < dist x y := (half_lt_self hr).trans (hAsep x hx y hy hne)
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff ((half_pos hr).trans hlt)).mpr hlt
  calc (separatedCardNumber r S : ℕ∞) = (A.card : ℕ∞) := by rw [hcard]
    _ = (A : Set X).encard := (Set.encard_coe_eq_coe_finsetCard A).symm
    _ ≤ Metric.packingNumber (r / 2).toNNReal S := hAsep'.encard_le_packingNumber hAS

private lemma diamCoveringNumber_le_packingNumber_div_twelve {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    (Metric.diamCoveringNumber r S : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal (1 / 12 * r)) S := by
  have hr6 : 0 < r / 6 := by linarith
  have h1 : (Metric.diamCoveringNumber r S : ℕ∞) ≤ Metric.packingNumber (r / 12).toNNReal S :=
    (Nat.cast_le.mpr ((diamCoveringNumber_le_openBallCoveringNumber_half hS hr).trans
      ((openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hS hr6).trans_eq'
        (by congr 1; ring)))).trans
      ((Nat.cast_le.mpr (disjointClosedBallNumber_le_separatedCardNumber hS hr6)).trans
        ((separatedCardNumber_le_packingNumber_half hS hr6).trans_eq (by congr 2; ring)))
  rwa [show r / 12 = 1 / 12 * r by ring] at h1

private lemma openBallCoveringNumber_le_packingNumber_div_six {S : Set X} (hS : TotallyBounded S)
    {r : ℝ} (hr : 0 < r) :
    (openBallCoveringNumber r S : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal (1 / 6 * r)) S := by
  have hr3 : 0 < r / 3 := by linarith
  have h1 : (openBallCoveringNumber r S : ℕ∞) ≤ Metric.packingNumber (r / 6).toNNReal S :=
    (Nat.cast_le.mpr ((openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hS
      hr3).trans_eq' (by congr 1; ring))).trans
      ((Nat.cast_le.mpr (disjointClosedBallNumber_le_separatedCardNumber hS hr3)).trans
        ((separatedCardNumber_le_packingNumber_half hS hr3).trans_eq (by congr 2; ring)))
  rwa [show r / 6 = 1 / 6 * r by ring] at h1

/-- Upper box-counting dimension equals the logarithmic `limsup` of `Metric.diamCoveringNumber`. -/
theorem upperBoxDim_eq_limsup_diamCoveringNumber {S : Set X} (hS : TotallyBounded S) :
    Metric.upperBoxDim S =
      Filter.limsup
        (fun r : ℝ ↦ ENNReal.ofReal (Real.log (Metric.diamCoveringNumber r S : ℝ) / (-Real.log r)))
        (𝓝[>] 0) :=
  Metric.upperBoxDim_eq_limsup_log_div_neg_log hS.isBounded (by norm_num : (0 : ℝ) < 1 / 12)
    one_pos one_pos
    (fun r hr ↦ by
      rw [one_mul]
      exact Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
        (Real.toNNReal_pos.mpr hr.1) hS |>.trans_eq (by rw [Real.coe_toNNReal r hr.1.le]))
    (fun r hr ↦ diamCoveringNumber_le_packingNumber_div_twelve hS hr.1)

/-- Lower box-counting dimension equals the logarithmic `liminf` of `Metric.diamCoveringNumber`. -/
theorem lowerBoxDim_eq_liminf_diamCoveringNumber {S : Set X} (hS : TotallyBounded S) :
    Metric.lowerBoxDim S =
      Filter.liminf
        (fun r : ℝ ↦ ENNReal.ofReal (Real.log (Metric.diamCoveringNumber r S : ℝ) / (-Real.log r)))
        (𝓝[>] 0) :=
  Metric.lowerBoxDim_eq_liminf_log_div_neg_log hS.isBounded (by norm_num : (0 : ℝ) < 1 / 12)
    one_pos one_pos
    (fun r hr ↦ by
      rw [one_mul]
      exact Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
        (Real.toNNReal_pos.mpr hr.1) hS |>.trans_eq (by rw [Real.coe_toNNReal r hr.1.le]))
    (fun r hr ↦ diamCoveringNumber_le_packingNumber_div_twelve hS hr.1)

/-- Upper box-counting dimension equals the logarithmic `limsup` of `openBallCoveringNumber`
($N_r^{(1)}$). -/
theorem upperBoxDim_eq_limsup_openBallCoveringNumber {S : Set X} (hS : TotallyBounded S) :
    Metric.upperBoxDim S =
      Filter.limsup
        (fun r : ℝ ↦
          ENNReal.ofReal (Real.log (openBallCoveringNumber r S : ℝ) / (-Real.log r)))
        (𝓝[>] 0) :=
  Metric.upperBoxDim_eq_limsup_log_div_neg_log hS.isBounded (by norm_num : (0 : ℝ) < 1 / 6)
    one_pos one_pos
    (fun r hr ↦ by rw [one_mul]; exact coveringNumber_le_openBallCoveringNumber hS hr.1)
    (fun r hr ↦ openBallCoveringNumber_le_packingNumber_div_six hS hr.1)

/-- Lower box-counting dimension equals the logarithmic `liminf` of `openBallCoveringNumber`
($N_r^{(1)}$). -/
theorem lowerBoxDim_eq_liminf_openBallCoveringNumber {S : Set X} (hS : TotallyBounded S) :
    Metric.lowerBoxDim S =
      Filter.liminf
        (fun r : ℝ ↦
          ENNReal.ofReal (Real.log (openBallCoveringNumber r S : ℝ) / (-Real.log r)))
        (𝓝[>] 0) :=
  Metric.lowerBoxDim_eq_liminf_log_div_neg_log hS.isBounded (by norm_num : (0 : ℝ) < 1 / 6)
    one_pos one_pos
    (fun r hr ↦ by rw [one_mul]; exact coveringNumber_le_openBallCoveringNumber hS hr.1)
    (fun r hr ↦ openBallCoveringNumber_le_packingNumber_div_six hS hr.1)

/-- Upper box-counting dimension equals the logarithmic `limsup` of `separatedCardNumber`
($N_r^{(2)}$). -/
theorem upperBoxDim_eq_limsup_separatedCardNumber {S : Set X} (hS : TotallyBounded S) :
    Metric.upperBoxDim S =
      Filter.limsup
        (fun r : ℝ ↦ ENNReal.ofReal (Real.log (separatedCardNumber r S : ℝ) / (-Real.log r)))
        (𝓝[>] 0) :=
  Metric.upperBoxDim_eq_limsup_log_div_neg_log hS.isBounded (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 3) one_pos
    (fun r hr ↦
      (coveringNumber_le_openBallCoveringNumber hS (mul_pos (by norm_num) hr.1)).trans
        (Nat.cast_le.mpr ((openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hS
          hr.1).trans (disjointClosedBallNumber_le_separatedCardNumber hS hr.1))))
    (fun r hr ↦ by
      rw [show (1 / 2 : ℝ) * r = r / 2 by ring]
      exact separatedCardNumber_le_packingNumber_half hS hr.1)

/-- Lower box-counting dimension equals the logarithmic `liminf` of `separatedCardNumber`
($N_r^{(2)}$). -/
theorem lowerBoxDim_eq_liminf_separatedCardNumber {S : Set X} (hS : TotallyBounded S) :
    Metric.lowerBoxDim S =
      Filter.liminf
        (fun r : ℝ ↦ ENNReal.ofReal (Real.log (separatedCardNumber r S : ℝ) / (-Real.log r)))
        (𝓝[>] 0) :=
  Metric.lowerBoxDim_eq_liminf_log_div_neg_log hS.isBounded (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 3) one_pos
    (fun r hr ↦
      (coveringNumber_le_openBallCoveringNumber hS (mul_pos (by norm_num) hr.1)).trans
        (Nat.cast_le.mpr ((openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hS
          hr.1).trans (disjointClosedBallNumber_le_separatedCardNumber hS hr.1))))
    (fun r hr ↦ by
      rw [show (1 / 2 : ℝ) * r = r / 2 by ring]
      exact separatedCardNumber_le_packingNumber_half hS hr.1)

/-- Upper box-counting dimension equals the logarithmic `limsup` of `disjointClosedBallNumber`
($N_r^{(3)}$). -/
theorem upperBoxDim_eq_limsup_disjointClosedBallNumber {S : Set X} (hS : TotallyBounded S) :
    Metric.upperBoxDim S =
      Filter.limsup
        (fun r : ℝ ↦
          ENNReal.ofReal (Real.log (disjointClosedBallNumber r S : ℝ) / (-Real.log r)))
        (𝓝[>] 0) :=
  Metric.upperBoxDim_eq_limsup_log_div_neg_log hS.isBounded (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 3) one_pos
    (fun r hr ↦
      (coveringNumber_le_openBallCoveringNumber hS (mul_pos (by norm_num) hr.1)).trans
        (Nat.cast_le.mpr (openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hS hr.1)))
    (fun r hr ↦ by
      rw [show (1 / 2 : ℝ) * r = r / 2 by ring]
      exact (Nat.cast_le.mpr (disjointClosedBallNumber_le_separatedCardNumber hS hr.1)).trans
        (separatedCardNumber_le_packingNumber_half hS hr.1))

/-- Lower box-counting dimension equals the logarithmic `liminf` of `disjointClosedBallNumber`
($N_r^{(3)}$). -/
theorem lowerBoxDim_eq_liminf_disjointClosedBallNumber {S : Set X} (hS : TotallyBounded S) :
    Metric.lowerBoxDim S =
      Filter.liminf
        (fun r : ℝ ↦
          ENNReal.ofReal (Real.log (disjointClosedBallNumber r S : ℝ) / (-Real.log r)))
        (𝓝[>] 0) :=
  Metric.lowerBoxDim_eq_liminf_log_div_neg_log hS.isBounded (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 3) one_pos
    (fun r hr ↦
      (coveringNumber_le_openBallCoveringNumber hS (mul_pos (by norm_num) hr.1)).trans
        (Nat.cast_le.mpr (openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hS hr.1)))
    (fun r hr ↦ by
      rw [show (1 / 2 : ℝ) * r = r / 2 by ring]
      exact (Nat.cast_le.mpr (disjointClosedBallNumber_le_separatedCardNumber hS hr.1)).trans
        (separatedCardNumber_le_packingNumber_half hS hr.1))

end BoxDimEquivalence

/-! ### Euclidean Minkowski-Content Characterization -/

section EuclideanThickening

private noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

private lemma unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))

private lemma volume_ball_fin {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasureTheory.volume (Metric.ball x r) =
      (ENNReal.ofReal r) ^ d * ENNReal.ofReal (unitBallVolume d) := by
  simpa [Fintype.card_fin, unitBallVolume] using EuclideanSpace.volume_ball (Fin d) x r

private lemma volume_thickening_le_openBallCoveringNumber {d : ℕ} [NeZero d]
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : TotallyBounded F) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume (Metric.thickening r F) ≤
      ENNReal.ofReal
        ((openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d * r ^ d) := by
  rcases exists_hasOpenBallCover_of_totallyBounded hF hr with ⟨c, _, hcov⟩
  have hsub : Metric.thickening r F ⊆
      ⋃ i : Fin (openBallCoveringNumber r F), Metric.ball (c i) (2 * r) := by
    intro x hx
    rcases Metric.mem_thickening_iff.mp hx with ⟨z, hzF, hxz⟩
    rcases mem_iUnion.mp (hcov hzF) with ⟨i, hzc⟩
    refine mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr ?_⟩
    have hzc' : dist z (c i) < r := Metric.mem_ball.mp hzc
    linarith [dist_triangle x z (c i)]
  calc MeasureTheory.volume (Metric.thickening r F)
      ≤ MeasureTheory.volume
          (⋃ i : Fin (openBallCoveringNumber r F), Metric.ball (c i) (2 * r)) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin (openBallCoveringNumber r F), MeasureTheory.volume (Metric.ball (c i) (2 * r)) :=
        measure_iUnion_fintype_le MeasureTheory.volume fun i ↦ Metric.ball (c i) (2 * r)
    _ = ((openBallCoveringNumber r F : ℝ≥0∞)) *
          ((ENNReal.ofReal (2 * r)) ^ d * ENNReal.ofReal (unitBallVolume d)) := by
        simp [volume_ball_fin, Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal
          ((openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d * r ^ d) := by
        have hω := (unitBallVolume_pos d).le
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hr.le),
          ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg zero_le_two hr.le) d),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [mul_pow]
        ring

private lemma le_volume_thickening_separatedCardNumber {d : ℕ} [NeZero d]
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : TotallyBounded F) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d * r ^ d) ≤
      MeasureTheory.volume (Metric.thickening r F) := by
  rcases exists_finset_isStrictSeparated_card_eq hF (mul_pos two_pos hr) with
    ⟨A, hAF, hAsep, hcard⟩
  have hsub : (⋃ a ∈ A, Metric.ball a r) ⊆ Metric.thickening r F :=
    iUnion₂_subset fun a ha ↦ Metric.ball_subset_thickening (hAF ha) r
  have hdisj : (A : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun a ↦ Metric.ball a r := by
    intro a ha b hb hab
    refine Set.disjoint_left.mpr fun z hza hzb ↦ ?_
    have h1 : dist z a < r := Metric.mem_ball.mp hza
    have h2 : dist z b < r := Metric.mem_ball.mp hzb
    have hlt : 2 * r < dist a b := hAsep a ha b hb hab
    have htri : dist a b ≤ dist a z + dist z b := dist_triangle a z b
    rw [dist_comm a z] at htri
    linarith
  calc ENNReal.ofReal ((separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d * r ^ d)
      = (A.card : ℝ≥0∞) * ((ENNReal.ofReal r) ^ d * ENNReal.ofReal (unitBallVolume d)) := by
        have hω := (unitBallVolume_pos d).le
        rw [← hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr.le,
          ← ENNReal.ofReal_mul (pow_nonneg hr.le d), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring
    _ = ∑ a ∈ A, MeasureTheory.volume (Metric.ball a r) := by
        simp [volume_ball_fin, Finset.sum_const, nsmul_eq_mul]
    _ = MeasureTheory.volume (⋃ a ∈ A, Metric.ball a r) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
    _ ≤ MeasureTheory.volume (Metric.thickening r F) := measure_mono hsub

private lemma thickening_scaling_sandwich {d : ℕ} [NeZero d]
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : TotallyBounded F) {s : ℝ≥0∞}
    (hs_pos : 0 < s) (hs_top : s < ⊤) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d * r ^ s.toReal) ≤
      ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) * MeasureTheory.volume (Metric.thickening r F) ∧
      ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) * MeasureTheory.volume (Metric.thickening r F) ≤
        ENNReal.ofReal
          ((openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d * r ^ s.toReal) := by
  have ht_pos : 0 < s.toReal := ENNReal.toReal_pos hs_pos.ne' hs_top.ne
  have hrpow : r ^ (s.toReal - (d : ℝ)) * r ^ d = r ^ s.toReal := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_add hr, sub_add_cancel]
  have hω := (unitBallVolume_pos d).le
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal ((separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d * r ^ s.toReal)
        = ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) *
            ENNReal.ofReal ((separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d * r ^ d) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
          congr 1
          calc (separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d * r ^ s.toReal
              = (separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d *
                  (r ^ (s.toReal - (d : ℝ)) * r ^ d) := by rw [hrpow]
            _ = r ^ (s.toReal - (d : ℝ)) *
                  ((separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d * r ^ d) := by ring
      _ ≤ ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) *
            MeasureTheory.volume (Metric.thickening r F) :=
          mul_le_mul_of_nonneg_left (le_volume_thickening_separatedCardNumber hF hr) zero_le
  · calc ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) * MeasureTheory.volume (Metric.thickening r F)
        ≤ ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) *
            ENNReal.ofReal
              ((openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d * r ^ d) :=
          mul_le_mul_of_nonneg_left (volume_thickening_le_openBallCoveringNumber hF hr) zero_le
      _ = ENNReal.ofReal
            ((openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d * r ^ s.toReal) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
          congr 1
          calc r ^ (s.toReal - (d : ℝ)) *
                  ((openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d * r ^ d)
              = (openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d *
                  (r ^ (s.toReal - (d : ℝ)) * r ^ d) := by ring
            _ = (openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d *
                  r ^ s.toReal := by
                rw [hrpow]

private lemma openBallCoveringNumber_le_rpow_of_log_div_lt {N : ℕ} {r s : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlt : Real.log (N : ℝ) / (-Real.log r) < s) :
    (N : ℝ) ≤ r ^ (-s) := by
  have hnlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [Real.rpow_nonneg hr0.le _]
  · have hlog_lt : Real.log (N : ℝ) < Real.log r * (-s) := by
      have := (div_lt_iff₀ hnlog).mp hlt
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (Nat.cast_pos.mpr hNpos), ← Real.rpow_def_of_pos hr0] at hexp
    exact hexp.le

private lemma log_div_le_of_separatedCardNumber_rpow_lt {M : ℕ} {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ht : 0 < t) (hlt : (M : ℝ) * r ^ t < 1) :
    Real.log (M : ℝ) / (-Real.log r) ≤ t := by
  have hnlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp [ht.le]
  · have hM_lt : (M : ℝ) < r ^ (-t) := by
      have h1 : (M : ℝ) * r ^ t < r ^ (-t) * r ^ t := by
        rwa [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
      exact lt_of_mul_lt_mul_right h1 (Real.rpow_nonneg hr0.le t)
    have hlog_lt : Real.log (M : ℝ) < t * (-Real.log r) := by
      have := (Real.log_lt_log (Nat.cast_pos.mpr hMpos) hM_lt).trans_eq (Real.log_rpow hr0 (-t))
      linarith
    exact ((div_lt_iff₀ hnlog).mpr hlog_lt).le

private lemma tendsto_ofReal_mul_rpow_nhdsGT_zero {C α : ℝ} (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ α)) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ ↦ r ^ α) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hα.le
    simpa [Real.zero_rpow hα.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun r : ℝ ↦ C * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul C
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hmul

/-- Upper box-counting dimension of a bounded subset `F ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`)
equals the infimum of `s > 0` for which the upper `s`-dimensional Minkowski content vanishes. -/
theorem upperBoxDim_eq_sInf_limsup_thickening {d : ℕ} [NeZero d]
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Bornology.IsBounded F) :
    Metric.upperBoxDim F =
      sInf {s : ℝ≥0∞ | 0 < s ∧
        Filter.limsup
          (fun r : ℝ ↦
            ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) *
              MeasureTheory.volume (Metric.thickening r F))
          (𝓝[>] 0) = 0} := by
  have hF_tb : TotallyBounded F := hF.isCompact_closure.totallyBounded.subset subset_closure
  let Φ (s : ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) * MeasureTheory.volume (Metric.thickening r F)
  let S : Set ℝ≥0∞ := {s : ℝ≥0∞ | 0 < s ∧ Filter.limsup (Φ s) (𝓝[>] 0) = 0}
  refine le_antisymm ?_ ?_
  · refine le_sInf fun s ⟨hs_pos, hs_lim⟩ ↦ ?_
    rcases eq_top_or_lt_top s with rfl | hs_top
    · exact le_top
    · have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
      have ht_pos : 0 < s.toReal := ENNReal.toReal_pos hs_pos.ne' hs_top.ne
      have hlt_lim : Filter.limsup (Φ s) (𝓝[>] 0) < ENNReal.ofReal (unitBallVolume d) := by
        rw [hs_lim]; exact ENNReal.ofReal_pos.mpr hω_pos
      have hev := eventually_lt_of_limsup_lt hlt_lim (by isBoundedDefault)
      refine (Metric.upperBoxDim_le_limsup_log_div_neg_log hF (by norm_num : (0 : ℝ) < 6) one_pos
        (N := fun r ↦ separatedCardNumber (2 * r) F) fun r hr ↦ ?_).trans ?_
      · have h6 : 6 * r = 3 * (2 * r) := by ring
        rw [h6]
        exact (coveringNumber_le_openBallCoveringNumber hF_tb (mul_pos (by norm_num)
          (mul_pos two_pos hr.1))).trans
          (Nat.cast_le.mpr ((openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hF_tb
            (mul_pos two_pos hr.1)).trans
            (disjointClosedBallNumber_le_separatedCardNumber hF_tb (mul_pos two_pos hr.1))))
      · refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hev, Ioo_mem_nhdsGT one_pos] with r hr_lt hr_Ioo
        have hsand := (thickening_scaling_sandwich hF_tb hs_pos hs_top hr_Ioo.1).1.trans_lt hr_lt
        have hreal_lt :
            (separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d * r ^ s.toReal <
              unitBallVolume d :=
          (ENNReal.ofReal_lt_ofReal_iff hω_pos).mp hsand
        have hM_rt : (separatedCardNumber (2 * r) F : ℝ) * r ^ s.toReal < 1 := by
          have h1 : (separatedCardNumber (2 * r) F : ℝ) * r ^ s.toReal * unitBallVolume d <
              1 * unitBallVolume d := by linarith
          exact lt_of_mul_lt_mul_right h1 hω_pos.le
        exact (ENNReal.ofReal_le_ofReal
          (log_div_le_of_separatedCardNumber_rpow_lt hr_Ioo.1 hr_Ioo.2 ht_pos hM_rt)).trans_eq
          (ENNReal.ofReal_toReal hs_top.ne)
  · refine le_of_forall_gt fun c hc ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hc with ⟨s₀, hdim_s₀, hs₀_c⟩
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hdim_s₀ with ⟨s₁, hdim_s₁, hs₁_s₀⟩
    have hs₀_pos : 0 < (s₀ : ℝ≥0∞) := lt_of_le_of_lt zero_le hdim_s₀
    have hs₁_lt_s₀ : (s₁ : ℝ) < (s₀ : ℝ) :=
      NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hs₁_s₀)
    have hdiff_pos : 0 < (s₀ : ℝ) - (s₁ : ℝ) := sub_pos.mpr hs₁_lt_s₀
    suffices hs₀_mem : (s₀ : ℝ≥0∞) ∈ S from (sInf_le hs₀_mem).trans_lt hs₀_c
    refine ⟨hs₀_pos, ?_⟩
    rw [upperBoxDim_eq_limsup_openBallCoveringNumber hF_tb] at hdim_s₁
    have hev := eventually_lt_of_limsup_lt hdim_s₁ (by isBoundedDefault)
    refine le_antisymm ?_ zero_le
    rw [← (tendsto_ofReal_mul_rpow_nhdsGT_zero (C := (2 : ℝ) ^ d * unitBallVolume d)
      hdiff_pos).limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [hev, Ioo_mem_nhdsGT one_pos] with r hr_lt hr_Ioo
    have hlog_lt : Real.log (openBallCoveringNumber r F : ℝ) / (-Real.log r) < (s₁ : ℝ) := by
      by_contra! hge
      exact hr_lt.not_ge
        (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hge)
    have hN_le := openBallCoveringNumber_le_rpow_of_log_div_lt hr_Ioo.1 hr_Ioo.2 hlog_lt
    have hsand := (thickening_scaling_sandwich hF_tb hs₀_pos ENNReal.coe_lt_top hr_Ioo.1).2
    rw [ENNReal.coe_toReal] at hsand
    refine hsand.trans (ENNReal.ofReal_le_ofReal ?_)
    have hω := (unitBallVolume_pos d).le
    have hrpow_nn : 0 ≤ r ^ (s₀ : ℝ) := Real.rpow_nonneg hr_Ioo.1.le _
    calc (openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d * r ^ (s₀ : ℝ)
        ≤ r ^ (-(s₁ : ℝ)) * (2 : ℝ) ^ d * unitBallVolume d * r ^ (s₀ : ℝ) := by gcongr
      _ = (2 : ℝ) ^ d * unitBallVolume d * (r ^ (-(s₁ : ℝ)) * r ^ (s₀ : ℝ)) := by ring
      _ = (2 : ℝ) ^ d * unitBallVolume d * r ^ ((s₀ : ℝ) - (s₁ : ℝ)) := by
          rw [← Real.rpow_add hr_Ioo.1, neg_add_eq_sub]

/-- Lower box-counting dimension of a bounded subset `F ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`)
equals the infimum of `s > 0` for which the lower `s`-dimensional Minkowski content vanishes. -/
theorem lowerBoxDim_eq_sInf_liminf_thickening {d : ℕ} [NeZero d]
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Bornology.IsBounded F) :
    Metric.lowerBoxDim F =
      sInf {s : ℝ≥0∞ | 0 < s ∧
        Filter.liminf
          (fun r : ℝ ↦
            ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) *
              MeasureTheory.volume (Metric.thickening r F))
          (𝓝[>] 0) = 0} := by
  have hF_tb : TotallyBounded F := hF.isCompact_closure.totallyBounded.subset subset_closure
  let Φ (s : ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (r ^ (s.toReal - (d : ℝ))) * MeasureTheory.volume (Metric.thickening r F)
  let S : Set ℝ≥0∞ := {s : ℝ≥0∞ | 0 < s ∧ Filter.liminf (Φ s) (𝓝[>] 0) = 0}
  refine le_antisymm ?_ ?_
  · refine le_sInf fun s ⟨hs_pos, hs_lim⟩ ↦ ?_
    rcases eq_top_or_lt_top s with rfl | hs_top
    · exact le_top
    · have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
      have ht_pos : 0 < s.toReal := ENNReal.toReal_pos hs_pos.ne' hs_top.ne
      have hlt_lim : Filter.liminf (Φ s) (𝓝[>] 0) < ENNReal.ofReal (unitBallVolume d) := by
        rw [hs_lim]; exact ENNReal.ofReal_pos.mpr hω_pos
      have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_lim
      refine (Metric.lowerBoxDim_le_liminf_log_div_neg_log hF (by norm_num : (0 : ℝ) < 6) one_pos
        (N := fun r ↦ separatedCardNumber (2 * r) F) fun r hr ↦ ?_).trans ?_
      · have h6 : 6 * r = 3 * (2 * r) := by ring
        rw [h6]
        exact (coveringNumber_le_openBallCoveringNumber hF_tb (mul_pos (by norm_num)
          (mul_pos two_pos hr.1))).trans
          (Nat.cast_le.mpr ((openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hF_tb
            (mul_pos two_pos hr.1)).trans
            (disjointClosedBallNumber_le_separatedCardNumber hF_tb (mul_pos two_pos hr.1))))
      · refine liminf_le_of_frequently_le' ?_
        refine (hfreq.and_eventually (Ioo_mem_nhdsGT one_pos)).mono fun r ⟨hr_lt, hr_Ioo⟩ ↦ ?_
        have hsand := (thickening_scaling_sandwich hF_tb hs_pos hs_top hr_Ioo.1).1.trans_lt hr_lt
        have hreal_lt :
            (separatedCardNumber (2 * r) F : ℝ) * unitBallVolume d * r ^ s.toReal <
              unitBallVolume d :=
          (ENNReal.ofReal_lt_ofReal_iff hω_pos).mp hsand
        have hM_rt : (separatedCardNumber (2 * r) F : ℝ) * r ^ s.toReal < 1 := by
          have h1 : (separatedCardNumber (2 * r) F : ℝ) * r ^ s.toReal * unitBallVolume d <
              1 * unitBallVolume d := by linarith
          exact lt_of_mul_lt_mul_right h1 hω_pos.le
        exact (ENNReal.ofReal_le_ofReal
          (log_div_le_of_separatedCardNumber_rpow_lt hr_Ioo.1 hr_Ioo.2 ht_pos hM_rt)).trans_eq
          (ENNReal.ofReal_toReal hs_top.ne)
  · refine le_of_forall_gt fun c hc ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hc with ⟨s₀, hdim_s₀, hs₀_c⟩
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hdim_s₀ with ⟨s₁, hdim_s₁, hs₁_s₀⟩
    have hs₀_pos : 0 < (s₀ : ℝ≥0∞) := lt_of_le_of_lt zero_le hdim_s₀
    have hs₁_lt_s₀ : (s₁ : ℝ) < (s₀ : ℝ) :=
      NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hs₁_s₀)
    have hdiff_pos : 0 < (s₀ : ℝ) - (s₁ : ℝ) := sub_pos.mpr hs₁_lt_s₀
    suffices hs₀_mem : (s₀ : ℝ≥0∞) ∈ S from (sInf_le hs₀_mem).trans_lt hs₀_c
    refine ⟨hs₀_pos, ?_⟩
    rw [lowerBoxDim_eq_liminf_openBallCoveringNumber hF_tb] at hdim_s₁
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hdim_s₁
    refine le_antisymm (le_of_forall_gt fun c' (hc' : 0 < c') ↦ ?_) zero_le
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hc' with ⟨c'', hc''_pos, hc''_c'⟩
    have hev_upper :
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          ENNReal.ofReal ((2 : ℝ) ^ d * unitBallVolume d * r ^ ((s₀ : ℝ) - (s₁ : ℝ))) <
            (c'' : ℝ≥0∞) :=
      (tendsto_ofReal_mul_rpow_nhdsGT_zero (C := (2 : ℝ) ^ d * unitBallVolume d)
        hdiff_pos).eventually (gt_mem_nhds hc''_pos)
    refine (liminf_le_of_frequently_le' ?_).trans_lt hc''_c'
    refine ((hfreq.and_eventually (Ioo_mem_nhdsGT one_pos)).and_eventually hev_upper).mono
      fun r ⟨⟨hr_lt, hr_Ioo⟩, hup_lt⟩ ↦ ?_
    have hlog_lt : Real.log (openBallCoveringNumber r F : ℝ) / (-Real.log r) < (s₁ : ℝ) := by
      by_contra! hge
      exact hr_lt.not_ge
        (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hge)
    have hN_le := openBallCoveringNumber_le_rpow_of_log_div_lt hr_Ioo.1 hr_Ioo.2 hlog_lt
    have hsand := (thickening_scaling_sandwich hF_tb hs₀_pos ENNReal.coe_lt_top hr_Ioo.1).2
    rw [ENNReal.coe_toReal] at hsand
    have hω := (unitBallVolume_pos d).le
    have hrpow_nn : 0 ≤ r ^ (s₀ : ℝ) := Real.rpow_nonneg hr_Ioo.1.le _
    have hbound :
        Φ (s₀ : ℝ≥0∞) r ≤
          ENNReal.ofReal ((2 : ℝ) ^ d * unitBallVolume d * r ^ ((s₀ : ℝ) - (s₁ : ℝ))) := by
      refine hsand.trans (ENNReal.ofReal_le_ofReal ?_)
      calc (openBallCoveringNumber r F : ℝ) * (2 : ℝ) ^ d * unitBallVolume d * r ^ (s₀ : ℝ)
          ≤ r ^ (-(s₁ : ℝ)) * (2 : ℝ) ^ d * unitBallVolume d * r ^ (s₀ : ℝ) := by gcongr
        _ = (2 : ℝ) ^ d * unitBallVolume d * (r ^ (-(s₁ : ℝ)) * r ^ (s₀ : ℝ)) := by ring
        _ = (2 : ℝ) ^ d * unitBallVolume d * r ^ ((s₀ : ℝ) - (s₁ : ℝ)) := by
            rw [← Real.rpow_add hr_Ioo.1, neg_add_eq_sub]
    exact (hbound.trans_lt hup_lt).le

end EuclideanThickening

end Papers.arxiv_2401_08479
