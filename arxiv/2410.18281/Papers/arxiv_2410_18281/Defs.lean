module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Emma Hogan, Freddie
   Illingworth, Lukas Michel, Julien Portier, Jun Yan, "Exponential odd-distance sets under the
   Manhattan metric", arXiv:2410.18281 (v1), https://arxiv.org/abs/2410.18281. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Init

import Mathlib.Combinatorics.Pigeonhole
import TauCeti.Data.Rat.NumDenDvd

/-!
# Equilateral Sets, Odd-Distance Sets, and Coordinate Grids in $\ell_p^n$

Foundational definitions, coordinate grids, unconditional finiteness, and extremal size functions
for Alberto Espuny Díaz, Emma Hogan, Freddie Illingworth, Lukas Michel, Julien Portier, and
Jun Yan, *Exponential Odd-Distance Sets under the Manhattan Metric*
(`main.tex`).

## Main declarations

* **Section 1 — Equilateral and odd-distance sets (`Set`)**:
  - `Set.IsEquilateral`, `Set.isEquilateral_def`, `Set.isEquilateral_iff_forall_dist_eq`,
    `Set.isEquilateral_empty`, `Set.isEquilateral_singleton`, `Set.Subsingleton.isEquilateral`,
    `Set.isEquilateral_pair`, `Set.IsEquilateral.mono`, `Set.IsEquilateral.image_isometry`:
    equilateral subsets in pseudometric spaces and invariance under isometries.
  - `Set.IsOddDistanceSet`, `Set.isOddDistanceSet_def`, `Set.isOddDistanceSet_iff_nat`,
    `Set.isOddDistanceSet_empty`, `Set.isOddDistanceSet_singleton`,
    `Set.Subsingleton.isOddDistanceSet`, `Set.isOddDistanceSet_pair_iff`,
    `Set.isOddDistanceSet_image_iff`, `Set.isOddDistanceSet_range_iff`,
    `Set.IsOddDistanceSet.mono`, `Set.IsOddDistanceSet.image_isometry`: odd-distance subsets in
    pseudometric spaces.
  - `Set.IsEquilateral.exists_smul_isOddDistanceSet`, `Set.IsOddDistanceSet.image_odd_smul`,
    `Set.encard_image_odd_smul`, `Set.ncard_image_odd_smul`: normed-space unit rescaling of
    equilateral sets and odd-integer dilation of odd-distance sets.
* **Section 2 — Half-integer, dyadic, and rational coordinate grids (`Real`, `Rat`, `PiLp`)**:
  - `Real.halfIntSet`, `Real.halfIntSet_def`, `Real.mem_halfIntSet`, `Real.div_two_mem_halfIntSet`,
    `Real.intCast_mem_halfIntSet`, `Real.natCast_mem_halfIntSet`, `Real.zero_mem_halfIntSet`,
    `Real.one_mem_halfIntSet`, `Real.half_mem_halfIntSet`, `Real.add_mem_halfIntSet`,
    `Real.neg_mem_halfIntSet`, `Real.neg_mem_halfIntSet_iff`, `Real.sub_mem_halfIntSet`,
    `Real.abs_mem_halfIntSet`, `Real.mem_halfIntSet_iff_exists_int_or_add_half`,
    `Real.not_exists_int_and_add_half`: the half-integer subgroup
    $\frac{1}{2} \cdot \mathbb{Z} \subseteq \mathbb{R}$ and its partition into $\mathbb{Z}$ and
    $\mathbb{Z} + \frac{1}{2}$.
  - `Rat.dyadicSet`, `Rat.dyadicSet_def`, `Rat.mem_dyadicSet`,
    `Rat.mem_dyadicSet_iff_den_dvd_two_pow`, `Rat.mem_dyadicSet_iff_exists_int_div_two_pow`,
    `Rat.dyadicSet_eq_range_toRat`, `Rat.zero_mem_dyadicSet`, `Rat.one_mem_dyadicSet`,
    `Rat.intCast_mem_dyadicSet`, `Rat.natCast_mem_dyadicSet`, `Rat.div_two_mem_dyadicSet`,
    `Rat.half_mem_dyadicSet`, `Rat.add_mem_dyadicSet`, `Rat.neg_mem_dyadicSet`,
    `Rat.sub_mem_dyadicSet`, `Rat.mul_mem_dyadicSet`: the subring $\mathcal{T} \subseteq \mathbb{Q}$
    of dyadic rationals and its identification with `Set.range Dyadic.toRat`.
  - `PiLp.intGrid`, `PiLp.intGrid_def`, `PiLp.mem_intGrid`, `PiLp.zero_mem_intGrid`,
    `PiLp.halfIntGrid`, `PiLp.halfIntGrid_def`, `PiLp.mem_halfIntGrid`,
    `PiLp.zero_mem_halfIntGrid`, `PiLp.dyadicGrid`, `PiLp.dyadicGrid_def`, `PiLp.mem_dyadicGrid`,
    `PiLp.zero_mem_dyadicGrid`, `PiLp.ratGrid`, `PiLp.ratGrid_def`, `PiLp.mem_ratGrid`,
    `PiLp.zero_mem_ratGrid`, `PiLp.intGrid_subset_halfIntGrid`,
    `PiLp.halfIntGrid_subset_dyadicGrid`, `PiLp.dyadicGrid_subset_ratGrid`,
    `PiLp.manhattan_dist_eq_sum`: coordinate grids
    $\mathbb{Z}^n \subseteq (\frac{1}{2}\mathbb{Z})^n \subseteq \mathcal{T}^n \subseteq
    \mathbb{Q}^n$ inside Manhattan space `PiLp 1 (fun _ : Fin n ↦ ℝ)` and the $\ell_1$-distance sum
    formula.
* **Section 3 — Unconditional finiteness and extremal size functions (`Set`, `PiLp`)**:
  - `Set.IsOddDistanceSet.finite`, `Set.IsOddDistanceSet.ncard_le_four_mul_factorial`,
    `PiLp.bddAbove_ncard_isOddDistanceSet`: unconditional finiteness and explicit Ramsey upper
    bound $|P| \le 4 \cdot (2^n)!$ for every Manhattan odd-distance set $P \subseteq \mathbb{R}^n$.
  - `PiLp.equilateralNumber`, `PiLp.equilateralNumber_def`, `PiLp.equilateralNumber_zero`,
    `PiLp.encard_le_equilateralNumber`, `PiLp.equilateralNumber_le_iff`,
    `PiLp.oddDistanceNumber`, `PiLp.oddDistanceNumber_def`, `PiLp.oddDistanceNumber_zero`,
    `PiLp.encard_le_oddDistanceNumber`, `PiLp.oddDistanceNumber_le_iff`,
    `PiLp.manhattanOddDistanceNumber`, `PiLp.manhattanOddDistanceNumber_def`,
    `PiLp.manhattanOddDistanceNumber_zero`, `PiLp.ncard_le_manhattanOddDistanceNumber`,
    `PiLp.manhattanOddDistanceNumber_le_iff`,
    `PiLp.exists_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber`,
    `PiLp.coe_manhattanOddDistanceNumber`, `PiLp.equilateralNumber_le_oddDistanceNumber`:
    the extremal functions $e_p(n)$, $\mathrm{odd}_p(n)$, and $\mathrm{odd}_1(n) \in \mathbb{N}$,
    attainment of $\mathrm{odd}_1(n)$, agreement with the $\mathbb{N}_\infty$-valued supremum, and
    the inequality $e_p(n) \le \mathrm{odd}_p(n)$ for $1 \le p \le \infty$.

## Source correspondence

* `main.tex`:
  - Section 1 (`sec:intro`, lines 373, 391): `Set.IsEquilateral`, `Set.IsOddDistanceSet`,
    `Set.IsEquilateral.exists_smul_isOddDistanceSet`, `PiLp.equilateralNumber`,
    `PiLp.oddDistanceNumber`, `PiLp.manhattanOddDistanceNumber`,
    `PiLp.coe_manhattanOddDistanceNumber`, `PiLp.equilateralNumber_le_oddDistanceNumber`,
    `Set.IsOddDistanceSet.finite`, `Set.IsOddDistanceSet.ncard_le_four_mul_factorial`,
    `PiLp.bddAbove_ncard_isOddDistanceSet`,
    `PiLp.exists_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber`.
  - Theorem 1 & Proposition 2 (`thm:main`, `prop:best`, lines 411–424):
    `Real.halfIntSet`, `Real.mem_halfIntSet_iff_exists_int_or_add_half`, `PiLp.intGrid`,
    `PiLp.halfIntGrid`, `PiLp.manhattan_dist_eq_sum`.
  - Proposition 3 & Lemma 5 (`prop:powerof2`, `lem:rational`, lines 428–431,
    533–582): `Rat.dyadicSet`, `Rat.mem_dyadicSet_iff_exists_int_div_two_pow`,
    `Rat.dyadicSet_eq_range_toRat`, `PiLp.dyadicGrid`, `PiLp.ratGrid`,
    `Set.IsOddDistanceSet.image_odd_smul`, `Set.encard_image_odd_smul`,
    `Set.ncard_image_odd_smul`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2410_18281

/-! ### Section 1: Equilateral and Odd-Distance Sets -/

namespace Set

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A subset `P` of a pseudometric space is **equilateral** if there exists a real constant `d`
such that `dist x y = d` for all distinct points `x, y ∈ P`. -/
def IsEquilateral (P : Set X) : Prop :=
  ∃ d : ℝ, ∀ ⦃x : X⦄, x ∈ P → ∀ ⦃y : X⦄, y ∈ P → x ≠ y → dist x y = d

/-- Definitional characterization of `Set.IsEquilateral`. -/
theorem isEquilateral_def {P : Set X} :
    IsEquilateral P ↔ ∃ d : ℝ, ∀ ⦃x : X⦄, x ∈ P → ∀ ⦃y : X⦄, y ∈ P → x ≠ y → dist x y = d :=
  Iff.rfl

/-- A set `P` is equilateral if and only if any two pairs of distinct points in `P` determine the
same distance. -/
theorem isEquilateral_iff_forall_dist_eq {P : Set X} :
    IsEquilateral P ↔
      ∀ ⦃x₁ : X⦄, x₁ ∈ P → ∀ ⦃y₁ : X⦄, y₁ ∈ P →
      ∀ ⦃x₂ : X⦄, x₂ ∈ P → ∀ ⦃y₂ : X⦄, y₂ ∈ P →
      x₁ ≠ y₁ → x₂ ≠ y₂ → dist x₁ y₁ = dist x₂ y₂ := by
  constructor
  · rintro ⟨d, hd⟩ x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ h₁ h₂
    rw [hd hx₁ hy₁ h₁, hd hx₂ hy₂ h₂]
  · intro h
    by_cases hsub : P.Subsingleton
    · exact ⟨0, fun x hx y hy hxy ↦ (hxy (hsub hx hy)).elim⟩
    · obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := _root_.Set.not_subsingleton_iff.mp hsub
      exact ⟨dist x₀ y₀, fun x hx y hy hxy ↦ h hx hy hx₀ hy₀ hxy hne⟩

/-- Every subsingleton set in a pseudometric space is equilateral. -/
theorem Subsingleton.isEquilateral {P : Set X} (hP : P.Subsingleton) : IsEquilateral P :=
  ⟨0, fun _ hx _ hy hxy ↦ (hxy (hP hx hy)).elim⟩

/-- The empty set is equilateral. -/
@[simp]
theorem isEquilateral_empty : IsEquilateral (∅ : Set X) :=
  Subsingleton.isEquilateral _root_.Set.subsingleton_empty

/-- Every singleton set is equilateral. -/
@[simp]
theorem isEquilateral_singleton (x : X) : IsEquilateral ({x} : Set X) :=
  Subsingleton.isEquilateral _root_.Set.subsingleton_singleton

/-- Every two-point set `{x, y}` in a pseudometric space is equilateral. -/
theorem isEquilateral_pair (x y : X) : IsEquilateral ({x, y} : Set X) := by
  refine ⟨dist x y, fun a ha b hb hab ↦ ?_⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact dist_comm _ _
  · exact (hab rfl).elim

/-- Any subset of an equilateral set is equilateral. -/
theorem IsEquilateral.mono {P Q : Set X} (hQ : IsEquilateral Q) (hPQ : P ⊆ Q) : IsEquilateral P :=
  let ⟨d, hd⟩ := hQ
  ⟨d, fun _ hx _ hy hxy ↦ hd (hPQ hx) (hPQ hy) hxy⟩

/-- The image of an equilateral set under an isometry is equilateral. -/
theorem IsEquilateral.image_isometry {P : Set X} (hP : IsEquilateral P) {f : X → Y}
    (hf : Isometry f) : IsEquilateral (f '' P) := by
  obtain ⟨d, hd⟩ := hP
  refine ⟨d, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg f h)
  rw [hf.dist_eq, hd hx hy hxy]

/-- A subset `P` of a pseudometric space is an **odd-distance set** if the distance between any two
distinct points of `P` is an odd integer. -/
def IsOddDistanceSet (P : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ P → ∀ ⦃y : X⦄, y ∈ P → x ≠ y → ∃ k : ℤ, Odd k ∧ dist x y = (k : ℝ)

/-- Definitional characterization of `Set.IsOddDistanceSet`. -/
theorem isOddDistanceSet_def {P : Set X} :
    IsOddDistanceSet P ↔
      ∀ ⦃x : X⦄, x ∈ P → ∀ ⦃y : X⦄, y ∈ P → x ≠ y → ∃ k : ℤ, Odd k ∧ dist x y = (k : ℝ) :=
  Iff.rfl

/-- Since metric distances are nonnegative, a set `P` is an odd-distance set if and only if every
pairwise distance between distinct points of `P` is an odd natural number. -/
theorem isOddDistanceSet_iff_nat {P : Set X} :
    IsOddDistanceSet P ↔
      ∀ ⦃x : X⦄, x ∈ P → ∀ ⦃y : X⦄, y ∈ P → x ≠ y → ∃ k : ℕ, Odd k ∧ dist x y = (k : ℝ) := by
  constructor
  · intro hP x hx y hy hxy
    obtain ⟨k, hk, hdist⟩ := hP hx hy hxy
    have hk0 : 0 ≤ k := by
      have hcast : (0 : ℝ) ≤ (k : ℝ) := hdist ▸ dist_nonneg
      exact_mod_cast hcast
    lift k to ℕ using hk0
    exact ⟨k, by simpa using hk, by simpa using hdist⟩
  · intro hP x hx y hy hxy
    obtain ⟨k, hk, hdist⟩ := hP hx hy hxy
    exact ⟨k, by simpa using hk, by simpa using hdist⟩

/-- Every subsingleton set in a pseudometric space is an odd-distance set. -/
theorem Subsingleton.isOddDistanceSet {P : Set X} (hP : P.Subsingleton) : IsOddDistanceSet P :=
  fun _ hx _ hy hxy ↦ (hxy (hP hx hy)).elim

/-- The empty set is an odd-distance set. -/
@[simp]
theorem isOddDistanceSet_empty : IsOddDistanceSet (∅ : Set X) :=
  Subsingleton.isOddDistanceSet _root_.Set.subsingleton_empty

/-- Every singleton set is an odd-distance set. -/
@[simp]
theorem isOddDistanceSet_singleton (x : X) : IsOddDistanceSet ({x} : Set X) :=
  Subsingleton.isOddDistanceSet _root_.Set.subsingleton_singleton

/-- Characterization of when a two-point set `{x, y}` is an odd-distance set. -/
theorem isOddDistanceSet_pair_iff {x y : X} :
    IsOddDistanceSet ({x, y} : Set X) ↔ x = y ∨ ∃ k : ℤ, Odd k ∧ dist x y = (k : ℝ) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · refine ⟨fun h ↦
      Or.inr (h (_root_.Set.mem_insert x {y}) (_root_.Set.mem_insert_of_mem x rfl) hxy), ?_⟩
    rintro (rfl | ⟨k, hk, hdist⟩)
    · exact (hxy rfl).elim
    · intro a ha b hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨k, hk, hdist⟩
      · exact ⟨k, hk, by rw [dist_comm, hdist]⟩
      · exact (hab rfl).elim

/-- Any subset of an odd-distance set is an odd-distance set. -/
theorem IsOddDistanceSet.mono {P Q : Set X} (hQ : IsOddDistanceSet Q) (hPQ : P ⊆ Q) :
    IsOddDistanceSet P :=
  fun _ hx _ hy hxy ↦ hQ (hPQ hx) (hPQ hy) hxy

/-- The image of an odd-distance set under an isometry is an odd-distance set. -/
theorem IsOddDistanceSet.image_isometry {P : Set X} (hP : IsOddDistanceSet P) {f : X → Y}
    (hf : Isometry f) : IsOddDistanceSet (f '' P) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg f h)
  rw [hf.dist_eq]
  exact hP hx hy hxy

/-- For a map `f` injective on `P`, `f '' P` is an odd-distance set if and only if distinct points
of `P` have odd-integer distances after applying `f`. -/
theorem isOddDistanceSet_image_iff {α : Type*} {P : Set α} {f : α → X} (hf : P.InjOn f) :
    IsOddDistanceSet (f '' P) ↔
      ∀ ⦃a : α⦄, a ∈ P → ∀ ⦃b : α⦄, b ∈ P → a ≠ b →
        ∃ k : ℤ, Odd k ∧ dist (f a) (f b) = (k : ℝ) := by
  constructor
  · intro h a ha b hb hab
    exact h (_root_.Set.mem_image_of_mem f ha) (_root_.Set.mem_image_of_mem f hb)
      fun heq ↦ hab (hf ha hb heq)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact h ha hb fun hab ↦ hne (congrArg f hab)

/-- For an injective indexing `f : ι → X`, `Set.range f` is an odd-distance set if and only if
`dist (f i) (f j)` is an odd integer whenever `i ≠ j`. -/
theorem isOddDistanceSet_range_iff {ι : Type*} {f : ι → X} (hf : Function.Injective f) :
    IsOddDistanceSet (_root_.Set.range f) ↔
      ∀ ⦃i j : ι⦄, i ≠ j → ∃ k : ℤ, Odd k ∧ dist (f i) (f j) = (k : ℝ) := by
  rw [← _root_.Set.image_univ, isOddDistanceSet_image_iff hf.injOn]
  simp

end PseudoMetricSpace

section NormedSpace

/-- Every odd integer casts to a nonzero real number. -/
private lemma cast_ne_zero_of_odd {m : ℤ} (hm : Odd m) : (m : ℝ) ≠ 0 := by
  intro h
  have hm0 : m = 0 := Int.cast_eq_zero.mp h
  rcases hm with ⟨k, hk⟩
  omega

/-- Dilation by a nonzero real scalar `m` for an odd integer `m` preserves `Set.encard`. -/
theorem encard_image_odd_smul {V : Type*} [MulAction ℝ V] (P : Set V) {m : ℤ} (hm : Odd m) :
    (((m : ℝ) • ·) '' P).encard = P.encard :=
  (MulAction.injective₀ (cast_ne_zero_of_odd hm)).encard_image P

/-- Dilation by a nonzero real scalar `m` for an odd integer `m` preserves `Set.ncard`. -/
theorem ncard_image_odd_smul {V : Type*} [MulAction ℝ V] (P : Set V) {m : ℤ} (hm : Odd m) :
    (((m : ℝ) • ·) '' P).ncard = P.ncard :=
  _root_.Set.ncard_image_of_injective P (MulAction.injective₀ (cast_ne_zero_of_odd hm))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In any real normed space, every equilateral set `P` can be rescaled by a nonzero real scalar
`c` so that all pairwise distances between distinct points equal `1`, yielding an odd-distance set
of the same cardinality. -/
theorem IsEquilateral.exists_smul_isOddDistanceSet {P : Set V} (hP : IsEquilateral P) :
    ∃ c : ℝ, c ≠ 0 ∧
      (∀ ⦃x : V⦄, x ∈ (c • ·) '' P → ∀ ⦃y : V⦄, y ∈ (c • ·) '' P → x ≠ y → dist x y = 1) ∧
      IsOddDistanceSet ((c • ·) '' P) ∧
      ((c • ·) '' P).encard = P.encard ∧
      ((c • ·) '' P).ncard = P.ncard := by
  by_cases hsub : P.Subsingleton
  · have himg : ((1 : ℝ) • ·) '' P = P := by simp
    refine ⟨1, one_ne_zero, ?_, ?_, by simp, by simp⟩
    · rw [himg]
      exact fun _ hx _ hy hxy ↦ (hxy (hsub hx hy)).elim
    · rw [himg]
      exact Subsingleton.isOddDistanceSet hsub
  · obtain ⟨x₀, hx₀, y₀, hy₀, hne₀⟩ := _root_.Set.not_subsingleton_iff.mp hsub
    obtain ⟨d, hd⟩ := hP
    have hd_eq : dist x₀ y₀ = d := hd hx₀ hy₀ hne₀
    have hd_pos : 0 < d := hd_eq ▸ dist_pos.mpr hne₀
    have hc_ne : d⁻¹ ≠ 0 := inv_ne_zero hd_pos.ne'
    have hinj : Function.Injective (d⁻¹ • · : V → V) := MulAction.injective₀ hc_ne
    have hunit : ∀ ⦃x : V⦄, x ∈ (d⁻¹ • ·) '' P → ∀ ⦃y : V⦄, y ∈ (d⁻¹ • ·) '' P →
        x ≠ y → dist x y = 1 := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy : x ≠ y := fun h ↦ hne (congrArg (d⁻¹ • ·) h)
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
        ← dist_eq_norm, hd hx hy hxy, inv_mul_cancel₀ hd_pos.ne']
    refine ⟨d⁻¹, hc_ne, hunit, ?_, hinj.encard_image P, _root_.Set.ncard_image_of_injective P hinj⟩
    intro x hx y hy hxy
    exact ⟨1, odd_one, by simp [hunit hx hy hxy]⟩

/-- Scaling an odd-distance set in a real normed space by an odd integer yields an odd-distance
set. -/
theorem IsOddDistanceSet.image_odd_smul {P : Set V} (hP : IsOddDistanceSet P) {m : ℤ}
    (hm : Odd m) : IsOddDistanceSet (((m : ℝ) • ·) '' P) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg ((m : ℝ) • ·) h)
  obtain ⟨k, hk, hdist⟩ := hP hx hy hxy
  have hm_abs : Odd |m| := by
    rcases le_or_gt 0 m with hm0 | hm0
    · rwa [abs_of_nonneg hm0]
    · rw [abs_of_neg hm0]
      exact hm.neg
  refine ⟨|m| * k, hm_abs.mul hk, ?_⟩
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← Int.cast_abs, ← dist_eq_norm,
    hdist, Int.cast_mul]

end NormedSpace

end Set

/-! ### Section 2: Half-Integer, Dyadic, and Rational Coordinate Grids -/

namespace Real

/-- The subset $\frac{1}{2} \cdot \mathbb{Z} \subseteq \mathbb{R}$ of half-integers. -/
def halfIntSet : Set ℝ :=
  {x : ℝ | ∃ z : ℤ, x = (z : ℝ) / 2}

/-- Definitional equality for `Real.halfIntSet`. -/
theorem halfIntSet_def : halfIntSet = {x : ℝ | ∃ z : ℤ, x = (z : ℝ) / 2} := by
  rw [halfIntSet]

/-- Membership characterization for `Real.halfIntSet`. -/
@[simp, grind =]
theorem mem_halfIntSet {x : ℝ} : x ∈ halfIntSet ↔ ∃ z : ℤ, x = (z : ℝ) / 2 :=
  Iff.rfl

/-- Every integer divided by `2` belongs to `Real.halfIntSet`. -/
theorem div_two_mem_halfIntSet (z : ℤ) : (z : ℝ) / 2 ∈ halfIntSet :=
  ⟨z, rfl⟩

/-- Every integer cast into `ℝ` belongs to `Real.halfIntSet`. -/
theorem intCast_mem_halfIntSet (z : ℤ) : (z : ℝ) ∈ halfIntSet :=
  ⟨2 * z, by push_cast; ring⟩

/-- Every natural number cast into `ℝ` belongs to `Real.halfIntSet`. -/
theorem natCast_mem_halfIntSet (n : ℕ) : (n : ℝ) ∈ halfIntSet :=
  ⟨2 * (n : ℤ), by push_cast; ring⟩

/-- Zero belongs to `Real.halfIntSet`. -/
theorem zero_mem_halfIntSet : (0 : ℝ) ∈ halfIntSet :=
  ⟨0, by simp⟩

/-- One belongs to `Real.halfIntSet`. -/
theorem one_mem_halfIntSet : (1 : ℝ) ∈ halfIntSet :=
  ⟨2, by norm_num⟩

/-- One-half belongs to `Real.halfIntSet`. -/
theorem half_mem_halfIntSet : (1 / 2 : ℝ) ∈ halfIntSet :=
  ⟨1, by norm_num⟩

/-- `Real.halfIntSet` is closed under addition. -/
theorem add_mem_halfIntSet {x y : ℝ} (hx : x ∈ halfIntSet) (hy : y ∈ halfIntSet) :
    x + y ∈ halfIntSet := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; ring⟩

/-- `Real.halfIntSet` is closed under negation. -/
theorem neg_mem_halfIntSet {x : ℝ} (hx : x ∈ halfIntSet) : -x ∈ halfIntSet := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by push_cast; ring⟩

/-- Negation invariance of `Real.halfIntSet`. -/
theorem neg_mem_halfIntSet_iff {x : ℝ} : -x ∈ halfIntSet ↔ x ∈ halfIntSet :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_halfIntSet h, neg_mem_halfIntSet⟩

/-- `Real.halfIntSet` is closed under subtraction. -/
theorem sub_mem_halfIntSet {x y : ℝ} (hx : x ∈ halfIntSet) (hy : y ∈ halfIntSet) :
    x - y ∈ halfIntSet := by
  rw [sub_eq_add_neg]
  exact add_mem_halfIntSet hx (neg_mem_halfIntSet hy)

/-- `Real.halfIntSet` is closed under absolute value. -/
theorem abs_mem_halfIntSet {x : ℝ} (hx : x ∈ halfIntSet) : |x| ∈ halfIntSet := by
  rcases abs_choice x with h | h <;> rw [h]
  · exact hx
  · exact neg_mem_halfIntSet hx

/-- A real number is a half-integer if and only if it lies in $\mathbb{Z}$ or in
$\mathbb{Z} + \frac{1}{2}$. -/
theorem mem_halfIntSet_iff_exists_int_or_add_half {x : ℝ} :
    x ∈ halfIntSet ↔ (∃ k : ℤ, x = (k : ℝ)) ∨ (∃ k : ℤ, x = (k : ℝ) + 1 / 2) := by
  constructor
  · rintro ⟨z, rfl⟩
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      exact ⟨k, by push_cast; ring⟩
    · right
      exact ⟨k, by push_cast; ring⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact intCast_mem_halfIntSet k
    · exact add_mem_halfIntSet (intCast_mem_halfIntSet k) half_mem_halfIntSet

/-- The integer and strict half-integer cosets $\mathbb{Z}$ and $\mathbb{Z} + \frac{1}{2}$ in `ℝ`
are disjoint. -/
theorem not_exists_int_and_add_half (x : ℝ) :
    ¬ ((∃ k : ℤ, x = (k : ℝ)) ∧ (∃ m : ℤ, x = (m : ℝ) + 1 / 2)) := by
  rintro ⟨⟨k, rfl⟩, ⟨m, hm⟩⟩
  have h : ((2 * k : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz : 2 * k = 2 * m + 1 := Int.cast_injective h
  omega

end Real

namespace Rat

/-- The set $\mathcal{T} \subseteq \mathbb{Q}$ of dyadic rational numbers, i.e., rationals whose
reduced denominator is a power of `2`. -/
def dyadicSet : Set ℚ :=
  {q : ℚ | ∃ k : ℕ, q.den = 2 ^ k}

/-- Definitional equality for `Rat.dyadicSet`. -/
theorem dyadicSet_def : dyadicSet = {q : ℚ | ∃ k : ℕ, q.den = 2 ^ k} := by
  rw [dyadicSet]

/-- Membership characterization for `Rat.dyadicSet`. -/
@[simp, grind =]
theorem mem_dyadicSet {q : ℚ} : q ∈ dyadicSet ↔ ∃ k : ℕ, q.den = 2 ^ k :=
  Iff.rfl

/-- A rational `q` belongs to `Rat.dyadicSet` if and only if its denominator divides a power of
`2`. -/
theorem mem_dyadicSet_iff_den_dvd_two_pow {q : ℚ} :
    q ∈ dyadicSet ↔ ∃ k : ℕ, q.den ∣ 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk ▸ dvd_refl _⟩
  · rintro ⟨k, hk⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
    exact ⟨i, hi⟩

/-- A rational `q` belongs to `Rat.dyadicSet` if and only if `q = m / 2 ^ k` for some integer `m`
and natural number `k`. -/
theorem mem_dyadicSet_iff_exists_int_div_two_pow {q : ℚ} :
    q ∈ dyadicSet ↔ ∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / 2 ^ k := by
  rw [mem_dyadicSet_iff_den_dvd_two_pow]
  have hconv : ∀ k : ℕ, (q.den ∣ 2 ^ k ↔ ∃ m : ℤ, q = (m : ℚ) / 2 ^ k) := fun k ↦ by
    simpa [Nat.cast_pow] using
      (Rat.den_dvd_iff_exists_eq_intCast_div (r := q) (pow_ne_zero k two_ne_zero))
  simp_rw [hconv]
  exact exists_comm

/-- Zero belongs to `Rat.dyadicSet`. -/
theorem zero_mem_dyadicSet : (0 : ℚ) ∈ dyadicSet :=
  ⟨0, rfl⟩

/-- One belongs to `Rat.dyadicSet`. -/
theorem one_mem_dyadicSet : (1 : ℚ) ∈ dyadicSet :=
  ⟨0, rfl⟩

/-- Every integer cast into `ℚ` belongs to `Rat.dyadicSet`. -/
theorem intCast_mem_dyadicSet (z : ℤ) : (z : ℚ) ∈ dyadicSet :=
  ⟨0, by simp⟩

/-- Every natural number cast into `ℚ` belongs to `Rat.dyadicSet`. -/
theorem natCast_mem_dyadicSet (n : ℕ) : (n : ℚ) ∈ dyadicSet :=
  ⟨0, by simp⟩

/-- `Rat.dyadicSet` coincides with the range of `Dyadic.toRat`. -/
theorem dyadicSet_eq_range_toRat : dyadicSet = Set.range Dyadic.toRat := by
  ext q
  simp only [Set.mem_range]
  constructor
  · intro hq
    obtain ⟨m, k, rfl⟩ := mem_dyadicSet_iff_exists_int_div_two_pow.mp hq
    refine ⟨Dyadic.ofIntWithPrec m k, ?_⟩
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  · rintro ⟨x, rfl⟩
    cases x with
    | zero => exact zero_mem_dyadicSet
    | ofOdd n k hn =>
      cases k with
      | ofNat m => exact ⟨m, rfl⟩
      | negSucc m => exact intCast_mem_dyadicSet _

/-- `Rat.dyadicSet` is closed under division by `2`. -/
theorem div_two_mem_dyadicSet {q : ℚ} (hq : q ∈ dyadicSet) : q / 2 ∈ dyadicSet := by
  obtain ⟨m, k, rfl⟩ := mem_dyadicSet_iff_exists_int_div_two_pow.mp hq
  exact mem_dyadicSet_iff_exists_int_div_two_pow.mpr ⟨m, k + 1, by rw [pow_succ, div_div]⟩

/-- One-half belongs to `Rat.dyadicSet`. -/
theorem half_mem_dyadicSet : (1 / 2 : ℚ) ∈ dyadicSet :=
  div_two_mem_dyadicSet one_mem_dyadicSet

/-- `Rat.dyadicSet` is closed under addition. -/
theorem add_mem_dyadicSet {p q : ℚ} (hp : p ∈ dyadicSet) (hq : q ∈ dyadicSet) :
    p + q ∈ dyadicSet := by
  rw [dyadicSet_eq_range_toRat] at hp hq ⊢
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  exact ⟨x + y, Dyadic.toRat_add x y⟩

/-- `Rat.dyadicSet` is closed under negation. -/
theorem neg_mem_dyadicSet {q : ℚ} (hq : q ∈ dyadicSet) : -q ∈ dyadicSet := by
  rw [dyadicSet_eq_range_toRat] at hq ⊢
  obtain ⟨x, rfl⟩ := hq
  exact ⟨-x, Dyadic.toRat_neg x⟩

/-- `Rat.dyadicSet` is closed under subtraction. -/
theorem sub_mem_dyadicSet {p q : ℚ} (hp : p ∈ dyadicSet) (hq : q ∈ dyadicSet) :
    p - q ∈ dyadicSet := by
  rw [dyadicSet_eq_range_toRat] at hp hq ⊢
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  exact ⟨x - y, Dyadic.toRat_sub x y⟩

/-- `Rat.dyadicSet` is closed under multiplication. -/
theorem mul_mem_dyadicSet {p q : ℚ} (hp : p ∈ dyadicSet) (hq : q ∈ dyadicSet) :
    p * q ∈ dyadicSet := by
  rw [dyadicSet_eq_range_toRat] at hp hq ⊢
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  exact ⟨x * y, Dyadic.toRat_mul x y⟩

end Rat

namespace PiLp

/-- The integer lattice $\mathbb{Z}^n$ inside Manhattan space `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
def intGrid (n : ℕ) : Set (PiLp 1 fun _ : Fin n ↦ ℝ) :=
  {x | ∀ i : Fin n, ∃ z : ℤ, x i = (z : ℝ)}

/-- Definitional equality for `PiLp.intGrid`. -/
theorem intGrid_def (n : ℕ) :
    intGrid n = {x : PiLp 1 fun _ : Fin n ↦ ℝ | ∀ i : Fin n, ∃ z : ℤ, x i = (z : ℝ)} := by
  rw [intGrid]

/-- Membership characterization for `PiLp.intGrid`. -/
@[simp, grind =]
theorem mem_intGrid {n : ℕ} {x : PiLp 1 fun _ : Fin n ↦ ℝ} :
    x ∈ intGrid n ↔ ∀ i : Fin n, ∃ z : ℤ, x i = (z : ℝ) :=
  Iff.rfl

/-- The origin belongs to `PiLp.intGrid n`. -/
theorem zero_mem_intGrid (n : ℕ) : (0 : PiLp 1 fun _ : Fin n ↦ ℝ) ∈ intGrid n :=
  fun _ ↦ ⟨0, by simp⟩

/-- The half-integer lattice $(\frac{1}{2} \cdot \mathbb{Z})^n$ inside Manhattan space
`PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
def halfIntGrid (n : ℕ) : Set (PiLp 1 fun _ : Fin n ↦ ℝ) :=
  {x | ∀ i : Fin n, x i ∈ Real.halfIntSet}

/-- Definitional equality for `PiLp.halfIntGrid`. -/
theorem halfIntGrid_def (n : ℕ) :
    halfIntGrid n = {x : PiLp 1 fun _ : Fin n ↦ ℝ | ∀ i : Fin n, x i ∈ Real.halfIntSet} := by
  rw [halfIntGrid]

/-- Membership characterization for `PiLp.halfIntGrid`. -/
@[simp, grind =]
theorem mem_halfIntGrid {n : ℕ} {x : PiLp 1 fun _ : Fin n ↦ ℝ} :
    x ∈ halfIntGrid n ↔ ∀ i : Fin n, x i ∈ Real.halfIntSet :=
  Iff.rfl

/-- The origin belongs to `PiLp.halfIntGrid n`. -/
theorem zero_mem_halfIntGrid (n : ℕ) : (0 : PiLp 1 fun _ : Fin n ↦ ℝ) ∈ halfIntGrid n :=
  fun _ ↦ Real.zero_mem_halfIntSet

/-- The dyadic rational grid $\mathcal{T}^n$ inside Manhattan space
`PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
def dyadicGrid (n : ℕ) : Set (PiLp 1 fun _ : Fin n ↦ ℝ) :=
  {x | ∀ i : Fin n, ∃ q ∈ Rat.dyadicSet, x i = (q : ℝ)}

/-- Definitional equality for `PiLp.dyadicGrid`. -/
theorem dyadicGrid_def (n : ℕ) :
    dyadicGrid n =
      {x : PiLp 1 fun _ : Fin n ↦ ℝ | ∀ i : Fin n, ∃ q ∈ Rat.dyadicSet, x i = (q : ℝ)} := by
  rw [dyadicGrid]

/-- Membership characterization for `PiLp.dyadicGrid`. -/
@[simp, grind =]
theorem mem_dyadicGrid {n : ℕ} {x : PiLp 1 fun _ : Fin n ↦ ℝ} :
    x ∈ dyadicGrid n ↔ ∀ i : Fin n, ∃ q ∈ Rat.dyadicSet, x i = (q : ℝ) :=
  Iff.rfl

/-- The origin belongs to `PiLp.dyadicGrid n`. -/
theorem zero_mem_dyadicGrid (n : ℕ) : (0 : PiLp 1 fun _ : Fin n ↦ ℝ) ∈ dyadicGrid n :=
  fun _ ↦ ⟨0, Rat.zero_mem_dyadicSet, by simp⟩

/-- The rational grid $\mathbb{Q}^n$ inside Manhattan space `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
def ratGrid (n : ℕ) : Set (PiLp 1 fun _ : Fin n ↦ ℝ) :=
  {x | ∀ i : Fin n, ∃ q : ℚ, x i = (q : ℝ)}

/-- Definitional equality for `PiLp.ratGrid`. -/
theorem ratGrid_def (n : ℕ) :
    ratGrid n = {x : PiLp 1 fun _ : Fin n ↦ ℝ | ∀ i : Fin n, ∃ q : ℚ, x i = (q : ℝ)} := by
  rw [ratGrid]

/-- Membership characterization for `PiLp.ratGrid`. -/
@[simp, grind =]
theorem mem_ratGrid {n : ℕ} {x : PiLp 1 fun _ : Fin n ↦ ℝ} :
    x ∈ ratGrid n ↔ ∀ i : Fin n, ∃ q : ℚ, x i = (q : ℝ) :=
  Iff.rfl

/-- The origin belongs to `PiLp.ratGrid n`. -/
theorem zero_mem_ratGrid (n : ℕ) : (0 : PiLp 1 fun _ : Fin n ↦ ℝ) ∈ ratGrid n :=
  fun _ ↦ ⟨0, by simp⟩

/-- The integer grid $\mathbb{Z}^n$ is contained in the half-integer grid
$(\frac{1}{2} \cdot \mathbb{Z})^n$. -/
theorem intGrid_subset_halfIntGrid (n : ℕ) : intGrid n ⊆ halfIntGrid n := by
  intro x hx i
  obtain ⟨z, hz⟩ := hx i
  rw [hz]
  exact Real.intCast_mem_halfIntSet z

/-- The half-integer grid $(\frac{1}{2} \cdot \mathbb{Z})^n$ is contained in the dyadic grid
$\mathcal{T}^n$. -/
theorem halfIntGrid_subset_dyadicGrid (n : ℕ) : halfIntGrid n ⊆ dyadicGrid n := by
  intro x hx i
  obtain ⟨z, hz⟩ := hx i
  refine ⟨(z : ℚ) / 2, Rat.div_two_mem_dyadicSet (Rat.intCast_mem_dyadicSet z), ?_⟩
  push_cast
  exact hz

/-- The dyadic grid $\mathcal{T}^n$ is contained in the rational grid $\mathbb{Q}^n$. -/
theorem dyadicGrid_subset_ratGrid (n : ℕ) : dyadicGrid n ⊆ ratGrid n := by
  intro x hx i
  obtain ⟨q, _, hq⟩ := hx i
  exact ⟨q, hq⟩

/-- Distance in Manhattan space `PiLp 1 (fun _ : Fin n ↦ ℝ)` equals the sum of coordinatewise
absolute differences. -/
theorem manhattan_dist_eq_sum {n : ℕ} (x y : PiLp 1 fun _ : Fin n ↦ ℝ) :
    dist x y = ∑ i : Fin n, |x i - y i| := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

end PiLp

/-! ### Section 3: Unconditional Finiteness of Manhattan Odd-Distance Sets & Extremal Functions -/

/-- Recursive multicolor triangle Ramsey upper bound: any coloring of the ordered pairs of
`Fin (ramseyThree c)` with `c` colors contains a monochromatic strictly increasing triple. -/
private def ramseyThree : ℕ → ℕ
  | 0 => 2
  | c + 1 => (c + 1) * ramseyThree c + 1

private lemma two_le_ramseyThree (c : ℕ) : 2 ≤ ramseyThree c := by
  induction c with
  | zero => decide
  | succ c ih =>
    have hmul : 1 * 2 ≤ (c + 1) * ramseyThree c := Nat.mul_le_mul (Nat.succ_pos c) ih
    simp only [ramseyThree]
    omega

private lemma ramseyThree_add_one_le_four_mul_factorial (c : ℕ) :
    ramseyThree c + 1 ≤ 4 * c.factorial := by
  induction c with
  | zero => decide
  | succ c ih =>
    rcases c with _ | k
    · decide
    · have hmul : (k + 2) * (ramseyThree (k + 1) + 1) ≤ (k + 2) * (4 * (k + 1).factorial) :=
        Nat.mul_le_mul_left (k + 2) ih
      have hfac : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
      have hr : ramseyThree (k + 2) = (k + 2) * ramseyThree (k + 1) + 1 := rfl
      linarith

/-- Order-preserving deletion of a single element `a : Fin (c + 1)` into `Fin c`. -/
private def punchOutColor {c : ℕ} (a b : Fin (c + 1)) (hb : b ≠ a) : Fin c :=
  if hlt : b.val < a.val then
    ⟨b.val, by omega⟩
  else
    ⟨b.val - 1, by
      have hne : b.val ≠ a.val := fun h ↦ hb (Fin.ext h)
      omega⟩

private lemma punchOutColor_injective {c : ℕ} (a b₁ b₂ : Fin (c + 1)) (hb₁ : b₁ ≠ a)
    (hb₂ : b₂ ≠ a) (heq : punchOutColor a b₁ hb₁ = punchOutColor a b₂ hb₂) : b₁ = b₂ := by
  have hne₁ : b₁.val ≠ a.val := fun h ↦ hb₁ (Fin.ext h)
  have hne₂ : b₂.val ≠ a.val := fun h ↦ hb₂ (Fin.ext h)
  dsimp only [punchOutColor] at heq
  split_ifs at heq with h₁ h₂ h₂ <;> apply Fin.ext <;> simp only [Fin.mk.injEq] at heq <;> omega

/-- Finite multicolor Ramsey theorem for triangles on ordered pairs. -/
private lemma exists_monochromatic_triangle (c : ℕ)
    (col : ∀ i j : Fin (ramseyThree c), i < j → Fin c) :
    ∃ (i j m : Fin (ramseyThree c)) (hij : i < j) (hjm : j < m),
      col i j hij = col j m hjm ∧ col i j hij = col i m (hij.trans hjm) := by
  induction c with
  | zero =>
    exact (Fin.elim0 (col ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)))
  | succ c ih =>
    let N := ramseyThree c
    have hN : 2 ≤ N := two_le_ramseyThree c
    let v₀ : Fin (ramseyThree (c + 1)) := ⟨0, Nat.succ_pos _⟩
    let step : Fin ((c + 1) * N) → Fin (ramseyThree (c + 1)) :=
      fun u ↦ ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩
    have hv₀_lt : ∀ u, v₀ < step u := fun u ↦ Nat.succ_pos u.val
    let f : Fin ((c + 1) * N) → Fin (c + 1) := fun u ↦ col v₀ (step u) (hv₀_lt u)
    have hcard : Fintype.card (Fin (c + 1)) * (N - 1) < Fintype.card (Fin ((c + 1) * N)) := by
      simp only [Fintype.card_fin]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos c)
    obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hcard
    have haN : N ≤ (Finset.univ.filter fun u ↦ f u = a).card := by omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq haN
    let emb : Fin N ↪o Fin ((c + 1) * N) := T.orderEmbOfFin hT_card
    let g : Fin N → Fin (ramseyThree (c + 1)) := fun x ↦ step (emb x)
    have hg_mono : StrictMono g := fun x y hxy ↦ by
      change (emb x).val + 1 < (emb y).val + 1
      exact Nat.add_lt_add_right (emb.strictMono hxy) 1
    have hg_col : ∀ x : Fin N, col v₀ (g x) (hv₀_lt (emb x)) = a := fun x ↦ by
      have hxT : emb x ∈ T := T.orderEmbOfFin_mem hT_card x
      exact (Finset.mem_filter.mp (hT_sub hxT)).2
    by_cases hex : ∃ (x y : Fin N) (hxy : x < y), col (g x) (g y) (hg_mono hxy) = a
    · obtain ⟨x, y, hxy, hcol_xy⟩ := hex
      refine ⟨v₀, g x, g y, hv₀_lt (emb x), hg_mono hxy, ?_, ?_⟩
      · rw [hg_col x, hcol_xy]
      · rw [hg_col x, hg_col y]
    · push Not at hex
      let col' : ∀ x y : Fin N, x < y → Fin c := fun x y hxy ↦
        punchOutColor a (col (g x) (g y) (hg_mono hxy)) (hex x y hxy)
      obtain ⟨x, y, z, hxy, hyz, h1, h2⟩ := ih col'
      refine ⟨g x, g y, g z, hg_mono hxy, hg_mono hyz, ?_, ?_⟩
      · exact punchOutColor_injective a _ _ _ _ h1
      · exact punchOutColor_injective a _ _ _ _ h2

/-- No Manhattan odd-distance set in `ℝⁿ` admits an injective map from
`Fin (ramseyThree (2 ^ n))`. -/
private lemma not_exists_inj_ramseyThree_of_isOddDistanceSet {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP : Set.IsOddDistanceSet P)
    (p : Fin (ramseyThree (2 ^ n)) → PiLp 1 fun _ : Fin n ↦ ℝ) (hp_mem : ∀ i, p i ∈ P)
    (hp_inj : Function.Injective p) : False := by
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq (by simp)
  let col : ∀ i j : Fin (ramseyThree (2 ^ n)), i < j → Fin (2 ^ n) :=
    fun i j _ ↦ e (fun k ↦ decide (p i k ≤ p j k))
  obtain ⟨i, j, m, hij, hjm, hcol_ij_jm, _⟩ := exists_monochromatic_triangle (2 ^ n) col
  have hsign : (fun k : Fin n ↦ decide (p i k ≤ p j k)) =
      (fun k : Fin n ↦ decide (p j k ≤ p m k)) := e.injective hcol_ij_jm
  have hcoord : ∀ k : Fin n, |p i k - p j k| + |p j k - p m k| = |p i k - p m k| := fun k ↦ by
    have hk := congr_fun hsign k
    by_cases h1 : p i k ≤ p j k
    · have h2 : p j k ≤ p m k := by simpa [h1] using hk.symm
      rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2),
        abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
      ring
    · have h2 : ¬ p j k ≤ p m k := by simpa [h1] using hk.symm
      push Not at h1 h2
      rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr h2),
        abs_of_pos (sub_pos.mpr (h2.trans h1))]
      ring
  have hdist_add : dist (p i) (p j) + dist (p j) (p m) = dist (p i) (p m) := by
    rw [PiLp.manhattan_dist_eq_sum, PiLp.manhattan_dist_eq_sum, PiLp.manhattan_dist_eq_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hcoord k
  obtain ⟨k₁, hk₁, hd₁⟩ := hP (hp_mem i) (hp_mem j) (hp_inj.ne hij.ne)
  obtain ⟨k₂, hk₂, hd₂⟩ := hP (hp_mem j) (hp_mem m) (hp_inj.ne hjm.ne)
  obtain ⟨k₃, hk₃, hd₃⟩ := hP (hp_mem i) (hp_mem m) (hp_inj.ne (hij.trans hjm).ne)
  have hcast : ((k₁ + k₂ : ℤ) : ℝ) = (k₃ : ℝ) := by
    push_cast
    linarith
  have hint : k₁ + k₂ = k₃ := Int.cast_injective hcast
  rcases hk₁ with ⟨a, rfl⟩
  rcases hk₂ with ⟨b, rfl⟩
  rcases hk₃ with ⟨c, rfl⟩
  omega

namespace Set

/-- Every odd-distance set in Manhattan space `PiLp 1 (fun _ : Fin n ↦ ℝ)` is finite. -/
theorem IsOddDistanceSet.finite {n : ℕ} {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)}
    (hP : IsOddDistanceSet P) : P.Finite := by
  by_contra hinf
  let emb : ℕ ↪ P := Set.Infinite.natEmbedding P hinf
  exact not_exists_inj_ramseyThree_of_isOddDistanceSet hP (fun i ↦ (emb i.val).val)
    (fun i ↦ (emb i.val).property)
    (fun i j hij ↦ Fin.ext (emb.injective (Subtype.ext hij)))

/-- Explicit Ramsey upper bound on the cardinality of any Manhattan odd-distance set in `ℝⁿ`:
`P.ncard ≤ 4 * (2 ^ n)!`. -/
theorem IsOddDistanceSet.ncard_le_four_mul_factorial {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP : IsOddDistanceSet P) :
    P.ncard ≤ 4 * (2 ^ n).factorial := by
  classical
  have hfin : P.Finite := hP.finite
  by_contra! hgt
  have hle : ramseyThree (2 ^ n) ≤ hfin.toFinset.card := by
    rw [← _root_.Set.ncard_eq_toFinset_card P hfin]
    have hram := ramseyThree_add_one_le_four_mul_factorial (2 ^ n)
    omega
  let e : Fin hfin.toFinset.card ≃ hfin.toFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe hfin.toFinset)).symm
  let p : Fin (ramseyThree (2 ^ n)) → PiLp 1 fun _ : Fin n ↦ ℝ :=
    fun i ↦ (e (Fin.castLE hle i)).val
  have hp_mem : ∀ i, p i ∈ P := fun i ↦ hfin.mem_toFinset.mp (e (Fin.castLE hle i)).property
  have hp_inj : Function.Injective p := fun i j hij ↦
    (Fin.castLE_injective hle) (e.injective (Subtype.ext hij))
  exact not_exists_inj_ramseyThree_of_isOddDistanceSet hP p hp_mem hp_inj

end Set

namespace PiLp

/-- The set of cardinalities `P.ncard` of Manhattan odd-distance sets `P ⊆ ℝⁿ` is bounded above. -/
theorem bddAbove_ncard_isOddDistanceSet (n : ℕ) :
    BddAbove (Set.ncard '' {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ) | Set.IsOddDistanceSet P}) := by
  refine ⟨4 * (2 ^ n).factorial, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact hP.ncard_le_four_mul_factorial

/-- The maximum size $e_p(n) \in \mathbb{N}_\infty$ of an equilateral set in
$(\mathbb{R}^n, \|\cdot\|_p)$ for $1 \le p \le \infty$. -/
noncomputable def equilateralNumber (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : ℕ∞ :=
  sSup (Set.encard '' {P : Set (PiLp p fun _ : Fin n ↦ ℝ) | Set.IsEquilateral P})

/-- Definitional equality for `PiLp.equilateralNumber`. -/
theorem equilateralNumber_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    equilateralNumber p n =
      sSup (Set.encard '' {P : Set (PiLp p fun _ : Fin n ↦ ℝ) | Set.IsEquilateral P}) := by
  rw [equilateralNumber]

/-- The maximum size $\mathrm{odd}_p(n) \in \mathbb{N}_\infty$ of an odd-distance set in
$(\mathbb{R}^n, \|\cdot\|_p)$ for $1 \le p \le \infty$. -/
noncomputable def oddDistanceNumber (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : ℕ∞ :=
  sSup (Set.encard '' {P : Set (PiLp p fun _ : Fin n ↦ ℝ) | Set.IsOddDistanceSet P})

/-- Definitional equality for `PiLp.oddDistanceNumber`. -/
theorem oddDistanceNumber_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    oddDistanceNumber p n =
      sSup (Set.encard '' {P : Set (PiLp p fun _ : Fin n ↦ ℝ) | Set.IsOddDistanceSet P}) := by
  rw [oddDistanceNumber]

/-- The maximum size $\mathrm{odd}_1(n) \in \mathbb{N}$ of an odd-distance set in Manhattan space
$(\mathbb{R}^n, \|\cdot\|_1)$. -/
noncomputable def manhattanOddDistanceNumber (n : ℕ) : ℕ :=
  sSup (Set.ncard '' {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ) | Set.IsOddDistanceSet P})

/-- Definitional equality for `PiLp.manhattanOddDistanceNumber`. -/
theorem manhattanOddDistanceNumber_def (n : ℕ) :
    manhattanOddDistanceNumber n =
      sSup (Set.ncard '' {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ) | Set.IsOddDistanceSet P}) := by
  rw [manhattanOddDistanceNumber]

/-- Every equilateral set `P` in `PiLp p (fun _ : Fin n ↦ ℝ)` has `P.encard` bounded by
`PiLp.equilateralNumber p n`. -/
theorem encard_le_equilateralNumber {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    {P : Set (PiLp p fun _ : Fin n ↦ ℝ)} (hP : Set.IsEquilateral P) :
    P.encard ≤ equilateralNumber p n :=
  le_sSup ⟨P, hP, rfl⟩

/-- Upper-bound characterization of `PiLp.equilateralNumber p n`. -/
theorem equilateralNumber_le_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} {k : ℕ∞} :
    equilateralNumber p n ≤ k ↔
      ∀ P : Set (PiLp p fun _ : Fin n ↦ ℝ), Set.IsEquilateral P → P.encard ≤ k := by
  rw [equilateralNumber_def, sSup_le_iff]
  simp

/-- Every odd-distance set `P` in `PiLp p (fun _ : Fin n ↦ ℝ)` has `P.encard` bounded by
`PiLp.oddDistanceNumber p n`. -/
theorem encard_le_oddDistanceNumber {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    {P : Set (PiLp p fun _ : Fin n ↦ ℝ)} (hP : Set.IsOddDistanceSet P) :
    P.encard ≤ oddDistanceNumber p n :=
  le_sSup ⟨P, hP, rfl⟩

/-- Upper-bound characterization of `PiLp.oddDistanceNumber p n`. -/
theorem oddDistanceNumber_le_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} {k : ℕ∞} :
    oddDistanceNumber p n ≤ k ↔
      ∀ P : Set (PiLp p fun _ : Fin n ↦ ℝ), Set.IsOddDistanceSet P → P.encard ≤ k := by
  rw [oddDistanceNumber_def, sSup_le_iff]
  simp

/-- Every Manhattan odd-distance set `P` in `ℝⁿ` has `P.ncard` bounded by
`PiLp.manhattanOddDistanceNumber n`. -/
theorem ncard_le_manhattanOddDistanceNumber {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP : Set.IsOddDistanceSet P) :
    P.ncard ≤ manhattanOddDistanceNumber n :=
  le_csSup (bddAbove_ncard_isOddDistanceSet n) ⟨P, hP, rfl⟩

/-- Upper-bound characterization of `PiLp.manhattanOddDistanceNumber n`. -/
theorem manhattanOddDistanceNumber_le_iff {n k : ℕ} :
    manhattanOddDistanceNumber n ≤ k ↔
      ∀ P : Set (PiLp 1 fun _ : Fin n ↦ ℝ), Set.IsOddDistanceSet P → P.ncard ≤ k := by
  have hne :
      (Set.ncard '' {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ) | Set.IsOddDistanceSet P}).Nonempty :=
    ⟨({0} : Set _).ncard, {0}, Set.isOddDistanceSet_singleton 0, rfl⟩
  rw [manhattanOddDistanceNumber_def, csSup_le_iff (bddAbove_ncard_isOddDistanceSet n) hne]
  simp

/-- There exists an odd-distance set in Manhattan space `ℝⁿ` attaining the maximum cardinality
`PiLp.manhattanOddDistanceNumber n`. -/
theorem exists_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber (n : ℕ) :
    ∃ P : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
      Set.IsOddDistanceSet P ∧ P.ncard = manhattanOddDistanceNumber n := by
  have hne :
      (Set.ncard '' {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ) | Set.IsOddDistanceSet P}).Nonempty :=
    ⟨({0} : Set _).ncard, {0}, Set.isOddDistanceSet_singleton 0, rfl⟩
  obtain ⟨P, hP, hcard⟩ := Nat.sSup_mem hne (bddAbove_ncard_isOddDistanceSet n)
  exact ⟨P, hP, hcard⟩

/-- The natural-number Manhattan odd-distance number casts in `ℕ∞` to `PiLp.oddDistanceNumber 1 n`.
-/
theorem coe_manhattanOddDistanceNumber (n : ℕ) :
    (manhattanOddDistanceNumber n : ℕ∞) = oddDistanceNumber 1 n := by
  apply le_antisymm
  · obtain ⟨P, hP, hcard⟩ := exists_isOddDistanceSet_ncard_eq_manhattanOddDistanceNumber n
    rw [← hcard, hP.finite.cast_ncard_eq]
    exact encard_le_oddDistanceNumber hP
  · rw [oddDistanceNumber_le_iff]
    intro P hP
    rw [← hP.finite.cast_ncard_eq]
    exact Nat.cast_le.mpr (ncard_le_manhattanOddDistanceNumber hP)

/-- In dimension `0`, the equilateral number `e_p(0)` equals `1`. -/
@[simp]
theorem equilateralNumber_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : equilateralNumber p 0 = 1 := by
  apply le_antisymm
  · rw [equilateralNumber_le_iff]
    intro P _
    exact Set.encard_le_one_iff_subsingleton.mpr Set.subsingleton_of_subsingleton
  · simpa using
      encard_le_equilateralNumber (Set.isEquilateral_singleton (0 : PiLp p fun _ : Fin 0 ↦ ℝ))

/-- In dimension `0`, the odd-distance number `odd_p(0)` equals `1`. -/
@[simp]
theorem oddDistanceNumber_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : oddDistanceNumber p 0 = 1 := by
  apply le_antisymm
  · rw [oddDistanceNumber_le_iff]
    intro P _
    exact Set.encard_le_one_iff_subsingleton.mpr Set.subsingleton_of_subsingleton
  · simpa using
      encard_le_oddDistanceNumber (Set.isOddDistanceSet_singleton (0 : PiLp p fun _ : Fin 0 ↦ ℝ))

/-- In dimension `0`, the Manhattan odd-distance number `odd_1(0)` equals `1`. -/
@[simp]
theorem manhattanOddDistanceNumber_zero : manhattanOddDistanceNumber 0 = 1 := by
  have h : (manhattanOddDistanceNumber 0 : ℕ∞) = (1 : ℕ) := by
    rw [coe_manhattanOddDistanceNumber, oddDistanceNumber_zero, Nat.cast_one]
  exact Nat.cast_injective h

/-- For every $1 \le p \le \infty$ and $n \in \mathbb{N}$, rescaling any equilateral set to unit
pairwise distance yields $e_p(n) \le \mathrm{odd}_p(n)$. -/
theorem equilateralNumber_le_oddDistanceNumber (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    equilateralNumber p n ≤ oddDistanceNumber p n := by
  rw [equilateralNumber_le_iff]
  intro P hP
  obtain ⟨c, _, _, hodd, hencard, _⟩ := hP.exists_smul_isOddDistanceSet
  rw [← hencard]
  exact encard_le_oddDistanceNumber hodd

end PiLp

end Papers.arxiv_2410_18281

end
