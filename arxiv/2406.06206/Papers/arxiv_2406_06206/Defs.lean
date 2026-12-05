module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, "A Lower Bound for the
   Number of Pinned Angles Determined by a Cartesian Product Set", arXiv:2406.06206,
   https://arxiv.org/abs/2406.06206, DOI: https://doi.org/10.1007/s00493-025-00135-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Euclidean Pinned Angle Sets and Planar Cartesian Products

Foundational definitions and geometric-combinatorial characterizations for distinct and pinned
angles determined by finite point sets and planar Cartesian products $B \times B \subset
\mathbb{R}^2$, formalized under standard Lean axioms for Oliver Roche-Newton, *"A Lower Bound for
the Number of Pinned Angles Determined by a Cartesian Product Set"*, `arXiv:2406.06206v1`
(`main.tex`):

1. **Pinned and unpinned Euclidean angle sets** (`pinnedAngleSet`, `angleSet`) over any Euclidean
   affine space, defined over pairwise distinct triples to guard against degenerate totalized angle
   values, with monotonicity, range bounds in $[0, \pi]$, nonemptiness on non-collinear point sets,
   and the exact collinearity characterization $\mathcal{A}(S) \subseteq \{0, \pi\}$.
2. **Planar pairs, Cartesian product point sets, and order-separated splitting** (`euclideanPair`,
   `euclideanProd`, `exists_disjoint_subsets_card_eq_div_two_lt`) in `EuclideanSpace ℝ (Fin 2)`,
   together with the collinear subset upper bound $|T| \le \max(|A|, |B|)$ for $T \subseteq A \times
   B$, non-collinearity of $B \times B$ for $|B| \ge 2$, and the order-separated equal-halves
   decomposition of any finite $B \subset \mathbb{R}$.

## Main declarations

- **Pinned and unpinned angle sets**: `pinnedAngleSet`, `pinnedAngleSet_def`, `angleSet`,
  `angleSet_def`, `mem_pinnedAngleSet_iff`, `mem_angleSet_iff_exists_pinnedAngleSet`,
  `mem_angleSet_iff`, `angle_mem_pinnedAngleSet`, `angle_mem_angleSet`, `pinnedAngleSet_empty`,
  `pinnedAngleSet_singleton`, `pinnedAngleSet_pair_left`, `pinnedAngleSet_pair_right`,
  `angleSet_empty`, `angleSet_singleton`, `angleSet_pair`, `angleSet_eq_empty_of_card_le_two`,
  `pinnedAngleSet_mono`, `angleSet_mono`, `pinnedAngleSet_subset_angleSet`,
  `card_pinnedAngleSet_le_card_angleSet`, `mem_Icc_of_mem_pinnedAngleSet`,
  `mem_Icc_of_mem_angleSet`, `pinnedAngleSet_subset_zero_pi_of_collinear`,
  `angleSet_subset_zero_pi_of_collinear`, `card_angleSet_le_two_of_collinear`,
  `collinear_coe_iff_angleSet_subset_zero_pi`, `pinnedAngleSet_nonempty_of_not_collinear`.
- **Planar Cartesian products and order-separated splitting**: `euclideanPair`,
  `euclideanPair_def`, `euclideanPair_apply_zero`, `euclideanPair_apply_one`, `euclideanPair_eta`,
  `euclideanPair_injective`, `euclideanPair_inj`, `euclideanPair_zero`, `euclideanPair_add`,
  `euclideanPair_sub`, `euclideanPair_vsub`, `euclideanPair_smul`, `inner_euclideanPair`,
  `norm_sq_euclideanPair`, `norm_euclideanPair`, `euclideanProd`, `euclideanProd_def`,
  `mem_euclideanProd_iff`, `euclideanPair_mem_euclideanProd`, `card_euclideanProd`,
  `euclideanProd_empty_left`, `euclideanProd_empty_right`, `euclideanProd_nonempty_iff`,
  `euclideanProd_mono`, `disjoint_euclideanProd_of_disjoint_left`,
  `disjoint_euclideanProd_of_disjoint_right`, `card_collinear_subset_euclideanProd_le`,
  `card_collinear_subset_euclideanProd_self_le`, `not_collinear_euclideanProd_self_of_two_le`,
  `exists_disjoint_subsets_card_eq_div_two_lt`.

## Source correspondence

Corresponds to `arXiv:2406.06206v1` (`main.tex`):
- Section 1 (`lines 58–66`, $\mathcal{A}(p, q, r)$, $\mathcal{A}(P)$, and non-collinear point
  sets): `pinnedAngleSet`, `angleSet`, `collinear_coe_iff_angleSet_subset_zero_pi`,
  `pinnedAngleSet_nonempty_of_not_collinear`.
- Section 1 (`lines 127–138`, planar Cartesian product $P = B \times B$): `euclideanPair`,
  `euclideanProd`, `card_collinear_subset_euclideanProd_le`,
  `card_collinear_subset_euclideanProd_self_le`, `not_collinear_euclideanProd_self_of_two_le`.
- Section 3 (`lines 341–347`, order-separated equal splitting $B_1, B_2 \subseteq B$ and disjoint
  product blocks $P = B_1 \times B_1$, $Q = B_2 \times B_2$):
  `exists_disjoint_subsets_card_eq_div_two_lt`, `disjoint_euclideanProd_of_disjoint_left`,
  `disjoint_euclideanProd_of_disjoint_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06206

open EuclideanGeometry Finset
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Pinned and Unpinned Euclidean Angle Sets -/

section AngleSet

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The finite set of unoriented angles `EuclideanGeometry.angle p q r` pinned at centre `q` and
determined by pairs of distinct points `p ≠ r` in `S` both distinct from `q`. -/
noncomputable def pinnedAngleSet (S : Finset P) (q : P) : Finset ℝ := by
  classical exact ((S.erase q).offDiag).image fun pr ↦ EuclideanGeometry.angle pr.1 q pr.2

/-- Definitional expansion of `pinnedAngleSet` as the image of unoriented angles over off-diagonal
pairs in `S.erase q`. -/
theorem pinnedAngleSet_def [DecidableEq P] (S : Finset P) (q : P) :
    pinnedAngleSet S q =
      ((S.erase q).offDiag).image fun pr ↦ EuclideanGeometry.angle pr.1 q pr.2 := by
  unfold pinnedAngleSet; ext θ; simp

/-- The finite set of unoriented angles determined by triples of pairwise distinct points in `S`. -/
noncomputable def angleSet (S : Finset P) : Finset ℝ := by
  classical exact S.biUnion (pinnedAngleSet S)

/-- Definitional expansion of `angleSet` as the union of `pinnedAngleSet S q` over all centres
`q ∈ S`. -/
theorem angleSet_def (S : Finset P) :
    angleSet S = S.biUnion (pinnedAngleSet S) := by
  unfold angleSet; ext θ; simp

/-- Membership in `pinnedAngleSet S q` witnesses two distinct points `p, r ∈ S` distinct from `q`
with `EuclideanGeometry.angle p q r = θ`. -/
@[simp, grind =]
theorem mem_pinnedAngleSet_iff {S : Finset P} {q : P} {θ : ℝ} :
    θ ∈ pinnedAngleSet S q ↔
      ∃ p ∈ S, ∃ r ∈ S, p ≠ q ∧ r ≠ q ∧ p ≠ r ∧ EuclideanGeometry.angle p q r = θ := by
  classical
  rw [pinnedAngleSet_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, r⟩, hpr, hθ⟩
    rw [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_erase] at hpr
    exact ⟨p, hpr.1.2, r, hpr.2.1.2, hpr.1.1, hpr.2.1.1, hpr.2.2, hθ⟩
  · rintro ⟨p, hp, r, hr, hpq, hrq, hpr, hθ⟩
    refine ⟨(p, r), ?_, hθ⟩
    rw [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_erase]
    exact ⟨⟨hpq, hp⟩, ⟨hrq, hr⟩, hpr⟩

/-- Membership in `angleSet S` is equivalent to membership in `pinnedAngleSet S q` for some centre
`q ∈ S`. -/
theorem mem_angleSet_iff_exists_pinnedAngleSet {S : Finset P} {θ : ℝ} :
    θ ∈ angleSet S ↔ ∃ q ∈ S, θ ∈ pinnedAngleSet S q := by
  rw [angleSet_def, Finset.mem_biUnion]

/-- Membership in `angleSet S` witnesses three pairwise distinct points `p, q, r ∈ S` with
`EuclideanGeometry.angle p q r = θ`. -/
@[simp, grind =]
theorem mem_angleSet_iff {S : Finset P} {θ : ℝ} :
    θ ∈ angleSet S ↔
      ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
        p ≠ q ∧ r ≠ q ∧ p ≠ r ∧ EuclideanGeometry.angle p q r = θ := by
  rw [mem_angleSet_iff_exists_pinnedAngleSet]
  constructor
  · rintro ⟨q, hq, hθ⟩
    rcases mem_pinnedAngleSet_iff.mp hθ with ⟨p, hp, r, hr, hpq, hrq, hpr, hEq⟩
    exact ⟨p, hp, q, hq, r, hr, hpq, hrq, hpr, hEq⟩
  · rintro ⟨p, hp, q, hq, r, hr, hpq, hrq, hpr, hEq⟩
    exact ⟨q, hq, mem_pinnedAngleSet_iff.mpr ⟨p, hp, r, hr, hpq, hrq, hpr, hEq⟩⟩

/-- Any two distinct points `p, r ∈ S` distinct from `q` contribute `EuclideanGeometry.angle p q r`
to `pinnedAngleSet S q`. -/
theorem angle_mem_pinnedAngleSet {S : Finset P} {p q r : P} (hp : p ∈ S) (hr : r ∈ S)
    (hpq : p ≠ q) (hrq : r ≠ q) (hpr : p ≠ r) :
    EuclideanGeometry.angle p q r ∈ pinnedAngleSet S q :=
  mem_pinnedAngleSet_iff.mpr ⟨p, hp, r, hr, hpq, hrq, hpr, rfl⟩

/-- Any three pairwise distinct points `p, q, r ∈ S` contribute `EuclideanGeometry.angle p q r` to
`angleSet S`. -/
theorem angle_mem_angleSet {S : Finset P} {p q r : P} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hpq : p ≠ q) (hrq : r ≠ q) (hpr : p ≠ r) :
    EuclideanGeometry.angle p q r ∈ angleSet S :=
  mem_angleSet_iff.mpr ⟨p, hp, q, hq, r, hr, hpq, hrq, hpr, rfl⟩

/-- The empty point set determines no pinned angles at any centre `q`. -/
@[simp, grind =]
theorem pinnedAngleSet_empty (q : P) : pinnedAngleSet (∅ : Finset P) q = ∅ := by
  ext θ; simp

/-- A singleton point set determines no pinned angles at any centre `q`. -/
@[simp, grind =]
theorem pinnedAngleSet_singleton (p q : P) : pinnedAngleSet ({p} : Finset P) q = ∅ := by
  ext θ
  simp only [mem_pinnedAngleSet_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨a, rfl, b, rfl, -, -, hab, -⟩
  exact hab rfl

/-- Pinning at the first point of a two-point set yields no non-degenerate triples. -/
@[simp, grind =]
theorem pinnedAngleSet_pair_left [DecidableEq P] (p q : P) :
    pinnedAngleSet ({p, q} : Finset P) p = ∅ := by
  ext θ
  simp only [mem_pinnedAngleSet_iff, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, iff_false]
  rintro ⟨a, ha, b, hb, hap, hbp, hab, -⟩
  rcases ha with rfl | rfl
  · exact hap rfl
  · rcases hb with rfl | rfl
    · exact hbp rfl
    · exact hab rfl

/-- Pinning at the second point of a two-point set yields no non-degenerate triples. -/
@[simp, grind =]
theorem pinnedAngleSet_pair_right [DecidableEq P] (p q : P) :
    pinnedAngleSet ({p, q} : Finset P) q = ∅ := by
  rw [Finset.pair_comm]; exact pinnedAngleSet_pair_left q p

/-- The empty point set determines no angles. -/
@[simp, grind =]
theorem angleSet_empty : angleSet (∅ : Finset P) = ∅ := by
  ext θ; simp

/-- A singleton point set determines no angles. -/
@[simp, grind =]
theorem angleSet_singleton (p : P) : angleSet ({p} : Finset P) = ∅ := by
  ext θ
  simp only [mem_angleSet_iff_exists_pinnedAngleSet, Finset.mem_singleton, pinnedAngleSet_singleton,
    Finset.notMem_empty, and_false, exists_false]

/-- A two-point set determines no angles among pairwise distinct triples. -/
@[simp, grind =]
theorem angleSet_pair [DecidableEq P] (p q : P) : angleSet ({p, q} : Finset P) = ∅ := by
  ext θ
  rw [mem_angleSet_iff_exists_pinnedAngleSet]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨x, hx_mem, hx⟩
  rcases hx_mem with rfl | rfl
  · exact Finset.notMem_empty θ (pinnedAngleSet_pair_left x q ▸ hx)
  · exact Finset.notMem_empty θ (pinnedAngleSet_pair_right p x ▸ hx)

/-- Any finite point set of cardinality at most `2` has empty `angleSet`. -/
theorem angleSet_eq_empty_of_card_le_two {S : Finset P} (hS : S.card ≤ 2) : angleSet S = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro θ hθ
  rcases mem_angleSet_iff.mp hθ with ⟨p, hp, q, hq, r, hr, hpq, hrq, hpr, -⟩
  have hsub : ({p, q, r} : Finset P) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({p, q, r} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hrq.symm]
    · simp [hpq, hpr]
  have hle := Finset.card_le_card hsub
  omega

/-- Monotonicity of `pinnedAngleSet` with respect to point-set inclusion. -/
theorem pinnedAngleSet_mono {S₁ S₂ : Finset P} (hS : S₁ ⊆ S₂) (q : P) :
    pinnedAngleSet S₁ q ⊆ pinnedAngleSet S₂ q := by
  intro θ hθ
  rcases mem_pinnedAngleSet_iff.mp hθ with ⟨p, hp, r, hr, hpq, hrq, hpr, hEq⟩
  exact mem_pinnedAngleSet_iff.mpr ⟨p, hS hp, r, hS hr, hpq, hrq, hpr, hEq⟩

/-- Monotonicity of `angleSet` with respect to point-set inclusion. -/
theorem angleSet_mono {S₁ S₂ : Finset P} (hS : S₁ ⊆ S₂) : angleSet S₁ ⊆ angleSet S₂ := by
  intro θ hθ
  rcases mem_angleSet_iff.mp hθ with ⟨p, hp, q, hq, r, hr, hpq, hrq, hpr, hEq⟩
  exact mem_angleSet_iff.mpr ⟨p, hS hp, q, hS hq, r, hS hr, hpq, hrq, hpr, hEq⟩

/-- For any centre `q ∈ S`, the angles pinned at `q` form a subset of `angleSet S`. -/
theorem pinnedAngleSet_subset_angleSet {S : Finset P} {q : P} (hq : q ∈ S) :
    pinnedAngleSet S q ⊆ angleSet S :=
  fun _ hθ ↦ mem_angleSet_iff_exists_pinnedAngleSet.mpr ⟨q, hq, hθ⟩

/-- For any centre `q ∈ S`, the number of angles pinned at `q` is at most `(angleSet S).card`. -/
theorem card_pinnedAngleSet_le_card_angleSet {S : Finset P} {q : P} (hq : q ∈ S) :
    (pinnedAngleSet S q).card ≤ (angleSet S).card :=
  Finset.card_le_card (pinnedAngleSet_subset_angleSet hq)

/-- Every angle in `pinnedAngleSet S q` lies in `[0, π]`. -/
theorem mem_Icc_of_mem_pinnedAngleSet {S : Finset P} {q : P} {θ : ℝ}
    (hθ : θ ∈ pinnedAngleSet S q) : θ ∈ Set.Icc 0 Real.pi := by
  rcases mem_pinnedAngleSet_iff.mp hθ with ⟨p, -, r, -, -, -, -, rfl⟩
  exact ⟨angle_nonneg p q r, angle_le_pi p q r⟩

/-- Every angle in `angleSet S` lies in `[0, π]`. -/
theorem mem_Icc_of_mem_angleSet {S : Finset P} {θ : ℝ} (hθ : θ ∈ angleSet S) :
    θ ∈ Set.Icc 0 Real.pi := by
  rcases mem_angleSet_iff_exists_pinnedAngleSet.mp hθ with ⟨_, _, hpin⟩
  exact mem_Icc_of_mem_pinnedAngleSet hpin

/-- If `S` is collinear and `q ∈ S`, then every angle in `pinnedAngleSet S q` is `0` or `π`. -/
theorem pinnedAngleSet_subset_zero_pi_of_collinear {S : Finset P}
    (hS : Collinear ℝ (S : Set P)) {q : P} (hq : q ∈ S) :
    (pinnedAngleSet S q : Set ℝ) ⊆ {0, Real.pi} := by
  intro θ hθ
  rcases mem_pinnedAngleSet_iff.mp hθ with ⟨p, hp, r, hr, hpq, hrq, -, rfl⟩
  have hcol : Collinear ℝ ({p, q, r} : Set P) := by
    refine hS.subset ?_
    intro x hx
    rcases hx with rfl | rfl | rfl <;> simpa using ‹_›
  rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mp hcol with
    h | h | h0 | hpi
  · exact False.elim (hpq h)
  · exact False.elim (hrq h)
  · exact Set.mem_insert_iff.mpr (Or.inl h0)
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr hpi))

/-- If `S` is collinear, every angle determined by pairwise distinct triples in `S` belongs to
`{0, π}`. -/
theorem angleSet_subset_zero_pi_of_collinear {S : Finset P}
    (hS : Collinear ℝ (S : Set P)) :
    (angleSet S : Set ℝ) ⊆ {0, Real.pi} := by
  intro θ hθ
  rcases mem_angleSet_iff_exists_pinnedAngleSet.mp hθ with ⟨q, hq, hpin⟩
  exact pinnedAngleSet_subset_zero_pi_of_collinear hS hq hpin

/-- A collinear finite point set determines at most two distinct angles (`0` and `π`). -/
theorem card_angleSet_le_two_of_collinear {S : Finset P} (hS : Collinear ℝ (S : Set P)) :
    (angleSet S).card ≤ 2 := by
  have hsub : angleSet S ⊆ ({0, Real.pi} : Finset ℝ) := by
    intro θ hθ
    have hm := angleSet_subset_zero_pi_of_collinear hS hθ
    simpa using hm
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 {Real.pi})

/-- A finite point set `S` in a Euclidean affine space is collinear if and only if every angle in
`angleSet S` is `0` or `π`. -/
theorem collinear_coe_iff_angleSet_subset_zero_pi {S : Finset P} :
    Collinear ℝ (S : Set P) ↔ (angleSet S : Set ℝ) ⊆ {0, Real.pi} := by
  refine ⟨angleSet_subset_zero_pi_of_collinear, fun hsub ↦ ?_⟩
  rcases le_or_gt S.card 1 with hcard | hcard
  · rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · simpa using collinear_empty ℝ P
    · have hsub_single : (S : Set P) ⊆ {p₀} := fun x hx ↦
        Set.mem_singleton_iff.mpr (Finset.card_le_one.mp hcard x hx p₀ hp₀)
      exact (collinear_singleton ℝ p₀).subset hsub_single
  · rcases Finset.one_lt_card.mp hcard with ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩
    have hmem_line : (S : Set P) ⊆ (line[ℝ, p₁, p₂] : Set P) := by
      intro p hp
      have hp' : p ∈ S := hp
      by_cases h₁ : p = p₁
      · subst h₁; exact left_mem_affineSpan_pair ℝ p p₂
      by_cases h₂ : p = p₂
      · subst h₂; exact right_mem_affineSpan_pair ℝ p₁ p
      have hang : EuclideanGeometry.angle p₁ p p₂ ∈ ({0, Real.pi} : Set ℝ) :=
        hsub (angle_mem_angleSet hp₁ hp' hp₂ (Ne.symm h₁) (Ne.symm h₂) hp₁₂)
      have hcol3 : Collinear ℝ ({p₁, p, p₂} : Set P) := by
        rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
        rcases hang with h0 | hpi
        · exact Or.inr (Or.inr (Or.inl h0))
        · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mp hpi)))
      exact hcol3.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hp₁₂
    have hspan_le : affineSpan ℝ (S : Set P) ≤ line[ℝ, p₁, p₂] :=
      affineSpan_le.mpr hmem_line
    have hdir_le : vectorSpan ℝ (S : Set P) ≤ vectorSpan ℝ ({p₁, p₂} : Set P) := by
      simpa only [direction_affineSpan] using AffineSubspace.direction_le hspan_le
    exact (Submodule.rank_mono hdir_le).trans (collinear_pair ℝ p₁ p₂)

/-- For any finite non-collinear point set `S` in a Euclidean affine space and any centre `q : P`,
the pinned angle set `pinnedAngleSet S q` is nonempty. -/
theorem pinnedAngleSet_nonempty_of_not_collinear {S : Finset P}
    (hS : ¬ Collinear ℝ (S : Set P)) (q : P) :
    (pinnedAngleSet S q).Nonempty := by
  have hp₁_ex : ∃ p₁ ∈ S, p₁ ≠ q := by
    by_contra hall
    push Not at hall
    exact hS ((collinear_singleton ℝ q).subset fun x hx ↦
      Set.mem_singleton_iff.mpr (hall x hx))
  obtain ⟨p₁, hp₁, hp₁q⟩ := hp₁_ex
  have hp₂_ex : ∃ p₂ ∈ S, p₂ ∉ line[ℝ, q, p₁] := by
    by_contra hall
    push Not at hall
    have hspan : affineSpan ℝ (S : Set P) ≤ line[ℝ, q, p₁] := affineSpan_le.mpr hall
    have hdir : vectorSpan ℝ (S : Set P) ≤ vectorSpan ℝ ({q, p₁} : Set P) := by
      simpa only [direction_affineSpan] using AffineSubspace.direction_le hspan
    exact hS ((Submodule.rank_mono hdir).trans (collinear_pair ℝ q p₁))
  obtain ⟨p₂, hp₂, hp₂_not_line⟩ := hp₂_ex
  have hp₂q : p₂ ≠ q := fun hEq ↦ hp₂_not_line (hEq ▸ left_mem_affineSpan_pair ℝ q p₁)
  have hp₁p₂ : p₁ ≠ p₂ := fun hEq ↦ hp₂_not_line (hEq ▸ right_mem_affineSpan_pair ℝ q p₁)
  exact ⟨EuclideanGeometry.angle p₁ q p₂, angle_mem_pinnedAngleSet hp₁ hp₂ hp₁q hp₂q hp₁p₂⟩

end AngleSet

/-! ### 2. Planar Pairs, Cartesian Products, and Order-Separated Splitting -/

/-- Coordinate constructor `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def euclideanPair (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- Definitional expansion of `euclideanPair`. -/
theorem euclideanPair_def (x y : ℝ) : euclideanPair x y = !₂[x, y] := by rfl

/-- First coordinate of `euclideanPair x y`. -/
@[simp, grind =]
theorem euclideanPair_apply_zero (x y : ℝ) : euclideanPair x y 0 = x := by rfl

/-- Second coordinate of `euclideanPair x y`. -/
@[simp, grind =]
theorem euclideanPair_apply_one (x y : ℝ) : euclideanPair x y 1 = y := by rfl

/-- Every point `p` in `EuclideanSpace ℝ (Fin 2)` equals `euclideanPair (p 0) (p 1)`. -/
theorem euclideanPair_eta (p : EuclideanSpace ℝ (Fin 2)) : euclideanPair (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

/-- `euclideanPair` is injective in both coordinates. -/
theorem euclideanPair_injective : Function.Injective2 euclideanPair := by
  intro x₁ y₁ x₂ y₂ h
  exact ⟨by simpa using congrArg (fun p ↦ p 0) h, by simpa using congrArg (fun p ↦ p 1) h⟩

/-- Two planar pairs `euclideanPair x₁ y₁` and `euclideanPair x₂ y₂` are equal if and only if both
coordinates agree. -/
@[simp, grind =]
theorem euclideanPair_inj {x₁ y₁ x₂ y₂ : ℝ} :
    euclideanPair x₁ y₁ = euclideanPair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  euclideanPair_injective.eq_iff

/-- `euclideanPair 0 0` is the origin in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem euclideanPair_zero : euclideanPair 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise addition for `euclideanPair`. -/
theorem euclideanPair_add (x₁ y₁ x₂ y₂ : ℝ) :
    euclideanPair x₁ y₁ + euclideanPair x₂ y₂ = euclideanPair (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise subtraction for `euclideanPair`. -/
theorem euclideanPair_sub (x₁ y₁ x₂ y₂ : ℝ) :
    euclideanPair x₁ y₁ - euclideanPair x₂ y₂ = euclideanPair (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise affine vector subtraction for `euclideanPair`. -/
theorem euclideanPair_vsub (x₁ y₁ x₂ y₂ : ℝ) :
    euclideanPair x₁ y₁ -ᵥ euclideanPair x₂ y₂ = euclideanPair (x₁ - x₂) (y₁ - y₂) :=
  euclideanPair_sub x₁ y₁ x₂ y₂

/-- Coordinatewise scalar multiplication for `euclideanPair`. -/
theorem euclideanPair_smul (c x y : ℝ) :
    c • euclideanPair x y = euclideanPair (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl

/-- Euclidean inner product of two planar pairs `euclideanPair x₁ y₁` and `euclideanPair x₂ y₂`. -/
theorem inner_euclideanPair (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪euclideanPair x₁ y₁, euclideanPair x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Squared Euclidean norm of `euclideanPair x y`. -/
theorem norm_sq_euclideanPair (x y : ℝ) :
    ‖euclideanPair x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanPair]; ring

/-- Euclidean norm of `euclideanPair x y`. -/
theorem norm_euclideanPair (x y : ℝ) :
    ‖euclideanPair x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euclideanPair]

/-- The planar Cartesian product point set `A × B ⊆ EuclideanSpace ℝ (Fin 2)` constructed
computably via `Finset.map` without requiring `DecidableEq`. -/
def euclideanProd (A B : Finset ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (A ×ˢ B).map
    ⟨fun ab ↦ euclideanPair ab.1 ab.2,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Prod.ext (euclideanPair_injective h).1 (euclideanPair_injective h).2⟩

/-- Definitional expansion of `euclideanProd`. -/
theorem euclideanProd_def (A B : Finset ℝ) :
    euclideanProd A B =
      (A ×ˢ B).map
        ⟨fun ab ↦ euclideanPair ab.1 ab.2,
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦
            Prod.ext (euclideanPair_injective h).1 (euclideanPair_injective h).2⟩ := by
  rfl

/-- A planar point `p` belongs to `euclideanProd A B` if and only if its coordinates belong to `A`
and `B` respectively. -/
theorem mem_euclideanProd_iff {A B : Finset ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ euclideanProd A B ↔ p 0 ∈ A ∧ p 1 ∈ B := by
  rw [euclideanProd_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact Finset.mem_product.mp hab
  · rintro ⟨hp0, hp1⟩
    exact ⟨(p 0, p 1), Finset.mem_product.mpr ⟨hp0, hp1⟩, euclideanPair_eta p⟩

/-- `euclideanPair a b` belongs to `euclideanProd A B` if and only if `a ∈ A` and `b ∈ B`. -/
@[simp, grind =]
theorem euclideanPair_mem_euclideanProd {A B : Finset ℝ} {a b : ℝ} :
    euclideanPair a b ∈ euclideanProd A B ↔ a ∈ A ∧ b ∈ B := by
  rw [mem_euclideanProd_iff, euclideanPair_apply_zero, euclideanPair_apply_one]

/-- Cardinality of the planar Cartesian product `euclideanProd A B`. -/
@[simp, grind =]
theorem card_euclideanProd (A B : Finset ℝ) :
    (euclideanProd A B).card = A.card * B.card := by
  rw [euclideanProd_def, Finset.card_map, Finset.card_product]

/-- Left empty-factor law for `euclideanProd`. -/
@[simp, grind =]
theorem euclideanProd_empty_left (B : Finset ℝ) : euclideanProd ∅ B = ∅ := by
  simp [euclideanProd_def]

/-- Right empty-factor law for `euclideanProd`. -/
@[simp, grind =]
theorem euclideanProd_empty_right (A : Finset ℝ) : euclideanProd A ∅ = ∅ := by
  simp [euclideanProd_def]

/-- `euclideanProd A B` is nonempty if and only if both `A` and `B` are nonempty. -/
@[simp, grind =]
theorem euclideanProd_nonempty_iff {A B : Finset ℝ} :
    (euclideanProd A B).Nonempty ↔ A.Nonempty ∧ B.Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨⟨p 0, (mem_euclideanProd_iff.mp hp).1⟩, ⟨p 1, (mem_euclideanProd_iff.mp hp).2⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨euclideanPair a b, euclideanPair_mem_euclideanProd.mpr ⟨ha, hb⟩⟩

/-- Monotonicity of `euclideanProd` in both factors. -/
theorem euclideanProd_mono {A₁ A₂ B₁ B₂ : Finset ℝ} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    euclideanProd A₁ B₁ ⊆ euclideanProd A₂ B₂ := by
  intro p hp
  rw [mem_euclideanProd_iff] at hp ⊢
  exact ⟨hA hp.1, hB hp.2⟩

/-- Disjoint first factors produce disjoint planar Cartesian products. -/
theorem disjoint_euclideanProd_of_disjoint_left {A₁ A₂ B₁ B₂ : Finset ℝ}
    (hA : Disjoint A₁ A₂) :
    Disjoint (euclideanProd A₁ B₁) (euclideanProd A₂ B₂) := by
  rw [Finset.disjoint_left] at hA ⊢
  intro p hp₁ hp₂
  exact hA (mem_euclideanProd_iff.mp hp₁).1 (mem_euclideanProd_iff.mp hp₂).1

/-- Disjoint second factors produce disjoint planar Cartesian products. -/
theorem disjoint_euclideanProd_of_disjoint_right {A₁ A₂ B₁ B₂ : Finset ℝ}
    (hB : Disjoint B₁ B₂) :
    Disjoint (euclideanProd A₁ B₁) (euclideanProd A₂ B₂) := by
  rw [Finset.disjoint_left] at hB ⊢
  intro p hp₁ hp₂
  exact hB (mem_euclideanProd_iff.mp hp₁).2 (mem_euclideanProd_iff.mp hp₂).2

/-- Any collinear subset `T` of a planar Cartesian product `euclideanProd A B` has cardinality at
most `max A.card B.card`. -/
theorem card_collinear_subset_euclideanProd_le {A B : Finset ℝ}
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T ⊆ euclideanProd A B)
    (hcol : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) :
    T.card ≤ max A.card B.card := by
  rcases le_or_gt T.card 1 with hle | hgt
  · rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · have hpA : p 0 ∈ A := (mem_euclideanProd_iff.mp (hT hp)).1
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨p 0, hpA⟩
      exact hle.trans (hApos.trans (le_max_left _ _))
  · rcases Finset.one_lt_card.mp hgt with ⟨p, hp, q, hq, hpq⟩
    rcases (collinear_iff_of_mem (Finset.mem_coe.mpr hp)).mp hcol with ⟨v, hv⟩
    rcases hv q (Finset.mem_coe.mpr hq) with ⟨rq, hrq⟩
    have hcoord_ne : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
      by_contra hnot
      push Not at hnot
      exact hpq (by rw [← euclideanPair_eta p, ← euclideanPair_eta q, hnot.1, hnot.2])
    rcases hcoord_ne with h0 | h1
    · have hv0 : v 0 ≠ 0 := by
        intro hv0_eq
        apply h0
        rw [hrq]
        change p 0 = rq * v 0 + p 0
        rw [hv0_eq, mul_zero, zero_add]
      have hinj : Set.InjOn (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0) (T : Set _) := by
        intro t₁ ht₁ t₂ ht₂ heq
        rcases hv t₁ ht₁ with ⟨r₁, rfl⟩
        rcases hv t₂ ht₂ with ⟨r₂, rfl⟩
        have hlin : r₁ * v 0 + p 0 = r₂ * v 0 + p 0 := heq
        have hr_eq : r₁ = r₂ := mul_right_cancel₀ hv0 (by linarith)
        rw [hr_eq]
      exact (Finset.card_le_card_of_injOn _
        (fun t ht ↦ (mem_euclideanProd_iff.mp (hT ht)).1) hinj).trans (le_max_left _ _)
    · have hv1 : v 1 ≠ 0 := by
        intro hv1_eq
        apply h1
        rw [hrq]
        change p 1 = rq * v 1 + p 1
        rw [hv1_eq, mul_zero, zero_add]
      have hinj : Set.InjOn (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1) (T : Set _) := by
        intro t₁ ht₁ t₂ ht₂ heq
        rcases hv t₁ ht₁ with ⟨r₁, rfl⟩
        rcases hv t₂ ht₂ with ⟨r₂, rfl⟩
        have hlin : r₁ * v 1 + p 1 = r₂ * v 1 + p 1 := heq
        have hr_eq : r₁ = r₂ := mul_right_cancel₀ hv1 (by linarith)
        rw [hr_eq]
      exact (Finset.card_le_card_of_injOn _
        (fun t ht ↦ (mem_euclideanProd_iff.mp (hT ht)).2) hinj).trans (le_max_right _ _)

/-- Any collinear subset `T` of a diagonal planar Cartesian product `euclideanProd B B` has
cardinality at most `B.card`. -/
theorem card_collinear_subset_euclideanProd_self_le {B : Finset ℝ}
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T ⊆ euclideanProd B B)
    (hcol : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) :
    T.card ≤ B.card := by
  simpa using card_collinear_subset_euclideanProd_le hT hcol

/-- For every finite set `B ⊆ ℝ` with `2 ≤ B.card`, the planar Cartesian product
`euclideanProd B B` is not collinear. -/
theorem not_collinear_euclideanProd_self_of_two_le {B : Finset ℝ} (hB : 2 ≤ B.card) :
    ¬ Collinear ℝ (euclideanProd B B : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hle := card_collinear_subset_euclideanProd_self_le Finset.Subset.rfl hcol
  rw [card_euclideanProd] at hle
  nlinarith

/-- Every finite set `B ⊆ ℝ` contains disjoint subsets `B₁, B₂ ⊆ B` of cardinality `B.card / 2`
each such that every element of `B₁` is strictly less than every element of `B₂`. -/
theorem exists_disjoint_subsets_card_eq_div_two_lt (B : Finset ℝ) :
    ∃ B₁ B₂ : Finset ℝ, B₁ ⊆ B ∧ B₂ ⊆ B ∧ Disjoint B₁ B₂ ∧
      B₁.card = B.card / 2 ∧ B₂.card = B.card / 2 ∧
      ∀ x ∈ B₁, ∀ y ∈ B₂, x < y := by
  let m := B.card / 2
  let e := B.orderEmbOfFin rfl
  let emb₁ : Fin m ↪ ℝ :=
    ⟨fun k ↦ e ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (e.injective h))⟩
  let emb₂ : Fin m ↪ ℝ :=
    ⟨fun k ↦ e ⟨m + k.1, by omega⟩,
      fun a b h ↦ Fin.ext (by have := Fin.mk.inj (e.injective h); omega)⟩
  let B₁ : Finset ℝ := (Finset.univ : Finset (Fin m)).map emb₁
  let B₂ : Finset ℝ := (Finset.univ : Finset (Fin m)).map emb₂
  have hB₁ : B₁ ⊆ B := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨k, -, rfl⟩
    exact Finset.orderEmbOfFin_mem B rfl _
  have hB₂ : B₂ ⊆ B := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨k, -, rfl⟩
    exact Finset.orderEmbOfFin_mem B rfl _
  have hlt : ∀ x ∈ B₁, ∀ y ∈ B₂, x < y := by
    intro x hx y hy
    rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, -, rfl⟩
    exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hdisj : Disjoint B₁ B₂ :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ lt_irrefl x (hlt x hx₁ x hx₂)
  refine ⟨B₁, B₂, hB₁, hB₂, hdisj, ?_, ?_, hlt⟩
  · rw [Finset.card_map, Finset.card_fin]
  · rw [Finset.card_map, Finset.card_fin]

end Papers.arxiv_2406_06206
