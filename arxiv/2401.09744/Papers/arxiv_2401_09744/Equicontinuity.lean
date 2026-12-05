module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_09744.WeakMeanEquic

import PaperLib.Dynamics.Circle.ExpandingMap

/-!
# Weak Banach Mean Equicontinuity Characterizations (Section 6, Part II)

This module completes the formalization of Section 6 of Yang and Huang, *A note on weak Banach mean
equicontinuity* (`arXiv:2401.09744`, v1), proving Propositions 6.4, 6.5, and 6.6, Theorems 6.7, 6.8,
6.10, and 6.12 (including Claim 2), and Corollaries 6.11, 6.14, 6.15, and 6.16:

1. **Uniform genericity and $BF$-continuity (Propositions 6.4–6.6, Theorem 6.7)**:
   - `isClosed_zeroBFFiber`, `isUniquelyErgodic_restrict_zeroBFFiber`, and
     `isUniformlyGenericPt_of_isUpperBFContinuous` (Proposition 6.4): every point of a weak Banach
     mean equicontinuous system is uniformly generic.
   - `isUniformlyGenericPt_of_isBFContinuous` (Proposition 6.5): every point of a $BF$-continuous
     system is uniformly generic.
   - `isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isPointTransitive`,
     `isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isTopologicallyTransitive`
     (Proposition 6.6): on a transitive system, $\overline{BF}$-continuity holds if and only if
     $\overline{BF}(x, y) = 0$ for all $x, y \in X$.
   - `isUpperBFContinuous_iff_isBFContinuous` (Theorem 6.7): $\overline{BF}$-continuity is
     equivalent to $BF$-continuity.
2. **Equivalence with weak mean equicontinuity (Theorems 6.8 & 6.10, Corollary 6.11)**:
   - `isUpperBFContinuous_iff_isUpperFContinuous_of_isUniquelyErgodic` (Theorem 6.8).
   - `isUpperBFContinuous_iff_isUpperFContinuous_of_isPointTransitive`,
     `isUpperBFContinuous_iff_isUpperFContinuous_of_isTopologicallyTransitive` (Theorem 6.10).
   - `isUpperBFContinuous_iff_isUpperFContinuous_of_isMinimalSubset_univ` (Corollary 6.11).
3. **Continuity of uniform time averages (Claim 2, Theorem 6.12, Corollaries 6.14–6.16)**:
   - `exists_open_thickening_liminf_gap_of_upperBF_ge` (Claim 2).
   - `isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg`,
     `isUpperBFContinuous_iff_isUniformlyGenericPt_and_continuous_uniformTimeAvg` (Theorem 6.12).
   - `forall_hasContinuousUniformTimeAvg_iff_of_isUniquelyErgodic` (Corollary 6.14),
     `forall_hasContinuousUniformTimeAvg_iff_of_isPointTransitive` and
     `forall_hasContinuousUniformTimeAvg_iff_of_isTopologicallyTransitive` (Corollary 6.15), and
     `forall_hasContinuousUniformTimeAvg_iff_of_isMinimalSubset_univ` (Corollary 6.16).

## Main declarations

- `Papers.arxiv_2401_09744.isUniformlyGenericPt_of_isUpperBFContinuous` (Proposition 6.4).
- `Papers.arxiv_2401_09744.isUniformlyGenericPt_of_isBFContinuous` (Proposition 6.5).
- `Papers.arxiv_2401_09744.isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isPointTransitive`,
  `isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isTopologicallyTransitive` (Proposition 6.6).
- `Papers.arxiv_2401_09744.isUpperBFContinuous_iff_isBFContinuous` (Theorem 6.7).
- `Papers.arxiv_2401_09744.isUpperBFContinuous_iff_isUpperFContinuous_of_isUniquelyErgodic`
  (Theorem 6.8).
- `Papers.arxiv_2401_09744.isUpperBFContinuous_iff_isUpperFContinuous_of_isPointTransitive`,
  `isUpperBFContinuous_iff_isUpperFContinuous_of_isTopologicallyTransitive` (Theorem 6.10).
- `Papers.arxiv_2401_09744.isUpperBFContinuous_iff_isUpperFContinuous_of_isMinimalSubset_univ`
  (Corollary 6.11).
- `Papers.arxiv_2401_09744.exists_open_thickening_liminf_gap_of_upperBF_ge` (Claim 2),
  `Papers.arxiv_2401_09744.isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg`,
  `isUpperBFContinuous_iff_isUniformlyGenericPt_and_continuous_uniformTimeAvg` (Theorem 6.12).
- `Papers.arxiv_2401_09744.forall_hasContinuousUniformTimeAvg_iff_of_isUniquelyErgodic`
  (Corollary 6.14),
  `Papers.arxiv_2401_09744.forall_hasContinuousUniformTimeAvg_iff_of_isPointTransitive`,
  `Papers.arxiv_2401_09744.forall_hasContinuousUniformTimeAvg_iff_of_isTopologicallyTransitive`
  (Corollary 6.15),
  `Papers.arxiv_2401_09744.forall_hasContinuousUniformTimeAvg_iff_of_isMinimalSubset_univ`
  (Corollary 6.16).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 6:
- Proposition 6.4 (`main.tex:1095-1105`): `isUniformlyGenericPt_of_isUpperBFContinuous`.
- Proposition 6.5 (`main.tex:1109`): `isUniformlyGenericPt_of_isBFContinuous`.
- Proposition 6.6 (`main.tex:1113-1115`):
  `isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isPointTransitive`,
  `isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isTopologicallyTransitive`.
- Theorem 6.7 (`main.tex:1117-1119`): `isUpperBFContinuous_iff_isBFContinuous`.
- Theorem 6.8 (`main.tex:1123-1125`):
  `isUpperBFContinuous_iff_isUpperFContinuous_of_isUniquelyErgodic`.
- Theorem 6.10 (`main.tex:1129-1132`):
  `isUpperBFContinuous_iff_isUpperFContinuous_of_isPointTransitive`,
  `isUpperBFContinuous_iff_isUpperFContinuous_of_isTopologicallyTransitive`.
- Corollary 6.11 (`main.tex:1134-1136`):
  `isUpperBFContinuous_iff_isUpperFContinuous_of_isMinimalSubset_univ`.
- Theorem 6.12 and Claim 2 (`main.tex:1138-1250`):
  `exists_open_thickening_liminf_gap_of_upperBF_ge`,
  `isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg`,
  `isUpperBFContinuous_iff_isUniformlyGenericPt_and_continuous_uniformTimeAvg`.
- Corollaries 6.14, 6.15, 6.16 (`main.tex:1256-1260`):
  `forall_hasContinuousUniformTimeAvg_iff_of_isUniquelyErgodic`,
  `forall_hasContinuousUniformTimeAvg_iff_of_isPointTransitive`,
  `forall_hasContinuousUniformTimeAvg_iff_of_isTopologicallyTransitive`,
  `forall_hasContinuousUniformTimeAvg_iff_of_isMinimalSubset_univ`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2401_09744

/-! ### 1. Propositions 6.4, 6.5, 6.6 and Theorem 6.7 -/

section Propositions64To67

/-- Restricting `T` to a forward-invariant subset `Y ⊆ X` preserves `upperBF`. -/
lemma upperBF_restrict {X : Type*} [PseudoMetricSpace X] {T : X → X} {Y : Set X}
    (hY : MapsTo T Y Y) (u v : Y) :
    upperBF (hY.restrict T Y Y) u v = upperBF T u.1 v.1 := by
  simp only [upperBF_def, orbitMatchAvg_restrict]

/-- On a compact space, `y ∈ zeroBFFiber T x` holds if and only if `upperBF T x y = 0`. -/
lemma mem_zeroBFFiber_iff_upperBF_eq_zero {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {T : X → X} {x y : X} :
    y ∈ zeroBFFiber T x ↔ upperBF T x y = 0 := by
  rw [zeroBFFiber_def, mem_ofPred_eq, ← zeroUpperBFLocus_eq_zeroBFLocus, mem_zeroUpperBFLocus_iff]

/-- On a compact space, `bfDist T x x = 0`. -/
@[simp]
lemma bfDist_self {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (T : X → X) (x : X) :
    bfDist T x x = 0 := by
  rw [bfDist_def, upperBF_self]

/-- On a compact space, every point belongs to its own zero-$BF$ fiber: `x ∈ zeroBFFiber T x`. -/
lemma self_mem_zeroBFFiber {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (T : X → X) (x : X) : x ∈ zeroBFFiber T x :=
  mem_zeroBFFiber_iff_upperBF_eq_zero.mpr (upperBF_self T x)

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- If `(X, T)` is weak Banach mean equicontinuous (`IsUpperBFContinuous T`), then every fiber
`zeroBFFiber T x` ($N(BF, x)$) is closed in `X` (`main.tex:1097-1105`). -/
theorem isClosed_zeroBFFiber {T : X → X} (hbf : IsUpperBFContinuous T) (x : X) :
    IsClosed (zeroBFFiber T x) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  have hy_ne : upperBF T x y ≠ 0 := fun h0 ↦ hy (mem_zeroBFFiber_iff_upperBF_eq_zero.mpr h0)
  have hpos : 0 < upperBF T x y := lt_of_le_of_ne (upperBF_nonneg T x y) (Ne.symm hy_ne)
  obtain ⟨δ, hδ, hδ'⟩ :=
    (isUpperBFContinuousAt_iff T y).mp ((isUpperBFContinuous_iff T).mp hbf y) _ hpos
  refine ⟨δ, hδ, fun z hz hzY ↦ ?_⟩
  have hlt : upperBF T y z < upperBF T x y := hδ' z (by simpa [dist_comm] using hz)
  have htri := upperBF_triangle T x z y
  have hxz : upperBF T x z = 0 := mem_zeroBFFiber_iff_upperBF_eq_zero.mp hzY
  rw [hxz, zero_add, upperBF_comm T z y] at htri
  exact (lt_irrefl _ (htri.trans_lt hlt)).elim

/-- Under `Continuous T` and `IsUpperBFContinuous T`, the restricted subsystem on `zeroBFFiber T x`
($N(BF, x)$) is uniquely ergodic (`main.tex:1105`, via Theorem 5.4). -/
theorem isUniquelyErgodic_restrict_zeroBFFiber [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) (hbf : IsUpperBFContinuous T) (x : X) :
    IsUniquelyErgodic
      ((mapsTo_zeroBFFiber T x).restrict T (zeroBFFiber T x) (zeroBFFiber T x)) := by
  let Y : Set X := zeroBFFiber T x
  have hY_cl : IsClosed Y := isClosed_zeroBFFiber hbf x
  have hY_inv : MapsTo T Y Y := mapsTo_zeroBFFiber T x
  let TY : Y → Y := hY_inv.restrict T Y Y
  have hTY_cont : Continuous TY := hT.restrict hY_inv
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cl.isCompact
  have : Nonempty Y := ⟨⟨x, self_mem_zeroBFFiber T x⟩⟩
  rw [isUniquelyErgodic_iff_zeroUpperBFLocus_eq_univ hTY_cont, eq_univ_iff_forall]
  rintro ⟨u, v⟩
  rw [mem_zeroUpperBFLocus_iff]
  dsimp
  rw [upperBF_restrict]
  refine le_antisymm ?_ (upperBF_nonneg T u.1 v.1)
  have htri := upperBF_triangle T u.1 x v.1
  have hu : upperBF T x u.1 = 0 := mem_zeroBFFiber_iff_upperBF_eq_zero.mp u.2
  have hv : upperBF T x v.1 = 0 := mem_zeroBFFiber_iff_upperBF_eq_zero.mp v.2
  rw [upperBF_comm T u.1 x, hu, hv, add_zero] at htri
  exact htri

/-- **Proposition 6.4**: Let `(X, T)` be a weak Banach mean equicontinuous topological dynamical
system on a compact metric space. Then every point `x ∈ X` is a uniformly generic point. -/
theorem isUniformlyGenericPt_of_isUpperBFContinuous {T : X → X} (hT : Continuous T)
    (hbf : IsUpperBFContinuous T) (x : X) :
    IsUniformlyGenericPt T x := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let Y : Set X := zeroBFFiber T x
  have hY_cl : IsClosed Y := isClosed_zeroBFFiber hbf x
  have hY_inv : MapsTo T Y Y := mapsTo_zeroBFFiber T x
  let TY : Y → Y := hY_inv.restrict T Y Y
  have hTY_cont : Continuous TY := hT.restrict hY_inv
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY_cl.isCompact
  have hue : IsUniquelyErgodic TY := isUniquelyErgodic_restrict_zeroBFFiber hT hbf x
  let xY : Y := ⟨x, self_mem_zeroBFFiber T x⟩
  have hxg : IsUniformlyGenericPt TY xY :=
    isUniformlyGenericPt_of_isUniquelyErgodic hTY_cont hue xY
  rw [isUniformlyGenericPt_iff]
  intro f
  let fY : C(Y, ℝ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨c, hc⟩ := (isUniformlyGenericPt_iff TY xY).mp hxg fY
  exact ⟨c, hc.congr fun p ↦ banachTimeAvg_restrict hY_inv f p.1 p.2 xY⟩

/-- **Proposition 6.5**: Let `(X, T)` be a $BF$-continuous topological dynamical system on a compact
metric space. Then every point `x ∈ X` is a uniformly generic point. -/
theorem isUniformlyGenericPt_of_isBFContinuous {T : X → X} (hT : Continuous T)
    (hbf : IsBFContinuous T) (x : X) :
    IsUniformlyGenericPt T x :=
  isUniformlyGenericPt_of_isUpperBFContinuous hT hbf.isUpperBFContinuous x

/-- **Proposition 6.6 (point-transitive form)**: Let `(X, T)` be a point-transitive system on a
compact metric space. Then `(X, T)` is weak Banach mean equicontinuous if and only if
`upperBF T x y = 0` for all `x, y ∈ X`. -/
theorem isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isPointTransitive {T : X → X}
    (htrans : Dynamics.IsPointTransitive T) :
    IsUpperBFContinuous T ↔ ∀ x y : X, upperBF T x y = 0 := by
  constructor
  · intro hbf
    obtain ⟨u, hu⟩ := htrans
    have hu_zero : ∀ y : X, upperBF T u y = 0 := fun y ↦ by
      refine le_antisymm ?_ (upperBF_nonneg T u y)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨δ, hδ, hδ'⟩ :=
        (isUpperBFContinuousAt_iff T y).mp ((isUpperBFContinuous_iff T).mp hbf y) ε hε
      obtain ⟨z, hz_ball, hz_orb⟩ :=
        hu.inter_open_nonempty (Metric.ball y δ) Metric.isOpen_ball ⟨y, Metric.mem_ball_self hδ⟩
      obtain ⟨r, rfl⟩ := hz_orb
      have h1 : upperBF T y (T^[r] u) < ε := hδ' (T^[r] u) (by simpa [dist_comm] using hz_ball)
      have hiter : upperBF T (T^[r] u) y = upperBF T u y := by
        simpa using upperBF_iterate_iterate T u y r 0
      rw [upperBF_comm, hiter] at h1
      exact h1.le
    intro x y
    refine le_antisymm ?_ (upperBF_nonneg T x y)
    calc
      upperBF T x y ≤ upperBF T x u + upperBF T u y := upperBF_triangle T x u y
      _ = upperBF T u x + upperBF T u y := by rw [upperBF_comm T x u]
      _ = 0 + 0 := by rw [hu_zero x, hu_zero y]
      _ = 0 := add_zero 0
  · intro hzero
    rw [isUpperBFContinuous_iff]
    intro x
    rw [isUpperBFContinuousAt_iff]
    intro ε hε
    exact ⟨1, one_pos, fun y _ ↦ by rw [hzero x y]; exact hε⟩

/-- **Proposition 6.6 (topologically transitive form)**: Let `(X, T)` be a topologically transitive
topological dynamical system on a compact metric space. Then `(X, T)` is weak Banach mean
equicontinuous if and only if `upperBF T x y = 0` for all `x, y ∈ X`. -/
theorem isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isTopologicallyTransitive {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsTopologicallyTransitive T) :
    IsUpperBFContinuous T ↔ ∀ x y : X, upperBF T x y = 0 := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨fun _ x ↦ isEmptyElim x, fun _ ↦ (isUpperBFContinuous_iff T).mpr fun x ↦ isEmptyElim x⟩
  · exact isUpperBFContinuous_iff_forall_upperBF_eq_zero_of_isPointTransitive
      (htrans.isPointTransitive hT)

/-- **Theorem 6.7**: Let `(X, T)` be a topological dynamical system on a compact metric space. Then
`(X, T)` is $\overline{BF}$-continuous if and only if `(X, T)` is $BF$-continuous. -/
theorem isUpperBFContinuous_iff_isBFContinuous {T : X → X} (hT : Continuous T) :
    IsUpperBFContinuous T ↔ IsBFContinuous T := by
  refine ⟨fun h ↦ ?_, IsBFContinuous.isUpperBFContinuous⟩
  rw [isBFContinuous_iff]
  intro x
  rw [isBFContinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ :=
    (isUpperBFContinuousAt_iff T x).mp ((isUpperBFContinuous_iff T).mp h x) ε hε
  refine ⟨δ, hδ, fun y hy ↦ ⟨?_, by simpa [bfDist_def] using hδ' y hy⟩⟩
  exact hasBF_of_isUniformlyGenericPt (isUniformlyGenericPt_of_isUpperBFContinuous hT h x)
    (isUniformlyGenericPt_of_isUpperBFContinuous hT h y)

end Propositions64To67

/-! ### 2. Theorems 6.8, 6.10 and Corollary 6.11 -/

section EquivalenceWithWeakMean

/-- **Theorem 6.8**: Let `(X, T)` be a uniquely ergodic topological dynamical system on a compact
metric space. Then `(X, T)` is weak Banach mean equicontinuous (`IsUpperBFContinuous T`) if and only
if `(X, T)` is weak mean equicontinuous (`IsUpperFContinuous T`). -/
theorem isUpperBFContinuous_iff_isUpperFContinuous_of_isUniquelyErgodic {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (hue : IsUniquelyErgodic T) :
    IsUpperBFContinuous T ↔ IsUpperFContinuous T := by
  refine ⟨isUpperFContinuous_of_isUpperBFContinuous, fun hF ↦ ?_⟩
  refine IsBFContinuous.isUpperBFContinuous ((isBFContinuous_iff T).mpr fun x ↦ ?_)
  rw [isBFContinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ :=
    (isUpperFContinuousAt_iff T x).mp ((isUpperFContinuous_iff T).mp hF x) ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hbf : HasBF T x y :=
    hasBF_of_isUniformlyGenericPt (isUniformlyGenericPt_of_isUniquelyErgodic hT hue x)
      (isUniformlyGenericPt_of_isUniquelyErgodic hT hue y)
  have heq : fDist T x y = bfDist T x y := (hasF_of_hasBF hbf).2
  rw [← heq, fDist_def]
  exact ⟨hbf, hδ' y hy⟩

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- **Theorem 6.10 (point-transitive form)**: Let `(X, T)` be a point-transitive topological
dynamical system on a compact metric space. Then `(X, T)` is weak Banach mean equicontinuous if and
only if `(X, T)` is weak mean equicontinuous. -/
theorem isUpperBFContinuous_iff_isUpperFContinuous_of_isPointTransitive {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsPointTransitive T) :
    IsUpperBFContinuous T ↔ IsUpperFContinuous T := by
  refine ⟨isUpperFContinuous_of_isUpperBFContinuous, fun hF ↦ ?_⟩
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hue : IsUniquelyErgodic T :=
    isUniquelyErgodic_of_isPointTransitive_isUpperFContinuous hT htrans hF
  exact (isUpperBFContinuous_iff_isUpperFContinuous_of_isUniquelyErgodic hT hue).mpr hF

/-- **Theorem 6.10 (topologically transitive form)**: Let `(X, T)` be a topologically transitive
topological dynamical system on a compact metric space. Then `(X, T)` is weak Banach mean
equicontinuous if and only if `(X, T)` is weak mean equicontinuous. -/
theorem isUpperBFContinuous_iff_isUpperFContinuous_of_isTopologicallyTransitive {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsTopologicallyTransitive T) :
    IsUpperBFContinuous T ↔ IsUpperFContinuous T := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨fun _ ↦ (isUpperFContinuous_iff T).mpr fun x ↦ isEmptyElim x,
      fun _ ↦ (isUpperBFContinuous_iff T).mpr fun x ↦ isEmptyElim x⟩
  · exact isUpperBFContinuous_iff_isUpperFContinuous_of_isPointTransitive hT
      (htrans.isPointTransitive hT)

/-- **Corollary 6.11**: Let `(X, T)` be a minimal topological dynamical system on a compact metric
space (`Dynamics.IsMinimalSubset T Set.univ`). Then `(X, T)` is weak Banach mean equicontinuous if
and only if `(X, T)` is weak mean equicontinuous. -/
theorem isUpperBFContinuous_iff_isUpperFContinuous_of_isMinimalSubset_univ {T : X → X}
    (hT : Continuous T) (hmin : Dynamics.IsMinimalSubset T (Set.univ : Set X)) :
    IsUpperBFContinuous T ↔ IsUpperFContinuous T := by
  obtain ⟨⟨x₀⟩, horb⟩ := (Dynamics.isMinimalSubset_univ_iff hT).mp hmin
  exact isUpperBFContinuous_iff_isUpperFContinuous_of_isPointTransitive hT ⟨x₀, horb x₀⟩

end EquivalenceWithWeakMean

/-! ### 3. Claim 2, Theorem 6.12, and Corollaries 6.14–6.16 -/

section ContinuousUniformTimeAverages

/-- **Claim 2** (`main.tex:1196-1199`): If `x ∈ uniformBasin T μ`, `ε > 0`, `Λ : Fin s₀ → Set X`
captures at least `1 - η` of `μ` (`η = ε / (2 * (diam X + 5))`), the `2r`-open thickenings `V_s` are
pairwise disjoint of diameter `≤ 5 * η`, and `upperBF T x xm ≥ ε`, then there exists `s : Fin s₀`
such that the `liminf` window visit frequency of `x` in `U_s = thickening r (Λ s)` exceeds that of
`xm` in `V_s = thickening (2 * r) (Λ s)` by strictly more than `α = ε / (4 * diam(X) * s₀ + 1)`. -/
theorem exists_open_thickening_liminf_gap_of_upperBF_ge {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} {x xm : X} {μ : ProbabilityMeasure X}
    (hx : x ∈ uniformBasin T μ) {ε : ℝ} (hε : 0 < ε) {s₀ : ℕ} {Λ : Fin s₀ → Set X}
    (hΛ_meas : 1 - ε / (2 * (Metric.diam (Set.univ : Set X) + 5)) ≤
      ((μ : Measure X) (⋃ s, Λ s)).toReal)
    {r : ℝ} (hr_pos : 0 < r)
    (hV_disj : Pairwise fun i j ↦
      Disjoint (Metric.thickening (2 * r) (Λ i)) (Metric.thickening (2 * r) (Λ j)))
    (hV_diam : ∀ s, Metric.diam (Metric.thickening (2 * r) (Λ s)) ≤
      5 * (ε / (2 * (Metric.diam (Set.univ : Set X) + 5))))
    (hbf : ε ≤ upperBF T x xm) :
    ∃ s : Fin s₀,
      liminf (fun p : ℕ × ℕ ↦
          banachTimeAvg T ((Metric.thickening (2 * r) (Λ s)).indicator 1) p.1 p.2 xm)
        banachIntervalFilter +
        ε / (4 * Metric.diam (Set.univ : Set X) * (s₀ : ℝ) + 1) <
      liminf (fun p : ℕ × ℕ ↦
          banachTimeAvg T ((Metric.thickening r (Λ s)).indicator 1) p.1 p.2 x)
        banachIntervalFilter := by
  rw [upperBF_def] at hbf
  exact exists_liminf_gap_of_limsup_orbitMatchAvg_ge tendsto_sub_banachIntervalFilter
    (mem_uniformBasin_iff.mp hx) hε hΛ_meas hr_pos hV_disj hV_diam hbf

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- **Theorem 6.12**: Let `(X, T)` be a topological dynamical system on a compact metric space. Then
`(X, T)` is weak Banach mean equicontinuous (`IsUpperBFContinuous T`) if and only if for every
`f ∈ C(X, ℝ)` the uniform time average converges everywhere to a continuous function
(`HasContinuousUniformTimeAvg T f`). -/
theorem isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg {T : X → X} (hT : Continuous T) :
    IsUpperBFContinuous T ↔ ∀ f : C(X, ℝ), HasContinuousUniformTimeAvg T f := by
  constructor
  · intro hbf f
    have hgen : ∀ x : X, ∀ h : C(X, ℝ), ∃ c : ℝ,
        Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T h p.1 p.2 x) banachIntervalFilter (𝓝 c) :=
      fun x h ↦
        (isUniformlyGenericPt_iff T x).mp (isUniformlyGenericPt_of_isUpperBFContinuous hT hbf x) h
    have heq : ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X,
        dist x y < δ →
          limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) banachIntervalFilter < ε :=
      fun x ε hε ↦ by
        obtain ⟨δ, hδ, hδ'⟩ :=
          (isUpperBFContinuousAt_iff T x).mp ((isUpperBFContinuous_iff T).mp hbf x) ε hε
        exact ⟨δ, hδ, fun y hy ↦ by simpa only [← upperBF_def] using hδ' y hy⟩
    exact hasContinuousUniformTimeAvg_iff.mpr
      (hasContinuousFilterTimeAvg_of_limsup_orbitMatchAvg_lt
        eventually_fst_lt_snd_banachIntervalFilter hgen heq f)
  · intro hcont
    rw [isUpperBFContinuous_iff]
    intro x
    rw [isUpperBFContinuousAt_iff]
    intro ε hε
    have hcont' : ∀ f : C(X, ℝ), ∃ g : C(X, ℝ), ∀ z : X,
        Tendsto (fun p : ℕ × ℕ ↦ banachTimeAvg T f p.1 p.2 z) banachIntervalFilter (𝓝 (g z)) :=
      fun f ↦ hasContinuousUniformTimeAvg_iff.mp (hcont f)
    obtain ⟨δ, hδ, hδ'⟩ := limsup_orbitMatchAvg_lt_of_forall_continuous_limit
      tendsto_sub_banachIntervalFilter hcont' x hε
    exact ⟨δ, hδ, fun y hy ↦ by simpa only [upperBF_def] using hδ' y hy⟩

/-- **Theorem 6.12 (uniformly generic and `uniformTimeAvg` form)**: `(X, T)` is weak Banach mean
equicontinuous if and only if every point `x ∈ X` is uniformly generic and `uniformTimeAvg T f` is
continuous for every `f ∈ C(X, ℝ)`. -/
theorem isUpperBFContinuous_iff_isUniformlyGenericPt_and_continuous_uniformTimeAvg
    {T : X → X} (hT : Continuous T) :
    IsUpperBFContinuous T ↔
      (∀ x : X, IsUniformlyGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (uniformTimeAvg T f) :=
  (isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg hT).trans
    forall_hasContinuousUniformTimeAvg_iff

/-- **Corollary 6.14**: Let `(X, T)` be a uniquely ergodic topological dynamical system on a compact
metric space. Then the uniform time averages converge everywhere to continuous functions for all
`f ∈ C(X, ℝ)` if and only if the Cesàro time averages converge everywhere to continuous functions
for all `f ∈ C(X, ℝ)`. -/
theorem forall_hasContinuousUniformTimeAvg_iff_of_isUniquelyErgodic {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {T : Y → Y} (hT : Continuous T)
    (hue : IsUniquelyErgodic T) :
    (∀ f : C(Y, ℝ), HasContinuousUniformTimeAvg T f) ↔
      ∀ f : C(Y, ℝ), HasContinuousTimeAvg T f :=
  (isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg hT).symm.trans
    ((isUpperBFContinuous_iff_isUpperFContinuous_of_isUniquelyErgodic hT hue).trans
      (isUpperFContinuous_iff_forall_hasContinuousTimeAvg hT))

/-- **Corollary 6.14 (`uniformTimeAvg` / `timeAvg` form)**: In a uniquely ergodic topological
dynamical system `(Y, T)`, every point is uniformly generic with continuous `uniformTimeAvg T f` for
all `f ∈ C(Y, ℝ)` if and only if every point is generic with continuous `timeAvg T f` for all
`f ∈ C(Y, ℝ)`. -/
theorem isUniformlyGenericPt_and_continuous_uniformTimeAvg_iff_of_isUniquelyErgodic
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Y → Y} (hT : Continuous T) (hue : IsUniquelyErgodic T) :
    ((∀ x : Y, IsUniformlyGenericPt T x) ∧ ∀ f : C(Y, ℝ), Continuous (uniformTimeAvg T f)) ↔
      ((∀ x : Y, IsGenericPt T x) ∧ ∀ f : C(Y, ℝ), Continuous (timeAvg T f)) :=
  forall_hasContinuousUniformTimeAvg_iff.symm.trans
    ((forall_hasContinuousUniformTimeAvg_iff_of_isUniquelyErgodic hT hue).trans
      forall_hasContinuousTimeAvg_iff)

/-- **Corollary 6.15 (point-transitive form)**: Let `(X, T)` be a point-transitive topological
dynamical system on a compact metric space. Then the uniform time averages are continuous for all
`f ∈ C(X, ℝ)` if and only if the Cesàro time averages are continuous for all `f ∈ C(X, ℝ)`. -/
theorem forall_hasContinuousUniformTimeAvg_iff_of_isPointTransitive {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsPointTransitive T) :
    (∀ f : C(X, ℝ), HasContinuousUniformTimeAvg T f) ↔
      ∀ f : C(X, ℝ), HasContinuousTimeAvg T f :=
  (isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg hT).symm.trans
    ((isUpperBFContinuous_iff_isUpperFContinuous_of_isPointTransitive hT htrans).trans
      (isUpperFContinuous_iff_forall_hasContinuousTimeAvg hT))

/-- **Corollary 6.15 (`uniformTimeAvg` / `timeAvg` point-transitive form)**. -/
theorem isUniformlyGenericPt_and_continuous_uniformTimeAvg_iff_of_isPointTransitive {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsPointTransitive T) :
    ((∀ x : X, IsUniformlyGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (uniformTimeAvg T f)) ↔
      ((∀ x : X, IsGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (timeAvg T f)) :=
  forall_hasContinuousUniformTimeAvg_iff.symm.trans
    ((forall_hasContinuousUniformTimeAvg_iff_of_isPointTransitive hT htrans).trans
      forall_hasContinuousTimeAvg_iff)

/-- **Corollary 6.15 (topologically transitive form)**: Let `(X, T)` be a topologically transitive
topological dynamical system on a compact metric space. Then the uniform time averages are
continuous for all `f ∈ C(X, ℝ)` if and only if the Cesàro time averages are continuous for all
`f ∈ C(X, ℝ)`. -/
theorem forall_hasContinuousUniformTimeAvg_iff_of_isTopologicallyTransitive {T : X → X}
    (hT : Continuous T) (htrans : Dynamics.IsTopologicallyTransitive T) :
    (∀ f : C(X, ℝ), HasContinuousUniformTimeAvg T f) ↔
      ∀ f : C(X, ℝ), HasContinuousTimeAvg T f :=
  (isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg hT).symm.trans
    ((isUpperBFContinuous_iff_isUpperFContinuous_of_isTopologicallyTransitive hT htrans).trans
      (isUpperFContinuous_iff_forall_hasContinuousTimeAvg hT))

/-- **Corollary 6.15 (`uniformTimeAvg` / `timeAvg` topologically transitive form)**. -/
theorem isUniformlyGenericPt_and_continuous_uniformTimeAvg_iff_of_isTopologicallyTransitive
    {T : X → X} (hT : Continuous T) (htrans : Dynamics.IsTopologicallyTransitive T) :
    ((∀ x : X, IsUniformlyGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (uniformTimeAvg T f)) ↔
      ((∀ x : X, IsGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (timeAvg T f)) :=
  forall_hasContinuousUniformTimeAvg_iff.symm.trans
    ((forall_hasContinuousUniformTimeAvg_iff_of_isTopologicallyTransitive hT htrans).trans
      forall_hasContinuousTimeAvg_iff)

/-- **Corollary 6.16**: Let `(X, T)` be a minimal topological dynamical system on a compact metric
space (`Dynamics.IsMinimalSubset T Set.univ`). Then the uniform time averages are continuous for all
`f ∈ C(X, ℝ)` if and only if the Cesàro time averages are continuous for all `f ∈ C(X, ℝ)`. -/
theorem forall_hasContinuousUniformTimeAvg_iff_of_isMinimalSubset_univ {T : X → X}
    (hT : Continuous T) (hmin : Dynamics.IsMinimalSubset T (Set.univ : Set X)) :
    (∀ f : C(X, ℝ), HasContinuousUniformTimeAvg T f) ↔
      ∀ f : C(X, ℝ), HasContinuousTimeAvg T f :=
  (isUpperBFContinuous_iff_forall_hasContinuousUniformTimeAvg hT).symm.trans
    ((isUpperBFContinuous_iff_isUpperFContinuous_of_isMinimalSubset_univ hT hmin).trans
      (isUpperFContinuous_iff_forall_hasContinuousTimeAvg hT))

/-- **Corollary 6.16 (`uniformTimeAvg` / `timeAvg` form)**. -/
theorem isUniformlyGenericPt_and_continuous_uniformTimeAvg_iff_of_isMinimalSubset_univ {T : X → X}
    (hT : Continuous T) (hmin : Dynamics.IsMinimalSubset T (Set.univ : Set X)) :
    ((∀ x : X, IsUniformlyGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (uniformTimeAvg T f)) ↔
      ((∀ x : X, IsGenericPt T x) ∧ ∀ f : C(X, ℝ), Continuous (timeAvg T f)) :=
  forall_hasContinuousUniformTimeAvg_iff.symm.trans
    ((forall_hasContinuousUniformTimeAvg_iff_of_isMinimalSubset_univ hT hmin).trans
      forall_hasContinuousTimeAvg_iff)

end ContinuousUniformTimeAverages

end Papers.arxiv_2401_09744
