module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Real

/-!
# Definitions for Piecewise Continuous Interval Maps and Pseudo-Invariance

Core definitions for Section 2 of *Unifying topological entropy notions for piecewise continuous
maps on the interval* (`arXiv:2404.10867`, `main.tex:71-140`).

## Main declarations

- `Papers.arxiv_2404_10867.IsCriticalPoint`: points in a continuity piece where a map is
  discontinuous or fails to be locally injective (locally invertible).
- `Papers.arxiv_2404_10867.PcMap`: piecewise continuous interval self-map on `Set.Icc a b`
  (`a < b`) with sorted open interval continuity pieces, finite critical points per piece, and
  continuity at both endpoints.
- `Papers.arxiv_2404_10867.PcMap.boundarySet`,
  `Papers.arxiv_2404_10867.PcMap.iterBoundarySet`,
  `Papers.arxiv_2404_10867.PcMap.regularPoints`: boundary set $\Delta_f$, iterated preimage
  boundaries $\Delta_f^m$, and regular-orbit set $\widetilde X_f$.
- `Papers.arxiv_2404_10867.IsPseudoInvariant`,
  `Papers.arxiv_2404_10867.IsInvariantOrPseudoInvariant`: $f$-pseudo-invariance and
  (pseudo-)invariance (`main.tex:116`).
- `Papers.arxiv_2404_10867.IsTopSemiConj`, `Papers.arxiv_2404_10867.IsTopConj`: topological
  semiconjugacy and conjugacy for pc-maps (Definition `\ref{CONSTANZA}`, `main.tex:122`).
- `Papers.arxiv_2404_10867.coverDiam`: diameter of a collection of subsets (`main.tex:137`).

## Source correspondence

- `main.tex:71-84`: `PcMap`, `PcMap.boundarySet` ($\Delta_f$).
- `main.tex:86-96`: `PcMap.iterBoundarySet` ($\Delta_f^m$), `PcMap.regularPoints`
  ($\widetilde X_f$).
- `main.tex:113-116`: `IsPseudoInvariant`, `IsInvariantOrPseudoInvariant`.
- `main.tex:122-124`: `IsTopSemiConj`, `IsTopConj`.
- `main.tex:135-139`: `Metric.diam` and `coverDiam`.

## Formalization Notes

None in this module (definitions only).
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section IntervalCriticalPoints

variable {a b : ℝ}

/-- A point `x ∈ U` is a critical point of `f` within `U` if `f` is discontinuous at `x` or fails
to be locally injective on `V ∩ U` for every neighborhood `V` of `x` (`main.tex:78`). -/
def IsCriticalPoint (f : Set.Icc a b → Set.Icc a b) (U : Set (Set.Icc a b))
    (x : Set.Icc a b) : Prop :=
  x ∈ U ∧ ¬ (ContinuousAt f x ∧ ∃ V ∈ 𝓝 x, Set.InjOn f (V ∩ U))

/-- Definitional expansion of `IsCriticalPoint`. -/
theorem isCriticalPoint_def (f : Set.Icc a b → Set.Icc a b) (U : Set (Set.Icc a b))
    (x : Set.Icc a b) :
    IsCriticalPoint f U x =
      (x ∈ U ∧ ¬ (ContinuousAt f x ∧ ∃ V ∈ 𝓝 x, Set.InjOn f (V ∩ U))) := by rfl

/-- Characterization of `IsCriticalPoint`. -/
@[simp, grind =]
theorem isCriticalPoint_iff {f : Set.Icc a b → Set.Icc a b} {U : Set (Set.Icc a b)}
    {x : Set.Icc a b} :
    IsCriticalPoint f U x ↔
      x ∈ U ∧ ¬ (ContinuousAt f x ∧ ∃ V ∈ 𝓝 x, Set.InjOn f (V ∩ U)) := by rfl

end IntervalCriticalPoints

section PcMapDef

/-- A piecewise continuous interval map (`pc-map`) on a compact interval `Set.Icc a b` with
non-empty interior `a < b` (`main.tex:72-84`). -/
structure PcMap {a b : ℝ} (hab : a < b) where
  /-- Underlying self-map on `[a, b]`. -/
  toFun : Set.Icc a b → Set.Icc a b
  /-- Number of continuity pieces `N ≥ 1`. -/
  numPieces : ℕ
  /-- Positivity of `numPieces`. -/
  one_le_numPieces : 1 ≤ numPieces
  /-- Indexed family of continuity pieces `X_1, ..., X_N ⊆ [a, b]`. -/
  pieces : Fin numPieces → Set (Set.Icc a b)
  /-- Each continuity piece is open in `[a, b]`. -/
  isOpen_piece : ∀ i, IsOpen (pieces i)
  /-- Each continuity piece is non-empty. -/
  nonempty_piece : ∀ i, (pieces i).Nonempty
  /-- Each continuity piece is an interval (order-connected) in `[a, b]`. -/
  ordConnected_piece : ∀ i, (pieces i).OrdConnected
  /-- Continuity pieces are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (pieces i) (pieces j))
  /-- Closures of the continuity pieces cover `[a, b]`. -/
  iUnion_closure_eq_univ : (⋃ i, closure (pieces i)) = Set.univ
  /-- `toFun` is continuous on each continuity piece. -/
  continuousOn_piece : ∀ i, ContinuousOn toFun (pieces i)
  /-- `toFun` has finitely many critical points in each continuity piece. -/
  finite_crit : ∀ i, {x : Set.Icc a b | IsCriticalPoint toFun (pieces i) x}.Finite
  /-- Continuity pieces are ordered from left to right. -/
  sorted : ∀ {i j : Fin numPieces}, i < j → ∀ x ∈ pieces i, ∀ y ∈ pieces j, x < y
  /-- `toFun` is continuous at the left endpoint `a`. -/
  continuousAt_bot : ContinuousAt toFun ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  /-- `toFun` is continuous at the right endpoint `b`. -/
  continuousAt_top : ContinuousAt toFun ⟨b, Set.right_mem_Icc.mpr hab.le⟩
  /-- The left endpoint does not lie in the piece boundaries (so `a ∈ X_1`). -/
  bot_mem_piece_zero :
    ⟨a, Set.left_mem_Icc.mpr hab.le⟩ ∈ pieces ⟨0, one_le_numPieces⟩
  /-- The right endpoint does not lie in the piece boundaries (so `b ∈ X_N`). -/
  top_mem_piece_last :
    ⟨b, Set.right_mem_Icc.mpr hab.le⟩ ∈
      pieces ⟨numPieces - 1, Nat.sub_lt one_le_numPieces zero_lt_one⟩

attribute [coe] PcMap.toFun

instance {a b : ℝ} {hab : a < b} : CoeFun (PcMap hab) (fun _ ↦ Set.Icc a b → Set.Icc a b) where
  coe := PcMap.toFun

@[simp]
theorem PcMap.coe_mk {a b : ℝ} {hab : a < b} (f : Set.Icc a b → Set.Icc a b)
    (N : ℕ) (hN : 1 ≤ N) (p : Fin N → Set (Set.Icc a b)) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) :
    ((⟨f, N, hN, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ : PcMap hab) :
      Set.Icc a b → Set.Icc a b) = f := rfl

namespace PcMap

variable {a b : ℝ} {hab : a < b} (f : PcMap hab)

/-- Left endpoint of `Set.Icc a b`. -/
noncomputable def leftEnd : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩

/-- Right endpoint of `Set.Icc a b`. -/
noncomputable def rightEnd : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩

/-- The left endpoint of `[a, b]` (`a < b`) is strictly less than the right endpoint. -/
theorem leftEnd_lt_rightEnd : leftEnd (hab := hab) < rightEnd (hab := hab) := hab

/-- Non-degenerate compact intervals `Set.Icc a b` (`a < b`) are nontrivial. -/
theorem nontrivial_Icc {a b : ℝ} (hab : a < b) : Nontrivial (Set.Icc a b) :=
  ⟨⟨leftEnd (hab := hab), rightEnd (hab := hab), (leftEnd_lt_rightEnd (hab := hab)).ne⟩⟩

/-- The real value of `leftEnd` is `a`. -/
@[simp]
theorem coe_leftEnd {a b : ℝ} {hab : a < b} :
    ((leftEnd (hab := hab) : Set.Icc a b) : ℝ) = a := by rfl

/-- The real value of `rightEnd` is `b`. -/
@[simp]
theorem coe_rightEnd {a b : ℝ} {hab : a < b} :
    ((rightEnd (hab := hab) : Set.Icc a b) : ℝ) = b := by rfl

/-- Every point of `Set.Icc a b` is at least `leftEnd`. -/
theorem leftEnd_le {a b : ℝ} {hab : a < b} (x : Set.Icc a b) :
    leftEnd (hab := hab) ≤ x :=
  Subtype.coe_le_coe.mp x.2.1

/-- Every point of `Set.Icc a b` is at most `rightEnd`. -/
theorem le_rightEnd {a b : ℝ} {hab : a < b} (x : Set.Icc a b) :
    x ≤ rightEnd (hab := hab) :=
  Subtype.coe_le_coe.mp x.2.2

/-- The left endpoint lies in the initial continuity piece `X_0`. -/
theorem leftEnd_mem_piece_zero :
    leftEnd (hab := hab) ∈ f.pieces ⟨0, f.one_le_numPieces⟩ :=
  f.bot_mem_piece_zero

/-- The right endpoint lies in the final continuity piece `X_{N-1}`. -/
theorem rightEnd_mem_piece_last :
    rightEnd (hab := hab) ∈ f.pieces ⟨f.numPieces - 1, Nat.sub_lt f.one_le_numPieces zero_lt_one⟩ :=
  f.top_mem_piece_last

/-- Boundary set `Δ_f := ⋃ i, ∂ X_i` within `Set.Icc a b` (`main.tex:82`). -/
def boundarySet : Set (Set.Icc a b) :=
  ⋃ i : Fin f.numPieces, frontier (f.pieces i)

/-- Definitional expansion of `PcMap.boundarySet`. -/
theorem boundarySet_def : f.boundarySet = ⋃ i : Fin f.numPieces, frontier (f.pieces i) := by rfl

/-- Membership characterization for `PcMap.boundarySet`. -/
@[simp, grind =]
theorem mem_boundarySet_iff {x : Set.Icc a b} :
    x ∈ f.boundarySet ↔ ∃ i : Fin f.numPieces, x ∈ frontier (f.pieces i) := by
  rw [boundarySet_def, Set.mem_iUnion]

/-- Every point of `Set.Icc a b` not in `Δ_f` belongs to a unique continuity piece. -/
theorem mem_iUnion_pieces_iff {x : Set.Icc a b} :
    x ∈ (⋃ i : Fin f.numPieces, f.pieces i) ↔ x ∉ f.boundarySet := by
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hxi⟩ hbd
    rw [f.mem_boundarySet_iff] at hbd
    obtain ⟨j, hxj⟩ := hbd
    by_cases hij : i = j
    · subst hij
      have hInt : x ∈ interior (f.pieces i) := (f.isOpen_piece i).interior_eq.symm ▸ hxi
      exact hxj.2 hInt
    · have hDisj : Disjoint (f.pieces i) (f.pieces j) := f.pairwise_disjoint hij
      have hClo : x ∈ closure (f.pieces j) := hxj.1
      have hNotClo : x ∉ closure (f.pieces j) :=
        (hDisj.closure_right (f.isOpen_piece i)).notMem_of_mem_left hxi
      exact hNotClo hClo
  · intro hnot
    have hcov : x ∈ ⋃ i, closure (f.pieces i) := f.iUnion_closure_eq_univ.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hcov with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    by_contra hxnot
    have hxint : x ∉ interior (f.pieces i) := fun h ↦ hxnot (interior_subset h)
    exact hnot (f.mem_boundarySet_iff.mpr ⟨i, hi, hxint⟩)

/-- Complement of the union of continuity pieces equals `Δ_f`. -/
theorem compl_iUnion_pieces : (⋃ i : Fin f.numPieces, f.pieces i)ᶜ = f.boundarySet := by
  ext x
  rw [Set.mem_compl_iff, f.mem_iUnion_pieces_iff, not_not]

/-- The complement of `Δ_f` equals the union of the continuity pieces. -/
theorem boundarySet_compl : f.boundarySetᶜ = ⋃ i : Fin f.numPieces, f.pieces i := by
  ext x
  rw [Set.mem_compl_iff, ← f.mem_iUnion_pieces_iff]

/-- Continuity of `f` at every point outside `Δ_f`. -/
theorem continuousAt_of_notMem_boundarySet {x : Set.Icc a b} (hx : x ∉ f.boundarySet) :
    ContinuousAt f x := by
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (f.mem_iUnion_pieces_iff.mpr hx)
  exact (f.continuousOn_piece i).continuousAt ((f.isOpen_piece i).mem_nhds hxi)

/-- Neither endpoint of `[a, b]` lies in `Δ_f`. -/
theorem leftEnd_notMem_boundarySet : leftEnd (hab := hab) ∉ f.boundarySet :=
  f.mem_iUnion_pieces_iff.mp (Set.mem_iUnion.mpr ⟨⟨0, f.one_le_numPieces⟩, f.bot_mem_piece_zero⟩)

/-- Neither endpoint of `[a, b]` lies in `Δ_f`. -/
theorem rightEnd_notMem_boundarySet : rightEnd (hab := hab) ∉ f.boundarySet :=
  f.mem_iUnion_pieces_iff.mp
    (Set.mem_iUnion.mpr ⟨⟨f.numPieces - 1, Nat.sub_lt f.one_le_numPieces zero_lt_one⟩,
      f.top_mem_piece_last⟩)

/-- Iterated boundary set `Δ_f^m := ⋃ j < m, f^{-j}(Δ_f)` (`main.tex:88`). -/
def iterBoundarySet (m : ℕ) : Set (Set.Icc a b) :=
  ⋃ j ∈ Finset.range m, (f^[j]) ⁻¹' f.boundarySet

/-- Definitional expansion of `PcMap.iterBoundarySet`. -/
theorem iterBoundarySet_def (m : ℕ) :
    f.iterBoundarySet m = ⋃ j ∈ Finset.range m, (f^[j]) ⁻¹' f.boundarySet := by rfl

/-- Membership characterization for `PcMap.iterBoundarySet`. -/
@[simp, grind =]
theorem mem_iterBoundarySet_iff {m : ℕ} {x : Set.Icc a b} :
    x ∈ f.iterBoundarySet m ↔ ∃ j < m, f^[j] x ∈ f.boundarySet := by
  rw [iterBoundarySet_def]
  simp only [Set.mem_iUnion, Set.mem_preimage, Finset.mem_range, exists_prop]

/-- At `m = 0`, `Δ_f^0 = ∅` (`main.tex:90`). -/
@[simp]
theorem iterBoundarySet_zero : f.iterBoundarySet 0 = ∅ := by
  ext x
  simp

/-- At `m = 1`, `Δ_f^1 = Δ_f`. -/
@[simp]
theorem iterBoundarySet_one : f.iterBoundarySet 1 = f.boundarySet := by
  ext x
  simp

/-- Monotonicity of `m ↦ Δ_f^m`. -/
theorem iterBoundarySet_mono {m n : ℕ} (hmn : m ≤ n) :
    f.iterBoundarySet m ⊆ f.iterBoundarySet n := by
  intro x hx
  rcases f.mem_iterBoundarySet_iff.mp hx with ⟨j, hj, hmem⟩
  exact f.mem_iterBoundarySet_iff.mpr ⟨j, lt_of_lt_of_le hj hmn, hmem⟩

/-- Recurrence `Δ_f^{m+1} = Δ_f^m ∪ f^{-m}(Δ_f)`. -/
theorem iterBoundarySet_succ (m : ℕ) :
    f.iterBoundarySet (m + 1) = f.iterBoundarySet m ∪ (f^[m]) ⁻¹' f.boundarySet := by
  ext x
  simp only [mem_iterBoundarySet_iff, Set.mem_union, Set.mem_preimage]
  constructor
  · rintro ⟨j, hj, hmem⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact Or.inl ⟨j, hlt, hmem⟩
    · exact Or.inr hmem
  · rintro (⟨j, hj, hmem⟩ | hmem)
    · exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
    · exact ⟨m, Nat.lt_succ_self m, hmem⟩

/-- Set of regular points `X̃_f := ⋂ n : ℕ, f^{-n}(X \ Δ_f)` whose forward orbit avoids `Δ_f`
(`main.tex:95`). -/
def regularPoints : Set (Set.Icc a b) :=
  ⋂ n : ℕ, (f^[n]) ⁻¹' f.boundarySetᶜ

/-- Definitional expansion of `PcMap.regularPoints`. -/
theorem regularPoints_def : f.regularPoints = ⋂ n : ℕ, (f^[n]) ⁻¹' f.boundarySetᶜ := by rfl

/-- Membership characterization for `PcMap.regularPoints`. -/
@[simp, grind =]
theorem mem_regularPoints_iff {x : Set.Icc a b} :
    x ∈ f.regularPoints ↔ ∀ n : ℕ, f^[n] x ∉ f.boundarySet := by
  rw [regularPoints_def]
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]

/-- `X̃_f` is invariant under `f`. -/
theorem mapsTo_regularPoints : MapsTo f f.regularPoints f.regularPoints := by
  intro x hx
  rw [f.mem_regularPoints_iff] at hx ⊢
  intro n
  rw [← Function.iterate_succ_apply]
  exact hx (n + 1)

/-- `X̃_f = X` if and only if `Δ_f = ∅` (`main.tex:97`). -/
theorem regularPoints_eq_univ_iff : f.regularPoints = Set.univ ↔ f.boundarySet = ∅ := by
  constructor
  · intro h
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    have hx : x ∈ f.regularPoints := h.symm ▸ Set.mem_univ x
    simpa using (f.mem_regularPoints_iff.mp hx) 0
  · intro h
    ext x
    simp [h]

end PcMap

end PcMapDef

section InvarianceAndConjugacy

/-- A subset `A ⊆ [a, b]` is `f`-pseudo-invariant if for every `x₀ ∈ A`, at least one of the
left or right directional limits of `f` at `x₀` exists and belongs to `A` (`main.tex:116`). -/
def IsPseudoInvariant {a b : ℝ} (f : Set.Icc a b → Set.Icc a b) (A : Set (Set.Icc a b)) : Prop :=
  ∀ x₀ ∈ A, ∃ y ∈ A,
    ((𝓝[<] x₀).NeBot ∧ Tendsto f (𝓝[<] x₀) (𝓝 y)) ∨
    ((𝓝[>] x₀).NeBot ∧ Tendsto f (𝓝[>] x₀) (𝓝 y))

/-- Definitional expansion of `IsPseudoInvariant`. -/
theorem isPseudoInvariant_def {a b : ℝ} (f : Set.Icc a b → Set.Icc a b)
    (A : Set (Set.Icc a b)) :
    IsPseudoInvariant f A =
      (∀ x₀ ∈ A, ∃ y ∈ A,
        ((𝓝[<] x₀).NeBot ∧ Tendsto f (𝓝[<] x₀) (𝓝 y)) ∨
        ((𝓝[>] x₀).NeBot ∧ Tendsto f (𝓝[>] x₀) (𝓝 y))) := by rfl

/-- Characterization of `IsPseudoInvariant`. -/
@[simp, grind =]
theorem isPseudoInvariant_iff {a b : ℝ} {f : Set.Icc a b → Set.Icc a b}
    {A : Set (Set.Icc a b)} :
    IsPseudoInvariant f A ↔
      ∀ x₀ ∈ A, ∃ y ∈ A,
        ((𝓝[<] x₀).NeBot ∧ Tendsto f (𝓝[<] x₀) (𝓝 y)) ∨
        ((𝓝[>] x₀).NeBot ∧ Tendsto f (𝓝[>] x₀) (𝓝 y)) := by rfl

/-- `A` is `f`-(pseudo-)invariant if `A` is either `f`-invariant (`MapsTo f A A`) or
`f`-pseudo-invariant (`main.tex:113-118`). -/
def IsInvariantOrPseudoInvariant {a b : ℝ} (f : Set.Icc a b → Set.Icc a b)
    (A : Set (Set.Icc a b)) : Prop :=
  MapsTo f A A ∨ IsPseudoInvariant f A

/-- Definitional expansion of `IsInvariantOrPseudoInvariant`. -/
theorem isInvariantOrPseudoInvariant_def {a b : ℝ} (f : Set.Icc a b → Set.Icc a b)
    (A : Set (Set.Icc a b)) :
    IsInvariantOrPseudoInvariant f A = (MapsTo f A A ∨ IsPseudoInvariant f A) := by rfl

/-- Characterization of `IsInvariantOrPseudoInvariant`. -/
@[simp, grind =]
theorem isInvariantOrPseudoInvariant_iff {a b : ℝ} {f : Set.Icc a b → Set.Icc a b}
    {A : Set (Set.Icc a b)} :
    IsInvariantOrPseudoInvariant f A ↔ MapsTo f A A ∨ IsPseudoInvariant f A := by rfl

/-- If `A` is `f`-pseudo-invariant, then `f(A \ Δ_f) ⊆ A` (`main.tex:116`). -/
theorem IsPseudoInvariant.mapsTo_sdiff_boundarySet {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hA : IsPseudoInvariant f A) :
    MapsTo f (A \ f.boundarySet) A := by
  intro x hx
  have hcont : ContinuousAt f x := f.continuousAt_of_notMem_boundarySet hx.2
  rcases hA x hx.1 with ⟨y, hyA, ⟨hnb, hlim⟩ | ⟨hnb, hlim⟩⟩
  · have hlim' : Tendsto f (𝓝[<] x) (𝓝 (f x)) := hcont.continuousWithinAt
    have := hnb
    exact (tendsto_nhds_unique hlim' hlim) ▸ hyA
  · have hlim' : Tendsto f (𝓝[>] x) (𝓝 (f x)) := hcont.continuousWithinAt
    have := hnb
    exact (tendsto_nhds_unique hlim' hlim) ▸ hyA

/-- Whenever `x < y` in `Set.Icc a b`, the right-punctured neighborhood filter `𝓝[>] x` is
`NeBot`. -/
theorem nhdsGT_neBot_of_lt {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) :
    (𝓝[>] x).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin] at hbot
  rcases hbot with ⟨U, hUo, hxU, hdisj⟩
  rcases Metric.isOpen_iff.mp hUo x hxU with ⟨ε, hε, hball⟩
  let z : Set.Icc a b := ⟨min ((y : ℝ)) ((x : ℝ) + ε / 2),
    ⟨le_min y.2.1 (by linarith [x.2.1, hε]), min_le_of_left_le y.2.2⟩⟩
  have hxz : x < z :=
    Subtype.coe_lt_coe.mp (lt_min (Subtype.coe_lt_coe.mpr hxy) (by linarith))
  have hzball : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hz1 : (x : ℝ) < z := hxz
    have hz2 : (z : ℝ) ≤ (x : ℝ) + ε / 2 := min_le_right _ _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact hdisj ⟨hball hzball, hxz⟩

/-- Whenever `x < y` in `Set.Icc a b`, the left-punctured neighborhood filter `𝓝[<] y` is
`NeBot`. -/
theorem nhdsLT_neBot_of_lt {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) :
    (𝓝[<] y).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin] at hbot
  rcases hbot with ⟨U, hUo, hyU, hdisj⟩
  rcases Metric.isOpen_iff.mp hUo y hyU with ⟨ε, hε, hball⟩
  let z : Set.Icc a b := ⟨max (x : ℝ) ((y : ℝ) - ε / 2),
    ⟨le_max_of_le_left x.2.1, max_le x.2.2 (by linarith [y.2.2, hε])⟩⟩
  have hzy : z < y :=
    Subtype.coe_lt_coe.mp (max_lt (Subtype.coe_lt_coe.mpr hxy) (by linarith))
  have hzball : z ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hz1 : (z : ℝ) < y := hzy
    have hz2 : (y : ℝ) - ε / 2 ≤ z := le_max_right _ _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact hdisj ⟨hball hzball, hzy⟩

/-- If `A ∩ Δ_f = ∅`, then `A` is `f`-invariant iff `A` is `f`-pseudo-invariant (`main.tex:116`). -/
theorem mapsTo_iff_isPseudoInvariant_of_disjoint {a b : ℝ} {hab : a < b}
    {f : PcMap hab} {A : Set (Set.Icc a b)} (hdisj : Disjoint A f.boundarySet) :
    MapsTo f A A ↔ IsPseudoInvariant f A := by
  constructor
  · intro hmap x hx
    have hcont : ContinuousAt f x :=
      f.continuousAt_of_notMem_boundarySet (hdisj.notMem_of_mem_left hx)
    refine ⟨f x, hmap hx, ?_⟩
    rcases eq_or_ne x (PcMap.leftEnd (hab := hab)) with rfl | hne
    · right
      exact ⟨nhdsGT_neBot_of_lt (PcMap.leftEnd_lt_rightEnd (hab := hab)),
        hcont.continuousWithinAt⟩
    · left
      have hlt : PcMap.leftEnd (hab := hab) < x :=
        lt_of_le_of_ne (Subtype.coe_le_coe.mp x.2.1) hne.symm
      exact ⟨nhdsLT_neBot_of_lt hlt, hcont.continuousWithinAt⟩
  · intro hpseudo x hx
    exact hpseudo.mapsTo_sdiff_boundarySet ⟨hx, hdisj.notMem_of_mem_left hx⟩

/-- `f` is topologically semi-conjugate to `g` (`main.tex:122`, Definition `\ref{CONSTANZA}`):
there exists a continuous surjection `φ` with `φ⁻¹(Δ_g) = Δ_f` and `φ ∘ f = g ∘ φ` on `X \ Δ_f`. -/
def IsTopSemiConj {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    (f : PcMap hab) (g : PcMap hcd) (φ : Set.Icc a b → Set.Icc c d) : Prop :=
  Continuous φ ∧ Function.Surjective φ ∧
    φ ⁻¹' g.boundarySet = f.boundarySet ∧
    ∀ x ∉ f.boundarySet, φ (f x) = g (φ x)

/-- Definitional expansion of `IsTopSemiConj`. -/
theorem isTopSemiConj_def {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    (f : PcMap hab) (g : PcMap hcd) (φ : Set.Icc a b → Set.Icc c d) :
    IsTopSemiConj f g φ =
      (Continuous φ ∧ Function.Surjective φ ∧
        φ ⁻¹' g.boundarySet = f.boundarySet ∧
        ∀ x ∉ f.boundarySet, φ (f x) = g (φ x)) := by rfl

/-- Characterization of `IsTopSemiConj`. -/
@[simp, grind =]
theorem isTopSemiConj_iff {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} {φ : Set.Icc a b → Set.Icc c d} :
    IsTopSemiConj f g φ ↔
      Continuous φ ∧ Function.Surjective φ ∧
        φ ⁻¹' g.boundarySet = f.boundarySet ∧
        ∀ x ∉ f.boundarySet, φ (f x) = g (φ x) := by rfl

/-- `f` is topologically conjugate to `g` (`main.tex:122`, Definition `\ref{CONSTANZA}`):
`φ` is a homeomorphism satisfying `IsTopSemiConj f g φ`. -/
def IsTopConj {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    (f : PcMap hab) (g : PcMap hcd) (φ : Set.Icc a b ≃ₜ Set.Icc c d) : Prop :=
  IsTopSemiConj f g φ

/-- Characterization of `IsTopConj`. -/
@[simp, grind =]
theorem isTopConj_iff {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {f : PcMap hab} {g : PcMap hcd} {φ : Set.Icc a b ≃ₜ Set.Icc c d} :
    IsTopConj f g φ ↔ IsTopSemiConj f g φ := by rfl

/-- Diameter of a collection of subsets of `α` (`main.tex:137`): `⨆ C ∈ 𝒞, Metric.diam C`. -/
noncomputable def coverDiam {α : Type*} [PseudoMetricSpace α] (𝒞 : Set (Set α)) : ℝ :=
  ⨆ C : 𝒞, Metric.diam C.1

/-- Definitional expansion of `coverDiam`. -/
theorem coverDiam_def {α : Type*} [PseudoMetricSpace α] (𝒞 : Set (Set α)) :
    coverDiam 𝒞 = ⨆ C : 𝒞, Metric.diam C.1 := by rfl

/-- Nonnegativity of `coverDiam`. -/
theorem coverDiam_nonneg {α : Type*} [PseudoMetricSpace α] (𝒞 : Set (Set α)) :
    0 ≤ coverDiam 𝒞 :=
  Real.iSup_nonneg fun _ ↦ Metric.diam_nonneg

/-- On a compact (or bounded) space, `coverDiam 𝒞` is bounded above by `Metric.diam Set.univ`. -/
theorem coverDiam_le_diam_univ {α : Type*} [PseudoMetricSpace α] [CompactSpace α]
    (𝒞 : Set (Set α)) : coverDiam 𝒞 ≤ Metric.diam (Set.univ : Set α) := by
  by_cases h : 𝒞.Nonempty
  · have : Nonempty 𝒞 := h.to_subtype
    exact ciSup_le fun C ↦ Metric.diam_mono (Set.subset_univ C.1) isCompact_univ.isBounded
  · simp [coverDiam, Set.not_nonempty_iff_eq_empty.mp h, Metric.diam_nonneg]

/-- On a compact space, every set in `𝒞` has diameter at most `coverDiam 𝒞`. -/
theorem diam_le_coverDiam {α : Type*} [PseudoMetricSpace α] [CompactSpace α]
    {𝒞 : Set (Set α)} {C : Set α} (hC : C ∈ 𝒞) : Metric.diam C ≤ coverDiam 𝒞 := by
  have hbdd : BddAbove (Set.range fun D : 𝒞 ↦ Metric.diam D.1) := by
    refine ⟨Metric.diam (Set.univ : Set α), ?_⟩
    rintro _ ⟨D, rfl⟩
    exact Metric.diam_mono (Set.subset_univ D.1) isCompact_univ.isBounded
  exact le_ciSup hbdd ⟨C, hC⟩

end InvarianceAndConjugacy

section ConcreteWitnesses

/-- The identity map on `Set.Icc a b` as a single-piece `PcMap`. -/
def PcMap.id {a b : ℝ} (hab : a < b) : PcMap hab where
  toFun := _root_.id
  numPieces := 1
  one_le_numPieces := le_rfl
  pieces := fun _ ↦ Set.univ
  isOpen_piece := fun _ ↦ isOpen_univ
  nonempty_piece := fun _ ↦ ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _⟩
  ordConnected_piece := fun _ ↦ Set.ordConnected_univ
  pairwise_disjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  iUnion_closure_eq_univ := by ext x; simp
  continuousOn_piece := fun _ ↦ continuousOn_id
  finite_crit := fun _ ↦ by
    have hzero : {x : Set.Icc a b | IsCriticalPoint _root_.id Set.univ x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, isCriticalPoint_iff, Set.mem_univ, true_and,
        Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨continuousAt_id, Set.univ, Filter.univ_mem, fun _ _ _ _ h ↦ h⟩
    rw [hzero]
    exact Set.finite_empty
  sorted := fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij.ne
  continuousAt_bot := continuousAt_id
  continuousAt_top := continuousAt_id
  bot_mem_piece_zero := Set.mem_univ _
  top_mem_piece_last := Set.mem_univ _

@[simp]
theorem PcMap.id_apply {a b : ℝ} (hab : a < b) (x : Set.Icc a b) :
    PcMap.id hab x = x := by rfl

@[simp]
theorem PcMap.boundarySet_id {a b : ℝ} (hab : a < b) :
    (PcMap.id hab).boundarySet = ∅ := by
  ext x
  simp [PcMap.boundarySet, PcMap.id]

private noncomputable def halfShiftLeftFun (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨min 1 (max 0 ((x : ℝ) + 1 / 2)),
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩

private noncomputable def halfShiftRightFun (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨min 1 (max 0 ((x : ℝ) - 1 / 2)),
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩

private lemma continuous_halfShiftLeftFun : Continuous halfShiftLeftFun :=
  (continuous_const.min
    (continuous_const.max (continuous_subtype_val.add continuous_const))).subtype_mk
    fun _ ↦ ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma continuous_halfShiftRightFun : Continuous halfShiftRightFun :=
  (continuous_const.min
    (continuous_const.max (continuous_subtype_val.sub continuous_const))).subtype_mk
    fun _ ↦ ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Concrete 2-piece discontinuous pc-map on `[0, 1]` with `Δ = {1/2}` (joint non-vacuity witness
for `PcMap` with `numPieces = 2`, non-empty `boundarySet`, and non-trivial `IsTopSemiConj`). -/
noncomputable def PcMap.halfShift : PcMap (zero_lt_one' ℝ) where
  toFun x := if hx : (x : ℝ) < 1 / 2 then ⟨(x : ℝ) + 1 / 2, by
      constructor <;> linarith [x.2.1, hx]⟩
    else ⟨(x : ℝ) - 1 / 2, by
      constructor <;> linarith [x.2.2, hx]⟩
  numPieces := 2
  one_le_numPieces := by norm_num
  pieces i := if i = 0 then {x | (x : ℝ) < 1 / 2} else {x | 1 / 2 < (x : ℝ)}
  isOpen_piece i := by
    by_cases hi : i = 0
    · simp [hi, isOpen_lt continuous_subtype_val continuous_const]
    · simp [hi, isOpen_lt continuous_const continuous_subtype_val]
  nonempty_piece i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact ⟨⟨0, by norm_num⟩, by norm_num⟩
    · simp only [hi, ↓reduceIte]
      exact ⟨⟨1, by norm_num⟩, by norm_num⟩
  ordConnected_piece i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      constructor
      intro x _ y hy z hz
      have hy' : (y : ℝ) < 1 / 2 := hy
      exact lt_of_le_of_lt (Subtype.coe_le_coe.mpr hz.2) hy'
    · simp only [hi, ↓reduceIte]
      constructor
      intro x hx y _ z hz
      have hx' : 1 / 2 < (x : ℝ) := hx
      exact lt_of_lt_of_le hx' (Subtype.coe_le_coe.mpr hz.1)
  pairwise_disjoint i j hij := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact absurd (hi.trans hj.symm) hij
    · simp only [hi, hj, ↓reduceIte]
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hx1' : (x : ℝ) < 1 / 2 := hx1
      have hx2' : 1 / 2 < (x : ℝ) := hx2
      exact lt_asymm hx1' hx2'
    · simp only [hi, hj, ↓reduceIte]
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hx1' : 1 / 2 < (x : ℝ) := hx1
      have hx2' : (x : ℝ) < 1 / 2 := hx2
      exact lt_asymm hx2' hx1'
    · have hi1 : i = 1 := Fin.ext (by have := i.isLt; have := Fin.val_ne_of_ne hi; omega)
      have hj1 : j = 1 := Fin.ext (by have := j.isLt; have := Fin.val_ne_of_ne hj; omega)
      exact absurd (hi1.trans hj1.symm) hij
  iUnion_closure_eq_univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : (x : ℝ) ≤ 1 / 2
    · refine ⟨0, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
      rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hsub⟩
      rcases eq_or_lt_of_le hx with hhalf | hlt
      · let yVal : ℝ := max 0 (1 / 2 - ε / 2)
        have hyIcc : yVal ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
        refine ⟨⟨yVal, hyIcc⟩, hsub ?_, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hhalf]
          have hyle : yVal ≤ 1 / 2 := max_le (by norm_num) (by linarith)
          exact abs_lt.mpr ⟨by linarith [le_max_right 0 (1 / 2 - ε / 2)], by linarith⟩
        · simp only [Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq, yVal]
          exact max_lt (by norm_num) (by linarith)
      · exact ⟨x, mem_of_mem_nhds hU, by simpa using hlt⟩
    · refine ⟨1, mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
      exact ⟨x, mem_of_mem_nhds hU, by simpa using lt_of_not_ge hx⟩
  continuousOn_piece i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      refine continuous_halfShiftLeftFun.continuousOn.congr fun x hx ↦ ?_
      have hxlt : (x : ℝ) < 1 / 2 := hx
      ext
      simp only [halfShiftLeftFun, hxlt, ↓reduceDIte]
      rw [max_eq_right (by linarith [x.2.1]), min_eq_right (by linarith)]
    · simp only [hi, ↓reduceIte]
      refine continuous_halfShiftRightFun.continuousOn.congr fun x hx ↦ ?_
      have hxgt : 1 / 2 < (x : ℝ) := hx
      have hnlt : ¬ (x : ℝ) < 1 / 2 := not_lt.mpr hxgt.le
      ext
      simp only [halfShiftRightFun, hnlt, ↓reduceDIte]
      rw [max_eq_right (by linarith), min_eq_right (by linarith [x.2.2])]
  finite_crit i := by
    refine Set.Finite.subset Set.finite_empty fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, isCriticalPoint_iff, Set.mem_empty_iff_false] at hx ⊢
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at hx
      have hopen : IsOpen {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < 1 / 2} :=
        isOpen_lt continuous_subtype_val continuous_const
      have hcont : ContinuousAt (fun x : Set.Icc (0 : ℝ) 1 ↦
          if hx : (x : ℝ) < 1 / 2 then (⟨(x : ℝ) + 1 / 2, by
              constructor <;> linarith [x.2.1, hx]⟩ : Set.Icc (0 : ℝ) 1)
          else ⟨(x : ℝ) - 1 / 2, by constructor <;> linarith [x.2.2, hx]⟩) x := by
        refine continuous_halfShiftLeftFun.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hx.1] with y hy
        have hylt : (y : ℝ) < 1 / 2 := hy
        ext
        simp only [halfShiftLeftFun, hylt, ↓reduceDIte]
        rw [max_eq_right (by linarith [y.2.1]), min_eq_right (by linarith)]
      apply hx.2
      refine ⟨hcont, Set.univ, Filter.univ_mem, fun y hy z hz hyz ↦ ?_⟩
      have hylt : (y : ℝ) < 1 / 2 := hy.2
      have hzlt : (z : ℝ) < 1 / 2 := hz.2
      have hval := congrArg Subtype.val hyz
      simp only [hylt, hzlt, ↓reduceDIte] at hval
      exact Subtype.ext (by linarith)
    · simp only [hi, ↓reduceIte] at hx
      have hopen : IsOpen {y : Set.Icc (0 : ℝ) 1 | 1 / 2 < (y : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      have hcont : ContinuousAt (fun x : Set.Icc (0 : ℝ) 1 ↦
          if hx : (x : ℝ) < 1 / 2 then (⟨(x : ℝ) + 1 / 2, by
              constructor <;> linarith [x.2.1, hx]⟩ : Set.Icc (0 : ℝ) 1)
          else ⟨(x : ℝ) - 1 / 2, by constructor <;> linarith [x.2.2, hx]⟩) x := by
        refine continuous_halfShiftRightFun.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hx.1] with y hy
        have hygt : 1 / 2 < (y : ℝ) := hy
        have hnlt : ¬ (y : ℝ) < 1 / 2 := not_lt.mpr hygt.le
        ext
        simp only [halfShiftRightFun, hnlt, ↓reduceDIte]
        rw [max_eq_right (by linarith), min_eq_right (by linarith [y.2.2])]
      apply hx.2
      refine ⟨hcont, Set.univ, Filter.univ_mem, fun y hy z hz hyz ↦ ?_⟩
      have hygt : 1 / 2 < (y : ℝ) := hy.2
      have hzgt : 1 / 2 < (z : ℝ) := hz.2
      have hval := congrArg Subtype.val hyz
      simp only [not_lt.mpr hygt.le, not_lt.mpr hzgt.le, ↓reduceDIte] at hval
      exact Subtype.ext (by linarith)
  sorted := fun {i j} hij x hx y hy ↦ by
    have hi : i = 0 := Fin.ext (by have := j.isLt; rw [Fin.lt_def] at hij; omega)
    have hj : j ≠ 0 := fun h ↦ by rw [hi, h] at hij; exact lt_irrefl 0 hij
    simp only [hi, hj, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
    exact Subtype.coe_lt_coe.mp (lt_trans hx hy)
  continuousAt_bot := by
    have hopen : IsOpen {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < 1 / 2} :=
      isOpen_lt continuous_subtype_val continuous_const
    refine continuous_halfShiftLeftFun.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds (show ((⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) : ℝ) < 1 / 2 by
      norm_num)] with y hy
    have hylt : (y : ℝ) < 1 / 2 := hy
    ext
    simp only [halfShiftLeftFun, hylt, ↓reduceDIte]
    rw [max_eq_right (by linarith [y.2.1]), min_eq_right (by linarith)]
  continuousAt_top := by
    have hopen : IsOpen {y : Set.Icc (0 : ℝ) 1 | 1 / 2 < (y : ℝ)} :=
      isOpen_lt continuous_const continuous_subtype_val
    refine continuous_halfShiftRightFun.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds (show (1 / 2 : ℝ) < (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) by
      norm_num)] with y hy
    have hygt : 1 / 2 < (y : ℝ) := hy
    ext
    simp only [halfShiftRightFun, not_lt.mpr hygt.le, ↓reduceDIte]
    rw [max_eq_right (by linarith), min_eq_right (by linarith [y.2.2])]
  bot_mem_piece_zero := by norm_num
  top_mem_piece_last := by norm_num

end ConcreteWitnesses

end Papers.arxiv_2404_10867
