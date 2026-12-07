module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively L-weakly
   compact sets of operators", arXiv:2407.10455, https://arxiv.org/abs/2407.10455v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLattice.Operators.BurkinshawDodds
public import PaperLib.Analysis.BanachLattice.Operators.LimitedSets
public import PaperLib.Analysis.BanachLattice.Operators.Lwc
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Definitions and Basic API for Collectively L-Weakly Compact Operator Sets

Core definitions and elementary structural lemmas from `arXiv:2407.10455v2` (Eduard Emelyanov,
*On collectively L-weakly compact sets of operators*, Sections 1 and 2).

All declarations live strictly inside `namespace Papers.arxiv_2407_10455` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `pooledUnitBallImage`, `strongClosure`: pooled image of the closed unit ball and strong operator
  closure on `X →L[ℝ] Y`.
- `IsAlmostLimitedSet`, `IsLwcBoundedSet`, `IsRelWeaklyCompactSet`: set properties in Banach
  lattices and Banach spaces.
- `IsLimitedOp`, `IsAlmostLimitedOp`: single limited and almost limited operators.
- `IsCollectivelyCP`, `IsCollectivelyLimited`, `IsCollectivelyAlmostLimited`,
  `IsCollectivelyWeaklyCompact`, `IsCollectivelyLwc`, `IsCollectivelyMwc`: collective operator
  set classes.
- `dualOpCodom`, `dualOpDom`, `IsOpLe`, `IsDominatedBy`, `IsAbsWeakTotallyBounded`: lattice
  adjoints, operator domination (using `IsPositiveLinearMap`), and `|σ|(F, F')`-total
  boundedness.

## Source correspondence

- `main.tex`:
  - Section 1 (`main.tex:64-125`): `pooledUnitBallImage`, `strongClosure`, `IsAlmostLimitedSet`,
    `IsLwcBoundedSet`, `IsRelWeaklyCompactSet`, `IsLimitedOp`, `IsAlmostLimitedOp`,
    `IsCollectivelyCP`, `IsCollectivelyLimited`, `IsCollectivelyAlmostLimited`,
    `IsCollectivelyWeaklyCompact`, `IsCollectivelyLwc`.
  - `\label{Mwc-sets}` (`main.tex:340-347`): `IsCollectivelyMwc`.
  - `\label{collective domination}` (`main.tex:455-460`): `IsOpLe`, `IsDominatedBy` (with
    upstream `IsPositiveLinearMap`).
  - `\label{|sigma|-totally bounded}` (`main.tex:471`): `IsAbsWeakTotallyBounded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10455

open Bornology Filter Function LatticeOrderedAddCommGroup Metric PaperLib Set Topology
open scoped Pointwise

/-! ### Pooled Unit-Ball Image and Strong Operator Closure -/

section PooledAndStrongClosure

variable {X Y : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The pooled image of the closed unit ball `⋃ T ∈ 𝒯, T '' Metric.closedBall (0 : X) 1`. -/
def pooledUnitBallImage (𝒯 : Set (X →L[ℝ] Y)) : Set Y :=
  ⋃ T ∈ 𝒯, (T : X → Y) '' Metric.closedBall (0 : X) 1

@[simp]
lemma mem_pooledUnitBallImage_iff {𝒯 : Set (X →L[ℝ] Y)} {y : Y} :
    y ∈ pooledUnitBallImage 𝒯 ↔ ∃ T ∈ 𝒯, ∃ x ∈ Metric.closedBall (0 : X) 1, T x = y := by
  simp [pooledUnitBallImage]

lemma pooledUnitBallImage_def (𝒯 : Set (X →L[ℝ] Y)) :
    pooledUnitBallImage 𝒯 = ⋃ T ∈ 𝒯, (T : X → Y) '' Metric.closedBall (0 : X) 1 := by
  ext y
  simp

lemma pooledUnitBallImage_mono {𝒮 𝒯 : Set (X →L[ℝ] Y)} (h : 𝒮 ⊆ 𝒯) :
    pooledUnitBallImage 𝒮 ⊆ pooledUnitBallImage 𝒯 := by
  intro y hy
  obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
  exact mem_pooledUnitBallImage_iff.mpr ⟨T, h hT, x, hx, rfl⟩

@[simp]
lemma pooledUnitBallImage_singleton (T : X →L[ℝ] Y) :
    pooledUnitBallImage ({T} : Set (X →L[ℝ] Y)) = (T : X → Y) '' Metric.closedBall 0 1 := by
  ext y; simp

@[simp]
lemma pooledUnitBallImage_empty :
    pooledUnitBallImage (∅ : Set (X →L[ℝ] Y)) = ∅ := by
  ext y; simp

/-- A set of operators has bounded pooled unit-ball image iff it is uniformly norm-bounded. -/
lemma isBounded_pooledUnitBallImage_iff {𝒯 : Set (X →L[ℝ] Y)} :
    Bornology.IsBounded (pooledUnitBallImage 𝒯) ↔ Bornology.IsBounded 𝒯 := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h
    refine isBounded_iff_forall_norm_le.mpr ⟨max C 0, fun T hT ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right C 0) fun x ↦ ?_
    by_cases hx0 : ‖x‖ = 0
    · have hTx0 : ‖T x‖ = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
        obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 / ε)
        have hn_pos : (0 : ℝ) < n := by
          have : 0 ≤ max C 0 / ε := div_nonneg (le_max_right C 0) hε.le
          exact this.trans_lt hn
        have hnx : ((n : ℝ) • x) ∈ Metric.closedBall (0 : X) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, hx0, mul_zero]
          exact zero_le_one
        have hmem : T ((n : ℝ) • x) ∈ pooledUnitBallImage 𝒯 :=
          mem_pooledUnitBallImage_iff.mpr ⟨T, hT, (n : ℝ) • x, hnx, rfl⟩
        have hle : (n : ℝ) * ‖T x‖ ≤ max C 0 := by
          have := (hC _ hmem).trans (le_max_left C 0)
          rwa [map_smul, norm_smul, Real.norm_natCast] at this
        have hdiv : ‖T x‖ ≤ max C 0 / n := (le_div_iff₀' hn_pos).mpr hle
        have hlt : max C 0 / n < ε := (div_lt_iff₀ hn_pos).mpr
          ((div_lt_iff₀ hε).mp hn |>.trans_eq (mul_comm _ _))
        linarith
      rw [hTx0, hx0, mul_zero]
    · have hxn : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hx1 : (‖x‖⁻¹ • x) ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      have hmem : T (‖x‖⁻¹ • x) ∈ pooledUnitBallImage 𝒯 :=
        mem_pooledUnitBallImage_iff.mpr ⟨T, hT, ‖x‖⁻¹ • x, hx1, rfl⟩
      have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ max C 0 := (hC _ hmem).trans (le_max_left C 0)
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hxn] at hle
      simpa [mul_comm] using hle
  · intro h
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h
    refine isBounded_iff_forall_norm_le.mpr ⟨max C 0, fun y hy ↦ ?_⟩
    obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
    calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ max C 0 * 1 :=
        mul_le_mul ((hC T hT).trans (le_max_left C 0))
          (mem_closedBall_zero_iff.mp hx) (norm_nonneg x) (le_max_right C 0)
      _ = max C 0 := mul_one _

/-- Closure of `𝒯 ⊆ L(X, Y)` in the strong operator topology (pointwise convergence topology). -/
noncomputable def strongClosure (𝒯 : Set (X →L[ℝ] Y)) : Set (X →L[ℝ] Y) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y ⁻¹'
    _root_.closure
      (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y '' 𝒯)

@[simp]
lemma mem_strongClosure_iff {𝒯 : Set (X →L[ℝ] Y)} {T : X →L[ℝ] Y} :
    T ∈ strongClosure 𝒯 ↔
      ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y T ∈
        _root_.closure
          (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y '' 𝒯) := by
  rw [strongClosure.eq_1]
  rfl

lemma strongClosure_def (𝒯 : Set (X →L[ℝ] Y)) :
    strongClosure 𝒯 =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y ⁻¹'
        _root_.closure
          (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y '' 𝒯) := by
  ext T
  exact mem_strongClosure_iff

lemma subset_strongClosure (𝒯 : Set (X →L[ℝ] Y)) : 𝒯 ⊆ strongClosure 𝒯 := by
  intro T hT
  rw [mem_strongClosure_iff]
  exact _root_.subset_closure (mem_image_of_mem _ hT)

lemma strongClosure_apply_mem_closure {𝒯 : Set (X →L[ℝ] Y)} {T : X →L[ℝ] Y}
    (hT : T ∈ strongClosure 𝒯) (x : X) :
    T x ∈ _root_.closure ((fun S : X →L[ℝ] Y ↦ S x) '' 𝒯) := by
  rw [mem_strongClosure_iff] at hT
  let ev : (X →Lₚₜ[ℝ] Y) →L[ℝ] Y := PointwiseConvergenceCLM.evalCLM (RingHom.id ℝ) Y x
  have hmem : ev (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y T) ∈
      _root_.closure
        (ev '' (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y '' 𝒯)) :=
    image_closure_subset_closure_image ev.continuous (mem_image_of_mem ev hT)
  have himg :
      ev '' (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y '' 𝒯) =
        (fun S : X →L[ℝ] Y ↦ S x) '' 𝒯 := by
    ext y
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨S, hS, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y S,
        ⟨S, hS, rfl⟩, rfl⟩
  rw [himg] at hmem
  exact hmem

lemma pooledUnitBallImage_strongClosure_subset (𝒯 : Set (X →L[ℝ] Y)) :
    pooledUnitBallImage (strongClosure 𝒯) ⊆ _root_.closure (pooledUnitBallImage 𝒯) := by
  intro y hy
  obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
  refine _root_.closure_mono ?_ (strongClosure_apply_mem_closure hT x)
  rintro z ⟨S, hS, rfl⟩
  exact mem_pooledUnitBallImage_iff.mpr ⟨S, hS, x, hx, rfl⟩

end PooledAndStrongClosure

/-! ### Almost Limited and Lwc Bounded Sets -/

section AlmostLimited

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F]

/-- A subset `A` of a Banach lattice `F` is *almost limited* if it is bounded and every disjoint
weak-`*` null sequence `(f_n)` in `OrderedDual F` converges uniformly to `0` on `A`. -/
def IsAlmostLimitedSet (A : Set F) : Prop :=
  Bornology.IsBounded A ∧
    ∀ f : ℕ → OrderedDual F,
      (∀ x : F, Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) x) atTop (𝓝 0)) →
      (∀ m n, m ≠ n → VectorLattice.Disjoint (f m) (f n)) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, |OrderedDual.ofOrderedDual (f n) x| < ε

@[simp]
lemma isAlmostLimitedSet_iff {A : Set F} :
    IsAlmostLimitedSet A ↔
      Bornology.IsBounded A ∧
        ∀ f : ℕ → OrderedDual F,
          (∀ x : F, Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) x) atTop (𝓝 0)) →
          (∀ m n, m ≠ n → VectorLattice.Disjoint (f m) (f n)) →
          ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, |OrderedDual.ofOrderedDual (f n) x| < ε :=
  Iff.rfl

lemma isAlmostLimitedSet_def (A : Set F) :
    IsAlmostLimitedSet A =
      (Bornology.IsBounded A ∧
        ∀ f : ℕ → OrderedDual F,
          (∀ x : F, Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) x) atTop (𝓝 0)) →
          (∀ m n, m ≠ n → VectorLattice.Disjoint (f m) (f n)) →
          ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, |OrderedDual.ofOrderedDual (f n) x| < ε) :=
  propext isAlmostLimitedSet_iff

lemma isAlmostLimitedSet_iff_toWeakDual {A : Set F} :
    IsAlmostLimitedSet A ↔
      Bornology.IsBounded A ∧
        ∀ f : ℕ → OrderedDual F,
          Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n))) atTop
            (𝓝 0) →
          (∀ m n, m ≠ n → VectorLattice.Disjoint (f m) (f n)) →
          ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, |OrderedDual.ofOrderedDual (f n) x| < ε := by
  have htend (f : ℕ → OrderedDual F) :
      Tendsto (fun n ↦ StrongDual.toWeakDual (OrderedDual.ofOrderedDual (f n))) atTop (𝓝 0) ↔
        ∀ x : F, Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) x) atTop (𝓝 0) := by
    rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
    rfl
  simp only [isAlmostLimitedSet_iff, htend]

lemma IsAlmostLimitedSet.isBounded {A : Set F} (hA : IsAlmostLimitedSet A) :
    Bornology.IsBounded A :=
  hA.1

lemma IsAlmostLimitedSet.subset {A B : Set F} (hA : IsAlmostLimitedSet A) (hBA : B ⊆ A) :
    IsAlmostLimitedSet B :=
  ⟨hA.1.subset hBA, fun f hf hdisj ε hε ↦
    let ⟨N, hN⟩ := hA.2 f hf hdisj ε hε
    ⟨N, fun n hn x hx ↦ hN n hn x (hBA hx)⟩⟩

lemma isAlmostLimitedSet_empty : IsAlmostLimitedSet (∅ : Set F) :=
  ⟨Bornology.isBounded_empty, fun _ _ _ _ _ ↦ ⟨0, fun _ _ _ hx ↦ hx.elim⟩⟩

lemma isAlmostLimitedSet_of_isLimited {A : Set F} (hA : NormedSpace.IsLimited ℝ A) :
    IsAlmostLimitedSet A := by
  rw [NormedSpace.isLimited_iff_forall_tendsto] at hA
  refine ⟨hA.1, fun f hf _ ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hA.2 (fun n ↦ OrderedDual.ofOrderedDual (f n)) hf ε hε
  exact ⟨N, fun n hn x hx ↦ by simpa [Real.norm_eq_abs] using hN n hn x hx⟩

lemma IsAlmostLimitedSet.closure {A : Set F} (hA : IsAlmostLimitedSet A) :
    IsAlmostLimitedSet (_root_.closure A) := by
  refine ⟨hA.1.closure, fun f hf hdisj ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hA.2 f hf hdisj (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  have hclosed : IsClosed {y : F | |OrderedDual.ofOrderedDual (f n) y| ≤ ε / 2} :=
    isClosed_Iic.preimage (OrderedDual.ofOrderedDual (f n)).continuous.abs
  have hsub : A ⊆ {y : F | |OrderedDual.ofOrderedDual (f n) y| ≤ ε / 2} :=
    fun y hy ↦ (hN n hn y hy).le
  exact lt_of_le_of_lt (hclosed.closure_subset_iff.mpr hsub hx) (half_lt_self hε)

lemma IsAlmostLimitedSet.union {A B : Set F}
    (hA : IsAlmostLimitedSet A) (hB : IsAlmostLimitedSet B) :
    IsAlmostLimitedSet (A ∪ B) := by
  refine ⟨hA.1.union hB.1, fun f hf hdisj ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hA.2 f hf hdisj ε hε
  obtain ⟨N₂, hN₂⟩ := hB.2 f hf hdisj ε hε
  refine ⟨max N₁ N₂, fun n hn x hx ↦ ?_⟩
  rcases hx with hxA | hxB
  · exact hN₁ n ((le_max_left N₁ N₂).trans hn) x hxA
  · exact hN₂ n ((le_max_right N₁ N₂).trans hn) x hxB

lemma IsAlmostLimitedSet.smul {A : Set F} (hA : IsAlmostLimitedSet A) (c : ℝ) :
    IsAlmostLimitedSet (c • A) := by
  refine ⟨?_, fun f hf hdisj ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hA.1
    refine isBounded_iff_forall_norm_le.mpr ⟨|c| * max M 0, ?_⟩
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc0
    · refine ⟨0, fun n _ y hy ↦ ?_⟩
      obtain ⟨x, _, rfl⟩ := Set.mem_smul_set.mp hy
      simpa using hε
    · have hcpos : 0 < |c| := abs_pos.mpr hc0
      obtain ⟨N, hN⟩ := hA.2 f hf hdisj (ε / |c|) (div_pos hε hcpos)
      refine ⟨N, fun n hn y hy ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
      rw [map_smul, smul_eq_mul, abs_mul]
      exact (mul_lt_mul_of_pos_left (hN n hn x hx) hcpos).trans_eq (mul_div_cancel₀ ε hcpos.ne')

end AlmostLimited

section LwcBounded

variable {F : Type*} [NormedAddCommGroup F] [Lattice F]

/-- A bounded subset `A ⊆ F` is L-weakly compact (`Bornology.IsBounded` and
`NormedSpace.IsLwcSet`). -/
def IsLwcBoundedSet (A : Set F) : Prop :=
  Bornology.IsBounded A ∧ NormedSpace.IsLwcSet A

@[simp]
lemma isLwcBoundedSet_iff {A : Set F} :
    IsLwcBoundedSet A ↔ Bornology.IsBounded A ∧ NormedSpace.IsLwcSet A :=
  Iff.rfl

lemma isLwcBoundedSet_def (A : Set F) :
    IsLwcBoundedSet A = (Bornology.IsBounded A ∧ NormedSpace.IsLwcSet A) :=
  propext isLwcBoundedSet_iff

lemma IsLwcBoundedSet.isBounded {A : Set F} (hA : IsLwcBoundedSet A) : Bornology.IsBounded A :=
  hA.1

lemma IsLwcBoundedSet.isLwcSet {A : Set F} (hA : IsLwcBoundedSet A) : NormedSpace.IsLwcSet A :=
  hA.2

lemma IsLwcBoundedSet.subset {A B : Set F} (hA : IsLwcBoundedSet A) (hBA : B ⊆ A) :
    IsLwcBoundedSet B :=
  ⟨hA.1.subset hBA, hA.2.subset hBA⟩

lemma IsLwcBoundedSet.closure [IsOrderedAddMonoid F] [HasSolidNorm F] {A : Set F}
    (hA : IsLwcBoundedSet A) : IsLwcBoundedSet (_root_.closure A) :=
  ⟨hA.1.closure, hA.2.closure⟩

lemma IsLwcBoundedSet.smul [NormedSpace ℝ F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    {A : Set F} (hA : IsLwcBoundedSet A) (c : ℝ) : IsLwcBoundedSet (c • A) := by
  refine ⟨?_, hA.2.smul c⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hA.1
  refine isBounded_iff_forall_norm_le.mpr ⟨|c| * max M 0, ?_⟩
  rintro y hy
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (abs_nonneg c)

end LwcBounded

section RelWeaklyCompact

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A subset `A ⊆ Y` is relatively weakly compact (`IsCompact (closure (toWeakSpace ℝ Y '' A))`).
-/
def IsRelWeaklyCompactSet (A : Set Y) : Prop :=
  IsCompact (_root_.closure (toWeakSpace ℝ Y '' A))

@[simp]
lemma isRelWeaklyCompactSet_iff {A : Set Y} :
    IsRelWeaklyCompactSet A ↔ IsCompact (_root_.closure (toWeakSpace ℝ Y '' A)) :=
  Iff.rfl

lemma isRelWeaklyCompactSet_def (A : Set Y) :
    IsRelWeaklyCompactSet A = IsCompact (_root_.closure (toWeakSpace ℝ Y '' A)) :=
  propext isRelWeaklyCompactSet_iff

lemma IsRelWeaklyCompactSet.subset {A B : Set Y}
    (hA : IsRelWeaklyCompactSet A) (hBA : B ⊆ A) : IsRelWeaklyCompactSet B :=
  hA.of_isClosed_subset isClosed_closure (closure_mono (image_mono hBA))

lemma IsRelWeaklyCompactSet.isBounded {A : Set Y} (hA : IsRelWeaklyCompactSet A) :
    Bornology.IsBounded A := by
  have hb : Bornology.IsBounded
      (toWeakSpace ℝ Y ⁻¹' _root_.closure (toWeakSpace ℝ Y '' A)) :=
    IsCompact.isBounded_toWeakSpace_preimage (𝕜 := ℝ) (E := Y) hA
  refine hb.subset fun y hy ↦ ?_
  exact (_root_.subset_closure : (toWeakSpace ℝ Y '' A : Set (WeakSpace ℝ Y)) ⊆ _) ⟨y, hy, rfl⟩

lemma IsRelWeaklyCompactSet.smul {A : Set Y} (hA : IsRelWeaklyCompactSet A) (c : ℝ) :
    IsRelWeaklyCompactSet (c • A) := by
  let f : WeakSpace ℝ Y → WeakSpace ℝ Y := fun w ↦ c • w
  have hf : Continuous f := continuous_const_smul c
  have himg : toWeakSpace ℝ Y '' (c • A) = f '' (toWeakSpace ℝ Y '' A) := by
    ext w
    simp only [f, mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨toWeakSpace ℝ Y x, ⟨x, hx, rfl⟩, (map_smul _ c x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, map_smul _ c x⟩
  rw [isRelWeaklyCompactSet_iff, himg]
  refine (hA.image hf).of_isClosed_subset isClosed_closure ?_
  exact closure_minimal (image_mono _root_.subset_closure) (hA.image hf).isClosed

end RelWeaklyCompact

/-! ### Single and Collective Operator Classes -/

section CollectiveOperators

/-- Single limited operator `T : X →L[ℝ] Y`. -/
def IsLimitedOp {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  NormedSpace.IsLimited ℝ ((T : X → Y) '' Metric.closedBall 0 1)

@[simp]
lemma isLimitedOp_iff {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {T : X →L[ℝ] Y} :
    IsLimitedOp T ↔ NormedSpace.IsLimited ℝ ((T : X → Y) '' Metric.closedBall 0 1) :=
  Iff.rfl

lemma isLimitedOp_def {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    IsLimitedOp T = NormedSpace.IsLimited ℝ ((T : X → Y) '' Metric.closedBall 0 1) :=
  propext isLimitedOp_iff

/-- Single almost limited operator `T : X →L[ℝ] F`. -/
def IsAlmostLimitedOp {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] (T : X →L[ℝ] F) : Prop :=
  IsAlmostLimitedSet ((T : X → F) '' Metric.closedBall 0 1)

@[simp]
lemma isAlmostLimitedOp_iff {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] {T : X →L[ℝ] F} :
    IsAlmostLimitedOp T ↔ IsAlmostLimitedSet ((T : X → F) '' Metric.closedBall 0 1) :=
  Iff.rfl

lemma isAlmostLimitedOp_def {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] (T : X →L[ℝ] F) :
    IsAlmostLimitedOp T = IsAlmostLimitedSet ((T : X → F) '' Metric.closedBall 0 1) :=
  propext isAlmostLimitedOp_iff

/-- General collectively `C`-`P` set of bounded linear operators. -/
def IsCollectivelyCP {X Y : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (C : Set X → Prop) (P : Set Y → Prop) (𝒯 : Set (X →L[ℝ] Y)) : Prop :=
  ∀ s : Set X, C s → P (⋃ T ∈ 𝒯, (T : X → Y) '' s)

lemma isCollectivelyCP_iff {X Y : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (C : Set X → Prop) (P : Set Y → Prop) (𝒯 : Set (X →L[ℝ] Y)) :
    IsCollectivelyCP C P 𝒯 ↔ ∀ s : Set X, C s → P (⋃ T ∈ 𝒯, (T : X → Y) '' s) :=
  Iff.rfl

lemma isCollectivelyCP_def {X Y : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (C : Set X → Prop) (P : Set Y → Prop) (𝒯 : Set (X →L[ℝ] Y)) :
    IsCollectivelyCP C P 𝒯 = (∀ s : Set X, C s → P (⋃ T ∈ 𝒯, (T : X → Y) '' s)) :=
  propext (isCollectivelyCP_iff C P 𝒯)

lemma IsCollectivelyCP.mem {X Y : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    {C : Set X → Prop} {P : Set Y → Prop}
    (hP_mono : ∀ ⦃A B : Set Y⦄, P A → B ⊆ A → P B)
    {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : IsCollectivelyCP C P 𝒯) {T : X →L[ℝ] Y} (hT : T ∈ 𝒯) :
    ∀ s : Set X, C s → P ((T : X → Y) '' s) :=
  fun s hs ↦ hP_mono (h𝒯 s hs) (fun _ hy ↦ mem_biUnion hT hy)

/-- Collectively limited set of operators. -/
def IsCollectivelyLimited {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) : Prop :=
  NormedSpace.IsLimited ℝ (pooledUnitBallImage 𝒯)

@[simp]
lemma isCollectivelyLimited_iff {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒯 : Set (X →L[ℝ] Y)} :
    IsCollectivelyLimited 𝒯 ↔ NormedSpace.IsLimited ℝ (pooledUnitBallImage 𝒯) :=
  Iff.rfl

lemma isCollectivelyLimited_def {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) :
    IsCollectivelyLimited 𝒯 = NormedSpace.IsLimited ℝ (pooledUnitBallImage 𝒯) :=
  propext isCollectivelyLimited_iff

lemma isCollectivelyLimited_singleton_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    IsCollectivelyLimited ({T} : Set (X →L[ℝ] Y)) ↔ IsLimitedOp T := by
  simp

lemma IsCollectivelyLimited.mem {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyLimited 𝒯) {T : X →L[ℝ] Y} (hT : T ∈ 𝒯) : IsLimitedOp T :=
  (isCollectivelyLimited_iff.mp h𝒯).subset
    (fun _ hy ↦ mem_pooledUnitBallImage_iff.mpr (let ⟨x, hx, hxy⟩ := hy; ⟨T, hT, x, hx, hxy⟩))

lemma IsCollectivelyLimited.isBounded {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyLimited 𝒯) : Bornology.IsBounded 𝒯 :=
  isBounded_pooledUnitBallImage_iff.mp (isCollectivelyLimited_iff.mp h𝒯).isBounded

/-- Collectively almost limited set of operators. -/
def IsCollectivelyAlmostLimited {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] (𝒯 : Set (X →L[ℝ] F)) : Prop :=
  IsAlmostLimitedSet (pooledUnitBallImage 𝒯)

@[simp]
lemma isCollectivelyAlmostLimited_iff {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] {𝒯 : Set (X →L[ℝ] F)} :
    IsCollectivelyAlmostLimited 𝒯 ↔ IsAlmostLimitedSet (pooledUnitBallImage 𝒯) :=
  Iff.rfl

lemma isCollectivelyAlmostLimited_def {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] (𝒯 : Set (X →L[ℝ] F)) :
    IsCollectivelyAlmostLimited 𝒯 = IsAlmostLimitedSet (pooledUnitBallImage 𝒯) :=
  propext isCollectivelyAlmostLimited_iff

lemma isCollectivelyAlmostLimited_singleton_iff {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] (T : X →L[ℝ] F) :
    IsCollectivelyAlmostLimited ({T} : Set (X →L[ℝ] F)) ↔ IsAlmostLimitedOp T := by
  simp

lemma IsCollectivelyAlmostLimited.mem {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] {𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyAlmostLimited 𝒯) {T : X →L[ℝ] F} (hT : T ∈ 𝒯) : IsAlmostLimitedOp T :=
  (isCollectivelyAlmostLimited_iff.mp h𝒯).subset
    (fun _ hy ↦ mem_pooledUnitBallImage_iff.mpr (let ⟨x, hx, hxy⟩ := hy; ⟨T, hT, x, hx, hxy⟩))

lemma IsCollectivelyAlmostLimited.isBounded {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] {𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyAlmostLimited 𝒯) : Bornology.IsBounded 𝒯 :=
  isBounded_pooledUnitBallImage_iff.mp (isCollectivelyAlmostLimited_iff.mp h𝒯).isBounded

/-- Collectively weakly compact set of operators. -/
def IsCollectivelyWeaklyCompact {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) : Prop :=
  IsRelWeaklyCompactSet (pooledUnitBallImage 𝒯)

@[simp]
lemma isCollectivelyWeaklyCompact_iff {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒯 : Set (X →L[ℝ] Y)} :
    IsCollectivelyWeaklyCompact 𝒯 ↔ IsRelWeaklyCompactSet (pooledUnitBallImage 𝒯) :=
  Iff.rfl

lemma isCollectivelyWeaklyCompact_def {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) :
    IsCollectivelyWeaklyCompact 𝒯 = IsRelWeaklyCompactSet (pooledUnitBallImage 𝒯) :=
  propext isCollectivelyWeaklyCompact_iff

lemma isCollectivelyWeaklyCompact_singleton_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    IsCollectivelyWeaklyCompact ({T} : Set (X →L[ℝ] Y)) ↔ T.IsWeaklyCompact := by
  simp [ContinuousLinearMap.isWeaklyCompact_def]

lemma IsCollectivelyWeaklyCompact.mem {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyWeaklyCompact 𝒯) {T : X →L[ℝ] Y} (hT : T ∈ 𝒯) :
    T.IsWeaklyCompact := by
  rw [← isCollectivelyWeaklyCompact_singleton_iff]
  exact (isCollectivelyWeaklyCompact_iff.mp h𝒯).subset
    (pooledUnitBallImage_mono (singleton_subset_iff.mpr hT))

lemma IsCollectivelyWeaklyCompact.isBounded {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyWeaklyCompact 𝒯) : Bornology.IsBounded 𝒯 :=
  isBounded_pooledUnitBallImage_iff.mp (isCollectivelyWeaklyCompact_iff.mp h𝒯).isBounded

/-- Collectively L-weakly compact set of operators. -/
def IsCollectivelyLwc {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] (𝒯 : Set (X →L[ℝ] F)) : Prop :=
  IsLwcBoundedSet (pooledUnitBallImage 𝒯)

@[simp]
lemma isCollectivelyLwc_iff {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] {𝒯 : Set (X →L[ℝ] F)} :
    IsCollectivelyLwc 𝒯 ↔ IsLwcBoundedSet (pooledUnitBallImage 𝒯) :=
  Iff.rfl

lemma isCollectivelyLwc_def {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] (𝒯 : Set (X →L[ℝ] F)) :
    IsCollectivelyLwc 𝒯 = IsLwcBoundedSet (pooledUnitBallImage 𝒯) :=
  propext isCollectivelyLwc_iff

lemma isCollectivelyLwc_singleton_iff {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] (T : X →L[ℝ] F) :
    IsCollectivelyLwc ({T} : Set (X →L[ℝ] F)) ↔ ContinuousLinearMap.IsLwcOp T := by
  rw [isCollectivelyLwc_iff, isLwcBoundedSet_iff, pooledUnitBallImage_singleton,
    ContinuousLinearMap.isLwcOp_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨T.lipschitzWith.isBounded_image isBounded_closedBall, h⟩⟩

lemma IsCollectivelyLwc.mem {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] {𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyLwc 𝒯) {T : X →L[ℝ] F} (hT : T ∈ 𝒯) :
    ContinuousLinearMap.IsLwcOp T := by
  rw [← isCollectivelyLwc_singleton_iff]
  exact (isCollectivelyLwc_iff.mp h𝒯).subset
    (pooledUnitBallImage_mono (singleton_subset_iff.mpr hT))

lemma IsCollectivelyLwc.isBounded {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] {𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyLwc 𝒯) : Bornology.IsBounded 𝒯 :=
  isBounded_pooledUnitBallImage_iff.mp (isCollectivelyLwc_iff.mp h𝒯).isBounded

lemma isCollectivelyCompact_iff_pooledUnitBallImage {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (X →L[ℝ] Y)) :
    ContinuousLinearMap.IsCollectivelyCompact 𝒯 ↔ TotallyBounded (pooledUnitBallImage 𝒯) := by
  rw [ContinuousLinearMap.isCollectivelyCompact_iff, pooledUnitBallImage_def]

lemma isCompact_closure_pooledUnitBallImage_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (𝒯 : Set (X →L[ℝ] Y)) :
    IsCompact (_root_.closure (pooledUnitBallImage 𝒯)) ↔
      ContinuousLinearMap.IsCollectivelyCompact 𝒯 := by
  rw [isCollectivelyCompact_iff_pooledUnitBallImage]
  exact ⟨fun h ↦ h.totallyBounded.subset _root_.subset_closure,
    fun h ↦ h.closure.isCompact_of_isClosed isClosed_closure⟩

end CollectiveOperators

/-! ### Collectively M-Weakly Compact Sets -/

section CollectivelyMwc

variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bounded subset `𝒯` of `L(E, Y)` is *collectively M-weakly compact* if
`lim_{n → ∞} sup_{T ∈ 𝒯} ‖T x_n‖ = 0` holds for every norm-bounded disjoint sequence `(x_n)`
of `E`. -/
def IsCollectivelyMwc (𝒯 : Set (E →L[ℝ] Y)) : Prop :=
  Bornology.IsBounded 𝒯 ∧
    ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
      (∀ m n, m ≠ n → VectorLattice.Disjoint (x m) (x n)) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ T ∈ 𝒯, ‖T (x n)‖ < ε

@[simp]
lemma isCollectivelyMwc_iff {𝒯 : Set (E →L[ℝ] Y)} :
    IsCollectivelyMwc 𝒯 ↔
      Bornology.IsBounded 𝒯 ∧
        ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
          (∀ m n, m ≠ n → VectorLattice.Disjoint (x m) (x n)) →
          ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ T ∈ 𝒯, ‖T (x n)‖ < ε :=
  Iff.rfl

lemma isCollectivelyMwc_def (𝒯 : Set (E →L[ℝ] Y)) :
    IsCollectivelyMwc 𝒯 =
      (Bornology.IsBounded 𝒯 ∧
        ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
          (∀ m n, m ≠ n → VectorLattice.Disjoint (x m) (x n)) →
          ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ T ∈ 𝒯, ‖T (x n)‖ < ε) :=
  propext isCollectivelyMwc_iff

lemma isCollectivelyMwc_iff_tendsto_sSup {𝒯 : Set (E →L[ℝ] Y)} (h𝒯ne : 𝒯.Nonempty) :
    IsCollectivelyMwc 𝒯 ↔
      Bornology.IsBounded 𝒯 ∧
        ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
          (∀ m n, m ≠ n → VectorLattice.Disjoint (x m) (x n)) →
          Tendsto (fun n ↦ sSup ((fun T : E →L[ℝ] Y ↦ ‖T (x n)‖) '' 𝒯)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨hbdd, h⟩
    refine ⟨hbdd, fun x hxbdd hdisj ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := h x hxbdd hdisj (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnonneg : 0 ≤ sSup ((fun T : E →L[ℝ] Y ↦ ‖T (x n)‖) '' 𝒯) := by
      obtain ⟨T₀, hT₀⟩ := h𝒯ne
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
      refine le_trans (norm_nonneg (T₀ (x n))) (le_csSup ⟨max M 0 * ‖x n‖, ?_⟩ ⟨T₀, hT₀, rfl⟩)
      rintro _ ⟨T, hT, rfl⟩
      exact (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hM T hT).trans (le_max_left M 0)) (norm_nonneg _))
    have hle : sSup ((fun T : E →L[ℝ] Y ↦ ‖T (x n)‖) '' 𝒯) ≤ ε / 2 :=
      csSup_le (h𝒯ne.image _) fun _ ⟨T, hT, hTeq⟩ ↦ hTeq ▸ (hN n hn T hT).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hle.trans_lt (half_lt_self hε)
  · rintro ⟨hbdd, h⟩
    refine ⟨hbdd, fun x hxbdd hdisj ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h x hxbdd hdisj) ε hε
    refine ⟨N, fun n hn T hT ↦ ?_⟩
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hbdd_set : BddAbove ((fun T : E →L[ℝ] Y ↦ ‖T (x n)‖) '' 𝒯) := by
      refine ⟨max M 0 * ‖x n‖, ?_⟩
      rintro _ ⟨S, hS, rfl⟩
      exact (S.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hM S hS).trans (le_max_left M 0)) (norm_nonneg _))
    have hmem_le := le_csSup hbdd_set ⟨T, hT, rfl⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (norm_nonneg _) hmem_le)] at hdist
    exact hmem_le.trans_lt hdist

/-- Equivalent closed-unit-ball characterization of `IsCollectivelyMwc`. -/
lemma isCollectivelyMwc_iff_closedBall [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {𝒯 : Set (E →L[ℝ] Y)} :
    IsCollectivelyMwc 𝒯 ↔
      Bornology.IsBounded 𝒯 ∧
        ∀ x : ℕ → E, (∀ n, x n ∈ Metric.closedBall 0 1) →
          (∀ m n, m ≠ n → VectorLattice.Disjoint (x m) (x n)) →
          ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ T ∈ 𝒯, ‖T (x n)‖ < ε := by
  constructor
  · intro ⟨hbdd, h⟩
    refine ⟨hbdd, fun x hx hdisj ε hε ↦ h x ?_ hdisj ε hε⟩
    exact (isBounded_closedBall (x := (0 : E)) (r := 1)).subset
      (by rintro _ ⟨n, rfl⟩; exact hx n)
  · intro ⟨hbdd, h⟩
    refine ⟨hbdd, fun x hxbdd hdisj ε hε ↦ ?_⟩
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hxbdd
    let R : ℝ := max R₀ 1
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    let x' : ℕ → E := fun n ↦ R⁻¹ • x n
    have hx'ball : ∀ n, x' n ∈ Metric.closedBall 0 1 := fun n ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le),
        inv_mul_le_iff₀ hRpos, mul_one]
      exact (hR₀ (x n) (mem_range_self n)).trans (le_max_left R₀ 1)
    have hx'disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (x' m) (x' n) := fun m n hmn ↦
      VectorLattice.disjoint_smul_left _ (VectorLattice.disjoint_smul_right _ (hdisj m n hmn))
    obtain ⟨N, hN⟩ := h x' hx'ball hx'disj (ε / R) (div_pos hε hRpos)
    refine ⟨N, fun n hn T hT ↦ ?_⟩
    have hlt := hN n hn T hT
    dsimp [x'] at hlt
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le),
      inv_mul_lt_iff₀ hRpos] at hlt
    rwa [mul_div_cancel₀ ε hRpos.ne'] at hlt

lemma IsCollectivelyMwc.subset {𝒮 𝒯 : Set (E →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyMwc 𝒯) (hsub : 𝒮 ⊆ 𝒯) : IsCollectivelyMwc 𝒮 :=
  ⟨h𝒯.1.subset hsub, fun x hxbdd hdisj ε hε ↦
    let ⟨N, hN⟩ := h𝒯.2 x hxbdd hdisj ε hε
    ⟨N, fun n hn T hT ↦ hN n hn T (hsub hT)⟩⟩

end CollectivelyMwc

/-! ### Dual Operators, Positivity, Domination, and `|σ|(F, F')`-Total Boundedness -/

section DualOps

/-- Adjoint of `T : X →L[ℝ] F` viewed on the Banach lattice dual
`OrderedDual F →L[ℝ] StrongDual ℝ X`. -/
noncomputable def dualOpCodom {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (T : X →L[ℝ] F) : OrderedDual F →L[ℝ] StrongDual ℝ X :=
  (T.precomp ℝ).comp OrderedDual.ofOrderedDual.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
lemma dualOpCodom_apply {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (T : X →L[ℝ] F) (f : OrderedDual F) (x : X) :
    dualOpCodom T f x = OrderedDual.ofOrderedDual f (T x) := by
  rw [dualOpCodom.eq_1]
  rfl

lemma norm_dualOpCodom {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (T : X →L[ℝ] F) : ‖dualOpCodom T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg f))
      fun x ↦ ?_
    calc ‖dualOpCodom T f x‖ = ‖OrderedDual.ofOrderedDual f (T x)‖ := by rw [dualOpCodom_apply]
      _ ≤ ‖OrderedDual.ofOrderedDual f‖ * ‖T x‖ := (OrderedDual.ofOrderedDual f).le_opNorm (T x)
      _ = ‖f‖ * ‖T x‖ := by rw [OrderedDual.norm_ofOrderedDual]
      _ ≤ ‖f‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg f)
      _ = ‖T‖ * ‖f‖ * ‖x‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (dualOpCodom T)) fun x ↦ ?_
    by_cases hx0 : ‖T x‖ = 0
    · rw [hx0]; positivity
    · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ (T x) hx0
      let f : OrderedDual F := OrderedDual.toOrderedDual g
      have hfnorm : ‖f‖ = 1 := by simpa [f, OrderedDual.norm_toOrderedDual] using hg1
      calc ‖T x‖ = ‖g (T x)‖ := by
            rw [hgx, RCLike.ofReal_real_eq_id, id_eq, Real.norm_of_nonneg (norm_nonneg _)]
        _ = ‖dualOpCodom T f x‖ := by simp [dualOpCodom_apply, f]
        _ ≤ ‖dualOpCodom T f‖ * ‖x‖ := (dualOpCodom T f).le_opNorm x
        _ ≤ (‖dualOpCodom T‖ * ‖f‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right ((dualOpCodom T).le_opNorm f) (norm_nonneg x)
        _ = ‖dualOpCodom T‖ * ‖x‖ := by rw [hfnorm, mul_one]

/-- Adjoint of `T : E →L[ℝ] Y` viewed as `StrongDual ℝ Y →L[ℝ] OrderedDual E`. -/
noncomputable def dualOpDom {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : E →L[ℝ] Y) : StrongDual ℝ Y →L[ℝ] OrderedDual E :=
  OrderedDual.toOrderedDual.toContinuousLinearEquiv.toContinuousLinearMap.comp (T.precomp ℝ)

@[simp]
lemma dualOpDom_apply {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : E →L[ℝ] Y) (g : StrongDual ℝ Y) (x : E) :
    OrderedDual.ofOrderedDual (dualOpDom T g) x = g (T x) := by
  rw [dualOpDom.eq_1]
  rfl

lemma norm_dualOpDom {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : E →L[ℝ] Y) : ‖dualOpDom T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun g ↦ ?_
    have hnorm_eq : ‖dualOpDom T g‖ = ‖(T.precomp ℝ) g‖ := by
      rw [← OrderedDual.norm_ofOrderedDual]
      rfl
    rw [hnorm_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg g))
      fun x ↦ ?_
    calc ‖g (T x)‖ ≤ ‖g‖ * ‖T x‖ := g.le_opNorm (T x)
      _ ≤ ‖g‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg g)
      _ = ‖T‖ * ‖g‖ * ‖x‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (dualOpDom T)) fun x ↦ ?_
    by_cases hx0 : ‖T x‖ = 0
    · rw [hx0]; positivity
    · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ (T x) hx0
      calc ‖T x‖ = ‖g (T x)‖ := by
            rw [hgx, RCLike.ofReal_real_eq_id, id_eq, Real.norm_of_nonneg (norm_nonneg _)]
        _ = ‖OrderedDual.ofOrderedDual (dualOpDom T g) x‖ := by simp [dualOpDom_apply]
        _ ≤ ‖OrderedDual.ofOrderedDual (dualOpDom T g)‖ * ‖x‖ :=
          (OrderedDual.ofOrderedDual (dualOpDom T g)).le_opNorm x
        _ = ‖dualOpDom T g‖ * ‖x‖ := by rw [OrderedDual.norm_ofOrderedDual]
        _ ≤ (‖dualOpDom T‖ * ‖g‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right ((dualOpDom T).le_opNorm g) (norm_nonneg x)
        _ = ‖dualOpDom T‖ * ‖x‖ := by rw [hg1, mul_one]

end DualOps

section Domination

/-- For a positive bounded linear operator `T : E →L[ℝ] F` between real normed lattices,
`|T x| ≤ T |x|` for every `x : E`. -/
lemma abs_apply_le_of_isPositiveLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    {T : E →L[ℝ] F} (hT : IsPositiveLinearMap T) (x : E) :
    |T x| ≤ T |x| := by
  have h1 : T x ≤ T |x| := by
    have := hT (sub_nonneg.mpr (le_abs_self x))
    rw [map_sub] at this
    exact sub_nonneg.mp this
  have h2 : -T x ≤ T |x| := by
    have := hT (sub_nonneg.mpr (neg_le_abs x))
    rw [map_sub, map_neg] at this
    simpa [sub_eq_add_neg, neg_neg] using sub_nonneg.mp this
  exact abs_le'.mpr ⟨h1, h2⟩

/-- Pointwise cone order `S ≤ T` on operators (`∀ x ≥ 0, S x ≤ T x`). -/
def IsOpLe {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Preorder F] [Module ℝ F]
    (S T : E →L[ℝ] F) : Prop :=
  ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x

@[simp]
lemma isOpLe_iff {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Preorder F] [Module ℝ F]
    {S T : E →L[ℝ] F} :
    IsOpLe S T ↔ ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x :=
  Iff.rfl

lemma isOpLe_def {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Preorder F] [Module ℝ F]
    (S T : E →L[ℝ] F) :
    IsOpLe S T = ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x :=
  propext isOpLe_iff

/-- For `𝒮, 𝒯 ⊆ L_+(E, F)`, `𝒮` is *dominated by* `𝒯` if every operator in `𝒮` and `𝒯` is
positive (`IsPositiveLinearMap`) and for each `S ∈ 𝒮` there exists `T ∈ 𝒯` with `S ≤ T` on
`E_+`. -/
def IsDominatedBy {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Preorder F] [Module ℝ F]
    (𝒮 𝒯 : Set (E →L[ℝ] F)) : Prop :=
  (∀ S ∈ 𝒮, IsPositiveLinearMap S) ∧ (∀ T ∈ 𝒯, IsPositiveLinearMap T) ∧
    ∀ S ∈ 𝒮, ∃ T ∈ 𝒯, IsOpLe S T

@[simp]
lemma isDominatedBy_iff {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Preorder F] [Module ℝ F]
    {𝒮 𝒯 : Set (E →L[ℝ] F)} :
    IsDominatedBy 𝒮 𝒯 ↔
      (∀ S ∈ 𝒮, IsPositiveLinearMap S) ∧ (∀ T ∈ 𝒯, IsPositiveLinearMap T) ∧
        ∀ S ∈ 𝒮, ∃ T ∈ 𝒯, IsOpLe S T :=
  Iff.rfl

lemma isDominatedBy_def {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Preorder F] [Module ℝ F]
    (𝒮 𝒯 : Set (E →L[ℝ] F)) :
    IsDominatedBy 𝒮 𝒯 =
      ((∀ S ∈ 𝒮, IsPositiveLinearMap S) ∧ (∀ T ∈ 𝒯, IsPositiveLinearMap T) ∧
        ∀ S ∈ 𝒮, ∃ T ∈ 𝒯, IsOpLe S T) :=
  propext isDominatedBy_iff

/-- `|σ|(F, F')`-total boundedness of a set `A ⊆ F`: for every `0 ≤ f : OrderedDual F` and
`ε > 0`, `A` is covered by finitely many `p_f`-balls of radius `ε` where `p_f(y) = f(|y|)`. -/
def IsAbsWeakTotallyBounded {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] (A : Set F) : Prop :=
  ∀ f : OrderedDual F, 0 ≤ f → ∀ ε > 0,
    ∃ t : Finset F, ∀ y ∈ A, ∃ z ∈ t, OrderedDual.ofOrderedDual f |y - z| < ε

@[simp]
lemma isAbsWeakTotallyBounded_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] {A : Set F} :
    IsAbsWeakTotallyBounded A ↔
      ∀ f : OrderedDual F, 0 ≤ f → ∀ ε > 0,
        ∃ t : Finset F, ∀ y ∈ A, ∃ z ∈ t, OrderedDual.ofOrderedDual f |y - z| < ε :=
  Iff.rfl

lemma isAbsWeakTotallyBounded_def {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] (A : Set F) :
    IsAbsWeakTotallyBounded A =
      (∀ f : OrderedDual F, 0 ≤ f → ∀ ε > 0,
        ∃ t : Finset F, ∀ y ∈ A, ∃ z ∈ t, OrderedDual.ofOrderedDual f |y - z| < ε) :=
  propext isAbsWeakTotallyBounded_iff

lemma isAbsWeakTotallyBounded_of_totallyBounded {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {A : Set F} (hA : TotallyBounded A) : IsAbsWeakTotallyBounded A := by
  intro f _ ε hε
  by_cases hf0 : ‖f‖ = 0
  · rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, _⟩
    · exact ⟨∅, fun _ h ↦ h.elim⟩
    · refine ⟨{y₀}, fun y _ ↦ ⟨y₀, Finset.mem_singleton_self _, ?_⟩⟩
      have h0 : OrderedDual.ofOrderedDual f = 0 := by
        rw [← OrderedDual.norm_ofOrderedDual] at hf0
        exact norm_eq_zero.mp hf0
      simpa [h0] using hε
  · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp hA (ε / ‖f‖) (div_pos hε hfpos)
    refine ⟨htfin.toFinset, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (htcov hy)
    refine ⟨z, htfin.mem_toFinset.mpr hz, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hyz
    calc OrderedDual.ofOrderedDual f |y - z|
        ≤ ‖OrderedDual.ofOrderedDual f‖ * ‖|y - z|‖ :=
          (Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual f).le_opNorm _)
      _ = ‖f‖ * ‖y - z‖ := by rw [OrderedDual.norm_ofOrderedDual, norm_abs_eq_norm]
      _ < ‖f‖ * (ε / ‖f‖) := mul_lt_mul_of_pos_left hyz hfpos
      _ = ε := mul_div_cancel₀ ε hfpos.ne'

end Domination

end Papers.arxiv_2407_10455

end
