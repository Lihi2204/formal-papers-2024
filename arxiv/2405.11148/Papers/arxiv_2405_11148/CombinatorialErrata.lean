module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11148.DualComparison
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.UnitInterval

import PaperLib.Dynamics.Circle.OrderCocycle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Section 3–4 Combinatorial and Corollary 4.10 Errata Counterexamples

Compiling genuine-carrier counterexamples inside `Papers.arxiv_2405_11148` on locally compact
Polish metric spaces satisfying **all** standing Section 3–4 hypotheses (`IsClosed G` in SOT,
`IsLocallyEquicontinuous`, nowhere-dense `G`-orbits, countable SOT-dense `G' ≤ G`, dense sequence
`t₀ : ℕ → X` with pairwise disjoint `ptOrbitClosure G (t₀ p)`, `1 < C ≤ 11 / 10`, strictly
decreasing `lam` in `(1, C)` tending to `1`, and `IsCombinatorialMap G G' t₀ C lam L b c`) for two
Section 3–4 statement oversights documented in `README.md#formalization-notes`:

1. **Incompatibility of literal `\label{l:bmap}` (1) with orbit-closure invariance
   (`arXiv:2405.11148v1`, Sec. 3, L653 vs. L712)**:
   On `OrbitSheetPoint := SheetThree × ℝ × UnitAddCircle × unitInterval` with the SOT-closed
   discrete locally equicontinuous group `orbitSheetGroup ≃ ℤ` acting on sheet `0` by `n • √2`,
   on sheet `1` by `n • (1 / 2)`, and on sheet `2` by `m ↦ m + n` (`G' = ⊤`), two pairs `t, s ∈ N`
   satisfy `orbitClosure G s = orbitClosure G t` while `¬ ∃ g : G, tupleAct g.1 t = s`; hence no
   map `b` can simultaneously satisfy literal item (1) and `[t] = [s] → b(t) = b(s)`
   (`exists_orbitClosure_eq_not_tupleAct_on_polish`).
2. **Necessity of `IsAlmostEquiv G t s` in `\label{c:norms on the dual}` `"Moreover"`
   (`arXiv:2405.11148v1`, Sec. 4, L1442)**:
   On `ℝ` with the SOT-closed discrete integer-translation group `intTransGroup` (`G' = ⊤`), a
   valid `IsCombinatorialMap` of the exact `L ^ k` form and two triples `t, s ∈ N` (`n = 2`)
   satisfy `orbitClosure G t ≠ orbitClosure G s` yet `aVec lam b 0 t = aVec lam b 0 s` (and
   equal dual norms for all `β ∈ [4 / 5, 1]^3`) (`exists_not_aVec_injective_without_almostEquiv`).

(The comparison and `(p, q, ε)`-exceptional counterexample is formalized in
`ComparisonErrata.lean`.)

## Source correspondence

- `\label{l:bmap}` (`arXiv:2405.11148v1`, Sec. 3, L653):
  `exists_orbitClosure_eq_not_tupleAct_on_polish`.
- `\label{c:norms on the dual}` (`arXiv:2405.11148v1`, Sec. 4, L1442):
  `exists_not_aVec_injective_without_almostEquiv`.

## Formalization Notes

Documents and proves the counterexamples for items #4 and #5 of `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace UniformSpace
open scoped Topology Uniformity ZeroAtInfty ZeroAtInftyContinuousMap

/-! ### Shared standing sequence `stdLam` and metric helpers -/

section SharedHelpers

/-- Concrete strictly decreasing sequence `stdLam j = 1 + 1 / (40 * (j + 1))` in `(1, 41 / 40]`
converging to `1`, with `C = 11 / 10`. -/
noncomputable def stdLam (j : ℕ) : ℝ := 1 + 1 / (40 * ((j : ℝ) + 1))

lemma stdLam_strictAnti : StrictAnti stdLam := fun i j hij ↦ by
  unfold stdLam; simp only [add_lt_add_iff_left]
  exact div_lt_div_of_pos_left one_pos (by positivity) (by gcongr)

lemma stdLam_tendsto : Tendsto stdLam atTop (𝓝 1) := by
  unfold stdLam
  have h1 : Tendsto (fun j : ℕ ↦ 40 * ((j : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop h1)

lemma stdLam_bounds (j : ℕ) : 1 < stdLam j ∧ stdLam j ≤ 11 / 10 := by
  unfold stdLam
  have hj : (40 : ℝ) ≤ 40 * ((j : ℝ) + 1) := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hdiv : 1 / (40 * ((j : ℝ) + 1)) ≤ 1 / 40 :=
    one_div_le_one_div_of_le (by norm_num) hj
  exact ⟨by linarith [show 0 < 1 / (40 * ((j : ℝ) + 1)) by positivity], by linarith⟩

lemma stdLam_zero_lt : stdLam 0 < (11 / 10 : ℝ) := by unfold stdLam; norm_num

lemma stdLam_nn (j : ℕ) : 0 ≤ stdLam j := le_trans zero_le_one (stdLam_bounds j).1.le

lemma stdLam_ne (j : ℕ) : stdLam j ≠ 0 := (lt_trans zero_lt_one (stdLam_bounds j).1).ne'

/-- Any subgroup of `LatticeIsometry C₀(X, ℝ)` whose underlying homeomorphisms are metric
isometries is locally equicontinuous on `X`. -/
lemma isLocallyEquicontinuous_of_forall_isometry {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hiso : ∀ g : G, Isometry (g.1.latticeHomeomorph : X → X)) :
    IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)) := by
  rw [isLocallyEquicontinuous_iff_metric]
  exact fun _ _ ε hε ↦ ⟨ε, hε, fun x _ y _ hxy g ↦ by rwa [(hiso g).dist_eq]⟩

lemma unitInterval_exists_near_ne (y : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' : unitInterval, y' ≠ y ∧ dist y' y < ε := by
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  by_cases hy : (y : ℝ) ≤ 1 / 2
  · let y' : unitInterval := ⟨(y : ℝ) + δ, ⟨by linarith [y.2.1], by
      have : δ ≤ 1 / 4 := min_le_right _ _; linarith⟩⟩
    refine ⟨y', fun h ↦ by have := congrArg Subtype.val h; dsimp [y'] at this; linarith, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    simp only [y', add_sub_cancel_left, abs_of_pos hδ]; exact this
  · push Not at hy
    let y' : unitInterval := ⟨(y : ℝ) - δ, ⟨by
      have : δ ≤ 1 / 4 := min_le_right _ _; linarith, by linarith [y.2.2]⟩⟩
    refine ⟨y', fun h ↦ by have := congrArg Subtype.val h; dsimp [y'] at this; linarith, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hneg : (y : ℝ) - δ - (y : ℝ) = -δ := by ring
    rw [show (y' : ℝ) - (y : ℝ) = -δ from hneg, abs_neg, abs_of_pos hδ]; exact this

/-- Permuting `u₀ : ℕ → X` by sending `0 ↦ m₀` and `1 ↦ m₁` (`m₀ ≠ m₁`). -/
noncomputable def permTwo {m₀ m₁ : ℕ} (_ : m₀ ≠ m₁) : ℕ ≃ ℕ :=
  let a := Equiv.swap 0 m₀
  let b := Equiv.swap 1 (a.symm m₁)
  b.trans a

lemma permTwo_zero {m₀ m₁ : ℕ} (hne : m₀ ≠ m₁) : permTwo hne 0 = m₀ := by
  let a := Equiv.swap 0 m₀
  have h01 : (0 : ℕ) ≠ 1 := zero_ne_one
  have h0a : (0 : ℕ) ≠ a.symm m₁ := fun h ↦ by
    have h' := congrArg a h
    rw [Equiv.apply_symm_apply] at h'
    exact hne (by simpa [a] using h')
  change a ((Equiv.swap 1 (a.symm m₁)) 0) = m₀
  rw [Equiv.swap_apply_of_ne_of_ne h01 h0a]
  simp [a]

lemma permTwo_one {m₀ m₁ : ℕ} (hne : m₀ ≠ m₁) : permTwo hne 1 = m₁ := by
  change (Equiv.swap 0 m₀) ((Equiv.swap 1 ((Equiv.swap 0 m₀).symm m₁)) 1) = m₁
  rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- Permuting `u₀ : ℕ → X` to place distinct indices `m₀, m₁, m₂` at `0, 1, 2`. -/
noncomputable def permThree {m₀ m₁ m₂ : ℕ} (h01 : m₀ ≠ m₁) (_ : m₀ ≠ m₂) (_ : m₁ ≠ m₂) :
    ℕ ≃ ℕ :=
  let p := permTwo h01
  let c := Equiv.swap 2 (p.symm m₂)
  c.trans p

lemma permThree_zero {m₀ m₁ m₂ : ℕ} (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂) (_ : m₁ ≠ m₂) :
    permThree h01 h02 (‹m₁ ≠ m₂›) 0 = m₀ := by
  let p := permTwo h01
  have h02' : (0 : ℕ) ≠ 2 := by omega
  have h0p : (0 : ℕ) ≠ p.symm m₂ := fun h ↦
    h02 (by rw [← permTwo_zero h01]; exact (congrArg p h).trans (p.apply_symm_apply m₂))
  change p (Equiv.swap 2 (p.symm m₂) 0) = m₀
  rw [Equiv.swap_apply_of_ne_of_ne h02' h0p, permTwo_zero h01]

lemma permThree_one {m₀ m₁ m₂ : ℕ} (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂) (h12 : m₁ ≠ m₂) :
    permThree h01 h02 h12 1 = m₁ := by
  let p := permTwo h01
  have h12' : (1 : ℕ) ≠ 2 := by omega
  have h1p : (1 : ℕ) ≠ p.symm m₂ := fun h ↦
    h12 (by rw [← permTwo_one h01]; exact (congrArg p h).trans (p.apply_symm_apply m₂))
  change p (Equiv.swap 2 (p.symm m₂) 1) = m₁
  rw [Equiv.swap_apply_of_ne_of_ne h12' h1p, permTwo_one h01]

lemma permThree_two {m₀ m₁ m₂ : ℕ} (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂) (h12 : m₁ ≠ m₂) :
    permThree h01 h02 h12 2 = m₂ := by
  change (permTwo h01) (Equiv.swap 2 ((permTwo h01).symm m₂) 2) = m₂
  rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

end SharedHelpers

/-! ### 1. Lemma 3.3(1): `orbitClosure G s = orbitClosure G t` without `∃ g ∈ G, g t = s` -/

section OrbitVsClosureCounterexample

/-- Closed 3-point discrete subspace `{0, 1, 2} ⊆ ℝ` with inherited canonical `MetricSpace`,
`CompactSpace`, and `PolishSpace`. -/
abbrev SheetThree : Type := ({(0 : ℝ), 1, 2} : Set ℝ)

namespace SheetThree

scoped instance instCompactSheetThree : CompactSpace SheetThree :=
  isCompact_iff_compactSpace.mp ({(0 : ℝ), 1, 2} : Set ℝ).toFinite.isCompact

scoped instance instPolishSheetThree : PolishSpace SheetThree :=
  (({(0 : ℝ), 1, 2} : Set ℝ).toFinite.isClosed).polishSpace

end SheetThree

open scoped SheetThree

/-- Locally compact Polish metric space `SheetThree × ℝ × UnitAddCircle × unitInterval` for the
orbit vs. orbit-closure counterexample. -/
abbrev OrbitSheetPoint : Type := SheetThree × ℝ × UnitAddCircle × unitInterval

local instance instLocallyCompactOrbitSheet : LocallyCompactSpace OrbitSheetPoint := by
  have : LocallyCompactSpace (UnitAddCircle × unitInterval) := inferInstance
  have : LocallyCompactSpace (ℝ × UnitAddCircle × unitInterval) := inferInstance
  infer_instance

local instance instPolishOrbitSheet : PolishSpace OrbitSheetPoint := by
  have : PolishSpace unitInterval := (isClosed_Icc : IsClosed (unitInterval : Set ℝ)).polishSpace
  infer_instance

lemma sheetThree_val_eq {a b : SheetThree} (h : dist a b < 1) : a = b := by
  rw [Subtype.dist_eq, Real.dist_eq] at h
  rcases a with ⟨va, ha⟩; rcases b with ⟨vb, hb⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | rfl | (exfalso; norm_num at h)

lemma isOpen_sheetThree_singleton (s : SheetThree) : IsOpen ({s} : Set SheetThree) := by
  have h : ({s} : Set SheetThree) = Metric.ball s 1 := by
    ext x
    simp only [Set.mem_singleton_iff, Metric.mem_ball]
    refine ⟨fun hx ↦ ?_, fun hx ↦ sheetThree_val_eq hx⟩
    subst hx
    rw [dist_self]
    exact one_pos
  rw [h]
  exact Metric.isOpen_ball

/-- Homeomorphism of `OrbitSheetPoint` for `n : ℤ`:
- sheet `0`: `(0, x, z, y) ↦ (0, x, z + n • √2, y)`;
- sheet `1`: `(1, x, z, y) ↦ (1, x, z + n • (1 / 2), y)`;
- sheet `2`: `(2, x, z, y) ↦ (2, x + n, z, y)`. -/
noncomputable def orbitSheetHomeo (n : ℤ) : OrbitSheetPoint ≃ₜ OrbitSheetPoint where
  toFun p :=
    (p.1,
      if (p.1 : ℝ) = 2 then p.2.1 + (n : ℝ) else p.2.1,
      if (p.1 : ℝ) = 0 then p.2.2.1 + n • ((√2 : ℝ) : UnitAddCircle)
      else if (p.1 : ℝ) = 1 then p.2.2.1 + n • ((1 / 2 : ℝ) : UnitAddCircle)
      else p.2.2.1,
      p.2.2.2)
  invFun p :=
    (p.1,
      if (p.1 : ℝ) = 2 then p.2.1 - (n : ℝ) else p.2.1,
      if (p.1 : ℝ) = 0 then p.2.2.1 - n • ((√2 : ℝ) : UnitAddCircle)
      else if (p.1 : ℝ) = 1 then p.2.2.1 - n • ((1 / 2 : ℝ) : UnitAddCircle)
      else p.2.2.1,
      p.2.2.2)
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, x, z, y⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl <;> simp
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, x, z, y⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl <;> simp
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
    · refine continuous_iff_continuousAt.mpr fun p ↦ ?_
      have hopen : IsOpen ({q : OrbitSheetPoint | q.1 = p.1}) :=
        (isOpen_sheetThree_singleton p.1).preimage continuous_fst
      by_cases h2 : (p.1 : ℝ) = 2
      · refine ContinuousAt.congr_of_eventuallyEq
          ((continuous_fst.comp continuous_snd).add (continuous_const (y := (n : ℝ)))).continuousAt
          (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
        simp [hq, h2]
      · refine ContinuousAt.congr_of_eventuallyEq
          (continuous_fst.comp continuous_snd).continuousAt
          (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
        simp [hq, h2]
    · refine continuous_iff_continuousAt.mpr fun p ↦ ?_
      have hopen : IsOpen ({q : OrbitSheetPoint | q.1 = p.1}) :=
        (isOpen_sheetThree_singleton p.1).preimage continuous_fst
      by_cases h0 : (p.1 : ℝ) = 0
      · refine ContinuousAt.congr_of_eventuallyEq
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).add
            (continuous_const (y := n • ((√2 : ℝ) : UnitAddCircle)))).continuousAt
          (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
        simp [hq, h0]
      · by_cases h1 : (p.1 : ℝ) = 1
        · refine ContinuousAt.congr_of_eventuallyEq
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).add
              (continuous_const (y := n • ((1 / 2 : ℝ) : UnitAddCircle)))).continuousAt
            (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
          simp [hq, h1]
        · refine ContinuousAt.congr_of_eventuallyEq
            (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
            (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
          simp [hq, h0, h1]
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)
  continuous_invFun := by
    refine continuous_fst.prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
    · refine continuous_iff_continuousAt.mpr fun p ↦ ?_
      have hopen : IsOpen ({q : OrbitSheetPoint | q.1 = p.1}) :=
        (isOpen_sheetThree_singleton p.1).preimage continuous_fst
      by_cases h2 : (p.1 : ℝ) = 2
      · refine ContinuousAt.congr_of_eventuallyEq
          ((continuous_fst.comp continuous_snd).sub (continuous_const (y := (n : ℝ)))).continuousAt
          (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
        simp [hq, h2]
      · refine ContinuousAt.congr_of_eventuallyEq
          (continuous_fst.comp continuous_snd).continuousAt
          (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
        simp [hq, h2]
    · refine continuous_iff_continuousAt.mpr fun p ↦ ?_
      have hopen : IsOpen ({q : OrbitSheetPoint | q.1 = p.1}) :=
        (isOpen_sheetThree_singleton p.1).preimage continuous_fst
      by_cases h0 : (p.1 : ℝ) = 0
      · refine ContinuousAt.congr_of_eventuallyEq
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
            (continuous_const (y := n • ((√2 : ℝ) : UnitAddCircle)))).continuousAt
          (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
        simp [hq, h0]
      · by_cases h1 : (p.1 : ℝ) = 1
        · refine ContinuousAt.congr_of_eventuallyEq
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
              (continuous_const (y := n • ((1 / 2 : ℝ) : UnitAddCircle)))).continuousAt
            (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
          simp [hq, h1]
        · refine ContinuousAt.congr_of_eventuallyEq
            (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
            (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun q (hq : q.1 = p.1) ↦ ?_)
          simp [hq, h0, h1]
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

private lemma orbitSheetHomeo_apply (n : ℤ) (p : OrbitSheetPoint) :
    orbitSheetHomeo n p =
      (p.1,
        if (p.1 : ℝ) = 2 then p.2.1 + (n : ℝ) else p.2.1,
        if (p.1 : ℝ) = 0 then p.2.2.1 + n • ((√2 : ℝ) : UnitAddCircle)
        else if (p.1 : ℝ) = 1 then p.2.2.1 + n • ((1 / 2 : ℝ) : UnitAddCircle)
        else p.2.2.1,
        p.2.2.2) := rfl

private lemma orbitSheetHomeo_zero : orbitSheetHomeo 0 = Homeomorph.refl OrbitSheetPoint := by
  ext ⟨⟨j, hj⟩, x, z, y⟩
  · rfl
  · simp [orbitSheetHomeo_apply]
  · simp [orbitSheetHomeo_apply]
  · rfl

private lemma orbitSheetHomeo_add (a b : ℤ) :
    orbitSheetHomeo (a + b) = (orbitSheetHomeo a).trans (orbitSheetHomeo b) := by
  ext ⟨⟨j, hj⟩, x, z, y⟩
  · rfl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl <;>
      simp [orbitSheetHomeo_apply, Int.cast_add, add_assoc]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl <;>
      simp [orbitSheetHomeo_apply, add_zsmul, add_assoc]
  · rfl

private lemma orbitSheetHomeo_dist_eq_of_fst_eq (n : ℤ) {p q : OrbitSheetPoint} (h : p.1 = q.1) :
    dist (orbitSheetHomeo n p) (orbitSheetHomeo n q) = dist p q := by
  rcases p with ⟨⟨j₁, hj₁⟩, x₁, z₁, y₁⟩; rcases q with ⟨⟨j₂, hj₂⟩, x₂, z₂, y₂⟩
  obtain rfl : j₁ = j₂ := Subtype.ext_iff.mp h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj₁
  rcases hj₁ with rfl | rfl | rfl
  · simp [orbitSheetHomeo_apply, Prod.dist_eq, dist_add_right]
  · simp [orbitSheetHomeo_apply, Prod.dist_eq, dist_add_right]
  · simp [orbitSheetHomeo_apply, Prod.dist_eq, Real.dist_eq]

/-- Group homomorphism `Multiplicative ℤ →* LatticeIsometry C₀(OrbitSheetPoint, ℝ)`. -/
noncomputable def orbitSheetHom :
    Multiplicative ℤ →* LatticeIsometry C₀(OrbitSheetPoint, ℝ) where
  toFun n := compHomeomorphLatticeIsometry (orbitSheetHomeo n.toAdd)
  map_one' := by ext f p; simp [orbitSheetHomeo_zero]
  map_mul' a b := by
    ext f p
    simp only [toAdd_mul, LatticeIsometry.mul_apply, compHomeomorphLatticeIsometry_apply]
    have hcomp : orbitSheetHomeo (a.toAdd + b.toAdd) p =
        orbitSheetHomeo b.toAdd (orbitSheetHomeo a.toAdd p) := by
      rw [orbitSheetHomeo_add a.toAdd b.toAdd]; rfl
    rw [hcomp]

/-- Subgroup `G ≤ LatticeIsometry C₀(OrbitSheetPoint, ℝ)` generated by `orbitSheetHom`. -/
noncomputable def orbitSheetGroup : Subgroup (LatticeIsometry C₀(OrbitSheetPoint, ℝ)) :=
  orbitSheetHom.range

private lemma isLocallyEquicontinuous_orbitSheetGroup :
    IsLocallyEquicontinuous (fun g : orbitSheetGroup ↦
      ((g : LatticeIsometry C₀(OrbitSheetPoint, ℝ)).latticeHomeomorph :
        OrbitSheetPoint → OrbitSheetPoint)) := by
  rw [isLocallyEquicontinuous_iff_metric]
  intro K _ ε hε
  refine ⟨min ε 1, lt_min hε one_pos, fun p _ q _ hpq ⟨_, n, rfl⟩ ↦ ?_⟩
  have hj : p.1 = q.1 :=
    sheetThree_val_eq ((le_max_left _ _).trans_lt (hpq.trans_le (min_le_right ε 1)))
  simp only [orbitSheetHom, MonoidHom.coe_mk, OneHom.coe_mk,
    LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry]
  rw [orbitSheetHomeo_dist_eq_of_fst_eq n.toAdd hj]
  exact hpq.trans_le (min_le_left ε 1)

private lemma isClosed_orbitSheetGroup :
    IsClosed (orbitSheetGroup : Set (LatticeIsometry C₀(OrbitSheetPoint, ℝ))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u T hu hT
  let s₂ : SheetThree := ⟨2, by simp⟩
  have hpt : Tendsto (fun k ↦ (u k).latticeHomeomorph (s₂, (0 : ℝ), 0, 0)) atTop
      (𝓝 (T.latticeHomeomorph (s₂, (0 : ℝ), 0, 0))) :=
    (continuous_latticeHomeomorph_eval (s₂, (0 : ℝ), 0, 0)).tendsto T |>.comp hT
  have h2 : Tendsto (fun k ↦ ((u k).latticeHomeomorph (s₂, (0 : ℝ), 0, 0)).2.1) atTop
      (𝓝 (T.latticeHomeomorph (s₂, (0 : ℝ), 0, 0)).2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hpt
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h2.cauchySeq (1 / 2) (by norm_num)
  have hconst : ∀ k ≥ N, u k = u N := fun k hk ↦ by
    obtain ⟨n₁, hn₁⟩ := hu k; obtain ⟨n₂, hn₂⟩ := hu N
    have hd := hN k hk N le_rfl
    rw [← hn₁, ← hn₂] at hd
    simp only [orbitSheetHom, MonoidHom.coe_mk, OneHom.coe_mk,
      LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, orbitSheetHomeo_apply,
      s₂, ↓reduceIte, zero_add, Real.dist_eq] at hd
    have hlt : |(n₁.toAdd - n₂.toAdd : ℤ)| < 1 := by
      exact_mod_cast (by simpa [← Int.cast_sub] using hd.trans (by norm_num : (1 / 2 : ℝ) < 1) :
        |((n₁.toAdd - n₂.toAdd : ℤ) : ℝ)| < 1)
    have hsub : n₁.toAdd - n₂.toAdd = 0 := by
      have h1 := (abs_lt.mp hlt).1; have h2 := (abs_lt.mp hlt).2; omega
    have heq_n : n₁ = n₂ := Multiplicative.toAdd.injective (sub_eq_zero.mp hsub)
    rw [← hn₁, ← hn₂, heq_n]
  exact tendsto_nhds_unique hT
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ (hconst k hk).symm⟩)) ▸
    hu N

private lemma isNowhereDense_orbitSheetGroup (x : OrbitSheetPoint) :
    IsNowhereDense (Set.range fun g : orbitSheetGroup ↦ g.1.latticeHomeomorph x) := by
  have hsub : (Set.range fun g : orbitSheetGroup ↦ g.1.latticeHomeomorph x) ⊆
      {q : OrbitSheetPoint | q.2.2.2 = x.2.2.2} := by
    rintro _ ⟨⟨_, n, rfl⟩, rfl⟩
    simp [orbitSheetHom, orbitSheetHomeo]
  have hclosed : IsClosed {q : OrbitSheetPoint | q.2.2.2 = x.2.2.2} :=
    isClosed_eq (continuous_snd.comp (continuous_snd.comp continuous_snd)) continuous_const
  refine IsNowhereDense.mono hsub ?_
  rw [IsNowhereDense, hclosed.closure_eq, interior_eq_empty_iff_dense_compl]
  rintro ⟨j, m, z, y⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y'', hy''_ne, hy''_d⟩ := unitInterval_exists_near_ne x.2.2.2 hε
  by_cases hy : y = x.2.2.2
  · subst hy
    refine ⟨(j, m, z, y''), hy''_ne, ?_⟩
    simpa [Prod.dist_eq, dist_comm, hε] using hy''_d
  · exact ⟨(j, m, z, y), hy, by simp [hε]⟩

private lemma odd_two_smul_half_eq (k : ℤ) :
    (2 * k + 1) • ((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [add_zsmul, one_zsmul, mul_comm 2 k, mul_zsmul]
  have h2 : (2 : ℤ) • ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [← QuotientAddGroup.mk_zsmul]; simp
  rw [h2, zsmul_zero, zero_add]

/-- On a locally compact Polish metric space `X`, there exist a SOT-closed locally equicontinuous
subgroup `G ≤ LatticeIsometry C₀(X, ℝ)` with nowhere-dense orbits, a countable SOT-dense subgroup
`G' ≤ G`, a dense sequence `t₀ : ℕ → X` with pairwise disjoint `ptOrbitClosure G (t₀ p)`, and two
length-`2` tuples `t, s ∈ N` (`IsNTuple G' t₀ 0 1`) such that `orbitClosure G s = orbitClosure G t`
while `¬ ∃ g : G, tupleAct g.1 t = s`. Consequently, no map `b` can simultaneously satisfy literal
item (1) (`b s = b t ↔ ∃ g : G, tupleAct g.1 s = t`) and orbit-closure invariance
(`orbitClosure G s = orbitClosure G t → b s = b t`). -/
theorem exists_orbitClosure_eq_not_tupleAct_on_polish :
    ∃ (X : Type) (_ : MetricSpace X) (_ : LocallyCompactSpace X) (_ : PolishSpace X)
      (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G) (t₀ : ℕ → X)
      (t s : Fin 2 → X),
      IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))) ∧
      (∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x)) ∧
      IsLocallyEquicontinuous
        (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)) ∧
      Countable G' ∧ Dense (G' : Set G) ∧
      DenseRange t₀ ∧
      (Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q))) ∧
      IsNTuple G' t₀ 0 1 t ∧ IsNTuple G' t₀ 0 1 s ∧
      orbitClosure G s = orbitClosure G t ∧
      (¬ ∃ g : G, tupleAct g.1 t = s) ∧
      (¬ ∃ b : (Fin 2 → X) → ℝ,
        (∀ u v, IsNTuple G' t₀ 0 1 u → IsNTuple G' t₀ 0 1 v →
          (b u = b v ↔ ∃ g : G, tupleAct g.1 u = v)) ∧
        (∀ u v, IsNTuple G' t₀ 0 1 u → IsNTuple G' t₀ 0 1 v →
          orbitClosure G u = orbitClosure G v → b u = b v)) := by
  let X := OrbitSheetPoint
  let G := orbitSheetGroup
  have hG_eq := isLocallyEquicontinuous_orbitSheetGroup
  have hG_count : Countable G := by
    have : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
    exact Set.countable_coe_iff.mpr (Set.countable_range orbitSheetHom)
  let G' : Subgroup G := ⊤
  have hG'_count : Countable G' := inferInstance
  have hG'_dense : Dense (G' : Set G) := by simp [G', dense_univ]
  let s₀ : SheetThree := ⟨0, by simp⟩
  let s₁ : SheetThree := ⟨1, by simp⟩
  have : Nonempty X := ⟨(s₀, (0 : ℝ), 0, 0)⟩
  obtain ⟨u₀, hu₀_dense, hu₀_disj⟩ :=
    exists_dense_seq_disjoint_orbitClosure G hG_eq isNowhereDense_orbitSheetGroup
  obtain ⟨_, ⟨hm₀_in, ⟨m₀, rfl⟩⟩⟩ := hu₀_dense.inter_open_nonempty {q : X | q.1 = s₀}
    ((isOpen_sheetThree_singleton s₀).preimage continuous_fst) ⟨(s₀, (0 : ℝ), 0, 0), rfl⟩
  obtain ⟨_, ⟨hm₁_in, ⟨m₁, rfl⟩⟩⟩ := hu₀_dense.inter_open_nonempty {q : X | q.1 = s₁}
    ((isOpen_sheetThree_singleton s₁).preimage continuous_fst) ⟨(s₁, (0 : ℝ), 0, 0), rfl⟩
  have hm_ne : m₀ ≠ m₁ := fun h ↦ by
    have h0 : (u₀ m₀).1 = s₀ := hm₀_in
    have h1 : (u₀ m₁).1 = s₁ := hm₁_in
    rw [h, h1] at h0
    have hval := congrArg Subtype.val h0
    norm_num [s₀, s₁] at hval
  let σ := permTwo hm_ne
  let t₀ : ℕ → X := u₀ ∘ σ
  have ht₀_dense : DenseRange t₀ := denseRange_iff_closure_range.mpr <| by
    rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]
    exact hu₀_dense.closure_range
  have ht₀_disj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)) :=
    fun p q hpq ↦ hu₀_disj (σ.injective.ne hpq)
  have ht0_fst : (t₀ 0).1 = s₀ := by
    change (u₀ (permTwo hm_ne 0)).1 = s₀
    rw [permTwo_zero hm_ne]; exact hm₀_in
  have ht1_fst : (t₀ 1).1 = s₁ := by
    change (u₀ (permTwo hm_ne 1)).1 = s₁
    rw [permTwo_one hm_ne]; exact hm₁_in
  let g₁ : G := ⟨orbitSheetHom (Multiplicative.ofAdd 1), ⟨Multiplicative.ofAdd 1, rfl⟩⟩
  let g₁' : G' := ⟨g₁, Subgroup.mem_top g₁⟩
  let t : Fin 2 → X := ![t₀ 0, t₀ 1]
  let s : Fin 2 → X := ![t₀ 0, g₁.1.latticeHomeomorph (t₀ 1)]
  have ht_nt : IsNTuple G' t₀ 0 1 t := ⟨le_rfl, fun k ↦ by
    fin_cases k <;> simpa [t] using self_mem_gPrimeOrbit G' _⟩
  have hs_nt : IsNTuple G' t₀ 0 1 s := ⟨le_rfl, fun k ↦ by
    fin_cases k
    · simpa [s] using self_mem_gPrimeOrbit G' (t₀ 0)
    · exact ⟨g₁', rfl⟩⟩
  have hs_mem : s ∈ orbitClosure G t := by
    rw [orbitClosure_def, Metric.mem_closure_iff]
    intro ε hε
    have hirr : Irrational (2 * √2) := irrational_sqrt_two.ratCast_mul (by norm_num : (2 : ℚ) ≠ 0)
    have hdense2 : DenseRange (fun k : ℤ ↦ k • (((2 * √2 : ℝ) : UnitAddCircle))) :=
      UnitAddCircle.denseRange_zsmul_coe_iff.mpr hirr
    obtain ⟨_, ⟨hd_ball, ⟨k, rfl⟩⟩⟩ := hdense2.inter_open_nonempty
      (Metric.ball (-((√2 : ℝ) : UnitAddCircle)) ε) Metric.isOpen_ball
      ⟨-((√2 : ℝ) : UnitAddCircle), Metric.mem_ball_self hε⟩
    let gn : G := ⟨orbitSheetHom (Multiplicative.ofAdd (2 * k + 1)),
      ⟨Multiplicative.ofAdd (2 * k + 1), rfl⟩⟩
    refine ⟨tupleAct gn.1 t, ⟨gn, rfl⟩, (dist_pi_lt_iff hε).mpr fun idx ↦ ?_⟩
    fin_cases idx
    · rcases h0_eq : t₀ 0 with ⟨j₀, a₀, z₀, y₀⟩
      have hj₀ : j₀ = s₀ := by rw [← ht0_fst, h0_eq]
      subst hj₀
      change @dist OrbitSheetPoint _ (t₀ 0) (gn.1.latticeHomeomorph (t₀ 0)) < ε
      rw [dist_comm, h0_eq]
      simp only [gn, orbitSheetHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, orbitSheetHomeo_apply,
        s₀, show ((0 : ℝ) = 2 ↔ False) by norm_num, ↓reduceIte]
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa only [dist_self] using hε, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa only [dist_self] using hε, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa only [dist_self] using hε⟩
      dsimp only
      have hshift : (2 * k + 1) • ((√2 : ℝ) : UnitAddCircle) =
          k • (((2 * √2 : ℝ) : UnitAddCircle)) + ((√2 : ℝ) : UnitAddCircle) := by
        rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add]
        congr 1; ring
      rw [hshift, dist_eq_norm, add_sub_cancel_left]
      simpa only [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hd_ball
    · rcases h1_eq : t₀ 1 with ⟨j₁, a₁, z₁, y₁⟩
      have hj₁ : j₁ = s₁ := by rw [← ht1_fst, h1_eq]
      subst hj₁
      change dist (g₁.1.latticeHomeomorph (t₀ 1)) (gn.1.latticeHomeomorph (t₀ 1)) < ε
      rw [h1_eq]
      simp only [gn, g₁, orbitSheetHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, orbitSheetHomeo_apply,
        s₁, show ((1 : ℝ) = 2 ↔ False) by norm_num,
        show ((1 : ℝ) = 0 ↔ False) by norm_num, ↓reduceIte, odd_two_smul_half_eq k, one_zsmul,
        dist_self]
      exact hε
  have hoc_eq : orbitClosure G s = orbitClosure G t :=
    (mem_orbitClosure_iff_orbitClosure_eq hG_eq).mp hs_mem
  have hno_act : ¬ ∃ g : G, tupleAct g.1 t = s := by
    rintro ⟨⟨_, n_m, rfl⟩, hact⟩
    let n : ℤ := n_m.toAdd
    have h0 := congrFun hact 0; have h1 := congrFun hact 1
    rcases h0_eq : t₀ 0 with ⟨j₀, a₀, z₀, y₀⟩
    have hj₀ : j₀ = s₀ := by rw [← ht0_fst, h0_eq]
    subst hj₀
    rcases h1_eq : t₀ 1 with ⟨j₁, a₁, z₁, y₁⟩
    have hj₁ : j₁ = s₁ := by rw [← ht1_fst, h1_eq]
    subst hj₁
    simp only [t, s, Matrix.cons_val_zero, Matrix.cons_val_one, tupleAct_apply, h0_eq, h1_eq, g₁,
      orbitSheetHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, orbitSheetHomeo_apply,
      s₀, s₁, show ((0 : ℝ) = 2 ↔ False) by norm_num,
      show ((1 : ℝ) = 2 ↔ False) by norm_num, show ((1 : ℝ) = 0 ↔ False) by norm_num,
      ↓reduceIte, one_zsmul, Prod.mk.injEq] at h0 h1
    have hn_sqrt : n • ((√2 : ℝ) : UnitAddCircle) = 0 := add_eq_left.mp h0.2.2.1
    have hn0 : n = 0 := by
      by_contra hne
      rw [← QuotientAddGroup.mk_zsmul, AddCircle.coe_eq_zero_iff] at hn_sqrt
      rcases hn_sqrt with ⟨m, hm⟩
      have hsmul : (n : ℝ) * √2 = (m : ℝ) * 1 := by simpa [zsmul_eq_mul] using hm.symm
      have hrat : √2 = ((m : ℚ) / (n : ℚ) : ℚ) := by
        have hn_r : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
        push_cast; rw [eq_div_iff hn_r]; linarith
      exact irrational_sqrt_two ⟨m / n, hrat.symm⟩
    have h1z : z₁ + n • ((1 / 2 : ℝ) : UnitAddCircle) = z₁ + ((1 / 2 : ℝ) : UnitAddCircle) :=
      h1.2.2.1
    rw [hn0, zero_zsmul, add_zero] at h1z
    have hhalf : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := add_eq_left.mp h1z.symm
    rw [AddCircle.coe_eq_zero_iff] at hhalf
    rcases hhalf with ⟨k, hk⟩
    have hk' : (2 * k : ℝ) = 1 := by simp [zsmul_eq_mul] at hk; linarith
    have hk_int : 2 * k = 1 := by exact_mod_cast hk'
    omega
  refine ⟨X, inferInstance, inferInstance, inferInstance, G, G', t₀, t, s,
    isClosed_orbitSheetGroup, isNowhereDense_orbitSheetGroup, hG_eq, hG'_count, hG'_dense,
    ht₀_dense, ht₀_disj, ht_nt, hs_nt, hoc_eq, hno_act, ?_⟩
  rintro ⟨b, horb, hclos⟩
  exact hno_act ((horb t s ht_nt hs_nt).mp (hclos t s ht_nt hs_nt hoc_eq.symm))

end OrbitVsClosureCounterexample

/-! ### 2. Corollary 4.10 `"Moreover"`: `aVec` non-injectivity at `n = 2` without `IsAlmostEquiv` -/

section Cor410Counterexample

/-- Integer translation homeomorphism `x ↦ x + n` on `ℝ`. -/
def realIntShiftHomeo (n : ℤ) : ℝ ≃ₜ ℝ := Homeomorph.addRight (n : ℝ)

/-- Group homomorphism `Multiplicative ℤ →* LatticeIsometry C₀(ℝ, ℝ)` acting by `x ↦ x + n`. -/
noncomputable def realIntShiftHom : Multiplicative ℤ →* LatticeIsometry C₀(ℝ, ℝ) where
  toFun n := compHomeomorphLatticeIsometry (realIntShiftHomeo n.toAdd)
  map_one' := by ext f x; simp [realIntShiftHomeo]
  map_mul' a b := by ext f x; simp [realIntShiftHomeo, toAdd_mul, add_assoc]

/-- SOT-closed discrete subgroup of integer translations in `LatticeIsometry C₀(ℝ, ℝ)`. -/
noncomputable def intTransGroup : Subgroup (LatticeIsometry C₀(ℝ, ℝ)) :=
  realIntShiftHom.range

private lemma isClosed_intTransGroup :
    IsClosed (intTransGroup : Set (LatticeIsometry C₀(ℝ, ℝ))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u T hu hT
  have hpt := ((continuous_latticeHomeomorph_eval (0 : ℝ)).tendsto T).comp hT
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hpt.cauchySeq (1 / 2) (by norm_num)
  have hconst : ∀ k ≥ N, u k = u N := fun k hk ↦ by
    obtain ⟨n₁, hn₁⟩ := hu k; obtain ⟨n₂, hn₂⟩ := hu N
    have hd := hN k hk N le_rfl
    rw [Function.comp_apply, Function.comp_apply, ← hn₁, ← hn₂] at hd
    simp only [realIntShiftHom, MonoidHom.coe_mk, OneHom.coe_mk,
      LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, realIntShiftHomeo,
      Homeomorph.coe_addRight, zero_add, Real.dist_eq] at hd
    have hlt : |(n₁.toAdd - n₂.toAdd : ℤ)| < 1 := by
      exact_mod_cast (by simpa [← Int.cast_sub] using hd.trans (by norm_num : (1 / 2 : ℝ) < 1) :
        |((n₁.toAdd - n₂.toAdd : ℤ) : ℝ)| < 1)
    have hsub : n₁.toAdd - n₂.toAdd = 0 := by
      have hneg1 : -(1 : ℤ) < n₁.toAdd - n₂.toAdd := (abs_lt.mp hlt).1
      have hpos1 : n₁.toAdd - n₂.toAdd < 1 := (abs_lt.mp hlt).2
      omega
    have heq_n : n₁ = n₂ := Multiplicative.toAdd.injective (sub_eq_zero.mp hsub)
    rw [← hn₁, ← hn₂, heq_n]
  exact tendsto_nhds_unique hT
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ (hconst k hk).symm⟩)) ▸
    hu N

private lemma isClosed_real_tuple_orbit {m : ℕ} [NeZero m] (u : Fin m → ℝ) :
    IsClosed (Set.range fun g : intTransGroup ↦ tupleAct g.1 u) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq v hseq hv
  have h0 : Tendsto (fun k ↦ seq k 0) atTop (𝓝 (v 0)) :=
    (continuous_apply 0).continuousAt.tendsto.comp hv
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h0.cauchySeq (1 / 2) (by norm_num)
  have hconst : ∀ k ≥ N, seq k = seq N := fun k hk ↦ by
    obtain ⟨⟨_, n₁, rfl⟩, hn₁⟩ := hseq k
    obtain ⟨⟨_, n₂, rfl⟩, hn₂⟩ := hseq N
    have hd := hN k hk N le_rfl
    rw [← hn₁, ← hn₂] at hd
    simp only [tupleAct_apply, realIntShiftHom, MonoidHom.coe_mk, OneHom.coe_mk,
      LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, realIntShiftHomeo,
      Homeomorph.coe_addRight, Real.dist_eq] at hd
    have hsub : |(n₁.toAdd : ℝ) - (n₂.toAdd : ℝ)| < 1 := by
      have : u 0 + (n₁.toAdd : ℝ) - (u 0 + (n₂.toAdd : ℝ)) =
          (n₁.toAdd : ℝ) - (n₂.toAdd : ℝ) := by ring
      rw [this] at hd; linarith
    have hint : |(n₁.toAdd - n₂.toAdd : ℤ)| < 1 := by
      exact_mod_cast (by simpa [← Int.cast_sub] using hsub :
        |((n₁.toAdd - n₂.toAdd : ℤ) : ℝ)| < 1)
    have hdiff0 : n₁.toAdd - n₂.toAdd = 0 := by
      have hneg1 : -(1 : ℤ) < n₁.toAdd - n₂.toAdd := (abs_lt.mp hint).1
      have hpos1 : n₁.toAdd - n₂.toAdd < 1 := (abs_lt.mp hint).2
      omega
    rw [← hn₁, ← hn₂, Multiplicative.toAdd.injective (sub_eq_zero.mp hdiff0)]
  exact tendsto_nhds_unique hv
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ (hconst k hk).symm⟩)) ▸
    hseq N

private lemma orbitClosure_intTransGroup_eq {m : ℕ} [NeZero m] (u : Fin m → ℝ) :
    orbitClosure intTransGroup u = Set.range fun g : intTransGroup ↦ tupleAct g.1 u :=
  (isClosed_real_tuple_orbit u).closure_eq

private lemma isNowhereDense_intTransGroup (x : ℝ) :
    IsNowhereDense (Set.range fun g : intTransGroup ↦ g.1.latticeHomeomorph x) := by
  have hclosed : IsClosed (Set.range fun g : intTransGroup ↦ g.1.latticeHomeomorph x) := by
    let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
    have heq' : (Set.range fun g : intTransGroup ↦ g.1.latticeHomeomorph x) =
        e '' (Set.range fun g : intTransGroup ↦ tupleAct g.1 ![x]) := by
      ext y; simp [e, Homeomorph.funUnique, tupleAct_apply]
    rw [heq']; exact e.isClosedMap _ (isClosed_real_tuple_orbit ![x])
  rw [IsNowhereDense, hclosed.closure_eq, interior_eq_empty_iff_dense_compl]
  intro z; rw [Metric.mem_closure_iff]; intro ε hε
  by_cases hz : z ∈ Set.range fun g : intTransGroup ↦ g.1.latticeHomeomorph x
  · rcases hz with ⟨⟨_, n_m, rfl⟩, rfl⟩
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨x + (n_m.toAdd : ℝ) + δ, ?_, ?_⟩
    · rintro ⟨⟨_, m_m, rfl⟩, hm⟩
      simp only [realIntShiftHom, MonoidHom.coe_mk, OneHom.coe_mk,
        LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, realIntShiftHomeo,
        Homeomorph.coe_addRight] at hm
      have hdiff : ((m_m.toAdd - n_m.toAdd : ℤ) : ℝ) = δ := by push_cast; linarith
      have hpos : (0 : ℤ) < m_m.toAdd - n_m.toAdd :=
        Int.cast_pos (R := ℝ).mp (hdiff.symm ▸ hδ)
      have hlt1 : m_m.toAdd - n_m.toAdd < 1 :=
        Int.cast_lt (R := ℝ).mp (hdiff.symm ▸ (by push_cast; linarith : δ < (1 : ℤ)))
      omega
    · simp only [realIntShiftHom, MonoidHom.coe_mk, OneHom.coe_mk,
        LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, realIntShiftHomeo,
        Homeomorph.coe_addRight, Real.dist_eq]
      have hsub : x + (n_m.toAdd : ℝ) - (x + (n_m.toAdd : ℝ) + δ) = -δ := by ring
      rwa [hsub, abs_neg, abs_of_pos hδ]
  · exact ⟨z, hz, by simp [hε]⟩

/-- Explicit combinatorial map overriding block `(0, 2)` via a bijection `e` and sequence `k'`. -/
private noncomputable def bOverride {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (G' : Subgroup G) (t₀ : ℕ → X)
    (b₀ : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ)
    (e : ℕ ≃ (orbitClosure G '' {u : Fin 3 → X | IsNTuple G' t₀ 0 2 u}))
    (k' : ℕ → ℝ) {n : ℕ} (i : ℕ) (u : Fin (n + 1) → X) : ℝ := by
  classical
  exact if h : i = 0 ∧ n = 2 then
    let u₃ : Fin 3 → X := u ∘ Fin.cast (by omega)
    if hu₃ : IsNTuple G' t₀ 0 2 u₃ then k' (e.symm ⟨orbitClosure G u₃, ⟨u₃, hu₃, rfl⟩⟩) else 0
  else b₀ i u

private lemma bOverride_zero_two {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}
    {b₀ : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ}
    {e : ℕ ≃ (orbitClosure G '' {u : Fin 3 → X | IsNTuple G' t₀ 0 2 u})}
    {k' : ℕ → ℝ} {u : Fin 3 → X} (hu : IsNTuple G' t₀ 0 2 u) :
    bOverride G G' t₀ b₀ e k' 0 u = k' (e.symm ⟨orbitClosure G u, ⟨u, hu, rfl⟩⟩) := by
  classical
  have h1 : (0 : ℕ) = 0 ∧ (2 : ℕ) = 2 := ⟨rfl, rfl⟩
  have hu₃ : u ∘ Fin.cast (by omega : 2 + 1 = 3) = u := by ext k; rfl
  have hl : (if h : (0 : ℕ) = 0 ∧ (2 : ℕ) = 2 then
      if hu₃ : IsNTuple G' t₀ 0 2 (u ∘ Fin.cast (by omega : 2 + 1 = 3)) then
        k' (e.symm ⟨orbitClosure G (u ∘ Fin.cast (by omega : 2 + 1 = 3)),
          ⟨u ∘ Fin.cast (by omega : 2 + 1 = 3), hu₃, rfl⟩⟩) else 0
      else b₀ 0 u) = k' (e.symm ⟨orbitClosure G u, ⟨u, hu, rfl⟩⟩) := by
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true (hu₃ ▸ hu))]
    congr 2
  exact hl

private lemma bOverride_other {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}
    {b₀ : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ}
    {e : ℕ ≃ (orbitClosure G '' {u : Fin 3 → X | IsNTuple G' t₀ 0 2 u})}
    {k' : ℕ → ℝ} {i n : ℕ} (hne : ¬ (i = 0 ∧ n = 2)) (u : Fin (n + 1) → X) :
    bOverride G G' t₀ b₀ e k' i u = b₀ i u := by
  classical
  rw [bOverride, dite_eq_right_iff]
  intro h; exact absurd h hne

private lemma isCombinatorialMap_bOverride {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ}
    {b₀ : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ}
    (hcomb₀ : IsCombinatorialMap G G' t₀ C lam L b₀ cMap) (hlam_anti : Antitone lam)
    (e : ℕ ≃ (orbitClosure G '' {u : Fin 3 → X | IsNTuple G' t₀ 0 2 u}))
    (k' : ℕ → ℝ) (hk'_mono : StrictMono k')
    (hk'_Icc : ∀ m : ℕ, L ^ ((cMap 0 2 : ℤ) - 1) ≤ k' m ∧ k' m ≤ L ^ (cMap 0 2 : ℤ))
    (hk'_tend : Tendsto k' atTop (𝓝 (L ^ (cMap 0 2 : ℕ)))) :
    IsCombinatorialMap G G' t₀ C lam L (bOverride G G' t₀ b₀ e k') cMap := by
  let b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ := bOverride G G' t₀ b₀ e k'
  have h1L : 1 < L := hcomb₀.one_lt_L
  have h0L : 0 < L := hcomb₀.pos_L
  have hb_Icc : ∀ {i n : ℕ} {t : Fin (n + 1) → X}, IsNTuple G' t₀ i n t →
      L ^ ((cMap i n : ℤ) - 1) ≤ b i t ∧ b i t ≤ L ^ (cMap i n : ℤ) := by
    intro i n t ht
    by_cases h : i = 0 ∧ n = 2
    · rcases h with ⟨rfl, rfl⟩; dsimp [b]; rw [bOverride_zero_two ht]; exact hk'_Icc _
    · dsimp [b]; rw [bOverride_other h]; exact hcomb₀.b_mem_Icc ht
  have hb_mul_ext : ∀ {i n : ℕ} {t' : Fin (n + 1 + 1) → X}, 1 ≤ n →
      IsNTuple G' t₀ i (n + 1) t' →
      L * b i (tupleSlice t' 0 n (Nat.zero_le n) (Nat.le_succ n)) < b i t' := by
    intro i n t' hn ht'
    have ht : IsNTuple G' t₀ i n (tupleSlice t' 0 n (Nat.zero_le n) (Nat.le_succ n)) := by
      simpa using ht'.slice (a := 0) (b := n) hn (Nat.le_succ n)
    have hmul1 := (mul_le_mul_of_nonneg_left (hb_Icc ht).2 h0L.le).trans_eq
      (by rw [zpow_add_one₀ h0L.ne', mul_comm] : L * L ^ (cMap i n : ℤ) = L ^ ((cMap i n : ℤ) + 1))
    have hle3 : L ^ ((cMap i n : ℤ) + 2) ≤ L ^ ((cMap i (n + 1) : ℤ) - 1) :=
      zpow_le_zpow_right₀ h1L.le (by have hc := cMap_add_three_le_succ i n; omega)
    exact hmul1.trans_lt ((zpow_lt_zpow_right₀ h1L (by omega :
      (cMap i n : ℤ) + 1 < (cMap i n : ℤ) + 2)).trans_le (hle3.trans (hb_Icc ht').1))
  have hb_inf_pow : ∀ {i : ℕ} {τ : ℕ → X}, IsInfBranch G' t₀ i τ → ∀ m : ℕ,
      L ^ (m + 1 : ℕ) < b i (prefixTuple τ (m + 1)) := by
    intro i τ hτ m
    induction m with
    | zero =>
      have hc : 1 ≤ tableIdx i 1 := tableIdx_pos le_rfl
      have hle : (2 : ℤ) ≤ (cMap i 1 : ℤ) - 1 := by rw [cMap_def]; omega
      exact (by simpa using zpow_lt_zpow_right₀ h1L (by omega : (1 : ℤ) < 2) :
        L ^ (1 : ℕ) < L ^ (2 : ℤ)).trans_le ((zpow_le_zpow_right₀ h1L.le hle).trans
          (hb_Icc (hτ.isNTuple_prefixTuple (m := 1) le_rfl)).1)
    | succ m ih =>
      have hext := hb_mul_ext (by omega : 1 ≤ m + 1)
        (hτ.isNTuple_prefixTuple (m := m + 2) (by omega))
      rw [tupleSlice_prefixTuple_succ] at hext
      exact ((by ring : L ^ (m + 2 : ℕ) = L * L ^ (m + 1 : ℕ)) ▸
        mul_lt_mul_of_pos_left ih h0L).trans hext
  have hbranch : ∀ {i : ℕ} {τ : ℕ → X}, IsInfBranch G' t₀ i τ →
      Summable (fun m : ℕ ↦ (b i (prefixTuple τ (m + 1)))⁻¹) ∧
      lam i + ∑' m : ℕ, (b i (prefixTuple τ (m + 1)))⁻¹ < C := fun {i τ} hτ ↦ by
    have hs_L := hcomb₀.summable_inv_pow_L
    have hle : ∀ m : ℕ, (b i (prefixTuple τ (m + 1)))⁻¹ ≤ L ^ (-(m + 1 : ℤ)) := fun m ↦ by
      rw [show -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos h0L (m + 1)) (hb_inf_pow hτ m).le
    have hsum := Summable.of_nonneg_of_le (fun m ↦ inv_nonneg.mpr
      (lt_trans (pow_pos h0L (m + 1)) (hb_inf_pow hτ m)).le) hle hs_L
    have htsum := hsum.tsum_le_tsum hle hs_L
    have hlam := hlam_anti (Nat.zero_le i); have hlt := hcomb₀.tsum_inv_pow_L_lt
    exact ⟨hsum, by linarith⟩
  refine ⟨hcomb₀.nine_lt_L, fun {i₁ i₂ n₁ n₂ s t} hs ht hne ↦ ?_,
    fun {i n s t} hs ht ↦ ?_, hcomb₀.c_dvd_three, hcomb₀.c_eq_iff, hcomb₀.summable_inv_pow_L,
    hcomb₀.tsum_inv_pow_L_lt, hb_Icc, fun {i n} hn ↦ ?_, fun {i n _} ht ↦ ?_,
    hb_mul_ext, fun {i n _} _ ht' ↦ (zpow_le_zpow_right₀ h1L.le
      (by have hc := cMap_add_three_le_succ i n; omega)).trans (hb_Icc ht').1,
    fun hτ ↦ (hbranch hτ).1, fun hτ ↦ (hbranch hτ).2⟩
  · have hcn : cMap i₁ n₁ ≠ cMap i₂ n₂ := fun heq ↦ hne ((hcomb₀.c_eq_iff hs.1 ht.1).mp heq)
    obtain ⟨k₁, hk₁⟩ := cMap_dvd_three i₁ n₁; obtain ⟨k₂, hk₂⟩ := cMap_dvd_three i₂ n₂
    rcases lt_or_gt_of_ne hcn with hlt | hgt
    · exact (lt_of_le_of_lt (hb_Icc hs).2
        (lt_of_lt_of_le (zpow_lt_zpow_right₀ h1L (by omega)) (hb_Icc ht).1)).ne
    · exact (lt_of_le_of_lt (hb_Icc ht).2
        (lt_of_lt_of_le (zpow_lt_zpow_right₀ h1L (by omega)) (hb_Icc hs).1)).ne'
  · by_cases h : i = 0 ∧ n = 2
    · rcases h with ⟨rfl, rfl⟩
      change bOverride G G' t₀ b₀ e k' 0 s = bOverride G G' t₀ b₀ e k' 0 t ↔ _
      rw [bOverride_zero_two hs, bOverride_zero_two ht, hk'_mono.injective.eq_iff,
        e.symm.injective.eq_iff]
      simp [Subtype.ext_iff]
    · change bOverride G G' t₀ b₀ e k' i s = bOverride G G' t₀ b₀ e k' i t ↔ _
      rw [bOverride_other h, bOverride_other h]; exact hcomb₀.b_eq_iff_orbitClosure hs ht
  · by_cases h : i = 0 ∧ n = 2
    · rcases h with ⟨rfl, rfl⟩
      right; refine ⟨k', hk'_mono, ?_, hk'_tend⟩
      ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]; constructor
      · rintro ⟨m, rfl⟩; obtain ⟨u, hu, hu_eq⟩ := (e m).2
        refine ⟨u, hu, ?_⟩
        change bOverride G G' t₀ b₀ e k' 0 u = k' m
        rw [bOverride_zero_two hu, show (⟨orbitClosure G u, ⟨u, hu, rfl⟩⟩ :
          orbitClosure G '' {u : Fin 3 → X | IsNTuple G' t₀ 0 2 u}) = e m from Subtype.ext hu_eq,
          Equiv.symm_apply_apply]
      · rintro ⟨u, hu, rfl⟩; exact ⟨e.symm ⟨orbitClosure G u, ⟨u, hu, rfl⟩⟩,
          (bOverride_zero_two hu).symm⟩
    · have heq_img : b i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} =
          b₀ i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} := by
        ext y; simp [b, bOverride_other h]
      rw [heq_img]; exact hcomb₀.b_enum hn
  · have h3 : ((3 * (i + n) : ℕ) : ℤ) ≤ (cMap i n : ℤ) :=
      Int.ofNat_le.mpr (three_mul_add_le_cMap ht.1)
    push_cast at h3; exact (zpow_le_zpow_right₀ h1L.le (by omega)).trans (hb_Icc ht).1

private lemma fin3_aVec_eq_iff {lam : ℕ → ℝ} (hlam : ∀ j, lam j ≠ 0)
    (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → ℝ) → ℝ) (i : ℕ) (t s : Fin 3 → ℝ)
    (h12 : b (i + 1) (tupleSlice t 1 2 (by omega) le_rfl) =
      b (i + 1) (tupleSlice s 1 2 (by omega) le_rfl)) :
    aVec lam b i t = aVec lam b i s ↔
      aVec lam b i t 1 * ((b i (tupleSlice t 0 1 (by omega) (by omega)))⁻¹ -
        (b i (tupleSlice s 0 1 (by omega) (by omega)))⁻¹) =
      aVec lam b i t 2 * ((b i s)⁻¹ - (b i t)⁻¹) := by
  have ha2_t : aVec lam b i t 2 = (lam (i + 2))⁻¹ :=
    upperTriDiagSolution_last (m := 2) (fun k : Fin 3 ↦ lam (i + k.1)) (zetaMatrixOfTuple b i t)
  have ha2_s : aVec lam b i s 2 = (lam (i + 2))⁻¹ :=
    upperTriDiagSolution_last (m := 2) (fun k : Fin 3 ↦ lam (i + k.1)) (zetaMatrixOfTuple b i s)
  have ha2_eq : aVec lam b i t 2 = aVec lam b i s 2 := ha2_t.trans ha2_s.symm
  have hflt1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
  have hflt0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
  have ha1_eq : aVec lam b i t 1 = aVec lam b i s 1 := by
    rw [aVec_def, aVec_def, upperTriDiagSolution_apply, upperTriDiagSolution_apply, hflt1,
      Finset.sum_singleton, Finset.sum_singleton]
    have hlt12 : (1 : Fin 3) < 2 := by decide
    rw [zetaMatrixOfTuple_of_lt b i t hlt12, zetaMatrixOfTuple_of_lt b i s hlt12]
    change (1 - (b (i + 1) (tupleSlice t 1 2 _ _))⁻¹ * aVec lam b i t 2) / lam (i + 1) =
      (1 - (b (i + 1) (tupleSlice s 1 2 _ _))⁻¹ * aVec lam b i s 2) / lam (i + 1)
    rw [h12, ha2_eq]
  have ha0_unfold : ∀ u : Fin 3 → ℝ, aVec lam b i u 0 =
      (1 - ((b i (tupleSlice u 0 1 (by omega) (by omega)))⁻¹ * aVec lam b i u 1 +
        (b i u)⁻¹ * aVec lam b i u 2)) / lam i := fun u ↦ by
    rw [aVec_def, upperTriDiagSolution_apply, hflt0,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    have h01 : (0 : Fin 3) < 1 := by decide
    rw [zetaMatrixOfTuple_of_lt b i u h01,
      show (2 : Fin 3) = Fin.last 2 from rfl,
      zetaMatrixOfTuple_zero_last b (by omega : 1 ≤ 2) i u]
    rfl
  constructor
  · intro heq
    have h0 := congrFun heq 0
    rw [ha0_unfold t, ha0_unfold s, ← ha1_eq, ← ha2_eq, div_eq_div_iff (hlam i) (hlam i)] at h0
    have h0' := mul_right_cancel₀ (hlam i) h0
    linarith
  · intro hlin
    ext k; fin_cases k
    · change aVec lam b i t 0 = aVec lam b i s 0
      rw [ha0_unfold t, ha0_unfold s, ← ha1_eq, ← ha2_eq]
      congr 1; linarith
    · exact ha1_eq
    · exact ha2_eq

/-- On `X = ℝ` with `G = intTransGroup`, `G' = ⊤`, `C = 11 / 10`, and `lam = stdLam` strictly
decreasing to `1`, there exist a valid combinatorial map `(L, b, c)` satisfying
`IsCombinatorialMap G G' t₀ C lam L b c` and two length-`3` tuples `t, s ∈ N`
(`IsNTuple G' t₀ 0 2`) with `orbitClosure G t ≠ orbitClosure G s`, yet
`aVec lam b 0 t = aVec lam b 0 s` (and equal dual norms on all `β ∈ [4 / 5, 1]^3`), proving that
`IsAlmostEquiv G t s` is indispensable for injectivity of `aVec` on orbit closures at `n ≥ 2`. -/
theorem exists_not_aVec_injective_without_almostEquiv :
    ∃ (G : Subgroup (LatticeIsometry C₀(ℝ, ℝ))) (G' : Subgroup G) (t₀ : ℕ → ℝ)
      (C : ℝ) (lam : ℕ → ℝ) (L : ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → ℝ) → ℝ)
      (c : ℕ → ℕ → ℕ) (t s : Fin 3 → ℝ) (hcomb : IsCombinatorialMap G G' t₀ C lam L b c),
      IsClosed (G : Set (LatticeIsometry C₀(ℝ, ℝ))) ∧
      (∀ x : ℝ, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x)) ∧
      IsLocallyEquicontinuous
        (fun g : G ↦ ((g : LatticeIsometry C₀(ℝ, ℝ)).latticeHomeomorph : ℝ → ℝ)) ∧
      Countable G' ∧ Dense (G' : Set G) ∧
      DenseRange t₀ ∧
      (Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q))) ∧
      1 < C ∧ C ≤ 11 / 10 ∧ StrictAnti lam ∧ Tendsto lam atTop (𝓝 1) ∧
      (∀ j, 1 < lam j ∧ lam j ≤ 11 / 10) ∧
      IsNTuple G' t₀ 0 2 t ∧ IsNTuple G' t₀ 0 2 s ∧
      orbitClosure G t ≠ orbitClosure G s ∧
      aVec lam b 0 t = aVec lam b 0 s ∧
      (∀ (hlam_nn : ∀ j, 0 ≤ lam j)
        (hN : IsLatticeEquivNorm (tripleNorm hcomb hlam_nn)) (β : Fin 3 → ℝ),
        (∀ k, 4 / 5 ≤ β k ∧ β k ≤ 1) →
        ‖∑ k : Fin 3, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (t k)‖ =
          ‖∑ k : Fin 3, β k • evalRenormed (tripleNorm hcomb hlam_nn) hN (s k)‖) := by
  let G := intTransGroup
  have hG_iso : ∀ g : G, Isometry (g.1.latticeHomeomorph : ℝ → ℝ) := fun g ↦ by
    obtain ⟨n, hn⟩ := g.2; rw [← hn]
    simpa [realIntShiftHom, realIntShiftHomeo] using isometry_add_right (n.toAdd : ℝ)
  have hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(ℝ, ℝ)).latticeHomeomorph : ℝ → ℝ)) :=
    isLocallyEquicontinuous_of_forall_isometry hG_iso
  have hG_count : Countable G := by
    have : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
    exact Set.countable_coe_iff.mpr (Set.countable_range realIntShiftHom)
  let G' : Subgroup G := ⊤
  have hG'_count : Countable G' := inferInstance
  have hG'_dense : Dense (G' : Set G) := by simp [G', dense_univ]
  obtain ⟨t₀, ht₀_dense, ht₀_disj⟩ :=
    exists_dense_seq_disjoint_orbitClosure G hG_eq isNowhereDense_intTransGroup
  let C : ℝ := 11 / 10
  let L := bScaleL C stdLam
  let b₀ : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → ℝ) → ℝ := bMap G G' t₀ L hG'_count
  have hcomb₀ : IsCombinatorialMap G G' t₀ C stdLam L b₀ cMap :=
    isCombinatorialMap_bMap G G' hG'_count t₀ stdLam_strictAnti.antitone stdLam_zero_lt
  have h1L : 1 < L := hcomb₀.one_lt_L
  have h0L : 0 < L := hcomb₀.pos_L
  let gInt : ℤ → G' := fun z ↦
    ⟨⟨realIntShiftHom (Multiplicative.ofAdd z), ⟨Multiplicative.ofAdd z, rfl⟩⟩, Subgroup.mem_top _⟩
  have hgInt_apply : ∀ (z : ℤ) (x : ℝ),
      ((gInt z : G') : LatticeIsometry C₀(ℝ, ℝ)).latticeHomeomorph x = x + (z : ℝ) := fun z x ↦ by
    simp [gInt, realIntShiftHom, realIntShiftHomeo]
  let pPair : ℕ → Fin 2 → ℝ := fun m ↦ ![t₀ 0 + (m : ℝ), t₀ 1]
  have hpPair_nt : ∀ m : ℕ, IsNTuple G' t₀ 0 1 (pPair m) := fun m ↦ ⟨le_rfl, fun k ↦ by
    fin_cases k
    · exact ⟨gInt m, by simp [pPair, hgInt_apply]⟩
    · simpa [pPair] using self_mem_gPrimeOrbit G' (t₀ 1)⟩
  have hpPair_inj : Function.Injective (fun m : ℕ ↦ orbitClosure G (pPair m)) := fun m₁ m₂ heq ↦ by
    dsimp only at heq
    have hmem : pPair m₁ ∈ orbitClosure G (pPair m₂) := by
      rw [← heq]; exact self_mem_orbitClosure G (pPair m₁)
    rw [orbitClosure_intTransGroup_eq] at hmem
    rcases hmem with ⟨⟨_, z_m, rfl⟩, hz⟩
    have h0 := congrFun hz 0; have h1 := congrFun hz 1
    simp only [pPair, Matrix.cons_val_zero, Matrix.cons_val_one, tupleAct_apply, realIntShiftHom,
      MonoidHom.coe_mk, OneHom.coe_mk,
      LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry, realIntShiftHomeo,
      Homeomorph.coe_addRight] at h0 h1
    have hz0 : (z_m.toAdd : ℝ) = 0 := by linarith
    exact Nat.cast_injective (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
  let pTriple : ℕ → Fin 3 → ℝ := fun m ↦ ![t₀ 0 + (m : ℝ), t₀ 1, t₀ 2]
  have hpTriple_nt : ∀ m : ℕ, IsNTuple G' t₀ 0 2 (pTriple m) := fun m ↦ ⟨by omega, fun k ↦ by
    fin_cases k
    · exact ⟨gInt m, by simp [pTriple, hgInt_apply]⟩
    · simpa [pTriple] using self_mem_gPrimeOrbit G' (t₀ 1)
    · simpa [pTriple] using self_mem_gPrimeOrbit G' (t₀ 2)⟩
  have hpTriple_inj : Function.Injective (fun m : ℕ ↦ orbitClosure G (pTriple m)) :=
    fun m₁ m₂ heq ↦ hpPair_inj (by
      have hsl := orbitClosure_tupleSlice_eq heq 0 1 (by omega) (by omega)
      have h1 : tupleSlice (pTriple m₁) 0 1 (by omega) (by omega) = pPair m₁ := by
        ext k; fin_cases k <;> rfl
      have h2 : tupleSlice (pTriple m₂) 0 1 (by omega) (by omega) = pPair m₂ := by
        ext k; fin_cases k <;> rfl
      rwa [h1, h2] at hsl)
  have henum01 : ∃ k₁ : ℕ → ℝ, StrictMono k₁ ∧
      Set.range k₁ = b₀ 0 '' {u : Fin 2 → ℝ | IsNTuple G' t₀ 0 1 u} ∧
      Tendsto k₁ atTop (𝓝 (L ^ (cMap 0 1 : ℕ))) := by
    rcases hcomb₀.b_enum (i := 0) (n := 1) le_rfl with ⟨_, kf, -, hr, -⟩ | hk_inf
    · exfalso
      have hb_inf : (b₀ 0 '' {u : Fin 2 → ℝ | IsNTuple G' t₀ 0 1 u}).Infinite :=
        Set.infinite_of_injective_forall_mem
          (fun m₁ m₂ hm ↦ hpPair_inj
            ((hcomb₀.b_eq_iff_orbitClosure (hpPair_nt m₁) (hpPair_nt m₂)).mp hm))
          (fun m ↦ ⟨pPair m, hpPair_nt m, rfl⟩)
      exact hb_inf (hr ▸ Set.finite_range kf)
    · exact hk_inf
  obtain ⟨k₁, _, hk₁_range, hk₁_tend⟩ := henum01
  have hidx1_ex : ∀ m : ℕ, ∃ r : ℕ, k₁ r = b₀ 0 (pPair m) := fun m ↦ by
    have hm : b₀ 0 (pPair m) ∈ Set.range k₁ := hk₁_range ▸ ⟨pPair m, hpPair_nt m, rfl⟩
    exact hm
  choose idx₁ hidx₁ using hidx1_ex
  have hidx₁_inj : Function.Injective idx₁ := fun m₁ m₂ heq ↦ hpPair_inj <|
    (hcomb₀.b_eq_iff_orbitClosure (hpPair_nt m₁) (hpPair_nt m₂)).mp
      ((hidx₁ m₁).symm.trans ((congrArg k₁ heq).trans (hidx₁ m₂)))
  have hidx₁_tend : Tendsto idx₁ atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using hidx₁_inj.tendsto_cofinite
  have hb01_inv_tend :
      Tendsto (fun m : ℕ ↦ (b₀ 0 (pPair m))⁻¹) atTop (𝓝 ((L ^ (cMap 0 1 : ℕ))⁻¹)) := by
    have hcomp := (hk₁_tend.comp hidx₁_tend).inv₀ (pow_pos h0L _).ne'
    exact hcomp.congr fun m ↦ congrArg Inv.inv (hidx₁ m)
  let a₁ : ℝ := aVec stdLam b₀ 0 (pTriple 0) 1
  let a₂ : ℝ := aVec stdLam b₀ 0 (pTriple 0) 2
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le (by norm_num)
    (aVec_mem_Icc hcomb₀ stdLam_bounds (hpTriple_nt 0) 1).1
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le (by norm_num)
    (aVec_mem_Icc hcomb₀ stdLam_bounds (hpTriple_nt 0) 2).1
  let c₂ : ℕ := cMap 0 2
  let kTail : ℕ → ℝ := fun m ↦ L ^ ((c₂ : ℝ) - 1 / ((m : ℝ) + 1))
  have hkTail1_gt : L ^ ((c₂ : ℤ) - 1) < kTail 1 := by
    have hpow_eq : L ^ ((c₂ : ℤ) - 1) = L ^ ((c₂ : ℝ) - 1) := by
      rw [← Real.rpow_intCast]; push_cast; rfl
    rw [hpow_eq]
    exact Real.rpow_lt_rpow_of_exponent_lt h1L (by norm_num)
  have hgap_pos : 0 < (L ^ ((c₂ : ℤ) - 1))⁻¹ - (kTail 1)⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (Real.rpow_pos_of_pos h0L _) (zpow_pos h0L _)).mpr hkTail1_gt)
  have hε_pos : 0 < (a₂ / a₁) * ((L ^ ((c₂ : ℤ) - 1))⁻¹ - (kTail 1)⁻¹) :=
    mul_pos (div_pos ha₂_pos ha₁_pos) hgap_pos
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hb01_inv_tend.cauchySeq _ hε_pos
  have hne_b : b₀ 0 (pPair N₀) ≠ b₀ 0 (pPair (N₀ + 1)) := fun heq ↦ by
    have := hpPair_inj ((hcomb₀.b_eq_iff_orbitClosure (hpPair_nt N₀) (hpPair_nt (N₀ + 1))).mp heq)
    omega
  have hne_inv : (b₀ 0 (pPair N₀))⁻¹ ≠ (b₀ 0 (pPair (N₀ + 1)))⁻¹ :=
    inv_injective.ne hne_b
  obtain ⟨M_t, M_s, hM_ne, hM_gt, hM_bound⟩ :
      ∃ M_t M_s : ℕ, M_t ≠ M_s ∧ (b₀ 0 (pPair M_s))⁻¹ < (b₀ 0 (pPair M_t))⁻¹ ∧
        (b₀ 0 (pPair M_t))⁻¹ - (b₀ 0 (pPair M_s))⁻¹ <
          (a₂ / a₁) * ((L ^ ((c₂ : ℤ) - 1))⁻¹ - (kTail 1)⁻¹) := by
    have hd := hN₀ N₀ le_rfl (N₀ + 1) (Nat.le_succ N₀)
    rw [Real.dist_eq] at hd
    rcases lt_or_gt_of_ne hne_inv with hlt | hgt
    · exact ⟨N₀ + 1, N₀, by omega, hlt, by linarith [abs_lt.mp hd]⟩
    · exact ⟨N₀, N₀ + 1, by omega, hgt, by linarith [abs_lt.mp hd]⟩
  let t : Fin 3 → ℝ := pTriple M_t
  let s : Fin 3 → ℝ := pTriple M_s
  have ht_nt : IsNTuple G' t₀ 0 2 t := hpTriple_nt M_t
  have hs_nt : IsNTuple G' t₀ 0 2 s := hpTriple_nt M_s
  have hts_ne : orbitClosure G t ≠ orbitClosure G s := hpTriple_inj.ne hM_ne
  let Classes02 := orbitClosure G '' {u : Fin 3 → ℝ | IsNTuple G' t₀ 0 2 u}
  have hC02_count : Classes02.Countable := by
    refine ((Set.countable_range fun (gs : Fin 3 → G') (k : Fin 3) ↦
      (gs k : LatticeIsometry C₀(ℝ, ℝ)).latticeHomeomorph (t₀ k.1)).mono fun u hu ↦ ?_).image _
    choose gs hgs using hu.2
    exact ⟨gs, funext fun k ↦ by simpa using hgs k⟩
  have hC02_inf : Classes02.Infinite :=
    Set.infinite_of_injective_forall_mem hpTriple_inj fun m ↦ ⟨pTriple m, hpTriple_nt m, rfl⟩
  have : Countable Classes02 := hC02_count.to_subtype
  have : Infinite Classes02 := hC02_inf.to_subtype
  let e₀ : ℕ ≃ Classes02 := Classical.choice inferInstance
  let ct : Classes02 := ⟨orbitClosure G t, ⟨t, ht_nt, rfl⟩⟩
  let cs : Classes02 := ⟨orbitClosure G s, ⟨s, hs_nt, rfl⟩⟩
  have hcs_ne_ct : e₀.symm cs ≠ e₀.symm ct :=
    e₀.symm.injective.ne (Subtype.coe_ne_coe.mp hts_ne.symm)
  let σ : ℕ ≃ ℕ := permTwo hcs_ne_ct
  let e : ℕ ≃ Classes02 := σ.trans e₀
  have he_s : e.symm cs = 0 := Equiv.symm_apply_eq e |>.mpr <| by
    have hs₀ : e 0 = e₀ (σ 0) := Equiv.trans_apply σ e₀ 0
    rw [hs₀, permTwo_zero, Equiv.apply_symm_apply]
  have he_t : e.symm ct = 1 := Equiv.symm_apply_eq e |>.mpr <| by
    have ht₀ : e 1 = e₀ (σ 1) := Equiv.trans_apply σ e₀ 1
    rw [ht₀, permTwo_one, Equiv.apply_symm_apply]
  let δ : ℝ := (b₀ 0 (pPair M_t))⁻¹ - (b₀ 0 (pPair M_s))⁻¹
  have hδ_pos : 0 < δ := sub_pos.mpr hM_gt
  let k0_inv : ℝ := (kTail 1)⁻¹ + (a₁ / a₂) * δ
  have hkTail1_pos : 0 < kTail 1 := Real.rpow_pos_of_pos h0L _
  have hk0_inv_gt : (kTail 1)⁻¹ < k0_inv :=
    lt_add_of_pos_right _ (mul_pos (div_pos ha₁_pos ha₂_pos) hδ_pos)
  have hk0_inv_pos : 0 < k0_inv := lt_trans (inv_pos.mpr hkTail1_pos) hk0_inv_gt
  have hk0_inv_lt : k0_inv < (L ^ ((c₂ : ℤ) - 1))⁻¹ := by
    have hmul : (a₁ / a₂) * δ < (L ^ ((c₂ : ℤ) - 1))⁻¹ - (kTail 1)⁻¹ := by
      have h1 : (a₁ / a₂) * ((a₂ / a₁) * ((L ^ ((c₂ : ℤ) - 1))⁻¹ - (kTail 1)⁻¹)) =
          (L ^ ((c₂ : ℤ) - 1))⁻¹ - (kTail 1)⁻¹ := by
        field_simp [ha₁_pos.ne', ha₂_pos.ne']
      calc (a₁ / a₂) * δ
          < (a₁ / a₂) * ((a₂ / a₁) * ((L ^ ((c₂ : ℤ) - 1))⁻¹ - (kTail 1)⁻¹)) :=
            mul_lt_mul_of_pos_left hM_bound (div_pos ha₁_pos ha₂_pos)
        _ = (L ^ ((c₂ : ℤ) - 1))⁻¹ - (kTail 1)⁻¹ := h1
    dsimp [k0_inv]; linarith
  let k' : ℕ → ℝ
    | 0 => k0_inv⁻¹
    | m + 1 => kTail (m + 1)
  have hk'0_lt_1 : k' 0 < k' 1 := by
    dsimp [k']
    rw [← inv_inv (kTail 1)]
    exact inv_strictAnti₀ (inv_pos.mpr hkTail1_pos) hk0_inv_gt
  have hkTail_mono : StrictMono kTail := fun m₁ m₂ hm ↦ by
    dsimp [kTail]
    refine Real.rpow_lt_rpow_of_exponent_lt h1L ?_
    simp only [sub_lt_sub_iff_left]
    gcongr
  have hk'_mono : StrictMono k' := fun m₁ m₂ hm ↦ by
    cases m₁ with
    | zero =>
      cases m₂ with
      | zero => omega
      | succ m₂ =>
        cases m₂ with
        | zero => exact hk'0_lt_1
        | succ m₂ => exact hk'0_lt_1.trans (hkTail_mono (by omega : 1 < m₂ + 2))
    | succ m₁ =>
      cases m₂ with
      | zero => omega
      | succ m₂ => exact hkTail_mono hm
  have hk'_Icc : ∀ m : ℕ, L ^ ((c₂ : ℤ) - 1) ≤ k' m ∧ k' m ≤ L ^ (c₂ : ℤ) := fun m ↦ by
    cases m with
    | zero =>
      dsimp [k']
      have hlow : L ^ ((c₂ : ℤ) - 1) < k0_inv⁻¹ :=
        (lt_inv_comm₀ (zpow_pos h0L _) hk0_inv_pos).mpr hk0_inv_lt
      have hhigh : kTail 1 ≤ L ^ (c₂ : ℤ) := by
        rw [show L ^ (c₂ : ℤ) = L ^ (c₂ : ℝ) by rw [← Real.rpow_intCast]; push_cast; rfl]
        exact Real.rpow_le_rpow_of_exponent_le h1L.le (by norm_num)
      exact ⟨hlow.le, hk'0_lt_1.le.trans hhigh⟩
    | succ m =>
      dsimp [k', kTail]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hle_div : 1 / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hm_pos]; linarith [show (0 : ℝ) ≤ m by exact_mod_cast Nat.zero_le m]
      have hpos_div : 0 ≤ 1 / (((m + 1 : ℕ) : ℝ) + 1) := div_nonneg zero_le_one hm_pos.le
      rw [show L ^ ((c₂ : ℤ) - 1) = L ^ ((c₂ : ℝ) - 1) by rw [← Real.rpow_intCast]; push_cast; rfl,
        show L ^ (c₂ : ℤ) = L ^ (c₂ : ℝ) by rw [← Real.rpow_intCast]; push_cast; rfl]
      exact ⟨Real.rpow_le_rpow_of_exponent_le h1L.le (by linarith),
        Real.rpow_le_rpow_of_exponent_le h1L.le (by linarith)⟩
  have hk'_tend : Tendsto k' atTop (𝓝 (L ^ c₂)) := by
    have htail_tend : Tendsto kTail atTop (𝓝 (L ^ c₂)) := by
      have hexp : Tendsto (fun m : ℕ ↦ (c₂ : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 (c₂ : ℝ)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (c₂ : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [← Real.rpow_natCast]
      exact ((Real.continuous_const_rpow h0L.ne').tendsto _).comp hexp
    exact htail_tend.congr'
      (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ by cases m <;> [omega; rfl]⟩)
  let b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → ℝ) → ℝ := bOverride G G' t₀ b₀ e k'
  have hcomb : IsCombinatorialMap G G' t₀ C stdLam L b cMap :=
    isCombinatorialMap_bOverride hcomb₀ stdLam_strictAnti.antitone e k' hk'_mono hk'_Icc hk'_tend
  have hb_s : b 0 s = k0_inv⁻¹ := by
    change bOverride G G' t₀ b₀ e k' 0 s = _
    rw [bOverride_zero_two hs_nt, show (⟨orbitClosure G s, ⟨s, hs_nt, rfl⟩⟩ : Classes02) = cs
      from rfl, he_s]
  have hb_t : b 0 t = kTail 1 := by
    change bOverride G G' t₀ b₀ e k' 0 t = _
    rw [bOverride_zero_two ht_nt, show (⟨orbitClosure G t, ⟨t, ht_nt, rfl⟩⟩ : Classes02) = ct
      from rfl, he_t]
  have hsl_12_eq : ∀ u : ℕ, tupleSlice (pTriple u) 1 2 (by omega) le_rfl = ![t₀ 1, t₀ 2] :=
    fun u ↦ by ext k; fin_cases k <;> rfl
  have hsl_01_eq : ∀ u : ℕ, tupleSlice (pTriple u) 0 1 (by omega) (by omega) = pPair u :=
    fun u ↦ by ext k; fin_cases k <;> rfl
  have hb12_eq : b 1 (tupleSlice t 1 2 (by omega) le_rfl) =
      b 1 (tupleSlice s 1 2 (by omega) le_rfl) := by
    dsimp [t, s]; rw [hsl_12_eq, hsl_12_eq]
  have ha1_t_eq : aVec stdLam b 0 t 1 = a₁ := by
    have hflt1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
    have hlt12 : (1 : Fin 3) < 2 := by decide
    have ha2_b : aVec stdLam b 0 t 2 = (stdLam 2)⁻¹ :=
      upperTriDiagSolution_last (m := 2) (fun k : Fin 3 ↦ stdLam (0 + k.1))
        (zetaMatrixOfTuple b 0 t)
    have ha2_b0 : aVec stdLam b₀ 0 (pTriple 0) 2 = (stdLam 2)⁻¹ :=
      upperTriDiagSolution_last (m := 2) (fun k : Fin 3 ↦ stdLam (0 + k.1))
        (zetaMatrixOfTuple b₀ 0 (pTriple 0))
    dsimp only [a₁]
    rw [aVec_def, aVec_def, upperTriDiagSolution_apply, upperTriDiagSolution_apply, hflt1,
      Finset.sum_singleton, Finset.sum_singleton, zetaMatrixOfTuple_of_lt b 0 t hlt12,
      zetaMatrixOfTuple_of_lt b₀ 0 (pTriple 0) hlt12]
    change (1 - (b 1 (tupleSlice t 1 2 _ _))⁻¹ * aVec stdLam b 0 t 2) / stdLam 1 =
      (1 - (b₀ 1 (tupleSlice (pTriple 0) 1 2 _ _))⁻¹ * aVec stdLam b₀ 0 (pTriple 0) 2) / stdLam 1
    rw [ha2_b, ha2_b0]
    have hb_oth : b 1 (tupleSlice t 1 2 (by omega) le_rfl) =
        b₀ 1 (tupleSlice (pTriple 0) 1 2 (by omega) le_rfl) := by
      dsimp [b, t]; rw [bOverride_other (i := 1) (n := 1) (by decide), hsl_12_eq, hsl_12_eq]
    rw [hb_oth]
  have ha2_t_eq : aVec stdLam b 0 t 2 = a₂ := by
    dsimp only [a₂]
    exact (upperTriDiagSolution_last (m := 2) (fun k : Fin 3 ↦ stdLam (0 + k.1))
      (zetaMatrixOfTuple b 0 t)).trans
      (upperTriDiagSolution_last (m := 2) (fun k : Fin 3 ↦ stdLam (0 + k.1))
        (zetaMatrixOfTuple b₀ 0 (pTriple 0))).symm
  have haVec_eq : aVec stdLam b 0 t = aVec stdLam b 0 s := by
    rw [fin3_aVec_eq_iff stdLam_ne b 0 t s hb12_eq, ha1_t_eq, ha2_t_eq, hb_s, hb_t, inv_inv]
    have hb01_t : b 0 (tupleSlice t 0 1 (by omega) (by omega)) = b₀ 0 (pPair M_t) := by
      dsimp [b, t]; rw [bOverride_other (i := 0) (n := 1) (by decide), hsl_01_eq]
    have hb01_s : b 0 (tupleSlice s 0 1 (by omega) (by omega)) = b₀ 0 (pPair M_s) := by
      dsimp [b, s]; rw [bOverride_other (i := 0) (n := 1) (by decide), hsl_01_eq]
    rw [hb01_t, hb01_s]
    dsimp [k0_inv, δ]
    field_simp [ha₂_pos.ne']
    ring
  refine ⟨G, G', t₀, C, stdLam, L, b, cMap, t, s, hcomb, isClosed_intTransGroup,
    isNowhereDense_intTransGroup, hG_eq, hG'_count, hG'_dense, ht₀_dense, ht₀_disj,
    by norm_num, le_rfl, stdLam_strictAnti, stdLam_tendsto, stdLam_bounds, ht_nt, hs_nt,
    hts_ne, haVec_eq, fun hlam_nn hN β hβ ↦ ?_⟩
  rw [norm_linearComb_evalRenormed_eq_dot_aVec_Icc hcomb hlam_nn stdLam_strictAnti.antitone
      stdLam_tendsto stdLam_bounds hG'_dense hG_eq ht₀_disj ht_nt hβ,
    norm_linearComb_evalRenormed_eq_dot_aVec_Icc hcomb hlam_nn stdLam_strictAnti.antitone
      stdLam_tendsto stdLam_bounds hG'_dense hG_eq ht₀_disj hs_nt hβ,
    haVec_eq]

end Cor410Counterexample

end Papers.arxiv_2405_11148

end
