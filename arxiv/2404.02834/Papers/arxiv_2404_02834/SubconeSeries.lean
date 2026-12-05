module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2404_02834.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subcone Generating Series, Inclusion–Exclusion, and Denominator Lemma

This module formalizes Sections 5.1–5.3 of Ling Long and Yifan Yang, *Hodge numbers of
hypergeometric data* (`arXiv:2404.02834`):

1. **Subsets `S_+`, `S_-`, subcones `C(Δ_T)`, and generating series**: `indexSPlus`, `indexSMinus`,
   `subconeT`, `subconePoints`, `subconeWeightCount` (`m(k; T)`), `subconeGenSeries` (`g(x; T)`),
   and `coneGenSeries` (`g(x)`).
2. **Inclusion–exclusion (Section 5 Lemma 1)**: unique-support decompositions for `S_+` and `S_-`
   and both inclusion–exclusion identities (`coneGenSeries_eq_sum_SPlus`,
   `coneGenSeries_eq_sum_SMinus`).
3. **Denominator lemma (`lemma: denominator`)**: `subconeDenom` (`d_T`) and integrality of
   `d_T * a_j` (`subconePoints_coeff_mul_denom_mem_int`) via Cramer's rule and
   `abs_det_vertexSubmatrix`.

## Source correspondence

- `Hodge-arxiv.tex` (Section 5, lines 658–797):
  - `eq:g`: `subconeWeightCount`, `subconeGenSeries`, `coneGenSeries`.
  - Section 5 Lemma 1: `coneGenSeries_eq_sum_SPlus`, `coneGenSeries_eq_sum_SMinus`.
  - `lemma: denominator`: `subconeDenom`, `subconePoints_coeff_mul_denom_mem_int`.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_02834

/-! ### 1. Subsets `S_+`, `S_-`, Subcones `C(Δ_T)`, and Generating Series -/

/-- The numerator-side vertex index subset `S_+ = {0, ..., r - 1}`. -/
def indexSPlus (γ : GammaVec) : Finset (Fin (γ.dim + 1)) :=
  Finset.univ.filter fun i ↦ i.1 < γ.r

/-- Definitional unfolding of `indexSPlus`. -/
theorem indexSPlus_def (γ : GammaVec) :
    indexSPlus γ = Finset.univ.filter fun i : Fin (γ.dim + 1) ↦ i.1 < γ.r := by rfl

/-- Membership characterization of `indexSPlus`. -/
@[simp] theorem mem_indexSPlus_iff (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    i ∈ indexSPlus γ ↔ i.1 < γ.r := by
  simp [indexSPlus_def]

/-- The denominator-side vertex index subset `S_- = {r, ..., n}`. -/
def indexSMinus (γ : GammaVec) : Finset (Fin (γ.dim + 1)) :=
  Finset.univ.filter fun i ↦ γ.r ≤ i.1

/-- Definitional unfolding of `indexSMinus`. -/
theorem indexSMinus_def (γ : GammaVec) :
    indexSMinus γ = Finset.univ.filter fun i : Fin (γ.dim + 1) ↦ γ.r ≤ i.1 := by rfl

/-- Membership characterization of `indexSMinus`. -/
@[simp] theorem mem_indexSMinus_iff (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    i ∈ indexSMinus γ ↔ γ.r ≤ i.1 := by
  simp [indexSMinus_def]

/-- `indexSPlus γ` has cardinality `γ.r`. -/
@[simp] theorem card_indexSPlus (γ : GammaVec) : (indexSPlus γ).card = γ.r := by
  let e : Fin γ.r ↪ Fin (γ.dim + 1) :=
    ⟨fun i ↦ ⟨i.1, by have := i.isLt; have := γ.r_le_dim; omega⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : indexSPlus γ = (Finset.univ : Finset (Fin γ.r)).map e := by
    ext j; simp only [mem_indexSPlus_iff, Finset.mem_map, Finset.mem_univ, true_and, e]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `indexSMinus γ` has cardinality `γ.s`. -/
@[simp] theorem card_indexSMinus (γ : GammaVec) : (indexSMinus γ).card = γ.s := by
  let e : Fin γ.s ↪ Fin (γ.dim + 1) :=
    ⟨fun j ↦ ⟨γ.r + j.1, by rw [γ.dim_def]; have := j.isLt; have := γ.hs; omega⟩,
      fun a b h ↦ Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
  have heq : indexSMinus γ = (Finset.univ : Finset (Fin γ.s)).map e := by
    ext i; simp only [mem_indexSMinus_iff, Finset.mem_map, Finset.mem_univ, true_and, e]
    refine ⟨fun hi ↦ ⟨⟨i.1 - γ.r, by
        have hlt : i.1 < γ.dim + 1 := i.isLt
        have hdim : γ.dim = γ.r + γ.s - 1 := γ.dim_def
        have hs : 0 < γ.s := γ.hs
        omega⟩,
      Fin.ext (Nat.add_sub_cancel' hi)⟩,
      fun ⟨j, hj⟩ ↦ by rw [← hj]; exact Nat.le_add_right _ _⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `indexSPlus γ` is nonempty. -/
theorem indexSPlus_nonempty (γ : GammaVec) : (indexSPlus γ).Nonempty :=
  ⟨0, by simp [γ.hr]⟩

/-- `0 ∈ indexSPlus γ`. -/
theorem zero_mem_indexSPlus (γ : GammaVec) : (0 : Fin (γ.dim + 1)) ∈ indexSPlus γ := by
  simp [γ.hr]

/-- `Fin.last γ.dim ∉ indexSPlus γ`. -/
theorem last_notMem_indexSPlus (γ : GammaVec) : Fin.last γ.dim ∉ indexSPlus γ := by
  simp [γ.r_le_dim]

/-- `indexSMinus γ` is nonempty. -/
theorem indexSMinus_nonempty (γ : GammaVec) : (indexSMinus γ).Nonempty :=
  ⟨Fin.last γ.dim, by simp [γ.r_le_dim]⟩

/-- `Fin.last γ.dim ∈ indexSMinus γ`. -/
theorem last_mem_indexSMinus (γ : GammaVec) : Fin.last γ.dim ∈ indexSMinus γ := by
  simp [γ.r_le_dim]

/-- `0 ∉ indexSMinus γ`. -/
theorem zero_notMem_indexSMinus (γ : GammaVec) :
    (0 : Fin (γ.dim + 1)) ∉ indexSMinus γ := by
  rw [mem_indexSMinus_iff]; simp [γ.hr.ne']

/-- `indexSPlus γ` and `indexSMinus γ` are disjoint. -/
theorem disjoint_indexSPlus_indexSMinus (γ : GammaVec) :
    Disjoint (indexSPlus γ) (indexSMinus γ) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [mem_indexSPlus_iff] at hi1
  simp only [mem_indexSMinus_iff] at hi2; omega

/-- `indexSPlus γ` and `indexSMinus γ` partition `Finset.univ`. -/
@[simp] theorem indexSPlus_union_indexSMinus (γ : GammaVec) :
    indexSPlus γ ∪ indexSMinus γ = Finset.univ := by
  ext i; simp only [Finset.mem_union, mem_indexSPlus_iff, mem_indexSMinus_iff, Finset.mem_univ,
    iff_true]
  omega

/-- Reindexing a sum over `Fin γ.r` as a sum over `indexSPlus γ`, sending `γ.r - 1` to `0`
and `i < γ.r - 1` to `i + 1`. -/
theorem sum_indexSPlus_eq {M : Type*} [AddCommMonoid M] (γ : GammaVec)
    (f : Fin (γ.dim + 1) → M) (g : Fin γ.r → M)
    (h0 : f 0 = g ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩)
    (hsucc : ∀ i : Fin γ.r, i.1 ≠ γ.r - 1 →
      f ⟨i.1 + 1, by have := i.isLt; have := γ.r_le_dim; omega⟩ = g i) :
    ∑ i : Fin γ.r, g i = ∑ j ∈ indexSPlus γ, f j := by
  rw [indexSPlus_def]
  refine Finset.sum_bij (fun i _ ↦ if h : i.1 = γ.r - 1 then 0 else
      ⟨i.1 + 1, by have := i.isLt; have := γ.r_le_dim; omega⟩)
    (fun i _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact γ.hr
      · have := i.isLt; dsimp; omega)
    (fun i₁ _ i₂ _ heq ↦ by
      have hv := congrArg Fin.val heq
      split_ifs at hv with h1 h2
      · exact Fin.ext (by omega)
      · rw [Fin.val_zero] at hv; dsimp at hv; omega
      · rw [Fin.val_zero] at hv; dsimp at hv; omega
      · exact Fin.ext (by dsimp at hv; omega))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hj0 : j.1 = 0
      · refine ⟨⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩, Finset.mem_univ _, ?_⟩
        simp only [↓reduceDIte]; exact Fin.ext hj0.symm
      · refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [dite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega]
        exact Fin.ext (by dsimp; omega))
    (fun i _ ↦ by
      split_ifs with h
      · exact (h0.trans (congrArg g (Fin.ext h.symm))).symm
      · exact (hsucc i h).symm)

/-- Reindexing a sum over `Fin γ.s` as a sum over `indexSMinus γ`, sending `l` to `γ.r + l`. -/
theorem sum_indexSMinus_eq {M : Type*} [AddCommMonoid M] (γ : GammaVec)
    (f : Fin (γ.dim + 1) → M) (g : Fin γ.s → M)
    (hmap : ∀ l : Fin γ.s,
      f ⟨γ.r + l.1, by rw [γ.dim_def]; have := l.isLt; have := γ.hs; omega⟩ = g l) :
    ∑ l : Fin γ.s, g l = ∑ j ∈ indexSMinus γ, f j := by
  rw [indexSMinus_def]
  refine Finset.sum_bij
    (fun l _ ↦ ⟨γ.r + l.1, by rw [γ.dim_def]; have := l.isLt; have := γ.hs; omega⟩)
    (fun _ _ ↦ by simp)
    (fun _ _ _ _ heq ↦ Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega))
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1 - γ.r, by have := j.isLt; have := γ.dim_def; have := γ.hs; omega⟩,
        Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun l _ ↦ (hmap l).symm)

/-- On `indexSPlus γ \ {0}`, `coeffWeight γ (i + 1) = γ.p i`. -/
theorem coeffWeight_SPlus_succ {γ : GammaVec} (i : Fin γ.r) (hi : i.1 ≠ γ.r - 1) :
    coeffWeight γ ⟨i.1 + 1, by have := i.isLt; have := γ.r_le_dim; omega⟩ = γ.p i := by
  have hlt : i.1 + 1 < γ.r := by have := i.isLt; omega
  rw [coeffWeight_def]; simp [hlt]

/-- On `indexSMinus γ`, `coeffWeight γ (γ.r + l) = γ.q l`. -/
theorem coeffWeight_SMinus {γ : GammaVec} (l : Fin γ.s) :
    coeffWeight γ ⟨γ.r + l.1, by rw [γ.dim_def]; have := l.isLt; have := γ.hs; omega⟩ =
      γ.q l := by
  rw [coeffWeight_def]
  simp [γ.hr.ne', show ¬ γ.r + l.1 < γ.r by omega]

/-- The subcone `C(Δ_T)` generated by `{e_j | j ∈ T}`. -/
noncomputable def subconeT (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    PointedCone ℝ (Fin γ.dim → ℝ) :=
  PointedCone.hull ℝ (vertexVecR γ '' (T : Set (Fin (γ.dim + 1))))

/-- Definitional unfolding of `subconeT`. -/
theorem subconeT_def (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    subconeT γ T = PointedCone.hull ℝ (vertexVecR γ '' (T : Set (Fin (γ.dim + 1)))) := by rfl

/-- `subconeT γ T` is monotone in `T`. -/
theorem subconeT_mono (γ : GammaVec) {T₁ T₂ : Finset (Fin (γ.dim + 1))} (h : T₁ ⊆ T₂) :
    subconeT γ T₁ ≤ subconeT γ T₂ := by
  rw [subconeT_def, subconeT_def]
  exact Submodule.span_mono (Set.image_mono h)

/-- Every `subconeT γ T` is contained in `coneDelta γ`. -/
theorem subconeT_le_coneDelta (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    subconeT γ T ≤ coneDelta γ := by
  rw [subconeT_def, coneDelta_def]
  exact Submodule.span_mono (Set.image_subset_range _ _)

/-- `subconeT γ Finset.univ = coneDelta γ`. -/
@[simp] theorem subconeT_univ (γ : GammaVec) : subconeT γ Finset.univ = coneDelta γ := by
  rw [subconeT_def, coneDelta_def, Finset.coe_univ, Set.image_univ]

/-- Characterization of `subconeT γ T` via nonnegative coefficients supported on `T`. -/
theorem mem_subconeT_iff (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) (x : Fin γ.dim → ℝ) :
    x ∈ subconeT γ T ↔
      ∃ c : Fin (γ.dim + 1) → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j ∉ T, c j = 0) ∧
        (∑ j ∈ T, c j • vertexVecR γ j) = x := by
  constructor
  · intro hx
    rw [subconeT_def, PointedCone.mem_hull_set] at hx
    obtain ⟨f, hsupp, hf0, rfl⟩ := hx
    refine ⟨fun j ↦ if j ∈ T then f (vertexVecR γ j) else 0, fun j ↦ ?_,
      fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj, ?_⟩
    · by_cases hj : j ∈ T
      · simp [hj, hf0]
      · simp [hj]
    · have hsub : f.support ⊆ T.image (vertexVecR γ) := fun y hy ↦ by
        obtain ⟨j, hjT, rfl⟩ := hsupp hy
        exact Finset.mem_image.mpr ⟨j, hjT, rfl⟩
      have hsum_congr : ∑ j ∈ T, (if j ∈ T then f (vertexVecR γ j) else 0) • vertexVecR γ j =
          ∑ j ∈ T, f (vertexVecR γ j) • vertexVecR γ j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      rw [hsum_congr, ← Finset.sum_image (f := fun y ↦ f y • y)
        (fun _ _ _ _ h ↦ vertexVecR_injective γ h)]
      symm
      exact Finset.sum_subset hsub fun y _ hy ↦ by
        dsimp only; rw [Finsupp.notMem_support_iff.mp hy, zero_smul]
  · rintro ⟨c, hc0, _, rfl⟩
    exact sum_mem fun j hj ↦
      (subconeT γ T).smul_mem (hc0 j) (PointedCone.subset_hull ⟨j, hj, rfl⟩)

/-- The submonoid `C(Δ_T) ∩ ℤ^n` of lattice points in `subconeT γ T`. -/
noncomputable def subconePoints (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    AddSubmonoid (Fin γ.dim → ℤ) :=
  (subconeT γ T).latticePoints (intEmbed γ.dim)

/-- Definitional unfolding of `subconePoints`. -/
theorem subconePoints_def (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    subconePoints γ T = (subconeT γ T).latticePoints (intEmbed γ.dim) := by rfl

/-- Membership characterization of `subconePoints`. -/
@[simp] theorem mem_subconePoints_iff (γ : GammaVec) (T : Finset (Fin (γ.dim + 1)))
    (v : Fin γ.dim → ℤ) : v ∈ subconePoints γ T ↔ intEmbed γ.dim v ∈ subconeT γ T := by
  rw [subconePoints_def, PointedCone.mem_latticePoints]

/-- `subconePoints γ T` is monotone in `T`. -/
theorem subconePoints_mono (γ : GammaVec) {T₁ T₂ : Finset (Fin (γ.dim + 1))} (h : T₁ ⊆ T₂) :
    subconePoints γ T₁ ≤ subconePoints γ T₂ := by
  rw [subconePoints_def, subconePoints_def]
  exact PointedCone.latticePoints_mono (subconeT_mono γ h) _

/-- `subconePoints γ T ≤ conePoints γ`. -/
theorem subconePoints_le_conePoints (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    subconePoints γ T ≤ conePoints γ := by
  rw [subconePoints_def, conePoints_def]
  exact PointedCone.latticePoints_mono (subconeT_le_coneDelta γ T) _

/-- `subconePoints γ Finset.univ = conePoints γ`. -/
@[simp] theorem subconePoints_univ (γ : GammaVec) :
    subconePoints γ Finset.univ = conePoints γ := by
  rw [subconePoints_def, conePoints_def, subconeT_univ]

/-- `subconePoints γ ∅ = ⊥`. -/
@[simp] theorem subconePoints_empty (γ : GammaVec) : subconePoints γ ∅ = ⊥ := by
  ext v; simp only [mem_subconePoints_iff, mem_subconeT_iff, Finset.notMem_empty,
    not_false_eq_true, Finset.sum_empty, AddSubmonoid.mem_bot]
  constructor
  · rintro ⟨_, _, _, hv⟩
    refine funext fun k ↦ Int.cast_injective (α := ℝ) ?_
    have hk := congrArg (fun f : Fin γ.dim → ℝ ↦ f k) hv.symm
    simpa using hk
  · rintro rfl; exact ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, (map_zero _).symm⟩

/-- For `j ∈ T`, `vertexVec γ j ∈ subconePoints γ T`. -/
theorem vertexVec_mem_subconePoints (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    {j : Fin (γ.dim + 1)} (hj : j ∈ T) : vertexVec γ j ∈ subconePoints γ T := by
  rw [mem_subconePoints_iff, subconeT_def]
  have heq : intEmbed γ.dim (vertexVec γ j) = vertexVecR γ j := by
    ext k; simp [vertexVecR_apply]
  rw [heq]
  exact PointedCone.subset_hull ⟨j, hj, rfl⟩

/-- Finiteness of lattice points in `subconePoints γ T` of fixed weight `k`. -/
theorem finite_subconePoints_weight (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) (k : ℕ) :
    {v : Fin γ.dim → ℤ | v ∈ subconePoints γ T ∧ weight v = (k : ℤ)}.Finite :=
  (finite_conePoints_weight γ k).subset fun _ hv ↦ ⟨subconePoints_le_conePoints γ T hv.1, hv.2⟩

/-- Number `m(k; T)` of lattice points of weight `k` in `subconePoints γ T`. -/
noncomputable def subconeWeightCount (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) (k : ℕ) : ℕ :=
  Nat.card {v : Fin γ.dim → ℤ // v ∈ subconePoints γ T ∧ weight v = (k : ℤ)}

/-- Definitional unfolding of `subconeWeightCount`. -/
theorem subconeWeightCount_def (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) (k : ℕ) :
    subconeWeightCount γ T k =
      Nat.card {v : Fin γ.dim → ℤ // v ∈ subconePoints γ T ∧ weight v = (k : ℤ)} := by rfl

/-- `m(0; T) = 1`. -/
@[simp] theorem subconeWeightCount_zero (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    subconeWeightCount γ T 0 = 1 := by
  rw [subconeWeightCount_def]
  have huniq : Unique {v : Fin γ.dim → ℤ // v ∈ subconePoints γ T ∧ weight v = (0 : ℤ)} :=
    { default := ⟨0, (subconePoints γ T).zero_mem, weight_zero _⟩
      uniq := fun ⟨v, hv, hw⟩ ↦ Subtype.ext (eq_zero_of_mem_conePoints_of_weight_eq_zero γ
        (subconePoints_le_conePoints γ T hv) (by simpa using hw)) }
  exact Nat.card_unique

/-- `m(k; ∅) = if k = 0 then 1 else 0`. -/
@[simp] theorem subconeWeightCount_empty (γ : GammaVec) (k : ℕ) :
    subconeWeightCount γ ∅ k = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, subconeWeightCount_def]
    have hempty : IsEmpty {v : Fin γ.dim → ℤ // v ∈ subconePoints γ ∅ ∧ weight v = (k : ℤ)} :=
      ⟨fun ⟨v, hv, hw⟩ ↦ by
        rw [subconePoints_empty, AddSubmonoid.mem_bot] at hv
        subst hv; simp only [weight_zero] at hw
        exact hk (Int.natCast_inj.mp hw.symm)⟩
    exact Nat.card_of_isEmpty

/-- `m(k; Finset.univ) = coneWeightCount γ k`. -/
@[simp] theorem subconeWeightCount_univ (γ : GammaVec) (k : ℕ) :
    subconeWeightCount γ Finset.univ k = coneWeightCount γ k := by
  simp [subconeWeightCount_def, coneWeightCount_def]

/-- Generating series `g(x; T) = ∑_{k=0}^∞ m(k; T) x^k`. -/
noncomputable def subconeGenSeries (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (subconeWeightCount γ T k : ℤ)

/-- Definitional unfolding of `subconeGenSeries`. -/
theorem subconeGenSeries_def (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    subconeGenSeries γ T = PowerSeries.mk fun k ↦ (subconeWeightCount γ T k : ℤ) := by rfl

/-- Coefficient evaluation of `subconeGenSeries`. -/
@[simp] theorem coeff_subconeGenSeries (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) (k : ℕ) :
    PowerSeries.coeff k (subconeGenSeries γ T) = (subconeWeightCount γ T k : ℤ) := by
  rw [subconeGenSeries_def, PowerSeries.coeff_mk]

/-- Generating series `g(x) = ∑_{k=0}^∞ m(k) x^k`. -/
noncomputable def coneGenSeries (γ : GammaVec) : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (coneWeightCount γ k : ℤ)

/-- Definitional unfolding of `coneGenSeries`. -/
theorem coneGenSeries_def (γ : GammaVec) :
    coneGenSeries γ = PowerSeries.mk fun k ↦ (coneWeightCount γ k : ℤ) := by rfl

/-- Coefficient evaluation of `coneGenSeries`. -/
@[simp] theorem coeff_coneGenSeries (γ : GammaVec) (k : ℕ) :
    PowerSeries.coeff k (coneGenSeries γ) = (coneWeightCount γ k : ℤ) := by
  rw [coneGenSeries_def, PowerSeries.coeff_mk]

/-- `g(x; Finset.univ) = g(x)`. -/
@[simp] theorem subconeGenSeries_univ (γ : GammaVec) :
    subconeGenSeries γ Finset.univ = coneGenSeries γ := by
  ext k; simp

/-- `g(x; ∅) = 1`. -/
@[simp] theorem subconeGenSeries_empty (γ : GammaVec) : subconeGenSeries γ ∅ = 1 := by
  ext k; simp [PowerSeries.coeff_one]

/-! ### 2. Inclusion–Exclusion for `g(x)` (Section 5 Lemma 1) -/

private theorem eq_zero_of_sum_smul_vertexVecR_eq (γ : GammaVec) {d : Fin (γ.dim + 1) → ℝ}
    (hd : (∑ j : Fin (γ.dim + 1), d j • vertexVecR γ j) = 0) :
    ∀ j : Fin (γ.dim + 1), d j = -d (Fin.last γ.dim) * (coeffSign γ j : ℝ) := by
  let t : ℝ := d (Fin.last γ.dim)
  let d' : Fin (γ.dim + 1) → ℝ := fun j ↦ d j + t * (coeffSign γ j : ℝ)
  have hsum' : (∑ j : Fin (γ.dim + 1), d' j • vertexVecR γ j) = 0 := by
    simp only [d', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hd,
      sum_coeffSign_smul_vertexVecR, smul_zero, add_zero]
  have hd'_last : d' (Fin.last γ.dim) = 0 := by simp [d', t]
  have hsum_cast : (∑ j : Fin γ.dim, d' j.castSucc • vertexVecR γ j.castSucc) = 0 := by
    rw [Fin.sum_univ_castSucc, hd'_last, zero_smul, add_zero] at hsum'; exact hsum'
  have hd'_cast := (Fintype.linearIndependent_iff.mp
    (linearIndependent_vertexVecR_succAbove γ (Fin.last γ.dim))) (fun j ↦ d' j.castSucc)
    (by simpa [Fin.succAbove_last] using hsum_cast)
  intro j
  by_cases hj : j = Fin.last γ.dim
  · subst hj; rw [coeffSign_last]; norm_num
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    have hk := hd'_cast k; dsimp only [d'] at hk; linarith

private theorem coeffSign_side (γ : GammaVec) (isPlus : Bool) {j : Fin (γ.dim + 1)} :
    let S := if isPlus then indexSPlus γ else indexSMinus γ
    (j ∈ S → (coeffSign γ j : ℝ) = (if isPlus then 1 else -1) * (coeffWeight γ j : ℝ)) ∧
    (j ∉ S → (coeffSign γ j : ℝ) = (if isPlus then -1 else 1) * (coeffWeight γ j : ℝ)) := by
  cases isPlus <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_indexSMinus_iff,
    mem_indexSPlus_iff, not_le] <;> rw [coeffSign_def]
  · exact ⟨fun hj ↦ by simp [show ¬ j.1 < γ.r by omega], fun hj ↦ by simp [hj]⟩
  · exact ⟨fun hj ↦ by simp [hj], fun hj ↦ by simp [hj]⟩

private theorem exists_support_coneDelta (γ : GammaVec) (isPlus : Bool) {x : Fin γ.dim → ℝ}
    (hx : x ∈ coneDelta γ) :
    let S := if isPlus then indexSPlus γ else indexSMinus γ
    ∃ (T : Finset (Fin (γ.dim + 1))) (a : Fin (γ.dim + 1) → ℝ),
      ¬ S ⊆ T ∧ (∀ j ∈ T, 0 < a j) ∧ (∀ j ∉ T, a j = 0) ∧
        (∑ j ∈ T, a j • vertexVecR γ j) = x := by
  intro S; rw [mem_coneDelta_iff] at hx; obtain ⟨c, hc0, hcsum⟩ := hx
  have hSne : S.Nonempty := by
    cases isPlus <;> [exact indexSMinus_nonempty γ; exact indexSPlus_nonempty γ]
  obtain ⟨i₀, hi₀, hi₀_min⟩ := S.exists_min_image (fun i ↦ c i / (coeffWeight γ i : ℝ)) hSne
  let μ : ℝ := c i₀ / (coeffWeight γ i₀ : ℝ)
  let σ : ℝ := if isPlus then -1 else 1
  let c' : Fin (γ.dim + 1) → ℝ := fun j ↦ c j + σ * μ * (coeffSign γ j : ℝ)
  have hsign_S : ∀ j ∈ S, σ * (coeffSign γ j : ℝ) = -(coeffWeight γ j : ℝ) := fun j hj ↦ by
    rw [(coeffSign_side γ isPlus).1 hj]; cases isPlus <;> norm_num [σ]
  have hsign_notS : ∀ j ∉ S, σ * (coeffSign γ j : ℝ) = (coeffWeight γ j : ℝ) := fun j hj ↦ by
    rw [(coeffSign_side γ isPlus).2 hj]; cases isPlus <;> norm_num [σ]
  have hc'_nonneg : ∀ j, 0 ≤ c' j := fun j ↦ by
    by_cases hj : j ∈ S
    · have hw_pos : (0 : ℝ) < (coeffWeight γ j : ℝ) := Nat.cast_pos.mpr (coeffWeight_pos γ j)
      have hmul : μ * (coeffWeight γ j : ℝ) ≤ c j := (le_div_iff₀ hw_pos).mp (hi₀_min j hj)
      have hterm : σ * μ * (coeffSign γ j : ℝ) = -(μ * (coeffWeight γ j : ℝ)) := by
        rw [mul_assoc, mul_comm μ, ← mul_assoc, hsign_S j hj]; ring
      dsimp only [c']; linarith
    · have hμ0 : 0 ≤ μ := div_nonneg (hc0 i₀) (Nat.cast_nonneg _)
      have hterm : σ * μ * (coeffSign γ j : ℝ) = μ * (coeffWeight γ j : ℝ) := by
        rw [mul_assoc, mul_comm μ, ← mul_assoc, hsign_notS j hj]; ring
      have hw0 : (0 : ℝ) ≤ coeffWeight γ j := Nat.cast_nonneg _
      dsimp only [c']; rw [hterm]; nlinarith [hc0 j]
  have hc'_i₀ : c' i₀ = 0 := by
    have hw_ne : (coeffWeight γ i₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (coeffWeight_pos γ i₀)).ne'
    have hterm : σ * μ * (coeffSign γ i₀ : ℝ) = -(μ * (coeffWeight γ i₀ : ℝ)) := by
      rw [mul_assoc, mul_comm μ, ← mul_assoc, hsign_S i₀ hi₀]; ring
    dsimp only [c']; rw [hterm]; dsimp only [μ]; rw [div_mul_cancel₀ _ hw_ne, add_neg_cancel]
  let T : Finset (Fin (γ.dim + 1)) := Finset.univ.filter fun j ↦ 0 < c' j
  refine ⟨T, c', ?_, fun j hj ↦ (Finset.mem_filter.mp hj).2, fun j hj ↦ ?_, ?_⟩
  · intro hsub; have := (Finset.mem_filter.mp (hsub hi₀)).2; linarith
  · have := hc'_nonneg j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    linarith
  · have hsum_T : ∑ j ∈ T, c' j • vertexVecR γ j = ∑ j, c' j • vertexVecR γ j :=
      Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by
        have := hc'_nonneg j
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        rw [show c' j = 0 by linarith, zero_smul]
    rw [hsum_T]
    simp only [c', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
      sum_coeffSign_smul_vertexVecR, smul_zero, add_zero, hcsum]

private theorem unique_support_coneDelta (γ : GammaVec) (isPlus : Bool)
    {T₁ T₂ : Finset (Fin (γ.dim + 1))} {a₁ a₂ : Fin (γ.dim + 1) → ℝ}
    (hT₁ : ¬ (if isPlus then indexSPlus γ else indexSMinus γ) ⊆ T₁)
    (hpos₁ : ∀ j ∈ T₁, 0 < a₁ j) (hzero₁ : ∀ j ∉ T₁, a₁ j = 0)
    (hT₂ : ¬ (if isPlus then indexSPlus γ else indexSMinus γ) ⊆ T₂)
    (hpos₂ : ∀ j ∈ T₂, 0 < a₂ j) (hzero₂ : ∀ j ∉ T₂, a₂ j = 0)
    (heq : (∑ j ∈ T₁, a₁ j • vertexVecR γ j) = ∑ j ∈ T₂, a₂ j • vertexVecR γ j) :
    T₁ = T₂ ∧ a₁ = a₂ := by
  have hsum₁ : (∑ j ∈ T₁, a₁ j • vertexVecR γ j) = ∑ j, a₁ j • vertexVecR γ j :=
    Finset.sum_subset (Finset.subset_univ T₁) fun j _ hj ↦ by rw [hzero₁ j hj, zero_smul]
  have hsum₂ : (∑ j ∈ T₂, a₂ j • vertexVecR γ j) = ∑ j, a₂ j • vertexVecR γ j :=
    Finset.sum_subset (Finset.subset_univ T₂) fun j _ hj ↦ by rw [hzero₂ j hj, zero_smul]
  have hdiff : (∑ j : Fin (γ.dim + 1), (a₁ j - a₂ j) • vertexVecR γ j) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [← hsum₁, ← hsum₂, heq, sub_self]
  have hrel := eq_zero_of_sum_smul_vertexVecR_eq γ hdiff
  obtain ⟨i₁, hi₁_S, hi₁_not⟩ := Finset.not_subset.mp hT₁
  obtain ⟨i₂, hi₂_S, hi₂_not⟩ := Finset.not_subset.mp hT₂
  have ha₁_nn : ∀ j, 0 ≤ a₁ j := fun j ↦ by
    by_cases hj : j ∈ T₁ <;> [exact (hpos₁ j hj).le; simp [hzero₁ j hj]]
  have ha₂_nn : ∀ j, 0 ≤ a₂ j := fun j ↦ by
    by_cases hj : j ∈ T₂ <;> [exact (hpos₂ j hj).le; simp [hzero₂ j hj]]
  have ht0 : a₁ (Fin.last γ.dim) - a₂ (Fin.last γ.dim) = 0 := by
    have h1 := hrel i₁; have h2 := hrel i₂
    rw [hzero₁ i₁ hi₁_not, zero_sub] at h1; rw [hzero₂ i₂ hi₂_not, sub_zero] at h2
    rw [(coeffSign_side γ isPlus).1 hi₁_S] at h1
    rw [(coeffSign_side γ isPlus).1 hi₂_S] at h2
    have hw₁ : (0 : ℝ) < coeffWeight γ i₁ := Nat.cast_pos.mpr (coeffWeight_pos γ i₁)
    have hw₂ : (0 : ℝ) < coeffWeight γ i₂ := Nat.cast_pos.mpr (coeffWeight_pos γ i₂)
    cases isPlus <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
      exact le_antisymm (by nlinarith [ha₁_nn i₂, ha₂_nn i₁])
        (by nlinarith [ha₁_nn i₂, ha₂_nn i₁])
  have ha : a₁ = a₂ := funext fun j ↦ by
    have hj := hrel j; rw [ht0, neg_zero, zero_mul] at hj; linarith
  refine ⟨Finset.ext fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩, ha⟩
  · by_contra hj₂; have h1 := hpos₁ j hj; have h2 := hzero₂ j hj₂; rw [ha] at h1; linarith
  · by_contra hj₁; have h1 := hzero₁ j hj₁; have h2 := hpos₂ j hj; rw [ha] at h1; linarith

private theorem existsUnique_support_side (γ : GammaVec) (isPlus : Bool) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) :
    let S := if isPlus then indexSPlus γ else indexSMinus γ
    ∃! p : Σ T : {T : Finset (Fin (γ.dim + 1)) // ¬ S ⊆ T},
        {a : Fin (γ.dim + 1) → ℝ // (∀ j ∈ T.1, 0 < a j) ∧ (∀ j ∉ T.1, a j = 0)},
      (∑ j ∈ p.1.1, p.2.1 j • vertexVecR γ j) = intEmbed γ.dim v := by
  intro S; rw [mem_conePoints_iff] at hv
  obtain ⟨T, a, hT, hpos, hzero, hsum⟩ := exists_support_coneDelta γ isPlus hv
  refine ⟨⟨⟨T, hT⟩, ⟨a, hpos, hzero⟩⟩, hsum, ?_⟩
  rintro ⟨⟨T', hT'⟩, ⟨a', hpos', hzero'⟩⟩ hsum'
  obtain ⟨hTeq, haeq⟩ := unique_support_coneDelta γ isPlus hT' hpos' hzero' hT hpos hzero
    (hsum'.trans hsum.symm)
  subst hTeq; exact Sigma.ext rfl (heq_of_eq (Subtype.ext haeq))

/-- Every lattice point `v ∈ conePoints γ` has a unique positive conical expression supported
on a subset `T` not containing `indexSPlus γ`. -/
theorem existsUnique_support_SPlus (γ : GammaVec) {v : Fin γ.dim → ℤ} (hv : v ∈ conePoints γ) :
    ∃! p : Σ T : {T : Finset (Fin (γ.dim + 1)) // ¬ indexSPlus γ ⊆ T},
        {a : Fin (γ.dim + 1) → ℝ // (∀ j ∈ T.1, 0 < a j) ∧ (∀ j ∉ T.1, a j = 0)},
      (∑ j ∈ p.1.1, p.2.1 j • vertexVecR γ j) = intEmbed γ.dim v :=
  existsUnique_support_side γ true hv

/-- Every lattice point `v ∈ conePoints γ` has a unique positive conical expression supported
on a subset `T` not containing `indexSMinus γ`. -/
theorem existsUnique_support_SMinus (γ : GammaVec) {v : Fin γ.dim → ℤ} (hv : v ∈ conePoints γ) :
    ∃! p : Σ T : {T : Finset (Fin (γ.dim + 1)) // ¬ indexSMinus γ ⊆ T},
        {a : Fin (γ.dim + 1) → ℝ // (∀ j ∈ T.1, 0 < a j) ∧ (∀ j ∉ T.1, a j = 0)},
      (∑ j ∈ p.1.1, p.2.1 j • vertexVecR γ j) = intEmbed γ.dim v :=
  existsUnique_support_side γ false hv

private noncomputable def supportSide (γ : GammaVec) (isPlus : Bool) (v : Fin γ.dim → ℤ) :
    Finset (Fin (γ.dim + 1)) := by
  classical
  exact if hv : v ∈ conePoints γ then
    (Classical.choose (existsUnique_support_side γ isPlus hv)).1.1 ∩
      (if isPlus then indexSPlus γ else indexSMinus γ)
  else ∅

private theorem supportSide_ssubset (γ : GammaVec) (isPlus : Bool) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) :
    supportSide γ isPlus v ⊂ (if isPlus then indexSPlus γ else indexSMinus γ) := by
  classical
  simp only [supportSide, hv, ↓reduceDIte, Finset.ssubset_iff_subset_ne]
  exact ⟨Finset.inter_subset_right, fun h ↦
    (Classical.choose (existsUnique_support_side γ isPlus hv)).1.2 fun x hx ↦
      (Finset.mem_inter.mp (h.symm ▸ hx)).1⟩

private theorem mem_subconePoints_side_iff (γ : GammaVec) (isPlus : Bool) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) {U : Finset (Fin (γ.dim + 1))}
    (hU : U ⊂ (if isPlus then indexSPlus γ else indexSMinus γ)) :
    v ∈ subconePoints γ (if isPlus then U ∪ indexSMinus γ else indexSPlus γ ∪ U) ↔
      supportSide γ isPlus v ⊆ U := by
  classical
  let S := if isPlus then indexSPlus γ else indexSMinus γ
  let S' := if isPlus then indexSMinus γ else indexSPlus γ
  let Uinc := if isPlus then U ∪ indexSMinus γ else indexSPlus γ ∪ U
  have hdisj : Disjoint S S' := by
    cases isPlus <;> [exact (disjoint_indexSPlus_indexSMinus γ).symm;
      exact disjoint_indexSPlus_indexSMinus γ]
  have hunion : S ∪ S' = Finset.univ := by
    cases isPlus <;> [rw [Finset.union_comm]; skip] <;> exact indexSPlus_union_indexSMinus γ
  have hUinc : Uinc = U ∪ S' := by
    cases isPlus <;> simp only [Uinc, S', Bool.false_eq_true, ↓reduceIte, Finset.union_comm]
  let p := Classical.choose (existsUnique_support_side γ isPlus hv)
  have hp_spec : (∑ j ∈ p.1.1, p.2.1 j • vertexVecR γ j) = intEmbed γ.dim v :=
    (Classical.choose_spec (existsUnique_support_side γ isPlus hv)).1
  have hsupp : supportSide γ isPlus v = p.1.1 ∩ S := by simp [supportSide, hv, p, S]
  rw [hsupp, show (if isPlus then U ∪ indexSMinus γ else indexSPlus γ ∪ U) = Uinc from rfl, hUinc]
  constructor
  · intro hvU; rw [mem_subconePoints_iff, mem_subconeT_iff] at hvU
    obtain ⟨b, hb0, hbzero, hsum⟩ := hvU
    let T' := (U ∪ S').filter fun j ↦ 0 < b j
    have hnot : ¬ S ⊆ T' := fun hsub ↦ hU.ne (Finset.Subset.antisymm hU.subset
      fun j hj ↦ (Finset.mem_union.mp ((hsub.trans (Finset.filter_subset _ _)) hj)).elim id
        fun h ↦ absurd hj (Finset.disjoint_right.mp hdisj h))
    have hbzero' : ∀ j ∉ T', b j = 0 := fun j hj ↦ by
      by_cases hjU : j ∈ U ∪ S'
      · simp only [T', Finset.mem_filter, hjU, true_and, not_lt] at hj; exact le_antisymm hj (hb0 j)
      · exact hbzero j hjU
    have hsum' : ∑ j ∈ T', b j • vertexVecR γ j = intEmbed γ.dim v := by
      rw [← hsum]; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjT' ↦ by
        rw [hbzero' j hjT', zero_smul]
    have hTeq := (unique_support_coneDelta γ isPlus hnot (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      hbzero' p.1.2 p.2.2.1 p.2.2.2 (hsum'.trans hp_spec.symm)).1
    have hT'_sub : p.1.1 ⊆ U ∪ S' := hTeq ▸ (Finset.filter_subset _ _ : T' ⊆ U ∪ S')
    intro j hj; rcases Finset.mem_inter.mp hj with ⟨hj1, hj2⟩
    exact (Finset.mem_union.mp (hT'_sub hj1)).elim id
      fun h ↦ absurd hj2 (Finset.disjoint_right.mp hdisj h)
  · intro hsub; rw [mem_subconePoints_iff]
    have hp_sub : p.1.1 ⊆ U ∪ S' := fun j hj ↦ by
      by_cases hjS : j ∈ S
      · exact Finset.mem_union_left _ (hsub (Finset.mem_inter.mpr ⟨hj, hjS⟩))
      · exact Finset.mem_union_right _
          ((Finset.mem_union.mp (hunion ▸ Finset.mem_univ j)).resolve_left hjS)
    exact subconeT_mono γ hp_sub ((mem_subconeT_iff γ p.1.1 _).mpr ⟨p.2.1, fun j ↦ by
      by_cases hj : j ∈ p.1.1 <;> [exact (p.2.2.1 j hj).le; simp [p.2.2.2 j hj]], p.2.2.2, hp_spec⟩)

private theorem sum_powersetCard_sub_pow_eq_one {α : Type*} [DecidableEq α] {S A : Finset α}
    (hA : A ⊂ S) :
    ∑ k ∈ Finset.range S.card, (-1 : ℤ) ^ (S.card - 1 - k) *
      ∑ U ∈ S.powersetCard k, (if A ⊆ U then (1 : ℤ) else 0) = 1 := by
  have h1 : ∀ k ∈ Finset.range S.card,
      (-1 : ℤ) ^ (S.card - 1 - k) * ∑ U ∈ S.powersetCard k, (if A ⊆ U then (1 : ℤ) else 0) =
      ∑ U ∈ S.powersetCard k, (if A ⊆ U then (-1 : ℤ) ^ (S.card - 1 - U.card) else 0) :=
    fun k _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U hU ↦ ?_
      split_ifs <;> simp [(Finset.mem_powersetCard.mp hU).2]
  have hdisj : ((Finset.range S.card : Finset ℕ) : Set ℕ).PairwiseDisjoint S.powersetCard :=
    fun _ _ _ _ hab ↦ Finset.disjoint_powersetCard_of_ne hab S S
  have hpart : (Finset.range S.card).biUnion S.powersetCard = S.ssubsets := by
    ext U; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.mem_ssubsets]
    exact ⟨fun ⟨_, hk, hUS, rfl⟩ ↦ Finset.ssubset_iff_subset_ne.mpr
      ⟨hUS, fun heq ↦ hk.ne (congrArg Finset.card heq)⟩,
      fun hU ↦ ⟨U.card, Finset.card_lt_card hU, hU.subset, rfl⟩⟩
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion hdisj, hpart, ← Finset.sum_filter]
  let R : Finset α := S \ A
  have hR_ne : R.Nonempty :=
    Finset.sdiff_nonempty.mpr fun h ↦ hA.ne (Finset.Subset.antisymm hA.subset h)
  have hbij : (∑ U ∈ S.ssubsets.filter (A ⊆ ·), (-1 : ℤ) ^ (S.card - 1 - U.card)) =
      ∑ W ∈ R.powerset.erase R, (-1 : ℤ) ^ (R.card - 1 - W.card) := by
    symm; refine Finset.sum_bij (fun W _ ↦ A ∪ W) (fun W hW ↦ ?_) (fun W₁ hW₁ W₂ hW₂ heq ↦ ?_)
      (fun U hU ↦ ?_) (fun W hW ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_powerset] at hW
      rw [Finset.mem_filter, Finset.mem_ssubsets]
      refine ⟨Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.union_subset hA.subset (hW.2.trans Finset.sdiff_subset), fun heq ↦ hW.1 ?_⟩,
        Finset.subset_union_left⟩
      ext x; exact ⟨fun hx ↦ hW.2 hx, fun hx ↦ (Finset.mem_union.mp
        (heq ▸ (Finset.mem_sdiff.mp hx).1)).elim (fun h ↦ absurd h (Finset.mem_sdiff.mp hx).2) id⟩
    · simp only [Finset.mem_erase, Finset.mem_powerset] at hW₁ hW₂
      rw [← Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right hW₁.2), heq,
        Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right hW₂.2)]
    · rw [Finset.mem_filter, Finset.mem_ssubsets] at hU
      refine ⟨U \ A, Finset.mem_erase.mpr ⟨fun heq ↦ hU.1.ne (Finset.Subset.antisymm hU.1.subset
        (by rw [← Finset.union_sdiff_of_subset hU.2, heq, Finset.union_sdiff_of_subset hA.subset])),
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hU.1.subset Finset.Subset.rfl)⟩,
        Finset.union_sdiff_of_subset hU.2⟩
    · simp only [Finset.mem_erase, Finset.mem_powerset] at hW
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hW.2)]
      have hRcard : R.card = S.card - A.card := Finset.card_sdiff_of_subset hA.subset
      have hW_lt : W.card < R.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hW.2, hW.1⟩)
      have hAS : A.card < S.card := Finset.card_lt_card hA
      rw [hRcard, show S.card - 1 - (A.card + W.card) = S.card - A.card - 1 - W.card by omega]
  have hpow_sum : ∑ W ∈ R.powerset.erase R, (-1 : ℤ) ^ W.card = -(-1 : ℤ) ^ R.card := by
    have hsub := Finset.add_sum_erase R.powerset (fun W ↦ (-1 : ℤ) ^ W.card)
      (Finset.mem_powerset.mpr Finset.Subset.rfl)
    rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty hR_ne] at hsub; linarith
  have hfactor : ∑ W ∈ R.powerset.erase R, (-1 : ℤ) ^ (R.card - 1 - W.card) =
      (-1 : ℤ) ^ (R.card - 1) * ∑ W ∈ R.powerset.erase R, (-1 : ℤ) ^ W.card := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W hW ↦ ?_
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hW).2, (Finset.mem_erase.mp hW).1⟩)
    have hsq : (-1 : ℤ) ^ W.card * (-1 : ℤ) ^ W.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℤ) ^ (R.card - 1 - W.card)
        = (-1 : ℤ) ^ (R.card - 1 - W.card) * ((-1 : ℤ) ^ W.card * (-1 : ℤ) ^ W.card) := by
            rw [hsq, mul_one]
      _ = ((-1 : ℤ) ^ (R.card - 1 - W.card) * (-1 : ℤ) ^ W.card) * (-1 : ℤ) ^ W.card := by ring
      _ = (-1 : ℤ) ^ (R.card - 1) * (-1 : ℤ) ^ W.card := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hbij, hfactor, hpow_sum, mul_neg, ← pow_add]
  have hRpos : 1 ≤ R.card := hR_ne.card_pos
  have hodd : R.card - 1 + R.card = 2 * (R.card - 1) + 1 := by omega
  rw [hodd, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_neg]

private theorem coneWeightCount_incl_excl_aux (γ : GammaVec) (m n : ℕ)
    (S : Finset (Fin (γ.dim + 1))) (supp : (Fin γ.dim → ℤ) → Finset (Fin (γ.dim + 1)))
    (inc : Finset (Fin (γ.dim + 1)) → Finset (Fin (γ.dim + 1)))
    (hcard : S.card = n) (hsupp : ∀ v ∈ conePoints γ, supp v ⊂ S)
    (hiff : ∀ v ∈ conePoints γ, ∀ U ⊂ S, v ∈ subconePoints γ (inc U) ↔ supp v ⊆ U) :
    (coneWeightCount γ m : ℤ) =
      ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (n - 1 - k) *
        ∑ T ∈ S.powersetCard k, (subconeWeightCount γ (inc T) m : ℤ) := by
  classical
  let V : Finset (Fin γ.dim → ℤ) := (finite_conePoints_weight γ m).toFinset
  have hV_card : (coneWeightCount γ m : ℤ) = ∑ _v ∈ V, (1 : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, coneWeightCount_def]
    exact_mod_cast (show Nat.card {v // v ∈ conePoints γ ∧ weight v = (m : ℤ)} = V.card by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr ⟨fun v ↦ ⟨v.1, (Set.Finite.mem_toFinset _).mpr v.2⟩,
        fun v ↦ ⟨v.1, (Set.Finite.mem_toFinset _).mp v.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩)
  have hsub_card : ∀ k ∈ Finset.range n, ∀ T ∈ S.powersetCard k,
      (subconeWeightCount γ (inc T) m : ℤ) = ∑ v ∈ V, if supp v ⊆ T then (1 : ℤ) else 0 := by
    intro k hk T hT
    have hT_ssub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨(Finset.mem_powersetCard.mp hT).1, fun heq ↦ by
        have := (Finset.mem_powersetCard.mp hT).2
        have := Finset.mem_range.mp hk; rw [heq, hcard] at *; omega⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, subconeWeightCount_def]
    congr 1; rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      ⟨fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        ⟨subconePoints_le_conePoints γ _ v.2.1, v.2.2⟩,
        (hiff v.1 (subconePoints_le_conePoints γ _ v.2.1) T hT_ssub).mp v.2.1⟩⟩,
      fun v ↦ ⟨v.1, (hiff v.1 ((Set.Finite.mem_toFinset _).mp
        (Finset.mem_filter.mp v.2).1).1 T hT_ssub).mpr (Finset.mem_filter.mp v.2).2,
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp v.2).1).2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  calc (coneWeightCount γ m : ℤ) = ∑ _v ∈ V, (1 : ℤ) := hV_card
    _ = ∑ v ∈ V, ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (n - 1 - k) *
          ∑ T ∈ S.powersetCard k, (if supp v ⊆ T then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun v hv ↦ by
          simpa [hcard] using (sum_powersetCard_sub_pow_eq_one
            (hsupp v ((Set.Finite.mem_toFinset _).mp hv).1)).symm
    _ = ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (n - 1 - k) *
          ∑ T ∈ S.powersetCard k, ∑ v ∈ V, (if supp v ⊆ T then (1 : ℤ) else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.sum_congr rfl fun T hT ↦ (hsub_card k hk T hT).symm]

/-- Weight-by-weight inclusion–exclusion for `coneWeightCount` along `S_+`. -/
theorem coneWeightCount_eq_sum_SPlus (γ : GammaVec) (m : ℕ) :
    (coneWeightCount γ m : ℤ) =
      ∑ k ∈ Finset.range γ.r, (-1 : ℤ) ^ (γ.r - 1 - k) *
        ∑ T ∈ (indexSPlus γ).powersetCard k,
          (subconeWeightCount γ (T ∪ indexSMinus γ) m : ℤ) :=
  coneWeightCount_incl_excl_aux γ m γ.r (indexSPlus γ) (supportSide γ true) (· ∪ indexSMinus γ)
    (card_indexSPlus γ) (fun _ hv ↦ supportSide_ssubset γ true hv)
    (fun _ hv _ hU ↦ mem_subconePoints_side_iff γ true hv hU)

/-- Weight-by-weight inclusion–exclusion for `coneWeightCount` along `S_-`. -/
theorem coneWeightCount_eq_sum_SMinus (γ : GammaVec) (m : ℕ) :
    (coneWeightCount γ m : ℤ) =
      ∑ k ∈ Finset.range γ.s, (-1 : ℤ) ^ (γ.s - 1 - k) *
        ∑ T ∈ (indexSMinus γ).powersetCard k,
          (subconeWeightCount γ (indexSPlus γ ∪ T) m : ℤ) :=
  coneWeightCount_incl_excl_aux γ m γ.s (indexSMinus γ) (supportSide γ false) (indexSPlus γ ∪ ·)
    (card_indexSMinus γ) (fun _ hv ↦ supportSide_ssubset γ false hv)
    (fun _ hv _ hU ↦ mem_subconePoints_side_iff γ false hv hU)

private theorem coeff_neg_one_pow_mul (e : ℕ) (φ : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff m ((-1 : PowerSeries ℤ) ^ e * φ) =
      (-1 : ℤ) ^ e * PowerSeries.coeff m φ := by
  have hcast : (-1 : PowerSeries ℤ) ^ e = PowerSeries.C ((-1 : ℤ) ^ e) := by
    rw [map_pow, map_neg, map_one]
  rw [hcast, PowerSeries.coeff_C_mul]

/-- First inclusion–exclusion identity expressing `coneGenSeries γ` via proper subsets of
`indexSPlus γ`. -/
theorem coneGenSeries_eq_sum_SPlus (γ : GammaVec) :
    coneGenSeries γ =
      ∑ k ∈ Finset.range γ.r, (-1 : PowerSeries ℤ) ^ (γ.r - 1 - k) *
        ∑ T ∈ (indexSPlus γ).powersetCard k, subconeGenSeries γ (T ∪ indexSMinus γ) := by
  ext m
  simp only [coeff_coneGenSeries, map_sum, coeff_neg_one_pow_mul, coeff_subconeGenSeries]
  exact coneWeightCount_eq_sum_SPlus γ m

/-- Second inclusion–exclusion identity expressing `coneGenSeries γ` via proper subsets of
`indexSMinus γ`. -/
theorem coneGenSeries_eq_sum_SMinus (γ : GammaVec) :
    coneGenSeries γ =
      ∑ k ∈ Finset.range γ.s, (-1 : PowerSeries ℤ) ^ (γ.s - 1 - k) *
        ∑ T ∈ (indexSMinus γ).powersetCard k, subconeGenSeries γ (indexSPlus γ ∪ T) := by
  ext m
  simp only [coeff_coneGenSeries, map_sum, coeff_neg_one_pow_mul, coeff_subconeGenSeries]
  exact coneWeightCount_eq_sum_SMinus γ m

/-! ### 3. Denominator Lemma (`lemma: denominator`) -/

/-- Denominator `d_T = gcd {coeffWeight γ i | i ∉ T}` for a subset `T ⊆ Fin (γ.dim + 1)`. -/
def subconeDenom (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) : ℕ :=
  (Finset.univ \ T).gcd (coeffWeight γ)

/-- Definitional unfolding of `subconeDenom`. -/
theorem subconeDenom_def (γ : GammaVec) (T : Finset (Fin (γ.dim + 1))) :
    subconeDenom γ T = (Finset.univ \ T).gcd (coeffWeight γ) := by rfl

/-- When `T ≠ Finset.univ`, `subconeDenom γ T` is positive. -/
theorem subconeDenom_pos (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))} (hT : T ≠ Finset.univ) :
    0 < subconeDenom γ T := by
  rw [subconeDenom_def, Nat.pos_iff_ne_zero]; intro h0
  obtain ⟨i, hi⟩ : ∃ i : Fin (γ.dim + 1), i ∉ T := by
    by_contra! h; exact hT (Finset.eq_univ_iff_forall.mpr h)
  have hdvd : subconeDenom γ T ∣ coeffWeight γ i := by
    rw [subconeDenom_def]; exact Finset.gcd_dvd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
  rw [subconeDenom_def, h0, zero_dvd_iff] at hdvd
  exact (coeffWeight_pos γ i).ne' hdvd

/-- For every `i ∉ T`, `subconeDenom γ T ∣ coeffWeight γ i`. -/
theorem subconeDenom_dvd_coeffWeight (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    {i : Fin (γ.dim + 1)} (hi : i ∉ T) : subconeDenom γ T ∣ coeffWeight γ i := by
  rw [subconeDenom_def]; exact Finset.gcd_dvd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)

/-- When `Fin.last γ.dim ∉ T`, `subconeDenom γ T = 1`. -/
theorem subconeDenom_eq_one_of_notMem_last (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hlast : Fin.last γ.dim ∉ T) : subconeDenom γ T = 1 := by
  have hdvd := subconeDenom_dvd_coeffWeight γ hlast
  rw [coeffWeight_last] at hdvd; exact Nat.eq_one_of_dvd_one hdvd

private theorem coeffWeight_mul_coeff_mem_int (γ : GammaVec) {i : Fin (γ.dim + 1)}
    {v : Fin γ.dim → ℤ} {a : Fin (γ.dim + 1) → ℝ} (ha_i : a i = 0)
    (hsum : (∑ j : Fin (γ.dim + 1), a j • vertexVecR γ j) = intEmbed γ.dim v) :
    ∀ k : Fin γ.dim, ∃ m : ℤ, (coeffWeight γ i : ℝ) * a (i.succAbove k) = (m : ℝ) := by
  let M : Matrix (Fin γ.dim) (Fin γ.dim) ℝ := vertexSubmatrix γ i
  let Mz : Matrix (Fin γ.dim) (Fin γ.dim) ℤ := fun p q ↦ vertexVec γ (i.succAbove p) q
  have hM_cast : M = Mz.map (Int.castRingHom ℝ) := by
    ext p q; dsimp [M, Mz]; rw [vertexSubmatrix_def, vertexVecR_apply]; rfl
  let c : Fin γ.dim → ℝ := fun p ↦ a (i.succAbove p)
  have hc_vecMul : Matrix.vecMul c M = intEmbed γ.dim v := by
    have hsum_i := Fin.sum_univ_succAbove (fun j ↦ a j • vertexVecR γ j) i
    rw [ha_i, zero_smul, zero_add] at hsum_i
    ext q
    have hq := congrArg (fun f : Fin γ.dim → ℝ ↦ f q) (hsum_i.symm.trans hsum)
    simpa [Matrix.vecMul, dotProduct, c, M, vertexSubmatrix_def] using hq
  have hdet_mul : M.det • c = Matrix.vecMul (intEmbed γ.dim v) (Matrix.adjugate M) := by
    calc M.det • c = Matrix.vecMul c (M.det • (1 : Matrix (Fin γ.dim) (Fin γ.dim) ℝ)) := by
          ext k; simp [Matrix.vecMul_smul, Matrix.vecMul_one]
      _ = Matrix.vecMul c (M * Matrix.adjugate M) := by rw [Matrix.mul_adjugate]
      _ = Matrix.vecMul (Matrix.vecMul c M) (Matrix.adjugate M) := by rw [Matrix.vecMul_vecMul]
      _ = Matrix.vecMul (intEmbed γ.dim v) (Matrix.adjugate M) := by rw [hc_vecMul]
  have hadj_cast : Matrix.adjugate M = (Matrix.adjugate Mz).map (Int.castRingHom ℝ) := by
    rw [hM_cast]; exact (RingHom.map_adjugate (Int.castRingHom ℝ) Mz).symm
  have hdet_cases : M.det = (coeffWeight γ i : ℝ) ∨ M.det = -(coeffWeight γ i : ℝ) :=
    abs_eq (Nat.cast_nonneg (coeffWeight γ i)) |>.mp (abs_det_vertexSubmatrix γ i)
  intro k
  let mz : ℤ := (Matrix.vecMul v (Matrix.adjugate Mz)) k
  have hentry : M.det * c k = (mz : ℝ) := by
    have hk := congrArg (fun f : Fin γ.dim → ℝ ↦ f k) hdet_mul
    have hvec : Matrix.vecMul (intEmbed γ.dim v) (Matrix.adjugate M) k = (mz : ℝ) := by
      rw [hadj_cast]; simp [Matrix.vecMul, dotProduct, mz]
    simpa [c] using hk.trans hvec
  rcases hdet_cases with hdet | hdet
  · exact ⟨mz, by rw [← hdet]; exact hentry⟩
  · exact ⟨-mz, by rw [show (coeffWeight γ i : ℝ) = -M.det by linarith]; push_cast; linarith⟩

private theorem finset_gcd_mul_mem_int {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℕ) (x : ℝ) (h : ∀ i ∈ s, ∃ m : ℤ, (f i : ℝ) * x = (m : ℝ)) :
    ∃ m : ℤ, ((s.gcd f : ℕ) : ℝ) * x = (m : ℝ) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    obtain ⟨m, hm⟩ := h a (Finset.mem_singleton_self a)
    exact ⟨m, by simpa using hm⟩
  | @cons a s ha hs ih =>
    obtain ⟨m₁, hm₁⟩ := h a (Finset.mem_cons_self a s)
    obtain ⟨m₂, hm₂⟩ := ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi)
    have hgcd_eq : (s.cons a ha).gcd f = Nat.gcd (f a) (s.gcd f) := Finset.gcd_cons ha
    let g : ℕ := s.gcd f
    let ga : ℤ := Int.gcdA (f a : ℤ) (g : ℤ)
    let gb : ℤ := Int.gcdB (f a : ℤ) (g : ℤ)
    have hbez : (Int.gcd (f a : ℤ) (g : ℤ) : ℤ) = (f a : ℤ) * ga + (g : ℤ) * gb :=
      Int.gcd_eq_gcd_ab (f a : ℤ) (g : ℤ)
    have hgcd_coe : ((Nat.gcd (f a) g : ℕ) : ℤ) = (Int.gcd (f a : ℤ) (g : ℤ) : ℤ) := by
      rw [Int.gcd_natCast_natCast]
    have hbezR : ((Nat.gcd (f a) g : ℕ) : ℝ) = (f a : ℝ) * (ga : ℝ) + (g : ℝ) * (gb : ℝ) := by
      exact_mod_cast hgcd_coe.symm ▸ hbez
    refine ⟨m₁ * ga + m₂ * gb, ?_⟩
    rw [hgcd_eq, show s.gcd f = g from rfl, hbezR]
    calc ((f a : ℝ) * (ga : ℝ) + (g : ℝ) * (gb : ℝ)) * x
        = ((f a : ℝ) * x) * (ga : ℝ) + ((g : ℝ) * x) * (gb : ℝ) := by ring
      _ = (m₁ : ℝ) * (ga : ℝ) + (m₂ : ℝ) * (gb : ℝ) := by rw [hm₁, hm₂]
      _ = _ := by push_cast; ring

/-- Denominator integrality (`lemma: denominator`): for a proper subset `T ⊂ S` and any lattice
point `v` written as `∑ j ∈ T, a j • e_j`, we have `d_T * a_j ∈ ℤ` for all `j ∈ T`. -/
theorem subconePoints_coeff_mul_denom_mem_int (γ : GammaVec) {T : Finset (Fin (γ.dim + 1))}
    (hT : T ≠ Finset.univ) {v : Fin γ.dim → ℤ}
    {a : Fin (γ.dim + 1) → ℝ} (ha_zero : ∀ j ∉ T, a j = 0)
    (ha_sum : (∑ j ∈ T, a j • vertexVecR γ j) = intEmbed γ.dim v) :
    ∀ j ∈ T, ∃ m : ℤ, (subconeDenom γ T : ℝ) * a j = (m : ℝ) := by
  intro j hjT
  have hne : (Finset.univ \ T).Nonempty := by
    by_contra! h
    exact hT (Finset.eq_univ_iff_forall.mpr fun i ↦ by
      by_contra hi; exact Finset.notMem_empty i (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩))
  have hsum_all : (∑ l : Fin (γ.dim + 1), a l • vertexVecR γ l) = intEmbed γ.dim v := by
    rw [← ha_sum]; symm
    exact Finset.sum_subset (Finset.subset_univ T) fun l _ hl ↦ by rw [ha_zero l hl, zero_smul]
  rw [subconeDenom_def]
  refine finset_gcd_mul_mem_int hne (coeffWeight γ) (a j) fun i hi ↦ ?_
  have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
  obtain ⟨k, hk⟩ := (Fin.range_succAbove i).ge (show j ∈ ({i} : Set _)ᶜ from fun h ↦ hiT (h ▸ hjT))
  rw [← hk]; exact coeffWeight_mul_coeff_mem_int γ (ha_zero i hiT) hsum_all k

end Papers.arxiv_2404_02834
