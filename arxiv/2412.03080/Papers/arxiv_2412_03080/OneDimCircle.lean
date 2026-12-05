module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.OneDimCircleEqs

import Mathlib.Topology.Sequences

/-!
# Dyadic Density, Split-and-Merge Process, and Uniqueness on $\mathbb{S}^1$

Density of the dyadic angle sets $D_k = \{m\pi / 2^k \mid m \le 2^k\}$ in $[0, \pi]$,
identically unit equal-mass scaling $f \equiv 1$ and equal-mass additivity on $\mathbb{S}^1$,
the split-and-merge compactness process for unequal masses in 1D, and uniqueness of the finite
mass center system on $\mathbb{S}^1$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.dyadicCircleSet`,
  `Papers.arxiv_2412_03080.circleScaleFn_eq_one`,
  `Papers.arxiv_2412_03080.MassCenterSystem.op_eq_add_spherical_one_of_eq_mass`:
  dyadic sets $D_k$, $f \equiv 1$, and equal-mass additivity on $\mathbb{S}^1$.
* `Papers.arxiv_2412_03080.splitMergeStep`, `Papers.arxiv_2412_03080.splitMergeSeq`,
  `Papers.arxiv_2412_03080.op_eq_add_of_eq_mass_oneDim`:
  the split-and-merge iteration and the general unequal-mass additivity reduction in 1D.
* `Papers.arxiv_2412_03080.MassCenterSystem.op_eq_add_spherical_one`,
  `Papers.arxiv_2412_03080.MassCenterSystem.eval_eq_sum_spherical_one`,
  `Papers.arxiv_2412_03080.instUniqueMassCenterSystemSphericalOne`:
  complete characterization and uniqueness of `MassCenterSystem .spherical 1`.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  3.5.1 (`\label{s1-2}`, lines 981–1079).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Dyadic Angle Sets $D_k$ and Equal-Mass Additivity on $\mathbb{S}^1$ -/

/-- The dyadic angle set $D_k = \{ m \pi / 2^k \mid m \le 2^k \} \subseteq [0, \pi]$. -/
def dyadicCircleSet (k : ℕ) : Set ℝ :=
  {x | ∃ m : ℕ, m ≤ 2 ^ k ∧ x = (m : ℝ) * Real.pi / (2 : ℝ) ^ k}

theorem dyadicCircleSet_def (k : ℕ) :
    dyadicCircleSet k = {x | ∃ m : ℕ, m ≤ 2 ^ k ∧ x = (m : ℝ) * Real.pi / (2 : ℝ) ^ k} := by
  rfl

@[simp, grind =] theorem mem_dyadicCircleSet {k : ℕ} {x : ℝ} :
    x ∈ dyadicCircleSet k ↔ ∃ m : ℕ, m ≤ 2 ^ k ∧ x = (m : ℝ) * Real.pi / (2 : ℝ) ^ k :=
  Iff.rfl

theorem dyadicCircleSet_subset_Icc (k : ℕ) : dyadicCircleSet k ⊆ Icc 0 Real.pi := by
  rintro x ⟨m, hm, rfl⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  exact ⟨by positivity, (div_le_iff₀ hpow_pos).mpr <| by
    have hm_real : (m : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hm
    nlinarith [Real.pi_pos]⟩

theorem mem_dyadicCircleSet_pi_sub_iff {k : ℕ} {d : ℝ} :
    d ∈ dyadicCircleSet k ↔ Real.pi - d ∈ dyadicCircleSet k := by
  have haux : ∀ x : ℝ, x ∈ dyadicCircleSet k → Real.pi - x ∈ dyadicCircleSet k := by
    rintro x ⟨m, hm, rfl⟩; refine ⟨2 ^ k - m, Nat.sub_le _ _, ?_⟩
    have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [Nat.cast_sub hm, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hpow_ne]
  exact ⟨haux d, fun h ↦ by simpa using haux (Real.pi - d) h⟩

theorem circleScaleFn_eq_one_of_mem_dyadicCircleSet (F : MassCenterSystem .spherical 1) :
    ∀ (k : ℕ) {x : ℝ}, x ∈ dyadicCircleSet k → circleScaleFn F x = 1 := by
  intro k; induction k with
  | zero =>
      rintro x ⟨m, hm, rfl⟩
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
        simp [circleScaleFn_zero, circleScaleFn_pi]
  | succ k ih =>
      rintro x ⟨m, hm, rfl⟩
      by_cases hle : m ≤ 2 ^ k
      · set d : ℝ := (m : ℝ) * Real.pi / (2 : ℝ) ^ k
        have hd_mem : d ∈ dyadicCircleSet k := ⟨m, hle, rfl⟩
        rw [show (m : ℝ) * Real.pi / (2 : ℝ) ^ (k + 1) = d / 2 by
          dsimp [d]; rw [pow_succ]; ring]
        exact (circleScaleFn_half_eq_one_iff F
          (dyadicCircleSet_subset_Icc k hd_mem)).mpr (ih hd_mem)
      · push Not at hle
        set d : ℝ := ((2 ^ (k + 1) - m : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ k
        have hd_mem : d ∈ dyadicCircleSet k := ⟨2 ^ (k + 1) - m, by omega, rfl⟩
        have hd_Icc := dyadicCircleSet_subset_Icc k hd_mem
        have hx_eq : (m : ℝ) * Real.pi / (2 : ℝ) ^ (k + 1) = Real.pi - d / 2 := by
          have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
          dsimp [d]; rw [Nat.cast_sub hm, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          field_simp [hpow_ne]; ring
        have hprod := circleScaleFn_pi_sub F hd_Icc
        rw [ih (mem_dyadicCircleSet_pi_sub_iff.mp hd_mem),
          (circleScaleFn_half_eq_one_iff F hd_Icc).mpr (ih hd_mem), one_mul] at hprod
        rw [hx_eq, ← hprod]

private def dyadicFloorApprox (x : ℝ) (k : ℕ) : ℝ :=
  (⌊x * (2 : ℝ) ^ k / Real.pi⌋₊ : ℝ) * Real.pi / (2 : ℝ) ^ k

private lemma dyadicFloorApprox_props {x : ℝ} (hx : x ∈ Icc 0 Real.pi) (k : ℕ) :
    dyadicFloorApprox x k ∈ dyadicCircleSet k ∧ 0 ≤ dyadicFloorApprox x k ∧
      dyadicFloorApprox x k ≤ x ∧ x - dyadicFloorApprox x k < Real.pi * (1 / 2 : ℝ) ^ k := by
  dsimp [dyadicFloorApprox]; have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set m : ℕ := ⌊x * (2 : ℝ) ^ k / Real.pi⌋₊
  have hx_nonneg : 0 ≤ x * (2 : ℝ) ^ k / Real.pi :=
    div_nonneg (mul_nonneg hx.1 hpow_pos.le) Real.pi_pos.le
  have hlow : (m : ℝ) * Real.pi / (2 : ℝ) ^ k ≤ x :=
    (div_le_iff₀ hpow_pos).mpr ((le_div_iff₀ Real.pi_pos).mp (Nat.floor_le hx_nonneg))
  have hm_le : m ≤ 2 ^ k := by
    have h1 : (m : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (Nat.floor_le hx_nonneg).trans ((div_le_iff₀ Real.pi_pos).mpr (by nlinarith [hx.2]))
    exact Nat.cast_le.mp h1
  refine ⟨⟨m, hm_le, rfl⟩, by positivity, hlow, ?_⟩
  have hlt :=
    (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (x * (2 : ℝ) ^ k / Real.pi))
  rw [one_div, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hpow_pos]
  have hmul : (x - (m : ℝ) * Real.pi / (2 : ℝ) ^ k) * (2 : ℝ) ^ k =
      x * (2 : ℝ) ^ k - (m : ℝ) * Real.pi := by field_simp [hpow_pos.ne']
  linarith

theorem subset_closure_iUnion_dyadicCircleSet :
    Icc 0 Real.pi ⊆ closure (⋃ k : ℕ, dyadicCircleSet k) := fun x hx ↦
  Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨k, hk⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε Real.pi_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨hmem, _, hlow, _⟩ := dyadicFloorApprox_props hx k
    refine ⟨dyadicFloorApprox x k, mem_iUnion.mpr ⟨k, hmem⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith [(dyadicFloorApprox_props hx k).2.2.2, (lt_div_iff₀ Real.pi_pos).mp hk]

theorem circleScaleFn_eq_one_of_mem_Icc (F : MassCenterSystem .spherical 1) {x : ℝ}
    (hx : x ∈ Icc 0 Real.pi) : circleScaleFn F x = 1 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · exact circleScaleFn_pi F
  · have h0 : Tendsto (fun k : ℕ ↦ Real.pi * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Real.pi)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have hlim : Tendsto (dyadicFloorApprox x) atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub h0) tendsto_const_nhds
        (fun k ↦ by linarith [(dyadicFloorApprox_props hx k).2.2.2])
        (fun k ↦ (dyadicFloorApprox_props hx k).2.2.1)
    have hlim_f :=
      ((continuousOn_circleScaleFn_Ico F).continuousWithinAt ⟨hx.1, hx_lt⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall fun k ↦ ⟨(dyadicFloorApprox_props hx k).2.1,
            (dyadicFloorApprox_props hx k).2.2.1.trans_lt hx_lt⟩))
    rw [show (circleScaleFn F ∘ dyadicFloorApprox x) = fun _ ↦ (1 : ℝ) from funext fun k ↦
      circleScaleFn_eq_one_of_mem_dyadicCircleSet F k (dyadicFloorApprox_props hx k).1] at hlim_f
    exact tendsto_nhds_unique hlim_f tendsto_const_nhds

/-- Equal-mass additivity on $\mathbb{S}^1$: $m_{\mathbf{u}} = m_{\mathbf{v}} \implies
\mathbf{u} \oplus \mathbf{v} = \mathbf{u} + \mathbf{v}$. -/
theorem MassCenterSystem.op_eq_add_spherical_one_of_eq_mass (F : MassCenterSystem .spherical 1)
    {u v : MaterialVec .spherical 1} (hmass : u.mass = v.mass) : F.op u v = u + v := by
  by_cases hu : u = 0
  · subst hu; rw [(v.mass_eq_zero_iff).mp (by simpa using hmass.symm)]; simp
  · have hv : v ≠ 0 := (v.mass_pos_iff).mp (hmass ▸ (u.mass_pos_iff).mpr hu)
    rw [F.op_eq_circleScaleFn_scaleNonneg_add hu hv hmass]
    exact MaterialVec.ext (by
      rw [MaterialVec.vec_scaleNonneg, circleScaleFn_eq_one_of_mem_Icc F
        (ModelSpace.dist_spherical_mem_Icc (u.toModelSpace hu) (v.toModelSpace hv)), one_smul])

@[simp, grind =] theorem circleScaleFn_eq_one (F : MassCenterSystem .spherical 1) (x : ℝ) :
    circleScaleFn F x = 1 := by
  rw [circleScaleFn_def]; split_ifs with h0
  · rfl
  · rw [F.op_eq_add_spherical_one_of_eq_mass (by simp), div_self h0]

theorem continuous_circleScaleFn (F : MassCenterSystem .spherical 1) :
    Continuous (circleScaleFn F) := by
  rw [show circleScaleFn F = fun _ ↦ (1 : ℝ) from funext (circleScaleFn_eq_one F)]
  exact continuous_const

/-! ### 2. Split-and-Merge Process and Uniqueness on $\mathbb{S}^1$ -/

/-- Second-countability instance on `MaterialVec G n` via its inducing embedding into `Ambient n`.
-/
local instance instSecondCountableMaterialVec (G : GeometryKind) (n : ℕ) :
    SecondCountableTopology (MaterialVec G n) :=
  (MaterialVec.isInducing_vec G n).secondCountableTopology

private def splitMergeLeft {G : GeometryKind} (x y : MaterialVec G 1) (h : y.mass < x.mass) :
    MaterialVec G 1 × MaterialVec G 1 :=
  let k := y.mass / x.mass
  (MaterialVec.scaleNonneg (1 - k) (sub_nonneg.mpr (div_le_one_of_le₀ h.le x.mass_nonneg)) x,
   MaterialVec.scaleNonneg k (div_nonneg y.mass_nonneg x.mass_nonneg) x + y)

/-- One step of the split-and-merge process on a pair of 1D material vectors. -/
def splitMergeStep {G : GeometryKind}
    (p : MaterialVec G 1 × MaterialVec G 1) : MaterialVec G 1 × MaterialVec G 1 :=
  if h1 : p.2.mass < p.1.mass then splitMergeLeft p.1 p.2 h1
  else if h2 : p.1.mass < p.2.mass then
    ((splitMergeLeft p.2 p.1 h2).2, (splitMergeLeft p.2 p.1 h2).1)
  else
    (MaterialVec.scaleNonneg (1 / 2) (by norm_num) (p.1 + p.2),
     MaterialVec.scaleNonneg (1 / 2) (by norm_num) (p.1 + p.2))

theorem splitMergeStep_def {G : GeometryKind} (p : MaterialVec G 1 × MaterialVec G 1) :
    splitMergeStep p =
      if h1 : p.2.mass < p.1.mass then
        (MaterialVec.scaleNonneg (1 - p.2.mass / p.1.mass)
          (sub_nonneg.mpr (div_le_one_of_le₀ h1.le p.1.mass_nonneg)) p.1,
         MaterialVec.scaleNonneg (p.2.mass / p.1.mass)
          (div_nonneg p.2.mass_nonneg p.1.mass_nonneg) p.1 + p.2)
      else if h2 : p.1.mass < p.2.mass then
        (MaterialVec.scaleNonneg (p.1.mass / p.2.mass)
          (div_nonneg p.1.mass_nonneg p.2.mass_nonneg) p.2 + p.1,
         MaterialVec.scaleNonneg (1 - p.1.mass / p.2.mass)
          (sub_nonneg.mpr (div_le_one_of_le₀ h2.le p.2.mass_nonneg)) p.2)
      else
        (MaterialVec.scaleNonneg (1 / 2) (by norm_num) (p.1 + p.2),
         MaterialVec.scaleNonneg (1 / 2) (by norm_num) (p.1 + p.2)) := by rfl

/-- Iterated split-and-merge sequence $(\mathbf{a}_i, \mathbf{b}_i)$. -/
def splitMergeSeq {G : GeometryKind} (a b : MaterialVec G 1) :
    ℕ → MaterialVec G 1 × MaterialVec G 1
  | 0 => (a, b)
  | i + 1 => splitMergeStep (splitMergeSeq a b i)

@[simp, grind =] theorem splitMergeSeq_zero {G : GeometryKind} (a b : MaterialVec G 1) :
    splitMergeSeq a b 0 = (a, b) := by rfl

@[simp, grind =] theorem splitMergeSeq_succ {G : GeometryKind} (a b : MaterialVec G 1) (i : ℕ) :
    splitMergeSeq a b (i + 1) = splitMergeStep (splitMergeSeq a b i) := by rfl

private lemma op_splitMergeStep_of_eq_mass {G : GeometryKind} (F : MassCenterSystem G 1)
    (heq : ∀ u v : MaterialVec G 1, u.mass = v.mass → F.op u v = u + v)
    (p : MaterialVec G 1 × MaterialVec G 1) :
    F.op (splitMergeStep p).1 (splitMergeStep p).2 = F.op p.1 p.2 := by
  rw [splitMergeStep_def]; split_ifs with h1 h2 <;> dsimp only
  · have hm1 : 0 < p.1.mass := lt_of_le_of_lt p.2.mass_nonneg h1
    rw [← heq _ _ (by rw [MaterialVec.mass_scaleNonneg, div_mul_cancel₀ _ hm1.ne']),
      ← F.op_assoc, F.op_overlapping, scaleNonneg_congr (sub_add_cancel 1 _) _ zero_le_one,
      MaterialVec.scaleNonneg_one_left]
  · have hm2 : 0 < p.2.mass := lt_of_le_of_lt p.1.mass_nonneg h2
    rw [← heq _ _ (by rw [MaterialVec.mass_scaleNonneg, div_mul_cancel₀ _ hm2.ne']),
      F.op_comm _ p.1, F.op_assoc, F.op_overlapping,
      scaleNonneg_congr (add_sub_cancel _ 1) _ zero_le_one, MaterialVec.scaleNonneg_one_left]
  · rw [F.op_overlapping,
      scaleNonneg_congr (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) _ zero_le_one,
      MaterialVec.scaleNonneg_one_left, heq _ _ (le_antisymm (not_lt.mp h1) (not_lt.mp h2))]

theorem op_splitMergeSeq_spherical (F : MassCenterSystem .spherical 1)
    (a b : MaterialVec .spherical 1) (i : ℕ) :
    F.op (splitMergeSeq a b i).1 (splitMergeSeq a b i).2 = F.op a b := by
  induction i with
  | zero => rfl
  | succ _ ih =>
      rw [splitMergeSeq_succ,
        op_splitMergeStep_of_eq_mass F (fun _ _ h ↦ F.op_eq_add_spherical_one_of_eq_mass h), ih]

theorem add_splitMergeSeq {G : GeometryKind} (a b : MaterialVec G 1) (i : ℕ) :
    (splitMergeSeq a b i).1 + (splitMergeSeq a b i).2 = a + b := by
  induction i with
  | zero => rfl
  | succ _ ih =>
      rw [splitMergeSeq_succ, splitMergeStep_def]; split_ifs <;>
        (rw [← ih]; apply MaterialVec.ext
         simp only [MaterialVec.vec_add, MaterialVec.vec_scaleNonneg]; module)

private def materialParallelogram {G : GeometryKind} (a b : MaterialVec G 1) :
    Set (MaterialVec G 1) :=
  Set.range fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦
    MaterialVec.scaleNonneg q.1.1 q.1.2.1 a + MaterialVec.scaleNonneg q.2.1 q.2.2.1 b

private lemma splitMergeSeq_mem_materialParallelogram {G : GeometryKind}
    (a b : MaterialVec G 1) (i : ℕ) :
    (splitMergeSeq a b i).1 ∈ materialParallelogram a b ∧
      (splitMergeSeq a b i).2 ∈ materialParallelogram a b := by
  have hstep : ∀ p : MaterialVec G 1 × MaterialVec G 1,
      materialParallelogram (splitMergeStep p).1 (splitMergeStep p).2 ⊆
        materialParallelogram p.1 p.2 := by
    rintro p _ ⟨⟨⟨s, hs0, hs1⟩, ⟨t, ht0, ht1⟩⟩, rfl⟩
    dsimp only; rw [splitMergeStep_def]; split_ifs with h1 h2
    · set k := p.2.mass / p.1.mass; have hk0 := div_nonneg p.2.mass_nonneg p.1.mass_nonneg
      have hk1 := div_le_one_of_le₀ h1.le p.1.mass_nonneg
      exact ⟨(⟨s * (1 - k) + t * k, by nlinarith, by nlinarith⟩, ⟨t, ht0, ht1⟩),
        MaterialVec.ext (by simp only [MaterialVec.vec_add, MaterialVec.vec_scaleNonneg]; module)⟩
    · set k := p.1.mass / p.2.mass; have hk0 := div_nonneg p.1.mass_nonneg p.2.mass_nonneg
      have hk1 := div_le_one_of_le₀ h2.le p.2.mass_nonneg
      exact ⟨(⟨s, hs0, hs1⟩, ⟨s * k + t * (1 - k), by nlinarith, by nlinarith⟩),
        MaterialVec.ext (by simp only [MaterialVec.vec_add, MaterialVec.vec_scaleNonneg]; module)⟩
    · exact ⟨(⟨(s + t) / 2, by linarith, by linarith⟩,
          ⟨(s + t) / 2, by linarith, by linarith⟩),
        MaterialVec.ext (by simp only [MaterialVec.vec_add, MaterialVec.vec_scaleNonneg]; module)⟩
  have hsub : ∀ j : ℕ, materialParallelogram (splitMergeSeq a b j).1 (splitMergeSeq a b j).2 ⊆
      materialParallelogram a b := fun j ↦ by
    induction j with | zero => exact Subset.rfl | succ _ ih => exact (hstep _).trans ih
  exact ⟨hsub i ⟨(⟨1, zero_le_one, le_rfl⟩, ⟨0, le_rfl, zero_le_one⟩), by simp⟩,
    hsub i ⟨(⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩), by simp⟩⟩

private lemma half_dist_toModelSpace_add_of_eq_mass {G : GeometryKind} (hG : G ≠ .hyperbolic)
    {u v : MaterialVec G 1} (hu : u ≠ 0) (hv : v ≠ 0) (hmass : u.mass = v.mass)
    (huv : u + v ≠ 0) :
    dist (u.toModelSpace hu) ((u + v).toModelSpace huv) =
      dist (u.toModelSpace hu) (v.toModelSpace hv) / 2 ∧
    dist (v.toModelSpace hv) ((u + v).toModelSpace huv) =
      dist (u.toModelSpace hu) (v.toModelSpace hv) / 2 := by
  suffices h1 : dist (u.toModelSpace hu) ((u + v).toModelSpace huv) =
      dist (u.toModelSpace hu) (v.toModelSpace hv) / 2 from
    ⟨h1, (MaterialVec.dist_toModelSpace_add_self_of_eq_mass hu hv hmass huv).symm.trans h1⟩
  set p := u.toModelSpace hu; set q := v.toModelSpace hv; set m := u.mass
  have hm_pos : 0 < m := u.mass_pos_iff.mpr hu
  have huv_vec : (u + v).vec = m • (p.val + q.val) := by
    rw [MaterialVec.vec_add, u.vec_eq_mass_smul_pointVec, v.vec_eq_mass_smul_pointVec, ← hmass,
      MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace, smul_add]
  cases G
  · rw [ModelSpace.dist_euclidean_eq, ModelSpace.dist_euclidean_eq,
      MaterialVec.val_toModelSpace huv, MaterialVec.pointVec_of_ne_zero huv, huv_vec]
    have hm_sum : (u + v).mass = 2 * m := by
      rw [MaterialVec.mass_euclidean, MaterialVec.vec_add, PiLp.add_apply,
        ← MaterialVec.mass_euclidean, ← MaterialVec.mass_euclidean, ← hmass]; ring
    rw [hm_sum, smul_smul, show p.val - ((2 * m)⁻¹ * m) • (p.val + q.val) =
      (1 / 2 : ℝ) • (p.val - q.val) by
        rw [show (2 * m)⁻¹ * m = (1 / 2 : ℝ) by field_simp [hm_pos.ne']]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  · set d := dist p q; have hd := ModelSpace.dist_spherical_mem_Icc p q
    obtain ⟨g, hgp, hgq⟩ := exists_isometry_circlePoint_pair p q
    have huv_eq : u + v = MaterialVec.scaleNonneg m hm_pos.le
        (MaterialVec.mapIsometry g (circleUnitVec 0 + circleUnitVec d)) := MaterialVec.ext <| by
      rw [huv_vec, MaterialVec.vec_scaleNonneg, MaterialVec.mapIsometry_add, circleUnitVec_def,
        circleUnitVec_def, MaterialVec.mapIsometry_ofMassPoint,
        MaterialVec.mapIsometry_ofMassPoint, hgp, hgq, MaterialVec.vec_add,
        MaterialVec.vec_ofMassPoint, MaterialVec.vec_ofMassPoint, one_smul, one_smul]
    have hd_lt : d < Real.pi := lt_of_le_of_ne hd.2 fun hpi ↦ huv <| by
      rw [huv_eq, hpi, circleUnitVec_zero_add_pi, MaterialVec.mapIsometry_zero,
        MaterialVec.scaleNonneg_zero_right]
    obtain ⟨hne_c, _, hpt_c⟩ := circleUnitVec_add_pair hd.1 (by linarith)
    have hmid : (u + v).toModelSpace huv = g (circlePoint (d / 2)) := ModelSpace.ext <| by
      rw [MaterialVec.val_toModelSpace, huv_eq, MaterialVec.pointVec_scaleNonneg_of_pos hm_pos,
        MaterialVec.pointVec_mapIsometry g hne_c, hpt_c, zero_add]
    rw [show p = g (circlePoint 0) from hgp.symm, hmid, g.dist_eq,
      dist_circlePoint_of_le (by positivity) (by linarith [hd.2, Real.pi_pos]), sub_zero]
  · exact False.elim (hG rfl)

private def metricSegment {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    Set (ModelSpace G n) :=
  {z | dist p z + dist z q = dist p q}

private lemma step_dist_and_segment_gt {G : GeometryKind} (hG : G ≠ .hyperbolic)
    {x y : MaterialVec G 1} (hx : x ≠ 0) (hy : y ≠ 0) (hpv : x.pointVec + y.pointVec ≠ 0)
    (hlt : y.mass < x.mass) :
    ∃ (hx' : (splitMergeLeft x y hlt).1 ≠ 0) (hy' : (splitMergeLeft x y hlt).2 ≠ 0),
      (splitMergeLeft x y hlt).1.pointVec + (splitMergeLeft x y hlt).2.pointVec ≠ 0 ∧
      dist ((splitMergeLeft x y hlt).1.toModelSpace hx')
        ((splitMergeLeft x y hlt).2.toModelSpace hy') =
        dist (x.toModelSpace hx) (y.toModelSpace hy) / 2 ∧
      metricSegment ((splitMergeLeft x y hlt).1.toModelSpace hx')
        ((splitMergeLeft x y hlt).2.toModelSpace hy') ⊆
        metricSegment (x.toModelSpace hx) (y.toModelSpace hy) := by
  have hmx := x.mass_pos_iff.mpr hx; have hmy := y.mass_pos_iff.mpr hy
  set k := y.mass / x.mass; have hk_pos : 0 < k := div_pos hmy hmx
  have hk1_pos : 0 < 1 - k := sub_pos.mpr ((div_lt_one hmx).mpr hlt)
  set u := MaterialVec.scaleNonneg k hk_pos.le x
  have hu_ne : u ≠ 0 := u.mass_pos_iff.mp <| by
    rw [MaterialVec.mass_scaleNonneg]; exact mul_pos hk_pos hmx
  have hu_mass : u.mass = y.mass := by
    rw [MaterialVec.mass_scaleNonneg]; exact div_mul_cancel₀ _ hmx.ne'
  have hu_pt : u.toModelSpace hu_ne = x.toModelSpace hx := ModelSpace.ext <| by
    rw [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace]
    exact MaterialVec.pointVec_scaleNonneg_of_pos hk_pos x
  have huy_ne : u + y ≠ 0 := fun h0 ↦ hpv <| by
    have hv := congrArg MaterialVec.vec h0
    rw [MaterialVec.vec_add, u.vec_eq_mass_smul_pointVec, y.vec_eq_mass_smul_pointVec, hu_mass,
      MaterialVec.pointVec_scaleNonneg_of_pos hk_pos, ← smul_add, MaterialVec.vec_zero] at hv
    exact (smul_eq_zero.mp hv).resolve_left hmy.ne'
  have hx' : (splitMergeLeft x y hlt).1 ≠ 0 := by
    rw [← MaterialVec.mass_pos_iff]; dsimp [splitMergeLeft]
    rw [MaterialVec.mass_scaleNonneg]; exact mul_pos hk1_pos hmx
  have hpt1 : (splitMergeLeft x y hlt).1.toModelSpace hx' = x.toModelSpace hx :=
    ModelSpace.ext <| by
      rw [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace]
      exact MaterialVec.pointVec_scaleNonneg_of_pos hk1_pos x
  rcases half_dist_toModelSpace_add_of_eq_mass hG hu_ne hy hu_mass huy_ne with ⟨hd1, hd2⟩
  rw [hu_pt] at hd1 hd2
  have hy' : (splitMergeLeft x y hlt).2 ≠ 0 := huy_ne
  have hpt2 : (splitMergeLeft x y hlt).2.toModelSpace hy' = (u + y).toModelSpace huy_ne := rfl
  have hhalf : dist ((splitMergeLeft x y hlt).1.toModelSpace hx')
      ((splitMergeLeft x y hlt).2.toModelSpace hy') =
      dist (x.toModelSpace hx) (y.toModelSpace hy) / 2 := by rwa [hpt1, hpt2]
  refine ⟨hx', hy', fun h0 ↦ ?_, hhalf, fun z hz ↦ ?_⟩
  · have hv : ((splitMergeLeft x y hlt).1.toModelSpace hx').val +
        ((splitMergeLeft x y hlt).2.toModelSpace hy').val = 0 := by
      rw [MaterialVec.val_toModelSpace hx', MaterialVec.val_toModelSpace hy']; exact h0
    cases G
    · have hl := congrArg (fun v : Ambient 1 ↦ v (Fin.last 1)) hv
      simp only [PiLp.add_apply, ModelSpace.last_val_euclidean, PiLp.zero_apply] at hl
      norm_num at hl
    · have hle : dist ((splitMergeLeft x y hlt).1.toModelSpace hx')
          ((splitMergeLeft x y hlt).2.toModelSpace hy') ≤ Real.pi / 2 := by
        have hdle :=
          (ModelSpace.dist_spherical_mem_Icc (x.toModelSpace hx) (y.toModelSpace hy)).2
        rw [hhalf]; linarith
      have hcos : Real.cos (dist ((splitMergeLeft x y hlt).1.toModelSpace hx')
          ((splitMergeLeft x y hlt).2.toModelSpace hy')) = -1 := by
        rw [ModelSpace.cos_dist_spherical, eq_neg_of_add_eq_zero_right hv, map_neg,
          ModelSpace.ambientBilin_val_self_spherical]
      have hdn : 0 ≤ dist ((splitMergeLeft x y hlt).1.toModelSpace hx')
          ((splitMergeLeft x y hlt).2.toModelSpace hy') := dist_nonneg
      linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩]
    · exact False.elim (hG rfl)
  · change dist _ z + dist z _ = dist _ _ at hz ⊢
    rw [hpt1, hpt2, hd1] at hz
    have htri1 := dist_triangle (x.toModelSpace hx) z (y.toModelSpace hy)
    have htri2 := dist_triangle z ((u + y).toModelSpace huy_ne) (y.toModelSpace hy)
    rw [dist_comm ((u + y).toModelSpace huy_ne) (y.toModelSpace hy), hd2] at htri2; linarith

private lemma splitMergeSeq_dist_and_segment {G : GeometryKind} (hG : G ≠ .hyperbolic)
    {a b : MaterialVec G 1} (ha : a ≠ 0) (hb : b ≠ 0) (hpv : a.pointVec + b.pointVec ≠ 0) :
    ∀ (i : ℕ), (∀ j < i, (splitMergeSeq a b j).1.mass ≠ (splitMergeSeq a b j).2.mass) →
      ∃ (hai : (splitMergeSeq a b i).1 ≠ 0) (hbi : (splitMergeSeq a b i).2 ≠ 0),
        (splitMergeSeq a b i).1.pointVec + (splitMergeSeq a b i).2.pointVec ≠ 0 ∧
        dist ((splitMergeSeq a b i).1.toModelSpace hai)
          ((splitMergeSeq a b i).2.toModelSpace hbi) =
          dist (a.toModelSpace ha) (b.toModelSpace hb) / (2 : ℝ) ^ i ∧
        metricSegment ((splitMergeSeq a b i).1.toModelSpace hai)
          ((splitMergeSeq a b i).2.toModelSpace hbi) ⊆
          metricSegment (a.toModelSpace ha) (b.toModelSpace hb) := by
  intro i; induction i with
  | zero => exact fun _ ↦ ⟨ha, hb, hpv, by simp, Subset.rfl⟩
  | succ l ih =>
      intro hne
      obtain ⟨hal, hbl, hpvl, hdistl, hsubl⟩ := ih (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj))
      have hmne := hne l (Nat.lt_succ_self l)
      set x := (splitMergeSeq a b l).1; set y := (splitMergeSeq a b l).2
      rcases lt_or_gt_of_ne hmne.symm with hlt | hlt
      · obtain ⟨hx', hy', hpv', hhalf', hsub'⟩ := step_dist_and_segment_gt hG hal hbl hpvl hlt
        have hstep : splitMergeStep (splitMergeSeq a b l) = splitMergeLeft x y hlt := by
          dsimp [splitMergeStep]
          simp only [show (splitMergeSeq a b l).2.mass < (splitMergeSeq a b l).1.mass from hlt,
            ↓reduceDIte]
          rfl
        rw [splitMergeSeq_succ, hstep]
        exact ⟨hx', hy', hpv', by rw [hhalf', hdistl, pow_succ]; ring, hsub'.trans hsubl⟩
      · obtain ⟨hy', hx', hpv', hhalf', hsub'⟩ :=
          step_dist_and_segment_gt hG hbl hal (by rwa [add_comm]) hlt
        have hstep : splitMergeStep (splitMergeSeq a b l) =
            ((splitMergeLeft y x hlt).2, (splitMergeLeft y x hlt).1) := by
          dsimp [splitMergeStep]
          simp only [not_lt.mpr (show (splitMergeSeq a b l).1.mass ≤ (splitMergeSeq a b l).2.mass
              from hlt.le),
            ↓reduceDIte, show (splitMergeSeq a b l).1.mass < (splitMergeSeq a b l).2.mass from hlt]
          rfl
        rw [splitMergeSeq_succ, hstep]
        have hcomm : ∀ p q : ModelSpace G 1, metricSegment p q = metricSegment q p :=
          fun p q ↦ by
            ext z; change dist p z + dist z q = dist p q ↔ dist q z + dist z p = dist q p
            rw [dist_comm p z, dist_comm z q, dist_comm p q, add_comm]
        exact ⟨hx', hy', by rwa [add_comm],
          by rw [dist_comm, hhalf', dist_comm, hdistl, pow_succ]; ring,
          ((hcomm _ _).symm.subset.trans (hsub'.trans (hcomm _ _).subset)).trans hsubl⟩

/-- Any 1D mass center system on $\mathbb{E}^1$ or $\mathbb{S}^1$ that is additive on equal-mass
pairs is additive on all pairs, via the split-and-merge compactness argument. -/
theorem op_eq_add_of_eq_mass_oneDim {G : GeometryKind} (hG : G ≠ .hyperbolic)
    (F : MassCenterSystem G 1) (heq : ∀ u v : MaterialVec G 1, u.mass = v.mass → F.op u v = u + v)
    (a b : MaterialVec G 1) : F.op a b = a + b := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  by_cases hpv : a.pointVec + b.pointVec = 0
  · cases G
    · exfalso; have hl := congrArg (fun v : Ambient 1 ↦ v (Fin.last 1)) hpv
      rw [PiLp.add_apply, ← MaterialVec.val_toModelSpace ha, ← MaterialVec.val_toModelSpace hb,
        (a.toModelSpace ha).last_val_euclidean, (b.toModelSpace hb).last_val_euclidean,
        PiLp.zero_apply] at hl; norm_num at hl
    · exact F.op_eq_add_of_pointVec_eq_neg ha hb (eq_neg_of_add_eq_zero_right hpv)
    · exact False.elim (hG rfl)
  · have hop_inv : ∀ i : ℕ, F.op (splitMergeSeq a b i).1 (splitMergeSeq a b i).2 = F.op a b :=
      fun i ↦ by induction i with
        | zero => rfl
        | succ _ ih => rw [splitMergeSeq_succ, op_splitMergeStep_of_eq_mass F heq, ih]
    by_cases hstop : ∃ i : ℕ, (splitMergeSeq a b i).1.mass = (splitMergeSeq a b i).2.mass
    · rcases hstop with ⟨i, hi⟩; rw [← hop_inv i, heq _ _ hi, add_splitMergeSeq]
    · push Not at hstop
      have hK1 : IsCompact (materialParallelogram a b) := by
        refine isCompact_range ?_
        rw [(MaterialVec.isInducing_vec G 1).continuous_iff, show (MaterialVec.vec ∘
            fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦
              MaterialVec.scaleNonneg q.1.1 q.1.2.1 a +
                MaterialVec.scaleNonneg q.2.1 q.2.2.1 b) =
            fun q ↦ q.1.1 • a.vec + q.2.1 • b.vec from
          funext fun _ ↦ by simp [MaterialVec.vec_add, MaterialVec.vec_scaleNonneg]]
        exact ((continuous_subtype_val.comp continuous_fst).smul continuous_const).add
          ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
      obtain ⟨⟨a_lim, b_lim⟩, _, φ, hφ_mono, hφ_lim⟩ :=
        (hK1.prod hK1).tendsto_subseq fun i ↦ splitMergeSeq_mem_materialParallelogram a b i
      have ha_lim := (continuous_fst.tendsto _).comp hφ_lim
      have hb_lim := (continuous_snd.tendsto _).comp hφ_lim
      have hop_lim : F.op a b = F.op a_lim b_lim := tendsto_nhds_unique tendsto_const_nhds <| by
        simpa only [Function.comp_def, hop_inv] using (F.continuous_op.tendsto _).comp hφ_lim
      have hadd_lim : a + b = a_lim + b_lim := tendsto_nhds_unique tendsto_const_nhds <| by
        simpa only [Function.comp_def, add_splitMergeSeq] using ha_lim.add hb_lim
      rw [hop_lim, hadd_lim]
      by_cases ha0 : a_lim = 0; · subst ha0; simp
      by_cases hb0 : b_lim = 0; · subst hb0; simp
      have hstep := fun j : ℕ ↦
        splitMergeSeq_dist_and_segment hG ha hb hpv (φ j) (fun k _ ↦ hstop k)
      have hpv_lim : ∀ {seq : ℕ → MaterialVec G 1} {lim : MaterialVec G 1}
          (hlim : Tendsto seq atTop (𝓝 lim)) (h0 : lim ≠ 0) (hne : ∀ j, seq j ≠ 0),
          Tendsto (fun j ↦ (seq j).toModelSpace (hne j)) atTop (𝓝 (lim.toModelSpace h0)) :=
        fun {seq lim} hlim h0 hne ↦ by
          rw [ModelSpace.isInducing_val.tendsto_nhds_iff,
            show (ModelSpace.val ∘ fun j ↦ (seq j).toModelSpace (hne j)) =
              fun j ↦ (seq j).mass⁻¹ • (seq j).vec from funext fun j ↦
                (MaterialVec.val_toModelSpace (hne j)).trans
                  (MaterialVec.pointVec_of_ne_zero (hne j)),
            MaterialVec.val_toModelSpace h0, MaterialVec.pointVec_of_ne_zero h0]
          exact ((((MaterialVec.continuous_mass G 1).tendsto _).comp hlim).inv₀
            (MaterialVec.mass_pos_iff _ |>.mpr h0).ne').smul
            (((MaterialVec.continuous_vec G 1).tendsto _).comp hlim)
      have hdist_lim := (hpv_lim ha_lim ha0 (fun j ↦ (hstep j).choose)).dist
        (hpv_lim hb_lim hb0 (fun j ↦ (hstep j).choose_spec.choose))
      have hdist_zero : Tendsto
          (fun j ↦ dist ((splitMergeSeq a b (φ j)).1.toModelSpace (hstep j).choose)
            ((splitMergeSeq a b (φ j)).2.toModelSpace (hstep j).choose_spec.choose))
          atTop (𝓝 0) := by
        rw [show (fun j ↦ dist ((splitMergeSeq a b (φ j)).1.toModelSpace (hstep j).choose)
              ((splitMergeSeq a b (φ j)).2.toModelSpace (hstep j).choose_spec.choose)) =
            fun j ↦ dist (a.toModelSpace ha) (b.toModelSpace hb) * (2⁻¹ : ℝ) ^ φ j from
          funext fun j ↦ ((hstep j).choose_spec.choose_spec.2.1).trans
            (by rw [div_eq_mul_inv, inv_pow])]
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_const_nhds (x := dist (a.toModelSpace ha) (b.toModelSpace hb))).mul
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
              (by norm_num : (2⁻¹ : ℝ) < 1)).comp hφ_mono.tendsto_atTop)
      have hpt_eq : a_lim.toModelSpace ha0 = b_lim.toModelSpace hb0 :=
        dist_eq_zero.mp (tendsto_nhds_unique hdist_lim hdist_zero)
      set u₀ := MaterialVec.ofMassPoint 1 zero_le_one (a_lim.toModelSpace ha0)
      have ha_eq : a_lim = MaterialVec.scaleNonneg a_lim.mass a_lim.mass_nonneg u₀ :=
        MaterialVec.ext (by simp [u₀, a_lim.vec_eq_mass_smul_pointVec])
      have hb_eq : b_lim = MaterialVec.scaleNonneg b_lim.mass b_lim.mass_nonneg u₀ :=
        MaterialVec.ext (by simp [u₀, hpt_eq, b_lim.vec_eq_mass_smul_pointVec])
      conv_lhs => rw [ha_eq, hb_eq]
      rw [F.op_overlapping,
        ← MaterialVec.scaleNonneg_add a_lim.mass b_lim.mass a_lim.mass_nonneg b_lim.mass_nonneg u₀,
        ← ha_eq, ← hb_eq]

theorem MassCenterSystem.op_eq_add_spherical_one (F : MassCenterSystem .spherical 1)
    (a b : MaterialVec .spherical 1) : F.op a b = a + b :=
  op_eq_add_of_eq_mass_oneDim (by decide) F
    (fun _ _ h ↦ F.op_eq_add_spherical_one_of_eq_mass h) a b

theorem MassCenterSystem.eq_canonicalMassCenterSystem_spherical_one
    (F : MassCenterSystem .spherical 1) : F = canonicalMassCenterSystem .spherical 1 :=
  MassCenterSystem.ext_op fun a b ↦
    (F.op_eq_add_spherical_one a b).trans (canonicalMassCenterSystem_op a b).symm

/-- Uniqueness of the mass center system on $\mathbb{S}^1$. -/
theorem MassCenterSystem.eval_eq_sum_spherical_one (F : MassCenterSystem .spherical 1)
    {N : ℕ} (hN : 1 ≤ N) (a : Fin N → MaterialVec .spherical 1) :
    F.eval hN a = ∑ i, a i := by
  rw [F.eq_canonicalMassCenterSystem_spherical_one, canonicalMassCenterSystem_eval]

/-- Uniqueness instance for `MassCenterSystem .spherical 1`. -/
instance instUniqueMassCenterSystemSphericalOne : Unique (MassCenterSystem .spherical 1) where
  default := canonicalMassCenterSystem .spherical 1
  uniq F := F.eq_canonicalMassCenterSystem_spherical_one

end Papers.arxiv_2412_03080
