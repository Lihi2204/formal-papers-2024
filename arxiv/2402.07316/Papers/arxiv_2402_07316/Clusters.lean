module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.KernelTaylor

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Point-Vortex Clusters, Cluster Energy, and Energy Derivative Bounds

Formalization of Section 5 of `arXiv:2402.07316` (*Bounds on Growth and Impossibility of Collapse
for Point Vortex Systems*):

* **Cluster predicates & center of mass**: `IsClusterAt`, `IsIsolatedClusterAt`, `clusterCenter`,
  singleton/full-system clusters, monotonicity, and distance bounds (`norm_sub_clusterCenter_le`).
* **Cluster energy**: `replacedEnergy` ($\overline{E}_S$) and `clusterEnergy`
  ($\mathcal{E}_S = \mathcal{E} - \overline{E}_S$) with sum decompositions (`clusterEnergy_eq`,
  `clusterEnergy_fin_eq`).
* **Velocity decomposition & Lemma 9**: splitting into replaced-system
  velocities (`replacedVelOut`, `replacedVelCenter`) and Taylor adjustments (`velAdjOut`,
  `velAdjCenter`), energy-derivative cancellation (`replaced_vel_energy_cancel_eq_zero`), Taylor
  bounds (`norm_velAdjCenter_le`, `norm_velAdjOut_le`, `norm_velAdjOut_sub_le`), and the energy
  derivative bound (`clusterEnergy_deriv_bound`, `clusterEnergy_deriv_bound_of_noTranslation`).
* **Scale-separation sharpness**: 3-vortex witness with $a = b = 1$ verifying sharpness of
  Section 5's standing scale-separation assumption $C a \le b$ (L363) in Lemma 9
  (`not_clusterEnergy_deriv_bound_without_scale_separation`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Metric Real Set
open scoped InnerProductSpace Topology

/-! ### Cluster Predicates -/

section ClusterPredicates

/-- A subset `S : Finset ι` is an **`a`-cluster** at `x : ι → ℂ` if `S` is nonempty and
`‖x i - x j‖ ≤ a` for all `i, j ∈ S`. -/
def IsClusterAt {ι : Type*} (x : ι → ℂ) (S : Finset ι) (a : ℝ) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, ‖x i - x j‖ ≤ a

/-- Definitional equality for `IsClusterAt`. -/
theorem isClusterAt_def {ι : Type*} (x : ι → ℂ) (S : Finset ι) (a : ℝ) :
    IsClusterAt x S a = (S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, ‖x i - x j‖ ≤ a) := by rfl

/-- Characterization of `IsClusterAt`. -/
@[simp, grind =]
theorem isClusterAt_iff {ι : Type*} {x : ι → ℂ} {S : Finset ι} {a : ℝ} :
    IsClusterAt x S a ↔ S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, ‖x i - x j‖ ≤ a := by rfl

/-- Any singleton `{i}` is a `0`-cluster. -/
theorem isClusterAt_singleton {ι : Type*} (x : ι → ℂ) (i : ι) : IsClusterAt x {i} 0 := by
  refine ⟨Finset.singleton_nonempty i, fun j hj k hk ↦ ?_⟩
  rw [Finset.mem_singleton] at hj hk; subst hj hk; simp

namespace IsClusterAt

variable {ι : Type*} {x : ι → ℂ} {S : Finset ι} {a a' : ℝ}

/-- A cluster is nonempty. -/
theorem nonempty (h : IsClusterAt x S a) : S.Nonempty := h.1

/-- Pairwise distance bound inside a cluster. -/
theorem norm_sub_le (h : IsClusterAt x S a) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) : ‖x i - x j‖ ≤ a :=
  h.2 i hi j hj

/-- The cluster diameter parameter `a` is nonnegative. -/
theorem nonneg (h : IsClusterAt x S a) : 0 ≤ a := by
  obtain ⟨i, hi⟩ := h.nonempty; simpa using h.norm_sub_le hi hi

/-- Monotonicity of `IsClusterAt` in the diameter parameter `a`. -/
theorem mono (h : IsClusterAt x S a) (haa' : a ≤ a') : IsClusterAt x S a' :=
  ⟨h.1, fun i hi j hj ↦ (h.2 i hi j hj).trans haa'⟩

end IsClusterAt

/-- An `a`-cluster `S` at `x` is **`b`-isolated** if `b ≤ ‖x i - x j‖` for all `i ∈ S`, `j ∉ S`. -/
def IsIsolatedClusterAt {ι : Type*} (x : ι → ℂ) (S : Finset ι) (a b : ℝ) : Prop :=
  IsClusterAt x S a ∧ ∀ i ∈ S, ∀ j ∉ S, b ≤ ‖x i - x j‖

/-- Definitional equality for `IsIsolatedClusterAt`. -/
theorem isIsolatedClusterAt_def {ι : Type*} (x : ι → ℂ) (S : Finset ι) (a b : ℝ) :
    IsIsolatedClusterAt x S a b = (IsClusterAt x S a ∧ ∀ i ∈ S, ∀ j ∉ S, b ≤ ‖x i - x j‖) := by rfl

/-- Characterization of `IsIsolatedClusterAt`. -/
@[simp, grind =]
theorem isIsolatedClusterAt_iff {ι : Type*} {x : ι → ℂ} {S : Finset ι} {a b : ℝ} :
    IsIsolatedClusterAt x S a b ↔ IsClusterAt x S a ∧ ∀ i ∈ S, ∀ j ∉ S, b ≤ ‖x i - x j‖ := by rfl

/-- On a finite index type, `Finset.univ` is a `b`-isolated `a`-cluster whenever it is an
`a`-cluster. -/
theorem isIsolatedClusterAt_univ {ι : Type*} [Fintype ι] {x : ι → ℂ} {a : ℝ}
    (h : IsClusterAt x Finset.univ a) (b : ℝ) : IsIsolatedClusterAt x Finset.univ a b :=
  ⟨h, fun _ _ j hj ↦ (hj (Finset.mem_univ j)).elim⟩

namespace IsIsolatedClusterAt

variable {ι : Type*} {x : ι → ℂ} {S : Finset ι} {a a' b b' : ℝ}

/-- Underlying `IsClusterAt` property. -/
theorem isClusterAt (h : IsIsolatedClusterAt x S a b) : IsClusterAt x S a := h.1

/-- Nonemptiness of an isolated cluster. -/
theorem nonempty (h : IsIsolatedClusterAt x S a b) : S.Nonempty := h.1.nonempty

/-- Inner diameter bound of an isolated cluster. -/
theorem norm_sub_le (h : IsIsolatedClusterAt x S a b) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    ‖x i - x j‖ ≤ a := h.1.norm_sub_le hi hj

/-- Outer separation bound of an isolated cluster. -/
theorem norm_sub_ge (h : IsIsolatedClusterAt x S a b) {i j : ι} (hi : i ∈ S) (hj : j ∉ S) :
    b ≤ ‖x i - x j‖ := h.2 i hi j hj

/-- Monotonicity of `IsIsolatedClusterAt`: enlarging `a` and shrinking `b` preserves isolation. -/
theorem mono (h : IsIsolatedClusterAt x S a b) (haa' : a ≤ a') (hb'b : b' ≤ b) :
    IsIsolatedClusterAt x S a' b' :=
  ⟨h.1.mono haa', fun i hi j hj ↦ hb'b.trans (h.2 i hi j hj)⟩

/-- For `0 < b`, vertices inside `S` are distinct from vertices outside `S`. -/
theorem ne_of_mem_of_notMem (h : IsIsolatedClusterAt x S a b) (hb : 0 < b)
    {i j : ι} (hi : i ∈ S) (hj : j ∉ S) : x i ≠ x j :=
  sub_ne_zero.mp (norm_pos_iff.mp (hb.trans_le (h.norm_sub_ge hi hj)))

end IsIsolatedClusterAt

end ClusterPredicates

/-! ### Cluster Center of Mass -/

section ClusterCenter

/-- Mass-weighted center of mass $x_S = m_S^{-1} \sum_{i \in S} m_i x_i$ of a subset `S`
(totalized to `0` when `subsetMass m S = 0`). -/
def clusterCenter {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) : ℂ :=
  (subsetMass m S)⁻¹ • ∑ i ∈ S, m i • x i

/-- Definitional equality for `clusterCenter`. -/
theorem clusterCenter_def {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    clusterCenter m x S = (subsetMass m S)⁻¹ • ∑ i ∈ S, m i • x i := by rfl

/-- Evaluation formula for `clusterCenter`. -/
@[simp, grind =]
theorem clusterCenter_apply {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    clusterCenter m x S = (subsetMass m S)⁻¹ • ∑ i ∈ S, m i • x i := by rfl

/-- First-moment cancellation $\sum_{i \in S} m_i (x_i - x_S) = 0$ whenever `subsetMass m S ≠ 0`. -/
theorem sum_sub_clusterCenter_eq_zero {ι : Type*} {m : ι → ℝ} {S : Finset ι}
    (hmS : subsetMass m S ≠ 0) (x : ι → ℂ) :
    ∑ i ∈ S, m i • (x i - clusterCenter m x S) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, clusterCenter_apply]
  rw [← subsetMass_apply, smul_smul, mul_inv_cancel₀ hmS, one_smul, sub_self]

/-- Dual first-moment cancellation $\sum_{i \in S} m_i (x_S - x_i) = 0$ whenever
`subsetMass m S ≠ 0`. -/
theorem sum_clusterCenter_sub_eq_zero {ι : Type*} {m : ι → ℝ} {S : Finset ι}
    (hmS : subsetMass m S ≠ 0) (x : ι → ℂ) :
    ∑ i ∈ S, m i • (clusterCenter m x S - x i) = 0 := by
  have h : (∑ i ∈ S, m i • (clusterCenter m x S - x i)) =
      -(∑ i ∈ S, m i • (x i - clusterCenter m x S)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_neg, neg_sub]
  rw [h, sum_sub_clusterCenter_eq_zero hmS, neg_zero]

/-- Distance from `i ∈ S` in an `a`-cluster to `clusterCenter m x S` is at most
$(\sum_{j \in S} |m_j| / |m_S|) a$. -/
theorem norm_sub_clusterCenter_le {ι : Type*} {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι} {a : ℝ}
    (hS : IsClusterAt x S a) (hmS : subsetMass m S ≠ 0) {i : ι} (hi : i ∈ S) :
    ‖x i - clusterCenter m x S‖ ≤ ((∑ j ∈ S, |m j|) / |subsetMass m S|) * a := by
  have hdiff : x i - clusterCenter m x S = (subsetMass m S)⁻¹ • ∑ j ∈ S, m j • (x i - x j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, clusterCenter_apply]
    rw [← subsetMass_apply, smul_smul, inv_mul_cancel₀ hmS, one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
  calc ‖∑ j ∈ S, m j • (x i - x j)‖ ≤ ∑ j ∈ S, ‖m j • (x i - x j)‖ := norm_sum_le _ _
    _ = ∑ j ∈ S, |m j| * ‖x i - x j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ S, |m j| * a :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hS.norm_sub_le hi hj) (abs_nonneg _)
    _ = (∑ j ∈ S, |m j|) * a := by rw [← Finset.sum_mul]

/-- Symmetric bound `‖clusterCenter m x S - x i‖ ≤ ((∑ j ∈ S, |m j|) / |subsetMass m S|) * a`. -/
theorem norm_clusterCenter_sub_le {ι : Type*} {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι} {a : ℝ}
    (hS : IsClusterAt x S a) (hmS : subsetMass m S ≠ 0) {i : ι} (hi : i ∈ S) :
    ‖clusterCenter m x S - x i‖ ≤ ((∑ j ∈ S, |m j|) / |subsetMass m S|) * a := by
  rw [norm_sub_rev]; exact norm_sub_clusterCenter_le hS hmS hi

/-- Under scale separation $2 (\sum_{j \in S} |m_j| / |m_S|) a \le b$, the center of mass of a
`b`-isolated `a`-cluster lies at distance at least `b / 2` from every outer vortex `j ∉ S`. -/
theorem half_le_norm_clusterCenter_sub {ι : Type*} {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι}
    {a b : ℝ} (hS : IsIsolatedClusterAt x S a b) (hmS : subsetMass m S ≠ 0)
    (hsep : 2 * ((∑ j ∈ S, |m j|) / |subsetMass m S|) * a ≤ b) {j : ι} (hj : j ∉ S) :
    b / 2 ≤ ‖clusterCenter m x S - x j‖ := by
  obtain ⟨i, hi⟩ := hS.nonempty
  have h1 : b ≤ ‖x i - x j‖ := hS.norm_sub_ge hi hj
  have h2 : ‖x i - clusterCenter m x S‖ ≤ b / 2 := by
    have hle := norm_sub_clusterCenter_le hS.isClusterAt hmS hi; linarith
  have htri : ‖x i - x j‖ ≤ ‖x i - clusterCenter m x S‖ + ‖clusterCenter m x S - x j‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (x i - clusterCenter m x S) (clusterCenter m x S - x j)
  linarith

/-- Symmetric separation `b / 2 ≤ ‖x j - clusterCenter m x S‖` for `j ∉ S`. -/
theorem half_le_norm_sub_clusterCenter {ι : Type*} {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι}
    {a b : ℝ} (hS : IsIsolatedClusterAt x S a b) (hmS : subsetMass m S ≠ 0)
    (hsep : 2 * ((∑ j ∈ S, |m j|) / |subsetMass m S|) * a ≤ b) {j : ι} (hj : j ∉ S) :
    b / 2 ≤ ‖x j - clusterCenter m x S‖ := by
  rw [norm_sub_rev]; exact half_le_norm_clusterCenter_sub hS hmS hsep hj

end ClusterCenter

/-! ### Replaced Energy and Cluster Energy -/

section ClusterEnergy

/-- Energy $\overline{E}_S$ of the reduced vortex system obtained by replacing the cluster `S`
with a single point vortex of mass $m_S = \sum_{i \in S} m_i$ at $x_S = \mathrm{clusterCenter}(S)$.
-/
def replacedEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S,
      m i * m j * Real.log ‖x i - x j‖ +
    ∑ i ∈ Finset.univ \ S, m i * subsetMass m S * Real.log ‖clusterCenter m x S - x i‖

/-- Definitional equality for `replacedEnergy`. -/
theorem replacedEnergy_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    replacedEnergy m x S =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S,
          m i * m j * Real.log ‖x i - x j‖ +
        ∑ i ∈ Finset.univ \ S, m i * subsetMass m S * Real.log ‖clusterCenter m x S - x i‖ := by
  rfl

/-- Evaluation formula for `replacedEnergy`. -/
@[simp, grind =]
theorem replacedEnergy_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    replacedEnergy m x S =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S,
          m i * m j * Real.log ‖x i - x j‖ +
        ∑ i ∈ Finset.univ \ S, m i * subsetMass m S * Real.log ‖clusterCenter m x S - x i‖ := by
  rfl

/-- Private helper rewriting `(1 / 2) * ∑ i ∈ T, ∑ j ∈ T, m i * m j * Real.log ‖x i - x j‖`
as an ordered upper-triangular sum over `T : Finset (Fin n)`. -/
private lemma half_sum_subset_eq_ordered {n : ℕ} (m : Fin n → ℝ) (x : Fin n → ℂ)
    (T : Finset (Fin n)) :
    (1 / 2 : ℝ) * ∑ i ∈ T, ∑ j ∈ T, m i * m j * Real.log ‖x i - x j‖ =
      ∑ i ∈ T, ∑ j ∈ T, if i < j then m i * m j * Real.log ‖x i - x j‖ else 0 := by
  let f : Fin n → Fin n → ℝ := fun i j ↦
    if i ∈ T ∧ j ∈ T then m i * m j * Real.log ‖x i - x j‖ else 0
  have h1 : (∑ i ∈ T, ∑ j ∈ T, m i * m j * Real.log ‖x i - x j‖) =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi ↦ by simp [f, hi])]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj ↦ by simp [f, hj])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [f, hi, hj]
  have h2 : (∑ i ∈ T, ∑ j ∈ T, if i < j then m i * m j * Real.log ‖x i - x j‖ else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi ↦ by simp [f, hi])]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj ↦ by simp [f, hj])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    split_ifs <;> simp [f, hi, hj]
  rw [h1, h2]
  exact half_sum_offdiag_eq_ordered f
    (fun i j ↦ by simp only [f, and_comm]; split_ifs <;> simp [mul_comm, norm_sub_rev])
    (fun i ↦ by simp [f])

/-- Ordered upper-triangular formula for `replacedEnergy` on `Fin n`, matching L382 of
`pointvorticesedited.tex`. -/
theorem replacedEnergy_fin_eq {n : ℕ} (m : Fin n → ℝ) (x : Fin n → ℂ) (S : Finset (Fin n)) :
    replacedEnergy m x S =
      (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S,
        if i < j then m i * m j * Real.log ‖x i - x j‖ else 0) +
      ∑ i ∈ Finset.univ \ S, m i * subsetMass m S * Real.log ‖clusterCenter m x S - x i‖ := by
  rw [replacedEnergy_def, half_sum_subset_eq_ordered]

/-- Cluster energy $\mathcal{E}_S = \mathcal{E} - \overline{E}_S$ (equation `\eqref{eq:mathcalES}`).
-/
def clusterEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) : ℝ :=
  vortexEnergy m x - replacedEnergy m x S

/-- Definitional equality for `clusterEnergy`. -/
theorem clusterEnergy_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    clusterEnergy m x S = vortexEnergy m x - replacedEnergy m x S := by rfl

/-- Evaluation formula for `clusterEnergy`. -/
@[simp, grind =]
theorem clusterEnergy_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    clusterEnergy m x S = vortexEnergy m x - replacedEnergy m x S := by rfl

/-- Explicit expansion of `clusterEnergy m x S` matching `\eqref{eq:mathcalES}` (L386). -/
theorem clusterEnergy_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    clusterEnergy m x S =
      (∑ j ∈ S, ∑ i ∈ Finset.univ \ S,
        m i * m j * (Real.log ‖x i - x j‖ - Real.log ‖clusterCenter m x S - x i‖)) +
      (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, m i * m j * Real.log ‖x i - x j‖ := by
  let g : ι → ι → ℝ := fun i j ↦ m i * m j * Real.log ‖x i - x j‖
  have hsplit_inner : ∀ i : ι, (∑ j : ι, g i j) = (∑ j ∈ S, g i j) + ∑ j ∈ Finset.univ \ S, g i j :=
    fun i ↦ (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  have hsplit_all : (∑ i : ι, ∑ j : ι, g i j) =
      (∑ i ∈ S, ∑ j ∈ S, g i j) +
      (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, g i j) +
      (∑ i ∈ Finset.univ \ S, ∑ j ∈ S, g i j) +
      (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S, g i j) := by
    calc (∑ i : ι, ∑ j : ι, g i j)
        = (∑ i ∈ S, ∑ j : ι, g i j) + ∑ i ∈ Finset.univ \ S, ∑ j : ι, g i j :=
          (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
      _ = ((∑ i ∈ S, ∑ j ∈ S, g i j) + ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, g i j) +
          ((∑ i ∈ Finset.univ \ S, ∑ j ∈ S, g i j) +
            ∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S, g i j) := by
          simp_rw [hsplit_inner, Finset.sum_add_distrib]
      _ = _ := by ring
  have hcross_symm : (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, g i j) =
      ∑ j ∈ S, ∑ i ∈ Finset.univ \ S, g i j := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [g, mul_comm (m i) (m j), norm_sub_rev]
  have hrep_term : (∑ i ∈ Finset.univ \ S,
      m i * subsetMass m S * Real.log ‖clusterCenter m x S - x i‖) =
      ∑ j ∈ S, ∑ i ∈ Finset.univ \ S, m i * m j * Real.log ‖clusterCenter m x S - x i‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [subsetMass_apply, Finset.mul_sum, Finset.sum_mul]
  rw [clusterEnergy_def, vortexEnergy_def, replacedEnergy_def]
  change (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, g i j) -
    ((1 / 2 : ℝ) * (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S, g i j) +
      ∑ i ∈ Finset.univ \ S, m i * subsetMass m S * Real.log ‖clusterCenter m x S - x i‖) = _
  rw [hsplit_all, hcross_symm, Finset.sum_comm (s := Finset.univ \ S) (t := S), hrep_term]
  have hlin : (1 / 2 : ℝ) * ((∑ i ∈ S, ∑ j ∈ S, g i j) +
      (∑ j ∈ S, ∑ i ∈ Finset.univ \ S, g i j) +
      (∑ j ∈ S, ∑ i ∈ Finset.univ \ S, g i j) +
      (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S, g i j)) -
      ((1 / 2 : ℝ) * (∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S, g i j) +
        ∑ j ∈ S, ∑ i ∈ Finset.univ \ S, m i * m j * Real.log ‖clusterCenter m x S - x i‖) =
      ((∑ j ∈ S, ∑ i ∈ Finset.univ \ S, g i j) -
        ∑ j ∈ S, ∑ i ∈ Finset.univ \ S, m i * m j * Real.log ‖clusterCenter m x S - x i‖) +
      (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, g i j := by ring
  rw [hlin, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, mul_sub]

/-- Ordered upper-triangular formula for `clusterEnergy` on `Fin n`, matching `\eqref{eq:mathcalES}`
(L386). -/
theorem clusterEnergy_fin_eq {n : ℕ} (m : Fin n → ℝ) (x : Fin n → ℂ) (S : Finset (Fin n)) :
    clusterEnergy m x S =
      (∑ j ∈ S, ∑ i ∈ Finset.univ \ S,
        m i * m j * (Real.log ‖x i - x j‖ - Real.log ‖clusterCenter m x S - x i‖)) +
      ∑ i ∈ S, ∑ j ∈ S, if i < j then m i * m j * Real.log ‖x i - x j‖ else 0 := by
  rw [clusterEnergy_eq, half_sum_subset_eq_ordered]

end ClusterEnergy

/-! ### Replaced Velocities, Velocity Adjustments, and Cancellation -/

section ReplacedVelocities

/-- Effective velocity `v_i` of an outer vortex `i ∉ S` in the reduced system where `S` is replaced
by a single vortex of mass `subsetMass m S` at `clusterCenter m x S` (L399). -/
def replacedVelOut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (i : ι) : ℂ :=
  subsetMass m S • vortexKernel (x i - clusterCenter m x S) +
    ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j)

/-- Definitional equality for `replacedVelOut`. -/
theorem replacedVelOut_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (i : ι) :
    replacedVelOut m x S i =
      subsetMass m S • vortexKernel (x i - clusterCenter m x S) +
        ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j) := by rfl

/-- Evaluation formula for `replacedVelOut`. -/
@[simp, grind =]
theorem replacedVelOut_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (i : ι) :
    replacedVelOut m x S i =
      subsetMass m S • vortexKernel (x i - clusterCenter m x S) +
        ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j) := by rfl

/-- Effective velocity `v_S` of the replaced cluster vortex at `clusterCenter m x S` induced by
all outer vortices `j ∉ S` (L400). -/
def replacedVelCenter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) : ℂ :=
  ∑ j ∈ Finset.univ \ S, m j • vortexKernel (clusterCenter m x S - x j)

/-- Definitional equality for `replacedVelCenter`. -/
theorem replacedVelCenter_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    replacedVelCenter m x S =
      ∑ j ∈ Finset.univ \ S, m j • vortexKernel (clusterCenter m x S - x j) := by rfl

/-- Evaluation formula for `replacedVelCenter`. -/
@[simp, grind =]
theorem replacedVelCenter_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    replacedVelCenter m x S =
      ∑ j ∈ Finset.univ \ S, m j • vortexKernel (clusterCenter m x S - x j) := by rfl

/-- Velocity adjustment `u_i = V_m(x)_i - v_i` for an outer vortex `i ∉ S` (L404, L425). -/
def velAdjOut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (i : ι) : ℂ :=
  vortexVelocity m x i - replacedVelOut m x S i

/-- Definitional equality for `velAdjOut`. -/
theorem velAdjOut_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (i : ι) :
    velAdjOut m x S i = vortexVelocity m x i - replacedVelOut m x S i := by rfl

/-- Evaluation formula for `velAdjOut`. -/
@[simp, grind =]
theorem velAdjOut_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (i : ι) :
    velAdjOut m x S i = vortexVelocity m x i - replacedVelOut m x S i := by rfl

/-- Velocity adjustment `u_S = (m_S⁻¹ ∑_{j ∈ S} m_j V_m(x)_j) - v_S` of the cluster center of mass
(L405, L417). -/
def velAdjCenter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) : ℂ :=
  ((subsetMass m S)⁻¹ • ∑ j ∈ S, m j • vortexVelocity m x j) - replacedVelCenter m x S

/-- Definitional equality for `velAdjCenter`. -/
theorem velAdjCenter_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    velAdjCenter m x S =
      ((subsetMass m S)⁻¹ • ∑ j ∈ S, m j • vortexVelocity m x j) - replacedVelCenter m x S := by
  rfl

/-- Evaluation formula for `velAdjCenter`. -/
@[simp, grind =]
theorem velAdjCenter_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    velAdjCenter m x S =
      ((subsetMass m S)⁻¹ • ∑ j ∈ S, m j • vortexVelocity m x j) - replacedVelCenter m x S := by
  rfl

/-- Exact expansion $u_i = \sum_{j \in S} m_j (K(x_i - x_j) - K(x_i - x_S))$ matching L425. -/
theorem velAdjOut_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (i : ι) :
    velAdjOut m x S i =
      ∑ j ∈ S, m j • (vortexKernel (x i - x j) - vortexKernel (x i - clusterCenter m x S)) := by
  rw [velAdjOut_def, vortexVelocity_def, replacedVelOut_def]
  have hsplit : (∑ k : ι, m k • vortexKernel (x i - x k)) =
      (∑ j ∈ S, m j • vortexKernel (x i - x j)) +
        ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j) :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  rw [hsplit, add_sub_add_right_eq_sub, subsetMass_apply, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_sub]

/-- Exact expansion $u_S = \sum_{j \in S} \sum_{i \notin S} m_i \frac{m_j}{m_S}
(K(x_j - x_i) - K(x_S - x_i))$ matching L417 when `subsetMass m S ≠ 0`. -/
theorem velAdjCenter_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {S : Finset ι} (hmS : subsetMass m S ≠ 0) (x : ι → ℂ) :
    velAdjCenter m x S =
      ∑ j ∈ S, ∑ i ∈ Finset.univ \ S,
        (m i * (m j / subsetMass m S)) •
          (vortexKernel (x j - x i) - vortexKernel (clusterCenter m x S - x i)) := by
  rw [velAdjCenter_def, replacedVelCenter_def]
  have hsplit_vel : (∑ j ∈ S, m j • vortexVelocity m x j) =
      (∑ j ∈ S, ∑ k ∈ S, m j • (m k • vortexKernel (x j - x k))) +
        ∑ j ∈ S, ∑ i ∈ Finset.univ \ S, m j • (m i • vortexKernel (x j - x i)) := by
    simp_rw [vortexVelocity_apply, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦
      (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  have hinner_zero : (∑ j ∈ S, ∑ k ∈ S, m j • (m k • vortexKernel (x j - x k))) = 0 := by
    have hskew : (∑ j ∈ S, ∑ k ∈ S, m j • (m k • vortexKernel (x j - x k))) =
        -(∑ j ∈ S, ∑ k ∈ S, m j • (m k • vortexKernel (x j - x k))) := by
      nth_rw 1 [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [vortexKernel_sub_comm (x j) (x k), smul_neg, smul_neg, smul_smul, smul_smul,
          mul_comm (m k) (m j)]
    have h2 : (2 : ℝ) • (∑ j ∈ S, ∑ k ∈ S, m j • (m k • vortexKernel (x j - x k))) = 0 := by
      rw [two_smul]; nth_rw 2 [hskew]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hsplit_vel, hinner_zero, zero_add, Finset.smul_sum]
  have hrep : (∑ i ∈ Finset.univ \ S, m i • vortexKernel (clusterCenter m x S - x i)) =
      ∑ j ∈ S, ∑ i ∈ Finset.univ \ S,
        (m i * (m j / subsetMass m S)) • vortexKernel (clusterCenter m x S - x i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_coeff : (∑ j ∈ S, m i * (m j / subsetMass m S)) = m i := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_div, ← subsetMass_apply, div_self hmS, mul_one]
    rw [← Finset.sum_smul, hsum_coeff]
  rw [hrep, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, smul_sub]; congr 1; field_simp

/-- Skew-symmetry of multiplication by `Complex.I` in the real inner product:
$\langle z, i w \rangle_{\mathbb{R}} = -\langle w, i z \rangle_{\mathbb{R}}$. -/
private lemma inner_mul_I_skew (z w : ℂ) : ⟪z, Complex.I * w⟫_ℝ = -⟪w, Complex.I * z⟫_ℝ := by
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Identity $\langle z, w \rangle_{\mathbb{R}} / \|z\|^2 = \langle K(z), i w \rangle_{\mathbb{R}}$
for all $z, w \in \mathbb{C}$ (including $z = 0$, where both sides vanish). -/
private lemma inner_div_normSq_eq_inner_vortexKernel {z w : ℂ} :
    ⟪z, w⟫_ℝ / ‖z‖ ^ 2 = ⟪vortexKernel z, Complex.I * w⟫_ℝ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : -Complex.I * vortexKernel z = ((‖z‖ ^ 2)⁻¹ : ℝ) • z := by
      rw [vortexKernel_def, neg_mul, mul_smul_comm, TauCeti.PDE.I_mul_planarBiotSavartKernel z,
        smul_smul]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hzn : ‖z‖ ^ 2 ≠ 0 := by positivity
      field_simp; rw [neg_smul]; exact neg_neg ((1 / ‖z‖ ^ 2) • z)
    have h2 : ⟪-Complex.I * vortexKernel z, w⟫_ℝ = ⟪vortexKernel z, Complex.I * w⟫_ℝ := by
      simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    rw [← h2, h1, real_inner_smul_left, div_eq_inv_mul]

/-- Exact cancellation of the replaced-system velocity terms `(v_i, v_S)` in the energy derivative
(matching L410–414, analogous to `TauCeti.PDE.sum_mul_inner_kirchhoffVelocity_eq_zero`). -/
theorem replaced_vel_energy_cancel_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    ((1 / 2 : ℝ) * ∑ i ∈ Finset.univ \ S, ∑ j ∈ Finset.univ \ S,
        m i * m j *
          (⟪x i - x j, replacedVelOut m x S i - replacedVelOut m x S j⟫_ℝ / ‖x i - x j‖ ^ 2)) +
      ∑ i ∈ Finset.univ \ S,
        m i * subsetMass m S *
          (⟪x i - clusterCenter m x S, replacedVelOut m x S i - replacedVelCenter m x S⟫_ℝ /
            ‖x i - clusterCenter m x S‖ ^ 2) = 0 := by
  let xS := clusterCenter m x S
  let mS := subsetMass m S
  let v := replacedVelOut m x S
  let vS := replacedVelCenter m x S
  let Out := Finset.univ \ S
  have h1 : (1 / 2 : ℝ) * ∑ i ∈ Out, ∑ j ∈ Out,
      m i * m j * (⟪x i - x j, v i - v j⟫_ℝ / ‖x i - x j‖ ^ 2) =
      -∑ i ∈ Out, m i * ⟪v i, Complex.I * (∑ j ∈ Out, m j • vortexKernel (x i - x j))⟫_ℝ := by
    simp_rw [inner_div_normSq_eq_inner_vortexKernel, mul_sub, inner_sub_right, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    have hswap : (∑ i ∈ Out, ∑ j ∈ Out, m i * m j * ⟪vortexKernel (x i - x j), Complex.I * v j⟫_ℝ) =
        -(∑ i ∈ Out, ∑ j ∈ Out, m i * m j * ⟪vortexKernel (x i - x j), Complex.I * v i⟫_ℝ) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [vortexKernel_sub_comm (x j) (x i), inner_neg_left]; ring
    have hdiag : (1 / 2 : ℝ) *
        ((∑ i ∈ Out, ∑ j ∈ Out, m i * m j * ⟪vortexKernel (x i - x j), Complex.I * v i⟫_ℝ) -
          ∑ i ∈ Out, ∑ j ∈ Out, m i * m j * ⟪vortexKernel (x i - x j), Complex.I * v j⟫_ℝ) =
        ∑ i ∈ Out, ∑ j ∈ Out, m i * m j * ⟪vortexKernel (x i - x j), Complex.I * v i⟫_ℝ := by
      rw [hswap]; ring
    rw [hdiag, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_neg]
    rw [Finset.mul_sum, inner_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_mul_I_skew, mul_smul_comm, real_inner_smul_right]; ring
  have h2 : (∑ i ∈ Out, m i * mS * (⟪x i - xS, v i - vS⟫_ℝ / ‖x i - xS‖ ^ 2)) =
      -(∑ i ∈ Out, m i * ⟪v i, Complex.I * (mS • vortexKernel (x i - xS))⟫_ℝ) +
        mS * ⟪vS, Complex.I * vS⟫_ℝ := by
    simp_rw [inner_div_normSq_eq_inner_vortexKernel, mul_sub, inner_sub_right, mul_sub]
    rw [Finset.sum_sub_distrib, sub_eq_add_neg]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_mul_I_skew, mul_smul_comm, real_inner_smul_right]; ring
    · have hrew : -(∑ i ∈ Out, m i * mS * ⟪vortexKernel (x i - xS), Complex.I * vS⟫_ℝ) =
          ∑ i ∈ Out, mS * ⟪m i • vortexKernel (xS - x i), Complex.I * vS⟫_ℝ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [vortexKernel_sub_comm (x i) xS, inner_neg_left, real_inner_smul_left]; ring
      rw [hrew, ← Finset.mul_sum, ← sum_inner, ← replacedVelCenter_def]
  rw [h1, h2, ← add_assoc, ← neg_add, ← Finset.sum_add_distrib]
  have hvi : ∀ i ∈ Out,
      m i * ⟪v i, Complex.I * (∑ j ∈ Out, m j • vortexKernel (x i - x j))⟫_ℝ +
        m i * ⟪v i, Complex.I * (mS • vortexKernel (x i - xS))⟫_ℝ =
      m i * ⟪v i, Complex.I * v i⟫_ℝ := fun i _ ↦ by
    rw [← mul_add, ← inner_add_right, ← mul_add, add_comm, ← replacedVelOut_def]
  have hz1 : ∀ i ∈ Out, m i * ⟪v i, Complex.I * v i⟫_ℝ = 0 := fun i _ ↦
    mul_eq_zero_of_right (m i) (real_inner_I_smul_self ℂ (v i))
  have hz2 : mS * ⟪vS, Complex.I * vS⟫_ℝ = 0 :=
    mul_eq_zero_of_right mS (real_inner_I_smul_self ℂ vS)
  rw [Finset.sum_congr rfl hvi, Finset.sum_eq_zero hz1, neg_zero, hz2, add_zero]

end ReplacedVelocities

/-! ### Taylor Bounds on Velocity Adjustments and Lemma 9 (`lem:Ederiv`) -/

section EnergyDerivativeBound

/-- First-order Taylor remainder bound for `velAdjCenter` (matching `\eqref{uSbound}`, L421):
$\|u_S\| \le \frac{8 M_1^3 M_2}{|m_S|^3} \frac{a^2}{b^3}$ where $M_1 = \sum_{j \in S} |m_j|$ and
$M_2 = \sum_{i \notin S} |m_i|$. -/
theorem norm_velAdjCenter_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι} {a b : ℝ}
    (hS : IsIsolatedClusterAt x S a b) (hb : 0 < b) (hmS : subsetMass m S ≠ 0)
    (hsep : 2 * ((∑ j ∈ S, |m j|) / |subsetMass m S|) * a ≤ b) :
    ‖velAdjCenter m x S‖ ≤
      (8 * (∑ j ∈ S, |m j|) ^ 3 * (∑ i ∈ Finset.univ \ S, |m i|) / |subsetMass m S| ^ 3) *
        (a ^ 2 / b ^ 3) := by
  let xS := clusterCenter m x S
  let mS := subsetMass m S
  let M₁ := ∑ j ∈ S, |m j|
  let M₂ := ∑ i ∈ Finset.univ \ S, |m i|
  let r := (M₁ / |mS|) * a
  have hmS_abs_pos : 0 < |mS| := abs_pos.mpr hmS
  have hxS_dist : ∀ i ∈ Finset.univ \ S, b / 2 ≤ ‖xS - x i‖ := fun i hi ↦
    half_le_norm_clusterCenter_sub hS hmS hsep (Finset.mem_sdiff.mp hi).2
  have hxS_ne : ∀ i ∈ Finset.univ \ S, xS - x i ≠ 0 := fun i hi ↦
    norm_pos_iff.mp ((half_pos hb).trans_le (hxS_dist i hi))
  have hxj_ne : ∀ j ∈ S, ∀ i ∈ Finset.univ \ S, x j - x i ≠ 0 := fun j hj i hi ↦
    sub_ne_zero.mpr (hS.ne_of_mem_of_notMem hb hj (Finset.mem_sdiff.mp hi).2)
  have hlin_zero : ∀ i ∈ Finset.univ \ S,
      (∑ j ∈ S, (m i * (m j / mS)) • fderiv ℝ vortexKernel (xS - x i) (x j - xS)) = 0 := by
    intro i _
    have hcoeff : ∀ j ∈ S, (m i * (m j / mS)) • fderiv ℝ vortexKernel (xS - x i) (x j - xS) =
        (m i / mS) • fderiv ℝ vortexKernel (xS - x i) (m j • (x j - xS)) := fun j _ ↦ by
      rw [map_smul, smul_smul]; congr 1; ring
    rw [Finset.sum_congr rfl hcoeff, ← Finset.smul_sum,
      ← map_sum (fderiv ℝ vortexKernel (xS - x i)), sum_sub_clusterCenter_eq_zero hmS x,
      map_zero, smul_zero]
  rw [velAdjCenter_eq_sum hmS x]
  have hrewrite : (∑ j ∈ S, ∑ i ∈ Finset.univ \ S,
      (m i * (m j / mS)) • (vortexKernel (x j - x i) - vortexKernel (xS - x i))) =
      ∑ i ∈ Finset.univ \ S, ∑ j ∈ S, (m i * (m j / mS)) •
        (vortexKernel ((xS - x i) + (x j - xS)) - vortexKernel (xS - x i) -
          fderiv ℝ vortexKernel (xS - x i) (x j - xS)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsub : (∑ j ∈ S, (m i * (m j / mS)) •
        (vortexKernel ((xS - x i) + (x j - xS)) - vortexKernel (xS - x i) -
          fderiv ℝ vortexKernel (xS - x i) (x j - xS))) =
        (∑ j ∈ S, (m i * (m j / mS)) •
          (vortexKernel ((xS - x i) + (x j - xS)) - vortexKernel (xS - x i))) -
        ∑ j ∈ S, (m i * (m j / mS)) • fderiv ℝ vortexKernel (xS - x i) (x j - xS) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ smul_sub _ _ _
    rw [hsub, hlin_zero i hi, sub_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ring
  rw [hrewrite]
  have hterm : ∀ i ∈ Finset.univ \ S, ∀ j ∈ S,
      ‖(m i * (m j / mS)) •
        (vortexKernel ((xS - x i) + (x j - xS)) - vortexKernel (xS - x i) -
          fderiv ℝ vortexKernel (xS - x i) (x j - xS))‖ ≤
      |m i| * (|m j| / |mS|) * (8 * r ^ 2 / b ^ 3) := by
    intro i hi j hj
    have heq_add : (xS - x i) + (x j - xS) = x j - x i := by ring
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
      norm_vortexKernel_taylor_sub (hxS_ne i hi) (heq_add ▸ hxj_ne j hj i hi), heq_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnum : ‖x j - xS‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_clusterCenter_le hS.isClusterAt hmS hj) 2
    have hden : b ^ 3 / 8 ≤ ‖xS - x i‖ ^ 2 * ‖x j - x i‖ := by
      have h1 : (b / 2) ^ 2 ≤ ‖xS - x i‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hxS_dist i hi) 2
      have h2 : b ≤ ‖x j - x i‖ := hS.norm_sub_ge hj (Finset.mem_sdiff.mp hi).2
      calc b ^ 3 / 8 ≤ b ^ 3 / 4 := by linarith [pow_pos hb 3]
        _ = (b / 2) ^ 2 * b := by ring
        _ ≤ ‖xS - x i‖ ^ 2 * ‖x j - x i‖ := by gcongr
    calc ‖x j - xS‖ ^ 2 / (‖xS - x i‖ ^ 2 * ‖x j - x i‖)
        ≤ r ^ 2 / (b ^ 3 / 8) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 8 * r ^ 2 / b ^ 3 := by ring
  calc ‖∑ i ∈ Finset.univ \ S, ∑ j ∈ S, (m i * (m j / mS)) •
        (vortexKernel ((xS - x i) + (x j - xS)) - vortexKernel (xS - x i) -
          fderiv ℝ vortexKernel (xS - x i) (x j - xS))‖
      ≤ ∑ i ∈ Finset.univ \ S, ∑ j ∈ S, ‖(m i * (m j / mS)) •
          (vortexKernel ((xS - x i) + (x j - xS)) - vortexKernel (xS - x i) -
            fderiv ℝ vortexKernel (xS - x i) (x j - xS))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i ∈ Finset.univ \ S, ∑ j ∈ S, |m i| * (|m j| / |mS|) * (8 * r ^ 2 / b ^ 3) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    _ = (8 * M₁ ^ 3 * M₂ / |mS| ^ 3) * (a ^ 2 / b ^ 3) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
        change M₂ * (M₁ / |mS|) * (8 * ((M₁ / |mS|) * a) ^ 2 / b ^ 3) = _
        have habs_ne : |mS| ≠ 0 := hmS_abs_pos.ne'
        have hb_ne : b ≠ 0 := hb.ne'
        field_simp

/-- First-order Taylor remainder bound for `velAdjOut` (matching `\eqref{uibound}`, L429):
for every `i ∉ S`, $\|u_i\| \le \frac{8 M_1^3}{|m_S|^2} \frac{a^2}{b^3}$. -/
theorem norm_velAdjOut_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι} {a b : ℝ}
    (hS : IsIsolatedClusterAt x S a b) (hb : 0 < b) (hmS : subsetMass m S ≠ 0)
    (hsep : 2 * ((∑ j ∈ S, |m j|) / |subsetMass m S|) * a ≤ b) {i : ι} (hi : i ∉ S) :
    ‖velAdjOut m x S i‖ ≤
      (8 * (∑ j ∈ S, |m j|) ^ 3 / |subsetMass m S| ^ 2) * (a ^ 2 / b ^ 3) := by
  let xS := clusterCenter m x S
  let mS := subsetMass m S
  let M₁ := ∑ j ∈ S, |m j|
  let r := (M₁ / |mS|) * a
  have hmS_abs_pos : 0 < |mS| := abs_pos.mpr hmS
  have hxS_dist : b / 2 ≤ ‖x i - xS‖ := half_le_norm_sub_clusterCenter hS hmS hsep hi
  have hxS_ne : x i - xS ≠ 0 := norm_pos_iff.mp ((half_pos hb).trans_le hxS_dist)
  have hxj_ne : ∀ j ∈ S, x i - x j ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr (hS.ne_of_mem_of_notMem hb hj hi).symm
  have hlin_zero : (∑ j ∈ S, m j • fderiv ℝ vortexKernel (x i - xS) (xS - x j)) = 0 := by
    have hcoeff : ∀ j ∈ S, m j • fderiv ℝ vortexKernel (x i - xS) (xS - x j) =
        fderiv ℝ vortexKernel (x i - xS) (m j • (xS - x j)) := fun j _ ↦ (map_smul _ _ _).symm
    rw [Finset.sum_congr rfl hcoeff, ← map_sum (fderiv ℝ vortexKernel (x i - xS)),
      sum_clusterCenter_sub_eq_zero hmS x, map_zero]
  rw [velAdjOut_eq_sum]
  have hrewrite : (∑ j ∈ S, m j • (vortexKernel (x i - x j) - vortexKernel (x i - xS))) =
      ∑ j ∈ S, m j • (vortexKernel ((x i - xS) + (xS - x j)) - vortexKernel (x i - xS) -
        fderiv ℝ vortexKernel (x i - xS) (xS - x j)) := by
    have hsub : (∑ j ∈ S, m j • (vortexKernel ((x i - xS) + (xS - x j)) - vortexKernel (x i - xS) -
        fderiv ℝ vortexKernel (x i - xS) (xS - x j))) =
        (∑ j ∈ S, m j • (vortexKernel ((x i - xS) + (xS - x j)) - vortexKernel (x i - xS))) -
        ∑ j ∈ S, m j • fderiv ℝ vortexKernel (x i - xS) (xS - x j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ smul_sub _ _ _
    rw [hsub, hlin_zero, sub_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ring
  rw [hrewrite]
  have hterm : ∀ j ∈ S,
      ‖m j • (vortexKernel ((x i - xS) + (xS - x j)) - vortexKernel (x i - xS) -
        fderiv ℝ vortexKernel (x i - xS) (xS - x j))‖ ≤
      |m j| * (8 * r ^ 2 / b ^ 3) := by
    intro j hj
    have heq_add : (x i - xS) + (xS - x j) = x i - x j := by ring
    rw [norm_smul, Real.norm_eq_abs, norm_vortexKernel_taylor_sub hxS_ne (heq_add ▸ hxj_ne j hj),
      heq_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hnum : ‖xS - x j‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_clusterCenter_sub_le hS.isClusterAt hmS hj) 2
    have hden : b ^ 3 / 8 ≤ ‖x i - xS‖ ^ 2 * ‖x i - x j‖ := by
      have h1 : (b / 2) ^ 2 ≤ ‖x i - xS‖ ^ 2 := pow_le_pow_left₀ (by positivity) hxS_dist 2
      have h2 : b ≤ ‖x i - x j‖ := by rw [norm_sub_rev]; exact hS.norm_sub_ge hj hi
      calc b ^ 3 / 8 ≤ b ^ 3 / 4 := by linarith [pow_pos hb 3]
        _ = (b / 2) ^ 2 * b := by ring
        _ ≤ ‖x i - xS‖ ^ 2 * ‖x i - x j‖ := by gcongr
    calc ‖xS - x j‖ ^ 2 / (‖x i - xS‖ ^ 2 * ‖x i - x j‖)
        ≤ r ^ 2 / (b ^ 3 / 8) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 8 * r ^ 2 / b ^ 3 := by ring
  calc ‖∑ j ∈ S, m j • (vortexKernel ((x i - xS) + (xS - x j)) - vortexKernel (x i - xS) -
        fderiv ℝ vortexKernel (x i - xS) (xS - x j))‖
      ≤ ∑ j ∈ S, ‖m j • (vortexKernel ((x i - xS) + (xS - x j)) - vortexKernel (x i - xS) -
          fderiv ℝ vortexKernel (x i - xS) (xS - x j))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S, |m j| * (8 * r ^ 2 / b ^ 3) := Finset.sum_le_sum fun j hj ↦ hterm j hj
    _ = (8 * M₁ ^ 3 / |mS| ^ 2) * (a ^ 2 / b ^ 3) := by
        rw [← Finset.sum_mul]
        change M₁ * (8 * ((M₁ / |mS|) * a) ^ 2 / b ^ 3) = _
        have habs_ne : |mS| ≠ 0 := hmS_abs_pos.ne'
        have hb_ne : b ≠ 0 := hb.ne'
        field_simp

/-- Difference Taylor bound for `velAdjOut` (matching `\eqref{uiujbound}`, L438): for any
`i, j ∉ S`, $\|u_i - u_j\| \le \frac{80 M_1^3}{|m_S|^2} \frac{a^2 \|x_i - x_j\|}{b^4}$. -/
theorem norm_velAdjOut_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι} {a b : ℝ}
    (hS : IsIsolatedClusterAt x S a b) (hb : 0 < b) (hmS : subsetMass m S ≠ 0)
    (hsep : 2 * ((∑ j ∈ S, |m j|) / |subsetMass m S|) * a ≤ b)
    {i j : ι} (hi : i ∉ S) (hj : j ∉ S) :
    ‖velAdjOut m x S i - velAdjOut m x S j‖ ≤
      (80 * (∑ l ∈ S, |m l|) ^ 3 / |subsetMass m S| ^ 2) *
        (a ^ 2 * ‖x i - x j‖ / b ^ 4) := by
  let xS := clusterCenter m x S
  let mS := subsetMass m S
  let M₁ := ∑ l ∈ S, |m l|
  let r := (M₁ / |mS|) * a
  have hmS_abs_pos : 0 < |mS| := abs_pos.mpr hmS
  have hlin_zero : ∀ p : ι,
      (∑ l ∈ S, m l • fderiv ℝ vortexKernel (x p - xS) (xS - x l)) = 0 := fun p ↦ by
    have hcoeff : ∀ l ∈ S, m l • fderiv ℝ vortexKernel (x p - xS) (xS - x l) =
        fderiv ℝ vortexKernel (x p - xS) (m l • (xS - x l)) := fun l _ ↦ (map_smul _ _ _).symm
    rw [Finset.sum_congr rfl hcoeff, ← map_sum (fderiv ℝ vortexKernel (x p - xS)),
      sum_clusterCenter_sub_eq_zero hmS x, map_zero]
  have hexp : ∀ p : ι, velAdjOut m x S p =
      ∑ l ∈ S, m l • (vortexKernel ((x p - xS) + (xS - x l)) - vortexKernel (x p - xS) -
        fderiv ℝ vortexKernel (x p - xS) (xS - x l)) := fun p ↦ by
    rw [velAdjOut_eq_sum]
    have hsub : (∑ l ∈ S, m l • (vortexKernel ((x p - xS) + (xS - x l)) - vortexKernel (x p - xS) -
        fderiv ℝ vortexKernel (x p - xS) (xS - x l))) =
        (∑ l ∈ S, m l • (vortexKernel ((x p - xS) + (xS - x l)) - vortexKernel (x p - xS))) -
        ∑ l ∈ S, m l • fderiv ℝ vortexKernel (x p - xS) (xS - x l) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ smul_sub _ _ _
    rw [hsub, hlin_zero p, sub_zero]
    exact Finset.sum_congr rfl fun l _ ↦ by congr 2; ring
  rw [hexp i, hexp j, ← Finset.sum_sub_distrib]
  have hterm : ∀ l ∈ S,
      ‖m l • (vortexKernel ((x i - xS) + (xS - x l)) - vortexKernel (x i - xS) -
          fderiv ℝ vortexKernel (x i - xS) (xS - x l)) -
        m l • (vortexKernel ((x j - xS) + (xS - x l)) - vortexKernel (x j - xS) -
          fderiv ℝ vortexKernel (x j - xS) (xS - x l))‖ ≤
      |m l| * (80 * r ^ 2 * ‖x i - x j‖ / b ^ 4) := by
    intro l hl
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hz₁ : b / 2 ≤ ‖x i - xS‖ := half_le_norm_sub_clusterCenter hS hmS hsep hi
    have hz₂ : b / 2 ≤ ‖x j - xS‖ := half_le_norm_sub_clusterCenter hS hmS hsep hj
    have hz₁h : b / 2 ≤ ‖(x i - xS) + (xS - x l)‖ := by
      have heq : (x i - xS) + (xS - x l) = x i - x l := by ring
      rw [heq, norm_sub_rev]; exact (by linarith : b / 2 ≤ b).trans (hS.norm_sub_ge hl hi)
    have hz₂h : b / 2 ≤ ‖(x j - xS) + (xS - x l)‖ := by
      have heq : (x j - xS) + (xS - x l) = x j - x l := by ring
      rw [heq, norm_sub_rev]; exact (by linarith : b / 2 ≤ b).trans (hS.norm_sub_ge hl hj)
    have hh_le_r : ‖xS - x l‖ ≤ r := norm_clusterCenter_sub_le hS.isClusterAt hmS hl
    have hrem := norm_vortexKernel_taylor_sub_sub_le (half_pos hb) hz₁ hz₂ hz₁h hz₂h
      (by linarith : ‖xS - x l‖ ≤ b / 2)
    have hdiff_z : (x i - xS) - (x j - xS) = x i - x j := by ring
    rw [hdiff_z] at hrem
    calc ‖(vortexKernel ((x i - xS) + (xS - x l)) - vortexKernel (x i - xS) -
            fderiv ℝ vortexKernel (x i - xS) (xS - x l)) -
          (vortexKernel ((x j - xS) + (xS - x l)) - vortexKernel (x j - xS) -
            fderiv ℝ vortexKernel (x j - xS) (xS - x l))‖
        ≤ 5 * ‖xS - x l‖ ^ 2 * ‖x i - x j‖ / (b / 2) ^ 4 := hrem
      _ ≤ 5 * r ^ 2 * ‖x i - x j‖ / (b / 2) ^ 4 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : ‖xS - x l‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh_le_r 2
          gcongr
      _ = 80 * r ^ 2 * ‖x i - x j‖ / b ^ 4 := by ring
  calc ‖∑ l ∈ S,
        (m l • (vortexKernel ((x i - xS) + (xS - x l)) - vortexKernel (x i - xS) -
            fderiv ℝ vortexKernel (x i - xS) (xS - x l)) -
          m l • (vortexKernel ((x j - xS) + (xS - x l)) - vortexKernel (x j - xS) -
            fderiv ℝ vortexKernel (x j - xS) (xS - x l)))‖
      ≤ ∑ l ∈ S,
          ‖m l • (vortexKernel ((x i - xS) + (xS - x l)) - vortexKernel (x i - xS) -
              fderiv ℝ vortexKernel (x i - xS) (xS - x l)) -
            m l • (vortexKernel ((x j - xS) + (xS - x l)) - vortexKernel (x j - xS) -
              fderiv ℝ vortexKernel (x j - xS) (xS - x l))‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ S, |m l| * (80 * r ^ 2 * ‖x i - x j‖ / b ^ 4) :=
        Finset.sum_le_sum fun l hl ↦ hterm l hl
    _ = (80 * M₁ ^ 3 / |mS| ^ 2) * (a ^ 2 * ‖x i - x j‖ / b ^ 4) := by
        rw [← Finset.sum_mul]
        change M₁ * (80 * ((M₁ / |mS|) * a) ^ 2 * ‖x i - x j‖ / b ^ 4) = _
        have habs_ne : |mS| ≠ 0 := hmS_abs_pos.ne'
        have hb_ne : b ≠ 0 := hb.ne'
        field_simp

/-- Time derivative of `s ↦ Real.log ‖z s‖` along a curve with `z t ≠ 0`:
$\frac{d}{dt} \log \|z(t)\| = \frac{\langle z(t), z'(t) \rangle_{\mathbb{R}}}{\|z(t)\|^2}$. -/
private lemma hasDerivWithinAt_log_norm {z : ℝ → ℂ} {z' : ℂ} {J : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' J t) (hne : z t ≠ 0) :
    HasDerivWithinAt (fun s ↦ Real.log ‖z s‖) (⟪z t, z'⟫_ℝ / ‖z t‖ ^ 2) J t := by
  have hnorm2 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ (z t)) (z t) := by
    simpa only [id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_id (z t)).norm_sq
  have hd_sq : HasDerivWithinAt (fun s ↦ ‖z s‖ ^ 2) (2 * ⟪z t, z'⟫_ℝ) J t := by
    simpa only [Function.comp_def, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat] using hnorm2.comp_hasDerivWithinAt t hz
  have hd_log_sq : HasDerivWithinAt (fun s ↦ Real.log (‖z s‖ ^ 2))
      ((‖z t‖ ^ 2)⁻¹ * (2 * ⟪z t, z'⟫_ℝ)) J t :=
    HasDerivAt.comp_hasDerivWithinAt t (h₂ := Real.log) (h := fun s ↦ ‖z s‖ ^ 2)
      (Real.hasDerivAt_log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))) hd_sq
  have hfun : (fun s ↦ Real.log ‖z s‖) = fun s ↦ (1 / 2 : ℝ) * Real.log (‖z s‖ ^ 2) := by
    ext s; rw [Real.log_pow]; norm_num; ring
  rw [hfun]
  refine (hd_log_sq.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  field_simp

/-- **Lemma 9 (`\label{lem:Ederiv}`, L389–441)** for a fixed nonempty cluster `S` with
`subsetMass m S ≠ 0`: there exist mass-dependent constants $C_0, C > 0$ such that for any
point-vortex solution `x` on `J` and any `b`-isolated `a`-cluster `S` at `t ∈ J` satisfying
the scale separation $C_0 a \le b$, the cluster energy `clusterEnergy m (x ·) S` is differentiable
within `J` at `t` with derivative bounded in magnitude by $C a^2 / b^4$. -/
theorem clusterEnergy_deriv_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) {S : Finset ι} (hmS : subsetMass m S ≠ 0) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {J : Set ℝ} {x : ℝ → ι → ℂ} {t a b : ℝ},
        t ∈ J → IsPointVortexSolOn m J x → 0 ≤ a → 0 < b → C₀ * a ≤ b →
        IsIsolatedClusterAt (x t) S a b →
        ∃ E' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) S) E' J t ∧
          |E'| ≤ C * a ^ 2 / b ^ 4 := by
  let mS := subsetMass m S
  let M₁ := ∑ j ∈ S, |m j|
  let M₂ := ∑ i ∈ Finset.univ \ S, |m i|
  have hmS_abs_pos : 0 < |mS| := abs_pos.mpr hmS
  have hM₁_ge : |mS| ≤ M₁ := by
    simpa only [mS, M₁, subsetMass_apply] using Finset.abs_sum_le_sum_abs m S
  have hM₁_pos : 0 < M₁ := hmS_abs_pos.trans_le hM₁_ge
  let C₀ : ℝ := 2 * (M₁ / |mS|)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let C : ℝ := 1 + (40 * M₁ ^ 3 * M₂ ^ 2 + 16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2
  have hC_pos : 0 < C := by
    have : 0 ≤ (40 * M₁ ^ 3 * M₂ ^ 2 + 16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2 := by
      dsimp [M₁, M₂]; positivity
    linarith
  refine ⟨C₀, C, hC₀_pos, hC_pos, ?_⟩
  intro J x t a b ht hx ha hb hsep hIso
  have hxS_vel : HasDerivWithinAt (fun s ↦ clusterCenter m (x s) S)
      ((mS)⁻¹ • ∑ j ∈ S, m j • vortexVelocity m (x t) j) J t :=
    (HasDerivWithinAt.fun_sum fun j _ ↦ (hx.hasDerivWithinAt ht j).const_smul (m j)).const_smul
      (mS)⁻¹
  have hd_energy : HasDerivWithinAt (fun s ↦ vortexEnergy m (x s)) 0 J t := by
    have hkh := (isPointVortexSolOn_iff_kirchhoff.mp hx).hasDerivWithinAt_kirchhoffHamiltonian ht
    have hfun : (fun s ↦ vortexEnergy m (x s)) = fun s ↦
        -(2 * Real.pi)⁻¹ * TauCeti.PDE.kirchhoffHamiltonian (fun j ↦ 2 * Real.pi * m j) (x s) :=
      funext fun s ↦ vortexEnergy_eq_kirchhoff m (x s)
    rw [hfun]; simpa only [mul_zero] using hkh.const_mul (-(2 * Real.pi)⁻¹)
  let Out := Finset.univ \ S
  let R' : ℝ :=
    ((1 / 2 : ℝ) * ∑ i ∈ Out, ∑ j ∈ Out, m i * m j *
      (⟪x t i - x t j, velAdjOut m (x t) S i - velAdjOut m (x t) S j⟫_ℝ / ‖x t i - x t j‖ ^ 2)) +
    ∑ i ∈ Out, m i * mS *
      (⟪x t i - clusterCenter m (x t) S, velAdjOut m (x t) S i - velAdjCenter m (x t) S⟫_ℝ /
        ‖x t i - clusterCenter m (x t) S‖ ^ 2)
  have hd_rep : HasDerivWithinAt (fun s ↦ replacedEnergy m (x s) S) R' J t := by
    have hpair : ∀ i ∈ Out, ∀ j ∈ Out,
        HasDerivWithinAt (fun s ↦ m i * m j * Real.log ‖x s i - x s j‖)
          (m i * m j * (⟪x t i - x t j, vortexVelocity m (x t) i - vortexVelocity m (x t) j⟫_ℝ /
            ‖x t i - x t j‖ ^ 2)) J t := by
      intro i _ j _
      by_cases hij : i = j
      · subst hij
        simp only [sub_self, norm_zero, Real.log_zero, mul_zero, inner_zero_left, zero_div]
        exact hasDerivWithinAt_const t J (0 : ℝ)
      · exact (hasDerivWithinAt_log_norm
          ((hx.hasDerivWithinAt ht i).sub (hx.hasDerivWithinAt ht j))
          (sub_ne_zero.mpr (hx.pairwise_ne ht hij))).const_mul (m i * m j)
    have hcenter : ∀ i ∈ Out,
        HasDerivWithinAt (fun s ↦ m i * mS * Real.log ‖clusterCenter m (x s) S - x s i‖)
          (m i * mS * (⟪x t i - clusterCenter m (x t) S,
            vortexVelocity m (x t) i - ((mS)⁻¹ • ∑ j ∈ S, m j • vortexVelocity m (x t) j)⟫_ℝ /
            ‖x t i - clusterCenter m (x t) S‖ ^ 2)) J t := by
      intro i hi
      have hne : clusterCenter m (x t) S - x t i ≠ 0 :=
        norm_pos_iff.mp ((half_pos hb).trans_le
          (half_le_norm_clusterCenter_sub hIso hmS hsep (Finset.mem_sdiff.mp hi).2))
      refine ((hasDerivWithinAt_log_norm (hxS_vel.sub (hx.hasDerivWithinAt ht i)) hne).const_mul
        (m i * mS)).congr_deriv ?_
      dsimp only [Pi.sub_apply]
      have hneg1 : clusterCenter m (x t) S - x t i = -(x t i - clusterCenter m (x t) S) := by ring
      have hneg2 : ((mS)⁻¹ • ∑ j ∈ S, m j • vortexVelocity m (x t) j) - vortexVelocity m (x t) i =
          -(vortexVelocity m (x t) i -
            ((mS)⁻¹ • ∑ j ∈ S, m j • vortexVelocity m (x t) j)) := by ring
      rw [hneg1, hneg2, inner_neg_neg, norm_neg]
    have hsum1 := (HasDerivWithinAt.fun_sum fun i hi ↦
      HasDerivWithinAt.fun_sum fun j hj ↦ hpair i hi j hj).const_mul (1 / 2 : ℝ)
    have hsum2 := HasDerivWithinAt.fun_sum fun i hi ↦ hcenter i hi
    refine (hsum1.add hsum2).congr_deriv ?_
    have hsplit1 : (∑ i ∈ Out, ∑ j ∈ Out, m i * m j *
        (⟪x t i - x t j, vortexVelocity m (x t) i - vortexVelocity m (x t) j⟫_ℝ /
          ‖x t i - x t j‖ ^ 2)) =
        (∑ i ∈ Out, ∑ j ∈ Out, m i * m j *
          (⟪x t i - x t j, replacedVelOut m (x t) S i - replacedVelOut m (x t) S j⟫_ℝ /
            ‖x t i - x t j‖ ^ 2)) +
        ∑ i ∈ Out, ∑ j ∈ Out, m i * m j *
          (⟪x t i - x t j, velAdjOut m (x t) S i - velAdjOut m (x t) S j⟫_ℝ /
            ‖x t i - x t j‖ ^ 2) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hvel_eq : vortexVelocity m (x t) i - vortexVelocity m (x t) j =
          (replacedVelOut m (x t) S i - replacedVelOut m (x t) S j) +
            (velAdjOut m (x t) S i - velAdjOut m (x t) S j) := by
        simp only [velAdjOut_apply]; ring
      rw [hvel_eq, inner_add_right, add_div, mul_add]
    have hsplit2 : (∑ i ∈ Out, m i * mS *
        (⟪x t i - clusterCenter m (x t) S,
            vortexVelocity m (x t) i - ((mS)⁻¹ • ∑ j ∈ S, m j • vortexVelocity m (x t) j)⟫_ℝ /
          ‖x t i - clusterCenter m (x t) S‖ ^ 2)) =
        (∑ i ∈ Out, m i * mS *
          (⟪x t i - clusterCenter m (x t) S,
              replacedVelOut m (x t) S i - replacedVelCenter m (x t) S⟫_ℝ /
            ‖x t i - clusterCenter m (x t) S‖ ^ 2)) +
        ∑ i ∈ Out, m i * mS *
          (⟪x t i - clusterCenter m (x t) S,
              velAdjOut m (x t) S i - velAdjCenter m (x t) S⟫_ℝ /
            ‖x t i - clusterCenter m (x t) S‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvel_eq : vortexVelocity m (x t) i -
          ((mS)⁻¹ • ∑ j ∈ S, m j • vortexVelocity m (x t) j) =
          (replacedVelOut m (x t) S i - replacedVelCenter m (x t) S) +
            (velAdjOut m (x t) S i - velAdjCenter m (x t) S) := by
        simp only [velAdjOut_apply, velAdjCenter_apply]; ring
      rw [hvel_eq, inner_add_right, add_div, mul_add]
    rw [hsplit1, hsplit2]
    have hcancel := replaced_vel_energy_cancel_eq_zero m (x t) S
    dsimp only [R', Out, mS]
    linarith
  refine ⟨-R', ?_, ?_⟩
  · have hfun : (fun s ↦ clusterEnergy m (x s) S) =
        fun s ↦ vortexEnergy m (x s) - replacedEnergy m (x s) S :=
      funext fun s ↦ clusterEnergy_def m (x s) S
    rw [hfun]
    simpa only [zero_sub] using hd_energy.fun_sub hd_rep
  · rw [abs_neg]
    have h_out_pair : ∀ i ∈ Out, ∀ j ∈ Out,
        |m i * m j * (⟪x t i - x t j, velAdjOut m (x t) S i - velAdjOut m (x t) S j⟫_ℝ /
          ‖x t i - x t j‖ ^ 2)| ≤
        |m i| * |m j| * ((80 * M₁ ^ 3 / |mS| ^ 2) * (a ^ 2 / b ^ 4)) := by
      intro i hi j hj
      by_cases hij : i = j
      · subst hij
        simp only [sub_self, norm_zero, inner_zero_left, zero_div, mul_zero, abs_zero]
        dsimp [M₁]; positivity
      · have hdist_pos : 0 < ‖x t i - x t j‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hx.pairwise_ne ht hij))
        have hne : ‖x t i - x t j‖ ≠ 0 := hdist_pos.ne'
        rw [abs_mul, abs_mul, abs_div, abs_pow, abs_norm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcs := abs_real_inner_le_norm (x t i - x t j)
          (velAdjOut m (x t) S i - velAdjOut m (x t) S j)
        have hudiff := norm_velAdjOut_sub_le hIso hb hmS hsep
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2
        calc |⟪x t i - x t j, velAdjOut m (x t) S i - velAdjOut m (x t) S j⟫_ℝ| /
              ‖x t i - x t j‖ ^ 2
            ≤ (‖x t i - x t j‖ * ‖velAdjOut m (x t) S i - velAdjOut m (x t) S j‖) /
                ‖x t i - x t j‖ ^ 2 := div_le_div_of_nonneg_right hcs (by positivity)
          _ = ‖velAdjOut m (x t) S i - velAdjOut m (x t) S j‖ / ‖x t i - x t j‖ := by field_simp
          _ ≤ ((80 * M₁ ^ 3 / |mS| ^ 2) * (a ^ 2 * ‖x t i - x t j‖ / b ^ 4)) /
                ‖x t i - x t j‖ := div_le_div_of_nonneg_right hudiff hdist_pos.le
          _ = (80 * M₁ ^ 3 / |mS| ^ 2) * (a ^ 2 / b ^ 4) := by field_simp
    have h_center_term : ∀ i ∈ Out,
        |m i * mS * (⟪x t i - clusterCenter m (x t) S,
            velAdjOut m (x t) S i - velAdjCenter m (x t) S⟫_ℝ /
          ‖x t i - clusterCenter m (x t) S‖ ^ 2)| ≤
        |m i| * |mS| *
          ((16 * M₁ ^ 3 / |mS| ^ 2 + 16 * M₁ ^ 3 * M₂ / |mS| ^ 3) * (a ^ 2 / b ^ 4)) := by
      intro i hi
      have hdist : b / 2 ≤ ‖x t i - clusterCenter m (x t) S‖ :=
        half_le_norm_sub_clusterCenter hIso hmS hsep (Finset.mem_sdiff.mp hi).2
      have hdist_pos : 0 < ‖x t i - clusterCenter m (x t) S‖ := (half_pos hb).trans_le hdist
      have hne : ‖x t i - clusterCenter m (x t) S‖ ≠ 0 := hdist_pos.ne'
      have hb_ne : b ≠ 0 := hb.ne'
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_norm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcs := abs_real_inner_le_norm (x t i - clusterCenter m (x t) S)
        (velAdjOut m (x t) S i - velAdjCenter m (x t) S)
      have hudiff : ‖velAdjOut m (x t) S i - velAdjCenter m (x t) S‖ ≤
          (8 * M₁ ^ 3 / |mS| ^ 2 + 8 * M₁ ^ 3 * M₂ / |mS| ^ 3) * (a ^ 2 / b ^ 3) := by
        calc ‖velAdjOut m (x t) S i - velAdjCenter m (x t) S‖
            ≤ ‖velAdjOut m (x t) S i‖ + ‖velAdjCenter m (x t) S‖ := norm_sub_le _ _
          _ ≤ (8 * M₁ ^ 3 / |mS| ^ 2) * (a ^ 2 / b ^ 3) +
                (8 * M₁ ^ 3 * M₂ / |mS| ^ 3) * (a ^ 2 / b ^ 3) :=
              add_le_add (norm_velAdjOut_le hIso hb hmS hsep (Finset.mem_sdiff.mp hi).2)
                (norm_velAdjCenter_le hIso hb hmS hsep)
          _ = (8 * M₁ ^ 3 / |mS| ^ 2 + 8 * M₁ ^ 3 * M₂ / |mS| ^ 3) * (a ^ 2 / b ^ 3) := by ring
      calc |⟪x t i - clusterCenter m (x t) S,
              velAdjOut m (x t) S i - velAdjCenter m (x t) S⟫_ℝ| /
            ‖x t i - clusterCenter m (x t) S‖ ^ 2
          ≤ (‖x t i - clusterCenter m (x t) S‖ *
              ‖velAdjOut m (x t) S i - velAdjCenter m (x t) S‖) /
              ‖x t i - clusterCenter m (x t) S‖ ^ 2 :=
            div_le_div_of_nonneg_right hcs (by positivity)
        _ = ‖velAdjOut m (x t) S i - velAdjCenter m (x t) S‖ /
              ‖x t i - clusterCenter m (x t) S‖ := by field_simp
        _ ≤ ((8 * M₁ ^ 3 / |mS| ^ 2 + 8 * M₁ ^ 3 * M₂ / |mS| ^ 3) * (a ^ 2 / b ^ 3)) / (b / 2) :=
              div_le_div₀ (by positivity) hudiff (half_pos hb) hdist
        _ = (16 * M₁ ^ 3 / |mS| ^ 2 + 16 * M₁ ^ 3 * M₂ / |mS| ^ 3) * (a ^ 2 / b ^ 4) := by
              field_simp; ring
    have hsum1_bound :
        |(1 / 2 : ℝ) * ∑ i ∈ Out, ∑ j ∈ Out, m i * m j *
          (⟪x t i - x t j, velAdjOut m (x t) S i - velAdjOut m (x t) S j⟫_ℝ /
            ‖x t i - x t j‖ ^ 2)| ≤
        (40 * M₁ ^ 3 * M₂ ^ 2 / |mS| ^ 2) * (a ^ 2 / b ^ 4) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |∑ i ∈ Out, ∑ j ∈ Out, m i * m j *
            (⟪x t i - x t j, velAdjOut m (x t) S i - velAdjOut m (x t) S j⟫_ℝ /
              ‖x t i - x t j‖ ^ 2)|
          ≤ (1 / 2 : ℝ) * ∑ i ∈ Out, ∑ j ∈ Out, |m i * m j *
              (⟪x t i - x t j, velAdjOut m (x t) S i - velAdjOut m (x t) S j⟫_ℝ /
                ‖x t i - x t j‖ ^ 2)| :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ i ∈ Out, ∑ j ∈ Out,
              |m i| * |m j| * ((80 * M₁ ^ 3 / |mS| ^ 2) * (a ^ 2 / b ^ 4)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ h_out_pair i hi j hj)
              (by norm_num)
        _ = (40 * M₁ ^ 3 * M₂ ^ 2 / |mS| ^ 2) * (a ^ 2 / b ^ 4) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            change (1 / 2 : ℝ) * (M₂ * M₂ * ((80 * M₁ ^ 3 / |mS| ^ 2) * (a ^ 2 / b ^ 4))) = _
            ring
    have hsum2_bound :
        |∑ i ∈ Out, m i * mS * (⟪x t i - clusterCenter m (x t) S,
            velAdjOut m (x t) S i - velAdjCenter m (x t) S⟫_ℝ /
          ‖x t i - clusterCenter m (x t) S‖ ^ 2)| ≤
        ((16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2) * (a ^ 2 / b ^ 4) := by
      have habs_ne : |mS| ≠ 0 := hmS_abs_pos.ne'
      have hb_ne : b ≠ 0 := hb.ne'
      calc |∑ i ∈ Out, m i * mS * (⟪x t i - clusterCenter m (x t) S,
              velAdjOut m (x t) S i - velAdjCenter m (x t) S⟫_ℝ /
            ‖x t i - clusterCenter m (x t) S‖ ^ 2)|
          ≤ ∑ i ∈ Out, |m i * mS * (⟪x t i - clusterCenter m (x t) S,
              velAdjOut m (x t) S i - velAdjCenter m (x t) S⟫_ℝ /
            ‖x t i - clusterCenter m (x t) S‖ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Out, |m i| * |mS| *
              ((16 * M₁ ^ 3 / |mS| ^ 2 + 16 * M₁ ^ 3 * M₂ / |mS| ^ 3) * (a ^ 2 / b ^ 4)) :=
            Finset.sum_le_sum fun i hi ↦ h_center_term i hi
        _ = ((16 * M₁ ^ 3 * M₂ * |mS| + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2) * (a ^ 2 / b ^ 4) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            change M₂ * |mS| *
              ((16 * M₁ ^ 3 / |mS| ^ 2 + 16 * M₁ ^ 3 * M₂ / |mS| ^ 3) * (a ^ 2 / b ^ 4)) = _
            field_simp
        _ ≤ ((16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2) * (a ^ 2 / b ^ 4) := by
            have hM₂ : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            have hnum : 16 * M₁ ^ 3 * M₂ * |mS| + 16 * M₁ ^ 3 * M₂ ^ 2 ≤
                16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_left hM₁_ge (by positivity : 0 ≤ 16 * M₁ ^ 3 * M₂)
              linarith [show 16 * M₁ ^ 3 * M₂ * M₁ = 16 * M₁ ^ 4 * M₂ by ring]
            gcongr
    have htot : |R'| ≤
        ((40 * M₁ ^ 3 * M₂ ^ 2 + 16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2) *
          (a ^ 2 / b ^ 4) := by
      calc |R'| ≤ |(1 / 2 : ℝ) * ∑ i ∈ Out, ∑ j ∈ Out, m i * m j *
              (⟪x t i - x t j, velAdjOut m (x t) S i - velAdjOut m (x t) S j⟫_ℝ /
                ‖x t i - x t j‖ ^ 2)| +
            |∑ i ∈ Out, m i * mS * (⟪x t i - clusterCenter m (x t) S,
                velAdjOut m (x t) S i - velAdjCenter m (x t) S⟫_ℝ /
              ‖x t i - clusterCenter m (x t) S‖ ^ 2)| := abs_add_le _ _
        _ ≤ (40 * M₁ ^ 3 * M₂ ^ 2 / |mS| ^ 2) * (a ^ 2 / b ^ 4) +
              ((16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2) * (a ^ 2 / b ^ 4) :=
            add_le_add hsum1_bound hsum2_bound
        _ = ((40 * M₁ ^ 3 * M₂ ^ 2 + 16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2) *
              (a ^ 2 / b ^ 4) := by ring
    refine htot.trans ?_
    have hab : 0 ≤ a ^ 2 / b ^ 4 := div_nonneg (sq_nonneg a) (by positivity)
    have hC_le :
        (40 * M₁ ^ 3 * M₂ ^ 2 + 16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2 ≤ C := by
      dsimp [C]; linarith
    calc ((40 * M₁ ^ 3 * M₂ ^ 2 + 16 * M₁ ^ 4 * M₂ + 16 * M₁ ^ 3 * M₂ ^ 2) / |mS| ^ 2) *
          (a ^ 2 / b ^ 4)
        ≤ C * (a ^ 2 / b ^ 4) := mul_le_mul_of_nonneg_right hC_le hab
      _ = C * a ^ 2 / b ^ 4 := by ring

/-- **Lemma 9 (`\label{lem:Ederiv}`, L389–441)** under `NoTranslationCondition m`: the
scale-separation constant `C₀ > 0` and prefactor `C > 0` depend **only on the masses `m`**,
uniformly over every nonempty cluster `S`, trajectory `x`, interval `J`, time `t ∈ J`, and
isolation scales `a, b` with `C₀ * a ≤ b`. -/
theorem clusterEnergy_deriv_bound_of_noTranslation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} (hm : NoTranslationCondition m) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {S : Finset ι} {J : Set ℝ} {x : ℝ → ι → ℂ} {t a b : ℝ},
        t ∈ J → IsPointVortexSolOn m J x → 0 ≤ a → 0 < b → C₀ * a ≤ b →
        IsIsolatedClusterAt (x t) S a b →
        ∃ E' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) S) E' J t ∧
          |E'| ≤ C * a ^ 2 / b ^ 4 := by
  classical
  have hex : ∀ S : Finset ι, ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      (subsetMass m S ≠ 0 → ∀ {J : Set ℝ} {x : ℝ → ι → ℂ} {t a b : ℝ},
        t ∈ J → IsPointVortexSolOn m J x → 0 ≤ a → 0 < b → p.1 * a ≤ b →
        IsIsolatedClusterAt (x t) S a b →
        ∃ E' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) S) E' J t ∧
          |E'| ≤ p.2 * a ^ 2 / b ^ 4) := fun S ↦ by
    by_cases hmS : subsetMass m S = 0
    · exact ⟨(1, 1), zero_lt_one, zero_lt_one, fun h ↦ (h hmS).elim⟩
    · obtain ⟨C₀, C, hC₀, hC, hbound⟩ := clusterEnergy_deriv_bound m hmS
      exact ⟨(C₀, C), hC₀, hC, fun _ ↦ hbound⟩
  choose p hp1 hp2 hpbound using hex
  let C₀ : ℝ := 1 + ∑ S : Finset ι, (p S).1
  let C : ℝ := 1 + ∑ S : Finset ι, (p S).2
  have hC₀_pos : 0 < C₀ := by linarith [Finset.sum_nonneg (s := Finset.univ) fun S _ ↦ (hp1 S).le]
  have hC_pos : 0 < C := by linarith [Finset.sum_nonneg (s := Finset.univ) fun S _ ↦ (hp2 S).le]
  refine ⟨C₀, C, hC₀_pos, hC_pos, fun {S J x t a b} ht hx ha hb hsep hIso ↦ ?_⟩
  have hmS : subsetMass m S ≠ 0 := by
    rw [subsetMass_apply]; exact (noTranslationCondition_iff.mp hm) S hIso.nonempty
  have hC₀_le : (p S).1 ≤ C₀ := by
    linarith [Finset.single_le_sum (fun T _ ↦ (hp1 T).le) (Finset.mem_univ S)]
  have hC_le : (p S).2 ≤ C := by
    linarith [Finset.single_le_sum (fun T _ ↦ (hp2 T).le) (Finset.mem_univ S)]
  obtain ⟨E', hderiv, hbound⟩ := hpbound S hmS ht hx ha hb
    ((mul_le_mul_of_nonneg_right hC₀_le ha).trans hsep) hIso
  refine ⟨E', hderiv, hbound.trans ?_⟩
  have hab : 0 ≤ a ^ 2 / b ^ 4 := div_nonneg (sq_nonneg a) (by positivity)
  calc (p S).2 * a ^ 2 / b ^ 4 = (p S).2 * (a ^ 2 / b ^ 4) := by ring
    _ ≤ C * (a ^ 2 / b ^ 4) := mul_le_mul_of_nonneg_right hC_le hab
    _ = C * a ^ 2 / b ^ 4 := by ring

end EnergyDerivativeBound

/-! ### Sharpness Counterexample for Scale Separation (`a = b = 1`) -/

section SharpnessCounterexample

/-- Local two-sided existence of a point-vortex solution on `(-δ, δ)` (`0 < δ`) starting from any
collision-free initial configuration `x₀ ∈ vortexConfigSpace ι`. -/
private lemma exists_local_isPointVortexSolOn_Ioo {ι : Type*} [Fintype ι] (m : ι → ℝ)
    {x₀ : ι → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace ι) :
    ∃ δ > (0 : ℝ), ∃ x : ℝ → ι → ℂ,
      x 0 = x₀ ∧ IsPointVortexSolOn m (Ioo (-δ) δ) x := by
  obtain ⟨δ₁, hδ₁, x₁, hx₁⟩ := ODE.exists_localForwardODESol isOpen_vortexConfigSpace
    (locallyLipschitzOn_vortexVelocity m) hx₀
  obtain ⟨δ₂, hδ₂, x₂, hx₂⟩ := ODE.exists_localForwardODESol isOpen_vortexConfigSpace
    (locallyLipschitzOn_vortexVelocity (-m)) hx₀
  have hx₁' : IsPointVortexSolOn m (Icc 0 δ₁) x₁ := by
    rw [isPointVortexSolOn_Icc_iff_ode hδ₁.le, hx₁.apply_zero]; exact hx₁
  have hx₂' : IsPointVortexSolOn (-m) (Icc 0 δ₂) x₂ := by
    rw [isPointVortexSolOn_Icc_iff_ode hδ₂.le, hx₂.apply_zero]; exact hx₂
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let x : ℝ → ι → ℂ := fun t ↦ if 0 ≤ t then x₁ t else x₂ (-t)
  have hx0 : x 0 = x₀ := by simp [x, hx₁.apply_zero]
  have hx_nonneg : ∀ t : ℝ, 0 ≤ t → x t = x₁ t := fun t ht ↦ by simp [x, ht]
  have hx_nonpos : ∀ t : ℝ, t ≤ 0 → x t = x₂ (-t) := fun t ht ↦ by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · simp [x, not_le.mpr hlt]
    · simp [x, hx₁.apply_zero, hx₂.apply_zero]
  have hx_pair : ∀ t ∈ Ioo (-δ) δ, Pairwise fun j k ↦ x t j ≠ x t k := by
    intro t ht
    rcases le_total 0 t with h0 | h0
    · rw [hx_nonneg t h0]; exact hx₁'.pairwise_ne ⟨h0, ht.2.le.trans (min_le_left δ₁ δ₂)⟩
    · rw [hx_nonpos t h0]
      exact hx₂'.pairwise_ne ⟨neg_nonneg.mpr h0, by linarith [ht.1, min_le_right δ₁ δ₂]⟩
  have hx_deriv : ∀ t ∈ Ioo (-δ) δ, ∀ j : ι,
      HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x t) j) (Ioo (-δ) δ) t := by
    intro t ht j
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hsub : Ioo (-δ) 0 ⊆ (fun s : ℝ ↦ 0 - s) ⁻¹' Icc 0 δ₂ := fun s hs ↦
        ⟨by linarith [hs.2], by linarith [hs.1, min_le_right δ₁ δ₂]⟩
      have hrev := ((hx₂'.reverse 0).mono hsub).hasDerivWithinAt ⟨ht.1, hlt⟩ j
      have hd_ioo : HasDerivWithinAt (fun s ↦ x s j)
          (vortexVelocity (-(-m)) (x₂ (0 - t)) j) (Ioo (-δ) 0) t :=
        hrev.congr (fun s hs ↦ by simp only [zero_sub, hx_nonpos s hs.2.le])
          (by simp only [zero_sub, hx_nonpos t hlt.le])
      have hvel_eq : vortexVelocity (-(-m)) (x₂ (0 - t)) j = vortexVelocity m (x t) j := by
        simp only [neg_neg, zero_sub, hx_nonpos t hlt.le]
      rw [← hvel_eq]
      exact (hd_ioo.hasDerivAt (Ioo_mem_nhds ht.1 hlt)).hasDerivWithinAt
    · have hsub₁ : Icc 0 δ ⊆ Icc 0 δ₁ := Icc_subset_Icc_right (min_le_left δ₁ δ₂)
      have hsub₂ : Icc 0 δ ⊆ Icc 0 δ₂ := Icc_subset_Icc_right (min_le_right δ₁ δ₂)
      have hd₁ : HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x 0) j) (Ici 0) 0 := by
        have h1 : HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x₁ 0) j) (Icc 0 δ) 0 :=
          ((hx₁'.mono hsub₁).hasDerivWithinAt ⟨le_rfl, hδ.le⟩ j).congr
            (fun s hs ↦ by rw [hx_nonneg s hs.1]) (by rw [hx_nonneg 0 le_rfl])
        rw [hx₁.apply_zero, ← hx0] at h1
        exact h1.mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ))
            fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
      have hd₂ : HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x 0) j) (Iic 0) 0 := by
        have hmaps : MapsTo (fun s : ℝ ↦ -s) (Icc (-δ) 0) (Icc 0 δ) := fun s hs ↦
          ⟨neg_nonneg.mpr hs.2, by linarith [hs.1]⟩
        have hg : HasDerivWithinAt (fun s ↦ x₂ s j) (vortexVelocity (-m) (x₂ 0) j)
            (Icc 0 δ) (-0) := by
          simpa only [neg_zero] using (hx₂'.mono hsub₂).hasDerivWithinAt ⟨le_rfl, hδ.le⟩ j
        have hrev : HasDerivWithinAt (fun s ↦ x₂ (-s) j) (vortexVelocity m (x 0) j)
            (Icc (-δ) 0) 0 := by
          refine (hg.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmaps).congr_deriv ?_
          simp only [hx₂.apply_zero, hx0, vortexVelocity_apply, Pi.neg_apply, neg_smul,
            Finset.sum_neg_distrib, one_smul, neg_neg]
        have hcongr : HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x 0) j) (Icc (-δ) 0) 0 :=
          hrev.congr (fun s hs ↦ by rw [hx_nonpos s hs.2]) (by rw [hx_nonpos 0 le_rfl])
        exact hcongr.mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin (Iic 0) (Ioi_mem_nhds (neg_lt_zero.mpr hδ)))
            fun _ hs ↦ ⟨hs.2.le, hs.1⟩)
      have hunion := hd₂.union hd₁
      rw [Set.Iic_union_Ici] at hunion
      exact hunion.mono (subset_univ _)
    · have hsub : Ioo 0 δ ⊆ Icc 0 δ₁ := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans (min_le_left δ₁ δ₂)⟩
      have hd_ioo : HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x₁ t) j) (Ioo 0 δ) t :=
        ((hx₁'.mono hsub).hasDerivWithinAt ⟨hgt, ht.2⟩ j).congr
          (fun s hs ↦ by rw [hx_nonneg s hs.1.le]) (by rw [hx_nonneg t hgt.le])
      have hvel_eq : vortexVelocity m (x₁ t) j = vortexVelocity m (x t) j := by
        rw [hx_nonneg t hgt.le]
      rw [hvel_eq] at hd_ioo
      exact (hd_ioo.hasDerivAt (Ioo_mem_nhds hgt ht.2)).hasDerivWithinAt
  exact ⟨δ, hδ, x, hx0, isPointVortexSolOn_iff.mpr ⟨hx_pair, hx_deriv⟩⟩

/-- **Necessity of the scale-separation hypothesis `C₀ a ≤ b` in Lemma 9** (`a = b = 1`):
for every constant `C : ℝ`, there exist masses `m = ![1, -(1 / 2), 1]` satisfying
`NoTranslationCondition m`, a local point-vortex solution `x` on `(-δ, δ)` (`0 < δ`), and a
cluster `S = {0, 1}` such that `IsIsolatedClusterAt (x 0) S 1 1` (`a = b = 1`) while
`C * 1 ^ 2 / 1 ^ 4 < |deriv (fun s ↦ clusterEnergy m (x s) S) 0|`. -/
theorem not_clusterEnergy_deriv_bound_without_scale_separation :
    ∀ C : ℝ, ∃ (m : Fin 3 → ℝ) (δ : ℝ) (x : ℝ → Fin 3 → ℂ) (S : Finset (Fin 3)),
      NoTranslationCondition m ∧ 0 < δ ∧ IsPointVortexSolOn m (Ioo (-δ) δ) x ∧
      IsIsolatedClusterAt (x 0) S 1 1 ∧
      C * 1 ^ 2 / 1 ^ 4 < |deriv (fun s ↦ clusterEnergy m (x s) S) 0| := by
  intro C
  let m : Fin 3 → ℝ := ![1, -(1 / 2 : ℝ), 1]
  have hm0 : m 0 = 1 := rfl
  have hm1 : m 1 = -(1 / 2 : ℝ) := rfl
  have hm2 : m 2 = 1 := rfl
  have hm_notrans : NoTranslationCondition m := by
    rw [noTranslationCondition_iff]
    intro T hT
    have hsum : ∑ i ∈ T, m i =
        (if (0 : Fin 3) ∈ T then m 0 else 0) + (if (1 : Fin 3) ∈ T then m 1 else 0) +
          (if (2 : Fin 3) ∈ T then m 2 else 0) := by
      have heq : (∑ i ∈ T, m i) = ∑ i : Fin 3, if i ∈ T then m i else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi ↦ ite_eq_right hi)]
        exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left hi).symm
      rw [heq, Fin.sum_univ_three]
    rw [hsum]
    by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
      by_cases h2 : (2 : Fin 3) ∈ T
    all_goals simp only [h0, h1, h2, ↓reduceIte, hm0, hm1, hm2]
    all_goals norm_num
    obtain ⟨i, hi⟩ := hT; fin_cases i <;> contradiction
  let ε : ℝ := min (1 / 2 : ℝ) (1 / (8 * (max C 0 + 1)))
  have hM_pos : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_bound : ε ≤ 1 / (8 * (max C 0 + 1)) := min_le_right _ _
  let x₀ : Fin 3 → ℂ := ![0, 1, -1 + (ε : ℂ) * Complex.I]
  have hx₀_0 : x₀ 0 = 0 := rfl
  have hx₀_1 : x₀ 1 = 1 := rfl
  have hx₀_2 : x₀ 2 = -1 + (ε : ℂ) * Complex.I := rfl
  let S : Finset (Fin 3) := {0, 1}
  have hmS : subsetMass m S = 1 / 2 := by simp [subsetMass_apply, S, hm0, hm1]; norm_num
  have hx₀S : clusterCenter m x₀ S = -1 := by
    rw [clusterCenter_apply, hmS]
    simp only [S, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hm0, hm1, hx₀_0, hx₀_1,
      Complex.real_smul]
    push_cast; norm_num
  have hOutS : Finset.univ \ S = ({2} : Finset (Fin 3)) := by decide
  have hx₀_coll : x₀ ∈ vortexConfigSpace (Fin 3) := by
    rw [mem_vortexConfigSpace_iff]
    intro i j hij h
    fin_cases i <;> fin_cases j <;> dsimp at h
    all_goals first
      | exact hij rfl
      | (have hre := congrArg Complex.re h; rw [hx₀_0, hx₀_1] at hre; simp at hre)
      | (have him := congrArg Complex.im h;
          (first | rw [hx₀_0, hx₀_2] at him | rw [hx₀_1, hx₀_2] at him);
          simp at him; linarith)
  obtain ⟨δ, hδ, x, hx0, hx_sol⟩ := exists_local_isPointVortexSolOn_Ioo m hx₀_coll
  have hIso : IsIsolatedClusterAt (x 0) S 1 1 := by
    rw [hx0]
    refine ⟨⟨⟨0, by simp [S]⟩, fun i hi j hj ↦ ?_⟩, fun i hi j hj ↦ ?_⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hx₀_0, hx₀_1]
    · have hj2 : j = 2 := by fin_cases j <;> simp_all [S]
      subst hj2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have heq : x₀ 0 - x₀ 2 = ((1 : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I := by
          simp only [hx₀_0, hx₀_2]; push_cast; ring
        rw [heq, Complex.norm_add_mul_I]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 ^ 2 + (-ε) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (-ε)])
      · have heq : x₀ 1 - x₀ 2 = ((2 : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I := by
          simp only [hx₀_1, hx₀_2]; push_cast; ring
        rw [heq, Complex.norm_add_mul_I]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (2 ^ 2 + (-ε) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (-ε)])
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hnhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hd_x : ∀ i, HasDerivAt (fun s ↦ x s i) (vortexVelocity m x₀ i) 0 := fun i ↦ by
    rw [← hx0]; exact hx_sol.hasDerivAt hnhds i
  let vS0 : ℂ := ((1 / 2 : ℝ)⁻¹ : ℝ) • (m 0 • vortexVelocity m x₀ 0 + m 1 • vortexVelocity m x₀ 1)
  have hd_xS : HasDerivAt (fun s ↦ clusterCenter m (x s) S) vS0 0 := by
    have hsum : HasDerivAt (fun s ↦ ∑ i ∈ S, m i • x s i)
        (m 0 • vortexVelocity m x₀ 0 + m 1 • vortexVelocity m x₀ 1) 0 := by
      have heq : (fun s ↦ ∑ i ∈ S, m i • x s i) = fun s ↦ m 0 • x s 0 + m 1 • x s 1 := by
        ext s; simp [S, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      rw [heq]; exact ((hd_x 0).const_smul (m 0)).add ((hd_x 1).const_smul (m 1))
    have hsmul : HasDerivAt (fun s ↦ (1 / 2 : ℝ)⁻¹ • ∑ i ∈ S, m i • x s i) vS0 0 :=
      hsum.const_smul ((1 / 2 : ℝ)⁻¹)
    simpa only [clusterCenter_apply, hmS] using hsmul
  let z : ℝ → ℂ := fun s ↦ clusterCenter m (x s) S - x s 2
  have hz0 : z 0 = -(ε : ℂ) * Complex.I := by dsimp [z]; rw [hx0, hx₀S, hx₀_2]; ring
  have hz0_ne : z 0 ≠ 0 := by
    rw [hz0]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hε_pos.ne')) Complex.I_ne_zero
  have hz0_norm : ‖z 0‖ = ε := by
    rw [hz0, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      Complex.norm_I, mul_one]
  have hd_energy : HasDerivAt (fun s ↦ vortexEnergy m (x s)) 0 0 := by
    have hkh :=
      ((isPointVortexSolOn_iff_kirchhoff.mp hx_sol).hasDerivWithinAt_kirchhoffHamiltonian
        h0_mem).hasDerivAt hnhds
    have hfun : (fun s ↦ vortexEnergy m (x s)) = fun s ↦
        -(2 * Real.pi)⁻¹ * TauCeti.PDE.kirchhoffHamiltonian (fun j ↦ 2 * Real.pi * m j) (x s) :=
      funext fun s ↦ vortexEnergy_eq_kirchhoff m (x s)
    rw [hfun]; simpa only [mul_zero] using hkh.const_mul (-(2 * Real.pi)⁻¹)
  have hrep_fun : (fun s ↦ replacedEnergy m (x s) S) = fun s ↦ (1 / 2 : ℝ) * Real.log ‖z s‖ := by
    ext s
    simp only [replacedEnergy_def, hOutS, Finset.sum_singleton, sub_self, norm_zero,
      Real.log_zero, mul_zero, zero_add, hm2, hmS, z]
    ring
  have hd_rep : HasDerivAt (fun s ↦ replacedEnergy m (x s) S)
      ((1 / 2 : ℝ) * (⟪z 0, vS0 - vortexVelocity m x₀ 2⟫_ℝ / ‖z 0‖ ^ 2)) 0 := by
    rw [hrep_fun]
    exact ((hasDerivWithinAt_log_norm (hd_xS.sub (hd_x 2)).hasDerivWithinAt hz0_ne).hasDerivAt
      hnhds).const_mul (1 / 2 : ℝ)
  have hderiv_val : deriv (fun s ↦ clusterEnergy m (x s) S) 0 =
      -((1 / 2 : ℝ) * (⟪z 0, vS0 - vortexVelocity m x₀ 2⟫_ℝ / ‖z 0‖ ^ 2)) := by
    have hfun : (fun s ↦ clusterEnergy m (x s) S) =
        fun s ↦ vortexEnergy m (x s) - replacedEnergy m (x s) S :=
      funext fun s ↦ clusterEnergy_def m (x s) S
    simpa only [zero_sub] using (by rw [hfun]; exact hd_energy.fun_sub hd_rep :
      HasDerivAt (fun s ↦ clusterEnergy m (x s) S)
        (0 - (1 / 2 : ℝ) * (⟪z 0, vS0 - vortexVelocity m x₀ 2⟫_ℝ / ‖z 0‖ ^ 2)) 0).deriv
  have hvS0_sub : vS0 - vortexVelocity m x₀ 2 =
      3 • (vortexKernel (x₀ 0 - x₀ 2) - (1 / 2 : ℝ) • vortexKernel (x₀ 1 - x₀ 2)) := by
    have hv0 : vortexVelocity m x₀ 0 =
        -(1 / 2 : ℝ) • vortexKernel (x₀ 0 - x₀ 1) + vortexKernel (x₀ 0 - x₀ 2) := by
      simp [vortexVelocity_apply, Fin.sum_univ_three, hm0, hm1, hm2]
    have hv1 : vortexVelocity m x₀ 1 =
        vortexKernel (x₀ 1 - x₀ 0) + vortexKernel (x₀ 1 - x₀ 2) := by
      simp [vortexVelocity_apply, Fin.sum_univ_three, hm0, hm1, hm2]
    have hv2 : vortexVelocity m x₀ 2 =
        vortexKernel (x₀ 2 - x₀ 0) - (1 / 2 : ℝ) • vortexKernel (x₀ 2 - x₀ 1) := by
      simp [vortexVelocity_apply, Fin.sum_univ_three, hm0, hm1, hm2, sub_eq_add_neg]
    dsimp [vS0]
    rw [hm0, hm1, hv0, hv1, hv2, vortexKernel_sub_comm (x₀ 1) (x₀ 0),
      vortexKernel_sub_comm (x₀ 2) (x₀ 0), vortexKernel_sub_comm (x₀ 2) (x₀ 1)]
    norm_num; ring
  have hk02_im : (vortexKernel (x₀ 0 - x₀ 2)).im = 1 / (1 + ε ^ 2) := by
    have heq : x₀ 0 - x₀ 2 = ((1 : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I := by
      simp only [hx₀_0, hx₀_2]; push_cast; ring
    have hnorm : ‖x₀ 0 - x₀ 2‖ ^ 2 = 1 + ε ^ 2 := by
      rw [heq, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]; ring
    rw [(vortexKernel_re_im _).2, hnorm, show (x₀ 0 - x₀ 2).re = 1 by simp [heq]]
  have hk12_im : (vortexKernel (x₀ 1 - x₀ 2)).im = 2 / (4 + ε ^ 2) := by
    have heq : x₀ 1 - x₀ 2 = ((2 : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I := by
      simp only [hx₀_1, hx₀_2]; push_cast; ring
    have hnorm : ‖x₀ 1 - x₀ 2‖ ^ 2 = 4 + ε ^ 2 := by
      rw [heq, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]; ring
    rw [(vortexKernel_re_im _).2, hnorm, show (x₀ 1 - x₀ 2).re = 2 by simp [heq]]
  have hdiff_im : (vS0 - vortexVelocity m x₀ 2).im = 9 / ((1 + ε ^ 2) * (4 + ε ^ 2)) := by
    rw [hvS0_sub]; simp [hk02_im, hk12_im]
    have h1 : 1 + ε ^ 2 ≠ 0 := by positivity
    have h4 : 4 + ε ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hinner : ⟪z 0, vS0 - vortexVelocity m x₀ 2⟫_ℝ = -9 * ε / ((1 + ε ^ 2) * (4 + ε ^ 2)) := by
    have hzip : ⟪z 0, vS0 - vortexVelocity m x₀ 2⟫_ℝ = -ε * (vS0 - vortexVelocity m x₀ 2).im := by
      simp only [Complex.inner, hz0, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hzip, hdiff_im]; ring
  have habs_deriv : |deriv (fun s ↦ clusterEnergy m (x s) S) 0| =
      9 / (2 * ε * (1 + ε ^ 2) * (4 + ε ^ 2)) := by
    rw [hderiv_val, hinner, hz0_norm]
    have hpos : 0 < 9 / (2 * ε * (1 + ε ^ 2) * (4 + ε ^ 2)) := by positivity
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    have h1 : 1 + ε ^ 2 ≠ 0 := by positivity
    have h4 : 4 + ε ^ 2 ≠ 0 := by positivity
    have heq : -((1 / 2 : ℝ) * (-9 * ε / ((1 + ε ^ 2) * (4 + ε ^ 2)) / ε ^ 2)) =
        9 / (2 * ε * (1 + ε ^ 2) * (4 + ε ^ 2)) := by field_simp
    rw [heq, abs_of_pos hpos]
  refine ⟨m, δ, x, S, hm_notrans, hδ, hx_sol, hIso, ?_⟩
  rw [habs_deriv]
  have hden_le : 2 * ε * (1 + ε ^ 2) * (4 + ε ^ 2) ≤ 24 * ε := by
    have h1 : 1 + ε ^ 2 ≤ 2 := by nlinarith
    have h4 : 4 + ε ^ 2 ≤ 6 := by nlinarith
    have hprod : (1 + ε ^ 2) * (4 + ε ^ 2) ≤ 12 := by nlinarith
    nlinarith
  have hlower : 3 / (8 * ε) ≤ 9 / (2 * ε * (1 + ε ^ 2) * (4 + ε ^ 2)) := by
    calc 3 / (8 * ε) = 9 / (24 * ε) := by ring
      _ ≤ 9 / (2 * ε * (1 + ε ^ 2) * (4 + ε ^ 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
  have h8eps : 8 * ε ≤ 1 / (max C 0 + 1) := by
    calc 8 * ε ≤ 8 * (1 / (8 * (max C 0 + 1))) :=
          mul_le_mul_of_nonneg_left hε_bound (by norm_num)
      _ = 1 / (max C 0 + 1) := by field_simp
  have h1 : max C 0 + 1 ≤ 1 / (8 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    have hne : max C 0 + 1 ≠ 0 := hM_pos.ne'
    calc (max C 0 + 1) * (8 * ε) ≤ (max C 0 + 1) * (1 / (max C 0 + 1)) :=
          mul_le_mul_of_nonneg_left h8eps hM_pos.le
      _ = 1 := by field_simp
  have h2 : 1 / (8 * ε) ≤ 3 / (8 * ε) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have heq : C * 1 ^ 2 / 1 ^ 4 = C := by ring
  linarith [le_max_left C 0]

end SharpnessCounterexample

end Papers.arxiv_2402_07316

end
