module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Bagdasaryan, Antonios Kalampakas,
   Mansoor Saburov, "The Price of Cognition and Replicator Equations in Parallel Neural
   Networks", arXiv:2406.06726 (v1), https://arxiv.org/abs/2406.06726. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06726.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Price of Cognition and Wardrop Equilibria in Parallel Neural Networks

Formalization of Section 2 of Bagdasaryan, Kalampakas, and Saburov,
*The Price of Cognition and Replicator Equations in Parallel Neural Networks*
(`arXiv:2406.06726v1`).

## Main declarations

- `mem_simplexInterior_of_isNeuropeptideEquilibrium`, `existsUnique_neuropeptideEquilibrium`,
  `neuropeptideEquilibrium`, `neuropeptideEquilibrium_spec`,
  `neuropeptideEquilibrium_mem_simplexInterior`,
  `eq_neuropeptideEquilibrium_of_isNeuropeptideEquilibrium`: existence, uniqueness, and
  interiority of $\mathbf{x}^{(\mathbf{ne})} \in \mathrm{int}\mathbb{S}^{m-1}$.
- `strictConvexOn_mul_damage`, `strictConvexOn_cumulativeDamage`,
  `mem_simplexInterior_of_isSynapsesOptimum`, `existsUnique_synapsesOptimum`,
  `synapsesOptimum`, `synapsesOptimum_spec`, `synapsesOptimum_mem_simplexInterior`,
  `eq_synapsesOptimum_of_isSynapsesOptimum`: strict convexity of cumulative damage and existence,
  uniqueness, and interiority of $\mathbf{x}^{(\mathbf{so})} \in \mathrm{int}\mathbb{S}^{m-1}$.
- `priceOfCognition`, `priceOfCognition_def`, `cumulativeDamage_synapsesOptimum_pos`,
  `one_le_priceOfCognition`, `priceOfCognition_eq_one_iff`,
  `priceOfCognition_eq_one_iff_isNeurotransmittersSynapsesOptimum`:
  $\mathbf{PoC}(\mathbf{L}_m) \ge 1$ and characterization of $\mathbf{PoC}(\mathbf{L}_m) = 1$.
- `isParallelDamageNetwork_scaledDamageNetwork`, `isNeuropeptideEquilibrium_scaledDamageNetwork`,
  `isSynapsesOptimum_scaledDamageNetwork`,
  `isNeurotransmittersSynapsesOptimum_scaledDamageNetwork`, `priceOfCognition_scaledDamageNetwork`,
  `polyDamageNetwork_at_target`, `isNeuropeptideEquilibrium_polyDamageNetwork`,
  `unique_isNeuropeptideEquilibrium_polyDamageNetwork`, `isSynapsesOptimum_polyDamageNetwork`,
  `unique_isSynapsesOptimum_polyDamageNetwork`,
  `isNeurotransmittersSynapsesOptimum_polyDamageNetwork`,
  `cumulativeDamage_polyDamageNetwork_at_target`: unit price of cognition and coincidence of
  equilibrium and optimum at $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ for both network
  families.

## Source correspondence

- Section 2 (`sec2`, lines 267–284): Wardrop equilibria, cumulative damage convexity, and
  `priceOfCognition`.
- Section 2 (`sec2`, lines 302–318): `scaledDamageNetwork` and `polyDamageNetwork` families.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06726

open scoped BigOperators
open Filter Topology

/-! ### Auxiliary Analytical Properties of Synaptic Damage Functions -/

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {t : Set α} (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma damage_nonneg_of_nonneg {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ)
    {z : ℝ} (hz : 0 ≤ z) : 0 ≤ ℓ z := by
  obtain ⟨_, hmono, _, h0⟩ := isSynapticDamageFnOn_iff.mp hℓ
  rcases eq_or_lt_of_le hz with rfl | hpos
  · simp [h0]
  · rw [← h0]; exact (hmono (le_rfl : (0 : ℝ) ≤ 0) hz hpos).le

private lemma damage_pos_of_pos {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ)
    {z : ℝ} (hz : 0 < z) : 0 < ℓ z := by
  obtain ⟨_, hmono, _, h0⟩ := isSynapticDamageFnOn_iff.mp hℓ
  rw [← h0]; exact hmono (le_rfl : (0 : ℝ) ≤ 0) hz.le hz

private lemma tendsto_damage_atTop {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    Tendsto ℓ atTop atTop := by
  obtain ⟨hconv, _, _, h0⟩ := isSynapticDamageFnOn_iff.mp hℓ
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (damage_pos_of_pos hℓ zero_lt_one) tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hstep := hconv.2 (le_rfl : (0 : ℝ) ≤ 0) (zero_le_one.trans hz)
    (sub_nonneg.mpr ((div_le_one hz_pos).mpr hz)) (div_nonneg zero_le_one hz_pos.le)
    (sub_add_cancel 1 (1 / z))
  simp only [smul_eq_mul, h0, mul_zero, zero_add, one_div_mul_cancel hz_pos.ne'] at hstep
  calc ℓ 1 * z ≤ ((1 / z) * ℓ z) * z := mul_le_mul_of_nonneg_right hstep hz_pos.le
    _ = ℓ z := by
        rw [mul_assoc, mul_comm (ℓ z) z, ← mul_assoc, one_div_mul_cancel hz_pos.ne', one_mul]

private lemma exists_damage_eq {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ)
    {c : ℝ} (hc : 0 ≤ c) : ∃ z ≥ 0, ℓ z = c := by
  obtain ⟨_, _, hdiff, h0⟩ := isSynapticDamageFnOn_iff.mp hℓ
  obtain ⟨b, hℓb, hb0⟩ :=
    ((tendsto_atTop.mp (tendsto_damage_atTop hℓ) c).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hb0
    (hdiff.continuousOn.mono Set.Icc_subset_Ici_self) ⟨by rw [h0]; exact hc, hℓb⟩
  exact ⟨z, hz_mem.1, hz_eq⟩

private noncomputable def invDamage (ℓ : ℝ → ℝ) (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ)
    (c : ℝ) : ℝ :=
  if hc : 0 ≤ c then Classical.choose (exists_damage_eq hℓ hc) else 0

private lemma invDamage_nonneg {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ)
    {c : ℝ} (hc : 0 ≤ c) : 0 ≤ invDamage ℓ hℓ c := by
  unfold invDamage; split_ifs; exact (Classical.choose_spec (exists_damage_eq hℓ hc)).1

private lemma damage_invDamage {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ)
    {c : ℝ} (hc : 0 ≤ c) : ℓ (invDamage ℓ hℓ c) = c := by
  unfold invDamage; split_ifs; exact (Classical.choose_spec (exists_damage_eq hℓ hc)).2

private lemma invDamage_damage {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ)
    {z : ℝ} (hz : 0 ≤ z) : invDamage ℓ hℓ (ℓ z) = z := by
  have hc : 0 ≤ ℓ z := damage_nonneg_of_nonneg hℓ hz
  exact (isSynapticDamageFnOn_iff.mp hℓ).2.1.injOn
    (invDamage_nonneg hℓ hc) hz (damage_invDamage hℓ hc)

private lemma invDamage_zero {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    invDamage ℓ hℓ 0 = 0 := by
  have h0 := (isSynapticDamageFnOn_iff.mp hℓ).2.2.2
  conv_lhs => rw [← h0]; exact invDamage_damage hℓ le_rfl

private lemma strictMonoOn_invDamage {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    StrictMonoOn (invDamage ℓ hℓ) (Set.Ici 0) := by
  have hmono := (isSynapticDamageFnOn_iff.mp hℓ).2.1
  intro c₁ hc₁ c₂ hc₂ hlt
  by_contra hle; push Not at hle
  have h1 : ℓ (invDamage ℓ hℓ c₂) ≤ ℓ (invDamage ℓ hℓ c₁) := by
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [heq]
    · exact (hmono (invDamage_nonneg hℓ hc₂) (invDamage_nonneg hℓ hc₁) hgt).le
  rw [damage_invDamage hℓ hc₂, damage_invDamage hℓ hc₁] at h1; linarith

private lemma continuousOn_invDamage {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    ContinuousOn (invDamage ℓ hℓ) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]; intro c₀ hc₀ ε hε
  have hmono := (isSynapticDamageFnOn_iff.mp hℓ).2.1
  have hinv_mono := strictMonoOn_invDamage hℓ
  set z₀ := invDamage ℓ hℓ c₀; have hz₀ : 0 ≤ z₀ := invDamage_nonneg hℓ hc₀
  set zHi := z₀ + ε; have hzHi_gt : z₀ < zHi := lt_add_of_pos_right z₀ hε
  have hcHi_gt : c₀ < ℓ zHi :=
    (damage_invDamage hℓ hc₀).symm.trans_lt (hmono hz₀ (hz₀.trans hzHi_gt.le) hzHi_gt)
  set zLo := max 0 (z₀ - ε / 2); have hzLo0 : 0 ≤ zLo := le_max_left 0 _
  set δLo : ℝ := if 0 < zLo then c₀ - ℓ zLo else 1
  have hδLo : 0 < δLo := by
    by_cases hpos : 0 < zLo
    · have hlt : zLo < z₀ := by
        have : zLo = z₀ - ε / 2 := max_eq_right_of_lt (by simpa [zLo] using hpos); linarith
      have hcLo : ℓ zLo < c₀ := (hmono hzLo0 hz₀ hlt).trans_eq (damage_invDamage hℓ hc₀)
      simp [δLo, hpos, hcLo]
    · simp [δLo, hpos]
  refine ⟨min (ℓ zHi - c₀) δLo, lt_min (sub_pos.mpr hcHi_gt) hδLo, fun c hc hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hδ1 := min_le_left (ℓ zHi - c₀) δLo; have hδ2 := min_le_right (ℓ zHi - c₀) δLo
  have hz_hi : invDamage ℓ hℓ c < zHi := by
    rw [← invDamage_damage hℓ (hz₀.trans hzHi_gt.le)]
    exact hinv_mono hc (damage_nonneg_of_nonneg hℓ (hz₀.trans hzHi_gt.le)) (by linarith)
  have hz_lo : z₀ - ε < invDamage ℓ hℓ c := by
    by_cases hpos : 0 < zLo
    · have hδLo_eq : δLo = c₀ - ℓ zLo := by simp [δLo, hpos]
      have hlt_lo : zLo < invDamage ℓ hℓ c := by
        rw [← invDamage_damage hℓ hzLo0]
        exact hinv_mono (damage_nonneg_of_nonneg hℓ hzLo0) hc (by linarith)
      linarith [le_max_right (0 : ℝ) (z₀ - ε / 2)]
    · have hzLo0' : zLo = 0 := le_antisymm (not_lt.mp hpos) hzLo0
      linarith [le_max_right (0 : ℝ) (z₀ - ε / 2), invDamage_nonneg hℓ hc]
  constructor <;> linarith

private lemma tendsto_invDamage_atTop {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    Tendsto (invDamage ℓ hℓ) atTop atTop := by
  rw [tendsto_atTop]; intro M
  set B := max M 0; have hB0 : 0 ≤ B := le_max_right M 0
  filter_upwards [eventually_ge_atTop (ℓ B)] with c hc
  have hle : B ≤ invDamage ℓ hℓ c := by
    rw [← invDamage_damage hℓ hB0]
    rcases eq_or_lt_of_le hc with heq | hlt
    · rw [heq]
    · exact (strictMonoOn_invDamage hℓ (damage_nonneg_of_nonneg hℓ hB0)
        ((damage_nonneg_of_nonneg hℓ hB0).trans hc) hlt).le
  exact (le_max_left M 0).trans hle

/-! ### 1. Existence and Uniqueness of Neuropeptide Equilibrium -/

/-- Every neuropeptide equilibrium of a parallel damage network lies in
$\mathrm{int}\mathbb{S}^{m-1}$. -/
theorem mem_simplexInterior_of_isNeuropeptideEquilibrium {m : ℕ}
    {L : Fin m → ℝ → ℝ} (hL : IsParallelDamageNetwork L) {x : Fin m → ℝ}
    (hx : IsNeuropeptideEquilibrium L x) : x ∈ simplexInterior m := by
  obtain ⟨hxS, heq⟩ := isNeuropeptideEquilibrium_iff.mp hx
  obtain ⟨hx0, hxsum⟩ := mem_simplexSet_iff.mp hxS
  rw [mem_simplexInterior_iff]; refine ⟨fun i ↦ ?_, hxsum⟩
  by_contra hnot; push Not at hnot
  have hxi0 : x i = 0 := le_antisymm hnot (hx0 i)
  have hall0 : ∀ j : Fin m, x j = 0 := fun j ↦ by
    have hLj : L j (x j) = 0 := by
      rw [heq j i, hxi0, (isSynapticDamageFnOn_iff.mp (isParallelDamageNetwork_iff.mp hL i)).2.2.2]
    by_contra hjne
    linarith [damage_pos_of_pos (isParallelDamageNetwork_iff.mp hL j)
      (lt_of_le_of_ne (hx0 j) (Ne.symm hjne))]
  simp [hall0] at hxsum

/-- Existence and uniqueness of the neuropeptide equilibrium $\mathbf{x}^{(\mathbf{ne})} \in
\mathrm{int}\mathbb{S}^{m-1}$ for any parallel damage network. -/
theorem existsUnique_neuropeptideEquilibrium {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) : ∃! x, IsNeuropeptideEquilibrium L x := by
  have hLk : ∀ k, IsSynapticDamageFnOn (Set.Ici 0) (L k) := isParallelDamageNetwork_iff.mp hL
  set S : ℝ → ℝ := fun c ↦ ∑ k : Fin m, invDamage (L k) (hLk k) c
  have hS_cont : ContinuousOn S (Set.Ici 0) :=
    continuousOn_sum Finset.univ _ fun k _ ↦ continuousOn_invDamage (hLk k)
  have hS_mono : StrictMonoOn S (Set.Ici 0) := fun c₁ hc₁ c₂ hc₂ hlt ↦
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
      strictMonoOn_invDamage (hLk k) hc₁ hc₂ hlt
  have hS_tendsto : Tendsto S atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_invDamage_atTop (hLk 0))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
    exact Finset.single_le_sum (fun k _ ↦ invDamage_nonneg (hLk k) hc) (Finset.mem_univ (0 : Fin m))
  obtain ⟨C, hSC, hC0⟩ :=
    ((tendsto_atTop.mp hS_tendsto 1).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨cStar, hcStar_mem, hcStar_eq⟩ := intermediate_value_Icc hC0
    (hS_cont.mono Set.Icc_subset_Ici_self) ⟨by simp [S, invDamage_zero], hSC⟩
  refine ⟨fun k ↦ invDamage (L k) (hLk k) cStar, ?_, ?_⟩
  · dsimp only; rw [isNeuropeptideEquilibrium_iff, mem_simplexSet_iff]
    refine ⟨⟨fun k ↦ invDamage_nonneg (hLk k) hcStar_mem.1, hcStar_eq⟩, fun i j ↦ ?_⟩
    simp [damage_invDamage _ hcStar_mem.1]
  · intro y hy
    obtain ⟨hyS, hyeq⟩ := isNeuropeptideEquilibrium_iff.mp hy
    obtain ⟨hy0, hysum⟩ := mem_simplexSet_iff.mp hyS
    let c : ℝ := L 0 (y 0)
    have hyk : ∀ k, y k = invDamage (L k) (hLk k) c := fun k ↦ by
      have h_eq : L k (y k) = c := hyeq k 0
      rw [← h_eq]; exact (invDamage_damage (hLk k) (hy0 k)).symm
    have hSc : S c = 1 := (Finset.sum_congr rfl fun k _ ↦ (hyk k).symm).trans hysum
    have hccStar : c = cStar := hS_mono.injOn
      (damage_nonneg_of_nonneg (hLk 0) (hy0 0)) hcStar_mem.1 (hSc.trans hcStar_eq.symm)
    ext k; rw [hyk k, hccStar]

/-- The unique neuropeptide equilibrium $\mathbf{x}^{(\mathbf{ne})}$ of a parallel damage network
(defaulting to `0` off `IsParallelDamageNetwork`). -/
noncomputable def neuropeptideEquilibrium {m : ℕ} [NeZero m] (L : Fin m → ℝ → ℝ) : Fin m → ℝ := by
  classical
  exact if hL : IsParallelDamageNetwork L then
    Classical.choose (existsUnique_neuropeptideEquilibrium hL)
  else 0

/-- `neuropeptideEquilibrium L` satisfies `IsNeuropeptideEquilibrium L`. -/
theorem neuropeptideEquilibrium_spec {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) :
    IsNeuropeptideEquilibrium L (neuropeptideEquilibrium L) := by
  unfold neuropeptideEquilibrium; split_ifs
  exact (Classical.choose_spec (existsUnique_neuropeptideEquilibrium hL)).1

/-- `neuropeptideEquilibrium L` lies in `simplexInterior m`. -/
theorem neuropeptideEquilibrium_mem_simplexInterior {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) :
    neuropeptideEquilibrium L ∈ simplexInterior m :=
  mem_simplexInterior_of_isNeuropeptideEquilibrium hL (neuropeptideEquilibrium_spec hL)

/-- Any neuropeptide equilibrium equals `neuropeptideEquilibrium L`. -/
theorem eq_neuropeptideEquilibrium_of_isNeuropeptideEquilibrium {m : ℕ} [NeZero m]
    {L : Fin m → ℝ → ℝ} (hL : IsParallelDamageNetwork L) {x : Fin m → ℝ}
    (hx : IsNeuropeptideEquilibrium L x) :
    x = neuropeptideEquilibrium L := by
  unfold neuropeptideEquilibrium; split_ifs
  exact (Classical.choose_spec (existsUnique_neuropeptideEquilibrium hL)).2 x hx

/-! ### 2. Strict Convexity and Existence/Uniqueness of Synapses Optimum -/

/-- For any synaptic damage function $\ell$ on $[0, \infty)$, $z \mapsto z \ell(z)$ is strictly
convex on $[0, \infty)$. -/
theorem strictConvexOn_mul_damage {ℓ : ℝ → ℝ} (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    StrictConvexOn ℝ (Set.Ici 0) (fun z ↦ z * ℓ z) := by
  obtain ⟨hconv, hmono, _, _⟩ := isSynapticDamageFnOn_iff.mp hℓ
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hconv_step : ℓ (a * x + b * y) ≤ a * ℓ x + b * ℓ y := by
    simpa [smul_eq_mul] using hconv.2 hx hy ha.le hb.le hab
  have hmul_le := mul_le_mul_of_nonneg_left hconv_step
    (add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy))
  have hid : (a * x + b * y) * (a * ℓ x + b * ℓ y) =
      a * (x * ℓ x) + b * (y * ℓ y) - a * b * (y - x) * (ℓ y - ℓ x) := by
    calc (a * x + b * y) * (a * ℓ x + b * ℓ y)
      _ = (a + b) * (a * (x * ℓ x) + b * (y * ℓ y)) - a * b * (y - x) * (ℓ y - ℓ x) := by ring
      _ = a * (x * ℓ x) + b * (y * ℓ y) - a * b * (y - x) * (ℓ y - ℓ x) := by rw [hab, one_mul]
  have hdiff_pos : 0 < (y - x) * (ℓ y - ℓ x) := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (hmono hx hy hlt))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hgt) (sub_neg.mpr (hmono hy hx hgt))
  have hpen_pos : 0 < a * b * (y - x) * (ℓ y - ℓ x) := by
    rw [mul_assoc (a * b)]; exact mul_pos (mul_pos ha hb) hdiff_pos
  exact lt_of_le_of_lt (hmul_le.trans_eq hid)
    (sub_lt_self (a * (x * ℓ x) + b * (y * ℓ y)) hpen_pos)

/-- Cumulative damage $\mathbf{CD}(\mathbf{x}) = \sum_{i=1}^m x_i \ell_i(x_i)$ is strictly
convex on $\mathbb{S}^{m-1}$. -/
theorem strictConvexOn_cumulativeDamage {m : ℕ} {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) :
    StrictConvexOn ℝ (simplexSet m) (cumulativeDamage L) := by
  have hLk : ∀ k, StrictConvexOn ℝ (Set.Ici 0) (fun z ↦ z * L k z) :=
    fun k ↦ strictConvexOn_mul_damage (isParallelDamageNetwork_iff.mp hL k)
  refine ⟨convex_simplexSet m, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨hx0, _⟩ := mem_simplexSet_iff.mp hx; obtain ⟨hy0, _⟩ := mem_simplexSet_iff.mp hy
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hxy
  simp only [cumulativeDamage_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (s := Finset.univ)
    (f := fun i : Fin m ↦ (a * x i + b * y i) * L i (a * x i + b * y i))
    (g := fun i : Fin m ↦ a * (x i * L i (x i)) + b * (y i * L i (y i)))
    (fun i _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · rcases eq_or_ne (x i) (y i) with heq | hne
    · have hab' : a * y i + b * y i = y i := by
        calc a * y i + b * y i = (a + b) * y i := by ring
          _ = y i := by rw [hab, one_mul]
      rw [heq, hab']; exact le_of_eq (by
        calc y i * L i (y i) = (a + b) * (y i * L i (y i)) := by rw [hab, one_mul]
          _ = a * (y i * L i (y i)) + b * (y i * L i (y i)) := by ring)
    · exact le_of_lt (by simpa [smul_eq_mul] using (hLk i).2 (hx0 i) (hy0 i) hne ha hb hab)
  · simpa [smul_eq_mul] using (hLk k₀).2 (hx0 k₀) (hy0 k₀) hk₀ ha hb hab

/-- Existence and uniqueness of the synapses optimum $\mathbf{x}^{(\mathbf{so})}$ on
$\mathbb{S}^{m-1}$ for any parallel damage network. -/
theorem existsUnique_synapsesOptimum {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) : ∃! x, IsSynapsesOptimum L x := by
  have hcont : ContinuousOn (cumulativeDamage L) (simplexSet m) := by
    rw [show cumulativeDamage L = fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i * L i (x i) from
      funext (cumulativeDamage_def L)]
    refine continuousOn_sum Finset.univ _ fun i _ ↦ ContinuousOn.mul
      (continuous_apply i).continuousOn ?_
    have hLi :=
      (isSynapticDamageFnOn_iff.mp (isParallelDamageNetwork_iff.mp hL i)).2.2.1.continuousOn
    exact hLi.comp (continuous_apply i).continuousOn fun x hx ↦ (mem_simplexSet_iff.mp hx).1 i
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    (isCompact_simplexSet m).exists_isMinOn (simplexSet_nonempty m) hcont
  refine ⟨xStar, isSynapsesOptimum_iff.mpr ⟨hxStar_mem, fun y hy ↦ hxStar_min hy⟩, ?_⟩
  intro y hy; obtain ⟨hy_mem, hy_min⟩ := isSynapsesOptimum_iff.mp hy
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum_half : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  set z := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y
  have hstrict :=
    (strictConvexOn_cumulativeDamage hL).2 hy_mem hxStar_mem hne hhalf hhalf hsum_half
  rw [show (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar = z from add_comm _ _] at hstrict
  have h1 : cumulativeDamage L xStar ≤ cumulativeDamage L z :=
    hxStar_min ((convex_simplexSet m) hxStar_mem hy_mem hhalf.le hhalf.le hsum_half)
  have h2 : cumulativeDamage L y ≤ cumulativeDamage L xStar := hy_min xStar hxStar_mem
  simp only [smul_eq_mul] at hstrict; linarith

private lemma hasDerivWithinAt_mul_damage_zero {ℓ : ℝ → ℝ}
    (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    HasDerivWithinAt (fun t : ℝ ↦ t * ℓ t) 0 (Set.Ici 0) 0 := by
  obtain ⟨_, _, hdiff, h0⟩ := isSynapticDamageFnOn_iff.mp hℓ
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Tendsto.congr' (f₁ := ℓ) (f₂ := slope (fun s ↦ s * ℓ s) 0) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht.2; simp [slope, vsub_eq_sub, smul_eq_mul, ht0]
  · have hcont0 : ContinuousWithinAt ℓ (Set.Ici 0) 0 :=
      hdiff.continuousOn.continuousWithinAt (le_rfl : (0 : ℝ) ≤ 0)
    conv_rhs => rw [← h0]
    exact hcont0.tendsto.mono_left (nhdsWithin_mono 0 Set.sdiff_subset)

private lemma hasDerivAt_damage_of_pos {ℓ : ℝ → ℝ}
    (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt ℓ (deriv ℓ z) z := by
  obtain ⟨_, _, hdiff, _⟩ := isSynapticDamageFnOn_iff.mp hℓ
  exact (((hdiff.mono Set.Ioi_subset_Ici_self).differentiableOn one_ne_zero).differentiableAt
    (Ioi_mem_nhds hz)).hasDerivAt

private lemma deriv_damage_nonneg_of_pos {ℓ : ℝ → ℝ}
    (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) {z : ℝ} (hz : 0 < z) :
    0 ≤ deriv ℓ z := by
  obtain ⟨_, hmono, _, _⟩ := isSynapticDamageFnOn_iff.mp hℓ
  have hd := hasDerivAt_damage_of_pos hℓ hz
  by_contra hneg; push Not at hneg
  have hslope_oi : Tendsto (slope ℓ z) (nhdsWithin z (Set.Ioi z)) (nhds (deriv ℓ z)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono z fun t ht ↦ ne_of_gt ht)
  obtain ⟨t, ht_slope, ht_gt⟩ :=
    ((hslope_oi.eventually (Iio_mem_nhds hneg)).and self_mem_nhdsWithin).exists
  have hdiff_pos : 0 < t - z := sub_pos.mpr ht_gt
  simp only [slope, vsub_eq_sub, smul_eq_mul] at ht_slope
  have hnum_neg : ℓ t - ℓ z < 0 := by
    have : (t - z) * ((t - z)⁻¹ * (ℓ t - ℓ z)) < 0 := mul_neg_of_pos_of_neg hdiff_pos ht_slope
    rwa [mul_inv_cancel_left₀ hdiff_pos.ne'] at this
  linarith [hmono hz.le (hz.le.trans ht_gt.le) ht_gt]

private lemma sum_update_two {m : ℕ} (f g : Fin m → ℝ) {k j : Fin m} (hkj : k ≠ j)
    (hrest : ∀ i, i ≠ k → i ≠ j → f i = g i) :
    ∑ i : Fin m, f i - (f k + f j) = ∑ i : Fin m, g i - (g k + g j) := by
  have split_sum : ∀ h : Fin m → ℝ,
      ∑ i : Fin m, h i = h k + (h j + ∑ i ∈ (Finset.univ.erase k).erase j, h i) := fun h ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩)]
  have h_eq : ∑ i ∈ (Finset.univ.erase k).erase j, f i =
      ∑ i ∈ (Finset.univ.erase k).erase j, g i :=
    Finset.sum_congr rfl fun i hi ↦ hrest i
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [split_sum f, split_sum g, h_eq]; ring

/-- Every synapses optimum of a parallel damage network lies in $\mathrm{int}\mathbb{S}^{m-1}$. -/
theorem mem_simplexInterior_of_isSynapsesOptimum {m : ℕ} {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) {x : Fin m → ℝ} (hx : IsSynapsesOptimum L x) :
    x ∈ simplexInterior m := by
  obtain ⟨hxS, hmin⟩ := isSynapsesOptimum_iff.mp hx
  obtain ⟨hx0, hxsum⟩ := mem_simplexSet_iff.mp hxS
  rw [mem_simplexInterior_iff]; refine ⟨fun k ↦ ?_, hxsum⟩
  by_contra hnot; push Not at hnot
  have hxk0 : x k = 0 := le_antisymm hnot (hx0 k)
  obtain ⟨j, hxj_pos⟩ : ∃ j : Fin m, 0 < x j := by
    by_contra hall; push Not at hall
    have hall0 : ∀ i : Fin m, x i = 0 := fun i ↦ le_antisymm (hall i) (hx0 i)
    simp [hall0] at hxsum
  have hkj : k ≠ j := by intro h_eq; subst h_eq; linarith
  have hLk := isParallelDamageNetwork_iff.mp hL k
  have hLj := isParallelDamageNetwork_iff.mp hL j
  set d : ℝ := deriv (L j) (x j)
  have hderiv_j0 : HasDerivAt (L j) d (x j - 0) := by
    rw [sub_zero]; exact hasDerivAt_damage_of_pos hLj hxj_pos
  have hderiv_shift : HasDerivAt (fun t : ℝ ↦ x j - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (x j)
  have hderiv_prod_j : HasDerivAt (fun t : ℝ ↦ (x j - t) * L j (x j - t))
      ((-1) * L j (x j) + x j * (d * (-1))) 0 := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ L j (x j - t)) (d * (-1)) 0 := by
      simpa [Function.comp_def] using hderiv_j0.comp (0 : ℝ) hderiv_shift
    have hmul := hderiv_shift.mul hcomp; rw [sub_zero] at hmul; exact hmul
  set φ : ℝ → ℝ := fun t ↦ t * L k t + (x j - t) * L j (x j - t) - x j * L j (x j)
  set c : ℝ := -(L j (x j) + x j * d)
  have hc_neg : c < 0 := by
    have hpos_sum : 0 < L j (x j) + x j * d :=
      add_pos_of_pos_of_nonneg (damage_pos_of_pos hLj hxj_pos)
        (mul_nonneg hxj_pos.le (deriv_damage_nonneg_of_pos hLj hxj_pos))
    linarith
  have hderiv_φ : HasDerivWithinAt φ c (Set.Ici 0) 0 := by
    have hc_eq : 0 + ((-1) * L j (x j) + x j * (d * (-1))) - 0 = c := by simp only [c]; ring
    rw [← hc_eq]
    exact ((hasDerivWithinAt_mul_damage_zero hLk).add
      (hderiv_prod_j.hasDerivWithinAt (s := Set.Ici 0))).sub
      (hasDerivWithinAt_const 0 (Set.Ici 0) (x j * L j (x j)))
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv_φ
  have hslope_oi : Tendsto (slope φ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) :=
    hderiv_φ.mono_left (nhdsWithin_mono 0 fun t ht ↦ ⟨le_of_lt ht, ne_of_gt ht⟩)
  have hev_lt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < x j :=
    nhdsWithin_le_nhds (Iio_mem_nhds hxj_pos)
  obtain ⟨t, ht_slope, ht_lt, ht_pos⟩ :=
    ((hslope_oi.eventually (Iio_mem_nhds hc_neg)).and (hev_lt.and self_mem_nhdsWithin)).exists
  have hφt_neg : φ t < 0 := by
    have hφ0 : φ 0 = 0 := by simp [φ]
    simp only [slope, hφ0, vsub_eq_sub, sub_zero, smul_eq_mul] at ht_slope
    have : t * (t⁻¹ * φ t) < 0 := mul_neg_of_pos_of_neg ht_pos ht_slope
    rwa [mul_inv_cancel_left₀ ht_pos.ne'] at this
  set y : Fin m → ℝ := Function.update (Function.update x j (x j - t)) k t
  have hy_mem : y ∈ simplexSet m := by
    rw [mem_simplexSet_iff]; refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hik : i = k
      · rw [hik]; simp [y, ht_pos.le]
      · by_cases hij : i = j
        · rw [hij]; simp [y, hkj.symm, sub_nonneg.mpr ht_lt.le]
        · simp [y, hik, hij, hx0 i]
    · have hsp := sum_update_two y x hkj fun i hik hij ↦ by simp [y, hik, hij]
      have hyk_val : y k = t := by simp [y]
      have hyj_val : y j = x j - t := by simp [y, hkj.symm]
      linarith [hsp, hyk_val, hyj_val, hxk0, hxsum]
  have hdiff_cd : cumulativeDamage L y - cumulativeDamage L x = φ t := by
    rw [cumulativeDamage_def, cumulativeDamage_def]
    have hsp := sum_update_two (fun i ↦ y i * L i (y i)) (fun i ↦ x i * L i (x i)) hkj
      fun i hik hij ↦ by simp [y, hik, hij]
    have hyk_val : y k = t := by simp [y]
    have hyj_val : y j = x j - t := by simp [y, hkj.symm]
    rw [hyk_val, hyj_val, hxk0] at hsp; simp only [φ, zero_mul] at hsp ⊢; linarith
  linarith [hmin y hy_mem]

/-- The unique synapses optimum $\mathbf{x}^{(\mathbf{so})}$ of a parallel damage network
(defaulting to `0` off `IsParallelDamageNetwork`). -/
noncomputable def synapsesOptimum {m : ℕ} [NeZero m] (L : Fin m → ℝ → ℝ) : Fin m → ℝ := by
  classical
  exact if hL : IsParallelDamageNetwork L then
    Classical.choose (existsUnique_synapsesOptimum hL)
  else 0

/-- `synapsesOptimum L` satisfies `IsSynapsesOptimum L`. -/
theorem synapsesOptimum_spec {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) :
    IsSynapsesOptimum L (synapsesOptimum L) := by
  unfold synapsesOptimum; split_ifs
  exact (Classical.choose_spec (existsUnique_synapsesOptimum hL)).1

/-- `synapsesOptimum L` lies in `simplexInterior m`. -/
theorem synapsesOptimum_mem_simplexInterior {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) :
    synapsesOptimum L ∈ simplexInterior m :=
  mem_simplexInterior_of_isSynapsesOptimum hL (synapsesOptimum_spec hL)

/-- Any synapses optimum equals `synapsesOptimum L`. -/
theorem eq_synapsesOptimum_of_isSynapsesOptimum {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) {x : Fin m → ℝ} (hx : IsSynapsesOptimum L x) :
    x = synapsesOptimum L := by
  unfold synapsesOptimum; split_ifs
  exact (Classical.choose_spec (existsUnique_synapsesOptimum hL)).2 x hx

/-! ### 3. Price of Cognition -/

/-- The Price of Cognition $\mathbf{PoC}(\mathbf{L}_m) :=
\frac{\mathbf{CD}(\mathbf{x}^{(\mathbf{ne})})}{\mathbf{CD}(\mathbf{x}^{(\mathbf{so})})}$. -/
noncomputable def priceOfCognition {m : ℕ} [NeZero m] (L : Fin m → ℝ → ℝ) : ℝ :=
  cumulativeDamage L (neuropeptideEquilibrium L) / cumulativeDamage L (synapsesOptimum L)

/-- Unfolding lemma for `priceOfCognition`. -/
theorem priceOfCognition_def {m : ℕ} [NeZero m] (L : Fin m → ℝ → ℝ) :
    priceOfCognition L =
      cumulativeDamage L (neuropeptideEquilibrium L) / cumulativeDamage L (synapsesOptimum L) := by
  unfold priceOfCognition; rfl

/-- Cumulative damage at $\mathbf{x}^{(\mathbf{so})}$ is strictly positive. -/
theorem cumulativeDamage_synapsesOptimum_pos {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) :
    0 < cumulativeDamage L (synapsesOptimum L) := by
  rw [cumulativeDamage_def]
  have hx := (mem_simplexInterior_iff.mp (synapsesOptimum_mem_simplexInterior hL)).1
  exact Finset.sum_pos (fun i _ ↦
    mul_pos (hx i) (damage_pos_of_pos (isParallelDamageNetwork_iff.mp hL i) (hx i)))
    Finset.univ_nonempty

/-- The Price of Cognition always satisfies $\mathbf{PoC}(\mathbf{L}_m) \ge 1$. -/
theorem one_le_priceOfCognition {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) :
    1 ≤ priceOfCognition L := by
  rw [priceOfCognition_def]
  exact (one_le_div (cumulativeDamage_synapsesOptimum_pos hL)).mpr
    ((isSynapsesOptimum_iff.mp (synapsesOptimum_spec hL)).2 (neuropeptideEquilibrium L)
      (isNeuropeptideEquilibrium_iff.mp (neuropeptideEquilibrium_spec hL)).1)

/-- $\mathbf{PoC}(\mathbf{L}_m) = 1$ iff $\mathbf{x}^{(\mathbf{ne})} =
\mathbf{x}^{(\mathbf{so})}$. -/
theorem priceOfCognition_eq_one_iff {m : ℕ} [NeZero m] {L : Fin m → ℝ → ℝ}
    (hL : IsParallelDamageNetwork L) :
    priceOfCognition L = 1 ↔ neuropeptideEquilibrium L = synapsesOptimum L := by
  have hpos := cumulativeDamage_synapsesOptimum_pos hL
  constructor
  · intro hpoc; rw [priceOfCognition_def, div_eq_one_iff_eq hpos.ne'] at hpoc
    exact eq_synapsesOptimum_of_isSynapsesOptimum hL
      (isSynapsesOptimum_iff.mpr ⟨(isNeuropeptideEquilibrium_iff.mp
        (neuropeptideEquilibrium_spec hL)).1, fun y hy ↦ by
          rw [hpoc]; exact (isSynapsesOptimum_iff.mp (synapsesOptimum_spec hL)).2 y hy⟩)
  · intro heq; rw [priceOfCognition_def, heq, div_self hpos.ne']

/-- $\mathbf{PoC}(\mathbf{L}_m) = 1$ iff $\mathbf{x}^{(\mathbf{ne})}$ is a
neurotransmitters-synapses optimum. -/
theorem priceOfCognition_eq_one_iff_isNeurotransmittersSynapsesOptimum {m : ℕ} [NeZero m]
    {L : Fin m → ℝ → ℝ} (hL : IsParallelDamageNetwork L) :
    priceOfCognition L = 1 ↔
      IsNeurotransmittersSynapsesOptimum L (neuropeptideEquilibrium L) := by
  rw [priceOfCognition_eq_one_iff hL, isNeurotransmittersSynapsesOptimum_iff]
  exact ⟨fun heq ↦ ⟨neuropeptideEquilibrium_spec hL, heq ▸ synapsesOptimum_spec hL⟩,
    fun ⟨_, hso⟩ ↦ eq_synapsesOptimum_of_isSynapsesOptimum hL hso⟩

/-! ### 4. Two Parallel Network Families with Unit Price of Cognition -/

/-- The scaled homogeneous network $\mathbf{\Phi}_m(\mathbf{x}) = (\ell(x_1/p_1), \dots,
\ell(x_m/p_m))$ associated with $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ is a parallel
damage network. -/
theorem isParallelDamageNetwork_scaledDamageNetwork {m : ℕ} {ℓ : ℝ → ℝ} {p : Fin m → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    IsParallelDamageNetwork (scaledDamageNetwork ℓ p) := by
  obtain ⟨hconv, hmono, hdiff, h0⟩ := isSynapticDamageFnOn_iff.mp hℓ
  have hp0 := (mem_simplexInterior_iff.mp hp).1
  rw [isParallelDamageNetwork_iff]; intro k; rw [isSynapticDamageFnOn_iff]
  have hpk : 0 < p k := hp0 k
  refine ⟨⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩, ?_, ?_, ?_⟩
  · simp only [scaledDamageNetwork_apply, smul_eq_mul]
    rw [show (a * x + b * y) / p k = a * (x / p k) + b * (y / p k) by ring]
    simpa [smul_eq_mul] using hconv.2 (div_nonneg hx hpk.le) (div_nonneg hy hpk.le) ha hb hab
  · intro x hx y hy hlt; simp only [scaledDamageNetwork_apply]
    exact hmono (div_nonneg hx hpk.le) (div_nonneg hy hpk.le) (div_lt_div_of_pos_right hlt hpk)
  · rw [show scaledDamageNetwork ℓ p k = fun z ↦ ℓ (z * (p k)⁻¹) from
      funext fun z ↦ by rw [scaledDamageNetwork_apply, div_eq_mul_inv]]
    have hlin : ContDiffOn ℝ 1 (fun z : ℝ ↦ z * (p k)⁻¹) (Set.Ici 0) := by fun_prop
    exact hdiff.comp hlin fun z hz ↦ mul_nonneg hz (inv_nonneg.mpr hpk.le)
  · simp [h0]

/-- $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ is a neuropeptide equilibrium of
$\mathbf{\Phi}_m$. -/
theorem isNeuropeptideEquilibrium_scaledDamageNetwork {m : ℕ} {ℓ : ℝ → ℝ} {p : Fin m → ℝ}
    (hp : p ∈ simplexInterior m) :
    IsNeuropeptideEquilibrium (scaledDamageNetwork ℓ p) p := by
  have hp0 := (mem_simplexInterior_iff.mp hp).1; rw [isNeuropeptideEquilibrium_iff]
  refine ⟨simplexInterior_subset_simplexSet m hp, fun i j ↦ ?_⟩
  simp [div_self (hp0 i).ne', div_self (hp0 j).ne']

/-- $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ is a synapses optimum of
$\mathbf{\Phi}_m$. -/
theorem isSynapsesOptimum_scaledDamageNetwork {m : ℕ} {ℓ : ℝ → ℝ} {p : Fin m → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    IsSynapsesOptimum (scaledDamageNetwork ℓ p) p := by
  obtain ⟨hp0, hpsum⟩ := mem_simplexInterior_iff.mp hp; rw [isSynapsesOptimum_iff]
  refine ⟨simplexInterior_subset_simplexSet m hp, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hxsum⟩ := mem_simplexSet_iff.mp hx
  have hjensen := (strictConvexOn_mul_damage hℓ).convexOn.map_sum_le
    (t := Finset.univ) (w := p) (p := fun i ↦ x i / p i)
    (fun i _ ↦ (hp0 i).le) hpsum (fun i _ ↦ div_nonneg (hx0 i) (hp0 i).le)
  simp only [smul_eq_mul] at hjensen; have harg : ∑ i : Fin m, p i * (x i / p i) = 1 :=
    (Finset.sum_congr rfl fun i _ ↦ mul_div_cancel₀ _ (hp0 i).ne').trans hxsum
  rw [harg, one_mul] at hjensen
  have hcd_p : cumulativeDamage (scaledDamageNetwork ℓ p) p = ℓ 1 := by
    rw [cumulativeDamage_def]
    calc ∑ i : Fin m, p i * scaledDamageNetwork ℓ p i (p i)
      _ = ∑ i : Fin m, p i * ℓ 1 := Finset.sum_congr rfl fun i _ ↦ by
          simp [div_self (hp0 i).ne']
      _ = (∑ i : Fin m, p i) * ℓ 1 := (Finset.sum_mul _ _ _).symm
      _ = ℓ 1 := by rw [hpsum, one_mul]
  have hcd_x : cumulativeDamage (scaledDamageNetwork ℓ p) x =
      ∑ i : Fin m, p i * ((x i / p i) * ℓ (x i / p i)) := by
    rw [cumulativeDamage_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [scaledDamageNetwork_apply]; rw [← mul_assoc, mul_div_cancel₀ _ (hp0 i).ne']
  rw [hcd_p, hcd_x]; exact hjensen

/-- $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ is a neurotransmitters-synapses optimum of
$\mathbf{\Phi}_m$. -/
theorem isNeurotransmittersSynapsesOptimum_scaledDamageNetwork {m : ℕ} {ℓ : ℝ → ℝ} {p : Fin m → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    IsNeurotransmittersSynapsesOptimum (scaledDamageNetwork ℓ p) p :=
  isNeurotransmittersSynapsesOptimum_iff.mpr ⟨isNeuropeptideEquilibrium_scaledDamageNetwork hp,
     isSynapsesOptimum_scaledDamageNetwork hp hℓ⟩

/-- For any $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ and synaptic damage function $\ell$,
the scaled homogeneous network achieves $\mathbf{PoC}(\mathbf{\Phi}_m) = 1$. -/
theorem priceOfCognition_scaledDamageNetwork {m : ℕ} [NeZero m] {ℓ : ℝ → ℝ} {p : Fin m → ℝ}
    (hp : p ∈ simplexInterior m) (hℓ : IsSynapticDamageFnOn (Set.Ici 0) ℓ) :
    priceOfCognition (scaledDamageNetwork ℓ p) = 1 := by
  have hL := isParallelDamageNetwork_scaledDamageNetwork hp hℓ
  have hne := eq_neuropeptideEquilibrium_of_isNeuropeptideEquilibrium hL
    (isNeuropeptideEquilibrium_scaledDamageNetwork hp)
  have hso := eq_synapsesOptimum_of_isSynapsesOptimum hL
    (isSynapsesOptimum_scaledDamageNetwork hp hℓ)
  exact (priceOfCognition_eq_one_iff hL).mpr (hne.symm.trans hso)

private lemma sum_Icc_two_eq_one (n : ℕ) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 2 (n + 1), (((k : ℝ) - 1) / (k : ℝ)) * c k =
      ∑ k ∈ Finset.Icc 1 (n + 1), (((k : ℝ) - 1) / (k : ℝ)) * c k := by
  have herase : (Finset.Icc 1 (n + 1)).erase 1 = Finset.Icc 2 (n + 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← herase, ← Finset.add_sum_erase _ _ (by simp : (1 : ℕ) ∈ Finset.Icc 1 (n + 1))]; simp

/-- At $\mathbf{x} = \mathbf{p}$, each link of the heterogeneous polynomial network has unit
damage $\ell_i(p_i) = 1$. -/
theorem polyDamageNetwork_at_target {m : ℕ} {p : Fin m → ℝ} {a : Fin m → ℕ → ℝ}
    (hp : p ∈ simplexInterior m)
    (ha_sum : ∀ i, ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k = 1) (i : Fin m) :
    polyDamageNetwork p a i (p i) = 1 := by
  have hpi : p i ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 i).ne'
  rw [polyDamageNetwork_apply, sum_Icc_two_eq_one]
  have h1 : ∑ k ∈ Finset.Icc 1 (i.val + 1), (a i k / (k : ℝ)) * (p i / p i) ^ k =
      ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k / (k : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [div_self hpi]
  rw [h1, ← Finset.sum_add_distrib]
  calc ∑ k ∈ Finset.Icc 1 (i.val + 1), (a i k / (k : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * a i k)
    _ = ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        field_simp [hk0]; ring
    _ = 1 := ha_sum i

/-- $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ is a neuropeptide equilibrium of the
heterogeneous polynomial damage network. -/
theorem isNeuropeptideEquilibrium_polyDamageNetwork {m : ℕ} {p : Fin m → ℝ} {a : Fin m → ℕ → ℝ}
    (hp : p ∈ simplexInterior m)
    (ha_sum : ∀ i, ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k = 1) :
    IsNeuropeptideEquilibrium (polyDamageNetwork p a) p := by
  rw [isNeuropeptideEquilibrium_iff]
  refine ⟨simplexInterior_subset_simplexSet m hp, fun i j ↦ ?_⟩
  rw [polyDamageNetwork_at_target hp ha_sum i, polyDamageNetwork_at_target hp ha_sum j]

private lemma strictMonoOn_poly_pos_coeffs {n : ℕ} {pi : ℝ} (hpi : 0 < pi) {w : ℕ → ℝ}
    (hw : ∀ k ∈ Finset.Icc 1 (n + 1), 0 < w k) (C : ℝ) :
    StrictMonoOn (fun z ↦ (∑ k ∈ Finset.Icc 1 (n + 1), w k * (z / pi) ^ k) + C) (Set.Ici 0) := by
  intro z₁ hz₁ z₂ hz₂ hlt; dsimp only
  have hsum_lt : ∑ k ∈ Finset.Icc 1 (n + 1), w k * (z₁ / pi) ^ k <
      ∑ k ∈ Finset.Icc 1 (n + 1), w k * (z₂ / pi) ^ k := by
    refine Finset.sum_lt_sum_of_nonempty ⟨1, by simp⟩ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (div_lt_div_of_pos_right hlt hpi) (div_nonneg hz₁ hpi.le) (by omega))
      (hw k hk)
  gcongr

private lemma strictMonoOn_polyDamageNetwork {m : ℕ} {p : Fin m → ℝ} {a : Fin m → ℕ → ℝ}
    (hp : p ∈ simplexInterior m)
    (ha_pos : ∀ i, ∀ k ∈ Finset.Icc 1 (i.val + 1), 0 < a i k) (i : Fin m) :
    StrictMonoOn (polyDamageNetwork p a i) (Set.Ici 0) := by
  rw [show polyDamageNetwork p a i = fun z ↦
      (∑ k ∈ Finset.Icc 1 (i.val + 1), (a i k / (k : ℝ)) * (z / p i) ^ k) +
        ∑ k ∈ Finset.Icc 2 (i.val + 1), (((k : ℝ) - 1) / (k : ℝ)) * a i k from
    funext (polyDamageNetwork_apply p a i)]
  exact strictMonoOn_poly_pos_coeffs ((mem_simplexInterior_iff.mp hp).1 i)
    (fun k hk ↦ div_pos (ha_pos i k hk)
      (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega))) _

/-- $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ is the unique neuropeptide equilibrium of the
heterogeneous polynomial damage network. -/
theorem unique_isNeuropeptideEquilibrium_polyDamageNetwork {m : ℕ} {p : Fin m → ℝ}
    {a : Fin m → ℕ → ℝ} (hp : p ∈ simplexInterior m)
    (ha_pos : ∀ i, ∀ k ∈ Finset.Icc 1 (i.val + 1), 0 < a i k)
    (ha_sum : ∀ i, ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k = 1)
    {x : Fin m → ℝ} (hx : IsNeuropeptideEquilibrium (polyDamageNetwork p a) x) :
    x = p := by
  obtain ⟨hxS, heq⟩ := isNeuropeptideEquilibrium_iff.mp hx
  obtain ⟨hx0, hxsum⟩ := mem_simplexSet_iff.mp hxS
  obtain ⟨hp0, hpsum⟩ := mem_simplexInterior_iff.mp hp
  by_contra hne
  obtain ⟨i, hi_lt⟩ : ∃ i, x i < p i := by
    by_contra hall; push Not at hall
    apply hne; ext i; by_contra hne_i
    linarith [Finset.sum_lt_sum (fun k _ ↦ hall k)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hall i) (Ne.symm hne_i)⟩]
  obtain ⟨j, hj_gt⟩ : ∃ j, p j < x j := by
    by_contra hall; push Not at hall
    apply hne; ext j; by_contra hne_j
    linarith [Finset.sum_lt_sum (fun k _ ↦ hall k)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hall j) hne_j⟩]
  have hLi : polyDamageNetwork p a i (x i) < 1 := by
    rw [← polyDamageNetwork_at_target hp ha_sum i]
    exact strictMonoOn_polyDamageNetwork hp ha_pos i (hx0 i) (hp0 i).le hi_lt
  have hLj : 1 < polyDamageNetwork p a j (x j) := by
    rw [← polyDamageNetwork_at_target hp ha_sum j]
    exact strictMonoOn_polyDamageNetwork hp ha_pos j (hp0 j).le (hx0 j) hj_gt
  linarith [heq i j]

private noncomputable def polyDerivMul {m : ℕ} (p : Fin m → ℝ) (a : Fin m → ℕ → ℝ)
    (i : Fin m) (z : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 (i.val + 1), (((k : ℝ) + 1) / (k : ℝ)) * a i k * (z / p i) ^ k) +
    ∑ k ∈ Finset.Icc 2 (i.val + 1), (((k : ℝ) - 1) / (k : ℝ)) * a i k

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) (z : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) z) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_mul_polyDamageNetwork {m : ℕ} {p : Fin m → ℝ} {a : Fin m → ℕ → ℝ}
    (hp : p ∈ simplexInterior m) (i : Fin m) (z : ℝ) :
    HasDerivAt (fun t ↦ t * polyDamageNetwork p a i t) (polyDerivMul p a i z) z := by
  have hpi : p i ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 i).ne'
  set c_const : ℝ := ∑ k ∈ Finset.Icc 2 (i.val + 1), (((k : ℝ) - 1) / (k : ℝ)) * a i k
  have hfun : (fun t : ℝ ↦ t * polyDamageNetwork p a i t) =
      fun t ↦ (∑ k ∈ Finset.Icc 1 (i.val + 1),
        (a i k / ((k : ℝ) * (p i) ^ k)) * t ^ (k + 1)) + c_const * t := by
    ext t; rw [polyDamageNetwork_apply, mul_add, Finset.sum_mul]; congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr (s₁ := Finset.Icc 1 (i.val + 1)) (s₂ := Finset.Icc 1 (i.val + 1))
        (f := fun k ↦ t * (a i k / (k : ℝ) * (t / p i) ^ k))
        (g := fun k ↦ a i k / ((k : ℝ) * (p i) ^ k) * t ^ (k + 1)) rfl fun k _ ↦ ?_
      rw [div_pow, pow_succ']; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]; have hsum := hasDerivAt_finset_sum (Finset.Icc 1 (i.val + 1))
    (fun k t ↦ (a i k / ((k : ℝ) * (p i) ^ k)) * t ^ (k + 1))
    (fun k ↦ (((k : ℝ) + 1) / (k : ℝ)) * a i k * (z / p i) ^ k) z fun k hk ↦ by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      have hd := (hasDerivAt_pow (k + 1) z).const_mul (a i k / ((k : ℝ) * (p i) ^ k))
      simp only [Nat.add_sub_cancel] at hd
      have heq_val : (a i k / ((k : ℝ) * (p i) ^ k)) * (((k + 1 : ℕ) : ℝ) * z ^ k) =
          (((k : ℝ) + 1) / (k : ℝ)) * a i k * (z / p i) ^ k := by
        rw [Nat.cast_add, Nat.cast_one, div_pow]; field_simp [hk0, hpi]
      rwa [heq_val] at hd
  exact hsum.add (by simpa using (hasDerivAt_id z).const_mul c_const)

private lemma polyDerivMul_at_target {m : ℕ} {p : Fin m → ℝ} {a : Fin m → ℕ → ℝ}
    (hp : p ∈ simplexInterior m)
    (ha_sum : ∀ i, ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k = 1) (i : Fin m) :
    polyDerivMul p a i (p i) = 2 := by
  have hpi : p i ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 i).ne'
  rw [polyDerivMul, sum_Icc_two_eq_one]; have h1 : ∑ k ∈ Finset.Icc 1 (i.val + 1),
      (((k : ℝ) + 1) / (k : ℝ)) * a i k * (p i / p i) ^ k =
      ∑ k ∈ Finset.Icc 1 (i.val + 1), (((k : ℝ) + 1) / (k : ℝ)) * a i k :=
    Finset.sum_congr rfl fun k _ ↦ by simp [div_self hpi]
  rw [h1, ← Finset.sum_add_distrib]
  calc ∑ k ∈ Finset.Icc 1 (i.val + 1),
          ((((k : ℝ) + 1) / (k : ℝ)) * a i k + (((k : ℝ) - 1) / (k : ℝ)) * a i k)
    _ = ∑ k ∈ Finset.Icc 1 (i.val + 1), 2 * a i k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        field_simp [hk0]; ring
    _ = 2 * ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k := (Finset.mul_sum _ _ _).symm
    _ = 2 := by rw [ha_sum i, mul_one]

private lemma strictMonoOn_polyDerivMul {m : ℕ} {p : Fin m → ℝ} {a : Fin m → ℕ → ℝ}
    (hp : p ∈ simplexInterior m)
    (ha_pos : ∀ i, ∀ k ∈ Finset.Icc 1 (i.val + 1), 0 < a i k) (i : Fin m) :
    StrictMonoOn (polyDerivMul p a i) (Set.Ici 0) :=
  strictMonoOn_poly_pos_coeffs ((mem_simplexInterior_iff.mp hp).1 i) (fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    exact mul_pos (div_pos (by linarith) hk_pos) (ha_pos i k hk)) _

private lemma poly_tangent_bound {m : ℕ} {p : Fin m → ℝ} {a : Fin m → ℕ → ℝ}
    (hp : p ∈ simplexInterior m)
    (ha_pos : ∀ i, ∀ k ∈ Finset.Icc 1 (i.val + 1), 0 < a i k)
    (ha_sum : ∀ i, ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k = 1)
    (i : Fin m) {z : ℝ} (hz : 0 ≤ z) :
    p i * polyDamageNetwork p a i (p i) + 2 * (z - p i) ≤ z * polyDamageNetwork p a i z ∧
      (z ≠ p i → p i * polyDamageNetwork p a i (p i) + 2 * (z - p i) <
        z * polyDamageNetwork p a i z) := by
  have hpi : 0 < p i := (mem_simplexInterior_iff.mp hp).1 i
  have hderiv := hasDerivAt_mul_polyDamageNetwork (a := a) hp i
  have hcont : Continuous (fun s ↦ s * polyDamageNetwork p a i s) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hmono := strictMonoOn_polyDerivMul hp ha_pos i
  have hval2 := polyDerivMul_at_target hp ha_sum i
  rcases lt_trichotomy z (p i) with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ s * polyDamageNetwork p a i s)
      (polyDerivMul p a i) hlt hcont.continuousOn fun t _ ↦ hderiv t
    have hc_lt2 : polyDerivMul p a i c < 2 :=
      hval2 ▸ hmono (hz.trans hc_mem.1.le) hpi.le hc_mem.2
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc_eq
    have hstrict : p i * polyDamageNetwork p a i (p i) + 2 * (z - p i) <
        z * polyDamageNetwork p a i z := by
      have := mul_lt_mul_of_pos_right hc_lt2 (sub_pos.mpr hlt); linarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  · simp
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ s * polyDamageNetwork p a i s)
      (polyDerivMul p a i) hgt hcont.continuousOn fun t _ ↦ hderiv t
    have h2_lt_c : 2 < polyDerivMul p a i c :=
      hval2 ▸ hmono hpi.le (hpi.le.trans hc_mem.1.le) hc_mem.1
    rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hc_eq
    have hstrict : p i * polyDamageNetwork p a i (p i) + 2 * (z - p i) <
        z * polyDamageNetwork p a i z := by
      have := mul_lt_mul_of_pos_right h2_lt_c (sub_pos.mpr hgt); linarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ is a synapses optimum of the heterogeneous
polynomial damage network. -/
theorem isSynapsesOptimum_polyDamageNetwork {m : ℕ} {p : Fin m → ℝ} {a : Fin m → ℕ → ℝ}
    (hp : p ∈ simplexInterior m)
    (ha_pos : ∀ i, ∀ k ∈ Finset.Icc 1 (i.val + 1), 0 < a i k)
    (ha_sum : ∀ i, ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k = 1) :
    IsSynapsesOptimum (polyDamageNetwork p a) p := by
  have hpsum := (mem_simplexInterior_iff.mp hp).2; rw [isSynapsesOptimum_iff]
  refine ⟨simplexInterior_subset_simplexSet m hp, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hxsum⟩ := mem_simplexSet_iff.mp hx
  rw [cumulativeDamage_def, cumulativeDamage_def]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (poly_tangent_bound hp ha_pos ha_sum i (hx0 i)).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hxsum, hpsum] at hsum
  linarith

/-- $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ is the unique synapses optimum of the
heterogeneous polynomial damage network. -/
theorem unique_isSynapsesOptimum_polyDamageNetwork {m : ℕ} {p : Fin m → ℝ} {a : Fin m → ℕ → ℝ}
    (hp : p ∈ simplexInterior m)
    (ha_pos : ∀ i, ∀ k ∈ Finset.Icc 1 (i.val + 1), 0 < a i k)
    (ha_sum : ∀ i, ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k = 1)
    {x : Fin m → ℝ} (hx : IsSynapsesOptimum (polyDamageNetwork p a) x) :
    x = p := by
  obtain ⟨hxS, hmin⟩ := isSynapsesOptimum_iff.mp hx
  obtain ⟨hx0, hxsum⟩ := mem_simplexSet_iff.mp hxS
  have hpsum := (mem_simplexInterior_iff.mp hp).2
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hsum_lt := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ ↦ (poly_tangent_bound hp ha_pos ha_sum i (hx0 i)).1)
    ⟨i₀, Finset.mem_univ i₀, (poly_tangent_bound hp ha_pos ha_sum i₀ (hx0 i₀)).2 hi₀⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hxsum, hpsum] at hsum_lt
  have hle := hmin p (simplexInterior_subset_simplexSet m hp)
  rw [cumulativeDamage_def, cumulativeDamage_def] at hle; linarith

/-- $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$ is a neurotransmitters-synapses optimum of the
heterogeneous polynomial damage network. -/
theorem isNeurotransmittersSynapsesOptimum_polyDamageNetwork {m : ℕ} {p : Fin m → ℝ}
    {a : Fin m → ℕ → ℝ} (hp : p ∈ simplexInterior m)
    (ha_pos : ∀ i, ∀ k ∈ Finset.Icc 1 (i.val + 1), 0 < a i k)
    (ha_sum : ∀ i, ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k = 1) :
    IsNeurotransmittersSynapsesOptimum (polyDamageNetwork p a) p :=
  isNeurotransmittersSynapsesOptimum_iff.mpr
    ⟨isNeuropeptideEquilibrium_polyDamageNetwork hp ha_sum,
     isSynapsesOptimum_polyDamageNetwork hp ha_pos ha_sum⟩

/-- Cumulative damage at the equilibrium-optimum $\mathbf{p}$ of the heterogeneous polynomial
network equals $1$. -/
theorem cumulativeDamage_polyDamageNetwork_at_target {m : ℕ} {p : Fin m → ℝ}
    {a : Fin m → ℕ → ℝ} (hp : p ∈ simplexInterior m)
    (ha_sum : ∀ i, ∑ k ∈ Finset.Icc 1 (i.val + 1), a i k = 1) :
    cumulativeDamage (polyDamageNetwork p a) p = 1 := by
  rw [cumulativeDamage_def]
  calc ∑ i : Fin m, p i * polyDamageNetwork p a i (p i)
    _ = ∑ i : Fin m, p i * 1 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [polyDamageNetwork_at_target hp ha_sum i]
    _ = ∑ i : Fin m, p i := by simp
    _ = 1 := (mem_simplexInterior_iff.mp hp).2

end Papers.arxiv_2406_06726
