/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ouyang, Jane Ye, Binbin Zhang, "New
   Second-Order Optimality Conditions for Directional Optimality of a General Set-Constrained
   Optimization Problem", arXiv:2404.17696, https://arxiv.org/abs/2404.17696, DOI:
   https://doi.org/10.1137/24m1657493. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17696.Defs

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Directional Second-Order Variational Geometry

Section 2.1 of Ouyang, Ye, and Zhang (`arXiv:2404.17696`): closedness, conic invariance,
zero-direction collapse, Equation (2.4), Proposition 2.2,
directional Clarke polarity (`[ye22, Prop 3]`), Proposition 2.3, and
Lemma 2.4.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.17696`, §2.1, lines 231–375).

## Formalization Notes

None; unnecessary closedness, basepoint, or tangency assumptions from the source statements are
omitted where the results hold unconditionally.
-/

public section

open Filter Set VariationalAnalysis Optimization
open scoped Topology NNReal ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2404_17696

private lemma exists_strictMono_of_forall {P : ℕ → ℕ → Prop} (h : ∀ m N : ℕ, ∃ k ≥ N, P m k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m (φ m) := by
  let φ : ℕ → ℕ := Nat.rec (h 0 0).choose fun m prev ↦ (h (m + 1) (prev + 1)).choose
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ (h (m + 1) (φ m + 1)).choose_spec.1, fun m ↦ ?_⟩
  cases m with
  | zero => exact (h 0 0).choose_spec.2
  | succ k => exact (h (k + 1) (φ k + 1)).choose_spec.2

private lemma exists_seq_norm_sub_lt {E : Type*} [NormedAddCommGroup E] {A : Set E} {v : E}
    (hv : v ∈ closure A) :
    ∃ u : ℕ → E, (∀ n, u n ∈ A) ∧ ∀ n, ‖u n - v‖ < 1 / ((n : ℝ) + 1) := by
  choose u hu hd using fun n : ℕ ↦ show ∃ u ∈ A, ‖u - v‖ < 1 / ((n : ℝ) + 1) from by
    rcases Metric.mem_closure_iff.1 hv (1 / ((n : ℝ) + 1)) (by positivity) with ⟨u, hu, hd⟩
    exact ⟨u, hu, by simpa only [dist_eq_norm'] using hd⟩
  exact ⟨u, hu, hd⟩

private lemma tendsto_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] {u : ℕ → E} {v : E}
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hle : ∀ n, ‖u n - v‖ ≤ b n) :
    Tendsto u atTop (𝓝 v) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hle hb

private lemma tendsto_sqrt_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k ↦ Real.sqrt (u k)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hu

private lemma inv_mul_norm_le_sqrt {E : Type*} [NormedAddCommGroup E] (u : E) {r : ℝ}
    (hr : Real.sqrt ‖u‖ ≤ r) : r⁻¹ * ‖u‖ ≤ Real.sqrt ‖u‖ := by
  by_cases h0 : u = 0; · simp [h0]
  have hs : 0 < Real.sqrt ‖u‖ := Real.sqrt_pos.2 (norm_pos_iff.2 h0)
  calc r⁻¹ * ‖u‖ ≤ (Real.sqrt ‖u‖)⁻¹ * (Real.sqrt ‖u‖ * Real.sqrt ‖u‖) := by
        rw [Real.mul_self_sqrt (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hs hr) (norm_nonneg _)
    _ = Real.sqrt ‖u‖ := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

private lemma exists_pos_smul_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ (t : ℕ → ℝ) (d : ℕ → E), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto d atTop (𝓝 0) ∧ ∀ k, t k • d k = u k := by
  let t : ℕ → ℝ := fun k ↦ max (Real.sqrt ‖u k‖) (1 / ((k : ℝ) + 1))
  let d : ℕ → E := fun k ↦ (t k)⁻¹ • u k
  have ht_pos : ∀ k, 0 < t k := fun k ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hsqrt₀ := tendsto_sqrt_zero (by simpa using hu.norm)
  refine ⟨t, d, ht_pos, by simpa [t] using hsqrt₀.max tendsto_one_div_add_atTop_nhds_zero_nat,
    tendsto_of_norm_sub_le hsqrt₀ (fun k ↦ ?_),
    fun k ↦ by simp [d, smul_smul, mul_inv_cancel₀ (ht_pos k).ne']⟩
  simp only [sub_zero, d, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)]
  exact inv_mul_norm_le_sqrt (u k) (le_max_left _ _)

/-! ### Basic Properties of Directional Normal and Clarke Cones -/

section DirCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directional limiting normal cone $N_S(\bar x; d)$ is closed. -/
theorem isClosed_dirLimitingNormalCone (S : Set E) (xBar d : E) :
    IsClosed (dirLimitingNormalCone S xBar d) := by
  rw [← closure_subset_iff_isClosed]; intro v hv
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ₀ : Tendsto δ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  rcases exists_seq_norm_sub_lt hv with ⟨u, hu_mem, hu_dist⟩
  choose t dk vk ht_pos ht₀ hdk hvk hmem using fun n ↦ mem_dirLimitingNormalCone_iff.1 (hu_mem n)
  choose kn hkt hkd hkv using fun n : ℕ ↦ show ∃ k : ℕ,
      t n k < δ n ∧ ‖dk n k - d‖ < δ n ∧ ‖vk n k - u n‖ < δ n from
    have hδp : 0 < δ n := by dsimp [δ]; positivity
    (((ht₀ n).eventually (Iio_mem_nhds hδp)).and (((tendsto_iff_norm_sub_tendsto_zero.1
      (hdk n)).eventually (Iio_mem_nhds hδp)).and ((tendsto_iff_norm_sub_tendsto_zero.1
      (hvk n)).eventually (Iio_mem_nhds hδp)))).exists
  exact mem_dirLimitingNormalCone_iff.2 ⟨fun n ↦ t n (kn n), fun n ↦ dk n (kn n),
    fun n ↦ vk n (kn n), fun n ↦ ht_pos n (kn n),
    squeeze_zero (fun n ↦ (ht_pos n (kn n)).le) (fun n ↦ (hkt n).le) hδ₀,
    tendsto_of_norm_sub_le hδ₀ (fun n ↦ (hkd n).le),
    tendsto_of_norm_sub_le (b := fun n ↦ δ n + 1 / ((n : ℝ) + 1))
      (by simpa using hδ₀.add tendsto_one_div_add_atTop_nhds_zero_nat) (fun n ↦
        (norm_sub_le_norm_sub_add_norm_sub _ (u n) v).trans (add_le_add (hkv n).le (hu_dist n).le)),
    fun n ↦ hmem n (kn n)⟩

/-- The directional limiting normal cone $N_S(\bar x; d)$ is a cone. -/
theorem smul_mem_dirLimitingNormalCone {S : Set E} {xBar d v : E} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ dirLimitingNormalCone S xBar d) : c • v ∈ dirLimitingNormalCone S xBar d := by
  rcases mem_dirLimitingNormalCone_iff.1 hv with ⟨t, dk, vk, ht_pos, ht₀, hdk, hvk, hmem⟩
  exact mem_dirLimitingNormalCone_iff.2 ⟨t, dk, fun k ↦ c • vk k, ht_pos, ht₀, hdk,
    tendsto_const_nhds.smul hvk, fun k ↦ smul_mem_innerFrechetNormalCone hc (hmem k)⟩

/-- Every directional limiting normal is a limiting normal:
$N_S(\bar x; d) \subseteq N_S(\bar x)$. -/
theorem dirLimitingNormalCone_subset_innerLimitingNormalCone (S : Set E) (xBar d : E) :
    dirLimitingNormalCone S xBar d ⊆ innerLimitingNormalCone S xBar := by
  intro v hv; rcases mem_dirLimitingNormalCone_iff.1 hv with ⟨t, dk, vk, _, ht₀, hdk, hvk, hmem⟩
  rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_iff]
  exact ⟨fun k ↦ xBar + t k • dk k, fun k ↦ innerSL ℝ (vk k), hmem,
    by simpa using tendsto_const_nhds.add (ht₀.smul hdk),
    ((innerSL ℝ).continuous.tendsto v).comp hvk⟩

/-- In direction $d = 0$, $N_S(\bar x; 0) = N_S(\bar x)$. -/
theorem dirLimitingNormalCone_zero [CompleteSpace E] (S : Set E) (xBar : E) :
    dirLimitingNormalCone S xBar 0 = innerLimitingNormalCone S xBar := by
  refine subset_antisymm (dirLimitingNormalCone_subset_innerLimitingNormalCone S xBar 0) ?_
  intro v hv; rcases mem_innerLimitingNormalCone_iff_exists_seq.1 hv with ⟨xk, vk, _, hx₀, hvk, hm⟩
  rcases exists_pos_smul_tendsto_zero (by simpa using hx₀.sub_const xBar) with
    ⟨t, dk, ht_pos, ht₀, hdk₀, hbase⟩
  exact mem_dirLimitingNormalCone_iff.2 ⟨t, dk, vk, ht_pos, ht₀, hdk₀, hvk,
    fun k ↦ by rw [hbase k, add_sub_cancel]; exact hm k⟩

/-- If $d \notin T_S(\bar x)$, then $N_S(\bar x; d) = \emptyset$. -/
theorem dirLimitingNormalCone_eq_empty_of_notMem_posTangentConeAt {S : Set E} {xBar d : E}
    (hd : d ∉ posTangentConeAt S xBar) : dirLimitingNormalCone S xBar d = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro v hv
  rcases mem_dirLimitingNormalCone_iff.1 hv with ⟨t, dk, _, ht_pos, ht₀, hdk, _, hmem⟩
  exact hd (mem_posTangentConeAt_iff_exists_seq_pos.2 ⟨t, dk, ht_pos, ht₀, hdk,
    fun k ↦ (mem_innerFrechetNormalCone_iff_exists_pos.1 (hmem k)).1⟩)

/-- If $d \in T_S(\bar x)$, then $0 \in N_S(\bar x; d)$. -/
theorem zero_mem_dirLimitingNormalCone_of_mem_posTangentConeAt {S : Set E} {xBar d : E}
    (hd : d ∈ posTangentConeAt S xBar) : (0 : E) ∈ dirLimitingNormalCone S xBar d := by
  rcases mem_posTangentConeAt_iff_exists_seq_pos.1 hd with ⟨t, dk, ht_pos, ht₀, hdk, hmem⟩
  exact mem_dirLimitingNormalCone_iff.2 ⟨t, dk, fun _ ↦ 0, ht_pos, ht₀, hdk, tendsto_const_nhds,
    fun k ↦ zero_mem_innerFrechetNormalCone_iff.2 (hmem k)⟩

/-- $N_S(\bar x; d)$ is nonempty if and only if $d \in T_S(\bar x)$. -/
theorem dirLimitingNormalCone_nonempty_iff_mem_posTangentConeAt {S : Set E} {xBar d : E} :
    (dirLimitingNormalCone S xBar d).Nonempty ↔ d ∈ posTangentConeAt S xBar :=
  ⟨fun hne ↦ by
    by_contra hd; rw [dirLimitingNormalCone_eq_empty_of_notMem_posTangentConeAt hd] at hne
    exact hne.ne_empty rfl, fun hd ↦ ⟨0, zero_mem_dirLimitingNormalCone_of_mem_posTangentConeAt hd⟩⟩

/-- $N_S(\bar x; d) \subseteq N_S^c(\bar x; d)$. -/
theorem dirLimitingNormalCone_subset_dirClarkeNormalCone (S : Set E) (xBar d : E) :
    dirLimitingNormalCone S xBar d ⊆ dirClarkeNormalCone S xBar d := fun _ hv ↦
  dirClarkeNormalCone_def S xBar d ▸ subset_closure (subset_convexHull ℝ _ hv)

/-- The directional Clarke normal cone $N_S^c(\bar x; d)$ is closed. -/
theorem isClosed_dirClarkeNormalCone (S : Set E) (xBar d : E) :
    IsClosed (dirClarkeNormalCone S xBar d) :=
  dirClarkeNormalCone_def S xBar d ▸ isClosed_closure

/-- The directional Clarke normal cone $N_S^c(\bar x; d)$ is convex. -/
theorem convex_dirClarkeNormalCone (S : Set E) (xBar d : E) :
    Convex ℝ (dirClarkeNormalCone S xBar d) :=
  dirClarkeNormalCone_def S xBar d ▸ (convex_convexHull ℝ _).closure

/-- The directional Clarke normal cone $N_S^c(\bar x; d)$ is a cone. -/
theorem smul_mem_dirClarkeNormalCone {S : Set E} {xBar d v : E} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ dirClarkeNormalCone S xBar d) : c • v ∈ dirClarkeNormalCone S xBar d := by
  let H : Set E := {u : E | c • u ∈ convexHull ℝ (dirLimitingNormalCone S xBar d)}
  have hH : Convex ℝ H := fun x hx y hy a b ha hb hab ↦ by
    change c • (a • x + b • y) ∈ convexHull ℝ (dirLimitingNormalCone S xBar d)
    rw [smul_add, smul_comm c a x, smul_comm c b y]; exact convex_convexHull ℝ _ hx hy ha hb hab
  have hsub := convexHull_min (t := H)
    (fun u hu ↦ subset_convexHull ℝ _ (smul_mem_dirLimitingNormalCone hc hu)) hH
  rw [dirClarkeNormalCone_def] at hv
  exact closure_minimal (fun u hu ↦ dirClarkeNormalCone_def S xBar d ▸ subset_closure (hsub hu))
    ((isClosed_dirClarkeNormalCone S xBar d).preimage (continuous_const_smul c)) hv

/-- Zero always belongs to the directional Clarke tangent cone $\hat T_S(\bar x; d)$. -/
theorem zero_mem_dirClarkeTangentCone (S : Set E) (xBar d : E) :
    (0 : E) ∈ dirClarkeTangentCone S xBar d := by
  rw [mem_dirClarkeTangentCone_iff]
  exact fun _ _ _ _ _ hmem ↦ ⟨fun _ ↦ 0, tendsto_const_nhds,
    Eventually.of_forall fun k ↦ zero_mem_posTangentConeAt_of_mem (hmem k)⟩

end DirCones

/-! ### Asymptotic Second-Order Tangent Cone and Scaling -/

section AsympSecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Eventual-membership characterization of `asympSecondOrderTangentCone`. -/
theorem mem_asympSecondOrderTangentCone_iff_eventually {S : Set E} {xBar d w : E} :
    w ∈ asympSecondOrderTangentCone S xBar d ↔
      ∃ (t r : ℕ → ℝ) (wk : ℕ → E), (∀ k, 0 < t k) ∧ (∀ k, 0 < r k) ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun k ↦ t k / r k) atTop (𝓝 0) ∧ Tendsto wk atTop (𝓝 w) ∧
        ∀ᶠ k in atTop, xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • wk k ∈ S := by
  rw [mem_asympSecondOrderTangentCone_iff]
  refine ⟨fun ⟨t, r, wk, ht, hr, ht₀, hr₀, htr, hwk, hm⟩ ↦
      ⟨t, r, wk, ht, hr, ht₀, hr₀, htr, hwk, Eventually.of_forall hm⟩,
    fun ⟨t, r, wk, ht, hr, ht₀, hr₀, htr, hwk, hev⟩ ↦ ?_⟩
  rcases eventually_atTop.1 hev with ⟨K, hK⟩
  exact ⟨fun k ↦ t (k + K), fun k ↦ r (k + K), fun k ↦ wk (k + K), fun k ↦ ht (k + K),
    fun k ↦ hr (k + K), ht₀.comp (tendsto_add_atTop_nat K), hr₀.comp (tendsto_add_atTop_nat K),
    htr.comp (tendsto_add_atTop_nat K), hwk.comp (tendsto_add_atTop_nat K),
    fun k ↦ hK (k + K) (Nat.le_add_left K k)⟩

/-- First-order compatibility: if $w \in T_S''(\bar x; d)$, then $d \in T_S(\bar x)$. -/
theorem mem_posTangentConeAt_of_mem_asympSecondOrderTangentCone {S : Set E} {xBar d w : E}
    (hw : w ∈ asympSecondOrderTangentCone S xBar d) : d ∈ posTangentConeAt S xBar := by
  rcases mem_asympSecondOrderTangentCone_iff.1 hw with ⟨t, r, wk, ht_pos, _, ht₀, hr₀, _, hwk, hm⟩
  refine mem_posTangentConeAt_iff_exists_seq_pos.2 ⟨t, fun k ↦ d + ((1 / 2 : ℝ) * r k) • wk k,
    ht_pos, ht₀, by simpa using tendsto_const_nhds.add ((hr₀.const_mul (1 / 2 : ℝ)).smul hwk),
    fun k ↦ ?_⟩
  rw [show xBar + t k • (d + ((1 / 2 : ℝ) * r k) • wk k) =
      xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • wk k by
    rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring]; exact hm k

/-- The asymptotic second-order tangent cone $T_S''(\bar x; d)$ is closed. -/
theorem isClosed_asympSecondOrderTangentCone (S : Set E) (xBar d : E) :
    IsClosed (asympSecondOrderTangentCone S xBar d) := by
  rw [← closure_subset_iff_isClosed]; intro w hw
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ₀ : Tendsto δ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  rcases exists_seq_norm_sub_lt hw with ⟨u, hu_mem, hu_dist⟩
  choose t r wk ht_pos hr_pos ht₀ hr₀ htr hwk hmem using
    fun n ↦ mem_asympSecondOrderTangentCone_iff.1 (hu_mem n)
  choose kn hkt hkr hktr hkw using fun n : ℕ ↦ show ∃ k : ℕ,
      t n k < δ n ∧ r n k < δ n ∧ t n k / r n k < δ n ∧ ‖wk n k - u n‖ < δ n from
    have hδp : 0 < δ n := by dsimp [δ]; positivity
    (((ht₀ n).eventually (Iio_mem_nhds hδp)).and (((hr₀ n).eventually (Iio_mem_nhds hδp)).and
      (((htr n).eventually (Iio_mem_nhds hδp)).and
        ((tendsto_iff_norm_sub_tendsto_zero.1 (hwk n)).eventually (Iio_mem_nhds hδp))))).exists
  exact mem_asympSecondOrderTangentCone_iff.2 ⟨fun n ↦ t n (kn n), fun n ↦ r n (kn n),
    fun n ↦ wk n (kn n), fun n ↦ ht_pos n (kn n), fun n ↦ hr_pos n (kn n),
    squeeze_zero (fun n ↦ (ht_pos n (kn n)).le) (fun n ↦ (hkt n).le) hδ₀,
    squeeze_zero (fun n ↦ (hr_pos n (kn n)).le) (fun n ↦ (hkr n).le) hδ₀,
    squeeze_zero (fun n ↦ (div_pos (ht_pos n (kn n)) (hr_pos n (kn n))).le)
      (fun n ↦ (hktr n).le) hδ₀,
    tendsto_of_norm_sub_le (b := fun n ↦ δ n + 1 / ((n : ℝ) + 1))
      (by simpa using hδ₀.add tendsto_one_div_add_atTop_nhds_zero_nat) (fun n ↦
        (norm_sub_le_norm_sub_add_norm_sub _ (u n) w).trans (add_le_add (hkw n).le (hu_dist n).le)),
    fun n ↦ hmem n (kn n)⟩

/-- If $d \in T_S(\bar x)$, then $0 \in T_S''(\bar x; d)$. -/
theorem zero_mem_asympSecondOrderTangentCone {S : Set E} {xBar d : E}
    (hd : d ∈ posTangentConeAt S xBar) : (0 : E) ∈ asympSecondOrderTangentCone S xBar d := by
  rcases mem_posTangentConeAt_iff_exists_seq_pos.1 hd with ⟨t, dk, ht_pos, ht₀, hdk, hmem⟩
  let r : ℕ → ℝ := fun k ↦ max (Real.sqrt ‖dk k - d‖) (Real.sqrt (t k))
  let wk : ℕ → E := fun k ↦ (2 * (r k)⁻¹) • (dk k - d)
  have hr_pos : ∀ k, 0 < r k := fun k ↦
    lt_of_lt_of_le (Real.sqrt_pos.2 (ht_pos k)) (le_max_right _ _)
  have hsqrt_dk := tendsto_sqrt_zero (by simpa using (hdk.sub_const d).norm)
  have hsqrt_t := tendsto_sqrt_zero ht₀
  refine mem_asympSecondOrderTangentCone_iff.2 ⟨t, r, wk, ht_pos, hr_pos, ht₀,
    by simpa [r] using hsqrt_dk.max hsqrt_t,
    squeeze_zero (fun k ↦ (div_pos (ht_pos k) (hr_pos k)).le) (fun k ↦
      (div_le_div_of_nonneg_left (ht_pos k).le (Real.sqrt_pos.2 (ht_pos k))
        (le_max_right _ _)).trans_eq (by
          rw [div_eq_iff (Real.sqrt_pos.2 (ht_pos k)).ne', Real.mul_self_sqrt (ht_pos k).le]))
      hsqrt_t,
    tendsto_of_norm_sub_le (by simpa using hsqrt_dk.const_mul 2) (fun k ↦ by
      simp only [sub_zero, wk, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two
        (inv_nonneg.2 (hr_pos k).le)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (inv_mul_norm_le_sqrt _ (le_max_left _ _)) zero_le_two),
    fun k ↦ by
      rw [show xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • wk k = xBar + t k • dk k by
        simp only [wk, smul_smul]; rw [show (1 / 2 : ℝ) * t k * r k * (2 * (r k)⁻¹) = t k by
          field_simp [(hr_pos k).ne'], add_assoc, ← smul_add, add_sub_cancel]]
      exact hmem k⟩

/-- The asymptotic second-order tangent cone $T_S''(\bar x; d)$ is a cone. -/
theorem smul_mem_asympSecondOrderTangentCone {S : Set E} {xBar d w : E} {c : ℝ} (hc : 0 ≤ c)
    (hw : w ∈ asympSecondOrderTangentCone S xBar d) :
    c • w ∈ asympSecondOrderTangentCone S xBar d := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]
    exact zero_mem_asympSecondOrderTangentCone
      (mem_posTangentConeAt_of_mem_asympSecondOrderTangentCone hw)
  · rcases mem_asympSecondOrderTangentCone_iff.1 hw with
      ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk, hmem⟩
    refine mem_asympSecondOrderTangentCone_iff.2 ⟨t, fun k ↦ c⁻¹ * r k, fun k ↦ c • wk k,
      ht_pos, fun k ↦ mul_pos (inv_pos.2 hc_pos) (hr_pos k), ht₀,
      by simpa using hr₀.const_mul c⁻¹,
      by simpa using (htr.const_mul c).congr fun k ↦ by field_simp [hc_pos.ne'],
      tendsto_const_nhds.smul hwk, fun k ↦ ?_⟩
    rw [show xBar + t k • d + ((1 / 2 : ℝ) * t k * (c⁻¹ * r k)) • (c • wk k) =
        xBar + t k • d + ((1 / 2 : ℝ) * t k * r k) • wk k by
      rw [smul_smul]; congr 2; field_simp [hc_pos.ne']]; exact hmem k

/-- In direction $d = 0$, $T_S''(\bar x; 0) = T_S(\bar x)$. -/
@[simp]
theorem asympSecondOrderTangentCone_zero_eq_posTangentConeAt (S : Set E) (xBar : E) :
    asympSecondOrderTangentCone S xBar 0 = posTangentConeAt S xBar := by
  ext w; rw [mem_asympSecondOrderTangentCone_iff, mem_posTangentConeAt_iff_exists_seq_pos]
  refine ⟨fun ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, _, hwk, hm⟩ ↦ ⟨fun k ↦ (1 / 2 : ℝ) * t k * r k,
    wk, fun k ↦ mul_pos (mul_pos (by norm_num) (ht_pos k)) (hr_pos k),
    by simpa using (ht₀.const_mul (1 / 2 : ℝ)).mul hr₀, hwk, fun k ↦ by simpa using hm k⟩,
    fun ⟨s, wk, hs_pos, hs₀, hwk, hm⟩ ↦ ?_⟩
  let t : ℕ → ℝ := fun k ↦ (2 * s k) ^ ((2 : ℝ) / 3)
  let r : ℕ → ℝ := fun k ↦ (2 * s k) ^ ((1 : ℝ) / 3)
  have h2s_pos : ∀ k, 0 < 2 * s k := fun k ↦ by linarith [hs_pos k]
  have h2s₀ : Tendsto (fun k ↦ 2 * s k) atTop (𝓝 0) := by simpa using hs₀.const_mul 2
  have hr₀ : Tendsto r atTop (𝓝 0) := h2s₀.rpow_const_nhds_zero (by norm_num)
  refine ⟨t, r, wk, fun k ↦ Real.rpow_pos_of_pos (h2s_pos k) _,
    fun k ↦ Real.rpow_pos_of_pos (h2s_pos k) _, h2s₀.rpow_const_nhds_zero (by norm_num), hr₀,
    hr₀.congr (fun k ↦ by dsimp [r, t]; rw [← Real.rpow_sub (h2s_pos k)]; norm_num), hwk,
    fun k ↦ by rw [smul_zero, add_zero, show (1 / 2 : ℝ) * t k * r k = s k by
      dsimp [t, r]; rw [mul_assoc, ← Real.rpow_add (h2s_pos k)]; norm_num; ring]; exact hm k⟩

/-- Positive-scaling identity for $T_S^2$: $T_S^2(\bar x; t d) = t^2 T_S^2(\bar x; d)$ for
$t > 0$. -/
theorem secondOrderTangentSet_smul_pos (S : Set E) (xBar d : E) {t : ℝ} (ht : 0 < t) :
    secondOrderTangentSet S xBar (t • d) = (t ^ 2) • secondOrderTangentSet S xBar d := by
  ext w; rw [Set.mem_smul_set_iff_inv_smul_mem₀ (pow_ne_zero 2 ht.ne')]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have h1 := smul_sq_mem_secondOrderTangentSet_smul hw (inv_nonneg.2 ht.le)
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, inv_pow] at h1
  · have h1 := smul_sq_mem_secondOrderTangentSet_smul hw ht.le
    rwa [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 ht.ne'), one_smul] at h1

/-- Membership characterization for positive rescaling of $T_S^2$. -/
theorem mem_secondOrderTangentSet_smul_pos_iff {S : Set E} {xBar d w : E} {t : ℝ} (ht : 0 < t) :
    w ∈ secondOrderTangentSet S xBar (t • d) ↔ (t ^ 2)⁻¹ • w ∈ secondOrderTangentSet S xBar d := by
  rw [secondOrderTangentSet_smul_pos S xBar d ht,
    Set.mem_smul_set_iff_inv_smul_mem₀ (pow_ne_zero 2 ht.ne')]

private lemma asympSecondOrderTangentCone_smul_pos_subset {S : Set E} {xBar d : E} {t : ℝ}
    (ht : 0 < t) :
    asympSecondOrderTangentCone S xBar d ⊆ asympSecondOrderTangentCone S xBar (t • d) := by
  intro w hw; rcases mem_asympSecondOrderTangentCone_iff.1 hw with
    ⟨tk, rk, wk, htk_pos, hrk_pos, htk₀, hrk₀, htr, hwk, hmem⟩
  refine mem_asympSecondOrderTangentCone_iff.2 ⟨fun k ↦ t⁻¹ * tk k, fun k ↦ t * rk k, wk,
    fun k ↦ mul_pos (inv_pos.2 ht) (htk_pos k), fun k ↦ mul_pos ht (hrk_pos k),
    by simpa using htk₀.const_mul t⁻¹, by simpa using hrk₀.const_mul t,
    by simpa using (htr.const_mul (t ^ 2)⁻¹).congr fun k ↦ by ring, hwk, fun k ↦ ?_⟩
  rw [smul_smul, show t⁻¹ * tk k * t = tk k by field_simp [ht.ne'],
    show (1 / 2 : ℝ) * (t⁻¹ * tk k) * (t * rk k) = (1 / 2 : ℝ) * tk k * rk k by
      field_simp [ht.ne']]; exact hmem k

/-- Positive-scaling invariance for $T_S''$: $T_S''(\bar x; t d) = T_S''(\bar x; d)$ for
$t > 0$. -/
theorem asympSecondOrderTangentCone_smul_pos (S : Set E) (xBar d : E) {t : ℝ} (ht : 0 < t) :
    asympSecondOrderTangentCone S xBar (t • d) = asympSecondOrderTangentCone S xBar d := by
  refine subset_antisymm ?_ (asympSecondOrderTangentCone_smul_pos_subset ht)
  have hback := asympSecondOrderTangentCone_smul_pos_subset (S := S) (xBar := xBar) (d := t • d)
    (inv_pos.2 ht)
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hback

end AsympSecondOrder

private lemma mem_innerFrechetNormalCone_affine_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} {a : E} {c : ℝ} (hc : 0 < c) {w u : E} :
    u ∈ innerFrechetNormalCone {w' : E | a + c • w' ∈ S} w ↔
      u ∈ innerFrechetNormalCone S (a + c • w) := by
  simp only [mem_innerFrechetNormalCone_iff_exists_pos, mem_ofPred_eq]
  refine and_congr Iff.rfl ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨δ, hδ, hball⟩; refine ⟨c * δ, mul_pos hc hδ, fun y hy hnorm ↦ ?_⟩
    let w' : E := c⁻¹ • (y - a)
    have hdiff : w' - w = c⁻¹ • (y - (a + c • w)) := by
      simp [w', smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hc.ne']; abel
    have hineq := hball w' (by simpa [w', smul_smul, mul_inv_cancel₀ hc.ne'] using hy) (by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), ← div_eq_inv_mul,
        div_lt_iff₀ hc, mul_comm δ c]; exact hnorm)
    rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)] at hineq
    nlinarith [mul_le_mul_of_nonneg_left hineq hc.le,
      show c * (c⁻¹ * ‖y - (a + c • w)‖) = ‖y - (a + c • w)‖ by field_simp [hc.ne'],
      show c * (c⁻¹ * ⟪u, y - (a + c • w)⟫_ℝ) = ⟪u, y - (a + c • w)⟫_ℝ by field_simp [hc.ne']]
  · rcases h ε hε with ⟨δ, hδ, hball⟩; refine ⟨δ / c, div_pos hδ hc, fun w' hw' hnorm ↦ ?_⟩
    have hdiff : a + c • w' - (a + c • w) = c • (w' - w) := by rw [smul_sub]; abel
    have hineq := hball (a + c • w') hw' (by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hc.le, mul_comm]; exact (lt_div_iff₀ hc).1 hnorm)
    rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc.le] at hineq; nlinarith

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Nonemptiness of $T_S^2 \cup (T_S'' \setminus \{0\})$ -/

/-- For $d \in T_S(\bar x)$, the union
$T_S^2(\bar x; d) \cup (T_S''(\bar x; d) \setminus \{0\})$ is nonempty. -/
theorem secondOrderTangentSet_union_asymp_nonempty {S : Set E} {xBar d : E}
    (hd : d ∈ posTangentConeAt S xBar) :
    (secondOrderTangentSet S xBar d ∪ (asympSecondOrderTangentCone S xBar d \ {0})).Nonempty := by
  by_cases hd0 : d = 0
  · subst hd0; exact ⟨0, Or.inl (by rwa [secondOrderTangentSet_zero_eq_posTangentConeAt])⟩
  by_cases hne : (secondOrderTangentSet S xBar d).Nonempty
  · exact ⟨hne.some, Or.inl hne.some_mem⟩
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  rcases mem_posTangentConeAt_iff_exists_seq_pos.1 hd with
    ⟨t₀, dk₀, ht₀_pos, ht₀_lim, hdk₀_lim, hmem₀⟩
  rcases eventually_atTop.1 (hdk₀_lim.eventually_ne hd0) with ⟨K, hK⟩
  let t : ℕ → ℝ := fun k ↦ t₀ (k + K); let dk : ℕ → E := fun k ↦ dk₀ (k + K)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ ht₀_pos (k + K)
  have hdk_ne : ∀ k, dk k ≠ 0 := fun k ↦ hK (k + K) (Nat.le_add_left K k)
  let tTilde : ℕ → ℝ := fun k ↦ t k * (‖dk k‖ / ‖d‖)
  let vk : ℕ → E := fun k ↦ (2 / tTilde k ^ 2) • (t k • dk k - tTilde k • d)
  have htTilde_pos : ∀ k, 0 < tTilde k := fun k ↦
    mul_pos (ht_pos k) (div_pos (norm_pos_iff.2 (hdk_ne k)) hd_pos)
  have hdk_lim : Tendsto dk atTop (𝓝 d) := hdk₀_lim.comp (tendsto_add_atTop_nat K)
  have htTilde_lim : Tendsto tTilde atTop (𝓝 0) := by
    simpa using (ht₀_lim.comp (tendsto_add_atTop_nat K)).mul
      (by simpa [div_self hd_pos.ne'] using hdk_lim.norm.div_const ‖d‖)
  have hunit_lim : Tendsto (fun k ↦ (tTilde k)⁻¹ • (t k • dk k) - d) atTop (𝓝 0) := by
    have hc : Tendsto (fun k ↦ ‖d‖ / ‖dk k‖) atTop (𝓝 1) := by
      simpa only [Pi.div_def, div_self hd_pos.ne'] using
        (tendsto_const_nhds (x := ‖d‖)).div hdk_lim.norm hd_pos.ne'
    refine (by simpa using (hc.smul hdk_lim).sub_const d :
        Tendsto (fun k ↦ (‖d‖ / ‖dk k‖) • dk k - d) atTop (𝓝 0)).congr fun k ↦ ?_
    simp only [tTilde, smul_smul, sub_left_inj]
    congr 1; field_simp [(ht_pos k).ne', (norm_pos_iff.2 (hdk_ne k)).ne', hd_pos.ne']
  by_cases hbd : ∃ M : ℝ, ∀ k, ‖vk k‖ ≤ M
  · rcases hbd with ⟨M, hM⟩
    rcases (isCompact_closedBall (0 : E) M).tendsto_subseq
        (fun k ↦ mem_closedBall_zero_iff.2 (hM k)) with ⟨v, _, φ, hφ, hv_lim⟩
    refine False.elim (hne ⟨v, mem_secondOrderTangentSet_iff.2 ⟨tTilde ∘ φ, vk ∘ φ,
      fun m ↦ htTilde_pos (φ m), htTilde_lim.comp hφ.tendsto_atTop, hv_lim, fun m ↦ ?_⟩⟩)
    rw [show xBar + (tTilde ∘ φ) m • d + ((1 / 2 : ℝ) * (tTilde ∘ φ) m ^ 2) • (vk ∘ φ) m =
        xBar + t (φ m) • dk (φ m) by
      simp only [Function.comp_apply, vk, smul_smul,
        show (1 / 2 : ℝ) * tTilde (φ m) ^ 2 * (2 / tTilde (φ m) ^ 2) = 1 by
          field_simp [(htTilde_pos (φ m)).ne'], one_smul]; abel]
    exact hmem₀ (φ m + K)
  · push Not at hbd
    rcases exists_strictMono_of_forall (P := fun n k ↦ (n : ℝ) + 1 < ‖vk k‖) (fun n N ↦ by
      rcases hbd (max ((n : ℝ) + 1) (∑ i ∈ Finset.range N, ‖vk i‖)) with ⟨k, hk⟩
      refine ⟨k, not_lt.1 fun hlt ↦ ?_, (le_max_left _ _).trans_lt hk⟩
      linarith [Finset.single_le_sum (fun i _ ↦ norm_nonneg (vk i)) (Finset.mem_range.2 hlt),
        le_max_right ((n : ℝ) + 1) (∑ i ∈ Finset.range N, ‖vk i‖)]) with ⟨φ, hφ_strict, hφ_bound⟩
    have hvk_pos : ∀ n, 0 < ‖vk (φ n)‖ := fun n ↦ lt_trans (by positivity) (hφ_bound n)
    let wk : ℕ → E := fun n ↦ (‖vk (φ n)‖)⁻¹ • vk (φ n)
    rcases (isCompact_sphere (0 : E) 1).tendsto_subseq (fun n ↦
      show wk n ∈ Metric.sphere (0 : E) 1 by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (hvk_pos n).ne']) with ⟨w, hw_mem, ψ, hψ, hwk_lim⟩
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have h1 : (0 : ℝ) = 1 := by simpa [hw0] using mem_sphere_zero_iff_norm.1 hw_mem
      norm_num at h1
    let t' : ℕ → ℝ := fun n ↦ tTilde (φ (ψ n)); let r' : ℕ → ℝ := fun n ↦ t' n * ‖vk (φ (ψ n))‖
    have ht'_pos : ∀ n, 0 < t' n := fun n ↦ htTilde_pos (φ (ψ n))
    have hcomp := (hφ_strict.comp hψ).tendsto_atTop
    refine ⟨w, Or.inr ⟨mem_asympSecondOrderTangentCone_iff.2 ⟨t', r', wk ∘ ψ, ht'_pos,
      fun n ↦ mul_pos (ht'_pos n) (hvk_pos (ψ n)), htTilde_lim.comp hcomp, by
        rw [show r' = fun n ↦ 2 * ‖(t' n)⁻¹ • (t (φ (ψ n)) • dk (φ (ψ n))) - d‖ by
          ext n; dsimp [r', t', vk]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two (sq_nonneg _)),
            show t (φ (ψ n)) • dk (φ (ψ n)) - t' n • d =
              t' n • ((t' n)⁻¹ • (t (φ (ψ n)) • dk (φ (ψ n))) - d) by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ (ht'_pos n).ne', one_smul],
            norm_smul, Real.norm_of_nonneg (ht'_pos n).le]
          dsimp [t']; field_simp [(htTilde_pos (φ (ψ n))).ne']]
        simpa using ((hunit_lim.comp hcomp).norm).const_mul 2,
      by rw [show (fun n ↦ t' n / r' n) = fun n ↦ (‖vk (φ (ψ n))‖)⁻¹ by
          ext n; dsimp [r']; field_simp [(ht'_pos n).ne', (hvk_pos (ψ n)).ne']]
         refine squeeze_zero (fun _ ↦ inv_nonneg.2 (norm_nonneg _)) (fun n ↦ ?_)
           tendsto_one_div_add_atTop_nhds_zero_nat
         rw [one_div]; exact inv_anti₀ (by positivity)
           (le_trans (by exact_mod_cast Nat.add_le_add_right (hψ.id_le n) 1) (hφ_bound (ψ n)).le),
      hwk_lim, fun n ↦ by
        rw [show xBar + t' n • d + ((1 / 2 : ℝ) * t' n * r' n) • (wk ∘ ψ) n =
            xBar + t (φ (ψ n)) • dk (φ (ψ n)) by
          dsimp [Function.comp_apply, r', wk, vk]; rw [smul_smul, smul_smul]
          rw [show (1 / 2 : ℝ) * t' n * (t' n * ‖vk (φ (ψ n))‖) * (‖vk (φ (ψ n))‖)⁻¹ *
              (2 / t' n ^ 2) = 1 by field_simp [(ht'_pos n).ne', (hvk_pos (ψ n)).ne'],
            one_smul]; abel]
        exact hmem₀ (φ (ψ n) + K)⟩, hw_ne⟩⟩

/-! ### Proximal-Normal Dini Lemma, Directional Clarke Polarity, and Sum Rules -/

private lemma exists_proximal_normal_inner_pos {S : Set E} (hS : IsClosed S) {x v : E}
    (hx : x ∈ S) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (hdist : τ * ε ≤ Metric.infDist (x + τ • v) S) :
    ∃ p ∈ S, ∃ w ∈ innerFrechetNormalCone S p,
      ‖w‖ = 1 ∧ 3 / 4 * ε ≤ ⟪w, v⟫_ℝ ∧ ‖p - x‖ ≤ 2 * τ * ‖v‖ := by
  let h : ℝ → ℝ := fun s ↦ Metric.infDist (x + s • v) S
  let f : ℝ → ℝ := fun s ↦ h s - (3 / 4 * ε) * s
  let c : ℝ := (1 / 8 : ℝ) * ε * τ; let A : Set ℝ := {s ∈ Set.Icc (0 : ℝ) τ | f s ≤ c}
  have hc_pos : 0 < c := by positivity
  have hcont_f : Continuous f := ((Metric.continuous_infDist_pt S).comp
    (continuous_const.add (continuous_id.smul continuous_const))).sub
    (continuous_const.mul continuous_id)
  have hA_bdd : BddAbove A := ⟨τ, fun _ hs ↦ hs.1.2⟩; let s : ℝ := sSup A
  have hs_mem : s ∈ A := (isClosed_Icc.inter (isClosed_Iic.preimage hcont_f)).csSup_mem
    ⟨0, ⟨le_rfl, hτ.le⟩, by simp [f, h, Metric.infDist_zero_of_mem hx, hc_pos.le]⟩ hA_bdd
  have hs_lt : s < τ := lt_of_le_of_ne hs_mem.1.2 fun hEq ↦ by
    have h1 := hs_mem.2; rw [hEq] at h1
    dsimp [f, c] at h1; rw [mul_assoc (3 / 4 : ℝ), mul_assoc (1 / 8 : ℝ)] at h1
    linarith [mul_pos hε hτ, show ε * τ ≤ h τ by simpa [mul_comm] using hdist]
  have hgt : ∀ r ∈ Set.Ioc s τ, c < f r := fun r hr ↦ by
    by_contra hle; push Not at hle
    exact hr.1.not_ge (le_csSup hA_bdd ⟨⟨hs_mem.1.1.trans hr.1.le, hr.2⟩, hle⟩)
  have hcs_le : c ≤ f s := by
    let u : ℕ → ℝ := fun m ↦ s + (τ - s) / ((m : ℝ) + 1)
    exact ge_of_tendsto (by simpa [Function.comp_def] using (hcont_f.tendsto s).comp (by
        simpa [u, div_eq_mul_inv] using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (τ - s))))
      (Eventually.of_forall fun m ↦ (hgt (u m)
        ⟨by dsimp [u]; linarith [div_pos (sub_pos.2 hs_lt) (by positivity : (0 : ℝ) < m + 1)],
         by dsimp [u]; linarith [
           div_le_self (sub_pos.2 hs_lt).le (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)]⟩).le)
  have hhs_pos : 0 < h s := by dsimp [f] at hcs_le; nlinarith [hs_mem.1.1]
  let y : E := x + s • v
  rcases exists_mem_innerFrechetNormalCone_of_isClosed hS ⟨x, hx⟩ y with ⟨p, hpS, hnorm_yp, hnormal⟩
  have hnorm_pos : 0 < ‖y - p‖ := hnorm_yp.symm ▸ hhs_pos
  let w : E := (‖y - p‖)⁻¹ • (y - p)
  have hu_ge : ‖y - p‖ * (3 / 4 * ε) ≤ ⟪y - p, v⟫_ℝ := by
    by_contra hlt; push Not at hlt
    let gap : ℝ := ‖y - p‖ * (3 / 4 * ε) - ⟪y - p, v⟫_ℝ; have hgap : 0 < gap := sub_pos.2 hlt
    let δ : ℝ := min (τ - s) (gap / (‖v‖ ^ 2 + 1))
    have hδ_pos : 0 < δ := lt_min (sub_pos.2 hs_lt) (div_pos hgap (by positivity))
    have hinc : (3 / 4 * ε) * δ < h (s + δ) - h s := by
      have hfs := hgt (s + δ) ⟨by linarith, by linarith [min_le_left (τ - s) (gap / (‖v‖ ^ 2 + 1))]⟩
      have hfs₀ : f s ≤ c := hs_mem.2; dsimp [f] at hfs hfs₀; linarith
    have htri : h (s + δ) ≤ ‖(y - p) + δ • v‖ := by
      rw [← show x + (s + δ) • v - p = (y - p) + δ • v by dsimp [y]; rw [add_smul]; abel,
        ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hpS
    have hsq : (‖y - p‖ + (3 / 4 * ε) * δ) ^ 2 < ‖(y - p) + δ • v‖ ^ 2 :=
      pow_lt_pow_left₀ (by rw [hnorm_yp]; linarith) (by positivity) two_ne_zero
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hδ_pos.le, real_inner_smul_right] at hsq
    have hstep1 : 2 * δ * gap < δ ^ 2 * ‖v‖ ^ 2 := by
      dsimp [gap]; nlinarith [sq_nonneg ((3 / 4 * ε) * δ)]
    have hstep2 : 2 * gap < δ * ‖v‖ ^ 2 := by nlinarith [hδ_pos]
    have hstep3 : δ * ‖v‖ ^ 2 ≤ gap * (‖v‖ ^ 2 / (‖v‖ ^ 2 + 1)) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_eq (by ring)
    have hstep4 : gap * (‖v‖ ^ 2 / (‖v‖ ^ 2 + 1)) < gap :=
      mul_lt_of_lt_one_right hgap (by rw [div_lt_one (by positivity)]; linarith)
    linarith
  refine ⟨p, hpS, w, smul_mem_innerFrechetNormalCone (inv_nonneg.2 hnorm_pos.le) hnormal,
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne'], ?_, ?_⟩
  · rw [show ⟪w, v⟫_ℝ = (‖y - p‖)⁻¹ * ⟪y - p, v⟫_ℝ by simp [w, real_inner_smul_left],
      ← div_eq_inv_mul, le_div_iff₀ hnorm_pos]; linarith
  · have hyx : ‖y - x‖ ≤ τ * ‖v‖ := by
      rw [show y - x = s • v by simp [y], norm_smul, Real.norm_of_nonneg hs_mem.1.1]
      exact mul_le_mul_of_nonneg_right hs_mem.1.2 (norm_nonneg _)
    have hyp : ‖y - p‖ ≤ τ * ‖v‖ :=
      hnorm_yp ▸ (Metric.infDist_le_dist_of_mem hx).trans (by simpa [dist_eq_norm, y] using hyx)
    linarith [show ‖p - x‖ ≤ ‖y - p‖ + ‖y - x‖ by
      simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub p y x]

/-- Proximal-normal Dini-derivative lemma: if $x_k = \bar x + t_k d_k \in S$ approaches $\bar x$
along $d$, $\tau_k \downarrow 0$ with $d = 0$ or $\tau_k / t_k \to 0$, and
`Metric.infDist (x_k + τ_k • v) S ≥ τ_k * ε`, then some unit $w \in N_S(\bar x; d)$ has
$\langle w, v \rangle \ge \frac{3}{4} \varepsilon$. -/
theorem exists_dirLimitingNormal_inner_pos_of_disjoint_ball {S : Set E} (hS : IsClosed S)
    {xBar d v : E} {t τ : ℕ → ℝ} {dk : ℕ → E} {ε : ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht₀ : Tendsto t atTop (𝓝 0))
    (hdk : Tendsto dk atTop (𝓝 d)) (hxk : ∀ k, xBar + t k • dk k ∈ S)
    (hτ_pos : ∀ k, 0 < τ k) (hτ₀ : Tendsto τ atTop (𝓝 0))
    (hratio : d = 0 ∨ Tendsto (fun k ↦ τ k / t k) atTop (𝓝 0)) (hε : 0 < ε)
    (hdist : ∀ k, τ k * ε ≤ Metric.infDist (xBar + t k • dk k + τ k • v) S) :
    ∃ w ∈ dirLimitingNormalCone S xBar d, ‖w‖ = 1 ∧ 3 / 4 * ε ≤ ⟪w, v⟫_ℝ := by
  choose p _ w hw_normal hw_norm hw_inner hpx using fun k ↦
    exists_proximal_normal_inner_pos hS (hxk k) (hτ_pos k) hε (hdist k)
  have hex_seq : ∃ (t' : ℕ → ℝ) (d' : ℕ → E), (∀ k, 0 < t' k) ∧ Tendsto t' atTop (𝓝 0) ∧
      Tendsto d' atTop (𝓝 d) ∧ ∀ k, xBar + t' k • d' k = p k := by
    by_cases hd0 : d = 0
    · subst hd0
      have hp₀ : Tendsto (fun k ↦ p k - xBar) atTop (𝓝 0) := tendsto_of_norm_sub_le
        (by simpa using ((hτ₀.const_mul 2).mul_const ‖v‖).add (ht₀.mul hdk.norm)) fun k ↦ calc
          ‖p k - xBar - 0‖ ≤ ‖p k - (xBar + t k • dk k)‖ + ‖(xBar + t k • dk k) - xBar‖ := by
            rw [sub_zero]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2 * τ k * ‖v‖ + t k * ‖dk k‖ := add_le_add (hpx k) (by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos k).le])
      rcases exists_pos_smul_tendsto_zero hp₀ with ⟨t', d', ht'_pos, ht'₀, hd'₀, hbase⟩
      exact ⟨t', d', ht'_pos, ht'₀, hd'₀, fun k ↦ by rw [hbase k, add_sub_cancel]⟩
    · have htr := hratio.resolve_left hd0
      let d' : ℕ → E := fun k ↦ dk k + (t k)⁻¹ • (p k - (xBar + t k • dk k))
      have hrem₀ : Tendsto (fun k ↦ (t k)⁻¹ • (p k - (xBar + t k • dk k))) atTop (𝓝 0) :=
        tendsto_of_norm_sub_le (by simpa using (htr.const_mul 2).mul_const ‖v‖) fun k ↦ by
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)]
          calc (t k)⁻¹ * ‖p k - (xBar + t k • dk k)‖ ≤ (t k)⁻¹ * (2 * τ k * ‖v‖) :=
                mul_le_mul_of_nonneg_left (hpx k) (inv_nonneg.2 (ht_pos k).le)
            _ = 2 * (τ k / t k) * ‖v‖ := by ring
      refine ⟨t, d', ht_pos, ht₀, by simpa using hdk.add hrem₀, fun k ↦ ?_⟩
      simp only [d', smul_add, smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul]; abel
  rcases hex_seq with ⟨t', d', ht'_pos, ht'₀, hd'₀, hbase⟩
  rcases (isCompact_sphere (0 : E) 1).tendsto_subseq
      (fun k ↦ mem_sphere_zero_iff_norm.2 (hw_norm k)) with ⟨w₀, hw₀_mem, φ, hφ, hw₀_lim⟩
  refine ⟨w₀, mem_dirLimitingNormalCone_iff.2 ⟨t' ∘ φ, d' ∘ φ, w ∘ φ, fun m ↦ ht'_pos (φ m),
    ht'₀.comp hφ.tendsto_atTop, hd'₀.comp hφ.tendsto_atTop, hw₀_lim,
    fun m ↦ by simp only [Function.comp_apply]; rw [hbase (φ m)]; exact hw_normal (φ m)⟩,
    mem_sphere_zero_iff_norm.1 hw₀_mem, ge_of_tendsto (by
      simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        ((innerSL ℝ v).continuous.tendsto w₀).comp hw₀_lim)
      (Eventually.of_forall fun m ↦ hw_inner (φ m))⟩

private lemma exists_pos_infDist_ge_of_disjoint_closedBall_posTangentConeAt {S : Set E}
    {x v : E} (hx : x ∈ S) {ε : ℝ} (hε : 0 < ε)
    (hdisj : posTangentConeAt S x ∩ Metric.closedBall v ε = ∅) :
    ∃ δ > (0 : ℝ), ∀ τ ∈ Set.Ioc (0 : ℝ) δ, τ * ε ≤ Metric.infDist (x + τ • v) S := by
  by_contra hnot; push Not at hnot
  choose τ hτ_mem hτ_lt using fun m : ℕ ↦ hnot (1 / ((m : ℝ) + 1)) (by positivity)
  choose y hyS hydist using fun m ↦ (Metric.infDist_lt_iff ⟨x, hx⟩).1 (hτ_lt m)
  let u : ℕ → E := fun m ↦ (τ m)⁻¹ • (y m - x)
  rcases (isCompact_closedBall v ε).tendsto_subseq (fun m ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show u m - v = (τ m)⁻¹ • (y m - (x + τ m • v)) by
          simp [u, smul_sub, smul_smul, inv_mul_cancel₀ (hτ_mem m).1.ne']; abel,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hτ_mem m).1.le), ← dist_eq_norm, dist_comm]
      exact ((mul_lt_mul_of_pos_left (hydist m) (inv_pos.2 (hτ_mem m).1)).le).trans_eq
        (by field_simp [(hτ_mem m).1.ne'])) with ⟨u₀, hu₀_mem, φ, hφ, hu₀_lim⟩
  exact Set.eq_empty_iff_forall_notMem.1 hdisj u₀ ⟨mem_posTangentConeAt_iff_exists_seq_pos.2
    ⟨τ ∘ φ, u ∘ φ, fun m ↦ (hτ_mem (φ m)).1, (squeeze_zero (fun m ↦ (hτ_mem m).1.le)
      (fun m ↦ (hτ_mem m).2) tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop,
      hu₀_lim, fun m ↦ by
        simp only [Function.comp_apply, u, smul_smul, mul_inv_cancel₀ (hτ_mem (φ m)).1.ne',
          one_smul, add_sub_cancel]; exact hyS (φ m)⟩, hu₀_mem⟩

/-- Directional Clarke polarity: for closed $S$,
$\hat T_S(\bar x; d) = (N_S(\bar x; d))^\circ$. -/
theorem dirClarkeTangentCone_eq_polarCone_dirLimitingNormalCone {S : Set E} (hS : IsClosed S)
    (xBar d : E) :
    dirClarkeTangentCone S xBar d = polarCone (dirLimitingNormalCone S xBar d) := by
  refine subset_antisymm ?_ ?_
  · intro v hv; rw [mem_polarCone_iff]; intro w hw
    rcases mem_dirLimitingNormalCone_iff.1 hw with ⟨t, dk, wk, ht_pos, ht₀, hdk, hwk, hnormal⟩
    rcases mem_dirClarkeTangentCone_iff.1 hv t dk ht_pos ht₀ hdk
        (fun k ↦ (mem_innerFrechetNormalCone_iff_exists_pos.1 (hnormal k)).1) with ⟨vk, hvk, hev⟩
    exact le_of_tendsto (hvk.inner hwk) (hev.mono fun k hvk_tan ↦ by
      rw [real_inner_comm]
      exact apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt (hnormal k) hvk_tan)
  · intro v hv; by_contra hv_not; rw [mem_dirClarkeTangentCone_iff] at hv_not; push Not at hv_not
    rcases hv_not with ⟨t, dk, ht_pos, ht₀, hdk, hxk, hno⟩
    have hex_ball : ∃ ε > (0 : ℝ),
        ∃ᶠ k in atTop, posTangentConeAt S (xBar + t k • dk k) ∩ Metric.closedBall v ε = ∅ := by
      by_contra hall; push Not at hall
      choose K hK using fun m : ℕ ↦ eventually_atTop.1 (hall (1 / ((m : ℝ) + 1)) (by positivity))
      let M : ℕ → ℕ := Nat.rec (K 0) fun m prev ↦ max (prev + 1) (K (m + 1))
      have hM_strict : StrictMono M :=
        strictMono_nat_of_lt_succ fun m ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have hKM : ∀ m, K m ≤ M m := fun m ↦ by
        cases m with | zero => exact le_rfl | succ m => exact le_max_right _ _
      have hex_m : ∀ k : ℕ, ∃ m : ℕ, (M 0 ≤ k → M m ≤ k) ∧ ∀ N, M N ≤ k → N ≤ m := fun k ↦ by
        induction k with
        | zero =>
          refine ⟨0, fun h ↦ h, fun N hN ↦ Nat.le_zero.2 ?_⟩
          by_contra hne; have := hM_strict (Nat.pos_of_ne_zero hne); omega
        | succ k ih =>
          rcases ih with ⟨m, hm1, hm2⟩
          by_cases hstep : M (m + 1) ≤ k + 1
          · refine ⟨m + 1, fun _ ↦ hstep, fun N hN ↦ ?_⟩
            rcases eq_or_ne N 0 with rfl | hN0; · exact Nat.zero_le _
            have := hM_strict (Nat.sub_lt (Nat.pos_of_ne_zero hN0) zero_lt_one)
            have := hm2 (N - 1) (by omega); omega
          · by_cases h0 : M 0 = k + 1
            · refine ⟨0, fun _ ↦ h0.le, fun N hN ↦ Nat.le_zero.2 ?_⟩
              by_contra hne; have := hM_strict (Nat.pos_of_ne_zero hne); omega
            · refine ⟨m, fun hk ↦ (hm1 (by omega)).trans (Nat.le_succ k), fun N hN ↦ ?_⟩
              by_contra hlt
              have := hM_strict.monotone (Nat.add_one_le_iff.2 (Nat.lt_of_not_le hlt))
              omega
      choose mIdx hmIdx1 hmIdx2 using hex_m
      choose vk hvk_prop using fun k ↦ show ∃ u : E, M 0 ≤ k →
          u ∈ posTangentConeAt S (xBar + t k • dk k) ∧ ‖u - v‖ ≤ 1 / ((mIdx k : ℝ) + 1) from by
        rcases le_or_gt (M 0) k with hk | hk
        · obtain ⟨u, hu, hb⟩ := hK (mIdx k) k ((hKM (mIdx k)).trans (hmIdx1 k hk))
          exact ⟨u, fun _ ↦ ⟨hu, by rwa [Metric.mem_closedBall, dist_eq_norm] at hb⟩⟩
        · exact ⟨v, fun h ↦ absurd h hk.not_ge⟩
      have hvk_lim : Tendsto vk atTop (𝓝 v) := tendsto_iff_norm_sub_tendsto_zero.2 <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (tendsto_atTop_atTop.2 fun N ↦ ⟨M N, fun k hk ↦ hmIdx2 k N hk⟩))
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((eventually_ge_atTop (M 0)).mono fun k hk ↦ (hvk_prop k hk).2)
      exact hno vk hvk_lim ((eventually_ge_atTop (M 0)).mono fun k hk hnot ↦ hnot (hvk_prop k hk).1)
    rcases hex_ball with ⟨ε, hε, hfreq⟩
    rcases Filter.extraction_of_frequently_atTop hfreq with ⟨φ, hφ, hdisj⟩
    choose δ hδ_pos hδ_dist using fun j ↦
      exists_pos_infDist_ge_of_disjoint_closedBall_posTangentConeAt (hxk (φ j)) hε (hdisj j)
    let τ : ℕ → ℝ := fun j ↦ min (δ j) (min (1 / ((j : ℝ) + 1)) ((t (φ j)) ^ 2))
    have hτ_pos : ∀ j, 0 < τ j := fun j ↦
      lt_min (hδ_pos j) (lt_min (by positivity) (pow_pos (ht_pos (φ j)) 2))
    have hτ₀ : Tendsto τ atTop (𝓝 0) := squeeze_zero (fun j ↦ (hτ_pos j).le)
      (fun j ↦ (min_le_right _ _).trans (min_le_left _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
    have hratio : Tendsto (fun j ↦ τ j / t (φ j)) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ (div_pos (hτ_pos j) (ht_pos (φ j))).le) (fun j ↦
        (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          (ht_pos (φ j)).le).trans_eq (by rw [sq, mul_div_cancel_right₀ _ (ht_pos (φ j)).ne']))
        (by simpa [Function.comp_def] using ht₀.comp hφ.tendsto_atTop)
    rcases exists_dirLimitingNormal_inner_pos_of_disjoint_ball hS (fun j ↦ ht_pos (φ j))
        (ht₀.comp hφ.tendsto_atTop) (hdk.comp hφ.tendsto_atTop) (fun j ↦ hxk (φ j))
        hτ_pos hτ₀ (Or.inr hratio) hε (fun j ↦ hδ_dist j (τ j) ⟨hτ_pos j, min_le_left _ _⟩) with
      ⟨w, hw_mem, _, hw_inner⟩
    linarith [show ⟪w, v⟫_ℝ ≤ 0 by rw [real_inner_comm]; exact mem_polarCone_iff.1 hv w hw_mem]

/-- The directional Clarke tangent cone $\hat T_S(\bar x; d)$ is closed when $S$ is closed. -/
theorem isClosed_dirClarkeTangentCone {S : Set E} (hS : IsClosed S) (xBar d : E) :
    IsClosed (dirClarkeTangentCone S xBar d) :=
  dirClarkeTangentCone_eq_polarCone_dirLimitingNormalCone hS xBar d ▸ isClosed_polarCone _

/-- The directional Clarke tangent cone $\hat T_S(\bar x; d)$ is convex when $S$ is closed. -/
theorem convex_dirClarkeTangentCone {S : Set E} (hS : IsClosed S) (xBar d : E) :
    Convex ℝ (dirClarkeTangentCone S xBar d) :=
  dirClarkeTangentCone_eq_polarCone_dirLimitingNormalCone hS xBar d ▸ convex_polarCone _

/-- Bipolarity for directional Clarke cones: for closed $S$ and $d \in T_S(\bar x)$,
$(\hat T_S(\bar x; d))^\circ = N_S^c(\bar x; d)$. -/
theorem polarCone_dirClarkeTangentCone {S : Set E} (hS : IsClosed S) {xBar d : E}
    (hd : d ∈ posTangentConeAt S xBar) :
    polarCone (dirClarkeTangentCone S xBar d) = dirClarkeNormalCone S xBar d := by
  have hpolar_eq : polarCone (dirClarkeNormalCone S xBar d) =
      polarCone (dirLimitingNormalCone S xBar d) := by
    rw [dirClarkeNormalCone_def, polarCone_closure]
    refine subset_antisymm (polarCone_antitone (subset_convexHull ℝ _)) fun v hv ↦ ?_
    rw [mem_polarCone_iff] at hv ⊢
    exact show convexHull ℝ (dirLimitingNormalCone S xBar d) ⊆ {y : E | ⟪v, y⟫_ℝ ≤ 0} from
      convexHull_min (fun y hy ↦ hv y hy) fun x hx y hy a b ha hb _ ↦ by
        change ⟪v, a • x + b • y⟫_ℝ ≤ 0
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        nlinarith [show ⟪v, x⟫_ℝ ≤ 0 from hx, show ⟪v, y⟫_ℝ ≤ 0 from hy]
  rw [dirClarkeTangentCone_eq_polarCone_dirLimitingNormalCone hS, ← hpolar_eq]
  exact polarCone_polarCone
    ⟨0, dirLimitingNormalCone_subset_dirClarkeNormalCone S xBar d
      (zero_mem_dirLimitingNormalCone_of_mem_posTangentConeAt hd)⟩
    (isClosed_dirClarkeNormalCone S xBar d) (convex_dirClarkeNormalCone S xBar d)
    fun _ hc _ hu ↦ smul_mem_dirClarkeNormalCone hc hu

private lemma exists_subseq_add_mem_of_mem_dirClarkeTangentCone {S : Set E} (hS : IsClosed S)
    {xBar d w v : E} {t τ : ℕ → ℝ} {wk : ℕ → E}
    (ht_pos : ∀ k, 0 < t k) (ht₀ : Tendsto t atTop (𝓝 0))
    (hτ_pos : ∀ k, 0 < τ k) (hτ₀ : Tendsto τ atTop (𝓝 0))
    (hratio : Tendsto (fun k ↦ τ k / t k) atTop (𝓝 0))
    (hwk : Tendsto wk atTop (𝓝 w)) (hmem : ∀ k, xBar + t k • d + τ k • wk k ∈ S)
    (hv : v ∈ dirClarkeTangentCone S xBar d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℕ → E,
      Tendsto u atTop (𝓝 (w + v)) ∧ ∀ m, xBar + t (φ m) • d + τ (φ m) • u m ∈ S := by
  let x : ℕ → E := fun k ↦ xBar + t k • d + τ k • wk k
  by_cases hex_dist : ∃ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K,
      τ k * ε ≤ Metric.infDist (x k + τ k • v) S
  · rcases hex_dist with ⟨ε, hε, K, hK⟩
    let dk : ℕ → E := fun k ↦ d + (τ (k + K) / t (k + K)) • wk (k + K)
    have hxk : ∀ k, xBar + t (k + K) • dk k = x (k + K) := fun k ↦ by
      dsimp [dk, x]; rw [smul_add, smul_smul, mul_div_cancel₀ _ (ht_pos (k + K)).ne', add_assoc]
    rcases exists_dirLimitingNormal_inner_pos_of_disjoint_ball (xBar := xBar) (d := d) hS
        (fun k ↦ ht_pos (k + K)) (ht₀.comp (tendsto_add_atTop_nat K))
        (by
          simpa [dk] using (tendsto_const_nhds (x := d)).add
            ((hratio.comp (tendsto_add_atTop_nat K)).smul (hwk.comp (tendsto_add_atTop_nat K))))
        (fun k ↦ by rw [hxk k]; exact hmem (k + K))
        (fun k ↦ hτ_pos (k + K)) (hτ₀.comp (tendsto_add_atTop_nat K))
        (Or.inr (hratio.comp (tendsto_add_atTop_nat K))) hε
        (fun k ↦ by rw [hxk k]; exact hK (k + K) (Nat.le_add_left K k)) with
      ⟨z, hz_mem, _, hz_inner⟩
    rw [dirClarkeTangentCone_eq_polarCone_dirLimitingNormalCone hS, mem_polarCone_iff] at hv
    linarith [show ⟪z, v⟫_ℝ ≤ 0 by rw [real_inner_comm]; exact hv z hz_mem]
  · push Not at hex_dist
    rcases exists_strictMono_of_forall
        (P := fun m k ↦ Metric.infDist (x k + τ k • v) S < τ k * (1 / ((m : ℝ) + 1)))
        (fun m N ↦ hex_dist (1 / ((m : ℝ) + 1)) (by positivity) N) with ⟨φ, hφ_strict, hφ_lt⟩
    choose y hyS hydist using fun m ↦ (Metric.infDist_lt_iff ⟨x 0, hmem 0⟩).1 (hφ_lt m)
    let u : ℕ → E := fun m ↦ (τ (φ m))⁻¹ • (y m - (xBar + t (φ m) • d))
    have hdiff : Tendsto (fun m ↦ u m - (wk (φ m) + v)) atTop (𝓝 0) :=
      tendsto_of_norm_sub_le tendsto_one_div_add_atTop_nhds_zero_nat fun m ↦ by
        have heq : u m - (wk (φ m) + v) = (τ (φ m))⁻¹ • (y m - (x (φ m) + τ (φ m) • v)) := by
          simp only [u, x, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hτ_pos (φ m)).ne',
            one_smul]; abel
        rw [sub_zero, heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hτ_pos (φ m)).le),
          ← dist_eq_norm]
        exact ((mul_lt_mul_of_pos_left (by rw [dist_comm]; exact hydist m)
          (inv_pos.2 (hτ_pos (φ m)))).le).trans_eq
          (by rw [← mul_assoc, inv_mul_cancel₀ (hτ_pos (φ m)).ne', one_mul])
    refine ⟨φ, hφ_strict, u, by
        simpa using hdiff.add
          ((hwk.comp hφ_strict.tendsto_atTop).add (tendsto_const_nhds (x := v))),
      fun m ↦ ?_⟩
    simp only [u, smul_smul, mul_inv_cancel₀ (hτ_pos (φ m)).ne', one_smul, add_sub_cancel]
    exact hyS m

/-- Sum invariance for $T_S^2$: for closed $S$,
$T_S^2(\bar x; d) + \hat T_S(\bar x; d) = T_S^2(\bar x; d)$. -/
theorem secondOrderTangentSet_add_dirClarkeTangentCone {S : Set E} (hS : IsClosed S)
    (xBar d : E) :
    secondOrderTangentSet S xBar d + dirClarkeTangentCone S xBar d =
      secondOrderTangentSet S xBar d := by
  refine subset_antisymm ?_ fun w hw ↦ Set.mem_add.2
    ⟨w, hw, 0, zero_mem_dirClarkeTangentCone S xBar d, add_zero w⟩
  intro z hz; rcases Set.mem_add.1 hz with ⟨w, hw, v, hv, rfl⟩
  rcases mem_secondOrderTangentSet_iff.1 hw with ⟨t, wk, ht_pos, ht₀, hwk, hmem⟩
  let τ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * t k ^ 2
  rcases exists_subseq_add_mem_of_mem_dirClarkeTangentCone hS ht_pos ht₀
      (fun k ↦ by have := ht_pos k; positivity)
      (by simpa [τ] using (ht₀.pow 2).const_mul (1 / 2 : ℝ))
      (by rw [show (fun k ↦ τ k / t k) = fun k ↦ (1 / 2 : ℝ) * t k by
            ext k; dsimp [τ]; field_simp [(ht_pos k).ne']]; simpa using ht₀.const_mul (1 / 2 : ℝ))
      hwk hmem hv with ⟨φ, hφ, u, hu_lim, humem⟩
  exact mem_secondOrderTangentSet_iff.2
    ⟨t ∘ φ, u, fun m ↦ ht_pos (φ m), ht₀.comp hφ.tendsto_atTop, hu_lim, humem⟩

/-- Sum invariance for $T_S''$: for closed $S$,
$T_S''(\bar x; d) + \hat T_S(\bar x; d) = T_S''(\bar x; d)$. -/
theorem asympSecondOrderTangentCone_add_dirClarkeTangentCone {S : Set E} (hS : IsClosed S)
    (xBar d : E) :
    asympSecondOrderTangentCone S xBar d + dirClarkeTangentCone S xBar d =
      asympSecondOrderTangentCone S xBar d := by
  refine subset_antisymm ?_ fun w hw ↦ Set.mem_add.2
    ⟨w, hw, 0, zero_mem_dirClarkeTangentCone S xBar d, add_zero w⟩
  intro z hz; rcases Set.mem_add.1 hz with ⟨w, hw, v, hv, rfl⟩
  rcases mem_asympSecondOrderTangentCone_iff.1 hw with
    ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk, hmem⟩
  let τ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * t k * r k
  rcases exists_subseq_add_mem_of_mem_dirClarkeTangentCone hS ht_pos ht₀
      (fun k ↦ mul_pos (mul_pos (by norm_num) (ht_pos k)) (hr_pos k))
      (by simpa [τ] using (ht₀.const_mul (1 / 2 : ℝ)).mul hr₀)
      (by rw [show (fun k ↦ τ k / t k) = fun k ↦ (1 / 2 : ℝ) * r k by
            ext k; dsimp [τ]; field_simp [(ht_pos k).ne']]; simpa using hr₀.const_mul (1 / 2 : ℝ))
      hwk hmem hv with ⟨φ, hφ, u, hu_lim, humem⟩
  exact mem_asympSecondOrderTangentCone_iff.2 ⟨t ∘ φ, r ∘ φ, u, fun m ↦ ht_pos (φ m),
    fun m ↦ hr_pos (φ m), ht₀.comp hφ.tendsto_atTop, hr₀.comp hφ.tendsto_atTop,
    htr.comp hφ.tendsto_atTop, hu_lim, humem⟩

/-! ### Normal Cones to Second-Order Tangent Sets -/

private lemma rockafellar_wets_ex_6_18_eps {T : ℕ → Set E} {T_lim : Set E}
    (hT_cl : ∀ k, IsClosed (T k))
    (h_limsup : ∀ (φ : ℕ → ℕ) (y : ℕ → E) (yBar : E),
      StrictMono φ → (∀ m, y m ∈ T (φ m)) → Tendsto y atTop (𝓝 yBar) → yBar ∈ T_lim)
    {w v : E} {wk : ℕ → E} (hwk_mem : ∀ k, wk k ∈ T k) (hwk_lim : Tendsto wk atTop (𝓝 w))
    (hv : v ∈ innerFrechetNormalCone T_lim w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ y ∈ T k, ∃ u ∈ innerFrechetNormalCone (T k) y,
      ‖y - w‖ < ε ∧ ‖u - v‖ ≤ 2 * ε := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hv; rcases hv.2 ε hε with ⟨δ₀, hδ₀, hball⟩
  let δ : ℝ := min (δ₀ / 2) 1; have hδ : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp [η]; positivity
  let h : ℕ → E → ℝ := fun k y ↦ -⟪v, y - w⟫_ℝ + (2 * ε) * Real.sqrt (‖y - w‖ ^ 2 + η k ^ 2)
  have hcont_h : ∀ k, Continuous (h k) := fun k ↦
    ((continuous_const.inner (continuous_id.sub continuous_const)).neg).add (continuous_const.mul
      (Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).norm.pow 2).add
        continuous_const)))
  rcases eventually_atTop.1
      ((tendsto_iff_norm_sub_tendsto_zero.1 hwk_lim).eventually (Iio_mem_nhds hδ)) with ⟨N, hN⟩
  choose yk hyk_prop using fun k ↦ show ∃ y, N ≤ k → y ∈ T k ∩ Metric.closedBall w δ ∧
      IsMinOn (h k) (T k ∩ Metric.closedBall w δ) y from by
    by_cases hk : N ≤ k
    · rcases ((isCompact_closedBall w δ).inter_left (hT_cl k)).exists_isMinOn
        ⟨wk k, hwk_mem k, mem_closedBall_iff_norm.2 (hN k hk).le⟩ (hcont_h k).continuousOn with
        ⟨y, hy, hmin⟩
      exact ⟨y, fun _ ↦ ⟨hy, hmin⟩⟩
    · exact ⟨w, fun h ↦ absurd h hk⟩
  have hyk_lim : Tendsto yk atTop (𝓝 w) := by
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    rcases hnot with ⟨r, hr, hfreq⟩
    rcases Filter.extraction_of_frequently_atTop
        (P := fun k : ℕ ↦ N ≤ k ∧ r ≤ dist (yk k) w)
        (frequently_atTop.2 fun M ↦ by
          rcases hfreq (max M N) with ⟨k, hk, hkdist⟩
          exact ⟨k, le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk, hkdist⟩) with
      ⟨φ, hφ_strict, hφ_prop⟩
    rcases (isCompact_closedBall w δ).tendsto_subseq
        (fun m ↦ (hyk_prop (φ m) (hφ_prop m).1).1.2) with ⟨yBar, hyBar_ball, ψ, hψ, hyBar_lim⟩
    have hv_ineq : ⟪v, yBar - w⟫_ℝ ≤ ε * ‖yBar - w‖ := hball yBar
      (h_limsup (φ ∘ ψ) _ yBar (hφ_strict.comp hψ)
        (fun m ↦ (hyk_prop (φ (ψ m)) (hφ_prop (ψ m)).1).1.1) hyBar_lim)
      ((mem_closedBall_iff_norm.1 hyBar_ball).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hδ₀)))
    have hη_lim : Tendsto (fun m ↦ η (φ (ψ m))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_strict.comp hψ).tendsto_atTop
    have hlhs : Tendsto (fun m ↦ h (φ (ψ m)) (yk (φ (ψ m)))) atTop
        (𝓝 (-⟪v, yBar - w⟫_ℝ + (2 * ε) * ‖yBar - w‖)) := by
      have hs : Tendsto (fun m ↦ Real.sqrt (‖yk (φ (ψ m)) - w‖ ^ 2 + η (φ (ψ m)) ^ 2)) atTop
          (𝓝 ‖yBar - w‖) := by
        simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
          (Real.continuous_sqrt.tendsto _).comp
            (((hyBar_lim.sub_const w).norm.pow 2).add (hη_lim.pow 2))
      exact ((tendsto_const_nhds.inner (hyBar_lim.sub_const w)).neg).add (hs.const_mul (2 * ε))
    have hrhs : Tendsto (fun m ↦ h (φ (ψ m)) (wk (φ (ψ m)))) atTop (𝓝 0) := by
      have hwsub := (hwk_lim.comp (hφ_strict.comp hψ).tendsto_atTop).sub_const w
      have hs := tendsto_sqrt_zero (by simpa using (hwsub.norm.pow 2).add (hη_lim.pow 2))
      simpa using ((tendsto_const_nhds.inner hwsub).neg).add (hs.const_mul (2 * ε))
    have hlim_le : -⟪v, yBar - w⟫_ℝ + (2 * ε) * ‖yBar - w‖ ≤ 0 := le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun m ↦ (hyk_prop (φ (ψ m)) (hφ_prop (ψ m)).1).2
        ⟨hwk_mem _, mem_closedBall_iff_norm.2 (hN _ (hφ_prop (ψ m)).1).le⟩)
    have hnorm0 : yBar = w := by
      rw [← sub_eq_zero, ← norm_eq_zero]; exact le_antisymm (by nlinarith) (norm_nonneg _)
    have hdist0 : Tendsto (fun m ↦ dist (yk (φ (ψ m))) w) atTop (𝓝 0) := by
      simpa [hnorm0, dist_self] using hyBar_lim.dist (tendsto_const_nhds (x := w))
    linarith [ge_of_tendsto hdist0 (Eventually.of_forall fun m ↦ (hφ_prop (ψ m)).2)]
  filter_upwards [eventually_ge_atTop N,
    (tendsto_iff_norm_sub_tendsto_zero.1 hyk_lim).eventually (Iio_mem_nhds hδ),
    (tendsto_iff_norm_sub_tendsto_zero.1 hyk_lim).eventually (Iio_mem_nhds hε)] with k hkN hkδ hkε
  have hmem_T : yk k ∈ T k := (hyk_prop k hkN).1.1
  have hloc : IsLocalMinOn (h k) (T k) (yk k) := by
    rw [IsLocalMinOn, IsMinFilter]
    exact ((eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball.2 (by simpa [dist_eq_norm] using hkδ))))).mono fun z hz ↦
      (hyk_prop k hkN).2 ⟨hz.1, Metric.ball_subset_closedBall hz.2⟩
  let R : ℝ := Real.sqrt (‖yk k - w‖ ^ 2 + η k ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hfderiv : HasFDerivAt (h k) (-innerSL ℝ v + ((2 * ε) / R) • innerSL ℝ (yk k - w))
      (yk k) := by
    have hsub : HasFDerivAt (fun y : E ↦ y - w) (ContinuousLinearMap.id ℝ E) (yk k) :=
      (hasFDerivAt_id (yk k)).sub_const w
    have hlin : HasFDerivAt (fun y : E ↦ -⟪v, y - w⟫_ℝ) (-innerSL ℝ v) (yk k) := by
      convert ((innerSL ℝ v).hasFDerivAt.comp (yk k) hsub).neg using 1
      · ext y; simp
      · ext z; simp
    have hsqrt : HasFDerivAt (fun y : E ↦ Real.sqrt (‖y - w‖ ^ 2 + η k ^ 2))
        ((2 * R)⁻¹ • ((2 : ℕ) • innerSL ℝ (yk k - w))) (yk k) := by
      refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt (yk k)
        ((hsub.norm_sq).add_const (η k ^ 2))).congr_fderiv ?_
      dsimp [R]; ext z; simp
    convert hlin.add (hsqrt.const_mul (2 * ε)) using 1; ext z; simp; ring
  let u : E := v - ((2 * ε) / R) • (yk k - w)
  refine ⟨yk k, hmem_T, u, ?_, hkε, ?_⟩
  · rw [mem_innerFrechetNormalCone_iff,
      show innerSL ℝ u = -(-innerSL ℝ v + ((2 * ε) / R) • innerSL ℝ (yk k - w)) by
        simp only [u, map_sub, map_smul]; abel]
    exact neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hmem_T hloc hfderiv
  · rw [show u - v = -(((2 * ε) / R) • (yk k - w)) by simp [u], norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg (by positivity) hR_pos.le)]
    have hle : ‖yk k - w‖ ≤ R := by
      rw [← Real.sqrt_sq (norm_nonneg (yk k - w))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (η k)])
    exact (mul_le_mul_of_nonneg_left hle (div_nonneg (by positivity) hR_pos.le)).trans_eq
      (div_mul_cancel₀ _ hR_pos.ne')

private lemma rockafellar_wets_ex_6_18 {T : ℕ → Set E} {T_lim : Set E}
    (hT_cl : ∀ k, IsClosed (T k))
    (h_limsup : ∀ (φ : ℕ → ℕ) (y : ℕ → E) (yBar : E),
      StrictMono φ → (∀ m, y m ∈ T (φ m)) → Tendsto y atTop (𝓝 yBar) → yBar ∈ T_lim)
    {w v : E} {wk : ℕ → E} (hwk_mem : ∀ k, wk k ∈ T k) (hwk_lim : Tendsto wk atTop (𝓝 w))
    (hv : v ∈ innerFrechetNormalCone T_lim w) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y u : ℕ → E,
      Tendsto y atTop (𝓝 w) ∧ Tendsto u atTop (𝓝 v) ∧
      ∀ m, y m ∈ T (φ m) ∧ u m ∈ innerFrechetNormalCone (T (φ m)) (y m) := by
  rcases exists_strictMono_of_forall
      (P := fun m k ↦ ∃ y ∈ T k, ∃ u ∈ innerFrechetNormalCone (T k) y,
        ‖y - w‖ < 1 / ((m : ℝ) + 1) ∧ ‖u - v‖ ≤ 2 * (1 / ((m : ℝ) + 1)))
      (fun m N ↦ by
        rcases eventually_atTop.1 (rockafellar_wets_ex_6_18_eps hT_cl h_limsup hwk_mem hwk_lim hv
          (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))) with ⟨K, hK⟩
        exact ⟨max K N, le_max_right _ _, hK _ (le_max_left _ _)⟩) with
      ⟨φ, hφ_strict, hφ_prop⟩
  choose y hyT u hu_normal hy_dist hu_dist using hφ_prop
  exact ⟨φ, hφ_strict, y, u,
    tendsto_of_norm_sub_le tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ (hy_dist m).le),
    tendsto_of_norm_sub_le
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
      hu_dist, fun m ↦ ⟨hyT m, hu_normal m⟩⟩

private lemma innerLimitingNormalCone_subset_dirLimitingNormalCone_of_scaling
    {S T_lim : Set E} (hS : IsClosed S) (xBar d : E)
    (hrep : ∀ w ∈ T_lim, ∃ (t c : ℕ → ℝ) (wk : ℕ → E),
      (∀ k, 0 < t k) ∧ (∀ k, 0 < c k) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun k ↦ c k / t k) atTop (𝓝 0) ∧ Tendsto wk atTop (𝓝 w) ∧
      (∀ k, xBar + t k • d + c k • wk k ∈ S) ∧
      (∀ (φ : ℕ → ℕ) (y : ℕ → E) (yBar : E), StrictMono φ →
        (∀ m, xBar + t (φ m) • d + c (φ m) • y m ∈ S) → Tendsto y atTop (𝓝 yBar) →
        yBar ∈ T_lim)) :
    ∀ w ∈ T_lim, innerLimitingNormalCone T_lim w ⊆ dirLimitingNormalCone S xBar d := by
  have hfrechet : ∀ w ∈ T_lim, innerFrechetNormalCone T_lim w ⊆ dirLimitingNormalCone S xBar d := by
    intro w hw v hv
    rcases hrep w hw with ⟨t, c, wk, ht_pos, hc_pos, ht₀, hct₀, hwk, hmem, h_limsup⟩
    rcases rockafellar_wets_ex_6_18 (T := fun k ↦ {w' : E | xBar + t k • d + c k • w' ∈ S})
        (fun k ↦ hS.preimage (continuous_const.add (continuous_const.smul continuous_id)))
        h_limsup hmem hwk hv with ⟨φ, hφ, y, u, hy_lim, hu_lim, hprop⟩
    let dk : ℕ → E := fun m ↦ d + (c (φ m) / t (φ m)) • y m
    refine mem_dirLimitingNormalCone_iff.2 ⟨t ∘ φ, dk, u, fun m ↦ ht_pos (φ m),
      ht₀.comp hφ.tendsto_atTop,
      (by simpa [dk] using tendsto_const_nhds.add ((hct₀.comp hφ.tendsto_atTop).smul hy_lim)),
      hu_lim, fun m ↦ ?_⟩
    simp only [Function.comp_apply]
    rw [show xBar + t (φ m) • dk m = xBar + t (φ m) • d + c (φ m) • y m by
      dsimp [dk]; rw [smul_add, smul_smul, mul_div_cancel₀ _ (ht_pos (φ m)).ne', add_assoc]]
    exact (mem_innerFrechetNormalCone_affine_iff (hc_pos (φ m))).1 (hprop m).2
  intro w _ v hv
  rcases mem_innerLimitingNormalCone_iff_exists_seq.1 hv with ⟨wk, vk, hwk_mem, _, hvk_lim, hm⟩
  exact (isClosed_dirLimitingNormalCone S xBar d).mem_of_tendsto hvk_lim
    (Eventually.of_forall fun k ↦ hfrechet (wk k) (hwk_mem k) (hm k))

/-- For closed $S$ and $w \in T_S^2(\bar x; d)$,
$N_{T_S^2(\bar x; d)}(w) \subseteq N_S(\bar x; d)$. -/
theorem innerLimitingNormalCone_secondOrderTangentSet_subset {S : Set E} (hS : IsClosed S)
    (xBar d : E) :
    ∀ w ∈ secondOrderTangentSet S xBar d,
      innerLimitingNormalCone (secondOrderTangentSet S xBar d) w ⊆
        dirLimitingNormalCone S xBar d := by
  refine innerLimitingNormalCone_subset_dirLimitingNormalCone_of_scaling hS xBar d fun w hw ↦ ?_
  rcases mem_secondOrderTangentSet_iff.1 hw with ⟨t, wk, ht_pos, ht₀, hwk, hmem⟩
  refine ⟨t, fun k ↦ (1 / 2 : ℝ) * t k ^ 2, wk, ht_pos,
    fun k ↦ by have := ht_pos k; positivity, ht₀,
    by simpa using (ht₀.const_mul (1 / 2 : ℝ)).congr fun k ↦ by field_simp [(ht_pos k).ne'],
    hwk, hmem, fun φ _ _ hφ hy hy_lim ↦ mem_secondOrderTangentSet_iff.2
      ⟨t ∘ φ, _, fun m ↦ ht_pos (φ m), ht₀.comp hφ.tendsto_atTop, hy_lim, hy⟩⟩

/-- For closed $S$ and $w \in T_S''(\bar x; d)$,
$N_{T_S''(\bar x; d)}(w) \subseteq N_S(\bar x; d)$. -/
theorem innerLimitingNormalCone_asympSecondOrderTangentCone_subset {S : Set E} (hS : IsClosed S)
    (xBar d : E) :
    ∀ w ∈ asympSecondOrderTangentCone S xBar d,
      innerLimitingNormalCone (asympSecondOrderTangentCone S xBar d) w ⊆
        dirLimitingNormalCone S xBar d := by
  refine innerLimitingNormalCone_subset_dirLimitingNormalCone_of_scaling hS xBar d fun w hw ↦ ?_
  rcases mem_asympSecondOrderTangentCone_iff.1 hw with
    ⟨t, r, wk, ht_pos, hr_pos, ht₀, hr₀, htr, hwk, hmem⟩
  refine ⟨t, fun k ↦ (1 / 2 : ℝ) * t k * r k, wk, ht_pos,
    fun k ↦ mul_pos (mul_pos (by norm_num) (ht_pos k)) (hr_pos k), ht₀,
    by simpa using (hr₀.const_mul (1 / 2 : ℝ)).congr fun k ↦ by field_simp [(ht_pos k).ne'],
    hwk, hmem, fun φ _ _ hφ hy hy_lim ↦ mem_asympSecondOrderTangentCone_iff.2
      ⟨t ∘ φ, r ∘ φ, _, fun m ↦ ht_pos (φ m), fun m ↦ hr_pos (φ m),
        ht₀.comp hφ.tendsto_atTop, hr₀.comp hφ.tendsto_atTop, htr.comp hφ.tendsto_atTop,
        hy_lim, hy⟩⟩

end FiniteDim

end Papers.arxiv_2404_17696
