module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Topology.Homotopy.Cube.Basic

import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Metric-Space Relative Cube Push-Off Away from Countable Chart Plaques

This module builds the local-to-countable relative homotopy push-off engine used to deform maps
from cubes $I^r$ away from smooth submanifolds of codimension greater than $r$ in
Needham and Shonkwiler, *Geometric Approaches to Matrix Normalization and Graph Balancing*
(`arXiv:2405.06190`).

## Main declarations

* `countable_plaque_pushoff`: on any locally compact metric space $X$, any map $f : C(I^r, X)$
  whose restriction to a closed subset $K \subseteq I^r$ misses a countable family of extended
  model plaques $e_i^{-1}(\overline{B}(0, 3/2) \times \{0\})$ in codimension $c_i > r$ is homotopic
  relative to $K$ to a map missing every plaque $e_i^{-1}(\overline{B}(0, 1) \times \{0\})$.

## Source correspondence

* §3.2 Proof of `lem:fundamental_group_complement` (`main.tex:604-609`, general-position
  homotopy perturbation step): `countable_plaque_pushoff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Filter MeasureTheory Metric Set Topology unitInterval
open scoped ContDiff Manifold Topology

/-! ### Smooth Cube Cutoffs, Local Smooth Approximation, and Hausdorff Avoidance -/

section SmoothCubeApprox

private def ιCube {r : ℕ} (t : I^(Fin r)) : Fin r → ℝ := fun i ↦ (t i : ℝ)

private lemma continuous_ιCube {r : ℕ} : Continuous (@ιCube r) :=
  continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)

private lemma dist_ιCube {r : ℕ} (s t : I^(Fin r)) : dist (ιCube s) (ιCube t) = dist s t := by
  simp only [dist_pi_def, ιCube]; rfl

private def cubeBump {r : ℕ} (c : Fin r → ℝ) (ρ : ℝ) (x : Fin r → ℝ) : ℝ :=
  ∏ i : Fin r,
    Real.smoothTransition (2 - (x i - c i) / ρ) * Real.smoothTransition (2 + (x i - c i) / ρ)

private lemma contDiff_finset_prod {r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin r → ℝ) → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (f i)) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using contDiff_const
  | insert a t ha ih =>
    have ha' : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (f a) := hf a (Finset.mem_insert_self a t)
    have ht' : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x ↦ ∏ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha] using ha'.mul ht'

private lemma contDiff_cubeBump {r : ℕ} (c : Fin r → ℝ) (ρ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (cubeBump c ρ) := by
  unfold cubeBump
  refine contDiff_finset_prod Finset.univ _ fun i _ ↦ ?_
  have hcoord : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x : Fin r → ℝ ↦ (x i - c i) / ρ) :=
    ((contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) i).sub contDiff_const).div_const ρ
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub hcoord)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add hcoord))

private lemma cubeBump_nonneg {r : ℕ} (c : Fin r → ℝ) (ρ : ℝ) (x : Fin r → ℝ) :
    0 ≤ cubeBump c ρ x :=
  Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma cubeBump_eq_one_of_mem_closedBall {r : ℕ} {c x : Fin r → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hx : x ∈ closedBall c ρ) : cubeBump c ρ x = 1 := by
  rw [mem_closedBall, dist_eq_norm] at hx
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hi : |x i - c i| ≤ ρ := (norm_le_pi_norm (x - c) i).trans hx
  rw [abs_le] at hi
  have h1 : 1 ≤ 2 - (x i - c i) / ρ := by
    have : (x i - c i) / ρ ≤ 1 := (div_le_one hρ).2 hi.2
    linarith
  have h2 : 1 ≤ 2 + (x i - c i) / ρ := by
    have : -1 ≤ (x i - c i) / ρ := (le_div_iff₀ hρ).2 (by linarith [hi.1])
    linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma cubeBump_eq_zero_of_notMem_ball {r : ℕ} {c x : Fin r → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hx : x ∉ ball c (2 * ρ)) : cubeBump c ρ x = 0 := by
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (by positivity)] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  change 2 * ρ ≤ |x i - c i| at hi
  rcases le_abs.1 hi with hi1 | hi2
  · have hle : 2 - (x i - c i) / ρ ≤ 0 := by
      have : 2 ≤ (x i - c i) / ρ := (le_div_iff₀ hρ).2 (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]
  · have hle : 2 + (x i - c i) / ρ ≤ 0 := by
      have : (x i - c i) / ρ ≤ -2 := (div_le_iff₀ hρ).2 (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private lemma exists_smoothCutoff_and_approx {r c : ℕ} {K₁ V : Set (I^(Fin r))}
    (hK₁ : IsCompact K₁) (hV : IsOpen V) (hKV : K₁ ⊆ V)
    {q : (I^(Fin r)) → (Fin c → ℝ)} (hq : ContinuousOn q V) {η : ℝ} (hη : 0 < η) :
    ∃ (S_supp : Set (I^(Fin r))) (W_p : Set (Fin r → ℝ))
      (χ : (Fin r → ℝ) → ℝ) (p : (Fin r → ℝ) → (Fin c → ℝ)),
      IsClosed S_supp ∧ S_supp ⊆ V ∧ IsOpen W_p ∧
      ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) χ ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) p W_p ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ t ∈ K₁, χ (ιCube t) = 1) ∧
      (∀ t ∉ S_supp, χ (ιCube t) = 0) ∧
      (∀ t ∈ S_supp, ιCube t ∈ W_p ∧ ‖p (ιCube t) - q t‖ < η) := by
  classical
  have hrad₁ : ∀ t : K₁, ∃ ρ : ℝ, 0 < ρ ∧ ball t.1 (3 * ρ) ⊆ V := fun t ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hV t.1 (hKV t.2)
    refine ⟨δ / 3, by positivity, ?_⟩
    convert hsub using 2; ring
  choose ρ₁ hρ₁_pos hρ₁_sub using hrad₁
  obtain ⟨A, hA_cov⟩ := hK₁.elim_finite_subcover (fun a : K₁ ↦ ball a.1 (ρ₁ a))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hρ₁_pos ⟨x, hx⟩)⟩)
  let S_supp : Set (I^(Fin r)) := ⋃ a ∈ A, closedBall a.1 (2 * ρ₁ a)
  have hS_closed : IsClosed S_supp :=
    A.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  have hS_compact : IsCompact S_supp := hS_closed.isCompact
  have hS_sub : S_supp ⊆ V := by
    refine iUnion₂_subset fun a _ x hx ↦ hρ₁_sub a ?_
    rw [mem_closedBall] at hx; rw [mem_ball]; linarith [hρ₁_pos a]
  let χ : (Fin r → ℝ) → ℝ := fun x ↦
    Real.smoothTransition (∑ a ∈ A, cubeBump (ιCube a.1) (ρ₁ a) x)
  have hχ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) χ :=
    Real.smoothTransition.contDiff.comp (ContDiff.sum fun a _ ↦ contDiff_cubeBump _ _)
  have hχ_bounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_one : ∀ t ∈ K₁, χ (ιCube t) = 1 := fun t ht ↦ by
    obtain ⟨a, haA, hta⟩ := mem_iUnion₂.1 (hA_cov ht)
    have hmem_cb : ιCube t ∈ closedBall (ιCube a.1) (ρ₁ a) := by
      rw [mem_closedBall, dist_ιCube]; exact (mem_ball.1 hta).le
    have h1 : 1 ≤ ∑ b ∈ A, cubeBump (ιCube b.1) (ρ₁ b) (ιCube t) := by
      have hsingle := Finset.single_le_sum
        (fun b _ ↦ cubeBump_nonneg (ιCube b.1) (ρ₁ b) (ιCube t)) haA
      rwa [cubeBump_eq_one_of_mem_closedBall (hρ₁_pos a) hmem_cb] at hsingle
    exact Real.smoothTransition.one_of_one_le h1
  have hχ_zero : ∀ t ∉ S_supp, χ (ιCube t) = 0 := fun t ht ↦ by
    have hsum0 : (∑ a ∈ A, cubeBump (ιCube a.1) (ρ₁ a) (ιCube t)) = 0 := by
      refine Finset.sum_eq_zero fun a haA ↦ ?_
      refine cubeBump_eq_zero_of_notMem_ball (hρ₁_pos a) fun hmem ↦ ht ?_
      refine mem_iUnion₂.2 ⟨a, haA, ?_⟩
      rw [mem_closedBall, ← dist_ιCube]; exact (mem_ball.1 hmem).le
    change Real.smoothTransition _ = 0
    rw [hsum0, Real.smoothTransition.zero]
  have hrad₂ : ∀ b : S_supp, ∃ rad : ℝ, 0 < rad ∧ ball b.1 (2 * rad) ⊆ V ∧
      ∀ s ∈ ball b.1 (2 * rad), ‖q s - q b.1‖ ≤ η / 2 := fun b ↦ by
    have hbV : b.1 ∈ V := hS_sub b.2
    have hq_contAt : ContinuousAt q b.1 := (hq b.1 hbV).continuousAt (hV.mem_nhds hbV)
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.1 hV b.1 hbV
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.continuousAt_iff.1 hq_contAt (η / 2) (half_pos hη)
    refine ⟨min δ₁ δ₂ / 2, by positivity, fun s hs ↦ hsub₁ ?_, fun s hs ↦ ?_⟩
    · rw [mem_ball] at hs ⊢
      linarith [min_le_left δ₁ δ₂]
    · have hs' : dist s b.1 < δ₂ := by
        rw [mem_ball] at hs; linarith [min_le_right δ₁ δ₂]
      rw [← dist_eq_norm]; exact (hsub₂ hs').le
  choose ρ₂ hρ₂_pos _ hρ₂_osc using hrad₂
  obtain ⟨B, hB_cov⟩ := hS_compact.elim_finite_subcover (fun b : S_supp ↦ ball b.1 (ρ₂ b))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hρ₂_pos ⟨x, hx⟩)⟩)
  let Φ_sum : (Fin r → ℝ) → ℝ := fun x ↦ ∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) x
  have hΦ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) Φ_sum :=
    ContDiff.sum fun b _ ↦ contDiff_cubeBump _ _
  let W_p : Set (Fin r → ℝ) := {x | 0 < Φ_sum x}
  have hW_open : IsOpen W_p := isOpen_lt continuous_const hΦ_smooth.continuous
  let p : (Fin r → ℝ) → (Fin c → ℝ) := fun x ↦
    (Φ_sum x)⁻¹ • ∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) x • q b.1
  have hp_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) p W_p := by
    have hinv : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x ↦ (Φ_sum x)⁻¹) W_p :=
      hΦ_smooth.contDiffOn.inv fun x hx ↦ ne_of_gt hx
    have hnum : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω)
        (fun x ↦ ∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) x • q b.1) W_p :=
      ContDiffOn.sum fun b _ ↦ (contDiff_cubeBump _ _).contDiffOn.smul contDiffOn_const
    exact hinv.smul hnum
  refine ⟨S_supp, W_p, χ, p, hS_closed, hS_sub, hW_open, hχ_smooth, hp_smooth,
    hχ_bounds, hχ_one, hχ_zero, fun t ht ↦ ?_⟩
  obtain ⟨b₀, hb₀B, htb₀⟩ := mem_iUnion₂.1 (hB_cov ht)
  have hmem_cb₀ : ιCube t ∈ closedBall (ιCube b₀.1) (ρ₂ b₀) := by
    rw [mem_closedBall, dist_ιCube]; exact (mem_ball.1 htb₀).le
  have hΦ_ge1 : 1 ≤ Φ_sum (ιCube t) := by
    have hsingle := Finset.single_le_sum
      (fun b _ ↦ cubeBump_nonneg (ιCube b.1) (ρ₂ b) (ιCube t)) hb₀B
    rwa [cubeBump_eq_one_of_mem_closedBall (hρ₂_pos b₀) hmem_cb₀] at hsingle
  have hΦ_pos : 0 < Φ_sum (ιCube t) := zero_lt_one.trans_le hΦ_ge1
  refine ⟨hΦ_pos, ?_⟩
  have hdiff : p (ιCube t) - q t =
      (Φ_sum (ιCube t))⁻¹ • ∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) (ιCube t) • (q b.1 - q t) := by
    have hqt : q t =
        (Φ_sum (ιCube t))⁻¹ • ∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) (ιCube t) • q t := by
      rw [← Finset.sum_smul, show (∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) (ιCube t)) = Φ_sum (ιCube t)
        from rfl, smul_smul, inv_mul_cancel₀ hΦ_pos.ne', one_smul]
    conv_lhs => rw [hqt]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ (smul_sub _ _ _).symm
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hΦ_pos.le)]
  have hsum_le : ‖∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) (ιCube t) • (q b.1 - q t)‖ ≤
      Φ_sum (ιCube t) * (η / 2) := by
    calc ‖∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) (ιCube t) • (q b.1 - q t)‖
        ≤ ∑ b ∈ B, ‖cubeBump (ιCube b.1) (ρ₂ b) (ιCube t) • (q b.1 - q t)‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) (ιCube t) * (η / 2) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (cubeBump_nonneg _ _ _)]
          by_cases hmem : ιCube t ∈ ball (ιCube b.1) (2 * ρ₂ b)
          · have ht_ball : t ∈ ball b.1 (2 * ρ₂ b) := by
              rwa [mem_ball, ← dist_ιCube, ← mem_ball]
            have hosc : ‖q b.1 - q t‖ ≤ η / 2 := by
              rw [norm_sub_rev]; exact hρ₂_osc b t ht_ball
            exact mul_le_mul_of_nonneg_left hosc (cubeBump_nonneg _ _ _)
          · rw [cubeBump_eq_zero_of_notMem_ball (hρ₂_pos b) hmem, zero_mul, zero_mul]
      _ = Φ_sum (ιCube t) * (η / 2) := by rw [← Finset.sum_mul]
  have hle : (Φ_sum (ιCube t))⁻¹ *
      ‖∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) (ιCube t) • (q b.1 - q t)‖ ≤ η / 2 := by
    calc (Φ_sum (ιCube t))⁻¹ * ‖∑ b ∈ B, cubeBump (ιCube b.1) (ρ₂ b) (ιCube t) • (q b.1 - q t)‖
        ≤ (Φ_sum (ιCube t))⁻¹ * (Φ_sum (ιCube t) * (η / 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hΦ_pos.le)
      _ = η / 2 := inv_mul_cancel_left₀ hΦ_pos.ne' _
  linarith

private lemma exists_small_notMem_image_of_contDiffOn {r c : ℕ} (hrc : r < c)
    {W_p : Set (Fin r → ℝ)} (hW : IsOpen W_p) {p : (Fin r → ℝ) → (Fin c → ℝ)}
    (hp : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) p W_p) {η : ℝ} (hη : 0 < η) :
    ∃ w : Fin c → ℝ, ‖w‖ < η ∧ ∀ x ∈ W_p, p x ≠ w := by
  let L : (Fin c → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin c) := (EuclideanSpace.equiv (Fin c) ℝ).symm
  let pE : (Fin r → ℝ) → EuclideanSpace ℝ (Fin c) := L ∘ p
  have hpE : ContDiffOn ℝ 1 pE W_p := L.contDiff.contDiffOn.comp (hp.of_le (by norm_num))
    (mapsTo_univ _ _)
  have hrc_real : (Module.finrank ℝ (Fin r → ℝ) : ℝ) < (c : ℝ) := by
    rw [Module.finrank_fin_fun]; exact Nat.cast_lt.2 hrc
  have hWp_null : μH[(c : ℝ)] W_p = 0 :=
    (Manifold.isChartHausdorffMeasureZero_modelSpace_iff (c : ℝ) W_p).1
      (Manifold.isChartHausdorffMeasureZero_of_finrank_lt hrc_real W_p)
  have himg_null : μH[(c : ℝ)] (pE '' W_p) = 0 :=
    Manifold.hausdorffMeasure_image_eq_zero_of_contDiffOn hW hpE Subset.rfl hWp_null
  have hvol_zero : volume (pE '' W_p) = 0 :=
    (Manifold.isChartHausdorffMeasureZero_euclideanSpace_iff_volume (pE '' W_p)).1
      ((Manifold.isChartHausdorffMeasureZero_modelSpace_iff (c : ℝ) (pE '' W_p)).2 himg_null)
  have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin c)) η) :=
    Metric.measure_ball_pos volume 0 hη
  have hnot_sub : ¬ ball (0 : EuclideanSpace ℝ (Fin c)) η ⊆ pE '' W_p := fun hsub ↦
    hball_pos.ne' (measure_mono_null hsub hvol_zero)
  obtain ⟨u, hu_ball, hu_notMem⟩ := not_subset.1 hnot_sub
  refine ⟨L.symm u, ?_, fun x hx hpx ↦ hu_notMem ⟨x, hx, by simp [pE, hpx]⟩⟩
  rw [mem_ball_zero_iff] at hu_ball
  exact (pi_norm_lt_iff hη).2 fun i ↦ (PiLp.norm_apply_le u i).trans_lt hu_ball

end SmoothCubeApprox

/-! ### Single-Plaque Relative Push-Off -/

section SinglePlaquePushoff

private lemma exists_thickening_disjoint_snd {X : Type*} [MetricSpace X] {r d c : ℕ}
    {K : Set (I^(Fin r))} (hK : IsClosed K) (g₀ : C(I^(Fin r), X))
    (e' : OpenPartialHomeomorph X ((Fin d → ℝ) × (Fin c → ℝ)))
    (htgt : closedBall (0 : Fin d → ℝ) 2 ×ˢ closedBall (0 : Fin c → ℝ) 2 ⊆ e'.target)
    (hdisj : ∀ t ∈ K, g₀ t ∉ e'.symm '' (closedBall 0 (3 / 2) ×ˢ {0})) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ t ∈ K, g₀ t ∉ e'.symm '' (closedBall 0 (3 / 2) ×ˢ closedBall 0 δ) := by
  let L : Set X := g₀ '' K
  have hL_closed : IsClosed L := (hK.isCompact.image g₀.continuous).isClosed
  let D : Set ((Fin d → ℝ) × (Fin c → ℝ)) := closedBall 0 (3 / 2) ×ˢ closedBall 0 (1 / 2)
  have hD_sub : D ⊆ e'.target :=
    (prod_mono (closedBall_subset_closedBall (by norm_num))
      (closedBall_subset_closedBall (by norm_num))).trans htgt
  have hD_compact : IsCompact D := isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _)
  let S : Set ((Fin d → ℝ) × (Fin c → ℝ)) := D ∩ e'.symm ⁻¹' L
  have hS_compact : IsCompact S := by
    obtain ⟨C, hC_closed, hS_eq⟩ :=
      continuousOn_iff_isClosed.1 (e'.continuousOn_symm.mono hD_sub) L hL_closed
    dsimp only [S]
    rw [inter_comm, hS_eq]
    exact hD_compact.inter_left hC_closed
  by_cases hS_ne : S.Nonempty
  · obtain ⟨p₀, hp₀S, hp₀_min⟩ :=
      hS_compact.exists_isMinOn hS_ne (continuous_norm.comp continuous_snd).continuousOn
    have hp₀_ne : p₀.2 ≠ 0 := fun hp2 ↦ by
      obtain ⟨t, htK, hgt⟩ := hp₀S.2
      exact hdisj t htK ⟨p₀, ⟨hp₀S.1.1, hp2⟩, hgt.symm⟩
    have hm_pos : 0 < ‖p₀.2‖ := norm_pos_iff.2 hp₀_ne
    let δ : ℝ := min (1 / 4) (‖p₀.2‖ / 2)
    refine ⟨δ, by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    rintro t htK ⟨q, ⟨hq1, hq2⟩, hqt⟩
    have hqD : q ∈ D := ⟨hq1, closedBall_subset_closedBall
      ((min_le_left _ _).trans (by norm_num)) hq2⟩
    have hle : ‖p₀.2‖ ≤ ‖q.2‖ := hp₀_min ⟨hqD, ⟨t, htK, hqt.symm⟩⟩
    rw [mem_closedBall_zero_iff] at hq2
    have hlt : ‖q.2‖ < ‖p₀.2‖ := by linarith [min_le_right (1 / 4) (‖p₀.2‖ / 2)]
    exact hlt.not_ge hle
  · push Not at hS_ne
    refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    rintro t htK ⟨q, ⟨hq1, hq2⟩, hqt⟩
    have hqD : q ∈ D := ⟨hq1, closedBall_subset_closedBall (by norm_num) hq2⟩
    have hqS : q ∈ S := ⟨hqD, ⟨t, htK, hqt.symm⟩⟩
    exact absurd hqS (by simp [hS_ne])

private lemma single_plaque_pushoff {X : Type*} [MetricSpace X] {r d c : ℕ} (hrc : r < c)
    {W_open : Set X} (hW_open : IsOpen W_open) {K : Set (I^(Fin r))} (hK : IsClosed K)
    (g₀ : C(I^(Fin r), X)) (hg₀_W : range g₀ ⊆ W_open)
    (e' : OpenPartialHomeomorph X ((Fin d → ℝ) × (Fin c → ℝ)))
    (htgt : closedBall (0 : Fin d → ℝ) 2 ×ˢ closedBall (0 : Fin c → ℝ) 2 ⊆ e'.target)
    (hdisj : ∀ t ∈ K, g₀ t ∉ e'.symm '' (closedBall 0 (3 / 2) ×ˢ {0}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g₁ : C(I^(Fin r), X)) (H : C(I × I^(Fin r), X)),
      (∀ t, H (0, t) = g₀ t) ∧ (∀ t, H (1, t) = g₁ t) ∧
      (∀ s, ∀ t ∈ K, H (s, t) = g₀ t) ∧ (∀ s t, H (s, t) ∈ W_open) ∧
      (∀ s t, dist (H (s, t)) (g₀ t) < ε) ∧
      (∀ t, g₁ t ∉ e'.symm '' (closedBall 0 1 ×ˢ {0})) := by
  classical
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_disj⟩ := exists_thickening_disjoint_snd hK g₀ e' htgt hdisj
  let B_outer : Set ((Fin d → ℝ) × (Fin c → ℝ)) := ball 0 (3 / 2) ×ˢ ball 0 δ
  let U_X : Set X := W_open ∩ (e'.source ∩ e' ⁻¹' B_outer)
  have hUX_open : IsOpen U_X :=
    hW_open.inter (e'.continuousOn.isOpen_inter_preimage e'.open_source
      (isOpen_ball.prod isOpen_ball))
  let V_outer : Set (I^(Fin r)) := g₀ ⁻¹' U_X
  have hV_open : IsOpen V_outer := hUX_open.preimage g₀.continuous
  let B_inner : Set ((Fin d → ℝ) × (Fin c → ℝ)) := closedBall 0 (5 / 4) ×ˢ closedBall 0 (δ / 2)
  have hB_inner_sub : B_inner ⊆ e'.target :=
    (prod_mono (closedBall_subset_closedBall (by norm_num))
      (closedBall_subset_closedBall (by linarith))).trans htgt
  have hB_inner_compact : IsCompact B_inner :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let C_inner : Set X := e'.symm '' B_inner
  have hC_inner_closed : IsClosed C_inner :=
    (hB_inner_compact.image_of_continuousOn (e'.continuousOn_symm.mono hB_inner_sub)).isClosed
  let K_inner : Set (I^(Fin r)) := g₀ ⁻¹' C_inner
  have hK_inner_compact : IsCompact K_inner := (hC_inner_closed.preimage g₀.continuous).isCompact
  have hKV : K_inner ⊆ V_outer := by
    rintro t ⟨q, ⟨hq1, hq2⟩, hqt⟩
    have hqt_tgt : q ∈ e'.target := hB_inner_sub ⟨hq1, hq2⟩
    refine ⟨hg₀_W (mem_range_self t), hqt ▸ e'.map_target hqt_tgt, ?_⟩
    rw [mem_preimage, ← hqt, e'.right_inv hqt_tgt]
    rw [mem_closedBall_zero_iff] at hq1 hq2
    exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
  obtain ⟨ε_W, hε_W, hthick_W⟩ :=
    (isCompact_range g₀.continuous).exists_thickening_subset_open hW_open hg₀_W
  let ε' : ℝ := min ε ε_W
  have hε'_pos : 0 < ε' := lt_min hε hε_W
  let D_big : Set ((Fin d → ℝ) × (Fin c → ℝ)) := closedBall 0 (3 / 2) ×ˢ closedBall 0 1
  have hD_big_sub : D_big ⊆ e'.target :=
    (prod_mono (closedBall_subset_closedBall (by norm_num))
      (closedBall_subset_closedBall (by norm_num))).trans htgt
  have hD_big_compact : IsCompact D_big :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨η_uc, hη_uc, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hD_big_compact.uniformContinuousOn_of_continuous (e'.continuousOn_symm.mono hD_big_sub))
    ε' hε'_pos
  let η : ℝ := min (δ / 9) (η_uc / 3)
  have hη_pos : 0 < η := by positivity
  let q_map : (I^(Fin r)) → (Fin c → ℝ) := fun t ↦ (e' (g₀ t)).2
  have hq_cont : ContinuousOn q_map V_outer :=
    continuous_snd.comp_continuousOn
      (e'.continuousOn.comp g₀.continuous.continuousOn fun t ht ↦ ht.2.1)
  obtain ⟨S_supp, W_p, χ, p, hS_closed, hS_sub, hWp_open, hχ_smooth, hp_smooth,
    hχ_bounds, hχ_one, hχ_zero, hp_approx⟩ :=
    exists_smoothCutoff_and_approx hK_inner_compact hV_open hKV hq_cont hη_pos
  obtain ⟨w, hw_norm, hw_miss⟩ :=
    exists_small_notMem_image_of_contDiffOn hrc hWp_open hp_smooth hη_pos
  let coord : I × (I^(Fin r)) → (Fin d → ℝ) × (Fin c → ℝ) := fun st ↦
    ((e' (g₀ st.2)).1,
      (e' (g₀ st.2)).2 + (st.1 : ℝ) • χ (ιCube st.2) • (p (ιCube st.2) - w - (e' (g₀ st.2)).2))
  let H_raw : I × (I^(Fin r)) → X := fun st ↦
    if st.2 ∈ S_supp then e'.symm (coord st) else g₀ st.2
  have hpert_norm : ∀ st : I × (I^(Fin r)), st.2 ∈ S_supp →
      ‖(st.1 : ℝ) • χ (ιCube st.2) • (p (ιCube st.2) - w - (e' (g₀ st.2)).2)‖ < 2 * η := by
    intro st hst
    have hp_lt : ‖p (ιCube st.2) - (e' (g₀ st.2)).2‖ < η := (hp_approx st.2 hst).2
    have hdiff_lt : ‖p (ιCube st.2) - w - (e' (g₀ st.2)).2‖ < 2 * η := by
      have heq : p (ιCube st.2) - w - (e' (g₀ st.2)).2 =
          (p (ιCube st.2) - (e' (g₀ st.2)).2) - w := by abel
      rw [heq]; linarith [norm_sub_le (p (ιCube st.2) - (e' (g₀ st.2)).2) w]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg st.1.2.1, Real.norm_of_nonneg (hχ_bounds _).1]
    have h1 : (st.1 : ℝ) * χ (ιCube st.2) ≤ 1 := by
      simpa only [mul_one] using mul_le_mul st.1.2.2 (hχ_bounds _).2 (hχ_bounds _).1 zero_le_one
    calc (st.1 : ℝ) * (χ (ιCube st.2) * ‖p (ιCube st.2) - w - (e' (g₀ st.2)).2‖)
        = ((st.1 : ℝ) * χ (ιCube st.2)) * ‖p (ιCube st.2) - w - (e' (g₀ st.2)).2‖ :=
          (mul_assoc _ _ _).symm
      _ ≤ 1 * ‖p (ιCube st.2) - w - (e' (g₀ st.2)).2‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 2 * η := by simpa only [one_mul] using hdiff_lt
  have hcoord_Dbig : ∀ st : I × (I^(Fin r)), st.2 ∈ S_supp →
      e' (g₀ st.2) ∈ D_big ∧ coord st ∈ D_big := by
    intro st hst
    have htV : st.2 ∈ V_outer := hS_sub hst
    have h1 : (e' (g₀ st.2)).1 ∈ closedBall 0 (3 / 2) := ball_subset_closedBall htV.2.2.1
    have h2_norm : ‖(e' (g₀ st.2)).2‖ < δ := mem_ball_zero_iff.1 htV.2.2.2
    have hpert := hpert_norm st hst
    have hη_le : η ≤ δ / 9 := min_le_left _ _
    refine ⟨⟨h1, mem_closedBall_zero_iff.2 (by linarith)⟩, ⟨h1, mem_closedBall_zero_iff.2 ?_⟩⟩
    calc ‖(coord st).2‖
        ≤ ‖(e' (g₀ st.2)).2‖ +
            ‖(st.1 : ℝ) • χ (ιCube st.2) • (p (ιCube st.2) - w - (e' (g₀ st.2)).2)‖ :=
          norm_add_le _ _
      _ ≤ 1 := by linarith
  let V_p : Set (I^(Fin r)) := V_outer ∩ ιCube ⁻¹' W_p
  have hVp_open : IsOpen V_p := hV_open.inter (hWp_open.preimage continuous_ιCube)
  have hS_sub_Vp : S_supp ⊆ V_p := fun t ht ↦ ⟨hS_sub ht, (hp_approx t ht).1⟩
  have hH_eq_on_Vp : ∀ st : I × (I^(Fin r)), st.2 ∈ V_p →
      H_raw st = e'.symm (coord st) ∧ coord st ∈ e'.target := by
    intro st hst
    by_cases hS : st.2 ∈ S_supp
    · exact ⟨ite_eq_left hS, hD_big_sub (hcoord_Dbig st hS).2⟩
    · have hχ0 : χ (ιCube st.2) = 0 := hχ_zero st.2 hS
      have hcoord_eq : coord st = e' (g₀ st.2) := by simp [coord, hχ0]
      have hsrc : g₀ st.2 ∈ e'.source := hst.1.2.1
      rw [show H_raw st = g₀ st.2 from ite_eq_right hS, hcoord_eq, e'.left_inv hsrc]
      exact ⟨rfl, e'.map_source hsrc⟩
  have hH_cont : Continuous H_raw := by
    rw [continuous_iff_continuousAt]
    intro st
    by_cases hS : st.2 ∈ S_supp
    · have hmem : st ∈ (univ : Set I) ×ˢ V_p := ⟨mem_univ _, hS_sub_Vp hS⟩
      have heg : ContinuousOn (e' ∘ g₀ ∘ Prod.snd) ((univ : Set I) ×ˢ V_p) :=
        e'.continuousOn.comp (g₀.continuous.comp continuous_snd).continuousOn
          fun z hz ↦ hz.2.1.2.1
      have hp_on : ContinuousOn (p ∘ ιCube ∘ Prod.snd) ((univ : Set I) ×ˢ V_p) :=
        hp_smooth.continuousOn.comp (continuous_ιCube.comp continuous_snd).continuousOn
          fun z hz ↦ hz.2.2
      have hχ_on : ContinuousOn (χ ∘ ιCube ∘ Prod.snd) ((univ : Set I) ×ˢ V_p) :=
        (hχ_smooth.continuous.comp (continuous_ιCube.comp continuous_snd)).continuousOn
      have hs_on : ContinuousOn (fun z : I × (I^(Fin r)) ↦ (z.1 : ℝ)) ((univ : Set I) ×ˢ V_p) :=
        (continuous_subtype_val.comp continuous_fst).continuousOn
      have hcoord_cont : ContinuousOn coord ((univ : Set I) ×ˢ V_p) :=
        (continuous_fst.comp_continuousOn heg).prodMk
          ((continuous_snd.comp_continuousOn heg).add
            (hs_on.smul (hχ_on.smul ((hp_on.sub continuousOn_const).sub
              (continuous_snd.comp_continuousOn heg)))))
      have hsymm_cont : ContinuousOn (fun z ↦ e'.symm (coord z)) ((univ : Set I) ×ˢ V_p) :=
        e'.continuousOn_symm.comp hcoord_cont fun z hz ↦ (hH_eq_on_Vp z hz.2).2
      have hH_on : ContinuousOn H_raw ((univ : Set I) ×ˢ V_p) :=
        hsymm_cont.congr fun z hz ↦ (hH_eq_on_Vp z hz.2).1
      exact (hH_on st hmem).continuousAt ((isOpen_univ.prod hVp_open).mem_nhds hmem)
    · have hmem : st ∈ (univ : Set I) ×ˢ S_suppᶜ := ⟨mem_univ _, hS⟩
      have hH_on : ContinuousOn H_raw ((univ : Set I) ×ˢ S_suppᶜ) :=
        (g₀.continuous.comp continuous_snd).continuousOn.congr fun z hz ↦ ite_eq_right hz.2
      exact (hH_on st hmem).continuousAt ((isOpen_univ.prod hS_closed.isOpen_compl).mem_nhds hmem)
  let H_map : C(I × I^(Fin r), X) := ⟨H_raw, hH_cont⟩
  let g₁ : C(I^(Fin r), X) :=
    ⟨fun t ↦ H_map (1, t), H_map.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hH_dist : ∀ s t, dist (H_map (s, t)) (g₀ t) < ε' := by
    intro s t
    by_cases hS : t ∈ S_supp
    · have hraw : H_map (s, t) = e'.symm (coord (s, t)) := ite_eq_left hS
      have hDb := hcoord_Dbig (s, t) hS
      have hsrc : g₀ t ∈ e'.source := (hS_sub hS).2.1
      rw [hraw, (e'.left_inv hsrc).symm]
      refine huc (coord (s, t)) hDb.2 (e' (g₀ t)) hDb.1 ?_
      have hd_prod : dist (coord (s, t)) (e' (g₀ t)) =
          ‖(s : ℝ) • χ (ιCube t) • (p (ιCube t) - w - (e' (g₀ t)).2)‖ := by
        rw [Prod.dist_eq]; dsimp only [coord]
        rw [dist_self, dist_eq_norm, add_sub_cancel_left]
        exact max_eq_right (norm_nonneg _)
      rw [hd_prod]
      linarith [hpert_norm (s, t) hS, min_le_right (δ / 9) (η_uc / 3)]
    · rw [show H_map (s, t) = g₀ t from ite_eq_right hS, dist_self]; exact hε'_pos
  refine ⟨g₁, H_map, ?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases hS : t ∈ S_supp
    · have hsrc : g₀ t ∈ e'.source := (hS_sub hS).2.1
      have h0 : coord (0, t) = e' (g₀ t) := by simp [coord]
      rw [show H_map (0, t) = e'.symm (coord (0, t)) from ite_eq_left hS, h0, e'.left_inv hsrc]
    · exact ite_eq_right hS
  · intro s t htK
    refine ite_eq_right fun htS ↦ ?_
    have htV : t ∈ V_outer := hS_sub htS
    exact hδ_disj t htK ⟨e' (g₀ t), ⟨ball_subset_closedBall htV.2.2.1,
      ball_subset_closedBall htV.2.2.2⟩, e'.left_inv htV.2.1⟩
  · exact fun s t ↦ hthick_W (mem_thickening_iff.2 ⟨g₀ t, mem_range_self t,
      (hH_dist s t).trans_le (min_le_right _ _)⟩)
  · exact fun s t ↦ (hH_dist s t).trans_le (min_le_left _ _)
  · rintro t ⟨q, ⟨hq1, hq2⟩, hqt⟩
    have hqt' : H_raw (1, t) = e'.symm q := hqt.symm
    have hq_tgt : q ∈ e'.target := htgt ⟨closedBall_subset_closedBall (by norm_num) hq1,
      by rw [mem_singleton_iff.1 hq2]; exact mem_closedBall_self (by norm_num)⟩
    have hq2_zero : q.2 = 0 := mem_singleton_iff.1 hq2
    by_cases hS : t ∈ S_supp
    · rw [show H_raw (1, t) = e'.symm (coord (1, t)) from ite_eq_left hS] at hqt'
      have hcoord_tgt : coord (1, t) ∈ e'.target := hD_big_sub (hcoord_Dbig (1, t) hS).2
      have heq_q : coord (1, t) = q := e'.symm.injOn hcoord_tgt hq_tgt hqt'
      have hc2_zero : (coord (1, t)).2 = 0 := (congrArg Prod.snd heq_q).trans hq2_zero
      by_cases hKi : t ∈ K_inner
      · have hc2_eq : (coord (1, t)).2 = p (ιCube t) - w := by
          simp only [coord, Icc.coe_one, one_smul, hχ_one t hKi]; abel
        rw [hc2_eq, sub_eq_zero] at hc2_zero
        exact hw_miss (ιCube t) (hp_approx t hS).1 hc2_zero
      · have hc1_eq : (e' (g₀ t)).1 = q.1 := by
          simpa only [coord] using congrArg Prod.fst heq_q
        have hc1_le : (e' (g₀ t)).1 ∈ closedBall 0 (5 / 4) :=
          hc1_eq ▸ closedBall_subset_closedBall (by norm_num) hq1
        have hsrc : g₀ t ∈ e'.source := (hS_sub hS).2.1
        have hnot_cb2 : (e' (g₀ t)).2 ∉ closedBall 0 (δ / 2) := fun hcb2 ↦
          hKi ⟨e' (g₀ t), ⟨hc1_le, hcb2⟩, e'.left_inv hsrc⟩
        rw [mem_closedBall_zero_iff, not_le] at hnot_cb2
        have hpos_norm : 0 < ‖(coord (1, t)).2‖ := by
          have htri := norm_add_le ((coord (1, t)).2)
            (-((1 : I) : ℝ) • χ (ιCube t) • (p (ιCube t) - w - (e' (g₀ t)).2))
          have hcancel : (coord (1, t)).2 +
              (-((1 : I) : ℝ) • χ (ιCube t) • (p (ιCube t) - w - (e' (g₀ t)).2)) =
              (e' (g₀ t)).2 := by
            simp only [coord, neg_smul, add_neg_cancel_right]
          rw [hcancel, neg_smul, norm_neg] at htri
          linarith [hpert_norm (1, t) hS, min_le_left (δ / 9) (η_uc / 3)]
        rw [hc2_zero, norm_zero] at hpos_norm
        exact lt_irrefl 0 hpos_norm
    · rw [show H_raw (1, t) = g₀ t from ite_eq_right hS] at hqt'
      have ht_Ki : t ∈ K_inner :=
        ⟨q, ⟨closedBall_subset_closedBall (by norm_num) hq1,
          hq2_zero ▸ mem_closedBall_self (by positivity)⟩, hqt'.symm⟩
      linarith [hχ_one t ht_Ki, hχ_zero t hS]

end SinglePlaquePushoff

/-! ### Uniform Convergence and Countable Plaque Push-Off -/

section CountablePlaquePushoff

private lemma geometric_half_dist_le {X : Type*} [PseudoMetricSpace X] {u : ℕ → X} {C : ℝ}
    {n : ℕ} (hstep : ∀ k, n ≤ k → dist (u (k + 1)) (u k) ≤ (1 / 2 : ℝ) ^ (k + 2) * C)
    {N : ℕ} (hnN : n ≤ N) :
    dist (u N) (u n) ≤ ((1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (N + 1)) * C := by
  induction hnN with
  | refl => simp
  | @step m hnm ih =>
    calc dist (u (m + 1)) (u n)
        ≤ dist (u (m + 1)) (u m) + dist (u m) (u n) := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) ^ (m + 2) * C + ((1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (m + 1)) * C :=
          add_le_add (hstep m hnm) ih
      _ = ((1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (m + 2)) * C := by ring

private lemma exists_uniformLimit_of_geometric {Z X : Type*} [TopologicalSpace Z] [MetricSpace X]
    {W_comp : Set X} (hW_comp : IsCompact W_comp) (F : ℕ → C(Z, X))
    (hF_mem : ∀ n z, F n z ∈ W_comp)
    (hF_step : ∀ n z, dist (F (n + 1) z) (F n z) ≤ (1 / 2 : ℝ) ^ (n + 2)) :
    ∃ F_lim : C(Z, X), ∀ z, Tendsto (fun n ↦ F n z) atTop (𝓝 (F_lim z)) := by
  have hpair : ∀ z n N, n ≤ N → dist (F N z) (F n z) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro z n N hnN
    have h1 := geometric_half_dist_le (u := fun k ↦ F k z) (C := 1)
      (fun k _ ↦ by simpa only [mul_one] using hF_step k z) hnN
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ (N + 1) by positivity]
  have hcauchy : ∀ z, CauchySeq (fun n ↦ F n z) := fun z ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N₀, fun a ha b hb ↦ ?_⟩
    rcases le_total a b with hab | hba
    · calc dist (F a z) (F b z) = dist (F b z) (F a z) := dist_comm _ _
        _ ≤ (1 / 2 : ℝ) ^ (a + 1) := hpair z a b hab
        _ ≤ (1 / 2 : ℝ) ^ N₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < ε := hN₀
    · calc dist (F a z) (F b z) ≤ (1 / 2 : ℝ) ^ (b + 1) := hpair z b a hba
        _ ≤ (1 / 2 : ℝ) ^ N₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ < ε := hN₀
  have hlim_ex : ∀ z, ∃ y ∈ W_comp, Tendsto (fun n ↦ F n z) atTop (𝓝 y) := fun z ↦
    cauchySeq_tendsto_of_isComplete hW_comp.isComplete (fun n ↦ hF_mem n z) (hcauchy z)
  choose f_lim _ hf_tendsto using hlim_ex
  have hunif : TendstoUniformly (fun n z ↦ F n z) f_lim atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn z ↦ ?_⟩
    have hle : dist (f_lim z) (F n z) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      refine le_of_tendsto ((hf_tendsto z).dist tendsto_const_nhds) ?_
      rw [eventually_atTop]; exact ⟨n, fun N hN ↦ hpair z n N hN⟩
    calc dist (f_lim z) (F n z) ≤ (1 / 2 : ℝ) ^ (n + 1) := hle
      _ ≤ (1 / 2 : ℝ) ^ N₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < ε := hN₀
  exact ⟨⟨f_lim, hunif.continuous ((Eventually.of_forall fun n ↦ (F n).continuous).frequently)⟩,
    hf_tendsto⟩

/-- Relative cube push-off away from a countable family of normalized model plaques: on any locally
compact metric space $X$, if a continuous map $f : C(I^r, X)$ misses every extended plaque
$e_i^{-1}(\overline{B}(0, 3/2) \times \{0\})$ on a closed subset $K \subseteq I^r$ and every normal
codimension satisfies $r < c_i$, then $f$ is homotopic relative to $K$ to a continuous map $g$
missing every plaque $e_i^{-1}(\overline{B}(0, 1) \times \{0\})$ everywhere on $I^r$. -/
theorem countable_plaque_pushoff {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {r : ℕ} {K : Set (I^(Fin r))} (hK : IsClosed K) (f : C(I^(Fin r), X))
    (d c : ℕ → ℕ)
    (e : ∀ i, OpenPartialHomeomorph X ((Fin (d i) → ℝ) × (Fin (c i) → ℝ)))
    (hrc : ∀ i, r < c i)
    (htgt : ∀ i, closedBall (0 : Fin (d i) → ℝ) 2 ×ˢ closedBall (0 : Fin (c i) → ℝ) 2 ⊆
      (e i).target)
    (hdisj : ∀ i, ∀ t ∈ K, f t ∉ (e i).symm '' (closedBall 0 (3 / 2) ×ˢ {0})) :
    ∃ g : C(I^(Fin r), X),
      (∀ i t, g t ∉ (e i).symm '' (closedBall 0 1 ×ˢ {0})) ∧
      Nonempty (f.HomotopyRel g K) := by
  classical
  obtain ⟨W_comp, hW_comp, hf_W⟩ := exists_compact_superset (isCompact_range f.continuous)
  let W_open : Set X := interior W_comp
  have hW_open : IsOpen W_open := isOpen_interior
  let C_plaque : ℕ → Set X := fun i ↦ (e i).symm '' (closedBall 0 1 ×ˢ {0})
  have hC_closed : ∀ i, IsClosed (C_plaque i) := fun i ↦ by
    have hsub : closedBall (0 : Fin (d i) → ℝ) 1 ×ˢ ({0} : Set (Fin (c i) → ℝ)) ⊆ (e i).target :=
      (prod_mono (closedBall_subset_closedBall (by norm_num))
        (singleton_subset_iff.2 (mem_closedBall_self (by norm_num)))).trans (htgt i)
    exact (((isCompact_closedBall _ _).prod isCompact_singleton).image_of_continuousOn
      ((e i).continuousOn_symm.mono hsub)).isClosed
  have hC_ne : ∀ i, (C_plaque i).Nonempty := fun i ↦
    ⟨(e i).symm (0, 0), (0, 0), ⟨mem_closedBall_self zero_le_one, rfl⟩, rfl⟩
  let ValidState (g₀ : C(I^(Fin r), X)) (μ : ℝ) : Prop :=
    range g₀ ⊆ W_open ∧ (∀ t ∈ K, g₀ t = f t) ∧ 0 < μ ∧ μ ≤ 1
  have hnext : ∀ (n : ℕ) (st : {p : C(I^(Fin r), X) × ℝ // ValidState p.1 p.2}),
      ∃ (g₁ : C(I^(Fin r), X)) (H : C(I × I^(Fin r), X)) (d_sep : ℝ),
        ValidState g₁ (min st.1.2 d_sep) ∧ 0 < d_sep ∧
        (∀ t, d_sep ≤ infDist (g₁ t) (C_plaque n)) ∧
        (∀ t, H (0, t) = st.1.1 t) ∧ (∀ t, H (1, t) = g₁ t) ∧
        (∀ s, ∀ t ∈ K, H (s, t) = f t) ∧ (∀ s t, H (s, t) ∈ W_open) ∧
        (∀ s t, dist (H (s, t)) (st.1.1 t) ≤ (1 / 2 : ℝ) ^ (n + 2) * st.1.2) := by
    intro n ⟨⟨g₀, μ⟩, hg₀_W, hg₀_K, hμ_pos, hμ_le⟩
    have hdisj_n : ∀ t ∈ K, g₀ t ∉ (e n).symm '' (closedBall 0 (3 / 2) ×ˢ {0}) := fun t htK ↦ by
      rw [hg₀_K t htK]; exact hdisj n t htK
    have hε_pos : 0 < (1 / 2 : ℝ) ^ (n + 2) * μ := by positivity
    obtain ⟨g₁, H, hH0, hH1, hHK, hHW, hHdist, hg₁_miss⟩ :=
      single_plaque_pushoff (hrc n) hW_open hK g₀ hg₀_W (e n) (htgt n) hdisj_n hε_pos
    obtain ⟨t₀, -, ht₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      ((continuous_infDist_pt (C_plaque n)).comp g₁.continuous).continuousOn
    let d_sep : ℝ := infDist (g₁ t₀) (C_plaque n)
    have hd_pos : 0 < d_sep :=
      ((hC_closed n).notMem_iff_infDist_pos (hC_ne n)).1 (hg₁_miss t₀)
    refine ⟨g₁, H, d_sep, ?_, hd_pos, fun t ↦ ht₀_min (mem_univ t), hH0, hH1, ?_, hHW,
      fun s t ↦ (hHdist s t).le⟩
    · refine ⟨?_, ?_, lt_min hμ_pos hd_pos, (min_le_left _ _).trans hμ_le⟩
      · rintro _ ⟨t, rfl⟩; rw [← hH1 t]; exact hHW 1 t
      · intro t htK; rw [← hH1 t, hHK 1 t htK, hg₀_K t htK]
    · intro s t htK; rw [hHK s t htK, hg₀_K t htK]
  let seq : ℕ → {p : C(I^(Fin r), X) × ℝ // ValidState p.1 p.2} :=
    Nat.rec ⟨(f, 1), hf_W, fun _ _ ↦ rfl, zero_lt_one, le_rfl⟩ fun n st ↦
      ⟨((hnext n st).choose, min st.1.2 (hnext n st).choose_spec.choose_spec.choose),
        (hnext n st).choose_spec.choose_spec.choose_spec.1⟩
  let g_seq : ℕ → C(I^(Fin r), X) := fun n ↦ (seq n).1.1
  let μ_seq : ℕ → ℝ := fun n ↦ (seq n).1.2
  let H_seq : ℕ → C(I × I^(Fin r), X) := fun n ↦ (hnext n (seq n)).choose_spec.choose
  let d_seq : ℕ → ℝ := fun n ↦ (hnext n (seq n)).choose_spec.choose_spec.choose
  have hspec (n : ℕ) := (hnext n (seq n)).choose_spec.choose_spec.choose_spec
  have hg_succ (n : ℕ) : g_seq (n + 1) = (hnext n (seq n)).choose := rfl
  have hμ_succ (n : ℕ) : μ_seq (n + 1) = min (μ_seq n) (d_seq n) := rfl
  have hμ_antitone : Antitone μ_seq := antitone_nat_of_succ_le fun n ↦ by
    rw [hμ_succ]; exact min_le_left _ _
  have hμ_le_one (n : ℕ) : μ_seq n ≤ 1 := (seq n).2.2.2.2
  have hg_step_μ (n : ℕ) (t : I^(Fin r)) :
      dist (g_seq (n + 1) t) (g_seq n t) ≤ (1 / 2 : ℝ) ^ (n + 2) * μ_seq n := by
    rw [hg_succ n, ← (hspec n).2.2.2.2.1 t]; exact (hspec n).2.2.2.2.2.2.2 1 t
  let brk : ℕ → ℝ := fun n ↦ 1 - (1 / 2 : ℝ) ^ n
  let φ_step : ∀ n : ℕ, C(I × I^(Fin r), X) := fun n ↦
    ⟨fun st ↦ H_seq n (projIcc 0 1 zero_le_one (2 ^ (n + 1) * ((st.1 : ℝ) - brk n)), st.2),
      (H_seq n).continuous.comp
        ((continuous_projIcc.comp (continuous_const.mul
          ((continuous_subtype_val.comp continuous_fst).sub continuous_const))).prodMk
          continuous_snd)⟩
  have hφ_at_brk (n : ℕ) (st : I × I^(Fin r)) (hst : (st.1 : ℝ) = brk n) :
      φ_step n st = g_seq n st.2 := by
    change H_seq n (projIcc 0 1 zero_le_one (2 ^ (n + 1) * ((st.1 : ℝ) - brk n)), st.2) =
      g_seq n st.2
    rw [hst, sub_self, mul_zero, projIcc_of_le_left zero_le_one le_rfl]
    exact (hspec n).2.2.2.1 st.2
  have hφ_after (n : ℕ) (st : I × I^(Fin r)) (hst : brk (n + 1) ≤ (st.1 : ℝ)) :
      φ_step n st = g_seq (n + 1) st.2 := by
    change H_seq n (projIcc 0 1 zero_le_one (2 ^ (n + 1) * ((st.1 : ℝ) - brk n)), st.2) =
      g_seq (n + 1) st.2
    have hge1 : 1 ≤ 2 ^ (n + 1) * ((st.1 : ℝ) - brk n) := by
      have hdiff : (1 / 2 : ℝ) ^ (n + 1) ≤ (st.1 : ℝ) - brk n := by
        have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by rw [pow_succ]; ring
        dsimp only [brk] at hst ⊢; linarith
      calc (1 : ℝ) = 2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) := by rw [← mul_pow]; norm_num
        _ ≤ 2 ^ (n + 1) * ((st.1 : ℝ) - brk n) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
    rw [projIcc_of_right_le zero_le_one hge1, hg_succ n]
    exact (hspec n).2.2.2.2.1 st.2
  let F_rec : ∀ n : ℕ,
      {F : C(I × I^(Fin r), X) // ∀ st, brk n ≤ (st.1 : ℝ) → F st = g_seq n st.2} :=
    Nat.rec ⟨⟨fun st ↦ f st.2, f.continuous.comp continuous_snd⟩, fun _ _ ↦ rfl⟩
      fun n prev ↦
        ⟨⟨fun st ↦ if (st.1 : ℝ) ≤ brk n then prev.1 st else φ_step n st,
            Continuous.if_le prev.1.continuous (φ_step n).continuous
              (continuous_subtype_val.comp continuous_fst) continuous_const
              (fun st hst ↦ (prev.2 st hst.symm.le).trans (hφ_at_brk n st hst).symm)⟩,
          fun st hst ↦ by
            change brk (n + 1) ≤ (st.1 : ℝ) at hst
            have hgt : brk n < (st.1 : ℝ) := by
              have hpow : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n :=
                pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
              dsimp only [brk] at hst ⊢; linarith
            change (if (st.1 : ℝ) ≤ brk n then prev.1 st else φ_step n st) = g_seq (n + 1) st.2
            rw [ite_eq_right (not_le.2 hgt)]
            exact hφ_after n st hst⟩
  let F_seq : ℕ → C(I × I^(Fin r), X) := fun n ↦ (F_rec n).1
  have hF_succ_apply (n : ℕ) (st : I × I^(Fin r)) :
      F_seq (n + 1) st = if (st.1 : ℝ) ≤ brk n then F_seq n st else φ_step n st := rfl
  have hF_mem : ∀ n st, F_seq n st ∈ W_comp := by
    intro n
    induction n with
    | zero => exact fun st ↦ interior_subset (hf_W (mem_range_self st.2))
    | succ n ih =>
      intro st; rw [hF_succ_apply]
      by_cases hle : (st.1 : ℝ) ≤ brk n
      · rw [ite_eq_left hle]; exact ih st
      · rw [ite_eq_right hle]; exact interior_subset ((hspec n).2.2.2.2.2.2.1 _ _)
  have hF_zero : ∀ n t, F_seq n (0, t) = f t := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro t
      have h0le : ((0 : I) : ℝ) ≤ brk n := by
        dsimp only [brk]; simp only [Icc.coe_zero]
        linarith [pow_le_one₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := n)]
      rw [hF_succ_apply, ite_eq_left h0le, ih]
  have hF_K : ∀ n s, ∀ t ∈ K, F_seq n (s, t) = f t := by
    intro n
    induction n with
    | zero => exact fun _ _ _ ↦ rfl
    | succ n ih =>
      intro s t htK; rw [hF_succ_apply]
      by_cases hle : (s : ℝ) ≤ brk n
      · rw [ite_eq_left hle]; exact ih s t htK
      · rw [ite_eq_right hle]; exact (hspec n).2.2.2.2.2.1 _ t htK
  have hF_step : ∀ n st, dist (F_seq (n + 1) st) (F_seq n st) ≤ (1 / 2 : ℝ) ^ (n + 2) := by
    intro n st; rw [hF_succ_apply]
    by_cases hle : (st.1 : ℝ) ≤ brk n
    · rw [ite_eq_left hle, dist_self]; positivity
    · rw [ite_eq_right hle, (F_rec n).2 st (le_of_not_ge hle)]
      calc dist (φ_step n st) (g_seq n st.2)
          ≤ (1 / 2 : ℝ) ^ (n + 2) * μ_seq n := (hspec n).2.2.2.2.2.2.2 _ st.2
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) * 1 :=
            mul_le_mul_of_nonneg_left (hμ_le_one n) (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 2) := mul_one _
  obtain ⟨H_lim, hH_tendsto⟩ := exists_uniformLimit_of_geometric hW_comp F_seq hF_mem hF_step
  let g_lim : C(I^(Fin r), X) :=
    ⟨fun t ↦ H_lim (1, t), H_lim.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hg_tendsto : ∀ t, Tendsto (fun n ↦ g_seq n t) atTop (𝓝 (g_lim t)) := fun t ↦ by
    have heq : (fun n ↦ g_seq n t) = (fun n ↦ F_seq n (1, t)) := by
      ext n; symm; refine (F_rec n).2 (1, t) ?_
      dsimp only [brk]; simp only [Icc.coe_one]
      linarith [show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]
    rw [heq]; exact hH_tendsto (1, t)
  refine ⟨g_lim, fun m t ↦ ?_, ?_⟩
  · have hstep_m : ∀ k, m + 1 ≤ k →
        dist (g_seq (k + 1) t) (g_seq k t) ≤ (1 / 2 : ℝ) ^ (k + 2) * d_seq m := fun k hk ↦ by
      have hμ_le_d : μ_seq k ≤ d_seq m :=
        (hμ_antitone hk).trans (by rw [hμ_succ]; exact min_le_right _ _)
      exact (hg_step_μ k t).trans (mul_le_mul_of_nonneg_left hμ_le_d (by positivity))
    have hbound_N : ∀ N, m + 1 ≤ N → dist (g_seq N t) (g_seq (m + 1) t) ≤ d_seq m / 2 := by
      intro N hN
      have h1 := geometric_half_dist_le (u := fun k ↦ g_seq k t) hstep_m hN
      have hd_pos : 0 < d_seq m := (hspec m).2.1
      have hpow_le : (1 / 2 : ℝ) ^ (m + 2) - (1 / 2 : ℝ) ^ (N + 1) ≤ 1 / 2 := by
        have hle1 : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [show 0 ≤ (1 / 2 : ℝ) ^ (N + 1) by positivity]
      calc dist (g_seq N t) (g_seq (m + 1) t)
          ≤ ((1 / 2 : ℝ) ^ (m + 2) - (1 / 2 : ℝ) ^ (N + 1)) * d_seq m := h1
        _ ≤ (1 / 2) * d_seq m := mul_le_mul_of_nonneg_right hpow_le hd_pos.le
        _ = d_seq m / 2 := by ring
    have hdist_lim : dist (g_lim t) (g_seq (m + 1) t) ≤ d_seq m / 2 := by
      refine le_of_tendsto ((hg_tendsto t).dist tendsto_const_nhds) ?_
      rw [eventually_atTop]; exact ⟨m + 1, hbound_N⟩
    have hd_pos : 0 < d_seq m := (hspec m).2.1
    have hd_inf : d_seq m ≤ infDist (g_seq (m + 1) t) (C_plaque m) := by
      rw [hg_succ m]; exact (hspec m).2.2.1 t
    have htri : infDist (g_seq (m + 1) t) (C_plaque m) ≤
        infDist (g_lim t) (C_plaque m) + dist (g_seq (m + 1) t) (g_lim t) :=
      infDist_le_infDist_add_dist
    rw [dist_comm] at htri
    intro hmem
    linarith [infDist_zero_of_mem hmem]
  · exact ⟨{
      toContinuousMap := H_lim
      map_zero_left := fun t ↦ tendsto_nhds_unique (hH_tendsto (0, t))
        (by simpa only [hF_zero] using tendsto_const_nhds)
      map_one_left := fun _ ↦ rfl
      prop' := fun s t htK ↦ tendsto_nhds_unique (hH_tendsto (s, t))
        (by simpa only [hF_K _ s t htK] using tendsto_const_nhds) }⟩

end CountablePlaquePushoff

end Papers.arxiv_2405_06190
