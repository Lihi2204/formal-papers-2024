module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.Defs
public import Papers.arxiv_2406_14317.FluxLemmas
public import Papers.arxiv_2406_14317.DGSEMAlgebra
public import Papers.arxiv_2406_14317.BackwardEulerCore

import Mathlib.Topology.Order.Compact

/-!
# Backward Euler Implicit DGSEM Weighted `L¹` Uniqueness

Exponentially weighted `L¹` uniqueness (`unique_backwardEuler_gen`) for bounded solutions of the
backward Euler 2D DGSEM scheme with local graph viscosity (`arXiv:2406.14317`, Theorem 3.2
uniqueness). All declarations rely only on standard Lean axioms.

## Source correspondence

- `article_implicit_DGSEM_scalar_NL_eqn.tex` (`arXiv:2406.14317`):
  - `th:exist_uniq_sol_BE_GV` uniqueness (L647–745).
- See `Papers/arxiv-2406.14317/README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology NNReal
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private abbrev DGField (K : Type*) (p : ℕ) := K → Fin (p + 1) → Fin (p + 1) → ℝ

/-! ### Weighted `L¹` Contraction and Uniqueness Engine -/

section UniquenessEngine

private lemma abs_stiffness_sub_transpose_le {p : ℕ} (hp : 1 ≤ p) (i k : Fin (p + 1)) :
    |stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i| ≤
      2 * gllRefWeights p i * gllRefWeights p k * maxOffDiagDiffRatio p := by
  by_cases hik : i = k
  · subst hik; simp only [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (gllRefWeights_pos hp i).le)
      (gllRefWeights_pos hp i).le) (maxOffDiagDiffRatio_nonneg p)
  · simp only [stiffnessMatrix_apply]
    have h1 := mul_le_mul_of_nonneg_left (div_maxOffDiagDiffRatio_mul hp i k hik)
      (gllRefWeights_pos hp i).le
    have h2 := mul_le_mul_of_nonneg_left (div_maxOffDiagDiffRatio_mul hp k i (Ne.symm hik))
      (gllRefWeights_pos hp k).le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (gllRefWeights_pos hp i),
      abs_of_pos (gllRefWeights_pos hp k)]; linarith

private lemma stiffness_sub_mul_le_half {p : ℕ} (hp : 1 ≤ p) {L_ec dk : ℝ} (hLec : 0 ≤ L_ec)
    (hd : 4 * L_ec * maxOffDiagDiffRatio p ≤ dk) (i k : Fin (p + 1)) :
    |stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
        stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i| * L_ec ≤
      (1 / 2 : ℝ) * dk * gllRefWeights p i * gllRefWeights p k := by
  have hwi := (gllRefWeights_pos hp i).le; have hwk := (gllRefWeights_pos hp k).le
  calc |stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) i k -
          stiffnessMatrix (gllRefWeights p) (gllDiffMatrix p) k i| * L_ec
      ≤ (2 * gllRefWeights p i * gllRefWeights p k * maxOffDiagDiffRatio p) * L_ec :=
          mul_le_mul_of_nonneg_right (abs_stiffness_sub_transpose_le hp i k) hLec
    _ = ((1 / 2 : ℝ) * (4 * L_ec * maxOffDiagDiffRatio p)) * gllRefWeights p i *
          gllRefWeights p k := by ring
    _ ≤ ((1 / 2 : ℝ) * dk) * gllRefWeights p i * gllRefWeights p k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd (by norm_num)) hwi) hwk
    _ = _ := by ring

private lemma monotoneOn_skewFlux_gen {Qik Qki L_ec dk ωi ωk : ℝ} {n : Vec2} {S : Set ℝ}
    {g : ℝ → ℝ → Vec2 → ℝ} (hQ : |Qik - Qki| * L_ec ≤ (1 / 2 : ℝ) * dk * ωi * ωk)
    (hg : ∀ b ∈ S, ∀ a₁ ∈ S, ∀ a₂ ∈ S, |g a₁ b n - g a₂ b n| ≤ L_ec * ‖n‖ * |a₁ - a₂|)
    {b : ℝ} (hb : b ∈ S) :
    MonotoneOn (fun a ↦ (Qik - Qki) * g a b n + (1 / 2 : ℝ) * dk * ωi * ωk * ‖n‖ * (a - b)) S :=
  fun a₁ ha₁ a₂ ha₂ ha ↦ by
    have h1 : (Qik - Qki) * (g a₁ b n - g a₂ b n) ≤ |Qik - Qki| * (L_ec * ‖n‖ * (a₂ - a₁)) :=
      (le_abs_self _).trans <| by
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← abs_of_nonneg (sub_nonneg.mpr ha), abs_sub_comm a₂ a₁]
        exact hg b hb a₁ ha₁ a₂ ha₂
    have h2 : |Qik - Qki| * (L_ec * ‖n‖ * (a₂ - a₁)) ≤
        ((1 / 2 : ℝ) * dk * ωi * ωk) * (‖n‖ * (a₂ - a₁)) := by
      rw [show |Qik - Qki| * (L_ec * ‖n‖ * (a₂ - a₁)) =
          (|Qik - Qki| * L_ec) * (‖n‖ * (a₂ - a₁)) by ring]
      exact mul_le_mul_of_nonneg_right hQ (mul_nonneg (norm_nonneg n) (sub_nonneg.mpr ha))
    linarith

private lemma monotoneOn_dgsemSkewFluxX {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {hEc : ℝ → ℝ → Vec2 → ℝ} {m M L_ec : ℝ} (hLec : 0 ≤ L_ec)
    (hEc_lip : ∀ b ∈ Set.Icc m M, ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M, ∀ n : Vec2,
      |hEc a₁ b n - hEc a₂ b n| ≤ L_ec * ‖n‖ * |a₁ - a₂|)
    {d : K → ℝ} (κ : K) (hd : 4 * L_ec * maxOffDiagDiffRatio p ≤ d κ)
    (i k j : Fin (p + 1)) {b : ℝ} (hb : b ∈ Set.Icc m M) :
    MonotoneOn (fun a ↦ dgsemSkewFluxX mesh hEc d κ i k j a b) (Set.Icc m M) := by
  simp only [dgsemSkewFluxX_def]
  exact monotoneOn_skewFlux_gen (stiffness_sub_mul_le_half mesh.hp hLec hd i k)
    (fun b' hb' a₁ ha₁ a₂ ha₂ ↦ hEc_lip b' hb' a₁ ha₁ a₂ ha₂ _) hb

private lemma monotoneOn_dgsemSkewFluxY {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {hEc : ℝ → ℝ → Vec2 → ℝ} {m M L_ec : ℝ} (hLec : 0 ≤ L_ec)
    (hEc_lip : ∀ b ∈ Set.Icc m M, ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M, ∀ n : Vec2,
      |hEc a₁ b n - hEc a₂ b n| ≤ L_ec * ‖n‖ * |a₁ - a₂|)
    {d : K → ℝ} (κ : K) (hd : 4 * L_ec * maxOffDiagDiffRatio p ≤ d κ)
    (i j k : Fin (p + 1)) {b : ℝ} (hb : b ∈ Set.Icc m M) :
    MonotoneOn (fun a ↦ dgsemSkewFluxY mesh hEc d κ i j k a b) (Set.Icc m M) := by
  simp only [dgsemSkewFluxY_def]
  exact monotoneOn_skewFlux_gen (stiffness_sub_mul_le_half mesh.hp hLec hd j k)
    (fun b' hb' a₁ ha₁ a₂ ha₂ ↦ hEc_lip b' hb' a₁ ha₁ a₂ ha₂ _) hb

private lemma spatial_cell_sign_residual_ge {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → Vec2} {hEc hIf : ℝ → ℝ → Vec2 → ℝ} {m M L_ec : ℝ} (hLec : 0 ≤ L_ec)
    (hEc_symm : ∀ a b n, hEc a b n = hEc b a n)
    (hEc_cons : ∀ u ∈ Set.Icc m M, ∀ n : Vec2, hEc u u n = ⟪f u, n⟫_ℝ)
    (hEc_lip : ∀ b ∈ Set.Icc m M, ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M, ∀ n : Vec2,
      |hEc a₁ b n - hEc a₂ b n| ≤ L_ec * ‖n‖ * |a₁ - a₂|)
    (d : K → ℝ) (hd : ∀ κ, 4 * L_ec * maxOffDiagDiffRatio p ≤ d κ)
    (u w : DGField K p) (κ : K) (hu : ∀ i j, u κ i j ∈ Set.Icc m M)
    (hw : ∀ i j, w κ i j ∈ Set.Icc m M) (s : Fin (p + 1) → Fin (p + 1) → ℝ)
    (hs_abs : ∀ i j, |s i j| ≤ 1) (hs_pos : ∀ i j, w κ i j < u κ i j → s i j = 1)
    (hs_neg : ∀ i j, u κ i j < w κ i j → s i j = -1) :
    ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        s (edgeNode p e k).1 (edgeNode p e k).2 *
        (hIf (u κ (edgeNode p e k).1 (edgeNode p e k).2) (outerTrace mesh u κ e k)
            (mesh.faceNormal κ e k) -
          hIf (w κ (edgeNode p e k).1 (edgeNode p e k).2) (outerTrace mesh w κ e k)
            (mesh.faceNormal κ e k)) ≤
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), s i j *
        ((dgsemResidual mesh f hEc hIf u κ i j + dgsemGraphViscosity mesh d u κ i j) -
          (dgsemResidual mesh f hEc hIf w κ i j + dgsemGraphViscosity mesh d w κ i j)) := by
  let fT (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1)) := gllRefWeights p k *
    mesh.faceJac κ e k * (hIf (u κ i j) (outerTrace mesh u κ e k) (mesh.faceNormal κ e k) -
      hIf (w κ i j) (outerTrace mesh w κ e k) (mesh.faceNormal κ e k))
  have hsplit : ∑ i, ∑ j, s i j *
      ((dgsemResidual mesh f hEc hIf u κ i j + dgsemGraphViscosity mesh d u κ i j) -
        (dgsemResidual mesh f hEc hIf w κ i j + dgsemGraphViscosity mesh d w κ i j)) =
      (∑ i, ∑ j, s i j * (gllRefWeights p j * ∑ k, (dgsemSkewFluxX mesh hEc d κ i k j (u κ i j)
        (u κ k j) - dgsemSkewFluxX mesh hEc d κ i k j (w κ i j) (w κ k j)))) +
      (∑ i, ∑ j, s i j * (gllRefWeights p i * ∑ k, (dgsemSkewFluxY mesh hEc d κ i j k (u κ i j)
        (u κ i k) - dgsemSkewFluxY mesh hEc d κ i j k (w κ i j) (w κ i k)))) +
      ∑ i, ∑ j, s i j * ∑ e, ∑ k, if (i, j) = edgeNode p e k then fT i j e k else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dgsemResidual_add_graphViscosity_eq_skew mesh f hEc hIf d u κ i j
        (fun a b n ↦ hEc_cons _ (hu a b) n),
      dgsemResidual_add_graphViscosity_eq_skew mesh f hEc hIf d w κ i j
        (fun a b n ↦ hEc_cons _ (hw a b) n)]
    have hX : gllRefWeights p j * ∑ k, dgsemSkewFluxX mesh hEc d κ i k j (u κ i j) (u κ k j) -
        gllRefWeights p j * ∑ k, dgsemSkewFluxX mesh hEc d κ i k j (w κ i j) (w κ k j) =
        gllRefWeights p j * ∑ k, (dgsemSkewFluxX mesh hEc d κ i k j (u κ i j) (u κ k j) -
          dgsemSkewFluxX mesh hEc d κ i k j (w κ i j) (w κ k j)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hY : gllRefWeights p i * ∑ k, dgsemSkewFluxY mesh hEc d κ i j k (u κ i j) (u κ i k) -
        gllRefWeights p i * ∑ k, dgsemSkewFluxY mesh hEc d κ i j k (w κ i j) (w κ i k) =
        gllRefWeights p i * ∑ k, (dgsemSkewFluxY mesh hEc d κ i j k (u κ i j) (u κ i k) -
          dgsemSkewFluxY mesh hEc d κ i j k (w κ i j) (w κ i k)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hif : (∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
          hIf (u κ i j) (outerTrace mesh u κ e k) (mesh.faceNormal κ e k) else 0) -
        ∑ e, ∑ k, (if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
          hIf (w κ i j) (outerTrace mesh w κ e k) (mesh.faceNormal κ e k) else 0) =
        ∑ e, ∑ k, if (i, j) = edgeNode p e k then fT i j e k else 0 := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [fT]; split_ifs <;> ring
    linear_combination s i j * (hX + hY + hif)
  have hX : 0 ≤ ∑ i, ∑ j, s i j * (gllRefWeights p j * ∑ k,
      (dgsemSkewFluxX mesh hEc d κ i k j (u κ i j) (u κ k j) -
        dgsemSkewFluxX mesh hEc d κ i k j (w κ i j) (w κ k j))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun j _ ↦ (mul_nonneg (gllRefWeights_pos mesh.hp j).le
      (sum_sign_mul_skew_nonneg (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) _
      (fun i k a b ↦ by rw [dgsemSkewFluxX_skew mesh d κ i k j a b (hEc_symm _ _ _), neg_neg])
      (fun i k _ hb ↦ monotoneOn_dgsemSkewFluxX mesh hLec hEc_lip κ (hd κ) i k j hb)
      (fun i ↦ u κ i j) (fun i ↦ w κ i j) (fun i ↦ hu i j) (fun i ↦ hw i j) (fun i ↦ s i j)
      (fun i ↦ hs_abs i j) (fun i ↦ hs_pos i j) (fun i ↦ hs_neg i j))).trans_eq <| by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have hY : 0 ≤ ∑ i, ∑ j, s i j * (gllRefWeights p i * ∑ k,
      (dgsemSkewFluxY mesh hEc d κ i j k (u κ i j) (u κ i k) -
        dgsemSkewFluxY mesh hEc d κ i j k (w κ i j) (w κ i k))) :=
    Finset.sum_nonneg fun i _ ↦ (mul_nonneg (gllRefWeights_pos mesh.hp i).le
      (sum_sign_mul_skew_nonneg (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl) _
      (fun j k a b ↦ by rw [dgsemSkewFluxY_skew mesh d κ i j k a b (hEc_symm _ _ _), neg_neg])
      (fun j k _ hb ↦ monotoneOn_dgsemSkewFluxY mesh hLec hEc_lip κ (hd κ) i j k hb)
      (fun j ↦ u κ i j) (fun j ↦ w κ i j) (fun j ↦ hu i j) (fun j ↦ hw i j) (fun j ↦ s i j)
      (fun j ↦ hs_abs i j) (fun j ↦ hs_pos i j) (fun j ↦ hs_neg i j))).trans_eq <| by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have hSurf : ∑ i, ∑ j, s i j * ∑ e, ∑ k, (if (i, j) = edgeNode p e k then fT i j e k else 0) =
      ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k * s (edgeNode p e k).1 (edgeNode p e k).2 *
        (hIf (u κ (edgeNode p e k).1 (edgeNode p e k).2) (outerTrace mesh u κ e k)
            (mesh.faceNormal κ e k) -
          hIf (w κ (edgeNode p e k).1 (edgeNode p e k).2) (outerTrace mesh w κ e k)
            (mesh.faceNormal κ e k)) := by
    rw [← sum_ij_edgeSide_ite_eq p]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs with h
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; dsimp only [fT]; ring
    · rw [mul_zero]
  linarith

private lemma two_mul_sign_interface_ge {a₁ a₂ b₁ b₂ φ₁ φ₂ s₁ s₂ L₁ L₂ m M : ℝ}
    {f : ℝ → Vec2} {hIf : ℝ → ℝ → Vec2 → ℝ} (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {n : Vec2} (hn : ‖n‖ = 1) (ha₁ : a₁ ∈ Set.Icc m M) (ha₂ : a₂ ∈ Set.Icc m M)
    (hb₁ : b₁ ∈ Set.Icc m M) (hb₂ : b₂ ∈ Set.Icc m M) (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂)
    (hs₁_abs : |s₁| ≤ 1) (hs₁_pos : a₂ < a₁ → s₁ = 1) (hs₁_neg : a₁ < a₂ → s₁ = -1)
    (hs₂_abs : |s₂| ≤ 1) (hs₂_pos : b₂ < b₁ → s₂ = 1) (hs₂_neg : b₁ < b₂ → s₂ = -1) :
    -|φ₁ - φ₂| * (L₁ * |a₁ - a₂| + L₂ * |b₁ - b₂|) ≤
      φ₁ * s₁ * (hIf a₁ b₁ n - hIf a₂ b₂ n) - φ₂ * s₂ * (hIf a₁ b₁ n - hIf a₂ b₂ n) := by
  have hS := hMono.toScalar hn; let F := hIf a₁ b₁ n - hIf a₂ b₂ n
  let F₁ := hIf a₁ b₁ n - hIf a₂ b₁ n; let F₂ := hIf a₂ b₁ n - hIf a₂ b₂ n
  let F₃ := hIf a₁ b₁ n - hIf a₁ b₂ n; let F₄ := hIf a₁ b₂ n - hIf a₂ b₂ n
  have hF₁₂ : F = F₁ + F₂ := by dsimp only [F, F₁, F₂]; ring
  have hF₃₄ : F = F₃ + F₄ := by dsimp only [F, F₃, F₄]; ring
  have hA : ∀ v ∈ Set.Icc m M, s₁ * (hIf a₁ v n - hIf a₂ v n) =
      |hIf a₁ v n - hIf a₂ v n| := fun v hv ↦ by
    rcases lt_trichotomy a₁ a₂ with h | rfl | h
    · rw [hs₁_neg h, neg_one_mul, neg_sub, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hS.mono_left ha₁ ha₂ hv h.le))]
    · simp
    · rw [hs₁_pos h, one_mul, abs_of_nonneg (sub_nonneg.mpr (hS.mono_left ha₂ ha₁ hv h.le))]
  have hB : ∀ u ∈ Set.Icc m M, -s₂ * (hIf u b₁ n - hIf u b₂ n) =
      |hIf u b₁ n - hIf u b₂ n| := fun u hu ↦ by
    rcases lt_trichotomy b₁ b₂ with h | rfl | h
    · rw [hs₂_neg h, neg_neg, one_mul,
        abs_of_nonneg (sub_nonneg.mpr (hS.anti_right hu hb₁ hb₂ h.le))]
    · simp
    · rw [hs₂_pos h, neg_mul, one_mul, neg_sub, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hS.anti_right hu hb₂ hb₁ h.le))]
  have neg_abs {s z : ℝ} (hs : |s| ≤ 1) : -|z| ≤ s * z := by
    have h1 : -(s * z) ≤ |s * z| := neg_le_abs _; rw [abs_mul] at h1
    linarith [(mul_le_mul_of_nonneg_right hs (abs_nonneg z)).trans_eq (one_mul _)]
  have hs₁_ge : (|F₁| + |F₄|) - (|F₂| + |F₃|) ≤ 2 * (s₁ * F) := by
    linarith [neg_abs (z := F₂) hs₁_abs, neg_abs (z := F₃) hs₁_abs,
      show s₁ * F = |F₁| + s₁ * F₂ by rw [hF₁₂, mul_add, hA b₁ hb₁],
      show s₁ * F = s₁ * F₃ + |F₄| by rw [hF₃₄, mul_add, hA b₂ hb₂]]
  have hs₂_ge : (|F₂| + |F₃|) - (|F₁| + |F₄|) ≤ 2 * (-s₂ * F) := by
    linarith [neg_abs (z := F₁) (by rwa [abs_neg]), neg_abs (z := F₄) (by rwa [abs_neg]),
      show -s₂ * F = -s₂ * F₁ + |F₂| by rw [hF₁₂, mul_add, hB a₂ ha₂],
      show -s₂ * F = |F₃| + -s₂ * F₄ by rw [hF₃₄, mul_add, hB a₁ ha₁]]
  have hcomb : (φ₁ - φ₂) * ((|F₁| + |F₄|) - (|F₂| + |F₃|)) ≤ 2 * (φ₁ * s₁ * F - φ₂ * s₂ * F) := by
    linarith [mul_le_mul_of_nonneg_left hs₁_ge hφ₁, mul_le_mul_of_nonneg_left hs₂_ge hφ₂]
  have hsum_abs : |(|F₁| + |F₄|) - (|F₂| + |F₃|)| ≤ 2 * (L₁ * |a₁ - a₂| + L₂ * |b₁ - b₂|) := by
    rw [abs_le]; constructor <;> linarith [hS.lip_left ha₁ ha₂ hb₁, hS.lip_left ha₁ ha₂ hb₂,
      hS.lip_right ha₂ hb₁ hb₂, hS.lip_right ha₁ hb₁ hb₂, abs_nonneg F₁, abs_nonneg F₂,
      abs_nonneg F₃, abs_nonneg F₄]
  have hmul := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg (φ₁ - φ₂))
  have hneg : -(|φ₁ - φ₂| * |(|F₁| + |F₄|) - (|F₂| + |F₃|)|) ≤
      (φ₁ - φ₂) * ((|F₁| + |F₄|) - (|F₂| + |F₃|)) := by rw [← abs_mul]; exact neg_abs_le _
  dsimp only [F] at hcomb; linarith

private lemma summable_edge_and_opp {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p) {γ C : ℝ}
    (hγ : 0 < γ) (hC : 0 ≤ C) (g : K → EdgeSide → Fin (p + 1) → ℝ)
    (hg : ∀ κ e k, |g κ e k| ≤
      C * cellExpWeight mesh γ κ * gllRefWeights p k * mesh.faceJac κ e k) :
    Summable (fun κ ↦ ∑ e, ∑ k, |g κ e k|) ∧ Summable (fun κ ↦ ∑ e, ∑ k, g κ e k) ∧
      Summable (fun κ ↦ ∑ e, ∑ k,
        g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2) := by
  have hrexp : 0 ≤ Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mesh.h_pos]))
  have hsum_abs : ∀ {B : ℝ} {h : K → EdgeSide → Fin (p + 1) → ℝ}, 0 ≤ B →
      (∀ κ e k, |h κ e k| ≤ B * cellExpWeight mesh γ κ * gllRefWeights p k * mesh.faceJac κ e k) →
      Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1), |h κ e k|) := fun {B h} hB hh ↦ by
    have hconst : 0 ≤ B * (mesh.h / mesh.β) / (mesh.β * mesh.h ^ 2) := by
      positivity [mesh.h_pos, mesh.β_pos]
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg
      fun _ _ ↦ abs_nonneg _) (fun κ ↦ ?_) ((summable_dgsemCellMeasure_mul_cellExpWeight mesh
      hγ).mul_left (B * (mesh.h / mesh.β) / (mesh.β * mesh.h ^ 2)))
    have hface : ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k ≤
        mesh.h / mesh.β := by
      have he : ∀ e : EdgeSide, ∑ k, gllRefWeights p k * mesh.faceJac κ e k ≤
          mesh.h / (4 * mesh.β) := fun e ↦ (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (mesh.faceJac_upper κ e k) (gllRefWeights_pos mesh.hp k).le).trans_eq <| by
        rw [← Finset.sum_mul, sum_gllRefWeights mesh.hp]; ring
      exact (Finset.sum_le_sum fun e _ ↦ he e).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr edgeSideEquivFin,
          Fintype.card_fin, nsmul_eq_mul]; field_simp [mesh.β_pos.ne']; ring
    have hφ_nn := (cellExpWeight_pos mesh hγ κ).le
    have hκ_pos : 0 < mesh.β * mesh.h ^ 2 := mul_pos mesh.β_pos (sq_pos_of_pos mesh.h_pos)
    calc ∑ e, ∑ k, |h κ e k| ≤ B * cellExpWeight mesh γ κ *
          ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum fun _ _ ↦ (hh _ _ _).trans_eq (by ring)
      _ ≤ B * (mesh.h / mesh.β) * cellExpWeight mesh γ κ := by
          linarith [mul_le_mul_of_nonneg_left hface (mul_nonneg hB hφ_nn)]
      _ = (B * (mesh.h / mesh.β) / (mesh.β * mesh.h ^ 2)) *
            ((mesh.β * mesh.h ^ 2) * cellExpWeight mesh γ κ) := by field_simp [hκ_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (dgsemCellMeasure_ge mesh κ) hφ_nn) hconst
  have to_s (h : K → EdgeSide → Fin (p + 1) → ℝ)
      (hs : Summable (fun κ ↦ ∑ e, ∑ k, |h κ e k|)) : Summable (fun κ ↦ ∑ e, ∑ k, h κ e k) :=
    Summable.of_abs <| Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        Finset.abs_sum_le_sum_abs _ _)) hs
  have hs1 := hsum_abs hC hg
  have hs2 := hsum_abs (mul_nonneg hC (add_nonneg zero_le_one hrexp)) fun κ e k ↦ by
    have hopp := hg (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2
    rw [mesh.opp_weight, mesh.opp_faceJac] at hopp
    have hφ : cellExpWeight mesh γ (mesh.opp (κ, e, k)).1 ≤
        (1 + (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h))) * cellExpWeight mesh γ κ := by
      linarith [(le_abs_self _).trans ((abs_sub_comm _ _).trans_le
        (abs_cellExpWeight_sub_opp_le mesh hγ κ e k))]
    exact hopp.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hφ hC) (gllRefWeights_pos mesh.hp k).le)
      (mesh.faceJac_pos κ e k).le).trans_eq (by ring)
  exact ⟨hs1, to_s _ hs1, to_s _ hs2⟩

/-- Generic exponentially weighted `L¹` uniqueness theorem for bounded `[m, M]`-valued solutions
of the backward Euler DGSEM scheme on arbitrary (possibly infinite) watertight regular meshes. -/
theorem unique_backwardEuler_gen {K : Type*} {p : ℕ} (mesh : DGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hEc hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {m M L_ec L₁ L₂ dt : ℝ}
    (hLec : 0 ≤ L_ec)
    (hEc_symm : ∀ a b : ℝ, ∀ n : EuclideanSpace ℝ (Fin 2), hEc a b n = hEc b a n)
    (hEc_cons : ∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), hEc u u n = ⟪f u, n⟫_ℝ)
    (hEc_lip : ∀ b ∈ Set.Icc m M, ∀ a₁ ∈ Set.Icc m M, ∀ a₂ ∈ Set.Icc m M,
      ∀ n : EuclideanSpace ℝ (Fin 2), |hEc a₁ b n - hEc a₂ b n| ≤ L_ec * ‖n‖ * |a₁ - a₂|)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * L_ec * maxOffDiagDiffRatio p ≤ d κ)
    (U W UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hU_mem : ∀ κ i j, U κ i j ∈ Set.Icc m M) (hW_mem : ∀ κ i j, W κ i j ∈ Set.Icc m M)
    (hU_sol : IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev U)
    (hW_sol : IsBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev W) : U = W := by
  by_cases hK : Nonempty K; swap; · ext κ; exact False.elim (hK ⟨κ⟩)
  obtain ⟨κ₀⟩ := hK; have hmM : m ≤ M := (hU_mem κ₀ 0 0).1.trans (hU_mem κ₀ 0 0).2
  obtain ⟨hL₁, hL₂, _, hIf_opp, _⟩ := (isMonotoneInterfaceFlux_iff f m M L₁ L₂ hIf).mp hMono
  let ωPMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (gllRefWeights p)
  have hωPMin_pos : 0 < ωPMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ gllRefWeights_pos mesh.hp i
  let cVol : ℝ := ωPMin ^ 2 * (mesh.β / 4) * mesh.h ^ 2 / dt
  have hcVol_pos : 0 < cVol := by positivity [mesh.β_pos, mesh.h_pos]
  have hcVol_le : ∀ κ i j, cVol ≤ gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j / dt :=
    fun κ i j ↦ by
      have hω : ωPMin ^ 2 ≤ gllRefWeights p i * gllRefWeights p j := by
        rw [sq]; exact mul_le_mul (Finset.inf'_le _ (Finset.mem_univ i))
          (Finset.inf'_le _ (Finset.mem_univ j)) hωPMin_pos.le (gllRefWeights_pos mesh.hp i).le
      exact div_le_div_of_nonneg_right ((mul_le_mul hω (mesh.jac_lower κ i j)
        (by positivity [mesh.β_pos, mesh.h_pos]) (mul_nonneg (gllRefWeights_pos mesh.hp i).le
        (gllRefWeights_pos mesh.hp j).le)).trans_eq' (by ring)) hdt.le
  let Csp : ℝ := (1 / 2 : ℝ) * (L₁ + L₂) * (mesh.h / mesh.β)
  let θFn : ℝ → ℝ := fun γ ↦ Csp * (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h))
  obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := Metric.mem_nhds_iff.mp <|
    ((by fun_prop : Continuous θFn).continuousAt (x := 0)).preimage_mem_nhds
      (Iio_mem_nhds <| show θFn 0 < cVol by simpa [θFn] using hcVol_pos)
  let γ : ℝ := γ₀ / 2; have hγ_pos : 0 < γ := half_pos hγ₀_pos
  have hcGap_pos : 0 < cVol - θFn γ := sub_pos.mpr <| hγ₀ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ_pos]; dsimp only [γ]; linarith
  let φ : K → ℝ := cellExpWeight mesh γ
  have hφ_pos : ∀ κ, 0 < φ κ := fun κ ↦ cellExpWeight_pos mesh hγ_pos κ
  have hsum_w := summable_dgsemCellMeasure_mul_cellExpWeight mesh hγ_pos
  have hφ_sum : Summable φ := by
    have hκ := mul_pos mesh.β_pos (sq_pos_of_pos mesh.h_pos)
    exact Summable.of_nonneg_of_le (fun κ ↦ (hφ_pos κ).le) (fun κ ↦ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (dgsemCellMeasure_ge mesh κ) (hφ_pos κ).le)
      (inv_nonneg.mpr hκ.le)).trans_eq' (by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]))
      (hsum_w.mul_left (mesh.β * mesh.h ^ 2)⁻¹)
  let s : K → Fin (p + 1) → Fin (p + 1) → ℝ := fun κ i j ↦
    if W κ i j < U κ i j then 1 else if U κ i j < W κ i j then -1 else 0
  have hs_abs : ∀ κ i j, |s κ i j| ≤ 1 := fun _ _ _ ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hs_pos : ∀ κ i j, W κ i j < U κ i j → s κ i j = 1 :=
    fun _ _ _ h ↦ by dsimp only [s]; simp [h]
  have hs_neg : ∀ κ i j, U κ i j < W κ i j → s κ i j = -1 := fun _ _ _ h ↦ by
    dsimp only [s]; simp [not_lt.mpr h.le, h]
  have hs_eq : ∀ κ i j, s κ i j * (U κ i j - W κ i j) = |U κ i j - W κ i j| := fun κ i j ↦ by
    rcases lt_trichotomy (U κ i j) (W κ i j) with h | h | h
    · rw [hs_neg κ i j h, abs_of_neg (sub_neg.mpr h)]; ring
    · simp [h]
    · rw [hs_pos κ i j h, one_mul, abs_of_pos (sub_pos.mpr h)]
  let Tterm κ := ∑ i, ∑ j, (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j / dt) *
    φ κ * |U κ i j - W κ i j|
  let Sterm κ := ∑ i, ∑ j, φ κ * s κ i j *
    ((dgsemResidual mesh f hEc hIf U κ i j + dgsemGraphViscosity mesh d U κ i j) -
      (dgsemResidual mesh f hEc hIf W κ i j + dgsemGraphViscosity mesh d W κ i j))
  let Dterm κ := ∑ i, ∑ j, φ κ * |U κ i j - W κ i j|
  rw [isBackwardEulerDGSEMSolution_iff] at hU_sol hW_sol
  have hTS_zero : ∀ κ, Tterm κ + Sterm κ = 0 := fun κ ↦ by
    dsimp only [Tterm, Sterm]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have h1 := hU_sol κ i j; have h2 := hW_sol κ i j
      rw [← hs_eq κ i j]; linear_combination φ κ * s κ i j * (h1 - h2)
  have hbd : ∀ κ i j, |U κ i j - W κ i j| ≤ M - m := fun κ i j ↦ abs_le.mpr
    ⟨by linarith [(hU_mem κ i j).1, (hW_mem κ i j).2],
      by linarith [(hU_mem κ i j).2, (hW_mem κ i j).1]⟩
  have hT_sum : Summable Tterm := Summable.of_nonneg_of_le
    (fun κ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      have hwi := (gllRefWeights_pos mesh.hp i).le; have hwj := (gllRefWeights_pos mesh.hp j).le
      have hj := (dgsemCellJac_pos mesh κ i j).le
      exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hwi hwj) hj) hdt.le)
        (hφ_pos κ).le) (abs_nonneg _))
    (fun κ ↦ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (hbd κ i j) (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (gllRefWeights_pos mesh.hp i).le
        (gllRefWeights_pos mesh.hp j).le) (dgsemCellJac_pos mesh κ i j).le) hdt.le)
        (hφ_pos κ).le)).trans_eq <| by
      rw [dgsemCellMeasure_def]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (hsum_w.mul_left ((M - m) / dt))
  have hS_sum : Summable Sterm := hT_sum.neg.congr fun κ ↦ by linarith [hTS_zero κ]
  have hD_sum : Summable Dterm := Summable.of_nonneg_of_le
    (fun κ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hφ_pos κ).le (abs_nonneg _))
    (fun κ ↦ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hbd κ i j) (hφ_pos κ).le).trans_eq <| by
      simp [nsmul_eq_mul]; ring) (hφ_sum.mul_left (((p + 1 : ℝ) ^ 2) * (M - m)))
  have hT_ge : cVol * ∑' κ, Dterm κ ≤ ∑' κ, Tterm κ := by
    rw [← tsum_mul_left]
    exact (hD_sum.mul_left cVol).tsum_le_tsum (fun κ ↦ by
      dsimp only [Dterm, Tterm]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦
        (mul_le_mul_of_nonneg_right (hcVol_le κ i j) (mul_nonneg (hφ_pos κ).le
          (abs_nonneg _))).trans_eq (by ring)) hT_sum
  let en := edgeNode p; let rexp : ℝ := Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h)
  have hrexp : 0 ≤ rexp := sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mesh.h_pos]))
  have hOT : ∀ z, (∀ κ i j, z κ i j ∈ Set.Icc m M) → ∀ κ e k,
      outerTrace mesh z κ e k ∈ Set.Icc m M := fun _ hz _ _ _ ↦ by
    rw [outerTrace_def]; exact hz _ _ _
  let edgeG : K → EdgeSide → Fin (p + 1) → ℝ := fun κ e k ↦
    φ κ * gllRefWeights p k * mesh.faceJac κ e k * s κ (en e k).1 (en e k).2 *
      (hIf (U κ (en e k).1 (en e k).2) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
        hIf (W κ (en e k).1 (en e k).2) (outerTrace mesh W κ e k) (mesh.faceNormal κ e k))
  let errTerm : K → EdgeSide → Fin (p + 1) → ℝ := fun κ e k ↦
    gllRefWeights p k * mesh.faceJac κ e k * |φ κ - φ (mesh.opp (κ, e, k)).1| *
      |U κ (en e k).1 (en e k).2 - W κ (en e k).1 (en e k).2|
  let oppFn (g : K → EdgeSide → Fin (p + 1) → ℝ) : K → EdgeSide → Fin (p + 1) → ℝ :=
    fun κ e k ↦ g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2
  obtain ⟨hedge_abs, hG_sum, hG_opp⟩ := summable_edge_and_opp mesh hγ_pos
    (mul_nonneg (add_nonneg hL₁ hL₂) (sub_nonneg.mpr hmM)) edgeG fun κ e k ↦ by
      have hS := hMono.toScalar (mesh.faceNormal_norm κ e k); let i := (en e k).1; let j :=
        (en e k).2
      have hif_bd : |hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k) -
          hIf (W κ i j) (outerTrace mesh W κ e k) (mesh.faceNormal κ e k)| ≤
          (L₁ + L₂) * (M - m) := by
        have hou : |outerTrace mesh U κ e k - outerTrace mesh W κ e k| ≤ M - m := by
          simp_rw [outerTrace_def]; exact hbd _ _ _
        nlinarith [hS.lip_left (hU_mem κ i j) (hW_mem κ i j) (hOT U hU_mem κ e k),
          hS.lip_right (hW_mem κ i j) (hOT U hU_mem κ e k) (hOT W hW_mem κ e k),
          abs_sub_le (hIf (U κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k))
            (hIf (W κ i j) (outerTrace mesh U κ e k) (mesh.faceNormal κ e k))
            (hIf (W κ i j) (outerTrace mesh W κ e k) (mesh.faceNormal κ e k)), hbd κ i j]
      have hwJ := mul_nonneg (mul_nonneg (hφ_pos κ).le (gllRefWeights_pos mesh.hp k).le)
        (mesh.faceJac_pos κ e k).le
      dsimp only [edgeG]; rw [mul_assoc, abs_mul, abs_of_nonneg hwJ, abs_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hs_abs κ i j) hif_bd (abs_nonneg _)
        zero_le_one) hwJ).trans_eq (by ring)
  obtain ⟨herr_abs, herr_sum, herr_opp⟩ := summable_edge_and_opp mesh hγ_pos
    (mul_nonneg hrexp (sub_nonneg.mpr hmM)) errTerm fun κ e k ↦ by
      have hwJ := mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hwJ (abs_nonneg _)) (abs_nonneg _))]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_cellExpWeight_sub_opp_le mesh hγ_pos κ e k)
        hwJ) (hbd κ _ _) (abs_nonneg _) (mul_nonneg hwJ (mul_nonneg hrexp
        (hφ_pos κ).le))).trans_eq (by ring)
  have hedge_le : ∑' κ, ∑ e, ∑ k, edgeG κ e k ≤ ∑' κ, Sterm κ := hG_sum.tsum_le_tsum (fun κ ↦ by
    have hm := mul_le_mul_of_nonneg_left (spatial_cell_sign_residual_ge mesh (hIf := hIf) hLec
      hEc_symm hEc_cons hEc_lip d hd U W κ (hU_mem κ) (hW_mem κ) (s κ) (hs_abs κ) (hs_pos κ)
      (hs_neg κ)) (hφ_pos κ).le
    rw [Finset.mul_sum, Finset.mul_sum] at hm
    refine (hm.trans_eq' (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [edgeG]; ring)).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)) hS_sum
  have hpair : ∀ κ e k, -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) ≤
      edgeG κ e k + oppFn edgeG κ e k := fun κ e k ↦ by
    let t := mesh.opp (κ, e, k); let κ' := t.1; let e' := t.2.1; let k' := t.2.2
    have hinv : mesh.opp (κ', e', k') = (κ, e, k) := mesh.opp_involutive (κ, e, k)
    let a₁ := U κ (en e k).1 (en e k).2; let a₂ := W κ (en e k).1 (en e k).2
    let b₁ := outerTrace mesh U κ e k; let b₂ := outerTrace mesh W κ e k
    have hopp : ∀ a b, a ∈ Set.Icc m M → b ∈ Set.Icc m M →
        hIf b a (-mesh.faceNormal κ e k) = -hIf a b (mesh.faceNormal κ e k) := fun a b ha hb ↦ by
      simpa [neg_neg] using hIf_opp b hb a ha (-mesh.faceNormal κ e k)
        (by rw [norm_neg, mesh.faceNormal_norm κ e k])
    have hb1 : U κ' (en e' k').1 (en e' k').2 = b₁ := by dsimp only [b₁]; rw [outerTrace_def]
    have hb2 : W κ' (en e' k').1 (en e' k').2 = b₂ := by dsimp only [b₂]; rw [outerTrace_def]
    have hmul := mul_le_mul_of_nonneg_left (two_mul_sign_interface_ge hMono
      (mesh.faceNormal_norm κ e k) (hU_mem κ _ _) (hW_mem κ _ _) (hOT U hU_mem κ e k)
      (hOT W hW_mem κ e k) (hφ_pos κ).le (hφ_pos κ').le
      (hs_abs κ (en e k).1 (en e k).2) (hs_pos κ (en e k).1 (en e k).2)
      (hs_neg κ (en e k).1 (en e k).2) (hs_abs κ' (en e' k').1 (en e' k').2)
      (fun h ↦ hs_pos κ' (en e' k').1 (en e' k').2 (by rw [hb1, hb2]; exact h))
      (fun h ↦ hs_neg κ' (en e' k').1 (en e' k').2 (by rw [hb1, hb2]; exact h)))
      (mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le)
    refine (hmul.trans_eq' ?_).trans_eq ?_
    · change _ = -(L₁ * errTerm κ e k + L₂ * errTerm κ' e' k')
      have hw' : gllRefWeights p k' = gllRefWeights p k := mesh.opp_weight κ e k
      have hfJ' : mesh.faceJac κ' e' k' = mesh.faceJac κ e k := mesh.opp_faceJac κ e k
      have hopp' : (mesh.opp (κ', e', k')).1 = κ := congrArg Prod.fst hinv
      dsimp only [errTerm]
      rw [hw', hfJ', hopp', abs_sub_comm (φ κ') (φ κ), hb1, hb2]
      dsimp only [a₁, a₂, κ', t]; ring
    · change _ = edgeG κ e k + edgeG κ' e' k'; dsimp only [edgeG]
      rw [mesh.opp_weight, mesh.opp_faceJac, mesh.opp_faceNormal,
        show outerTrace mesh U κ' e' k' = a₁ by rw [outerTrace_def, hinv],
        show outerTrace mesh W κ' e' k' = a₂ by rw [outerTrace_def, hinv], hb1, hb2,
        hopp a₁ b₁ (hU_mem κ _ _) (hOT U hU_mem κ e k),
        hopp a₂ b₂ (hW_mem κ _ _) (hOT W hW_mem κ e k)]; dsimp only [a₁, a₂]; ring
  have hLHS_κ : ∀ κ, ∑ e, ∑ k, -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) =
      -(L₁ * ∑ e, ∑ k, errTerm κ e k + L₂ * ∑ e, ∑ k, oppFn errTerm κ e k) := fun _ ↦ by
    simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hRHS_κ : ∀ κ, ∑ e, ∑ k, (edgeG κ e k + oppFn edgeG κ e k) =
      (∑ e, ∑ k, edgeG κ e k) + ∑ e, ∑ k, oppFn edgeG κ e k :=
    fun _ ↦ by simp_rw [Finset.sum_add_distrib]
  have htsum_ineq := (((herr_sum.mul_left L₁).add (herr_opp.mul_left L₂)).neg.congr
      fun κ ↦ (hLHS_κ κ).symm).tsum_le_tsum
    (fun κ ↦ Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ hpair κ e k)
    ((hG_sum.add hG_opp).congr fun κ ↦ (hRHS_κ κ).symm)
  have hLHS_eq : ∑' κ, ∑ e, ∑ k, -(L₁ * errTerm κ e k + L₂ * oppFn errTerm κ e k) =
      -(L₁ + L₂) * ∑' κ, ∑ e, ∑ k, errTerm κ e k := by
    rw [tsum_congr hLHS_κ, tsum_neg, (herr_sum.mul_left L₁).tsum_add (herr_opp.mul_left L₂),
      tsum_mul_left, tsum_mul_left, ← tsum_opp_face_swap mesh errTerm (fun κ e k ↦ by
        dsimp only [errTerm]; exact mul_nonneg (mul_nonneg (mul_nonneg
          (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le) (abs_nonneg _))
          (abs_nonneg _)) herr_sum]; ring
  have hRHS_eq : ∑' κ, ∑ e, ∑ k, (edgeG κ e k + oppFn edgeG κ e k) =
      2 * ∑' κ, ∑ e, ∑ k, edgeG κ e k := by
    rw [tsum_congr hRHS_κ, hG_sum.tsum_add hG_opp,
      ← tsum_opp_face_swap_of_abs mesh edgeG hedge_abs]; ring
  have herr_cell_le : ∀ κ : K, ∑ e, ∑ k, errTerm κ e k ≤
      rexp * (mesh.h / mesh.β) * Dterm κ := fun κ ↦ by
    have h1 : ∑ e, ∑ k, errTerm κ e k ≤ rexp * φ κ * ∑ e, ∑ k, gllRefWeights p k *
        mesh.faceJac κ e k * |U κ (en e k).1 (en e k).2 - W κ (en e k).1 (en e k).2| := by
      simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have hwJ := mul_nonneg (gllRefWeights_pos mesh.hp k).le (mesh.faceJac_pos κ e k).le
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_cellExpWeight_sub_opp_le mesh hγ_pos κ e k) hwJ) (abs_nonneg _)).trans_eq (by ring)
    have h2 : ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
          |U κ (en e k).1 (en e k).2 - W κ (en e k).1 (en e k).2| ≤
        (mesh.h / mesh.β) * ∑ i, ∑ j, |U κ i j - W κ i j| := by
      rw [← sum_ij_edgeSide_ite_eq p]; simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hid : ∑ e, ∑ k, (if (i, j) = en e k then gllRefWeights p k * mesh.faceJac κ e k *
            |U κ (en e k).1 (en e k).2 - W κ (en e k).1 (en e k).2| else 0) =
          (∑ e, ∑ k, if (i, j) = en e k then gllRefWeights p k * mesh.faceJac κ e k else 0) *
            |U κ i j - W κ i j| := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          split_ifs with h
          · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl
          · rfl
      rw [hid]; exact mul_le_mul_of_nonneg_right (dgsemEdge_faceJac_sum_le mesh κ i j)
        (abs_nonneg _)
    refine (h1.trans (mul_le_mul_of_nonneg_left h2
      (mul_nonneg hrexp (hφ_pos κ).le))).trans_eq <| by
      dsimp only [Dterm]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have herr_tsum := herr_sum.tsum_le_tsum herr_cell_le (hD_sum.mul_left (rexp * (mesh.h / mesh.β)))
  rw [tsum_mul_left] at herr_tsum
  have hS_ge : -(θFn γ * ∑' κ, Dterm κ) ≤ ∑' κ, Sterm κ := by
    have hm : 1 / 2 * (L₁ + L₂) * ∑' κ, ∑ e, ∑ k, errTerm κ e k ≤ θFn γ * ∑' κ, Dterm κ :=
      (mul_le_mul_of_nonneg_left herr_tsum
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg hL₁ hL₂))).trans_eq
        (by dsimp only [θFn, Csp, rexp]; ring)
    rw [hLHS_eq, hRHS_eq] at htsum_ineq
    linarith [htsum_ineq, hedge_le, hm]
  have htot : ∑' κ, Tterm κ + ∑' κ, Sterm κ = 0 := by
    rw [← hT_sum.tsum_add hS_sum]; simp_rw [hTS_zero, tsum_zero]
  have hD_nn : ∀ κ, 0 ≤ Dterm κ := fun κ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hφ_pos κ).le (abs_nonneg _)
  have hD_le0 : ∑' κ, Dterm κ ≤ 0 := by nlinarith [hcGap_pos, hT_ge, hS_ge, htot]
  ext κ i j
  have hκ0 : ∑ i', ∑ j', φ κ * |U κ i' j' - W κ i' j'| = 0 :=
    le_antisymm ((hD_sum.le_tsum κ fun κ' _ ↦ hD_nn κ').trans hD_le0) (hD_nn κ)
  have hle : φ κ * |U κ i j - W κ i j| ≤ 0 :=
    (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hφ_pos κ).le
      (abs_nonneg (U κ i j' - W κ i j'))) (Finset.mem_univ j)).trans <|
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      mul_nonneg (hφ_pos κ).le (abs_nonneg (U κ i' j' - W κ i' j')))
      (Finset.mem_univ i)).trans_eq hκ0
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hle
    (mul_nonneg (hφ_pos κ).le (abs_nonneg _)))).resolve_left (hφ_pos κ).ne'))

end UniquenessEngine

end Papers.arxiv_2406_14317
