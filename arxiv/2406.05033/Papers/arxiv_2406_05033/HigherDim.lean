/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05033.Losses
public import Papers.arxiv_2406_05033.Setup
public import Papers.arxiv_2406_05033.HigherDimStack

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Papers.arxiv_2406_05033.EoSWitness
import Papers.arxiv_2406_05033.OneDim
import Papers.arxiv_2406_05033.OneDimCycle
import Papers.arxiv_2406_05033.ToyDataset
import Papers.arxiv_2406_05033.TwoDimAxis
import Papers.arxiv_2406_05033.TwoDimCycle
import Papers.arxiv_2406_05033.TwoDimStepSize
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Higher-Dimensional Lifting and Cyclic-Permutation EoS Violation

Formalizes the higher-dimensional lifting corollary `cor:lift-from-2d` (`d > 2`, `γ ∈ (0, 2]`)
and the cyclic-permutation Edge-of-Stability violation construction from `higher-dimensions.tex`
and `app-discussion.tex` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05033.embed2DVec`: canonical isometric embedding `ℝ^2 → ℝ^d`.
* `Papers.arxiv_2406_05033.higher_dim_convergence_to_cycle`: for any `ℓ` satisfying
  `IndividualLossAssumption`, any `γ ∈ (0, 2]`, and any `d > 2`, existence of a `d`-dimensional
  non-separable full-rank binary classification dataset whose GD orbit under
  `η = γ / λ_max(∇² L(w*))` converges to a genuine cycle of period `k > 1`.
* `Papers.arxiv_2406_05033.cyclic_permutation_eos_violation`: lifts any 1D cycle with
  `γ ∈ (0, 2)` and peak curvature exceeding `(2 / γ) * L''(w*)` to a `k`-dimensional
  cyclic-permutation orbit violating the Edge-of-Stability self-stabilization heuristic.
* `Papers.arxiv_2406_05033.exists_logistic_eos_violation`: unconditional logistic regression
  witness of the cyclic-permutation EoS violation.

## Source correspondence

Read against `sections/higher-dimensions.tex` (`arXiv:2406.05033v3`)
and `sections/appendix/app-discussion.tex`:
* `\label{cor:lift-from-2d}` (lines 121–166): `higher_dim_convergence_to_cycle`.
* EoS violation via cyclic permutations (`higher-dimensions.tex:169–194`,
  `app-discussion.tex:36–58`): `cyclic_permutation_eos_violation`,
  `exists_logistic_eos_violation`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2406_05033

/-! ### 1. Block-Diagonal Spectral Reduction and Isometric Embedding `ℝ^2 → ℝ^d` -/

private def block2Diag {d : ℕ} (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦
    if hi : i.1 < 2 then
      if hj : j.1 < 2 then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then μ i else 0

private lemma block2Diag_isHermitian {d : ℕ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) (μ : Fin d → ℝ) : (block2Diag A μ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
  · simp only [block2Diag, hi, hj, ↓reduceDIte]
    simpa [Matrix.conjTranspose_apply, star_trivial] using
      (congr_fun (congr_fun hA.eq ⟨j.1, hj⟩) ⟨i.1, hi⟩).symm
  · simp only [block2Diag, hi, hj, ↓reduceDIte]
    have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp [hne]
  · simp only [block2Diag, hi, hj, ↓reduceDIte]
    have hne' : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    simp [hne']
  · simp only [block2Diag, hi, hj, ↓reduceDIte]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]

private lemma sum_fin_split_two {d : ℕ} (hd : 2 < d) (f : Fin d → ℝ) :
    ∑ j : Fin d, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 2 ≤ j.1), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.1 < 2)]
  have h1 : Finset.univ.filter (fun j : Fin d ↦ j.1 < 2) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  have h2 : Finset.univ.filter (fun j : Fin d ↦ ¬ j.1 < 2) =
      Finset.univ.filter (fun j : Fin d ↦ 2 ≤ j.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h1, h2, Finset.sum_pair (by simp [Fin.ext_iff])]

private def proj2Vec {d : ℕ} (hd : 2 < d) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (u.ofLp ⟨0, by omega⟩) (u.ofLp ⟨1, by omega⟩)

private lemma block2Diag_eigenvalues₀_zero_eq {d : ℕ} (hd : 2 < d)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian) {μ : Fin d → ℝ}
    (hμ : ∀ j : Fin d, 2 ≤ j.1 → μ j ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    (block2Diag_isHermitian hA μ).eigenvalues₀ ⟨0, by simpa using (by omega : 0 < d)⟩ =
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hd_pos : 0 < d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let s : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ 2 ≤ j.1)
  let M := block2Diag A μ
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖u‖ ^ 2 = ‖proj2Vec hd u‖ ^ 2 + ∑ j ∈ s, u.ofLp j ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, sum_fin_split_two hd, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [proj2Vec, Real.norm_eq_abs, sq_abs, s]
  have hquad : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, M.toEuclideanLin u⟫_ℝ =
        ⟪proj2Vec hd u, A.toEuclideanLin (proj2Vec hd u)⟫_ℝ +
          ∑ j ∈ s, μ j * u.ofLp j ^ 2 := fun u ↦ by
    rw [inner_toEuclideanLin_eq_sum_hd, inner_toEuclideanLin_eq_sum_hd]
    have hs_mem : ∀ j ∈ s, ¬ j.1 < 2 := fun j hj ↦ by
      rw [Finset.mem_filter] at hj; omega
    have hsplit_inner : ∀ i : Fin d,
        (∑ k : Fin d, M i k * u.ofLp i * u.ofLp k) =
          M i ⟨0, by omega⟩ * u.ofLp i * u.ofLp ⟨0, by omega⟩ +
            M i ⟨1, by omega⟩ * u.ofLp i * u.ofLp ⟨1, by omega⟩ +
            ∑ k ∈ s, M i k * u.ofLp i * u.ofLp k :=
      fun i ↦ sum_fin_split_two hd _
    simp_rw [hsplit_inner]
    rw [sum_fin_split_two hd]
    have h0lt : (0 : ℕ) < 2 := by decide
    have h1lt : (1 : ℕ) < 2 := by decide
    have htop0 : (∑ k ∈ s, M ⟨0, by omega⟩ k * u.ofLp ⟨0, by omega⟩ * u.ofLp k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [M, block2Diag, h0lt, hs_mem k hk]
    have htop1 : (∑ k ∈ s, M ⟨1, by omega⟩ k * u.ofLp ⟨1, by omega⟩ * u.ofLp k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [M, block2Diag, h1lt, hs_mem k hk]
    have htail : (∑ j ∈ s, (M j ⟨0, by omega⟩ * u.ofLp j * u.ofLp ⟨0, by omega⟩ +
          M j ⟨1, by omega⟩ * u.ofLp j * u.ofLp ⟨1, by omega⟩ +
          ∑ k ∈ s, M j k * u.ofLp j * u.ofLp k)) = ∑ j ∈ s, μ j * u.ofLp j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : ¬ j.1 < 2 := hs_mem j hj
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hj2 (by simp [h])
      have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj2 (by simp [h])
      have hM0 : M j ⟨0, by omega⟩ = 0 := by simp [M, block2Diag, hj2, hne0]
      have hM1 : M j ⟨1, by omega⟩ = 0 := by simp [M, block2Diag, hj2, hne1]
      have hsumk : (∑ k ∈ s, M j k * u.ofLp j * u.ofLp k) = μ j * u.ofLp j ^ 2 := by
        have hif : ∀ k ∈ s, M j k * u.ofLp j * u.ofLp k =
            if j = k then μ j * u.ofLp j ^ 2 else 0 := fun k _ ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [M, block2Diag, hj2, sq]; ring
          · simp [M, block2Diag, hj2, hjk]
        rw [Finset.sum_congr rfl hif, Finset.sum_ite_eq]; simp [hj]
      rw [hM0, hM1, hsumk]; ring
    rw [htop0, htop1, htail, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [M, block2Diag, proj2Vec]
  have hle : (block2Diag_isHermitian hA μ).eigenvalues₀ ⟨0, by simpa using hd_pos⟩ ≤
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    obtain ⟨e, he_norm, he_eig⟩ :=
      exists_unit_top_eigenvector_hd hd_pos (block2Diag_isHermitian hA μ)
    rw [← he_eig, hquad e]
    have h1 := hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (proj2Vec hd e)
    have h2 : ∑ j ∈ s, μ j * e.ofLp j ^ 2 ≤
        ∑ j ∈ s, hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * e.ofLp j ^ 2 :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_right (hμ j (Finset.mem_filter.1 hj).2) (sq_nonneg _)
    rw [← Finset.mul_sum] at h2
    have h3 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖proj2Vec hd e‖ ^ 2 +
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ∑ j ∈ s, e.ofLp j ^ 2 =
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖e‖ ^ 2 := by
      rw [hnorm e]; ring
    rw [he_norm, one_pow, mul_one] at h3
    linarith
  have hge : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      (block2Diag_isHermitian hA μ).eigenvalues₀ ⟨0, by simpa using hd_pos⟩ := by
    obtain ⟨v₂, hv₂_norm, hv₂_eig⟩ := exists_unit_top_eigenvector_hd zero_lt_two hA
    let v : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦ if hj : j.1 < 2 then v₂.ofLp ⟨j.1, hj⟩ else 0)
    have hproj : proj2Vec hd v = v₂ := by
      ext i; fin_cases i <;> simp [proj2Vec, v]
    have htail0 : ∀ j ∈ s, v.ofLp j = 0 := fun j hj ↦ by
      have hj2 : ¬ j.1 < 2 := by rw [Finset.mem_filter] at hj; omega
      simp [v, hj2]
    have hv_norm : ‖v‖ ^ 2 = 1 := by
      rw [hnorm v, hproj, hv₂_norm, one_pow,
        Finset.sum_eq_zero (fun j hj ↦ by rw [htail0 j hj, zero_pow two_ne_zero]), add_zero]
    have hv_quad : ⟪v, M.toEuclideanLin v⟫_ℝ = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [hquad v, hproj, hv₂_eig,
        Finset.sum_eq_zero (fun j hj ↦ by rw [htail0 j hj, zero_pow two_ne_zero, mul_zero]),
        add_zero]
    have hray :=
      (block2Diag_isHermitian hA μ).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v
    rw [hv_quad, hv_norm, mul_one] at hray
    exact hray
  exact le_antisymm hle hge

/-- Canonical isometric embedding `ℝ^2 → ℝ^d` placing coordinates `(0, 1)` and padding zeros. -/
@[expose] def embed2DVec {d : ℕ} (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if hj : j.1 < 2 then v.ofLp ⟨j.1, hj⟩ else 0)

theorem embed2DVec_ofLp {d : ℕ} (v : EuclideanSpace ℝ (Fin 2)) (j : Fin d) :
    (embed2DVec v).ofLp j = if hj : j.1 < 2 then v.ofLp ⟨j.1, hj⟩ else 0 := rfl

private lemma inner_embed2DVec_left {d : ℕ} (hd : 2 < d) (w : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, embed2DVec v⟫_ℝ = ⟪proj2Vec hd w, v⟫_ℝ := by
  rw [PiLp.inner_apply, sum_fin_split_two hd, PiLp.inner_apply, Fin.sum_univ_two]
  have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 2 ≤ j.1),
      ⟪w.ofLp j, (embed2DVec v).ofLp j⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj2 : ¬ j.1 < 2 := by rw [Finset.mem_filter] at hj; omega
      simp [embed2DVec_ofLp, hj2]
  rw [htail, add_zero]
  simp [proj2Vec, embed2DVec_ofLp]

private lemma inner_embed2DVec {d : ℕ} (hd : 2 < d) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪embed2DVec (d := d) u, embed2DVec v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [inner_embed2DVec_left hd]
  congr 1; ext i; fin_cases i <;> simp [proj2Vec, embed2DVec_ofLp]

private lemma dist_embed2DVec {d : ℕ} (hd : 2 < d) (u v : EuclideanSpace ℝ (Fin 2)) :
    dist (embed2DVec (d := d) u) (embed2DVec v) = dist u v := by
  have hsub : embed2DVec (d := d) u - embed2DVec v = embed2DVec (u - v) := by
    ext j; by_cases hj : j.1 < 2 <;> simp [embed2DVec_ofLp, hj]
  rw [dist_eq_norm, dist_eq_norm, hsub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_embed2DVec hd]

/-! ### 2. Embedding a 2D Dataset into `ℝ^d` (`2 < d`) -/

private def embed2DFeatures {d N₂ : ℕ} (q : ℕ) (x₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (i : Fin (q * N₂ + (d - 2) * 2)) : EuclideanSpace ℝ (Fin d) :=
  if hi : i.1 < q * N₂ then
    embed2DVec (x₂ (finProdFinEquiv.symm ⟨i.1, hi⟩).2)
  else
    have hi_lt := i.isLt
    let p : Fin (d - 2) × Fin 2 := finProdFinEquiv.symm ⟨i.1 - q * N₂, by omega⟩
    let coord : Fin d := ⟨p.1.1 + 2, by have := p.1.isLt; omega⟩
    EuclideanSpace.single coord (if p.2 = 0 then 1 else -1)

private def embed2DLabels {d N₂ : ℕ} (q : ℕ) (y₂ : Fin N₂ → ℝ)
    (i : Fin (q * N₂ + (d - 2) * 2)) : ℝ :=
  if hi : i.1 < q * N₂ then y₂ (finProdFinEquiv.symm ⟨i.1, hi⟩).2 else 1

private lemma embed2DFeatures_castAdd {d N₂ : ℕ} (q : ℕ)
    (x₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (a : Fin q) (r : Fin N₂) :
    embed2DFeatures (d := d) q x₂ (Fin.castAdd ((d - 2) * 2) (finProdFinEquiv (a, r))) =
      embed2DVec (x₂ r) := by
  have hlt : (Fin.castAdd ((d - 2) * 2) (finProdFinEquiv (a, r))).1 < q * N₂ :=
    (finProdFinEquiv (a, r)).isLt
  simp only [embed2DFeatures, hlt, ↓reduceDIte]
  have hidx : ∀ h, (⟨(Fin.castAdd ((d - 2) * 2) (finProdFinEquiv (a, r))).1, h⟩ :
      Fin (q * N₂)) = finProdFinEquiv (a, r) := fun _ ↦ Fin.ext rfl
  simp_rw [hidx, finProdFinEquiv.symm_apply_apply]

private lemma embed2DLabels_castAdd {d N₂ : ℕ} (q : ℕ) (y₂ : Fin N₂ → ℝ) (a : Fin q)
    (r : Fin N₂) :
    embed2DLabels (d := d) q y₂ (Fin.castAdd ((d - 2) * 2) (finProdFinEquiv (a, r))) = y₂ r := by
  have hlt : (Fin.castAdd ((d - 2) * 2) (finProdFinEquiv (a, r))).1 < q * N₂ :=
    (finProdFinEquiv (a, r)).isLt
  simp only [embed2DLabels, hlt, ↓reduceDIte]
  have hidx : ∀ h, (⟨(Fin.castAdd ((d - 2) * 2) (finProdFinEquiv (a, r))).1, h⟩ :
      Fin (q * N₂)) = finProdFinEquiv (a, r) := fun _ ↦ Fin.ext rfl
  simp_rw [hidx, finProdFinEquiv.symm_apply_apply]

private lemma embed2DFeatures_natAdd {d N₂ : ℕ} (q : ℕ)
    (x₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (m : Fin (d - 2)) (b : Fin 2) :
    embed2DFeatures (d := d) q x₂ (Fin.natAdd (q * N₂) (finProdFinEquiv (m, b))) =
      EuclideanSpace.single ⟨m.1 + 2, by have := m.isLt; omega⟩ (if b = 0 then 1 else -1) := by
  have hnot : ¬ (Fin.natAdd (q * N₂) (finProdFinEquiv (m, b))).1 < q * N₂ := by simp
  simp only [embed2DFeatures, hnot, ↓reduceDIte]
  have hidx : ∀ h, (⟨(Fin.natAdd (q * N₂) (finProdFinEquiv (m, b))).1 - q * N₂, h⟩ :
      Fin ((d - 2) * 2)) = finProdFinEquiv (m, b) := fun _ ↦ Fin.ext (by simp)
  simp_rw [hidx, finProdFinEquiv.symm_apply_apply]

private lemma embed2DLabels_natAdd {d N₂ : ℕ} (q : ℕ) (y₂ : Fin N₂ → ℝ)
    (i : Fin ((d - 2) * 2)) :
    embed2DLabels (d := d) q y₂ (Fin.natAdd (q * N₂) i) = 1 := by
  have hnot : ¬ (Fin.natAdd (q * N₂) i).1 < q * N₂ := by simp
  simp only [embed2DLabels, hnot, ↓reduceDIte]

private lemma embed2D_binaryLabels {d N₂ : ℕ} (q : ℕ) {y₂ : Fin N₂ → ℝ}
    (hy₂ : IsBinaryLabels y₂) :
    IsBinaryLabels (embed2DLabels (d := d) q y₂) := fun i ↦ by
  dsimp only [embed2DLabels]
  split_ifs
  · exact hy₂ _
  · exact Or.inl rfl

private lemma embed2D_nonSeparable {d N₂ : ℕ} (hd : 2 < d) {q : ℕ} (hq : 0 < q)
    {x₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)} {y₂ : Fin N₂ → ℝ} (hx₂ : IsNonSeparable x₂ y₂) :
    IsNonSeparable (embed2DFeatures (d := d) q x₂) (embed2DLabels (d := d) q y₂) := by
  rw [isNonSeparable_iff]; intro w
  obtain ⟨r, hr⟩ := (isNonSeparable_iff x₂ y₂).1 hx₂ (proj2Vec hd w)
  refine ⟨Fin.castAdd ((d - 2) * 2) (finProdFinEquiv (⟨0, hq⟩, r)), ?_⟩
  rw [embed2DLabels_castAdd, embed2DFeatures_castAdd, inner_embed2DVec_left hd]
  exact hr

private lemma embed2D_fullRank {d N₂ : ℕ} (hd : 2 < d) {q : ℕ} (hq : 0 < q)
    {x₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)} (hx₂ : IsFullRankFeatures x₂) :
    IsFullRankFeatures (embed2DFeatures (d := d) q x₂) := by
  rw [isFullRankFeatures_iff, eq_top_iff]; intro v _
  let x := embed2DFeatures (d := d) q x₂
  let embL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := embed2DVec
      map_add' := fun a b ↦ by ext j; by_cases hj : j.1 < 2 <;> simp [embed2DVec_ofLp, hj]
      map_smul' := fun c a ↦ by ext j; by_cases hj : j.1 < 2 <;> simp [embed2DVec_ofLp, hj] }
  have hsub2 : ∀ u : EuclideanSpace ℝ (Fin 2),
      embed2DVec u ∈ Submodule.span ℝ (Set.range x) := fun u ↦ by
    have hu : u ∈ Submodule.span ℝ (Set.range x₂) := by
      rw [(isFullRankFeatures_iff x₂).1 hx₂]; trivial
    have hmap : embL u ∈ Submodule.map embL (Submodule.span ℝ (Set.range x₂)) :=
      Submodule.mem_map_of_mem hu
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    refine ⟨Fin.castAdd ((d - 2) * 2) (finProdFinEquiv (⟨0, hq⟩, r)), ?_⟩
    exact embed2DFeatures_castAdd q x₂ ⟨0, hq⟩ r
  have hbasis : ∀ j : Fin d, EuclideanSpace.single j (1 : ℝ) ∈
      Submodule.span ℝ (Set.range x) := fun j ↦ by
    by_cases hj : j.1 < 2
    · have heq : embed2DVec (d := d) (EuclideanSpace.single ⟨j.1, hj⟩ (1 : ℝ)) =
          EuclideanSpace.single j (1 : ℝ) := by
        ext m
        by_cases hm : m.1 < 2
        · simp [embed2DVec_ofLp, hm, Fin.ext_iff]
        · have hne : m ≠ j := fun h ↦ hm (h ▸ hj)
          simp [embed2DVec_ofLp, hm, hne]
      rw [← heq]; exact hsub2 _
    · let j₀ : Fin (d - 2) := ⟨j.1 - 2, by omega⟩
      refine Submodule.subset_span ⟨Fin.natAdd (q * N₂) (finProdFinEquiv (j₀, (0 : Fin 2))), ?_⟩
      dsimp only [x]
      rw [embed2DFeatures_natAdd]
      have hcoord : (⟨j₀.1 + 2, by have := j₀.isLt; omega⟩ : Fin d) = j :=
        Fin.ext (by dsimp only [j₀]; omega)
      simp [hcoord]
  have hv : v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  rw [hv]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hbasis j)

private lemma embed2D_isMinOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {d N₂ q : ℕ}
    (hd : 2 < d) {x₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)} {y₂ : Fin N₂ → ℝ}
    {wstar₂ : EuclideanSpace ℝ (Fin 2)}
    (hmin₂ : IsMinOn (classificationLoss ℓ x₂ y₂) Set.univ wstar₂) :
    IsMinOn (classificationLoss ℓ (embed2DFeatures (d := d) q x₂) (embed2DLabels (d := d) q y₂))
      Set.univ (embed2DVec wstar₂) := by
  let x := embed2DFeatures (d := d) q x₂
  let y := embed2DLabels (d := d) q y₂
  have hloss : ∀ w : EuclideanSpace ℝ (Fin d), classificationLoss ℓ x y w =
      ((q * N₂ + (d - 2) * 2 : ℕ) : ℝ)⁻¹ *
        ((q : ℝ) * (N₂ : ℝ) * classificationLoss ℓ x₂ y₂ (proj2Vec hd w) +
          ∑ j : Fin (d - 2), (ℓ (-w.ofLp ⟨j.1 + 2, by omega⟩) +
            ℓ (w.ofLp ⟨j.1 + 2, by omega⟩))) := fun w ↦ by
    rw [classificationLoss_apply, Fin.sum_univ_add]
    have h1 : (∑ k : Fin (q * N₂),
        ℓ (-y (Fin.castAdd _ k) * ⟪w, x (Fin.castAdd _ k)⟫_ℝ)) =
        (q : ℝ) * (N₂ : ℝ) * classificationLoss ℓ x₂ y₂ (proj2Vec hd w) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hterm : ∀ a : Fin q, ∀ r : Fin N₂,
          ℓ (-y (Fin.castAdd _ (finProdFinEquiv (a, r))) *
              ⟪w, x (Fin.castAdd _ (finProdFinEquiv (a, r)))⟫_ℝ) =
            ℓ (-y₂ r * ⟪proj2Vec hd w, x₂ r⟫_ℝ) := fun a r ↦ by
        simp only [y, x, embed2DLabels_castAdd, embed2DFeatures_castAdd,
          inner_embed2DVec_left hd]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        classificationLoss_apply]
      by_cases hN₂ : N₂ = 0
      · subst hN₂; simp
      · have hne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN₂
        field_simp [hne]
    have h2 : (∑ k : Fin ((d - 2) * 2),
        ℓ (-y (Fin.natAdd (q * N₂) k) * ⟪w, x (Fin.natAdd (q * N₂) k)⟫_ℝ)) =
        ∑ j : Fin (d - 2), (ℓ (-w.ofLp ⟨j.1 + 2, by omega⟩) +
          ℓ (w.ofLp ⟨j.1 + 2, by omega⟩)) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_two]
      simp only [y, x, embed2DLabels_natAdd, embed2DFeatures_natAdd, Fin.isValue, ↓reduceIte,
        one_ne_zero]
      simp [EuclideanSpace.inner_single_right]
    rw [h1, h2]
  intro w _
  change classificationLoss ℓ x y (embed2DVec wstar₂) ≤ classificationLoss ℓ x y w
  rw [hloss, hloss]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hproj : proj2Vec hd (embed2DVec wstar₂) = wstar₂ := by
    ext i; fin_cases i <;> simp [proj2Vec, embed2DVec_ofLp]
  have htail0 : ∀ j : Fin (d - 2), (embed2DVec (d := d) wstar₂).ofLp ⟨j.1 + 2, by omega⟩ = 0 :=
    fun j ↦ by simp [embed2DVec_ofLp, show ¬ (j.1 + 2 < 2) by omega]
  have hleft : (q : ℝ) * (N₂ : ℝ) * classificationLoss ℓ x₂ y₂ (proj2Vec hd (embed2DVec wstar₂)) ≤
      (q : ℝ) * (N₂ : ℝ) * classificationLoss ℓ x₂ y₂ (proj2Vec hd w) := by
    rw [hproj]
    exact mul_le_mul_of_nonneg_left (hmin₂ (mem_univ _)) (by positivity)
  have hright : (∑ j : Fin (d - 2), (ℓ (-((embed2DVec (d := d) wstar₂).ofLp ⟨j.1 + 2, by omega⟩)) +
        ℓ ((embed2DVec (d := d) wstar₂).ofLp ⟨j.1 + 2, by omega⟩))) ≤
      ∑ j : Fin (d - 2), (ℓ (-w.ofLp ⟨j.1 + 2, by omega⟩) +
        ℓ (w.ofLp ⟨j.1 + 2, by omega⟩)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [htail0 j, neg_zero]
    have hconv := hℓ.strictConvex.convexOn.2 (mem_univ (-w.ofLp ⟨j.1 + 2, by omega⟩))
      (mem_univ (w.ofLp ⟨j.1 + 2, by omega⟩))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have hzero : 1 / 2 * -w.ofLp ⟨j.1 + 2, by omega⟩ + 1 / 2 * w.ofLp ⟨j.1 + 2, by omega⟩ = 0 := by
      ring
    rw [hzero] at hconv
    linarith
  exact add_le_add hleft hright

private lemma embed2D_gradient_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {d N₂ q : ℕ}
    (hd : 2 < d) (x₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (y₂ : Fin N₂ → ℝ)
    (w₂ : EuclideanSpace ℝ (Fin 2)) :
    let x := embed2DFeatures (d := d) q x₂
    let y := embed2DLabels (d := d) q y₂
    gradient (classificationLoss ℓ x y) (embed2DVec w₂) =
      (((q * N₂ : ℕ) : ℝ) / ((q * N₂ + (d - 2) * 2 : ℕ) : ℝ)) •
        embed2DVec (gradient (classificationLoss ℓ x₂ y₂) w₂) := by
  dsimp only
  let x := embed2DFeatures (d := d) q x₂
  let y := embed2DLabels (d := d) q y₂
  rw [(classificationLoss_hasGradientAt hℓ.differentiable x y (embed2DVec w₂)).gradient,
    (classificationLoss_hasGradientAt hℓ.differentiable x₂ y₂ w₂).gradient, Fin.sum_univ_add]
  have h1 : (∑ k : Fin (q * N₂),
      deriv ℓ (-y (Fin.castAdd _ k) * ⟪embed2DVec w₂, x (Fin.castAdd _ k)⟫_ℝ) •
        (-y (Fin.castAdd _ k) • x (Fin.castAdd _ k))) =
      (q : ℝ) • embed2DVec (∑ r : Fin N₂,
        deriv ℓ (-y₂ r * ⟪w₂, x₂ r⟫_ℝ) • (-y₂ r • x₂ r)) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ a : Fin q, ∀ r : Fin N₂,
        deriv ℓ (-y (Fin.castAdd _ (finProdFinEquiv (a, r))) *
            ⟪embed2DVec w₂, x (Fin.castAdd _ (finProdFinEquiv (a, r)))⟫_ℝ) •
          (-y (Fin.castAdd _ (finProdFinEquiv (a, r))) •
            x (Fin.castAdd _ (finProdFinEquiv (a, r)))) =
          embed2DVec (deriv ℓ (-y₂ r * ⟪w₂, x₂ r⟫_ℝ) • (-y₂ r • x₂ r)) := fun a r ↦ by
      simp only [y, x, embed2DLabels_castAdd, embed2DFeatures_castAdd, inner_embed2DVec hd]
      ext j; by_cases hj : j.1 < 2 <;> simp [embed2DVec_ofLp, hj]
    let embL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := embed2DVec
        map_add' := fun a b ↦ by ext j; by_cases hj : j.1 < 2 <;> simp [embed2DVec_ofLp, hj]
        map_smul' := fun c a ↦ by ext j; by_cases hj : j.1 < 2 <;> simp [embed2DVec_ofLp, hj] }
    have hsum : (∑ r : Fin N₂,
        embed2DVec (d := d) (deriv ℓ (-y₂ r * ⟪w₂, x₂ r⟫_ℝ) • (-y₂ r • x₂ r))) =
        embed2DVec (∑ r : Fin N₂, deriv ℓ (-y₂ r * ⟪w₂, x₂ r⟫_ℝ) • (-y₂ r • x₂ r)) :=
      (map_sum embL _ Finset.univ).symm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum]
  have h2 : (∑ k : Fin ((d - 2) * 2),
      deriv ℓ (-y (Fin.natAdd (q * N₂) k) * ⟪embed2DVec w₂, x (Fin.natAdd (q * N₂) k)⟫_ℝ) •
        (-y (Fin.natAdd (q * N₂) k) • x (Fin.natAdd (q * N₂) k))) = 0 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : (embed2DVec (d := d) w₂).ofLp ⟨j.1 + 2, by have := j.isLt; omega⟩ = 0 := by
      simp [embed2DVec_ofLp, show ¬ (j.1 + 2 < 2) by omega]
    simp only [y, x, embed2DLabels_natAdd, embed2DFeatures_natAdd, Fin.isValue, ↓reduceIte,
      one_ne_zero, EuclideanSpace.inner_single_right, h0, one_smul, neg_smul]
    ext m
    by_cases hm : m = ⟨j.1 + 2, by have := j.isLt; omega⟩ <;> simp [hm]
  rw [h1, h2, add_zero]
  ext m
  by_cases hm : m.1 < 2 <;> simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    embed2DVec_ofLp, hm, ↓reduceDIte, mul_zero, Nat.cast_mul, div_eq_mul_inv]
  by_cases hN₂ : N₂ = 0
  · subst hN₂; simp
  · have hne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN₂
    field_simp [hne]

private lemma embed2D_symmHessianMatrix_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {d N₂ q : ℕ} (hd : 2 < d) (x₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) (y₂ : Fin N₂ → ℝ)
    (wstar₂ : EuclideanSpace ℝ (Fin 2)) :
    let x := embed2DFeatures (d := d) q x₂
    let y := embed2DLabels (d := d) q y₂
    let α := ((q * N₂ : ℕ) : ℝ) / ((q * N₂ + (d - 2) * 2 : ℕ) : ℝ)
    let tail := ((q * N₂ + (d - 2) * 2 : ℕ) : ℝ)⁻¹ * (2 * deriv (deriv ℓ) 0)
    symmHessianMatrix (classificationLoss ℓ x y) (embed2DVec wstar₂) =
      block2Diag (α • symmHessianMatrix (classificationLoss ℓ x₂ y₂) wstar₂) (fun _ ↦ tail) := by
  dsimp only
  let x := embed2DFeatures (d := d) q x₂
  let y := embed2DLabels (d := d) q y₂
  ext j k
  rw [classificationLoss_symmHessianMatrix_general hℓ.contDiff_two hℓ.differentiable_deriv,
    Fin.sum_univ_add]
  have h1 : (∑ i : Fin (q * N₂),
      deriv (deriv ℓ) (-y (Fin.castAdd _ i) * ⟪embed2DVec wstar₂, x (Fin.castAdd _ i)⟫_ℝ) *
        (y (Fin.castAdd _ i) * (x (Fin.castAdd _ i)).ofLp j) *
        (y (Fin.castAdd _ i) * (x (Fin.castAdd _ i)).ofLp k)) =
      if hj : j.1 < 2 then if hk : k.1 < 2 then
        (q : ℝ) * (N₂ : ℝ) * symmHessianMatrix (classificationLoss ℓ x₂ y₂) wstar₂
          ⟨j.1, hj⟩ ⟨k.1, hk⟩ else 0 else 0 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ a : Fin q, ∀ r : Fin N₂,
        deriv (deriv ℓ) (-y (Fin.castAdd _ (finProdFinEquiv (a, r))) *
            ⟪embed2DVec wstar₂, x (Fin.castAdd _ (finProdFinEquiv (a, r)))⟫_ℝ) *
          (y (Fin.castAdd _ (finProdFinEquiv (a, r))) *
            (x (Fin.castAdd _ (finProdFinEquiv (a, r)))).ofLp j) *
          (y (Fin.castAdd _ (finProdFinEquiv (a, r))) *
            (x (Fin.castAdd _ (finProdFinEquiv (a, r)))).ofLp k) =
        if hj : j.1 < 2 then if hk : k.1 < 2 then
          deriv (deriv ℓ) (-y₂ r * ⟪wstar₂, x₂ r⟫_ℝ) * (y₂ r * (x₂ r).ofLp ⟨j.1, hj⟩) *
            (y₂ r * (x₂ r).ofLp ⟨k.1, hk⟩) else 0 else 0 := fun a r ↦ by
      simp only [y, x, embed2DLabels_castAdd, embed2DFeatures_castAdd, inner_embed2DVec hd]
      by_cases hj : j.1 < 2 <;> by_cases hk : k.1 < 2 <;> simp [embed2DVec_ofLp, hj, hk]
    simp_rw [hterm]
    by_cases hj : j.1 < 2 <;> by_cases hk : k.1 < 2
    · simp only [hj, hk, ↓reduceDIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [classificationLoss_symmHessianMatrix_general hℓ.contDiff_two hℓ.differentiable_deriv]
      by_cases hN₂ : N₂ = 0
      · subst hN₂; simp
      · have hne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN₂
        field_simp [hne]
    · simp [hj, hk]
    · simp [hj]
    · simp [hj]
  have h2 : (∑ i : Fin ((d - 2) * 2),
      deriv (deriv ℓ)
          (-y (Fin.natAdd (q * N₂) i) * ⟪embed2DVec wstar₂, x (Fin.natAdd (q * N₂) i)⟫_ℝ) *
        (y (Fin.natAdd (q * N₂) i) * (x (Fin.natAdd (q * N₂) i)).ofLp j) *
        (y (Fin.natAdd (q * N₂) i) * (x (Fin.natAdd (q * N₂) i)).ofLp k)) =
      if ¬ j.1 < 2 then if j = k then 2 * deriv (deriv ℓ) 0 else 0 else 0 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ m : Fin (d - 2), ∑ b : Fin 2,
        deriv (deriv ℓ) (-y (Fin.natAdd (q * N₂) (finProdFinEquiv (m, b))) *
            ⟪embed2DVec wstar₂, x (Fin.natAdd (q * N₂) (finProdFinEquiv (m, b)))⟫_ℝ) *
          (y (Fin.natAdd (q * N₂) (finProdFinEquiv (m, b))) *
            (x (Fin.natAdd (q * N₂) (finProdFinEquiv (m, b)))).ofLp j) *
          (y (Fin.natAdd (q * N₂) (finProdFinEquiv (m, b))) *
            (x (Fin.natAdd (q * N₂) (finProdFinEquiv (m, b)))).ofLp k) =
        if m.1 + 2 = j.1 ∧ j = k then 2 * deriv (deriv ℓ) 0 else 0 := fun m ↦ by
      rw [Fin.sum_univ_two]
      have h0 : (embed2DVec (d := d) wstar₂).ofLp ⟨m.1 + 2, by have := m.isLt; omega⟩ = 0 := by
        simp [embed2DVec_ofLp, show ¬ (m.1 + 2 < 2) by omega]
      simp only [y, x, embed2DLabels_natAdd, embed2DFeatures_natAdd, Fin.isValue, ↓reduceIte,
        one_ne_zero, EuclideanSpace.inner_single_right, h0]
      by_cases hmj : m.1 + 2 = j.1
      · by_cases hjk : j = k
        · subst hjk
          simp [hmj]; ring
        · simp [hmj, hjk]
      · have hne : (⟨m.1 + 2, by have := m.isLt; omega⟩ : Fin d) ≠ j :=
          fun h ↦ hmj (congrArg Fin.val h)
        simp [hne, hmj]
    simp_rw [hterm]
    by_cases hj : j.1 < 2
    · simp only [hj, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun h ↦ by omega
    · simp only [hj, not_false_eq_true, ↓reduceIte]
      by_cases hjk : j = k
      · subst hjk
        let m₀ : Fin (d - 2) := ⟨j.1 - 2, by omega⟩
        have heq : ∀ m : Fin (d - 2),
            (if m.1 + 2 = j.1 ∧ j = j then 2 * deriv (deriv ℓ) 0 else 0) =
              if m = m₀ then 2 * deriv (deriv ℓ) 0 else 0 := fun m ↦ by
          by_cases hm : m = m₀
          · subst hm; simp [m₀, show j.1 - 2 + 2 = j.1 by omega]
          · have hne : m.1 + 2 ≠ j.1 := by
              have hval : m.1 ≠ m₀.1 := fun h ↦ hm (Fin.ext h)
              dsimp only [m₀] at hval; omega
            simp [hm, hne]
        rw [Finset.sum_congr rfl fun m _ ↦ heq m]
        simp
      · simp [hjk]
  rw [h1, h2]
  by_cases hj : j.1 < 2 <;> by_cases hk : k.1 < 2
  · simp [block2Diag, hj, hk, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul]; ring
  · simp [block2Diag, hj, hk]
  · simp [block2Diag, hj]
  · by_cases hjk : j = k <;> simp [block2Diag, hj, hk, hjk]

private lemma higher_dim_cycle_of_2d {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {d : ℕ}
    (hd : 2 < d) {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    ∃ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
      (wstar w_init : EuclideanSpace ℝ (Fin d)) (k : ℕ)
      (cycle : Fin k → EuclideanSpace ℝ (Fin d)),
      0 < N ∧ IsBinaryLabels y ∧ IsNonSeparable x y ∧ IsFullRankFeatures x ∧
        IsMinOn (classificationLoss ℓ x y) Set.univ wstar ∧
        let L := classificationLoss ℓ x y
        let η := γ / maxHessianEig (by omega : 0 < d) L wstar
        ConvergesToCycle (gdStep L η) w_init cycle := by
  obtain ⟨N₂, x₂, y₂, wstar₂, w_init₂, k, cycle₂, hN₂, hy₂, hx₂, hfull₂, hmin₂, hconv₂⟩ :=
    two_dim_convergence_to_cycle hℓ hγ
  let L₂ := classificationLoss ℓ x₂ y₂
  have hlam₂_pos : 0 < maxHessianEig zero_lt_two L₂ wstar₂ := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have hne : e₀ ≠ 0 := ne_of_apply_ne (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (by simp [e₀])
    have hpd := classificationLoss_hessian_posDef_of_fullRank hℓ hN₂ hy₂ hfull₂ wstar₂ hne
    have hH2 := symmHessianMatrix_isHermitian L₂ wstar₂
    have hray := hH2.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
    rw [show ‖e₀‖ = 1 by simp [e₀], one_pow, mul_one, ← maxHessianEig_def zero_lt_two] at hray
    exact hpd.trans_le hray
  obtain ⟨q_pred, hq_lt⟩ := exists_nat_gt
    ((2 * deriv (deriv ℓ) 0) / ((N₂ : ℝ) * maxHessianEig zero_lt_two L₂ wstar₂))
  let q : ℕ := q_pred + 1
  have hq_pos : 0 < q := Nat.succ_pos q_pred
  have hq_bound : 2 * deriv (deriv ℓ) 0 ≤
      ((q * N₂ : ℕ) : ℝ) * maxHessianEig zero_lt_two L₂ wstar₂ := by
    have hden : 0 < (N₂ : ℝ) * maxHessianEig zero_lt_two L₂ wstar₂ :=
      mul_pos (Nat.cast_pos.2 hN₂) hlam₂_pos
    have hq_lt' : (2 * deriv (deriv ℓ) 0) / ((N₂ : ℝ) * maxHessianEig zero_lt_two L₂ wstar₂) <
        (q : ℝ) := hq_lt.trans (by dsimp only [q]; push_cast; linarith)
    have hlt := (div_lt_iff₀ hden).1 hq_lt'
    push_cast; linarith
  let N : ℕ := q * N₂ + (d - 2) * 2
  let x := embed2DFeatures (d := d) q x₂
  let y := embed2DLabels (d := d) q y₂
  let L := classificationLoss ℓ x y
  let wstar : EuclideanSpace ℝ (Fin d) := embed2DVec wstar₂
  have hN_pos : 0 < N := Nat.add_pos_left (Nat.mul_pos hq_pos hN₂) _
  let α : ℝ := ((q * N₂ : ℕ) : ℝ) / (N : ℝ)
  have hα_pos : 0 < α :=
    div_pos (Nat.cast_pos.2 (Nat.mul_pos hq_pos hN₂)) (Nat.cast_pos.2 hN_pos)
  have hd_pos : 0 < d := by omega
  have hmax_eq : maxHessianEig hd_pos L wstar = α * maxHessianEig zero_lt_two L₂ wstar₂ := by
    have hH := embed2D_symmHessianMatrix_eq (q := q) hℓ hd x₂ y₂ wstar₂
    let A := α • symmHessianMatrix L₂ wstar₂
    have hA : A.IsHermitian := (symmHessianMatrix_isHermitian L₂ wstar₂).smul (IsSelfAdjoint.all α)
    have htail :
        (N : ℝ)⁻¹ * (2 * deriv (deriv ℓ) 0) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      have heig : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          α * maxHessianEig zero_lt_two L₂ wstar₂ :=
        eigenvalues₀_zero_smul zero_lt_two hα_pos.le (symmHessianMatrix_isHermitian L₂ wstar₂)
      rw [heig]
      dsimp only [α]
      rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 hN_pos), mul_comm ((N : ℝ)⁻¹),
        mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.2 hN_pos).ne', mul_one]
      exact hq_bound
    rw [maxHessianEig_def, eigenvalues₀_congr_dim hH (symmHessianMatrix_isHermitian L wstar)
      (block2Diag_isHermitian hA _) ⟨0, by simpa using hd_pos⟩,
      block2Diag_eigenvalues₀_zero_eq hd hA (fun _ _ ↦ htail)]
    exact eigenvalues₀_zero_smul zero_lt_two hα_pos.le (symmHessianMatrix_isHermitian L₂ wstar₂)
  let η := γ / maxHessianEig hd_pos L wstar
  let η₂ := γ / maxHessianEig zero_lt_two L₂ wstar₂
  have hstep_embed : ∀ w₂ : EuclideanSpace ℝ (Fin 2),
      gdStep L η (embed2DVec (d := d) w₂) = embed2DVec (gdStep L₂ η₂ w₂) := fun w₂ ↦ by
    have hmax_eq' : maxHessianEig hd_pos (classificationLoss ℓ x y) (embed2DVec wstar₂) =
        α * maxHessianEig zero_lt_two L₂ wstar₂ := hmax_eq
    dsimp only [η, η₂, L, L₂, wstar]
    rw [gdStep_apply, gdStep_apply, embed2D_gradient_eq hℓ hd, hmax_eq']
    have hcancel : (γ / (α * maxHessianEig zero_lt_two L₂ wstar₂)) * α =
        γ / maxHessianEig zero_lt_two L₂ wstar₂ := by
      field_simp [hα_pos.ne', hlam₂_pos.ne']
    rw [smul_smul, hcancel]
    ext j; by_cases hj : j.1 < 2
    · simp [embed2DVec_ofLp, hj, L₂]
    · simp [embed2DVec_ofLp, hj]
  have hiter_embed : ∀ t : ℕ, ∀ w₂ : EuclideanSpace ℝ (Fin 2),
      (gdStep L η)^[t] (embed2DVec (d := d) w₂) = embed2DVec ((gdStep L₂ η₂)^[t] w₂) := by
    intro t w₂; induction t with
    | zero => simp
    | succ s ih => rw [Function.iterate_succ_apply', ih, hstep_embed, Function.iterate_succ_apply']
  obtain ⟨hk, hinj, hcyc, htend⟩ := hconv₂
  refine ⟨N, x, y, wstar, embed2DVec w_init₂, k, fun t ↦ embed2DVec (cycle₂ t),
    hN_pos, embed2D_binaryLabels q hy₂, embed2D_nonSeparable hd hq_pos hx₂,
    embed2D_fullRank hd hq_pos hfull₂, embed2D_isMinOn hℓ hd hmin₂, ⟨hk, ?_, ?_, ?_⟩⟩
  · intro t₁ t₂ heq
    exact hinj (by
      ext i
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⟨i.1, by omega⟩) heq
      dsimp only at hi
      simp only [embed2DVec_ofLp, i.isLt, ↓reduceDIte] at hi
      exact hi)
  · intro i; dsimp only; rw [hstep_embed, hcyc i]
  · refine htend.congr fun t ↦ ?_
    dsimp only; rw [hiter_embed, dist_embed2DVec hd]

/-! ### 3. Higher-Dimensional Lifting Corollary (`cor:lift-from-2d`) -/

/-- Higher-dimensional convergence to a cycle (`cor:lift-from-2d`,
`sections/higher-dimensions.tex:121–166`): for any `ℓ` satisfying `IndividualLossAssumption`, any
`γ ∈ (0, 2]`, and any dimension `d > 2`, there exists a `d`-dimensional full-rank non-separable
binary classification dataset `(x, y)` with global minimizer `wstar` and initialization `w_init`
whose GD orbit under `η = γ / λ_max(∇² L(wstar))` converges to a genuine cycle of period `k > 1`. -/
theorem higher_dim_convergence_to_cycle {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 2) {d : ℕ} (hd : 2 < d) :
    ∃ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
      (wstar w_init : EuclideanSpace ℝ (Fin d)) (k : ℕ)
      (cycle : Fin k → EuclideanSpace ℝ (Fin d)),
      0 < N ∧ IsBinaryLabels y ∧ IsNonSeparable x y ∧ IsFullRankFeatures x ∧
        IsMinOn (classificationLoss ℓ x y) Set.univ wstar ∧
        let L := classificationLoss ℓ x y
        let η := γ / maxHessianEig (by omega : 0 < d) L wstar
        ConvergesToCycle (gdStep L η) w_init cycle := by
  rcases le_or_gt γ 1 with hγ1 | hγ1
  · exact higher_dim_cycle_of_2d hℓ hd ⟨hγ.1, hγ1⟩
  · obtain ⟨m, x', y', wstar', w_init', k, cycle', hm, hy', hx', hmin', hconv'⟩ :=
      one_dim_convergence_to_cycle hℓ ⟨hγ1, hγ.2⟩
    have hx'_ne0 : ∃ r : Fin m, x' r ≠ 0 := exists_ne_zero_of_convergesToCycle_1D hℓ hconv'
    have hd_pos : 0 < d := by omega
    let N := d * m
    let x := stack1DFeatures (d := d) x'
    let y := stack1DLabels (d := d) y'
    let L := classificationLoss ℓ x y
    let L' := classificationLoss1D ℓ x' y'
    let wstar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ wstar')
    let w_init : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ w_init')
    let cyc : Fin k → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 (fun _ : Fin d ↦ cycle' t)
    let η := γ / maxHessianEig hd_pos L wstar
    let η' := γ / deriv (deriv L') wstar'
    have hiter : ∀ t : ℕ, ∀ j : Fin d,
        ((gdStep L η)^[t] w_init).ofLp j = (gdStep1D L' η')^[t] w_init' := fun t j ↦ by
      simpa [gdIterate_def, gdIterate1D_def, w_init] using
        stack1D_gdIterate_eq hℓ hd_pos hm hy' hx'_ne0 wstar' γ t w_init j
    obtain ⟨hk, hinj, hcyc, htend⟩ := hconv'
    refine ⟨N, x, y, wstar, w_init, k, cyc, Nat.mul_pos hd_pos hm, stack1D_binaryLabels hy',
      stack1D_nonSeparable hd_pos hx', stack1D_fullRank hx'_ne0, stack1D_isMinOn ℓ x' y' hmin',
      ⟨hk, ?_, ?_, ?_⟩⟩
    · intro t₁ t₂ heq
      exact hinj (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd_pos⟩) heq)
    · intro i
      ext j
      have h1 : (gdStep L η (cyc i)).ofLp j = gdStep1D L' η' (cycle' i) := by
        simpa [gdIterate_def, gdIterate1D_def, cyc] using
          stack1D_gdIterate_eq hℓ hd_pos hm hy' hx'_ne0 wstar' γ 1 (cyc i) j
      rw [h1, hcyc i]
    · have hnorm_d : ∀ t : ℕ,
          dist ((gdStep L η)^[t] w_init) (cyc ⟨t % k, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩) =
            Real.sqrt (d : ℝ) *
              dist ((gdStep1D L' η')^[t] w_init')
                (cycle' ⟨t % k, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩) := fun t ↦ by
        rw [EuclideanSpace.dist_eq]
        have hterm : ∀ j : Fin d,
            dist (((gdStep L η)^[t] w_init).ofLp j)
                ((cyc ⟨t % k, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩).ofLp j) ^ 2 =
              dist ((gdStep1D L' η')^[t] w_init')
                (cycle' ⟨t % k, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩) ^ 2 := fun j ↦ by
          rw [hiter t j]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq dist_nonneg]
      simpa only [mul_zero] using ((tendsto_const_nhds (x := Real.sqrt (d : ℝ))).mul htend).congr
        fun t ↦ (hnorm_d t).symm

/-! ### 4. Cyclic-Permutation EoS Violation Construction -/

private lemma cyc_mod_add_one (k t j : ℕ) :
    ((t + j) % k + 1) % k = ((t + 1) % k + j) % k := by
  rw [Nat.add_mod ((t + j) % k) 1 k, Nat.mod_mod, ← Nat.add_mod (t + j) 1 k,
    Nat.add_mod ((t + 1) % k) j k, Nat.mod_mod, ← Nat.add_mod (t + 1) j k, add_right_comm]

private lemma cyc_mod_add_mod (k t j : ℕ) : (t + j) % k = (t % k + j) % k := by
  rw [Nat.add_mod t j k, Nat.add_mod (t % k) j k, Nat.mod_mod]

private def cyc_perm_equiv (k : ℕ) (hk : 0 < k) (t : Fin k) : Fin k ≃ Fin k where
  toFun j := ⟨(t.1 + j.1) % k, Nat.mod_lt _ hk⟩
  invFun i := ⟨(k - t.1 + i.1) % k, Nat.mod_lt _ hk⟩
  left_inv j := Fin.ext (by
    dsimp only
    rw [Nat.add_mod (k - t.1) ((t.1 + j.1) % k) k, Nat.mod_mod, ← Nat.add_mod,
      show k - t.1 + (t.1 + j.1) = k + j.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt])
  right_inv i := Fin.ext (by
    dsimp only
    rw [Nat.add_mod t.1 ((k - t.1 + i.1) % k) k, Nat.mod_mod, ← Nat.add_mod,
      show t.1 + (k - t.1 + i.1) = k + i.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt])

/-- Cyclic-permutation Edge-of-Stability violation (`sections/higher-dimensions.tex:169–194`,
`sections/appendix/app-discussion.tex:36–58`): stacking `k` copies of a 1D cycle with `γ ∈ (0, 2)`
and peak curvature exceeding `(2 / γ) * L''(w*)` via `X = I_k ⊗ x'` and initializing at the
off-sync cyclic profile `(w_init')_{0≤j<k}` yields a `k`-dimensional dataset with step size
`η < 2 / λ_max(∇² L(w*))`, convergence to a cyclic-permutation orbit `cyc` on which sharpness is
constant at `peak > 2 / η` and loss is constant at `loss_cyc > L(w*)`, and `maxHessianEig` along
the GD trajectory converges to `peak > 2 / η` while `L` converges to `loss_cyc > L(w*)`. -/
theorem cyclic_permutation_eos_violation {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m k : ℕ} {x' y' : Fin m → ℝ} {wstar' w_init' γ : ℝ} {cycle' : Fin k → ℝ}
    (hm : 0 < m) (hy' : IsBinaryLabels y') (hx' : IsNonSeparable1D x' y')
    (hmin' : IsMinOn (classificationLoss1D ℓ x' y') Set.univ wstar')
    (hγ : γ ∈ Set.Ioo 0 2)
    (hconv' : ConvergesToCycle (gdStep1D (classificationLoss1D ℓ x' y')
      (γ / deriv (deriv (classificationLoss1D ℓ x' y')) wstar')) w_init' cycle')
    (hpeak : ∃ i : Fin k, (2 / γ) * deriv (deriv (classificationLoss1D ℓ x' y')) wstar' <
      deriv (deriv (classificationLoss1D ℓ x' y')) (cycle' i)) :
    let hk_pos : 0 < k := Nat.zero_lt_of_lt hconv'.1
    let N := k * m
    let X := stack1DFeatures (d := k) x'
    let Y := stack1DLabels (d := k) y'
    let L := classificationLoss ℓ X Y
    let wstar : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ : Fin k ↦ wstar')
    let η' := γ / deriv (deriv (classificationLoss1D ℓ x' y')) wstar'
    let w_init : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 (fun j : Fin k ↦ (gdStep1D (classificationLoss1D ℓ x' y') η')^[j.1] w_init')
    let cyc : Fin k → EuclideanSpace ℝ (Fin k) :=
      fun t ↦ WithLp.toLp 2 (fun j : Fin k ↦ cycle' ⟨(t.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩)
    let η := γ / maxHessianEig hk_pos L wstar
    let peak := (k : ℝ)⁻¹ *
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩)
        (fun i : Fin k ↦ deriv (deriv (classificationLoss1D ℓ x' y')) (cycle' i))
    let loss_cyc := (k : ℝ)⁻¹ * ∑ i : Fin k, classificationLoss1D ℓ x' y' (cycle' i)
    0 < N ∧ IsBinaryLabels Y ∧ IsNonSeparable X Y ∧ IsFullRankFeatures X ∧
      IsMinOn L Set.univ wstar ∧ η < 2 / maxHessianEig hk_pos L wstar ∧
      ConvergesToCycle (gdStep L η) w_init cyc ∧
      (∀ t : Fin k, maxHessianEig hk_pos L (cyc t) = peak) ∧
      (∀ t : Fin k, L (cyc t) = loss_cyc) ∧
      L wstar < loss_cyc ∧ 2 / η < peak ∧
      Tendsto (fun t : ℕ ↦ maxHessianEig hk_pos L (gdIterate L η t w_init)) atTop (𝓝 peak) ∧
      Tendsto (fun t : ℕ ↦ L (gdIterate L η t w_init)) atTop (𝓝 loss_cyc) := by
  dsimp only
  obtain ⟨hk, hinj, hcyc, htend⟩ := hconv'
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hk
  let hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  have hx'_ne0 : ∃ r : Fin m, x' r ≠ 0 :=
    exists_ne_zero_of_convergesToCycle_1D hℓ ⟨hk, hinj, hcyc, htend⟩
  let L' := classificationLoss1D ℓ x' y'
  let X := stack1DFeatures (d := k) x'
  let Y := stack1DLabels (d := k) y'
  let L := classificationLoss ℓ X Y
  let wstar : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ : Fin k ↦ wstar')
  let η' := γ / deriv (deriv L') wstar'
  let w_init : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun j : Fin k ↦ (gdStep1D L' η')^[j.1] w_init')
  let cyc : Fin k → EuclideanSpace ℝ (Fin k) :=
    fun t ↦ WithLp.toLp 2 (fun j : Fin k ↦ cycle' ⟨(t.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩)
  let η := γ / maxHessianEig hk_pos L wstar
  let peak := (k : ℝ)⁻¹ * Finset.univ.sup' hk_ne (fun i : Fin k ↦ deriv (deriv L') (cycle' i))
  let loss_cyc := (k : ℝ)⁻¹ * ∑ i : Fin k, L' (cycle' i)
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
  have hmax_wstar : maxHessianEig hk_pos L wstar = (k : ℝ)⁻¹ * deriv (deriv L') wstar' :=
    stack1D_maxHessianEig_const hℓ hk_pos x' y' wstar'
  have hL''_pos : 0 < deriv (deriv L') wstar' :=
    classificationLoss1D_deriv2_pos hℓ hm hy' hx'_ne0 _
  have hmax_pos : 0 < maxHessianEig hk_pos L wstar := by
    rw [hmax_wstar]; exact mul_pos (inv_pos.2 hk_real_pos) hL''_pos
  have hη_lt : η < 2 / maxHessianEig hk_pos L wstar :=
    div_lt_div_of_pos_right hγ.2 hmax_pos
  have hiter : ∀ t : ℕ, ∀ j : Fin k,
      (gdIterate L η t w_init).ofLp j = (gdStep1D L' η')^[t + j.1] w_init' := fun t j ↦ by
    have h1 := stack1D_gdIterate_eq hℓ hk_pos hm hy' hx'_ne0 wstar' γ t w_init j
    simpa [gdIterate1D_def, w_init, Function.iterate_add_apply] using h1
  have hconv : ConvergesToCycle (gdStep L η) w_init cyc := by
    refine ⟨hk, ?_, ?_, ?_⟩
    · intro t₁ t₂ heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp ⟨0, hk_pos⟩) heq
      simp only [cyc, add_zero, Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt,
        Fin.eta] at h0
      exact hinj h0
    · intro t; ext j
      have h1 : (gdStep L η (cyc t)).ofLp j = gdStep1D L' η' ((cyc t).ofLp j) := by
        simpa [gdIterate_def, gdIterate1D_def] using
          stack1D_gdIterate_eq hℓ hk_pos hm hy' hx'_ne0 wstar' γ 1 (cyc t) j
      rw [h1, show (cyc t).ofLp j = cycle' ⟨(t.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩ from rfl, hcyc]
      simp only [cyc, cyc_mod_add_one k t.1 j.1]
    · have hj_eq : ∀ t : ℕ, ∀ j : Fin k,
          ((gdStep L η)^[t] w_init).ofLp j = (gdStep1D L' η')^[t + j.1] w_init' := fun t j ↦ by
        simpa [gdIterate_def] using hiter t j
      let d_t : ℕ → Fin k → ℝ := fun t j ↦
        dist ((gdStep1D L' η')^[t + j.1] w_init')
          (cycle' ⟨(t + j.1) % k, Nat.mod_lt _ hk_pos⟩)
      have hdist_coord : ∀ t : ℕ, ∀ j : Fin k,
          dist (((gdStep L η)^[t] w_init).ofLp j)
            ((cyc ⟨t % k, Nat.mod_lt _ hk_pos⟩).ofLp j) = d_t t j := fun t j ↦ by
        rw [hj_eq t j]
        dsimp only [cyc, d_t]
        congr 2
        exact Fin.ext (cyc_mod_add_mod k t j.1).symm
      have hnorm_le : ∀ t : ℕ,
          dist ((gdStep L η)^[t] w_init) (cyc ⟨t % k, Nat.mod_lt _ hk_pos⟩) ≤
            ∑ j : Fin k, d_t t j := fun t ↦ by
        have hd_nn : ∀ i : Fin k, 0 ≤ d_t t i := fun _ ↦ dist_nonneg
        rw [EuclideanSpace.dist_eq]
        simp_rw [hdist_coord t]
        refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ ↦ hd_nn i, ?_⟩
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc d_t t j ^ 2 = d_t t j * d_t t j := sq _
          _ ≤ d_t t j * ∑ i : Fin k, d_t t i :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun i _ ↦ hd_nn i) (Finset.mem_univ j)) (hd_nn j)
      have hsum_tend : ∀ s : Finset (Fin k),
          Tendsto (fun t : ℕ ↦ ∑ j ∈ s,
            dist ((gdStep1D L' η')^[t + j.1] w_init')
              (cycle' ⟨(t + j.1) % k, Nat.mod_lt _ hk_pos⟩)) atTop (𝓝 0) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simpa [Finset.sum_insert ha] using
            (htend.comp (tendsto_add_atTop_nat a.1)).add ih
      exact squeeze_zero (fun _ ↦ dist_nonneg) hnorm_le (hsum_tend Finset.univ)
  have hcyc_sharp : ∀ t : Fin k, maxHessianEig hk_pos L (cyc t) = peak := fun t ↦ by
    rw [stack1D_maxHessianEig_eq hℓ hk_pos]
    dsimp only [peak, L']; congr 1
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact Finset.le_sup' (fun i : Fin k ↦ deriv (deriv (classificationLoss1D ℓ x' y')) (cycle' i))
        (Finset.mem_univ ⟨(t.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩)
    · rw [Finset.le_sup'_iff]
      refine ⟨(cyc_perm_equiv k hk_pos t).symm i, Finset.mem_univ _, ?_⟩
      have heq : (cyc_perm_equiv k hk_pos t) ((cyc_perm_equiv k hk_pos t).symm i) = i :=
        (cyc_perm_equiv k hk_pos t).apply_symm_apply i
      have heq_arg : (cyc t).ofLp ((cyc_perm_equiv k hk_pos t).symm i) = cycle' i := by
        simpa [cyc, cyc_perm_equiv] using congrArg cycle' heq
      rw [heq_arg]
  have hcyc_loss : ∀ t : Fin k, L (cyc t) = loss_cyc := fun t ↦ by
    dsimp only [L]; rw [stack1D_loss_eq]; dsimp only [loss_cyc, L']; congr 1
    exact Equiv.sum_comp (cyc_perm_equiv k hk_pos t)
      (fun i ↦ classificationLoss1D ℓ x' y' (cycle' i))
  have hloss_lt : L wstar < loss_cyc := by
    have hL_wstar : L wstar = L' wstar' := by
      dsimp only [L]; rw [stack1D_loss_eq]
      simp [wstar, L', hk_real_pos.ne']
    have hex_ne : ∃ i₁ : Fin k, cycle' i₁ ≠ wstar' := by
      by_contra hnot; push Not at hnot
      have h01 := hinj ((hnot ⟨0, hk_pos⟩).trans (hnot ⟨1, hk⟩).symm)
      exact absurd (congrArg Fin.val h01) (by norm_num)
    obtain ⟨i₁, hi₁⟩ := hex_ne
    have hstrict : L' wstar' < L' (cycle' i₁) :=
      lt_of_le_of_ne (hmin' (mem_univ (cycle' i₁))) fun heq ↦
        hi₁ ((classificationLoss1D_strictConvex hℓ hm hy' hx'_ne0).eq_of_isMinOn
          (fun z hz ↦ show L' (cycle' i₁) ≤ L' z by rw [← heq]; exact hmin' hz)
          hmin' (mem_univ _) (mem_univ _))
    have hsum_lt : ∑ _ : Fin k, L' wstar' < ∑ i : Fin k, L' (cycle' i) :=
      Finset.sum_lt_sum (fun i _ ↦ hmin' (mem_univ _)) ⟨i₁, Finset.mem_univ i₁, hstrict⟩
    have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.2 hk_real_pos)
    simpa [hL_wstar, loss_cyc, hk_real_pos.ne'] using hmul
  have hpeak_gt : 2 / η < peak := by
    obtain ⟨i₀, hi₀⟩ := hpeak
    have h2η : 2 / η = (k : ℝ)⁻¹ * ((2 / γ) * deriv (deriv L') wstar') := by
      dsimp only [η]; rw [hmax_wstar]; field_simp [hγ.1.ne', hk_real_pos.ne', hL''_pos.ne']
    rw [h2η]
    exact mul_lt_mul_of_pos_left (hi₀.trans_le (Finset.le_sup'
      (fun i : Fin k ↦ deriv (deriv L') (cycle' i)) (Finset.mem_univ i₀)))
      (inv_pos.2 hk_real_pos)
  have htend_sharp :
      Tendsto (fun t : ℕ ↦ maxHessianEig hk_pos L (gdIterate L η t w_init)) atTop (𝓝 peak) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hc2 := classificationLoss1D_continuous_deriv2 hℓ x' y'
    have hδ_ex : ∀ i : Fin k, ∃ δ : ℝ, 0 < δ ∧
        ∀ z : ℝ, dist z (cycle' i) < δ →
          |deriv (deriv L') z - deriv (deriv L') (cycle' i)| < (k : ℝ) * ε := fun i ↦ by
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.1 (hc2.continuousAt (x := cycle' i))
        ((k : ℝ) * ε) (mul_pos hk_real_pos hε)
      exact ⟨δ, hδ, fun z hz ↦ by simpa [Real.dist_eq, L'] using hδ_spec hz⟩
    choose δ hδ_pos hδ_spec using hδ_ex
    let δ₀ : ℝ := Finset.univ.inf' hk_ne δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hk_ne).2 fun i _ ↦ hδ_pos i
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hconv.2.2.2 δ₀ hδ₀_pos
    refine ⟨N₀, fun t ht ↦ ?_⟩
    have hdist_t := hN₀ t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdist_t
    let c_t := cyc ⟨t % k, Nat.mod_lt _ hk_pos⟩
    have hcoord_close : ∀ j : Fin k,
        |deriv (deriv L') ((gdIterate L η t w_init).ofLp j) -
          deriv (deriv L') (c_t.ofLp j)| < (k : ℝ) * ε := fun j ↦ by
      have hdj : dist ((gdIterate L η t w_init).ofLp j) (c_t.ofLp j) <
          δ ⟨(t % k + j.1) % k, Nat.mod_lt _ hk_pos⟩ := by
        have h1 : dist ((gdIterate L η t w_init).ofLp j) (c_t.ofLp j) ≤
            dist (gdIterate L η t w_init) c_t := by
          simpa [gdIterate_def, dist_eq_norm, WithLp.ofLp_sub, Pi.sub_apply] using
            PiLp.norm_apply_le (gdIterate L η t w_init - c_t) j
        exact (h1.trans_lt hdist_t).trans_le (Finset.inf'_le δ (Finset.mem_univ _))
      exact hδ_spec ⟨(t % k + j.1) % k, Nat.mod_lt _ hk_pos⟩ _ hdj
    have hpeak_t : maxHessianEig hk_pos L c_t = peak := hcyc_sharp ⟨t % k, Nat.mod_lt _ hk_pos⟩
    rw [Real.dist_eq, ← hpeak_t, stack1D_maxHessianEig_eq hℓ hk_pos,
      stack1D_maxHessianEig_eq hℓ hk_pos, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 hk_real_pos)]
    have hsup_abs : |Finset.univ.sup' hk_ne
          (fun j : Fin k ↦ deriv (deriv L') ((gdIterate L η t w_init).ofLp j)) -
        Finset.univ.sup' hk_ne
          (fun j : Fin k ↦ deriv (deriv L') (c_t.ofLp j))| < (k : ℝ) * ε := by
      refine abs_sub_lt_iff.2 ⟨?_, ?_⟩
      · refine sub_lt_iff_lt_add.2 ((Finset.sup'_lt_iff hk_ne).2 fun j _ ↦ ?_)
        have hj := (abs_lt.1 (hcoord_close j)).2
        have hle := Finset.le_sup' (fun j : Fin k ↦ deriv (deriv L') (c_t.ofLp j))
          (Finset.mem_univ j)
        linarith
      · refine sub_lt_iff_lt_add.2 ((Finset.sup'_lt_iff hk_ne).2 fun j _ ↦ ?_)
        have hj := (abs_lt.1 (hcoord_close j)).1
        have hle := Finset.le_sup' (fun j : Fin k ↦ deriv (deriv L')
          ((gdIterate L η t w_init).ofLp j)) (Finset.mem_univ j)
        linarith
    calc (k : ℝ)⁻¹ * |Finset.univ.sup' hk_ne _ - Finset.univ.sup' hk_ne _| <
          (k : ℝ)⁻¹ * ((k : ℝ) * ε) :=
          mul_lt_mul_of_pos_left hsup_abs (inv_pos.2 hk_real_pos)
      _ = ε := by field_simp [hk_real_pos.ne']
  have htend_loss : Tendsto (fun t : ℕ ↦ L (gdIterate L η t w_init)) atTop (𝓝 loss_cyc) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hc0 := classificationLoss1D_continuous hℓ x' y'
    have hδ_ex : ∀ i : Fin k, ∃ δ : ℝ, 0 < δ ∧
        ∀ z : ℝ, dist z (cycle' i) < δ → |L' z - L' (cycle' i)| < ε := fun i ↦ by
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.1 (hc0.continuousAt (x := cycle' i)) ε hε
      exact ⟨δ, hδ, fun z hz ↦ by simpa only [Real.dist_eq, L'] using hδ_spec hz⟩
    choose δ hδ_pos hδ_spec using hδ_ex
    let δ₀ : ℝ := Finset.univ.inf' hk_ne δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hk_ne).2 fun i _ ↦ hδ_pos i
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hconv.2.2.2 δ₀ hδ₀_pos
    refine ⟨N₀, fun t ht ↦ ?_⟩
    have hdist_t := hN₀ t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdist_t
    let c_t := cyc ⟨t % k, Nat.mod_lt _ hk_pos⟩
    have hcoord_close : ∀ j : Fin k,
        |L' ((gdIterate L η t w_init).ofLp j) - L' (c_t.ofLp j)| < ε := fun j ↦ by
      have hdj : dist ((gdIterate L η t w_init).ofLp j) (c_t.ofLp j) <
          δ ⟨(t % k + j.1) % k, Nat.mod_lt _ hk_pos⟩ := by
        have h1 : dist ((gdIterate L η t w_init).ofLp j) (c_t.ofLp j) ≤
            dist (gdIterate L η t w_init) c_t := by
          simpa [gdIterate_def, dist_eq_norm, WithLp.ofLp_sub, Pi.sub_apply] using
            PiLp.norm_apply_le (gdIterate L η t w_init - c_t) j
        exact (h1.trans_lt hdist_t).trans_le (Finset.inf'_le δ (Finset.mem_univ _))
      exact hδ_spec ⟨(t % k + j.1) % k, Nat.mod_lt _ hk_pos⟩ _ hdj
    have hloss_t : L c_t = loss_cyc := hcyc_loss ⟨t % k, Nat.mod_lt _ hk_pos⟩
    rw [Real.dist_eq, ← hloss_t]; dsimp only [L]
    rw [stack1D_loss_eq, stack1D_loss_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hk_real_pos),
      ← Finset.sum_sub_distrib]
    have hsum_abs : |∑ j : Fin k, (L' ((gdIterate L η t w_init).ofLp j) - L' (c_t.ofLp j))| <
        (k : ℝ) * ε := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      have hsum_lt : ∑ j : Fin k, |L' ((gdIterate L η t w_init).ofLp j) - L' (c_t.ofLp j)| <
          ∑ _ : Fin k, ε :=
        Finset.sum_lt_sum (fun j _ ↦ (hcoord_close j).le)
          ⟨⟨0, hk_pos⟩, Finset.mem_univ _, hcoord_close ⟨0, hk_pos⟩⟩
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum_lt
    calc (k : ℝ)⁻¹ * |∑ j : Fin k, (L' ((gdIterate L η t w_init).ofLp j) - L' (c_t.ofLp j))| <
          (k : ℝ)⁻¹ * ((k : ℝ) * ε) := mul_lt_mul_of_pos_left hsum_abs (inv_pos.2 hk_real_pos)
      _ = ε := by field_simp [hk_real_pos.ne']
  exact ⟨Nat.mul_pos hk_pos hm, stack1D_binaryLabels hy', stack1D_nonSeparable hk_pos hx',
    stack1D_fullRank hx'_ne0, stack1D_isMinOn ℓ x' y' hmin', hη_lt, hconv, hcyc_sharp, hcyc_loss,
    hloss_lt, hpeak_gt, htend_sharp, htend_loss⟩

/-- Explicit unconditional logistic regression witness of Edge-of-Stability violation via a
cyclic-permutation orbit (`sections/higher-dimensions.tex:169–194`,
`sections/appendix/app-discussion.tex:36–58`) at `γ = 39 / 20 ∈ (0, 2)`. -/
theorem exists_logistic_eos_violation :
    ∃ (k N : ℕ) (hk : 0 < k) (X : Fin N → EuclideanSpace ℝ (Fin k)) (Y : Fin N → ℝ)
      (wstar w_init : EuclideanSpace ℝ (Fin k)) (cyc : Fin k → EuclideanSpace ℝ (Fin k))
      (peak loss_cyc : ℝ),
      0 < N ∧ IsBinaryLabels Y ∧ IsNonSeparable X Y ∧ IsFullRankFeatures X ∧
        IsMinOn (classificationLoss logisticLoss X Y) Set.univ wstar ∧
        let L := classificationLoss logisticLoss X Y
        let η := (39 / 20 : ℝ) / maxHessianEig hk L wstar
        η < 2 / maxHessianEig hk L wstar ∧
        ConvergesToCycle (gdStep L η) w_init cyc ∧
        (∀ t : Fin k, maxHessianEig hk L (cyc t) = peak) ∧
        (∀ t : Fin k, L (cyc t) = loss_cyc) ∧
        L wstar < loss_cyc ∧ 2 / η < peak ∧
        Tendsto (fun t : ℕ ↦ maxHessianEig hk L (gdIterate L η t w_init)) atTop (𝓝 peak) ∧
        Tendsto (fun t : ℕ ↦ L (gdIterate L η t w_init)) atTop (𝓝 loss_cyc) := by
  obtain ⟨m, x', y', wstar', w_init', k, cycle', hm, hy', hx', _, hmin', hconv', hpeak⟩ :=
    exists_logistic_1d_eos_cycle
  have hγ : (39 / 20 : ℝ) ∈ Set.Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hN, hY, hnonsep, hfull, hmin, hη, hconv, hsharp, hloss, hloss_lt, hpeak_gt,
    htend_sharp, htend_loss⟩ :=
    cyclic_permutation_eos_violation logisticLoss_assumption hm hy' hx' hmin' hγ hconv' hpeak
  exact ⟨k, k * m, Nat.zero_lt_of_lt hconv'.1, stack1DFeatures x', stack1DLabels y', _, _, _,
    _, _, hN, hY, hnonsep, hfull, hmin, hη, hconv, hsharp, hloss, hloss_lt, hpeak_gt,
    htend_sharp, htend_loss⟩

end Papers.arxiv_2406_05033
