module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationScaling

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Matrix Pairing and Convergence Transfer for Section 3 (`MainEquationTransfer`)

This module establishes the `Fin 2` matrix-product pairing identities for `scaledALeft` and
`scaledARight` and transfers convergence and kernel bounds between the unscaled circle-contour
series of `SpectralMappings` and the rescaled Section 3 equations `(3.5)` and `(3.6)` of
V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `scaledALeft_matrix_pair_sum`, `scaledARight_matrix_pair_sum`: exact divisor-free `Fin 2`
  pairing identities for the products `Ã_{ni,k0} A_{k0,ms} + Ã_{ni,k1} A_{k1,ms}` on `[0, b]` and
  `[b, T]`.
* `mainEq_3_5_of_unscaled`: convergence transfer from the unscaled paired Eq. `(3.5)` series to
  the rescaled Eq. `(3.5)` system on `[0, b]`.
* `mainEq_3_6_of_unscaled`: convergence transfer from the unscaled paired Eq. `(3.6)` resolvent
  series to the rescaled Eq. `(3.6)` resolvent equation on `[0, b]`.
* `hasMainEqKernelBound_scaledA_left`: constructs `HasMainEqKernelBound` from pointwise bounds on
  `xiSeq` and `scaledALeft`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 381–399 and 454–466.
-/

public section

noncomputable section

open Complex Filter Topology

namespace Papers.arxiv_2402_05697

private lemma fin2_cases_transfer {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma matrix_pair_00 {B00 B01 B10 B11 C00 C10 : ℂ}
    {ξn θn ξk θk ξm θm : ℝ} (hθk : 0 < θk)
    (hdeg_k : ξk = 0 → B00 = B01 ∧ B10 = B11 ∧ C00 = C10) :
    ((B00 - B10) * ((ξk : ℂ) * (θk : ℂ)) / ((ξn : ℂ) * (θn : ℂ))) *
        ((C00 - C10) * ((ξm : ℂ) * (θm : ℂ)) / ((ξk : ℂ) * (θk : ℂ))) +
      ((B00 - B10 - B01 + B11) * (θk : ℂ) / ((ξn : ℂ) * (θn : ℂ))) *
        (C10 * ((ξm : ℂ) * (θm : ℂ)) / (θk : ℂ)) =
    ((B00 * C00 - B01 * C10) - (B10 * C00 - B11 * C10)) *
      ((ξm : ℂ) * (θm : ℂ)) / ((ξn : ℂ) * (θn : ℂ)) := by
  have hθkc : (θk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθk.ne'
  by_cases hξk : ξk = 0
  · obtain ⟨hB0, hB1, hC0⟩ := hdeg_k hξk
    rw [hξk, hB0, hB1, hC0]
    simp only [Complex.ofReal_zero, zero_mul, div_zero]
    ring
  · have hξkc : (ξk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξk
    field_simp [hξkc, hθkc]
    ring

private lemma matrix_pair_01 {B00 B01 B10 B11 C00 C01 C10 C11 : ℂ}
    {ξn θn ξk θk ξm θm : ℝ} (hθk : 0 < θk)
    (hdeg_k : ξk = 0 → B00 = B01 ∧ B10 = B11 ∧ C00 = C10 ∧ C01 = C11)
    (hdeg_m : ξm = 0 → C00 = C01 ∧ C10 = C11) :
    ((B00 - B10) * ((ξk : ℂ) * (θk : ℂ)) / ((ξn : ℂ) * (θn : ℂ))) *
        ((C00 - C10 - C01 + C11) * (θm : ℂ) / ((ξk : ℂ) * (θk : ℂ))) +
      ((B00 - B10 - B01 + B11) * (θk : ℂ) / ((ξn : ℂ) * (θn : ℂ))) *
        ((C10 - C11) * (θm : ℂ) / (θk : ℂ)) =
    (((B00 * C00 - B01 * C10) - (B10 * C00 - B11 * C10)) -
      ((B00 * C01 - B01 * C11) - (B10 * C01 - B11 * C11))) *
      (θm : ℂ) / ((ξn : ℂ) * (θn : ℂ)) := by
  have hθkc : (θk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθk.ne'
  by_cases hξk : ξk = 0
  · obtain ⟨hB0, hB1, hC0, hC1⟩ := hdeg_k hξk
    rw [hξk, hB0, hB1, hC0, hC1]
    simp only [Complex.ofReal_zero, zero_mul, div_zero]
    ring
  · have hξkc : (ξk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξk
    by_cases hξm : ξm = 0
    · obtain ⟨hCm0, hCm1⟩ := hdeg_m hξm
      rw [hCm0, hCm1]
      have hzero1 : (C01 - C11 - C01 + C11 : ℂ) = 0 := by ring
      rw [hzero1]
      simp only [sub_self, zero_mul, mul_zero, zero_div, add_zero]
    · field_simp [hξkc, hθkc]
      ring

private lemma matrix_pair_10 {B10 B11 C00 C10 : ℂ}
    {θn ξk θk ξm θm : ℝ} (hθk : 0 < θk)
    (hdeg_k : ξk = 0 → B10 = B11 ∧ C00 = C10) :
    (B10 * ((ξk : ℂ) * (θk : ℂ)) / (θn : ℂ)) *
        ((C00 - C10) * ((ξm : ℂ) * (θm : ℂ)) / ((ξk : ℂ) * (θk : ℂ))) +
      ((B10 - B11) * (θk : ℂ) / (θn : ℂ)) *
        (C10 * ((ξm : ℂ) * (θm : ℂ)) / (θk : ℂ)) =
    (B10 * C00 - B11 * C10) * ((ξm : ℂ) * (θm : ℂ)) / (θn : ℂ) := by
  have hθkc : (θk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθk.ne'
  by_cases hξk : ξk = 0
  · obtain ⟨hB1, hC0⟩ := hdeg_k hξk
    rw [hξk, hB1, hC0]
    simp only [Complex.ofReal_zero, zero_mul, div_zero]
    ring
  · have hξkc : (ξk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξk
    field_simp [hξkc, hθkc]
    ring

private lemma matrix_pair_11 {B10 B11 C00 C01 C10 C11 : ℂ}
    {θn ξk θk ξm θm : ℝ} (hθk : 0 < θk)
    (hdeg_k : ξk = 0 → B10 = B11 ∧ C00 = C10 ∧ C01 = C11)
    (hdeg_m : ξm = 0 → C00 = C01 ∧ C10 = C11) :
    (B10 * ((ξk : ℂ) * (θk : ℂ)) / (θn : ℂ)) *
        ((C00 - C10 - C01 + C11) * (θm : ℂ) / ((ξk : ℂ) * (θk : ℂ))) +
      ((B10 - B11) * (θk : ℂ) / (θn : ℂ)) *
        ((C10 - C11) * (θm : ℂ) / (θk : ℂ)) =
    ((B10 * C00 - B11 * C10) - (B10 * C01 - B11 * C11)) * (θm : ℂ) / (θn : ℂ) := by
  have hθkc : (θk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθk.ne'
  by_cases hξk : ξk = 0
  · obtain ⟨hB1, hC0, hC1⟩ := hdeg_k hξk
    rw [hξk, hB1, hC0, hC1]
    simp only [Complex.ofReal_zero, zero_mul, div_zero]
    ring
  · have hξkc : (ξk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξk
    by_cases hξm : ξm = 0
    · obtain ⟨hCm0, hCm1⟩ := hdeg_m hξm
      rw [hCm0, hCm1]
      have hzero1 : (C01 - C11 - C01 + C11 : ℂ) = 0 := by ring
      rw [hzero1]
      simp only [sub_self, zero_mul, mul_zero, zero_div, add_zero]
    · field_simp [hξkc, hθkc]
      ring

/-- Exact `Fin 2` matrix-product pairing identity for
`Ã_{ni,k0} A_{k0,ms} + Ã_{ni,k1} A_{k1,ms}` on `[0, b]`, valid for all `n, k, m : ℕ` without
any `ξ ≠ 0` hypothesis. -/
theorem scaledALeft_matrix_pair_sum (Ltilde L : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (htheta : ∀ k, 0 < theta k)
    (n : ℕ) (i : Fin 2) (k m : ℕ) (s : Fin 2) (x : ℝ) :
    let lam := fun j ↦ rho j ^ 2
    let lamt := fun j ↦ rhot j ^ 2
    let xi := xiSeq rho rhot Mseq Mtseq theta
    let Bt := kernelBLeft Ltilde lam lamt Mseq Mtseq
    let B := kernelBLeft L lam lamt Mseq Mtseq
    scaledALeft Ltilde lam lamt Mseq Mtseq xi theta (n, i) (k, 0) x *
        scaledALeft L lam lamt Mseq Mtseq xi theta (k, 0) (m, s) x +
      scaledALeft Ltilde lam lamt Mseq Mtseq xi theta (n, i) (k, 1) x *
        scaledALeft L lam lamt Mseq Mtseq xi theta (k, 1) (m, s) x =
      if i = 0 then
        if s = 0 then
          ((Bt n 0 k 0 x * B k 0 m 0 x - Bt n 0 k 1 x * B k 1 m 0 x) -
            (Bt n 1 k 0 x * B k 0 m 0 x - Bt n 1 k 1 x * B k 1 m 0 x)) *
            ((xi m : ℂ) * (theta m : ℂ)) / ((xi n : ℂ) * (theta n : ℂ))
        else
          (((Bt n 0 k 0 x * B k 0 m 0 x - Bt n 0 k 1 x * B k 1 m 0 x) -
            (Bt n 1 k 0 x * B k 0 m 0 x - Bt n 1 k 1 x * B k 1 m 0 x)) -
            ((Bt n 0 k 0 x * B k 0 m 1 x - Bt n 0 k 1 x * B k 1 m 1 x) -
            (Bt n 1 k 0 x * B k 0 m 1 x - Bt n 1 k 1 x * B k 1 m 1 x))) *
            (theta m : ℂ) / ((xi n : ℂ) * (theta n : ℂ))
      else
        if s = 0 then
          (Bt n 1 k 0 x * B k 0 m 0 x - Bt n 1 k 1 x * B k 1 m 0 x) *
            ((xi m : ℂ) * (theta m : ℂ)) / (theta n : ℂ)
        else
          ((Bt n 1 k 0 x * B k 0 m 0 x - Bt n 1 k 1 x * B k 1 m 0 x) -
            (Bt n 1 k 0 x * B k 0 m 1 x - Bt n 1 k 1 x * B k 1 m 1 x)) *
            (theta m : ℂ) / (theta n : ℂ) := by
  intro lam lamt xi Bt B
  have hdeg_k : xi k = 0 → Bt n 0 k 0 x = Bt n 0 k 1 x ∧ Bt n 1 k 0 x = Bt n 1 k 1 x ∧
      B k 0 m 0 x = B k 1 m 0 x ∧ B k 0 m 1 x = B k 1 m 1 x := by
    intro hξ
    obtain ⟨hrho, hM⟩ := eq_of_xiSeq_eq_zero (htheta k) hξ
    have hlam : lam k = lamt k := by dsimp only [lam, lamt]; rw [hrho]
    exact ⟨by simp [Bt, kernelBLeft_apply, hlam, hM], by simp [Bt, kernelBLeft_apply, hlam, hM],
      by simp [B, kernelBLeft_apply, hlam], by simp [B, kernelBLeft_apply, hlam]⟩
  have hdeg_m : xi m = 0 → B k 0 m 0 x = B k 0 m 1 x ∧ B k 1 m 0 x = B k 1 m 1 x := by
    intro hξ
    obtain ⟨hrho, hM⟩ := eq_of_xiSeq_eq_zero (htheta m) hξ
    have hlam : lam m = lamt m := by dsimp only [lam, lamt]; rw [hrho]
    exact ⟨by simp [B, kernelBLeft_apply, hlam, hM], by simp [B, kernelBLeft_apply, hlam, hM]⟩
  induction i using fin2_cases_transfer <;> induction s using fin2_cases_transfer
  · exact matrix_pair_00 (htheta k) fun hξ ↦ ⟨(hdeg_k hξ).1, (hdeg_k hξ).2.1, (hdeg_k hξ).2.2.1⟩
  · exact matrix_pair_01 (htheta k) hdeg_k hdeg_m
  · exact matrix_pair_10 (htheta k) fun hξ ↦ ⟨(hdeg_k hξ).2.1, (hdeg_k hξ).2.2.1⟩
  · exact matrix_pair_11 (htheta k)
      (fun hξ ↦ ⟨(hdeg_k hξ).2.1, (hdeg_k hξ).2.2.1, (hdeg_k hξ).2.2.2⟩) hdeg_m

/-- Exact `Fin 2` matrix-product pairing identity on `[b, T]`. -/
theorem scaledARight_matrix_pair_sum (Ltilde L : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (htheta : ∀ k, 0 < theta k)
    (n : ℕ) (i : Fin 2) (k m : ℕ) (s : Fin 2) (x : ℝ) :
    let lam := fun j ↦ rho j ^ 2
    let lamt := fun j ↦ rhot j ^ 2
    let xi := xiSeq rho rhot Mseq Mtseq theta
    let Bt := kernelBRight Ltilde lam lamt Mseq Mtseq
    let B := kernelBRight L lam lamt Mseq Mtseq
    scaledARight Ltilde lam lamt Mseq Mtseq xi theta (n, i) (k, 0) x *
        scaledARight L lam lamt Mseq Mtseq xi theta (k, 0) (m, s) x +
      scaledARight Ltilde lam lamt Mseq Mtseq xi theta (n, i) (k, 1) x *
        scaledARight L lam lamt Mseq Mtseq xi theta (k, 1) (m, s) x =
      if i = 0 then
        if s = 0 then
          ((Bt n 0 k 0 x * B k 0 m 0 x - Bt n 0 k 1 x * B k 1 m 0 x) -
            (Bt n 1 k 0 x * B k 0 m 0 x - Bt n 1 k 1 x * B k 1 m 0 x)) *
            ((xi m : ℂ) * (theta m : ℂ)) / ((xi n : ℂ) * (theta n : ℂ))
        else
          (((Bt n 0 k 0 x * B k 0 m 0 x - Bt n 0 k 1 x * B k 1 m 0 x) -
            (Bt n 1 k 0 x * B k 0 m 0 x - Bt n 1 k 1 x * B k 1 m 0 x)) -
            ((Bt n 0 k 0 x * B k 0 m 1 x - Bt n 0 k 1 x * B k 1 m 1 x) -
            (Bt n 1 k 0 x * B k 0 m 1 x - Bt n 1 k 1 x * B k 1 m 1 x))) *
            (theta m : ℂ) / ((xi n : ℂ) * (theta n : ℂ))
      else
        if s = 0 then
          (Bt n 1 k 0 x * B k 0 m 0 x - Bt n 1 k 1 x * B k 1 m 0 x) *
            ((xi m : ℂ) * (theta m : ℂ)) / (theta n : ℂ)
        else
          ((Bt n 1 k 0 x * B k 0 m 0 x - Bt n 1 k 1 x * B k 1 m 0 x) -
            (Bt n 1 k 0 x * B k 0 m 1 x - Bt n 1 k 1 x * B k 1 m 1 x)) *
            (theta m : ℂ) / (theta n : ℂ) := by
  intro lam lamt xi Bt B
  have hdeg_k : xi k = 0 → Bt n 0 k 0 x = Bt n 0 k 1 x ∧ Bt n 1 k 0 x = Bt n 1 k 1 x ∧
      B k 0 m 0 x = B k 1 m 0 x ∧ B k 0 m 1 x = B k 1 m 1 x := by
    intro hξ
    obtain ⟨hrho, hM⟩ := eq_of_xiSeq_eq_zero (htheta k) hξ
    have hlam : lam k = lamt k := by dsimp only [lam, lamt]; rw [hrho]
    exact ⟨by simp [Bt, kernelBRight_apply, hlam, hM], by simp [Bt, kernelBRight_apply, hlam, hM],
      by simp [B, kernelBRight_apply, hlam], by simp [B, kernelBRight_apply, hlam]⟩
  have hdeg_m : xi m = 0 → B k 0 m 0 x = B k 0 m 1 x ∧ B k 1 m 0 x = B k 1 m 1 x := by
    intro hξ
    obtain ⟨hrho, hM⟩ := eq_of_xiSeq_eq_zero (htheta m) hξ
    have hlam : lam m = lamt m := by dsimp only [lam, lamt]; rw [hrho]
    exact ⟨by simp [B, kernelBRight_apply, hlam, hM], by simp [B, kernelBRight_apply, hlam, hM]⟩
  induction i using fin2_cases_transfer <;> induction s using fin2_cases_transfer
  · exact matrix_pair_00 (htheta k) fun hξ ↦ ⟨(hdeg_k hξ).1, (hdeg_k hξ).2.1, (hdeg_k hξ).2.2.1⟩
  · exact matrix_pair_01 (htheta k) hdeg_k hdeg_m
  · exact matrix_pair_10 (htheta k) fun hξ ↦ ⟨(hdeg_k hξ).2.1, (hdeg_k hξ).2.2.1⟩
  · exact matrix_pair_11 (htheta k)
      (fun hξ ↦ ⟨(hdeg_k hξ).2.1, (hdeg_k hξ).2.2.1, (hdeg_k hξ).2.2.2⟩) hdeg_m

private lemma tsum_pair_eq_tsum_add {f : SpectralMapIdx → ℂ} (hf : Summable f) :
    (∑' v : SpectralMapIdx, f v) = ∑' k : ℕ, (f (k, 0) + f (k, 1)) := by
  rw [Summable.tsum_prod' hf fun _ ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun k ↦ ?_
  simp [tsum_fintype, Fin.sum_univ_two]

/-- **Eq. `(3.5)` transfer theorem on `[0, b]`**: if the unscaled paired series
`φ̃_{ni}(x) = φ_{ni}(x) + ∑' k, (B̃_{ni,k0}(x) φ_{k0}(x) - B̃_{ni,k1}(x) φ_{k1}(x))` holds
for `i = 0, 1`, and the rescaled series `∑_{k,j} Ã_{ni,kj}(x) f_{kj}(x)` converges absolutely,
then the rescaled main equation `(3.5)` holds for every `(n, i) ∈ V`. -/
theorem mainEq_3_5_of_unscaled (Ltilde L : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (htheta : ∀ k, 0 < theta k)
    (x : ℝ)
    (hunscaled : ∀ n : ℕ, ∀ i : Fin 2,
      phiPairLeft Ltilde (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) n i x =
        phiPairLeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) n i x +
        ∑' k : ℕ,
          (kernelBLeft Ltilde (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) Mseq Mtseq n i k 0 x *
              phiPairLeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) k 0 x -
            kernelBLeft Ltilde (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) Mseq Mtseq n i k 1 x *
              phiPairLeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) k 1 x))
    (hsummable_unscaled : ∀ n : ℕ, ∀ i : Fin 2,
      Summable (fun k : ℕ ↦
        kernelBLeft Ltilde (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) Mseq Mtseq n i k 0 x *
            phiPairLeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) k 0 x -
          kernelBLeft Ltilde (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) Mseq Mtseq n i k 1 x *
            phiPairLeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) k 1 x))
    (hsummable_scaled : ∀ u : SpectralMapIdx,
      Summable (fun v : SpectralMapIdx ↦
        scaledALeft Ltilde (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta u v x *
          scaledFLeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2)
            (xiSeq rho rhot Mseq Mtseq theta) theta v x)) :
    ∀ u : SpectralMapIdx,
      scaledFLeft Ltilde (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2)
          (xiSeq rho rhot Mseq Mtseq theta) theta u x =
        scaledFLeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2)
          (xiSeq rho rhot Mseq Mtseq theta) theta u x +
        ∑' v : SpectralMapIdx,
          scaledALeft Ltilde (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) Mseq Mtseq
              (xiSeq rho rhot Mseq Mtseq theta) theta u v x *
            scaledFLeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2)
              (xiSeq rho rhot Mseq Mtseq theta) theta v x := by
  rintro ⟨n, i⟩
  have hu0 := hunscaled n 0
  have hu1 := hunscaled n 1
  induction i using fin2_cases_transfer with
  | h0 =>
    rw [tsum_pair_eq_tsum_add (hsummable_scaled (n, 0))]
    have hpair : (fun k : ℕ ↦
        scaledALeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 0) (k, 0) x *
          scaledFLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2)
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 0) x +
        scaledALeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 0) (k, 1) x *
          scaledFLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2)
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 1) x) =
        fun k : ℕ ↦
          ((kernelBLeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq n 0 k 0 x *
              phiPairLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) k 0 x -
            kernelBLeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq n 0 k 1 x *
              phiPairLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) k 1 x) -
            (kernelBLeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq n 1 k 0 x *
              phiPairLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) k 0 x -
            kernelBLeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq n 1 k 1 x *
              phiPairLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) k 1 x)) *
            ((xiSeq rho rhot Mseq Mtseq theta n : ℂ) * (theta n : ℂ))⁻¹ := by
      ext k
      have hk := scaledALeft_pair_sum Ltilde L rho rhot Mseq Mtseq theta htheta n 0 k x
      simpa only [↓reduceIte, div_eq_mul_inv] using hk
    rw [hpair, tsum_mul_right, (hsummable_unscaled n 0).tsum_sub (hsummable_unscaled n 1)]
    simp only [scaledFLeft_zero]
    rw [hu0, hu1]
    ring
  | h1 =>
    rw [tsum_pair_eq_tsum_add (hsummable_scaled (n, 1))]
    have hpair : (fun k : ℕ ↦
        scaledALeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 1) (k, 0) x *
          scaledFLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2)
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 0) x +
        scaledALeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 1) (k, 1) x *
          scaledFLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2)
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 1) x) =
        fun k : ℕ ↦
          (kernelBLeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq n 1 k 0 x *
              phiPairLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) k 0 x -
            kernelBLeft Ltilde (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) Mseq Mtseq n 1 k 1 x *
              phiPairLeft L (fun m ↦ rho m ^ 2) (fun m ↦ rhot m ^ 2) k 1 x) *
            (theta n : ℂ)⁻¹ := by
      ext k
      have hk := scaledALeft_pair_sum Ltilde L rho rhot Mseq Mtseq theta htheta n 1 k x
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      simp only [h10, ↓reduceIte, div_eq_mul_inv] at hk
      exact hk
    rw [hpair, tsum_mul_right]
    simp only [scaledFLeft_one]
    rw [hu1]
    ring

/-- **Eq. `(3.6)` transfer theorem on `[0, b]`**: derives the rescaled resolvent kernel identity
`A_{u,w}(x) - Ã_{u,w}(x) + ∑' v, Ã_{u,v}(x) A_{v,w}(x) = 0` from the unscaled paired series
identity (`main.tex` line 464). -/
theorem mainEq_3_6_of_unscaled (Ltilde L : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (htheta : ∀ k, 0 < theta k)
    (x : ℝ)
    (hunscaled : ∀ n : ℕ, ∀ i : Fin 2, ∀ m : ℕ, ∀ s : Fin 2,
      kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i m s x -
        kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i m s x +
        ∑' k : ℕ,
          (kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m s x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m s x) = 0)
    (hsummable_unscaled : ∀ n : ℕ, ∀ i : Fin 2, ∀ m : ℕ, ∀ s : Fin 2,
      Summable (fun k : ℕ ↦
        kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i k 0 x *
            kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m s x -
          kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i k 1 x *
            kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m s x))
    (hsummable_scaled : ∀ u w : SpectralMapIdx,
      Summable (fun v : SpectralMapIdx ↦
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta u v x *
          scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta v w x)) :
    ∀ u w : SpectralMapIdx,
      scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
          (xiSeq rho rhot Mseq Mtseq theta) theta u w x -
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
          (xiSeq rho rhot Mseq Mtseq theta) theta u w x +
        ∑' v : SpectralMapIdx,
          scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
              (xiSeq rho rhot Mseq Mtseq theta) theta u v x *
            scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
              (xiSeq rho rhot Mseq Mtseq theta) theta v w x = 0 := by
  rintro ⟨n, i⟩ ⟨m, s⟩
  have hrel : ∀ i' s' : Fin 2,
      (∑' k : ℕ,
        (kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i' k 0 x *
            kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m s' x -
          kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i' k 1 x *
            kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m s' x)) =
        kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i' m s' x -
          kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n i' m s' x :=
    fun i' s' ↦ by
      have h0 := hunscaled n i' m s'
      linear_combination h0
  have h00 := hsummable_unscaled n 0 m 0
  have h10 := hsummable_unscaled n 1 m 0
  have h01 := hsummable_unscaled n 0 m 1
  have h11 := hsummable_unscaled n 1 m 1
  have h10ne : ¬ ((1 : Fin 2) = 0) := by decide
  induction i using fin2_cases_transfer <;> induction s using fin2_cases_transfer
  · rw [tsum_pair_eq_tsum_add (hsummable_scaled (n, 0) (m, 0))]
    have hp : (fun k : ℕ ↦
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 0) (k, 0) x *
          scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 0) (m, 0) x +
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 0) (k, 1) x *
          scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 1) (m, 0) x) =
        fun k : ℕ ↦
          ((kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 0 k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m 0 x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 0 k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m 0 x) -
            (kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m 0 x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m 0 x)) *
            ((xiSeq rho rhot Mseq Mtseq theta m : ℂ) * ((theta m : ℂ) *
              ((xiSeq rho rhot Mseq Mtseq theta n : ℂ) * (theta n : ℂ))⁻¹)) := by
      ext k
      have hk := scaledALeft_matrix_pair_sum Ltilde L rho rhot Mseq Mtseq theta htheta n 0 k m 0 x
      simp only [↓reduceIte, div_eq_mul_inv, mul_assoc] at hk
      exact hk
    rw [hp, tsum_mul_right, h00.tsum_sub h10, hrel 0 0, hrel 1 0]
    simp only [scaledALeft_zero_zero, div_eq_mul_inv]
    ring
  · rw [tsum_pair_eq_tsum_add (hsummable_scaled (n, 0) (m, 1))]
    have hp : (fun k : ℕ ↦
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 0) (k, 0) x *
          scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 0) (m, 1) x +
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 0) (k, 1) x *
          scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 1) (m, 1) x) =
        fun k : ℕ ↦
          (((kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 0 k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m 0 x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 0 k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m 0 x) -
            (kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m 0 x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m 0 x)) -
            ((kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 0 k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m 1 x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 0 k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m 1 x) -
            (kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m 1 x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m 1 x))) *
            ((theta m : ℂ) * ((xiSeq rho rhot Mseq Mtseq theta n : ℂ) * (theta n : ℂ))⁻¹) := by
      ext k
      have hk := scaledALeft_matrix_pair_sum Ltilde L rho rhot Mseq Mtseq theta htheta n 0 k m 1 x
      simp only [h10ne, ↓reduceIte, div_eq_mul_inv, mul_assoc] at hk
      exact hk
    rw [hp, tsum_mul_right, (h00.sub h10).tsum_sub (h01.sub h11),
      h00.tsum_sub h10, h01.tsum_sub h11, hrel 0 0, hrel 1 0, hrel 0 1, hrel 1 1]
    simp only [scaledALeft_zero_one, div_eq_mul_inv]
    ring
  · rw [tsum_pair_eq_tsum_add (hsummable_scaled (n, 1) (m, 0))]
    have hp : (fun k : ℕ ↦
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 1) (k, 0) x *
          scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 0) (m, 0) x +
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 1) (k, 1) x *
          scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 1) (m, 0) x) =
        fun k : ℕ ↦
          (kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m 0 x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m 0 x) *
            ((xiSeq rho rhot Mseq Mtseq theta m : ℂ) * ((theta m : ℂ) * (theta n : ℂ)⁻¹)) := by
      ext k
      have hk := scaledALeft_matrix_pair_sum Ltilde L rho rhot Mseq Mtseq theta htheta n 1 k m 0 x
      simp only [h10ne, ↓reduceIte, div_eq_mul_inv, mul_assoc] at hk
      exact hk
    rw [hp, tsum_mul_right, hrel 1 0]
    simp only [scaledALeft_one_zero, div_eq_mul_inv]
    ring
  · rw [tsum_pair_eq_tsum_add (hsummable_scaled (n, 1) (m, 1))]
    have hp : (fun k : ℕ ↦
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 1) (k, 0) x *
          scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 0) (m, 1) x +
        scaledALeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (n, 1) (k, 1) x *
          scaledALeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq
            (xiSeq rho rhot Mseq Mtseq theta) theta (k, 1) (m, 1) x) =
        fun k : ℕ ↦
          ((kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m 0 x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m 0 x) -
            (kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 0 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 0 m 1 x -
            kernelBLeft Ltilde (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq n 1 k 1 x *
              kernelBLeft L (fun j ↦ rho j ^ 2) (fun j ↦ rhot j ^ 2) Mseq Mtseq k 1 m 1 x)) *
            ((theta m : ℂ) * (theta n : ℂ)⁻¹) := by
      ext k
      have hk := scaledALeft_matrix_pair_sum Ltilde L rho rhot Mseq Mtseq theta htheta n 1 k m 1 x
      simp only [h10ne, ↓reduceIte, div_eq_mul_inv, mul_assoc] at hk
      exact hk
    rw [hp, tsum_mul_right, h10.tsum_sub h11, hrel 1 0, hrel 1 1]
    simp only [scaledALeft_one_one, div_eq_mul_inv]
    ring

/-- Transfer of `HasMainEqKernelBound` from pointwise entrywise bounds on `scaledALeft`. -/
theorem hasMainEqKernelBound_scaledA_left (L : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (x : ℝ)
    (hxi : ∃ C₀ ≥ 0, ∀ k, xiSeq rho rhot Mseq Mtseq theta k ≤ C₀ / ((k : ℝ) + 1))
    (hA : ∃ C₁ ≥ 0, ∀ u v,
      ‖scaledALeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) Mseq Mtseq
        (xiSeq rho rhot Mseq Mtseq theta) theta u v x‖ ≤
        C₁ * xiSeq rho rhot Mseq Mtseq theta v.1 / (|(u.1 : ℝ) - (v.1 : ℝ)| + 1)) :
    HasMainEqKernelBound (xiSeq rho rhot Mseq Mtseq theta)
      (fun u v ↦ scaledALeft L (fun k ↦ rho k ^ 2) (fun k ↦ rhot k ^ 2) Mseq Mtseq
        (xiSeq rho rhot Mseq Mtseq theta) theta u v x) :=
  ⟨xiSeq_nonneg rho rhot Mseq Mtseq theta, hxi, hA⟩

end Papers.arxiv_2402_05697
