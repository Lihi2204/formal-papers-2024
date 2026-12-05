module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.SingularBasis

import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Projected Approximate Singular Functions and Gramian Comparison

This module defines the spectrally projected approximate singular functions
$P \tilde{v}_{jm} \in \mathrm{span}\{v_{\psi_-(j)}, \dots, v_{\psi_+(j)}\}$ for any right-singular
eigenfamily $(v_i)_{i \in \mathbb{N}}$ of $K$ on $L^2([0, 1])$, proves the Bessel-multiplicity
bounds (`\eqref{t4:upbound}` and `coarse.tex` L1120), bounds the Gramian perturbation via
Gershgorin's circle theorem, and establishes the finite-rank projection comparison estimate
(`coarse.tex` L1117) used in the proof of Theorem `\ref{t4}` of Griebel and Jahn (2025),
`arXiv:2401.16250`.

## Main declarations

- `projApproxSingFun`, `projApproxSingFun_def`, `projApproxSingFun_eq_sum`,
  `norm_projApproxSingFun_sq_le_two`
- `sum_inner_projApproxSingFun_sq_le`, `sum_Icc_inner_projApproxSingFun_sq_le`
- `gramian_gershgorin_bound`, `norm_sum_projApproxSingFun_sub_sum_basis_le`

## Source correspondence

- `\eqref{t4:upbound}`: `sum_inner_projApproxSingFun_sq_le`
- `coarse.tex` L1117–1120 (proof of `\label{t4}`):
  `sum_Icc_inner_projApproxSingFun_sq_le`, `gramian_gershgorin_bound`,
  `norm_sum_projApproxSingFun_sub_sum_basis_le`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace Matrix NNReal

/-- Orthogonal projection $P \tilde{v}_{jm}$ of $\tilde{v}_{jm}$ onto the $\sigma_j^2$-eigengroup
spanned by $\{v_i : \psi_-(j) \le i \le \psi_+(j)\}$. -/
def projApproxSingFun (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (v : ℕ → Lp ℝ 2 unitIccMeasure) (m j : ℕ) : Lp ℝ 2 unitIccMeasure :=
  let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
  spanProj v (Set.Icc (specGroupMin σ j) (specGroupMax σ j)) (approxSingFun κ hκ m j)

theorem projApproxSingFun_def (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (v : ℕ → Lp ℝ 2 unitIccMeasure) (m j : ℕ) :
    projApproxSingFun κ hκ v m j =
      let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
      spanProj v (Set.Icc (specGroupMin σ j) (specGroupMax σ j))
        (approxSingFun κ hκ m j) := by rfl

theorem projApproxSingFun_eq_sum (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : Orthonormal ℝ v) (m j : ℕ) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    projApproxSingFun κ hκ v m j =
      ∑ i ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j),
        ⟪v i, approxSingFun κ hκ m j⟫_ℝ • v i := by
  rw [projApproxSingFun_def]
  exact spanProj_Icc_eq_sum hv _ _ _

theorem norm_projApproxSingFun_sq_le_two (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (v : ℕ → Lp ℝ 2 unitIccMeasure) {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m j) :
    ‖projApproxSingFun κ hκ v m j‖ ^ 2 ≤ 2 := by
  rw [projApproxSingFun_def]; dsimp only
  rw [spanProj_eq_starProjection]
  let I := Set.Icc (specGroupMin (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) j)
    (specGroupMax (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) j)
  have hle : ‖(spanSubspace v I).starProjection (approxSingFun κ hκ m j)‖ ≤
      ‖approxSingFun κ hκ m j‖ :=
    Submodule.norm_starProjection_apply_le _ _
  calc ‖(spanSubspace v I).starProjection (approxSingFun κ hκ m j)‖ ^ 2
      ≤ ‖approxSingFun κ hκ m j‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ 2 := norm_sq_approxSingFun_le_two κ hκ hm hcut

private lemma inner_projApproxSingFun_eq_sum (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : Orthonormal ℝ v)
    (m j : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ =
      ∑ i ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j),
        ⟪f, v i⟫_ℝ * ⟪v i, approxSingFun κ hκ m j⟫_ℝ := by
  rw [projApproxSingFun_eq_sum κ hκ hv m j, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]

private lemma sum_inner_sq_eq_norm_sq_projApproxSingFun (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : Orthonormal ℝ v)
    (m j : ℕ) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ∑ i ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j),
        ⟪v i, approxSingFun κ hκ m j⟫_ℝ ^ 2 =
      ‖projApproxSingFun κ hκ v m j‖ ^ 2 := by
  intro σ
  rw [projApproxSingFun_eq_sum κ hκ hv m j, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, hv.1 i, one_pow, mul_one, sq]
  · intro l _ hli; rw [inner_smul_right, hv.inner_eq_zero hli.symm, mul_zero]
  · intro hnot; exact absurd hi hnot

private lemma sum_inner_projApproxSingFun_sq_le_finset (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : Orthonormal ℝ v)
    {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j ≤ k)
    (f : Lp ℝ 2 unitIccMeasure) (t : Finset ℕ)
    (ht : ∀ j ∈ s, ∀ j' ∈ Finset.Icc
      (specGroupMin (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) j)
      (specGroupMax (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) j), j' ∈ t) :
    ∑ j ∈ s, ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ ^ 2 ≤
      2 * (specMaxMult (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) k : ℝ) *
        ∑ j' ∈ t, ⟪f, v j'⟫_ℝ ^ 2 := by
  let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hstep1 : ∑ j ∈ s, ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ ^ 2 ≤
      2 * ∑ j ∈ s, ∑ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j),
        ⟪f, v j'⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [inner_projApproxSingFun_eq_sum κ hκ hv]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.Icc (specGroupMin σ j) (specGroupMax σ j))
      (fun j' ↦ ⟪f, v j'⟫_ℝ) (fun j' ↦ ⟪v j', approxSingFun κ hκ m j⟫_ℝ)
    rw [sum_inner_sq_eq_norm_sq_projApproxSingFun κ hκ hv] at hcs
    have hnorm2 := norm_projApproxSingFun_sq_le_two κ hκ v hm
      (belowSpectralCutoff_mono (hs j hj) hcut)
    calc (∑ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j),
            ⟪f, v j'⟫_ℝ * ⟪v j', approxSingFun κ hκ m j⟫_ℝ) ^ 2
        ≤ (∑ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j), ⟪f, v j'⟫_ℝ ^ 2) *
            ‖projApproxSingFun κ hκ v m j‖ ^ 2 := hcs
      _ ≤ (∑ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j), ⟪f, v j'⟫_ℝ ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hnorm2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = 2 * ∑ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j), ⟪f, v j'⟫_ℝ ^ 2 :=
          mul_comm _ _
  have hstep2 : ∑ j ∈ s, ∑ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j),
      ⟪f, v j'⟫_ℝ ^ 2 ≤ (specMaxMult σ k : ℝ) * ∑ j' ∈ t, ⟪f, v j'⟫_ℝ ^ 2 := by
    have heq_ite : ∑ j ∈ s, ∑ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j),
        ⟪f, v j'⟫_ℝ ^ 2 =
        ∑ j' ∈ t, (s.filter fun j ↦ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j)).card *
          ⟪f, v j'⟫_ℝ ^ 2 := by
      have hrewrite : ∀ j ∈ s, ∑ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j),
          ⟪f, v j'⟫_ℝ ^ 2 = ∑ j' ∈ t, if j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j)
            then ⟪f, v j'⟫_ℝ ^ 2 else 0 := fun j hj ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j'; simp only [Finset.mem_filter]; exact ⟨
          fun h ↦ ⟨ht j hj j' h, h⟩, fun h ↦ h.2⟩) fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [heq_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun j' _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hne :
        (s.filter fun j ↦ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j)).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      rw [Finset.mem_filter, Finset.mem_Icc] at hj₀
      have hj₀_pos : 0 < σ j₀ := (hcut.apply j₀ (hs j₀ hj₀.1)).1
      have hσ_eq : σ j' = σ j₀ := (specGroup_eq_iff hanti hlim hj₀_pos).mpr hj₀.2
      have hsub : (s.filter fun j ↦ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j)) ⊆
          Finset.Icc (specGroupMin σ j₀) (specGroupMax σ j₀) := fun j hj ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hj_pos : 0 < σ j := (hcut.apply j (hs j hj.1)).1
        have hσjj₀ : σ j = σ j₀ := ((specGroup_eq_iff hanti hlim hj_pos).mpr hj.2).symm.trans hσ_eq
        exact Finset.mem_Icc.mpr ((specGroup_eq_iff hanti hlim hj₀_pos).mp hσjj₀)
      have hcard_le : (s.filter fun j ↦
          j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j)).card ≤
          specMaxMult σ k := by
        calc _ ≤ (Finset.Icc (specGroupMin σ j₀) (specGroupMax σ j₀)).card :=
              Finset.card_le_card hsub
          _ = specGroupMax σ j₀ + 1 - specGroupMin σ j₀ := Nat.card_Icc _ _
          _ = 1 + (specGroupMax σ j₀ - specGroupMin σ j₀) := by
              have := (specGroupMin_le σ j₀).trans (le_specGroupMax hlim hj₀_pos); omega
          _ ≤ specMaxMult σ k := by
              rw [specMaxMult_def]
              exact Nat.add_le_add_left
                (Finset.le_sup (f := fun l ↦ specGroupMax σ l - specGroupMin σ l)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le (hs j₀ hj₀.1)))) 1
      exact_mod_cast hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
  calc ∑ j ∈ s, ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ ^ 2
      ≤ 2 * ∑ j ∈ s, ∑ j' ∈ Finset.Icc (specGroupMin σ j) (specGroupMax σ j),
          ⟪f, v j'⟫_ℝ ^ 2 := hstep1
    _ ≤ 2 * ((specMaxMult σ k : ℝ) * ∑ j' ∈ t, ⟪f, v j'⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 zero_le_two
    _ = 2 * (specMaxMult σ k : ℝ) * ∑ j' ∈ t, ⟪f, v j'⟫_ℝ ^ 2 := by ring

/-- Bessel-multiplicity bound (`\eqref{t4:upbound}`):
$\sum_{j=0}^k \langle f, P\tilde{v}_{jm} \rangle^2 \le 2 M_k \|f\|^2$. -/
theorem sum_inner_projApproxSingFun_sq_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : Orthonormal ℝ v)
    {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ∑ j ∈ Finset.range (k + 1), ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ ^ 2 ≤
      2 * (specMaxMult σ k : ℝ) * ‖f‖ ^ 2 := by
  intro σ
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  let k' := specGroupMax σ k
  have hk_pos : 0 < σ k := (hcut.apply k le_rfl).1
  have hle := sum_inner_projApproxSingFun_sq_le_finset κ hκ hv hm hcut (Finset.range (k + 1))
    (fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) f (Finset.range (k' + 1))
    (fun j hj j' hj' ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmax : specGroupMax σ j ≤ k' := specGroupMax_le_of_le_specGroupMax hanti hlim hk_pos
        (hjk.trans (le_specGroupMax hlim hk_pos))
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hj').2.trans hmax)))
  have hbessel : ∑ j' ∈ Finset.range (k' + 1), ⟪f, v j'⟫_ℝ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hparse := hv.sum_inner_products_le f (s := Finset.range (k' + 1))
    simpa only [real_inner_comm, Real.norm_eq_abs, sq_abs] using hparse
  exact hle.trans (mul_le_mul_of_nonneg_left hbessel (by positivity))

/-- Upper-block Bessel-multiplicity bound (`coarse.tex` L1120):
$\sum_{j=k+1}^{\psi_+(k)} \langle f, P\tilde{v}_{jm} \rangle^2 \le
2 M_k \sum_{j'=\psi_-(k)}^{\psi_+(k)} \langle f, v_{j'} \rangle^2$. -/
theorem sum_Icc_inner_projApproxSingFun_sq_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : Orthonormal ℝ v)
    {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    ∑ j ∈ Finset.Icc (k + 1) (specGroupMax σ k), ⟪f, projApproxSingFun κ hκ v m j⟫_ℝ ^ 2 ≤
      2 * (specMaxMult σ k : ℝ) *
        ∑ j' ∈ Finset.Icc (specGroupMin σ k) (specGroupMax σ k), ⟪f, v j'⟫_ℝ ^ 2 := by
  intro σ
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hk_pos : 0 < σ k := (hcut.apply k le_rfl).1
  have hcut' := belowSpectralCutoff_specGroupMax hanti hlim hcut
  have hM : specMaxMult σ (specGroupMax σ k) = specMaxMult σ k :=
    specMaxMult_specGroupMax hanti hlim hk_pos
  have hle := sum_inner_projApproxSingFun_sq_le_finset κ hκ hv hm hcut'
    (Finset.Icc (k + 1) (specGroupMax σ k)) (fun j hj ↦ (Finset.mem_Icc.mp hj).2) f
    (Finset.Icc (specGroupMin σ k) (specGroupMax σ k))
    (fun j hj j' hj' ↦ by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      have hjk_eq : σ j = σ k := (specGroup_eq_iff hanti hlim hk_pos).mpr
        ⟨(specGroupMin_le σ k).trans (Nat.le_of_lt hj1), hj2⟩
      rw [specGroupMin_eq_of_eq hjk_eq, specGroupMax_eq_of_eq hjk_eq] at hj'
      exact hj')
  rwa [hM] at hle

private lemma inner_projApproxSingFun_eq_zero_of_specGroupMin_ne (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : Orthonormal ℝ v)
    {m j₁ j₂ : ℕ}
    (h1 : 0 < ((fredholmOp κ hκ).singularValue j₁ : ℝ))
    (h2 : 0 < ((fredholmOp κ hκ).singularValue j₂ : ℝ))
    (hne : specGroupMin (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) j₁ ≠
      specGroupMin (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) j₂) :
    ⟪projApproxSingFun κ hκ v m j₁, projApproxSingFun κ hκ v m j₂⟫_ℝ = 0 := by
  let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  rw [projApproxSingFun_eq_sum κ hκ hv, projApproxSingFun_eq_sum κ hκ hv, sum_inner]
  refine Finset.sum_eq_zero fun i₁ hi₁ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i₂ hi₂ ↦ ?_
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  have hi_ne : i₁ ≠ i₂ := by
    intro heq
    subst heq
    have hs1 := (specGroup_eq_iff hanti hlim h1).mpr (Finset.mem_Icc.mp hi₁)
    have hs2 := (specGroup_eq_iff hanti hlim h2).mpr (Finset.mem_Icc.mp hi₂)
    exact hne (specGroupMin_eq_of_eq (hs1.symm.trans hs2))
  rw [hv.inner_eq_zero hi_ne, mul_zero, mul_zero]

/-- Row-wise Gershgorin perturbation bound on the Gramian matrix
$\Gamma_{ij} = \langle P\tilde{v}_{im}, P\tilde{v}_{jm} \rangle$ up to $k' = \psi_+(k)$. -/
theorem gramian_gershgorin_bound (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    let k' : ℕ := specGroupMax σ k
    let u : Fin (k' + 1) → Lp ℝ 2 unitIccMeasure := fun j ↦ projApproxSingFun κ hκ v m j.1
    let Γ : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ := Matrix.of fun i j ↦ ⟪u i, u j⟫_ℝ
    ∀ i : Fin (k' + 1),
      |1 - Γ i i| + ∑ j ∈ Finset.univ.erase i, |Γ i j| ≤
        5 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 / (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2) := by
  intro σ k' u Γ i
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hcut' := belowSpectralCutoff_specGroupMax hanti hlim hcut
  have hi_cut : BelowSpectralCutoff σ C_K m i.1 :=
    belowSpectralCutoff_mono (Nat.lt_succ_iff.mp i.2) hcut'
  have hi_props := hcut'.apply i.1 (Nat.lt_succ_iff.mp i.2)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let E : ℝ := C_K ^ 3 / (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2)
  have hE_nn : 0 ≤ E := div_nonneg (pow_nonneg hκ.nonneg 3)
    (mul_nonneg (mul_nonneg hi_props.2.1.le hi_props.1.le) (sq_nonneg _))
  have hproj_diff : ∀ l : Fin (k' + 1), specGroupMin σ l.1 = specGroupMin σ i.1 →
      |⟪u i, u l⟫_ℝ - ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m l.1⟫_ℝ| ≤ 4 * E :=
    fun l hl ↦ by
      have hσ_eq : σ l.1 = σ i.1 := by
        rw [← apply_specGroupMin σ l.1, hl, apply_specGroupMin σ i.1]
      have hl_cut : BelowSpectralCutoff σ C_K m l.1 :=
        belowSpectralCutoff_mono (Nat.lt_succ_iff.mp l.2) hcut'
      have hres_i : ‖approxSingFun κ hκ m i.1 - u i‖ ≤ E := by
        have hsq := norm_approxSingFun_sub_proj_sq_le κ hκ hv hm hi_cut
        have hsq' : ‖approxSingFun κ hκ m i.1 - u i‖ ^ 2 ≤
            C_K ^ 6 / (specGap σ i.1 ^ 2 * σ i.1 ^ 2 * (m : ℝ) ^ 4) := by
          simpa only [u, projApproxSingFun_def] using hsq
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hE_nn two_ne_zero).mp
          (hsq'.trans_eq (by dsimp [E]; ring))
      have hres_l : ‖approxSingFun κ hκ m l.1 - u l‖ ≤ E := by
        have hsq := norm_approxSingFun_sub_proj_sq_le κ hκ hv hm hl_cut
        have hsq' : ‖approxSingFun κ hκ m l.1 - u l‖ ^ 2 ≤
            C_K ^ 6 / (specGap σ l.1 ^ 2 * σ l.1 ^ 2 * (m : ℝ) ^ 4) := by
          simpa only [u, projApproxSingFun_def] using hsq
        rw [hσ_eq, specGap_eq_of_eq hσ_eq] at hsq'
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hE_nn two_ne_zero).mp
          (hsq'.trans_eq (by dsimp [E]; ring))
      have hnorm_l : ‖approxSingFun κ hκ m l.1‖ ≤ Real.sqrt 2 :=
        Real.le_sqrt_of_sq_le (norm_sq_approxSingFun_le_two κ hκ hm hl_cut)
      have hnorm_ui : ‖u i‖ ≤ Real.sqrt 2 :=
        Real.le_sqrt_of_sq_le (norm_projApproxSingFun_sq_le_two κ hκ v hm hi_cut)
      have hsplit : ⟪u i, u l⟫_ℝ - ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m l.1⟫_ℝ =
          ⟪u i - approxSingFun κ hκ m i.1, approxSingFun κ hκ m l.1⟫_ℝ +
          ⟪u i, u l - approxSingFun κ hκ m l.1⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]; ring
      have hsqrt2_le : 2 * Real.sqrt 2 ≤ 4 := by
        have hlt : Real.sqrt 2 < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      calc |⟪u i, u l⟫_ℝ - ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m l.1⟫_ℝ|
          ≤ |⟪u i - approxSingFun κ hκ m i.1, approxSingFun κ hκ m l.1⟫_ℝ| +
            |⟪u i, u l - approxSingFun κ hκ m l.1⟫_ℝ| := by rw [hsplit]; exact abs_add_le _ _
        _ ≤ ‖u i - approxSingFun κ hκ m i.1‖ * ‖approxSingFun κ hκ m l.1‖ +
            ‖u i‖ * ‖u l - approxSingFun κ hκ m l.1‖ := by
            gcongr <;> exact abs_real_inner_le_norm _ _
        _ ≤ E * Real.sqrt 2 + Real.sqrt 2 * E :=
            add_le_add
              (mul_le_mul (by rwa [norm_sub_rev]) hnorm_l (norm_nonneg _) hE_nn)
              (mul_le_mul hnorm_ui (by rwa [norm_sub_rev]) (norm_nonneg _) (Real.sqrt_nonneg _))
        _ = (2 * Real.sqrt 2) * E := by ring
        _ ≤ 4 * E := mul_le_mul_of_nonneg_right hsqrt2_le hE_nn
  have hinner_approx : ∀ l : Fin (k' + 1), specGroupMin σ l.1 = specGroupMin σ i.1 →
      |⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m l.1⟫_ℝ - (if l = i then 1 else 0)| ≤
        E / 3 := fun l hl ↦ by
    have hσ_eq : σ l.1 = σ i.1 := by
      rw [← apply_specGroupMin σ l.1, hl, apply_specGroupMin σ i.1]
    have hl_cut : BelowSpectralCutoff σ C_K m l.1 :=
      belowSpectralCutoff_mono (Nat.lt_succ_iff.mp l.2) hcut'
    have hcut_max : BelowSpectralCutoff σ C_K m (max l.1 i.1) := by
      rcases le_total l.1 i.1 with hli | hil
      · rwa [max_eq_right hli]
      · rwa [max_eq_left hil]
    have h1 := abs_inner_approxSingFun_sub_ite_le κ hκ hm hcut_max
    change |⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m l.1⟫_ℝ -
        (if l.1 = i.1 then 1 else 0)| ≤ C_K ^ 2 / (3 * σ i.1 * σ l.1 * (m : ℝ) ^ 2) at h1
    rw [show (if l.1 = i.1 then (1 : ℝ) else 0) = (if l = i then 1 else 0) from
      if_congr Fin.ext_iff.symm rfl rfl, hσ_eq] at h1
    have hgap_le : specGap σ i.1 ≤ σ i.1 ^ 2 := specGap_le_sq hlim hi_props.1
    have hC_ge : σ i.1 ≤ C_K := fredholmOp_singularValue_le κ hκ i.1
    have h2 : C_K ^ 2 / (3 * σ i.1 * σ i.1 * (m : ℝ) ^ 2) ≤ E / 3 := by
      have hgap_pos : 0 < specGap σ i.1 := hi_props.2.1
      have hσ_pos : 0 < σ i.1 := hi_props.1
      dsimp [E]
      rw [show C_K ^ 3 / (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2) / 3 =
          C_K ^ 3 / (3 * specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : specGap σ i.1 * σ i.1 ≤ σ i.1 ^ 2 * C_K :=
        mul_le_mul hgap_le hC_ge hσ_pos.le (sq_nonneg _)
      calc C_K ^ 2 * (3 * specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2)
          = 3 * C_K ^ 2 * (m : ℝ) ^ 2 * (specGap σ i.1 * σ i.1) := by ring
        _ ≤ 3 * C_K ^ 2 * (m : ℝ) ^ 2 * (σ i.1 ^ 2 * C_K) := by gcongr
        _ = C_K ^ 3 * (3 * σ i.1 * σ i.1 * (m : ℝ) ^ 2) := by ring
    exact h1.trans h2
  let block : Finset (Fin (k' + 1)) :=
    Finset.univ.filter fun j ↦ specGroupMin σ j.1 = specGroupMin σ i.1
  have hi_mem : i ∈ block := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hsum_zero : ∀ j ∈ Finset.univ.erase i, j ∉ block → |Γ i j| = 0 := fun j _ hjb ↦ by
    have hne : specGroupMin σ i.1 ≠ specGroupMin σ j.1 := fun heq ↦
      hjb (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩)
    have hj_pos : 0 < σ j.1 := (hcut'.apply j.1 (Nat.lt_succ_iff.mp j.2)).1
    simp only [Γ, Matrix.of_apply, u]
    rw [inner_projApproxSingFun_eq_zero_of_specGroupMin_ne κ hκ hv.orthonormal
      hi_props.1 hj_pos hne, abs_zero]
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, |Γ i j| = ∑ j ∈ block.erase i, |Γ i j| := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ.erase i) (p := (· ∈ block))]
    · congr 1; ext j; simp [block]
    · intro j hj hnonzero; by_contra hnot; exact hnonzero (hsum_zero j hj hnot)
  have hdiag : |1 - Γ i i| ≤ (4 + 1 / 3) * E := by
    have h1 := hproj_diff i rfl
    have h2 := hinner_approx i rfl
    simp only [ite_true] at h2
    have h3 : |1 - Γ i i| ≤ |1 - ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m i.1⟫_ℝ| +
        |⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m i.1⟫_ℝ - Γ i i| := by
      conv_lhs => rw [show (1 - Γ i i) =
          (1 - ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m i.1⟫_ℝ) +
          (⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m i.1⟫_ℝ - Γ i i) by ring]
      exact abs_add_le _ _
    rw [abs_sub_comm 1 ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m i.1⟫_ℝ] at h3
    change _ ≤ _ + |⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m i.1⟫_ℝ - ⟪u i, u i⟫_ℝ| at h3
    rw [abs_sub_comm ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m i.1⟫_ℝ ⟪u i, u i⟫_ℝ] at h3
    linarith
  have hoff : ∀ j ∈ block.erase i, |Γ i j| ≤ (4 + 1 / 3) * E := fun j hj ↦ by
    have hmem := (Finset.mem_erase.mp hj).2
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjb : specGroupMin σ j.1 = specGroupMin σ i.1 := (Finset.mem_filter.mp hmem).2
    have h1 := hproj_diff j hjb
    have h2 := hinner_approx j hjb
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, sub_zero] at h2
    have h3 : |Γ i j| ≤ |Γ i j - ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m j.1⟫_ℝ| +
        |⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m j.1⟫_ℝ| := by
      conv_lhs => rw [show Γ i j =
          (Γ i j - ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m j.1⟫_ℝ) +
          ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m j.1⟫_ℝ by ring]
      exact abs_add_le _ _
    change _ ≤ |⟪u i, u j⟫_ℝ - ⟪approxSingFun κ hκ m i.1, approxSingFun κ hκ m j.1⟫_ℝ| + _ at h3
    linarith
  have hblock_card : block.card ≤ specMaxMult σ i.1 := by
    have hinj : Set.InjOn Fin.val (block : Set (Fin (k' + 1))) := fun _ _ _ _ h ↦ Fin.ext h
    have himage : block.image Fin.val ⊆ Finset.Icc (specGroupMin σ i.1) (specGroupMax σ i.1) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjb : specGroupMin σ j.1 = specGroupMin σ i.1 := (Finset.mem_filter.mp hj).2
      have hσ_eq : σ j.1 = σ i.1 := by
        rw [← apply_specGroupMin σ j.1, hjb, apply_specGroupMin σ i.1]
      exact Finset.mem_Icc.mpr ((specGroup_eq_iff hanti hlim hi_props.1).mp hσ_eq)
    calc block.card = (block.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (specGroupMin σ i.1) (specGroupMax σ i.1)).card :=
          Finset.card_le_card himage
      _ = specGroupMax σ i.1 + 1 - specGroupMin σ i.1 := Nat.card_Icc _ _
      _ = 1 + (specGroupMax σ i.1 - specGroupMin σ i.1) := by
          have := (specGroupMin_le σ i.1).trans (le_specGroupMax hlim hi_props.1); omega
      _ ≤ specMaxMult σ i.1 := by
          rw [specMaxMult_def]
          exact Nat.add_le_add_left
            (Finset.le_sup (f := fun l ↦ specGroupMax σ l - specGroupMin σ l)
              (Finset.mem_range.mpr (Nat.lt_succ_self i.1))) 1
  calc |1 - Γ i i| + ∑ j ∈ Finset.univ.erase i, |Γ i j|
      = |1 - Γ i i| + ∑ j ∈ block.erase i, |Γ i j| := by rw [hsum_eq]
    _ ≤ (4 + 1 / 3) * E + ∑ _j ∈ block.erase i, (4 + 1 / 3) * E :=
        add_le_add hdiag (Finset.sum_le_sum hoff)
    _ = ((1 + (block.erase i).card : ℕ) : ℝ) * ((4 + 1 / 3) * E) := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    _ = (block.card : ℝ) * ((4 + 1 / 3) * E) := by
        rw [Finset.card_erase_of_mem hi_mem, Nat.add_sub_cancel' (Finset.card_pos.mpr ⟨i, hi_mem⟩)]
    _ ≤ (specMaxMult σ i.1 : ℝ) * (5 * E) :=
        mul_le_mul (by exact_mod_cast hblock_card) (by linarith) (by positivity) (by positivity)
    _ = 5 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 / (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2) := by
        dsimp [E]; ring

/-- Gramian projection comparison (`coarse.tex` L1117, proof of Theorem `\ref{t4}`):
for $k < J_m$ and $k' = \psi_+(k)$,
$\left\|\sum_{j=0}^{k'} \langle f, P\tilde{v}_{jm} \rangle P\tilde{v}_{jm} -
\sum_{j=0}^{k'} \langle f, v_j \rangle v_j\right\| \le
M_k \max_{i \le k'} \frac{20 M_i C_K^3 \|f\|}{c_i \sigma_i m^2}$. -/
theorem norm_sum_projApproxSingFun_sub_sum_basis_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {v : ℕ → Lp ℝ 2 unitIccMeasure}
    (hv : IsRightSingularFamily (fredholmOp κ hκ) v) {m k : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m k)
    (f : Lp ℝ 2 unitIccMeasure) :
    let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
    let k' : ℕ := specGroupMax σ k
    ‖(∑ j : Fin (k' + 1), ⟪f, projApproxSingFun κ hκ v m j.1⟫_ℝ •
          projApproxSingFun κ hκ v m j.1) -
        ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1‖ ≤
      (specMaxMult σ k : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (k' + 1) ↦
          20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
            (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2)) := by
  intro σ k'
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hk_pos : 0 < σ k := (hcut.apply k le_rfl).1
  have hcut' := belowSpectralCutoff_specGroupMax hanti hlim hcut
  have hM_eq : specMaxMult σ k' = specMaxMult σ k := specMaxMult_specGroupMax hanti hlim hk_pos
  let E_fin := EuclideanSpace ℝ (Fin (k' + 1))
  let u : Fin (k' + 1) → Lp ℝ 2 unitIccMeasure := fun j ↦ projApproxSingFun κ hκ v m j.1
  let Γ : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ := Matrix.of fun i j ↦ ⟪u i, u j⟫_ℝ
  have hΓ_herm : Γ.IsHermitian := by
    ext i j; simp [Γ, Matrix.conjTranspose_apply, real_inner_comm]
  have hgersh := gramian_gershgorin_bound κ hκ hv hm hcut
  let g : Fin (k' + 1) → ℝ := fun i ↦
    10 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 / (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2)
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ by
    have hi := hcut'.apply i.1 (Nat.lt_succ_iff.mp i.2)
    have hC := hκ.nonneg
    have hgap := hi.2.1
    have hσ := hi.1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp [g]; positivity
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty g
  have hB_nn : 0 ≤ B := (hg_nn 0).trans (Finset.le_sup' g (Finset.mem_univ 0))
  have heig_bound : ∀ p : Fin (k' + 1),
      ∃ i : Fin (k' + 1), |hΓ_herm.eigenvalues p - 1| ≤ g i / 2 ∧ g i / 2 < 1 / 2 := by
    intro p
    have hev : Module.End.HasEigenvalue (Matrix.toLin' Γ) (hΓ_herm.eigenvalues p) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := (hΓ_herm.eigenvectorBasis p).ofLp)
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · exact hΓ_herm.mulVec_eigenvectorBasis p
      · exact fun h0 ↦ hΓ_herm.eigenvectorBasis.orthonormal.ne_zero p
          (WithLp.ofLp_injective 2 h0)
    obtain ⟨i, hi_ball⟩ := eigenvalue_mem_ball hev
    rw [Metric.mem_closedBall, Real.dist_eq] at hi_ball
    have hi_props := hcut'.apply i.1 (Nat.lt_succ_iff.mp i.2)
    have hlt2 : 10 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 /
        (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2) < 1 := (le_max_right _ _).trans_lt hi_props.2.2
    have hgt : |1 - Γ i i| + ∑ j ∈ Finset.univ.erase i, |Γ i j| ≤ g i / 2 :=
      (hgersh i).trans_eq (by dsimp [g]; ring)
    have htri : |hΓ_herm.eigenvalues p - 1| ≤
        |hΓ_herm.eigenvalues p - Γ i i| + |1 - Γ i i| := by
      rw [show hΓ_herm.eigenvalues p - 1 =
          (hΓ_herm.eigenvalues p - Γ i i) - (1 - Γ i i) by ring]
      exact abs_sub _ _
    have hball' : |hΓ_herm.eigenvalues p - Γ i i| ≤ ∑ j ∈ Finset.univ.erase i, |Γ i j| := by
      simpa [Real.norm_eq_abs] using hi_ball
    refine ⟨i, htri.trans (by linarith), by dsimp [g]; linarith⟩
  have heig_pos : ∀ p : Fin (k' + 1), 1 / 2 < hΓ_herm.eigenvalues p := fun p ↦ by
    obtain ⟨i, h1, h2⟩ := heig_bound p; linarith [(abs_le.mp h1).1]
  have hinv_diff : ∀ p : Fin (k' + 1), |1 - (hΓ_herm.eigenvalues p)⁻¹| ≤ B := fun p ↦ by
    obtain ⟨i, h1, _⟩ := heig_bound p
    have hp_pos : 1 / 2 < hΓ_herm.eigenvalues p := by linarith [(abs_le.mp h1).1]
    have heq : |1 - (hΓ_herm.eigenvalues p)⁻¹| =
        |hΓ_herm.eigenvalues p - 1| / hΓ_herm.eigenvalues p := by
      have hp0 : hΓ_herm.eigenvalues p ≠ 0 := by linarith
      rw [show (1 - (hΓ_herm.eigenvalues p)⁻¹) =
          (hΓ_herm.eigenvalues p - 1) / hΓ_herm.eigenvalues p by field_simp [hp0]]
      rw [abs_div, abs_of_pos (show 0 < hΓ_herm.eigenvalues p by linarith)]
    rw [heq]
    calc |hΓ_herm.eigenvalues p - 1| / hΓ_herm.eigenvalues p
        ≤ (g i / 2) / (1 / 2) :=
          div_le_div₀ (div_nonneg (hg_nn i) (by norm_num)) h1 (by positivity) hp_pos.le
      _ = g i := by ring
      _ ≤ B := Finset.le_sup' g (Finset.mem_univ i)
  have hdet_ne : Γ.det ≠ 0 := by
    rw [hΓ_herm.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ by
      simpa using (show hΓ_herm.eigenvalues p ≠ 0 by linarith [heig_pos p])
  let W_lin : E_fin →ₗ[ℝ] Lp ℝ 2 unitIccMeasure :=
    { toFun := fun α ↦ ∑ j : Fin (k' + 1), α j • u j
      map_add' := fun α β ↦ by
        change ∑ j, (α j + β j) • u j = _
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ by
        change ∑ j, (c * α j) • u j = _
        simp only [RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let W : E_fin →L[ℝ] Lp ℝ 2 unitIccMeasure := W_lin.toContinuousLinearMap
  have hW_apply : ∀ α : E_fin, W α = ∑ j : Fin (k' + 1), α j • u j := fun _ ↦ rfl
  have hW_single : ∀ j : Fin (k' + 1), W (EuclideanSpace.single j (1 : ℝ)) = u j := fun j ↦ by
    rw [hW_apply, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      have : (EuclideanSpace.single j (1 : ℝ)) l = 0 := by
        simpa [EuclideanSpace.single] using hlj
      rw [this, zero_smul]
    · intro hn; exact absurd (Finset.mem_univ j) hn
  have hW_adj : ∀ (h : Lp ℝ 2 unitIccMeasure) (j : Fin (k' + 1)), W.adjoint h j = ⟪h, u j⟫_ℝ :=
    fun h j ↦ by
      have h1 := adjoint_inner_right W (EuclideanSpace.single j (1 : ℝ)) h
      have h3 : ⟪EuclideanSpace.single j (1 : ℝ), W.adjoint h⟫_ℝ = W.adjoint h j := by
        rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
      rw [hW_single j, h3, real_inner_comm] at h1
      exact h1
  have hW_adj_comp_W :
      W.adjoint.comp W = Matrix.toEuclideanCLM (n := Fin (k' + 1)) (𝕜 := ℝ) Γ := by
    ext α i
    rw [comp_apply, hW_adj, hW_apply, sum_inner, Matrix.toEuclideanCLM_apply_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm]
    dsimp [Γ]; ring
  let L := Matrix.toEuclideanCLM (n := Fin (k' + 1)) (𝕜 := ℝ) Γ
  let L_inv := Matrix.toEuclideanCLM (n := Fin (k' + 1)) (𝕜 := ℝ) Γ⁻¹
  have hLL_inv : L.comp L_inv = ContinuousLinearMap.id ℝ E_fin :=
    ContinuousLinearMap.ext fun α ↦
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet_ne α
  have hL_invL : L_inv.comp L = ContinuousLinearMap.id ℝ E_fin := by
    refine ContinuousLinearMap.ext fun α ↦ ?_
    have hmul : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul Γ (isUnit_iff_ne_zero.mpr hdet_ne)
    apply PiLp.ext; intro i
    change ((Matrix.toEuclideanCLM (n := Fin (k' + 1)) (𝕜 := ℝ) Γ⁻¹)
        ((Matrix.toEuclideanCLM (n := Fin (k' + 1)) (𝕜 := ℝ) Γ) α)).ofLp i = α.ofLp i
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec]
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    let αe : E_fin := WithLp.toLp 2 α
    have hW0 : W αe = 0 := by simpa [W, hW_apply, αe] using hα
    have hL0 : L αe = 0 := by
      change Matrix.toEuclideanCLM (n := Fin (k' + 1)) (𝕜 := ℝ) Γ αe = 0
      rw [← hW_adj_comp_W, comp_apply, hW0, map_zero]
    have hαe : αe = 0 := by
      have h1 := congrArg L_inv hL0
      rw [← comp_apply, hL_invL, id_apply, map_zero] at h1
      exact h1
    intro j; exact congrArg (fun x : E_fin ↦ x j) hαe
  have hspan_eq : Submodule.span ℝ (Set.range u) =
      Submodule.span ℝ (Set.range fun j : Fin (k' + 1) ↦ v j.1) := by
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun j : Fin (k' + 1) ↦ v j.1)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp [u]
      rw [projApproxSingFun_eq_sum κ hκ hv.orthonormal]
      refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_
      have hmax : specGroupMax σ j.1 ≤ k' :=
        specGroupMax_le_of_le_specGroupMax hanti hlim hk_pos (Nat.lt_succ_iff.mp j.2)
      have hl_lt : l < k' + 1 := Nat.lt_succ_of_le ((Finset.mem_Icc.mp hl).2.trans hmax)
      exact Submodule.subset_span ⟨⟨l, hl_lt⟩, rfl⟩
    · rw [finrank_span_eq_card hu_li,
        finrank_span_eq_card (b := fun j : Fin (k' + 1) ↦ v j.1)
          (hv.orthonormal.linearIndependent.comp _ Fin.val_injective)]
  have hW_proj : W (L_inv (W.adjoint f)) = ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1 := by
    let S := Submodule.span ℝ (Set.range u)
    have hmem : W (L_inv (W.adjoint f)) ∈ S := by
      rw [hW_apply]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have horth : ∀ y ∈ S, ⟪f - W (L_inv (W.adjoint f)), y⟫_ℝ = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
      rintro _ ⟨j, rfl⟩
      rw [inner_sub_left, ← hW_single j, ← adjoint_inner_left, ← adjoint_inner_left]
      have hW_comp : W.adjoint (W (L_inv (W.adjoint f))) = W.adjoint f := by
        rw [← comp_apply, hW_adj_comp_W]
        change L (L_inv (W.adjoint f)) = W.adjoint f
        rw [← comp_apply, hLL_inv, id_apply]
      rw [hW_comp, sub_self]
    have hmem_v : ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1 ∈ S := by
      dsimp only [S]
      rw [hspan_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have horth_v : ∀ y ∈ S, ⟪f - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1, y⟫_ℝ = 0 := by
      intro y hy
      have hy' : y ∈ Submodule.span ℝ (Set.range fun j : Fin (k' + 1) ↦ v j.1) := hspan_eq ▸ hy
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy'
      rintro _ ⟨j, rfl⟩
      rw [inner_sub_left, sum_inner, Finset.sum_eq_single j]
      · rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
          hv.orthonormal.1 j.1, one_pow, mul_one, sub_self]
      · intro l _ hlj
        rw [inner_smul_left, starRingEnd_apply, star_trivial,
          hv.orthonormal.inner_eq_zero (Fin.val_injective.ne hlj), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ j) hn
    have hdiff_mem : W (L_inv (W.adjoint f)) - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1 ∈ S :=
      S.sub_mem hmem hmem_v
    have hdiff_sq :
        ⟪W (L_inv (W.adjoint f)) - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1,
          W (L_inv (W.adjoint f)) - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1⟫_ℝ = 0 := by
      have h1 := horth_v _ hdiff_mem
      have h2 := horth _ hdiff_mem
      have hsub : (f - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1) -
          (f - W (L_inv (W.adjoint f))) =
          W (L_inv (W.adjoint f)) - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1 := by abel
      calc ⟪W (L_inv (W.adjoint f)) - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1,
            W (L_inv (W.adjoint f)) - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1⟫_ℝ
          = ⟪(f - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1) - (f - W (L_inv (W.adjoint f))),
              W (L_inv (W.adjoint f)) - ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1⟫_ℝ := by
              rw [hsub]
        _ = 0 := by rw [inner_sub_left, h1, h2, sub_zero]
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hdiff_sq
    exact hdiff_sq
  have hW_self : W (W.adjoint f) = ∑ j : Fin (k' + 1), ⟪f, u j⟫_ℝ • u j := by
    rw [hW_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hW_adj]
  have hnorm_W_adj : ‖W.adjoint‖ ≤ Real.sqrt (2 * (specMaxMult σ k : ℝ)) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun h ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
    have hsum_eq : ∑ j : Fin (k' + 1), ‖W.adjoint h j‖ ^ 2 =
        ∑ j ∈ Finset.range (k' + 1), ⟪h, projApproxSingFun κ hκ v m j⟫_ℝ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hW_adj h j, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    exact (sum_inner_projApproxSingFun_sq_le κ hκ hv.orthonormal hm hcut' h).trans (by rw [hM_eq])
  have hnorm_W : ‖W‖ ≤ Real.sqrt (2 * (specMaxMult σ k : ℝ)) := by
    rwa [← ContinuousLinearMap.adjoint.norm_map W]
  have hnorm_I_sub : ‖ContinuousLinearMap.id ℝ E_fin - L_inv‖ ≤ B := by
    refine opNorm_le_bound _ hB_nn fun y ↦ ?_
    let eb := hΓ_herm.eigenvectorBasis
    have hL_eb : ∀ p : Fin (k' + 1), L (eb p) = hΓ_herm.eigenvalues p • eb p := fun p ↦ by
      apply PiLp.ext; intro q
      simpa [L, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, eb] using
        congrFun (hΓ_herm.mulVec_eigenvectorBasis p) q
    have hL_inv_eb : ∀ p : Fin (k' + 1), L_inv (eb p) = (hΓ_herm.eigenvalues p)⁻¹ • eb p :=
      fun p ↦ by
        have hp_ne : hΓ_herm.eigenvalues p ≠ 0 := by linarith [heig_pos p]
        have h1 : L_inv (L (eb p)) = eb p := by
          rw [← comp_apply, hL_invL, id_apply]
        rw [hL_eb p, map_smul] at h1
        have h2 := congrArg (fun x ↦ (hΓ_herm.eigenvalues p)⁻¹ • x) h1
        simpa [smul_smul, hp_ne] using h2
    have hexp : (ContinuousLinearMap.id ℝ E_fin - L_inv) y =
        ∑ p : Fin (k' + 1), ((1 - (hΓ_herm.eigenvalues p)⁻¹) * ⟪eb p, y⟫_ℝ) • eb p := by
      conv_lhs => rw [← eb.sum_repr' y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sub_apply, id_apply, map_smul, hL_inv_eb p, smul_smul, ← sub_smul]
      congr 1; ring
    have hsq : ‖(ContinuousLinearMap.id ℝ E_fin - L_inv) y‖ ^ 2 ≤ (B * ‖y‖) ^ 2 := by
      rw [hexp, ← real_inner_self_eq_norm_sq, sum_inner]
      have hdiag : ∑ p : Fin (k' + 1), ⟪((1 - (hΓ_herm.eigenvalues p)⁻¹) * ⟪eb p, y⟫_ℝ) • eb p,
          ∑ q : Fin (k' + 1), ((1 - (hΓ_herm.eigenvalues q)⁻¹) * ⟪eb q, y⟫_ℝ) • eb q⟫_ℝ =
          ∑ p : Fin (k' + 1), (1 - (hΓ_herm.eigenvalues p)⁻¹) ^ 2 * ⟪eb p, y⟫_ℝ ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [inner_smul_left, inner_sum, Finset.sum_eq_single p]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, eb.orthonormal.1 p, one_pow,
            mul_one, starRingEnd_apply, star_trivial]
          ring
        · intro q _ hqp
          rw [inner_smul_right, eb.orthonormal.inner_eq_zero hqp.symm, mul_zero]
        · intro hn; exact absurd (Finset.mem_univ p) hn
      rw [hdiag, mul_pow, ← eb.sum_sq_norm_inner_right y, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (1 - (hΓ_herm.eigenvalues p)⁻¹)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hinv_diff p) 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hB_nn (norm_nonneg y))
      two_ne_zero).mp hsq
  have hdiff_eq : (∑ j : Fin (k' + 1), ⟪f, u j⟫_ℝ • u j) -
      ∑ j : Fin (k' + 1), ⟪f, v j.1⟫_ℝ • v j.1 =
      W ((ContinuousLinearMap.id ℝ E_fin - L_inv) (W.adjoint f)) := by
    rw [← hW_self, ← hW_proj, sub_apply, id_apply, map_sub]
  rw [show (∑ j : Fin (k' + 1), ⟪f, projApproxSingFun κ hκ v m j.1⟫_ℝ •
      projApproxSingFun κ hκ v m j.1) = ∑ j : Fin (k' + 1), ⟪f, u j⟫_ℝ • u j from rfl, hdiff_eq]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have h2B : 2 * B * ‖f‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (k' + 1) ↦
      20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
        (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2)) := by
    rw [show B = g i₀ from hi₀]
    calc 2 * g i₀ * ‖f‖
        = 20 * (specMaxMult σ i₀.1 : ℝ) * C_K ^ 3 * ‖f‖ /
            (specGap σ i₀.1 * σ i₀.1 * (m : ℝ) ^ 2) := by dsimp [g]; ring
      _ ≤ _ := Finset.le_sup' (fun i : Fin (k' + 1) ↦
            20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
              (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2)) (Finset.mem_univ i₀)
  calc ‖W ((ContinuousLinearMap.id ℝ E_fin - L_inv) (W.adjoint f))‖
      ≤ ‖W‖ * ‖(ContinuousLinearMap.id ℝ E_fin - L_inv) (W.adjoint f)‖ := W.le_opNorm _
    _ ≤ ‖W‖ * (‖ContinuousLinearMap.id ℝ E_fin - L_inv‖ * ‖W.adjoint f‖) := by
        gcongr; exact (ContinuousLinearMap.id ℝ E_fin - L_inv).le_opNorm _
    _ ≤ ‖W‖ * (‖ContinuousLinearMap.id ℝ E_fin - L_inv‖ * (‖W.adjoint‖ * ‖f‖)) := by
        gcongr; exact W.adjoint.le_opNorm _
    _ ≤ Real.sqrt (2 * (specMaxMult σ k : ℝ)) *
          (B * (Real.sqrt (2 * (specMaxMult σ k : ℝ)) * ‖f‖)) := by gcongr
    _ = (specMaxMult σ k : ℝ) * (2 * B * ‖f‖) := by
        have hsq : Real.sqrt (2 * (specMaxMult σ k : ℝ)) *
            Real.sqrt (2 * (specMaxMult σ k : ℝ)) = 2 * (specMaxMult σ k : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc Real.sqrt (2 * (specMaxMult σ k : ℝ)) *
              (B * (Real.sqrt (2 * (specMaxMult σ k : ℝ)) * ‖f‖))
            = (Real.sqrt (2 * (specMaxMult σ k : ℝ)) *
                Real.sqrt (2 * (specMaxMult σ k : ℝ))) * B * ‖f‖ := by ring
          _ = (2 * (specMaxMult σ k : ℝ)) * B * ‖f‖ := by rw [hsq]
          _ = (specMaxMult σ k : ℝ) * (2 * B * ‖f‖) := by ring
    _ ≤ (specMaxMult σ k : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (k' + 1) ↦
            20 * (specMaxMult σ i.1 : ℝ) * C_K ^ 3 * ‖f‖ /
              (specGap σ i.1 * σ i.1 * (m : ℝ) ^ 2)) := by gcongr

end Papers.arxiv_2401_16250
