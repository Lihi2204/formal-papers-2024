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

public import Papers.arxiv_2401_16250.ApproxEigenvector
public import Papers.arxiv_2401_16250.QuadratureSVD

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Spectral Multiplicity Groups, Cutoff $J_m$, and Subspace Projections

This module formalizes the spectral multiplicity and truncation-index quantities $\psi_\pm(j)$,
$c_j$, $M_i$, and $J_m$ from Section `\ref{s5}` (`coarse.tex` L370–385) of Griebel and Jahn
(2025), `arXiv:2401.16250`, together with general orthonormal-family spectral projections
`spanProj` and the right-singular eigenfamily predicate `IsRightSingularFamily`:

1. **Multiplicity groups and spectral gap**: `specGroupMin` ($\psi_-$), `specGroupMax` ($\psi_+$),
   `specGap` ($c_j$, `\eqref{lem2:e1}`), and `specMaxMult` ($M_i$, `\eqref{lem2:mult}`).
2. **Valid spectral cutoff and $J_m$**: `BelowSpectralCutoff`, `approxCutoffCount` ($J_m$,
   `\eqref{jm}`), `belowSpectralCutoff_specGroupMax`, `succ_le_approxCutoffCount_fredholmOp_iff`,
   `le_approxCutoffCount_fredholmOp_iff`, and
   `approxCutoffCount_fredholmOp_eq_specGroupMax_add_one`.
3. **Lower bounds on $\tilde{\sigma}_{jm}$ below $J_m$**: `sq_quadratureSingularValue_gt_half_sq`
   (`coarse.tex` L383), `quadratureSingularValue_pos_of_belowSpectralCutoff`, and
   `lt_of_belowSpectralCutoff`.
4. **Orthonormal subspace projections and right-singular families**: `spanSubspace`, `spanProj`,
   `spanProj_Icc_eq_sum`, `inner_spanProj_ge_of_spectral_gap`, `IsRightSingularFamily`, and
   `isRightSingularFamily_of_hilbertBasis`.

## Main declarations

- `specGroupMin`, `specGroupMax`, `specGap`, `specMaxMult`
- `BelowSpectralCutoff`, `approxCutoffCount`, `belowSpectralCutoff_specGroupMax`
- `approxCutoffCount_fredholmOp_le`, `succ_le_approxCutoffCount_fredholmOp_iff`,
  `le_approxCutoffCount_fredholmOp_iff`, `approxCutoffCount_fredholmOp_eq_specGroupMax_add_one`
- `sq_quadratureSingularValue_gt_half_sq`, `quadratureSingularValue_pos_of_belowSpectralCutoff`,
  `lt_of_belowSpectralCutoff`
- `spanSubspace`, `spanProj`, `spanProj_Icc_eq_sum`, `norm_sub_spanProj_sq_eq`,
  `inner_spanProj_le_norm_sq`, `inner_spanProj_ge_of_spectral_gap`,
  `norm_sub_spanProj_sq_le_of_spectral_gap`
- `IsRightSingularFamily`, `isRightSingularFamily_of_hilbertBasis`,
  `IsRightSingularFamily.mem_ker_orthogonal_of_singularValue_pos`,
  `IsRightSingularFamily.hasSum_tail_of_mem_ker_orthogonal`

## Source correspondence

- `\eqref{lem2:e1}`: `specGap`
- `\eqref{lem2:mult}`: `specMaxMult`
- `\eqref{jm}` and L381–384: `BelowSpectralCutoff`, `approxCutoffCount`,
  `approxCutoffCount_fredholmOp_eq_specGroupMax_add_one`, `sq_quadratureSingularValue_gt_half_sq`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ContinuousLinearMap Filter Topology
open scoped BigOperators InnerProductSpace NNReal Matrix

/-- Least index `i` with `σ i = σ j` ($\psi_-(j)$ in 0-based indexing). -/
def specGroupMin (σ : ℕ → ℝ) (j : ℕ) : ℕ := sInf {i : ℕ | σ i = σ j}

/-- Greatest index `i` with `σ i = σ j` ($\psi_+(j)$ in 0-based indexing; `0` if unbounded). -/
def specGroupMax (σ : ℕ → ℝ) (j : ℕ) : ℕ := sSup {i : ℕ | σ i = σ j}

/-- Spectral gap $c_j$ (`\eqref{lem2:e1}`) separating the eigengroup of $\sigma_j^2$ from
neighboring distinct squared singular values (with the convention $\sigma_{-1} = \infty$ at the
top group). -/
def specGap (σ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if specGroupMin σ j = 0 then σ (specGroupMax σ j) ^ 2 - σ (specGroupMax σ j + 1) ^ 2
  else min (σ (specGroupMax σ j) ^ 2 - σ (specGroupMax σ j + 1) ^ 2)
    (σ (specGroupMin σ j - 1) ^ 2 - σ (specGroupMin σ j) ^ 2)

/-- Maximum multiplicity $M_i = 1 + \max_{j \le i} (\psi_+(j) - \psi_-(j))$ (`\eqref{lem2:mult}`)
up to index `i`. -/
def specMaxMult (σ : ℕ → ℝ) (i : ℕ) : ℕ :=
  1 + (Finset.range (i + 1)).sup (fun j ↦ specGroupMax σ j - specGroupMin σ j)

/-- Spectral cutoff condition for 0-based index `k` (`k < J_m`): for every `i ≤ k`, $\sigma_i > 0$,
$c_i > 0$, and $\max\!\left(\frac{2 C_K^2}{3 c_i m^2}, \frac{10 M_i C_K^3}{c_i \sigma_i m^2}\right)
< 1$. -/
def BelowSpectralCutoff (σ : ℕ → ℝ) (C_K : ℝ) (m k : ℕ) : Prop :=
  ∀ i ≤ k, 0 < σ i ∧ 0 < specGap σ i ∧
    max (2 * C_K ^ 2 / (3 * specGap σ i * (m : ℝ) ^ 2))
      (10 * (specMaxMult σ i : ℝ) * C_K ^ 3 / (specGap σ i * σ i * (m : ℝ) ^ 2)) < 1

/-- Maximum valid truncation count $J_m$ from `\eqref{jm}` (`coarse.tex` L379; equals `0` when no
mode satisfies the spectral-gap accuracy bound, and counts valid modes `0, …, J_m - 1`). -/
def approxCutoffCount (σ : ℕ → ℝ) (C_K : ℝ) (m : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ i < k, 0 < σ i ∧ 0 < specGap σ i ∧
    max (2 * C_K ^ 2 / (3 * specGap σ i * (m : ℝ) ^ 2))
      (10 * (specMaxMult σ i : ℝ) * C_K ^ 3 / (specGap σ i * σ i * (m : ℝ) ^ 2)) < 1}

theorem specGroupMin_def (σ : ℕ → ℝ) (j : ℕ) :
    specGroupMin σ j = sInf {i : ℕ | σ i = σ j} := by rfl

theorem specGroupMax_def (σ : ℕ → ℝ) (j : ℕ) :
    specGroupMax σ j = sSup {i : ℕ | σ i = σ j} := by rfl

theorem specGap_def (σ : ℕ → ℝ) (j : ℕ) : specGap σ j = if specGroupMin σ j = 0 then
    σ (specGroupMax σ j) ^ 2 - σ (specGroupMax σ j + 1) ^ 2
  else min (σ (specGroupMax σ j) ^ 2 - σ (specGroupMax σ j + 1) ^ 2)
    (σ (specGroupMin σ j - 1) ^ 2 - σ (specGroupMin σ j) ^ 2) := by rfl

theorem specMaxMult_def (σ : ℕ → ℝ) (i : ℕ) : specMaxMult σ i =
    1 + (Finset.range (i + 1)).sup (fun j ↦ specGroupMax σ j - specGroupMin σ j) := by rfl

@[simp] theorem belowSpectralCutoff_iff (σ : ℕ → ℝ) (C_K : ℝ) (m k : ℕ) :
    BelowSpectralCutoff σ C_K m k ↔ ∀ i ≤ k, 0 < σ i ∧ 0 < specGap σ i ∧
      max (2 * C_K ^ 2 / (3 * specGap σ i * (m : ℝ) ^ 2))
        (10 * (specMaxMult σ i : ℝ) * C_K ^ 3 / (specGap σ i * σ i * (m : ℝ) ^ 2)) < 1 := by rfl

theorem approxCutoffCount_def (σ : ℕ → ℝ) (C_K : ℝ) (m : ℕ) :
    approxCutoffCount σ C_K m =
      sSup {k : ℕ | ∀ i < k, 0 < σ i ∧ 0 < specGap σ i ∧
        max (2 * C_K ^ 2 / (3 * specGap σ i * (m : ℝ) ^ 2))
          (10 * (specMaxMult σ i : ℝ) * C_K ^ 3 / (specGap σ i * σ i * (m : ℝ) ^ 2)) < 1} := by rfl

theorem specGroupMin_le (σ : ℕ → ℝ) (j : ℕ) : specGroupMin σ j ≤ j := by
  rw [specGroupMin_def]; exact Nat.sInf_le (show j ∈ {i : ℕ | σ i = σ j} from rfl)

theorem apply_specGroupMin (σ : ℕ → ℝ) (j : ℕ) : σ (specGroupMin σ j) = σ j := by
  rw [specGroupMin_def]; exact Nat.sInf_mem (s := {i : ℕ | σ i = σ j}) ⟨j, rfl⟩

theorem le_specGroupMin_of_eq {σ : ℕ → ℝ} {i j : ℕ} (h : σ i = σ j) : specGroupMin σ j ≤ i := by
  rw [specGroupMin_def]; exact Nat.sInf_le h

private lemma bddAbove_specGroup {σ : ℕ → ℝ} (hlim : Filter.Tendsto σ Filter.atTop (nhds 0))
    {j : ℕ} (hj : 0 < σ j) : BddAbove {i : ℕ | σ i = σ j} := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (σ j) hj
  refine ⟨N, fun i hi ↦ ?_⟩; by_contra! hgt
  have hd := hN i hgt.le
  rw [Real.dist_eq, sub_zero, show σ i = σ j from hi, abs_of_pos hj] at hd; exact lt_irrefl _ hd

theorem le_specGroupMax {σ : ℕ → ℝ} (hlim : Filter.Tendsto σ Filter.atTop (nhds 0))
    {j : ℕ} (hj : 0 < σ j) : j ≤ specGroupMax σ j := by
  rw [specGroupMax_def]; exact le_csSup (bddAbove_specGroup hlim hj) rfl

theorem apply_specGroupMax {σ : ℕ → ℝ} (hlim : Filter.Tendsto σ Filter.atTop (nhds 0))
    {j : ℕ} (hj : 0 < σ j) : σ (specGroupMax σ j) = σ j := by
  rw [specGroupMax_def]; exact Nat.sSup_mem ⟨j, rfl⟩ (bddAbove_specGroup hlim hj)

theorem le_specGroupMax_of_eq {σ : ℕ → ℝ} (hlim : Filter.Tendsto σ Filter.atTop (nhds 0))
    {i j : ℕ} (hj : 0 < σ j) (h : σ i = σ j) : i ≤ specGroupMax σ j := by
  rw [specGroupMax_def]; exact le_csSup (bddAbove_specGroup hlim hj) h

theorem specGroup_eq_iff {σ : ℕ → ℝ} (hanti : Antitone σ)
    (hlim : Filter.Tendsto σ Filter.atTop (nhds 0)) {i j : ℕ} (hj : 0 < σ j) :
    σ i = σ j ↔ specGroupMin σ j ≤ i ∧ i ≤ specGroupMax σ j :=
  ⟨fun h ↦ ⟨le_specGroupMin_of_eq h, le_specGroupMax_of_eq hlim hj h⟩, fun ⟨h1, h2⟩ ↦
    le_antisymm ((hanti h1).trans_eq (apply_specGroupMin σ j))
      ((apply_specGroupMax hlim hj).symm.trans_le (hanti h2))⟩

theorem specGroupMin_eq_of_eq {σ : ℕ → ℝ} {i j : ℕ} (h : σ i = σ j) :
    specGroupMin σ i = specGroupMin σ j := by simp only [specGroupMin_def, h]

theorem specGroupMax_eq_of_eq {σ : ℕ → ℝ} {i j : ℕ} (h : σ i = σ j) :
    specGroupMax σ i = specGroupMax σ j := by simp only [specGroupMax_def, h]

theorem specGap_eq_of_eq {σ : ℕ → ℝ} {i j : ℕ} (h : σ i = σ j) : specGap σ i = specGap σ j := by
  simp only [specGap_def, specGroupMin_eq_of_eq h, specGroupMax_eq_of_eq h]

theorem specGroupMax_le_of_le_specGroupMax {σ : ℕ → ℝ} (hanti : Antitone σ)
    (hlim : Filter.Tendsto σ Filter.atTop (nhds 0)) {k j : ℕ} (hk : 0 < σ k)
    (hj : j ≤ specGroupMax σ k) : specGroupMax σ j ≤ specGroupMax σ k := by
  have hσjk : σ k ≤ σ j := (apply_specGroupMax hlim hk).symm.trans_le (hanti hj)
  rcases hσjk.eq_or_lt with heq | hlt
  · rw [specGroupMax_eq_of_eq heq.symm]
  · refine le_trans ?_ (le_specGroupMax hlim hk)
    by_contra! hgt
    have hσ_eq := apply_specGroupMax hlim (hk.trans hlt)
    have hcontra : σ (specGroupMax σ j) ≤ σ k := hanti hgt.le
    linarith

theorem specMaxMult_specGroupMax {σ : ℕ → ℝ} (hanti : Antitone σ)
    (hlim : Filter.Tendsto σ Filter.atTop (nhds 0)) {k : ℕ} (hk : 0 < σ k) :
    specMaxMult σ (specGroupMax σ k) = specMaxMult σ k := by
  simp only [specMaxMult_def]; congr 1
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_)
    (Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right (le_specGroupMax hlim hk) 1)))
  rcases le_or_gt j k with hjk | hkj
  · exact Finset.le_sup (f := fun l ↦ specGroupMax σ l - specGroupMin σ l)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
  · have hj_eq : σ j = σ k := (specGroup_eq_iff hanti hlim hk).mpr
      ⟨(specGroupMin_le σ k).trans hkj.le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
    rw [specGroupMax_eq_of_eq hj_eq, specGroupMin_eq_of_eq hj_eq]
    exact Finset.le_sup (f := fun l ↦ specGroupMax σ l - specGroupMin σ l)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))

theorem specGap_pos {σ : ℕ → ℝ} (hanti : Antitone σ) (hnonneg : ∀ k, 0 ≤ σ k)
    (hlim : Filter.Tendsto σ Filter.atTop (nhds 0)) {j : ℕ} (hj : 0 < σ j) : 0 < specGap σ j := by
  have hmax_lt : σ (specGroupMax σ j + 1) < σ (specGroupMax σ j) :=
    lt_of_le_of_ne (hanti (Nat.le_succ _)) fun h ↦ by
      have := le_specGroupMax_of_eq hlim hj (h.trans (apply_specGroupMax hlim hj)); omega
  have hright : 0 < σ (specGroupMax σ j) ^ 2 - σ (specGroupMax σ j + 1) ^ 2 := by
    have := pow_lt_pow_left₀ hmax_lt (hnonneg _) two_ne_zero; linarith
  rw [specGap_def]; split_ifs
  · exact hright
  · refine lt_min hright ?_
    have hmin_lt : σ (specGroupMin σ j) < σ (specGroupMin σ j - 1) :=
      lt_of_le_of_ne (hanti (Nat.sub_le _ 1)) fun h ↦ by
        have := le_specGroupMin_of_eq (h.symm.trans (apply_specGroupMin σ j)); omega
    have := pow_lt_pow_left₀ hmin_lt (hnonneg _) two_ne_zero; linarith

theorem specGap_le_sq {σ : ℕ → ℝ} (hlim : Filter.Tendsto σ Filter.atTop (nhds 0))
    {j : ℕ} (hj : 0 < σ j) : specGap σ j ≤ σ j ^ 2 := by
  have h1 : σ (specGroupMax σ j) ^ 2 - σ (specGroupMax σ j + 1) ^ 2 ≤ σ j ^ 2 := by
    rw [apply_specGroupMax hlim hj]; linarith [sq_nonneg (σ (specGroupMax σ j + 1))]
  rw [specGap_def]; split_ifs
  · exact h1
  · exact (min_le_left _ _).trans h1

theorem specGap_le_abs_sq_sub {σ : ℕ → ℝ} (hanti : Antitone σ) (hnonneg : ∀ k, 0 ≤ σ k)
    (hlim : Filter.Tendsto σ Filter.atTop (nhds 0)) {i j : ℕ} (hj : 0 < σ j)
    (hi : i ∉ Set.Icc (specGroupMin σ j) (specGroupMax σ j)) :
    specGap σ j ≤ |σ i ^ 2 - σ j ^ 2| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hlt | hgt
  · have hmin0 : specGroupMin σ j ≠ 0 := by omega
    have hσle : σ j ≤ σ (specGroupMin σ j - 1) := by
      rw [← apply_specGroupMin σ j]; exact hanti (Nat.sub_le _ 1)
    have hsq1 := pow_le_pow_left₀ hj.le hσle 2
    have hsq2 := pow_le_pow_left₀ (hj.le.trans hσle) (hanti (by omega : i ≤ specGroupMin σ j - 1)) 2
    have hgap : specGap σ j ≤ σ (specGroupMin σ j - 1) ^ 2 - σ (specGroupMin σ j) ^ 2 := by
      rw [specGap_def]; split_ifs
      · contradiction
      · exact min_le_right _ _
    rw [apply_specGroupMin σ j] at hgap
    exact hgap.trans (le_trans (by linarith) (le_abs_self _))
  · have _hσle : σ (specGroupMax σ j + 1) ≤ σ j := by
      rw [← apply_specGroupMax hlim hj]; exact hanti (Nat.le_succ _)
    have hsq2 := pow_le_pow_left₀ (hnonneg i) (hanti hgt) 2
    have hgap : specGap σ j ≤ σ (specGroupMax σ j) ^ 2 - σ (specGroupMax σ j + 1) ^ 2 := by
      rw [specGap_def]; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    rw [apply_specGroupMax hlim hj] at hgap
    calc specGap σ j ≤ σ j ^ 2 - σ (specGroupMax σ j + 1) ^ 2 := hgap
      _ ≤ σ j ^ 2 - σ i ^ 2 := by linarith
      _ ≤ |σ i ^ 2 - σ j ^ 2| := by rw [abs_sub_comm]; exact le_abs_self _

theorem specMaxMult_pos (σ : ℕ → ℝ) (i : ℕ) : 0 < specMaxMult σ i := by
  rw [specMaxMult_def]; omega

theorem specMaxMult_mono (σ : ℕ → ℝ) : Monotone (specMaxMult σ) := fun _ _ hab ↦ by
  simp only [specMaxMult_def]
  exact Nat.add_le_add_left (Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))) 1

theorem belowSpectralCutoff_mono {σ : ℕ → ℝ} {C_K : ℝ} {m k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (hcut : BelowSpectralCutoff σ C_K m k₂) : BelowSpectralCutoff σ C_K m k₁ :=
  fun i hi ↦ hcut i (hi.trans h)

/-- Closure of `BelowSpectralCutoff` under extending to the upper end `specGroupMax σ k` of the
eigengroup of `k`. -/
theorem belowSpectralCutoff_specGroupMax {σ : ℕ → ℝ} (hanti : Antitone σ)
    (hlim : Filter.Tendsto σ Filter.atTop (nhds 0)) {C_K : ℝ} {m k : ℕ}
    (hcut : BelowSpectralCutoff σ C_K m k) : BelowSpectralCutoff σ C_K m (specGroupMax σ k) := by
  intro i hi
  rcases le_or_gt i k with hik | hki
  · exact hcut i hik
  · have hk := hcut k le_rfl
    have heq : σ i = σ k :=
      (specGroup_eq_iff hanti hlim hk.1).mpr ⟨(specGroupMin_le σ k).trans hki.le, hi⟩
    have hM : specMaxMult σ i = specMaxMult σ k := by
      refine le_antisymm ?_ (specMaxMult_mono σ hki.le)
      rw [← specMaxMult_specGroupMax hanti hlim hk.1]
      exact specMaxMult_mono σ hi
    simpa only [heq, specGap_eq_of_eq heq, hM] using hk

/-- For every index `j` below the cutoff $J_m$, $\tilde{\sigma}_{jm}^2 > \sigma_j^2 / 2$. -/
theorem sq_quadratureSingularValue_gt_half_sq {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)) C_K m j) :
    ((fredholmOp κ hκ).singularValue j : ℝ) ^ 2 / 2 < quadSingVal κ m j ^ 2 := by
  let σ : ℕ → ℝ := fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hj := hcut j le_rfl
  have hgap_le := specGap_le_sq hlim hj.1
  have hlt1 : 2 * C_K ^ 2 / (3 * specGap σ j * (m : ℝ) ^ 2) < 1 := (le_max_left _ _).trans_lt hj.2.2
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgp : 0 < specGap σ j := hj.2.1
  have hlt_gap : C_K ^ 2 / (3 * (m : ℝ) ^ 2) < specGap σ j / 2 := by
    rw [div_lt_one (by positivity)] at hlt1
    exact (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
  have hdiff := (le_abs_self _).trans (abs_sq_singularValue_sub_quadSingVal_sq_le κ hκ hm j)
  linarith

/-- For every index `j` below the cutoff $J_m$, $\tilde{\sigma}_{jm} > 0$. -/
theorem quadratureSingularValue_pos_of_belowSpectralCutoff {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)) C_K m j) :
    0 < quadSingVal κ m j := by
  have hsq := sq_quadratureSingularValue_gt_half_sq hκ hm hcut
  have hpos : 0 < quadSingVal κ m j ^ 2 := by linarith [sq_pos_of_pos (hcut j le_rfl).1]
  exact lt_of_not_ge fun hle ↦ by
    have h0 : quadSingVal κ m j = 0 := le_antisymm hle (quadSingVal_nonneg κ m j)
    rw [h0] at hpos; norm_num at hpos

/-- Every 0-based index `j` satisfying `BelowSpectralCutoff` is strictly less than `m`. -/
theorem lt_of_belowSpectralCutoff {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)) C_K m j) :
    j < m := by
  by_contra! hge
  have hzero : quadSingVal κ m j = 0 := by
    rw [quadSingVal_def]
    have h0 : (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (quadratureMatrix κ m)).singularValue j = 0 := by
      refine singularValue_eq_zero_of_rank_domain_le _ ?_
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hge
    simp [h0]
  linarith [quadratureSingularValue_pos_of_belowSpectralCutoff hκ hm hcut]

private lemma bddAbove_approxCutoffSet_fredholmOp {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m : ℕ} (hm : 1 ≤ m) :
    let σ : ℕ → ℝ := fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)
    BddAbove {k : ℕ | ∀ i < k, 0 < σ i ∧ 0 < specGap σ i ∧
      max (2 * C_K ^ 2 / (3 * specGap σ i * (m : ℝ) ^ 2))
        (10 * (specMaxMult σ i : ℝ) * C_K ^ 3 / (specGap σ i * σ i * (m : ℝ) ^ 2)) < 1} := by
  intro σ
  refine ⟨m, fun k hk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le m
  · have hcut : BelowSpectralCutoff σ C_K m (k - 1) := fun i hi ↦ hk i (by omega)
    have hlt := lt_of_belowSpectralCutoff hκ hm hcut
    omega

/-- For $m \ge 1$, the spectral cutoff count $J_m$ (`\eqref{jm}`) satisfies $J_m \le m$. -/
theorem approxCutoffCount_fredholmOp_le {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m : ℕ} (hm : 1 ≤ m) :
    approxCutoffCount (fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)) C_K m ≤ m := by
  rw [approxCutoffCount_def]
  refine csSup_le ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩ fun k hk ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le m
  · have hcut : BelowSpectralCutoff (fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ))
        C_K m (k - 1) := fun i hi ↦ hk i (by omega)
    have hlt := lt_of_belowSpectralCutoff hκ hm hcut
    omega

/-- Equivalence between `k + 1 ≤ J_m` and `BelowSpectralCutoff` at 0-based index `k` for
$m \ge 1$. -/
theorem succ_le_approxCutoffCount_fredholmOp_iff {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m k : ℕ} (hm : 1 ≤ m) :
    let σ : ℕ → ℝ := fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)
    k + 1 ≤ approxCutoffCount σ C_K m ↔ BelowSpectralCutoff σ C_K m k := by
  intro σ
  have hbdd := bddAbove_approxCutoffSet_fredholmOp hκ hm
  rw [approxCutoffCount_def]
  constructor
  · intro hle i hi
    have hmem := Nat.sSup_mem (s := {l : ℕ | ∀ i < l, 0 < σ i ∧ 0 < specGap σ i ∧
      max (2 * C_K ^ 2 / (3 * specGap σ i * (m : ℝ) ^ 2))
        (10 * (specMaxMult σ i : ℝ) * C_K ^ 3 / (specGap σ i * σ i * (m : ℝ) ^ 2)) < 1})
      ⟨0, fun _ h0 ↦ (Nat.not_lt_zero _ h0).elim⟩ hbdd
    exact hmem i (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hi) hle)
  · intro hcut
    exact le_csSup hbdd fun i hi ↦ hcut i (Nat.lt_succ_iff.mp hi)

/-- Equivalence between `k ≤ J_m` (for 1-based mode count `1 ≤ k`) and `BelowSpectralCutoff` at
`k - 1`. -/
theorem le_approxCutoffCount_fredholmOp_iff {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let σ : ℕ → ℝ := fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)
    k ≤ approxCutoffCount σ C_K m ↔ BelowSpectralCutoff σ C_K m (k - 1) := by
  intro σ
  conv_lhs => rw [show k = (k - 1) + 1 by omega]
  exact succ_le_approxCutoffCount_fredholmOp_iff hκ hm

/-- When $J_m \ge 1$, $J_m$ is the upper boundary of an entire singular-value multiplicity group
(`coarse.tex` L381: $J_m = \psi_+(j')$ in 1-based indexing). -/
theorem approxCutoffCount_fredholmOp_eq_specGroupMax_add_one {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m : ℕ} (hm : 1 ≤ m)
    (hpos : 1 ≤ approxCutoffCount (fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)) C_K m) :
    let σ : ℕ → ℝ := fun i ↦ ((fredholmOp κ hκ).singularValue i : ℝ)
    approxCutoffCount σ C_K m = specGroupMax σ (approxCutoffCount σ C_K m - 1) + 1 := by
  intro σ
  let J := approxCutoffCount σ C_K m
  change J = specGroupMax σ (J - 1) + 1
  have h1 : 1 ≤ J := hpos
  have hanti : Antitone σ := fun _ _ hab ↦ NNReal.coe_le_coe.mpr
    ((fredholmOp κ hκ).antitone_singularValue hab)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hcut : BelowSpectralCutoff σ C_K m (J - 1) :=
    (le_approxCutoffCount_fredholmOp_iff hκ hm hpos).mp le_rfl
  have hcut_max : BelowSpectralCutoff σ C_K m (specGroupMax σ (J - 1)) :=
    belowSpectralCutoff_specGroupMax hanti hlim hcut
  have hle1 : specGroupMax σ (J - 1) + 1 ≤ J :=
    (succ_le_approxCutoffCount_fredholmOp_iff hκ hm).mpr hcut_max
  have hle2 : J - 1 ≤ specGroupMax σ (J - 1) := le_specGroupMax hlim (hcut (J - 1) le_rfl).1
  omega

theorem BelowSpectralCutoff.apply {σ : ℕ → ℝ} {C_K : ℝ} {m k : ℕ}
    (h : BelowSpectralCutoff σ C_K m k) (i : ℕ) (hi : i ≤ k) :
    0 < σ i ∧ 0 < specGap σ i ∧
      max (2 * C_K ^ 2 / (3 * specGap σ i * (m : ℝ) ^ 2))
        (10 * (specMaxMult σ i : ℝ) * C_K ^ 3 / (specGap σ i * σ i * (m : ℝ) ^ 2)) < 1 :=
  h i hi

/-! ### Orthogonal Projections onto Subspaces Spanned by Indexed Families -/

section SpanProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed subspace spanned by `{v i : i ∈ I}` for an indexed sequence `v : ℕ → E`. -/
def spanSubspace (v : ℕ → E) (I : Set ℕ) : Submodule ℝ E :=
  (Submodule.span ℝ (v '' I)).topologicalClosure

theorem spanSubspace_def (v : ℕ → E) (I : Set ℕ) :
    spanSubspace v I = (Submodule.span ℝ (v '' I)).topologicalClosure := by rfl

instance instCompleteSpaceSpanSubspace [CompleteSpace E] (v : ℕ → E) (I : Set ℕ) :
    CompleteSpace (spanSubspace v I) := by
  rw [spanSubspace_def]; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe

@[simp] theorem spanSubspace_coe_hilbertBasis (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) :
    spanSubspace (b : ℕ → E) I = eigenSubspace b I := by
  rw [spanSubspace_def, eigenSubspace_def]

variable [CompleteSpace E]

/-- Orthogonal projection onto `spanSubspace v I`, viewed as a continuous linear endomorphism. -/
def spanProj (v : ℕ → E) (I : Set ℕ) : E →L[ℝ] E :=
  (spanSubspace v I).subtypeL.comp (spanSubspace v I).orthogonalProjectionOnto

theorem spanProj_def (v : ℕ → E) (I : Set ℕ) :
    spanProj v I =
      (spanSubspace v I).subtypeL.comp (spanSubspace v I).orthogonalProjectionOnto := by rfl

theorem spanProj_eq_starProjection (v : ℕ → E) (I : Set ℕ) :
    spanProj v I = (spanSubspace v I).starProjection := by rfl

@[simp] theorem spanProj_coe_hilbertBasis (b : HilbertBasis ℕ ℝ E) (I : Set ℕ) :
    spanProj (b : ℕ → E) I = eigenProj b I := by
  ext x
  rw [spanProj_eq_starProjection, eigenProj_eq_starProjection]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · rw [← spanSubspace_coe_hilbertBasis]
    exact (spanSubspace (b : ℕ → E) I).starProjection_apply_mem x
  · intro y hy
    rw [← spanSubspace_coe_hilbertBasis] at hy
    exact (spanSubspace (b : ℕ → E) I).starProjection_inner_eq_zero x y hy

theorem spanProj_apply_of_mem (v : ℕ → E) {I : Set ℕ} {i : ℕ} (hi : i ∈ I) :
    spanProj v I (v i) = v i := by
  rw [spanProj_eq_starProjection, Submodule.starProjection_eq_self_iff, spanSubspace_def]
  exact (Submodule.span ℝ (v '' I)).le_topologicalClosure (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem spanProj_apply_of_notMem {v : ℕ → E} (hv : Orthonormal ℝ v) {I : Set ℕ} {i : ℕ}
    (hi : i ∉ I) : spanProj v I (v i) = 0 := by
  rw [spanProj_eq_starProjection, Submodule.starProjection_apply_eq_zero_iff]
  have hmem : v i ∈ (Submodule.span ℝ (v '' I))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun w _ ↦ ⟪w, v i⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [inner_smul_left, starRingEnd_apply, star_trivial, hx, mul_zero]) hu
    rintro _ ⟨j, hj, rfl⟩
    exact hv.inner_eq_zero fun hji ↦ hi (hji ▸ hj)
  rwa [spanSubspace_def, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.orthogonal_orthogonal]

/-- Finite-interval orthogonal projection onto an orthonormal family equals the truncated Fourier
sum $\sum_{i \in [a, b]} \langle v_i, x \rangle v_i$. -/
theorem spanProj_Icc_eq_sum {v : ℕ → E} (hv : Orthonormal ℝ v) (a b : ℕ) (x : E) :
    spanProj v (Set.Icc a b) x = ∑ i ∈ Finset.Icc a b, ⟪v i, x⟫_ℝ • v i := by
  have hmem : ∑ i ∈ Finset.Icc a b, ⟪v i, x⟫_ℝ • v i ∈ spanSubspace v (Set.Icc a b) := by
    rw [spanSubspace_def]
    refine Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i hi ↦ ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Icc.mp hi, rfl⟩)
  have horth : ∀ y ∈ spanSubspace v (Set.Icc a b),
      ⟪x - ∑ i ∈ Finset.Icc a b, ⟪v i, x⟫_ℝ • v i, y⟫_ℝ = 0 := by
    intro y hy
    have hcl : spanSubspace v (Set.Icc a b) = Submodule.span ℝ (v '' Set.Icc a b) := by
      have : FiniteDimensional ℝ (Submodule.span ℝ (v '' Set.Icc a b)) :=
        FiniteDimensional.span_of_finite ℝ ((Set.finite_Icc a b).image v)
      rw [spanSubspace_def]
      exact (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
    rw [hcl] at hy
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
    rintro _ ⟨i, hi, rfl⟩
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single i]
    · rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hv.1 i,
        one_pow, mul_one, real_inner_comm, sub_self]
    · intro l _ hli
      rw [inner_smul_left, starRingEnd_apply, star_trivial, hv.inner_eq_zero hli, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr hi) hnot
  rw [spanProj_eq_starProjection]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth

/-- Pythagorean identity `‖x - spanProj v I x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, spanProj v I x⟫_ℝ`. -/
theorem norm_sub_spanProj_sq_eq (v : ℕ → E) (I : Set ℕ) (x : E) :
    ‖x - spanProj v I x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, spanProj v I x⟫_ℝ := by
  have horth : ⟪x - spanProj v I x, spanProj v I x⟫_ℝ = 0 := by
    rw [spanProj_eq_starProjection]
    exact (spanSubspace v I).starProjection_inner_eq_zero x _
      ((spanSubspace v I).starProjection_apply_mem x)
  have hpyth : ‖x‖ ^ 2 = ‖x - spanProj v I x‖ ^ 2 + ‖spanProj v I x‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel x (spanProj v I x)]
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hinner : ⟪x, spanProj v I x⟫_ℝ = ‖spanProj v I x‖ ^ 2 := by
    calc ⟪x, spanProj v I x⟫_ℝ
        = ⟪(x - spanProj v I x) + spanProj v I x, spanProj v I x⟫_ℝ := by rw [sub_add_cancel]
      _ = ⟪x - spanProj v I x, spanProj v I x⟫_ℝ + ⟪spanProj v I x, spanProj v I x⟫_ℝ :=
          inner_add_left _ _ _
      _ = ‖spanProj v I x‖ ^ 2 := by rw [horth, zero_add, real_inner_self_eq_norm_sq]
  linarith

theorem inner_spanProj_le_norm_sq (v : ℕ → E) (I : Set ℕ) (x : E) :
    ⟪x, spanProj v I x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  have := norm_sub_spanProj_sq_eq v I x
  linarith [sq_nonneg ‖x - spanProj v I x‖]

omit [CompleteSpace E] in
private lemma inner_eq_of_hasSum_orthonormal {v : ℕ → E} (hv : Orthonormal ℝ v) {c : ℕ → ℝ}
    {z : E} (hz : HasSum (fun j ↦ c j • v j) z) (i : ℕ) : ⟪v i, z⟫_ℝ = c i := by
  have hmap : HasSum (fun j ↦ ⟪v i, c j • v j⟫_ℝ) ⟪v i, z⟫_ℝ := hz.mapL (innerSL ℝ (v i))
  have hite : (fun j ↦ ⟪v i, c j • v j⟫_ℝ) = fun j ↦ if j = i then c i else 0 := by
    ext j
    rw [inner_smul_right]
    by_cases hji : j = i
    · subst hji; simp [hv.1 j]
    · rw [hv.inner_eq_zero (Ne.symm hji), mul_zero, ite_eq_right_iff.mpr fun h ↦ (hji h).elim]
  rw [hite] at hmap
  exact hmap.unique (hasSum_ite_eq i (c i))

omit [CompleteSpace E] in
private lemma hasSum_sq_of_hasSum_orthonormal {v : ℕ → E} (hv : Orthonormal ℝ v) {c : ℕ → ℝ}
    {z : E} (hz : HasSum (fun j ↦ c j • v j) z) : HasSum (fun j ↦ (c j) ^ 2) (‖z‖ ^ 2) := by
  have hmap : HasSum (fun j ↦ ⟪z, c j • v j⟫_ℝ) ⟪z, z⟫_ℝ := hz.mapL (innerSL ℝ z)
  rw [real_inner_self_eq_norm_sq] at hmap
  refine hmap.congr_fun fun j ↦ ?_
  rw [inner_smul_right, real_inner_comm, inner_eq_of_hasSum_orthonormal hv hz j, sq]

theorem inner_spanProj_eq_tsum_of_hasSum {v : ℕ → E} (hv : Orthonormal ℝ v) (I : Set ℕ)
    {w : E} (hw : HasSum (fun i ↦ ⟪v i, w⟫_ℝ • v i) w) :
    ⟪w, spanProj v I w⟫_ℝ = ∑' i : I, ⟪w, v i⟫_ℝ ^ 2 := by
  classical
  have hmap : HasSum (fun i : ℕ ↦ ⟪w, spanProj v I (⟪v i, w⟫_ℝ • v i)⟫_ℝ)
      ⟪w, spanProj v I w⟫_ℝ := hw.mapL ((innerSL ℝ w).comp (spanProj v I))
  have hterm : ∀ i : ℕ, ⟪w, spanProj v I (⟪v i, w⟫_ℝ • v i)⟫_ℝ =
      I.indicator (fun j ↦ ⟪w, v j⟫_ℝ ^ 2) i := fun i ↦ by
    rw [map_smul, inner_smul_right]
    by_cases hi : i ∈ I
    · rw [spanProj_apply_of_mem v hi, Set.indicator_of_mem hi, real_inner_comm, sq]
    · rw [spanProj_apply_of_notMem hv hi, Set.indicator_of_notMem hi, inner_zero_right, mul_zero]
  have hind : HasSum (I.indicator fun j ↦ ⟪w, v j⟫_ℝ ^ 2) ⟪w, spanProj v I w⟫_ℝ :=
    hmap.congr_fun fun i ↦ (hterm i).symm
  exact (hasSum_subtype_iff_indicator.mpr hind).tsum_eq.symm

/-- Spectral-gap lower bound on `⟪w, spanProj v I w⟫_ℝ` for any vector `w` admitting an expansion
along an orthonormal eigenfamily `v` of `T`. -/
theorem inner_spanProj_ge_of_spectral_gap (T : E →L[ℝ] E) {v : ℕ → E} (hv : Orthonormal ℝ v)
    (μ : ℕ → ℝ) (hT_eig : ∀ i, T (v i) = μ i • v i) {r c ε : ℝ} (hc : 0 < c)
    {I : Set ℕ} (hgap : ∀ i ∉ I, c ≤ |μ i - r|) {w : E}
    (hw : HasSum (fun i ↦ ⟪v i, w⟫_ℝ • v i) w) (_hε : 0 ≤ ε) (hw_approx : ‖T w - r • w‖ ≤ ε) :
    ‖w‖ ^ 2 - ε ^ 2 / c ^ 2 ≤ ⟪w, spanProj v I w⟫_ℝ := by
  classical
  have hw_parse : HasSum (fun i : ℕ ↦ ⟪w, v i⟫_ℝ ^ 2) (‖w‖ ^ 2) := by
    refine (hasSum_sq_of_hasSum_orthonormal hv hw).congr_fun fun i ↦ ?_
    rw [real_inner_comm]
  have hw_sum : Summable (fun i : ℕ ↦ ⟪w, v i⟫_ℝ ^ 2) := hw_parse.summable
  have hsplit : (∑' i : I, ⟪w, v i⟫_ℝ ^ 2) + ∑' i : (Iᶜ : Set ℕ), ⟪w, v i⟫_ℝ ^ 2 =
      ∑' i : ℕ, ⟪w, v i⟫_ℝ ^ 2 := hw_sum.tsum_subtype_add_tsum_subtype_compl I
  have hTw_exp : HasSum (fun i : ℕ ↦ ((μ i - r) * ⟪v i, w⟫_ℝ) • v i) (T w - r • w) := by
    have hmap := hw.mapL (T - r • ContinuousLinearMap.id ℝ E)
    have hval : (T - r • ContinuousLinearMap.id ℝ E) w = T w - r • w := by simp
    rw [hval] at hmap
    refine hmap.congr_fun fun i ↦ ?_
    rw [sub_mul, sub_smul]
    simp [hT_eig i, smul_sub, smul_smul, mul_comm]
  have hparse_Tw : HasSum (fun i : ℕ ↦ (μ i - r) ^ 2 * ⟪w, v i⟫_ℝ ^ 2) (‖T w - r • w‖ ^ 2) := by
    refine (hasSum_sq_of_hasSum_orthonormal hv hTw_exp).congr_fun fun i ↦ ?_
    rw [mul_pow, real_inner_comm]
  have hTw_le : ‖T w - r • w‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_approx 2
  have hcompl_mul : c ^ 2 * ∑' i : (Iᶜ : Set ℕ), ⟪w, v i⟫_ℝ ^ 2 ≤ ‖T w - r • w‖ ^ 2 := by
    have hsub_sum : HasSum (fun i : (Iᶜ : Set ℕ) ↦ c ^ 2 * ⟪w, v i⟫_ℝ ^ 2)
        (c ^ 2 * ∑' i : (Iᶜ : Set ℕ), ⟪w, v i⟫_ℝ ^ 2) :=
      ((hw_sum.subtype (· ∈ Iᶜ)).hasSum).mul_left (c ^ 2)
    have hind_has : HasSum (Iᶜ.indicator fun i ↦ (μ i - r) ^ 2 * ⟪w, v i⟫_ℝ ^ 2)
        (∑' i : (Iᶜ : Set ℕ), (μ i - r) ^ 2 * ⟪w, v i⟫_ℝ ^ 2) :=
      hasSum_subtype_iff_indicator.mp (hparse_Tw.summable.subtype (· ∈ Iᶜ)).hasSum
    have hle_compl : c ^ 2 * ∑' i : (Iᶜ : Set ℕ), ⟪w, v i⟫_ℝ ^ 2 ≤
        ∑' i : (Iᶜ : Set ℕ), (μ i - r) ^ 2 * ⟪w, v i⟫_ℝ ^ 2 := by
      refine hasSum_le (fun i ↦ ?_) hsub_sum (hparse_Tw.summable.subtype (· ∈ Iᶜ)).hasSum
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (μ i - r)]
      exact pow_le_pow_left₀ hc.le (hgap i i.2) 2
    have hle_full : ∑' i : (Iᶜ : Set ℕ), (μ i - r) ^ 2 * ⟪w, v i⟫_ℝ ^ 2 ≤ ‖T w - r • w‖ ^ 2 := by
      refine hasSum_le (fun i ↦ ?_) hind_has hparse_Tw
      by_cases hi : i ∈ Iᶜ
      · rw [Set.indicator_of_mem hi]
      · rw [Set.indicator_of_notMem hi]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact hle_compl.trans hle_full
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hcompl_bound : ∑' i : (Iᶜ : Set ℕ), ⟪w, v i⟫_ℝ ^ 2 ≤ ε ^ 2 / c ^ 2 := by
    rw [le_div_iff₀ hc2, mul_comm]; exact hcompl_mul.trans hTw_le
  rw [inner_spanProj_eq_tsum_of_hasSum hv I hw]
  linarith [hsplit, hw_parse.tsum_eq]

theorem norm_sub_spanProj_sq_le_of_spectral_gap (T : E →L[ℝ] E) {v : ℕ → E}
    (hv : Orthonormal ℝ v) (μ : ℕ → ℝ) (hT_eig : ∀ i, T (v i) = μ i • v i) {r c ε : ℝ}
    (hc : 0 < c) {I : Set ℕ} (hgap : ∀ i ∉ I, c ≤ |μ i - r|) {w : E}
    (hw : HasSum (fun i ↦ ⟪v i, w⟫_ℝ • v i) w) (_hε : 0 ≤ ε) (hw_approx : ‖T w - r • w‖ ≤ ε) :
    ‖w - spanProj v I w‖ ^ 2 ≤ ε ^ 2 / c ^ 2 := by
  have hε_nn : 0 ≤ ε := (norm_nonneg _).trans hw_approx
  have h := inner_spanProj_ge_of_spectral_gap T hv μ hT_eig hc hgap hw hε_nn hw_approx
  rw [norm_sub_spanProj_sq_eq]
  linarith

end SpanProj

/-! ### Right-Singular Eigenfamily Predicate on $L^2([0, 1])$ -/

section RightSingularDef

/-- An $\mathbb{N}$-indexed right-singular eigenfamily of a bounded operator $K$ on $L^2([0, 1])$:
an orthonormal sequence $(v_i)_{i \in \mathbb{N}}$ of eigenvectors of $K^* K$ with eigenvalues
$(\sigma_i(K)^2)_{i \in \mathbb{N}}$ that expands every vector in $(\ker K)^\perp$. -/
def IsRightSingularFamily
    (K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)
    (v : ℕ → Lp ℝ 2 unitIccMeasure) : Prop :=
  Orthonormal ℝ v ∧
    (∀ i : ℕ, (K.adjoint.comp K) (v i) = (K.singularValue i : ℝ) ^ 2 • v i) ∧
    ∀ x ∈ (LinearMap.ker (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ,
      HasSum (fun i : ℕ ↦ ⟪v i, x⟫_ℝ • v i) x

@[simp] theorem isRightSingularFamily_iff
    (K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)
    (v : ℕ → Lp ℝ 2 unitIccMeasure) :
    IsRightSingularFamily K v ↔
      Orthonormal ℝ v ∧
        (∀ i : ℕ, (K.adjoint.comp K) (v i) = (K.singularValue i : ℝ) ^ 2 • v i) ∧
        ∀ x ∈ (LinearMap.ker (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ,
          HasSum (fun i : ℕ ↦ ⟪v i, x⟫_ℝ • v i) x := by rfl

theorem IsRightSingularFamily.orthonormal
    {K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure}
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily K v) : Orthonormal ℝ v :=
  hv.1

theorem IsRightSingularFamily.adjoint_comp_apply
    {K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure}
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily K v) (i : ℕ) :
    (K.adjoint.comp K) (v i) = (K.singularValue i : ℝ) ^ 2 • v i :=
  hv.2.1 i

theorem IsRightSingularFamily.hasSum_of_mem_ker_orthogonal
    {K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure}
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily K v)
    {x : Lp ℝ 2 unitIccMeasure}
    (hx : x ∈ (LinearMap.ker (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ) :
    HasSum (fun i : ℕ ↦ ⟪v i, x⟫_ℝ • v i) x :=
  hv.2.2 x hx

/-- Every right-singular function associated with a positive singular value $\sigma_i(K) > 0$
belongs to $(\ker K)^\perp$. -/
theorem IsRightSingularFamily.mem_ker_orthogonal_of_singularValue_pos
    {K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure}
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily K v) {i : ℕ}
    (hi : 0 < (K.singularValue i : ℝ)) :
    v i ∈ (LinearMap.ker (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro h hh
  have hKh : K h = 0 := hh
  have hmul : (K.singularValue i : ℝ) ^ 2 * ⟪h, v i⟫_ℝ = 0 := by
    calc (K.singularValue i : ℝ) ^ 2 * ⟪h, v i⟫_ℝ
        = ⟪h, (K.singularValue i : ℝ) ^ 2 • v i⟫_ℝ := (inner_smul_right _ _ _).symm
      _ = ⟪h, (K.adjoint.comp K) (v i)⟫_ℝ := by rw [hv.adjoint_comp_apply i]
      _ = ⟪K h, K (v i)⟫_ℝ := by rw [comp_apply, adjoint_inner_right]
      _ = 0 := by rw [hKh, inner_zero_left]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hi.ne')

/-- Tail expansion for any $x \in (\ker K)^\perp$ along a right-singular eigenfamily. -/
theorem IsRightSingularFamily.hasSum_tail_of_mem_ker_orthogonal
    {K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure}
    {v : ℕ → Lp ℝ 2 unitIccMeasure} (hv : IsRightSingularFamily K v)
    {x : Lp ℝ 2 unitIccMeasure}
    (hx : x ∈ (LinearMap.ker (K : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ)
    (N : ℕ) :
    HasSum (fun i : ℕ ↦ ⟪v (i + N), x⟫_ℝ • v (i + N))
      (x - ∑ i ∈ Finset.range N, ⟪v i, x⟫_ℝ • v i) ∧
      HasSum (fun i : ℕ ↦ ⟪x, v (i + N)⟫_ℝ ^ 2)
        (‖x - ∑ i ∈ Finset.range N, ⟪v i, x⟫_ℝ • v i‖ ^ 2) := by
  have htail : HasSum (fun i : ℕ ↦ ⟪v (i + N), x⟫_ℝ • v (i + N))
      (x - ∑ i ∈ Finset.range N, ⟪v i, x⟫_ℝ • v i) :=
    (hasSum_nat_add_iff' (f := fun i : ℕ ↦ ⟪v i, x⟫_ℝ • v i) N).mpr
      (hv.hasSum_of_mem_ker_orthogonal hx)
  have horth_shift : Orthonormal ℝ (fun i : ℕ ↦ v (i + N)) :=
    hv.orthonormal.comp (fun i ↦ i + N) (fun _ _ h ↦ Nat.add_right_cancel h)
  have hsq := hasSum_sq_of_hasSum_orthonormal horth_shift htail
  exact ⟨htail, hsq.congr_fun fun i ↦ by rw [real_inner_comm]⟩

/-- Any Hilbert basis of $L^2([0, 1])$ diagonalizing $K^* K$ with eigenvalues $\sigma_i(K)^2$
is a right-singular family of $K$. -/
theorem isRightSingularFamily_of_hilbertBasis
    (K : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIccMeasure))
    (hb : ∀ i : ℕ, (K.adjoint.comp K) (b i) = (K.singularValue i : ℝ) ^ 2 • b i) :
    IsRightSingularFamily K b := by
  refine ⟨b.orthonormal, hb, fun x _ ↦ ?_⟩
  simpa only [b.repr_apply_apply] using b.hasSum_repr x

end RightSingularDef

end Papers.arxiv_2401_16250
