module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2411_04000.WeightSequences
public import Papers.arxiv_2411_04000.WeightedBohrRogosinski

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Specializations and Errata Witnesses for Weighted Bohr--Rogosinski Inequalities

This module formalizes under standard Lean axioms the minimal-root existence lemma, the five
concrete weight-sequence specializations together with their sharpness theorems, and the
counterexamples witnessing the omitted $\mu(r)$ prefactors from Subsection 2.2 of Ahammed and
Ahamed, *The Bohr radius for operator valued functions on simply connected domain*
(`arXiv:2411.04000v1`).

## Main declarations

- `Papers.arxiv_2411_04000.exists_minimal_root_Ico`: minimal-root existence on $[0, 1)$.
- `Papers.arxiv_2411_04000.cor_bohr_rogosinski_geom_m_one`,
  `Papers.arxiv_2411_04000.exists_cor_bohr_rogosinski_geom_m_one_gt`,
  `Papers.arxiv_2411_04000.cor_bohr_rogosinski_geom`,
  `Papers.arxiv_2411_04000.exists_cor_bohr_rogosinski_geom_gt`: geometric-weight specializations
  (both for $m = 1$, general $N \ge 1$ with polynomial root equation and for general $m$, $N = 1$)
  and their sharpness.
- `Papers.arxiv_2411_04000.cor_bohr_rogosinski_succMulGeom`,
  `Papers.arxiv_2411_04000.exists_cor_bohr_rogosinski_succMulGeom_gt`,
  `Papers.arxiv_2411_04000.cor_bohr_rogosinski_sqMulGeom`,
  `Papers.arxiv_2411_04000.exists_cor_bohr_rogosinski_sqMulGeom_gt`,
  `Papers.arxiv_2411_04000.cor_bohr_rogosinski_evenGeom`,
  `Papers.arxiv_2411_04000.exists_cor_bohr_rogosinski_evenGeom_gt`,
  `Papers.arxiv_2411_04000.cor_bohr_rogosinski_evenPower`,
  `Papers.arxiv_2411_04000.exists_cor_bohr_rogosinski_evenPower_gt`,
  `Papers.arxiv_2411_04000.cor_bohr_rogosinski_oddGeom`,
  `Papers.arxiv_2411_04000.exists_cor_bohr_rogosinski_oddGeom_gt`,
  `Papers.arxiv_2411_04000.cor_bohr_rogosinski_oddPower`,
  `Papers.arxiv_2411_04000.exists_cor_bohr_rogosinski_oddPower_gt`: sharp specializations to
  derivative-weighted, square-weighted, even-power, and odd-power weight sequences and their
  companion sharpness witnesses.
- `Papers.arxiv_2411_04000.exists_unweighted_sqMulGeom_gt_one`,
  `Papers.arxiv_2411_04000.exists_unweighted_evenPower_gt_one`: explicit counterexamples showing
  that omitting the $\mu(r)$ prefactor violates the inequality strictly below the minimal root.

## Source correspondence

- Corollaries in Subsection 2.2 (`main.tex` lines 543--652):
  `cor_bohr_rogosinski_geom_m_one`, `exists_cor_bohr_rogosinski_geom_m_one_gt`,
  `cor_bohr_rogosinski_geom`, `exists_cor_bohr_rogosinski_geom_gt`,
  `cor_bohr_rogosinski_succMulGeom`, `exists_cor_bohr_rogosinski_succMulGeom_gt`,
  `cor_bohr_rogosinski_sqMulGeom`, `exists_cor_bohr_rogosinski_sqMulGeom_gt`,
  `cor_bohr_rogosinski_evenGeom`, `exists_cor_bohr_rogosinski_evenGeom_gt`,
  `cor_bohr_rogosinski_evenPower`, `exists_cor_bohr_rogosinski_evenPower_gt`,
  `cor_bohr_rogosinski_oddGeom`, `exists_cor_bohr_rogosinski_oddGeom_gt`,
  `cor_bohr_rogosinski_oddPower`, `exists_cor_bohr_rogosinski_oddPower_gt`, and counterexamples
  `exists_unweighted_sqMulGeom_gt_one`, `exists_unweighted_evenPower_gt_one`.

## Formalization Notes

- In the third and fourth corollaries of Subsection 2.2 (`main.tex` lines 582 and 614), the
  displayed Bohr--Rogosinski sums omit the factor $\mu(r)$ in front of the infinite series even
  though the companion root equations (`main.tex` lines 586 and 618) retain $2\mu(r)$. When
  $\mu(r) \in (0, 1)$ is small, the unweighted series exceeds $1$ strictly below the stated root;
  this is witnessed on genuine operator-valued holomorphic contractions in
  `exists_unweighted_sqMulGeom_gt_one` and `exists_unweighted_evenPower_gt_one`, while the sharp
  $\mu(r)$-weighted inequalities are proved in `cor_bohr_rogosinski_sqMulGeom`,
  `cor_bohr_rogosinski_evenGeom`, and `cor_bohr_rogosinski_evenPower`.
- In the fourth and fifth corollaries of Subsection 2.2 (`main.tex` lines 612--652), the parity
  weight sequences select even-index and odd-index coefficients whereas the displayed series write
  $\|A_n\| r^{2n}$ and $\|A_n\| r^{2n-1}$ (with off-by-one indexing $\varphi_{2n+1}(r) = r^{2n-1}$
  on line 643). Both the parity-subsequence specializations (`cor_bohr_rogosinski_evenGeom`,
  `cor_bohr_rogosinski_oddGeom`) and the full-sequence power-weight specializations
  (`cor_bohr_rogosinski_evenPower`, `cor_bohr_rogosinski_oddPower`) hold with the exact same sharp
  root equations and are proved here together with their sharpness.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Metric Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2411_04000

section Corollaries

/-- Root existence helper on `[0, 1)`: if `F` is continuous on `[0, 1)`, `0 < F 0`, and
`F r₁ ≤ 0` for some `r₁ ∈ (0, 1)`, then there exists a minimal root `R ∈ (0, r₁]` such that
`F R = 0` and `∀ r ∈ [0, R), 0 < F r`. -/
theorem exists_minimal_root_Ico {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ico 0 1))
    (hF0 : 0 < F 0) {r₁ : ℝ} (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1) (hFr₁ : F r₁ ≤ 0) :
    ∃ R ∈ Set.Ioc (0 : ℝ) r₁, F R = 0 ∧ ∀ r ∈ Set.Ico (0 : ℝ) R, 0 < F r := by
  let S : Set ℝ := {r ∈ Set.Icc (0 : ℝ) r₁ | F r ≤ 0}
  have hSne : S.Nonempty := ⟨r₁, ⟨⟨hr₁.1.le, le_rfl⟩, hFr₁⟩⟩
  have hS_closed : IsClosed S := by
    have hF_Icc : ContinuousOn F (Set.Icc 0 r₁) :=
      hF.mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr₁.2⟩)
    exact hF_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let R : ℝ := sInf S
  have hbdd : BddBelow S := ⟨0, fun r hr ↦ hr.1.1⟩
  have hR_mem : R ∈ S := hS_closed.csInf_mem hSne hbdd
  have hR_le : R ≤ r₁ := hR_mem.1.2
  have hR_pos : 0 < R := by
    rcases eq_or_lt_of_le hR_mem.1.1 with h0 | hpos
    · exfalso
      have := hR_mem.2
      rw [← h0] at this
      linarith
    · exact hpos
  have hmin : ∀ r ∈ Set.Ico (0 : ℝ) R, 0 < F r := by
    intro r hr
    by_contra hle
    push Not at hle
    have hrS : r ∈ S := ⟨⟨hr.1, hr.2.le.trans hR_le⟩, hle⟩
    have := csInf_le hbdd hrS
    linarith [hr.2]
  have hFR_eq : F R = 0 := by
    rcases lt_or_eq_of_le hR_mem.2 with hlt | heq
    · exfalso
      have hF_at : ContinuousWithinAt F (Set.Ico 0 1) R :=
        hF R ⟨hR_pos.le, hR_le.trans_lt hr₁.2⟩
      have hnhds : ∀ᶠ x in 𝓝[Set.Ico 0 1] R, F x < 0 := hF_at.eventually (gt_mem_nhds hlt)
      obtain ⟨U, hUopen, hRU, hUF⟩ := mem_nhdsWithin.mp hnhds
      have hU_mem : U ∈ 𝓝 R := hUopen.mem_nhds hRU
      have hU_lt : ∀ᶠ x in 𝓝[<] R, x ∈ U ∧ x ∈ Set.Ico (0 : ℝ) R :=
        Filter.Eventually.and (nhdsWithin_le_nhds hU_mem) (Ico_mem_nhdsLT hR_pos)
      obtain ⟨x, hxU, hx0, hxR⟩ := hU_lt.exists
      have hx_neg : F x < 0 := hUF ⟨hxU, ⟨hx0, hxR.trans (hR_le.trans_lt hr₁.2)⟩⟩
      have hx_pos := hmin x ⟨hx0, hxR⟩
      linarith
    · exact heq
  exact ⟨R, ⟨hR_pos, hR_le⟩, hFR_eq, hmin⟩

private lemma cor_bohr_rogosinski_unit_weight
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (m : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {φ ψ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ) (hφ0 : ∀ r, φ 0 r = 1)
    (hψ : ∀ k r, φ (N + k) r = ψ k r)
    {T : ℝ → ℝ} (hT : ∀ r ∈ Set.Ico (0 : ℝ) 1, weightTailSum φ N r = T r)
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R, 2 * μ r * T r ≤ p * ((1 - r ^ m) / (1 + r ^ m)))
    (hroot : p * ((1 - R ^ m) / (1 + R ^ m)) - 2 * μ R * T R = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * ψ k ‖z‖ ≤ 1 := by
  have hle := bohr_rogosinski_weighted_le_of_root hp m hN hμ_nn hw hf hbound ha₀_le hf0 hφ hR
    (fun r hr ↦ by
      rw [hT r ⟨hr.1, hr.2.trans hR.2⟩, hφ0 r, mul_one]
      exact hpos r hr)
    (by
      rw [hT R ⟨hR.1.le, hR.2⟩, hφ0 R, mul_one]
      exact hroot)
    hzR
  have hcongr : (∑' k : ℕ, ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ *
      φ (N + k) ‖z‖) =
      ∑' k : ℕ, ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * ψ k ‖z‖ :=
    tsum_congr fun k ↦ by rw [hψ k ‖z‖]
  rwa [hφ0 ‖z‖, mul_one, hcongr] at hle

private lemma exists_unit_bohr_rogosinski_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {μ : ℝ → ℝ} {φ ψ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hφ0 : φ 0 r = 1)
    (hψ : ∀ k, φ (N + k) r = ψ k r)
    (hstrict : p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * weightTailSum φ N r) :
    ∃ w : ℂ → ℂ, IsSchwarzMapOfOrder m w ∧
      ∃ f : ℂ → H →L[ℂ] H,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
        ∃ z : ℂ, ‖z‖ = r ∧
          1 < ‖f (w z)‖ ^ p +
            μ ‖z‖ * ∑' k : ℕ,
              ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * ψ k ‖z‖ := by
  have hst : p * ((1 - r ^ m) / (1 + r ^ m)) * φ 0 r < 2 * μ r * weightTailSum φ N r := by
    rwa [hφ0, mul_one]
  obtain ⟨a, ⟨ha0, ha1⟩, hrest⟩ := exists_bohr_rogosinski_weighted_gt (H := H) hm hN hφ hr hst
  obtain ⟨hf_diff, hf_bound, hgt⟩ := hrest
  rw [hφ0, mul_one] at hgt
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  let g : ℂ → H →L[ℂ] H := fun z ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : H →L[ℂ] H)
  refine ⟨fun z ↦ z ^ m, isSchwarzMapOfOrder_pow hm, g, hf_diff, hf_bound,
    ⟨(a : ℂ), ?_, by simp [g]⟩, (r : ℂ), hr_norm, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
    exact ha1
  · dsimp only
    rw [hr_norm]
    have hcongr : (∑' k : ℕ,
        ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) g 0‖ * φ (N + k) r) =
        ∑' k : ℕ, ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) g 0‖ * ψ k r :=
      tsum_congr fun k ↦ by rw [hψ k]
    rwa [← hcongr]

private lemma geom_m_one_diff_eq (p : ℝ) (μ : ℝ → ℝ) (N : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    p * ((1 - r ^ 1) / (1 + r ^ 1)) - 2 * μ r * (r ^ N / (1 - r)) =
      (p * (1 - r) ^ 2 - 2 * μ r * (1 + r) * r ^ N) / ((1 + r) * (1 - r)) := by
  have h1pr : 1 + r ≠ 0 := by linarith [hr.1]
  have h1mr : 1 - r ≠ 0 := by linarith [hr.2]
  rw [pow_one]
  field_simp [h1pr, h1mr]

/-- **Geometric-weight Bohr--Rogosinski specialization for first-order Schwarz maps**
(`φ_n(r) = r^n`, `m = 1`, general `1 ≤ N`): for `p ∈ (0, 2]`, `0 ≤ μ` on `[0, 1)`, and `R ∈ (0, 1)`
solving `p * (1 - r) ^ 2 - 2 * μ r * (1 + r) * r ^ N = 0` with non-negativity on `[0, R)`, the
weighted Bohr--Rogosinski inequality holds on `‖z‖ ≤ R`. -/
theorem cor_bohr_rogosinski_geom_m_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) {N : ℕ} (hN : 1 ≤ N)
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder 1 w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R, 0 ≤ p * (1 - r) ^ 2 - 2 * μ r * (1 + r) * r ^ N)
    (hroot : p * (1 - R) ^ 2 - 2 * μ R * (1 + R) * R ^ N = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * ‖z‖ ^ (N + k) ≤ 1 := by
  refine cor_bohr_rogosinski_unit_weight hp 1 hN hμ_nn hw hf hbound ha₀_le hf0
    isBohrWeightSeq_geomWeightSeq (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    (fun r hr ↦ weightTailSum_geomWeightSeq N hr) hR (fun r hr ↦ ?_) ?_ hzR
  · have hr' : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hR.2⟩
    have hden : 0 < (1 + r) * (1 - r) := mul_pos (by linarith [hr'.1]) (by linarith [hr'.2])
    have hdiv := div_nonneg (hpos r hr) hden.le
    linarith [geom_m_one_diff_eq p μ N hr']
  · rw [geom_m_one_diff_eq p μ N ⟨hR.1.le, hR.2⟩, hroot, zero_div]

/-- **Sharpness of the geometric-weight specialization for `m = 1` and general `1 ≤ N`**: on any
nontrivial complex Hilbert space `H`, at any `r ∈ (0, 1)` where
`p * (1 - r) ^ 2 - 2 * μ r * (1 + r) * r ^ N < 0`, there exist a first-order Schwarz mapping `w`, a
holomorphic contraction `f` with scalar initial value, and `‖z‖ = r` strictly violating the
`N`-tail geometric Bohr--Rogosinski inequality. -/
theorem exists_cor_bohr_rogosinski_geom_m_one_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : p * (1 - r) ^ 2 - 2 * μ r * (1 + r) * r ^ N < 0) :
    ∃ w : ℂ → ℂ, IsSchwarzMapOfOrder 1 w ∧
      ∃ f : ℂ → H →L[ℂ] H,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
        ∃ z : ℂ, ‖z‖ = r ∧
          1 < ‖f (w z)‖ ^ p +
            μ ‖z‖ * ∑' k : ℕ,
              ‖((N + k).factorial : ℂ)⁻¹ • iteratedDeriv (N + k) f 0‖ * ‖z‖ ^ (N + k) := by
  have hr' : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hden : 0 < (1 + r) * (1 - r) := mul_pos (by linarith [hr.1]) (by linarith [hr.2])
  have hdiv := div_neg_of_neg_of_pos hstrict hden
  refine exists_unit_bohr_rogosinski_gt (H := H) le_rfl hN isBohrWeightSeq_geomWeightSeq hr
    (by simp) (fun _ ↦ rfl) ?_
  rw [weightTailSum_geomWeightSeq N hr']
  linarith [geom_m_one_diff_eq p μ N hr']

/-- **Geometric-weight Bohr--Rogosinski specialization** (`φ_n(r) = r^n`, `N = 1`, general `m`):
for `p ∈ (0, 2]`, `0 ≤ μ` on `[0, 1)`, and `R ∈ (0, 1)` solving
`p (1 - r^m)/(1 + r^m) - 2 μ(r) r / (1 - r) = 0` with non-negativity on `[0, R)`, the weighted
Bohr--Rogosinski inequality holds on `‖z‖ ≤ R`. -/
theorem cor_bohr_rogosinski_geom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ}
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R,
      2 * μ r * (r / (1 - r)) ≤ p * ((1 - r ^ m) / (1 + r ^ m)))
    (hroot : p * ((1 - R ^ m) / (1 + R ^ m)) - 2 * μ R * (R / (1 - R)) = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ * ‖z‖ ^ (1 + k) ≤ 1 :=
  cor_bohr_rogosinski_unit_weight hp m le_rfl hμ_nn hw hf hbound ha₀_le hf0
    isBohrWeightSeq_geomWeightSeq (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    (fun r hr ↦ by simpa using weightTailSum_geomWeightSeq 1 hr) hR hpos hroot hzR

/-- **Sharpness of the geometric-weight specialization** (`N = 1`, `1 ≤ m`): on any nontrivial
complex Hilbert space `H`, whenever `p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r / (1 - r))` at
`r ∈ (0, 1)`, there exist a Schwarz mapping of order `m`, a holomorphic contraction `f` with scalar
initial value, and `‖z‖ = r` strictly violating the geometric Bohr--Rogosinski inequality. -/
theorem exists_cor_bohr_rogosinski_geom_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r / (1 - r))) :
    ∃ w : ℂ → ℂ, IsSchwarzMapOfOrder m w ∧
      ∃ f : ℂ → H →L[ℂ] H,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
        ∃ z : ℂ, ‖z‖ = r ∧
          1 < ‖f (w z)‖ ^ p +
            μ ‖z‖ * ∑' k : ℕ,
              ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ * ‖z‖ ^ (1 + k) :=
  exists_unit_bohr_rogosinski_gt (H := H) hm le_rfl isBohrWeightSeq_geomWeightSeq hr
    (by simp) (fun _ ↦ rfl)
    (by rwa [weightTailSum_geomWeightSeq 1 ⟨hr.1.le, hr.2⟩, pow_one])

/-- **Derivative-weight Bohr--Rogosinski specialization** (`φ_n(r) = (n + 1) r^n`, `N = 1`,
general `m`): for `p ∈ (0, 2]`, `0 ≤ μ` on `[0, 1)`, and `R ∈ (0, 1)` solving
`p (1 - r^m)/(1 + r^m) - 2 μ(r) r (2 - r)/(1 - r)^2 = 0` with non-negativity on `[0, R)`, the
derivative-weighted Bohr--Rogosinski inequality holds on `‖z‖ ≤ R`. -/
theorem cor_bohr_rogosinski_succMulGeom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ}
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R,
      2 * μ r * (r * (2 - r) / (1 - r) ^ 2) ≤ p * ((1 - r ^ m) / (1 + r ^ m)))
    (hroot : p * ((1 - R ^ m) / (1 + R ^ m)) - 2 * μ R * (R * (2 - R) / (1 - R) ^ 2) = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
          (((1 + k : ℝ) + 1) * ‖z‖ ^ (1 + k)) ≤ 1 :=
  cor_bohr_rogosinski_unit_weight hp m le_rfl hμ_nn hw hf hbound ha₀_le hf0
    (ψ := fun k x ↦ ((1 + k : ℝ) + 1) * x ^ (1 + k))
    isBohrWeightSeq_succMulGeomWeightSeq (fun _ ↦ by simp)
    (fun k r ↦ by simp [succMulGeomWeightSeq_apply])
    (fun _ hr ↦ weightTailSum_succMulGeomWeightSeq_one hr) hR hpos hroot hzR

/-- **Sharpness of the derivative-weight specialization** (`φ_n(r) = (n + 1) r^n`, `N = 1`,
`1 ≤ m`): on any nontrivial complex Hilbert space `H`, whenever
`p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r * (2 - r) / (1 - r) ^ 2)` at `r ∈ (0, 1)`, there
exist a Schwarz mapping of order `m`, a holomorphic contraction `f` with scalar initial value, and
`‖z‖ = r` strictly violating the derivative-weighted Bohr--Rogosinski inequality. -/
theorem exists_cor_bohr_rogosinski_succMulGeom_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r * (2 - r) / (1 - r) ^ 2)) :
    ∃ w : ℂ → ℂ, IsSchwarzMapOfOrder m w ∧
      ∃ f : ℂ → H →L[ℂ] H,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
        ∃ z : ℂ, ‖z‖ = r ∧
          1 < ‖f (w z)‖ ^ p +
            μ ‖z‖ * ∑' k : ℕ,
              ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
                (((1 + k : ℝ) + 1) * ‖z‖ ^ (1 + k)) :=
  exists_unit_bohr_rogosinski_gt (H := H) hm le_rfl
    (ψ := fun k x ↦ ((1 + k : ℝ) + 1) * x ^ (1 + k))
    isBohrWeightSeq_succMulGeomWeightSeq hr (by simp)
    (fun k ↦ by simp [succMulGeomWeightSeq_apply])
    (by rwa [weightTailSum_succMulGeomWeightSeq_one ⟨hr.1.le, hr.2⟩])

/-- **Square-weight Bohr--Rogosinski specialization** (`φ_0 = 1`, `φ_n(r) = n^2 r^n` for `n ≥ 1`,
`N = 1`, general `m`): with the $\mu(r)$ factor on the series matching the root equation
`p (1 - r^m)/(1 + r^m) - 2 μ(r) r (1 + r) / (1 - r)^3 = 0`, the weighted Bohr--Rogosinski
inequality holds on `‖z‖ ≤ R`. -/
theorem cor_bohr_rogosinski_sqMulGeom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ}
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R,
      2 * μ r * (r * (1 + r) / (1 - r) ^ 3) ≤ p * ((1 - r ^ m) / (1 + r ^ m)))
    (hroot : p * ((1 - R ^ m) / (1 + R ^ m)) - 2 * μ R * (R * (1 + R) / (1 - R) ^ 3) = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
          ((1 + k : ℝ) ^ 2 * ‖z‖ ^ (1 + k)) ≤ 1 :=
  cor_bohr_rogosinski_unit_weight hp m le_rfl hμ_nn hw hf hbound ha₀_le hf0
    (ψ := fun k x ↦ (1 + k : ℝ) ^ 2 * x ^ (1 + k))
    isBohrWeightSeq_sqMulGeomWeightSeq sqMulGeomWeightSeq_zero
    (fun k r ↦ by rw [add_comm 1 k, sqMulGeomWeightSeq_succ]; ring_nf)
    (fun _ hr ↦ weightTailSum_sqMulGeomWeightSeq_one hr) hR hpos hroot hzR

/-- **Sharpness of the square-weight specialization** (`φ_0 = 1`, `φ_n(r) = n^2 r^n`, `N = 1`,
`1 ≤ m`): on any nontrivial complex Hilbert space `H`, whenever
`p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r * (1 + r) / (1 - r) ^ 3)` at `r ∈ (0, 1)`, there
exist a Schwarz mapping of order `m`, a holomorphic contraction `f` with scalar initial value, and
`‖z‖ = r` strictly violating the square-weighted Bohr--Rogosinski inequality. -/
theorem exists_cor_bohr_rogosinski_sqMulGeom_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r * (1 + r) / (1 - r) ^ 3)) :
    ∃ w : ℂ → ℂ, IsSchwarzMapOfOrder m w ∧
      ∃ f : ℂ → H →L[ℂ] H,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
        ∃ z : ℂ, ‖z‖ = r ∧
          1 < ‖f (w z)‖ ^ p +
            μ ‖z‖ * ∑' k : ℕ,
              ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
                ((1 + k : ℝ) ^ 2 * ‖z‖ ^ (1 + k)) :=
  exists_unit_bohr_rogosinski_gt (H := H) hm le_rfl
    (ψ := fun k x ↦ (1 + k : ℝ) ^ 2 * x ^ (1 + k))
    isBohrWeightSeq_sqMulGeomWeightSeq hr rfl
    (fun k ↦ by rw [add_comm 1 k, sqMulGeomWeightSeq_succ]; ring_nf)
    (by rwa [weightTailSum_sqMulGeomWeightSeq_one ⟨hr.1.le, hr.2⟩])

/-- **Even-index geometric Bohr--Rogosinski specialization**: for `evenGeomWeightSeq`, `N = 1`,
general `m`, `p ∈ (0, 2]`, and `R ∈ (0, 1)` solving
`p (1 - r^m)/(1 + r^m) - 2 μ(r) r^2 / (1 - r^2) = 0` with non-negativity on `[0, R)`, the
weighted even-index Bohr--Rogosinski inequality holds on `‖z‖ ≤ R`. -/
theorem cor_bohr_rogosinski_evenGeom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ}
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R,
      2 * μ r * (r ^ 2 / (1 - r ^ 2)) ≤ p * ((1 - r ^ m) / (1 + r ^ m)))
    (hroot : p * ((1 - R ^ m) / (1 + R ^ m)) - 2 * μ R * (R ^ 2 / (1 - R ^ 2)) = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
          evenGeomWeightSeq (1 + k) ‖z‖ ≤ 1 :=
  cor_bohr_rogosinski_unit_weight hp m le_rfl hμ_nn hw hf hbound ha₀_le hf0
    isBohrWeightSeq_evenGeomWeightSeq evenGeomWeightSeq_zero (fun _ _ ↦ rfl)
    (fun _ hr ↦ weightTailSum_evenGeomWeightSeq_one hr) hR hpos hroot hzR

/-- **Sharpness of the even-index geometric specialization** (`evenGeomWeightSeq`, `N = 1`,
`1 ≤ m`): on any nontrivial complex Hilbert space `H`, whenever
`p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r ^ 2 / (1 - r ^ 2))` at `r ∈ (0, 1)`, there exist
a Schwarz mapping of order `m`, a holomorphic contraction `f` with scalar initial value, and
`‖z‖ = r` strictly violating the even-index geometric Bohr--Rogosinski inequality. -/
theorem exists_cor_bohr_rogosinski_evenGeom_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r ^ 2 / (1 - r ^ 2))) :
    ∃ w : ℂ → ℂ, IsSchwarzMapOfOrder m w ∧
      ∃ f : ℂ → H →L[ℂ] H,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
        ∃ z : ℂ, ‖z‖ = r ∧
          1 < ‖f (w z)‖ ^ p +
            μ ‖z‖ * ∑' k : ℕ,
              ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
                evenGeomWeightSeq (1 + k) ‖z‖ :=
  exists_unit_bohr_rogosinski_gt (H := H) hm le_rfl isBohrWeightSeq_evenGeomWeightSeq hr
    (evenGeomWeightSeq_zero r) (fun _ ↦ rfl)
    (by rwa [weightTailSum_evenGeomWeightSeq_one ⟨hr.1.le, hr.2⟩])

/-- **Even-power Bohr--Rogosinski specialization** (`φ_n(r) = r^{2n}`): for `evenPowerWeightSeq`,
`N = 1`, general `m`, `p ∈ (0, 2]`, and `R ∈ (0, 1)` solving
`p (1 - r^m)/(1 + r^m) - 2 μ(r) r^2 / (1 - r^2) = 0` with non-negativity on `[0, R)`, the
weighted Bohr--Rogosinski inequality with `r^{2n}` weights holds on `‖z‖ ≤ R`. -/
theorem cor_bohr_rogosinski_evenPower
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ}
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R,
      2 * μ r * (r ^ 2 / (1 - r ^ 2)) ≤ p * ((1 - r ^ m) / (1 + r ^ m)))
    (hroot : p * ((1 - R ^ m) / (1 + R ^ m)) - 2 * μ R * (R ^ 2 / (1 - R ^ 2)) = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ * ‖z‖ ^ (2 * (1 + k)) ≤ 1 :=
  cor_bohr_rogosinski_unit_weight hp m le_rfl hμ_nn hw hf hbound ha₀_le hf0
    isBohrWeightSeq_evenPowerWeightSeq (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    (fun _ hr ↦ weightTailSum_evenPowerWeightSeq_one hr) hR hpos hroot hzR

/-- **Sharpness of the even-power specialization** (`φ_n(r) = r^{2n}`, `N = 1`, `1 ≤ m`): on any
nontrivial complex Hilbert space `H`, whenever
`p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r ^ 2 / (1 - r ^ 2))` at `r ∈ (0, 1)`, there exist
a Schwarz mapping of order `m`, a holomorphic contraction `f` with scalar initial value, and
`‖z‖ = r` strictly violating the even-power Bohr--Rogosinski inequality. -/
theorem exists_cor_bohr_rogosinski_evenPower_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r ^ 2 / (1 - r ^ 2))) :
    ∃ w : ℂ → ℂ, IsSchwarzMapOfOrder m w ∧
      ∃ f : ℂ → H →L[ℂ] H,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
        ∃ z : ℂ, ‖z‖ = r ∧
          1 < ‖f (w z)‖ ^ p +
            μ ‖z‖ * ∑' k : ℕ,
              ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ * ‖z‖ ^ (2 * (1 + k)) :=
  exists_unit_bohr_rogosinski_gt (H := H) hm le_rfl isBohrWeightSeq_evenPowerWeightSeq hr
    (by simp) (fun _ ↦ rfl)
    (by rwa [weightTailSum_evenPowerWeightSeq_one ⟨hr.1.le, hr.2⟩])

/-- **Odd-index geometric Bohr--Rogosinski specialization**: for `oddGeomWeightSeq`, `N = 1`,
general `m`, `p ∈ (0, 2]`, and `R ∈ (0, 1)` solving
`p (1 - r^m)/(1 + r^m) - 2 μ(r) r / (1 - r^2) = 0` with non-negativity on `[0, R)`, the weighted
odd-index Bohr--Rogosinski inequality holds on `‖z‖ ≤ R`. -/
theorem cor_bohr_rogosinski_oddGeom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ}
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R,
      2 * μ r * (r / (1 - r ^ 2)) ≤ p * ((1 - r ^ m) / (1 + r ^ m)))
    (hroot : p * ((1 - R ^ m) / (1 + R ^ m)) - 2 * μ R * (R / (1 - R ^ 2)) = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
          oddGeomWeightSeq (1 + k) ‖z‖ ≤ 1 :=
  cor_bohr_rogosinski_unit_weight hp m le_rfl hμ_nn hw hf hbound ha₀_le hf0
    isBohrWeightSeq_oddGeomWeightSeq oddGeomWeightSeq_zero (fun _ _ ↦ rfl)
    (fun _ hr ↦ weightTailSum_oddGeomWeightSeq_one hr) hR hpos hroot hzR

/-- **Sharpness of the odd-index geometric specialization** (`oddGeomWeightSeq`, `N = 1`, `1 ≤ m`):
on any nontrivial complex Hilbert space `H`, whenever
`p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r / (1 - r ^ 2))` at `r ∈ (0, 1)`, there exist a
Schwarz mapping of order `m`, a holomorphic contraction `f` with scalar initial value, and
`‖z‖ = r` strictly violating the odd-index geometric Bohr--Rogosinski inequality. -/
theorem exists_cor_bohr_rogosinski_oddGeom_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r / (1 - r ^ 2))) :
    ∃ w : ℂ → ℂ, IsSchwarzMapOfOrder m w ∧
      ∃ f : ℂ → H →L[ℂ] H,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
        ∃ z : ℂ, ‖z‖ = r ∧
          1 < ‖f (w z)‖ ^ p +
            μ ‖z‖ * ∑' k : ℕ,
              ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
                oddGeomWeightSeq (1 + k) ‖z‖ :=
  exists_unit_bohr_rogosinski_gt (H := H) hm le_rfl isBohrWeightSeq_oddGeomWeightSeq hr rfl
    (fun _ ↦ rfl) (by rwa [weightTailSum_oddGeomWeightSeq_one ⟨hr.1.le, hr.2⟩])

/-- **Odd-power Bohr--Rogosinski specialization** (`φ_n(r) = r^{2n-1}` for `n ≥ 1`): for
`oddPowerWeightSeq`, `N = 1`, general `m`, `p ∈ (0, 2]`, and `R ∈ (0, 1)` solving
`p (1 - r^m)/(1 + r^m) - 2 μ(r) r / (1 - r^2) = 0` with non-negativity on `[0, R)`, the
weighted Bohr--Rogosinski inequality with `r^{2n-1}` weights holds on `‖z‖ ≤ R`. -/
theorem cor_bohr_rogosinski_oddPower
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) {m : ℕ}
    {μ : ℝ → ℝ} (hμ_nn : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ μ r)
    {w : ℂ → ℂ} (hw : IsSchwarzMapOfOrder m w)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_le : ‖a₀‖ ≤ 1) (hf0 : f 0 = a₀ • (1 : H →L[ℂ] H))
    {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : ∀ r ∈ Set.Ico (0 : ℝ) R,
      2 * μ r * (r / (1 - r ^ 2)) ≤ p * ((1 - r ^ m) / (1 + r ^ m)))
    (hroot : p * ((1 - R ^ m) / (1 + R ^ m)) - 2 * μ R * (R / (1 - R ^ 2)) = 0)
    {z : ℂ} (hzR : ‖z‖ ≤ R) :
    ‖f (w z)‖ ^ p +
      μ ‖z‖ * ∑' k : ℕ,
        ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ * ‖z‖ ^ (2 * k + 1) ≤ 1 :=
  cor_bohr_rogosinski_unit_weight hp m le_rfl hμ_nn hw hf hbound ha₀_le hf0
    (ψ := fun k x ↦ x ^ (2 * k + 1))
    isBohrWeightSeq_oddPowerWeightSeq oddPowerWeightSeq_zero
    (fun k r ↦ by rw [add_comm 1 k, oddPowerWeightSeq_succ])
    (fun _ hr ↦ weightTailSum_oddPowerWeightSeq_one hr) hR hpos hroot hzR

/-- **Sharpness of the odd-power specialization** (`φ_n(r) = r^{2n-1}` for `n ≥ 1`, `N = 1`,
`1 ≤ m`): on any nontrivial complex Hilbert space `H`, whenever
`p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r / (1 - r ^ 2))` at `r ∈ (0, 1)`, there exist a
Schwarz mapping of order `m`, a holomorphic contraction `f` with scalar initial value, and
`‖z‖ = r` strictly violating the odd-power Bohr--Rogosinski inequality. -/
theorem exists_cor_bohr_rogosinski_oddPower_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {p : ℝ} {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : p * ((1 - r ^ m) / (1 + r ^ m)) < 2 * μ r * (r / (1 - r ^ 2))) :
    ∃ w : ℂ → ℂ, IsSchwarzMapOfOrder m w ∧
      ∃ f : ℂ → H →L[ℂ] H,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : H →L[ℂ] H)) ∧
        ∃ z : ℂ, ‖z‖ = r ∧
          1 < ‖f (w z)‖ ^ p +
            μ ‖z‖ * ∑' k : ℕ,
              ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ * ‖z‖ ^ (2 * k + 1) :=
  exists_unit_bohr_rogosinski_gt (H := H) hm le_rfl
    (ψ := fun k x ↦ x ^ (2 * k + 1))
    isBohrWeightSeq_oddPowerWeightSeq hr rfl
    (fun k ↦ by rw [add_comm 1 k, oddPowerWeightSeq_succ])
    (by rwa [weightTailSum_oddPowerWeightSeq_one ⟨hr.1.le, hr.2⟩])

/-- **Counterexample for unweighted square-weighted Bohr--Rogosinski series**: on `ℂ` (with
`H = ℂ`, `p = 1`, `m = 1`, `μ(r) = 1/100`), the minimal root of
`1 * ((1 - r) / (1 + r)) - 2 * μ r * (r * (1 + r) / (1 - r) ^ 3) = 0` lies strictly above `1/2`;
yet at `r = 1/2` the Möbius contraction `f(z) = ((1/2 + z) / (1 + z/2)) • 1` has unweighted
square-weighted sum strictly exceeding `1`. -/
theorem exists_unweighted_sqMulGeom_gt_one :
    ∃ μ : ℝ → ℝ, ∃ R ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ContinuousOn μ (Set.Ico 0 1) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < μ r) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) R,
        2 * μ r * (r * (1 + r) / (1 - r) ^ 3) ≤ 1 * ((1 - r ^ 1) / (1 + r ^ 1))) ∧
      1 * ((1 - R ^ 1) / (1 + R ^ 1)) - 2 * μ R * (R * (1 + R) / (1 - R) ^ 3) = 0 ∧
      ∃ f : ℂ → ℂ →L[ℂ] ℂ,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : ℂ →L[ℂ] ℂ)) ∧
        1 < ‖f (1 / 2 : ℂ)‖ ^ (1 : ℝ) +
          ∑' k : ℕ, ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
            ((1 + k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (1 + k)) := by
  let μ : ℝ → ℝ := fun _ ↦ 1 / 100
  let F : ℝ → ℝ := fun r ↦ 1 * ((1 - r ^ 1) / (1 + r ^ 1)) - 2 * μ r * (r * (1 + r) / (1 - r) ^ 3)
  have hF_cont : ContinuousOn F (Set.Ico 0 1) := by
    dsimp [F, μ]
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.div
        (continuous_const.sub (continuous_pow 1)).continuousOn
        (continuous_const.add (continuous_pow 1)).continuousOn fun r hr ↦ by linarith [hr.1])
    · refine continuousOn_const.mul (ContinuousOn.div
        ((continuous_id.mul (continuous_const.add continuous_id)).continuousOn)
        (((continuous_const.sub continuous_id).pow 3).continuousOn) fun r hr ↦ ?_)
      have : 1 - r ≠ 0 := by linarith [hr.2]
      exact pow_ne_zero 3 this
  have hF0 : 0 < F 0 := by dsimp [F, μ]; norm_num
  have hF34 : F (3 / 4) ≤ 0 := by dsimp [F, μ]; norm_num
  obtain ⟨R, ⟨hRpos0, hR34⟩, hRroot, hRpos⟩ :=
    exists_minimal_root_Ico hF_cont hF0 (r₁ := 3 / 4) (by norm_num) hF34
  have hR1 : R < 1 := hR34.trans_lt (by norm_num)
  have hR_gt_half : 1 / 2 < R := by
    by_contra hle
    push Not at hle
    have hF_half : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < F r := fun r hr ↦ by
      dsimp [F, μ]
      have h1r : 0 < 1 - r := by linarith [hr.2]
      have h1r_ge : 1 / 2 ≤ 1 - r := by linarith [hr.2]
      have h1pr : 1 + r ≤ 3 / 2 := by linarith [hr.2]
      have hr_le : r ≤ 1 / 2 := hr.2
      have hlhs : 1 / 3 ≤ (1 - r ^ 1) / (1 + r ^ 1) := by
        rw [pow_one, le_div_iff₀ (by linarith [hr.1])]
        linarith [hr.2]
      have hrhs : 2 * (1 / 100) * (r * (1 + r) / (1 - r) ^ 3) ≤ 3 / 25 := by
        have hnum : r * (1 + r) ≤ (1 / 2) * (3 / 2) :=
          mul_le_mul hr_le h1pr (by linarith [hr.1]) (by norm_num)
        have hden : (1 / 2 : ℝ) ^ 3 ≤ (1 - r) ^ 3 := by gcongr
        calc 2 * (1 / 100) * (r * (1 + r) / (1 - r) ^ 3)
            ≤ 2 * (1 / 100) * (((1 / 2) * (3 / 2)) / (1 / 2 : ℝ) ^ 3) := by
              gcongr
          _ = 3 / 25 := by norm_num
      linarith
    have := hF_half R ⟨hRpos0.le, hle⟩
    linarith
  let a : ℝ := 1 / 2
  let f : ℂ → ℂ →L[ℂ] ℂ := fun z ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : ℂ →L[ℂ] ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_moebiusOp (H := ℂ) (a := a) (by norm_num [a]) (by norm_num [a])
  have hf_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦
    norm_moebiusOp_le_one (H := ℂ) (a := a) (by norm_num [a]) (by norm_num [a]) hz
  refine ⟨μ, R, ⟨hR_gt_half, hR1⟩, continuousOn_const, fun _ _ ↦ by dsimp [μ]; norm_num,
    fun r hr ↦ by have := hRpos r hr; dsimp [F] at this; linarith, hRroot, f, hf_diff, hf_bound,
    ?_, ?_⟩
  · refine ⟨(a : ℂ), by rw [Complex.norm_real]; norm_num [a], ?_⟩
    simp [f]
  · have hf_val : ‖f (1 / 2 : ℂ)‖ ^ (1 : ℝ) = 4 / 5 := by
      dsimp [f, a]
      have h1norm : ‖(1 : ℂ →L[ℂ] ℂ)‖ = 1 := ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := ℂ)
      rw [Real.rpow_one, norm_smul, h1norm, mul_one]
      push_cast
      norm_num
    have hcoeff_1 : ‖((1 + 0).factorial : ℂ)⁻¹ • iteratedDeriv (1 + 0) f 0‖ = 3 / 4 := by
      have h := norm_maclaurin_moebiusOp (H := ℂ) (a := a) (by norm_num [a]) (by norm_num [a])
        (n := 1 + 0) le_rfl
      dsimp [a] at h
      linarith
    have hcoeff_2 : ‖((1 + 1).factorial : ℂ)⁻¹ • iteratedDeriv (1 + 1) f 0‖ = 3 / 8 := by
      have h := norm_maclaurin_moebiusOp (H := ℂ) (a := a) (by norm_num [a]) (by norm_num [a])
        (n := 1 + 1) (by omega)
      dsimp [a] at h
      linarith
    have hterm_1 : ‖((1 + 0).factorial : ℂ)⁻¹ • iteratedDeriv (1 + 0) f 0‖ *
        ((1 + (0 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (1 + 0)) = 3 / 8 := by
      rw [hcoeff_1]; norm_num
    have hterm_2 : ‖((1 + 1).factorial : ℂ)⁻¹ • iteratedDeriv (1 + 1) f 0‖ *
        ((1 + (1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (1 + 1)) = 3 / 8 := by
      rw [hcoeff_2]; norm_num
    have hsumm : Summable (fun k : ℕ ↦ ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
        ((1 + k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (1 + k))) := by
      have hmaj : Summable (fun k : ℕ ↦ (1 + k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (1 + k)) := by
        have hsq := (hasSum_sq_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ))
          (by norm_num)).summable
        exact (summable_nat_add_iff 1).mpr hsq |>.congr fun k ↦ by push_cast; ring_nf
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hmaj
      exact mul_le_of_le_one_left (by positivity)
        (norm_maclaurin_le_one_of_bounded hf_diff hf_bound (1 + k))
    have hsum_ge : 3 / 8 + 3 / 8 ≤
        ∑' k : ℕ, ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
          ((1 + k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (1 + k)) := by
      have hsum2 := hsumm.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
      rw [Finset.sum_range_succ, Finset.sum_range_one, hterm_1, hterm_2] at hsum2
      exact hsum2
    rw [hf_val]
    linarith

/-- **Counterexample for unweighted even-power Bohr--Rogosinski series**: on `ℂ` (with `H = ℂ`,
`p = 1`, `m = 1`, `μ(r) = 1/100`), the minimal root of
`1 * ((1 - r) / (1 + r)) - 2 * μ r * (r ^ 2 / (1 - r ^ 2)) = 0` lies strictly above `1/2`; yet at
`r = 1/2` the Möbius contraction `f(z) = ((1/2 + z) / (1 + z/2)) • 1` has unweighted `r^{2n}`-series
strictly exceeding `1`. -/
theorem exists_unweighted_evenPower_gt_one :
    ∃ μ : ℝ → ℝ, ∃ R ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ContinuousOn μ (Set.Ico 0 1) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < μ r) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) R,
        2 * μ r * (r ^ 2 / (1 - r ^ 2)) ≤ 1 * ((1 - r ^ 1) / (1 + r ^ 1))) ∧
      1 * ((1 - R ^ 1) / (1 + R ^ 1)) - 2 * μ R * (R ^ 2 / (1 - R ^ 2)) = 0 ∧
      ∃ f : ℂ → ℂ →L[ℂ] ℂ,
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (∃ a₀ : ℂ, ‖a₀‖ < 1 ∧ f 0 = a₀ • (1 : ℂ →L[ℂ] ℂ)) ∧
        1 < ‖f (1 / 2 : ℂ)‖ ^ (1 : ℝ) +
          ∑' k : ℕ, ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
            (1 / 2 : ℝ) ^ (2 * (1 + k)) := by
  let μ : ℝ → ℝ := fun _ ↦ 1 / 100
  let F : ℝ → ℝ := fun r ↦ 1 * ((1 - r ^ 1) / (1 + r ^ 1)) - 2 * μ r * (r ^ 2 / (1 - r ^ 2))
  have hF_cont : ContinuousOn F (Set.Ico 0 1) := by
    dsimp [F, μ]
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.div
        (continuous_const.sub (continuous_pow 1)).continuousOn
        (continuous_const.add (continuous_pow 1)).continuousOn fun r hr ↦ by linarith [hr.1])
    · refine continuousOn_const.mul (ContinuousOn.div
        (continuous_pow 2).continuousOn
        (continuous_const.sub (continuous_pow 2)).continuousOn fun r hr ↦ by
          nlinarith [hr.1, hr.2])
  have hF0 : 0 < F 0 := by dsimp [F, μ]; norm_num
  have hF99 : F (99 / 100) ≤ 0 := by dsimp [F, μ]; norm_num
  obtain ⟨R, ⟨hRpos0, hR99⟩, hRroot, hRpos⟩ :=
    exists_minimal_root_Ico hF_cont hF0 (r₁ := 99 / 100) (by norm_num) hF99
  have hR1 : R < 1 := hR99.trans_lt (by norm_num)
  have hR_gt_half : 1 / 2 < R := by
    by_contra hle
    push Not at hle
    have hF_half : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < F r := fun r hr ↦ by
      dsimp [F, μ]
      have hlhs : 1 / 3 ≤ (1 - r ^ 1) / (1 + r ^ 1) := by
        rw [pow_one, le_div_iff₀ (by linarith [hr.1])]
        linarith [hr.2]
      have hrhs : 2 * (1 / 100) * (r ^ 2 / (1 - r ^ 2)) ≤ 1 / 100 := by
        have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith [hr.1, hr.2]
        have hden : 3 / 4 ≤ 1 - r ^ 2 := by linarith
        calc 2 * (1 / 100) * (r ^ 2 / (1 - r ^ 2))
            ≤ 2 * (1 / 100) * ((1 / 4) / (3 / 4)) := by gcongr
          _ = 1 / 150 := by norm_num
          _ ≤ 1 / 100 := by norm_num
      linarith
    have := hF_half R ⟨hRpos0.le, hle⟩
    linarith
  let a : ℝ := 1 / 2
  let f : ℂ → ℂ →L[ℂ] ℂ := fun z ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) • (1 : ℂ →L[ℂ] ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_moebiusOp (H := ℂ) (a := a) (by norm_num [a]) (by norm_num [a])
  have hf_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦
    norm_moebiusOp_le_one (H := ℂ) (a := a) (by norm_num [a]) (by norm_num [a]) hz
  refine ⟨μ, R, ⟨hR_gt_half, hR1⟩, continuousOn_const, fun _ _ ↦ by dsimp [μ]; norm_num,
    fun r hr ↦ by have := hRpos r hr; dsimp [F] at this; linarith, hRroot, f, hf_diff, hf_bound,
    ?_, ?_⟩
  · refine ⟨(a : ℂ), by rw [Complex.norm_real]; norm_num [a], ?_⟩
    simp [f]
  · have hf_val : ‖f (1 / 2 : ℂ)‖ ^ (1 : ℝ) = 4 / 5 := by
      dsimp [f, a]
      have h1norm : ‖(1 : ℂ →L[ℂ] ℂ)‖ = 1 := ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := ℂ)
      rw [Real.rpow_one, norm_smul, h1norm, mul_one]
      push_cast
      norm_num
    have hcoeff_1 : ‖((1 + 0).factorial : ℂ)⁻¹ • iteratedDeriv (1 + 0) f 0‖ = 3 / 4 := by
      have h := norm_maclaurin_moebiusOp (H := ℂ) (a := a) (by norm_num [a]) (by norm_num [a])
        (n := 1 + 0) le_rfl
      dsimp [a] at h
      linarith
    have hcoeff_2 : ‖((1 + 1).factorial : ℂ)⁻¹ • iteratedDeriv (1 + 1) f 0‖ = 3 / 8 := by
      have h := norm_maclaurin_moebiusOp (H := ℂ) (a := a) (by norm_num [a]) (by norm_num [a])
        (n := 1 + 1) (by omega)
      dsimp [a] at h
      linarith
    have hterm_1 : ‖((1 + 0).factorial : ℂ)⁻¹ • iteratedDeriv (1 + 0) f 0‖ *
        (1 / 2 : ℝ) ^ (2 * (1 + 0)) = 3 / 16 := by
      rw [hcoeff_1]; norm_num
    have hterm_2 : ‖((1 + 1).factorial : ℂ)⁻¹ • iteratedDeriv (1 + 1) f 0‖ *
        (1 / 2 : ℝ) ^ (2 * (1 + 1)) = 3 / 128 := by
      rw [hcoeff_2]; norm_num
    have hsumm : Summable (fun k : ℕ ↦ ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
        (1 / 2 : ℝ) ^ (2 * (1 + k))) := by
      have hmaj : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (1 + k)) := by
        have hg := summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        exact (summable_nat_add_iff 1).mpr hg |>.congr fun k ↦ by ring_nf
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hmaj
      have hpow_eq : (1 / 2 : ℝ) ^ (2 * (1 + k)) = (1 / 4 : ℝ) ^ (1 + k) := by
        rw [pow_mul]; norm_num
      rw [hpow_eq]
      exact mul_le_of_le_one_left (by positivity)
        (norm_maclaurin_le_one_of_bounded hf_diff hf_bound (1 + k))
    have hsum_ge : 3 / 16 + 3 / 128 ≤
        ∑' k : ℕ, ‖((1 + k).factorial : ℂ)⁻¹ • iteratedDeriv (1 + k) f 0‖ *
          (1 / 2 : ℝ) ^ (2 * (1 + k)) := by
      have hsum2 := hsumm.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
      rw [Finset.sum_range_succ, Finset.sum_range_one, hterm_1, hterm_2] at hsum2
      exact hsum2
    rw [hf_val]
    linarith

end Corollaries

end Papers.arxiv_2411_04000

end
