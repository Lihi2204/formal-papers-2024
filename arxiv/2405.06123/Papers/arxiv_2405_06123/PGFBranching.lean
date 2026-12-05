module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.KolmogorovKernel
public import Papers.arxiv_2405_06123.CanonicalProcess
public import Papers.arxiv_2405_06123.GeneratingFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Branching Factorization and Extinction Absorption (`arXiv:2405.06123v1`)

This module formalizes Section 3.2 and the branching factorization of Section 3 of
Di Crescenzo and Paraggio (`arXiv:2405.06123v1`) under standard Lean axioms:

1. **Convolution & Branching Identity (`\label{relazione1}`)**:
   Discrete Cauchy convolution law `kolmogorovKernel_add` across initial spreader counts
   `j₁ + j₂`, multiplicativity `bivariatePGF_add`, and the exact factorization
   `G_j(z₁, z₂, t) = G_1(z₁, z₂, t)^j` on `[-1, 1] × [-1, 1]`.
2. **Extinction / Absorption Identity (`\label{Aj}`, `\label{Pa}`)**:
   Equality `p_{A_j}(t) = G_j(0, 1, t) = ∑_{k ≥ j} p_{0, k}(t)` and joint continuity at `(0, 1)`.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 3 (`\label{Section3}`):
  - Eq. `\label{relazione1}`: `kolmogorovKernel_add`, `bivariatePGF_add`, `bivariatePGF_eq_pow_one`.
  - Eqs. `\label{Aj}`–`\label{Pa}`: `absorptionProb_eq_bivariatePGF_zero_one`,
    `continuousOn_bivariatePGF`, `tendsto_bivariatePGF_absorptionProb`, `absorptionProb_eq_tsum`.
-/

public section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2405_06123

section BranchingAndAbsorption

private lemma eq_kolmogorovKernel_of_hasDerivWithinAt {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (j : ℕ) (F : ℝ → ℕ → ℕ → ℝ)
    (h0 : ∀ n k : ℕ, F 0 n k = if n = j ∧ k = 0 then 1 else 0)
    (hlt : ∀ t ≥ 0, ∀ n k : ℕ, n + k < j → F t n k = 0)
    (hderiv : ∀ t ≥ 0, ∀ n k : ℕ,
      HasDerivWithinAt (fun s ↦ F s n k)
        ((if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t * F t (n - 1) k else 0) +
         (if 1 ≤ k then ((n + 1 : ℕ) : ℝ) * mu t * F t (n + 1) (k - 1) else 0) -
         (n : ℝ) * (lam t + mu t) * F t n k)
        (Set.Ici 0) t) :
    ∀ t ≥ 0, ∀ n k : ℕ, F t n k = kolmogorovKernel lam mu j t n k := by
  suffices h : ∀ m : ℕ, ∀ n k : ℕ, n + 2 * k = m → ∀ t ≥ 0,
      F t n k = kolmogorovKernel lam mu j t n k from
    fun t ht n k ↦ h (n + 2 * k) n k rfl t ht
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n k hm t ht
    by_cases hnk : j ≤ n + k
    · let E : ℝ → ℝ := fun u ↦ Real.exp (∫ s in (0 : ℝ)..u, (n : ℝ) * (lam s + mu s))
      have hE_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt E ((n : ℝ) * (lam u + mu u) * E u) (Set.Ici 0) u := fun u hu ↦ by
        have hcont : ContinuousOn (fun s ↦ (n : ℝ) * (lam s + mu s)) (Set.Ici 0) :=
          continuousOn_const.mul (hlam.add hmu)
        exact (hasDerivWithinAt_integral_Ici hcont hu).exp.congr_deriv (by simp only [E]; ring)
      let diff : ℝ → ℝ := fun u ↦ F u n k - kolmogorovKernel lam mu j u n k
      let g : ℝ → ℝ := fun u ↦ E u * diff u
      have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) u := fun u hu ↦ by
        have hp1 :
            (if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam u * F u (n - 1) k else 0) =
            (if 1 ≤ n then
              ((n - 1 : ℕ) : ℝ) * lam u * kolmogorovKernel lam mu j u (n - 1) k else 0) := by
          split_ifs with hn1
          · rw [ih ((n - 1) + 2 * k) (by omega) (n - 1) k rfl u hu]
          · rfl
        have hp2 :
            (if 1 ≤ k then ((n + 1 : ℕ) : ℝ) * mu u * F u (n + 1) (k - 1) else 0) =
            (if 1 ≤ k then
              ((n + 1 : ℕ) : ℝ) * mu u * kolmogorovKernel lam mu j u (n + 1) (k - 1) else 0) := by
          split_ifs with hk1
          · rw [ih ((n + 1) + 2 * (k - 1)) (by omega) (n + 1) (k - 1) rfl u hu]
          · rfl
        have hd_F := hderiv u hu n k
        have hd_ker := hasDerivWithinAt_kolmogorovKernel hlam hmu j n k hu
        have hd_diff : HasDerivWithinAt diff (-(n : ℝ) * (lam u + mu u) * diff u)
            (Set.Ici 0) u := by
          convert hd_F.sub hd_ker using 1; rw [hp1, hp2]; simp only [diff]; ring
        convert (hE_deriv u hu).mul hd_diff using 1
        simp only [diff]; ring
      have hg0 : g t = 0 := by
        rw [eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv ht]
        simp [g, diff, h0, kolmogorovKernel_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hg0).resolve_left (Real.exp_pos _).ne')
    · rw [hlt t ht n k (by omega), kolmogorovKernel_eq_zero_of_not_mem_reachable lam mu j t
        (by simp; omega)]

private noncomputable def kernelConvAntidiag (lam mu : ℝ → ℝ) (j₁ j₂ : ℕ) (t : ℝ)
    (n k : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal k,
    kolmogorovKernel lam mu j₁ t p.1 q.1 * kolmogorovKernel lam mu j₂ t p.2 q.2

private lemma hasDerivWithinAt_kernelConvAntidiag {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (j₁ j₂ : ℕ) {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) :
    HasDerivWithinAt (fun s ↦ kernelConvAntidiag lam mu j₁ j₂ s n k)
      ((if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t *
          kernelConvAntidiag lam mu j₁ j₂ t (n - 1) k else 0) +
       (if 1 ≤ k then ((n + 1 : ℕ) : ℝ) * mu t *
          kernelConvAntidiag lam mu j₁ j₂ t (n + 1) (k - 1) else 0) -
       (n : ℝ) * (lam t + mu t) * kernelConvAntidiag lam mu j₁ j₂ t n k)
      (Set.Ici 0) t := by
  let P₁ := kolmogorovKernel lam mu j₁
  let P₂ := kolmogorovKernel lam mu j₂
  have hd_each : ∀ pq ∈ (Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k),
      HasDerivWithinAt (fun s ↦ P₁ s pq.1.1 pq.2.1 * P₂ s pq.1.2 pq.2.2)
        (((if 1 ≤ pq.1.1 then
            ((pq.1.1 - 1 : ℕ) : ℝ) * lam t * P₁ t (pq.1.1 - 1) pq.2.1 else 0) +
          (if 1 ≤ pq.2.1 then
            ((pq.1.1 + 1 : ℕ) : ℝ) * mu t * P₁ t (pq.1.1 + 1) (pq.2.1 - 1) else 0) -
          (pq.1.1 : ℝ) * (lam t + mu t) * P₁ t pq.1.1 pq.2.1) * P₂ t pq.1.2 pq.2.2 +
         P₁ t pq.1.1 pq.2.1 *
          ((if 1 ≤ pq.1.2 then
            ((pq.1.2 - 1 : ℕ) : ℝ) * lam t * P₂ t (pq.1.2 - 1) pq.2.2 else 0) +
           (if 1 ≤ pq.2.2 then
            ((pq.1.2 + 1 : ℕ) : ℝ) * mu t * P₂ t (pq.1.2 + 1) (pq.2.2 - 1) else 0) -
           (pq.1.2 : ℝ) * (lam t + mu t) * P₂ t pq.1.2 pq.2.2))
        (Set.Ici 0) t := fun pq _ ↦
    (hasDerivWithinAt_kolmogorovKernel hlam hmu j₁ pq.1.1 pq.2.1 ht).mul
      (hasDerivWithinAt_kolmogorovKernel hlam hmu j₂ pq.1.2 pq.2.2 ht)
  have hfun_eq : (fun s ↦ kernelConvAntidiag lam mu j₁ j₂ s n k) =
      fun s ↦ ∑ pq ∈ (Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k),
        P₁ s pq.1.1 pq.2.1 * P₂ s pq.1.2 pq.2.2 := by
    ext s; simp only [kernelConvAntidiag, Finset.sum_product, P₁, P₂]
  have hd_sum := (HasDerivWithinAt.fun_sum hd_each).congr (fun s _ ↦ congr_fun hfun_eq s)
    (congr_fun hfun_eq t)
  refine hd_sum.congr_deriv ?_
  set S_b1 := ∑ pq ∈ (Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k),
    (if 1 ≤ pq.1.1 then
      ((pq.1.1 - 1 : ℕ) : ℝ) * lam t * P₁ t (pq.1.1 - 1) pq.2.1 * P₂ t pq.1.2 pq.2.2 else 0)
  set S_b2 := ∑ pq ∈ (Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k),
    (if 1 ≤ pq.1.2 then
      ((pq.1.2 - 1 : ℕ) : ℝ) * lam t * P₁ t pq.1.1 pq.2.1 * P₂ t (pq.1.2 - 1) pq.2.2 else 0)
  set S_i1 := ∑ pq ∈ (Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k),
    (if 1 ≤ pq.2.1 then
      ((pq.1.1 + 1 : ℕ) : ℝ) * mu t * P₁ t (pq.1.1 + 1) (pq.2.1 - 1) * P₂ t pq.1.2 pq.2.2 else 0)
  set S_i2 := ∑ pq ∈ (Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k),
    (if 1 ≤ pq.2.2 then
      ((pq.1.2 + 1 : ℕ) : ℝ) * mu t * P₁ t pq.1.1 pq.2.1 * P₂ t (pq.1.2 + 1) (pq.2.2 - 1) else 0)
  set S_d := ∑ pq ∈ (Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k),
    (pq.1.1 + pq.1.2 : ℝ) * (lam t + mu t) * P₁ t pq.1.1 pq.2.1 * P₂ t pq.1.2 pq.2.2
  have hraw : (∑ pq ∈ (Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k),
      (((if 1 ≤ pq.1.1 then
          ((pq.1.1 - 1 : ℕ) : ℝ) * lam t * P₁ t (pq.1.1 - 1) pq.2.1 else 0) +
        (if 1 ≤ pq.2.1 then
          ((pq.1.1 + 1 : ℕ) : ℝ) * mu t * P₁ t (pq.1.1 + 1) (pq.2.1 - 1) else 0) -
        (pq.1.1 : ℝ) * (lam t + mu t) * P₁ t pq.1.1 pq.2.1) * P₂ t pq.1.2 pq.2.2 +
       P₁ t pq.1.1 pq.2.1 *
        ((if 1 ≤ pq.1.2 then
          ((pq.1.2 - 1 : ℕ) : ℝ) * lam t * P₂ t (pq.1.2 - 1) pq.2.2 else 0) +
         (if 1 ≤ pq.2.2 then
          ((pq.1.2 + 1 : ℕ) : ℝ) * mu t * P₂ t (pq.1.2 + 1) (pq.2.2 - 1) else 0) -
         (pq.1.2 : ℝ) * (lam t + mu t) * P₂ t pq.1.2 pq.2.2))) =
      S_b1 + S_b2 + (S_i1 + S_i2) - S_d := by
    simp only [S_b1, S_b2, S_i1, S_i2, S_d, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    split_ifs <;> ring
  have hb_tot : S_b1 + S_b2 =
      if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t *
        kernelConvAntidiag lam mu j₁ j₂ t (n - 1) k else 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hb1 : S_b1 = 0 := Finset.sum_eq_zero fun pq hpq ↦ by
        simp only [Finset.mem_product, Finset.mem_antidiagonal] at hpq
        simp [show ¬(1 ≤ pq.1.1) by omega]
      have hb2 : S_b2 = 0 := Finset.sum_eq_zero fun pq hpq ↦ by
        simp only [Finset.mem_product, Finset.mem_antidiagonal] at hpq
        simp [show ¬(1 ≤ pq.1.2) by omega]
      simp [hb1, hb2]
    · have hn1 : 1 ≤ n := hn
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hn1).elim)]
      have hb1 : S_b1 = ∑ rs ∈ (Finset.antidiagonal (n - 1)) ×ˢ (Finset.antidiagonal k),
          (rs.1.1 : ℝ) * lam t * P₁ t rs.1.1 rs.2.1 * P₂ t rs.1.2 rs.2.2 := by
        have hflt : S_b1 =
            ∑ pq ∈ ((Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k)).filter
                (fun pq ↦ 1 ≤ pq.1.1),
              ((pq.1.1 - 1 : ℕ) : ℝ) * lam t * P₁ t (pq.1.1 - 1) pq.2.1 * P₂ t pq.1.2 pq.2.2 := by
          rw [Finset.sum_filter]
        rw [hflt]
        refine Finset.sum_nbij' (fun pq ↦ ((pq.1.1 - 1, pq.1.2), pq.2))
          (fun rs ↦ ((rs.1.1 + 1, rs.1.2), rs.2)) ?_ ?_ ?_ ?_ ?_
        · intro pq hpq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hpq ⊢
          omega
        · intro rs hrs
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hrs ⊢
          omega
        · intro pq hpq
          simp only [Finset.mem_filter] at hpq
          rcases hpq with ⟨_, h1⟩
          exact Prod.ext (Prod.ext (Nat.sub_add_cancel h1) rfl) rfl
        · intro rs _
          exact Prod.ext (Prod.ext (Nat.add_sub_cancel _ 1) rfl) rfl
        · intro pq _; rfl
      have hb2 : S_b2 = ∑ rs ∈ (Finset.antidiagonal (n - 1)) ×ˢ (Finset.antidiagonal k),
          (rs.1.2 : ℝ) * lam t * P₁ t rs.1.1 rs.2.1 * P₂ t rs.1.2 rs.2.2 := by
        have hflt : S_b2 =
            ∑ pq ∈ ((Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k)).filter
                (fun pq ↦ 1 ≤ pq.1.2),
              ((pq.1.2 - 1 : ℕ) : ℝ) * lam t * P₁ t pq.1.1 pq.2.1 * P₂ t (pq.1.2 - 1) pq.2.2 := by
          rw [Finset.sum_filter]
        rw [hflt]
        refine Finset.sum_nbij' (fun pq ↦ ((pq.1.1, pq.1.2 - 1), pq.2))
          (fun rs ↦ ((rs.1.1, rs.1.2 + 1), rs.2)) ?_ ?_ ?_ ?_ ?_
        · intro pq hpq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hpq ⊢
          omega
        · intro rs hrs
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hrs ⊢
          omega
        · intro pq hpq
          simp only [Finset.mem_filter] at hpq
          rcases hpq with ⟨_, h1⟩
          exact Prod.ext (Prod.ext rfl (Nat.sub_add_cancel h1)) rfl
        · intro rs _
          exact Prod.ext (Prod.ext rfl (Nat.add_sub_cancel _ 1)) rfl
        · intro pq _; rfl
      rw [hb1, hb2, ← Finset.sum_add_distrib]
      simp only [kernelConvAntidiag, P₁, P₂]
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      simp only [Finset.mem_antidiagonal] at hr₁
      have hcast : (r₁.1 : ℝ) + (r₁.2 : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hr₁
      calc (r₁.1 : ℝ) * lam t * kolmogorovKernel lam mu j₁ t r₁.1 r₂.1 *
              kolmogorovKernel lam mu j₂ t r₁.2 r₂.2 +
            (r₁.2 : ℝ) * lam t * kolmogorovKernel lam mu j₁ t r₁.1 r₂.1 *
              kolmogorovKernel lam mu j₂ t r₁.2 r₂.2
          = ((r₁.1 : ℝ) + (r₁.2 : ℝ)) * lam t *
              (kolmogorovKernel lam mu j₁ t r₁.1 r₂.1 *
                kolmogorovKernel lam mu j₂ t r₁.2 r₂.2) := by ring
        _ = ((n - 1 : ℕ) : ℝ) * lam t *
              (kolmogorovKernel lam mu j₁ t r₁.1 r₂.1 *
                kolmogorovKernel lam mu j₂ t r₁.2 r₂.2) := by rw [hcast]
  have hi_tot : S_i1 + S_i2 =
      if 1 ≤ k then ((n + 1 : ℕ) : ℝ) * mu t *
        kernelConvAntidiag lam mu j₁ j₂ t (n + 1) (k - 1) else 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hi1 : S_i1 = 0 := Finset.sum_eq_zero fun pq hpq ↦ by
        simp only [Finset.mem_product, Finset.mem_antidiagonal] at hpq
        simp [show ¬(1 ≤ pq.2.1) by omega]
      have hi2 : S_i2 = 0 := Finset.sum_eq_zero fun pq hpq ↦ by
        simp only [Finset.mem_product, Finset.mem_antidiagonal] at hpq
        simp [show ¬(1 ≤ pq.2.2) by omega]
      simp [hi1, hi2]
    · have hk1 : 1 ≤ k := hk
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hk1).elim)]
      have hi1 : S_i1 = ∑ rs ∈ (Finset.antidiagonal (n + 1)) ×ˢ (Finset.antidiagonal (k - 1)),
          (if 1 ≤ rs.1.1 then
            (rs.1.1 : ℝ) * mu t * P₁ t rs.1.1 rs.2.1 * P₂ t rs.1.2 rs.2.2 else 0) := by
        have hfltL : S_i1 =
            ∑ pq ∈ ((Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k)).filter
                (fun pq ↦ 1 ≤ pq.2.1),
              ((pq.1.1 + 1 : ℕ) : ℝ) * mu t * P₁ t (pq.1.1 + 1) (pq.2.1 - 1) *
                P₂ t pq.1.2 pq.2.2 := by
          rw [Finset.sum_filter]
        have hfltR :
            (∑ rs ∈ (Finset.antidiagonal (n + 1)) ×ˢ (Finset.antidiagonal (k - 1)),
              if 1 ≤ rs.1.1 then
                (rs.1.1 : ℝ) * mu t * P₁ t rs.1.1 rs.2.1 * P₂ t rs.1.2 rs.2.2 else 0) =
            ∑ rs ∈ ((Finset.antidiagonal (n + 1)) ×ˢ (Finset.antidiagonal (k - 1))).filter
                (fun rs ↦ 1 ≤ rs.1.1),
              (rs.1.1 : ℝ) * mu t * P₁ t rs.1.1 rs.2.1 * P₂ t rs.1.2 rs.2.2 := by
          rw [Finset.sum_filter]
        rw [hfltL, hfltR]
        refine Finset.sum_nbij' (fun pq ↦ ((pq.1.1 + 1, pq.1.2), (pq.2.1 - 1, pq.2.2)))
          (fun rs ↦ ((rs.1.1 - 1, rs.1.2), (rs.2.1 + 1, rs.2.2))) ?_ ?_ ?_ ?_ ?_
        · intro pq hpq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hpq ⊢
          omega
        · intro rs hrs
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hrs ⊢
          omega
        · intro pq hpq
          simp only [Finset.mem_filter] at hpq
          rcases hpq with ⟨_, h1⟩
          exact Prod.ext (Prod.ext (Nat.add_sub_cancel _ 1) rfl)
            (Prod.ext (Nat.sub_add_cancel h1) rfl)
        · intro rs hrs
          simp only [Finset.mem_filter] at hrs
          rcases hrs with ⟨_, h1⟩
          exact Prod.ext (Prod.ext (Nat.sub_add_cancel h1) rfl)
            (Prod.ext (Nat.add_sub_cancel _ 1) rfl)
        · intro pq _; simp
      have hi2 : S_i2 = ∑ rs ∈ (Finset.antidiagonal (n + 1)) ×ˢ (Finset.antidiagonal (k - 1)),
          (if 1 ≤ rs.1.2 then
            (rs.1.2 : ℝ) * mu t * P₁ t rs.1.1 rs.2.1 * P₂ t rs.1.2 rs.2.2 else 0) := by
        have hfltL : S_i2 =
            ∑ pq ∈ ((Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k)).filter
                (fun pq ↦ 1 ≤ pq.2.2),
              ((pq.1.2 + 1 : ℕ) : ℝ) * mu t * P₁ t pq.1.1 pq.2.1 *
                P₂ t (pq.1.2 + 1) (pq.2.2 - 1) := by
          rw [Finset.sum_filter]
        have hfltR :
            (∑ rs ∈ (Finset.antidiagonal (n + 1)) ×ˢ (Finset.antidiagonal (k - 1)),
              if 1 ≤ rs.1.2 then
                (rs.1.2 : ℝ) * mu t * P₁ t rs.1.1 rs.2.1 * P₂ t rs.1.2 rs.2.2 else 0) =
            ∑ rs ∈ ((Finset.antidiagonal (n + 1)) ×ˢ (Finset.antidiagonal (k - 1))).filter
                (fun rs ↦ 1 ≤ rs.1.2),
              (rs.1.2 : ℝ) * mu t * P₁ t rs.1.1 rs.2.1 * P₂ t rs.1.2 rs.2.2 := by
          rw [Finset.sum_filter]
        rw [hfltL, hfltR]
        refine Finset.sum_nbij' (fun pq ↦ ((pq.1.1, pq.1.2 + 1), (pq.2.1, pq.2.2 - 1)))
          (fun rs ↦ ((rs.1.1, rs.1.2 - 1), (rs.2.1, rs.2.2 + 1))) ?_ ?_ ?_ ?_ ?_
        · intro pq hpq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hpq ⊢
          omega
        · intro rs hrs
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hrs ⊢
          omega
        · intro pq hpq
          simp only [Finset.mem_filter] at hpq
          rcases hpq with ⟨_, h1⟩
          exact Prod.ext (Prod.ext rfl (Nat.add_sub_cancel _ 1))
            (Prod.ext rfl (Nat.sub_add_cancel h1))
        · intro rs hrs
          simp only [Finset.mem_filter] at hrs
          rcases hrs with ⟨_, h1⟩
          exact Prod.ext (Prod.ext rfl (Nat.sub_add_cancel h1))
            (Prod.ext rfl (Nat.add_sub_cancel _ 1))
        · intro pq _; simp
      rw [hi1, hi2, ← Finset.sum_add_distrib]
      simp only [kernelConvAntidiag, P₁, P₂]
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      simp only [Finset.mem_antidiagonal] at hr₁
      have hcast : (r₁.1 : ℝ) + (r₁.2 : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hr₁
      have h12 : (if 1 ≤ r₁.1 then
            (r₁.1 : ℝ) * mu t * kolmogorovKernel lam mu j₁ t r₁.1 r₂.1 *
              kolmogorovKernel lam mu j₂ t r₁.2 r₂.2 else 0) +
          (if 1 ≤ r₁.2 then
            (r₁.2 : ℝ) * mu t * kolmogorovKernel lam mu j₁ t r₁.1 r₂.1 *
              kolmogorovKernel lam mu j₂ t r₁.2 r₂.2 else 0) =
          ((r₁.1 : ℝ) + (r₁.2 : ℝ)) * mu t *
            (kolmogorovKernel lam mu j₁ t r₁.1 r₂.1 *
              kolmogorovKernel lam mu j₂ t r₁.2 r₂.2) := by
        by_cases h1 : 1 ≤ r₁.1 <;> by_cases h2 : 1 ≤ r₁.2
        · simp [h1, h2]; ring
        · have hr20 : r₁.2 = 0 := by omega
          simp [h1, hr20]; ring
        · have hr10 : r₁.1 = 0 := by omega
          simp [h2, hr10]; ring
        · omega
      rw [h12, hcast]
  have hd_tot : S_d = (n : ℝ) * (lam t + mu t) * kernelConvAntidiag lam mu j₁ j₂ t n k := by
    simp only [S_d, kernelConvAntidiag, P₁, P₂]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    simp only [Finset.mem_antidiagonal] at hp₁
    have hcast : (p₁.1 : ℝ) + (p₁.2 : ℝ) = (n : ℝ) := by exact_mod_cast hp₁
    rw [← hcast]; ring
  rw [hraw, hb_tot, hi_tot, hd_tot]

/-- **Convolution identity for `kolmogorovKernel`**: the transition kernel from `(j₁ + j₂, 0)` is
the discrete two-dimensional convolution of the kernels from `(j₁, 0)` and `(j₂, 0)`. -/
theorem kolmogorovKernel_add {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (j₁ j₂ : ℕ) {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) :
    kolmogorovKernel lam mu (j₁ + j₂) t n k =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (k + 1),
        kolmogorovKernel lam mu j₁ t a b * kolmogorovKernel lam mu j₂ t (n - a) (k - b) := by
  have hconv : kernelConvAntidiag lam mu j₁ j₂ t n k =
      kolmogorovKernel lam mu (j₁ + j₂) t n k := by
    refine eq_kolmogorovKernel_of_hasDerivWithinAt hlam hmu (j₁ + j₂)
      (kernelConvAntidiag lam mu j₁ j₂) ?_ ?_
      (fun s hs m l ↦ hasDerivWithinAt_kernelConvAntidiag hlam hmu j₁ j₂ hs m l)
      t ht n k
    · intro m l
      simp only [kernelConvAntidiag, kolmogorovKernel_zero]
      by_cases hml : m = j₁ + j₂ ∧ l = 0
      · rcases hml with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        simp_rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        rw [Finset.sum_eq_single (j₁, j₂)]
        · simp
        · intro p hp hne
          simp only [Finset.mem_antidiagonal] at hp
          by_cases h1 : p.1 = j₁
          · have h2 : p.2 ≠ j₂ := fun h2 ↦ hne (Prod.ext h1 h2)
            simp [h1, h2]
          · simp [h1]
        · intro hnot
          simp only [Finset.mem_antidiagonal, not_true_eq_false] at hnot
      · simp only [hml, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
        simp only [Finset.mem_antidiagonal] at hp hq
        by_cases h1 : p.1 = j₁ ∧ q.1 = 0
        · have h2 : ¬(p.2 = j₂ ∧ q.2 = 0) := fun h2 ↦ hml ⟨by omega, by omega⟩
          simp [h1, h2]
        · simp [h1]
    · intro s _ m l hml
      refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
      simp only [Finset.mem_antidiagonal] at hp hq
      have hlt_or : ¬ (j₁ ≤ p.1 + q.1) ∨ ¬ (j₂ ≤ p.2 + q.2) := by omega
      rcases hlt_or with h1 | h2
      · rw [kolmogorovKernel_eq_zero_of_not_mem_reachable lam mu j₁ s (by simp; omega), zero_mul]
      · rw [kolmogorovKernel_eq_zero_of_not_mem_reachable lam mu j₂ s (by simp; omega), mul_zero]
  rw [← hconv, kernelConvAntidiag, Finset.Nat.antidiagonal_eq_map n, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.Nat.antidiagonal_eq_map k, Finset.sum_map]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Multiplicative convolution law for the bivariate PGF: `G_{j₁ + j₂} = G_{j₁} * G_{j₂}`. -/
theorem bivariatePGF_add {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (X₁ Y₁ : ℝ → Ω₁ → ℕ)
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] (X₂ Y₂ : ℝ → Ω₂ → ℕ)
    {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j₁ j₂ : ℕ)
    [IsTwoDimBirthDeathProcess P X Y lam mu (j₁ + j₂)]
    [IsTwoDimBirthDeathProcess P₁ X₁ Y₁ lam mu j₁]
    [IsTwoDimBirthDeathProcess P₂ X₂ Y₂ lam mu j₂]
    {z₁ z₂ t : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    bivariatePGF P X Y z₁ z₂ t =
      bivariatePGF P₁ X₁ Y₁ z₁ z₂ t * bivariatePGF P₂ X₂ Y₂ z₁ z₂ t := by
  rw [bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y (j₁ + j₂) ht hz₁ hz₂,
    bivariatePGF_eq_tsum (lam := lam) (mu := mu) P₁ X₁ Y₁ j₁ ht hz₁ hz₂,
    bivariatePGF_eq_tsum (lam := lam) (mu := mu) P₂ X₂ Y₂ j₂ ht hz₁ hz₂]
  have hnorm1 : ∀ p : ℕ × ℕ,
      ‖kolmogorovKernel lam mu j₁ t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2‖ ≤
        kolmogorovKernel lam mu j₁ t p.1 p.2 := fun p ↦ by
    have hk := kolmogorovKernel_nonneg hlam_nn hmu_nn j₁ p.1 p.2 ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hk]
    have h1 : |z₁| ^ p.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₁
    have h2 : |z₂| ^ p.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₂
    calc kolmogorovKernel lam mu j₁ t p.1 p.2 * |z₁| ^ p.1 * |z₂| ^ p.2
        ≤ kolmogorovKernel lam mu j₁ t p.1 p.2 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hk) h2 (pow_nonneg (abs_nonneg _) p.2)
            (mul_nonneg hk zero_le_one)
      _ = kolmogorovKernel lam mu j₁ t p.1 p.2 := by ring
  have hnorm2 : ∀ q : ℕ × ℕ,
      ‖kolmogorovKernel lam mu j₂ t q.1 q.2 * z₁ ^ q.1 * z₂ ^ q.2‖ ≤
        kolmogorovKernel lam mu j₂ t q.1 q.2 := fun q ↦ by
    have hk := kolmogorovKernel_nonneg hlam_nn hmu_nn j₂ q.1 q.2 ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hk]
    have h1 : |z₁| ^ q.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₁
    have h2 : |z₂| ^ q.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₂
    calc kolmogorovKernel lam mu j₂ t q.1 q.2 * |z₁| ^ q.1 * |z₂| ^ q.2
        ≤ kolmogorovKernel lam mu j₂ t q.1 q.2 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hk) h2 (pow_nonneg (abs_nonneg _) q.2)
            (mul_nonneg hk zero_le_one)
      _ = kolmogorovKernel lam mu j₂ t q.1 q.2 := by ring
  let f₁ : ℕ × ℕ → ℝ := fun p ↦ stateProb P₁ X₁ Y₁ t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2
  let f₂ : ℕ × ℕ → ℝ := fun q ↦ stateProb P₂ X₂ Y₂ t q.1 q.2 * z₁ ^ q.1 * z₂ ^ q.2
  have hf₁ : Summable (fun p : ℕ × ℕ ↦ ‖f₁ p‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (summable_kolmogorovKernel hlam hmu hlam_nn hmu_nn j₁ ht)
    simpa [f₁, stateProb_eq_kolmogorovKernel P₁ X₁ Y₁ hlam hmu j₁ ht] using hnorm1 p
  have hf₂ : Summable (fun q : ℕ × ℕ ↦ ‖f₂ q‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      (summable_kolmogorovKernel hlam hmu hlam_nn hmu_nn j₂ ht)
    simpa [f₂, stateProb_eq_kolmogorovKernel P₂ X₂ Y₂ hlam hmu j₂ ht] using hnorm2 q
  have hprod : Summable (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ f₁ pq.1 * f₂ pq.2) :=
    Summable.of_norm_bounded
      (Summable.mul_of_nonneg hf₁ hf₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      fun pq ↦ by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hf₁.of_norm.tsum_mul_tsum hf₂.of_norm hprod]
  let toProd (x : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  let e : (Σ p : ℕ × ℕ, ((Finset.antidiagonal p.1) ×ˢ (Finset.antidiagonal p.2))) ≃
      (ℕ × ℕ) × (ℕ × ℕ) :=
    ⟨fun ⟨_, x, _⟩ ↦ toProd x,
      fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨(a + c, b + d), ⟨((a, c), (b, d)),
        Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr rfl, Finset.mem_antidiagonal.mpr rfl⟩⟩⟩,
      fun ⟨⟨n, k⟩, ⟨⟨⟨a, c⟩, ⟨b, d⟩⟩, h⟩⟩ ↦ by
        simp only [Finset.mem_product, Finset.mem_antidiagonal] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl,
      fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ rfl⟩
  rw [← e.tsum_eq]
  have hsig : Summable (fun x : (Σ p : ℕ × ℕ,
      ((Finset.antidiagonal p.1) ×ˢ (Finset.antidiagonal p.2))) ↦ f₁ (e x).1 * f₂ (e x).2) :=
    e.summable_iff.mpr hprod
  rw [hsig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun ⟨n, k⟩ ↦ ?_
  rw [tsum_fintype]
  simp_rw [show ∀ x : ↑((Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k)),
      f₁ (e ⟨(n, k), x⟩).1 * f₂ (e ⟨(n, k), x⟩).2 =
        f₁ (toProd x.1).1 * f₂ (toProd x.1).2 from fun _ ↦ rfl]
  rw [Finset.sum_coe_sort ((Finset.antidiagonal n) ×ˢ (Finset.antidiagonal k))
    (fun x ↦ f₁ (toProd x).1 * f₂ (toProd x).2)]
  have hker : stateProb P X Y t n k = kolmogorovKernel lam mu (j₁ + j₂) t n k :=
    stateProb_eq_kolmogorovKernel P X Y hlam hmu (j₁ + j₂) ht n k
  rw [hker, kolmogorovKernel_add hlam hmu j₁ j₂ ht n k,
    Finset.sum_mul, Finset.sum_mul,
    Finset.sum_product, Finset.Nat.antidiagonal_eq_map n, Finset.sum_map]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.Nat.antidiagonal_eq_map k, Finset.sum_map]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb_le : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  change kolmogorovKernel lam mu j₁ t a b * kolmogorovKernel lam mu j₂ t (n - a) (k - b) *
      z₁ ^ n * z₂ ^ k =
    (stateProb P₁ X₁ Y₁ t a b * z₁ ^ a * z₂ ^ b) *
      (stateProb P₂ X₂ Y₂ t (n - a) (k - b) * z₁ ^ (n - a) * z₂ ^ (k - b))
  rw [stateProb_eq_kolmogorovKernel P₁ X₁ Y₁ hlam hmu j₁ ht a b,
    stateProb_eq_kolmogorovKernel P₂ X₂ Y₂ hlam hmu j₂ ht (n - a) (k - b)]
  have hpow1 : z₁ ^ a * z₁ ^ (n - a) = z₁ ^ n := by rw [← pow_add, Nat.add_sub_cancel' ha_le]
  have hpow2 : z₂ ^ b * z₂ ^ (k - b) = z₂ ^ k := by rw [← pow_add, Nat.add_sub_cancel' hb_le]
  symm
  calc kolmogorovKernel lam mu j₁ t a b * z₁ ^ a * z₂ ^ b *
        (kolmogorovKernel lam mu j₂ t (n - a) (k - b) * z₁ ^ (n - a) * z₂ ^ (k - b))
      = kolmogorovKernel lam mu j₁ t a b * kolmogorovKernel lam mu j₂ t (n - a) (k - b) *
          (z₁ ^ a * z₁ ^ (n - a)) * (z₂ ^ b * z₂ ^ (k - b)) := by ring
    _ = kolmogorovKernel lam mu j₁ t a b * kolmogorovKernel lam mu j₂ t (n - a) (k - b) *
          z₁ ^ n * z₂ ^ k := by rw [hpow1, hpow2]

/-- **Branching identity (`\label{relazione1}`)**: for any initial spreader count `j : ℕ`,
`G_j(z₁, z₂, t) = G_1(z₁, z₂, t)^j` on `[-1, 1] × [-1, 1]` and `[0, ∞)`. -/
theorem bivariatePGF_eq_pow_one {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (X₁ Y₁ : ℝ → Ω₁ → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    [IsTwoDimBirthDeathProcess P₁ X₁ Y₁ lam mu 1]
    {z₁ z₂ t : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    bivariatePGF P X Y z₁ z₂ t = (bivariatePGF P₁ X₁ Y₁ z₁ z₂ t) ^ j := by
  suffices hcan : ∀ m : ℕ, ∀ (Q : Measure CanonicalSpace) [IsProbabilityMeasure Q]
      (A B : ℝ → CanonicalSpace → ℕ) [IsTwoDimBirthDeathProcess Q A B lam mu m],
      bivariatePGF Q A B z₁ z₂ t = (bivariatePGF P₁ X₁ Y₁ z₁ z₂ t) ^ m by
    have h0 := hcan j (canonicalMeasure lam mu hlam hmu hlam_nn hmu_nn j)
      canonicalSpreaders canonicalInactives
    rw [bivariatePGF_eq_tsum (lam := lam) (mu := mu)
      (canonicalMeasure lam mu hlam hmu hlam_nn hmu_nn j)
      canonicalSpreaders canonicalInactives j ht hz₁ hz₂] at h0
    rw [bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y j ht hz₁ hz₂]
    have heq :
        (∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) =
        ∑' p : ℕ × ℕ, stateProb (canonicalMeasure lam mu hlam hmu hlam_nn hmu_nn j)
          canonicalSpreaders canonicalInactives t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2 := by
      refine tsum_congr fun p ↦ ?_
      rw [stateProb_eq_kolmogorovKernel P X Y hlam hmu j ht p.1 p.2,
        stateProb_eq_kolmogorovKernel _ _ _ hlam hmu j ht p.1 p.2]
    rw [heq, h0]
  intro m
  induction m with
  | zero =>
    intro Q _ A B _
    rw [pow_zero, bivariatePGF_eq_tsum (lam := lam) (mu := mu) Q A B 0 ht hz₁ hz₂]
    have hsum1 : (∑' p : ℕ × ℕ, stateProb Q A B t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) =
        stateProb Q A B t 0 0 * z₁ ^ 0 * z₂ ^ 0 := by
      refine tsum_eq_single (0, 0) fun p hp ↦ ?_
      have h00 : ¬(p.1 = 0 ∧ p.2 = 0) := by
        intro ⟨h1, h2⟩
        exact hp (Prod.ext h1 h2)
      have hp00 : kolmogorovKernel lam mu 0 t p.1 p.2 = 0 := by
        let Z : ℝ → ℕ → ℕ → ℝ := fun _ n k ↦ if n = 0 ∧ k = 0 then 1 else 0
        have hZ := eq_kolmogorovKernel_of_hasDerivWithinAt hlam hmu 0 Z
          (fun n k ↦ rfl) (fun _ _ _ _ h ↦ (Nat.not_lt_zero _ h).elim)
          (fun u _ n k ↦ by
            convert hasDerivWithinAt_const u (Set.Ici 0) (Z u n k) using 1
            simp only [Z]
            split_ifs <;> simp_all)
          t ht p.1 p.2
        rw [← hZ]; simp [Z, h00]
      rw [stateProb_eq_kolmogorovKernel Q A B hlam hmu 0 ht p.1 p.2, hp00]
      simp
    have hker00 : stateProb Q A B t 0 0 = 1 := by
      have h1 := tsum_kolmogorovKernel_eq_one hlam hmu hlam_nn hmu_nn 0 ht
      have hsingle : (∑' p : ℕ × ℕ, kolmogorovKernel lam mu 0 t p.1 p.2) =
          kolmogorovKernel lam mu 0 t 0 0 := by
        refine tsum_eq_single (0, 0) fun p hp ↦ ?_
        have h00 : ¬(p.1 = 0 ∧ p.2 = 0) := by
          intro ⟨h1, h2⟩; exact hp (Prod.ext h1 h2)
        let Z : ℝ → ℕ → ℕ → ℝ := fun _ n k ↦ if n = 0 ∧ k = 0 then 1 else 0
        have hZ := eq_kolmogorovKernel_of_hasDerivWithinAt hlam hmu 0 Z
          (fun n k ↦ rfl) (fun _ _ _ _ h ↦ (Nat.not_lt_zero _ h).elim)
          (fun u _ n k ↦ by
            convert hasDerivWithinAt_const u (Set.Ici 0) (Z u n k) using 1
            simp only [Z]; split_ifs <;> simp_all)
          t ht p.1 p.2
        rw [← hZ]; simp [Z, h00]
      rw [hsingle] at h1
      rwa [stateProb_eq_kolmogorovKernel Q A B hlam hmu 0 ht 0 0]
    rw [hsum1, hker00]; simp
  | succ m ih =>
    intro Q _ A B _
    rw [pow_succ, ← ih (canonicalMeasure lam mu hlam hmu hlam_nn hmu_nn m)
      canonicalSpreaders canonicalInactives]
    exact bivariatePGF_add Q A B (canonicalMeasure lam mu hlam hmu hlam_nn hmu_nn m)
      canonicalSpreaders canonicalInactives P₁ X₁ Y₁ hlam hmu hlam_nn hmu_nn m 1 ht hz₁ hz₂

/-- Absorption probability equals `G_j(0, 1, t)` (`\label{Pa}`). -/
theorem absorptionProb_eq_bivariatePGF_zero_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ} (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    absorptionProb P X Y j t = bivariatePGF P X Y 0 1 t := by
  have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  rw [absorptionProb_def, bivariatePGF_def,
    ProbabilityTheory.jointPgf_zero_one hX.aemeasurable (Y t)]
  refine measureReal_congr ?_
  filter_upwards [IsTwoDimBirthDeathProcess.ae_mem_reachable (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht] with ω hω
  exact mem_absorbingStates_iff_fst_eq_zero_of_mem_reachable hω

/-- Joint continuity of `(z₁, z₂) ↦ bivariatePGF P X Y z₁ z₂ t` on `[-1, 1] × [-1, 1]`. -/
theorem continuousOn_bivariatePGF (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun q : ℝ × ℝ ↦ bivariatePGF P X Y q.1 q.2 t)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have hsum : Summable (fun p : ℕ × ℕ ↦ stateProb P X Y t p.1 p.2) := by
    have h := summable_kolmogorovKernel hlam hmu hlam_nn hmu_nn j ht
    exact h.congr fun p ↦ (stateProb_eq_kolmogorovKernel P X Y hlam hmu j ht p.1 p.2).symm
  have hcont_tsum :
      ContinuousOn (fun q : ℝ × ℝ ↦ ∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * q.1 ^ p.1 * q.2 ^ p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun p ↦ stateProb P X Y t p.1 p.2) ?_ hsum ?_
    · intro p
      exact ((continuous_const.mul (continuous_fst.pow p.1)).mul
        (continuous_snd.pow p.2)).continuousOn
    · intro p q hq
      have hsp := stateProb_nonneg P X Y t p.1 p.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hsp]
      have h1 : |q.1| ^ p.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr hq.1)
      have h2 : |q.2| ^ p.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr hq.2)
      calc stateProb P X Y t p.1 p.2 * |q.1| ^ p.1 * |q.2| ^ p.2
          ≤ stateProb P X Y t p.1 p.2 * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hsp) h2 (pow_nonneg (abs_nonneg _) p.2)
              (mul_nonneg hsp zero_le_one)
        _ = stateProb P X Y t p.1 p.2 := by ring
  refine hcont_tsum.congr fun q hq ↦ ?_
  exact bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y j ht
    (abs_le.mpr hq.1) (abs_le.mpr hq.2)

/-- Joint limit `lim_{(z₁, z₂) → (0, 1)} G_j(z₁, z₂, t) = p_{A_j}(t)` (`\label{Pa}`). -/
theorem tendsto_bivariatePGF_absorptionProb (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun q : ℝ × ℝ ↦ bivariatePGF P X Y q.1 q.2 t)
      (𝓝[Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1] (0, 1))
      (𝓝 (absorptionProb P X Y j t)) := by
  rw [absorptionProb_eq_bivariatePGF_zero_one (lam := lam) (mu := mu) P X Y j ht]
  exact (continuousOn_bivariatePGF P X Y hlam hmu hlam_nn hmu_nn j ht) (0, 1)
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩

/-- Series representation of the absorption probability: `p_{A_j}(t) = ∑' k, p_{0, j + k}(t)`. -/
theorem absorptionProb_eq_tsum (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ} (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    absorptionProb P X Y j t = ∑' k : ℕ, stateProb P X Y t 0 (j + k) := by
  have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  rw [absorptionProb_eq_bivariatePGF_zero_one (lam := lam) (mu := mu) P X Y j ht, bivariatePGF_def,
    ProbabilityTheory.jointPgf_zero_left_eq_tsum (μ := P) hX.aemeasurable hY.aemeasurable
      (by norm_num : |(1 : ℝ)| ≤ 1)]
  simp only [one_pow, mul_one, ← stateProb_def]
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ m.1 - j) ?_ ?_ ?_
  · rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h
    have h₁ : j ≤ m₁ := by
      by_contra hlt
      exact hm₁ (stateProb_eq_zero_of_lt lam mu j ht (by omega))
    have h₂ : j ≤ m₂ := by
      by_contra hlt
      exact hm₂ (stateProb_eq_zero_of_lt lam mu j ht (by omega))
    change m₁ - j = m₂ - j at h
    exact Subtype.ext (show m₁ = m₂ by omega)
  · intro k hk
    exact ⟨⟨j + k, hk⟩, by simp⟩
  · rintro ⟨m, hm⟩
    have hm_ge : j ≤ m := by
      by_contra hlt
      exact hm (stateProb_eq_zero_of_lt lam mu j ht (by omega))
    simp [Nat.add_sub_of_le hm_ge]

end BranchingAndAbsorption

end Papers.arxiv_2405_06123
