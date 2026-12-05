module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.MagnusBase
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Magnus Truncation Error Without Convergence (Appendix C)

This module proves the exact finite-order cancellation and integral-remainder truncation error
bound from Appendix C of `arXiv:2404.02966` (main.tex:L661–738), valid for arbitrary `q ≥ 1` and
`t ≥ 0` without requiring convergence of the full Magnus series:

* `truncatedMagnus_poly_cancellation`: exact algebraic cancellation of all degree-`≤ q` terms
  in `∑_{j=1}^q ∑_{r=0}^{q-j} (1 / (r + 1)!) ad_{Ω̄_q}^r(Ω_j') - A(t)`, retaining the surviving
  higher-degree (`m + j ≥ q + 1`) nested commutator sums.
* `hasDerivAt_exp_neg_truncatedMagnus_mul_dyson`: exact derivative identity for
  `e^{-Ω̄_q(t)} U(t)` (repaired main.tex:L720).
* `norm_dysonSeriesLeft_sub_exp_truncatedMagnus_le`: integral-remainder truncation error bound
  for `‖U(t) - e^{Ω̄_q(t)}‖` (repaired main.tex:L735), directly feeding Theorem 1.

## Main results

* `Papers.arxiv_2404_02966.truncatedMagnus_poly_cancellation`
* `hasDerivAt_exp_neg_truncatedMagnus_mul_dyson`
* `norm_dysonSeriesLeft_sub_exp_truncatedMagnus_le`
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section AppendixC

/-- Exact finite-order cancellation (repaired Appendix C, main.tex:L698–720): all terms of degree
`≤ q` in `∑_{j=1}^q ∑_{r=0}^{q-j} (1/(r+1)!) ad_{Ω̄}^r(Ω_j') - A(t)` vanish identically, leaving
solely the higher-degree (`m + j ≥ q + 1`) nested commutator sums. -/
lemma truncatedMagnus_poly_cancellation {n : ℕ} (A : ℝ → QubitOp n) {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    let Ω_cut : ℕ → QubitOp n := fun i => if i ≤ q then magnusTerm A i t else 0
    (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
        ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
          adPow (truncatedMagnus A q t) r (magnusDeriv A j t)) -
      A t =
    ∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
      ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
        ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
          nestedCommSum Ω_cut (magnusDeriv A j t) r m := by
  intro Ω_cut
  have hsplit_term : ∀ j ∈ Finset.Icc 1 q, ∀ r ∈ Finset.range (q - j + 1),
      adPow (truncatedMagnus A q t) r (magnusDeriv A j t) =
        (∑ m ∈ Finset.range (q - j + 1), nestedCommSum (fun i => magnusTerm A i t)
          (magnusDeriv A j t) r m) +
        (∑ m ∈ Finset.Icc (q - j + 1) (r * q), nestedCommSum Ω_cut (magnusDeriv A j t) r m) := by
    intro j hj r hr
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
    have hr_le : r ≤ q - j := by rw [Finset.mem_range] at hr; omega
    rw [truncatedMagnus_eq, adPow_sum_eq_sum_nestedCommSum (fun i => magnusTerm A i t) q]
    have hlow_agree : ∀ m ∈ Finset.range (q - j + 1),
        nestedCommSum Ω_cut (magnusDeriv A j t) r m =
          nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A j t) r m := by
      intro m hm
      rw [Finset.mem_range] at hm
      exact nestedCommSum_congr _ fun i _ him => by dsimp [Ω_cut]; simp [show i ≤ q by omega]
    by_cases hcmp : q - j + 1 ≤ r * q + 1
    · rw [← Finset.sum_range_add_sum_Ico _ hcmp]
      congr 1
      exact Finset.sum_congr rfl fun m hm => hlow_agree m hm
    · push Not at hcmp
      have hempty : Finset.Icc (q - j + 1) (r * q) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, add_zero]
      have hcut : ∀ i, q < i → Ω_cut i = 0 := fun i hi => by
        dsimp [Ω_cut]; simp [Nat.not_le.mpr hi]
      have hpad : ∑ m ∈ Finset.range (r * q + 1), nestedCommSum Ω_cut (magnusDeriv A j t) r m =
          ∑ m ∈ Finset.range (q - j + 1), nestedCommSum Ω_cut (magnusDeriv A j t) r m := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
        rw [Finset.mem_range] at hm
        exact nestedCommSum_cut_eq_zero_of_gt hcut _ (by omega)
      rw [hpad]
      exact Finset.sum_congr rfl fun m hm => hlow_agree m hm
  have hsum_split :
      (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
            adPow (truncatedMagnus A q t) r (magnusDeriv A j t)) =
      (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
            ∑ m ∈ Finset.range (q - j + 1),
              nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A j t) r m) +
      (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
            ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
              nestedCommSum Ω_cut (magnusDeriv A j t) r m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hsplit_term j hj r hr, smul_add]
  have hlow_eq :
      ∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
            ∑ m ∈ Finset.range (q - j + 1),
              nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A j t) r m = A t := by
    have hstep1 :
        ∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
            ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
              ∑ m ∈ Finset.range (q - j + 1),
                nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A j t) r m =
        ∑ j ∈ Finset.range q, ∑ m ∈ Finset.range (q - j),
          ∑ r ∈ Finset.range (m + 1),
            ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
              nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (j + 1) t) r m := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
        have hsub : q - (j - 1) = q - j + 1 := by omega
        rw [Nat.sub_add_cancel hj1, hsub]
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_).symm
        rw [Finset.mem_range] at hr
        rw [nestedCommSum_eq_zero_of_lt _ _ (by omega), smul_zero]
    rw [hstep1]
    have hstep2 :
        ∑ j ∈ Finset.range q, ∑ m ∈ Finset.range (q - j),
          ∑ r ∈ Finset.range (m + 1),
            ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
              nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (j + 1) t) r m =
        ∑ D ∈ Finset.range q, ∑ p ∈ Finset.antidiagonal D,
          ∑ r ∈ Finset.range (p.1 + 1),
            ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
              nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (p.2 + 1) t) r p.1 := by
      rw [Finset.sum_sigma' (Finset.range q) (fun j => Finset.range (q - j))
          (fun j m => ∑ r ∈ Finset.range (m + 1),
            ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
              nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (j + 1) t) r m),
        Finset.sum_sigma' (Finset.range q) (fun D => Finset.antidiagonal D)
          (fun _ p => ∑ r ∈ Finset.range (p.1 + 1),
            ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
              nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (p.2 + 1) t) r p.1)]
      refine Finset.sum_bij (fun x _ => ⟨x.2 + x.1, (x.2, x.1)⟩) ?_ ?_ ?_ ?_
      · intro ⟨j, m⟩ hjm
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hjm ⊢
        exact ⟨by omega, trivial⟩
      · intro ⟨j₁, m₁⟩ _ ⟨j₂, m₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
        exact Sigma.ext h.2.2 (heq_of_eq h.2.1)
      · intro ⟨D, ⟨m, j⟩⟩ hD
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hD
        refine ⟨⟨j, m⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · simp [hD.2]
      · intro ⟨j, m⟩ _; rfl
    rw [hstep2]
    simp_rw [magnus_degree_slice_eq A t]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro D _ hD; simp [hD]
    · intro hnot; exact absurd (Finset.mem_range.mpr hq) hnot
  rw [hsum_split, hlow_eq, add_sub_cancel_left]

/-- Exact derivative formula for `e^{-Ω̄_q(t)} U(t)` (repaired Appendix C, main.tex:L720). -/
theorem hasDerivAt_exp_neg_truncatedMagnus_mul_dyson {n : ℕ} {A : ℝ → QubitOp n}
    (hA : Continuous A) {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    let Ω_cut : ℕ → QubitOp n := fun i => if i ≤ q then magnusTerm A i t else 0
    HasDerivAt (fun s => NormedSpace.exp (-truncatedMagnus A q s) * TauCeti.dysonSeriesLeft A s)
      (-NormedSpace.exp (-truncatedMagnus A q t) *
        ((∑ j ∈ Finset.Icc 1 q,
            ∫ v in (0 : ℝ)..1,
              ((1 - v) ^ (q - j + 1) / ((q - j + 1).factorial : ℝ)) •
                (NormedSpace.exp (v • truncatedMagnus A q t) *
                  adPow (truncatedMagnus A q t) (q - j + 1) (magnusDeriv A j t) *
                  NormedSpace.exp ((-v) • truncatedMagnus A q t))) +
         (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
            ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
              ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
                nestedCommSum Ω_cut (magnusDeriv A j t) r m)) *
        TauCeti.dysonSeriesLeft A t) t := by
  intro Ω_cut
  have hL := hasDerivAt_exp_neg_comp_eq_integral (hasDerivAt_truncatedMagnus hA q t)
  have hR := TauCeti.hasDerivAt_dysonSeriesLeft hA t
  convert hL.mul hR using 1
  -- Pull `-exp(-Ω̄)` left and `dysonSeriesLeft` right to isolate the integral minus `A t`
  have hstep :
      (-NormedSpace.exp (-truncatedMagnus A q t) *
        ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • truncatedMagnus A q t) *
          truncatedMagnusDeriv A q t * NormedSpace.exp ((-x) • truncatedMagnus A q t)) *
        TauCeti.dysonSeriesLeft A t +
      NormedSpace.exp (-truncatedMagnus A q t) * (A t * TauCeti.dysonSeriesLeft A t) =
      -NormedSpace.exp (-truncatedMagnus A q t) *
        ((∫ x in (0 : ℝ)..1, NormedSpace.exp (x • truncatedMagnus A q t) *
          truncatedMagnusDeriv A q t * NormedSpace.exp ((-x) • truncatedMagnus A q t)) - A t) *
        TauCeti.dysonSeriesLeft A t := by
    noncomm_ring
  rw [hstep]
  congr 2
  have hint_sum :
      ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • truncatedMagnus A q t) *
        truncatedMagnusDeriv A q t * NormedSpace.exp ((-x) • truncatedMagnus A q t) =
      ∑ j ∈ Finset.Icc 1 q,
        ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • truncatedMagnus A q t) *
          magnusDeriv A j t * NormedSpace.exp ((-x) • truncatedMagnus A q t) := by
    have hcongr : ∀ x : ℝ,
        NormedSpace.exp (x • truncatedMagnus A q t) * truncatedMagnusDeriv A q t *
          NormedSpace.exp ((-x) • truncatedMagnus A q t) =
        ∑ j ∈ Finset.Icc 1 q,
          NormedSpace.exp (x • truncatedMagnus A q t) * magnusDeriv A j t *
            NormedSpace.exp ((-x) • truncatedMagnus A q t) := by
      intro x
      rw [truncatedMagnusDeriv_eq, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hcongr]
    refine intervalIntegral_finset_sum_fun (Finset.Icc 1 q) fun j _ => ?_
    have he : Continuous (fun u : ℝ => NormedSpace.exp (u • truncatedMagnus A q t)) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const _ u).continuousAt
    exact ((he.mul_const _).mul (he.comp continuous_neg)).intervalIntegrable 0 1
  rw [hint_sum]
  have htay_sum :
      ∑ j ∈ Finset.Icc 1 q,
        ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • truncatedMagnus A q t) *
          magnusDeriv A j t * NormedSpace.exp ((-x) • truncatedMagnus A q t) =
      (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
        ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
          adPow (truncatedMagnus A q t) r (magnusDeriv A j t)) +
      (∑ j ∈ Finset.Icc 1 q,
        ∫ v in (0 : ℝ)..1, ((1 - v) ^ (q - j + 1) / ((q - j + 1).factorial : ℝ)) •
          (NormedSpace.exp (v • truncatedMagnus A q t) *
            adPow (truncatedMagnus A q t) (q - j + 1) (magnusDeriv A j t) *
            NormedSpace.exp ((-v) • truncatedMagnus A q t))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      integral_conj_exp_taylor (truncatedMagnus A q t) (magnusDeriv A j t) (q - j)
  rw [htay_sum]
  have hcancel := truncatedMagnus_poly_cancellation A hq t
  rw [← hcancel]
  abel

/-- Appendix C norm bound for the Magnus truncation error (repaired main.tex:L735), valid for ALL
`t ≥ 0` and ALL `q ≥ 1` without requiring convergence of the full Magnus series:
`‖U(t) - exp(Ω̄_q(t))‖` is bounded by the integral over `[0, t]` of the `ad_{Ω̄}^{q-j+1}(Ω_j')`
remainders plus the surviving degree-`≥ q + 1` nested commutator sums. -/
theorem norm_dysonSeriesLeft_sub_exp_truncatedMagnus_le {n : ℕ} {A : ℝ → QubitOp n}
    (hA : Continuous A) (hskew : ∀ s, star (A s) = -A s) {q : ℕ} (hq : 1 ≤ q)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.dysonSeriesLeft A t - NormedSpace.exp (truncatedMagnus A q t)‖ ≤
      ∫ s in (0 : ℝ)..t,
        ((∑ j ∈ Finset.Icc 1 q,
            ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
              ‖adPow (truncatedMagnus A q s) (q - j + 1) (magnusDeriv A j s)‖) +
         (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
            ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
              ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
                ‖nestedCommSum (fun i => if i ≤ q then magnusTerm A i s else 0)
                  (magnusDeriv A j s) r m‖)) := by
  let U : ℝ → QubitOp n := TauCeti.dysonSeriesLeft A
  let Ωb : ℝ → QubitOp n := truncatedMagnus A q
  have hΩb_skew : ∀ s, star (Ωb s) = -Ωb s := fun s => by
    rw [show Ωb s = ∑ j ∈ Finset.Icc 1 q, magnusTerm A j s from truncatedMagnus_eq A q s,
      star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (magnusTerm_skew hA hskew j s).2
  have hΩb_unit : ∀ s, NormedSpace.exp (Ωb s) ∈ unitary (QubitOp n) :=
    fun s => exp_mem_unitary_of_skew (hΩb_skew s)
  have hΩb_neg_unit : ∀ s, NormedSpace.exp (-Ωb s) ∈ unitary (QubitOp n) := fun s =>
    exp_mem_unitary_of_skew (by rw [star_neg, hΩb_skew s, neg_neg])
  have hU_unit : ∀ s, U s ∈ unitary (QubitOp n) := by
    intro s
    have hOp : MulOpposite.op (U s) ∈ unitary (QubitOp n)ᵐᵒᵖ := by
      rw [show U s = TauCeti.dysonSeriesLeft A s from rfl, TauCeti.op_dysonSeriesLeft]
      refine TauCeti.dysonSeries_mem_unitary (MulOpposite.continuous_op.comp hA) ?_ s
      intro u
      dsimp only [Function.comp_apply]
      rw [← MulOpposite.op_star, hskew u, MulOpposite.op_neg]
    rw [Unitary.mem_iff] at hOp ⊢
    constructor
    · apply MulOpposite.op_injective
      simpa [MulOpposite.op_mul, MulOpposite.op_star] using hOp.2
    · apply MulOpposite.op_injective
      simpa [MulOpposite.op_mul, MulOpposite.op_star] using hOp.1
  let F : ℝ → QubitOp n := fun s => NormedSpace.exp (-Ωb s) * U s
  let F' : ℝ → QubitOp n := fun s =>
    -NormedSpace.exp (-Ωb s) *
      ((∑ j ∈ Finset.Icc 1 q,
          ∫ v in (0 : ℝ)..1,
            ((1 - v) ^ (q - j + 1) / ((q - j + 1).factorial : ℝ)) •
              (NormedSpace.exp (v • Ωb s) *
                adPow (Ωb s) (q - j + 1) (magnusDeriv A j s) *
                NormedSpace.exp ((-v) • Ωb s))) +
       (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
            ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
              nestedCommSum (fun i => if i ≤ q then magnusTerm A i s else 0)
                (magnusDeriv A j s) r m)) * U s
  have hF_deriv : ∀ s, HasDerivAt F (F' s) s :=
    hasDerivAt_exp_neg_truncatedMagnus_mul_dyson hA hq
  have hΩb_cont : Continuous Ωb := by
    have hfun : Ωb = fun s => ∑ j ∈ Finset.Icc 1 q, magnusTerm A j s :=
      funext (truncatedMagnus_eq A q)
    rw [hfun]
    exact continuous_finset_sum_fun (Finset.Icc 1 q) fun j _ => continuous_magnusTerm hA j
  have hΩb'_cont : Continuous (truncatedMagnusDeriv A q) := by
    have hfun : truncatedMagnusDeriv A q = fun s => ∑ j ∈ Finset.Icc 1 q, magnusDeriv A j s :=
      funext (truncatedMagnusDeriv_eq A q)
    rw [hfun]
    exact continuous_finset_sum_fun (Finset.Icc 1 q) fun j _ => continuous_magnusDeriv hA j
  have hU_cont : Continuous U :=
    continuous_iff_continuousAt.mpr fun s => (TauCeti.hasDerivAt_dysonSeriesLeft hA s).continuousAt
  have hF'_cont : Continuous F' := by
    have hexp_c1 : ContDiff ℝ 1 (NormedSpace.exp : QubitOp n → QubitOp n) :=
      NormedSpace.contDiff_exp ℝ
    have hfderiv_cont : Continuous (fun X : QubitOp n => fderiv ℝ NormedSpace.exp X) :=
      hexp_c1.continuous_fderiv one_ne_zero
    have hF'_eq : F' = fun s =>
        fderiv ℝ NormedSpace.exp (-Ωb s) (-truncatedMagnusDeriv A q s) * U s +
          NormedSpace.exp (-Ωb s) * (A s * U s) := by
      funext s
      have hL : HasDerivAt (fun u => NormedSpace.exp (-Ωb u))
          (fderiv ℝ NormedSpace.exp (-Ωb s) (-truncatedMagnusDeriv A q s)) s :=
        ((hexp_c1.differentiable one_ne_zero (-Ωb s)).hasFDerivAt).comp_hasDerivAt s
          (hasDerivAt_truncatedMagnus hA q s).neg
      have hR := TauCeti.hasDerivAt_dysonSeriesLeft hA s
      exact (hF_deriv s).unique (hL.mul hR)
    rw [hF'_eq]
    have h1 : Continuous (fun s =>
        fderiv ℝ NormedSpace.exp (-Ωb s) (-truncatedMagnusDeriv A q s)) :=
      (hfderiv_cont.comp hΩb_cont.neg).clm_apply hΩb'_cont.neg
    have h2 : Continuous (fun s => NormedSpace.exp (-Ωb s)) :=
      hexp_c1.continuous.comp hΩb_cont.neg
    exact (h1.mul hU_cont).add (h2.mul (hA.mul hU_cont))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hF_deriv s) (hF'_cont.intervalIntegrable 0 t)
  have hF0 : F 0 = 1 := by simp [F, Ωb, U]
  have hnorm_eq : ‖U t - NormedSpace.exp (Ωb t)‖ = ‖F t - 1‖ := by
    have hmul : U t - NormedSpace.exp (Ωb t) = NormedSpace.exp (Ωb t) * (F t - 1) := by
      dsimp [F]
      rw [mul_sub, mul_one, ← mul_assoc,
        ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
        add_neg_cancel, NormedSpace.exp_zero, one_mul]
    rw [hmul, norm_mul_left_of_mem_unitary (hΩb_unit t)]
  have hF'_le : ∀ s : ℝ,
      ‖F' s‖ ≤
        (∑ j ∈ Finset.Icc 1 q,
            ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
              ‖adPow (Ωb s) (q - j + 1) (magnusDeriv A j s)‖) +
         (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
            ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
              ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
                ‖nestedCommSum (fun i => if i ≤ q then magnusTerm A i s else 0)
                  (magnusDeriv A j s) r m‖) := by
    intro s
    dsimp only [F']
    rw [norm_mul_right_of_mem_unitary (hU_unit s), neg_mul, norm_neg,
      norm_mul_left_of_mem_unitary (hΩb_neg_unit s)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ j ∈ Finset.Icc 1 q,
              ∫ v in (0 : ℝ)..1,
                ((1 - v) ^ (q - j + 1) / ((q - j + 1).factorial : ℝ)) •
                  (NormedSpace.exp (v • Ωb s) *
                    adPow (Ωb s) (q - j + 1) (magnusDeriv A j s) *
                    NormedSpace.exp ((-v) • Ωb s))‖
          ≤ ∑ j ∈ Finset.Icc 1 q,
              ‖∫ v in (0 : ℝ)..1,
                ((1 - v) ^ (q - j + 1) / ((q - j + 1).factorial : ℝ)) •
                  (NormedSpace.exp (v • Ωb s) *
                    adPow (Ωb s) (q - j + 1) (magnusDeriv A j s) *
                    NormedSpace.exp ((-v) • Ωb s))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 q,
              ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
                ‖adPow (Ωb s) (q - j + 1) (magnusDeriv A j s)‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc ‖∫ v in (0 : ℝ)..1,
                    ((1 - v) ^ (q - j + 1) / ((q - j + 1).factorial : ℝ)) •
                      (NormedSpace.exp (v • Ωb s) *
                        adPow (Ωb s) (q - j + 1) (magnusDeriv A j s) *
                        NormedSpace.exp ((-v) • Ωb s))‖
                ≤ ∫ v in (0 : ℝ)..1,
                    ‖((1 - v) ^ (q - j + 1) / ((q - j + 1).factorial : ℝ)) •
                      (NormedSpace.exp (v • Ωb s) *
                        adPow (Ωb s) (q - j + 1) (magnusDeriv A j s) *
                        NormedSpace.exp ((-v) • Ωb s))‖ :=
                  intervalIntegral.norm_integral_le_integral_norm zero_le_one
              _ = ∫ v in (0 : ℝ)..1,
                    ((1 - v) ^ (q - j + 1) / ((q - j + 1).factorial : ℝ)) *
                      ‖adPow (Ωb s) (q - j + 1) (magnusDeriv A j s)‖ := by
                  refine intervalIntegral.integral_congr fun v hv => ?_
                  rw [Set.uIcc_of_le zero_le_one] at hv
                  have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
                  have hU1 : NormedSpace.exp (v • Ωb s) ∈ unitary (QubitOp n) :=
                    exp_mem_unitary_of_skew
                      (by rw [star_smul, star_trivial, hΩb_skew s, smul_neg])
                  have hU2 : NormedSpace.exp ((-v) • Ωb s) ∈ unitary (QubitOp n) :=
                    exp_mem_unitary_of_skew
                      (by rw [star_smul, star_trivial, hΩb_skew s, smul_neg])
                  rw [norm_smul, Real.norm_of_nonneg (by positivity),
                    norm_mul_right_of_mem_unitary hU2, norm_mul_left_of_mem_unitary hU1]
              _ = ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
                    ‖adPow (Ωb s) (q - j + 1) (magnusDeriv A j s)‖ := by
                  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
                  have hsub : ∫ v in (0 : ℝ)..1, (1 - v) ^ (q - j + 1) =
                      (1 : ℝ) / ((q - j + 2 : ℕ) : ℝ) := by
                    have hcomp := intervalIntegral.integral_comp_sub_left
                      (fun x : ℝ => x ^ (q - j + 1)) (1 : ℝ) (a := 0) (b := 1)
                    simp only [sub_zero, sub_self, integral_pow, one_pow,
                      zero_pow (Nat.succ_ne_zero _)] at hcomp
                    have hcast : ((q - j + 1 : ℕ) : ℝ) + 1 = ((q - j + 2 : ℕ) : ℝ) := by
                      exact_mod_cast (by omega : q - j + 1 + 1 = q - j + 2)
                    rw [hcast] at hcomp
                    exact hcomp
                  rw [hsub, show q - j + 2 = (q - j + 1) + 1 by omega,
                    Nat.factorial_succ (q - j + 1), Nat.cast_mul]
                  field_simp
    · calc ‖∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
              ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
                ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
                  nestedCommSum (fun i => if i ≤ q then magnusTerm A i s else 0)
                    (magnusDeriv A j s) r m‖
          ≤ ∑ j ∈ Finset.Icc 1 q,
              ‖∑ r ∈ Finset.range (q - j + 1),
                ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
                  ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
                    nestedCommSum (fun i => if i ≤ q then magnusTerm A i s else 0)
                      (magnusDeriv A j s) r m‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
              ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
                ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
                  ‖nestedCommSum (fun i => if i ≤ q then magnusTerm A i s else 0)
                    (magnusDeriv A j s) r m‖ := by
            refine Finset.sum_le_sum fun j _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hRHS_cont : Continuous (fun s =>
      (∑ j ∈ Finset.Icc 1 q,
          ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
            ‖adPow (Ωb s) (q - j + 1) (magnusDeriv A j s)‖) +
       (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
            ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
              ‖nestedCommSum (fun i => if i ≤ q then magnusTerm A i s else 0)
                (magnusDeriv A j s) r m‖)) := by
    refine (continuous_finset_sum_fun _ fun j _ =>
      continuous_const.mul (continuous_adPow hΩb_cont (continuous_magnusDeriv hA j) _).norm).add
      (continuous_finset_sum_fun _ fun j _ => continuous_finset_sum_fun _ fun r _ =>
        continuous_const.mul (continuous_finset_sum_fun _ fun m _ => ?_))
    refine (continuous_nestedCommSum (fun i => ?_) (continuous_magnusDeriv hA j) r m).norm
    by_cases hi : i ≤ q
    · simp only [hi, ↓reduceIte]; exact continuous_magnusTerm hA i
    · simp only [hi, ↓reduceIte]; exact continuous_const
  calc ‖U t - NormedSpace.exp (Ωb t)‖ = ‖F t - 1‖ := hnorm_eq
    _ = ‖∫ s in (0 : ℝ)..t, F' s‖ := by rw [← hF0, ← hftc]
    _ ≤ ∫ s in (0 : ℝ)..t, ‖F' s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ _ := intervalIntegral.integral_mono_on ht (hF'_cont.norm.intervalIntegrable 0 t)
          (hRHS_cont.intervalIntegrable 0 t) (fun s _ => hF'_le s)

end AppendixC

section AppendixCCounterexample

private def ceSite0 : Lattice 1 := ⟨0, mem_lattice.mpr (by omega)⟩

private def ceEquivBool : (Lattice 1 → Bool) ≃ Bool where
  toFun f := f ceSite0
  invFun b _ := b
  left_inv f := funext fun ⟨x, hx⟩ => by
    have hx0 : x = 0 := by have := mem_lattice.mp hx; omega
    subst hx0; rfl
  right_inv _ := rfl

private lemma ce_sum_config (f : (Lattice 1 → Bool) → ℂ) :
    ∑ ρ : Lattice 1 → Bool, f ρ = f (fun _ => true) + f (fun _ => false) := by
  rw [← ceEquivBool.symm.sum_comp, Fintype.sum_bool]
  rfl

private def ceZ : QubitOp 1 :=
  fun σ τ => if σ ceSite0 = τ ceSite0 then (if σ ceSite0 then (-1 : ℂ) else 1) else 0

private def ceX : QubitOp 1 :=
  fun σ τ => if σ ceSite0 = τ ceSite0 then 0 else (1 : ℂ)

private def ceY : QubitOp 1 :=
  fun σ τ =>
    match σ ceSite0, τ ceSite0 with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

private lemma ceZ_herm : ceZ.IsHermitian := by
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  cases hσ : σ ceSite0 <;> cases hτ : τ ceSite0 <;> simp [ceZ, hσ, hτ]

private lemma ceX_herm : ceX.IsHermitian := by
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  cases hσ : σ ceSite0 <;> cases hτ : τ ceSite0 <;> simp [ceX, hσ, hτ]

private lemma ceY_herm : ceY.IsHermitian := by
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  cases hσ : σ ceSite0 <;> cases hτ : τ ceSite0 <;> simp [ceY, hσ, hτ]

private lemma ceZ_sq : ceZ * ceZ = 1 := by
  ext σ τ
  rw [Matrix.mul_apply, ce_sum_config, Matrix.one_apply]
  have heq : (σ = τ) ↔ (σ ceSite0 = τ ceSite0) :=
    ⟨fun h => congrFun h ceSite0, fun h => ceEquivBool.injective h⟩
  simp_rw [heq]
  cases hσ : σ ceSite0 <;> cases hτ : τ ceSite0 <;> simp [ceZ, hσ, hτ]

private lemma ceX_sq : ceX * ceX = 1 := by
  ext σ τ
  rw [Matrix.mul_apply, ce_sum_config, Matrix.one_apply]
  have heq : (σ = τ) ↔ (σ ceSite0 = τ ceSite0) :=
    ⟨fun h => congrFun h ceSite0, fun h => ceEquivBool.injective h⟩
  simp_rw [heq]
  cases hσ : σ ceSite0 <;> cases hτ : τ ceSite0 <;> simp [ceX, hσ, hτ]

private lemma ceY_sq : ceY * ceY = 1 := by
  ext σ τ
  rw [Matrix.mul_apply, ce_sum_config, Matrix.one_apply]
  have heq : (σ = τ) ↔ (σ ceSite0 = τ ceSite0) :=
    ⟨fun h => congrFun h ceSite0, fun h => ceEquivBool.injective h⟩
  simp_rw [heq]
  cases hσ : σ ceSite0 <;> cases hτ : τ ceSite0 <;> simp [ceY, hσ, hτ, Complex.I_mul_I]

private lemma norm_ceZ : ‖ceZ‖ = 1 :=
  norm_of_mem_unitary (Unitary.mem_iff.mpr ⟨by rw [show star ceZ = ceZ from ceZ_herm, ceZ_sq],
    by rw [show star ceZ = ceZ from ceZ_herm, ceZ_sq]⟩)

private lemma norm_ceX : ‖ceX‖ = 1 :=
  norm_of_mem_unitary (Unitary.mem_iff.mpr ⟨by rw [show star ceX = ceX from ceX_herm, ceX_sq],
    by rw [show star ceX = ceX from ceX_herm, ceX_sq]⟩)

private lemma norm_ceY : ‖ceY‖ = 1 :=
  norm_of_mem_unitary (Unitary.mem_iff.mpr ⟨by rw [show star ceY = ceY from ceY_herm, ceY_sq],
    by rw [show star ceY = ceY from ceY_herm, ceY_sq]⟩)

private lemma lie_ceZ_ceX : ⁅ceZ, ceX⁆ = (2 * Complex.I) • ceY := by
  ext σ τ
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    ce_sum_config, ce_sum_config]
  cases hσ : σ ceSite0 <;> cases hτ : τ ceSite0 <;>
    simp [ceZ, ceX, ceY, hσ, hτ, mul_assoc] <;> ring

private lemma lie_ceZ_ceY : ⁅ceZ, ceY⁆ = (-2 * Complex.I) • ceX := by
  ext σ τ
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    ce_sum_config, ce_sum_config]
  cases hσ : σ ceSite0 <;> cases hτ : τ ceSite0 <;> simp [ceZ, ceX, ceY, hσ, hτ] <;> ring

private lemma lie_ceX_ceY : ⁅ceX, ceY⁆ = (2 * Complex.I) • ceZ := by
  ext σ τ
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    ce_sum_config, ce_sum_config]
  cases hσ : σ ceSite0 <;> cases hτ : τ ceSite0 <;> simp [ceZ, ceX, ceY, hσ, hτ] <;> ring

private lemma heisenbergEvol_ceZ_ceX (s : ℝ) :
    heisenbergEvol ceZ s ceX = Real.cos (2 * s) • ceX - Real.sin (2 * s) • ceY := by
  let F : ℝ → QubitOp 1 := fun u => Real.cos (2 * u) • ceX - Real.sin (2 * u) • ceY
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (Complex.I • ⁅ceZ, F u⁆) u := fun u => by
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * u) * 2) u :=
      (Real.hasDerivAt_cos (2 * u)).comp u h2
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * u) * 2) u :=
      (Real.hasDerivAt_sin (2 * u)).comp u h2
    have hsub : HasDerivAt F ((-Real.sin (2 * u) * 2) • ceX - (Real.cos (2 * u) * 2) • ceY) u :=
      (hcos.smul_const ceX).sub (hsin.smul_const ceY)
    convert hsub using 1
    have hlie : ⁅ceZ, F u⁆ =
        Real.cos (2 * u) • ⁅ceZ, ceX⁆ - Real.sin (2 * u) • ⁅ceZ, ceY⁆ := by
      dsimp only [F]
      simp only [Ring.lie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    rw [hlie, lie_ceZ_ceX, lie_ceZ_ceY, smul_sub]
    have hterm1 : Complex.I • (Real.cos (2 * u) • ((2 * Complex.I) • ceY)) =
        (-(Real.cos (2 * u) * 2)) • ceY := by
      ext σ τ
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * ((Real.cos (2 * u) : ℂ) * ((2 * Complex.I) * ceY σ τ))
          = 2 * (Complex.I * Complex.I) * (Real.cos (2 * u) : ℂ) * ceY σ τ := by ring
        _ = -((Real.cos (2 * u) : ℂ) * 2) * ceY σ τ := by rw [hI]; ring
    have hterm2 : Complex.I • (Real.sin (2 * u) • ((-2 * Complex.I) • ceX)) =
        (Real.sin (2 * u) * 2) • ceX := by
      ext σ τ
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * ((Real.sin (2 * u) : ℂ) * ((-2 * Complex.I) * ceX σ τ))
          = -2 * (Complex.I * Complex.I) * (Real.sin (2 * u) : ℂ) * ceX σ τ := by ring
        _ = (Real.sin (2 * u) : ℂ) * 2 * ceX σ τ := by rw [hI]; ring
    rw [hterm1, hterm2, neg_smul, neg_mul, neg_smul]
    abel
  let g : ℝ → QubitOp 1 := fun u => timeEvol ceZ u * F u * timeEvol ceZ (-u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := fun u => by
    have hL := hasDerivAt_timeEvol_right ceZ u
    have hR := hasDerivAt_timeEvol_neg ceZ u
    have hprod : HasDerivAt g
        ((timeEvol ceZ u * (-Complex.I • ceZ) * F u +
            timeEvol ceZ u * (Complex.I • ⁅ceZ, F u⁆)) * timeEvol ceZ (-u) +
          (timeEvol ceZ u * F u) * ((Complex.I • ceZ) * timeEvol ceZ (-u))) u :=
      (hL.mul (hF_deriv u)).mul hR
    convert hprod using 1
    simp only [Ring.lie_def, mul_sub, sub_mul, add_mul, smul_sub, smul_mul_assoc,
      mul_smul_comm, neg_smul, neg_mul, mul_neg, ← mul_assoc]
    abel
  have hconst : g s = g 0 := is_const_of_deriv_eq_zero (fun u => (hg_deriv u).differentiableAt)
    (fun u => (hg_deriv u).deriv) s 0
  have hg0 : g 0 = ceX := by
    simp only [g, F, neg_zero, timeEvol_zero, mul_zero, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, sub_zero, one_mul, mul_one]
  rw [hg0] at hconst
  calc heisenbergEvol ceZ s ceX = timeEvol ceZ (-s) * ceX * timeEvol ceZ s :=
        heisenbergEvol_eq_timeEvol ceZ s ceX
    _ = timeEvol ceZ (-s) * (timeEvol ceZ s * F s * timeEvol ceZ (-s)) * timeEvol ceZ s := by
        rw [← hconst]
    _ = (timeEvol ceZ (-s) * timeEvol ceZ s) * F s * (timeEvol ceZ (-s) * timeEvol ceZ s) := by
        noncomm_ring
    _ = F s := by rw [timeEvol_neg_mul, one_mul, mul_one]

/-- Compiling counterexample to the literal Appendix C identity `eq:after-P-vanish`
(`main.tex:L720–725`) and `eq:C17`/`eq:C18`/`eq:before-P-vanish` (`main.tex:L698–718`,
`arXiv:2404.02966`): for `n = 1`, `A = Z_0`, `B = X_0`, `α = 1/4`, `q = 2`, and `t = π / 2`
(satisfying all standing and local hypotheses of the paper: `A` and `B` geometrically local of
range `1`, `B` `1`-local with `d = 1`, `0 < α < 1`, `0 < t`, and `α * d * t < 1`), the polynomial
residual `𝒫_2(α)` does NOT vanish identically — its degree-`3` cross term `(1/2) [Ω_2(t), B_I(t)]`
is strictly nonzero — and consequently the true derivative `∂_t (e^{-Ω̄_2(t)} U(t))` differs from
the literal `eq:after-P-vanish` right-hand side (which drops that cross term). -/
theorem appendixC_after_P_vanish_counterexample :
    ∃ (A B : QubitOp 1) (α t : ℝ),
      IsGeometricallyLocal 1 1 A ∧
      IsGeometricallyLocal 1 1 B ∧
      IsKLocal 1 1 1 B ∧
      0 < α ∧ α < 1 ∧ 0 < t ∧ α * 1 * t < 1 ∧
      let Gen := interactionHam A B α
      let Ωb := truncatedMagnus Gen 2
      let U := TauCeti.dysonSeriesLeft Gen
      ((∑ j ∈ Finset.Icc 1 2, ∑ r ∈ Finset.range (2 - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) • adPow (Ωb t) r (magnusDeriv Gen j t)) -
        Gen t ≠ 0) ∧
      deriv (fun s => NormedSpace.exp (-Ωb s) * U s) t ≠
        -NormedSpace.exp (-Ωb t) *
          (∑ j ∈ Finset.Icc 1 2,
            ∫ v in (0 : ℝ)..1,
              ((1 - v) ^ (2 - j + 1) / ((2 - j + 1).factorial : ℝ)) •
                (NormedSpace.exp (v • Ωb t) *
                  adPow (Ωb t) (2 - j + 1) (magnusDeriv Gen j t) *
                  NormedSpace.exp ((-v) • Ωb t))) * U t := by
  have hlat1 : Lattice 1 = {0} := by decide
  have hgeo_of : ∀ M : QubitOp 1, M.IsHermitian → ‖M‖ ≤ 1 → IsGeometricallyLocal 1 1 M := by
    intro M hM hnorm
    refine isGeometricallyLocal_iff.mpr ⟨fun _ => Lattice 1, fun _ => M, ?_, fun i hi => ?_⟩
    · change M = ∑ _i ∈ Finset.range 1, M; simp
    · refine ⟨hM, hnorm, Finset.Subset.refl _, hi, ?_, supportedOn_lattice M⟩
      intro x hx y hy
      rw [hlat1] at hx hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, Nat.dist_self]
      omega
  have hA_geo : IsGeometricallyLocal 1 1 ceZ := hgeo_of ceZ ceZ_herm norm_ceZ.le
  have hB_geo : IsGeometricallyLocal 1 1 ceX := hgeo_of ceX ceX_herm norm_ceX.le
  have hB_k : IsKLocal 1 1 1 ceX := by
    classical
    have hmemP : ({0} : Finset ℕ) ∈ (Lattice 1).powerset := Finset.mem_powerset.mpr (by decide)
    refine isKLocal_iff.mpr ⟨fun X => if X = ({0} : Finset ℕ) then ceX else 0, ?_, by simp,
      fun X hX => ?_, fun i _ => ?_⟩
    · simp
    · by_cases hX0 : X = ({0} : Finset ℕ)
      · subst hX0
        simp only [↓reduceIte]
        refine ⟨ceX_herm, ?_, fun hlt => by simp at hlt⟩
        rw [← hlat1]; exact supportedOn_lattice ceX
      · simp only [hX0, ↓reduceIte]
        exact ⟨Matrix.isHermitian_zero, supportedOn_zero (Finset.mem_powerset.mp hX),
          fun _ => trivial⟩
    · calc ∑ X ∈ (Lattice 1).powerset with i ∈ X, ‖if X = ({0} : Finset ℕ) then ceX else 0‖
          ≤ ∑ X ∈ (Lattice 1).powerset, ‖if X = ({0} : Finset ℕ) then ceX else 0‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => norm_nonneg _
        _ = ‖ceX‖ := by
            rw [Finset.sum_eq_single ({0} : Finset ℕ)]
            · simp
            · intro X _ hX; simp [hX]
            · intro h; exact absurd hmemP h
        _ ≤ 1 := norm_ceX.le
  let α : ℝ := 1 / 4
  let t : ℝ := Real.pi / 2
  have hαt_lt : α * 1 * t < 1 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    dsimp only [α, t]; linarith
  refine ⟨ceZ, ceX, α, t, hA_geo, hB_geo, hB_k, by norm_num, by norm_num,
    by positivity, hαt_lt, ?_⟩
  dsimp only
  set Gen := interactionHam ceZ ceX α
  have hGen_eq : ∀ s : ℝ, Gen s =
      (-Complex.I * (α : ℂ)) • (Real.cos (2 * s) • ceX - Real.sin (2 * s) • ceY) := fun s => by
    dsimp only [Gen]
    rw [interactionHam_eq, heisenbergEvol_ceZ_ceX]
  have hΩ1_eq : ∀ s : ℝ, magnusTerm Gen 1 s =
      (-Complex.I * (α : ℂ)) •
        ((Real.sin (2 * s) / 2) • ceX - ((1 - Real.cos (2 * s)) / 2) • ceY) := by
    intro s
    rw [magnusTerm_one]
    simp_rw [hGen_eq]
    rw [intervalIntegral.integral_smul]
    congr 1
    have hcos_int : ∫ u in (0 : ℝ)..s, Real.cos (2 * u) = Real.sin (2 * s) / 2 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 2) (Real.cos (2 * u)) u := fun u _ => by
        have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have h : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 2) (Real.cos (2 * u) * 2 / 2) u :=
          ((Real.hasDerivAt_sin (2 * u)).comp u h2).div_const 2
        convert h using 1; ring
      have hint : IntervalIntegrable (fun u : ℝ => Real.cos (2 * u)) MeasureTheory.volume 0 s :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp
    have hsin_int : ∫ u in (0 : ℝ)..s, Real.sin (2 * u) = (1 - Real.cos (2 * s)) / 2 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ => -Real.cos (2 * x) / 2) (Real.sin (2 * u)) u := fun u _ => by
        have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have h : HasDerivAt (fun x : ℝ => -Real.cos (2 * x) / 2)
            (-(-Real.sin (2 * u) * 2) / 2) u :=
          (((Real.hasDerivAt_cos (2 * u)).comp u h2).neg).div_const 2
        convert h using 1; ring
      have hint : IntervalIntegrable (fun u : ℝ => Real.sin (2 * u)) MeasureTheory.volume 0 s :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp; ring
    have h1 : IntervalIntegrable (fun u : ℝ => Real.cos (2 * u) • ceX) MeasureTheory.volume 0 s :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
        continuous_const).intervalIntegrable 0 s
    have h2 : IntervalIntegrable (fun u : ℝ => Real.sin (2 * u) • ceY) MeasureTheory.volume 0 s :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul
        continuous_const).intervalIntegrable 0 s
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, hcos_int, hsin_int]
  have hΩ2'_eq : ∀ s : ℝ, magnusDeriv Gen 2 s =
      ((1 - Real.cos (2 * s)) / 2) • ((-Complex.I * ((α : ℂ) ^ 2)) • ceZ) := by
    intro s
    rw [magnusDeriv_two, hΩ1_eq s, hGen_eq s, smul_lie_complex, lie_smul_complex]
    have hbr : ⁅(Real.sin (2 * s) / 2) • ceX - ((1 - Real.cos (2 * s)) / 2) • ceY,
        Real.cos (2 * s) • ceX - Real.sin (2 * s) • ceY⁆ =
        ((Real.cos (2 * s) - 1) / 2) • ((2 * Complex.I) • ceZ) := by
      have hXX : ⁅ceX, ceX⁆ = 0 := by simp [Ring.lie_def]
      have hYY : ⁅ceY, ceY⁆ = 0 := by simp [Ring.lie_def]
      have hYX : ⁅ceY, ceX⁆ = -⁅ceX, ceY⁆ := lie_skew_op ceY ceX
      have hexp : ⁅(Real.sin (2 * s) / 2) • ceX - ((1 - Real.cos (2 * s)) / 2) • ceY,
          Real.cos (2 * s) • ceX - Real.sin (2 * s) • ceY⁆ =
          (-(Real.sin (2 * s) / 2) * Real.sin (2 * s)) • ⁅ceX, ceY⁆ +
          (((1 - Real.cos (2 * s)) / 2) * Real.cos (2 * s)) • ⁅ceX, ceY⁆ := by
        simp only [Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm] at hXX hYY hYX ⊢
        ext σ τ
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        have hXXe := congrFun (congrFun hXX σ) τ
        have hYYe := congrFun (congrFun hYY σ) τ
        have hYXe := congrFun (congrFun hYX σ) τ
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply] at hXXe hYYe hYXe
        push_cast
        linear_combination (Real.sin (2 * s) / 2 * Real.cos (2 * s) : ℂ) * hXXe +
          ((1 - Real.cos (2 * s)) / 2 * Real.sin (2 * s) : ℂ) * hYYe -
          ((1 - Real.cos (2 * s)) / 2 * Real.cos (2 * s) : ℂ) * hYXe
      rw [hexp, ← add_smul, lie_ceX_ceY]
      congr 1
      have hpyth := Real.sin_sq_add_cos_sq (2 * s)
      nlinarith
    rw [hbr]
    ext σ τ
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_neg]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc ((-1 : ℂ) / 2) * ((-Complex.I * (α : ℂ)) * ((-Complex.I * (α : ℂ)) *
            ((((Real.cos (2 * s) : ℂ) - 1) / 2) * ((2 * Complex.I) * ceZ σ τ))))
        = -(((1 - (Real.cos (2 * s) : ℂ)) / 2) * (Complex.I * Complex.I) *
            ((-Complex.I * (α : ℂ) ^ 2) * ceZ σ τ)) := by ring
      _ = ((1 - (Real.cos (2 * s) : ℂ)) / 2) * ((-Complex.I * (α : ℂ) ^ 2) * ceZ σ τ) := by
          rw [hI]; ring
  have hΩ2_t : magnusTerm Gen 2 t =
      (Real.pi / 4) • ((-Complex.I * ((α : ℂ) ^ 2)) • ceZ) := by
    rw [magnusTerm_eq_integral_magnusDeriv]
    simp_rw [hΩ2'_eq]
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ => (x - Real.sin (2 * x) / 2) / 2) ((1 - Real.cos (2 * u)) / 2) u :=
      fun u _ => by
        have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 2) (Real.cos (2 * u) * 2 / 2) u :=
          ((Real.hasDerivAt_sin (2 * u)).comp u h2).div_const 2
        have h : HasDerivAt (fun x : ℝ => (x - Real.sin (2 * x) / 2) / 2)
            ((1 - Real.cos (2 * u) * 2 / 2) / 2) u :=
          ((hasDerivAt_id u).sub hsin).div_const 2
        convert h using 1; ring
    have hint : IntervalIntegrable (fun u : ℝ => (1 - Real.cos (2 * u)) / 2)
        MeasureTheory.volume 0 t :=
      ((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).div_const 2).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have h2t : 2 * t = Real.pi := by dsimp only [t]; ring
    rw [h2t, Real.sin_pi, mul_zero, Real.sin_zero]
    dsimp only [t]; ring
  have hGen_t : Gen t = (Complex.I * (α : ℂ)) • ceX := by
    rw [hGen_eq t]
    have h2t : 2 * t = Real.pi := by dsimp only [t]; ring
    rw [h2t, Real.cos_pi, Real.sin_pi]
    ext σ τ
    simp
  have hcross_eq : (∑ j ∈ Finset.Icc 1 2, ∑ r ∈ Finset.range (2 - j + 1),
        ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
          ∑ m ∈ Finset.Icc (2 - j + 1) (r * 2),
            nestedCommSum (fun i => if i ≤ 2 then magnusTerm Gen i t else 0)
              (magnusDeriv Gen j t) r m) =
      ((1 : ℝ) / 2) • ⁅magnusTerm Gen 2 t, Gen t⁆ := by
    have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
    have hr2 : Finset.range 2 = {0, 1} := by decide
    have hr1 : Finset.range 1 = {0} := by decide
    have hm1 : Finset.Icc 2 2 = {2} := by decide
    rw [hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [show 2 - 1 + 1 = 2 by omega, show 2 - 2 + 1 = 1 by omega, hr2, hr1,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.sum_singleton, zero_mul, one_mul,
      Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 0), Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      Finset.sum_empty, smul_zero, zero_add, add_zero, hm1,
      nestedCommSum_one _ _ (by omega : 1 ≤ 2), show (2 : ℕ) ≤ 2 by omega, ↓reduceIte,
      magnusDeriv_one]
    norm_num
  have hcross_ne : ((1 : ℝ) / 2) • ⁅magnusTerm Gen 2 t, Gen t⁆ ≠ 0 := by
    have hval : ((1 : ℝ) / 2) • ⁅magnusTerm Gen 2 t, Gen t⁆ =
        ((Real.pi * α ^ 3 / 4 : ℝ) : ℂ) • (Complex.I • ceY) := by
      have hreal_lie : ∀ (r : ℝ) (X Y : QubitOp 1), ⁅r • X, Y⁆ = r • ⁅X, Y⁆ := fun r X Y => by
        simp [Ring.lie_def, smul_sub]
      rw [hΩ2_t, hGen_t, hreal_lie, smul_lie_complex, lie_smul_complex, lie_ceZ_ceX]
      ext σ τ
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      push_cast
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc ((1 : ℂ) / 2) * ((Real.pi : ℂ) / 4 * ((-Complex.I * (α : ℂ) ^ 2) *
              ((Complex.I * (α : ℂ)) * ((2 * Complex.I) * ceY σ τ))))
          = -((Real.pi : ℂ) * (α : ℂ) ^ 3 / 4) * (Complex.I * Complex.I) *
              (Complex.I * ceY σ τ) := by ring
        _ = (Real.pi : ℂ) * (α : ℂ) ^ 3 / 4 * (Complex.I * ceY σ τ) := by rw [hI]; ring
    rw [hval]
    intro h0
    have hnorm0 : ‖((Real.pi * α ^ 3 / 4 : ℝ) : ℂ) • (Complex.I • ceY)‖ = 0 := by
      rw [h0, norm_zero]
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_I, one_mul, norm_ceY, mul_one,
      Real.norm_of_nonneg (by dsimp only [α]; positivity)] at hnorm0
    have hpos : 0 < Real.pi * α ^ 3 / 4 := by dsimp only [α]; positivity
    linarith
  have hpoly_ne : (∑ j ∈ Finset.Icc 1 2, ∑ r ∈ Finset.range (2 - j + 1),
        ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
          adPow (truncatedMagnus Gen 2 t) r (magnusDeriv Gen j t)) - Gen t ≠ 0 := by
    rw [truncatedMagnus_poly_cancellation Gen (by omega : 1 ≤ 2) t, hcross_eq]
    exact hcross_ne
  refine ⟨hpoly_ne, ?_⟩
  have hderiv := (hasDerivAt_exp_neg_truncatedMagnus_mul_dyson
    (continuous_interactionHam ceZ ceX α) (by omega : 1 ≤ 2) t).deriv
  rw [hderiv, hcross_eq]
  intro heq
  have hzero : -NormedSpace.exp (-truncatedMagnus Gen 2 t) *
      (((1 : ℝ) / 2) • ⁅magnusTerm Gen 2 t, Gen t⁆) * TauCeti.dysonSeriesLeft Gen t = 0 := by
    have hmul : -NormedSpace.exp (-truncatedMagnus Gen 2 t) *
        ((∑ j ∈ Finset.Icc 1 2,
            ∫ v in (0 : ℝ)..1,
              ((1 - v) ^ (2 - j + 1) / ((2 - j + 1).factorial : ℝ)) •
                (NormedSpace.exp (v • truncatedMagnus Gen 2 t) *
                  adPow (truncatedMagnus Gen 2 t) (2 - j + 1) (magnusDeriv Gen j t) *
                  NormedSpace.exp ((-v) • truncatedMagnus Gen 2 t))) +
          ((1 : ℝ) / 2) • ⁅magnusTerm Gen 2 t, Gen t⁆) * TauCeti.dysonSeriesLeft Gen t =
        (-NormedSpace.exp (-truncatedMagnus Gen 2 t) *
          (∑ j ∈ Finset.Icc 1 2,
            ∫ v in (0 : ℝ)..1,
              ((1 - v) ^ (2 - j + 1) / ((2 - j + 1).factorial : ℝ)) •
                (NormedSpace.exp (v • truncatedMagnus Gen 2 t) *
                  adPow (truncatedMagnus Gen 2 t) (2 - j + 1) (magnusDeriv Gen j t) *
                  NormedSpace.exp ((-v) • truncatedMagnus Gen 2 t))) *
          TauCeti.dysonSeriesLeft Gen t) +
        (-NormedSpace.exp (-truncatedMagnus Gen 2 t) *
          (((1 : ℝ) / 2) • ⁅magnusTerm Gen 2 t, Gen t⁆) * TauCeti.dysonSeriesLeft Gen t) := by
      noncomm_ring
    rw [hmul] at heq
    exact add_eq_left.mp heq
  have hΩb_skew : star (truncatedMagnus Gen 2 t) = -truncatedMagnus Gen 2 t := by
    rw [truncatedMagnus_eq, star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (magnusTerm_skew (continuous_interactionHam ceZ ceX α)
        (interactionHam_skew ceZ_herm ceX_herm α) j t).2
  have hU1 : NormedSpace.exp (-truncatedMagnus Gen 2 t) ∈ unitary (QubitOp 1) :=
    exp_mem_unitary_of_skew (by rw [star_neg, hΩb_skew, neg_neg])
  have hU2 : TauCeti.dysonSeriesLeft Gen t ∈ unitary (QubitOp 1) := by
    rw [← interactionUnitary_eq_dysonSeriesLeft]
    exact interactionUnitary_mem_unitary ceZ_herm ceX_herm α t
  have hnorm0 : ‖((1 : ℝ) / 2) • ⁅magnusTerm Gen 2 t, Gen t⁆‖ = 0 := by
    have h0 := congrArg norm hzero
    rw [norm_zero, norm_mul_right_of_mem_unitary hU2, neg_mul, norm_neg,
      norm_mul_left_of_mem_unitary hU1] at h0
    exact h0
  exact hcross_ne (norm_eq_zero.mp hnorm0)

end AppendixCCounterexample

end Papers.arxiv_2404_02966
