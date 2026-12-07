module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12844.GeneratingPDE
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Multivariate Dirichlet-Series Uniqueness and Converse PDE Transform

Formalization of the converse direction of Theorem 2.2 (`thm:gf_transform`) from
`multicomponent_smoluchowski_through_pde.tex` (`arXiv:2401.12844v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.12844».eq_zero_of_tsum_exp_neg_dotProduct_eq_zero`: multivariate
  Dirichlet-series uniqueness on `[1, ∞)^m` (and hence `(0, ∞)^m`).
* `Papers.«arxiv-2401.12844».isReducedSmoluchowskiSolution_of_coagGFVec_solvesCoagulationPDE`:
  converse transformation recovering solutions of the reduced multicomponent Smoluchowski
  system from solutions of the multidimensional inviscid Burgers PDE.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (Theorem 2.2) and Section 3.2
(proof of Theorem 2.2).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Papers.arxiv_2401_12844

section ConversePDE

private lemma eq_zero_of_tsum_exp_neg_mul_eq_zero {b : ℕ → ℝ}
    (hsum1 : Summable (fun k : ℕ ↦ |b k| * Real.exp (-(k : ℝ))))
    (hzero : ∀ y : ℝ, 1 ≤ y → (∑' k : ℕ, b k * Real.exp (-y * (k : ℝ))) = 0) :
    ∀ k : ℕ, b k = 0 := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    have hsplit : ∀ y : ℝ, 1 ≤ y →
        b K + ∑' j : ℕ, b (K + 1 + j) * Real.exp (-y * ((j + 1 : ℕ) : ℝ)) = 0 := by
      intro y hy
      have hsum_y : Summable (fun k : ℕ ↦ b k * Real.exp (-y * (k : ℝ))) := by
        refine hsum1.of_norm_bounded fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hshift := (summable_nat_add_iff (K + 1)).mpr hsum_y
      have hprefix : (∑ k ∈ Finset.range (K + 1), b k * Real.exp (-y * (k : ℝ))) =
          b K * Real.exp (-y * (K : ℝ)) := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
          rw [ih k (Finset.mem_range.mp hk), zero_mul]), zero_add]
      have hdecomp : b K * Real.exp (-y * (K : ℝ)) +
          ∑' j : ℕ, b (j + (K + 1)) * Real.exp (-y * ((j + (K + 1) : ℕ) : ℝ)) = 0 := by
        rw [← hprefix, Summable.sum_add_tsum_nat_add (K + 1) hsum_y, hzero y hy]
      have hmul := congrArg (Real.exp (y * (K : ℝ)) * ·) hdecomp
      rw [mul_zero, mul_add, ← mul_assoc, mul_comm (Real.exp (y * (K : ℝ))) (b K),
        mul_assoc (b K), ← Real.exp_add, show y * (K : ℝ) + -y * (K : ℝ) = 0 by ring,
        Real.exp_zero, mul_one, ← hshift.tsum_mul_left] at hmul
      refine Eq.trans ?_ hmul
      congr 1
      refine tsum_congr fun j ↦ ?_
      have hexp_eq : Real.exp (y * (K : ℝ)) * Real.exp (-y * ((j + (K + 1) : ℕ) : ℝ)) =
          Real.exp (-y * ((j + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      have hcomm : K + 1 + j = j + (K + 1) := by omega
      rw [hcomm]
      calc
        b (j + (K + 1)) * Real.exp (-y * ((j + 1 : ℕ) : ℝ))
          = b (j + (K + 1)) *
              (Real.exp (y * (K : ℝ)) * Real.exp (-y * ((j + (K + 1) : ℕ) : ℝ))) := by
              rw [hexp_eq]
        _ = Real.exp (y * (K : ℝ)) *
              (b (j + (K + 1)) * Real.exp (-y * ((j + (K + 1) : ℕ) : ℝ))) := by
              ring
    have htail_sum : Summable (fun j : ℕ ↦ |b (K + 1 + j)| * Real.exp (-((j + 1 : ℕ) : ℝ))) := by
      have h1 : Summable (fun j : ℕ ↦
          Real.exp (K : ℝ) * (|b (K + 1 + j)| * Real.exp (-((K + 1 + j : ℕ) : ℝ)))) :=
        (((summable_nat_add_iff (K + 1)).mpr hsum1).congr fun j ↦ by
          have hcomm : j + (K + 1) = K + 1 + j := by omega
          rw [hcomm]).mul_left (Real.exp (K : ℝ))
      refine h1.congr fun j ↦ ?_
      have hexp : Real.exp (K : ℝ) * Real.exp (-((K + 1 + j : ℕ) : ℝ)) =
          Real.exp (-((j + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      calc
        Real.exp (K : ℝ) * (|b (K + 1 + j)| * Real.exp (-((K + 1 + j : ℕ) : ℝ)))
          = |b (K + 1 + j)| * (Real.exp (K : ℝ) * Real.exp (-((K + 1 + j : ℕ) : ℝ))) := by ring
        _ = |b (K + 1 + j)| * Real.exp (-((j + 1 : ℕ) : ℝ)) := by rw [hexp]
    have htend : Tendsto
        (fun y : ℝ ↦ ∑' j : ℕ, b (K + 1 + j) * Real.exp (-y * ((j + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero_norm'
        (a := fun y : ℝ ↦
          Real.exp (-(y - 1)) * ∑' j : ℕ, |b (K + 1 + j)| * Real.exp (-((j + 1 : ℕ) : ℝ)))
        ((eventually_ge_atTop (1 : ℝ)).mono fun y hy1 ↦ ?_) ?_
      · rw [norm_norm, ← htail_sum.tsum_mul_left]
        have hterm_le : ∀ j : ℕ,
            ‖b (K + 1 + j) * Real.exp (-y * ((j + 1 : ℕ) : ℝ))‖ ≤
              Real.exp (-(y - 1)) * (|b (K + 1 + j)| * Real.exp (-((j + 1 : ℕ) : ℝ))) := by
          intro j
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp_le : Real.exp (-y * ((j + 1 : ℕ) : ℝ)) ≤
              Real.exp (-(y - 1)) * Real.exp (-((j + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
            nlinarith
          calc
            |b (K + 1 + j)| * Real.exp (-y * ((j + 1 : ℕ) : ℝ))
              ≤ |b (K + 1 + j)| * (Real.exp (-(y - 1)) * Real.exp (-((j + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
            _ = Real.exp (-(y - 1)) * (|b (K + 1 + j)| * Real.exp (-((j + 1 : ℕ) : ℝ))) := by
                ring
        have hsum_norm : Summable
            (fun j : ℕ ↦ ‖b (K + 1 + j) * Real.exp (-y * ((j + 1 : ℕ) : ℝ))‖) :=
          (htail_sum.mul_left (Real.exp (-(y - 1)))).of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) hterm_le
        exact (norm_tsum_le_tsum_norm hsum_norm).trans
          (hsum_norm.tsum_le_tsum hterm_le (htail_sum.mul_left _))
      · have hlim : Tendsto (fun y : ℝ ↦ Real.exp (-(y - 1))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds))
        simpa using hlim.mul_const
          (∑' j : ℕ, |b (K + 1 + j)| * Real.exp (-((j + 1 : ℕ) : ℝ)))
    have htend_lhs : Tendsto
        (fun y : ℝ ↦ b K + ∑' j : ℕ, b (K + 1 + j) * Real.exp (-y * ((j + 1 : ℕ) : ℝ)))
        atTop (𝓝 (b K + 0)) :=
      tendsto_const_nhds.add htend
    have hev0 : ∀ᶠ y : ℝ in atTop,
        b K + ∑' j : ℕ, b (K + 1 + j) * Real.exp (-y * ((j + 1 : ℕ) : ℝ)) = 0 :=
      eventually_atTop.mpr ⟨1, hsplit⟩
    have hlim0 :=
      tendsto_nhds_unique htend_lhs (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
    rw [add_zero] at hlim0
    exact hlim0

/-- Multivariate Dirichlet-series uniqueness: if
$\sum_{\mathbf{n} \in \mathbb{N}_0^m} a_{\mathbf{n}} e^{-\mathbf{x} \cdot \mathbf{n}} = 0$ on
$[1, \infty)^m$ with absolute convergence at $\mathbf{1}$, then $a_{\mathbf{n}} = 0$ for every
$\mathbf{n} \in \mathbb{N}_0^m$. -/
theorem eq_zero_of_tsum_exp_neg_dotProduct_eq_zero :
    ∀ {m : ℕ} {a : (Fin m → ℕ) → ℝ},
      Summable (fun n : Fin m → ℕ ↦
        |a n| * Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n j : ℝ))) →
      (∀ x : Fin m → ℝ, (∀ j : Fin m, 1 ≤ x j) →
        (∑' n : Fin m → ℕ, a n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ))) = 0) →
      ∀ n : Fin m → ℕ, a n = 0
  | 0, a, _, hzero, n => by
    have hn0 : n = 0 := Subsingleton.elim n 0
    subst hn0
    have h0 := hzero 0 (fun j ↦ Fin.elim0 j)
    rw [tsum_eq_single (0 : Fin 0 → ℕ) (fun x hx ↦ absurd (Subsingleton.elim x 0) hx)] at h0
    simpa using h0
  | m + 1, a, hsum1, hzero, n => by
    obtain ⟨e, he_apply⟩ :
        ∃ e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ), ∀ k n', e (k, n') = Fin.cons k n' :=
      ⟨Fin.consEquiv (fun _ ↦ ℕ), fun _ _ ↦ rfl⟩
    have hdot : ∀ (y : ℝ) (x' : Fin m → ℝ) (k : ℕ) (n' : Fin m → ℕ),
        dotProduct (Fin.cons y x') (fun j ↦ (e (k, n') j : ℝ)) =
          y * (k : ℝ) + dotProduct x' (fun j ↦ (n' j : ℝ)) := by
      intro y x' k n'
      rw [he_apply]
      simp [dotProduct, Fin.sum_univ_succ]
    have hexp_split : ∀ (y : ℝ) (x' : Fin m → ℝ) (k : ℕ) (n' : Fin m → ℕ),
        Real.exp (-dotProduct (Fin.cons y x') (fun j ↦ (e (k, n') j : ℝ))) =
          Real.exp (-y * (k : ℝ)) * Real.exp (-dotProduct x' (fun j ↦ (n' j : ℝ))) := by
      intro y x' k n'
      rw [hdot, ← Real.exp_add]
      congr 1
      ring
    have hsum_pair : Summable (fun p : ℕ × (Fin m → ℕ) ↦
        |a (e p)| * Real.exp (-(p.1 : ℝ)) *
          Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (p.2 j : ℝ))) := by
      have h1 := e.summable_iff.mpr hsum1
      refine h1.congr fun ⟨k, n'⟩ ↦ ?_
      dsimp only [Function.comp_apply]
      have hone : (fun _ : Fin (m + 1) ↦ (1 : ℝ)) = Fin.cons 1 (fun _ : Fin m ↦ 1) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      rw [hone, hexp_split]
      ring_nf
    have hslice_sum : ∀ k : ℕ, Summable (fun n' : Fin m → ℕ ↦
        |a (e (k, n'))| * Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n' j : ℝ))) := by
      intro k
      have hk_pos : 0 < Real.exp (-(k : ℝ)) := Real.exp_pos _
      have h1 := (hsum_pair.prod_factor k).mul_left (Real.exp (-(k : ℝ)))⁻¹
      refine h1.congr fun n' ↦ ?_
      calc
        (Real.exp (-(k : ℝ)))⁻¹ *
            (|a (e (k, n'))| * Real.exp (-(k : ℝ)) *
              Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n' j : ℝ)))
          = ((Real.exp (-(k : ℝ)))⁻¹ * Real.exp (-(k : ℝ))) *
              (|a (e (k, n'))| * Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n' j : ℝ))) := by
              ring
        _ = |a (e (k, n'))| * Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n' j : ℝ)) := by
              rw [inv_mul_cancel₀ hk_pos.ne', one_mul]
    have hb_zero : ∀ (x' : Fin m → ℝ), (∀ j : Fin m, 1 ≤ x' j) →
        ∀ k : ℕ, (∑' n' : Fin m → ℕ,
          a (e (k, n')) * Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ))) = 0 := by
      intro x' hx' k
      let b : ℕ → ℝ := fun r ↦
        ∑' n' : Fin m → ℕ, a (e (r, n')) * Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ))
      have hsum_x' : ∀ r : ℕ, Summable (fun n' : Fin m → ℕ ↦
          |a (e (r, n'))| * Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ))) := by
        intro r
        refine (hslice_sum r).of_nonneg_of_le (fun _ ↦ by positivity) fun n' ↦ ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        refine neg_le_neg (Finset.sum_le_sum fun j _ ↦ ?_)
        simp only [one_mul]
        calc
          (n' j : ℝ) = 1 * (n' j : ℝ) := (one_mul _).symm
          _ ≤ x' j * (n' j : ℝ) :=
            mul_le_mul_of_nonneg_right (hx' j) (Nat.cast_nonneg (n' j))
      have hsum_x'_val : ∀ r : ℕ, Summable (fun n' : Fin m → ℕ ↦
          a (e (r, n')) * Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ))) := by
        intro r
        refine (hsum_x' r).of_norm_bounded fun n' ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hb_sum1 : Summable (fun r : ℕ ↦ |b r| * Real.exp (-(r : ℝ))) := by
        have hpair_x' : Summable (fun p : ℕ × (Fin m → ℕ) ↦
            |a (e p)| * Real.exp (-(p.1 : ℝ)) *
              Real.exp (-dotProduct x' fun j ↦ (p.2 j : ℝ))) := by
          refine hsum_pair.of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨r, n'⟩ ↦ ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          refine neg_le_neg (Finset.sum_le_sum fun j _ ↦ ?_)
          simp only [one_mul]
          calc
            (n' j : ℝ) = 1 * (n' j : ℝ) := (one_mul _).symm
            _ ≤ x' j * (n' j : ℝ) :=
              mul_le_mul_of_nonneg_right (hx' j) (Nat.cast_nonneg (n' j))
        have houter_sum : Summable (fun r : ℕ ↦
            ∑' n' : Fin m → ℕ, |a (e (r, n'))| * Real.exp (-(r : ℝ)) *
              Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ))) :=
          hpair_x'.prod
        refine houter_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
        have hb_abs : |b r| ≤
            ∑' n' : Fin m → ℕ, |a (e (r, n'))| * Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ)) := by
          dsimp only [b]
          rw [← Real.norm_eq_abs]
          refine (norm_tsum_le_tsum_norm (hsum_x'_val r).norm).trans ?_
          refine (hsum_x'_val r).norm.tsum_le_tsum (fun n' ↦ ?_) (hsum_x' r)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          |b r| * Real.exp (-(r : ℝ))
            ≤ (∑' n' : Fin m → ℕ, |a (e (r, n'))| * Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ))) *
                Real.exp (-(r : ℝ)) :=
              mul_le_mul_of_nonneg_right hb_abs (Real.exp_pos _).le
          _ = ∑' n' : Fin m → ℕ, |a (e (r, n'))| * Real.exp (-(r : ℝ)) *
                Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ)) := by
              rw [← (hsum_x' r).tsum_mul_right]
              refine tsum_congr fun n' ↦ ?_
              ring
      have hb_eq0 : ∀ y : ℝ, 1 ≤ y → (∑' r : ℕ, b r * Real.exp (-y * (r : ℝ))) = 0 := by
        intro y hy
        have hge1_cons : ∀ j : Fin (m + 1), (1 : ℝ) ≤ (Fin.cons y x' : Fin (m + 1) → ℝ) j := by
          intro j
          refine Fin.cases ?_ ?_ j
          · exact hy
          · intro i; exact hx' i
        have hpair_y : Summable (fun p : ℕ × (Fin m → ℕ) ↦
            a (e p) * Real.exp (-y * (p.1 : ℝ)) *
              Real.exp (-dotProduct x' fun j ↦ (p.2 j : ℝ))) := by
          have hpair_abs : Summable (fun p : ℕ × (Fin m → ℕ) ↦
              |a (e p)| * Real.exp (-y * (p.1 : ℝ)) *
                Real.exp (-dotProduct x' fun j ↦ (p.2 j : ℝ))) := by
            refine (e.summable_iff.mpr hsum1).of_nonneg_of_le (fun _ ↦ by positivity)
              fun ⟨r, n'⟩ ↦ ?_
            dsimp only [Function.comp_apply]
            have hone : (fun _ : Fin (m + 1) ↦ (1 : ℝ)) = Fin.cons 1 (fun _ : Fin m ↦ 1) := by
              ext j; refine Fin.cases ?_ ?_ j <;> simp
            rw [hone, hexp_split]
            have hle_prod : |a (e (r, n'))| *
                (Real.exp (-y * (r : ℝ)) * Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ))) ≤
                |a (e (r, n'))| *
                (Real.exp (-1 * (r : ℝ)) *
                  Real.exp (-dotProduct (fun _ : Fin m ↦ 1) fun j ↦ (n' j : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.exp_pos _).le
                (Real.exp_pos _).le) (abs_nonneg _)
              · refine Real.exp_le_exp.mpr ?_
                nlinarith [Nat.cast_nonneg (α := ℝ) r]
              · refine Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun j _ ↦ ?_))
                simp only [one_mul]
                calc
                  (n' j : ℝ) = 1 * (n' j : ℝ) := (one_mul _).symm
                  _ ≤ x' j * (n' j : ℝ) :=
                    mul_le_mul_of_nonneg_right (hx' j) (Nat.cast_nonneg (n' j))
            calc
              |a (e (r, n'))| * Real.exp (-y * (r : ℝ)) *
                  Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ))
                = |a (e (r, n'))| *
                    (Real.exp (-y * (r : ℝ)) * Real.exp (-dotProduct x' fun j ↦ (n' j : ℝ))) := by
                    ring
              _ ≤ |a (e (r, n'))| *
                    (Real.exp (-1 * (r : ℝ)) *
                      Real.exp (-dotProduct (fun _ : Fin m ↦ 1) fun j ↦ (n' j : ℝ))) := hle_prod
              _ = |a (e (r, n'))| *
                    (Real.exp (-(1 : ℝ) * (r : ℝ)) *
                      Real.exp (-dotProduct (fun _ : Fin m ↦ 1) fun j ↦ (n' j : ℝ))) := by ring
          refine hpair_abs.of_norm_bounded fun p ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _)]
        have htsum_eq : (∑' r : ℕ, b r * Real.exp (-y * (r : ℝ))) =
            ∑' m0 : Fin (m + 1) → ℕ,
              a m0 * Real.exp (-dotProduct (Fin.cons y x') fun j ↦ (m0 j : ℝ)) := by
          rw [← e.tsum_eq]
          have hrhs : (∑' c : ℕ × (Fin m → ℕ),
              a (e c) * Real.exp (-dotProduct (Fin.cons y x') fun j ↦ (e c j : ℝ))) =
              ∑' p : ℕ × (Fin m → ℕ),
                a (e p) * Real.exp (-y * (p.1 : ℝ)) *
                  Real.exp (-dotProduct x' fun j ↦ (p.2 j : ℝ)) := by
            refine tsum_congr fun ⟨r, n'⟩ ↦ ?_
            rw [hexp_split]
            ring
          rw [hrhs, hpair_y.tsum_prod' (fun r ↦
            ((hsum_x'_val r).mul_left (Real.exp (-y * (r : ℝ)))).congr fun n' ↦ by ring)]
          refine tsum_congr fun r ↦ ?_
          dsimp only [b]
          rw [← (hsum_x'_val r).tsum_mul_right]
          refine tsum_congr fun n' ↦ ?_
          ring
        rw [htsum_eq]
        exact hzero (Fin.cons y x') hge1_cons
      exact eq_zero_of_tsum_exp_neg_mul_eq_zero hb_sum1 hb_eq0 k
    have hn_eq : n = e (e.symm n) := (e.apply_symm_apply n).symm
    rw [hn_eq]
    exact eq_zero_of_tsum_exp_neg_dotProduct_eq_zero (hslice_sum (e.symm n).1)
      (fun x' hx' ↦ hb_zero x' hx' (e.symm n).1) (e.symm n).2

/-- Converse PDE transformation: if
$\mathbf{u}(t, \mathbf{x}) = \mathrm{coagGFVec}\, w\, t\, \mathbf{x}$ solves the multidimensional
inviscid Burgers PDE on $(0, T) \times (0, \infty)^m$ under local uniform Weierstrass M-test
majorants and $w(t, 0) = w_0(0)$, then $\{w_{\mathbf{n}}(t)\}$ solves the reduced multicomponent
Smoluchowski equation on $[0, T)$. -/
theorem isReducedSmoluchowskiSolution_of_coagGFVec_solvesCoagulationPDE
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {w₀ : (Fin m → ℕ) → ℝ}
    {w w' : ℝ → (Fin m → ℕ) → ℝ} {T : ℝ}
    (hA_symm : A.IsSymm)
    (hw0 : ∀ n, w 0 n = w₀ n)
    (hw_zero : ∀ t ∈ Set.Ico 0 T, w t 0 = w₀ 0)
    (hw_deriv : ∀ n, ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt (fun s ↦ w s n) (w' t n) (Set.Ico 0 T) t)
    (hpde : SolvesCoagulationPDE A (fun _ ↦ totalMassVec w₀) (coagGFVec w)
      {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ioo 0 T ∧ ∀ j : Fin m, 0 < p.2 j})
    (hmaj : ∀ t ∈ Set.Ioo 0 T, ∀ x : Fin m → ℝ, (∀ j : Fin m, 0 < x j) →
      ∃ (I : Set ℝ) (U : Set (Fin m → ℝ)) (M : (Fin m → ℕ) → ℝ),
        IsOpen I ∧ IsOpen U ∧ t ∈ I ∧ x ∈ U ∧ I ⊆ Set.Ioo 0 T ∧ Summable M ∧
        (∀ n, ∀ s ∈ I, ∀ y ∈ U,
          |w' s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n) ∧
        (∀ n, ∀ s ∈ I, ∀ y ∈ U,
          |w s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n)) :
    IsReducedSmoluchowskiSolution A w₀ w T := by
  refine (isReducedSmoluchowskiSolution_iff A w₀ w T).mpr ⟨hw0, fun n t ht ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hconst : Set.EqOn (fun s ↦ w s 0) (fun _ ↦ w₀ 0) (Set.Ico 0 T) :=
      fun s hs ↦ hw_zero s hs
    have hd0 : HasDerivWithinAt (fun s ↦ w s 0) 0 (Set.Ico 0 T) t :=
      (hasDerivWithinAt_const t (Set.Ico 0 T) (w₀ 0)).congr hconst (hw_zero t ht)
    have hsum0 : (∑ k ∈ clusterBox (0 : Fin m → ℕ),
        coagKernel A k (0 - k) * w t k * w t (0 - k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (mem_clusterBox_iff.mp hk j)
      simp [hk0]
    simpa [hsum0] using hd0
  · obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp hn0
    have hi_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi_ne)
    have : Nonempty (Fin m) := ⟨i⟩
    have hmaj_poly : ∀ s ∈ Set.Ioo 0 T, ∀ x : Fin m → ℝ, (∀ j : Fin m, 0 < x j) →
        ∃ (I : Set ℝ) (U : Set (Fin m → ℝ)) (M : (Fin m → ℕ) → ℝ),
          IsOpen I ∧ IsOpen U ∧ s ∈ I ∧ x ∈ U ∧ I ⊆ Set.Ioo 0 T ∧ Summable M ∧
          (∀ k, ∀ τ ∈ I, ∀ y ∈ U,
            (clusterSize k : ℝ) * |w' τ k| *
              Real.exp (-dotProduct y fun j ↦ (k j : ℝ)) ≤ M k) ∧
          (∀ k, ∀ τ ∈ I, ∀ y ∈ U,
            (clusterSize k : ℝ) ^ 2 * |w τ k| *
              Real.exp (-dotProduct y fun j ↦ (k j : ℝ)) ≤ M k) := by
      intro s hs x hx
      let y₀ : Fin m → ℝ := fun j ↦ x j / 2
      have hy₀ : ∀ j : Fin m, 0 < y₀ j := fun j ↦ half_pos (hx j)
      obtain ⟨I, U₀, M₀, hI_open, _, hsI, hy₀U₀, hI_sub, hM₀, hb_t, hb_x⟩ :=
        hmaj s hs y₀ hy₀
      let xmin : ℝ := Finset.univ.inf' Finset.univ_nonempty x
      have hxmin_pos : 0 < xmin := by
        obtain ⟨j₀, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
        dsimp only [xmin]
        rw [hj₀.2]
        exact hx j₀
      let ε : ℝ := xmin / 4
      have hε_pos : 0 < ε := by positivity
      let U : Set (Fin m → ℝ) := Set.pi Set.univ fun j ↦ Set.Ioi (3 * x j / 4)
      have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
      have hxU : x ∈ U := fun j _ ↦ show 3 * x j / 4 < x j by linarith [hx j]
      let C : ℝ := 2 / ε ^ 2
      have hC_nn : 0 ≤ C := by positivity
      refine ⟨I, U, fun k ↦ C * M₀ k, hI_open, hU_open, hsI, hxU, hI_sub, hM₀.mul_left C, ?_, ?_⟩
      · intro k τ hτ y hy
        have hexp_shift : Real.exp (-dotProduct y fun j ↦ (k j : ℝ)) ≤
            Real.exp (-ε * (clusterSize k : ℝ)) * Real.exp (-dotProduct y₀ fun j ↦ (k j : ℝ)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsum_le : dotProduct y₀ (fun j ↦ (k j : ℝ)) + ε * (clusterSize k : ℝ) ≤
              dotProduct y (fun j ↦ (k j : ℝ)) := by
            rw [dotProduct, dotProduct, clusterSize_apply, Nat.cast_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hxj : xmin ≤ x j := Finset.inf'_le x (Finset.mem_univ j)
            have hyj : 3 * x j / 4 < y j := hy j (Set.mem_univ j)
            have hgap : y₀ j + ε ≤ y j := by dsimp only [y₀, ε]; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) (k j)]
          linarith
        calc
          (clusterSize k : ℝ) * |w' τ k| * Real.exp (-dotProduct y fun j ↦ (k j : ℝ))
            ≤ (clusterSize k : ℝ) ^ 2 * |w' τ k| *
                (Real.exp (-ε * (clusterSize k : ℝ)) *
                  Real.exp (-dotProduct y₀ fun j ↦ (k j : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (clusterSize_le_sq k) (abs_nonneg _))
                hexp_shift (Real.exp_pos _).le (by positivity)
          _ = ((clusterSize k : ℝ) ^ 2 * Real.exp (-ε * (clusterSize k : ℝ))) *
                (|w' τ k| * Real.exp (-dotProduct y₀ fun j ↦ (k j : ℝ))) := by ring
          _ ≤ C * M₀ k := mul_le_mul (clusterSize_sq_mul_exp_neg_le hε_pos k)
              (hb_t k τ hτ y₀ hy₀U₀) (by positivity) hC_nn
      · intro k τ hτ y hy
        have hexp_shift : Real.exp (-dotProduct y fun j ↦ (k j : ℝ)) ≤
            Real.exp (-ε * (clusterSize k : ℝ)) * Real.exp (-dotProduct y₀ fun j ↦ (k j : ℝ)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsum_le : dotProduct y₀ (fun j ↦ (k j : ℝ)) + ε * (clusterSize k : ℝ) ≤
              dotProduct y (fun j ↦ (k j : ℝ)) := by
            rw [dotProduct, dotProduct, clusterSize_apply, Nat.cast_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hxj : xmin ≤ x j := Finset.inf'_le x (Finset.mem_univ j)
            have hyj : 3 * x j / 4 < y j := hy j (Set.mem_univ j)
            have hgap : y₀ j + ε ≤ y j := by dsimp only [y₀, ε]; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) (k j)]
          linarith
        calc
          (clusterSize k : ℝ) ^ 2 * |w τ k| * Real.exp (-dotProduct y fun j ↦ (k j : ℝ))
            ≤ ((clusterSize k : ℝ) ^ 2 * Real.exp (-ε * (clusterSize k : ℝ))) *
                (|w τ k| * Real.exp (-dotProduct y₀ fun j ↦ (k j : ℝ))) :=
              (mul_le_mul_of_nonneg_left hexp_shift (by positivity)).trans_eq (by ring)
          _ ≤ C * M₀ k := mul_le_mul (clusterSize_sq_mul_exp_neg_le hε_pos k)
              (hb_x k τ hτ y₀ hy₀U₀) (by positivity) hC_nn
    let rhs : ℝ → (Fin m → ℕ) → ℝ := fun s k ↦
      (1 / 2 : ℝ) * (∑ r ∈ clusterBox k, coagKernel A r (k - r) * w s r * w s (k - r)) -
        dotProduct (fun j ↦ (k j : ℝ)) (A *ᵥ totalMassVec w₀) * w s k
    have h_open_eq : ∀ s ∈ Set.Ioo 0 T, w' s n = rhs s n := by
      intro s hs
      have hdir : ∀ x : Fin m → ℝ, (∀ j : Fin m, 0 < x j) →
          (∑' k : Fin m → ℕ, ((k i : ℝ) * (w' s k - rhs s k)) *
            Real.exp (-dotProduct x fun j ↦ (k j : ℝ))) = 0 := by
        intro x hx
        obtain ⟨I, U, M, hI_open, hU_open, hsI, hxU, hI_sub, hM, hbound_t, hbound_x⟩ :=
          hmaj_poly s hs x hx
        have hsum1 : Summable (fun k : Fin m → ℕ ↦
            (k i : ℝ) * w s k * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))) := by
          refine hM.of_norm_bounded fun k ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
          have hi_le : (k i : ℝ) ≤ (clusterSize k : ℝ) ^ 2 := by
            have h1 : (k i : ℝ) ≤ (clusterSize k : ℝ) := by
              rw [clusterSize_apply, Nat.cast_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
            have h2 : (clusterSize k : ℝ) ≤ (clusterSize k : ℝ) ^ 2 := by
              rcases eq_or_ne (clusterSize k) 0 with h0 | hne
              · rw [h0]; simp
              · have hge1 : (1 : ℝ) ≤ (clusterSize k : ℝ) := by
                  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
                nlinarith
            exact h1.trans h2
          calc
            (k i : ℝ) * |w s k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))
              ≤ (clusterSize k : ℝ) ^ 2 * |w s k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hi_le (abs_nonneg _)) (Real.exp_pos _).le
            _ ≤ M k := hbound_x k s hsI x hxU
        have hsum1_all : ∀ a : Fin m, Summable (fun k : Fin m → ℕ ↦
            ‖(k a : ℝ) * w s k * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))‖) := by
          intro a
          refine hM.of_norm_bounded fun k ↦ ?_
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast,
            abs_of_pos (Real.exp_pos _)]
          have ha_le : (k a : ℝ) ≤ (clusterSize k : ℝ) ^ 2 := by
            have h1 : (k a : ℝ) ≤ (clusterSize k : ℝ) := by
              rw [clusterSize_apply, Nat.cast_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ a)
            have h2 : (clusterSize k : ℝ) ≤ (clusterSize k : ℝ) ^ 2 := by
              rcases eq_or_ne (clusterSize k) 0 with h0 | hne
              · rw [h0]; simp
              · have hge1 : (1 : ℝ) ≤ (clusterSize k : ℝ) := by
                  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
                nlinarith
            exact h1.trans h2
          calc
            (k a : ℝ) * |w s k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))
              ≤ (clusterSize k : ℝ) ^ 2 * |w s k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ha_le (abs_nonneg _)) (Real.exp_pos _).le
            _ ≤ M k := hbound_x k s hsI x hxU
        have hsum2_norm : ∀ a b : Fin m, Summable (fun k : Fin m → ℕ ↦
            ‖(k a : ℝ) * (k b : ℝ) * w s k * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))‖) := by
          intro a b
          refine hM.of_norm_bounded fun k ↦ ?_
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast,
            abs_of_pos (Real.exp_pos _)]
          have ha_le : (k a : ℝ) ≤ (clusterSize k : ℝ) := by
            rw [clusterSize_apply, Nat.cast_sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ a)
          have hb_le : (k b : ℝ) ≤ (clusterSize k : ℝ) := by
            rw [clusterSize_apply, Nat.cast_sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ b)
          have hab : (k a : ℝ) * (k b : ℝ) ≤ (clusterSize k : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul ha_le hb_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          calc
            (k a : ℝ) * (k b : ℝ) * |w s k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))
              ≤ (clusterSize k : ℝ) ^ 2 * |w s k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hab (abs_nonneg _)) (Real.exp_pos _).le
            _ ≤ M k := hbound_x k s hsI x hxU
        have hdt := hasDerivAt_coagGFVec hI_open hsI x i
          (fun k τ hτ ↦ (hw_deriv k τ (Set.Ioo_subset_Ico_self (hI_sub hτ))).hasDerivAt
            (Ico_mem_nhds (hI_sub hτ).1 (hI_sub hτ).2))
          hM
          (fun k τ hτ ↦ by
            have hi_le : (k i : ℝ) ≤ (clusterSize k : ℝ) := by
              rw [clusterSize_apply, Nat.cast_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
            calc
              (k i : ℝ) * |w' τ k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))
                ≤ (clusterSize k : ℝ) * |w' τ k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hi_le (abs_nonneg _)) (Real.exp_pos _).le
              _ ≤ M k := hbound_t k τ hτ x hxU)
          hsum1
        have hdx := hasFDerivAt_coagGFVec s hU_open hxU i hM
          (fun k y hy ↦ by
            have hi_le : (k i : ℝ) ≤ (clusterSize k : ℝ) := by
              rw [clusterSize_apply, Nat.cast_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
            have hsq : (clusterSize k : ℝ) * (k i : ℝ) ≤ (clusterSize k : ℝ) ^ 2 := by
              rw [sq]; exact mul_le_mul_of_nonneg_left hi_le (Nat.cast_nonneg _)
            calc
              (clusterSize k : ℝ) * (k i : ℝ) * |w s k| *
                  Real.exp (-dotProduct y fun j ↦ (k j : ℝ))
                ≤ (clusterSize k : ℝ) ^ 2 * |w s k| *
                    Real.exp (-dotProduct y fun j ↦ (k j : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)) (Real.exp_pos _).le
              _ ≤ M k := hbound_x k s hsI y hy)
          hsum1
        obtain ⟨du_dt, du_dx, hdu_dt, hdu_dx, hpde_eq⟩ :=
          (solvesCoagulationPDE_iff _ _ _ _).mp hpde (s, x) ⟨hs, hx⟩
        have hdt_eq : du_dt i =
            ∑' k : Fin m → ℕ, (k i : ℝ) * w' s k * Real.exp (-dotProduct x fun j ↦ (k j : ℝ)) :=
          (hdu_dt i).unique hdt
        have hdx_eq : ∀ a : Fin m, du_dx i (Pi.single a 1) =
            -(∑' k : Fin m → ℕ,
              (k i : ℝ) * (k a : ℝ) * w s k * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))) := by
          intro a
          rw [(hdu_dx i).unique hdx]
          simp [Pi.single_apply]
        have hpde_i := hpde_eq i
        simp_rw [hdt_eq, hdx_eq, coagGFVec_apply] at hpde_i
        obtain ⟨hrhs_sum, hrhs_eq⟩ :=
          pde_rhs_eq_tsum hA_symm (w s) (totalMassVec w₀) x hsum1_all hsum2_norm i
        have hdt_sum : Summable (fun k : Fin m → ℕ ↦
            (k i : ℝ) * w' s k * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))) := by
          refine hM.of_norm_bounded fun k ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
          have hi_le : (k i : ℝ) ≤ (clusterSize k : ℝ) := by
            rw [clusterSize_apply, Nat.cast_sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
          calc
            (k i : ℝ) * |w' s k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))
              ≤ (clusterSize k : ℝ) * |w' s k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hi_le (abs_nonneg _)) (Real.exp_pos _).le
            _ ≤ M k := hbound_t k s hsI x hxU
        rw [hrhs_eq] at hpde_i
        have hsub := hdt_sum.tsum_sub hrhs_sum
        rw [hpde_i, sub_self] at hsub
        refine Eq.trans ?_ hsub
        refine tsum_congr fun k ↦ ?_
        dsimp only [rhs]
        ring
      have hdir_sum1 : Summable (fun k : Fin m → ℕ ↦
          |(k i : ℝ) * (w' s k - rhs s k)| *
            Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (k j : ℝ))) := by
        obtain ⟨I₁, U₁, M₁, _, _, hsI₁, hxU₁, _, hM₁, hb₁_t, hb₁_x⟩ :=
          hmaj_poly s hs (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
        have hM₁_nn : ∀ k, 0 ≤ M₁ k := fun k ↦
          le_trans (by positivity) (hb₁_x k s hsI₁ _ hxU₁)
        have hM₁_rhs := summable_coagRHS_majorant A (totalMassVec w₀) hM₁ hM₁_nn
        refine (hM₁.add hM₁_rhs).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
        have hi_le : (k i : ℝ) ≤ (clusterSize k : ℝ) := by
          rw [clusterSize_apply, Nat.cast_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
        rw [abs_mul, Nat.abs_cast]
        calc
          (k i : ℝ) * |w' s k - rhs s k| *
              Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (k j : ℝ))
            ≤ (clusterSize k : ℝ) * (|w' s k| + |rhs s k|) *
                Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (k j : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hi_le (abs_sub _ _) (abs_nonneg _) (Nat.cast_nonneg _))
                (Real.exp_pos _).le
          _ = (clusterSize k : ℝ) * |w' s k| *
                Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (k j : ℝ)) +
              (clusterSize k : ℝ) * |rhs s k| *
                Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (k j : ℝ)) := by ring
          _ ≤ M₁ k +
                ((∑ a : Fin m, |(A *ᵥ totalMassVec w₀) a|) * M₁ k +
                  (∑ a : Fin m, ∑ b : Fin m, |A a b|) *
                    ∑ r ∈ clusterBox k, M₁ r * M₁ (k - r)) :=
              add_le_add (hb₁_t k s hsI₁ _ hxU₁)
                (clusterSize_mul_coagRHS_le A (totalMassVec w₀) (w s) (fun _ ↦ 1)
                  (fun r ↦ hb₁_x r s hsI₁ _ hxU₁) k)
      have hprod0 := eq_zero_of_tsum_exp_neg_dotProduct_eq_zero hdir_sum1
        (fun x hx ↦ hdir x fun j ↦ zero_lt_one.trans_le (hx j)) n
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hi_pos.ne')
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hw_cont : ∀ k : Fin m → ℕ, ContinuousOn (fun s ↦ w s k) (Set.Ico 0 T) :=
        fun k s hs ↦ (hw_deriv k s hs).continuousWithinAt
      have hrhs_cont : ContinuousOn (fun s ↦ rhs s n) (Set.Ico 0 T) := by
        dsimp only [rhs]
        refine ContinuousOn.sub ?_ ?_
        · refine continuousOn_const.mul ?_
          induction clusterBox n using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert k u hk ih =>
            simp_rw [Finset.sum_insert hk]
            exact ((continuousOn_const.mul (hw_cont k)).mul (hw_cont (n - k))).add ih
        · exact continuousOn_const.mul (hw_cont n)
      have hT_pos : 0 < T := ht.2
      have h_eq_int : ∀ s ∈ Set.Ioo (0 : ℝ) T, w s n = w₀ n + ∫ τ in (0 : ℝ)..s, rhs τ n := by
        intro s hs
        let rhsSeg : ℝ → ℝ := fun τ ↦ rhs (max 0 (min s τ)) n
        have hmap : ∀ τ : ℝ, max 0 (min s τ) ∈ Set.Ico 0 T := fun τ ↦
          ⟨le_max_left 0 _, (max_le hs.1.le (min_le_left s τ)).trans_lt hs.2⟩
        have hrhsSeg_cont : Continuous rhsSeg :=
          hrhs_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmap
        have hprim_cont : Continuous (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, rhsSeg u) :=
          intervalIntegral.continuous_primitive (fun a b ↦ hrhsSeg_cont.intervalIntegrable a b) 0
        have hIcc_sub : Set.Icc (0 : ℝ) s ⊆ Set.Ico 0 T :=
          fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt hs.2⟩
        have hf_cont : ContinuousOn
            (fun r ↦ w r n - (w₀ n + ∫ u in (0 : ℝ)..r, rhsSeg u)) (Set.Icc 0 s) :=
          ((hw_cont n).mono hIcc_sub).sub (continuousOn_const.add hprim_cont.continuousOn)
        have hd_diff : ∀ τ ∈ Set.Ioo (0 : ℝ) s,
            HasDerivAt (fun r ↦ w r n - (w₀ n + ∫ u in (0 : ℝ)..r, rhsSeg u)) 0 τ := by
          intro τ hτ
          have hτ_Ioo : τ ∈ Set.Ioo 0 T := ⟨hτ.1, hτ.2.trans hs.2⟩
          have hτ_Ico : τ ∈ Set.Ico 0 T := Set.Ioo_subset_Ico_self hτ_Ioo
          have hseg_eq : rhsSeg τ = rhs τ n := by
            dsimp only [rhsSeg]
            rw [min_eq_right hτ.2.le, max_eq_right hτ.1.le]
          have hd1 : HasDerivAt (fun r ↦ w r n) (rhs τ n) τ := by
            have h := (hw_deriv n τ hτ_Ico).hasDerivAt (Ico_mem_nhds hτ_Ioo.1 hτ_Ioo.2)
            rwa [h_open_eq τ hτ_Ioo] at h
          have hd2 : HasDerivAt (fun r ↦ w₀ n + ∫ u in (0 : ℝ)..r, rhsSeg u) (rhs τ n) τ := by
            have hftc := intervalIntegral.integral_hasDerivAt_right
              (hrhsSeg_cont.intervalIntegrable 0 τ)
              (hrhsSeg_cont.stronglyMeasurableAtFilter _ _)
              hrhsSeg_cont.continuousAt
            rw [hseg_eq] at hftc
            simpa using hftc.const_add (w₀ n)
          have hsub : HasDerivAt (fun r ↦ w r n - (w₀ n + ∫ u in (0 : ℝ)..r, rhsSeg u))
              (rhs τ n - rhs τ n) τ := hd1.sub hd2
          rwa [sub_self] at hsub
        have hconst_icc : Set.EqOn
            (fun r ↦ w r n - (w₀ n + ∫ u in (0 : ℝ)..r, rhsSeg u))
            (fun _ ↦ w (s / 2) n - (w₀ n + ∫ u in (0 : ℝ)..(s / 2), rhsSeg u))
            (Set.Icc 0 s) := by
          have hs2 : s / 2 ∈ Set.Ioo (0 : ℝ) s := ⟨half_pos hs.1, half_lt_self hs.1⟩
          have hsub_eq : Set.EqOn
              (fun r ↦ w r n - (w₀ n + ∫ u in (0 : ℝ)..r, rhsSeg u))
              (fun _ ↦ w (s / 2) n - (w₀ n + ∫ u in (0 : ℝ)..(s / 2), rhsSeg u))
              (Set.Ioo 0 s) := fun r hr ↦
            (convex_Ioo (0 : ℝ) s).is_const_of_fderivWithin_eq_zero
              (fun τ hτ ↦ (hd_diff τ hτ).differentiableAt.differentiableWithinAt)
              (fun τ hτ ↦ by
                rw [(hd_diff τ hτ).hasFDerivAt.hasFDerivWithinAt.fderivWithin
                  (uniqueDiffOn_Ioo 0 s τ hτ)]
                ext; simp) hr hs2
          exact hsub_eq.of_subset_closure hf_cont continuousOn_const
            Set.Ioo_subset_Icc_self (closure_Ioo hs.1.ne).symm.subset
        have heq_end := (hconst_icc (Set.right_mem_Icc.mpr hs.1.le)).trans
          (hconst_icc (Set.left_mem_Icc.mpr hs.1.le)).symm
        simp only [intervalIntegral.integral_same, add_zero, hw0 n, sub_self] at heq_end
        have hint_eq : ∫ τ in (0 : ℝ)..s, rhsSeg τ = ∫ τ in (0 : ℝ)..s, rhs τ n := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Set.uIcc_of_le hs.1.le] at hτ
          dsimp only [rhsSeg]
          rw [min_eq_right hτ.2, max_eq_right hτ.1]
        rw [← hint_eq]
        exact sub_eq_zero.mp heq_end
      let rhsHalf : ℝ → ℝ := fun τ ↦ rhs (max 0 (min (T / 2) τ)) n
      have hmapHalf : ∀ τ : ℝ, max 0 (min (T / 2) τ) ∈ Set.Ico 0 T := fun τ ↦
        ⟨le_max_left 0 _, (max_le (half_pos hT_pos).le (min_le_left (T / 2) τ)).trans_lt
          (half_lt_self hT_pos)⟩
      have hrhsHalf_cont : Continuous rhsHalf :=
        hrhs_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          hmapHalf
      have hd0_ext : HasDerivWithinAt (fun s ↦ w₀ n + ∫ τ in (0 : ℝ)..s, rhsHalf τ)
          (rhs 0 n) (Set.Ico 0 T) 0 := by
        have hftc0 := intervalIntegral.integral_hasDerivAt_right
          (hrhsHalf_cont.intervalIntegrable 0 0)
          (hrhsHalf_cont.stronglyMeasurableAtFilter _ _)
          hrhsHalf_cont.continuousAt
        have h0 : rhsHalf 0 = rhs 0 n := by
          dsimp only [rhsHalf]
          rw [min_eq_right (half_pos hT_pos).le, max_eq_right le_rfl]
        rw [h0] at hftc0
        simpa using (hftc0.const_add (w₀ n)).hasDerivWithinAt
      have hev_eq : (fun s ↦ w s n) =ᶠ[𝓝[Set.Ico 0 T] 0]
          (fun s ↦ w₀ n + ∫ τ in (0 : ℝ)..s, rhsHalf τ) := by
        have hmem : Set.Ico 0 (T / 2) ∈ 𝓝[Set.Ico 0 T] (0 : ℝ) := by
          rw [mem_nhdsWithin]
          refine ⟨Set.Iio (T / 2), isOpen_Iio, half_pos hT_pos, ?_⟩
          intro x hx
          exact ⟨hx.2.1, hx.1⟩
        filter_upwards [hmem] with s hs_half
        rcases eq_or_lt_of_le hs_half.1 with rfl | hs_pos
        · simp [hw0 n]
        · have hs_ioo : s ∈ Set.Ioo 0 T := ⟨hs_pos, hs_half.2.trans (half_lt_self hT_pos)⟩
          rw [h_eq_int s hs_ioo]
          congr 1
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [Set.uIcc_of_le hs_pos.le] at hτ
          dsimp only [rhsHalf]
          rw [min_eq_right (hτ.2.trans hs_half.2.le), max_eq_right hτ.1]
      exact hd0_ext.congr_of_eventuallyEq hev_eq (by simp [hw0 n])
    · have ht_Ioo : t ∈ Set.Ioo 0 T := ⟨ht_pos, ht.2⟩
      have hd := hw_deriv n t ht
      rwa [h_open_eq t ht_Ioo] at hd

end ConversePDE

end Papers.arxiv_2401_12844
