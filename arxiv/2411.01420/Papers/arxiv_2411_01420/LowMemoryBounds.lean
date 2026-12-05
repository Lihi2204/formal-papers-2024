module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2411_01420.LowMemoryChannel

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Appendix A Hypergeometric Tail, Lemma A.1, and Fourier Sub-Gaussian Norm

Formalizes the single-projector estimation guarantee (Lemma A.1, `lem_low_mem_single`,
`main.tex:681-697`) and the Fourier-phase Sub-Gaussian norm lemma (`main.tex:743-784`) for
Algorithm 2 (`the_algorithm_low_mem`) of Pulkit Sinha, *Dimension Independent and Computationally
Efficient Shadow Tomography* (`arXiv:2411.01420`).

## Main definitions

- `algo2Lambda`: rescaled Fourier phase eigenvalue $\lambda_j = \frac{\pi L}{2n}$
  (`main.tex:730,740,780`).

## Main results

- `hyperNoisePMF_tail_le`: elementary binomial-ratio tail bound
  $\Pr[|S| \ge t] \le 2 e^{-t^2 / p}$ on `hyperNoisePMF p` (`main.tex:692-694`).
- `low_mem_single_tail`, `lem_low_mem_single`: Lemma A.1 (`main.tex:681-697`).
- `four_pow_sq_le_choose_sq_mul`, `fourierProb_center_le`: elementary central binomial peak bound
  $f(0) \le \sqrt{2p} / N$ (`main.tex:752`).
- `fourier_exp_sq_avg_le_two`, `lem_low_mem_subgaussian`: Appendix A Sub-Gaussian norm lemma
  $\|\lambda_j\|_{\psi_2} \le 12 n / \sqrt{p}$ and $\max_l |\lambda_j(l)| = N \pi / (2n)$
  (`main.tex:746-784`).
-/

public section

noncomputable section

open Cslib.Quantum Cslib.Probability.PMF Matrix MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2411_01420

/-- Utility expressing `(p.toOuterMeasure s).toReal` as a finite indicator sum for a `PMF` on a
finite type. -/
theorem pmf_toOuterMeasure_toReal_eq_sum {α : Type*} [Fintype α] (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal = ∑ x : α, Set.indicator s (fun x ↦ (p x).toReal) x := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ by
    by_cases hx : x ∈ s
    · simp [Set.indicator_of_mem hx, PMF.apply_ne_top]
    · simp [Set.indicator_of_notMem hx])]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : x ∈ s <;> simp [hx]

/-! ### Hypergeometric Noise Tail Bound and Lemma A.1 (`main.tex:681-697`) -/

section LemmaA1

/-- Stepwise binomial ratio bound for the symmetric hypergeometric weights
$w(k) = \binom{2p}{k}^2 / \binom{4p}{2p}$: for `0 ≤ j < p`,
$w(p + j + 1) \le e^{-(2j + 1) / p} w(p + j)$. -/
private lemma hyper_weight_step {p j : ℕ} (hjp : j < p) :
    ((Nat.choose (2 * p) (p + j + 1) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) ≤
      Real.exp (-((2 * (j : ℝ) + 1) / (p : ℝ))) *
        (((Nat.choose (2 * p) (p + j) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose (4 * p) (2 * p) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hrec : (Nat.choose (2 * p) (p + j + 1) : ℝ) * ((p + j + 1 : ℕ) : ℝ) =
      (Nat.choose (2 * p) (p + j) : ℝ) * ((p - j : ℕ) : ℝ) := by
    have hN := Nat.choose_succ_right_eq (2 * p) (p + j)
    have hsub : 2 * p - (p + j) = p - j := by omega
    rw [hsub] at hN
    exact_mod_cast hN
  have hden_pos : (0 : ℝ) < ((p + j + 1 : ℕ) : ℝ) := by positivity
  have hratio_eq : (Nat.choose (2 * p) (p + j + 1) : ℝ) =
      (((p - j : ℕ) : ℝ) / ((p + j + 1 : ℕ) : ℝ)) * (Nat.choose (2 * p) (p + j) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne', mul_comm ((p - j : ℕ) : ℝ), hrec]
  have hratio_le : ((p - j : ℕ) : ℝ) / ((p + j + 1 : ℕ) : ℝ) ≤
      Real.exp (-((2 * (j : ℝ) + 1) / (2 * (p : ℝ)))) := by
    have hsub_cast : ((p - j : ℕ) : ℝ) = (p : ℝ) - (j : ℝ) := Nat.cast_sub hjp.le
    have h1 : ((p - j : ℕ) : ℝ) / ((p + j + 1 : ℕ) : ℝ) =
        1 - (2 * (j : ℝ) + 1) / ((p + j + 1 : ℕ) : ℝ) := by
      rw [hsub_cast]
      push_cast
      field_simp [hden_pos.ne']
      ring
    have h2 : (2 * (j : ℝ) + 1) / (2 * (p : ℝ)) ≤ (2 * (j : ℝ) + 1) / ((p + j + 1 : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_left (by positivity) hden_pos ?_
      have : p + j + 1 ≤ 2 * p := by omega
      exact_mod_cast this
    have h3 : 1 - (2 * (j : ℝ) + 1) / (2 * (p : ℝ)) ≤
        Real.exp (-((2 * (j : ℝ) + 1) / (2 * (p : ℝ)))) := by
      linarith [Real.add_one_le_exp (-((2 * (j : ℝ) + 1) / (2 * (p : ℝ))))]
    linarith
  have hsq_ratio : (((p - j : ℕ) : ℝ) / ((p + j + 1 : ℕ) : ℝ)) ^ 2 ≤
      Real.exp (-((2 * (j : ℝ) + 1) / (p : ℝ))) := by
    calc
      (((p - j : ℕ) : ℝ) / ((p + j + 1 : ℕ) : ℝ)) ^ 2
        ≤ (Real.exp (-((2 * (j : ℝ) + 1) / (2 * (p : ℝ))))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hratio_le 2
      _ = Real.exp (-((2 * (j : ℝ) + 1) / (p : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hratio_eq, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hsq_ratio (by positivity)

private lemma hyper_weight_shift {p : ℕ} (x : ℕ) :
    ∀ m : ℕ, x + m ≤ p →
      ((Nat.choose (2 * p) (p + x + m) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) ≤
        Real.exp (-((2 * (x : ℝ) * (m : ℝ) + (m : ℝ) ^ 2) / (p : ℝ))) *
          (((Nat.choose (2 * p) (p + x) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hxm
    have hstep := hyper_weight_step (p := p) (j := x + m) (by omega)
    have hih := ih (by omega)
    have hidx : p + x + (m + 1) = p + (x + m) + 1 := by omega
    have hidx2 : p + (x + m) = p + x + m := by omega
    rw [hidx2] at hstep
    rw [hidx, hidx2]
    calc
      ((Nat.choose (2 * p) (p + x + m + 1) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)
        ≤ Real.exp (-((2 * ((x + m : ℕ) : ℝ) + 1) / (p : ℝ))) *
            (((Nat.choose (2 * p) (p + x + m) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)) := hstep
      _ ≤ Real.exp (-((2 * ((x + m : ℕ) : ℝ) + 1) / (p : ℝ))) *
            (Real.exp (-((2 * (x : ℝ) * (m : ℝ) + (m : ℝ) ^ 2) / (p : ℝ))) *
              (((Nat.choose (2 * p) (p + x) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ))) :=
            mul_le_mul_of_nonneg_left hih (Real.exp_nonneg _)
      _ = Real.exp (-((2 * (x : ℝ) * ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) ^ 2) / (p : ℝ))) *
            (((Nat.choose (2 * p) (p + x) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)) := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring

/-- Elementary Hoeffding-type tail bound for the symmetric hypergeometric noise `hyperNoisePMF p`
(`main.tex:692-694`): for all `p > 0` and `t ≥ 0`,
$\Pr[|S| \ge t] \le 2 e^{-t^2 / p}$ (stronger than the paper's $2 e^{-t^2 / (4p)}$). -/
theorem hyperNoisePMF_tail_le {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) :
    ((hyperNoisePMF p).toOuterMeasure {y | t ≤ |(y.1 : ℝ) - (p : ℝ)|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [pmf_toOuterMeasure_toReal_eq_sum]
    have hle1 : (∑ y : Fin (2 * p + 1),
          Set.indicator {y : Fin (2 * p + 1) | (0 : ℝ) ≤ |(y.1 : ℝ) - (p : ℝ)|}
            (fun y ↦ (hyperNoisePMF p y).toReal) y) ≤ 1 := by
      have h1 : (∑ y : Fin (2 * p + 1), (hyperNoisePMF p y).toReal) = 1 := by
        rw [← ENNReal.toReal_sum (fun y _ ↦ PMF.apply_ne_top _ y)]
        have hts : ∑ y : Fin (2 * p + 1), hyperNoisePMF p y = 1 := by
          simpa [tsum_fintype] using (hyperNoisePMF p).tsum_coe
        rw [hts, ENNReal.toReal_one]
      calc
        _ ≤ ∑ y : Fin (2 * p + 1), (hyperNoisePMF p y).toReal :=
            Finset.sum_le_sum fun y _ ↦ Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) y
        _ = 1 := h1
    simp only [neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  · rw [pmf_toOuterMeasure_toReal_eq_sum]
    set m : ℕ := Nat.ceil t
    have hm_ge : t ≤ (m : ℝ) := Nat.le_ceil t
    have hm_pos : 0 < m := Nat.ceil_pos.mpr ht_pos
    by_cases hmp : p < m
    · have hzero : (∑ y : Fin (2 * p + 1),
          Set.indicator {y : Fin (2 * p + 1) | t ≤ |(y.1 : ℝ) - (p : ℝ)|}
            (fun y ↦ (hyperNoisePMF p y).toReal) y) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hnot : ¬ t ≤ |(y.1 : ℝ) - (p : ℝ)| := by
          intro hle
          have hlt_m : |(y.1 : ℝ) - (p : ℝ)| ≤ (p : ℝ) := by
            rw [abs_le]; constructor <;>
              · have : y.1 ≤ 2 * p := Nat.lt_succ_iff.mp y.2
                have : (y.1 : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast this
                linarith
          have : m ≤ p := Nat.ceil_le.mpr (hle.trans hlt_m)
          omega
        simp [Set.indicator, hnot]
      rw [hzero]
      positivity
    · push Not at hmp
      have hsum_eq : (∑ y : Fin (2 * p + 1),
            Set.indicator {y : Fin (2 * p + 1) | t ≤ |(y.1 : ℝ) - (p : ℝ)|}
              (fun y ↦ (hyperNoisePMF p y).toReal) y) ≤
          (∑ y ∈ Finset.univ.filter (fun y : Fin (2 * p + 1) ↦ p + m ≤ y.1),
            (hyperNoisePMF p y).toReal) +
          (∑ y ∈ Finset.univ.filter (fun y : Fin (2 * p + 1) ↦ y.1 ≤ p - m),
            (hyperNoisePMF p y).toReal) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hy : t ≤ |(y.1 : ℝ) - (p : ℝ)|
        · have hy' : y ∈ {y : Fin (2 * p + 1) | t ≤ |(y.1 : ℝ) - (p : ℝ)|} := hy
          simp only [Set.indicator_of_mem hy']
          have hdisj : p + m ≤ y.1 ∨ y.1 ≤ p - m := by
            by_cases hge : p ≤ y.1
            · left
              have h1 : t ≤ ((y.1 - p : ℕ) : ℝ) := by
                rw [Nat.cast_sub hge]
                simpa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hge))] using hy
              have := Nat.ceil_le.mpr h1
              omega
            · right
              have hlt : y.1 < p := Nat.lt_of_not_ge hge
              have h1 : t ≤ ((p - y.1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub hlt.le]
                have hneg : (y.1 : ℝ) - (p : ℝ) ≤ 0 := by
                  have : (y.1 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hlt.le
                  linarith
                simpa [abs_of_nonpos hneg] using hy
              have := Nat.ceil_le.mpr h1
              omega
          rcases hdisj with h1 | h2
          · have : 0 ≤ (if y.1 ≤ p - m then (hyperNoisePMF p y).toReal else 0) := by
              split_ifs <;> positivity
            simp only [h1, ↓reduceIte]; linarith
          · have : 0 ≤ (if p + m ≤ y.1 then (hyperNoisePMF p y).toReal else 0) := by
              split_ifs <;> positivity
            simp only [h2, ↓reduceIte]; linarith
        · have hy' : y ∉ {y : Fin (2 * p + 1) | t ≤ |(y.1 : ℝ) - (p : ℝ)|} := hy
          simp only [Set.indicator_of_notMem hy']
          have h1 : 0 ≤ (if p + m ≤ y.1 then (hyperNoisePMF p y).toReal else 0) := by
            split_ifs <;> positivity
          have h2 : 0 ≤ (if y.1 ≤ p - m then (hyperNoisePMF p y).toReal else 0) := by
            split_ifs <;> positivity
          linarith
      have hsym : (∑ y ∈ Finset.univ.filter (fun y : Fin (2 * p + 1) ↦ y.1 ≤ p - m),
            (hyperNoisePMF p y).toReal) =
          ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * p + 1) ↦ p + m ≤ y.1),
            (hyperNoisePMF p y).toReal := by
        refine Finset.sum_bij (fun y _ ↦ ⟨2 * p - y.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro y hy
          have h := (Finset.mem_filter.mp hy).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro y₁ _ y₂ _ heq
          have hval : 2 * p - y₁.1 = 2 * p - y₂.1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro y hy
          have h := (Finset.mem_filter.mp hy).2
          refine ⟨⟨2 * p - y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro y _
          rw [hyperNoisePMF_toReal, hyperNoisePMF_toReal]
          dsimp only
          rw [Nat.choose_symm (Nat.lt_succ_iff.mp y.2)]
      have hupper : (∑ y ∈ Finset.univ.filter (fun y : Fin (2 * p + 1) ↦ p + m ≤ y.1),
            (hyperNoisePMF p y).toReal) ≤ Real.exp (-(m : ℝ) ^ 2 / (p : ℝ)) := by
        have hbij : (∑ y ∈ Finset.univ.filter (fun y : Fin (2 * p + 1) ↦ p + m ≤ y.1),
              (hyperNoisePMF p y).toReal) =
            ∑ x ∈ Finset.range (p - m + 1),
              ((Nat.choose (2 * p) (p + x + m) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) := by
          refine Finset.sum_bij (fun y _ ↦ y.1 - (p + m)) ?_ ?_ ?_ ?_
          · intro y hy
            have h := (Finset.mem_filter.mp hy).2
            exact Finset.mem_range.mpr (by omega)
          · intro y₁ hy₁ y₂ hy₂ heq
            have h₁ := (Finset.mem_filter.mp hy₁).2
            have h₂ := (Finset.mem_filter.mp hy₂).2
            exact Fin.ext (by omega)
          · intro x hx
            have hx' : x < p - m + 1 := Finset.mem_range.mp hx
            refine ⟨⟨p + x + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; omega⟩, by dsimp only; omega⟩
          · intro y hy
            have h := (Finset.mem_filter.mp hy).2
            rw [hyperNoisePMF_toReal, show p + (y.1 - (p + m)) + m = y.1 by omega]
        rw [hbij]
        have hstep_le : (∑ x ∈ Finset.range (p - m + 1),
              ((Nat.choose (2 * p) (p + x + m) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)) ≤
            Real.exp (-(m : ℝ) ^ 2 / (p : ℝ)) *
              ∑ x ∈ Finset.range (p - m + 1),
                ((Nat.choose (2 * p) (p + x) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hx' : x + m ≤ p := by have := Finset.mem_range.mp hx; omega
          refine (hyper_weight_shift x m hx').trans ?_
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (by nlinarith) hp_pos.le
        have hsum_le1 : (∑ x ∈ Finset.range (p - m + 1),
              ((Nat.choose (2 * p) (p + x) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)) ≤ 1 := by
          have hsub : (∑ x ∈ Finset.range (p - m + 1),
                ((Nat.choose (2 * p) (p + x) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)) ≤
              ∑ k ∈ Finset.range (2 * p + 1),
                ((Nat.choose (2 * p) k : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) := by
            have hinj : (∑ x ∈ Finset.range (p - m + 1),
                  ((Nat.choose (2 * p) (p + x) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)) =
                ∑ k ∈ (Finset.range (p - m + 1)).image (fun x ↦ p + x),
                  ((Nat.choose (2 * p) k : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) := by
              rw [Finset.sum_image]
              intro a _ b _ hab; dsimp only at hab; omega
            rw [hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
            have := Finset.mem_range.mp hx
            exact Finset.mem_range.mpr (by omega)
          have heq1 : (∑ k ∈ Finset.range (2 * p + 1),
                ((Nat.choose (2 * p) k : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ)) = 1 := by
            rw [← Finset.sum_div]
            have hsumR : (∑ k ∈ Finset.range (2 * p + 1), (Nat.choose (2 * p) k : ℝ) ^ 2) =
                (Nat.choose (4 * p) (2 * p) : ℝ) := by exact_mod_cast sum_choose_sq p
            have hpos : (0 : ℝ) < (Nat.choose (4 * p) (2 * p) : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            rw [hsumR, div_self hpos.ne']
          linarith
        calc
          (∑ x ∈ Finset.range (p - m + 1),
              ((Nat.choose (2 * p) (p + x + m) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ))
            ≤ Real.exp (-(m : ℝ) ^ 2 / (p : ℝ)) *
                ∑ x ∈ Finset.range (p - m + 1),
                  ((Nat.choose (2 * p) (p + x) : ℝ) ^ 2) / (Nat.choose (4 * p) (2 * p) : ℝ) :=
              hstep_le
          _ ≤ Real.exp (-(m : ℝ) ^ 2 / (p : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hsum_le1 (Real.exp_nonneg _)
          _ = Real.exp (-(m : ℝ) ^ 2 / (p : ℝ)) := mul_one _
      have hexp_le : Real.exp (-(m : ℝ) ^ 2 / (p : ℝ)) ≤ Real.exp (-t ^ 2 / (p : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hm_ge 2) hp_pos.le
      linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit single-projector tail bound for Algorithm 2 (`main.tex:681-697`):
for any projector `M`, density matrix `ρ`, `0 < n`, `0 < p`, `p + n < N`, and `ε > 0`,
$\Pr[|\hat\mu - \mathbb{E}_\rho[M]| > \epsilon] \le 2 e^{-n \epsilon^2 / 2} +
2 e^{-n^2 \epsilon^2 / (4p)}$. -/
theorem low_mem_single_tail {ρ M : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hM : IsProjector M)
    {n N p : ℕ} (hn : 0 < n) (hp : 0 < p) (hpn : p + n < N) {ε : ℝ} (hε : 0 < ε) :
    ((algo2SinglePMF ρ hρ M hM.isHermitian n (by omega : p < N)).toOuterMeasure
      {μ | ε < |algo2Estimate n N μ - expectVal ρ M|}).toReal ≤
      2 * Real.exp (-((n : ℝ) * ε ^ 2 / 2)) +
        2 * Real.exp (-((n : ℝ) ^ 2 * ε ^ 2 / (4 * (p : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [algo2SinglePMF_eq_bind_eigen ρ hρ M hM n N p hpn]
  set P_A := Cslib.Probability.PMF.pi (fun _ : Fin n ↦ eigenPMF hM.isHermitian ρ hρ)
  let ker : (Fin n → ι) → PMF (Fin (2 * N)) := fun a ↦
    (hyperNoisePMF p).map fun y ↦
      (⟨N - p + y.1 + eigenCount hM a, by have := eigenCount_le hM a; omega⟩ : Fin (2 * N))
  let pre : Set (Fin n → ι) :=
    {a | |(eigenCount hM a : ℝ) / (n : ℝ) - expectVal ρ M| < ε / 2}
  let fail : Set (Fin (2 * N)) := {μ | ε < |algo2Estimate n N μ - expectVal ρ M|}
  set q : ℝ := 2 * Real.exp (-((n : ℝ) ^ 2 * ε ^ 2 / (4 * (p : ℝ))))
  have hstep : ∀ a ∈ P_A.support, a ∈ pre → ((ker a).toOuterMeasure fail).toReal ≤ q := by
    intro a _ ha
    have ha_lt : |(eigenCount hM a : ℝ) / (n : ℝ) - expectVal ρ M| < ε / 2 := ha
    change (((hyperNoisePMF p).map _).toOuterMeasure fail).toReal ≤ q
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : (fun y : Fin (2 * p + 1) ↦
          (⟨N - p + y.1 + eigenCount hM a, by have := eigenCount_le hM a; omega⟩ : Fin (2 * N))) ⁻¹'
        fail ⊆ {y : Fin (2 * p + 1) | (n : ℝ) * (ε / 2) ≤ |(y.1 : ℝ) - (p : ℝ)|} := by
      intro y hy
      simp only [fail, Set.mem_preimage, Set.mem_ofPred_eq, algo2Estimate_eq, centeredInt_eq]
        at hy ⊢
      have hcast : (((((N - p + y.1 + eigenCount hM a : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) =
          (eigenCount hM a : ℝ) + ((y.1 : ℝ) - (p : ℝ)) := by
        exact_mod_cast (by omega : ((N - p + y.1 + eigenCount hM a : ℕ) : ℤ) - (N : ℤ) =
          (eigenCount hM a : ℤ) + ((y.1 : ℤ) - (p : ℤ)))
      rw [hcast, add_div] at hy
      have htri : |(eigenCount hM a : ℝ) / (n : ℝ) + ((y.1 : ℝ) - (p : ℝ)) / (n : ℝ) -
            expectVal ρ M| ≤
          |(eigenCount hM a : ℝ) / (n : ℝ) - expectVal ρ M| +
            |((y.1 : ℝ) - (p : ℝ)) / (n : ℝ)| := by
        simpa [add_sub_right_comm] using
          abs_add_le ((eigenCount hM a : ℝ) / (n : ℝ) - expectVal ρ M)
            (((y.1 : ℝ) - (p : ℝ)) / (n : ℝ))
      have hdiv : ε / 2 < |((y.1 : ℝ) - (p : ℝ)) / (n : ℝ)| := by linarith
      rw [abs_div, abs_of_pos hn_pos, lt_div_iff₀ hn_pos] at hdiv
      linarith
    have hmono : ((hyperNoisePMF p).toOuterMeasure
          ((fun y : Fin (2 * p + 1) ↦
            (⟨N - p + y.1 + eigenCount hM a, by have := eigenCount_le hM a; omega⟩ :
              Fin (2 * N))) ⁻¹' fail)).toReal ≤
        ((hyperNoisePMF p).toOuterMeasure
          {y : Fin (2 * p + 1) | (n : ℝ) * (ε / 2) ≤ |(y.1 : ℝ) - (p : ℝ)|}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((hyperNoisePMF p).toOuterMeasure.mono hsub)
    refine hmono.trans ((hyperNoisePMF_tail_le hp (by positivity)).trans ?_)
    have harg : -((n : ℝ) * (ε / 2)) ^ 2 / (p : ℝ) =
        -((n : ℝ) ^ 2 * ε ^ 2 / (4 * (p : ℝ))) := by ring
    rw [harg]
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    P_A ker pre fail (by positivity) hstep
  have hhoeff : (P_A.toOuterMeasure preᶜ).toReal ≤ 2 * Real.exp (-((n : ℝ) * ε ^ 2 / 2)) := by
    have hmean : ∑ x : ι, (eigenPMF hM.isHermitian ρ hρ x).toReal *
        hM.isHermitian.eigenvalues x = expectVal ρ M := by
      have hterm : ∀ x : ι, (eigenPMF hM.isHermitian ρ hρ x).toReal =
          eigenProb hM.isHermitian ρ x := fun x ↦ by
        rw [eigenPMF_apply, ENNReal.toReal_ofReal (eigenProb_nonneg hM.isHermitian hρ.posSemidef x)]
      simp_rw [hterm]
      exact sum_eigenProb_mul_eigenvalues hM.isHermitian
    have hsub : preᶜ ⊆ {a : Fin n → ι |
        (n : ℝ) * (ε / 2) ≤
          |∑ r : Fin n, hM.isHermitian.eigenvalues (a r) -
            ∑ _r : Fin n, ∑ x : ι, (eigenPMF hM.isHermitian ρ hρ x).toReal *
              hM.isHermitian.eigenvalues x|} := by
      intro a ha
      have ha' : ε / 2 ≤ |(eigenCount hM a : ℝ) / (n : ℝ) - expectVal ρ M| := not_lt.mp ha
      simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, sum_eigenvalues_eq_eigenCount hM a]
      have hrew : (eigenCount hM a : ℝ) / (n : ℝ) - expectVal ρ M =
          ((eigenCount hM a : ℝ) - (n : ℝ) * expectVal ρ M) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [hrew, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos, mul_comm (ε / 2)] at ha'
      exact ha'
    have hconc := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
      (p := fun _ : Fin n ↦ eigenPMF hM.isHermitian ρ hρ)
      (score := fun _ x ↦ hM.isHermitian.eigenvalues x)
      (fun _ x _ ↦ isHermitian_eigenvalues_mem_Icc_of_isPOVMElement hM.isPOVMElement x)
      (γ := ε / 2) (by positivity)
    simp only [Fintype.card_fin] at hconc
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (P_A.toOuterMeasure.mono hsub)
    refine hmono.trans (hconc.trans ?_)
    have harg : -2 * (n : ℝ) * (ε / 2) ^ 2 = -((n : ℝ) * ε ^ 2 / 2) := by ring
    rw [harg]
  linarith

/-- **Lemma A.1 (`lem_low_mem_single`, `main.tex:681-697`)**: Algorithm 2's single-projector
estimation procedure outputs an estimate of $\mathbb{E}_\rho[M]$ within additive error $\epsilon$
with probability at least $1 - \delta$ whenever
$n \ge \frac{2}{\epsilon^2} \log(4/\delta)$, $p \le \frac{n^2 \epsilon^2}{4 \log(4/\delta)}$, and
$p + n < N$ (automatic for $N = 2 n^2$). -/
theorem lem_low_mem_single {ρ M : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hM : IsProjector M)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {n N p : ℕ} (hp : 0 < p) (hpn : p + n < N)
    (hn : 2 * (1 / ε ^ 2) * Real.log (4 / δ) ≤ (n : ℝ))
    (hp_le : (p : ℝ) ≤ (n : ℝ) ^ 2 * ε ^ 2 / (4 * Real.log (4 / δ))) :
    ((algo2SinglePMF ρ hρ M hM.isHermitian n (by omega : p < N)).toOuterMeasure
      {μ | ε < |algo2Estimate n N μ - expectVal ρ M|}).toReal ≤ δ := by
  have hlog_pos : 0 < Real.log (4 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hn_pos_R : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_R
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have h1 : 2 * Real.exp (-((n : ℝ) * ε ^ 2 / 2)) ≤ δ / 2 := by
    have harg : -((n : ℝ) * ε ^ 2 / 2) ≤ Real.log (δ / 4) := by
      rw [show δ / 4 = (4 / δ)⁻¹ by field_simp [hδ0.ne'], Real.log_inv]
      have hmul := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ ε ^ 2 / 2)
      have hL : 2 * (1 / ε ^ 2) * Real.log (4 / δ) * (ε ^ 2 / 2) = Real.log (4 / δ) := by
        field_simp [hε.ne']
      linarith
    calc
      2 * Real.exp (-((n : ℝ) * ε ^ 2 / 2))
        ≤ 2 * Real.exp (Real.log (δ / 4)) := by gcongr
      _ = 2 * (δ / 4) := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by ring
  have h2 : 2 * Real.exp (-((n : ℝ) ^ 2 * ε ^ 2 / (4 * (p : ℝ)))) ≤ δ / 2 := by
    have harg : -((n : ℝ) ^ 2 * ε ^ 2 / (4 * (p : ℝ))) ≤ Real.log (δ / 4) := by
      rw [show δ / 4 = (4 / δ)⁻¹ by field_simp [hδ0.ne'], Real.log_inv]
      have hmul : (p : ℝ) * (4 * Real.log (4 / δ)) ≤ (n : ℝ) ^ 2 * ε ^ 2 :=
        (le_div_iff₀ (by positivity)).mp hp_le
      have hdiv : Real.log (4 / δ) ≤ (n : ℝ) ^ 2 * ε ^ 2 / (4 * (p : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    calc
      2 * Real.exp (-((n : ℝ) ^ 2 * ε ^ 2 / (4 * (p : ℝ))))
        ≤ 2 * Real.exp (Real.log (δ / 4)) := by gcongr
      _ = 2 * (δ / 4) := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by ring
  exact (low_mem_single_tail hρ hM hn_pos hp hpn hε).trans (by linarith)

end LemmaA1

/-! ### Central Binomial Bound and Appendix A Sub-Gaussian Norm Lemma (`main.tex:743-784`) -/

section SubGaussianFourier

/-- Elementary central binomial lower bound: $4^{2m} \le 4m \binom{2m}{m}^2$ for all $m \ge 1$. -/
theorem four_pow_sq_le_choose_sq_mul {m : ℕ} (hm : 1 ≤ m) :
    4 ^ (2 * m) ≤ 4 * m * (Nat.choose (2 * m) m) ^ 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · norm_num
    · have hih := ih hm_pos
      have hrec : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
          2 * (2 * m + 1) * Nat.choose (2 * m) m := by
        have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
          simpa [show 2 * m + 1 - m = m + 1 by omega] using this
        have hstep1 : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) (m + 1) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
          omega
        have hstep2 : Nat.choose (2 * m) (m + 1) * (m + 1) = Nat.choose (2 * m) m * m := by
          have := Nat.choose_succ_right_eq (2 * m) m
          simpa [show 2 * m - m = m by omega] using this
        have hstep3 : (m + 1) * Nat.choose (2 * m + 1) (m + 1) =
            (2 * m + 1) * Nat.choose (2 * m) m := by
          rw [Nat.choose_succ_succ (2 * m) m, mul_add]
          linarith
        rw [hstep1]
        linarith
      have hsq : (m + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 =
          4 * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2 := by
        calc
          (m + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2
            = ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 := by ring
          _ = (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 := by rw [hrec]
          _ = 4 * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2 := by ring
      have hstep : m * (m + 1) * (4 ^ (2 * (m + 1))) ≤
          m * (m + 1) * (4 * (m + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) := by
        have hpow : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
        have hineq : 16 * m * (m + 1) ≤ 4 * (2 * m + 1) ^ 2 := by nlinarith
        calc
          m * (m + 1) * (4 ^ (2 * (m + 1)))
            = 16 * (m + 1) * (m * 4 ^ (2 * m)) := by rw [hpow]; ring
          _ ≤ 16 * (m + 1) * (m * (4 * m * (Nat.choose (2 * m) m) ^ 2)) := by gcongr
          _ = 4 * m * (16 * m * (m + 1)) * (Nat.choose (2 * m) m) ^ 2 := by ring
          _ ≤ 4 * m * (4 * (2 * m + 1) ^ 2) * (Nat.choose (2 * m) m) ^ 2 := by gcongr
          _ = 4 * m * ((m + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) := by
              rw [hsq]; ring
          _ = m * (m + 1) * (4 * (m + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hstep (by positivity)

/-- Explicit peak bound $f(0) = \frac{2^{4p}}{2 \binom{4p}{2p} N} \le \frac{\sqrt{2p}}{N}$
(`main.tex:752`). -/
theorem fourierProb_center_le {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    fourierProb N p ⟨N, by omega⟩ ≤ Real.sqrt (2 * (p : ℝ)) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hch_pos : (0 : ℝ) < (Nat.choose (4 * p) (2 * p) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [fourierProb_eq, centeredInt_eq]
  dsimp only
  simp only [sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
  rw [div_le_div_iff₀ (by positivity) hN_pos]
  have hnat := four_pow_sq_le_choose_sq_mul (m := 2 * p) (by omega)
  have hR : ((4 : ℝ) ^ (2 * (2 * p))) ≤
      4 * (2 * (p : ℝ)) * (Nat.choose (4 * p) (2 * p) : ℝ) ^ 2 := by
    have h4p : 2 * (2 * p) = 4 * p := by omega
    have hnat' : (4 : ℝ) ^ (2 * (2 * p)) ≤
        4 * ((2 * p : ℕ) : ℝ) * (Nat.choose (2 * (2 * p)) (2 * p) : ℝ) ^ 2 := by
      exact_mod_cast hnat
    simpa [h4p] using hnat'
  have hsq : ((2 : ℝ) ^ (4 * p)) ^ 2 ≤ (2 * Real.sqrt (2 * (p : ℝ)) *
      (Nat.choose (4 * p) (2 * p) : ℝ)) ^ 2 := by
    calc
      ((2 : ℝ) ^ (4 * p)) ^ 2 = (4 : ℝ) ^ (2 * (2 * p)) := by
        rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
      _ ≤ 4 * (2 * (p : ℝ)) * (Nat.choose (4 * p) (2 * p) : ℝ) ^ 2 := hR
      _ = (2 * Real.sqrt (2 * (p : ℝ)) * (Nat.choose (4 * p) (2 * p) : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hbase : (2 : ℝ) ^ (4 * p) ≤ 2 * Real.sqrt (2 * (p : ℝ)) * (Nat.choose (4 * p) (2 * p) : ℝ) :=
    le_of_sq_le_sq hsq (by positivity)
  nlinarith

/-- Cosine-to-Gaussian comparison for $|x| \le \pi / 2$:
$0 \le \cos x \le \exp(-x^2 / 4)$ (`main.tex:756-757`). -/
private lemma cos_le_exp_neg_sq_div_four {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    0 ≤ Real.cos x ∧ Real.cos x ≤ Real.exp (-x ^ 2 / 4) := by
  have hnonneg : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc (abs_le.mp hx)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq_le : x ^ 2 ≤ 6 := by
    have h2 : |x| ≤ 2 := hx.trans (by linarith)
    have h4 : |x| ^ 2 ≤ 4 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at h4
    linarith
  have hcos := cos_le_quadratic_quartic_le (abs_le.mp hx)
  have hquad : Real.cos x ≤ 1 - x ^ 2 / 4 := by
    have : x ^ 4 / 24 ≤ x ^ 2 / 4 := by
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      nlinarith [sq_nonneg x]
    linarith
  have hexp : 1 - x ^ 2 / 4 ≤ Real.exp (-x ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (-x ^ 2 / 4)]
  exact ⟨hnonneg, hquad.trans hexp⟩

/-- Core Orlicz-$\psi_2$ exponential-moment bound for the Fourier distribution `fourierProb N p`
(`main.tex:746-779`): for all `0 < p < N`, setting $K = \frac{12 N}{\pi \sqrt{p}}$,
$\sum_{l \in R} f(l) \exp(l^2 / K^2) \le 2$. -/
theorem fourier_exp_sq_avg_le_two {N p : ℕ} (hp : 0 < p) (hpN : p < N) :
    let K : ℝ := 12 * (N : ℝ) / (Real.pi * Real.sqrt (p : ℝ))
    ∑ l : Fin (2 * N), fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2) ≤ 2 := by
  intro K
  have hN : 0 < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hK_pos : 0 < K := by positivity
  let lmax : ℝ := 6 * (N : ℝ) / (Real.pi * Real.sqrt (p : ℝ))
  have hlmax_pos : 0 < lmax := by positivity
  have hsplit : (∑ l : Fin (2 * N),
        fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) =
      (∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ |(centeredInt N l : ℝ)| ≤ lmax),
        fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) +
      (∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ ¬ |(centeredInt N l : ℝ)| ≤ lmax),
        fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hbulk : (∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ |(centeredInt N l : ℝ)| ≤ lmax),
        fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) ≤ Real.exp (1 / 4) := by
    calc
      (∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ |(centeredInt N l : ℝ)| ≤ lmax),
          fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2))
        ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ |(centeredInt N l : ℝ)| ≤ lmax),
            fourierProb N p l * Real.exp (1 / 4) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hle : |(centeredInt N l : ℝ)| ≤ lmax := (Finset.mem_filter.mp hl).2
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (fourierProb_nonneg N p l)
          have hdiv : |(centeredInt N l : ℝ)| / K ≤ 1 / 2 := by
            calc
              |(centeredInt N l : ℝ)| / K ≤ lmax / K := div_le_div_of_nonneg_right hle hK_pos.le
              _ = 1 / 2 := by
                dsimp only [lmax, K]
                field_simp [hN_pos.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hp_pos).ne']
                ring
          have hsq : ((centeredInt N l : ℝ) / K) ^ 2 = (|(centeredInt N l : ℝ)| / K) ^ 2 := by
            simp [div_pow]
          rw [hsq]
          have hsq_le := pow_le_pow_left₀ (by positivity) hdiv 2
          linarith
      _ = (∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ |(centeredInt N l : ℝ)| ≤ lmax),
            fourierProb N p l) * Real.exp (1 / 4) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ l : Fin (2 * N), fourierProb N p l) * Real.exp (1 / 4) := by
          refine mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg (fun l ↦ fourierProb_nonneg N p l))
            (Real.exp_nonneg _)
      _ = Real.exp (1 / 4) := by rw [sum_fourierProb hpN, one_mul]
  have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 1.3 := by
    have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (1.3 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      have : (4 : ℕ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [this]
      linarith [Real.exp_one_lt_d9]
    exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) h4
  let β : ℝ := (p : ℝ) * Real.pi ^ 2 / (8 * (N : ℝ) ^ 2)
  have hβ_pos : 0 < β := by positivity
  let f0 : ℝ := fourierProb N p ⟨N, by omega⟩
  have hf0_nonneg : 0 ≤ f0 := fourierProb_nonneg N p _
  have hf0_le : f0 ≤ Real.sqrt (2 * (p : ℝ)) / (N : ℝ) := fourierProb_center_le hN hp
  have hpt : ∀ l : Fin (2 * N),
      fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2) ≤
        f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2) := fun l ↦ by
    have hfl_eq : fourierProb N p l =
        f0 * (Real.cos (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ)))) ^ (4 * p) := by
      dsimp only [f0]
      rw [fourierProb_eq, fourierProb_eq, centeredInt_eq N ⟨N, by omega⟩]
      simp only [sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, mul_pow]
      ring
    have hx_le : |Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ))| ≤ Real.pi / 2 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
      have hc_le : |(centeredInt N l : ℝ)| ≤ (N : ℝ) := by
        exact_mod_cast abs_centeredInt_le N l
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    obtain ⟨hcos_nn, hcos_le⟩ := cos_le_exp_neg_sq_div_four hx_le
    have hpow_le : (Real.cos (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ)))) ^ (4 * p) ≤
        Real.exp (-((p : ℝ) * (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ))) ^ 2)) := by
      calc
        (Real.cos (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ)))) ^ (4 * p)
          ≤ (Real.exp (-(Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ))) ^ 2 / 4)) ^ (4 * p) :=
            pow_le_pow_left₀ hcos_nn hcos_le (4 * p)
        _ = Real.exp (-((p : ℝ) * (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ))) ^ 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hfl_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hf0_nonneg
    calc
      (Real.cos (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ)))) ^ (4 * p) *
          Real.exp (((centeredInt N l : ℝ) / K) ^ 2)
        ≤ Real.exp (-((p : ℝ) * (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ))) ^ 2)) *
            Real.exp (((centeredInt N l : ℝ) / K) ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
      _ = Real.exp (-((p : ℝ) * (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ))) ^ 2) +
            ((centeredInt N l : ℝ) / K) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-β * (centeredInt N l : ℝ) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hK_sq : ((centeredInt N l : ℝ) / K) ^ 2 =
              (p : ℝ) * Real.pi ^ 2 * (centeredInt N l : ℝ) ^ 2 / (144 * (N : ℝ) ^ 2) := by
            dsimp only [K]
            rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]
            field_simp [hN_pos.ne', Real.pi_ne_zero]
            ring
          have hP_sq : (p : ℝ) * (Real.pi * (centeredInt N l : ℝ) / (2 * (N : ℝ))) ^ 2 =
              (p : ℝ) * Real.pi ^ 2 * (centeredInt N l : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2) := by
            ring
          rw [hK_sq, hP_sq]
          have hdiff : -((p : ℝ) * Real.pi ^ 2 * (centeredInt N l : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2)) +
              (p : ℝ) * Real.pi ^ 2 * (centeredInt N l : ℝ) ^ 2 / (144 * (N : ℝ) ^ 2) -
              (-β * (centeredInt N l : ℝ) ^ 2) =
              -(17 / 144) * ((p : ℝ) * Real.pi ^ 2 * (centeredInt N l : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
            dsimp only [β]; ring
          have hnn : 0 ≤ (p : ℝ) * Real.pi ^ 2 * (centeredInt N l : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
            positivity
          linarith
  let M : ℕ := Nat.floor lmax + 1
  have hM_gt : lmax < (M : ℝ) := by
    simp only [M, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one lmax
  have hM_pos : (0 : ℝ) < M := hlmax_pos.trans hM_gt
  have htail_le : (∑ l ∈ Finset.univ.filter
        (fun l : Fin (2 * N) ↦ ¬ |(centeredInt N l : ℝ)| ≤ lmax),
        fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) ≤ 0.7 := by
    have hsplit_pos : (∑ l ∈ Finset.univ.filter
          (fun l : Fin (2 * N) ↦ ¬ |(centeredInt N l : ℝ)| ≤ lmax),
          fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) ≤
        2 * f0 * ∑ r ∈ Finset.range N, Real.exp (-β * ((M + r : ℕ) : ℝ) ^ 2) := by
      have hterm0 : (∑ l ∈ Finset.univ.filter
            (fun l : Fin (2 * N) ↦ ¬ |(centeredInt N l : ℝ)| ≤ lmax),
            fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2)) ≤
          (∑ l ∈ Finset.univ.filter
            (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ ¬ |(centeredInt N l : ℝ)| ≤ lmax),
            f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2)) := by
        calc
          (∑ l ∈ Finset.univ.filter
              (fun l : Fin (2 * N) ↦ ¬ |(centeredInt N l : ℝ)| ≤ lmax),
              fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2))
            = ∑ l ∈ Finset.univ.filter
                (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ ¬ |(centeredInt N l : ℝ)| ≤ lmax),
                fourierProb N p l * Real.exp (((centeredInt N l : ℝ) / K) ^ 2) := by
              rw [Finset.sum_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rcases Nat.eq_zero_or_pos l.1 with hl0 | hlpos
              · have hl_eq : l = ⟨0, by omega⟩ := Fin.ext hl0
                rw [hl_eq]
                simp [fourierProb_zero_eq_zero hN hp]
              · simp [hlpos]
          _ ≤ _ := Finset.sum_le_sum fun l _ ↦ hpt l
      have h2side : (∑ l ∈ Finset.univ.filter
            (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ ¬ |(centeredInt N l : ℝ)| ≤ lmax),
            f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2)) ≤
          2 * f0 * ∑ r ∈ Finset.range N, Real.exp (-β * ((M + r : ℕ) : ℝ) ^ 2) := by
        have hpos_side : (∑ l ∈ Finset.univ.filter
              (fun l : Fin (2 * N) ↦ N + M ≤ l.1),
              f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2)) ≤
            f0 * ∑ r ∈ Finset.range N, Real.exp (-β * ((M + r : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hf0_nonneg
          have hinj : (∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ N + M ≤ l.1),
                Real.exp (-β * (centeredInt N l : ℝ) ^ 2)) =
              ∑ r ∈ (Finset.univ.filter (fun l : Fin (2 * N) ↦ N + M ≤ l.1)).image
                  (fun l : Fin (2 * N) ↦ l.1 - (N + M)),
                Real.exp (-β * ((M + r : ℕ) : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hge := (Finset.mem_filter.mp hl).2
              have hcz : centeredInt N l = ((M + (l.1 - (N + M)) : ℕ) : ℤ) := by
                rw [centeredInt_eq]; omega
              rw [hcz]; push_cast; rfl
            · intro l₁ hl₁ l₂ hl₂ heq
              have h1 : N + M ≤ l₁.1 := (Finset.mem_filter.mp hl₁).2
              have h2 : N + M ≤ l₂.1 := (Finset.mem_filter.mp hl₂).2
              dsimp only at heq
              exact Fin.ext (by omega)
          rw [hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Real.exp_nonneg _)
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨l, hl, rfl⟩
          have hge : N + M ≤ l.1 := (Finset.mem_filter.mp hl).2
          exact Finset.mem_range.mpr (by omega)
        have hneg_side : (∑ l ∈ Finset.univ.filter
              (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ l.1 + M ≤ N),
              f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2)) =
            ∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ N + M ≤ l.1),
              f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2) := by
          refine Finset.sum_bij (fun l hl ↦ ⟨2 * N - l.1, by
            have := (Finset.mem_filter.mp hl).2; omega⟩) ?_ ?_ ?_ ?_
          · intro l hl
            have h := (Finset.mem_filter.mp hl).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
          · intro l₁ _ l₂ _ heq
            have hval : 2 * N - l₁.1 = 2 * N - l₂.1 := congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro l hl
            have h : N + M ≤ l.1 := (Finset.mem_filter.mp hl).2
            refine ⟨⟨2 * N - l.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
          · intro l hl
            have h := (Finset.mem_filter.mp hl).2
            have hneg : (centeredInt N ⟨2 * N - l.1, by omega⟩ : ℝ) = -(centeredInt N l : ℝ) := by
              have hz : centeredInt N ⟨2 * N - l.1, by omega⟩ = -centeredInt N l := by
                rw [centeredInt_eq, centeredInt_eq]; dsimp only; omega
              exact_mod_cast hz
            rw [hneg, neg_sq]
        have hcover : (Finset.univ.filter
              (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ ¬ |(centeredInt N l : ℝ)| ≤ lmax)) ⊆
            (Finset.univ.filter (fun l : Fin (2 * N) ↦ N + M ≤ l.1)) ∪
            (Finset.univ.filter (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ l.1 + M ≤ N)) := by
          intro l hl
          have ⟨hlpos, hgt⟩ := (Finset.mem_filter.mp hl).2
          push Not at hgt
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hge : N ≤ l.1
          · left
            refine ⟨Finset.mem_univ _, ?_⟩
            have h1 : lmax < ((l.1 - N : ℕ) : ℝ) := by
              have hc : (centeredInt N l : ℝ) = ((l.1 - N : ℕ) : ℝ) := by
                rw [centeredInt_eq]
                exact_mod_cast (by omega : (l.1 : ℤ) - N = ((l.1 - N : ℕ) : ℤ))
              rw [hc, abs_of_nonneg (Nat.cast_nonneg _)] at hgt
              exact hgt
            have : M ≤ l.1 - N := by
              dsimp only [M]
              exact Nat.succ_le_of_lt ((Nat.floor_lt hlmax_pos.le).mpr h1)
            omega
          · right
            refine ⟨Finset.mem_univ _, hlpos, ?_⟩
            have h1 : lmax < ((N - l.1 : ℕ) : ℝ) := by
              have hc : (centeredInt N l : ℝ) = -((N - l.1 : ℕ) : ℝ) := by
                rw [centeredInt_eq]
                exact_mod_cast (by omega : (l.1 : ℤ) - N = -((N - l.1 : ℕ) : ℤ))
              rw [hc, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hgt
              exact hgt
            have : M ≤ N - l.1 := by
              dsimp only [M]
              exact Nat.succ_le_of_lt ((Nat.floor_lt hlmax_pos.le).mpr h1)
            omega
        have hunion_le : (∑ l ∈ Finset.univ.filter
              (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ ¬ |(centeredInt N l : ℝ)| ≤ lmax),
              f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2)) ≤
            (∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ N + M ≤ l.1),
              f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2)) +
            (∑ l ∈ Finset.univ.filter (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ l.1 + M ≤ N),
              f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2)) := by
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun l ↦ f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2))
            hcover (fun _ _ _ ↦ by positivity)
          have hui := Finset.sum_union_inter
            (s₁ := Finset.univ.filter (fun l : Fin (2 * N) ↦ N + M ≤ l.1))
            (s₂ := Finset.univ.filter (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ l.1 + M ≤ N))
            (f := fun l ↦ f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2))
          have hinter_nn : 0 ≤ ∑ l ∈
              Finset.univ.filter (fun l : Fin (2 * N) ↦ N + M ≤ l.1) ∩
              Finset.univ.filter (fun l : Fin (2 * N) ↦ 0 < l.1 ∧ l.1 + M ≤ N),
              f0 * Real.exp (-β * (centeredInt N l : ℝ) ^ 2) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
        linarith
      exact hterm0.trans h2side
    let q : ℝ := Real.exp (-(2 * β * (M : ℝ)))
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt1 : q < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have hgeom : (∑ r ∈ Finset.range N, Real.exp (-β * ((M + r : ℕ) : ℝ) ^ 2)) ≤
        Real.exp (-β * (M : ℝ) ^ 2) / (1 - q) := by
      have hterm : ∀ r ∈ Finset.range N,
          Real.exp (-β * ((M + r : ℕ) : ℝ) ^ 2) ≤ Real.exp (-β * (M : ℝ) ^ 2) * q ^ r := by
        intro r _
        rw [show q ^ r = Real.exp (-(2 * β * (M : ℝ) * (r : ℝ))) by
              dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring,
          ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        have hdiff : -β * ((M : ℝ) + (r : ℝ)) ^ 2 -
            (-β * (M : ℝ) ^ 2 + -(2 * β * (M : ℝ) * (r : ℝ))) = -(β * (r : ℝ) ^ 2) := by ring
        linarith [mul_nonneg hβ_pos.le (sq_nonneg (r : ℝ))]
      calc
        (∑ r ∈ Finset.range N, Real.exp (-β * ((M + r : ℕ) : ℝ) ^ 2))
          ≤ ∑ r ∈ Finset.range N, Real.exp (-β * (M : ℝ) ^ 2) * q ^ r := Finset.sum_le_sum hterm
        _ = Real.exp (-β * (M : ℝ) ^ 2) * ∑ r ∈ Finset.range N, q ^ r := (Finset.mul_sum _ _ _).symm
        _ = Real.exp (-β * (M : ℝ) ^ 2) * ((q ^ N - 1) / (q - 1)) := by
            rw [geom_sum_eq hq_lt1.ne]
        _ ≤ Real.exp (-β * (M : ℝ) ^ 2) * (1 / (1 - q)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
            rw [show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
              have : 1 - q ≠ 0 := by linarith
              field_simp [this, show q - 1 ≠ 0 by linarith]; ring]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le N]) (by linarith)
        _ = Real.exp (-β * (M : ℝ) ^ 2) / (1 - q) := by rw [mul_one_div]
    have hβM2 : 4 ≤ β * (M : ℝ) ^ 2 := by
      have h1 : β * lmax ^ 2 = 9 / 2 := by
        dsimp only [β, lmax]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]
        field_simp [hN_pos.ne', Real.pi_ne_zero, hp_pos.ne']
        ring
      have h2 : lmax ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ hlmax_pos.le hM_gt.le 2
      have h3 : β * lmax ^ 2 ≤ β * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h2 hβ_pos.le
      linarith
    have hexp_neg4 : Real.exp (-β * (M : ℝ) ^ 2) ≤ 0.02 := by
      have h1 : Real.exp (-β * (M : ℝ) ^ 2) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-4 : ℝ) ≤ 0.02 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hpow : (2.71 : ℝ) ^ 4 < Real.exp 4 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        linarith [show (50 : ℝ) < (2.71 : ℝ) ^ 4 by norm_num]
      exact h1.trans h2
    have hsqrt2 : Real.sqrt 2 < 1.5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    by_cases hu : 2 * β * (M : ℝ) ≤ 1
    · have h1q : β * (M : ℝ) ≤ 1 - q := by
        have hle := exp_neg_le_one_sub_add_sq_div_two (x := 2 * β * (M : ℝ)) (by positivity)
        have hsq : (2 * β * (M : ℝ)) ^ 2 / 2 ≤ β * (M : ℝ) := by
          calc
            (2 * β * (M : ℝ)) ^ 2 / 2 = (2 * β * (M : ℝ)) * (β * (M : ℝ)) := by ring
            _ ≤ 1 * (β * (M : ℝ)) := mul_le_mul_of_nonneg_right hu (by positivity)
            _ = β * (M : ℝ) := one_mul _
        dsimp only [q]
        linarith
      have hβM_ge : 3 * Real.pi * Real.sqrt (p : ℝ) / (4 * (N : ℝ)) ≤ β * (M : ℝ) := by
        have h1 : β * lmax = 3 * Real.pi * Real.sqrt (p : ℝ) / (4 * (N : ℝ)) := by
          dsimp only [β, lmax]
          field_simp [hN_pos.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hp_pos).ne']
          rw [Real.sq_sqrt hp_pos.le]
          ring
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hM_gt.le hβ_pos.le
      have hprod : 2 * f0 * (Real.exp (-β * (M : ℝ) ^ 2) / (1 - q)) ≤ 0.7 := by
        have hdiv : 2 * f0 / (1 - q) ≤ 8 * Real.sqrt 2 / (3 * Real.pi) := by
          have hnum : 2 * f0 ≤ 2 * (Real.sqrt 2 * Real.sqrt (p : ℝ) / (N : ℝ)) := by
            rw [← Real.sqrt_mul (by norm_num)]; linarith
          calc
            2 * f0 / (1 - q)
              ≤ (2 * (Real.sqrt 2 * Real.sqrt (p : ℝ) / (N : ℝ))) /
                  (3 * Real.pi * Real.sqrt (p : ℝ) / (4 * (N : ℝ))) :=
                div_le_div₀ (by positivity) hnum (by positivity) (hβM_ge.trans h1q)
            _ = 8 * Real.sqrt 2 / (3 * Real.pi) := by
                field_simp [hN_pos.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hp_pos).ne']
                ring
        have hpi3 : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d2
        have hconst : 8 * Real.sqrt 2 / (3 * Real.pi) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hratio_le : 2 * f0 / (1 - q) ≤ 2 := hdiv.trans hconst
        have hrew : 2 * f0 * (Real.exp (-β * (M : ℝ) ^ 2) / (1 - q)) =
            (2 * f0 / (1 - q)) * Real.exp (-β * (M : ℝ) ^ 2) := by ring
        rw [hrew]
        calc
          (2 * f0 / (1 - q)) * Real.exp (-β * (M : ℝ) ^ 2)
            ≤ 2 * 0.02 := mul_le_mul hratio_le hexp_neg4 (Real.exp_nonneg _) (by norm_num)
          _ ≤ 0.7 := by norm_num
      exact hsplit_pos.trans ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans hprod)
    · push Not at hu
      have h1q : 1 / 2 ≤ 1 - q := by
        have hq_le : q ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
        linarith
      have hf0_small : f0 ≤ Real.sqrt 2 := by
        have hpN_R : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN.le
        have hsqN : Real.sqrt (p : ℝ) ≤ (N : ℝ) := by
          calc
            Real.sqrt (p : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hpN_R
            _ ≤ (N : ℝ) := by
              have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              rw [Real.sqrt_le_left hN_pos.le]
              exact le_self_pow₀ h1 two_ne_zero
        have : Real.sqrt (2 * (p : ℝ)) / (N : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.sqrt_mul (by norm_num), div_le_iff₀ hN_pos]
          exact mul_le_mul_of_nonneg_left hsqN (Real.sqrt_nonneg 2)
        exact hf0_le.trans this
      have hprod : 2 * f0 * (Real.exp (-β * (M : ℝ) ^ 2) / (1 - q)) ≤ 0.7 := by
        have hdiv : Real.exp (-β * (M : ℝ) ^ 2) / (1 - q) ≤ 0.04 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have hdiv_nn : 0 ≤ Real.exp (-β * (M : ℝ) ^ 2) / (1 - q) :=
          div_nonneg (Real.exp_nonneg _) (by linarith)
        have h2f0 : 2 * f0 ≤ 3 := by linarith
        calc
          2 * f0 * (Real.exp (-β * (M : ℝ) ^ 2) / (1 - q))
            ≤ 3 * 0.04 := mul_le_mul h2f0 hdiv hdiv_nn (by norm_num)
          _ ≤ 0.7 := by norm_num
      exact hsplit_pos.trans ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans hprod)
  linarith

/-- Rescaled Fourier phase eigenvalue $\lambda_j = \frac{\pi L}{2n}$ for `N = 2 * n^2`
(`main.tex:730,740,780`). -/
def algo2Lambda (n N : ℕ) (l : Fin (2 * N)) : ℝ :=
  Real.pi * (centeredInt N l : ℝ) / (2 * (n : ℝ))

theorem algo2Lambda_eq (n N : ℕ) (l : Fin (2 * N)) :
    algo2Lambda n N l = Real.pi * (centeredInt N l : ℝ) / (2 * (n : ℝ)) := by
  rw [algo2Lambda]

/-- **Appendix A Sub-Gaussian Norm Lemma (`main.tex:780-784`)**: for `N = 2 * n^2` with `0 < n`
and `0 < p < N`, the Fourier eigenvalue $\lambda_j = \frac{\pi L}{2n}$ under `fourierPMF hpN`
satisfies both $\|\lambda_j\|_{\psi_2} \le 12 \frac{n}{\sqrt p}$ and
$\max_l |\lambda_j(l)| = N \cdot \frac{\pi}{2n}$. -/
theorem lem_low_mem_subgaussian {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hpN : p < 2 * n ^ 2) :
    let N := 2 * n ^ 2
    subGaussianNorm (algo2Lambda n N) (fourierPMF hpN).toMeasure ≤
        ENNReal.ofReal (12 * (n : ℝ) / Real.sqrt (p : ℝ)) ∧
      (∀ l : Fin (2 * N), |algo2Lambda n N l| ≤ (N : ℝ) * (Real.pi / (2 * (n : ℝ)))) ∧
      (∃ l : Fin (2 * N), |algo2Lambda n N l| = (N : ℝ) * (Real.pi / (2 * (n : ℝ)))) := by
  intro N
  have hN : 0 < N := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨?_, ?_, ?_⟩
  · set K_lam : ℝ := 12 * (n : ℝ) / Real.sqrt (p : ℝ)
    have hK_lam_pos : 0 < K_lam := by positivity
    refine subGaussianNorm_le_of_lintegral_le hK_lam_pos ?_
    rw [lintegral_fintype]
    have hterm : ∀ l : Fin (2 * N),
        ENNReal.ofReal (Real.exp (algo2Lambda n N l ^ 2 / K_lam ^ 2)) *
            (fourierPMF hpN).toMeasure {l} =
          ENNReal.ofReal (fourierProb N p l *
            Real.exp (((centeredInt N l : ℝ) /
              (12 * (N : ℝ) / (Real.pi * Real.sqrt (p : ℝ)))) ^ 2)) := fun l ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton l), mul_comm,
        fourierPMF_apply, ← ENNReal.ofReal_mul (fourierProb_nonneg N p l)]
      congr 3
      rw [algo2Lambda_eq, div_pow]
      have hN_eq : (N : ℝ) = 2 * (n : ℝ) ^ 2 := by simp only [N]; push_cast; ring
      rw [hN_eq]
      simp only [K_lam]
      field_simp [hn_pos.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hp_pos).ne']
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ mul_nonneg (fourierProb_nonneg N p l)
          (Real.exp_nonneg _)),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (fourier_exp_sq_avg_le_two hp hpN)
  · intro l
    rw [algo2Lambda_eq, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have hc : |(centeredInt N l : ℝ)| ≤ (N : ℝ) := by exact_mod_cast abs_centeredInt_le N l
    calc
      Real.pi * |(centeredInt N l : ℝ)| / (2 * (n : ℝ))
        = |(centeredInt N l : ℝ)| * (Real.pi / (2 * (n : ℝ))) := by ring
      _ ≤ (N : ℝ) * (Real.pi / (2 * (n : ℝ))) := by gcongr
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [algo2Lambda_eq, centeredInt_eq]
    dsimp only
    rw [Nat.cast_zero, zero_sub, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, abs_neg,
      abs_of_pos (by positivity)]
    ring

end SubGaussianFourier

end Papers.arxiv_2411_01420
