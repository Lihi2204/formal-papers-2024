module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2406_06312.BiasMachine
public import Papers.arxiv_2406_06312.CouplingMixing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Interval-Splitting Coalescent Coupling and $\Theta(S \log S)$ Mixing of Samaniego's Chain

Formalization of Lemma 10 in Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`):
the explicit interval-splitting coalescent Markovian coupling `samaniegoCoupling` for Samaniego's
$S$-state bias estimation chain, its exact harmonic-number Lyapunov drift, the uniform upper bound
$t_{\mathrm{mix}}(p) \le 4 S \log_2 S$ for all $p \in [0, 1]$, the coupon-collector lower bound
$\ln 2 \cdot (S - 1) \log_2 (S - 1) \le t_{\mathrm{mix}}(1)$, and a concrete non-degenerate witness
on $S = 3, p = 1 / 3$.

## Main declarations

- **Interval-splitting coupling**: `samaniegoCoupling`, `samaniegoCoupling_isMarkovCoupling`,
  `samaniegoCoupling_isCoalescentCoupling`, `expectedCoalescence_samaniegoCoupling_le`.
- **Uniform $\Theta(S \log S)$ mixing bounds (`lem:mix`)**: `samaniego_mixingTime_le`,
  `samaniego_one_mixingTime_ge`, `samaniego_witness_three_third`.

## Source correspondence

Source file: `EntropyPaper.tex`:
- Section 3.4: `samaniegoCoupling`,
  `samaniegoCoupling_isMarkovCoupling`, `samaniegoCoupling_isCoalescentCoupling`,
  `expectedCoalescence_samaniegoCoupling_le`, `samaniego_mixingTime_le`,
  `samaniego_one_mixingTime_ge`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06312

open scoped BigOperators Matrix Topology
open Filter Finset Matrix ProbabilityTheory

/-- Explicit interval-splitting coalescent Markovian coupling for `samaniegoMatrix S p` on
`Fin S × Fin S` (`lem:mix`). -/
def samaniegoCoupling (S : ℕ) (p : ℝ) :
    Matrix (Fin S × Fin S) (Fin S × Fin S) ℝ :=
  Matrix.of fun z w ↦
    let step (a b c d : Fin S) : ℝ :=
      if c.val = a.val + 1 ∧ d.val = b.val + 1 then
        ((S - 1 - b.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p
      else if c.val = a.val + 1 ∧ d = b then
        ((b.val - a.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p
      else if c = a ∧ d = b then
        (a.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
          ((S - 1 - b.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
      else if c = a ∧ d.val + 1 = b.val then
        ((b.val - a.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
      else if c.val + 1 = a.val ∧ d.val + 1 = b.val then
        (a.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
      else 0
    if z.1.val < z.2.val then step z.1 z.2 w.1 w.2
    else if z.2.val < z.1.val then step z.2 z.1 w.2 w.1
    else if w.1 = w.2 then samaniegoMatrix S p z.1 w.1
    else 0

lemma samaniegoCoupling_def (S : ℕ) (p : ℝ) :
    samaniegoCoupling S p =
      Matrix.of (fun z w : Fin S × Fin S ↦
        let step (a b c d : Fin S) : ℝ :=
          if c.val = a.val + 1 ∧ d.val = b.val + 1 then
            ((S - 1 - b.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p
          else if c.val = a.val + 1 ∧ d = b then
            ((b.val - a.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p
          else if c = a ∧ d = b then
            (a.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
              ((S - 1 - b.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
          else if c = a ∧ d.val + 1 = b.val then
            ((b.val - a.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
          else if c.val + 1 = a.val ∧ d.val + 1 = b.val then
            (a.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
          else 0
        if z.1.val < z.2.val then step z.1 z.2 w.1 w.2
        else if z.2.val < z.1.val then step z.2 z.1 w.2 w.1
        else if w.1 = w.2 then samaniegoMatrix S p z.1 w.1
        else 0) := by
  rfl

@[simp, grind =]
lemma samaniegoCoupling_apply (S : ℕ) (p : ℝ) (z w : Fin S × Fin S) :
    samaniegoCoupling S p z w =
      (let step (a b c d : Fin S) : ℝ :=
        if c.val = a.val + 1 ∧ d.val = b.val + 1 then
          ((S - 1 - b.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p
        else if c.val = a.val + 1 ∧ d = b then
          ((b.val - a.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p
        else if c = a ∧ d = b then
          (a.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
            ((S - 1 - b.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
        else if c = a ∧ d.val + 1 = b.val then
          ((b.val - a.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
        else if c.val + 1 = a.val ∧ d.val + 1 = b.val then
          (a.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
        else 0
      if z.1.val < z.2.val then step z.1 z.2 w.1 w.2
      else if z.2.val < z.1.val then step z.2 z.1 w.2 w.1
      else if w.1 = w.2 then samaniegoMatrix S p z.1 w.1
      else 0) := by
  rfl

private lemma sum_fin_ite_val_eq {S : ℕ} (k : ℕ) (c : ℝ) :
    ∑ j : Fin S, (if j.val = k then c else 0) = if k < S then c else 0 := by
  by_cases hk : k < S
  · simp only [hk, ↓reduceIte]
    have hsingle : ∑ j : Fin S, (if j.val = k then c else 0) =
        (if (⟨k, hk⟩ : Fin S).val = k then c else 0) :=
      Fintype.sum_eq_single (⟨k, hk⟩ : Fin S) fun j hj ↦ by
        have hne : j.val ≠ k := fun hv ↦ hj (Fin.ext hv)
        simp [hne]
    simpa using hsingle
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.val ≠ k := fun hv ↦ hk (hv ▸ j.isLt)
    simp [hne]

private lemma samaniegoCoupling_swap {S : ℕ} (p : ℝ) (x y u v : Fin S) :
    samaniegoCoupling S p (x, y) (u, v) = samaniegoCoupling S p (y, x) (v, u) := by
  simp only [samaniegoCoupling_apply]
  rcases lt_trichotomy x.val y.val with h | h | h
  · have hnot : ¬ y.val < x.val := Nat.not_lt_of_gt h
    simp [h, hnot]
  · have hxy : x = y := Fin.ext h
    subst hxy
    have hnot : ¬ x.val < x.val := Nat.lt_irrefl _
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv]
  · have hnot : ¬ x.val < y.val := Nat.not_lt_of_gt h
    simp [h, hnot]

private lemma samaniegoCoupling_lt_sum_add {S : ℕ} (p : ℝ) {x y : Fin S}
    (hxy : x.val < y.val) (u v : Fin S) :
    samaniegoCoupling S p (x, y) (u, v) =
      (if u.val = x.val + 1 ∧ v.val = y.val + 1 then
        ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0) +
      (if u.val = x.val + 1 ∧ v = y then
        ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0) +
      (if u = x ∧ v = y then
        (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
          ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0) +
      (if u = x ∧ v.val + 1 = y.val then
        ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0) +
      (if u.val + 1 = x.val ∧ v.val + 1 = y.val then
        (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0) := by
  rw [samaniegoCoupling_apply]
  dsimp only
  rw [ite_eq_left_of_eq_true (h := eq_true hxy)]
  have _ := hxy
  by_cases h1 : u.val = x.val + 1 ∧ v.val = y.val + 1
  · have h2 : ¬ (u.val = x.val + 1 ∧ v = y) := by intro h; have := congrArg Fin.val h.2; omega
    have h3 : ¬ (u = x ∧ v = y) := by intro h; have := congrArg Fin.val h.1; omega
    have h4 : ¬ (u = x ∧ v.val + 1 = y.val) := by intro h; have := congrArg Fin.val h.1; omega
    have h5 : ¬ (u.val + 1 = x.val ∧ v.val + 1 = y.val) := by omega
    rw [ite_eq_left_of_eq_true (h := eq_true h1), ite_eq_left_of_eq_true (h := eq_true h1),
      ite_eq_right_of_eq_false (h := eq_false h2), ite_eq_right_of_eq_false (h := eq_false h3),
      ite_eq_right_of_eq_false (h := eq_false h4), ite_eq_right_of_eq_false (h := eq_false h5)]
    ring
  · by_cases h2 : u.val = x.val + 1 ∧ v = y
    · have h3 : ¬ (u = x ∧ v = y) := by intro h; have := congrArg Fin.val h.1; omega
      have h4 : ¬ (u = x ∧ v.val + 1 = y.val) := by intro h; have := congrArg Fin.val h.1; omega
      have h5 : ¬ (u.val + 1 = x.val ∧ v.val + 1 = y.val) := by omega
      rw [ite_eq_right_of_eq_false (h := eq_false h1), ite_eq_right_of_eq_false (h := eq_false h1),
        ite_eq_left_of_eq_true (h := eq_true h2), ite_eq_left_of_eq_true (h := eq_true h2),
        ite_eq_right_of_eq_false (h := eq_false h3), ite_eq_right_of_eq_false (h := eq_false h4),
        ite_eq_right_of_eq_false (h := eq_false h5)]
      ring
    · by_cases h3 : u = x ∧ v = y
      · have h4 : ¬ (u = x ∧ v.val + 1 = y.val) := by
          intro h; have := congrArg Fin.val h3.2; omega
        have h5 : ¬ (u.val + 1 = x.val ∧ v.val + 1 = y.val) := by
          intro h; have := congrArg Fin.val h3.1; omega
        rw [ite_eq_right_of_eq_false (h := eq_false h1),
          ite_eq_right_of_eq_false (h := eq_false h1),
          ite_eq_right_of_eq_false (h := eq_false h2),
          ite_eq_right_of_eq_false (h := eq_false h2),
          ite_eq_left_of_eq_true (h := eq_true h3), ite_eq_left_of_eq_true (h := eq_true h3),
          ite_eq_right_of_eq_false (h := eq_false h4), ite_eq_right_of_eq_false (h := eq_false h5)]
        ring
      · by_cases h4 : u = x ∧ v.val + 1 = y.val
        · have h5 : ¬ (u.val + 1 = x.val ∧ v.val + 1 = y.val) := by
            intro h; have := congrArg Fin.val h4.1; omega
          rw [ite_eq_right_of_eq_false (h := eq_false h1),
            ite_eq_right_of_eq_false (h := eq_false h1),
            ite_eq_right_of_eq_false (h := eq_false h2),
            ite_eq_right_of_eq_false (h := eq_false h2),
            ite_eq_right_of_eq_false (h := eq_false h3),
            ite_eq_right_of_eq_false (h := eq_false h3),
            ite_eq_left_of_eq_true (h := eq_true h4), ite_eq_left_of_eq_true (h := eq_true h4),
            ite_eq_right_of_eq_false (h := eq_false h5)]
          ring
        · by_cases h5 : u.val + 1 = x.val ∧ v.val + 1 = y.val
          · rw [ite_eq_right_of_eq_false (h := eq_false h1),
              ite_eq_right_of_eq_false (h := eq_false h1),
              ite_eq_right_of_eq_false (h := eq_false h2),
              ite_eq_right_of_eq_false (h := eq_false h2),
              ite_eq_right_of_eq_false (h := eq_false h3),
              ite_eq_right_of_eq_false (h := eq_false h3),
              ite_eq_right_of_eq_false (h := eq_false h4),
              ite_eq_right_of_eq_false (h := eq_false h4),
              ite_eq_left_of_eq_true (h := eq_true h5)]
            ring
          · rw [ite_eq_right_of_eq_false (h := eq_false h1),
              ite_eq_right_of_eq_false (h := eq_false h1),
              ite_eq_right_of_eq_false (h := eq_false h2),
              ite_eq_right_of_eq_false (h := eq_false h2),
              ite_eq_right_of_eq_false (h := eq_false h3),
              ite_eq_right_of_eq_false (h := eq_false h3),
              ite_eq_right_of_eq_false (h := eq_false h4),
              ite_eq_right_of_eq_false (h := eq_false h4),
              ite_eq_right_of_eq_false (h := eq_false h5)]
            ring

private lemma sum_prod_ite_val {S : ℕ} (a b : ℕ) (ha : a < S) (hb : b < S)
    (g : Fin S → Fin S → ℝ) :
    ∑ u : Fin S, ∑ v : Fin S, (if u.val = a ∧ v.val = b then g u v else 0) =
      g ⟨a, ha⟩ ⟨b, hb⟩ := by
  have houter : ∑ u : Fin S, ∑ v : Fin S, (if u.val = a ∧ v.val = b then g u v else 0) =
      ∑ v : Fin S, (if (⟨a, ha⟩ : Fin S).val = a ∧ v.val = b then g ⟨a, ha⟩ v else 0) :=
    Fintype.sum_eq_single (⟨a, ha⟩ : Fin S) fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ by
      have hne : ¬ (u.val = a ∧ v.val = b) := fun h ↦ hu (Fin.ext h.1)
      simp [hne]
  rw [houter]
  have hinner :
      ∑ v : Fin S, (if (⟨a, ha⟩ : Fin S).val = a ∧ v.val = b then g ⟨a, ha⟩ v else 0) =
      (if (⟨a, ha⟩ : Fin S).val = a ∧ (⟨b, hb⟩ : Fin S).val = b then
        g ⟨a, ha⟩ ⟨b, hb⟩ else 0) :=
    Fintype.sum_eq_single (⟨b, hb⟩ : Fin S) fun v hv ↦ by
      have hv' : v.val ≠ b := fun h ↦ hv (Fin.ext h)
      simp [hv']
  simpa using hinner

private lemma sum_fin_ite_and_val {S : ℕ} (P : Prop) [Decidable P] (k : ℕ) (hk : k < S) (c : ℝ) :
    ∑ v : Fin S, (if P ∧ v.val = k then c else 0) = if P then c else 0 := by
  by_cases hP : P
  · simp_rw [hP, true_and, sum_fin_ite_val_eq]
    simp [hk]
  · simp [hP]

private lemma samaniegoCoupling_lt_fst_marginal {S : ℕ} (p : ℝ) {x y : Fin S}
    (hxy : x.val < y.val) (u : Fin S) :
    ∑ v : Fin S, samaniegoCoupling S p (x, y) (u, v) = samaniegoMatrix S p x u := by
  simp_rw [samaniegoCoupling_lt_sum_add p hxy u, Finset.sum_add_distrib]
  have t1 : ∑ v : Fin S, (if u.val = x.val + 1 ∧ v.val = y.val + 1 then
      ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0) =
      if u.val = x.val + 1 then ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0 := by
    by_cases hy : y.val + 1 < S
    · exact sum_fin_ite_and_val (u.val = x.val + 1) (y.val + 1) hy _
    · have hy0 : S - 1 - y.val = 0 := by omega
      rw [hy0]
      simp only [CharP.cast_eq_zero, zero_div, zero_mul, ite_self]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hne : ¬ (u.val = x.val + 1 ∧ v.val = y.val + 1) := fun h ↦ hy (h.2 ▸ v.isLt)
      simp
  have t2 : ∑ v : Fin S, (if u.val = x.val + 1 ∧ v = y then
      ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0) =
      if u.val = x.val + 1 then ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0 := by
    have heq : ∀ v : Fin S, (v = y ↔ v.val = y.val) := fun _ ↦ Fin.ext_iff
    simp_rw [heq]
    exact sum_fin_ite_and_val (u.val = x.val + 1) y.val y.isLt _
  have t3 : ∑ v : Fin S, (if u = x ∧ v = y then
      (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
        ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0) =
      if u = x then (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
        ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0 := by
    have heq : ∀ v : Fin S, (v = y ↔ v.val = y.val) := fun _ ↦ Fin.ext_iff
    simp_rw [heq]
    exact sum_fin_ite_and_val (u = x) y.val y.isLt _
  have t4 : ∑ v : Fin S, (if u = x ∧ v.val + 1 = y.val then
      ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0) =
      if u = x then ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0 := by
    simp_rw [show ∀ v : Fin S, (v.val + 1 = y.val ↔ v.val = y.val - 1) from fun _ ↦ by omega]
    exact sum_fin_ite_and_val (u = x) (y.val - 1) (by omega) _
  have t5 : ∑ v : Fin S, (if u.val + 1 = x.val ∧ v.val + 1 = y.val then
      (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0) =
      if u.val + 1 = x.val then (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0 := by
    simp_rw [show ∀ v : Fin S, (v.val + 1 = y.val ↔ v.val = y.val - 1) from fun _ ↦ by omega]
    exact sum_fin_ite_and_val (u.val + 1 = x.val) (y.val - 1) (by omega) _
  rw [t1, t2, t3, t4, t5, samaniegoMatrix_apply]
  have hyx1 : ((S - 1 - y.val : ℕ) : ℝ) + ((y.val - x.val : ℕ) : ℝ) =
      ((S - 1 - x.val : ℕ) : ℝ) := by
    exact_mod_cast (by omega : S - 1 - y.val + (y.val - x.val) = S - 1 - x.val)
  by_cases h1 : u.val = x.val + 1
  · have h3 : u ≠ x := Fin.ne_of_val_ne (by omega)
    simp only [h1, h3, ↓reduceIte, add_zero]
    have h2 : ¬ (x.val + 1 + 1 = x.val) := by omega
    simp only [h2, ↓reduceIte, add_zero]
    linear_combination p / ((S - 1 : ℕ) : ℝ) * hyx1
  · by_cases h2 : u.val + 1 = x.val
    · have h3 : u ≠ x := Fin.ne_of_val_ne (by omega)
      simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero]
    · by_cases h3 : u = x
      · subst h3
        have h1' : ¬ (u.val = u.val + 1) := by omega
        have h2' : ¬ (u.val + 1 = u.val) := by omega
        simp only [h1', h2', ↓reduceIte, zero_add, add_zero]
        linear_combination (1 - p) / ((S - 1 : ℕ) : ℝ) * hyx1
      · simp only [h1, h2, h3, ↓reduceIte, add_zero]

private lemma samaniegoCoupling_lt_snd_marginal {S : ℕ} (p : ℝ) {x y : Fin S}
    (hxy : x.val < y.val) (v : Fin S) :
    ∑ u : Fin S, samaniegoCoupling S p (x, y) (u, v) = samaniegoMatrix S p y v := by
  simp_rw [samaniegoCoupling_lt_sum_add p hxy, Finset.sum_add_distrib]
  have t1 : ∑ u : Fin S, (if u.val = x.val + 1 ∧ v.val = y.val + 1 then
      ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0) =
      if v.val = y.val + 1 then ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0 := by
    have heq : ∀ u : Fin S,
        (u.val = x.val + 1 ∧ v.val = y.val + 1 ↔ v.val = y.val + 1 ∧ u.val = x.val + 1) :=
      fun _ ↦ and_comm
    simp_rw [heq]
    exact sum_fin_ite_and_val (v.val = y.val + 1) (x.val + 1) (by omega) _
  have t2 : ∑ u : Fin S, (if u.val = x.val + 1 ∧ v = y then
      ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0) =
      if v = y then ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p else 0 := by
    have heq : ∀ u : Fin S, (u.val = x.val + 1 ∧ v = y ↔ v = y ∧ u.val = x.val + 1) :=
      fun _ ↦ and_comm
    simp_rw [heq]
    exact sum_fin_ite_and_val (v = y) (x.val + 1) (by omega) _
  have t3 : ∑ u : Fin S, (if u = x ∧ v = y then
      (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
        ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0) =
      if v = y then (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
        ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0 := by
    have heq : ∀ u : Fin S, (u = x ∧ v = y ↔ v = y ∧ u.val = x.val) :=
      fun _ ↦ and_comm.trans (and_congr_right fun _ ↦ Fin.ext_iff)
    simp_rw [heq]
    exact sum_fin_ite_and_val (v = y) x.val x.isLt _
  have t4 : ∑ u : Fin S, (if u = x ∧ v.val + 1 = y.val then
      ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0) =
      if v.val + 1 = y.val then
        ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0 := by
    have heq : ∀ u : Fin S, (u = x ∧ v.val + 1 = y.val ↔ v.val + 1 = y.val ∧ u.val = x.val) :=
      fun _ ↦ and_comm.trans (and_congr_right fun _ ↦ Fin.ext_iff)
    simp_rw [heq]
    exact sum_fin_ite_and_val (v.val + 1 = y.val) x.val x.isLt _
  have t5 : ∑ u : Fin S, (if u.val + 1 = x.val ∧ v.val + 1 = y.val then
      (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0) =
      if v.val + 1 = y.val then (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) else 0 := by
    by_cases hx : 0 < x.val
    · have heq : ∀ u : Fin S,
          (u.val + 1 = x.val ∧ v.val + 1 = y.val ↔ v.val + 1 = y.val ∧ u.val = x.val - 1) :=
        fun _ ↦ by omega
      simp_rw [heq]
      exact sum_fin_ite_and_val (v.val + 1 = y.val) (x.val - 1) (by omega) _
    · have hx0 : x.val = 0 := by omega
      rw [hx0]
      simp only [CharP.cast_eq_zero, zero_div, zero_mul, ite_self]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : ¬ (u.val + 1 = 0 ∧ v.val + 1 = y.val) := by omega
      simp
  rw [t1, t2, t3, t4, t5, samaniegoMatrix_apply]
  have hyx2 : ((y.val - x.val : ℕ) : ℝ) + (x.val : ℝ) = (y.val : ℝ) := by
    exact_mod_cast (by omega : y.val - x.val + x.val = y.val)
  by_cases h1 : v.val = y.val + 1
  · have h3 : v ≠ y := Fin.ne_of_val_ne (by omega)
    simp only [h1, h3, ↓reduceIte, add_zero]
    have h2 : ¬ (y.val + 1 + 1 = y.val) := by omega
    simp only [h2, ↓reduceIte, add_zero]
  · by_cases h2 : v.val + 1 = y.val
    · have h3 : v ≠ y := Fin.ne_of_val_ne (by omega)
      simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero]
      linear_combination (1 - p) / ((S - 1 : ℕ) : ℝ) * hyx2
    · by_cases h3 : v = y
      · subst h3
        have h1' : ¬ (v.val = v.val + 1) := by omega
        have h2' : ¬ (v.val + 1 = v.val) := by omega
        simp only [h1', h2', ↓reduceIte, zero_add, add_zero]
        linear_combination p / ((S - 1 : ℕ) : ℝ) * hyx2
      · simp only [h1, h2, h3, ↓reduceIte, add_zero]

/-- For `2 ≤ S` and `p ∈ [0, 1]`, `samaniegoCoupling S p` is a Markovian coupling of
`samaniegoMatrix S p`. -/
theorem samaniegoCoupling_isMarkovCoupling {S : ℕ} {p : ℝ} (hS : 2 ≤ S)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovCoupling (samaniegoMatrix S p) (samaniegoCoupling S p) := by
  have hP := samaniegoMatrix_isStochasticMatrix hS hp0 hp1
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [isMarkovCoupling_iff]
  have hfst : ∀ x y x' : Fin S,
      ∑ y' : Fin S, samaniegoCoupling S p (x, y) (x', y') = samaniegoMatrix S p x x' := by
    intro x y x'
    rcases lt_trichotomy x.val y.val with h | h | h
    · exact samaniegoCoupling_lt_fst_marginal p h x'
    · have hxy : x = y := Fin.ext h
      subst hxy
      have hdiag (y' : Fin S) : samaniegoCoupling S p (x, x) (x', y') =
          if x' = y' then samaniegoMatrix S p x x' else 0 := by
        simp [samaniegoCoupling_apply]
      simp_rw [hdiag]
      rw [Finset.sum_eq_single x' _ (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      · simp
      · intro y' _ hne
        have hne' : x' ≠ y' := hne.symm
        simp [hne']
    · simp_rw [samaniegoCoupling_swap p x y x']
      exact samaniegoCoupling_lt_snd_marginal p h x'
  have hsnd : ∀ x y y' : Fin S,
      ∑ x' : Fin S, samaniegoCoupling S p (x, y) (x', y') = samaniegoMatrix S p y y' := by
    intro x y y'
    simp_rw [samaniegoCoupling_swap p x y _ y']
    exact hfst y x y'
  refine ⟨?_, hfst, hsnd⟩
  rw [isStochasticMatrix_iff]
  refine ⟨fun ⟨x, y⟩ ⟨u, v⟩ ↦ ?_, fun ⟨x, y⟩ ↦ ?_⟩
  · simp only [samaniegoCoupling_apply]
    split_ifs
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · exact le_rfl
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · exact le_rfl
    · exact hP.nonneg x u
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [hfst x y, hP.row_sum x]

/-- `samaniegoCoupling S p` is a coalescent coupling. -/
theorem samaniegoCoupling_isCoalescentCoupling (S : ℕ) (p : ℝ) :
    IsCoalescentCoupling (samaniegoCoupling S p) := by
  rw [isCoalescentCoupling_iff]
  intro x u v huv
  simp [samaniegoCoupling_apply, huv]

private def gapPotential (S : ℕ) (z : Fin S × Fin S) : ℝ :=
  ((S - 1 : ℕ) : ℝ) * (harmonic (Int.natAbs ((z.2.val : ℤ) - (z.1.val : ℤ))) : ℝ)

private lemma gapPotential_nonneg (S : ℕ) (z : Fin S × Fin S) : 0 ≤ gapPotential S z := by
  have hhar : (0 : ℝ) ≤ (harmonic (Int.natAbs ((z.2.val : ℤ) - (z.1.val : ℤ))) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  exact mul_nonneg (Nat.cast_nonneg _) hhar

private lemma gapPotential_swap (S : ℕ) (x y : Fin S) :
    gapPotential S (x, y) = gapPotential S (y, x) := by
  simp only [gapPotential]
  congr 2
  rw [← Int.natAbs_neg, neg_sub]

private lemma gapPotential_diff {S : ℕ} {d : ℕ} (hd : 1 ≤ d) :
    ((S - 1 : ℕ) : ℝ) * ((harmonic d : ℝ) - (harmonic (d - 1) : ℝ)) =
      ((S - 1 : ℕ) : ℝ) / (d : ℝ) := by
  conv_lhs => rw [show d = (d - 1) + 1 by omega, harmonic_succ]
  push_cast
  have hsub : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
  rw [hsub]
  ring

private lemma samaniegoCoupling_gapPotential_drift {S : ℕ} (hS : 2 ≤ S) (p : ℝ)
    (z : Fin S × Fin S) :
    ∑ w : Fin S × Fin S, samaniegoCoupling S p z w * gapPotential S w =
      gapPotential S z - (if z.1 = z.2 then 0 else 1) := by
  have hdrift_lt : ∀ x y : Fin S, x.val < y.val →
      ∑ w : Fin S × Fin S, samaniegoCoupling S p (x, y) w * gapPotential S w =
        gapPotential S (x, y) - 1 := by
    intro x y hxy
    rw [Fintype.sum_prod_type]
    simp_rw [samaniegoCoupling_lt_sum_add p hxy, add_mul, Finset.sum_add_distrib]
    have gap_d (a b : Fin S) (hab : a.val ≤ b.val) :
        gapPotential S (a, b) = ((S - 1 : ℕ) : ℝ) * (harmonic (b.val - a.val) : ℝ) := by
      simp only [gapPotential]
      congr 2
      have hcast : (b.val : ℤ) - (a.val : ℤ) = ((b.val - a.val : ℕ) : ℤ) := by omega
      rw [hcast, Int.natAbs_natCast]
    have hite_mul (P : Prop) [Decidable P] (c : ℝ) (u v : Fin S) :
        (if P then c else 0) * gapPotential S (u, v) =
          if P then c * gapPotential S (u, v) else 0 := by
      split_ifs <;> simp
    simp_rw [hite_mul]
    have s1 : ∑ u : Fin S, ∑ v : Fin S,
        (if u.val = x.val + 1 ∧ v.val = y.val + 1 then
          ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p * gapPotential S (u, v) else 0) =
        ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p * gapPotential S (x, y) := by
      by_cases hy : y.val + 1 < S
      · rw [sum_prod_ite_val (x.val + 1) (y.val + 1) (by omega) hy
          (fun u v ↦ ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p * gapPotential S (u, v)),
          gap_d ⟨x.val + 1, by omega⟩ ⟨y.val + 1, hy⟩ (by dsimp; omega), gap_d x y hxy.le]
        congr 3; simp [show y.val + 1 - (x.val + 1) = y.val - x.val by omega]
      · have hy0 : S - 1 - y.val = 0 := by omega
        rw [hy0]
        simp only [CharP.cast_eq_zero, zero_div, zero_mul, ite_self, Finset.sum_const_zero]
    have s2 : ∑ u : Fin S, ∑ v : Fin S,
        (if u.val = x.val + 1 ∧ v = y then
          ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p * gapPotential S (u, v) else 0) =
        ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p *
          (((S - 1 : ℕ) : ℝ) * (harmonic (y.val - x.val - 1) : ℝ)) := by
      have heq : ∀ (u v : Fin S), (u.val = x.val + 1 ∧ v = y ↔ u.val = x.val + 1 ∧ v.val = y.val) :=
        fun _ _ ↦ and_congr_right fun _ ↦ Fin.ext_iff
      simp_rw [heq]
      rw [sum_prod_ite_val (x.val + 1) y.val (by omega) y.isLt
        (fun u v ↦ ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p * gapPotential S (u, v)),
        gap_d ⟨x.val + 1, by omega⟩ y (by dsimp; omega)]
      simp [show y.val - (x.val + 1) = y.val - x.val - 1 by omega]
    have s3 : ∑ u : Fin S, ∑ v : Fin S,
        (if u = x ∧ v = y then
          ((x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
            ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)) *
            gapPotential S (u, v) else 0) =
        ((x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
          ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)) * gapPotential S (x, y) := by
      have heq : ∀ (u v : Fin S), (u = x ∧ v = y ↔ u.val = x.val ∧ v.val = y.val) :=
        fun _ _ ↦ and_congr Fin.ext_iff Fin.ext_iff
      simp_rw [heq]
      exact sum_prod_ite_val x.val y.val x.isLt y.isLt _
    have s4 : ∑ u : Fin S, ∑ v : Fin S,
        (if u = x ∧ v.val + 1 = y.val then
          ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) *
            gapPotential S (u, v) else 0) =
        ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) *
          (((S - 1 : ℕ) : ℝ) * (harmonic (y.val - x.val - 1) : ℝ)) := by
      have heq : ∀ (u v : Fin S),
          (u = x ∧ v.val + 1 = y.val ↔ u.val = x.val ∧ v.val = y.val - 1) :=
        fun _ _ ↦ and_congr Fin.ext_iff (by omega)
      simp_rw [heq]
      rw [sum_prod_ite_val x.val (y.val - 1) x.isLt (by omega)
        (fun u v ↦ ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) *
          gapPotential S (u, v)),
        gap_d x ⟨y.val - 1, by omega⟩ (by dsimp; omega)]
      have hsub : y.val - 1 - x.val = y.val - x.val - 1 := by omega
      rw [hsub]
    have s5 : ∑ u : Fin S, ∑ v : Fin S,
        (if u.val + 1 = x.val ∧ v.val + 1 = y.val then
          (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) * gapPotential S (u, v) else 0) =
        (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) * gapPotential S (x, y) := by
      by_cases hx : 0 < x.val
      · have heq : ∀ (u v : Fin S),
            (u.val + 1 = x.val ∧ v.val + 1 = y.val ↔
              u.val = x.val - 1 ∧ v.val = y.val - 1) := fun _ _ ↦ by omega
        simp_rw [heq]
        rw [sum_prod_ite_val (x.val - 1) (y.val - 1) (by omega) (by omega)
          (fun u v ↦ (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) * gapPotential S (u, v)),
          gap_d ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ (by dsimp; omega), gap_d x y hxy.le]
        congr 3; simp [show y.val - 1 - (x.val - 1) = y.val - x.val by omega]
      · have hx0 : x.val = 0 := by omega
        rw [hx0]
        simp only [CharP.cast_eq_zero, zero_div, zero_mul, ite_self, Finset.sum_const_zero]
    rw [s1, s2, s3, s4, s5, gap_d x y hxy.le]
    have hm0 : ((S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd0 : ((y.val - x.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_coeff :
        ((S - 1 - y.val : ℕ) : ℝ) + ((y.val - x.val : ℕ) : ℝ) + (x.val : ℝ) =
          ((S - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : S - 1 - y.val + (y.val - x.val) + x.val = S - 1)
    have hdiff := gapPotential_diff (S := S) (d := y.val - x.val) (by omega)
    have hcomb :
        ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p *
            (((S - 1 : ℕ) : ℝ) * (harmonic (y.val - x.val) : ℝ)) +
          ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p *
            (((S - 1 : ℕ) : ℝ) * (harmonic (y.val - x.val - 1) : ℝ)) +
          ((x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
            ((S - 1 - y.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)) *
            (((S - 1 : ℕ) : ℝ) * (harmonic (y.val - x.val) : ℝ)) +
          ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) *
            (((S - 1 : ℕ) : ℝ) * (harmonic (y.val - x.val - 1) : ℝ)) +
          (x.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) *
            (((S - 1 : ℕ) : ℝ) * (harmonic (y.val - x.val) : ℝ)) =
          (((S - 1 - y.val : ℕ) : ℝ) + ((y.val - x.val : ℕ) : ℝ) + (x.val : ℝ)) /
              ((S - 1 : ℕ) : ℝ) *
              (((S - 1 : ℕ) : ℝ) * (harmonic (y.val - x.val) : ℝ)) -
            ((y.val - x.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) *
              (((S - 1 : ℕ) : ℝ) *
                ((harmonic (y.val - x.val) : ℝ) - (harmonic (y.val - x.val - 1) : ℝ))) := by
      ring
    rw [hcomb, hsum_coeff, div_self hm0, one_mul, hdiff]
    field_simp [hm0, hd0]
  obtain ⟨x, y⟩ := z
  rcases lt_trichotomy x.val y.val with h | h | h
  · have hne : x ≠ y := Fin.ne_of_val_ne h.ne
    simp only [hne, ↓reduceIte]
    exact hdrift_lt x y h
  · have hxy : x = y := Fin.ext h
    subst hxy
    simp only [↓reduceIte, sub_zero]
    have h0 : ∑ w : Fin S × Fin S, samaniegoCoupling S p (x, x) w * gapPotential S w = 0 :=
      Finset.sum_eq_zero fun ⟨u, v⟩ _ ↦ by
        by_cases huv : u = v
        · subst huv; simp [gapPotential]
        · have hco := (isCoalescentCoupling_iff (samaniegoCoupling S p)).mp
            (samaniegoCoupling_isCoalescentCoupling S p) x u v huv
          rw [hco, zero_mul]
    rw [h0]
    simp [gapPotential]
  · have hne : x ≠ y := Fin.ne_of_val_ne h.ne'
    simp only [hne, ↓reduceIte]
    rw [gapPotential_swap S x y]
    have hswap :
        ∑ w : Fin S × Fin S, samaniegoCoupling S p (x, y) w * gapPotential S w =
          ∑ w : Fin S × Fin S, samaniegoCoupling S p (y, x) w * gapPotential S w := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        rw [samaniegoCoupling_swap p x y u v, gapPotential_swap S u v]
    rw [hswap]
    exact hdrift_lt y x h

private lemma summable_and_expectedCoalescence_samaniegoCoupling_le {S : ℕ} {p : ℝ}
    (hS : 2 ≤ S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Fin S) :
    Summable (nonCoalesceProb (samaniegoCoupling S p) x y) ∧
      expectedCoalescence (samaniegoCoupling S p) x y ≤
        ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ) := by
  let Q := samaniegoCoupling S p
  have hQs := ((isMarkovCoupling_iff _ _).mp
    (samaniegoCoupling_isMarkovCoupling hS hp0 hp1)).1
  let c : Fin S × Fin S → ℝ := fun z ↦ if z.1 = z.2 then 0 else 1
  have hc_eq (t : ℕ) (z : Fin S × Fin S) :
      (Q ^ t *ᵥ c) z = nonCoalesceProb Q z.1 z.2 t := by
    rw [nonCoalesceProb_def]
    exact Finset.sum_congr rfl fun w _ ↦ by by_cases hw : w.1 = w.2 <;> simp [c, hw]
  have hmulVec_step (t : ℕ) (z : Fin S × Fin S) :
      (Q ^ (t + 1) *ᵥ gapPotential S) z =
        (Q ^ t *ᵥ gapPotential S) z - (Q ^ t *ᵥ c) z := by
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    simp_rw [Matrix.mulVec, dotProduct]
    have hsub : ∀ w : Fin S × Fin S,
        ∑ v : Fin S × Fin S, Q w v * gapPotential S v = gapPotential S w - c w :=
      fun w ↦ samaniegoCoupling_gapPotential_drift hS p w
    calc ∑ w : Fin S × Fin S, (Q ^ t) z w * ∑ v : Fin S × Fin S, Q w v * gapPotential S v
        = ∑ w : Fin S × Fin S, (Q ^ t) z w * (gapPotential S w - c w) :=
            Finset.sum_congr rfl fun w _ ↦ by rw [hsub w]
      _ = _ := by simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hrange (t : ℕ) :
      ∑ s ∈ Finset.range t, nonCoalesceProb Q x y s =
        gapPotential S (x, y) - (Q ^ t *ᵥ gapPotential S) (x, y) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, ← hc_eq t (x, y), hmulVec_step t (x, y)]
      ring
  have hpot_nonneg (t : ℕ) : 0 ≤ (Q ^ t *ᵥ gapPotential S) (x, y) :=
    Finset.sum_nonneg fun w _ ↦
      mul_nonneg ((hQs.pow t).nonneg (x, y) w) (gapPotential_nonneg S w)
  have hgap_le : gapPotential S (x, y) ≤ ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hd : Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ S - 1 := by omega
    rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hd)
      fun _ _ _ ↦ by positivity
  have hbd (t : ℕ) :
      ∑ s ∈ Finset.range t, nonCoalesceProb Q x y s ≤
        ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ) :=
    (hrange t).symm ▸ (sub_le_self _ (hpot_nonneg t)).trans hgap_le
  have hSumm : Summable (nonCoalesceProb Q x y) :=
    summable_of_sum_range_le (fun t ↦ nonCoalesceProb_nonneg hQs x y t) hbd
  refine ⟨hSumm, ?_⟩
  rw [expectedCoalescence_def]
  exact hSumm.tsum_le_of_sum_range_le hbd

/-- Expected coalescence time bound for `samaniegoCoupling S p`. -/
theorem expectedCoalescence_samaniegoCoupling_le {S : ℕ} {p : ℝ} (hS : 2 ≤ S)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Fin S) :
    expectedCoalescence (samaniegoCoupling S p) x y ≤
      ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ) :=
  (summable_and_expectedCoalescence_samaniegoCoupling_le hS hp0 hp1 x y).2

/-- Public Samaniego harmonic gap potential `(S - 1) * H_{|y - x|}` on `Fin S × Fin S`. -/
def samaniegoGapPotential (S : ℕ) (z : Fin S × Fin S) : ℝ :=
  gapPotential S z

lemma samaniegoGapPotential_def (S : ℕ) (z : Fin S × Fin S) :
    samaniegoGapPotential S z =
      ((S - 1 : ℕ) : ℝ) * (harmonic (Int.natAbs ((z.2.val : ℤ) - (z.1.val : ℤ))) : ℝ) := by
  rfl

lemma samaniegoGapPotential_nonneg (S : ℕ) (z : Fin S × Fin S) :
    0 ≤ samaniegoGapPotential S z :=
  gapPotential_nonneg S z

@[simp]
lemma samaniegoGapPotential_self (S : ℕ) (x : Fin S) :
    samaniegoGapPotential S (x, x) = 0 := by
  simp [samaniegoGapPotential, gapPotential]

lemma samaniegoGapPotential_le (S : ℕ) (z : Fin S × Fin S) :
    samaniegoGapPotential S z ≤ ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ) := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hd : Int.natAbs ((z.2.val : ℤ) - (z.1.val : ℤ)) ≤ S - 1 := by
    have hx := z.1.isLt
    have hy := z.2.isLt
    omega
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hd)
    fun _ _ _ ↦ by positivity

theorem samaniegoCoupling_samaniegoGapPotential_drift {S : ℕ} (hS : 2 ≤ S) (p : ℝ)
    (z : Fin S × Fin S) :
    ∑ w : Fin S × Fin S, samaniegoCoupling S p z w * samaniegoGapPotential S w =
      samaniegoGapPotential S z - (if z.1 = z.2 then 0 else 1) :=
  samaniegoCoupling_gapPotential_drift hS p z

private lemma mul_harmonic_pred_le_mul_logb_two {S : ℕ} (hS : 2 ≤ S) :
    ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ) ≤ (S : ℝ) * Real.logb 2 S := by
  have hlogb_ge_of_pow {a b : ℕ} (hb : 1 ≤ b) (hab : 2 ^ a ≤ S ^ b) :
      (a : ℝ) / (b : ℝ) ≤ Real.logb 2 S := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Real.logb, le_div_iff₀ hlog2, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hb)]
    have hpow : (2 : ℝ) ^ a ≤ (S : ℝ) ^ b := by exact_mod_cast hab
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow, mul_comm (b : ℝ)] at h1
  by_cases hS10 : 10 ≤ S
  · have hhar : (harmonic (S - 1) : ℝ) ≤ 1 + Real.log (S - 1) := by
      have h := harmonic_le_one_add_log (S - 1)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
    have hlogS : 2.302 < Real.log S := by
      have h10 : Real.log 10 ≤ Real.log S :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hS10)
      linarith [Real.log_two_gt_d9, Real.log_five_gt_d9, Real.log_ten_eq]
    have hm1_pos : (0 : ℝ) < (S : ℝ) - 1 := by
      have h9 : (9 : ℝ) ≤ (S : ℝ) - 1 := by
        have : (10 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS10
        linarith
      linarith
    have hlog_mono : Real.log (S - 1) ≤ Real.log S :=
      Real.log_le_log hm1_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt := Real.log_two_lt_d9
    have hlog_div : 1 + Real.log (S - 1) ≤ Real.logb 2 S := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      nlinarith
    have hS1 : ((S - 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.sub_le S 1
    have hpos : 0 ≤ 1 + Real.log (S - 1) := by
      have hm1_one : (1 : ℝ) ≤ (S : ℝ) - 1 := by
        have : (10 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS10
        linarith
      linarith [Real.log_nonneg hm1_one]
    calc ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ)
        ≤ ((S - 1 : ℕ) : ℝ) * (1 + Real.log (S - 1)) :=
          mul_le_mul_of_nonneg_left hhar (Nat.cast_nonneg _)
      _ ≤ (S : ℝ) * Real.logb 2 S := mul_le_mul hS1 hlog_div hpos (Nat.cast_nonneg _)
  · interval_cases S
    · have := hlogb_ge_of_pow (a := 1) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢
    · have := hlogb_ge_of_pow (a := 1) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 2) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 2) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 2) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 5) (b := 2) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 3) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 3) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith

/-- Harmonic-logarithm bound `(S - 1) * H_{S - 1} ≤ S * log₂ S` for `2 ≤ S`. -/
theorem samaniegoMulHarmonic_le_mul_logb_two {S : ℕ} (hS : 2 ≤ S) :
    ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ) ≤ (S : ℝ) * Real.logb 2 S :=
  mul_harmonic_pred_le_mul_logb_two hS

/-- Uniform upper bound on the mixing time of `samaniegoMatrix S p` (`lem:mix`):
for all `2 ≤ S` and `p ∈ [0, 1]`, `t_mix(p) ≤ 4 * S * log₂ S`. -/
theorem samaniego_mixingTime_le {S : ℕ} {p : ℝ} (hS : 2 ≤ S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((samaniegoMatrix S p).mixingTime (samaniegoStationary S p) (1 / 4 : ℝ) : ℝ) ≤
      4 * (S : ℝ) * Real.logb 2 S := by
  have hQ := samaniegoCoupling_isMarkovCoupling hS hp0 hp1
  have hQc := samaniegoCoupling_isCoalescentCoupling S p
  have hπ := samaniegoStationary_isStationaryMeasure hS hp0 hp1
  have hπp := samaniegoStationary_isProbDist (by omega : 1 ≤ S) hp0 hp1
  have hB : ∀ x y : Fin S,
      Summable (nonCoalesceProb (samaniegoCoupling S p) x y) ∧
        expectedCoalescence (samaniegoCoupling S p) x y ≤
          ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ) :=
    fun x y ↦ summable_and_expectedCoalescence_samaniegoCoupling_le hS hp0 hp1 x y
  have hmix := mixingTime_quarter_le_four_mul_of_coalescent hQ hQc hπ hπp
    (fun x y ↦ (hB x y).1) (fun x y ↦ (hB x y).2)
  exact hmix.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_harmonic_pred_le_mul_logb_two hS) (by norm_num))

private def couponHitCount (m t : ℕ) (A : Finset (Fin m)) : ℕ :=
  (Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ a ∈ A, ∃ j : Fin t, f j = a)).card

private def couponHitProb (m t : ℕ) (A : Finset (Fin m)) : ℝ :=
  (couponHitCount m t A : ℝ) / (m : ℝ) ^ t

private lemma samaniego_one_pow_eq_imageCard {S : ℕ} (hS : 2 ≤ S) (t : ℕ) (k : Fin S) :
    ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k =
      ((Finset.univ.filter (fun f : Fin t → Fin (S - 1) ↦
        (Finset.univ.image f).card = k.val)).card : ℝ) / ((S - 1 : ℕ) : ℝ) ^ t := by
  set m := S - 1
  induction t generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, div_one, Matrix.one_apply]
    by_cases hk : (⟨0, by omega⟩ : Fin S) = k
    · subst hk
      have hcard : (Finset.univ.filter (fun f : Fin 0 → Fin m ↦
          (Finset.univ.image f).card = 0)).card = 1 := by
        rw [Finset.filter_true_of_mem (fun f _ ↦ by simp), Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin]
        simp
      simp only [↓reduceIte, hcard, Nat.cast_one]
    · have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h.symm)
      have hcard : (Finset.univ.filter (fun f : Fin 0 → Fin m ↦
          (Finset.univ.image f).card = k.val)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _; simp [hk0.symm]
      simp only [hk, ↓reduceIte, hcard, Nat.cast_zero]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    let e : (Fin (t + 1) → Fin m) ≃ (Fin t → Fin m) × Fin m :=
      { toFun := fun g ↦ (fun j ↦ g (Fin.castSucc j), g (Fin.last t))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun g ↦ funext fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc]
        right_inv := fun ⟨f, c⟩ ↦
          Prod.ext (funext fun j ↦ by simp [Fin.snoc]) (by simp [Fin.snoc]) }
    have himg (p : (Fin t → Fin m) × Fin m) :
        Finset.univ.image (e.symm p) = insert p.2 (Finset.univ.image p.1) := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, e]
      constructor
      · rintro ⟨j, rfl⟩
        refine Fin.lastCases (Or.inl ?_) (fun i ↦ Or.inr ⟨i, ?_⟩) j <;> simp [Fin.snoc]
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨Fin.last t, by simp [Fin.snoc]⟩
        · exact ⟨Fin.castSucc i, by simp [Fin.snoc]⟩
    have hcount : (Finset.univ.filter (fun g : Fin (t + 1) → Fin m ↦
        (Finset.univ.image g).card = k.val)).card =
        ∑ i : Fin S,
          (Finset.univ.filter (fun f : Fin t → Fin m ↦ (Finset.univ.image f).card = i.val)).card *
            (if k.val = i.val + 1 then m - i.val else if k = i then i.val else 0) := by
      have he_card : (Finset.univ.filter (fun g : Fin (t + 1) → Fin m ↦
          (Finset.univ.image g).card = k.val)).card =
          (Finset.univ.filter (fun p : (Fin t → Fin m) × Fin m ↦
            (insert p.2 (Finset.univ.image p.1)).card = k.val)).card := by
        refine Finset.card_bij (fun g _ ↦ e g) (fun g hg ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
          (fun p hp ↦ ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
        · rw [Finset.mem_filter] at hg ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← himg (e g), e.symm_apply_apply]
          exact hg.2
        · rw [Finset.mem_filter] at hp ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [himg p]
          exact hp.2
      rw [he_card, Finset.card_filter, Fintype.sum_prod_type]
      let φ : (Fin t → Fin m) → Fin S := fun f ↦
        ⟨(Finset.univ.image f).card,
          (Finset.card_le_univ _).trans_lt (by rw [Fintype.card_fin]; omega)⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : ∀ f ∈ Finset.univ.filter (fun f ↦ φ f = i),
          (∑ c : Fin m, if (insert c (Finset.univ.image f)).card = k.val then 1 else 0) =
            if k.val = i.val + 1 then m - i.val else if k = i then i.val else 0 := by
        intro f hf
        have himg_card : (Finset.univ.image f).card = i.val := by
          simpa [φ] using congrArg Fin.val (Finset.mem_filter.mp hf).2
        have hin (c : Fin m) : (insert c (Finset.univ.image f)).card =
            if c ∈ Finset.univ.image f then i.val else i.val + 1 := by
          by_cases hc : c ∈ Finset.univ.image f
          · simp [hc, Finset.insert_eq_of_mem hc, himg_card]
          · simp [hc, Finset.card_insert_of_notMem hc, himg_card]
        have hcomp : (Finset.univ \ Finset.univ.image f).card = m - i.val := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, himg_card]
        have hin_ind (c : Fin m) :
            (if (insert c (Finset.univ.image f)).card = k.val then 1 else 0) =
              (if c ∈ Finset.univ.image f then 1 else 0) * (if k = i then 1 else 0) +
                (if c ∉ Finset.univ.image f then 1 else 0) *
                  (if k.val = i.val + 1 then 1 else 0) := by
          rw [hin c]
          by_cases hc : c ∈ Finset.univ.image f
          · simp only [hc, not_true_eq_false, ↓reduceIte, one_mul, zero_mul, add_zero]
            by_cases hki : k = i
            · subst hki; simp
            · have hki' : i.val ≠ k.val := fun h ↦ hki (Fin.ext h.symm)
              simp [hki, hki']
          · simp only [hc, not_false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add]
            by_cases hki : i.val + 1 = k.val
            · rw [hki]
            · have hki' : k.val ≠ i.val + 1 := Ne.symm hki
              simp only [hki, hki', ↓reduceIte]
        refine (Finset.sum_congr rfl fun c _ ↦ hin_ind c).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have hsum1 : (∑ c : Fin m, if c ∈ Finset.univ.image f then 1 else 0) = i.val := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have : Finset.univ.filter (fun c : Fin m ↦ c ∈ Finset.univ.image f) =
              Finset.univ.image f := by ext c; simp
          rw [this, himg_card]
        have hsum2 : (∑ c : Fin m, if c ∉ Finset.univ.image f then 1 else 0) = m - i.val := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have : Finset.univ.filter (fun c : Fin m ↦ c ∉ Finset.univ.image f) =
              Finset.univ \ Finset.univ.image f := by ext c; simp
          rw [this, hcomp]
        rw [hsum1, hsum2]
        by_cases h1 : k.val = i.val + 1
        · have hne : k ≠ i := fun h ↦ by subst h; omega
          simp only [h1, hne, ↓reduceIte, mul_one, mul_zero, zero_add]
        · by_cases h2 : k = i
          · subst h2
            have h1' : ¬ k.val = k.val + 1 := by omega
            simp only [h1', ↓reduceIte, mul_one, mul_zero, add_zero]
          · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      congr 1
    have hmat (i : Fin S) : samaniegoMatrix S 1 i k =
        ((if k.val = i.val + 1 then m - i.val else if k = i then i.val else 0 : ℕ) : ℝ) /
          (m : ℝ) := by
      rw [samaniegoMatrix_apply]
      by_cases h1 : k.val = i.val + 1
      · simp only [h1, ↓reduceIte, mul_one, m]
      · by_cases h2 : i.val = k.val + 1
        · have h3 : k ≠ i := fun h ↦ by subst h; omega
          have h1' : ¬ k.val = k.val + 1 + 1 := by omega
          simp only [h1', h2, h3, ↓reduceIte, sub_self, mul_zero, CharP.cast_eq_zero, zero_div]
        · by_cases h3 : k = i
          · subst h3
            have h1' : ¬ k.val = k.val + 1 := by omega
            have h2' : ¬ k.val + 1 = k.val := by omega
            simp only [h1', h2', ↓reduceIte, mul_one, sub_self, mul_zero, add_zero, m]
          · have h2' : ¬ k.val + 1 = i.val := by omega
            simp only [h1, h2', h3, ↓reduceIte, CharP.cast_eq_zero, zero_div]
    simp_rw [hmat, div_mul_div_comm]
    rw [← Finset.sum_div, pow_succ, hcount]
    push_cast
    refine congrArg (· / ((m : ℝ) ^ t * (m : ℝ))) ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma samaniego_one_pow_last_eq_couponHitProb {S : ℕ} (hS : 2 ≤ S) (t : ℕ) :
    ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ ⟨S - 1, by omega⟩ =
      couponHitProb (S - 1) t Finset.univ := by
  rw [samaniego_one_pow_eq_imageCard hS t ⟨S - 1, by omega⟩, couponHitProb, couponHitCount]
  congr 2
  refine congrArg Finset.card (Finset.ext fun f ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hcard a _
    have huniv : Finset.univ.image f = Finset.univ :=
      Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin (S - 1)).symm)
    have ha : a ∈ Finset.univ.image f := huniv ▸ Finset.mem_univ a
    simpa [Finset.mem_image] using ha
  · intro hcov
    have huniv : Finset.univ.image f = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a ↦ by
      obtain ⟨j, hj⟩ := hcov a trivial
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]

private lemma couponHitCount_empty (m t : ℕ) : couponHitCount m t ∅ = m ^ t := by
  simp [couponHitCount, Finset.card_univ, Fintype.card_fin]

private lemma couponHitCount_singleton {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (x : Fin m) :
    couponHitCount m t {x} = m ^ t - (m - 1) ^ t := by
  have _ := hm
  have hcomp : couponHitCount m t {x} +
      (Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ j : Fin t, f j ≠ x)).card = m ^ t := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ a ∈ ({x} : Finset (Fin m)), ∃ j, f j = a))
        (Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ j : Fin t, f j ≠ x)) :=
      Finset.disjoint_left.mpr fun f h1 h2 ↦ by
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp h1).2 x (Finset.mem_singleton_self x)
        exact (Finset.mem_filter.mp h2).2 j hj
    have hunion :
        Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ a ∈ ({x} : Finset (Fin m)), ∃ j, f j = a) ∪
          Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ j : Fin t, f j ≠ x) = Finset.univ := by
      ext f
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, forall_eq]
      tauto
    rw [couponHitCount, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have havoid :
      (Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ j : Fin t, f j ≠ x)).card = (m - 1) ^ t := by
    have hbij :
        (Finset.univ.filter (fun f : Fin t → Fin m ↦ ∀ j : Fin t, f j ≠ x)).card =
          Fintype.card (Fin t → {y : Fin m // y ≠ x}) := by
      refine Finset.card_bij (fun f hf j ↦ ⟨f j, (Finset.mem_filter.mp hf).2 j⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ funext fun j ↦ congrArg Subtype.val (congrFun h j))
        (fun g _ ↦ ⟨fun j ↦ (g j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (g j).2⟩,
          rfl⟩)
    have hsub : Fintype.card {y : Fin m // y ≠ x} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [hbij, Fintype.card_fun, Fintype.card_fin, hsub]
  omega

private lemma couponHitCount_insert_mul_le {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (A : Finset (Fin m))
    (x : Fin m) (hxA : x ∉ A) :
    couponHitCount m t (insert x A) * m ^ t ≤ couponHitCount m t {x} * couponHitCount m t A := by
  classical
  let Sub := {y : Fin m // y ≠ x}
  let avoidCount (r : ℕ) : ℕ :=
    (Finset.univ.filter (fun g : Fin r → Sub ↦ ∀ a ∈ A, ∃ j : Fin r, (g j).1 = a)).card
  have hsub_card : Fintype.card Sub = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  have havoid_step (r : ℕ) : avoidCount r * (m - 1) ≤ avoidCount (r + 1) := by
    rw [← hsub_card, ← Finset.card_univ (α := Sub), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p ↦ Fin.snoc p.1 p.2)
      (fun ⟨g, y⟩ hp ↦ ?_) (fun ⟨g₁, y₁⟩ _ ⟨g₂, y₂⟩ _ h ↦ ?_)
    · have hp1 := (Finset.mem_product.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩
      obtain ⟨j, hj⟩ := hp2 a ha
      exact ⟨Fin.castSucc j, by simpa [Fin.snoc] using hj⟩
    · refine Prod.ext (funext fun j ↦ ?_) ?_
      · have h' := congrFun h (Fin.castSucc j)
        simpa [Fin.snoc] using h'
      · have h' := congrFun h (Fin.last r)
        simpa [Fin.snoc] using h'
  have havoid_le (s : ℕ) (hs : s ≤ t) :
      avoidCount (t - s) * (m - 1) ^ t ≤ avoidCount t * (m - 1) ^ (t - s) := by
    have hpow_le : ∀ k r : ℕ, avoidCount r * (m - 1) ^ k ≤ avoidCount (r + k) := by
      intro k
      induction k with
      | zero => intro r; simp
      | succ k ih =>
        intro r
        calc avoidCount r * (m - 1) ^ (k + 1) = (avoidCount r * (m - 1) ^ k) * (m - 1) := by
                rw [pow_succ, Nat.mul_assoc]
          _ ≤ avoidCount (r + k) * (m - 1) := Nat.mul_le_mul_right _ (ih r)
          _ ≤ avoidCount (r + k + 1) := havoid_step (r + k)
          _ = avoidCount (r + (k + 1)) := by rw [Nat.add_assoc]
    have h1 := hpow_le s (t - s)
    rw [Nat.sub_add_cancel hs] at h1
    calc avoidCount (t - s) * (m - 1) ^ t
        = avoidCount (t - s) * (m - 1) ^ s * (m - 1) ^ (t - s) := by
            rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hs]
      _ ≤ avoidCount t * (m - 1) ^ (t - s) := Nat.mul_le_mul_right _ h1
  let fiber (f : Fin t → Fin m) : Finset (Fin t) := Finset.univ.filter (fun j ↦ f j = x)
  have hfiber_card (J : Finset (Fin t)) :
      (Finset.univ.filter (fun f : Fin t → Fin m ↦
        fiber f = J ∧ ∀ a ∈ A, ∃ j : Fin t, f j = a)).card = avoidCount (t - J.card) := by
    have hcomp_card : Fintype.card {j : Fin t // j ∉ J} = t - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    let eJ := Fintype.equivFinOfCardEq hcomp_card
    refine Finset.card_bij
      (fun f hf i ↦ ⟨f (eJ.symm i).1, fun hfx ↦ by
        have hmem : (eJ.symm i).1 ∈ J := by
          have hfib : fiber f = J := (Finset.mem_filter.mp hf).2.1
          have hmem' : (eJ.symm i).1 ∈ fiber f :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
          exact hfib ▸ hmem'
        exact (eJ.symm i).2 hmem⟩)
      (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ h ↦ ?_) (fun g hg ↦ ?_)
    · rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩
      obtain ⟨j, hj⟩ := hf.2.2 a ha
      have hjn : j ∉ J := fun hjJ ↦ by
        have hmem : j ∈ fiber f := hf.2.1.symm ▸ hjJ
        have hfx : f j = x := (Finset.mem_filter.mp hmem).2
        have hxa : x = a := hfx.symm.trans hj
        exact hxA (hxa ▸ ha)
      exact ⟨eJ ⟨j, hjn⟩, by simpa using hj⟩
    · funext j
      by_cases hj : j ∈ J
      · have h1 : f₁ j = x := by
          have hfib1 : fiber f₁ = J := (Finset.mem_filter.mp hf₁).2.1
          have hmem : j ∈ fiber f₁ := by rw [hfib1]; exact hj
          exact (Finset.mem_filter.mp hmem).2
        have h2 : f₂ j = x := by
          have hfib2 : fiber f₂ = J := (Finset.mem_filter.mp hf₂).2.1
          have hmem : j ∈ fiber f₂ := by rw [hfib2]; exact hj
          exact (Finset.mem_filter.mp hmem).2
        exact h1.trans h2.symm
      · have h' := congrArg Subtype.val (congrFun h (eJ ⟨j, hj⟩))
        simpa using h'
    · let f : Fin t → Fin m := fun j ↦ if hj : j ∈ J then x else (g (eJ ⟨j, hj⟩)).1
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, funext fun i ↦ Subtype.ext ?_⟩
      · ext j
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, f]
        split_ifs with hj
        · exact iff_of_true rfl hj
        · exact iff_of_false (g (eJ ⟨j, hj⟩)).2 hj
      · intro a ha
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hg).2 a ha
        refine ⟨(eJ.symm i).1, ?_⟩
        have hnot : (eJ.symm i).1 ∉ J := (eJ.symm i).2
        simp [f, hnot, hi]
      · have hnot : (eJ.symm i).1 ∉ J := (eJ.symm i).2
        simp [f, hnot]
  have hsum_A : couponHitCount m t A = ∑ J : Finset (Fin t), avoidCount (t - J.card) := by
    rw [couponHitCount, Finset.card_filter,
      ← Finset.sum_fiberwise_of_maps_to (g := fiber) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← hfiber_card J, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : fiber f = J <;> by_cases hA : ∀ a ∈ A, ∃ j, f j = a <;> simp [hf, hA]
  have hsum_ins : couponHitCount m t (insert x A) =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) ↦ J ≠ ∅), avoidCount (t - J.card) := by
    rw [couponHitCount, Finset.card_filter,
      ← Finset.sum_fiberwise_of_maps_to (g := fiber) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    have hsplit : ∀ J : Finset (Fin t),
        (∑ f ∈ Finset.univ.filter (fun f ↦ fiber f = J),
          if ∀ a ∈ insert x A, ∃ j : Fin t, f j = a then 1 else 0) =
          if J ≠ ∅ then avoidCount (t - J.card) else 0 := by
      intro J
      by_cases hJ : J = ∅
      · subst hJ
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        have hnot : ¬ (∀ a ∈ insert x A, ∃ j : Fin t, f j = a) := fun hcov ↦ by
          obtain ⟨j, hj⟩ := hcov x (Finset.mem_insert_self x A)
          have hmem : j ∈ fiber f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [(Finset.mem_filter.mp hf).2] at hmem
          exact Finset.notMem_empty j hmem
        simp only [hnot, ↓reduceIte]
      · simp only [ne_eq, hJ, not_false_eq_true, ↓reduceIte]
        rw [← hfiber_card J, Finset.card_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hfx : fiber f = J
        · have hex : ∃ j : Fin t, f j = x := by
            obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
            have hmem : j ∈ fiber f := by rw [hfx]; exact hj
            exact ⟨j, (Finset.mem_filter.mp hmem).2⟩
          by_cases hA : ∀ a ∈ A, ∃ j, f j = a <;> simp [hfx, hex, hA]
        · simp [hfx]
    simp_rw [hsplit]
    rw [← Finset.sum_filter]
  have hsum_single : couponHitCount m t {x} =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) ↦ J ≠ ∅), (m - 1) ^ (t - J.card) := by
    have htot : m ^ t = ∑ J : Finset (Fin t), (m - 1) ^ (t - J.card) := by
      have hcard_binom : ∀ s ∈ Finset.range (t + 1),
          (Finset.univ.filter (fun J : Finset (Fin t) ↦ J.card = s)).card = Nat.choose t s := by
        intro s _
        have hset : Finset.univ.filter (fun J : Finset (Fin t) ↦ J.card = s) =
            Finset.powersetCard s (Finset.univ : Finset (Fin t)) := by
          ext J; simp [Finset.mem_powersetCard]
        rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc m ^ t = (1 + (m - 1)) ^ t := by rw [Nat.add_sub_cancel' hm]
        _ = ∑ s ∈ Finset.range (t + 1), 1 ^ s * (m - 1) ^ (t - s) * Nat.choose t s := by
            rw [add_pow]
            simp only [Nat.cast_id]
        _ = ∑ s ∈ Finset.range (t + 1),
              ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) ↦ J.card = s),
                (m - 1) ^ (t - J.card) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [Finset.sum_congr rfl (fun J hJ ↦ by rw [(Finset.mem_filter.mp hJ).2]),
              Finset.sum_const, smul_eq_mul, hcard_binom s hs, one_pow, one_mul, mul_comm]
        _ = ∑ J : Finset (Fin t), (m - 1) ^ (t - J.card) := by
            rw [Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (t + 1))
              fun J _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
                ((Finset.card_le_univ J).trans_eq (Fintype.card_fin t)))]
    have hsplit0 : ∑ J : Finset (Fin t), (m - 1) ^ (t - J.card) =
        (m - 1) ^ t +
          ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin t) ↦ J ≠ ∅), (m - 1) ^ (t - J.card) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin t))),
        Finset.card_empty, Nat.sub_zero]
      congr 2; ext J; simp
    rw [couponHitCount_singleton hm t x, htot, hsplit0, Nat.add_sub_cancel_left]
  have hN0 : couponHitCount m t A = avoidCount t + couponHitCount m t (insert x A) := by
    rw [hsum_A, hsum_ins,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin t))),
      Finset.card_empty, Nat.sub_zero]
    congr 2; ext J; simp
  have hM0 : m ^ t = (m - 1) ^ t + couponHitCount m t {x} := by
    rw [couponHitCount_singleton hm t x,
      Nat.add_sub_cancel' (Nat.pow_le_pow_left (Nat.sub_le m 1) t)]
  have hkey : couponHitCount m t (insert x A) * (m - 1) ^ t ≤
      avoidCount t * couponHitCount m t {x} := by
    rw [hsum_ins, hsum_single, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun J _ ↦ havoid_le J.card ((Finset.card_le_univ J).trans_eq
      (Fintype.card_fin t))
  calc couponHitCount m t (insert x A) * m ^ t
      = couponHitCount m t (insert x A) * (m - 1) ^ t +
          couponHitCount m t (insert x A) * couponHitCount m t {x} := by rw [hM0, Nat.mul_add]
    _ ≤ avoidCount t * couponHitCount m t {x} +
          couponHitCount m t (insert x A) * couponHitCount m t {x} := Nat.add_le_add_right hkey _
    _ = couponHitCount m t {x} * couponHitCount m t A := by
          rw [← Nat.add_mul, ← hN0, Nat.mul_comm]

private lemma couponHitProb_le_exp {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    couponHitProb m t Finset.univ ≤
      Real.exp (-((m : ℝ) * (1 - 1 / (m : ℝ)) ^ t)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsingle (x : Fin m) :
      couponHitProb m t {x} = 1 - (1 - 1 / (m : ℝ)) ^ t := by
    rw [couponHitProb, couponHitCount_singleton hm t x,
      Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le m 1) t), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub hm, Nat.cast_one, sub_div, div_self (pow_ne_zero t hm0.ne')]
    congr 2
    rw [← div_pow, sub_div, div_self hm0.ne']
  have hcov : ∀ A : Finset (Fin m),
      couponHitProb m t A ≤ (1 - (1 - 1 / (m : ℝ)) ^ t) ^ A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [couponHitProb, couponHitCount_empty, pow_ne_zero t hm0.ne']
    | @insert x A hx ih =>
      have hnonneg : 0 ≤ 1 - (1 - 1 / (m : ℝ)) ^ t := by
        rw [← hsingle x, couponHitProb]; positivity
      have hmul : couponHitProb m t (insert x A) ≤
          couponHitProb m t {x} * couponHitProb m t A := by
        simp only [couponHitProb]
        rw [div_mul_div_comm, ← pow_add, div_le_div_iff₀ (pow_pos hm0 t) (pow_pos hm0 (t + t))]
        have hnat := couponHitCount_insert_mul_le hm t A x hx
        have hreal : (couponHitCount m t (insert x A) : ℝ) * (m : ℝ) ^ t ≤
            (couponHitCount m t {x} : ℝ) * (couponHitCount m t A : ℝ) := by exact_mod_cast hnat
        calc (couponHitCount m t (insert x A) : ℝ) * (m : ℝ) ^ (t + t)
            = ((couponHitCount m t (insert x A) : ℝ) * (m : ℝ) ^ t) * (m : ℝ) ^ t := by
                rw [pow_add]; ring
          _ ≤ ((couponHitCount m t {x} : ℝ) * (couponHitCount m t A : ℝ)) * (m : ℝ) ^ t :=
                mul_le_mul_of_nonneg_right hreal (pow_nonneg hm0.le t)
      calc couponHitProb m t (insert x A) ≤ couponHitProb m t {x} * couponHitProb m t A := hmul
        _ ≤ (1 - (1 - 1 / (m : ℝ)) ^ t) * (1 - (1 - 1 / (m : ℝ)) ^ t) ^ A.card := by
            rw [hsingle x]; exact mul_le_mul_of_nonneg_left ih hnonneg
        _ = (1 - (1 - 1 / (m : ℝ)) ^ t) ^ (insert x A).card := by
            rw [Finset.card_insert_of_notMem hx, pow_succ']
  have huniv := hcov Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at huniv
  have hexp1 : 1 - (1 - 1 / (m : ℝ)) ^ t ≤ Real.exp (-((1 - 1 / (m : ℝ)) ^ t)) := by
    linarith [Real.add_one_le_exp (-((1 - 1 / (m : ℝ)) ^ t))]
  have hnonneg_base : 0 ≤ 1 - (1 - 1 / (m : ℝ)) ^ t := by
    rw [← hsingle ⟨0, hm⟩, couponHitProb]; positivity
  calc couponHitProb m t Finset.univ
      ≤ (1 - (1 - 1 / (m : ℝ)) ^ t) ^ m := huniv
    _ ≤ (Real.exp (-((1 - 1 / (m : ℝ)) ^ t))) ^ m := pow_le_pow_left₀ hnonneg_base hexp1 m
    _ = Real.exp (-((m : ℝ) * (1 - 1 / (m : ℝ)) ^ t)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring

private lemma mul_one_sub_inv_pow_ge_exp_neg_one {m t : ℕ} (hm : 2 ≤ m)
    (ht : (t : ℝ) ≤ (m : ℝ) * Real.log m) :
    Real.exp (-1) ≤ (m : ℝ) * (1 - 1 / (m : ℝ)) ^ t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hbase : Real.exp (-(1 / ((m : ℝ) - 1))) ≤ 1 - 1 / (m : ℝ) := by
    have h1 : 1 + 1 / ((m : ℝ) - 1) ≤ Real.exp (1 / ((m : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((m : ℝ) - 1))]
    have hinv_eq : (1 - 1 / (m : ℝ))⁻¹ = 1 + 1 / ((m : ℝ) - 1) := by
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have hbase_pos : 0 < 1 - 1 / (m : ℝ) := by
      rw [sub_pos, div_lt_one hm_pos]
      linarith
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ hbase_pos (hinv_eq ▸ h1)
  have hpow : Real.exp (-((t : ℝ) / ((m : ℝ) - 1))) ≤ (1 - 1 / (m : ℝ)) ^ t := by
    calc Real.exp (-((t : ℝ) / ((m : ℝ) - 1)))
        = Real.exp (t * (-(1 / ((m : ℝ) - 1)))) := by congr 1; ring
      _ = (Real.exp (-(1 / ((m : ℝ) - 1)))) ^ t := Real.exp_nat_mul _ t
      _ ≤ (1 - 1 / (m : ℝ)) ^ t := pow_le_pow_left₀ (Real.exp_pos _).le hbase t
  have hlog_le : Real.log m ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
  have hexp_arg : -1 ≤ Real.log m - (t : ℝ) / ((m : ℝ) - 1) := by
    have hdiv_le : (t : ℝ) / ((m : ℝ) - 1) ≤ (m : ℝ) * Real.log m / ((m : ℝ) - 1) :=
      div_le_div_of_nonneg_right ht hm1_pos.le
    have hlog_div : Real.log m / ((m : ℝ) - 1) ≤ 1 := (div_le_one hm1_pos).mpr hlog_le
    have hid : Real.log m - (m : ℝ) * Real.log m / ((m : ℝ) - 1) =
        -(Real.log m / ((m : ℝ) - 1)) := by
      field_simp [hm1_pos.ne']; ring
    linarith
  calc Real.exp (-1) ≤ Real.exp (Real.log m - (t : ℝ) / ((m : ℝ) - 1)) :=
        Real.exp_le_exp.mpr hexp_arg
    _ = (m : ℝ) * Real.exp (-((t : ℝ) / ((m : ℝ) - 1))) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hm_pos]
    _ ≤ (m : ℝ) * (1 - 1 / (m : ℝ)) ^ t := mul_le_mul_of_nonneg_left hpow hm_pos.le

/-- Coupon-collector lower bound at `p = 1` (`lem:mix`): for all `2 ≤ S`,
`Real.log 2 * (S - 1) * Real.logb 2 (S - 1) ≤
  (samaniegoMatrix S 1).mixingTime (samaniegoStationary S 1) (1 / 4)`. -/
theorem samaniego_one_mixingTime_ge {S : ℕ} (hS : 2 ≤ S) :
    Real.log 2 * ((S : ℝ) - 1) * Real.logb 2 (S - 1) ≤
      ((samaniegoMatrix S 1).mixingTime (samaniegoStationary S 1) (1 / 4 : ℝ) : ℝ) := by
  by_cases hS2 : S = 2
  · subst hS2
    norm_num
  · set m := S - 1
    have hm2 : 2 ≤ m := by omega
    have hQ := samaniegoCoupling_isMarkovCoupling hS zero_le_one le_rfl
    have hπ := samaniegoStationary_isStationaryMeasure hS zero_le_one le_rfl
    have hπp := samaniegoStationary_isProbDist (by omega : 1 ≤ S) zero_le_one le_rfl
    have hSumm : ∀ x y : Fin S, Summable (nonCoalesceProb (samaniegoCoupling S 1) x y) :=
      fun x y ↦ (summable_and_expectedCoalescence_samaniegoCoupling_le hS zero_le_one le_rfl x y).1
    obtain ⟨t₀, ht₀⟩ := exists_maxTvDist_le_of_coalescent hQ hπ hπp hSumm
      (by norm_num : (0 : ℝ) < 1 / 4)
    have hmix_le : (samaniegoMatrix S 1).maxTvDist (samaniegoStationary S 1)
        ((samaniegoMatrix S 1).mixingTime (samaniegoStationary S 1) (1 / 4 : ℝ)) ≤ 1 / 4 :=
      maxTvDist_mixingTime_le ⟨t₀, ht₀⟩
    by_contra! hlt
    set t := (samaniegoMatrix S 1).mixingTime (samaniegoStationary S 1) (1 / 4 : ℝ)
    have hlog_eq : Real.log 2 * ((S : ℝ) - 1) * Real.logb 2 (S - 1) = (m : ℝ) * Real.log m := by
      have hm_cast : (m : ℝ) = (S : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hm_cast, Real.logb]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hlog2]
    have ht_le : (t : ℝ) ≤ (m : ℝ) * Real.log m := by linarith
    have hpow_ge := mul_one_sub_inv_pow_ge_exp_neg_one hm2 ht_le
    have hhit_le : ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ ⟨m, by omega⟩ ≤
        Real.exp (-(Real.exp (-1))) := by
      rw [samaniego_one_pow_last_eq_couponHitProb hS t]
      exact (couponHitProb_le_exp (by omega : 1 ≤ m) t).trans
        (Real.exp_le_exp.mpr (neg_le_neg hpow_ge))
    have hexp_lt : Real.exp (-(Real.exp (-1))) < 3 / 4 := by
      have h1 : (4 / 3 : ℝ) < Real.exp (-1) + 1 := by linarith [Real.exp_neg_one_gt_d9]
      have h2 : Real.exp (-1) + 1 ≤ Real.exp (Real.exp (-1)) :=
        Real.add_one_le_exp (Real.exp (-1))
      rw [Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; linarith)
    have hhit_lt : ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ ⟨m, by omega⟩ < 3 / 4 :=
      hhit_le.trans_lt hexp_lt
    have hP := samaniegoMatrix_isStochasticMatrix hS zero_le_one le_rfl
    have hstat1 : ∀ k : Fin S, samaniegoStationary S 1 k = if k.val = m then 1 else 0 := by
      intro k
      rw [samaniegoStationary_apply, sub_self]
      by_cases hk : k.val = m
      · simp [hk, m]
      · have hpos : 0 < m - k.val := by omega
        simp [hk, m, zero_pow hpos.ne']
    have htv_eq : tvDistVec (((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩) (samaniegoStationary S 1) =
        1 - ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ ⟨m, by omega⟩ := by
      have hrow_sum : ∑ k : Fin S, ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k = 1 :=
        (hP.pow t).row_sum ⟨0, by omega⟩
      have hrow_nonneg (k : Fin S) : 0 ≤ ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k :=
        (hP.pow t).nonneg ⟨0, by omega⟩ k
      have hrow_le_one : ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ ⟨m, by omega⟩ ≤ 1 := by
        have hle := Finset.single_le_sum
          (f := fun k : Fin S ↦ ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k)
          (fun k _ ↦ hrow_nonneg k) (Finset.mem_univ (⟨m, by omega⟩ : Fin S))
        exact hle.trans_eq hrow_sum
      rw [tvDistVec_apply]
      have hsplit_sum :
          ∑ k : Fin S, |((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k - samaniegoStationary S 1 k| =
            |((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ ⟨m, by omega⟩ - 1| +
              ∑ k ∈ Finset.univ.erase ⟨m, by omega⟩,
                |((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k - 0| := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m, by omega⟩ : Fin S)),
          hstat1 ⟨m, by omega⟩]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k.val ≠ m := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
        rw [hstat1 k]
        simp [hkne]
      have herase : ∑ k ∈ Finset.univ.erase ⟨m, by omega⟩,
          |((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k - 0| =
          1 - ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ ⟨m, by omega⟩ := by
        have h1 : ∑ k ∈ Finset.univ.erase ⟨m, by omega⟩,
            |((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k - 0| =
            ∑ k ∈ Finset.univ.erase ⟨m, by omega⟩,
              ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [sub_zero, abs_of_nonneg (hrow_nonneg k)]
        have herase_sub : ∑ k ∈ Finset.univ.erase (⟨m, by omega⟩ : Fin S),
            ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k =
            (∑ k : Fin S, ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ k) -
              ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ ⟨m, by omega⟩ :=
          Finset.sum_erase_eq_sub (Finset.mem_univ (⟨m, by omega⟩ : Fin S))
        rw [h1, herase_sub, hrow_sum]
      rw [hsplit_sum, herase, abs_of_nonpos (sub_nonpos.mpr hrow_le_one)]
      ring
    have htv_le : tvDistVec (((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩) (samaniegoStationary S 1) ≤
        (samaniegoMatrix S 1).maxTvDist (samaniegoStationary S 1) t := by
      have heq : Pi.single (⟨0, by omega⟩ : Fin S) (1 : ℝ) ᵥ* (samaniegoMatrix S 1) ^ t =
          ((samaniegoMatrix S 1) ^ t) ⟨0, by omega⟩ := by
        ext w; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      have hsingle_prob : IsProbDist (Pi.single (⟨0, by omega⟩ : Fin S) (1 : ℝ)) :=
        isProbDist_pi_single (⟨0, by omega⟩ : Fin S)
      exact heq ▸ tvDistVec_vecMul_pow_le_maxTvDist (samaniegoMatrix S 1)
        (samaniegoStationary S 1) t hsingle_prob
    linarith

/-- Non-degenerate concrete witness on `S = 3, p = 1 / 3` verifying stochasticity, stationary
binomial law and exact MSE `1 / 9`, coalescent coupling, and the uniform mixing bound. -/
theorem samaniego_witness_three_third :
    IsStochasticMatrix (samaniegoMatrix 3 (1 / 3)) ∧
    IsProbDist (samaniegoStationary 3 (1 / 3)) ∧
    IsStationaryMeasure (samaniegoMatrix 3 (1 / 3)) (samaniegoStationary 3 (1 / 3)) ∧
    IsReversibleMeasure (samaniegoMatrix 3 (1 / 3)) (samaniegoStationary 3 (1 / 3)) ∧
    ∑ k : Fin 3, samaniegoStationary 3 (1 / 3) k * (samaniegoEstimate 3 k - 1 / 3) ^ 2 = 1 / 9 ∧
    IsMarkovCoupling (samaniegoMatrix 3 (1 / 3)) (samaniegoCoupling 3 (1 / 3)) ∧
    IsCoalescentCoupling (samaniegoCoupling 3 (1 / 3)) ∧
    ((samaniegoMatrix 3 (1 / 3)).mixingTime (samaniegoStationary 3 (1 / 3)) (1 / 4) : ℝ) ≤
      4 * (3 : ℝ) * Real.logb 2 3 :=
  ⟨samaniegoMatrix_isStochasticMatrix (by omega) (by norm_num) (by norm_num),
    samaniegoStationary_isProbDist (by omega) (by norm_num) (by norm_num),
    samaniegoStationary_isStationaryMeasure (by omega) (by norm_num) (by norm_num),
    samaniegoStationary_isReversibleMeasure (by omega) (1 / 3),
    by rw [samaniegoStationary_mse (by omega) (1 / 3)]; norm_num,
    samaniegoCoupling_isMarkovCoupling (by omega) (by norm_num) (by norm_num),
    samaniegoCoupling_isCoalescentCoupling 3 (1 / 3),
    samaniego_mixingTime_le (by omega) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2406_06312

end
