module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Papers.arxiv_2405_15545.EquilibriumTime

/-!
# Equilibrium Time Argmin Sandwich Bounds and Straggler Benchmark Examples

Formalization of the four argmin sandwich inequalities for $t^*(S, \tau)$, large-scale equilibrium
time scaling $t^*(\sqrt{m}) \le \frac{2}{\sqrt{m}} t^*(m)$ when $\sqrt{m} \ge n$, and all four
worker-speed benchmark examples (equally fast, infinitely fast, infinitely slow, and extremely
slow straggler workers) under standard Lean axioms.

## Main declarations

* **Argmin sandwich bounds**: `Papers.arxiv_2405_15545.equilArgminSet`,
  `Papers.arxiv_2405_15545.equilMaxArgmin`, `Papers.arxiv_2405_15545.equilMinArgmin`,
  `Papers.arxiv_2405_15545.equilTimeReal_lt_succ_maxArgmin`,
  `Papers.arxiv_2405_15545.equilTimeReal_le_succ_of_eq`,
  `Papers.arxiv_2405_15545.lt_equilTimeReal_minArgmin`,
  `Papers.arxiv_2405_15545.le_equilTimeReal_of_eq`,
  `Papers.arxiv_2405_15545.le_equilTimeReal_of_le_argmin`,
  `Papers.arxiv_2405_15545.equilTimeReal_lt_of_gt_maxArgmin`.
* **Large-scale time complexity & benchmark examples**:
  `Papers.arxiv_2405_15545.largeScaleTimeBound`,
  `Papers.arxiv_2405_15545.example_equally_fast_workers`,
  `Papers.arxiv_2405_15545.example_infinitely_fast_worker`,
  `Papers.arxiv_2405_15545.example_infinitely_slow_workers`,
  `Papers.arxiv_2405_15545.example_extremely_slow_workers`,
  `Papers.arxiv_2405_15545.equilTime_sqrt_le_two_div_sqrt_mul`,
  `Papers.arxiv_2405_15545.equilTimeReal_sqrt_le_two_div_sqrt_mul`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545v1`):

* `\label{example:samespeed_main}`: `example_equally_fast_workers`.
* `\label{example:inffast_main}`: `example_infinitely_fast_worker`.
* `\label{example:infslow_main}`: `example_infinitely_slow_workers`.
* `\label{example:slow_main}`: `example_extremely_slow_workers`.
* Section `\label{sec:lower_bound_simple}` (`\Teq(\sqrt{m}) \le \frac{2}{\sqrt{m}} \Teq(m)`):
  `equilTime_sqrt_le_two_div_sqrt_mul`, `equilTimeReal_sqrt_le_two_div_sqrt_mul`.
* `\label{lemma:techn1}`: `equilTimeReal_lt_succ_maxArgmin`, `equilTimeReal_le_succ_of_eq`,
  `lt_equilTimeReal_minArgmin`, `le_equilTimeReal_of_eq`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_15545

/-! ### Argmin sandwiching inequalities -/

section ArgminSandwich

private lemma fin_Iic_zero' {n : ℕ} (hn : 0 < n) :
    Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
  ext i
  simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
  omega

/-- Nonempty Finset of indices `j : Fin n` attaining `equilTimeReal hn S τ`. -/
noncomputable def equilArgminSet {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) :
    Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ equilTermReal S τ j = equilTimeReal hn S τ

/-- Defining formula for `equilArgminSet`. -/
theorem equilArgminSet_def {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) :
    equilArgminSet hn S τ =
      Finset.univ.filter (fun j : Fin n ↦ equilTermReal S τ j = equilTimeReal hn S τ) := by rfl

/-- `equilArgminSet hn S τ` is always nonempty. -/
theorem equilArgminSet_nonempty {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) :
    (equilArgminSet hn S τ).Nonempty := by
  obtain ⟨j, hj⟩ := exists_equilTermReal_eq_equilTimeReal hn S τ
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩

/-- Largest cutoff index attaining `equilTimeReal hn S τ`. -/
noncomputable def equilMaxArgmin {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) : Fin n :=
  (equilArgminSet hn S τ).max' (equilArgminSet_nonempty hn S τ)

/-- Smallest cutoff index attaining `equilTimeReal hn S τ`. -/
noncomputable def equilMinArgmin {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) : Fin n :=
  (equilArgminSet hn S τ).min' (equilArgminSet_nonempty hn S τ)

/-- `equilMaxArgmin` attains `equilTimeReal`. -/
theorem equilTermReal_equilMaxArgmin {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) :
    equilTermReal S τ (equilMaxArgmin hn S τ) = equilTimeReal hn S τ :=
  (Finset.mem_filter.1
    (Finset.max'_mem (equilArgminSet hn S τ) (equilArgminSet_nonempty hn S τ))).2

/-- `equilMinArgmin` attains `equilTimeReal`. -/
theorem equilTermReal_equilMinArgmin {n : ℕ} (hn : 0 < n) (S : ℝ) (τ : Fin n → ℝ) :
    equilTermReal S τ (equilMinArgmin hn S τ) = equilTimeReal hn S τ :=
  (Finset.mem_filter.1
    (Finset.min'_mem (equilArgminSet hn S τ) (equilArgminSet_nonempty hn S τ))).2

private lemma sum_Iic_succ_eq {n : ℕ} {j : Fin n} (hjn : j.1 + 1 < n) (f : Fin n → ℝ) :
    ∑ i ∈ Finset.Iic ⟨j.1 + 1, hjn⟩, f i = (∑ i ∈ Finset.Iic j, f i) + f ⟨j.1 + 1, hjn⟩ := by
  have hdisj : ⟨j.1 + 1, hjn⟩ ∉ Finset.Iic j := by simp [Fin.le_def]
  have hins : Finset.Iic (⟨j.1 + 1, hjn⟩ : Fin n) = insert ⟨j.1 + 1, hjn⟩ (Finset.Iic j) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  rw [hins, Finset.sum_insert hdisj, add_comm]

/-- Part 1 of the argmin sandwich lemma: for the largest minimizer `j_max`, if `j_max + 1 < n`,
then `equilTimeReal hn S τ < τ (j_max + 1)`. -/
theorem equilTimeReal_lt_succ_maxArgmin {n : ℕ} (hn : 0 < n) {S : ℝ}
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    (hjn : (equilMaxArgmin hn S τ).1 + 1 < n) :
    equilTimeReal hn S τ < τ ⟨(equilMaxArgmin hn S τ).1 + 1, hjn⟩ := by
  set jm := equilMaxArgmin hn S τ
  let jnext : Fin n := ⟨jm.1 + 1, hjn⟩
  have hlt_term : equilTermReal S τ jm < equilTermReal S τ jnext := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [equilTermReal_equilMaxArgmin]
      exact equilTimeReal_le_equilTermReal hn S τ jnext
    · intro heq
      rw [equilTermReal_equilMaxArgmin] at heq
      have hmem : jnext ∈ equilArgminSet hn S τ :=
        Finset.mem_filter.2 ⟨Finset.mem_univ jnext, heq.symm⟩
      have hle : jnext ≤ jm := Finset.le_max' _ _ hmem
      exact absurd (Fin.le_def.1 hle) (by simp [jnext])
  have hA : 0 < ∑ i ∈ Finset.Iic jm, (τ i)⁻¹ := sum_Iic_inv_pos hτ jm
  have hτ_next : 0 < τ jnext := hτ jnext
  rw [equilTermReal_apply, equilTermReal_apply, sum_Iic_succ_eq hjn] at hlt_term
  have hB' : 0 < (∑ i ∈ Finset.Iic jm, (τ i)⁻¹) + (τ jnext)⁻¹ :=
    add_pos hA (inv_pos.2 hτ_next)
  have hcross : (S + ((jm.1 : ℝ) + 1)) * ((∑ i ∈ Finset.Iic jm, (τ i)⁻¹) + (τ jnext)⁻¹) <
      (S + ((jnext.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic jm, (τ i)⁻¹) := by
    have h1 := (inv_mul_lt_iff₀ hA).1 hlt_term
    have h2 : ((∑ i ∈ Finset.Iic jm, (τ i)⁻¹) + (τ jnext)⁻¹)⁻¹ *
        (S + ((jnext.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic jm, (τ i)⁻¹) =
        ((∑ i ∈ Finset.Iic jm, (τ i)⁻¹) + (τ jnext)⁻¹)⁻¹ *
        ((S + ((jnext.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic jm, (τ i)⁻¹)) := by ring
    rw [mul_comm, h2] at h1
    have h3 := (lt_inv_mul_iff₀ hB').1 h1
    linarith
  have hjnext_cast : (jnext.1 : ℝ) = (jm.1 : ℝ) + 1 := by simp [jnext]
  rw [hjnext_cast] at hcross
  have hinv_lt : (S + ((jm.1 : ℝ) + 1)) * (τ jnext)⁻¹ < ∑ i ∈ Finset.Iic jm, (τ i)⁻¹ := by
    linarith
  have hres : (∑ i ∈ Finset.Iic jm, (τ i)⁻¹)⁻¹ * (S + ((jm.1 : ℝ) + 1)) < τ jnext := by
    have h1 : S + ((jm.1 : ℝ) + 1) < (∑ i ∈ Finset.Iic jm, (τ i)⁻¹) * τ jnext :=
      (mul_inv_lt_iff₀ hτ_next).1 hinv_lt
    rw [mul_comm]
    exact (mul_inv_lt_iff₀ hA).2 (by linarith)
  rwa [← equilTermReal_apply, equilTermReal_equilMaxArgmin] at hres

/-- Part 2 of the argmin sandwich lemma: for any minimizer `j`, if `j + 1 < n`, then
`equilTimeReal hn S τ ≤ τ (j + 1)`. -/
theorem equilTimeReal_le_succ_of_eq {n : ℕ} (hn : 0 < n) {S : ℝ}
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) {j : Fin n}
    (hj : equilTermReal S τ j = equilTimeReal hn S τ) (hjn : j.1 + 1 < n) :
    equilTimeReal hn S τ ≤ τ ⟨j.1 + 1, hjn⟩ := by
  let jnext : Fin n := ⟨j.1 + 1, hjn⟩
  have hle_term : equilTermReal S τ j ≤ equilTermReal S τ jnext := by
    rw [hj]; exact equilTimeReal_le_equilTermReal hn S τ jnext
  have hA : 0 < ∑ i ∈ Finset.Iic j, (τ i)⁻¹ := sum_Iic_inv_pos hτ j
  have hτ_next : 0 < τ jnext := hτ jnext
  rw [equilTermReal_apply, equilTermReal_apply, sum_Iic_succ_eq hjn] at hle_term
  have hB' : 0 < (∑ i ∈ Finset.Iic j, (τ i)⁻¹) + (τ jnext)⁻¹ :=
    add_pos hA (inv_pos.2 hτ_next)
  have hcross : (S + ((j.1 : ℝ) + 1)) * ((∑ i ∈ Finset.Iic j, (τ i)⁻¹) + (τ jnext)⁻¹) ≤
      (S + ((jnext.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic j, (τ i)⁻¹) := by
    have h1 := (inv_mul_le_iff₀ hA).1 hle_term
    have h2 : ((∑ i ∈ Finset.Iic j, (τ i)⁻¹) + (τ jnext)⁻¹)⁻¹ *
        (S + ((jnext.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic j, (τ i)⁻¹) =
        ((∑ i ∈ Finset.Iic j, (τ i)⁻¹) + (τ jnext)⁻¹)⁻¹ *
        ((S + ((jnext.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic j, (τ i)⁻¹)) := by ring
    rw [mul_comm, h2] at h1
    have h3 := (le_inv_mul_iff₀ hB').1 h1
    linarith
  have hjnext_cast : (jnext.1 : ℝ) = (j.1 : ℝ) + 1 := by simp [jnext]
  rw [hjnext_cast] at hcross
  have hinv_le : (S + ((j.1 : ℝ) + 1)) * (τ jnext)⁻¹ ≤ ∑ i ∈ Finset.Iic j, (τ i)⁻¹ := by
    linarith
  have hres : (∑ i ∈ Finset.Iic j, (τ i)⁻¹)⁻¹ * (S + ((j.1 : ℝ) + 1)) ≤ τ jnext := by
    have h1 : S + ((j.1 : ℝ) + 1) ≤ (∑ i ∈ Finset.Iic j, (τ i)⁻¹) * τ jnext :=
      (mul_inv_le_iff₀ hτ_next).1 hinv_le
    rw [mul_comm]
    exact (mul_inv_le_iff₀ hA).2 (by linarith)
  rwa [← equilTermReal_apply, hj] at hres

/-- Part 3 of the argmin sandwich lemma: for the smallest minimizer `j_min` and `0 < S`,
`τ j_min < equilTimeReal hn S τ`. -/
theorem lt_equilTimeReal_minArgmin {n : ℕ} (hn : 0 < n) {S : ℝ} (hS : 0 < S)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) :
    τ (equilMinArgmin hn S τ) < equilTimeReal hn S τ := by
  set jm := equilMinArgmin hn S τ with hjm_def
  rw [← equilTermReal_equilMinArgmin hn S τ, ← hjm_def]
  rcases eq_or_ne jm.1 0 with hj0 | hjpos
  · have hjm0 : jm = ⟨0, hn⟩ := Fin.ext hj0
    rw [hjm0, equilTermReal_apply, fin_Iic_zero' hn, Finset.sum_singleton, inv_inv, Nat.cast_zero,
      zero_add]
    nlinarith [hτ ⟨0, hn⟩]
  · let jprev : Fin n := ⟨jm.1 - 1, by omega⟩
    have hjm_eq : jm = ⟨jprev.1 + 1, by simp [jprev]; omega⟩ := by ext; simp [jprev]; omega
    have hlt_term : equilTermReal S τ jm < equilTermReal S τ jprev := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [hjm_def, equilTermReal_equilMinArgmin]
        exact equilTimeReal_le_equilTermReal hn S τ jprev
      · intro heq
        rw [hjm_def, equilTermReal_equilMinArgmin] at heq
        have hmem : jprev ∈ equilArgminSet hn S τ :=
          Finset.mem_filter.2 ⟨Finset.mem_univ jprev, heq.symm⟩
        have hle : jm ≤ jprev := Finset.min'_le _ _ hmem
        exact absurd (Fin.le_def.1 hle) (by simp [jprev]; omega)
    have hprev_lt : jprev.1 + 1 < n := by simp [jprev]; omega
    have hA : 0 < ∑ i ∈ Finset.Iic jprev, (τ i)⁻¹ := sum_Iic_inv_pos hτ jprev
    have hB : 0 < ∑ i ∈ Finset.Iic jm, (τ i)⁻¹ := sum_Iic_inv_pos hτ jm
    have hτ_jm : 0 < τ jm := hτ jm
    have hsum_split : ∑ i ∈ Finset.Iic jm, (τ i)⁻¹ =
        (∑ i ∈ Finset.Iic jprev, (τ i)⁻¹) + (τ jm)⁻¹ := by
      conv_lhs => rw [hjm_eq]
      rw [sum_Iic_succ_eq hprev_lt, ← hjm_eq]
    rw [equilTermReal_apply, equilTermReal_apply] at hlt_term
    have hcross : (S + ((jm.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic jprev, (τ i)⁻¹) <
        (S + ((jprev.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic jm, (τ i)⁻¹) := by
      have h1 := (inv_mul_lt_iff₀ hB).1 hlt_term
      have h2 : (∑ i ∈ Finset.Iic jprev, (τ i)⁻¹)⁻¹ *
          (S + ((jprev.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic jm, (τ i)⁻¹) =
          (∑ i ∈ Finset.Iic jprev, (τ i)⁻¹)⁻¹ *
          ((S + ((jprev.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic jm, (τ i)⁻¹)) := by ring
      rw [mul_comm, h2] at h1
      have h3 := (lt_inv_mul_iff₀ hA).1 h1
      linarith
    have hprev_cast : (jm.1 : ℝ) = (jprev.1 : ℝ) + 1 := by
      have : jm.1 = jprev.1 + 1 := by simp [jprev]; omega
      exact_mod_cast this
    rw [hsum_split, hprev_cast] at hcross
    have hinv_gt : ∑ i ∈ Finset.Iic jm, (τ i)⁻¹ < (S + ((jm.1 : ℝ) + 1)) * (τ jm)⁻¹ := by
      rw [hsum_split, hprev_cast]; linarith
    have h1 : (∑ i ∈ Finset.Iic jm, (τ i)⁻¹) * τ jm < S + ((jm.1 : ℝ) + 1) :=
      (lt_mul_inv_iff₀ hτ_jm).1 hinv_gt
    rw [equilTermReal_apply, mul_comm]
    exact (lt_mul_inv_iff₀ hB).2 (by linarith)

/-- Part 4 of the argmin sandwich lemma: for any minimizer `j` and `0 ≤ S`,
`τ j ≤ equilTimeReal hn S τ`. -/
theorem le_equilTimeReal_of_eq {n : ℕ} (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) {j : Fin n}
    (hj : equilTermReal S τ j = equilTimeReal hn S τ) :
    τ j ≤ equilTimeReal hn S τ := by
  rw [← hj]
  rcases eq_or_ne j.1 0 with hj0 | hjpos
  · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
    rw [hj_eq, equilTermReal_apply, fin_Iic_zero' hn, Finset.sum_singleton, inv_inv, Nat.cast_zero,
      zero_add]
    nlinarith [hτ ⟨0, hn⟩]
  · let jprev : Fin n := ⟨j.1 - 1, by omega⟩
    have hj_eq : j = ⟨jprev.1 + 1, by simp [jprev]; omega⟩ := by ext; simp [jprev]; omega
    have hle_term : equilTermReal S τ j ≤ equilTermReal S τ jprev := by
      rw [hj]; exact equilTimeReal_le_equilTermReal hn S τ jprev
    have hprev_lt : jprev.1 + 1 < n := by simp [jprev]; omega
    have hA : 0 < ∑ i ∈ Finset.Iic jprev, (τ i)⁻¹ := sum_Iic_inv_pos hτ jprev
    have hB : 0 < ∑ i ∈ Finset.Iic j, (τ i)⁻¹ := sum_Iic_inv_pos hτ j
    have hτ_j : 0 < τ j := hτ j
    have hsum_split : ∑ i ∈ Finset.Iic j, (τ i)⁻¹ =
        (∑ i ∈ Finset.Iic jprev, (τ i)⁻¹) + (τ j)⁻¹ := by
      conv_lhs => rw [hj_eq]
      rw [sum_Iic_succ_eq hprev_lt, ← hj_eq]
    rw [equilTermReal_apply, equilTermReal_apply] at hle_term
    have hcross : (S + ((j.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic jprev, (τ i)⁻¹) ≤
        (S + ((jprev.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic j, (τ i)⁻¹) := by
      have h1 := (inv_mul_le_iff₀ hB).1 hle_term
      have h2 : (∑ i ∈ Finset.Iic jprev, (τ i)⁻¹)⁻¹ *
          (S + ((jprev.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic j, (τ i)⁻¹) =
          (∑ i ∈ Finset.Iic jprev, (τ i)⁻¹)⁻¹ *
          ((S + ((jprev.1 : ℝ) + 1)) * (∑ i ∈ Finset.Iic j, (τ i)⁻¹)) := by ring
      rw [mul_comm, h2] at h1
      have h3 := (le_inv_mul_iff₀ hA).1 h1
      linarith
    have hprev_cast : (j.1 : ℝ) = (jprev.1 : ℝ) + 1 := by
      have : j.1 = jprev.1 + 1 := by simp [jprev]; omega
      exact_mod_cast this
    rw [hsum_split, hprev_cast] at hcross
    have hinv_ge : ∑ i ∈ Finset.Iic j, (τ i)⁻¹ ≤ (S + ((j.1 : ℝ) + 1)) * (τ j)⁻¹ := by
      rw [hsum_split, hprev_cast]; linarith
    have h1 : (∑ i ∈ Finset.Iic j, (τ i)⁻¹) * τ j ≤ S + ((j.1 : ℝ) + 1) :=
      (le_mul_inv_iff₀ hτ_j).1 hinv_ge
    rw [equilTermReal_apply, mul_comm]
    exact (le_mul_inv_iff₀ hB).2 (by linarith)

/-- Under sorted processing times `Monotone τ`, every worker `i ≤ j` up to any minimizer `j` has
`τ i ≤ equilTimeReal hn S τ`. -/
theorem le_equilTimeReal_of_le_argmin {n : ℕ} (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) (hmono : Monotone τ) {i j : Fin n}
    (hij : i ≤ j) (hj : equilTermReal S τ j = equilTimeReal hn S τ) :
    τ i ≤ equilTimeReal hn S τ :=
  (hmono hij).trans (le_equilTimeReal_of_eq hn hS hτ hj)

/-- Under sorted processing times `Monotone τ`, every worker strictly past `equilMaxArgmin` has
`equilTimeReal hn S τ < τ i`. -/
theorem equilTimeReal_lt_of_gt_maxArgmin {n : ℕ} (hn : 0 < n) {S : ℝ}
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) (hmono : Monotone τ) {i : Fin n}
    (hi : equilMaxArgmin hn S τ < i) :
    equilTimeReal hn S τ < τ i := by
  have hjn : (equilMaxArgmin hn S τ).1 + 1 < n := Nat.lt_of_le_of_lt (Fin.lt_def.1 hi) i.2
  exact (equilTimeReal_lt_succ_maxArgmin hn hτ hjn).trans_le
    (hmono (Fin.le_def.2 (Fin.lt_def.1 hi)))

end ArgminSandwich

/-! ### Large-scale scaling and straggler-robustness examples -/

section ExamplesAndLargeScale

/-- Large-scale time complexity expression `T(1/√m, √m, τ)` in `ℝ≥0∞`:
`12 * t^*(m, τ) + (192 * δ^0 * max L_- L_± / ε) * t^*(√m, τ)`. -/
noncomputable def largeScaleTimeBound {n : ℕ} (hn : 0 < n) (m : ℕ)
    (delta0 L_minus L_pm eps : ℝ) (τ : Fin n → ℝ≥0∞) : ℝ≥0∞ :=
  12 * equilTime hn (m : ℝ≥0∞) τ +
    ENNReal.ofReal (192 * delta0 * max L_minus L_pm / eps) *
      equilTime hn (ENNReal.ofReal (Real.sqrt (m : ℝ))) τ

/-- Defining formula for `largeScaleTimeBound`. -/
theorem largeScaleTimeBound_def {n : ℕ} (hn : 0 < n) (m : ℕ)
    (delta0 L_minus L_pm eps : ℝ) (τ : Fin n → ℝ≥0∞) :
    largeScaleTimeBound hn m delta0 L_minus L_pm eps τ =
      12 * equilTime hn (m : ℝ≥0∞) τ +
        ENNReal.ofReal (192 * delta0 * max L_minus L_pm / eps) *
          equilTime hn (ENNReal.ofReal (Real.sqrt (m : ℝ))) τ := by rfl

/-- Equally fast workers (`∀ i, τ i = τ₀`): `largeScaleTimeBound` is sandwiched within a factor
of `2` of `12 * τ₀ * max(m / n, 1) + (192 * δ^0 * max(L_-, L_±) / ε) * τ₀ * max(√m / n, 1)`. -/
theorem example_equally_fast_workers {n : ℕ} (hn : 0 < n) (m : ℕ)
    (delta0 L_minus L_pm eps : ℝ) (τ₀ : ℝ≥0) :
    let base : ℝ≥0∞ :=
      12 * ((τ₀ : ℝ≥0∞) * max ((m : ℝ≥0∞) / (n : ℝ≥0∞)) 1) +
        ENNReal.ofReal (192 * delta0 * max L_minus L_pm / eps) *
          ((τ₀ : ℝ≥0∞) * max (ENNReal.ofReal (Real.sqrt (m : ℝ)) / (n : ℝ≥0∞)) 1)
    base ≤ largeScaleTimeBound hn m delta0 L_minus L_pm eps (fun _ ↦ (τ₀ : ℝ≥0∞)) ∧
      largeScaleTimeBound hn m delta0 L_minus L_pm eps (fun _ ↦ (τ₀ : ℝ≥0∞)) ≤ 2 * base := by
  have hm_eq : (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) := (ENNReal.ofReal_natCast m).symm
  have h1 := equilTime_const hn (m : ℝ) τ₀
  rw [← hm_eq] at h1
  have h2 := equilTime_const hn (Real.sqrt (m : ℝ)) τ₀
  have hmax_le : ∀ x : ℝ≥0∞, max x 1 ≤ x + 1 := fun x ↦ max_le le_self_add le_add_self
  have hle_two_max : ∀ x : ℝ≥0∞, x + 1 ≤ 2 * max x 1 := fun x ↦ by
    rw [two_mul]; exact add_le_add (le_max_left x 1) (le_max_right x 1)
  dsimp only
  rw [largeScaleTimeBound_def, h1, h2]
  constructor
  · have hm1 := hmax_le ((m : ℝ≥0∞) / (n : ℝ≥0∞))
    have hm2 := hmax_le (ENNReal.ofReal (Real.sqrt (m : ℝ)) / (n : ℝ≥0∞))
    gcongr
  · rw [mul_add 2]
    have hleft : (12 : ℝ≥0∞) * ((τ₀ : ℝ≥0∞) * ((m : ℝ≥0∞) / (n : ℝ≥0∞) + 1)) ≤
        2 * ((12 : ℝ≥0∞) * ((τ₀ : ℝ≥0∞) * max ((m : ℝ≥0∞) / (n : ℝ≥0∞)) 1)) := by
      have hu1 := hle_two_max ((m : ℝ≥0∞) / (n : ℝ≥0∞))
      calc (12 : ℝ≥0∞) * ((τ₀ : ℝ≥0∞) * ((m : ℝ≥0∞) / (n : ℝ≥0∞) + 1))
          ≤ (12 : ℝ≥0∞) * ((τ₀ : ℝ≥0∞) * (2 * max ((m : ℝ≥0∞) / (n : ℝ≥0∞)) 1)) := by gcongr
        _ = 2 * ((12 : ℝ≥0∞) * ((τ₀ : ℝ≥0∞) * max ((m : ℝ≥0∞) / (n : ℝ≥0∞)) 1)) := by ring
    have hright : ENNReal.ofReal (192 * delta0 * max L_minus L_pm / eps) *
          ((τ₀ : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt (m : ℝ)) / (n : ℝ≥0∞) + 1)) ≤
        2 * (ENNReal.ofReal (192 * delta0 * max L_minus L_pm / eps) *
          ((τ₀ : ℝ≥0∞) * max (ENNReal.ofReal (Real.sqrt (m : ℝ)) / (n : ℝ≥0∞)) 1)) := by
      have hu2 := hle_two_max (ENNReal.ofReal (Real.sqrt (m : ℝ)) / (n : ℝ≥0∞))
      calc ENNReal.ofReal (192 * delta0 * max L_minus L_pm / eps) *
            ((τ₀ : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt (m : ℝ)) / (n : ℝ≥0∞) + 1))
          ≤ ENNReal.ofReal (192 * delta0 * max L_minus L_pm / eps) *
              ((τ₀ : ℝ≥0∞) * (2 * max (ENNReal.ofReal (Real.sqrt (m : ℝ)) / (n : ℝ≥0∞)) 1)) := by
            gcongr
        _ = 2 * (ENNReal.ofReal (192 * delta0 * max L_minus L_pm / eps) *
              ((τ₀ : ℝ≥0∞) * max (ENNReal.ofReal (Real.sqrt (m : ℝ)) / (n : ℝ≥0∞)) 1)) := by ring
    exact add_le_add hleft hright

/-- Infinitely fast first worker (`τ 0 = 0`): `equilTime` vanishes for all `S`. -/
theorem equilTime_eq_zero_of_first_eq_zero {n : ℕ} (hn : 0 < n) (S : ℝ≥0∞)
    {τ : Fin n → ℝ≥0∞} (h0 : τ ⟨0, hn⟩ = 0) :
    equilTime hn S τ = 0 := by
  refine le_antisymm ((equilTime_le_equilTerm hn S τ ⟨0, hn⟩).trans ?_) zero_le
  rw [equilTerm_apply, fin_Iic_zero' hn, Finset.sum_singleton, h0, ENNReal.inv_zero,
    ENNReal.inv_top, zero_mul]

/-- Infinitely fast first worker (`τ 0 = 0`): `largeScaleTimeBound` equals `0`. -/
theorem example_infinitely_fast_worker {n : ℕ} (hn : 0 < n) (m : ℕ)
    (delta0 L_minus L_pm eps : ℝ) {τ : Fin n → ℝ≥0∞} (h0 : τ ⟨0, hn⟩ = 0) :
    largeScaleTimeBound hn m delta0 L_minus L_pm eps τ = 0 := by
  rw [largeScaleTimeBound_def, equilTime_eq_zero_of_first_eq_zero hn _ h0,
    equilTime_eq_zero_of_first_eq_zero hn _ h0, mul_zero, mul_zero, add_zero]

/-- Infinitely slow workers (`∀ i, τ i = ⊤`): `equilTime` equals `⊤` for every `S`. -/
theorem equilTime_eq_top_of_all_top {n : ℕ} (hn : 0 < n) (S : ℝ≥0∞) {τ : Fin n → ℝ≥0∞}
    (htop : ∀ i : Fin n, τ i = ⊤) :
    equilTime hn S τ = ⊤ := by
  rw [eq_top_iff, le_equilTime_iff]
  intro j
  rw [equilTerm_apply, Finset.sum_eq_zero (fun i _ ↦ by simp [htop i]), ENNReal.inv_zero,
    ENNReal.top_mul (by positivity)]

/-- Infinitely slow workers (`∀ i, τ i = ⊤`): `largeScaleTimeBound` equals `⊤`. -/
theorem example_infinitely_slow_workers {n : ℕ} (hn : 0 < n) (m : ℕ)
    (delta0 L_minus L_pm eps : ℝ) {τ : Fin n → ℝ≥0∞} (htop : ∀ i : Fin n, τ i = ⊤) :
    largeScaleTimeBound hn m delta0 L_minus L_pm eps τ = ⊤ := by
  rw [largeScaleTimeBound_def, equilTime_eq_top_of_all_top hn (m : ℝ≥0∞) htop,
    ENNReal.mul_top (by norm_num), top_add]

/-- Extremely slow workers (`τ k ≥ B` for `k ≥ j_B`, with `B ≥ t(m, j_B)`): `equilTime` for any
`S ≤ m` ignores all workers past `j_B`. -/
theorem equilTime_eq_prefix_of_slow_tail {n j_B : ℕ} (hn : 0 < n) (hj_pos : 0 < j_B)
    (hj_le : j_B ≤ n) {m S : ℝ} (hSm : S ≤ m) {B : ℝ≥0∞} {τ : Fin n → ℝ≥0∞}
    (hfin : ∀ i : Fin j_B, τ ⟨i.1, i.2.trans_le hj_le⟩ ≠ ⊤)
    (hB : (∑ i : Fin j_B, (τ ⟨i.1, i.2.trans_le hj_le⟩)⁻¹)⁻¹ *
      (ENNReal.ofReal m + (j_B : ℝ≥0∞)) ≤ B)
    (hslow : ∀ k : Fin n, j_B ≤ k.1 → B ≤ τ k) :
    equilTime hn (ENNReal.ofReal S) τ =
      equilTime hj_pos (ENNReal.ofReal S) (fun i : Fin j_B ↦ τ ⟨i.1, i.2.trans_le hj_le⟩) := by
  let τp : Fin j_B → ℝ≥0∞ := fun i ↦ τ ⟨i.1, i.2.trans_le hj_le⟩
  have hprefix_eq : ∀ j : Fin j_B,
      equilTerm (ENNReal.ofReal S) τ ⟨j.1, j.2.trans_le hj_le⟩ =
        equilTerm (ENNReal.ofReal S) τp j := by
    intro j
    rw [equilTerm_apply, equilTerm_apply]
    congr 2
    exact sum_Iic_prefix hj_le (fun i ↦ (τ i)⁻¹) j
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_equilTerm_eq_equilTime hj_pos (ENNReal.ofReal S) τp
    rw [← hj, ← hprefix_eq j]
    exact equilTime_le_equilTerm hn _ _ ⟨j.1, j.2.trans_le hj_le⟩
  · rw [le_equilTime_iff]
    intro k
    by_cases hk : k.1 < j_B
    · rw [show k = ⟨k.1, hk.trans_le hj_le⟩ from rfl, hprefix_eq ⟨k.1, hk⟩]
      exact equilTime_le_equilTerm hj_pos _ _ ⟨k.1, hk⟩
    · push Not at hk
      let jbIdx : Fin j_B := ⟨j_B - 1, Nat.sub_lt hj_pos Nat.one_pos⟩
      refine (equilTime_le_equilTerm hj_pos (ENNReal.ofReal S) τp jbIdx).trans ?_
      have hjb_Iic : Finset.Iic jbIdx = Finset.univ := by
        ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, jbIdx]; omega
      have hjb_add : ((jbIdx.1 : ℝ≥0∞) + 1) = (j_B : ℝ≥0∞) := by
        have : jbIdx.1 + 1 = j_B := Nat.sub_add_cancel hj_pos
        exact_mod_cast this
      rw [equilTerm_apply, hjb_Iic, hjb_add]
      set R₀ : ℝ≥0∞ := ∑ i : Fin j_B, (τp i)⁻¹
      have hR₀_pos : 0 < R₀ := by
        have hmem : jbIdx ∈ (Finset.univ : Finset (Fin j_B)) := Finset.mem_univ _
        exact lt_of_lt_of_le (ENNReal.inv_pos.2 (hfin jbIdx))
          (Finset.single_le_sum (f := fun i : Fin j_B ↦ (τp i)⁻¹) (fun _ _ ↦ zero_le) hmem)
      by_cases hR₀_top : R₀ = ⊤
      · rw [hR₀_top, ENNReal.inv_top, zero_mul]; exact zero_le
      · have hB_pos : 0 < B := by
          refine lt_of_lt_of_le ?_ hB
          have hj_cast_pos : 0 < (j_B : ℝ≥0∞) := Nat.cast_pos.2 hj_pos
          exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hR₀_top)
            (ne_of_gt (lt_of_lt_of_le hj_cast_pos le_add_self))
        let headSet : Finset (Fin n) := (Finset.Iic k).filter (fun i : Fin n ↦ i.1 < j_B)
        let tailSet : Finset (Fin n) := (Finset.Iic k).filter (fun i : Fin n ↦ ¬ i.1 < j_B)
        have hsplit : ∑ i ∈ Finset.Iic k, (τ i)⁻¹ =
            (∑ i ∈ headSet, (τ i)⁻¹) + ∑ i ∈ tailSet, (τ i)⁻¹ :=
          (Finset.sum_filter_add_sum_filter_not (Finset.Iic k) (fun i : Fin n ↦ i.1 < j_B)
            (fun i ↦ (τ i)⁻¹)).symm
        have hhead_eq : ∑ i ∈ headSet, (τ i)⁻¹ = R₀ := by
          refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.1 hi).2⟩ : Fin j_B))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
            (fun i _ ↦ ⟨⟨i.1, i.2.trans_le hj_le⟩,
              Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (Fin.le_def.2 (le_of_lt (i.2.trans_le hk))),
                i.2⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        have htail_card : tailSet.card = k.1 + 1 - j_B := by
          have hcard_Iic : (Finset.Iic k).card = k.1 + 1 := Fin.card_Iic k
          have hhead_card : headSet.card = j_B := by
            have hb : headSet.card = (Finset.univ : Finset (Fin j_B)).card :=
              Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.1 hi).2⟩ : Fin j_B))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
                (fun i _ ↦ ⟨⟨i.1, i.2.trans_le hj_le⟩,
                  Finset.mem_filter.2
                    ⟨Finset.mem_Iic.2 (Fin.le_def.2 (le_of_lt (i.2.trans_le hk))), i.2⟩, rfl⟩)
            simpa using hb
          have htot := Finset.card_filter_add_card_filter_not
            (s := Finset.Iic k) (fun i : Fin n ↦ i.1 < j_B)
          change headSet.card + tailSet.card = (Finset.Iic k).card at htot
          omega
        have htail_le : ∑ i ∈ tailSet, (τ i)⁻¹ ≤ ((k.1 + 1 - j_B : ℕ) : ℝ≥0∞) * B⁻¹ := by
          calc ∑ i ∈ tailSet, (τ i)⁻¹
              ≤ ∑ _i ∈ tailSet, B⁻¹ :=
                Finset.sum_le_sum fun i hi ↦
                  ENNReal.inv_le_inv.2 (hslow i (not_lt.1 (Finset.mem_filter.1 hi).2))
            _ = ((k.1 + 1 - j_B : ℕ) : ℝ≥0∞) * B⁻¹ := by
                rw [Finset.sum_const, htail_card, nsmul_eq_mul]
        set t₀ : ℝ≥0∞ := R₀⁻¹ * (ENNReal.ofReal S + (j_B : ℝ≥0∞))
        have ht₀_le_B : t₀ ≤ B := by
          refine (?_ : t₀ ≤ R₀⁻¹ * (ENNReal.ofReal m + (j_B : ℝ≥0∞))).trans hB
          have hof : ENNReal.ofReal S ≤ ENNReal.ofReal m := ENNReal.ofReal_le_ofReal hSm
          dsimp [t₀]
          gcongr
        rw [equilTerm_apply, hsplit, hhead_eq]
        set Rt : ℝ≥0∞ := ∑ i ∈ tailSet, (τ i)⁻¹
        have hRt_lt_top : Rt < ⊤ :=
          lt_of_le_of_lt htail_le
            (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.inv_lt_top.2 hB_pos))
        have hsum_ne_zero : R₀ + Rt ≠ 0 := ne_of_gt (lt_of_lt_of_le hR₀_pos le_self_add)
        have hsum_ne_top : R₀ + Rt ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hR₀_top, hRt_lt_top.ne⟩
        have hmul_le : (R₀ + Rt) * t₀ ≤ ENNReal.ofReal S + ((k.1 : ℝ≥0∞) + 1) := by
          rw [add_mul]
          have h1 : R₀ * t₀ = ENNReal.ofReal S + (j_B : ℝ≥0∞) := by
            dsimp [t₀]
            rw [← mul_assoc, ENNReal.mul_inv_cancel hR₀_pos.ne' hR₀_top, one_mul]
          have h2 : Rt * t₀ ≤ ((k.1 + 1 - j_B : ℕ) : ℝ≥0∞) := by
            calc Rt * t₀ ≤ (((k.1 + 1 - j_B : ℕ) : ℝ≥0∞) * B⁻¹) * B := by gcongr
              _ ≤ ((k.1 + 1 - j_B : ℕ) : ℝ≥0∞) * 1 := by
                  rw [mul_assoc]
                  have hinvB : B⁻¹ * B ≤ 1 := by
                    rcases eq_or_ne B ⊤ with rfl | hB_top
                    · simp
                    · rw [ENNReal.inv_mul_cancel hB_pos.ne' hB_top]
                  gcongr
              _ = ((k.1 + 1 - j_B : ℕ) : ℝ≥0∞) := mul_one _
          have hnat : (j_B : ℝ≥0∞) + ((k.1 + 1 - j_B : ℕ) : ℝ≥0∞) = (k.1 : ℝ≥0∞) + 1 := by
            have : j_B + (k.1 + 1 - j_B) = k.1 + 1 := by omega
            exact_mod_cast this
          calc R₀ * t₀ + Rt * t₀
              ≤ (ENNReal.ofReal S + (j_B : ℝ≥0∞)) + ((k.1 + 1 - j_B : ℕ) : ℝ≥0∞) :=
                add_le_add (le_of_eq h1) h2
            _ = ENNReal.ofReal S + ((k.1 : ℝ≥0∞) + 1) := by rw [add_assoc, hnat]
        calc t₀ = ((R₀ + Rt)⁻¹ * (R₀ + Rt)) * t₀ := by
              rw [ENNReal.inv_mul_cancel hsum_ne_zero hsum_ne_top, one_mul]
          _ = (R₀ + Rt)⁻¹ * ((R₀ + Rt) * t₀) := by rw [mul_assoc]
          _ ≤ (R₀ + Rt)⁻¹ * (ENNReal.ofReal S + ((k.1 : ℝ≥0∞) + 1)) := by gcongr

/-- Extremely slow workers (`τ k ≥ B` for `k ≥ j_B`, with `B ≥ t(m, j_B)`): `largeScaleTimeBound`
equals the `j_B`-worker bound, completely ignoring workers `k ≥ j_B`. -/
theorem example_extremely_slow_workers {n j_B : ℕ} (hn : 0 < n) (hj_pos : 0 < j_B)
    (hj_le : j_B ≤ n) (m : ℕ) (delta0 L_minus L_pm eps : ℝ) {B : ℝ≥0∞} {τ : Fin n → ℝ≥0∞}
    (hfin : ∀ i : Fin j_B, τ ⟨i.1, i.2.trans_le hj_le⟩ ≠ ⊤)
    (hB : (∑ i : Fin j_B, (τ ⟨i.1, i.2.trans_le hj_le⟩)⁻¹)⁻¹ *
      ((m : ℝ≥0∞) + (j_B : ℝ≥0∞)) ≤ B)
    (hslow : ∀ k : Fin n, j_B ≤ k.1 → B ≤ τ k) :
    largeScaleTimeBound hn m delta0 L_minus L_pm eps τ =
      largeScaleTimeBound hj_pos m delta0 L_minus L_pm eps
        (fun i : Fin j_B ↦ τ ⟨i.1, i.2.trans_le hj_le⟩) := by
  have hm_ofReal : ENNReal.ofReal (m : ℝ) = (m : ℝ≥0∞) := ENNReal.ofReal_natCast m
  have hB' : (∑ i : Fin j_B, (τ ⟨i.1, i.2.trans_le hj_le⟩)⁻¹)⁻¹ *
      (ENNReal.ofReal (m : ℝ) + (j_B : ℝ≥0∞)) ≤ B := by rwa [hm_ofReal]
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (m : ℝ) := Real.sqrt_sq (by positivity)
  rw [largeScaleTimeBound_def, largeScaleTimeBound_def, ← hm_ofReal,
    equilTime_eq_prefix_of_slow_tail hn hj_pos hj_le le_rfl hfin hB' hslow,
    equilTime_eq_prefix_of_slow_tail hn hj_pos hj_le hsqrt_le hfin hB' hslow]

/-- Large-scale regime scaling in `ℝ≥0∞`: when `n ≤ √m` (`0 < m`),
`equilTime hn √m τ ≤ (2 / √m) * equilTime hn m τ`. -/
theorem equilTime_sqrt_le_two_div_sqrt_mul {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : (n : ℝ) ≤ Real.sqrt (m : ℝ)) (τ : Fin n → ℝ≥0∞) :
    equilTime hn (ENNReal.ofReal (Real.sqrt (m : ℝ))) τ ≤
      ENNReal.ofReal (2 / Real.sqrt (m : ℝ)) * equilTime hn (m : ℝ≥0∞) τ := by
  obtain ⟨j, hj⟩ := exists_equilTerm_eq_equilTime hn (m : ℝ≥0∞) τ
  rw [← hj]
  refine (equilTime_le_equilTerm hn _ τ j).trans ?_
  rw [equilTerm_apply, equilTerm_apply, mul_comm (ENNReal.ofReal (2 / Real.sqrt (m : ℝ))),
    mul_assoc]
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  have hj_le : ((j.1 : ℝ) + 1) ≤ Real.sqrt (m : ℝ) := by
    have : j.1 + 1 ≤ n := j.2
    exact (show ((j.1 : ℝ) + 1) ≤ (n : ℝ) by exact_mod_cast this).trans hlarge
  have hreal : Real.sqrt (m : ℝ) + ((j.1 : ℝ) + 1) ≤
      ((m : ℝ) + ((j.1 : ℝ) + 1)) * (2 / Real.sqrt (m : ℝ)) := by
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hprod : (Real.sqrt (m : ℝ) + ((j.1 : ℝ) + 1)) * Real.sqrt (m : ℝ) ≤
        ((m : ℝ) + ((j.1 : ℝ) + 1)) * 2 := by
      nlinarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
    calc Real.sqrt (m : ℝ) + ((j.1 : ℝ) + 1)
        = (Real.sqrt (m : ℝ) + ((j.1 : ℝ) + 1)) * Real.sqrt (m : ℝ) / Real.sqrt (m : ℝ) := by
          field_simp [hsm_pos.ne']
      _ ≤ ((m : ℝ) + ((j.1 : ℝ) + 1)) * 2 / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_right hprod hsm_pos.le
      _ = ((m : ℝ) + ((j.1 : ℝ) + 1)) * (2 / Real.sqrt (m : ℝ)) := by ring
  have h1 : ENNReal.ofReal (Real.sqrt (m : ℝ)) + ((j.1 : ℝ≥0∞) + 1) =
      ENNReal.ofReal (Real.sqrt (m : ℝ) + ((j.1 : ℝ) + 1)) := by
    rw [ENNReal.ofReal_add hsm_pos.le (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg j.1) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  have h2 : ((m : ℝ≥0∞) + ((j.1 : ℝ≥0∞) + 1)) * ENNReal.ofReal (2 / Real.sqrt (m : ℝ)) =
      ENNReal.ofReal (((m : ℝ) + ((j.1 : ℝ) + 1)) * (2 / Real.sqrt (m : ℝ))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg m) (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg j.1) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hle_enn : ENNReal.ofReal (Real.sqrt (m : ℝ)) + ((j.1 : ℝ≥0∞) + 1) ≤
      ((m : ℝ≥0∞) + ((j.1 : ℝ≥0∞) + 1)) * ENNReal.ofReal (2 / Real.sqrt (m : ℝ)) := by
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal hreal
  gcongr

/-- Large-scale regime scaling in `ℝ`: when `n ≤ √m` (`0 < m`) and `∀ i, 0 < τ i`,
`equilTimeReal hn √m τ ≤ (2 / √m) * equilTimeReal hn m τ`. -/
theorem equilTimeReal_sqrt_le_two_div_sqrt_mul {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : (n : ℝ) ≤ Real.sqrt (m : ℝ)) {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i) :
    equilTimeReal hn (Real.sqrt (m : ℝ)) τ ≤
      (2 / Real.sqrt (m : ℝ)) * equilTimeReal hn (m : ℝ) τ := by
  obtain ⟨j, hj⟩ := exists_equilTermReal_eq_equilTimeReal hn (m : ℝ) τ
  rw [← hj]
  refine (equilTimeReal_le_equilTermReal hn _ τ j).trans ?_
  rw [equilTermReal_apply, equilTermReal_apply, ← mul_assoc,
    mul_comm (2 / Real.sqrt (m : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sum_Iic_inv_pos hτ j).le)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  have hj_le : ((j.1 : ℝ) + 1) ≤ Real.sqrt (m : ℝ) := by
    have : j.1 + 1 ≤ n := j.2
    exact (show ((j.1 : ℝ) + 1) ≤ (n : ℝ) by exact_mod_cast this).trans hlarge
  have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hprod : (Real.sqrt (m : ℝ) + ((j.1 : ℝ) + 1)) * Real.sqrt (m : ℝ) ≤
      2 * ((m : ℝ) + ((j.1 : ℝ) + 1)) := by
    nlinarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
  calc Real.sqrt (m : ℝ) + ((j.1 : ℝ) + 1)
      = (Real.sqrt (m : ℝ) + ((j.1 : ℝ) + 1)) * Real.sqrt (m : ℝ) / Real.sqrt (m : ℝ) := by
        field_simp [hsm_pos.ne']
    _ ≤ 2 * ((m : ℝ) + ((j.1 : ℝ) + 1)) / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right hprod hsm_pos.le
    _ = 2 / Real.sqrt (m : ℝ) * ((m : ℝ) + ((j.1 : ℝ) + 1)) := by ring

end ExamplesAndLargeScale

end Papers.arxiv_2405_15545
