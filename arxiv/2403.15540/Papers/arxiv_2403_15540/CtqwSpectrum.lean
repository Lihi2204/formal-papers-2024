module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15540.SymmetricSubspace

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact CTQW Secular Equation and Spectral Decomposition (`arXiv:2403.15540`)

This module formalizes Appendix A (Eqs. A1–A9) of the paper: the secular equation for the
rank-one perturbation `hadamardHamiltonian n α` of `α (∑_i Z_i)` on the `(n + 1)`-dimensional
symmetric subspace `H_s`, the strict interlacing of its `n + 1` real eigenvalues
`λ_0 > n > λ_1 > n - 2 > ... > λ_n > -n`, the explicit orthonormal eigenbasis
`{ctqwEigenstate n α j}` of `H(α) = α H_x + H_0` on `H_s`, and the resulting exact spectral
expansion of the CTQW transition amplitude `⟨0^n | exp(-i H(α) t) | +^n⟩` and Parseval identities.

## Main definitions

- `secularFn`: the secular function `f(x) = ∑_{k=0}^n P_k / (x - (n - 2k))` (Eq. A9).
- `secularRoot`: the `n + 1` strictly ordered roots `λ_0 > n > λ_1 > n - 2 > ... > λ_n > -n`
  solving `secularFn n λ_j = α`.
- `secularNormSq`: squared normalization `N_j^2 = ∑_{k=0}^n P_k / (λ_j - (n - 2k))^2`.
- `hadamardEigenvec`: unit eigenvectors of `hadamardHamiltonian n α` in `ℂ^{n+1}`.
- `ctqwEigenstate`: lifted orthonormal eigenstates of `ctqwHamiltonian n (zeroBitString n) α` in
  `H_s`, with sign convention `⟨+^n | ψ_+⟩ > 0` and `⟨+^n | ψ_-⟩ > 0`.

## Main results

- `secularFn_secularRoot`, `secularRoot_zero_gt`, `secularRoot_succ_mem`, `secularRoot_strictAnti`:
  existence, interlacing, and strict ordering of all `n + 1` secular roots.
- `ctqwHamiltonian_ctqwEigenstate`, `orthonormal_ctqwEigenstate`: exact eigenpairs and
  orthonormality on `H_s`.
- `ctqwAmplitude_spectral_expansion`: exact spectral sum for
  `⟨0^n | ctqwState n (zeroBitString n) α t⟩`.
- `sum_norm_sq_inner_plusState_ctqwEigenstate`, `sum_norm_sq_inner_ket_zero_ctqwEigenstate`:
  Parseval identities on `H_s`.
-/

public section

namespace Papers.arxiv_2403_15540

open Matrix Finset

/-! ### Secular function, monotonicity, and strict root interlacing (Appendix A, Eq. A9) -/

/-- The secular function `f(x) = ∑_{k=0}^n P_k / (x - (n - 2k))` (Appendix A, Eq. A9). -/
noncomputable def secularFn (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), binomProb n k.val / (x - ((n : ℝ) - 2 * (k.val : ℝ)))

/-- Formula for `secularFn`. -/
lemma secularFn_eq (n : ℕ) (x : ℝ) :
    secularFn n x =
      ∑ k : Fin (n + 1), binomProb n k.val / (x - ((n : ℝ) - 2 * (k.val : ℝ))) := by rfl

/-- Squared normalization `∑_{k=0}^n P_k / (x - (n - 2k))^2` of an unnormalized secular
eigenvector. -/
noncomputable def secularNormSq (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), binomProb n k.val / (x - ((n : ℝ) - 2 * (k.val : ℝ))) ^ 2

/-- Formula for `secularNormSq`. -/
lemma secularNormSq_eq (n : ℕ) (x : ℝ) :
    secularNormSq n x =
      ∑ k : Fin (n + 1), binomProb n k.val / (x - ((n : ℝ) - 2 * (k.val : ℝ))) ^ 2 := by rfl

/-- `secularNormSq n x > 0` whenever `x` avoids all poles `n - 2k`. -/
theorem secularNormSq_pos {n : ℕ} {x : ℝ}
    (hx : ∀ k : Fin (n + 1), x ≠ (n : ℝ) - 2 * (k.val : ℝ)) :
    0 < secularNormSq n x := by
  rw [secularNormSq_eq]
  refine Finset.sum_pos (fun k _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩
  have hp : 0 < binomProb n k.val := binomProb_pos (Nat.lt_succ_iff.mp k.isLt)
  have hne : x - ((n : ℝ) - 2 * (k.val : ℝ)) ≠ 0 := sub_ne_zero.mpr (hx k)
  exact div_pos hp (sq_pos_of_ne_zero hne)

/-- `secularFn n` is continuous on any set avoiding all poles `n - 2k`. -/
lemma continuousOn_secularFn {n : ℕ} {s : Set ℝ}
    (hs : ∀ x ∈ s, ∀ k : Fin (n + 1), x ≠ (n : ℝ) - 2 * (k.val : ℝ)) :
    ContinuousOn (secularFn n) s := by
  have heq : secularFn n = fun x : ℝ ↦
      ∑ k : Fin (n + 1), binomProb n k.val / (x - ((n : ℝ) - 2 * (k.val : ℝ))) :=
    funext (secularFn_eq n)
  rw [heq]
  have hsum : ∀ (t : Finset (Fin (n + 1))),
      ContinuousOn
        (fun x : ℝ ↦ ∑ k ∈ t, binomProb n k.val / (x - ((n : ℝ) - 2 * (k.val : ℝ)))) s := by
    intro t
    induction t using Finset.induction with
    | empty => simp [continuousOn_const]
    | insert a t ha ih =>
      have hterm : ContinuousOn
          (fun x : ℝ ↦ binomProb n a.val / (x - ((n : ℝ) - 2 * (a.val : ℝ)))) s :=
        ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
          fun x hx ↦ sub_ne_zero.mpr (hs x hx a)
      have heq' : (fun x : ℝ ↦ ∑ k ∈ insert a t,
            binomProb n k.val / (x - ((n : ℝ) - 2 * (k.val : ℝ)))) =
          fun x : ℝ ↦ binomProb n a.val / (x - ((n : ℝ) - 2 * (a.val : ℝ))) +
            ∑ k ∈ t, binomProb n k.val / (x - ((n : ℝ) - 2 * (k.val : ℝ))) := by
        funext x; exact Finset.sum_insert ha
      rw [heq']
      exact hterm.add ih
  exact hsum Finset.univ

/-- `secularFn n` is strictly decreasing on `(n, ∞)`. -/
theorem secularFn_strictAntiOn_Ioi (n : ℕ) :
    StrictAntiOn (secularFn n) (Set.Ioi (n : ℝ)) := by
  intro x hx y hy hxy
  rw [secularFn_eq, secularFn_eq]
  refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) fun k _ ↦ ?_
  have hp : 0 < binomProb n k.val := binomProb_pos (Nat.lt_succ_iff.mp k.isLt)
  have hdx : 0 < x - ((n : ℝ) - 2 * (k.val : ℝ)) := by
    have hk : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    linarith [Set.mem_Ioi.mp hx]
  have hlt : x - ((n : ℝ) - 2 * (k.val : ℝ)) < y - ((n : ℝ) - 2 * (k.val : ℝ)) := by linarith
  exact div_lt_div_of_pos_left hp hdx hlt

/-- `secularFn n` is strictly decreasing on each open interval `(n - 2(j+1), n - 2j)`. -/
theorem secularFn_strictAntiOn_Ioo (n : ℕ) (j : Fin n) :
    StrictAntiOn (secularFn n)
      (Set.Ioo ((n : ℝ) - 2 * ((j.val + 1 : ℕ) : ℝ)) ((n : ℝ) - 2 * (j.val : ℝ))) := by
  intro x hx y hy hxy
  rw [secularFn_eq, secularFn_eq]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  have hp : 0 < binomProb n k.val := binomProb_pos (Nat.lt_succ_iff.mp k.isLt)
  rcases le_or_gt k.val j.val with hkj | hkj
  · have hkr : (k.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hkj
    have hdy : y - ((n : ℝ) - 2 * (k.val : ℝ)) < 0 := by linarith [hy.2]
    have hdx : x - ((n : ℝ) - 2 * (k.val : ℝ)) < y - ((n : ℝ) - 2 * (k.val : ℝ)) := by linarith
    have hpos1 : 0 < ((n : ℝ) - 2 * (k.val : ℝ)) - y := by linarith
    have hlt1 : ((n : ℝ) - 2 * (k.val : ℝ)) - y < ((n : ℝ) - 2 * (k.val : ℝ)) - x := by linarith
    have hdiv := div_lt_div_of_pos_left hp hpos1 hlt1
    have hr1 : binomProb n k.val / (y - ((n : ℝ) - 2 * (k.val : ℝ))) =
        -(binomProb n k.val / (((n : ℝ) - 2 * (k.val : ℝ)) - y)) := by
      rw [← div_neg]; congr 1; ring
    have hr2 : binomProb n k.val / (x - ((n : ℝ) - 2 * (k.val : ℝ))) =
        -(binomProb n k.val / (((n : ℝ) - 2 * (k.val : ℝ)) - x)) := by
      rw [← div_neg]; congr 1; ring
    linarith
  · have hkr : ((j.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hkj
    have hdx : 0 < x - ((n : ℝ) - 2 * (k.val : ℝ)) := by linarith [hx.1]
    have hlt : x - ((n : ℝ) - 2 * (k.val : ℝ)) < y - ((n : ℝ) - 2 * (k.val : ℝ)) := by linarith
    exact div_lt_div_of_pos_left hp hdx hlt

private lemma sum_binomProb_fin (n : ℕ) : ∑ k : Fin (n + 1), binomProb n k.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (binomProb n) (n + 1)]
  exact sum_binomProb n

/-- Existence of a unique root of `secularFn n x = α` in `(n, ∞)` for `α > 0`. -/
theorem exists_secularRoot_zero (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ x : ℝ, (n : ℝ) < x ∧ secularFn n x = α := by
  let p0 := binomProb n 0
  have hp0 : 0 < p0 := binomProb_pos (Nat.zero_le n)
  have hp0_le : p0 ≤ 1 := by
    have hsum := sum_binomProb_fin n
    have hle : p0 ≤ ∑ k : Fin (n + 1), binomProb n k.val :=
      Finset.single_le_sum (f := fun k : Fin (n + 1) ↦ binomProb n k.val)
        (fun k _ ↦ binomProb_nonneg n k.val) (Finset.mem_univ 0)
    linarith
  let a : ℝ := (n : ℝ) + p0 / (2 * α)
  let b : ℝ := (n : ℝ) + 2 / α
  have hab : a ≤ b := by
    have h1 : p0 / (2 * α) ≤ 1 / (2 * α) := div_le_div_of_nonneg_right hp0_le (by positivity)
    have h2 : 1 / (2 * α) ≤ 2 / α := by
      rw [div_le_div_iff₀ (by positivity) hα]; linarith
    simp only [a, b]; linarith
  have hfa : α < secularFn n a := by
    rw [secularFn_eq]
    have hterm0 : binomProb n 0 / (a - ((n : ℝ) - 2 * ((0 : Fin (n + 1)).val : ℝ))) = 2 * α := by
      have hsub : a - ((n : ℝ) - 2 * ((0 : Fin (n + 1)).val : ℝ)) = p0 / (2 * α) := by
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, a]; ring
      rw [hsub]
      have hne : p0 ≠ 0 := hp0.ne'
      change p0 / (p0 / (2 * α)) = 2 * α
      field_simp [hne, hα.ne']
    have hle : binomProb n 0 / (a - ((n : ℝ) - 2 * ((0 : Fin (n + 1)).val : ℝ))) ≤
        ∑ k : Fin (n + 1), binomProb n k.val / (a - ((n : ℝ) - 2 * (k.val : ℝ))) := by
      refine Finset.single_le_sum
        (f := fun k : Fin (n + 1) ↦ binomProb n k.val / (a - ((n : ℝ) - 2 * (k.val : ℝ))))
        (fun k _ ↦ ?_) (Finset.mem_univ (0 : Fin (n + 1)))
      have hden : 0 < a - ((n : ℝ) - 2 * (k.val : ℝ)) := by
        have : 0 < p0 / (2 * α) := by positivity
        have : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
        simp only [a]; linarith
      exact div_nonneg (binomProb_nonneg n k.val) hden.le
    linarith
  have hfb : secularFn n b ≤ α / 2 := by
    rw [secularFn_eq]
    have hterm : ∀ k : Fin (n + 1),
        binomProb n k.val / (b - ((n : ℝ) - 2 * (k.val : ℝ))) ≤ (α / 2) * binomProb n k.val := by
      intro k
      have hden : 2 / α ≤ b - ((n : ℝ) - 2 * (k.val : ℝ)) := by
        have : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
        simp only [b]; linarith
      calc
        binomProb n k.val / (b - ((n : ℝ) - 2 * (k.val : ℝ)))
            ≤ binomProb n k.val / (2 / α) :=
              div_le_div_of_nonneg_left (binomProb_nonneg n k.val) (by positivity) hden
        _ = (α / 2) * binomProb n k.val := by field_simp [hα.ne']
    calc
      ∑ k : Fin (n + 1), binomProb n k.val / (b - ((n : ℝ) - 2 * (k.val : ℝ)))
          ≤ ∑ k : Fin (n + 1), (α / 2) * binomProb n k.val :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (α / 2) * ∑ k : Fin (n + 1), binomProb n k.val := (Finset.mul_sum _ _ _).symm
      _ = α / 2 := by rw [sum_binomProb_fin, mul_one]
  have hcont : ContinuousOn (secularFn n) (Set.Icc a b) := by
    refine continuousOn_secularFn fun x hx k ↦ ?_
    have ha_gt : (n : ℝ) < a := by
      have : 0 < p0 / (2 * α) := by positivity
      simp only [a]; linarith
    have hk : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    linarith [hx.1]
  have hmem : α ∈ Set.Icc (secularFn n b) (secularFn n a) := ⟨by linarith, hfa.le⟩
  rcases intermediate_value_Icc' hab hcont hmem with ⟨x, hxIcc, hfx⟩
  have hx_gt : (n : ℝ) < x := by
    have : 0 < p0 / (2 * α) := by positivity
    linarith [hxIcc.1]
  exact ⟨x, hx_gt, hfx⟩

/-- Existence of a root of `secularFn n x = α` in `(n - 2(j+1), n - 2j)` for each `j : Fin n`. -/
theorem exists_secularRoot_succ (n : ℕ) {α : ℝ} (hα : 0 < α) (j : Fin n) :
    ∃ x : ℝ,
      x ∈ Set.Ioo ((n : ℝ) - 2 * ((j.val + 1 : ℕ) : ℝ)) ((n : ℝ) - 2 * (j.val : ℝ)) ∧
      secularFn n x = α := by
  let L : ℝ := (n : ℝ) - 2 * ((j.val + 1 : ℕ) : ℝ)
  let R : ℝ := (n : ℝ) - 2 * (j.val : ℝ)
  have hRL : R - L = 2 := by simp only [L, R]; push_cast; ring
  have hpL : 0 < binomProb n (j.val + 1) := binomProb_pos (Nat.succ_le_of_lt j.isLt)
  have hpR : 0 < binomProb n j.val := binomProb_pos j.isLt.le
  let εL : ℝ := min (1 / 2) (binomProb n (j.val + 1) / (2 * (α + 1)))
  let εR : ℝ := min (1 / 2) (binomProb n j.val / 2)
  have hεL_pos : 0 < εL := lt_min (by norm_num) (by positivity)
  have hεR_pos : 0 < εR := lt_min (by norm_num) (by positivity)
  have hεL_le : εL ≤ 1 / 2 := min_le_left _ _
  have hεR_le : εR ≤ 1 / 2 := min_le_left _ _
  let a : ℝ := L + εL
  let b : ℝ := R - εR
  have hab : a ≤ b := by simp only [a, b]; linarith [hRL, hεL_le, hεR_le]
  have hfa : α < secularFn n a := by
    rw [secularFn_eq]
    let j1 : Fin (n + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin (n + 1) ↦ binomProb n k.val / (a - ((n : ℝ) - 2 * (k.val : ℝ))))
      (Finset.mem_univ j1)
    rw [← hsplit]
    have hmain : 2 * (α + 1) ≤ binomProb n j1.val / (a - ((n : ℝ) - 2 * (j1.val : ℝ))) := by
      have hden : a - ((n : ℝ) - 2 * (j1.val : ℝ)) = εL := by
        simp only [a, L, j1]; ring
      rw [hden]
      have hε : εL ≤ binomProb n (j.val + 1) / (2 * (α + 1)) := min_le_right _ _
      rw [le_div_iff₀ hεL_pos]
      have hmul := mul_le_mul_of_nonneg_left hε (show (0 : ℝ) ≤ 2 * (α + 1) by positivity)
      have hcancel : 2 * (α + 1) * (binomProb n (j.val + 1) / (2 * (α + 1))) =
          binomProb n (j.val + 1) := by
        field_simp [show (2 : ℝ) * (α + 1) ≠ 0 by positivity]
      simp only [j1]; linarith
    have hrest : -1 ≤ ∑ k ∈ Finset.univ.erase j1,
        binomProb n k.val / (a - ((n : ℝ) - 2 * (k.val : ℝ))) := by
      have hterm : ∀ k ∈ Finset.univ.erase j1,
          -binomProb n k.val ≤ binomProb n k.val / (a - ((n : ℝ) - 2 * (k.val : ℝ))) := by
        intro k hk
        have hkne : k.val ≠ j.val + 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hkr : (k.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hlt
          have hgap : (1 : ℝ) ≤ ((n : ℝ) - 2 * (k.val : ℝ)) - a := by
            simp only [a, L]; push_cast; linarith
          have hdiv : binomProb n k.val / (((n : ℝ) - 2 * (k.val : ℝ)) - a) ≤ binomProb n k.val :=
            div_le_self (binomProb_nonneg n k.val) hgap
          have hneg : binomProb n k.val / (a - ((n : ℝ) - 2 * (k.val : ℝ))) =
              -(binomProb n k.val / (((n : ℝ) - 2 * (k.val : ℝ)) - a)) := by
            rw [← div_neg]; congr 1; ring
          linarith
        · have hkr : ((j.val + 1 : ℕ) : ℝ) < (k.val : ℝ) := by exact_mod_cast hgt
          have hden : 0 < a - ((n : ℝ) - 2 * (k.val : ℝ)) := by
            simp only [a, L]; linarith
          have hnn : 0 ≤ binomProb n k.val / (a - ((n : ℝ) - 2 * (k.val : ℝ))) :=
            div_nonneg (binomProb_nonneg n k.val) hden.le
          linarith [binomProb_nonneg n k.val]
      calc
        -1 = -(∑ k : Fin (n + 1), binomProb n k.val) := by rw [sum_binomProb_fin]
        _ ≤ -(∑ k ∈ Finset.univ.erase j1, binomProb n k.val) := by
              refine neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_)
              intro k _ _; exact binomProb_nonneg n k.val
        _ = ∑ k ∈ Finset.univ.erase j1, (-binomProb n k.val) := by rw [Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum hterm
    linarith
  have hfb : secularFn n b ≤ -1 := by
    rw [secularFn_eq]
    let j0 : Fin (n + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin (n + 1) ↦ binomProb n k.val / (b - ((n : ℝ) - 2 * (k.val : ℝ))))
      (Finset.mem_univ j0)
    rw [← hsplit]
    have hmain : binomProb n j0.val / (b - ((n : ℝ) - 2 * (j0.val : ℝ))) ≤ -2 := by
      have hden : b - ((n : ℝ) - 2 * (j0.val : ℝ)) = -εR := by
        simp only [b, R, j0]; ring
      rw [hden, div_neg]
      have hε : εR ≤ binomProb n j.val / 2 := min_le_right _ _
      have hge : 2 ≤ binomProb n j0.val / εR := by
        rw [le_div_iff₀ hεR_pos]
        simp only [j0]; linarith
      linarith
    have hrest : ∑ k ∈ Finset.univ.erase j0,
        binomProb n k.val / (b - ((n : ℝ) - 2 * (k.val : ℝ))) ≤ 1 := by
      have hterm : ∀ k ∈ Finset.univ.erase j0,
          binomProb n k.val / (b - ((n : ℝ) - 2 * (k.val : ℝ))) ≤ binomProb n k.val := by
        intro k hk
        have hkne : k.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hkr : (k.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hlt
          have hden : b - ((n : ℝ) - 2 * (k.val : ℝ)) < 0 := by simp only [b, R]; linarith
          have hnp : binomProb n k.val / (b - ((n : ℝ) - 2 * (k.val : ℝ))) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos (binomProb_nonneg n k.val) hden.le
          linarith [binomProb_nonneg n k.val]
        · have hkr : ((j.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hgt
          have hden : (1 : ℝ) ≤ b - ((n : ℝ) - 2 * (k.val : ℝ)) := by
            simp only [b, R]; linarith
          exact div_le_self (binomProb_nonneg n k.val) hden
      calc
        ∑ k ∈ Finset.univ.erase j0, binomProb n k.val / (b - ((n : ℝ) - 2 * (k.val : ℝ)))
            ≤ ∑ k ∈ Finset.univ.erase j0, binomProb n k.val := Finset.sum_le_sum hterm
        _ ≤ ∑ k : Fin (n + 1), binomProb n k.val :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun k _ _ ↦ binomProb_nonneg n k.val)
        _ = 1 := sum_binomProb_fin n
    linarith
  have hcont : ContinuousOn (secularFn n) (Set.Icc a b) := by
    refine continuousOn_secularFn fun x hx k ↦ ?_
    have hL : L < x := by simp only [a] at hx; linarith [hx.1]
    have hR : x < R := by simp only [b] at hx; linarith [hx.2]
    rcases le_or_gt k.val j.val with hkj | hkj
    · have hkr : (k.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hkj
      simp only [R] at hR; linarith
    · have hkr : ((j.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hkj
      simp only [L] at hL; linarith
  have hmem : α ∈ Set.Icc (secularFn n b) (secularFn n a) := ⟨by linarith, hfa.le⟩
  rcases intermediate_value_Icc' hab hcont hmem with ⟨x, hxIcc, hfx⟩
  have hL : L < x := by simp only [a] at hxIcc; linarith [hxIcc.1]
  have hR : x < R := by simp only [b] at hxIcc; linarith [hxIcc.2]
  exact ⟨x, ⟨hL, hR⟩, hfx⟩

/-- The `j`-th strictly ordered root `λ_j` of `secularFn n λ = α`
(`λ_0 > n > λ_1 > n - 2 > ...`). -/
noncomputable def secularRoot (n : ℕ) (α : ℝ) (j : Fin (n + 1)) : ℝ :=
  if hα : 0 < α then
    if hj : j.val = 0 then Classical.choose (exists_secularRoot_zero n hα)
    else Classical.choose (exists_secularRoot_succ n hα ⟨j.val - 1, by omega⟩)
  else 0

/-- For `α > 0`, `secularRoot n α 0 > n`. -/
theorem secularRoot_zero_gt (n : ℕ) {α : ℝ} (hα : 0 < α) :
    (n : ℝ) < secularRoot n α 0 := by
  unfold secularRoot
  simp only [hα, ↓reduceDIte, Fin.val_zero]
  exact (Classical.choose_spec (exists_secularRoot_zero n hα)).1

/-- For `α > 0` and `j : Fin n`, `secularRoot n α j.succ ∈ (n - 2(j+1), n - 2j)`. -/
theorem secularRoot_succ_mem (n : ℕ) {α : ℝ} (hα : 0 < α) (j : Fin n) :
    secularRoot n α j.succ ∈
      Set.Ioo ((n : ℝ) - 2 * ((j.val + 1 : ℕ) : ℝ)) ((n : ℝ) - 2 * (j.val : ℝ)) := by
  unfold secularRoot
  have hne : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
  simp only [hα, ↓reduceDIte, hne]
  have hfin : (⟨j.succ.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by simp)
  simpa [hfin] using (Classical.choose_spec (exists_secularRoot_succ n hα j)).1

/-- Every `secularRoot n α j` solves `secularFn n (secularRoot n α j) = α`. -/
theorem secularFn_secularRoot (n : ℕ) {α : ℝ} (hα : 0 < α) (j : Fin (n + 1)) :
    secularFn n (secularRoot n α j) = α := by
  unfold secularRoot
  simp only [hα, ↓reduceDIte]
  split_ifs with hj
  · exact (Classical.choose_spec (exists_secularRoot_zero n hα)).2
  · exact (Classical.choose_spec (exists_secularRoot_succ n hα ⟨j.val - 1, by omega⟩)).2

/-- The secular roots are strictly decreasing: `j < k → λ_k < λ_j`. -/
theorem secularRoot_strictAnti (n : ℕ) {α : ℝ} (hα : 0 < α) :
    StrictAnti (secularRoot n α) := by
  intro j k hjk
  cases k using Fin.cases with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k' =>
    have hk := secularRoot_succ_mem n hα k'
    cases j using Fin.cases with
    | zero =>
      have h0 := secularRoot_zero_gt n hα
      have hk' : (0 : ℝ) ≤ (k'.val : ℝ) := Nat.cast_nonneg _
      linarith [hk.2]
    | succ j' =>
      have hj := secularRoot_succ_mem n hα j'
      have hlt : j'.val + 1 ≤ k'.val := Fin.succ_lt_succ_iff.mp hjk
      have hr : ((j'.val + 1 : ℕ) : ℝ) ≤ (k'.val : ℝ) := by exact_mod_cast hlt
      linarith [hj.1, hk.2]

/-- No secular root coincides with any pole `n - 2k`. -/
theorem secularRoot_ne_diag (n : ℕ) {α : ℝ} (hα : 0 < α) (j k : Fin (n + 1)) :
    secularRoot n α j ≠ (n : ℝ) - 2 * (k.val : ℝ) := by
  cases j using Fin.cases with
  | zero =>
    have h0 := secularRoot_zero_gt n hα
    have hk : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    linarith
  | succ j' =>
    have hj := secularRoot_succ_mem n hα j'
    rcases le_or_gt k.val j'.val with hkj | hkj
    · have hr : (k.val : ℝ) ≤ (j'.val : ℝ) := by exact_mod_cast hkj
      linarith [hj.2]
    · have hr : ((j'.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hkj
      linarith [hj.1]

/-- Uniqueness of the root in `(n, ∞)`: any `x > n` with `secularFn n x = α` equals `λ_0`. -/
theorem eq_secularRoot_zero_of_secularFn_eq (n : ℕ) {α x : ℝ} (hα : 0 < α)
    (hx : (n : ℝ) < x) (hfx : secularFn n x = α) :
    x = secularRoot n α 0 :=
  (secularFn_strictAntiOn_Ioi n).injOn hx (secularRoot_zero_gt n hα)
    (hfx.trans (secularFn_secularRoot n hα 0).symm)

/-! ### Explicit orthonormal eigenbasis and spectral expansion (Appendix A & B) -/

/-- Sign convention `s_j`: `+1` for `j ≠ 1` and `-1` for `j = 1`, ensuring both `|ψ_+⟩` (`j = 0`)
and `|ψ_-⟩` (`j = 1`) have positive inner product with `|h_0⟩ = |+⟩^{⊗ n}` (Appendix B). -/
def eigenSign {n : ℕ} (j : Fin (n + 1)) : ℝ :=
  if j.val = 1 then -1 else 1

/-- Formula for `eigenSign`. -/
lemma eigenSign_eq {n : ℕ} (j : Fin (n + 1)) :
    eigenSign j = if j.val = 1 then -1 else 1 := by rfl

private lemma eigenSign_sq {n : ℕ} (j : Fin (n + 1)) : eigenSign j ^ 2 = 1 := by
  unfold eigenSign; split_ifs <;> norm_num

/-- Normalized eigenvector `v_j ∈ ℂ^{n+1}` of `hadamardHamiltonian n α` corresponding to
eigenvalue `α * secularRoot n α j`. -/
noncomputable def hadamardEigenvec (n : ℕ) (α : ℝ) (j : Fin (n + 1)) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k : Fin (n + 1) ↦
    ((eigenSign j * Real.sqrt (binomProb n k.val) /
      ((secularRoot n α j - ((n : ℝ) - 2 * (k.val : ℝ))) *
        Real.sqrt (secularNormSq n (secularRoot n α j))) : ℝ) : ℂ)

/-- Coordinate formula for `hadamardEigenvec`. -/
lemma hadamardEigenvec_apply (n : ℕ) (α : ℝ) (j k : Fin (n + 1)) :
    (hadamardEigenvec n α j).ofLp k =
      ((eigenSign j * Real.sqrt (binomProb n k.val) /
        ((secularRoot n α j - ((n : ℝ) - 2 * (k.val : ℝ))) *
          Real.sqrt (secularNormSq n (secularRoot n α j))) : ℝ) : ℂ) := by rfl

/-- `hadamardEigenvec n α j` is an eigenvector of `hadamardHamiltonian n α` with eigenvalue
`α * secularRoot n α j`. -/
theorem hadamardHamiltonian_mulVec_eigenvec (n : ℕ) {α : ℝ} (hα : 0 < α) (j : Fin (n + 1)) :
    hadamardHamiltonian n α *ᵥ (hadamardEigenvec n α j).ofLp =
      (((α * secularRoot n α j : ℝ) : ℂ)) • (hadamardEigenvec n α j).ofLp := by
  let lam := secularRoot n α j
  let N := Real.sqrt (secularNormSq n lam)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (secularNormSq_pos (secularRoot_ne_diag n hα j))
  have hdot :
      ∑ k : Fin (n + 1),
          ((Real.sqrt (binomProb n k.val) : ℝ) : ℂ) * (hadamardEigenvec n α j).ofLp k =
        ((eigenSign j * α / N : ℝ) : ℂ) := by
    have hterm : ∀ k : Fin (n + 1),
        ((Real.sqrt (binomProb n k.val) : ℝ) : ℂ) * (hadamardEigenvec n α j).ofLp k =
          (((eigenSign j / N) * (binomProb n k.val / (lam - ((n : ℝ) - 2 * (k.val : ℝ)))) : ℝ) :
            ℂ) := by
      intro k
      rw [hadamardEigenvec_apply, ← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt (binomProb n k.val) * Real.sqrt (binomProb n k.val) =
          binomProb n k.val := Real.mul_self_sqrt (binomProb_nonneg n k.val)
      have hden : lam - ((n : ℝ) - 2 * (k.val : ℝ)) ≠ 0 :=
        sub_ne_zero.mpr (secularRoot_ne_diag n hα j k)
      calc
        Real.sqrt (binomProb n k.val) *
            (eigenSign j * Real.sqrt (binomProb n k.val) /
              ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) * N))
            = eigenSign j * (Real.sqrt (binomProb n k.val) * Real.sqrt (binomProb n k.val)) /
                ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) * N) := by ring
        _ = eigenSign j * binomProb n k.val / ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) * N) := by
              rw [hsq]
        _ = (eigenSign j / N) * (binomProb n k.val / (lam - ((n : ℝ) - 2 * (k.val : ℝ)))) := by
              field_simp [hden, hNpos.ne']
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, ← secularFn_eq]
    rw [show secularFn n lam = α from secularFn_secularRoot n hα j]
    congr 1; ring
  funext i
  simp only [Matrix.mulVec, dotProduct, hadamardHamiltonian_apply, add_mul, Finset.sum_add_distrib,
    Pi.smul_apply, smul_eq_mul]
  have hdiag :
      ∑ k : Fin (n + 1),
          (if i = k then ((α * ((n : ℝ) - 2 * (i.val : ℝ)) : ℝ) : ℂ) else 0) *
            (hadamardEigenvec n α j).ofLp k =
        ((α * ((n : ℝ) - 2 * (i.val : ℝ)) : ℝ) : ℂ) * (hadamardEigenvec n α j).ofLp i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrank1 :
      ∑ k : Fin (n + 1),
          ((Real.sqrt (binomProb n i.val) * Real.sqrt (binomProb n k.val) : ℝ) : ℂ) *
            (hadamardEigenvec n α j).ofLp k =
        ((Real.sqrt (binomProb n i.val) : ℝ) : ℂ) * ((eigenSign j * α / N : ℝ) : ℂ) := by
    have hpull :
        ∑ k : Fin (n + 1),
            ((Real.sqrt (binomProb n i.val) * Real.sqrt (binomProb n k.val) : ℝ) : ℂ) *
              (hadamardEigenvec n α j).ofLp k =
          ((Real.sqrt (binomProb n i.val) : ℝ) : ℂ) *
            ∑ k : Fin (n + 1),
              ((Real.sqrt (binomProb n k.val) : ℝ) : ℂ) * (hadamardEigenvec n α j).ofLp k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.ofReal_mul, mul_assoc]
    rw [hpull, hdot]
  rw [hdiag, hrank1, hadamardEigenvec_apply]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 1
  have hden : lam - ((n : ℝ) - 2 * (i.val : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (secularRoot_ne_diag n hα j i)
  change α * ((n : ℝ) - 2 * (i.val : ℝ)) *
      (eigenSign j * Real.sqrt (binomProb n i.val) / ((lam - ((n : ℝ) - 2 * (i.val : ℝ))) * N)) +
      Real.sqrt (binomProb n i.val) * (eigenSign j * α / N) =
    α * lam *
      (eigenSign j * Real.sqrt (binomProb n i.val) / ((lam - ((n : ℝ) - 2 * (i.val : ℝ))) * N))
  field_simp [hden, hNpos.ne']
  ring

/-- `hadamardHamiltonian n α` is Hermitian. -/
theorem hadamardHamiltonian_isHermitian (n : ℕ) (α : ℝ) :
    (hadamardHamiltonian n α).IsHermitian := by
  ext j k
  by_cases hjk : j = k
  · subst hjk
    simp only [Matrix.conjTranspose_apply, hadamardHamiltonian_apply, ↓reduceIte, star_add,
      Complex.star_def, Complex.conj_ofReal, mul_comm]
  · have hkj : k ≠ j := Ne.symm hjk
    simp only [Matrix.conjTranspose_apply, hadamardHamiltonian_apply, hjk, hkj, ↓reduceIte,
      zero_add, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- The vectors `{hadamardEigenvec n α j}` form an orthonormal basis of `ℂ^{n+1}`. -/
theorem orthonormal_hadamardEigenvec (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Orthonormal ℂ (hadamardEigenvec n α) := by
  rw [orthonormal_iff_ite]
  intro j l
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte]
    rw [PiLp.inner_apply]
    let lam := secularRoot n α j
    have hNsq : 0 < secularNormSq n lam := secularNormSq_pos (secularRoot_ne_diag n hα j)
    have hterm : ∀ k : Fin (n + 1),
        inner ℂ ((hadamardEigenvec n α j).ofLp k) ((hadamardEigenvec n α j).ofLp k) =
          (((binomProb n k.val / (lam - ((n : ℝ) - 2 * (k.val : ℝ))) ^ 2) /
            secularNormSq n lam : ℝ) : ℂ) := by
      intro k
      rw [hadamardEigenvec_apply, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hsq1 : Real.sqrt (binomProb n k.val) * Real.sqrt (binomProb n k.val) =
          binomProb n k.val := Real.mul_self_sqrt (binomProb_nonneg n k.val)
      have hsq2 : Real.sqrt (secularNormSq n lam) * Real.sqrt (secularNormSq n lam) =
          secularNormSq n lam := Real.mul_self_sqrt hNsq.le
      have hden : lam - ((n : ℝ) - 2 * (k.val : ℝ)) ≠ 0 :=
        sub_ne_zero.mpr (secularRoot_ne_diag n hα j k)
      have hs : eigenSign j * eigenSign j = 1 := by
        rw [← sq, eigenSign_sq]
      calc
        (eigenSign j * Real.sqrt (binomProb n k.val) /
            ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) * Real.sqrt (secularNormSq n lam))) *
          (eigenSign j * Real.sqrt (binomProb n k.val) /
            ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) * Real.sqrt (secularNormSq n lam)))
            = ((eigenSign j * eigenSign j) *
                (Real.sqrt (binomProb n k.val) * Real.sqrt (binomProb n k.val))) /
              ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) ^ 2 *
                (Real.sqrt (secularNormSq n lam) * Real.sqrt (secularNormSq n lam))) := by
              rw [div_mul_div_comm]; congr 1 <;> ring
        _ = binomProb n k.val /
              ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) ^ 2 * secularNormSq n lam) := by
              rw [hs, one_mul, hsq1, hsq2]
        _ = (binomProb n k.val / (lam - ((n : ℝ) - 2 * (k.val : ℝ))) ^ 2) /
              secularNormSq n lam := by
              field_simp [hden, hNsq.ne']
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_div, ← secularNormSq_eq,
      div_self hNsq.ne', Complex.ofReal_one]
  · simp only [hjl, ↓reduceIte]
    -- Eigenvectors of a Hermitian matrix for distinct eigenvalues are orthogonal.
    have hadj :
        inner ℂ (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (hadamardHamiltonian n α)
            (hadamardEigenvec n α j)) (hadamardEigenvec n α l) =
        inner ℂ (hadamardEigenvec n α j)
          (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (hadamardHamiltonian n α)
            (hadamardEigenvec n α l)) := by
      have hH := hadamardHamiltonian_isHermitian n α
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hentry : star (hadamardHamiltonian n α y x) = hadamardHamiltonian n α x y := by
        have := congrFun (congrFun hH.eq x) y
        simpa [Matrix.conjTranspose_apply] using this
      rw [← Complex.star_def, hentry]
      ring
    have hj_eig : Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (hadamardHamiltonian n α)
        (hadamardEigenvec n α j) =
        (((α * secularRoot n α j : ℝ) : ℂ)) • hadamardEigenvec n α j := by
      ext k
      rw [Matrix.ofLp_toEuclideanCLM, hadamardHamiltonian_mulVec_eigenvec n hα j]
      rfl
    have hl_eig : Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (hadamardHamiltonian n α)
        (hadamardEigenvec n α l) =
        (((α * secularRoot n α l : ℝ) : ℂ)) • hadamardEigenvec n α l := by
      ext k
      rw [Matrix.ofLp_toEuclideanCLM, hadamardHamiltonian_mulVec_eigenvec n hα l]
      rfl
    rw [hj_eig, hl_eig, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hadj
    have hdiff : (((α * secularRoot n α j - α * secularRoot n α l : ℝ) : ℂ)) *
        inner ℂ (hadamardEigenvec n α j) (hadamardEigenvec n α l) = 0 := by
      rw [Complex.ofReal_sub, sub_mul, sub_eq_zero]
      exact hadj
    have hne : (((α * secularRoot n α j - α * secularRoot n α l : ℝ) : ℂ)) ≠ 0 := by
      rw [ne_eq, Complex.ofReal_eq_zero, sub_eq_zero]
      intro h
      have hroot : secularRoot n α j = secularRoot n α l := mul_left_cancel₀ hα.ne' h
      exact hjl ((secularRoot_strictAnti n hα).injective hroot)
    exact (mul_eq_zero.mp hdiff).resolve_left hne

/-- The `j`-th lifted orthonormal eigenstate `|ψ_j⟩` of `H(α) = α H_x + H_0` on `H_s`. -/
noncomputable def ctqwEigenstate (n : ℕ) (α : ℝ) (j : Fin (n + 1)) : Cslib.Quantum.Qubits n :=
  hadamardEmbed n (hadamardEigenvec n α j)

/-- The highest eigenstate `|ψ_+⟩ = |ψ_0⟩` of `H(α*)` (Section II.A Eq. 3, Appendix B). -/
noncomputable def ctqwEigenstatePlus (n : ℕ) : Cslib.Quantum.Qubits n :=
  ctqwEigenstate n (alphaStar n) 0

/-- Formula for `ctqwEigenstatePlus`. -/
lemma ctqwEigenstatePlus_eq (n : ℕ) :
    ctqwEigenstatePlus n = ctqwEigenstate n (alphaStar n) 0 := by rfl

/-- The second-highest eigenstate `|ψ_-⟩ = |ψ_1⟩` of `H(α*)` (Section II.A Eq. 3, Appendix B). -/
noncomputable def ctqwEigenstateMinus (n : ℕ) : Cslib.Quantum.Qubits n :=
  ctqwEigenstate n (alphaStar n) ⟨min 1 n, by omega⟩

/-- Formula for `ctqwEigenstateMinus`. -/
lemma ctqwEigenstateMinus_eq (n : ℕ) :
    ctqwEigenstateMinus n = ctqwEigenstate n (alphaStar n) ⟨min 1 n, by omega⟩ := by rfl

/-- The lifted eigenstates `{|ψ_j⟩}` are orthonormal. -/
theorem orthonormal_ctqwEigenstate (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Orthonormal ℂ (ctqwEigenstate n α) :=
  (orthonormal_hadamardEigenvec n hα).comp_linearIsometry (hadamardEmbed n)

/-- `H(α) |ψ_j⟩ = (α λ_j) |ψ_j⟩`. -/
theorem ctqwHamiltonian_ctqwEigenstate (n : ℕ) {α : ℝ} (hα : 0 < α) (j : Fin (n + 1)) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (ctqwHamiltonian n (zeroBitString n) α)
      (ctqwEigenstate n α j) =
      (((α * secularRoot n α j : ℝ) : ℂ)) • ctqwEigenstate n α j := by
  rw [ctqwEigenstate, ctqwHamiltonian_hadamardEmbed]
  have heig : Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (hadamardHamiltonian n α)
      (hadamardEigenvec n α j) =
      (((α * secularRoot n α j : ℝ) : ℂ)) • hadamardEigenvec n α j := by
    ext k
    rw [Matrix.ofLp_toEuclideanCLM, hadamardHamiltonian_mulVec_eigenvec n hα j]
    rfl
  rw [heig, map_smul]

/-- Exact overlap `⟨+^n | ψ_j⟩ = s_j √P_0 / ((λ_j - n) N_j)` (Appendix B, Eq. B6). -/
theorem inner_plusState_ctqwEigenstate (n : ℕ) (α : ℝ) (j : Fin (n + 1)) :
    inner ℂ (plusState n) (ctqwEigenstate n α j) =
      ((eigenSign j * Real.sqrt (binomProb n 0) /
        ((secularRoot n α j - (n : ℝ)) *
          Real.sqrt (secularNormSq n (secularRoot n α j))) : ℝ) : ℂ) := by
  rw [ctqwEigenstate, ← hadamardDickeVec_zero, ← hadamardEmbed_ket, (hadamardEmbed n).inner_map_map,
    PiLp.inner_apply, Finset.sum_eq_single 0]
  · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, RCLike.inner_apply, map_one, mul_one,
      hadamardEigenvec_apply, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
  · intro k _ hk; simp [Cslib.Quantum.ket_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact overlap `⟨0^n | ψ_j⟩ = s_j α / N_j` (Appendix B, Eq. B10). -/
theorem inner_ket_zero_ctqwEigenstate (n : ℕ) {α : ℝ} (hα : 0 < α) (j : Fin (n + 1)) :
    inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n α j) =
      ((eigenSign j * α / Real.sqrt (secularNormSq n (secularRoot n α j)) : ℝ) : ℂ) := by
  rw [ctqwEigenstate, ← hadamardEmbed_dickePlusVec, (hadamardEmbed n).inner_map_map,
    PiLp.inner_apply]
  let lam := secularRoot n α j
  let N := Real.sqrt (secularNormSq n lam)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (secularNormSq_pos (secularRoot_ne_diag n hα j))
  have hterm : ∀ k : Fin (n + 1),
      inner ℂ ((dickePlusVec n).ofLp k) ((hadamardEigenvec n α j).ofLp k) =
        (((eigenSign j / N) * (binomProb n k.val / (lam - ((n : ℝ) - 2 * (k.val : ℝ)))) : ℝ) :
          ℂ) := by
    intro k
    rw [dickePlusVec_apply, hadamardEigenvec_apply, RCLike.inner_apply, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt (binomProb n k.val) * Real.sqrt (binomProb n k.val) =
        binomProb n k.val := Real.mul_self_sqrt (binomProb_nonneg n k.val)
    have hden : lam - ((n : ℝ) - 2 * (k.val : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (secularRoot_ne_diag n hα j k)
    calc
      (eigenSign j * Real.sqrt (binomProb n k.val) / ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) * N)) *
          Real.sqrt (binomProb n k.val)
          = eigenSign j * (Real.sqrt (binomProb n k.val) * Real.sqrt (binomProb n k.val)) /
              ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) * N) := by ring
      _ = eigenSign j * binomProb n k.val / ((lam - ((n : ℝ) - 2 * (k.val : ℝ))) * N) := by
            rw [hsq]
      _ = (eigenSign j / N) * (binomProb n k.val / (lam - ((n : ℝ) - 2 * (k.val : ℝ)))) := by
            field_simp [hden, hNpos.ne']
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, ← secularFn_eq]
  rw [show secularFn n lam = α from secularFn_secularRoot n hα j]
  congr 1; ring

/-- Decomposition of any vector `v ∈ ℂ^{n+1}` in the orthonormal eigenbasis `hadamardEigenvec`. -/
lemma hadamardEigenvec_decomp (n : ℕ) {α : ℝ} (hα : 0 < α)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    v = ∑ j : Fin (n + 1),
      (inner ℂ (hadamardEigenvec n α j) v) • hadamardEigenvec n α j := by
  have hind : LinearIndependent ℂ (hadamardEigenvec n α) :=
    (orthonormal_hadamardEigenvec n hα).linearIndependent
  have hspan : Submodule.span ℂ (Set.range (hadamardEigenvec n α)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hind, finrank_euclideanSpace]
  have hv_mem : v ∈ Submodule.span ℂ (Set.range (hadamardEigenvec n α)) := by
    rw [hspan]; trivial
  have hex : ∃ c : Fin (n + 1) → ℂ, v = ∑ j : Fin (n + 1), c j • hadamardEigenvec n α j := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    rcases hv_mem with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  rcases hex with ⟨c, hc⟩
  have hcoeff : ∀ j : Fin (n + 1), inner ℂ (hadamardEigenvec n α j) v = c j := by
    intro j
    rw [hc, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, (orthonormal_iff_ite.mp (orthonormal_hadamardEigenvec n hα)) j j]
      simp
    · intro l _ hlj
      rw [inner_smul_right, (orthonormal_iff_ite.mp (orthonormal_hadamardEigenvec n hα)) j l]
      simp [Ne.symm hlj]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]

/-- Exact spectral expansion of the CTQW transition amplitude
`⟨0^n | exp(-i H(α) t) | +^n⟩`. -/
theorem ctqwAmplitude_spectral_expansion (n : ℕ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwState n (zeroBitString n) α t) =
      ∑ j : Fin (n + 1),
        Complex.exp (-Complex.I * ((α * secularRoot n α j * t : ℝ) : ℂ)) *
          (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n α j) *
            inner ℂ (ctqwEigenstate n α j) (plusState n)) := by
  have hplus : plusState n =
      ∑ j : Fin (n + 1),
        (inner ℂ (ctqwEigenstate n α j) (plusState n)) • ctqwEigenstate n α j := by
    have h0 := hadamardEigenvec_decomp n hα (Cslib.Quantum.ket (0 : Fin (n + 1)))
    have hmap := congrArg (hadamardEmbed n) h0
    rw [hadamardEmbed_ket, hadamardDickeVec_zero, map_sum] at hmap
    conv_lhs => rw [hmap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    congr 1
    rw [ctqwEigenstate, ← hadamardDickeVec_zero, ← hadamardEmbed_ket,
      (hadamardEmbed n).inner_map_map]
  have hevol : ∀ j : Fin (n + 1),
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
        (ctqwUnitary n (zeroBitString n) α t) (ctqwEigenstate n α j) =
      Complex.exp (-Complex.I * ((α * secularRoot n α j * t : ℝ) : ℂ)) •
        ctqwEigenstate n α j := by
    intro j
    ext y
    rw [ctqwUnitary_eq, Matrix.ofLp_toEuclideanCLM]
    have heig : ((-Complex.I * (t : ℂ)) • ctqwHamiltonian n (zeroBitString n) α) *ᵥ
        (ctqwEigenstate n α j).ofLp =
        (-Complex.I * ((α * secularRoot n α j * t : ℝ) : ℂ)) • (ctqwEigenstate n α j).ofLp := by
      have hH := ctqwHamiltonian_ctqwEigenstate n hα j
      funext z
      rw [Matrix.smul_mulVec]
      have hz := congrArg (fun u : Cslib.Quantum.Qubits n ↦ u.ofLp z) hH
      rw [Matrix.ofLp_toEuclideanCLM] at hz
      simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] at hz ⊢
      rw [hz]
      push_cast; ring
    exact congrFun (exp_mulVec_of_eigenvec heig) y
  rw [ctqwState_eq]
  conv_lhs => rw [hplus]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, hevol j, smul_smul, inner_smul_right]
  ring

/-- Parseval identity for `|+^n⟩` in the CTQW eigenbasis `{|ψ_j⟩}` on `H_s`. -/
theorem sum_norm_sq_inner_plusState_ctqwEigenstate (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∑ j : Fin (n + 1), ‖inner ℂ (plusState n) (ctqwEigenstate n α j)‖ ^ 2 = 1 := by
  have hdecomp := hadamardEigenvec_decomp n hα (Cslib.Quantum.ket (0 : Fin (n + 1)))
  have hnorm1 : ‖Cslib.Quantum.ket (0 : Fin (n + 1))‖ = 1 := by
    have hsq : ‖Cslib.Quantum.ket (0 : Fin (n + 1))‖ ^ 2 = 1 := by
      have hin : inner ℂ (Cslib.Quantum.ket (0 : Fin (n + 1)))
          (Cslib.Quantum.ket (0 : Fin (n + 1))) = 1 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single 0]
        · simp [Cslib.Quantum.ket_apply]
        · intro k _ hk; simp [Cslib.Quantum.ket_apply, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hre := congrArg RCLike.re hin
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.one_re] at hre
      exact hre
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow]; exact hsq)
  have hin : inner ℂ (Cslib.Quantum.ket (0 : Fin (n + 1)))
      (Cslib.Quantum.ket (0 : Fin (n + 1))) =
      ∑ j : Fin (n + 1),
        (((‖inner ℂ (plusState n) (ctqwEigenstate n α j)‖ ^ 2 : ℝ) : ℂ)) := by
    conv_lhs => rw [hdecomp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right,
        (orthonormal_iff_ite.mp (orthonormal_hadamardEigenvec n hα)) j j]
      simp only [↓reduceIte, mul_one]
      have hsame : inner ℂ (hadamardEigenvec n α j) (Cslib.Quantum.ket (0 : Fin (n + 1))) =
          (starRingEnd ℂ) (inner ℂ (plusState n) (ctqwEigenstate n α j)) := by
        rw [ctqwEigenstate, ← hadamardDickeVec_zero, ← hadamardEmbed_ket,
          (hadamardEmbed n).inner_map_map, inner_conj_symm]
      rw [hsame, starRingEnd_self_apply]
      have hmul : inner ℂ (plusState n) (ctqwEigenstate n α j) *
          (starRingEnd ℂ) (inner ℂ (plusState n) (ctqwEigenstate n α j)) =
          ((‖inner ℂ (plusState n) (ctqwEigenstate n α j)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact hmul
    · intro l _ hlj
      rw [inner_smul_left, inner_smul_right,
        (orthonormal_iff_ite.mp (orthonormal_hadamardEigenvec n hα)) j l]
      simp [Ne.symm hlj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [inner_self_eq_norm_sq_to_K, hnorm1, ← Complex.ofReal_sum] at hin
  have h1 : ((1 : ℝ) : ℂ) = (((∑ j : Fin (n + 1),
      ‖inner ℂ (plusState n) (ctqwEigenstate n α j)‖ ^ 2 : ℝ)) : ℂ) := by
    simpa using hin
  exact (Complex.ofReal_inj.mp h1).symm

/-- Parseval identity for `|0^n⟩` in the CTQW eigenbasis `{|ψ_j⟩}` on `H_s`. -/
theorem sum_norm_sq_inner_ket_zero_ctqwEigenstate (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∑ j : Fin (n + 1),
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n α j)‖ ^ 2 = 1 := by
  have hdecomp := hadamardEigenvec_decomp n hα (dickePlusVec n)
  have hnorm1 : ‖dickePlusVec n‖ = 1 := by
    have h1 := (hadamardEmbed n).norm_map (dickePlusVec n)
    rw [hadamardEmbed_dickePlusVec] at h1
    have hket : ‖Cslib.Quantum.ket (zeroBitString n)‖ = 1 := by
      have hsq : ‖Cslib.Quantum.ket (zeroBitString n)‖ ^ 2 = 1 := by
        have hin : inner ℂ (Cslib.Quantum.ket (zeroBitString n))
            (Cslib.Quantum.ket (zeroBitString n)) = 1 := by
          rw [PiLp.inner_apply, Finset.sum_eq_single (zeroBitString n)]
          · simp [Cslib.Quantum.ket_apply]
          · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hre := congrArg RCLike.re hin
        rw [inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.one_re] at hre
        exact hre
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow]; exact hsq)
    linarith
  have hin : inner ℂ (dickePlusVec n) (dickePlusVec n) =
      ∑ j : Fin (n + 1),
        (((‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n α j)‖ ^ 2 : ℝ) :
          ℂ)) := by
    conv_lhs => rw [hdecomp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right,
        (orthonormal_iff_ite.mp (orthonormal_hadamardEigenvec n hα)) j j]
      simp only [↓reduceIte, mul_one]
      have hsame : inner ℂ (hadamardEigenvec n α j) (dickePlusVec n) =
          (starRingEnd ℂ) (inner ℂ (Cslib.Quantum.ket (zeroBitString n))
            (ctqwEigenstate n α j)) := by
        rw [ctqwEigenstate, ← hadamardEmbed_dickePlusVec, (hadamardEmbed n).inner_map_map,
          inner_conj_symm]
      rw [hsame, starRingEnd_self_apply]
      have hmul : inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n α j) *
          (starRingEnd ℂ) (inner ℂ (Cslib.Quantum.ket (zeroBitString n))
            (ctqwEigenstate n α j)) =
          ((‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n α j)‖ ^ 2 : ℝ) :
            ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact hmul
    · intro l _ hlj
      rw [inner_smul_left, inner_smul_right,
        (orthonormal_iff_ite.mp (orthonormal_hadamardEigenvec n hα)) j l]
      simp [Ne.symm hlj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [inner_self_eq_norm_sq_to_K, hnorm1, ← Complex.ofReal_sum] at hin
  have h1 : ((1 : ℝ) : ℂ) = (((∑ j : Fin (n + 1),
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n α j)‖ ^ 2 : ℝ)) : ℂ) := by
    simpa using hin
  exact (Complex.ofReal_inj.mp h1).symm

end Papers.arxiv_2403_15540
