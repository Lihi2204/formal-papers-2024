module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2405_07752.EquidistRoot

/-!
# Equi-Distributed Asymptotic Matrices `U_N`, `V_N`, `W_N`, and Eigenbasis

This module formalizes the asymptotic matrices `U_N`, `V_N`, `W_N`, exact firing-map
Jacobian `M_N`, and rescaled eigenbasis diagonalization for Section 4.5 (`S-EQUIDIST`,
Lemma 4.5(ii)) of Bastien Fernandez and Matteo Tanzi, *Feedback-delay dependence of the
stability of cluster periodic orbits in populations of degrade-and-fire oscillators with
common activator* (`arXiv:2405.07752v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.equidistMatU`, `Papers.arxiv_2405_07752.equidistMatV`, and
  `Papers.arxiv_2405_07752.equidistMatWFormula`: asymptotic matrices `U_N`, `V_N`, and `W_N`.
* `Papers.arxiv_2405_07752.equidistMatW_eq_formula`: closed-form identity for `W_N` proved for
  all `N ≥ 2` (extending the `N ∈ {2, ..., 5}` check in Section 4.5).
* `Papers.arxiv_2405_07752.equidistJacobianM`,
  `Papers.arxiv_2405_07752.equidistEigenbasisP`, and
  `Papers.arxiv_2405_07752.equidistEigenbasis_conj_WFormula`: Jacobian `M_N` and explicit
  rescaled eigenbasis diagonalization of `W_N`.

## Formalization Notes

* In the display definition of `W_N` in Lemma 4.5(ii) (`arXiv:2405.07752v1`), the perturbation
  sum starts at `k = 0` (`∑_{k=0}^{N-1} U_N^k V_N U_N^{N-1-k}`) rather than `k = 1`, matching
  row `N` of `W_N`. See `Papers/arxiv_2405_07752/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_07752

/-! ### Part 2: General-`N` Matrices `U_N`, `V_N`, `W_N`, Jacobian `M_N`, and Contraction -/

/-- Leading-order matrix `U_N` of the firing-map derivative as `β → +∞` (Section 4.5). -/
noncomputable def equidistMatU (N : ℕ) (_hN : 2 ≤ N) (ν : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r c ↦
    if (r : ℕ) = 0 then
      if (c : ℕ) = N - 2 then -1 else if (c : ℕ) = N - 1 then ν else 0
    else if (r : ℕ) < N - 1 then
      if (c : ℕ) = (r : ℕ) - 1 then 1 else if (c : ℕ) = N - 2 then -1 else 0
    else 0

@[simp]
theorem equidistMatU_apply (N : ℕ) (hN : 2 ≤ N) (ν : ℝ) (r c : Fin N) :
    equidistMatU N hN ν r c =
      if (r : ℕ) = 0 then
        if (c : ℕ) = N - 2 then -1 else if (c : ℕ) = N - 1 then ν else 0
      else if (r : ℕ) < N - 1 then
        if (c : ℕ) = (r : ℕ) - 1 then 1 else if (c : ℕ) = N - 2 then -1 else 0
      else 0 := by rfl

/-- First-order `1 / β` coefficient matrix `V_N` of the firing-map derivative (Section 4.5). -/
noncomputable def equidistMatV (N : ℕ) (_hN : 2 ≤ N) (ν : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r c ↦
    if (r : ℕ) = N - 1 then
      if (c : ℕ) < N - 2 then 1 / (N : ℝ)
      else if (c : ℕ) = N - 2 then -((N : ℝ) - 1) / (N : ℝ)
      else ν / (N : ℝ)
    else 0

@[simp]
theorem equidistMatV_apply (N : ℕ) (hN : 2 ≤ N) (ν : ℝ) (r c : Fin N) :
    equidistMatV N hN ν r c =
      if (r : ℕ) = N - 1 then
        if (c : ℕ) < N - 2 then 1 / (N : ℝ)
        else if (c : ℕ) = N - 2 then -((N : ℝ) - 1) / (N : ℝ)
        else ν / (N : ℝ)
      else 0 := by rfl

/-- Closed-form asymptotic return-map matrix `W_N` from Section 4.5. -/
noncomputable def equidistMatWFormula (N : ℕ) (_hN : 2 ≤ N) (β ν : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r c ↦
    if (r : ℕ) < N - 1 then
      if (c : ℕ) < N - 1 then
        (if r = c then 1 else 0) +
          (if r = c then -((N : ℝ) - 1) else 1) * ν / ((N : ℝ) * β)
      else -ν * (1 - ν / ((N : ℝ) * β))
    else if (c : ℕ) < N - 1 then
      1 / ((N : ℝ) * β)
    else -((N : ℝ) - 1) * ν / ((N : ℝ) * β)

@[simp]
theorem equidistMatWFormula_apply (N : ℕ) (hN : 2 ≤ N) (β ν : ℝ) (r c : Fin N) :
    equidistMatWFormula N hN β ν r c =
      if (r : ℕ) < N - 1 then
        if (c : ℕ) < N - 1 then
          (if r = c then 1 else 0) +
            (if r = c then -((N : ℝ) - 1) else 1) * ν / ((N : ℝ) * β)
        else -ν * (1 - ν / ((N : ℝ) * β))
      else if (c : ℕ) < N - 1 then
        1 / ((N : ℝ) * β)
      else -((N : ℝ) - 1) * ν / ((N : ℝ) * β) := by rfl

private noncomputable def prefixSum {N : ℕ} (b : Fin N → ℝ) : ℝ :=
  ∑ c : Fin N, if (c : ℕ) < N - 1 then b c else 0

private theorem sum_fin_split_last {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) :
    (∑ c : Fin N, f c) =
      (∑ c : Fin N, if (c : ℕ) < N - 1 then f c else 0) + f ⟨N - 1, by omega⟩ := by
  have h : ∀ c : Fin N, f c =
      (if (c : ℕ) < N - 1 then f c else 0) +
        if c = ⟨N - 1, by omega⟩ then f ⟨N - 1, by omega⟩ else 0 := by
    intro c; have := c.isLt
    by_cases hc : (c : ℕ) < N - 1
    · have hne : c ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hc, hne]
    · have heq : c = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; simp
  calc
    ∑ c : Fin N, f c = ∑ c : Fin N,
        ((if (c : ℕ) < N - 1 then f c else 0) +
          if c = ⟨N - 1, by omega⟩ then f ⟨N - 1, by omega⟩ else 0) :=
      Finset.sum_congr rfl fun c _ ↦ h c
    _ = (∑ c : Fin N, if (c : ℕ) < N - 1 then f c else 0) +
          ∑ c : Fin N, if c = ⟨N - 1, by omega⟩ then f ⟨N - 1, by omega⟩ else 0 :=
      Finset.sum_add_distrib
    _ = (∑ c : Fin N, if (c : ℕ) < N - 1 then f c else 0) + f ⟨N - 1, by omega⟩ := by
      congr 1
      simp

private theorem prefixSum_const {N : ℕ} (hN : 2 ≤ N) (a : ℝ) :
    (∑ c : Fin N, if (c : ℕ) < N - 1 then a else (0 : ℝ)) = ((N : ℝ) - 1) * a := by
  have h := sum_fin_split_last hN (fun _ ↦ a)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hlast : (if (N - 1 : ℕ) < N - 1 then a else 0) = 0 := by simp
  linarith [show (∑ c : Fin N, if (c : ℕ) < N - 1 then a else 0) + a = (N : ℝ) * a from h.symm]

private theorem equidistMatWFormula_mulVec {N : ℕ} (hN : 2 ≤ N) (β ν : ℝ) (v : Fin N → ℝ)
    (r : Fin N) :
    (equidistMatWFormula N hN β ν).mulVec v r =
      if (r : ℕ) < N - 1 then
        (1 - ν / β) * v r + (ν / ((N : ℝ) * β)) * prefixSum v -
          ν * (1 - ν / ((N : ℝ) * β)) * v ⟨N - 1, by omega⟩
      else
        (1 / ((N : ℝ) * β)) * prefixSum v -
          (((N : ℝ) - 1) * ν / ((N : ℝ) * β)) * v ⟨N - 1, by omega⟩ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_split_last hN]
  by_cases hr_lt : (r : ℕ) < N - 1
  · simp only [hr_lt, ↓reduceIte, equidistMatWFormula_apply, Nat.lt_irrefl]
    have hpre : ∀ c : Fin N, (if (c : ℕ) < N - 1 then
        ((if r = c then 1 else 0) + (if r = c then -((N : ℝ) - 1) else 1) * ν / ((N : ℝ) * β)) *
          v c else 0) =
        (if r = c then (1 - ν / β) * v r else 0) +
          (ν / ((N : ℝ) * β)) * (if (c : ℕ) < N - 1 then v c else 0) := by
      intro c
      by_cases hc_lt : (c : ℕ) < N - 1
      · simp only [hc_lt, ↓reduceIte]
        by_cases hrc : r = c
        · subst hrc; simp only [↓reduceIte]
          by_cases hβ : β = 0
          · subst hβ; simp
          · field_simp [hN0, hβ]; ring
        · simp only [hrc, ↓reduceIte]; ring
      · have hrc : r ≠ c := fun h ↦ hc_lt (h ▸ hr_lt)
        simp [hc_lt, hrc]
    have hcongr : (∑ c : Fin N, if (c : ℕ) < N - 1 then
        (if (c : ℕ) < N - 1 then
          (if r = c then 1 else 0) + (if r = c then -((N : ℝ) - 1) else 1) * ν / ((N : ℝ) * β)
          else -ν * (1 - ν / ((N : ℝ) * β))) * v c else 0) =
        ∑ c : Fin N, ((if r = c then (1 - ν / β) * v r else 0) +
          (ν / ((N : ℝ) * β)) * (if (c : ℕ) < N - 1 then v c else 0)) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← hpre c]; split_ifs <;> rfl
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq Finset.univ r]
    simp only [Finset.mem_univ, ↓reduceIte, prefixSum]; ring
  · simp only [hr_lt, ↓reduceIte, equidistMatWFormula_apply, Nat.lt_irrefl]
    have hcongr : (∑ c : Fin N, if (c : ℕ) < N - 1 then
        (if (c : ℕ) < N - 1 then 1 / ((N : ℝ) * β) else -((N : ℝ) - 1) * ν / ((N : ℝ) * β)) * v c
        else 0) = (1 / ((N : ℝ) * β)) * prefixSum v := by
      rw [prefixSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : (c : ℕ) < N - 1 <;> simp [hc]
    rw [hcongr]; ring

private noncomputable def cycVec {N : ℕ} (_hN : 2 ≤ N) (t : ℕ) : Fin N → ℝ :=
  if h : t % N < N - 1 then Pi.single ⟨t % N, by omega⟩ 1
  else fun r ↦ if (r : ℕ) < N - 1 then -1 else 0

private theorem equidistMatU_mulVec_cycVec {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) (t : ℕ) :
    (equidistMatU N hN ν).mulVec (cycVec hN t) = cycVec hN (t + 1) := by
  have hmod_lt : t % N < N := Nat.mod_lt _ (by omega)
  ext r; have hr_N := r.isLt
  simp only [Matrix.mulVec, dotProduct]
  by_cases ht1 : t % N < N - 2
  · have ht_lt : t % N < N - 1 := by omega
    have ht1_mod : (t + 1) % N = t % N + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : t % N + 1 < N)]
    have ht1_lt : (t + 1) % N < N - 1 := by omega
    simp only [cycVec, ht_lt, ht1_lt, ↓reduceDIte]
    rw [Fintype.sum_eq_single ⟨t % N, by omega⟩ (fun c hc ↦ by simp [Pi.single_eq_of_ne hc])]
    simp only [Pi.single_apply, ↓reduceIte, mul_one, equidistMatU_apply]
    have hne_pen : t % N ≠ N - 2 := by omega
    have hne_last : t % N ≠ N - 1 := by omega
    by_cases hr0 : (r : ℕ) = 0
    · have hne : r ≠ ⟨(t + 1) % N, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hr0, hne_pen, hne_last, hne, ↓reduceIte]
    · by_cases hr_lt : (r : ℕ) < N - 1
      · simp only [hr0, hr_lt, ↓reduceIte]
        by_cases hreq : (r : ℕ) = t % N + 1
        · have hr_fin : r = ⟨(t + 1) % N, by omega⟩ := Fin.ext (by dsimp; omega)
          have hprev : t % N = (r : ℕ) - 1 := by omega
          simp only [hprev, hr_fin, ↓reduceIte]
        · have hr_fin : r ≠ ⟨(t + 1) % N, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have hprev : t % N ≠ (r : ℕ) - 1 := by omega
          simp only [hprev, hne_pen, hr_fin, ↓reduceIte]
      · have hr_fin : r ≠ ⟨(t + 1) % N, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hr0, hr_lt, hr_fin, ↓reduceIte]
  · by_cases ht2 : t % N = N - 2
    · have ht_lt : t % N < N - 1 := by omega
      have ht1_mod : (t + 1) % N = N - 1 := by
        rw [← Nat.mod_add_mod, ht2, show N - 2 + 1 = N - 1 by omega,
          Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      have ht1_nlt : ¬ (t + 1) % N < N - 1 := by omega
      simp only [cycVec, ht_lt, ht1_nlt, ↓reduceDIte]
      rw [Fintype.sum_eq_single ⟨t % N, by omega⟩ (fun c hc ↦ by simp [Pi.single_eq_of_ne hc])]
      simp only [Pi.single_eq_same, mul_one, equidistMatU_apply, ht2]
      by_cases hr0 : (r : ℕ) = 0
      · have hr_lt : (0 : ℕ) < N - 1 := by omega
        simp only [hr0, hr_lt, ↓reduceIte]
      · by_cases hr_lt : (r : ℕ) < N - 1
        · have hne : N - 2 ≠ (r : ℕ) - 1 := by omega
          simp only [hr0, hr_lt, hne, ↓reduceIte]
        · simp only [hr0, hr_lt, ↓reduceIte]
    · have ht_eq : t % N = N - 1 := by omega
      have ht_nlt : ¬ t % N < N - 1 := by omega
      have ht1_mod : (t + 1) % N = 0 := by
        rw [← Nat.mod_add_mod, ht_eq, show N - 1 + 1 = N by omega, Nat.mod_self]
      have ht1_lt : (t + 1) % N < N - 1 := by omega
      simp only [cycVec, ht_nlt, ht1_lt, ↓reduceDIte]
      let iPen : Fin N := ⟨N - 2, by omega⟩
      by_cases hr0 : (r : ℕ) = 0
      · have hr_fin : r = ⟨(t + 1) % N, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [Fintype.sum_eq_single iPen]
        · have hpen_lt : (iPen : ℕ) < N - 1 := by dsimp [iPen]; omega
          simp only [equidistMatU_apply, iPen, hpen_lt, hr_fin, ht1_mod, Pi.single_eq_same,
            ↓reduceIte, mul_neg, mul_one]
          simp
        · intro c hc; have hc_N := c.isLt
          by_cases hc_lt : (c : ℕ) < N - 1
          · have hc1 : (c : ℕ) ≠ N - 2 := fun h ↦ hc (Fin.ext h)
            have hc2 : (c : ℕ) ≠ N - 1 := by omega
            simp only [equidistMatU_apply, hr0, hc_lt, hc1, hc2, ↓reduceIte, zero_mul]
          · simp only [hc_lt, ↓reduceIte, mul_zero]
      · have hr_fin : r ≠ ⟨(t + 1) % N, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        by_cases hr_lt : (r : ℕ) < N - 1
        · let iPrev : Fin N := ⟨(r : ℕ) - 1, by omega⟩
          rw [Fintype.sum_eq_add iPrev iPen
            (by intro h; have := congrArg Fin.val h; dsimp [iPrev, iPen] at this; omega)]
          · have h1 : (iPrev : ℕ) < N - 1 := by dsimp [iPrev]; omega
            have h2 : (iPen : ℕ) < N - 1 := by dsimp [iPen]; omega
            have hne : N - 2 ≠ (r : ℕ) - 1 := by omega
            simp only [equidistMatU_apply, hr0, hr_lt, iPrev, iPen, h1, h2, hne,
              Pi.single_eq_of_ne hr_fin, ↓reduceIte]; ring
          · rintro c ⟨hc1, hc2⟩
            have hc1' : (c : ℕ) ≠ (r : ℕ) - 1 := fun h ↦ hc1 (Fin.ext h)
            have hc2' : (c : ℕ) ≠ N - 2 := fun h ↦ hc2 (Fin.ext h)
            simp only [equidistMatU_apply, hr0, hr_lt, hc1', hc2', ↓reduceIte, zero_mul]
        · rw [Pi.single_eq_of_ne hr_fin]
          exact Finset.sum_eq_zero fun c _ ↦ by simp only [equidistMatU_apply, hr0, hr_lt,
            ↓reduceIte, zero_mul]

private theorem equidistMatU_pow_cycVec {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) (t : ℕ) :
    ∀ m : ℕ, (equidistMatU N hN ν ^ m).mulVec (cycVec hN t) = cycVec hN (t + m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, equidistMatU_pow_cycVec hN ν t m,
      equidistMatU_mulVec_cycVec, Nat.add_assoc]

private theorem equidistMatV_mulVec_cycVec {N : ℕ} (hN : 2 ≤ N) (ν : ℝ) (t : ℕ) :
    (equidistMatV N hN ν).mulVec (cycVec hN t) =
      ((1 / (N : ℝ)) - if t % N = N - 2 then 1 else 0) • Pi.single ⟨N - 1, by omega⟩ 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmod_lt : t % N < N := Nat.mod_lt _ (by omega)
  ext r; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hr : (r : ℕ) = N - 1
  · have hr_eq : r = ⟨N - 1, by omega⟩ := Fin.ext hr
    simp only [hr_eq, ↓reduceIte, mul_one]
    by_cases ht_lt : t % N < N - 1
    · simp only [cycVec, ht_lt, ↓reduceDIte]
      rw [Fintype.sum_eq_single ⟨t % N, by omega⟩ (fun c hc ↦ by simp [Pi.single_eq_of_ne hc])]
      simp only [Pi.single_eq_same, mul_one, equidistMatV_apply, ↓reduceIte]
      by_cases ht_pen : t % N = N - 2
      · simp only [ht_pen, Nat.lt_irrefl, ↓reduceIte]
        field_simp [hN0]; ring
      · have hlt2 : t % N < N - 2 := by omega
        simp only [ht_pen, hlt2, ↓reduceIte, sub_zero]
    · have ht_pen : t % N ≠ N - 2 := by omega
      simp only [cycVec, ht_lt, ht_pen, ↓reduceDIte, ↓reduceIte, sub_zero]
      rw [sum_fin_split_last hN]
      simp only [Nat.lt_irrefl, ↓reduceIte, mul_zero, add_zero]
      let iPen : Fin N := ⟨N - 2, by omega⟩
      have hpre : ∀ c : Fin N, (if (c : ℕ) < N - 1 then
          equidistMatV N hN ν ⟨N - 1, by omega⟩ c * (if (c : ℕ) < N - 1 then -1 else 0) else 0) =
          (if (c : ℕ) < N - 1 then -(1 / (N : ℝ)) else 0) + if c = iPen then 1 else 0 := by
        intro c
        by_cases hc : (c : ℕ) < N - 1
        · simp only [hc, equidistMatV_apply, ↓reduceIte]
          by_cases hc1 : (c : ℕ) < N - 2
          · have hne : c ≠ iPen := fun h ↦ by
              have := congrArg Fin.val h; dsimp [iPen] at this; omega
            simp only [hc1, hne, ↓reduceIte]; ring
          · have heq : (c : ℕ) = N - 2 := by omega
            have hfin : c = iPen := Fin.ext heq
            simp only [hfin, ↓reduceIte]
            dsimp [iPen]; simp only [Nat.lt_irrefl, ↓reduceIte]
            field_simp [hN0]; ring
        · have hne : c ≠ iPen := fun h ↦ hc (h ▸ by dsimp [iPen]; omega)
          simp only [hc, hne, ↓reduceIte, add_zero]
      simp_rw [hpre]
      rw [Finset.sum_add_distrib, prefixSum_const hN, Finset.sum_ite_eq' Finset.univ iPen]
      simp only [Finset.mem_univ, ↓reduceIte]; field_simp [hN0]; ring
  · have hr_ne : r ≠ ⟨N - 1, by omega⟩ := fun h ↦ hr (congrArg Fin.val h)
    simp only [hr_ne, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun c _ ↦ by simp only [equidistMatV_apply, hr, ↓reduceIte, zero_mul]

/-- Exact general-`N` (`2 ≤ N`) identity for `W_N`, proving that
`U_N^N + (1 / β) ∑_{k=0}^{N-1} U_N^k V_N U_N^{N-1-k}` equals `equidistMatWFormula` for all
`N ≥ 2` (extending the `N ∈ {2, ..., 5}` verification in Section 4.5). -/
theorem equidistMatW_eq_formula {N : ℕ} (hN : 2 ≤ N) (β ν : ℝ) :
    equidistMatU N hN ν ^ N +
        (1 / β) • ∑ k ∈ Finset.range N,
          equidistMatU N hN ν ^ k * equidistMatV N hN ν *
            equidistMatU N hN ν ^ (N - 1 - k) =
      equidistMatWFormula N hN β ν := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let U := equidistMatU N hN ν
  let V := equidistMatV N hN ν
  let W := equidistMatWFormula N hN β ν
  let LHS := U ^ N + (1 / β) • ∑ k ∈ Finset.range N, U ^ k * V * U ^ (N - 1 - k)
  have hU_last : U.mulVec (Pi.single ⟨N - 1, by omega⟩ 1) = ν • cycVec hN 0 := by
    ext r; have hr_N := r.isLt
    simp only [U, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single ⟨N - 1, by omega⟩ (fun c hc ↦ by simp [Pi.single_eq_of_ne hc])]
    have h0_lt : 0 % N < N - 1 := by simp; omega
    simp only [cycVec, h0_lt, ↓reduceDIte, Pi.single_eq_same, mul_one, equidistMatU_apply,
      Pi.single_apply]
    have hne : N - 1 ≠ N - 2 := by omega
    by_cases hr0 : (r : ℕ) = 0
    · have hfin : r = ⟨0 % N, by omega⟩ := Fin.ext (by simp [hr0])
      simp only [hfin, Nat.zero_mod, hne, ↓reduceIte, mul_one]
    · have hfin : r ≠ ⟨0 % N, by omega⟩ := fun h ↦ hr0 (by simpa using congrArg Fin.val h)
      by_cases hr_lt : (r : ℕ) < N - 1
      · have hprev : N - 1 ≠ (r : ℕ) - 1 := by omega
        simp only [hr0, hr_lt, hprev, hne, hfin, ↓reduceIte, mul_zero]
      · simp only [hr0, hr_lt, hfin, ↓reduceIte, mul_zero]
  have hUpow_last : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ N - 1),
      (U ^ k).mulVec (Pi.single ⟨N - 1, by omega⟩ 1) =
        ν • Pi.single ⟨k - 1, by omega⟩ 1 := by
    intro k hk1 hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ, ← Matrix.mulVec_mulVec, hU_last, Matrix.mulVec_smul,
      equidistMatU_pow_cycVec hN ν 0 m]
    have hm_lt : (0 + m) % N < N - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega : m < N)]; omega
    congr 1; simp only [cycVec, hm_lt, ↓reduceDIte]
    congr 1; ext; simp [Nat.mod_eq_of_lt (by omega : m < N)]
  have hcol_lt : ∀ (c : Fin N), (c : ℕ) < N - 1 →
      LHS.mulVec (Pi.single c 1) = W.mulVec (Pi.single c 1) := by
    intro c hc_lt
    have hc_cyc : Pi.single c (1 : ℝ) = cycVec hN c := by
      have hmod : (c : ℕ) % N < N - 1 := by rw [Nat.mod_eq_of_lt c.isLt]; exact hc_lt
      simp only [cycVec, hmod, ↓reduceDIte]; congr 1; ext; simp [Nat.mod_eq_of_lt c.isLt]
    ext r; have hr_N := r.isLt
    have hWL : W.mulVec (Pi.single c 1) r = W r c := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hWL]
    change (U ^ N + (1 / β) • ∑ k ∈ Finset.range N, U ^ k * V * U ^ (N - 1 - k)).mulVec
      (Pi.single c 1) r = W r c
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    have hUN : ((U ^ N).mulVec (Pi.single c (1 : ℝ) : Fin N → ℝ)) r =
        (Pi.single c (1 : ℝ) : Fin N → ℝ) r := by
      have hcycN : cycVec hN ((c : ℕ) + N) = cycVec hN c := by simp only [cycVec, Nat.add_mod_right]
      exact congrFun (calc
        (U ^ N).mulVec (Pi.single c (1 : ℝ) : Fin N → ℝ) =
            (U ^ N).mulVec (cycVec hN c) := by rw [hc_cyc]
        _ = cycVec hN ((c : ℕ) + N) := equidistMatU_pow_cycVec hN ν c N
        _ = cycVec hN c := hcycN
        _ = (Pi.single c (1 : ℝ) : Fin N → ℝ) := hc_cyc.symm) r
    have hterm : ∀ k ∈ Finset.range N,
        ((U ^ k * V * U ^ (N - 1 - k)).mulVec (Pi.single c 1)) r =
          if k = 0 then (if (r : ℕ) = N - 1 then 1 / (N : ℝ) else 0)
          else if (r : ℕ) = k - 1 then
            (1 / (N : ℝ) - if (c : ℕ) = k - 1 then 1 else 0) * ν
          else 0 := by
      intro k hk; have hk_lt : k < N := Finset.mem_range.mp hk
      rw [mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc_cyc,
        equidistMatU_pow_cycVec, equidistMatV_mulVec_cycVec, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
      by_cases hk0 : k = 0
      · subst hk0
        have hmod : ((c : ℕ) + (N - 1 - 0)) % N ≠ N - 2 := by
          by_cases hc0 : (c : ℕ) = 0
          · simp [hc0, Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega
          · rw [show (c : ℕ) + (N - 1 - 0) = N + ((c : ℕ) - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]; omega
        simp only [↓reduceIte, pow_zero, Matrix.one_mulVec, hmod, sub_zero, Pi.single_apply]
        by_cases hr_eq : (r : ℕ) = N - 1
        · have hrf : r = ⟨N - 1, by omega⟩ := Fin.ext hr_eq
          simp only [hrf, ↓reduceIte, mul_one]
        · have hrf : r ≠ ⟨N - 1, by omega⟩ := fun h ↦ hr_eq (congrArg Fin.val h)
          simp only [hr_eq, hrf, ↓reduceIte, mul_zero]
      · simp only [hk0, ↓reduceIte]
        rw [hUpow_last k (by omega) (by omega), Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        have hpen_iff : (((c : ℕ) + (N - 1 - k)) % N = N - 2) ↔ (c : ℕ) = k - 1 := by
          by_cases hgeN : N ≤ (c : ℕ) + (N - 1 - k)
          · rw [show (c : ℕ) + (N - 1 - k) = N + ((c : ℕ) - 1 - k) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hrk : (r : ℕ) = k - 1
        · have hrf : r = ⟨k - 1, by omega⟩ := Fin.ext hrk
          simp only [hrf, ↓reduceIte, mul_one, hpen_iff]
        · have hrf : r ≠ ⟨k - 1, by omega⟩ := fun h ↦ hrk (congrArg Fin.val h)
          simp only [hrk, hrf, ↓reduceIte, mul_zero]
    rw [hUN, Finset.sum_congr rfl hterm]
    by_cases hr_lt : (r : ℕ) < N - 1
    · have hr_ne : (r : ℕ) ≠ N - 1 := by omega
      rw [Finset.sum_eq_single ((r : ℕ) + 1)]
      · have hk0 : (r : ℕ) + 1 ≠ 0 := by omega
        have hkr : (r : ℕ) = (r : ℕ) + 1 - 1 := by omega
        simp only [hk0, ← hkr, ↓reduceIte, W, equidistMatWFormula_apply, hr_lt, hc_lt,
          Pi.single_apply]
        by_cases hrc : r = c
        · subst hrc; simp only [↓reduceIte]
          by_cases hβ : β = 0
          · subst hβ; simp
          · field_simp [hN0, hβ]; ring
        · have hval : (c : ℕ) ≠ (r : ℕ) := fun h ↦ hrc (Fin.ext h.symm)
          simp only [hrc, hval, ↓reduceIte, sub_zero, zero_add]; ring
      · intro k _ hne
        by_cases hk0 : k = 0
        · simp only [hk0, hr_ne, ↓reduceIte]
        · have : (r : ℕ) ≠ k - 1 := by omega
          simp only [hk0, this, ↓reduceIte]
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    · have hr_eq : (r : ℕ) = N - 1 := by omega
      have hrc : r ≠ c := fun h ↦ hr_lt (h ▸ hc_lt)
      rw [Finset.sum_eq_single 0]
      · simp only [↓reduceIte, Pi.single_eq_of_ne hrc, zero_add, W,
          equidistMatWFormula_apply, hc_lt, hr_eq, Nat.lt_irrefl]; ring
      · intro k hk hk0
        have hk_lt : k < N := Finset.mem_range.mp hk
        have : (r : ℕ) ≠ k - 1 := by omega
        simp only [hk0, this, ↓reduceIte]
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  let b0 : Fin N → ℝ := fun j ↦ if (j : ℕ) < N - 1 then ν else 1
  have hb0_decomp : b0 = Pi.single ⟨N - 1, by omega⟩ 1 - ν • cycVec hN (N - 1) := by
    ext c; have hc_N := c.isLt
    have hnlt : ¬ (N - 1) % N < N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [b0, cycVec, hnlt, ↓reduceDIte, Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul]
    by_cases hc : (c : ℕ) < N - 1
    · have hne : c ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hc, hne, ↓reduceIte, mul_neg, mul_one, zero_sub, neg_neg]
    · have heq : c = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; simp
  have hUb0 : U.mulVec b0 = 0 := by
    rw [hb0_decomp, Matrix.mulVec_sub, Matrix.mulVec_smul, hU_last,
      equidistMatU_mulVec_cycVec hN ν (N - 1)]
    have hcyc_eq : cycVec hN (N - 1 + 1) = cycVec hN 0 := by
      have h0lt : (0 : ℕ) % N < N - 1 := by simp; omega
      have hNlt : (N - 1 + 1) % N < N - 1 := by
        rw [show N - 1 + 1 = N by omega, Nat.mod_self]; omega
      simp only [cycVec, hNlt, h0lt, ↓reduceDIte]
      congr 1; ext; simp [show N - 1 + 1 = N by omega]
    rw [hcyc_eq, sub_self]
  have hVb0 : V.mulVec b0 = 0 := by
    have hmod : (N - 1) % N ≠ N - 2 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hV_ones : V.mulVec (cycVec hN (N - 1)) =
        (1 / (N : ℝ)) • Pi.single ⟨N - 1, by omega⟩ 1 := by
      have h := equidistMatV_mulVec_cycVec hN ν (N - 1)
      simpa only [hmod, ↓reduceIte, sub_zero] using h
    rw [hb0_decomp, Matrix.mulVec_sub, Matrix.mulVec_smul, hV_ones]
    ext r
    have hVL : V.mulVec (Pi.single ⟨N - 1, by omega⟩ 1) r = V r ⟨N - 1, by omega⟩ := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [Pi.sub_apply, hVL, Pi.smul_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply]
    simp only [smul_eq_mul, V, equidistMatV_apply]
    by_cases hr : (r : ℕ) = N - 1
    · have hrf : r = ⟨N - 1, by omega⟩ := Fin.ext hr
      have h1 : ¬ (N - 1 : ℕ) < N - 2 := by omega
      have h2 : N - 1 ≠ N - 2 := by omega
      simp only [hrf, h1, h2, ↓reduceIte]; ring
    · have hrf : r ≠ ⟨N - 1, by omega⟩ := fun h ↦ hr (congrArg Fin.val h)
      simp only [hr, hrf, ↓reduceIte, mul_zero, sub_zero]
  have hUpow_b0 : ∀ m : ℕ, 1 ≤ m → (U ^ m).mulVec b0 = 0 := by
    intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, ← Matrix.mulVec_mulVec, hUb0, Matrix.mulVec_zero]
  have hLHS_b0 : LHS.mulVec b0 = 0 := by
    simp only [LHS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
    rw [hUpow_b0 N (by omega), zero_add, Finset.sum_eq_zero, smul_zero]
    intro k hk; have hk_lt : k < N := Finset.mem_range.mp hk
    rw [mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    by_cases hkn : k = N - 1
    · subst hkn; simp [hVb0]
    · rw [hUpow_b0 (N - 1 - k) (by omega), Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hW_b0 : W.mulVec b0 = 0 := by
    ext r; rw [equidistMatWFormula_mulVec, Pi.zero_apply]
    have hps : prefixSum b0 = ((N : ℝ) - 1) * ν := by
      unfold prefixSum; simp only [b0]
      have : (∑ c : Fin N, if (c : ℕ) < N - 1 then (if (c : ℕ) < N - 1 then ν else 1) else 0) =
          ∑ c : Fin N, if (c : ℕ) < N - 1 then ν else 0 :=
        Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> rfl
      rw [this]; exact prefixSum_const hN ν
    have hbL : b0 ⟨N - 1, by omega⟩ = 1 := by simp [b0]
    rw [hps, hbL]
    by_cases hr_lt : (r : ℕ) < N - 1
    · simp only [hr_lt, ↓reduceIte, b0]
      by_cases hβ : β = 0
      · subst hβ; simp
      · field_simp [hN0, hβ]; ring
    · simp only [hr_lt, ↓reduceIte]; ring
  ext r c; have hc_N := c.isLt
  have h1 : LHS r c = LHS.mulVec (Pi.single c 1) r := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have h2 : W r c = W.mulVec (Pi.single c 1) r := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  change LHS r c = W r c
  rw [h1, h2]
  by_cases hc_lt : (c : ℕ) < N - 1
  · exact congrFun (hcol_lt c hc_lt) r
  · have hc_eq : c = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hc_eq]
    have hcyc_sum : cycVec hN (N - 1) =
        -∑ j : Fin N, if (j : ℕ) < N - 1 then Pi.single j (1 : ℝ) else 0 := by
      ext k; have hnlt : ¬ (N - 1) % N < N - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [cycVec, hnlt, ↓reduceDIte, Pi.neg_apply, Finset.sum_apply]
      by_cases hk : (k : ℕ) < N - 1
      · rw [Fintype.sum_eq_single k
          (fun j hj ↦ by split_ifs <;> simp [Pi.single_eq_of_ne hj.symm])]
        simp [hk]
      · simp only [hk, ↓reduceIte]
        have hzero : (∑ j : Fin N, (if (j : ℕ) < N - 1 then Pi.single j (1 : ℝ) else 0) k) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            by_cases hj : (j : ℕ) < N - 1
            · simp [hj, Pi.single_eq_of_ne (fun h : k = j ↦ hk (h ▸ hj))]
            · simp [hj]
        rw [hzero, neg_zero]
    have hsingle : Pi.single ⟨N - 1, by omega⟩ (1 : ℝ) =
        b0 - ν • ∑ j : Fin N, if (j : ℕ) < N - 1 then Pi.single j (1 : ℝ) else 0 := by
      rw [hb0_decomp, hcyc_sum, smul_neg, sub_neg_eq_add]; abel
    have hlin : LHS.mulVec (Pi.single ⟨N - 1, by omega⟩ 1) =
        W.mulVec (Pi.single ⟨N - 1, by omega⟩ 1) := by
      rw [hsingle, Matrix.mulVec_sub, Matrix.mulVec_sub, hLHS_b0, hW_b0, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_sum]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < N - 1
      · simp only [hj, ↓reduceIte]; exact hcol_lt j hj
      · simp only [hj, ↓reduceIte, Matrix.mulVec_zero]
    exact congrFun hlin r

/-- Exact firing-map Jacobian matrix `M_N` at `A^{FP} = equidistActivatorFP N R β ν` and
`x_{N-1}^{FP} = (R + ν A^{FP}) / N` (Section 4.5). -/
noncomputable def equidistJacobianM (N : ℕ) (hN : 2 ≤ N) (R β ν : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  let A_FP := equidistActivatorFP N R β ν
  let xLast := (R + ν * A_FP) / (N : ℝ)
  Matrix.of fun r c ↦
    if (r : ℕ) < N - 1 then
      equidistMatU N hN ν r c
    else if (c : ℕ) < N - 2 then
      (1 - Real.exp (-β * xLast)) / (β * (N : ℝ))
    else if (c : ℕ) = N - 2 then
      ((((N : ℝ) + 1) * (R + ν * A_FP)) / (2 * (N : ℝ)) + 1 / β - β * A_FP) *
          Real.exp (-β * xLast) -
        1 / β + (1 - Real.exp (-β * xLast)) / (β * (N : ℝ))
    else
      Real.exp (-β * xLast) + ν * (1 - Real.exp (-β * xLast)) / (β * (N : ℝ))

theorem equidistJacobianM_apply (N : ℕ) (hN : 2 ≤ N) (R β ν : ℝ) (r c : Fin N) :
    equidistJacobianM N hN R β ν r c =
      let A_FP := equidistActivatorFP N R β ν
      let xLast := (R + ν * A_FP) / (N : ℝ)
      if (r : ℕ) < N - 1 then
        equidistMatU N hN ν r c
      else if (c : ℕ) < N - 2 then
        (1 - Real.exp (-β * xLast)) / (β * (N : ℝ))
      else if (c : ℕ) = N - 2 then
        ((((N : ℝ) + 1) * (R + ν * A_FP)) / (2 * (N : ℝ)) + 1 / β - β * A_FP) *
            Real.exp (-β * xLast) -
          1 / β + (1 - Real.exp (-β * xLast)) / (β * (N : ℝ))
      else
        Real.exp (-β * xLast) + ν * (1 - Real.exp (-β * xLast)) / (β * (N : ℝ)) := by rfl

/-- Rescaled eigenbasis matrix `P_β` whose columns are the normalized eigenvectors of `W_N`. -/
noncomputable def equidistEigenbasisP (N : ℕ) (_hN : 2 ≤ N) (β ν : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r c ↦
    if (c : ℕ) = 0 then
      if (r : ℕ) < N - 1 then ν else 1
    else if (c : ℕ) < N - 1 then
      if (r : ℕ) = 0 then 1 else if r = c then -1 else 0
    else
      if (r : ℕ) = 0 then 1 - ν / ((N : ℝ) * β)
      else if (r : ℕ) = N - 1 then 1 / ((N : ℝ) * β)
      else 0

@[simp]
theorem equidistEigenbasisP_apply (N : ℕ) (hN : 2 ≤ N) (β ν : ℝ) (r c : Fin N) :
    equidistEigenbasisP N hN β ν r c =
      if (c : ℕ) = 0 then
        if (r : ℕ) < N - 1 then ν else 1
      else if (c : ℕ) < N - 1 then
        if (r : ℕ) = 0 then 1 else if r = c then -1 else 0
      else
        if (r : ℕ) = 0 then 1 - ν / ((N : ℝ) * β)
        else if (r : ℕ) = N - 1 then 1 / ((N : ℝ) * β)
        else 0 := by rfl

/-- Explicit closed-form inverse `P_β⁻¹` of `equidistEigenbasisP` for `β ≠ 0` and `β ≠ ν`. -/
noncomputable def equidistEigenbasisPInv (N : ℕ) (_hN : 2 ≤ N) (β ν : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r c ↦
    if (r : ℕ) = 0 then
      if (c : ℕ) < N - 1 then -1 / ((N : ℝ) * (β - ν))
      else ((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν))
    else if (r : ℕ) < N - 1 then
      if (c : ℕ) < N - 1 then
        (if r = c then -1 else 0) - ν / ((N : ℝ) * (β - ν))
      else ν * ((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν))
    else
      if (c : ℕ) < N - 1 then β / (β - ν)
      else -((N : ℝ) - 1) * ν * β / (β - ν)

@[simp]
theorem equidistEigenbasisPInv_apply (N : ℕ) (hN : 2 ≤ N) (β ν : ℝ) (r c : Fin N) :
    equidistEigenbasisPInv N hN β ν r c =
      if (r : ℕ) = 0 then
        if (c : ℕ) < N - 1 then -1 / ((N : ℝ) * (β - ν))
        else ((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν))
      else if (r : ℕ) < N - 1 then
        if (c : ℕ) < N - 1 then
          (if r = c then -1 else 0) - ν / ((N : ℝ) * (β - ν))
        else ν * ((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν))
      else
        if (c : ℕ) < N - 1 then β / (β - ν)
        else -((N : ℝ) - 1) * ν * β / (β - ν) := by rfl

private theorem equidistEigenbasisP_col_stats {N : ℕ} (hN : 2 ≤ N) (β ν : ℝ) (c : Fin N) :
    prefixSum (fun k ↦ equidistEigenbasisP N hN β ν k c) =
        (if (c : ℕ) = 0 then ((N : ℝ) - 1) * ν
          else if (c : ℕ) < N - 1 then 0 else 1 - ν / ((N : ℝ) * β)) ∧
      equidistEigenbasisP N hN β ν ⟨N - 1, by omega⟩ c =
        (if (c : ℕ) = 0 then 1 else if (c : ℕ) < N - 1 then 0 else 1 / ((N : ℝ) * β)) := by
  let i0 : Fin N := ⟨0, by omega⟩
  by_cases hc0 : (c : ℕ) = 0
  · constructor
    · unfold prefixSum; simp only [hc0, ↓reduceIte, equidistEigenbasisP, Matrix.of_apply]
      have : (∑ k : Fin N, if (k : ℕ) < N - 1 then (if (k : ℕ) < N - 1 then ν else 1) else 0) =
          ∑ k : Fin N, if (k : ℕ) < N - 1 then ν else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
      rw [this]; exact prefixSum_const hN ν
    · simp [equidistEigenbasisP, hc0]
  · by_cases hc_lt : (c : ℕ) < N - 1
    · constructor
      · unfold prefixSum; simp only [hc0, hc_lt, ↓reduceIte]
        rw [Fintype.sum_eq_add i0 c (fun h ↦ hc0 (congrArg Fin.val h.symm))]
        · have h0lt : (i0 : ℕ) < N - 1 := by dsimp [i0]; omega
          simp [equidistEigenbasisP, hc0, hc_lt, h0lt, i0]
        · rintro k ⟨hk0, hkc⟩
          have hk0' : (k : ℕ) ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          simp [equidistEigenbasisP, hc0, hc_lt, hk0', hkc]
      · have h1 : (N - 1 : ℕ) ≠ 0 := by omega
        have h2 : (⟨N - 1, by omega⟩ : Fin N) ≠ c := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [equidistEigenbasisP, hc0, hc_lt, h1, h2]
    · constructor
      · unfold prefixSum; simp only [hc0, hc_lt, ↓reduceIte]
        rw [Fintype.sum_eq_single i0]
        · have h0lt : (i0 : ℕ) < N - 1 := by dsimp [i0]; omega
          simp [equidistEigenbasisP, hc0, hc_lt, h0lt, i0]
        · intro k hk0
          have hk0' : (k : ℕ) ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          by_cases hk_lt : (k : ℕ) < N - 1
          · have hkL : (k : ℕ) ≠ N - 1 := by omega
            simp [equidistEigenbasisP, hc0, hc_lt, hk_lt, hk0', hkL]
          · simp [hk_lt]
      · have hL0 : (N - 1 : ℕ) ≠ 0 := by omega
        simp [equidistEigenbasisP, hc0, hc_lt, hL0]

private theorem equidistEigenbasisPInv_mulVec {N : ℕ} (hN : 2 ≤ N) (β ν : ℝ) (b : Fin N → ℝ)
    (r : Fin N) :
    (equidistEigenbasisPInv N hN β ν).mulVec b r =
      let Sb := prefixSum b
      let bLast := b ⟨N - 1, by omega⟩
      if (r : ℕ) = 0 then
        (-Sb + ((N : ℝ) * β - ν) * bLast) / ((N : ℝ) * (β - ν))
      else if (r : ℕ) < N - 1 then
        -b r + ν * ((-Sb + ((N : ℝ) * β - ν) * bLast) / ((N : ℝ) * (β - ν)))
      else
        (β * Sb - ((N : ℝ) - 1) * ν * β * bLast) / (β - ν) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_split_last hN]
  by_cases hr0 : (r : ℕ) = 0
  · simp only [hr0, ↓reduceIte, equidistEigenbasisPInv, Matrix.of_apply, Nat.lt_irrefl]
    have hcongr : (∑ c : Fin N, if (c : ℕ) < N - 1 then
        (if (c : ℕ) < N - 1 then -1 / ((N : ℝ) * (β - ν))
          else ((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν))) * b c else 0) =
        (-1 / ((N : ℝ) * (β - ν))) * prefixSum b := by
      rw [prefixSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    rw [hcongr]; ring
  · by_cases hr_lt : (r : ℕ) < N - 1
    · simp only [hr0, hr_lt, ↓reduceIte, equidistEigenbasisPInv, Matrix.of_apply, Nat.lt_irrefl]
      have hcongr : (∑ c : Fin N, if (c : ℕ) < N - 1 then
          (if (c : ℕ) < N - 1 then (if r = c then -1 else 0) - ν / ((N : ℝ) * (β - ν))
            else ν * ((N : ℝ) * β - ν) / ((N : ℝ) * (β - ν))) * b c else 0) =
          ∑ c : Fin N, ((if r = c then -b r else 0) +
            (-ν / ((N : ℝ) * (β - ν))) * (if (c : ℕ) < N - 1 then b c else 0)) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : (c : ℕ) < N - 1
        · simp only [hc, ↓reduceIte]
          by_cases hrc : r = c
          · subst hrc; simp; ring
          · simp [hrc]; ring
        · have hrc : r ≠ c := fun h ↦ hc (h ▸ hr_lt)
          simp [hc, hrc]
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq Finset.univ r]
      simp only [Finset.mem_univ, ↓reduceIte, prefixSum]; ring
    · simp only [hr0, hr_lt, ↓reduceIte, equidistEigenbasisPInv, Matrix.of_apply, Nat.lt_irrefl]
      have hcongr : (∑ c : Fin N, if (c : ℕ) < N - 1 then
          (if (c : ℕ) < N - 1 then β / (β - ν) else -((N : ℝ) - 1) * ν * β / (β - ν)) * b c
          else 0) = (β / (β - ν)) * prefixSum b := by
        rw [prefixSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
      rw [hcongr]; ring

theorem equidistEigenbasisPInv_mul_self {N : ℕ} (hN : 2 ≤ N) {β ν : ℝ}
    (hβ : β ≠ 0) (hβν : β ≠ ν) :
    equidistEigenbasisPInv N hN β ν * equidistEigenbasisP N hN β ν = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : β - ν ≠ 0 := sub_ne_zero.mpr hβν
  ext r c; have hr_N := r.isLt; have hc_N := c.isLt
  change (equidistEigenbasisPInv N hN β ν).mulVec
    (fun k ↦ equidistEigenbasisP N hN β ν k c) r = (1 : Matrix (Fin N) (Fin N) ℝ) r c
  rw [equidistEigenbasisPInv_mulVec, Matrix.one_apply]
  obtain ⟨hpref, hPlast⟩ := equidistEigenbasisP_col_stats hN β ν c
  dsimp only; rw [hpref, hPlast]
  by_cases hc0 : (c : ℕ) = 0
  · simp only [hc0, ↓reduceIte]
    by_cases hr0 : (r : ℕ) = 0
    · have hrc : r = c := Fin.ext (by omega)
      rw [hrc]; simp only [hc0, ↓reduceIte]; field_simp [hN0, hsub]; ring
    · have hrc : r ≠ c := fun h ↦ hr0 (by rw [h, hc0])
      by_cases hr_lt : (r : ℕ) < N - 1
      · simp only [hr0, hr_lt, hrc, ↓reduceIte, equidistEigenbasisP, Matrix.of_apply, hc0]
        field_simp [hN0, hsub]; ring
      · simp only [hr0, hr_lt, hrc, ↓reduceIte]; field_simp [hN0, hsub]; ring
  · by_cases hc_lt : (c : ℕ) < N - 1
    · simp only [hc0, hc_lt, ↓reduceIte]
      by_cases hr0 : (r : ℕ) = 0
      · have hrc : r ≠ c := fun h ↦ hc0 (by rw [← h, hr0])
        simp only [hr0, hrc, ↓reduceIte]; ring
      · by_cases hr_lt : (r : ℕ) < N - 1
        · simp only [hr0, hr_lt, ↓reduceIte, equidistEigenbasisP, Matrix.of_apply, hc0, hc_lt]
          by_cases hrc : r = c <;> simp [hrc]
        · have hrc : r ≠ c := fun h ↦ hr_lt (h ▸ hc_lt)
          simp only [hr0, hr_lt, hrc, ↓reduceIte]; ring
    · simp only [hc0, hc_lt, ↓reduceIte]
      by_cases hr0 : (r : ℕ) = 0
      · have hrc : r ≠ c := fun h ↦ hc_lt (by rw [← h, hr0]; omega)
        simp only [hr0, hrc, ↓reduceIte]; field_simp [hN0, hβ, hsub]; ring
      · by_cases hr_lt : (r : ℕ) < N - 1
        · have hrc : r ≠ c := fun h ↦ hc_lt (h ▸ hr_lt)
          have hrL : (r : ℕ) ≠ N - 1 := by omega
          simp only [hr0, hr_lt, hrL, hrc, ↓reduceIte, equidistEigenbasisP, Matrix.of_apply,
            hc0, hc_lt]; field_simp [hN0, hβ, hsub]; ring
        · have hrc : r = c := Fin.ext (by omega)
          subst hrc; simp only [hr0, hr_lt, ↓reduceIte]; field_simp [hN0, hβ, hsub]; ring

theorem equidistEigenbasisP_mul_inv {N : ℕ} (hN : 2 ≤ N) {β ν : ℝ}
    (hβ : β ≠ 0) (hβν : β ≠ ν) :
    equidistEigenbasisP N hN β ν * equidistEigenbasisPInv N hN β ν = 1 :=
  mul_eq_one_comm.mp (equidistEigenbasisPInv_mul_self hN hβ hβν)

theorem equidistEigenbasis_conj_WFormula {N : ℕ} (hN : 2 ≤ N) {β ν : ℝ}
    (hβ : β ≠ 0) (hβν : β ≠ ν) :
    equidistEigenbasisPInv N hN β ν * equidistMatWFormula N hN β ν *
        equidistEigenbasisP N hN β ν =
      Matrix.diagonal (fun c : Fin N ↦ if (c : ℕ) = 0 then 0 else 1 - ν / β) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let P := equidistEigenbasisP N hN β ν
  let PInv := equidistEigenbasisPInv N hN β ν
  let W := equidistMatWFormula N hN β ν
  let D := Matrix.diagonal (fun c : Fin N ↦ if (c : ℕ) = 0 then (0 : ℝ) else 1 - ν / β)
  suffices hWP : W * P = P * D by
    rw [mul_assoc, hWP, ← mul_assoc, equidistEigenbasisPInv_mul_self hN hβ hβν, Matrix.one_mul]
  ext r c; have hr_N := r.isLt
  change W.mulVec (fun k ↦ P k c) r = (P * D) r c
  rw [Matrix.mul_diagonal, equidistMatWFormula_mulVec]
  obtain ⟨hpref, hPlast⟩ := equidistEigenbasisP_col_stats hN β ν c
  have hP_last_eq : P ⟨N - 1, by omega⟩ c =
      equidistEigenbasisP N hN β ν ⟨N - 1, by omega⟩ c := rfl
  change _ = P r c * (if (c : ℕ) = 0 then 0 else 1 - ν / β)
  rw [hpref, hP_last_eq, hPlast]
  by_cases hc0 : (c : ℕ) = 0
  · simp only [hc0, ↓reduceIte, mul_zero]
    by_cases hr_lt : (r : ℕ) < N - 1
    · simp only [hr_lt, ↓reduceIte, P, equidistEigenbasisP, Matrix.of_apply, hc0]
      field_simp [hN0, hβ]; ring
    · simp only [hr_lt, ↓reduceIte]; field_simp [hN0, hβ]; ring
  · by_cases hc_lt : (c : ℕ) < N - 1
    · simp only [hc0, hc_lt, ↓reduceIte]
      by_cases hr_lt : (r : ℕ) < N - 1
      · simp only [hr_lt, ↓reduceIte]; ring
      · have hr_eq : r = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hPr : P r c = 0 := by rw [hr_eq, hP_last_eq, hPlast]; simp [hc0, hc_lt]
        simp only [hr_lt, ↓reduceIte, hPr]; ring
    · simp only [hc0, hc_lt, ↓reduceIte]
      by_cases hr_lt : (r : ℕ) < N - 1
      · simp only [hr_lt, ↓reduceIte, P, equidistEigenbasisP, Matrix.of_apply, hc0, hc_lt]
        by_cases hr0 : (r : ℕ) = 0
        · simp only [hr0, ↓reduceIte]; field_simp [hN0, hβ]; ring
        · have hrL : (r : ℕ) ≠ N - 1 := by omega
          simp only [hr0, hrL, ↓reduceIte]; field_simp [hN0, hβ]; ring
      · have hr_eq : r = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hPr : P r c = 1 / ((N : ℝ) * β) := by
          rw [hr_eq, hP_last_eq, hPlast]; simp [hc0, hc_lt]
        simp only [hr_lt, ↓reduceIte, hPr]; field_simp [hN0, hβ]; ring

end Papers.arxiv_2405_07752
