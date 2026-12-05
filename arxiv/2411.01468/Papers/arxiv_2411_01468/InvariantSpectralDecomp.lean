module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk on Johnson graph", arXiv:2411.01468 (v1), https://arxiv.org/abs/2411.01468.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01468.InvariantArcSpace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant Spectral Decomposition, Overlap Formula, and Truncation Bound

Formalizes the spectral localization $\mathrm{Spec}(J) \subset (-1, 1)$, the star-arc inner
products $\psi_{\pm\theta}(S_\pm)$ (Lemma 4), the initial-state overlap
formula $\braket{\psi_0 | \psi_{\pm\theta}}$ (Lemma 5), the uniform
Bessel/Pythagoras truncation bound for the two-mode spectral expansion (`\eqref{eq: approx state}`),
the one-step star-arc reflection $\psi_{t+1}(S_+) = -\psi_t(S_-)$, and the invariant-basis
decomposition $p_s(t) = |\psi_t(S_+)|^2 + |\psi_t(S_-)|^2$ from Section 4
(`\label{subsec_QW}`, lines 953–1093) of Taisuke Hosaka and Etsuo Segawa,
*Pulsation of quantum walk on Johnson graph* (`arXiv:2411.01468v1`).

## Main declarations

- `Papers.arxiv_2411_01468.symWalkMatrix_eigenvalue_mem_Ioo`
- `Papers.arxiv_2411_01468.smtDartState_inner_starIn`
- `Papers.arxiv_2411_01468.smtDartState_inner_starOut`
- `Papers.arxiv_2411_01468.smtDartState_inner_initialState_formula`
- `Papers.arxiv_2411_01468.evolveState_inner_invArcBasisVec_approx`
- `Papers.arxiv_2411_01468.evolveState_starIn_step_eq_neg_starOut`
- `Papers.arxiv_2411_01468.not_evolveState_starOut_step_eq_neg_starIn_example`
- `Papers.arxiv_2411_01468.starFindingProb_eq_normSq_starIn_add_starOut`

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 953–1093):
- $\mathrm{Spec}(J) \subset (-1, 1)$ ensuring $\cos\theta = \lambda(\epsilon) \in (-1, 1)$ with
  $\theta \in (0, \pi)$: `symWalkMatrix_eigenvalue_mem_Ioo`.
- Star-arc components $\psi_{\pm\theta}(S_\pm)$ (Lemma 4):
  `smtDartState_inner_starIn`, `smtDartState_inner_starOut`.
- Initial-state overlap $\braket{\psi_0 | \psi_{\pm\theta}}$ (Lemma 5):
  `smtDartState_inner_initialState_formula`.
- Two-mode spectral expansion (`\eqref{eq: approx state}`) and orthogonal-complement error bound:
  `evolveState_inner_invArcBasisVec_approx`.
- One-step star-arc reflection and star finding probability in the $A^{\mathrm{inv}}$ basis:
  `evolveState_starIn_step_eq_neg_starOut`,
  `not_evolveState_starOut_step_eq_neg_starIn_example`,
  `starFindingProb_eq_normSq_starIn_add_starOut`.

## Formalization Notes

- In `main.tex` (line 1090), the unnumbered display states
  $\psi_{t+1}(S_-) = -\psi_t(S_+)$. Because $U\ket{a} = -\ket{a^{-1}}$ holds for outgoing star arcs
  $a \in S_-$ (`groverWalkOp_mulVec_single_starOut`), the exact identity is
  $\psi_{t+1}(S_+) = -\psi_t(S_-)$ (`evolveState_starIn_step_eq_neg_starOut`); for $n = 3, k = 1,
  m = 1, t = 0$, $\psi_1(S_-) = \frac{4}{3\sqrt{6}} \ne 0 = -\psi_0(S_+)$
  (`not_evolveState_starOut_step_eq_neg_starIn_example`).
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2411_01468

/-! ### 1. Eigenvalue Localization $\mathrm{Spec}(J) \subset (-1, 1)$ -/

private lemma projWalkMatrix_nonneg {n k m : ℕ} (hkn : k ≤ n) (i l : Fin (k + 1)) :
    0 ≤ projWalkMatrix n k m i l := by
  have hd : (0 : ℝ) ≤ (k * (n - k) : ℝ) := by
    rw [← Nat.cast_sub hkn, ← Nat.cast_mul]
    exact Nat.cast_nonneg _
  simp only [projWalkMatrix_apply]
  split_ifs
  · exact div_nonneg hd (Nat.cast_nonneg _)
  · exact div_nonneg (Nat.cast_nonneg _) hd
  · exact div_nonneg (Nat.cast_nonneg _) hd
  · exact div_nonneg (Nat.cast_nonneg _) hd
  · exact le_rfl

private lemma projWalkMatrix_row_sum_zero {n k m : ℕ} (hk : 1 ≤ k) :
    ∑ l : Fin (k + 1), projWalkMatrix n k m 0 l =
      (k * (n - k) : ℝ) / ((k * (n - k) + m : ℕ) : ℝ) := by
  rw [Finset.sum_eq_single ⟨1, by omega⟩
    (fun l _ hl ↦ by
      have hl1 : l.1 ≠ 1 := fun h ↦ hl (Fin.ext h)
      simp [projWalkMatrix_apply, hl1])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [projWalkMatrix_apply]

private lemma projWalkMatrix_row_sum_pos {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (i : Fin (k + 1)) (hi : 1 ≤ i.1) :
    ∑ l : Fin (k + 1), projWalkMatrix n k m i l = 1 := by
  let S : Finset (Fin (k + 1)) :=
    {⟨i.1 - 1, by omega⟩, i} ∪
      if h2 : i.1 + 1 < k + 1 then {⟨i.1 + 1, h2⟩} else ∅
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hd1 : Disjoint ({⟨i.1 - 1, by omega⟩} : Finset (Fin (k + 1))) {i} := by
      rw [Finset.disjoint_singleton]
      exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hd2 : Disjoint ({⟨i.1 - 1, by omega⟩, i} : Finset (Fin (k + 1)))
        (if h2 : i.1 + 1 < k + 1 then {⟨i.1 + 1, h2⟩} else ∅) := by
      split_ifs with h2
      · rw [Finset.disjoint_insert_left, Finset.disjoint_singleton]
        refine ⟨Finset.notMem_singleton.mpr fun h ↦ ?_, fun h ↦ ?_⟩
        · have := congrArg Fin.val h; dsimp at this; omega
        · have := congrArg Fin.val h; dsimp at this; omega
      · exact Finset.disjoint_empty_right _
    have hpair : ({⟨i.1 - 1, by omega⟩, i} : Finset (Fin (k + 1))) =
        {⟨i.1 - 1, by omega⟩} ∪ {i} := Finset.insert_eq _ _
    dsimp only [S]
    rw [Finset.sum_union hd2, hpair, Finset.sum_union hd1,
      Finset.sum_singleton, Finset.sum_singleton]
    have hi0 : i.1 ≠ 0 := by omega
    have hprev : projWalkMatrix n k m i ⟨i.1 - 1, by omega⟩ =
        (johnsonC i.1 : ℝ) / (k * (n - k) : ℝ) := by
      have hc : 1 ≤ i.1 ∧ i.1 - 1 + 1 = i.1 := ⟨hi, by omega⟩
      simp [projWalkMatrix_apply, hi0, hc]
    have hsame : projWalkMatrix n k m i i =
        (johnsonA n i.1 : ℝ) / (k * (n - k) : ℝ) := by
      simp [projWalkMatrix_apply, hi0]
    have hnext : (∑ l ∈ (if h2 : i.1 + 1 < k + 1 then ({⟨i.1 + 1, h2⟩} : Finset _) else ∅),
        projWalkMatrix n k m i l) =
        (johnsonB n k i.1 : ℝ) / (k * (n - k) : ℝ) := by
      split_ifs with h2
      · rw [Finset.sum_singleton]
        have hc2 : ¬ (1 ≤ i.1 ∧ i.1 + 1 + 1 = i.1) := by omega
        have hc3 : ¬ (1 ≤ i.1 ∧ i = ⟨i.1 + 1, h2⟩) := fun h ↦ by
          have := congrArg Fin.val h.2; dsimp at this; omega
        simp [projWalkMatrix_apply, hi0, hc2, hc3]
      · have hik : i.1 = k := by omega
        simp [johnsonB_def, hik]
    rw [hprev, hsame, hnext, ← add_div, ← add_div]
    have hsum_nat := johnsonA_add_johnsonB_add_johnsonC (by omega : 2 * k ≤ n) (by omega : i.1 ≤ k)
    have hsum_real : (johnsonC i.1 : ℝ) + (johnsonA n i.1 : ℝ) + (johnsonB n k i.1 : ℝ) =
        (k * (n - k) : ℝ) := by
      have hcast : ((johnsonC i.1 + johnsonA n i.1 + johnsonB n k i.1 : ℕ) : ℝ) =
          ((k * (n - k) : ℕ) : ℝ) := congrArg Nat.cast (by omega)
      push_cast at hcast
      rw [Nat.cast_sub (by omega : k ≤ n)] at hcast
      exact hcast
    have hd_pos : (0 : ℝ) < (k * (n - k) : ℝ) := by
      rw [← Nat.cast_sub (by omega : k ≤ n), ← Nat.cast_mul]
      exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    rw [hsum_real, div_self hd_pos.ne']
  · intro l _ hl
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have hl1 : l.1 ≠ i.1 - 1 := fun h ↦ hl.1.1 (Fin.ext h)
    have hl2 : i ≠ l := fun h ↦ hl.1.2 h.symm
    have hl3 : i.1 + 1 < k + 1 → l.1 ≠ i.1 + 1 := fun h2 h ↦ by
      simp only [h2, ↓reduceDIte, Finset.mem_singleton] at hl
      exact hl.2 (Fin.ext h)
    simp only [projWalkMatrix_apply]
    split_ifs with c1 c2 c3 c4 <;> simp_all <;> omega

/-- Every real eigenvalue $\mu$ of the symmetrized transition matrix
$J = D_\pi^{1/2} T D_\pi^{-1/2}$ lies strictly inside $(-1, 1)$ whenever $1 \le k$,
$2k + 1 \le n$, and $1 \le m$. -/
theorem symWalkMatrix_eigenvalue_mem_Ioo {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (hm : 1 ≤ m) {μ : ℝ} {g : Fin (k + 1) → ℝ} (hg0 : g ≠ 0)
    (hg : symWalkMatrix n k m *ᵥ g = μ • g) : μ ∈ Set.Ioo (-1 : ℝ) 1 := by
  let x : Fin (k + 1) → ℝ := fun j ↦ (Real.sqrt (unnormPiWeight n k m j))⁻¹ * g j
  have hgx : g = fun j ↦ Real.sqrt (unnormPiWeight n k m j) * x j := by
    ext j
    have hs_ne : Real.sqrt (unnormPiWeight n k m j) ≠ 0 :=
      (Real.sqrt_pos.mpr (unnormPiWeight_pos m hk h2k j)).ne'
    dsimp only [x]
    rw [mul_inv_cancel_left₀ hs_ne]
  have hx_eig : projWalkMatrix n k m *ᵥ x = μ • x := by
    rw [projWalkMatrix_mulVec_iff_symWalkMatrix_mulVec hk h2k, ← hgx]
    exact hg
  have hx0 : x ≠ 0 := by
    intro h
    apply hg0
    rw [hgx, h]
    ext j
    simp
  obtain ⟨j0, _, hj0_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin (k + 1) ↦ |x j|) Finset.univ_nonempty
  set M : ℝ := |x j0|
  have hM_pos : 0 < M := by
    have hex : ∃ j1, x j1 ≠ 0 := Function.ne_iff.mp hx0
    obtain ⟨j1, hj1⟩ := hex
    exact lt_of_lt_of_le (abs_pos.mpr hj1) (hj0_max j1 (Finset.mem_univ j1))
  have hbound : ∀ j : Fin (k + 1),
      |μ| * |x j| ≤ (∑ l : Fin (k + 1), projWalkMatrix n k m j l) * M := by
    intro j
    have hev : (projWalkMatrix n k m *ᵥ x) j = μ * x j := congrFun hx_eig j
    calc |μ| * |x j|
        = |μ * x j| := (abs_mul μ (x j)).symm
      _ = |∑ l : Fin (k + 1), projWalkMatrix n k m j l * x l| := by
            rw [← hev, Matrix.mulVec, dotProduct]
      _ ≤ ∑ l : Fin (k + 1), |projWalkMatrix n k m j l * x l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin (k + 1), projWalkMatrix n k m j l * |x l| := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (projWalkMatrix_nonneg (by omega) j l)]
      _ ≤ ∑ l : Fin (k + 1), projWalkMatrix n k m j l * M := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hj0_max l (Finset.mem_univ l))
              (projWalkMatrix_nonneg (by omega) j l)
      _ = (∑ l : Fin (k + 1), projWalkMatrix n k m j l) * M := (Finset.sum_mul _ _ _).symm
  have hd_pos : (0 : ℝ) < (k * (n - k) : ℝ) := by
    rw [← Nat.cast_sub (by omega : k ≤ n), ← Nat.cast_mul]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hdm_pos : (0 : ℝ) < ((k * (n - k) + m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by have := Nat.mul_pos (by omega : 0 < k) (by omega : 0 < n - k); omega)
  have hrow0_lt : ∑ l : Fin (k + 1), projWalkMatrix n k m 0 l < 1 := by
    rw [projWalkMatrix_row_sum_zero hk, div_lt_one hdm_pos, ← Nat.cast_sub (by omega : k ≤ n),
      ← Nat.cast_mul]
    exact Nat.cast_lt.mpr (by omega)
  have hrow_le_one : ∀ j : Fin (k + 1), ∑ l : Fin (k + 1), projWalkMatrix n k m j l ≤ 1 := by
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj1
    · have hjz : j = 0 := Fin.ext hj0
      rw [hjz]
      exact hrow0_lt.le
    · rw [projWalkMatrix_row_sum_pos hk h2k j hj1]
  have habs_le : |μ| ≤ 1 := by
    have h0 := hbound j0
    have h1 : (∑ l : Fin (k + 1), projWalkMatrix n k m j0 l) * M ≤ 1 * M :=
      mul_le_mul_of_nonneg_right (hrow_le_one j0) hM_pos.le
    have h2 : |μ| * M ≤ 1 * M := h0.trans h1
    exact le_of_mul_le_mul_right h2 hM_pos
  have habs_ne : |μ| ≠ 1 := by
    intro habs
    have hdown : ∀ r : ℕ, (hr : r ≤ j0.1) → |x ⟨j0.1 - r, by omega⟩| = M := by
      intro r
      induction r with
      | zero =>
          intro _
          have heq : (⟨j0.1 - 0, by omega⟩ : Fin (k + 1)) = j0 := Fin.ext (Nat.sub_zero _)
          rw [heq]
      | succ r ih =>
          intro hr
          let j : Fin (k + 1) := ⟨j0.1 - r, by omega⟩
          have hj_eq : |x j| = M := ih (by omega)
          have hj1 : 1 ≤ j.1 := by dsimp only [j]; omega
          have hsum_eq : ∑ l : Fin (k + 1), projWalkMatrix n k m j l * |x l| = M := by
            apply le_antisymm
            · calc ∑ l : Fin (k + 1), projWalkMatrix n k m j l * |x l|
                  ≤ (∑ l : Fin (k + 1), projWalkMatrix n k m j l) * M := by
                      rw [Finset.sum_mul]
                      refine Finset.sum_le_sum fun l _ ↦
                        mul_le_mul_of_nonneg_left (hj0_max l (Finset.mem_univ l))
                          (projWalkMatrix_nonneg (by omega) j l)
                _ = M := by rw [projWalkMatrix_row_sum_pos hk h2k j hj1, one_mul]
            · have hb := hbound j
              rw [habs, hj_eq, one_mul] at hb
              calc M
                  = |μ * x j| := by rw [abs_mul, habs, hj_eq, one_mul]
                _ = |∑ l : Fin (k + 1), projWalkMatrix n k m j l * x l| := by
                      have hev : (projWalkMatrix n k m *ᵥ x) j = μ * x j := congrFun hx_eig j
                      rw [← hev, Matrix.mulVec, dotProduct]
                _ ≤ ∑ l : Fin (k + 1), projWalkMatrix n k m j l * |x l| := by
                      calc |∑ l : Fin (k + 1), projWalkMatrix n k m j l * x l|
                          ≤ ∑ l : Fin (k + 1), |projWalkMatrix n k m j l * x l| :=
                              Finset.abs_sum_le_sum_abs _ _
                        _ = ∑ l : Fin (k + 1), projWalkMatrix n k m j l * |x l| := by
                              refine Finset.sum_congr rfl fun l _ ↦ ?_
                              rw [abs_mul, abs_of_nonneg (projWalkMatrix_nonneg (by omega) j l)]
          have hdiff_zero :
              ∑ l : Fin (k + 1), projWalkMatrix n k m j l * (M - |x l|) = 0 := by
            have h1 : ∀ l : Fin (k + 1),
                projWalkMatrix n k m j l * (M - |x l|) =
                  projWalkMatrix n k m j l * M - projWalkMatrix n k m j l * |x l| := fun l ↦ by ring
            simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul,
              projWalkMatrix_row_sum_pos hk h2k j hj1, one_mul, hsum_eq, sub_self]
          have hnonneg : ∀ l ∈ (Finset.univ : Finset (Fin (k + 1))),
              0 ≤ projWalkMatrix n k m j l * (M - |x l|) := fun l _ ↦
            mul_nonneg (projWalkMatrix_nonneg (by omega) j l)
              (sub_nonneg.mpr (hj0_max l (Finset.mem_univ l)))
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero
            ⟨j.1 - 1, by omega⟩ (Finset.mem_univ _)
          have hT_pos : 0 < projWalkMatrix n k m j ⟨j.1 - 1, by omega⟩ := by
            have hi0 : j.1 ≠ 0 := by omega
            have hc : 1 ≤ j.1 ∧ j.1 - 1 + 1 = j.1 := ⟨hj1, by omega⟩
            simp only [projWalkMatrix_apply, hi0, false_and, ↓reduceIte, hc, and_self]
            exact div_pos (Nat.cast_pos.mpr (Nat.pow_pos (by omega))) hd_pos
          have hsub0 : M - |x ⟨j.1 - 1, by omega⟩| = 0 :=
            (mul_eq_zero.mp hterm).resolve_left hT_pos.ne'
          have hidx_eq : (⟨j0.1 - (r + 1), by omega⟩ : Fin (k + 1)) = ⟨j.1 - 1, by omega⟩ := by
            ext; dsimp only [j]; omega
          rw [hidx_eq]
          linarith
    have hx0_eq : |x 0| = M := by
      have h := hdown j0.1 le_rfl
      have hz : (⟨j0.1 - j0.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (Nat.sub_self _)
      rwa [hz] at h
    have hb0 := hbound 0
    rw [habs, hx0_eq, one_mul] at hb0
    linarith [mul_lt_mul_of_pos_right hrow0_lt hM_pos]
  exact abs_lt.mp (lt_of_le_of_ne habs_le habs_ne)

/-! ### 2. Star-Arc Components and Initial-State Overlap Formula -/

/-- Incoming star-arc component $\psi_{\pm\theta}(S_+)$ (Lemma 4):
for $g_j = \sqrt{\pi_j} f_j$,
$\braket{S_+ | \psi_{\pm\theta}} = \frac{\sqrt{\pi_{-1}}}{\sqrt{2}|\sin\theta|} f_0$. -/
theorem smtDartState_inner_starIn {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (hm : 1 ≤ m) (vStar : JohnsonVertex n k) {sign θ : ℝ} (f : Fin (k + 1) → ℂ) :
    ∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar .starIn a) *
        smtDartState n k m vStar sign θ
          (fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * f j) a =
      ((Real.sqrt (piStarLeafWeight n k m) : ℂ) /
        ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) * f 0 := by
  have hw : invArcNormWeight n k m .starIn = piStarLeafWeight n k m := rfl
  have ht : invArcTermIdx (k := k) .starIn = some 0 := rfl
  have ho : invArcOriginIdx (k := k) .starIn = none := rfl
  rw [smtDartState_inner_invArcBasisVec hk h2k hm vStar f .starIn, hw, ht, ho]
  dsimp only [Option.elim]
  ring

/-- Outgoing star-arc component $\psi_{\pm\theta}(S_-)$ (Lemma 4):
for $g_j = \sqrt{\pi_j} f_j$,
$\braket{S_- | \psi_{\pm\theta}} = -\frac{\sqrt{\pi_{-1}}}{\sqrt{2}|\sin\theta|} e^{\pm i\theta}
f_0$. -/
theorem smtDartState_inner_starOut {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (hm : 1 ≤ m) (vStar : JohnsonVertex n k) {sign θ : ℝ} (f : Fin (k + 1) → ℂ) :
    ∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar .starOut a) *
        smtDartState n k m vStar sign θ
          (fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * f j) a =
      -((Real.sqrt (piStarLeafWeight n k m) : ℂ) / ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) *
        Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) * f 0 := by
  have hw : invArcNormWeight n k m .starOut = piStarLeafWeight n k m := rfl
  have ht : invArcTermIdx (k := k) .starOut = none := rfl
  have ho : invArcOriginIdx (k := k) .starOut = some 0 := rfl
  rw [smtDartState_inner_invArcBasisVec hk h2k hm vStar f .starOut, hw, ht, ho]
  dsimp only [Option.elim]
  ring

private def invArcRev {k : ℕ} : InvArcClass k → InvArcClass k
  | .loop j => .loop j
  | .forward j => .backward j
  | .backward j => .forward j
  | .starIn => .starOut
  | .starOut => .starIn

private lemma invArcRev_involutive {k : ℕ} : Function.Involutive (invArcRev (k := k)) := by
  intro w
  cases w <;> rfl

private lemma invArcTermIdx_invArcRev {k : ℕ} (w : InvArcClass k) :
    invArcTermIdx (invArcRev w) = invArcOriginIdx w := by
  cases w <;> rfl

private lemma invArcRev_isStar_iff {k : ℕ} (w : InvArcClass k) :
    (invArcRev w = .starIn ∨ invArcRev w = .starOut) ↔ (w = .starIn ∨ w = .starOut) := by
  cases w <;> simp [invArcRev]

private lemma card_invArcSet_invArcRev (n k m : ℕ) (vStar : JohnsonVertex n k)
    (w : InvArcClass k) :
    (invArcSet n k m vStar (invArcRev w)).card = (invArcSet n k m vStar w).card := by
  cases w with
  | loop j => rfl
  | forward j =>
      simp only [invArcRev, card_invArcSet]
      by_cases hj : j.1 + 1 ≤ k
      · rw [card_shellJ vStar (by omega : j.1 ≤ k), card_shellJ vStar hj]
        exact (johnsonB_mul_card_shell_eq_johnsonC_mul_card_shell n k j.1).symm
      · omega
  | backward j =>
      simp only [invArcRev, card_invArcSet]
      by_cases hj : j.1 + 1 ≤ k
      · rw [card_shellJ vStar (by omega : j.1 ≤ k), card_shellJ vStar hj]
        exact johnsonB_mul_card_shell_eq_johnsonC_mul_card_shell n k j.1
      · omega
  | starIn => simp [invArcRev, card_invArcSet]
  | starOut => simp [invArcRev, card_invArcSet]

/-- Exact overlap formula $\braket{\psi_0 | \psi_{\pm\theta}}$ (Lemma 5):
expanding $\ket{\psi_0}$ in the invariant arc basis and using arc-reversal symmetry yields
$\braket{\psi_0 | \psi_{\pm\theta}} = \frac{1 - e^{\pm i\theta}}{\sqrt{2}|\sin\theta|}
\sum_{\mathcal{W} \in A^{\mathrm{inv}} \setminus \{S_\pm\}}
\frac{|\mathcal{W}|}{\sqrt{|A_J|(2m + |A_J|)}} f_{o(\mathcal{W})}$. -/
theorem smtDartState_inner_initialState_formula {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (hm : 1 ≤ m) (vStar : JohnsonVertex n k) {sign θ : ℝ} (f : Fin (k + 1) → ℂ) :
    ∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (initialState n k m vStar a) *
        smtDartState n k m vStar sign θ
          (fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * f j) a =
      ((1 - Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ))) /
        ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) *
        (∑ w : InvArcClass k,
          if w = .starIn ∨ w = .starOut then 0
          else ((invArcSet n k m vStar w).card : ℂ) /
            ((Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ) *
              (Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ)) *
            Option.elim (invArcOriginIdx w) 0 f) := by
  let AJ : ℕ := k * (n - k) * Nat.choose n k
  let Z : ℕ := 2 * m + k * (n - k) * Nat.choose n k
  let c : InvArcClass k → ℂ := fun w ↦
    if w = .starIn ∨ w = .starOut then 0
    else (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ) /
      (Real.sqrt (AJ : ℝ) : ℂ)
  let α : InvArcClass k → ℂ := fun w ↦
    if w = .starIn ∨ w = .starOut then 0
    else ((invArcSet n k m vStar w).card : ℂ) /
      ((Real.sqrt (AJ : ℝ) : ℂ) * (Real.sqrt (Z : ℝ) : ℂ))
  have hc_star : ∀ w : InvArcClass k, star (c w) = c w := fun w ↦ by
    dsimp only [c]
    split_ifs <;> simp
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (by dsimp only [Z]; omega)
  have hsZ : (Real.sqrt (Z : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hZ_pos).ne'
  have hc_weight : ∀ w : InvArcClass k,
      c w * (Real.sqrt (invArcNormWeight n k m w) : ℂ) = α w := by
    intro w
    dsimp only [c, α]
    split_ifs with hw
    · simp
    · rw [invArcNormWeight_eq_card_div hk h2k vStar w,
        Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div]
      have hsq : (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ) *
          (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ) =
          ((invArcSet n k m vStar w).card : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      dsimp only [Z]
      calc ((Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ) / (Real.sqrt (AJ : ℝ) : ℂ)) *
            ((Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ) / (Real.sqrt (Z : ℝ) : ℂ))
          = ((Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ) *
              (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ)) /
              ((Real.sqrt (AJ : ℝ) : ℂ) * (Real.sqrt (Z : ℝ) : ℂ)) := div_mul_div_comm _ _ _ _
        _ = ((invArcSet n k m vStar w).card : ℂ) /
              ((Real.sqrt (AJ : ℝ) : ℂ) * (Real.sqrt (Z : ℝ) : ℂ)) := by rw [hsq]
  let g : Fin (k + 1) → ℂ := fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * f j
  let denom : ℂ := ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)
  let ζ : ℂ := Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ))
  have hexp :
      (∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (initialState n k m vStar a) * smtDartState n k m vStar sign θ g a) =
      ∑ w : InvArcClass k,
        c w * ∑ a : (johnsonStarGraph n k m vStar).Dart,
          star (invArcBasisVec n k m vStar w a) * smtDartState n k m vStar sign θ g a := by
    have hinit := initialState_eq_sum_invArcBasisVec (m := m) hk h2k vStar
    have hterm : ∀ a : (johnsonStarGraph n k m vStar).Dart,
        star (initialState n k m vStar a) * smtDartState n k m vStar sign θ g a =
        ∑ w : InvArcClass k,
          c w * (star (invArcBasisVec n k m vStar w a) * smtDartState n k m vStar sign θ g a) := by
      intro a
      rw [hinit]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change star (c w) * star (invArcBasisVec n k m vStar w a) *
        smtDartState n k m vStar sign θ g a = _
      rw [hc_star w]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
  have hterm_sum :
      (∑ w : InvArcClass k, α w * Option.elim (invArcTermIdx w) 0 f) =
      ∑ w : InvArcClass k, α w * Option.elim (invArcOriginIdx w) 0 f := by
    refine (Finset.sum_nbij invArcRev (fun _ _ ↦ Finset.mem_univ _)
      (fun w₁ _ w₂ _ h ↦ invArcRev_involutive.injective h)
      (fun w _ ↦ ⟨invArcRev w, Finset.mem_univ _, invArcRev_involutive w⟩)
      (fun w _ ↦ ?_)).symm
    have hα_rev : α (invArcRev w) = α w := by
      dsimp only [α]
      simp only [invArcRev_isStar_iff, card_invArcSet_invArcRev]
    rw [hα_rev, invArcTermIdx_invArcRev w]
  rw [hexp]
  have hinner_w : ∀ w : InvArcClass k,
      c w * (∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (invArcBasisVec n k m vStar w a) * smtDartState n k m vStar sign θ g a) =
      denom⁻¹ * (α w * Option.elim (invArcTermIdx w) 0 f -
        ζ * (α w * Option.elim (invArcOriginIdx w) 0 f)) := by
    intro w
    dsimp only [g, denom, ζ]
    rw [smtDartState_inner_invArcBasisVec hk h2k hm vStar f w]
    calc c w * (((Real.sqrt (invArcNormWeight n k m w) : ℂ) /
            ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) *
          (Option.elim (invArcTermIdx w) 0 f -
            Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) *
              Option.elim (invArcOriginIdx w) 0 f))
        = ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ *
            ((c w * (Real.sqrt (invArcNormWeight n k m w) : ℂ)) *
              (Option.elim (invArcTermIdx w) 0 f -
                Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) *
                  Option.elim (invArcOriginIdx w) 0 f)) := by
            rw [div_eq_mul_inv]; ring
      _ = ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ *
            (α w * Option.elim (invArcTermIdx w) 0 f -
              Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) *
                (α w * Option.elim (invArcOriginIdx w) 0 f)) := by
            rw [hc_weight w]; ring
  simp_rw [hinner_w, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hterm_sum]
  dsimp only [denom, ζ, α, AJ, Z]
  have hsum_assoc :
      (∑ x : InvArcClass k,
        (if x = .starIn ∨ x = .starOut then 0
          else ((invArcSet n k m vStar x).card : ℂ) /
            ((Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ) *
              (Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ))) *
          Option.elim (invArcOriginIdx x) 0 f) =
      ∑ x : InvArcClass k,
        if x = .starIn ∨ x = .starOut then 0
        else ((invArcSet n k m vStar x).card : ℂ) /
          ((Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ) *
            (Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ)) *
          Option.elim (invArcOriginIdx x) 0 f := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  rw [hsum_assoc, div_eq_mul_inv]
  ring

/-! ### 3. Two-Mode Spectral Approximation and Orthogonal-Complement Bound -/

private noncomputable def dartInner {α : Type*} [Fintype α] (u v : α → ℂ) : ℂ :=
  ∑ a : α, star (u a) * v a

private noncomputable def dartNormSq {α : Type*} [Fintype α] (u : α → ℂ) : ℝ :=
  ∑ a : α, ‖u a‖ ^ 2

private lemma dartInner_self_eq_dartNormSq {α : Type*} [Fintype α] (u : α → ℂ) :
    dartInner u u = (dartNormSq u : ℂ) := by
  dsimp only [dartInner, dartNormSq]
  push_cast
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma dartNormSq_nonneg {α : Type*} [Fintype α] (u : α → ℂ) : 0 ≤ dartNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma dartInner_add_left {α : Type*} [Fintype α] (u₁ u₂ v : α → ℂ) :
    dartInner (u₁ + u₂) v = dartInner u₁ v + dartInner u₂ v := by
  simp only [dartInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

private lemma dartInner_add_right {α : Type*} [Fintype α] (u v₁ v₂ : α → ℂ) :
    dartInner u (v₁ + v₂) = dartInner u v₁ + dartInner u v₂ := by
  simp only [dartInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dartInner_sub_right {α : Type*} [Fintype α] (u v₁ v₂ : α → ℂ) :
    dartInner u (v₁ - v₂) = dartInner u v₁ - dartInner u v₂ := by
  simp only [dartInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dartInner_smul_left {α : Type*} [Fintype α] (c : ℂ) (u v : α → ℂ) :
    dartInner (c • u) v = star c * dartInner u v := by
  simp only [dartInner, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, Finset.mul_sum]

private lemma dartInner_smul_right {α : Type*} [Fintype α] (c : ℂ) (u v : α → ℂ) :
    dartInner u (c • v) = c * dartInner u v := by
  simp only [dartInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

private lemma dartInner_conj_symm {α : Type*} [Fintype α] (u v : α → ℂ) :
    dartInner v u = star (dartInner u v) := by
  simp only [dartInner, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma dartNormSq_add_of_inner_eq_zero {α : Type*} [Fintype α] {u v : α → ℂ}
    (h : dartInner u v = 0) :
    dartNormSq (u + v) = dartNormSq u + dartNormSq v := by
  apply Complex.ofReal_injective
  push_cast
  rw [← dartInner_self_eq_dartNormSq, ← dartInner_self_eq_dartNormSq,
    ← dartInner_self_eq_dartNormSq, dartInner_add_left, dartInner_add_right,
    dartInner_add_right, h, dartInner_conj_symm u v, h, star_zero]
  ring

private lemma dartNormSq_smul {α : Type*} [Fintype α] (c : ℂ) (u : α → ℂ) :
    dartNormSq (c • u) = ‖c‖ ^ 2 * dartNormSq u := by
  simp only [dartNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma real_sq_sum_mul_le {α : Type*} [Fintype α] (x y : α → ℝ) :
    (∑ a : α, x a * y a) ^ 2 ≤ (∑ a : α, x a ^ 2) * (∑ a : α, y a ^ 2) := by
  have hnonneg : 0 ≤ ∑ a : α, ∑ b : α, (x a * y b - x b * y a) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : (∑ a : α, ∑ b : α, (x a * y b - x b * y a) ^ 2) =
      2 * ((∑ a : α, x a ^ 2) * (∑ b : α, y b ^ 2) - (∑ a : α, x a * y a) ^ 2) := by
    have hexp : ∀ a b : α, (x a * y b - x b * y a) ^ 2 =
        x a ^ 2 * y b ^ 2 + x b ^ 2 * y a ^ 2 - 2 * (x a * y a) * (x b * y b) := fun a b ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
    simp only [← Finset.mul_sum]
    ring
  linarith

private lemma norm_dartInner_le_sqrt_mul_sqrt {α : Type*} [Fintype α] (u v : α → ℂ) :
    ‖dartInner u v‖ ≤ Real.sqrt (dartNormSq u) * Real.sqrt (dartNormSq v) := by
  have h1 : ‖dartInner u v‖ ≤ ∑ a : α, ‖u a‖ * ‖v a‖ := by
    calc ‖∑ a : α, star (u a) * v a‖
        ≤ ∑ a : α, ‖star (u a) * v a‖ := norm_sum_le _ _
      _ = ∑ a : α, ‖u a‖ * ‖v a‖ := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [norm_mul, norm_star]
  have h2 : (∑ a : α, ‖u a‖ * ‖v a‖) ≤ Real.sqrt (dartNormSq u) * Real.sqrt (dartNormSq v) := by
    rw [← Real.sqrt_mul (dartNormSq_nonneg u)]
    exact Real.le_sqrt_of_sq_le (real_sq_sum_mul_le (fun a ↦ ‖u a‖) (fun a ↦ ‖v a‖))
  exact h1.trans h2

private lemma dartInner_mulVec_left {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (u v : α → ℂ) :
    dartInner (M *ᵥ u) v = dartInner u (Mᴴ *ᵥ v) := by
  simp only [dartInner, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma dartInner_unitary_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (u v : α → ℂ) :
    dartInner (U *ᵥ u) (U *ᵥ v) = dartInner u v := by
  rw [dartInner_mulVec_left, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private lemma dartNormSq_unitary_pow_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (t : ℕ) (u : α → ℂ) :
    dartNormSq ((U ^ t) *ᵥ u) = dartNormSq u := by
  induction t with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      apply Complex.ofReal_injective
      rw [← dartInner_self_eq_dartNormSq, dartInner_unitary_mulVec U hU,
        dartInner_self_eq_dartNormSq, ih]

private lemma matrix_pow_mulVec_of_eig {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) {ψ : α → ℂ} {ζ : ℂ}
    (heig : U *ᵥ ψ = ζ • ψ) (t : ℕ) :
    (U ^ t) *ᵥ ψ = (ζ ^ t) • ψ := by
  induction t with
  | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]
  | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, ← pow_succ]

private lemma exp_neg_two_mul_I_mul_ne_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) ≠ 1 := by
  rw [← Complex.exp_add]
  intro heq
  have harg : -Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg] at heq
  have him := congrArg Complex.im heq
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsin2 : Real.sin (2 * θ) = 0 := by
    have hneg : Real.sin (-2 * θ) = -Real.sin (2 * θ) := by
      rw [show (-2 * θ : ℝ) = -(2 * θ) by ring, Real.sin_neg]
    linarith
  have hcos_eq : Real.cos θ = 0 := by
    rw [Real.sin_two_mul] at hsin2
    rcases mul_eq_zero.mp hsin2 with h2 | hc
    · exfalso; linarith [mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsin_pos.ne']
    · exact hc
  have hre := congrArg Complex.re heq
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re,
    show (-2 * θ : ℝ) = -(2 * θ) by ring, Real.cos_neg, Real.cos_two_mul, hcos_eq] at hre
  norm_num at hre

private lemma unitary_two_mode_approx_bound {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1)
    (ψ₀ ψPlus ψMinus bw : α → ℂ) (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (heig_plus : U *ᵥ ψPlus = Complex.exp (Complex.I * (θ : ℂ)) • ψPlus)
    (heig_minus : U *ᵥ ψMinus = Complex.exp (-Complex.I * (θ : ℂ)) • ψMinus)
    (hnorm_plus : dartNormSq ψPlus = 1)
    (hnorm_minus : dartNormSq ψMinus = 1)
    (hnorm_init : dartNormSq ψ₀ = 1)
    (hnorm_bw : dartNormSq bw = 1)
    (t : ℕ) :
    ‖dartInner bw ((U ^ t) *ᵥ ψ₀) -
      (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * dartInner ψPlus ψ₀ * dartInner bw ψPlus +
        Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) * dartInner ψMinus ψ₀ *
          dartInner bw ψMinus)‖ ≤
      2 * Real.sqrt (max 0 (1 - (‖dartInner ψPlus ψ₀‖ ^ 2 + ‖dartInner ψMinus ψ₀‖ ^ 2))) := by
  have hinner_plus_self : dartInner ψPlus ψPlus = 1 := by
    rw [dartInner_self_eq_dartNormSq, hnorm_plus, Complex.ofReal_one]
  have hinner_minus_self : dartInner ψMinus ψMinus = 1 := by
    rw [dartInner_self_eq_dartNormSq, hnorm_minus, Complex.ofReal_one]
  have horth : dartInner ψPlus ψMinus = 0 := by
    have h1 := dartInner_unitary_mulVec U hU ψPlus ψMinus
    rw [heig_plus, heig_minus, dartInner_smul_left, dartInner_smul_right] at h1
    have hstar : star (Complex.exp (Complex.I * (θ : ℂ))) =
        Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hfac : (Complex.exp (-Complex.I * (θ : ℂ)) *
        Complex.exp (-Complex.I * (θ : ℂ)) - 1) * dartInner ψPlus ψMinus = 0 := by
      rw [hstar] at h1
      linear_combination h1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (exp_neg_two_mul_I_mul_ne_one hθ))
  have horth' : dartInner ψMinus ψPlus = 0 := by
    rw [dartInner_conj_symm ψPlus ψMinus, horth, star_zero]
  set cPlus : ℂ := dartInner ψPlus ψ₀
  set cMinus : ℂ := dartInner ψMinus ψ₀
  set ψPar : α → ℂ := cPlus • ψPlus + cMinus • ψMinus
  set ψPerp : α → ℂ := ψ₀ - ψPar
  have hperp_plus : dartInner ψPlus ψPerp = 0 := by
    dsimp only [ψPerp, ψPar]
    rw [dartInner_sub_right, dartInner_add_right, dartInner_smul_right, dartInner_smul_right,
      hinner_plus_self, horth]
    dsimp only [cPlus]
    ring
  have hperp_minus : dartInner ψMinus ψPerp = 0 := by
    dsimp only [ψPerp, ψPar]
    rw [dartInner_sub_right, dartInner_add_right, dartInner_smul_right, dartInner_smul_right,
      horth', hinner_minus_self]
    dsimp only [cMinus]
    ring
  have hpar_perp : dartInner ψPar ψPerp = 0 := by
    dsimp only [ψPar]
    rw [dartInner_add_left, dartInner_smul_left, dartInner_smul_left, hperp_plus, hperp_minus]
    ring
  have hdecomp : ψ₀ = ψPar + ψPerp := by
    ext a; simp [ψPerp]
  have hpyth : dartNormSq ψ₀ = dartNormSq ψPar + dartNormSq ψPerp := by
    conv_lhs => rw [hdecomp]
    exact dartNormSq_add_of_inner_eq_zero hpar_perp
  have hpar_norm : dartNormSq ψPar = ‖cPlus‖ ^ 2 + ‖cMinus‖ ^ 2 := by
    have horth_scaled : dartInner (cPlus • ψPlus) (cMinus • ψMinus) = 0 := by
      rw [dartInner_smul_left, dartInner_smul_right, horth]
      ring
    dsimp only [ψPar]
    rw [dartNormSq_add_of_inner_eq_zero horth_scaled, dartNormSq_smul, dartNormSq_smul,
      hnorm_plus, hnorm_minus, mul_one, mul_one]
  have hperp_norm : dartNormSq ψPerp =
      max 0 (1 - (‖cPlus‖ ^ 2 + ‖cMinus‖ ^ 2)) := by
    have heq : dartNormSq ψPerp = 1 - (‖cPlus‖ ^ 2 + ‖cMinus‖ ^ 2) := by
      linarith [hpyth, hpar_norm, hnorm_init]
    rw [heq, max_eq_right (heq ▸ dartNormSq_nonneg ψPerp)]
  have hevolve_decomp : (U ^ t) *ᵥ ψ₀ =
      (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * cPlus) • ψPlus +
        (Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) * cMinus) • ψMinus +
        (U ^ t) *ᵥ ψPerp := by
    rw [hdecomp, Matrix.mulVec_add]
    congr 1
    dsimp only [ψPar]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      matrix_pow_mulVec_of_eig U heig_plus t,
      matrix_pow_mulVec_of_eig U heig_minus t, smul_smul, smul_smul]
    have hp1 : Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) ^ t := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hp2 : Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) =
        Complex.exp (-Complex.I * (θ : ℂ)) ^ t := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hp1, hp2]
    simp only [mul_comm]
  have hdiff_inner :
      dartInner bw ((U ^ t) *ᵥ ψ₀) -
        (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * cPlus * dartInner bw ψPlus +
          Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) * cMinus * dartInner bw ψMinus) =
      dartInner bw ((U ^ t) *ᵥ ψPerp) := by
    rw [hevolve_decomp, dartInner_add_right, dartInner_add_right,
      dartInner_smul_right, dartInner_smul_right]
    ring
  rw [hdiff_inner]
  calc ‖dartInner bw ((U ^ t) *ᵥ ψPerp)‖
      ≤ Real.sqrt (dartNormSq bw) * Real.sqrt (dartNormSq ((U ^ t) *ᵥ ψPerp)) :=
          norm_dartInner_le_sqrt_mul_sqrt _ _
    _ = 1 * Real.sqrt (dartNormSq ψPerp) := by
          rw [hnorm_bw, Real.sqrt_one, dartNormSq_unitary_pow_mulVec U hU]
    _ ≤ 2 * Real.sqrt (dartNormSq ψPerp) := by
          linarith [Real.sqrt_nonneg (dartNormSq ψPerp)]
    _ = 2 * Real.sqrt (max 0 (1 - (‖cPlus‖ ^ 2 + ‖cMinus‖ ^ 2))) := by
          rw [hperp_norm]

/-- Uniform Bessel/Pythagoras truncation bound (`\eqref{eq: approx state}`): for any normalized
eigenvector $g_0$ of $J$ with eigenvalue $\cos\theta$ ($\theta \in (0, \pi)$) and lifted
$U$-eigenvectors $\ket{\psi_{\pm\theta}}$, the error of approximating
$\braket{\mathcal{W} | \psi_t}$ by the two-mode expansion
$e^{it\theta}\braket{\psi_\theta | \psi_0}\braket{\mathcal{W} | \psi_\theta} +
e^{-it\theta}\braket{\psi_{-\theta} | \psi_0}\braket{\mathcal{W} | \psi_{-\theta}}$
is uniformly bounded in $t$ by
$2\sqrt{\max(0, 1 - |\braket{\psi_\theta | \psi_0}|^2 - |\braket{\psi_{-\theta} | \psi_0}|^2)}$. -/
theorem evolveState_inner_invArcBasisVec_approx {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (hm : 1 ≤ m) (vStar : JohnsonVertex n k) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    {g₀ : Fin (k + 1) → ℝ} (hg₀_norm : ∑ j : Fin (k + 1), g₀ j ^ 2 = 1)
    (hg₀_eig : symWalkMatrix n k m *ᵥ g₀ = Real.cos θ • g₀)
    (w : InvArcClass k) (t : ℕ) :
    let ψPlus := smtDartState n k m vStar 1 θ (fun j ↦ (g₀ j : ℂ));
    let ψMinus := smtDartState n k m vStar (-1) θ (fun j ↦ (g₀ j : ℂ));
    ‖(∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (invArcBasisVec n k m vStar w a) * evolveState n k m vStar t a) -
      (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
          (∑ a, star (ψPlus a) * initialState n k m vStar a) *
          (∑ a, star (invArcBasisVec n k m vStar w a) * ψPlus a) +
        Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) *
          (∑ a, star (ψMinus a) * initialState n k m vStar a) *
          (∑ a, star (invArcBasisVec n k m vStar w a) * ψMinus a))‖ ≤
      2 * Real.sqrt (max 0 (1 - (‖∑ a, star (ψPlus a) * initialState n k m vStar a‖ ^ 2 +
        ‖∑ a, star (ψMinus a) * initialState n k m vStar a‖ ^ 2))) := by
  dsimp only
  let gC : Fin (k + 1) → ℂ := fun j ↦ (g₀ j : ℂ)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hgC_eig : (symWalkMatrix n k m).map Complex.ofReal *ᵥ gC = (Real.cos θ : ℂ) • gC := by
    ext j
    have hev := congrFun hg₀_eig j
    have hcast : ((symWalkMatrix n k m *ᵥ g₀) j : ℂ) = ((Real.cos θ • g₀) j : ℂ) :=
      congrArg Complex.ofReal hev
    simp only [gC, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul] at hcast ⊢
    exact hcast
  have hgC_norm : ∑ j : Fin (k + 1), ‖gC j‖ ^ 2 = 1 := by
    simp only [gC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact hg₀_norm
  have heig_plus : groverWalkOp n k m vStar *ᵥ smtDartState n k m vStar 1 θ gC =
      Complex.exp (Complex.I * (θ : ℂ)) • smtDartState n k m vStar 1 θ gC := by
    have h := smtDartState_eigenvector hk h2k vStar (Or.inl rfl) hgC_eig
    have harg : ((1 : ℝ) : ℂ) * Complex.I * (θ : ℂ) = Complex.I * (θ : ℂ) := by
      simp only [Complex.ofReal_one, one_mul]
    simpa only [harg] using h
  have heig_minus : groverWalkOp n k m vStar *ᵥ smtDartState n k m vStar (-1) θ gC =
      Complex.exp (-Complex.I * (θ : ℂ)) • smtDartState n k m vStar (-1) θ gC := by
    have h := smtDartState_eigenvector hk h2k vStar (Or.inr rfl) hgC_eig
    have harg : ((-1 : ℝ) : ℂ) * Complex.I * (θ : ℂ) = -Complex.I * (θ : ℂ) := by
      push_cast; ring
    simpa only [harg] using h
  have hnorm_plus : dartNormSq (smtDartState n k m vStar 1 θ gC) = 1 :=
    (smtDartState_norm_sq hk h2k vStar hsin_ne (Or.inl rfl) hgC_eig).trans hgC_norm
  have hnorm_minus : dartNormSq (smtDartState n k m vStar (-1) θ gC) = 1 :=
    (smtDartState_norm_sq hk h2k vStar hsin_ne (Or.inr rfl) hgC_eig).trans hgC_norm
  have hnorm_init : dartNormSq (initialState n k m vStar) = 1 :=
    initialState_norm_sq vStar hk (by omega)
  have hnorm_bw : dartNormSq (invArcBasisVec n k m vStar w) = 1 := by
    apply Complex.ofReal_injective
    rw [← dartInner_self_eq_dartNormSq]
    simpa [dartInner] using invArcBasisVec_orthonormal hk h2k hm vStar w w
  exact unitary_two_mode_approx_bound (groverWalkOp n k m vStar)
    (conjTranspose_mul_groverWalkOp n k m vStar)
    (initialState n k m vStar) (smtDartState n k m vStar 1 θ gC)
    (smtDartState n k m vStar (-1) θ gC) (invArcBasisVec n k m vStar w)
    θ hθ heig_plus heig_minus hnorm_plus hnorm_minus hnorm_init hnorm_bw t

/-! ### 4. Leaf-Arc One-Step Reflection and Star Finding Probability -/

private lemma invArcBasisVec_apply {n k m : ℕ} (vStar : JohnsonVertex n k)
    (w : InvArcClass k) (a : (johnsonStarGraph n k m vStar).Dart) :
    invArcBasisVec n k m vStar w a =
      if a ∈ invArcSet n k m vStar w then
        (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ)⁻¹
      else 0 := rfl

private lemma mem_invArcSet_starIn_iff {n k m : ℕ} (vStar : JohnsonVertex n k)
    (a : (johnsonStarGraph n k m vStar).Dart) :
    a ∈ invArcSet n k m vStar .starIn ↔ isStarInDart a := by
  change a ∈ Finset.univ.filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_invArcSet_starOut_iff {n k m : ℕ} (vStar : JohnsonVertex n k)
    (a : (johnsonStarGraph n k m vStar).Dart) :
    a ∈ invArcSet n k m vStar .starOut ↔ isStarOutDart a := by
  change a ∈ Finset.univ.filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact one-step reflection between incoming and outgoing star-arc components:
$\psi_{t+1}(S_+) = -\psi_t(S_-)$ for all $t \in \mathbb{N}$ (from $U\ket{a} = -\ket{a^{-1}}$
for $a \in S_-$). -/
theorem evolveState_starIn_step_eq_neg_starOut {n k m : ℕ} (vStar : JohnsonVertex n k) (t : ℕ) :
    (∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar .starIn a) * evolveState n k m vStar (t + 1) a) =
      -(∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (invArcBasisVec n k m vStar .starOut a) * evolveState n k m vStar t a) := by
  let φ := evolveState n k m vStar t
  have hstep : ∀ a : (johnsonStarGraph n k m vStar).Dart,
      isStarInDart a → evolveState n k m vStar (t + 1) a = -φ a.symm := by
    intro a ha
    rw [evolveState_succ, Matrix.mulVec, dotProduct]
    change ∑ b, groverWalkOp n k m vStar a b * φ b = -φ a.symm
    obtain ⟨i, hfst, _⟩ := ha
    rw [Finset.sum_eq_single a.symm
      (fun b _ hb ↦ by
        have hne : a ≠ b.symm := fun h ↦ hb (by simp [h])
        have hnot : ¬ (b.snd = a.fst ∧ ∃ w, b.snd = .inl w) := by
          rw [hfst]; rintro ⟨h1, w, h2⟩; rw [h1] at h2; cases h2
        simp only [groverWalkOp_apply, hne, hnot, ↓reduceIte, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hnot_w : ¬ ∃ w, a.symm.snd = .inl w := by
      have hs : a.symm.snd = .inr i := hfst
      rw [hs]; rintro ⟨w, h⟩; cases h
    simp only [groverWalkOp_apply, SimpleGraph.Dart.symm_symm, ↓reduceIte, hnot_w,
      neg_mul, one_mul]
  have hbasis_symm : ∀ a : (johnsonStarGraph n k m vStar).Dart,
      invArcBasisVec n k m vStar .starIn a.symm = invArcBasisVec n k m vStar .starOut a := by
    intro a
    rw [invArcBasisVec_apply, invArcBasisVec_apply, card_invArcSet vStar .starIn,
      card_invArcSet vStar .starOut]
    simp only [mem_invArcSet_starIn_iff, mem_invArcSet_starOut_iff, isStarInDart_symm]
  have hbij :
      (∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (invArcBasisVec n k m vStar .starIn a) * evolveState n k m vStar (t + 1) a) =
      ∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (invArcBasisVec n k m vStar .starIn a.symm) *
          evolveState n k m vStar (t + 1) a.symm := by
    refine (Finset.sum_nbij SimpleGraph.Dart.symm
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ by simpa using congrArg SimpleGraph.Dart.symm h)
      (fun a _ ↦ ⟨a.symm, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)).symm
  rw [hbij, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : isStarOutDart a
  · have ha_symm : isStarInDart a.symm := (isStarInDart_symm a).mpr ha
    rw [hbasis_symm, hstep a.symm ha_symm, SimpleGraph.Dart.symm_symm]
    dsimp only [φ]
    ring
  · have hzero : invArcBasisVec n k m vStar .starOut a = 0 := by
      rw [invArcBasisVec_apply]
      simp only [mem_invArcSet_starOut_iff, ha, ↓reduceIte]
    rw [hbasis_symm, hzero]
    simp

/-- Concrete counterexample to the transposed display $\psi_{t+1}(S_-) = -\psi_t(S_+)$ on
line 1090 of `main.tex`: for $n = 3, k = 1, m = 1, t = 0$, $\psi_1(S_-) = \frac{4}{3\sqrt{6}} \ne 0
= -\psi_0(S_+)$. -/
theorem not_evolveState_starOut_step_eq_neg_starIn_example :
    let vStar := canonicalCenter 3 1 (by omega)
    (∑ a : (johnsonStarGraph 3 1 1 vStar).Dart,
      star (invArcBasisVec 3 1 1 vStar .starOut a) * evolveState 3 1 1 vStar 1 a) ≠
      -(∑ a : (johnsonStarGraph 3 1 1 vStar).Dart,
        star (invArcBasisVec 3 1 1 vStar .starIn a) * evolveState 3 1 1 vStar 0 a) := by
  dsimp only
  let vStar := canonicalCenter 3 1 (by omega)
  have hrhs :
      -(∑ a : (johnsonStarGraph 3 1 1 vStar).Dart,
        star (invArcBasisVec 3 1 1 vStar .starIn a) * evolveState 3 1 1 vStar 0 a) = 0 := by
    simp only [evolveState_zero, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : isStarInDart a
    · have hnotJ : ¬ isJohnsonDart a := by
        rw [not_isJohnsonDart_iff_isStarDart]
        exact Or.inl ha
      simp only [initialState_apply, hnotJ, ↓reduceIte, mul_zero]
    · rw [invArcBasisVec_apply]
      simp only [mem_invArcSet_starIn_iff, ha, ↓reduceIte, star_zero, zero_mul]
  rw [hrhs]
  let aOut : (johnsonStarGraph 3 1 1 vStar).Dart :=
    ⟨(.inl vStar, .inr ⟨0, by omega⟩), rfl⟩
  have haOut_only : ∀ a : (johnsonStarGraph 3 1 1 vStar).Dart,
      isStarOutDart a ↔ a = aOut := by
    intro a
    refine ⟨fun ⟨i, hfst, hsnd⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨0, by omega⟩, rfl, rfl⟩⟩
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd)
  have hsum_single :
      (∑ a : (johnsonStarGraph 3 1 1 vStar).Dart,
        star (invArcBasisVec 3 1 1 vStar .starOut a) * evolveState 3 1 1 vStar 1 a) =
      evolveState 3 1 1 vStar 1 aOut := by
    rw [Finset.sum_eq_single aOut
      (fun a _ hne ↦ by
        have hnot : ¬ isStarOutDart a := fun h ↦ hne ((haOut_only a).mp h)
        rw [invArcBasisVec_apply]
        simp only [mem_invArcSet_starOut_iff, hnot, ↓reduceIte, star_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have haOut : isStarOutDart aOut := ⟨⟨0, by omega⟩, rfl, rfl⟩
    rw [invArcBasisVec_apply, card_invArcSet vStar .starOut]
    simp only [mem_invArcSet_starOut_iff, haOut, ↓reduceIte, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, inv_one, star_one, one_mul]
  rw [hsum_single]
  have hev1 : evolveState 3 1 1 vStar 1 aOut =
      (2 / 3 : ℂ) * ∑ b : (johnsonStarGraph 3 1 1 vStar).Dart,
        if isJohnsonDart b ∧ b.snd = .inl vStar then
          (Real.sqrt ((1 * (3 - 1) * Nat.choose 3 1 : ℕ) : ℝ) : ℂ)⁻¹ else 0 := by
    change evolveState 3 1 1 vStar (0 + 1) aOut = _
    rw [evolveState_succ, evolveState_zero, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdeg : ((johnsonStarGraph 3 1 1 vStar).degree (.inl vStar) : ℂ) = 3 := by
      rw [johnsonStarGraph_degree_inl_vStar]
      norm_num
    rcases h1 : b.fst with u | i <;> rcases h2 : b.snd with w | j
    · have hnot_symm : aOut ≠ b.symm := fun h ↦ by
        have hs : aOut.toProd.2 = b.toProd.1 := congrArg (fun d ↦ d.toProd.2) h
        rw [h1] at hs
        cases hs
      have hJ : isJohnsonDart b := ⟨u, w, h1, h2⟩
      by_cases hw : w = vStar
      · subst hw
        have haOut_fst : aOut.fst = .inl vStar := rfl
        have hb_snd : b.snd = aOut.fst := h2.trans haOut_fst.symm
        have hdeg_b : ((johnsonStarGraph 3 1 1 vStar).degree b.snd : ℂ) = 3 := by
          rw [h2]; exact hdeg
        have hex : ∃ w, aOut.fst = .inl w := ⟨vStar, haOut_fst⟩
        simp only [groverWalkOp_apply, initialState_apply, hnot_symm, hb_snd, hJ, hex,
          and_self, ↓reduceIte, hdeg_b]
      · have haOut_fst : aOut.fst = .inl vStar := rfl
        simp only [groverWalkOp_apply, hnot_symm, h2, haOut_fst, Sum.inl.inj_iff, hw,
          false_and, ↓reduceIte, zero_mul, and_false, mul_zero]
    · simp [initialState_apply, h2]
    · simp [initialState_apply, h1]
    · simp [initialState_apply, h1]
  rw [hev1]
  have hsum_pos :
      (∑ b : (johnsonStarGraph 3 1 1 vStar).Dart,
        if isJohnsonDart b ∧ b.snd = .inl vStar then
          (Real.sqrt ((1 * (3 - 1) * Nat.choose 3 1 : ℕ) : ℝ) : ℂ)⁻¹ else 0) =
      (((Finset.univ.filter fun b : (johnsonStarGraph 3 1 1 vStar).Dart ↦
          isJohnsonDart b ∧ b.snd = .inl vStar).card : ℕ) : ℂ) *
        (Real.sqrt ((1 * (3 - 1) * Nat.choose 3 1 : ℕ) : ℝ) : ℂ)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_pos]
  have hw_ex : ∃ w : JohnsonVertex 3 1, w ≠ vStar := by
    refine ⟨⟨{⟨1, by omega⟩}, by simp⟩, fun h ↦ ?_⟩
    have hmem : (⟨1, by omega⟩ : Fin 3) ∈ vStar.1 := by
      rw [← h]; exact Finset.mem_singleton_self _
    have hlt := (mem_canonicalCenter_iff (by omega : 1 ≤ 3) ⟨1, by omega⟩).mp hmem
    dsimp at hlt
    omega
  obtain ⟨w, hw_ne⟩ := hw_ex
  have hadj_wv : (SimpleGraph.johnsonGraph (Fin 3) 1).Adj w vStar := by
    rw [SimpleGraph.johnsonGraph_adj]
    have hinter : w.1 ∩ vStar.1 = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxw hxv
      apply hw_ne
      apply Subtype.ext
      have hw1 := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxw)
        (by simp [w.2])
      have hv1 := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxv)
        (by simp [vStar.2])
      exact hw1.symm.trans hv1
    rw [hinter]
    simp
  let b0 : (johnsonStarGraph 3 1 1 vStar).Dart := ⟨(.inl w, .inl vStar), hadj_wv⟩
  have hb0_mem : b0 ∈ Finset.univ.filter fun b : (johnsonStarGraph 3 1 1 vStar).Dart ↦
      isJohnsonDart b ∧ b.snd = .inl vStar := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨w, vStar, rfl, rfl⟩, rfl⟩
  have hcard_ne : (((Finset.univ.filter fun b : (johnsonStarGraph 3 1 1 vStar).Dart ↦
      isJohnsonDart b ∧ b.snd = .inl vStar).card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨b0, hb0_mem⟩).ne'
  have hsqrt_ne : (Real.sqrt ((1 * (3 - 1) * Nat.choose 3 1 : ℕ) : ℝ) : ℂ)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    apply (Real.sqrt_pos.mpr _).ne'
    exact Nat.cast_pos.mpr (by decide)
  exact mul_ne_zero (by norm_num) (mul_ne_zero hcard_ne hsqrt_ne)

private def leafPermVertex {n k m : ℕ} (σ : Equiv.Perm (Fin m)) :
    JohnsonStarVertex n k m ≃ JohnsonStarVertex n k m :=
  Equiv.sumCongr (Equiv.refl _) σ

private def leafPermDart {n k m : ℕ} (vStar : JohnsonVertex n k) (σ : Equiv.Perm (Fin m)) :
    (johnsonStarGraph n k m vStar).Dart ≃ (johnsonStarGraph n k m vStar).Dart where
  toFun a := ⟨(leafPermVertex σ a.fst, leafPermVertex σ a.snd), by
    have hadj := a.adj
    rcases h1 : a.fst with u | i <;> rcases h2 : a.snd with w | j <;>
      simp_all [leafPermVertex]⟩
  invFun a := ⟨(leafPermVertex σ.symm a.fst, leafPermVertex σ.symm a.snd), by
    have hadj := a.adj
    rcases h1 : a.fst with u | i <;> rcases h2 : a.snd with w | j <;>
      simp_all [leafPermVertex]⟩
  left_inv a := by
    ext <;> cases h : a.fst <;> cases h' : a.snd <;> simp [leafPermVertex, h, h']
  right_inv a := by
    ext <;> cases h : a.fst <;> cases h' : a.snd <;> simp [leafPermVertex, h, h']

private lemma leafPermDart_fst {n k m : ℕ} (vStar : JohnsonVertex n k)
    (σ : Equiv.Perm (Fin m)) (a : (johnsonStarGraph n k m vStar).Dart) :
    (leafPermDart vStar σ a).fst = leafPermVertex σ a.fst := rfl

private lemma leafPermDart_snd {n k m : ℕ} (vStar : JohnsonVertex n k)
    (σ : Equiv.Perm (Fin m)) (a : (johnsonStarGraph n k m vStar).Dart) :
    (leafPermDart vStar σ a).snd = leafPermVertex σ a.snd := rfl

private lemma degree_leafPermVertex {n k m : ℕ} (vStar : JohnsonVertex n k)
    (σ : Equiv.Perm (Fin m)) (v : JohnsonStarVertex n k m) :
    (johnsonStarGraph n k m vStar).degree (leafPermVertex σ v) =
      (johnsonStarGraph n k m vStar).degree v := by
  cases v with
  | inl u => rfl
  | inr i =>
      exact (johnsonStarGraph_degree_inr vStar (σ i)).trans
        (johnsonStarGraph_degree_inr vStar i).symm

private lemma evolveState_leafPermDart {n k m : ℕ} (vStar : JohnsonVertex n k)
    (σ : Equiv.Perm (Fin m)) (t : ℕ) (a : (johnsonStarGraph n k m vStar).Dart) :
    evolveState n k m vStar t (leafPermDart vStar σ a) = evolveState n k m vStar t a := by
  induction t generalizing a with
  | zero =>
      simp only [evolveState_zero, initialState_apply, isJohnsonDart_iff]
      cases h1 : a.fst <;> cases h2 : a.snd <;> simp [leafPermDart, leafPermVertex, h1, h2]
  | succ t ih =>
      rw [evolveState_succ, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp (leafPermDart vStar σ)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [ih b]
      congr 1
      have hsymm : (leafPermDart vStar σ b).symm = leafPermDart vStar σ b.symm := by
        ext <;> rfl
      have hiff1 : leafPermDart vStar σ a = (leafPermDart vStar σ b).symm ↔ a = b.symm := by
        rw [hsymm]
        exact (leafPermDart vStar σ).injective.eq_iff
      have hiff2 : (leafPermDart vStar σ b).snd = (leafPermDart vStar σ a).fst ↔
          b.snd = a.fst := by
        rw [leafPermDart_snd, leafPermDart_fst]
        exact (leafPermVertex σ).injective.eq_iff
      rw [groverWalkOp_apply, groverWalkOp_apply]
      simp only [hiff1, hiff2]
      rcases hb : b.snd with w | j
      · have hdeg : (johnsonStarGraph n k m vStar).degree (leafPermDart vStar σ b).snd =
            (johnsonStarGraph n k m vStar).degree (.inl w) := by
          rw [leafPermDart_snd, degree_leafPermVertex, hb]
        have hb' : (leafPermDart vStar σ b).snd = .inl w := by
          rw [leafPermDart_snd, hb]; rfl
        simp [hb', hdeg]
      · have hb' : (leafPermDart vStar σ b).snd = .inr (σ j) := by
          rw [leafPermDart_snd, hb]; rfl
        simp [hb']

private lemma norm_sq_sum_const_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {m : ℕ} (hm : 1 ≤ m) (hcard : S.card = m) (c : ℂ) :
    (∑ _a ∈ S, ‖c‖ ^ 2) =
      ‖∑ a : α, star (if a ∈ S then (Real.sqrt (S.card : ℝ) : ℂ)⁻¹ else 0) * c‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_ne : (Real.sqrt (m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm_pos).ne'
  have hsum : (∑ a : α, star (if a ∈ S then (Real.sqrt (S.card : ℝ) : ℂ)⁻¹ else 0) * c) =
      (Real.sqrt (m : ℝ) : ℂ) * c := by
    have hite : ∀ a : α,
        star (if a ∈ S then (Real.sqrt (S.card : ℝ) : ℂ)⁻¹ else 0) * c =
        if a ∈ S then (Real.sqrt (m : ℝ) : ℂ)⁻¹ * c else 0 := fun a ↦ by
      by_cases ha : a ∈ S
      · simp [ha, hcard]
      · simp [ha]
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard, nsmul_eq_mul]
    have hm_sq : ((m : ℕ) : ℂ) = (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le, Complex.ofReal_natCast]
    rw [hm_sq]
    field_simp [hsm_ne]
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hm_pos.le]

/-- Star finding probability in the $A^{\mathrm{inv}}$ basis:
$p_s(t) = |\psi_t(S_+)|^2 + |\psi_t(S_-)|^2$ for $1 \le m$. -/
theorem starFindingProb_eq_normSq_starIn_add_starOut {n k m : ℕ} (hm : 1 ≤ m)
    (vStar : JohnsonVertex n k) (t : ℕ) :
    starFindingProb n k m vStar t =
      ‖∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (invArcBasisVec n k m vStar .starIn a) * evolveState n k m vStar t a‖ ^ 2 +
      ‖∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (invArcBasisVec n k m vStar .starOut a) * evolveState n k m vStar t a‖ ^ 2 := by
  let i0 : Fin m := ⟨0, hm⟩
  let aIn0 : (johnsonStarGraph n k m vStar).Dart := ⟨(.inr i0, .inl vStar), rfl⟩
  let aOut0 : (johnsonStarGraph n k m vStar).Dart := ⟨(.inl vStar, .inr i0), rfl⟩
  have hconst_in : ∀ a ∈ Finset.univ.filter
      (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)),
      evolveState n k m vStar t a = evolveState n k m vStar t aIn0 := by
    intro a ha
    obtain ⟨i, hfst, hsnd⟩ := (Finset.mem_filter.mp ha).2
    have ha_eq : a = leafPermDart vStar (Equiv.swap i0 i) aIn0 := by
      refine SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
      · rw [leafPermDart_fst]
        dsimp only [aIn0, leafPermVertex]
        rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_left, ← hfst]
      · rw [leafPermDart_snd]
        dsimp only [aIn0, leafPermVertex]
        rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, hsnd]
    rw [ha_eq, evolveState_leafPermDart]
  have hconst_out : ∀ a ∈ Finset.univ.filter
      (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar)),
      evolveState n k m vStar t a = evolveState n k m vStar t aOut0 := by
    intro a ha
    obtain ⟨i, hfst, hsnd⟩ := (Finset.mem_filter.mp ha).2
    have ha_eq : a = leafPermDart vStar (Equiv.swap i0 i) aOut0 := by
      refine SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
      · rw [leafPermDart_fst]
        dsimp only [aOut0, leafPermVertex]
        rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, hfst]
      · rw [leafPermDart_snd]
        dsimp only [aOut0, leafPermVertex]
        rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_left, ← hsnd]
    rw [ha_eq, evolveState_leafPermDart]
  rw [starFindingProb_eq_sum_starIn_add_starOut]
  congr 1
  · calc (∑ a ∈ Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)),
            ‖evolveState n k m vStar t a‖ ^ 2)
        = ∑ _a ∈ Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)),
            ‖evolveState n k m vStar t aIn0‖ ^ 2 :=
            Finset.sum_congr rfl fun a ha ↦ by rw [hconst_in a ha]
      _ = ‖∑ a : (johnsonStarGraph n k m vStar).Dart,
            star (invArcBasisVec n k m vStar .starIn a) * evolveState n k m vStar t a‖ ^ 2 := by
            change ∑ _a ∈ invArcSet n k m vStar .starIn, _ = _
            rw [norm_sq_sum_const_of_card_eq (invArcSet n k m vStar .starIn) hm
              (card_invArcSet vStar .starIn) (evolveState n k m vStar t aIn0)]
            congr 2
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : a ∈ invArcSet n k m vStar .starIn
            · have ha' : isStarInDart a := (mem_invArcSet_starIn_iff vStar a).mp ha
              rw [invArcBasisVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
                hconst_in a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩)]
            · rw [invArcBasisVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
              simp only [star_zero, zero_mul]
  · calc (∑ a ∈ Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar)),
            ‖evolveState n k m vStar t a‖ ^ 2)
        = ∑ _a ∈ Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar)),
            ‖evolveState n k m vStar t aOut0‖ ^ 2 :=
            Finset.sum_congr rfl fun a ha ↦ by rw [hconst_out a ha]
      _ = ‖∑ a : (johnsonStarGraph n k m vStar).Dart,
            star (invArcBasisVec n k m vStar .starOut a) * evolveState n k m vStar t a‖ ^ 2 := by
            change ∑ _a ∈ invArcSet n k m vStar .starOut, _ = _
            rw [norm_sq_sum_const_of_card_eq (invArcSet n k m vStar .starOut) hm
              (card_invArcSet vStar .starOut) (evolveState n k m vStar t aOut0)]
            congr 2
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : a ∈ invArcSet n k m vStar .starOut
            · have ha' : isStarOutDart a := (mem_invArcSet_starOut_iff vStar a).mp ha
              rw [invArcBasisVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
                hconst_out a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩)]
            · rw [invArcBasisVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
              simp only [star_zero, zero_mul]

end Papers.arxiv_2411_01468
