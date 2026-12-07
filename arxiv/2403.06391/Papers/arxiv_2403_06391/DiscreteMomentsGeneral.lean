module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.BirthDeathSpectral
public import Papers.arxiv_2403_06391.HeisenbergClosure

/-!
# Exact Krylov Moments and Moment Scaling for Finite Discrete Systems

Formalizes the general moment evaluation of Section 5 and Proposition
`\label{prop:scale}` (`main.tex:714-933`) of Ryu Sasaki, *Towards verifications of Krylov
complexity* (`arXiv:2403.06391v2`): matrix elements of `\eta` and `\eta \mathcal{L}\eta` from the
three-term recurrence (`\eqref{etan}`--`\eqref{neta2n}`), automatic proof of the double-commutator
relation (`\eqref{twocom}`) in the eigenbasis, Theorem `\label{theo:main}` (`\eqref{mainth}`),
endomorphisms, end-to-end birth-death packaging, gauge invariance, and
Proposition `\label{prop:scale}` with its Case-1 `b_2 = 0` repair (`\mu_2 = \lambda^2` stops at
`\mathcal{O}_1`).

## Main declarations

- `three_term_matrix_elements`: eigenbasis matrix elements of `\eta`, `\eta^2`, and
  `\eta \mathcal{L}\eta` (`\eqref{etan}`--`\eqref{neta2n}`).
- `twocom_of_three_term`: derivation of `\eqref{twocom}` in the eigenbasis from three-term
  recurrence data.
- `krylovMoment_discrete_exact`: Theorem `\label{theo:main}` (`\eqref{mainth}`).
- `discrete_system_moments_of_data`: end-to-end derivation from birth-death, difference equation,
  and three-term recurrence data.
- `three_term_prod_gauge_indep`: gauge invariance of `A_n C_{n+1}`.
- `prop_scale_constant_sharp`, `prop_scale_geometric_sharp`, `exists_const_moments_stops_at_one`:
  sharp Proposition `\label{prop:scale}` and `2 × 2` Case-1 counterexample.

## Source correspondence

- `main.tex` `\label{sec:mu2m}` (`main.tex:714-933`), including `\label{normindep}`, equations
  `\eqref{etan}`--`\eqref{mainth}`, and
  `\eqref{b30}` (`arXiv:2403.06391v2`).

## Formalization Notes

- Proposition `\label{prop:scale}` (`main.tex:922-933`) omits `0 < \mu_2 < \lambda^2`: when
  `\mu_2 = \lambda^2`, `b_2 = 0` and Lanczos stops at `\mathcal{O}_1` rather than `\mathcal{O}_2`.
  Established by `prop_scale_geometric_sharp` and `exists_const_moments_stops_at_one`.
-/

noncomputable section

open Complex Finset Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

section MomentEvaluationAndScaling

/-- Squared Frobenius norm of `realDiagOp (fun x : Fin (N + 1) ↦ η x.val)` as a `range (N + 1)`
sum (`\eqref{ozerodef}`). -/
lemma norm_sq_realDiagOp_nat (N : ℕ) (η : ℕ → ℝ) :
    ‖realDiagOp (fun x : Fin (N + 1) ↦ η x.val)‖ ^ 2 = ∑ x ∈ range (N + 1), η x ^ 2 := by
  rw [norm_sq_realDiagOp, Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ η x ^ 2)]

lemma realDiagOp_nat_ne_zero_of_ne {N : ℕ} {η : ℕ → ℝ} {x : ℕ} (hx : x ≤ N) (hη : η x ≠ 0) :
    (realDiagOp fun y : Fin (N + 1) ↦ η y.val) ≠ 0 := by
  intro h0
  have hxx := congr_arg (fun M : OpMat N ↦
    M ⟨x, Nat.lt_succ_of_le hx⟩ ⟨x, Nat.lt_succ_of_le hx⟩) h0
  simp [hη] at hxx

lemma norm_sq_realDiagOp_nat_pos {N : ℕ} {η : ℕ → ℝ}
    (hη0 : (realDiagOp fun x : Fin (N + 1) ↦ η x.val) ≠ 0) :
    0 < ∑ x ∈ range (N + 1), η x ^ 2 := by
  rw [← norm_sq_realDiagOp_nat]
  exact pow_pos (norm_pos_iff.mpr hη0) 2

/-- Matrix elements of `η` and `η ℒη` in the eigenbasis `U` from the three-term recurrence
(`\eqref{etan}`--`\eqref{neta2n}`). -/
theorem three_term_matrix_elements {N : ℕ} {H U : OpMat N} {η : ℕ → ℝ}
    {E w d : ℕ → ℝ} {P : ℕ → ℝ → ℝ}
    {A C ap am : ℕ → ℝ}
    (hU_apply : ∀ (x n : Fin (N + 1)),
      U x n = ((Real.sqrt (w x.val) * P n.val (η x.val) * d n.val : ℝ) : ℂ))
    (hU_left : Uᴴ * U = 1) (hU_right : U * Uᴴ = 1)
    (hHU : H = spectralOp U fun n ↦ (E n.val : ℂ))
    (hd_pos : ∀ n, n ≤ N → 0 < d n)
    (h3term : ∀ n, n ≤ N → ∀ x, x ≤ N →
      η x * P n (η x) = A n * (P (n + 1) (η x) - P n (η x)) +
        C n * (P (n - 1) (η x) - P n (η x)))
    (hC0 : C 0 = 0) (hAN : A N = 0)
    (halp : ∀ n, n < N → E (n + 1) - E n = ap n)
    (halm : ∀ n, 1 ≤ n → n ≤ N → E (n - 1) - E n = am n) :
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    (∀ n : Fin (N + 1), (Uᴴ * ηMat * U) n n = ((-(A n.val + C n.val) : ℝ) : ℂ)) ∧
    (∀ m n : Fin (N + 1), m.val ≠ n.val → m.val ≠ n.val + 1 → n.val ≠ m.val + 1 →
      (Uᴴ * ηMat * U) m n = 0) ∧
    (∀ n : ℕ, (hn : n < N) →
      (Uᴴ * ηMat * U) ⟨n + 1, by omega⟩ ⟨n, by omega⟩ =
        ((A n * (d n / d (n + 1)) : ℝ) : ℂ) ∧
      (Uᴴ * ηMat * U) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ =
        ((C (n + 1) * (d (n + 1) / d n) : ℝ) : ℂ) ∧
      (Uᴴ * ηMat * U) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ =
        (Uᴴ * ηMat * U) ⟨n + 1, by omega⟩ ⟨n, by omega⟩ ∧
      (Uᴴ * ηMat * U) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ^ 2 = ((A n * C (n + 1) : ℝ) : ℂ)) ∧
    (∀ n : Fin (N + 1),
      (Uᴴ * (ηMat * ηMat) * U) n n =
        (((A n.val + C n.val) ^ 2 +
          (if n.val < N then A n.val * C (n.val + 1) else 0) +
          (if 1 ≤ n.val then A (n.val - 1) * C n.val else 0) : ℝ) : ℂ)) ∧
    (∀ n : Fin (N + 1),
      (Uᴴ * (ηMat * liouville H ηMat) * U) n n =
        (((if n.val < N then A n.val * C (n.val + 1) * ap n.val else 0) +
          (if 1 ≤ n.val then A (n.val - 1) * C n.val * am n.val else 0) : ℝ) : ℂ)) := by
  intro ηMat
  have hreal_U : ∀ x n : Fin (N + 1), starRingEnd ℂ (U x n) = U x n := by
    intro x n; rw [hU_apply]; exact Complex.conj_ofReal _
  have hmat_entry : ∀ m n : Fin (N + 1),
      (Uᴴ * ηMat * U) m n = ∑ x : Fin (N + 1), U x m * ((η x.val : ℂ) * U x n) := by
    intro m n
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp only [Matrix.conjTranspose_apply, Complex.star_def, hreal_U, ηMat, realDiagOp_apply,
        ↓reduceIte]
      ring
    · intro y _ hyx
      simp [ηMat, realDiagOp_apply, hyx]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have hsym_eta : ∀ m n : Fin (N + 1), (Uᴴ * ηMat * U) m n = (Uᴴ * ηMat * U) n m := by
    intro m n
    rw [hmat_entry, hmat_entry]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  have hcol : ∀ m n : Fin (N + 1),
      (Uᴴ * ηMat * U) m n =
        (-(A n.val + C n.val) : ℂ) * (Uᴴ * U) m n +
        (if hn : n.val < N then
          ((A n.val * (d n.val / d (n.val + 1)) : ℝ) : ℂ) * (Uᴴ * U) m ⟨n.val + 1, by omega⟩
        else 0) +
        (if hn1 : 1 ≤ n.val then
          ((C n.val * (d n.val / d (n.val - 1)) : ℝ) : ℂ) * (Uᴴ * U) m ⟨n.val - 1, by omega⟩
        else 0) := by
    intro m n
    have hnN : n.val ≤ N := Nat.lt_succ_iff.mp n.isLt
    rw [hmat_entry]
    have hterm : ∀ x : Fin (N + 1),
        U x m * ((η x.val : ℂ) * U x n) =
          (-(A n.val + C n.val) : ℂ) * (U x m * U x n) +
          (if hn : n.val < N then
            ((A n.val * (d n.val / d (n.val + 1)) : ℝ) : ℂ) *
              (U x m * U x ⟨n.val + 1, by omega⟩)
          else 0) +
          (if hn1 : 1 ≤ n.val then
            ((C n.val * (d n.val / d (n.val - 1)) : ℝ) : ℂ) *
              (U x m * U x ⟨n.val - 1, by omega⟩)
          else 0) := by
      intro x
      have hxN : x.val ≤ N := Nat.lt_succ_iff.mp x.isLt
      have hrec := h3term n.val hnN x.val hxN
      rw [hU_apply x m, hU_apply x n]
      by_cases hn : n.val < N <;> by_cases hn1 : 1 ≤ n.val
      · simp only [hn, hn1, ↓reduceDIte]
        rw [hU_apply x ⟨n.val + 1, by omega⟩, hU_apply x ⟨n.val - 1, by omega⟩]
        have hd1 : d (n.val + 1) ≠ 0 := ne_of_gt (hd_pos (n.val + 1) (by omega))
        have hd0 : d (n.val - 1) ≠ 0 := ne_of_gt (hd_pos (n.val - 1) (by omega))
        norm_cast
        dsimp only
        field_simp [hd1, hd0]
        linear_combination
          Real.sqrt (w x.val) ^ 2 * P m.val (η x.val) * d m.val * d n.val * hrec
      · have hn0 : n.val = 0 := by omega
        simp only [hn, hn1, ↓reduceDIte, add_zero]
        rw [hU_apply x ⟨n.val + 1, by omega⟩]
        have hd1 : d (n.val + 1) ≠ 0 := ne_of_gt (hd_pos (n.val + 1) (by omega))
        have hCn0 : C n.val = 0 := by rw [hn0, hC0]
        rw [hCn0] at hrec ⊢
        norm_cast
        dsimp only
        field_simp [hd1]
        linear_combination
          Real.sqrt (w x.val) ^ 2 * P m.val (η x.val) * d m.val * d n.val * hrec
      · have hn_eq : n.val = N := by omega
        simp only [hn, hn1, ↓reduceDIte, add_zero]
        rw [hU_apply x ⟨n.val - 1, by omega⟩]
        have hd0 : d (n.val - 1) ≠ 0 := ne_of_gt (hd_pos (n.val - 1) (by omega))
        have hAn0 : A n.val = 0 := by rw [hn_eq, hAN]
        rw [hAn0] at hrec ⊢
        norm_cast
        dsimp only
        field_simp [hd0]
        linear_combination
          Real.sqrt (w x.val) ^ 2 * P m.val (η x.val) * d m.val * d n.val * hrec
      · have hn0 : n.val = 0 := by omega
        have hnN' : n.val = N := by omega
        simp only [hn, hn1, ↓reduceDIte, add_zero]
        have hCn0 : C n.val = 0 := by rw [hn0, hC0]
        have hAn0 : A n.val = 0 := by rw [hnN', hAN]
        rw [hCn0, hAn0] at hrec ⊢
        norm_cast
        linear_combination
          Real.sqrt (w x.val) ^ 2 * P m.val (η x.val) * d m.val * d n.val * hrec
    simp_rw [hterm, Finset.sum_add_distrib]
    by_cases hn : n.val < N <;> by_cases hn1 : 1 ≤ n.val <;>
      simp [hn, hn1, Matrix.mul_apply, hreal_U, Finset.mul_sum]
  have hstep : ∀ m n : Fin (N + 1), (Uᴴ * ηMat * U) m n =
      if m = n then ((-(A n.val + C n.val) : ℝ) : ℂ)
      else if m.val = n.val + 1 then ((A n.val * (d n.val / d (n.val + 1)) : ℝ) : ℂ)
      else if n.val = m.val + 1 then ((A m.val * (d m.val / d (m.val + 1)) : ℝ) : ℂ)
      else 0 := by
    intro m n
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hcol m m, hU_left, Matrix.one_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      have h1 : (if hn : m.val < N then
          ((A m.val * (d m.val / d (m.val + 1)) : ℝ) : ℂ) *
            (1 : OpMat N) m ⟨m.val + 1, by omega⟩ else 0) = 0 := by
        split_ifs with h
        · rw [Matrix.one_apply_ne (by
            intro heq; have := congr_arg Fin.val heq; dsimp at this; omega), mul_zero]
        · rfl
      have h2 : (if hm1 : 1 ≤ m.val then
          ((C m.val * (d m.val / d (m.val - 1)) : ℝ) : ℂ) *
            (1 : OpMat N) m ⟨m.val - 1, by omega⟩ else 0) = 0 := by
        split_ifs with h
        · rw [Matrix.one_apply_ne (by
            intro heq; have := congr_arg Fin.val heq; dsimp at this; omega), mul_zero]
        · rfl
      rw [h1, h2, add_zero, add_zero]
      push_cast; ring
    · by_cases h1 : m.val = n.val + 1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          hcol m n, hU_left, Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hmn),
          mul_zero, zero_add]
        have hnlt : n.val < N := by have := m.isLt; omega
        have hmeq : m = ⟨n.val + 1, by omega⟩ := Fin.ext h1
        have hpos : (if hn : n.val < N then
            ((A n.val * (d n.val / d (n.val + 1)) : ℝ) : ℂ) *
              (1 : OpMat N) m ⟨n.val + 1, by omega⟩ else 0) =
            ((A n.val * (d n.val / d (n.val + 1)) : ℝ) : ℂ) := by
          rw [dite_eq_left_iff.mpr (fun h ↦ absurd hnlt h), ← hmeq, Matrix.one_apply_eq, mul_one]
        have hzero : (if hn1 : 1 ≤ n.val then
            ((C n.val * (d n.val / d (n.val - 1)) : ℝ) : ℂ) *
              (1 : OpMat N) m ⟨n.val - 1, by omega⟩ else 0) = 0 := by
          split_ifs with h
          · rw [Matrix.one_apply_ne (by
              intro heq; have := congr_arg Fin.val heq; dsimp at this; omega), mul_zero]
          · rfl
        rw [hpos, hzero, add_zero]
      · by_cases h2 : n.val = m.val + 1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            hsym_eta m n, hcol n m, hU_left, Matrix.one_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hmn)), mul_zero, zero_add]
          have hmlt : m.val < N := by have := n.isLt; omega
          have hneq : n = ⟨m.val + 1, by omega⟩ := Fin.ext h2
          have hpos : (if hm : m.val < N then
              ((A m.val * (d m.val / d (m.val + 1)) : ℝ) : ℂ) *
                (1 : OpMat N) n ⟨m.val + 1, by omega⟩ else 0) =
              ((A m.val * (d m.val / d (m.val + 1)) : ℝ) : ℂ) := by
            rw [dite_eq_left_iff.mpr (fun h ↦ absurd hmlt h), ← hneq, Matrix.one_apply_eq, mul_one]
          have hzero : (if hm1 : 1 ≤ m.val then
              ((C m.val * (d m.val / d (m.val - 1)) : ℝ) : ℂ) *
                (1 : OpMat N) n ⟨m.val - 1, by omega⟩ else 0) = 0 := by
            split_ifs with h
            · rw [Matrix.one_apply_ne (by
                intro heq; have := congr_arg Fin.val heq; dsimp at this; omega), mul_zero]
            · rfl
          rw [hpos, hzero, add_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            hcol m n, hU_left, Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hmn),
            mul_zero, zero_add]
          have ha : (if hn : n.val < N then
              ((A n.val * (d n.val / d (n.val + 1)) : ℝ) : ℂ) *
                (1 : OpMat N) m ⟨n.val + 1, by omega⟩ else 0) = 0 := by
            split_ifs with h
            · rw [Matrix.one_apply_ne (by intro heq; apply h1; exact congr_arg Fin.val heq),
                mul_zero]
            · rfl
          have hc : (if hn1 : 1 ≤ n.val then
              ((C n.val * (d n.val / d (n.val - 1)) : ℝ) : ℂ) *
                (1 : OpMat N) m ⟨n.val - 1, by omega⟩ else 0) = 0 := by
            split_ifs with h
            · rw [Matrix.one_apply_ne (by
                intro heq; apply h2; have := congr_arg Fin.val heq; dsimp at this; omega), mul_zero]
            · rfl
          rw [ha, hc, add_zero]
  have hdown : ∀ n : ℕ, (hn : n < N) →
      (Uᴴ * ηMat * U) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ =
        ((C (n + 1) * (d (n + 1) / d n) : ℝ) : ℂ) := by
    intro n hn
    rw [hcol ⟨n, by omega⟩ ⟨n + 1, by omega⟩, hU_left]
    have hne : (⟨n, by omega⟩ : Fin (N + 1)) ≠ ⟨n + 1, by omega⟩ := by
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    rw [Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, zero_add]
    have h1 : (if hlt : n + 1 < N then
        ((A (n + 1) * (d (n + 1) / d (n + 1 + 1)) : ℝ) : ℂ) *
          (1 : OpMat N) ⟨n, by omega⟩ ⟨n + 1 + 1, by omega⟩ else 0) = 0 := by
      split_ifs with h
      · rw [Matrix.one_apply_ne (by
          intro heq; have := congr_arg Fin.val heq; dsimp at this; omega), mul_zero]
      · rfl
    have h2 : (if hpos : 1 ≤ n + 1 then
        ((C (n + 1) * (d (n + 1) / d (n + 1 - 1)) : ℝ) : ℂ) *
          (1 : OpMat N) ⟨n, by omega⟩ ⟨n + 1 - 1, by omega⟩ else 0) =
        ((C (n + 1) * (d (n + 1) / d n) : ℝ) : ℂ) := by
      rw [dite_eq_left_iff.mpr (fun h ↦ absurd (show 1 ≤ n + 1 by omega) h)]
      have hidx : (⟨n + 1 - 1, by omega⟩ : Fin (N + 1)) = ⟨n, by omega⟩ := rfl
      rw [hidx, Matrix.one_apply_eq, mul_one, Nat.add_sub_cancel]
    rw [h1, h2, zero_add]
  have htri : ∀ n : ℕ, (hn : n < N) →
      (Uᴴ * ηMat * U) ⟨n + 1, by omega⟩ ⟨n, by omega⟩ =
        ((A n * (d n / d (n + 1)) : ℝ) : ℂ) ∧
      (Uᴴ * ηMat * U) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ =
        ((C (n + 1) * (d (n + 1) / d n) : ℝ) : ℂ) ∧
      (Uᴴ * ηMat * U) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ =
        (Uᴴ * ηMat * U) ⟨n + 1, by omega⟩ ⟨n, by omega⟩ ∧
      (Uᴴ * ηMat * U) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ^ 2 = ((A n * C (n + 1) : ℝ) : ℂ) := by
    intro n hn
    have hA' : (Uᴴ * ηMat * U) ⟨n + 1, by omega⟩ ⟨n, by omega⟩ =
        ((A n * (d n / d (n + 1)) : ℝ) : ℂ) := by
      rw [hstep]
      have hne : (⟨n + 1, by omega⟩ : Fin (N + 1)) ≠ ⟨n, by omega⟩ := by
        intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
      simp [hne]
    have hC' := hdown n hn
    have hsym := hsym_eta ⟨n, by omega⟩ ⟨n + 1, by omega⟩
    refine ⟨hA', hC', hsym, ?_⟩
    rw [sq]
    conv_lhs => rhs; rw [hsym, hA']
    rw [hC']
    norm_cast
    have hd0 : d n ≠ 0 := ne_of_gt (hd_pos n (le_of_lt hn))
    have hd1 : d (n + 1) ≠ 0 := ne_of_gt (hd_pos (n + 1) hn)
    field_simp [hd0, hd1]
  refine ⟨?_, ?_, htri, ?_, ?_⟩
  · intro n; rw [hstep]; simp
  · intro m n hmn h1 h2
    have hne : m ≠ n := fun h ↦ hmn (congr_arg Fin.val h)
    rw [hstep]; simp [hne, h1, h2]
  · intro n
    have hsq : Uᴴ * (ηMat * ηMat) * U = (Uᴴ * ηMat * U) * (Uᴴ * ηMat * U) := by
      calc Uᴴ * (ηMat * ηMat) * U
          = Uᴴ * ηMat * 1 * (ηMat * U) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Uᴴ * ηMat * (U * Uᴴ) * (ηMat * U) := by rw [hU_right]
        _ = (Uᴴ * ηMat * U) * (Uᴴ * ηMat * U) := by simp only [Matrix.mul_assoc]
    rw [hsq, Matrix.mul_apply]
    have hsplit : ∀ l : Fin (N + 1),
        (Uᴴ * ηMat * U) n l * (Uᴴ * ηMat * U) l n =
          (if l = n then (((A n.val + C n.val) ^ 2 : ℝ) : ℂ) else 0) +
          (if hn : n.val < N then
            if l.val = n.val + 1 then ((A n.val * C (n.val + 1) : ℝ) : ℂ) else 0 else 0) +
          (if hn1 : 1 ≤ n.val then
            if l.val + 1 = n.val then ((A (n.val - 1) * C n.val : ℝ) : ℂ) else 0 else 0) := by
      intro l
      by_cases hln : l = n
      · subst l
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hstep]
        simp only [↓reduceIte, Complex.ofReal_neg, Complex.ofReal_add]
        have hz1 : (if hn : n.val < N then
            if n.val = n.val + 1 then ((A n.val * C (n.val + 1) : ℝ) : ℂ) else 0 else 0) = 0 := by
          split_ifs <;> first | rfl | omega
        have hz2 : (if hn1 : 1 ≤ n.val then
            if n.val + 1 = n.val then ((A (n.val - 1) * C n.val : ℝ) : ℂ) else 0 else 0) = 0 := by
          split_ifs <;> first | rfl | omega
        rw [hz1, hz2, add_zero, add_zero]
        push_cast; ring
      · by_cases h1 : l.val = n.val + 1
        · have hnlt : n.val < N := by have := l.isLt; omega
          have hleq : l = ⟨n.val + 1, by omega⟩ := Fin.ext h1
          have hprod_eq : (Uᴴ * ηMat * U) n l * (Uᴴ * ηMat * U) l n =
              ((A n.val * C (n.val + 1) : ℝ) : ℂ) := by
            rw [hsym_eta l n, ← sq, hleq]
            exact (htri n.val hnlt).2.2.2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hln),
            dite_eq_left_iff.mpr (fun h ↦ absurd hnlt h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
          have hz3 : (if hn1 : 1 ≤ n.val then
              if l.val + 1 = n.val then ((A (n.val - 1) * C n.val : ℝ) : ℂ) else 0
            else 0) = 0 := by
            split_ifs <;> first | rfl | omega
          rw [hz3, zero_add, add_zero, hprod_eq]
        · by_cases h2 : l.val + 1 = n.val
          · have hn1 : 1 ≤ n.val := by omega
            have hnm1 : n.val - 1 < N := by have := n.isLt; omega
            have hleq : l = ⟨n.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hneq : n = ⟨(n.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hprod_eq : (Uᴴ * ηMat * U) n l * (Uᴴ * ηMat * U) l n =
                ((A (n.val - 1) * C n.val : ℝ) : ℂ) := by
              have hl_eq : (Uᴴ * ηMat * U) l n =
                  (Uᴴ * ηMat * U) ⟨n.val - 1, by omega⟩ ⟨(n.val - 1) + 1, by omega⟩ :=
                congr_arg₂ (Uᴴ * ηMat * U) hleq hneq
              rw [hsym_eta n l, ← sq, hl_eq]
              simpa [show n.val - 1 + 1 = n.val by omega] using (htri (n.val - 1) hnm1).2.2.2
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hln), zero_add,
              dite_eq_left_iff.mpr (fun h ↦ absurd hn1 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
            have hz2 : (if hn : n.val < N then
                if l.val = n.val + 1 then ((A n.val * C (n.val + 1) : ℝ) : ℂ) else 0
              else 0) = 0 := by
              have hne : l.val ≠ n.val + 1 := by omega
              simp [hne]
            rw [hz2, zero_add, hprod_eq]
          · have hz2 : (if hn : n.val < N then
                if l.val = n.val + 1 then ((A n.val * C (n.val + 1) : ℝ) : ℂ) else 0
              else 0) = 0 := by
              simp [h1]
            have hz3 : (if hn1 : 1 ≤ n.val then
                if l.val + 1 = n.val then ((A (n.val - 1) * C n.val : ℝ) : ℂ) else 0
              else 0) = 0 := by
              simp [h2]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hln), hz2, hz3, add_zero, add_zero]
            have h2' : n.val ≠ l.val + 1 := fun h ↦ h2 h.symm
            have h0 : (Uᴴ * ηMat * U) n l = 0 := by
              rw [hstep]
              simp [Ne.symm hln, h1, h2']
            rw [h0, zero_mul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have s1 : (∑ l : Fin (N + 1), if l = n then (((A n.val + C n.val) ^ 2 : ℝ) : ℂ) else 0) =
        (((A n.val + C n.val) ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro l _ hln; simp [hln]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have s2 : (∑ l : Fin (N + 1), if hn : n.val < N then
        if l.val = n.val + 1 then ((A n.val * C (n.val + 1) : ℝ) : ℂ) else 0 else 0) =
        if n.val < N then ((A n.val * C (n.val + 1) : ℝ) : ℂ) else 0 := by
      by_cases hn : n.val < N
      · simp only [hn, ↓reduceDIte, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨n.val + 1, by omega⟩]
        · simp
        · intro l _ hl
          have hne : l.val ≠ n.val + 1 := fun h ↦ hl (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hn]
    have s3 : (∑ l : Fin (N + 1), if hn1 : 1 ≤ n.val then
        if l.val + 1 = n.val then ((A (n.val - 1) * C n.val : ℝ) : ℂ) else 0 else 0) =
        if 1 ≤ n.val then ((A (n.val - 1) * C n.val : ℝ) : ℂ) else 0 := by
      by_cases hn1 : 1 ≤ n.val
      · simp only [hn1, ↓reduceDIte, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨n.val - 1, by omega⟩]
        · simp [show n.val - 1 + 1 = n.val by omega]
        · intro l _ hl
          have hne : ¬(l.val + 1 = n.val) := fun h ↦ hl (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hn1]
    rw [s1, s2, s3]
    push_cast
    split_ifs <;> simp
  · intro n
    let dE : Fin (N + 1) → ℂ := fun k ↦ (E k.val : ℂ)
    have hHU' : Uᴴ * H * U = Matrix.diagonal dE := by
      rw [hHU, spectralOp_def]
      calc Uᴴ * (U * Matrix.diagonal dE * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal dE * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal dE := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
    have hL : Uᴴ * (ηMat * liouville H ηMat) * U =
        (Uᴴ * ηMat * U) * (Matrix.diagonal dE * (Uᴴ * ηMat * U) -
          (Uᴴ * ηMat * U) * Matrix.diagonal dE) := by
      rw [liouville_def]
      calc Uᴴ * (ηMat * (H * ηMat - ηMat * H)) * U
          = Uᴴ * ηMat * 1 * (H * ηMat - ηMat * H) * U := by
              rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * ηMat * (U * Uᴴ) * (H * ηMat - ηMat * H) * U := by rw [hU_right]
        _ = (Uᴴ * ηMat * U) * (Uᴴ * (H * ηMat - ηMat * H) * U) := by
              simp only [Matrix.mul_assoc]
        _ = (Uᴴ * ηMat * U) * ((Uᴴ * H * U) * (Uᴴ * ηMat * U) -
              (Uᴴ * ηMat * U) * (Uᴴ * H * U)) := by
              congr 1
              rw [Matrix.mul_sub, Matrix.sub_mul]
              congr 1
              · calc Uᴴ * (H * ηMat) * U = Uᴴ * H * (U * Uᴴ) * ηMat * U := by
                      rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                  _ = (Uᴴ * H * U) * (Uᴴ * ηMat * U) := by simp only [Matrix.mul_assoc]
              · calc Uᴴ * (ηMat * H) * U = Uᴴ * ηMat * (U * Uᴴ) * H * U := by
                      rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                  _ = (Uᴴ * ηMat * U) * (Uᴴ * H * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hHU']
    rw [hL, Matrix.mul_apply]
    have hsplit : ∀ l : Fin (N + 1),
        (Uᴴ * ηMat * U) n l *
          (Matrix.diagonal dE * (Uᴴ * ηMat * U) -
            (Uᴴ * ηMat * U) * Matrix.diagonal dE) l n =
          (if hn : n.val < N then
            if l.val = n.val + 1 then ((A n.val * C (n.val + 1) * ap n.val : ℝ) : ℂ) else 0
          else 0) +
          (if hn1 : 1 ≤ n.val then
            if l.val + 1 = n.val then ((A (n.val - 1) * C n.val * am n.val : ℝ) : ℂ) else 0
          else 0) := by
      intro l
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, dE]
      have hfactor : (Uᴴ * ηMat * U) n l *
            ((E l.val : ℂ) * (Uᴴ * ηMat * U) l n - (Uᴴ * ηMat * U) l n * (E n.val : ℂ)) =
          ((E l.val - E n.val : ℝ) : ℂ) * ((Uᴴ * ηMat * U) n l * (Uᴴ * ηMat * U) l n) := by
        rw [Complex.ofReal_sub]; ring
      rw [hfactor]
      by_cases h1 : l.val = n.val + 1
      · have hnlt : n.val < N := by have := l.isLt; omega
        have hleq : l = ⟨n.val + 1, by omega⟩ := Fin.ext h1
        have hprod_eq : (Uᴴ * ηMat * U) n l * (Uᴴ * ηMat * U) l n =
            ((A n.val * C (n.val + 1) : ℝ) : ℂ) := by
          rw [hsym_eta l n, ← sq, hleq]
          exact (htri n.val hnlt).2.2.2
        have hEdiff : E l.val - E n.val = ap n.val := by rw [h1]; exact halp n.val hnlt
        have hz2 : (if hn1 : 1 ≤ n.val then
            if l.val + 1 = n.val then ((A (n.val - 1) * C n.val * am n.val : ℝ) : ℂ) else 0
          else 0) = 0 := by split_ifs <;> first | rfl | omega
        rw [dite_eq_left_iff.mpr (fun h ↦ absurd hnlt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), hz2, add_zero, hprod_eq, hEdiff]
        push_cast; ring
      · by_cases h2 : l.val + 1 = n.val
        · have hn1 : 1 ≤ n.val := by omega
          have hnm1 : n.val - 1 < N := by have := n.isLt; omega
          have hleq : l = ⟨n.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hneq : n = ⟨(n.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hprod_eq : (Uᴴ * ηMat * U) n l * (Uᴴ * ηMat * U) l n =
              ((A (n.val - 1) * C n.val : ℝ) : ℂ) := by
            have hl_eq : (Uᴴ * ηMat * U) l n =
                (Uᴴ * ηMat * U) ⟨n.val - 1, by omega⟩ ⟨(n.val - 1) + 1, by omega⟩ :=
              congr_arg₂ (Uᴴ * ηMat * U) hleq hneq
            rw [hsym_eta n l, ← sq, hl_eq]
            simpa [show n.val - 1 + 1 = n.val by omega] using (htri (n.val - 1) hnm1).2.2.2
          have hEdiff : E l.val - E n.val = am n.val := by
            rw [show l.val = n.val - 1 by omega]
            exact halm n.val hn1 (Nat.lt_succ_iff.mp n.isLt)
          have hz1 : (if hn : n.val < N then
              if l.val = n.val + 1 then ((A n.val * C (n.val + 1) * ap n.val : ℝ) : ℂ) else 0
            else 0) = 0 := by
            have hne : l.val ≠ n.val + 1 := by omega
            simp [hne]
          rw [hz1, zero_add, dite_eq_left_iff.mpr (fun h ↦ absurd hn1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hprod_eq, hEdiff]
          push_cast; ring
        · have hz1 : (if hn : n.val < N then
              if l.val = n.val + 1 then ((A n.val * C (n.val + 1) * ap n.val : ℝ) : ℂ) else 0
            else 0) = 0 := by simp [h1]
          have hz2 : (if hn1 : 1 ≤ n.val then
              if l.val + 1 = n.val then ((A (n.val - 1) * C n.val * am n.val : ℝ) : ℂ) else 0
            else 0) = 0 := by simp [h2]
          rw [hz1, hz2, add_zero]
          by_cases hln : l = n
          · subst l; simp
          · have h2' : n.val ≠ l.val + 1 := fun h ↦ h2 h.symm
            have h0 : (Uᴴ * ηMat * U) n l = 0 := by rw [hstep]; simp [Ne.symm hln, h1, h2']
            rw [h0, zero_mul, mul_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have s1 : (∑ l : Fin (N + 1), if hn : n.val < N then
        if l.val = n.val + 1 then ((A n.val * C (n.val + 1) * ap n.val : ℝ) : ℂ) else 0
        else 0) = if n.val < N then ((A n.val * C (n.val + 1) * ap n.val : ℝ) : ℂ) else 0 := by
      by_cases hn : n.val < N
      · simp only [hn, ↓reduceDIte, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨n.val + 1, by omega⟩]
        · simp
        · intro l _ hl
          have hne : l.val ≠ n.val + 1 := fun h ↦ hl (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hn]
    have s2 : (∑ l : Fin (N + 1), if hn1 : 1 ≤ n.val then
        if l.val + 1 = n.val then ((A (n.val - 1) * C n.val * am n.val : ℝ) : ℂ) else 0
        else 0) =
        if 1 ≤ n.val then ((A (n.val - 1) * C n.val * am n.val : ℝ) : ℂ) else 0 := by
      by_cases hn1 : 1 ≤ n.val
      · simp only [hn1, ↓reduceDIte, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨n.val - 1, by omega⟩]
        · simp [show n.val - 1 + 1 = n.val by omega]
        · intro l _ hl
          have hne : ¬(l.val + 1 = n.val) := fun h ↦ hl (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hn1]
    rw [s1, s2]
    push_cast
    split_ifs <;> simp

/-- Derives the double-commutator relation (`\eqref{twocom}`, `\eqref{Ltwocom}`):
`ℒ² η = η R₀(H) + (ℒ η) R₁(H) + R_{-1}(H)` directly in the orthonormal eigenbasis `U` from
the three-term recurrence and quadratic roots `α₊ + α₋ = R₁(E)`, `α₊ α₋ = -R₀(E)`. -/
theorem twocom_of_three_term {N : ℕ} {H U : OpMat N} {η : ℕ → ℝ}
    {E w d : ℕ → ℝ} {P : ℕ → ℝ → ℝ}
    {A C ap am : ℕ → ℝ} {R0 R1 Rm1 : ℝ[X]}
    (hU_apply : ∀ (x n : Fin (N + 1)),
      U x n = ((Real.sqrt (w x.val) * P n.val (η x.val) * d n.val : ℝ) : ℂ))
    (hU_left : Uᴴ * U = 1) (hU_right : U * Uᴴ = 1)
    (hHU : H = spectralOp U fun n ↦ (E n.val : ℂ))
    (hd_pos : ∀ n, n ≤ N → 0 < d n)
    (h3term : ∀ n, n ≤ N → ∀ x, x ≤ N →
      η x * P n (η x) = A n * (P (n + 1) (η x) - P n (η x)) +
        C n * (P (n - 1) (η x) - P n (η x)))
    (hC0 : C 0 = 0) (hAN : A N = 0)
    (hsum : ∀ n, n ≤ N → ap n + am n = R1.eval (E n))
    (hprod : ∀ n, n ≤ N → ap n * am n = -R0.eval (E n))
    (halp : ∀ n, n < N → E (n + 1) - E n = ap n)
    (halm : ∀ n, 1 ≤ n → n ≤ N → E (n - 1) - E n = am n)
    (hR_diag : ∀ n, n ≤ N → R0.eval (E n) * (-(A n + C n)) = -Rm1.eval (E n)) :
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    liouvillePow H 2 ηMat =
      ηMat * Polynomial.aeval H R0 + liouville H ηMat * Polynomial.aeval H R1 +
        Polynomial.aeval H Rm1 := by
  intro ηMat
  have helem := three_term_matrix_elements hU_apply hU_left hU_right hHU hd_pos h3term hC0 hAN
    halp halm
  rcases helem with ⟨hdiag, hoff, _, _, _⟩
  let M : OpMat N := Uᴴ * ηMat * U
  let D : OpMat N := Matrix.diagonal fun k : Fin (N + 1) ↦ (E k.val : ℂ)
  have hHU' : Uᴴ * H * U = D := by
    rw [hHU, spectralOp_def]
    calc Uᴴ * (U * D * Uᴴ) * U
        = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have hconjL : ∀ X : OpMat N, Uᴴ * (liouville H X) * U = D * (Uᴴ * X * U) - (Uᴴ * X * U) * D := by
    intro X
    rw [liouville_def, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc Uᴴ * (H * X) * U = Uᴴ * H * (U * Uᴴ) * X * U := by
            rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * H * U) * (Uᴴ * X * U) := by simp only [Matrix.mul_assoc]
        _ = D * (Uᴴ * X * U) := by rw [hHU']
    · calc Uᴴ * (X * H) * U = Uᴴ * X * (U * Uᴴ) * H * U := by
            rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᴴ * X * U) * (Uᴴ * H * U) := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * X * U) * D := by rw [hHU']
  have hconj_entry : ∀ (X : OpMat N) (m n : Fin (N + 1)),
      (Uᴴ * liouville H X * U) m n = ((E m.val : ℂ) - (E n.val : ℂ)) * (Uᴴ * X * U) m n := by
    intro X m n
    rw [hconjL X, Matrix.sub_apply]
    dsimp only [D]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have haeval_mul : ∀ (X : OpMat N) (Q : ℝ[X]) (m n : Fin (N + 1)),
      (Uᴴ * (X * Polynomial.aeval H Q) * U) m n =
        (Uᴴ * X * U) m n * ((Q.eval (E n.val) : ℝ) : ℂ) := by
    intro X Q m n
    rw [hHU, aeval_spectralOp hU_left hU_right, spectralOp_def]
    let dQ : Fin (N + 1) → ℂ := fun k ↦ ((Q.eval (E k.val) : ℝ) : ℂ)
    have hmul : Uᴴ * (X * (U * Matrix.diagonal dQ * Uᴴ)) * U =
        (Uᴴ * X * U) * Matrix.diagonal dQ := by
      calc Uᴴ * (X * (U * Matrix.diagonal dQ * Uᴴ)) * U
          = (Uᴴ * X * U) * Matrix.diagonal dQ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * X * U) * Matrix.diagonal dQ := by rw [hU_left, Matrix.mul_one]
    rw [hmul, Matrix.mul_diagonal]
  suffices hU_eq : Uᴴ * liouvillePow H 2 ηMat * U =
      Uᴴ * (ηMat * Polynomial.aeval H R0 + liouville H ηMat * Polynomial.aeval H R1 +
        Polynomial.aeval H Rm1) * U by
    calc liouvillePow H 2 ηMat
        = 1 * liouvillePow H 2 ηMat * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (U * Uᴴ) * liouvillePow H 2 ηMat * (U * Uᴴ) := by rw [hU_right]
      _ = U * (Uᴴ * liouvillePow H 2 ηMat * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Uᴴ * (ηMat * Polynomial.aeval H R0 + liouville H ηMat * Polynomial.aeval H R1 +
            Polynomial.aeval H Rm1) * U) * Uᴴ := by rw [hU_eq]
      _ = (U * Uᴴ) * (ηMat * Polynomial.aeval H R0 + liouville H ηMat * Polynomial.aeval H R1 +
            Polynomial.aeval H Rm1) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = ηMat * Polynomial.aeval H R0 + liouville H ηMat * Polynomial.aeval H R1 +
            Polynomial.aeval H Rm1 := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
  ext m n
  have hLHS : (Uᴴ * liouvillePow H 2 ηMat * U) m n =
      ((E m.val : ℂ) - (E n.val : ℂ)) ^ 2 * M m n := by
    rw [liouvillePow_succ, liouvillePow_succ, liouvillePow_zero, hconj_entry, hconj_entry]
    ring
  have hRHS :
      (Uᴴ * (ηMat * Polynomial.aeval H R0 + liouville H ηMat * Polynomial.aeval H R1 +
        Polynomial.aeval H Rm1) * U) m n =
      M m n * ((R0.eval (E n.val) : ℝ) : ℂ) +
        ((E m.val : ℂ) - (E n.val : ℂ)) * M m n * ((R1.eval (E n.val) : ℝ) : ℂ) +
        (if m = n then ((Rm1.eval (E n.val) : ℝ) : ℂ) else 0) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    rw [haeval_mul ηMat R0 m n, haeval_mul (liouville H ηMat) R1 m n, hconj_entry ηMat m n,
      hHU, aeval_spectralOp hU_left hU_right, basis_inner_spectralOp hU_left]
  rw [hLHS, hRHS]
  have hnN : n.val ≤ N := Nat.lt_succ_iff.mp n.isLt
  have hroot : ∀ r : ℝ, r = ap n.val ∨ r = am n.val →
      (r : ℂ) ^ 2 = ((R0.eval (E n.val) : ℝ) : ℂ) + (r : ℂ) * ((R1.eval (E n.val) : ℝ) : ℂ) := by
    intro r hr
    have hr_real : r ^ 2 = R0.eval (E n.val) + r * R1.eval (E n.val) := by
      have hs := hsum n.val hnN
      have hp := hprod n.val hnN
      rcases hr with rfl | rfl
      · linear_combination ap n.val * hs - hp
      · linear_combination am n.val * hs - hp
    exact_mod_cast hr_real
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, ↓reduceIte, add_zero]
    dsimp only [M]
    rw [hdiag m]
    have hr := hR_diag m.val hnN
    norm_cast
    linear_combination -hr
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), add_zero]
    by_cases h1 : m.val = n.val + 1
    · have hnlt : n.val < N := by have := m.isLt; omega
      have hdiffE : (E m.val : ℂ) - (E n.val : ℂ) = (ap n.val : ℂ) := by
        rw [h1, ← Complex.ofReal_sub, halp n.val hnlt]
      rw [hdiffE, hroot (ap n.val) (Or.inl rfl)]
      ring
    · by_cases h2 : n.val = m.val + 1
      · have hn1 : 1 ≤ n.val := by omega
        have hdiffE : (E m.val : ℂ) - (E n.val : ℂ) = (am n.val : ℂ) := by
          have hm_sub : m.val = n.val - 1 := by omega
          rw [hm_sub, ← Complex.ofReal_sub, halm n.val hn1 hnN]
        rw [hdiffE, hroot (am n.val) (Or.inr rfl)]
        ring
      · have hm0 : M m n = 0 := hoff m n (Fin.val_ne_of_ne hmn) h1 h2
        rw [hm0]
        ring

/-- **Theorem 5.2 (`\label{theo:main}`, `\eqref{mainth}`)**: exact closed-form moments of an
exactly solvable finite discrete quantum mechanical system for all `m ≥ 1`. -/
theorem krylovMoment_discrete_exact {N : ℕ} {H U : OpMat N} {η : ℕ → ℝ}
    {E : ℕ → ℝ} {w d : ℕ → ℝ} {P : ℕ → ℝ → ℝ}
    {A C ap am : ℕ → ℝ} {R0 R1 Rm1 : ℝ[X]}
    (hH : H.IsHermitian)
    (hη_nz : (realDiagOp fun x : Fin (N + 1) ↦ η x.val) ≠ 0)
    (hU_apply : ∀ (x n : Fin (N + 1)),
      U x n = ((Real.sqrt (w x.val) * P n.val (η x.val) * d n.val : ℝ) : ℂ))
    (hU_left : Uᴴ * U = 1) (hU_right : U * Uᴴ = 1)
    (hHU : H = spectralOp U fun n ↦ (E n.val : ℂ))
    (hd_pos : ∀ n, n ≤ N → 0 < d n)
    (h3term : ∀ n, n ≤ N → ∀ x, x ≤ N →
      η x * P n (η x) = A n * (P (n + 1) (η x) - P n (η x)) +
        C n * (P (n - 1) (η x) - P n (η x)))
    (hC0 : C 0 = 0) (hAN : A N = 0)
    (htwocom : liouvillePow H 2 (realDiagOp fun x : Fin (N + 1) ↦ η x.val) =
      realDiagOp (fun x : Fin (N + 1) ↦ η x.val) * Polynomial.aeval H R0 +
        liouville H (realDiagOp fun x : Fin (N + 1) ↦ η x.val) * Polynomial.aeval H R1 +
        Polynomial.aeval H Rm1)
    (hsum : ∀ n, n ≤ N → ap n + am n = R1.eval (E n))
    (hprod : ∀ n, n ≤ N → ap n * am n = -R0.eval (E n))
    (halp : ∀ n, n < N → E (n + 1) - E n = ap n)
    (halm : ∀ n, 1 ≤ n → n ≤ N → E (n - 1) - E n = am n)
    (hshift : ∀ n, n < N → am (n + 1) = -ap n)
    (hR_diag : ∀ n, n ≤ N → R0.eval (E n) * (-(A n + C n)) = -Rm1.eval (E n)) :
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    0 < ‖ηMat‖ ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * (∑ n ∈ range N, A n * C (n + 1) * ap n ^ (2 * m)) / ‖ηMat‖ ^ 2 ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  intro ηMat
  have hη : ηMat.IsHermitian := realDiagOp_isHermitian _
  have hnorm_pos : 0 < ‖ηMat‖ ^ 2 := pow_pos (norm_pos_iff.mpr hη_nz) 2
  have helem := three_term_matrix_elements hU_apply hU_left hU_right hHU hd_pos h3term hC0 hAN
    halp halm
  rcases helem with ⟨hdiag, _, _, heta2, hetaL⟩
  refine ⟨hnorm_pos, ?_⟩
  intro m hm
  refine ⟨?_, ?_⟩
  · have hm2 : 1 ≤ 2 * m := by omega
    rw [krylovMoment_eq_div_normSq]
    have htr : ⟪ηMat, liouvillePow H (2 * m) ηMat⟫_ℂ =
        (Uᴴ * (ηMat * liouvillePow H (2 * m) ηMat) * U).trace := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hη.eq]
      calc (ηMat * liouvillePow H (2 * m) ηMat).trace
          = (1 * (ηMat * liouvillePow H (2 * m) ηMat)).trace := by rw [Matrix.one_mul]
        _ = ((U * Uᴴ) * (ηMat * liouvillePow H (2 * m) ηMat)).trace := by rw [hU_right]
        _ = (Uᴴ * (ηMat * liouvillePow H (2 * m) ηMat) * U).trace := by
              rw [Matrix.mul_assoc U Uᴴ, Matrix.trace_mul_comm]
    have hL2m := liouvillePow_eq_commPoly htwocom (2 * m)
    have hconj_mul_aeval : ∀ (M : OpMat N) (Q : ℝ[X]),
        Uᴴ * (M * Polynomial.aeval H Q) * U = (Uᴴ * M * U) * Matrix.diagonal
          (fun k : Fin (N + 1) ↦ ((Q.eval (E k.val) : ℝ) : ℂ)) := by
      intro M Q
      rw [hHU, aeval_spectralOp hU_left hU_right, spectralOp_def]
      let dQ : Fin (N + 1) → ℂ := fun k ↦ ((Q.eval (E k.val) : ℝ) : ℂ)
      calc Uᴴ * (M * (U * Matrix.diagonal dQ * Uᴴ)) * U
          = (Uᴴ * M * U) * Matrix.diagonal dQ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * M * U) * Matrix.diagonal dQ := by rw [hU_left, Matrix.mul_one]
    have hsplit : Uᴴ * (ηMat * liouvillePow H (2 * m) ηMat) * U =
        (Uᴴ * (ηMat * ηMat) * U) * Matrix.diagonal
          (fun n : Fin (N + 1) ↦ (((commPolyA R0 R1 Rm1 (2 * m)).eval (E n.val) : ℝ) : ℂ)) +
        (Uᴴ * (ηMat * liouville H ηMat) * U) * Matrix.diagonal
          (fun n : Fin (N + 1) ↦ (((commPolyB R0 R1 Rm1 (2 * m)).eval (E n.val) : ℝ) : ℂ)) +
        (Uᴴ * ηMat * U) * Matrix.diagonal
          (fun n : Fin (N + 1) ↦ (((commPolyC R0 R1 Rm1 (2 * m)).eval (E n.val) : ℝ) : ℂ)) := by
      rw [hL2m, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.add_mul, ← Matrix.mul_assoc ηMat ηMat,
        ← Matrix.mul_assoc ηMat (liouville H ηMat),
        hconj_mul_aeval (ηMat * ηMat) (commPolyA R0 R1 Rm1 (2 * m)),
        hconj_mul_aeval (ηMat * liouville H ηMat) (commPolyB R0 R1 Rm1 (2 * m)),
        hconj_mul_aeval ηMat (commPolyC R0 R1 Rm1 (2 * m))]
    have hdiag_sum :
        (Uᴴ * (ηMat * liouvillePow H (2 * m) ηMat) * U).trace =
          ∑ n : Fin (N + 1),
            ((((if n.val < N then A n.val * C (n.val + 1) * ap n.val ^ (2 * m) else 0) +
              (if 1 ≤ n.val then A (n.val - 1) * C n.val * am n.val ^ (2 * m) else 0)) : ℝ) :
              ℂ) := by
      rw [hsplit]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.mul_diagonal]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hnN : n.val ≤ N := Nat.lt_succ_iff.mp n.isLt
      rw [heta2 n, hetaL n, hdiag n]
      obtain ⟨_, hA, hC⟩ := eval_commPoly_eq_geomSum (Rm1 := Rm1) (hsum n.val hnN)
        (hprod n.val hnN) (2 * m)
      have hplus := (eval_commPolyA_add_mul_commPolyB (Rm1 := Rm1) (hsum n.val hnN)
        (hprod n.val hnN) hm2).1
      have hmin := (eval_commPolyA_add_mul_commPolyB (Rm1 := Rm1) (hsum n.val hnN)
        (hprod n.val hnN) hm2).2
      have hcancel : (A n.val + C n.val) ^ 2 * (commPolyA R0 R1 Rm1 (2 * m)).eval (E n.val) +
          -(A n.val + C n.val) * (commPolyC R0 R1 Rm1 (2 * m)).eval (E n.val) = 0 := by
        rw [hA hm2, hC hm2]
        have hR := hR_diag n.val hnN
        calc (A n.val + C n.val) ^ 2 *
                (R0.eval (E n.val) * geomSum (ap n.val) (am n.val) (2 * m - 1)) +
              -(A n.val + C n.val) *
                (Rm1.eval (E n.val) * geomSum (ap n.val) (am n.val) (2 * m - 1))
            = -(A n.val + C n.val) * geomSum (ap n.val) (am n.val) (2 * m - 1) *
                (R0.eval (E n.val) * -(A n.val + C n.val) + Rm1.eval (E n.val)) := by ring
          _ = -(A n.val + C n.val) * geomSum (ap n.val) (am n.val) (2 * m - 1) *
                (-Rm1.eval (E n.val) + Rm1.eval (E n.val)) := by rw [hR]
          _ = 0 := by ring
      norm_cast
      calc ((A n.val + C n.val) ^ 2 +
              (if n.val < N then A n.val * C (n.val + 1) else 0) +
              (if 1 ≤ n.val then A (n.val - 1) * C n.val else 0)) *
              (commPolyA R0 R1 Rm1 (2 * m)).eval (E n.val) +
            ((if n.val < N then A n.val * C (n.val + 1) * ap n.val else 0) +
              (if 1 ≤ n.val then A (n.val - 1) * C n.val * am n.val else 0)) *
              (commPolyB R0 R1 Rm1 (2 * m)).eval (E n.val) +
            -(A n.val + C n.val) * (commPolyC R0 R1 Rm1 (2 * m)).eval (E n.val)
          = ((A n.val + C n.val) ^ 2 * (commPolyA R0 R1 Rm1 (2 * m)).eval (E n.val) +
              -(A n.val + C n.val) * (commPolyC R0 R1 Rm1 (2 * m)).eval (E n.val)) +
            (if n.val < N then A n.val * C (n.val + 1) *
              ((commPolyA R0 R1 Rm1 (2 * m)).eval (E n.val) +
                ap n.val * (commPolyB R0 R1 Rm1 (2 * m)).eval (E n.val)) else 0) +
            (if 1 ≤ n.val then A (n.val - 1) * C n.val *
              ((commPolyA R0 R1 Rm1 (2 * m)).eval (E n.val) +
                am n.val * (commPolyB R0 R1 Rm1 (2 * m)).eval (E n.val)) else 0) := by
              split_ifs <;> ring
        _ = (if n.val < N then A n.val * C (n.val + 1) * ap n.val ^ (2 * m) else 0) +
            (if 1 ≤ n.val then A (n.val - 1) * C n.val * am n.val ^ (2 * m) else 0) := by
              rw [hcancel, zero_add, hplus, hmin]
    have hre : (⟪ηMat, liouvillePow H (2 * m) ηMat⟫_ℂ).re =
        2 * ∑ n ∈ range N, A n * C (n + 1) * ap n ^ (2 * m) := by
      rw [htr, hdiag_sum, ← Complex.ofReal_sum, Complex.ofReal_re]
      rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
        (if n < N then A n * C (n + 1) * ap n ^ (2 * m) else 0) +
        (if 1 ≤ n then A (n - 1) * C n * am n ^ (2 * m) else 0)) (N + 1)]
      rw [Finset.sum_add_distrib]
      have s1 : (∑ n ∈ range (N + 1), if n < N then A n * C (n + 1) * ap n ^ (2 * m) else 0) =
          ∑ n ∈ range N, A n * C (n + 1) * ap n ^ (2 * m) := by
        rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl N)),
          add_zero]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hn) h)]
      have s2 : (∑ n ∈ range (N + 1), if 1 ≤ n then A (n - 1) * C n * am n ^ (2 * m) else 0) =
          ∑ n ∈ range N, A n * C (n + 1) * ap n ^ (2 * m) := by
        rw [Finset.sum_range_succ', ite_eq_right_iff.mpr (by omega), add_zero]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (show 1 ≤ n + 1 by omega) h), Nat.add_sub_cancel,
          hshift n (Finset.mem_range.mp hn), (even_two_mul m).neg_pow]
      rw [s1, s2, ← two_mul]
    rw [hre]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
    rw [show 2 * m - 1 = 2 * k + 1 by omega]
    exact krylovMoment_odd_eq_zero hH hη k

/-- End-to-end derivation for any finite discrete birth-death quantum system: builds the
orthonormal eigenbasis `U`, proves the double-commutator closure `\eqref{twocom}`, and evaluates
all Krylov moments `\eqref{mainth}`. -/
theorem discrete_system_moments_of_data {N : ℕ} {B D η E : ℕ → ℝ} {P : ℕ → ℝ → ℝ}
    {A C ap am : ℕ → ℝ} {R0 R1 Rm1 : ℝ[X]}
    (hBD : IsBirthDeathRates N B D)
    (hη_nz : (realDiagOp fun x : Fin (N + 1) ↦ η x.val) ≠ 0)
    (hE_inj : ∀ m n, m ≤ N → n ≤ N → m ≠ n → E m ≠ E n)
    (hf0 : ∀ n, n ≤ N → P n (η 0) ≠ 0)
    (hdiff : ∀ n x, n ≤ N → x ≤ N →
      B x * (P n (η x) - P n (η (x + 1))) + D x * (P n (η x) - P n (η (x - 1))) =
        E n * P n (η x))
    (h3term : ∀ n, n ≤ N → ∀ x, x ≤ N →
      η x * P n (η x) = A n * (P (n + 1) (η x) - P n (η x)) +
        C n * (P (n - 1) (η x) - P n (η x)))
    (hC0 : C 0 = 0) (hAN : A N = 0)
    (hsum : ∀ n, n ≤ N → ap n + am n = R1.eval (E n))
    (hprod : ∀ n, n ≤ N → ap n * am n = -R0.eval (E n))
    (halp : ∀ n, n < N → E (n + 1) - E n = ap n)
    (halm : ∀ n, 1 ≤ n → n ≤ N → E (n - 1) - E n = am n)
    (hshift : ∀ n, n < N → am (n + 1) = -ap n)
    (hR_diag : ∀ n, n ≤ N → R0.eval (E n) * (-(A n + C n)) = -Rm1.eval (E n)) :
    let H := birthDeathHam N B D
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    ∃ (U : OpMat N) (d : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < d n) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (E n.val : ℂ)) ∧
      (∀ n, n ≤ N → 0 ≤ E n) ∧
      liouvillePow H 2 ηMat =
        ηMat * Polynomial.aeval H R0 + liouville H ηMat * Polynomial.aeval H R1 +
          Polynomial.aeval H Rm1 ∧
      0 < ∑ x ∈ range (N + 1), η x ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * (∑ n ∈ range N, A n * C (n + 1) * ap n ^ (2 * m)) /
            (∑ x ∈ range (N + 1), η x ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  intro H ηMat
  let w := weightOfBD B D
  have hw_pos : ∀ x, x ≤ N → 0 < w x := weightOfBD_pos hBD
  have hw_step : ∀ x, x < N → D (x + 1) * w (x + 1) = B x * w x :=
    fun _ hx ↦ weightOfBD_step hBD hx
  obtain ⟨U, d, hd_pos, hU_apply, hU_left, hU_right, hHU, hEnonneg⟩ :=
    orthonormal_eigenbasis_of_diffOp hBD hw_pos hw_step hE_inj hf0 hdiff
  have hHU_spec : H = spectralOp U (fun n ↦ (E n.val : ℂ)) :=
    hHU.trans (spectralOp_def U (fun n ↦ (E n.val : ℂ))).symm
  have htwocom := twocom_of_three_term hU_apply hU_left hU_right hHU_spec hd_pos h3term hC0 hAN
    hsum hprod halp halm hR_diag
  have ⟨hnorm_pos, hmom⟩ := krylovMoment_discrete_exact (birthDeathHam_isHermitian N B D) hη_nz
    hU_apply hU_left hU_right hHU_spec hd_pos h3term hC0 hAN htwocom hsum hprod halp halm hshift
    hR_diag
  rw [norm_sq_realDiagOp_nat] at hnorm_pos
  refine ⟨U, d, hd_pos, hU_left, hU_right, hHU_spec, hEnonneg, htwocom, hnorm_pos, fun m hm ↦ ?_⟩
  have hm' := hmom m hm
  rw [norm_sq_realDiagOp_nat] at hm'
  exact hm'

/-- Gauge invariance of `A_n C_{n+1}` under polynomial rescaling `P_n ↦ γ_n P_n`. -/
theorem three_term_prod_gauge_indep {A C A' C' γ : ℕ → ℝ}
    (hγ : ∀ n, γ n ≠ 0)
    (hA : ∀ n, A' n = (γ n / γ (n + 1)) * A n)
    (hC : ∀ n, C' n = (γ n / γ (n - 1)) * C n) (n : ℕ) :
    A' n * C' (n + 1) = A n * C (n + 1) := by
  rw [hA n, hC (n + 1), Nat.add_sub_cancel]
  have h1 : γ n ≠ 0 := hγ n
  have h2 : γ (n + 1) ≠ 0 := hγ (n + 1)
  field_simp [h1, h2]

/-- Sharp Proposition `\label{prop:scale}` (constant moments case): if `\mu_{2m} = \mu_2`
for `m ≥ 1` with `0 < \mu_2 < 1`, then `b_1 ≠ 0`, `b_2 ≠ 0`, `b_3 = 0`, so Lanczos stops at
`\mathcal{O}_2`. -/
theorem prop_scale_constant_sharp {N : ℕ} {H η : OpMat N} (hH : H.IsHermitian)
    (hη : η.IsHermitian) {μ₂ : ℝ} (hμ_pos : 0 < μ₂) (hμ_lt : μ₂ < 1)
    (hmom : ∀ m : ℕ, 1 ≤ m → krylovMoment H η (2 * m) = μ₂) :
    lanczosB H η 1 ^ 2 = μ₂ ∧
      lanczosB H η 2 ^ 2 = 1 - μ₂ ∧
      lanczosB H η 1 ≠ 0 ∧
      lanczosB H η 2 ≠ 0 ∧
      lanczosB H η 3 = 0 := by
  have h2 : krylovMoment H η 2 = μ₂ := hmom 1 le_rfl
  have h4 : krylovMoment H η 4 = μ₂ := hmom 2 (by omega)
  have h6 : krylovMoment H η 6 = μ₂ := hmom 3 (by omega)
  have hb1sq : lanczosB H η 1 ^ 2 = μ₂ := by rw [lanczosB_one_sq hH, h2]
  have hb1 : lanczosB H η 1 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hb1sq; linarith
  have hb2sq : lanczosB H η 2 ^ 2 = 1 - μ₂ := by
    rw [lanczosB_two_sq hH hη hb1, h4, h2, div_self (ne_of_gt hμ_pos)]
  have hb2 : lanczosB H η 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hb2sq; linarith
  have hb3sq : lanczosB H η 3 ^ 2 = 0 := by
    rw [lanczosB_three_sq hH hη hb1 hb2, h2, h4, h6]
    have hmu_ne : μ₂ ≠ 0 := ne_of_gt hμ_pos
    have hdenom : μ₂ * (μ₂ - μ₂ ^ 2) ≠ 0 :=
      mul_ne_zero hmu_ne (by nlinarith)
    field_simp [hmu_ne, hdenom]
    ring
  exact ⟨hb1sq, hb2sq, hb1, hb2, sq_eq_zero_iff.mp hb3sq⟩

/-- Sharp Proposition `\label{prop:scale}` (geometric moments case) and Hamiltonian/time
rescaling: if `\mu_{2m} = \lambda^{2(m-1)} \mu_2` with `\lambda > 0`
and `0 < \mu_2 < \lambda^2`, then `b_1^2 = \mu_2`, `b_2^2 = \lambda^2 - \mu_2 > 0`, `b_3 = 0`
(Lanczos stops at `\mathcal{O}_2`), and `\lambda^{-1} H` reduces to constant moments
`\mu_2 / \lambda^2` with time rescaling
`heisenbergOp (\lambda^{-1} H) \eta (\lambda t) = heisenbergOp H \eta t`. -/
theorem prop_scale_geometric_sharp {N : ℕ} {H η : OpMat N} (hH : H.IsHermitian)
    (hη : η.IsHermitian) {lam μ₂ : ℝ} (hlam : 0 < lam) (hμ_pos : 0 < μ₂) (hμ_lt : μ₂ < lam ^ 2)
    (hmom : ∀ m : ℕ, 1 ≤ m → krylovMoment H η (2 * m) = lam ^ (2 * (m - 1)) * μ₂) :
    lanczosB H η 1 ^ 2 = μ₂ ∧
      lanczosB H η 2 ^ 2 = lam ^ 2 - μ₂ ∧
      lanczosB H η 1 ≠ 0 ∧
      lanczosB H η 2 ≠ 0 ∧
      lanczosB H η 3 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → krylovMoment ((lam⁻¹ : ℂ) • H) η (2 * m) = μ₂ / lam ^ 2) ∧
      (∀ t : ℝ, heisenbergOp ((lam⁻¹ : ℂ) • H) η (lam * t) = heisenbergOp H η t) := by
  have h2 : krylovMoment H η 2 = μ₂ := by simpa using hmom 1 le_rfl
  have h4 : krylovMoment H η 4 = lam ^ 2 * μ₂ := by simpa using hmom 2 (by omega)
  have h6 : krylovMoment H η 6 = lam ^ 4 * μ₂ := by simpa using hmom 3 (by omega)
  have hb1sq : lanczosB H η 1 ^ 2 = μ₂ := by rw [lanczosB_one_sq hH, h2]
  have hb1 : lanczosB H η 1 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hb1sq; linarith
  have hμ_ne : μ₂ ≠ 0 := ne_of_gt hμ_pos
  have hb2sq : lanczosB H η 2 ^ 2 = lam ^ 2 - μ₂ := by
    rw [lanczosB_two_sq hH hη hb1, h4, h2]
    field_simp [hμ_ne]
  have hb2 : lanczosB H η 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hb2sq; linarith
  have hb3sq : lanczosB H η 3 ^ 2 = 0 := by
    rw [lanczosB_three_sq hH hη hb1 hb2, h2, h4, h6]
    have hdenom : μ₂ * (lam ^ 2 * μ₂ - μ₂ ^ 2) ≠ 0 :=
      mul_ne_zero hμ_ne (by nlinarith)
    field_simp [hμ_ne, hdenom]
    ring
  have hrescaled_mom : ∀ m : ℕ, 1 ≤ m →
      krylovMoment ((lam⁻¹ : ℂ) • H) η (2 * m) = μ₂ / lam ^ 2 := by
    intro m hm
    have hcoe : (lam⁻¹ : ℂ) = ((lam⁻¹ : ℝ) : ℂ) := by simp
    rw [hcoe, krylovMoment_smul, hmom m hm, inv_pow]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hexp : 2 * m = 2 + 2 * (m - 1) := by omega
    rw [hexp, pow_add]
    field_simp [hlam_ne]
  have hrescaled_time : ∀ t : ℝ,
      heisenbergOp ((lam⁻¹ : ℂ) • H) η (lam * t) = heisenbergOp H η t := by
    intro t
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlam)
    have hO0 : lanczosO ((lam⁻¹ : ℂ) • H) η 0 = lanczosO H η 0 := by
      rw [lanczosO_zero, lanczosO_zero]
    have hs1 : (Complex.I * ((lam * t : ℝ) : ℂ)) • ((lam⁻¹ : ℂ) • H) =
        (Complex.I * (t : ℂ)) • H := by
      rw [smul_smul]; congr 1; push_cast; field_simp [hlamC]
    have hs2 : (-Complex.I * ((lam * t : ℝ) : ℂ)) • ((lam⁻¹ : ℂ) • H) =
        (-Complex.I * (t : ℂ)) • H := by
      rw [smul_smul]; congr 1; push_cast; field_simp [hlamC]
    rw [heisenbergOp_def, heisenbergOp_def, hO0, hs1, hs2]
  exact ⟨hb1sq, hb2sq, hb1, hb2, sq_eq_zero_iff.mp hb3sq, hrescaled_mom, hrescaled_time⟩

/-- **Case-1 counterexample to the literal Proposition `\label{prop:scale}` (`main.tex:922-933`)**:
when `\mu_{2m} = \mu_2` with `\mu_2 = 1 = \lambda^2` (even for a `2 × 2` PSD Hermitian Hamiltonian
and nonzero real diagonal `η`), `b_2 = 0` so Lanczos stops at `\mathcal{O}_1`, not
`\mathcal{O}_2`. -/
theorem exists_const_moments_stops_at_one :
    ∃ (H η : OpMat 1), H.IsHermitian ∧ η.IsHermitian ∧ η ≠ 0 ∧
      (∀ m : ℕ, 1 ≤ m → krylovMoment H η (2 * m) = 1) ∧
      lanczosB H η 1 = 1 ∧ lanczosB H η 2 = 0 ∧ lanczosO H η 2 = 0 := by
  let B : ℕ → ℝ := fun x ↦ if x = 0 then 1 / 2 else 0
  let D : ℕ → ℝ := fun x ↦ if x = 1 then 1 / 2 else 0
  let H : OpMat 1 := birthDeathHam 1 B D
  let η : OpMat 1 := realDiagOp fun x : Fin 2 ↦ if x.val = 0 then -1 else 1
  have hH : H.IsHermitian := birthDeathHam_isHermitian 1 B D
  have hη : η.IsHermitian := realDiagOp_isHermitian _
  have hη0 : η ≠ 0 := by
    intro h0
    have h := congr_arg (fun M : OpMat 1 ↦ M 1 1) h0
    simp [η] at h
  have hnorm_sq : ‖η‖ ^ 2 = 2 := by
    rw [norm_sq_realDiagOp, Fin.sum_univ_two]
    norm_num
  have hL : liouville H η = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (-1 : ℂ) else if i = 1 ∧ j = 0 then (1 : ℂ) else 0 := by
    ext i j
    rw [liouville_def]
    simp only [H, η, B, D, Matrix.sub_apply, Matrix.mul_apply,
      birthDeathHam_apply, realDiagOp_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hL2 : liouvillePow H 2 η = η := by
    rw [liouvillePow_succ, liouvillePow_succ, liouvillePow_zero, hL]
    ext i j
    rw [liouville_def]
    simp only [H, η, B, D, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      birthDeathHam_apply, realDiagOp_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hL_even : ∀ m : ℕ, liouvillePow H (2 * m) η = η := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.mul_succ, liouvillePow_add, hL2, ih]
  have hmom : ∀ m : ℕ, 1 ≤ m → krylovMoment H η (2 * m) = 1 := by
    intro m _
    rw [krylovMoment_eq_div_normSq, hL_even m, hnorm_sq]
    have hinner : ⟪η, η⟫_ℂ = ((‖η‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.coe_algebraMap]
    rw [hinner, hnorm_sq]
    norm_num
  have hb1sq : lanczosB H η 1 ^ 2 = 1 := by
    rw [lanczosB_one_sq hH, show (2 : ℕ) = 2 * 1 by rfl, hmom 1 le_rfl]
  have hb1 : lanczosB H η 1 = 1 := by
    have hnn := lanczosB_nonneg H η 1
    nlinarith [sq_nonneg (lanczosB H η 1 - 1)]
  have hb1_ne : lanczosB H η 1 ≠ 0 := by rw [hb1]; exact one_ne_zero
  have hb2sq : lanczosB H η 2 ^ 2 = 0 := by
    rw [lanczosB_two_sq hH hη hb1_ne, show (4 : ℕ) = 2 * 2 by rfl, hmom 2 (by omega),
      show (2 : ℕ) = 2 * 1 by rfl, hmom 1 le_rfl]
    norm_num
  have hb2 : lanczosB H η 2 = 0 := sq_eq_zero_iff.mp hb2sq
  have hO2 : lanczosO H η 2 = 0 := by
    rw [lanczosO_succ, hb2]
    simp
  exact ⟨H, η, hH, hη, hη0, hmom, hb1, hb2, hO2⟩

end MomentEvaluationAndScaling

end

end Papers.arxiv_2403_06391
