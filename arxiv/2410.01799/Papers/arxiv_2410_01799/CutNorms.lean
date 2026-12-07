module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex W. Neal Riasanovsky, Sarah El Kazdadi,
   "Efficient $1$-bit tensor approximations", arXiv:2410.01799,
   https://arxiv.org/abs/2410.01799. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01799.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unsigned and Signed Cut Norms and Rank-1 Approximations (Sections 2 & 3.1)

This module formalizes Section 2 (unsigned cut norm, Frieze–Kannan decompositions, signed cut
norm, signed cut decompositions) and the Section 3.1 program equivalences (`SgnCut`, `LeftSgnCut`,
`RightSgnCut`) of Alex W. Neal Riasanovsky and Sarah El Kazdadi,
*Efficient $1$-bit tensor approximations* (`arXiv:2410.01799`).

## Main results

- `unsignedCutNorm_eq_sup_abs_frobeniusInner`: `‖A‖_□ = max_{S, T} |⟨1_{S × T}, A⟩_F|`
  (Section 2.1).
- `fk_one_optimal_scalar`, `fk_one_not_solved_by_cutNorm`, `fk_two_requires_scalar_update`:
  the two structural drawbacks of Frieze–Kannan decompositions in Section 2.1 (optimal scalar
  `d = ⟨1_{S × T}, A⟩_F / (|S| |T|)`, a concrete `2 × 2` matrix where `FK₁(A)` is not solved by
  any cut-norm maximizer, and non-orthogonality forcing scalar updates in `FK₂(A)`).
- `signedCutNorm_eq_sSup_box`, `signedCutNorm_eq_inftyToOneOpNorm`:
  `‖A‖_■ = max_{x, y ∈ [-1, 1]} ⟨x, A y⟩ = ‖A‖_{∞ → 1}` (Section 2.2).
- `signedCutNorm_eq_leftSgnCut`, `signedCutNorm_eq_rightSgnCut`:
  equivalence of `SgnCut(A)`, `LeftSgnCut(A)`, and `RightSgnCut(A)` (Section 3.1).
- `sc_one_solved_by_signedCutNorm`: `SC₁(A)` is directly solved by any maximizer of `‖A‖_■`.
- `sum_sq_dotProduct_mulVec_sign`, `frobeniusNorm_le_signedCutNorm`,
  `signedCutNorm_le_sqrt_mul_frobeniusNorm`, `unsignedCutNorm_le_signedCutNorm`,
  `signedCutNorm_le_four_mul_unsignedCutNorm`: Parseval identity, norm axioms, and sharp norm
  comparisons.
-/

public section

namespace Papers.arxiv_2410_01799

open scoped Matrix Matrix.Norms.Frobenius

/-! ### Section 2.1: Unsigned Cut Norm and Frieze–Kannan Decompositions -/

/-- The unsigned cut norm equals `max_{S, T} |⟨1_{S × T}, A⟩_F|` (Section 2.1). -/
theorem unsignedCutNorm_eq_sup_abs_frobeniusInner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    unsignedCutNorm A =
      Finset.univ.sup' Finset.univ_nonempty fun p : Finset (Fin m) × Finset (Fin n) ↦
        |frobeniusInner (rectIndicator p.1 p.2) A| := by
  apply le_antisymm
  · obtain ⟨S, T, hST⟩ := exists_eq_unsignedCutNorm A
    rw [← hST, ← frobeniusInner_rectIndicator]
    exact Finset.le_sup' (f := fun p : Finset (Fin m) × Finset (Fin n) ↦
      |frobeniusInner (rectIndicator p.1 p.2) A|) (Finset.mem_univ (S, T))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    rw [frobeniusInner_rectIndicator]
    exact abs_sum_le_unsignedCutNorm A p.1 p.2

/-- Expansion of the squared Frobenius error `‖A - d · 1_{S × T}‖_F²` for a 1-term
Frieze–Kannan approximation. -/
theorem fk_one_error_sq_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin n)) (d : ℝ) :
    ‖A - d • rectIndicator S T‖ ^ 2 =
      ‖A‖ ^ 2 - 2 * d * frobeniusInner (rectIndicator S T) A +
        d ^ 2 * ((S.card : ℝ) * (T.card : ℝ)) := by
  rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_sub_left, frobeniusInner_sub_right,
    frobeniusInner_sub_right, frobeniusInner_smul_left, frobeniusInner_smul_right,
    frobeniusInner_smul_right, frobeniusInner_smul_left, frobeniusInner_comm A (rectIndicator S T),
    ← frobeniusNorm_sq_eq_frobeniusInner A,
    ← frobeniusNorm_sq_eq_frobeniusInner (rectIndicator S T),
    frobeniusNorm_sq_rectIndicator]
  ring

/-- For fixed nonempty `S, T`, the optimal scalar minimizing `‖A - d · 1_{S × T}‖_F` is
`d = ⟨1_{S × T}, A⟩_F / (|S| · |T|)` (Section 2.1, Item 1). -/
theorem fk_one_optimal_scalar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {S : Finset (Fin m)} {T : Finset (Fin n)} (hS : S.Nonempty) (hT : T.Nonempty) :
    let dOpt := frobeniusInner (rectIndicator S T) A / ((S.card : ℝ) * (T.card : ℝ))
    (∀ d : ℝ, ‖A - dOpt • rectIndicator S T‖ ≤ ‖A - d • rectIndicator S T‖) ∧
      ‖A - dOpt • rectIndicator S T‖ ^ 2 =
        ‖A‖ ^ 2 - (frobeniusInner (rectIndicator S T) A) ^ 2 / ((S.card : ℝ) * (T.card : ℝ)) := by
  intro dOpt
  have hSTpos : (0 : ℝ) < (S.card : ℝ) * (T.card : ℝ) := by
    have h1 : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have h2 : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
    positivity
  have hSTne : (S.card : ℝ) * (T.card : ℝ) ≠ 0 := ne_of_gt hSTpos
  have hsq : ‖A - dOpt • rectIndicator S T‖ ^ 2 =
      ‖A‖ ^ 2 - (frobeniusInner (rectIndicator S T) A) ^ 2 / ((S.card : ℝ) * (T.card : ℝ)) := by
    rw [fk_one_error_sq_eq]
    dsimp only [dOpt]
    field_simp [hSTne]
    ring
  refine ⟨fun d ↦ ?_, hsq⟩
  have hle_sq : ‖A - dOpt • rectIndicator S T‖ ^ 2 ≤ ‖A - d • rectIndicator S T‖ ^ 2 := by
    rw [hsq, fk_one_error_sq_eq]
    have hnonneg :
        0 ≤ (d * ((S.card : ℝ) * (T.card : ℝ)) - frobeniusInner (rectIndicator S T) A) ^ 2 /
          ((S.card : ℝ) * (T.card : ℝ)) := by
      positivity
    have hident :
        (‖A‖ ^ 2 - 2 * d * frobeniusInner (rectIndicator S T) A +
          d ^ 2 * ((S.card : ℝ) * (T.card : ℝ))) -
        (‖A‖ ^ 2 - (frobeniusInner (rectIndicator S T) A) ^ 2 /
          ((S.card : ℝ) * (T.card : ℝ))) =
        (d * ((S.card : ℝ) * (T.card : ℝ)) - frobeniusInner (rectIndicator S T) A) ^ 2 /
          ((S.card : ℝ) * (T.card : ℝ)) := by
      field_simp [hSTne]
      ring
    linarith
  nlinarith [norm_nonneg (A - dOpt • rectIndicator S T), norm_nonneg (A - d • rectIndicator S T)]

/-- Section 2.1, Item 1: `FK₁(A)` is not in general solved by maximizing the unsigned cut norm
`‖A‖_□`. On the concrete `2 × 2` matrix `A = [[3, 1], [0, 0]]`, every rectangle `(S, T)`
attaining `‖A‖_□ = 4` contains `{(0, 0), (0, 1)}` and incurs Frobenius error `≥ √2` for all
scalars `d`, whereas `(S', T', d') = ({0}, {0}, 3)` achieves strictly smaller error `1`. -/
theorem fk_one_not_solved_by_cutNorm :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (S T : Finset (Fin 2)),
        |∑ i ∈ S, ∑ j ∈ T, A i j| = unsignedCutNorm A →
        ∃ (S' T' : Finset (Fin 2)) (d' : ℝ),
          ∀ d : ℝ, ‖A - d' • rectIndicator S' T'‖ < ‖A - d • rectIndicator S T‖) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 else if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨A, fun S T hST ↦ ?_⟩
  have hnorm_ge : (4 : ℝ) ≤ unsignedCutNorm A := by
    have h := abs_sum_le_unsignedCutNorm A {0} Finset.univ
    have hval :
        |∑ i ∈ ({0} : Finset (Fin 2)), ∑ j ∈ (Finset.univ : Finset (Fin 2)), A i j| = 4 := by
      simp [A, Fin.sum_univ_two]
      norm_num
    linarith
  have hA_nonneg : ∀ i j, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ T, A i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA_nonneg i j
  have hsum_ge4 : 4 ≤ ∑ i ∈ S, ∑ j ∈ T, A i j := by
    rw [abs_of_nonneg hsum_nonneg] at hST
    linarith
  have h0S : (0 : Fin 2) ∈ S := by
    by_contra h0
    have hzero : ∑ i ∈ S, ∑ j ∈ T, A i j = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i ≠ 0 := fun h ↦ h0 (h ▸ hi)
      simp [A, hne]
    linarith
  have h0T : (0 : Fin 2) ∈ T := by
    by_contra h0
    have hle1 : ∑ i ∈ S, ∑ j ∈ T, A i j ≤ 1 := by
      calc
        ∑ i ∈ S, ∑ j ∈ T, A i j
          ≤ ∑ i : Fin 2, ∑ j ∈ T, A i j :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦
              Finset.sum_nonneg fun j _ ↦ hA_nonneg i j
        _ = ∑ j ∈ T, A 0 j := by simp [A, Fin.sum_univ_two]
        _ ≤ ∑ j ∈ ({1} : Finset (Fin 2)), A 0 j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hA_nonneg 0 j
            intro j hj
            fin_cases j
            · exact absurd hj h0
            · simp
        _ = 1 := by simp [A]
    linarith
  have h1T : (1 : Fin 2) ∈ T := by
    by_contra h1
    have hle3 : ∑ i ∈ S, ∑ j ∈ T, A i j ≤ 3 := by
      calc
        ∑ i ∈ S, ∑ j ∈ T, A i j
          ≤ ∑ i : Fin 2, ∑ j ∈ T, A i j :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦
              Finset.sum_nonneg fun j _ ↦ hA_nonneg i j
        _ = ∑ j ∈ T, A 0 j := by simp [A, Fin.sum_univ_two]
        _ ≤ ∑ j ∈ ({0} : Finset (Fin 2)), A 0 j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hA_nonneg 0 j
            intro j hj
            fin_cases j
            · simp
            · exact absurd hj h1
        _ = 3 := by simp [A]
    linarith
  refine ⟨{0}, {0}, 3, fun d ↦ ?_⟩
  have hbetter_sq : ‖A - (3 : ℝ) • rectIndicator {0} {0}‖ ^ 2 = 1 := by
    rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_sum]
    simp [A, rectIndicator_apply, Fin.sum_univ_two]
  have hcut_sq : 2 ≤ ‖A - d • rectIndicator S T‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_sum]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, rectIndicator_apply]
    have h00 : (A 0 0 - d * (if (0 : Fin 2) ∈ S ∧ (0 : Fin 2) ∈ T then 1 else 0)) = 3 - d := by
      simp [A, h0S, h0T]
    have h01 : (A 0 1 - d * (if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ T then 1 else 0)) = 1 - d := by
      simp [A, h0S, h1T]
    have h10 : 0 ≤ (A 1 0 - d * (if (1 : Fin 2) ∈ S ∧ (0 : Fin 2) ∈ T then 1 else 0)) *
        (A 1 0 - d * (if (1 : Fin 2) ∈ S ∧ (0 : Fin 2) ∈ T then 1 else 0)) := mul_self_nonneg _
    have h11 : 0 ≤ (A 1 1 - d * (if (1 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ T then 1 else 0)) *
        (A 1 1 - d * (if (1 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ T then 1 else 0)) := mul_self_nonneg _
    rw [h00, h01]
    nlinarith [sq_nonneg (d - 2)]
  nlinarith [norm_nonneg (A - (3 : ℝ) • rectIndicator {0} {0}),
    norm_nonneg (A - d • rectIndicator S T)]

/-- Section 2.1, Item 2: non-orthogonality of indicator matrices `1_{S × T}` forces scalar
updates when extending an `FK₁(A)` solution to `FK₂(A)`. On `A = [[1, 1], [1, 0]]`, the unique
global `FK₁(A)` minimizer is `S₁ × T₁ = {0, 1} × {0, 1}` with `d₁Opt = 3 / 4` (squared error
`3 / 4`), while `S₂ × T₂ = {1} × {1}` has `⟨1_{S₁ × T₁}, 1_{S₂ × T₂}⟩_F = 1 > 0`. Updating
`(d₁, d₂)` to `(1, -1)` solves `FK₂(A)` with zero error, whereas keeping `d₁ = d₁Opt` fixed
incurs error `≥ √3 / 4 > 0` for every choice of `(S₂', T₂', d₂')`. -/
theorem fk_two_requires_scalar_update :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
    let S₁ : Finset (Fin 2) := Finset.univ
    let T₁ : Finset (Fin 2) := Finset.univ
    let S₂ : Finset (Fin 2) := {1}
    let T₂ : Finset (Fin 2) := {1}
    let d₁Opt := frobeniusInner (rectIndicator S₁ T₁) A / ((S₁.card : ℝ) * (T₁.card : ℝ))
    0 < frobeniusInner (rectIndicator S₁ T₁) (rectIndicator S₂ T₂) ∧
      (∀ (S : Finset (Fin 2)) (T : Finset (Fin 2)) (d : ℝ),
        ‖A - d₁Opt • rectIndicator S₁ T₁‖ ≤ ‖A - d • rectIndicator S T‖) ∧
      ∃ d₁ d₂ : ℝ,
        ‖A - (d₁ • rectIndicator S₁ T₁ + d₂ • rectIndicator S₂ T₂)‖ = 0 ∧
        ∀ (S₂' : Finset (Fin 2)) (T₂' : Finset (Fin 2)) (d₂' : ℝ),
          ‖A - (d₁ • rectIndicator S₁ T₁ + d₂ • rectIndicator S₂ T₂)‖ <
            ‖A - (d₁Opt • rectIndicator S₁ T₁ + d₂' • rectIndicator S₂' T₂')‖ := by
  intro A S₁ T₁ S₂ T₂ d₁Opt
  have hinner : frobeniusInner (rectIndicator S₁ T₁) (rectIndicator S₂ T₂) = 1 := by
    rw [frobeniusInner_rectIndicator_rectIndicator]
    simp [S₁, T₁, S₂, T₂]
  have hd₁ : d₁Opt = 3 / 4 := by
    dsimp only [d₁Opt]
    rw [frobeniusInner_rectIndicator]
    simp [A, S₁, T₁, Fin.sum_univ_two]
    norm_num
  have hAnorm : ‖A‖ ^ 2 = 3 := by
    rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_sum]
    simp [A, Fin.sum_univ_two]
    norm_num
  have hfk1_val : ‖A - d₁Opt • rectIndicator S₁ T₁‖ ^ 2 = 3 / 4 := by
    rw [hd₁, frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_sum]
    simp [A, S₁, T₁, rectIndicator_apply, Fin.sum_univ_two]
    norm_num
  have hfk1_opt : ∀ (S : Finset (Fin 2)) (T : Finset (Fin 2)) (d : ℝ),
      ‖A - d₁Opt • rectIndicator S₁ T₁‖ ≤ ‖A - d • rectIndicator S T‖ := by
    intro S T d
    have hge_sq : (3 / 4 : ℝ) ≤ ‖A - d • rectIndicator S T‖ ^ 2 := by
      by_cases hS : S.Nonempty
      · by_cases hT : T.Nonempty
        · have hopt := (fk_one_optimal_scalar A hS hT).1 d
          have hopt_sq : ‖A - (frobeniusInner (rectIndicator S T) A /
              ((S.card : ℝ) * (T.card : ℝ))) • rectIndicator S T‖ ^ 2 ≤
              ‖A - d • rectIndicator S T‖ ^ 2 := by
            simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hopt
          rw [(fk_one_optimal_scalar A hS hT).2, hAnorm] at hopt_sq
          have hsum_nonneg : 0 ≤ frobeniusInner (rectIndicator S T) A := by
            rw [frobeniusInner_rectIndicator]
            refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
            by_cases hij : i = 1 ∧ j = 1 <;> simp [A, hij]
          have hsum_le_card :
              frobeniusInner (rectIndicator S T) A ≤ (S.card : ℝ) * (T.card : ℝ) := by
            rw [frobeniusInner_rectIndicator]
            calc
              ∑ i ∈ S, ∑ j ∈ T, A i j
                ≤ ∑ _i ∈ S, ∑ _j ∈ T, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                  by_cases hij : i = 1 ∧ j = 1 <;> simp [A, hij]
              _ = (S.card : ℝ) * (T.card : ℝ) := by simp
          have hcard_pos : (0 : ℝ) < (S.card : ℝ) * (T.card : ℝ) := by
            have hSc : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
            have hTc : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
            positivity
          by_cases hle2 : S.card * T.card ≤ 2
          · have hcard_le2 : (S.card : ℝ) * (T.card : ℝ) ≤ 2 := by exact_mod_cast hle2
            have hsq_le :
                (frobeniusInner (rectIndicator S T) A) ^ 2 ≤
                  ((S.card : ℝ) * (T.card : ℝ)) ^ 2 :=
              sq_le_sq' (by linarith) hsum_le_card
            have hdiv_le :
                (frobeniusInner (rectIndicator S T) A) ^ 2 /
                    ((S.card : ℝ) * (T.card : ℝ)) ≤
                  (S.card : ℝ) * (T.card : ℝ) := by
              rw [div_le_iff₀ hcard_pos]
              nlinarith
            linarith
          · have hSc_le : S.card ≤ 2 := by simpa using Finset.card_le_univ S
            have hTc_le : T.card ≤ 2 := by simpa using Finset.card_le_univ T
            have hSc_eq : S.card = 2 := by nlinarith
            have hTc_eq : T.card = 2 := by nlinarith
            have hSuniv : S = Finset.univ :=
              Finset.eq_univ_of_card S (by simpa using hSc_eq)
            have hTuniv : T = Finset.univ :=
              Finset.eq_univ_of_card T (by simpa using hTc_eq)
            have hinner3 : frobeniusInner (rectIndicator S T) A = 3 := by
              rw [hSuniv, hTuniv, frobeniusInner_rectIndicator]
              simp [A, Fin.sum_univ_two]
              norm_num
            rw [hinner3, hSc_eq, hTc_eq] at hopt_sq
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hT
          have hrect : rectIndicator S T = 0 := by
            ext i j
            simp [rectIndicator_apply, hT]
          rw [hrect, smul_zero, sub_zero, hAnorm]
          norm_num
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hrect : rectIndicator S T = 0 := by
          ext i j
          simp [rectIndicator_apply, hS]
        rw [hrect, smul_zero, sub_zero, hAnorm]
        norm_num
    nlinarith [norm_nonneg (A - d₁Opt • rectIndicator S₁ T₁),
      norm_nonneg (A - d • rectIndicator S T)]
  refine ⟨by linarith, hfk1_opt, 1, -1, ?_, ?_⟩
  · have hzero_sq :
        ‖A - ((1 : ℝ) • rectIndicator S₁ T₁ + (-1 : ℝ) • rectIndicator S₂ T₂)‖ ^ 2 = 0 := by
      rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_sum]
      simp [A, S₁, T₁, S₂, T₂, rectIndicator_apply, Fin.sum_univ_two]
    nlinarith [norm_nonneg (A - ((1 : ℝ) • rectIndicator S₁ T₁ + (-1 : ℝ) • rectIndicator S₂ T₂))]
  · intro S₂' T₂' d₂'
    have hzero : ‖A - ((1 : ℝ) • rectIndicator S₁ T₁ + (-1 : ℝ) • rectIndicator S₂ T₂)‖ = 0 := by
      have hzero_sq :
          ‖A - ((1 : ℝ) • rectIndicator S₁ T₁ + (-1 : ℝ) • rectIndicator S₂ T₂)‖ ^ 2 = 0 := by
        rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_sum]
        simp [A, S₁, T₁, S₂, T₂, rectIndicator_apply, Fin.sum_univ_two]
      nlinarith [norm_nonneg (A - ((1 : ℝ) • rectIndicator S₁ T₁ + (-1 : ℝ) • rectIndicator S₂ T₂))]
    rw [hzero]
    have hR1 :
        A - (d₁Opt • rectIndicator S₁ T₁ + d₂' • rectIndicator S₂' T₂') =
          (A - d₁Opt • rectIndicator S₁ T₁) - d₂' • rectIndicator S₂' T₂' := by
      abel
    let R₁ := A - d₁Opt • rectIndicator S₁ T₁
    have hR1_sq : (3 / 16 : ℝ) ≤ ‖R₁ - d₂' • rectIndicator S₂' T₂'‖ ^ 2 := by
      by_cases hS : S₂'.Nonempty
      · by_cases hT : T₂'.Nonempty
        · have hopt := (fk_one_optimal_scalar R₁ hS hT).1 d₂'
          have hopt_sq :
              ‖R₁ - (frobeniusInner (rectIndicator S₂' T₂') R₁ /
                  ((S₂'.card : ℝ) * (T₂'.card : ℝ))) • rectIndicator S₂' T₂'‖ ^ 2 ≤
                ‖R₁ - d₂' • rectIndicator S₂' T₂'‖ ^ 2 := by
            simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hopt
          rw [(fk_one_optimal_scalar R₁ hS hT).2, hfk1_val] at hopt_sq
          have hinner_abs : |frobeniusInner (rectIndicator S₂' T₂') R₁| ≤ 3 / 4 := by
            rw [frobeniusInner_rectIndicator, abs_le]
            have hR1_apply : ∀ i j : Fin 2,
                R₁ i j = if i = 1 ∧ j = 1 then (-3 / 4 : ℝ) else 1 / 4 := by
              intro i j
              by_cases hij : i = 1 ∧ j = 1
              · simp [R₁, A, S₁, T₁, rectIndicator_apply, hd₁, hij]
                norm_num
              · simp [R₁, A, S₁, T₁, rectIndicator_apply, hd₁, hij]
                norm_num
            have hup : ∑ i ∈ S₂', ∑ j ∈ T₂', R₁ i j ≤ 3 / 4 := by
              calc
                ∑ i ∈ S₂', ∑ j ∈ T₂', R₁ i j
                  ≤ ∑ i ∈ S₂', ∑ j ∈ T₂', max (R₁ i j) 0 :=
                    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_max_left _ _
                _ ≤ ∑ i ∈ S₂', ∑ j : Fin 2, max (R₁ i j) 0 :=
                    Finset.sum_le_sum fun i _ ↦
                      Finset.sum_le_univ_sum_of_nonneg fun j ↦ le_max_right _ _
                _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, max (R₁ i j) 0 :=
                    Finset.sum_le_univ_sum_of_nonneg fun i ↦
                      Finset.sum_nonneg fun j _ ↦ le_max_right _ _
                _ = 3 / 4 := by
                    simp [Fin.sum_univ_two, hR1_apply]
                    norm_num
            have hlo : -(3 / 4 : ℝ) ≤ ∑ i ∈ S₂', ∑ j ∈ T₂', R₁ i j := by
              have hneg : ∑ i ∈ S₂', ∑ j ∈ T₂', (-R₁ i j) ≤ 3 / 4 := by
                calc
                  ∑ i ∈ S₂', ∑ j ∈ T₂', (-R₁ i j)
                    ≤ ∑ i ∈ S₂', ∑ j ∈ T₂', max (-R₁ i j) 0 :=
                      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_max_left _ _
                  _ ≤ ∑ i ∈ S₂', ∑ j : Fin 2, max (-R₁ i j) 0 :=
                      Finset.sum_le_sum fun i _ ↦
                        Finset.sum_le_univ_sum_of_nonneg fun j ↦ le_max_right _ _
                  _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, max (-R₁ i j) 0 :=
                      Finset.sum_le_univ_sum_of_nonneg fun i ↦
                        Finset.sum_nonneg fun j _ ↦ le_max_right _ _
                  _ = 3 / 4 := by
                      simp [Fin.sum_univ_two, hR1_apply]
                      norm_num
              simp only [Finset.sum_neg_distrib] at hneg
              linarith
            exact ⟨hlo, hup⟩
          have hsq_le : (frobeniusInner (rectIndicator S₂' T₂') R₁) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
            have := mul_self_le_mul_self (abs_nonneg _) hinner_abs
            simpa [sq, sq_abs] using this
          have hcard_ge : (1 : ℝ) ≤ (S₂'.card : ℝ) * (T₂'.card : ℝ) := by
            have hSc : (1 : ℝ) ≤ (S₂'.card : ℝ) := by exact_mod_cast hS.card_pos
            have hTc : (1 : ℝ) ≤ (T₂'.card : ℝ) := by exact_mod_cast hT.card_pos
            nlinarith
          have hdiv_le :
              (frobeniusInner (rectIndicator S₂' T₂') R₁) ^ 2 /
                  ((S₂'.card : ℝ) * (T₂'.card : ℝ)) ≤ 9 / 16 := by
            calc
              (frobeniusInner (rectIndicator S₂' T₂') R₁) ^ 2 /
                  ((S₂'.card : ℝ) * (T₂'.card : ℝ))
                ≤ (frobeniusInner (rectIndicator S₂' T₂') R₁) ^ 2 / 1 :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hcard_ge
              _ ≤ 9 / 16 := by linarith
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hT
          have hrect : rectIndicator S₂' T₂' = 0 := by
            ext i j
            simp [rectIndicator_apply, hT]
          rw [hrect, smul_zero, sub_zero, hfk1_val]
          norm_num
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hrect : rectIndicator S₂' T₂' = 0 := by
          ext i j
          simp [rectIndicator_apply, hS]
        rw [hrect, smul_zero, sub_zero, hfk1_val]
        norm_num
    rw [hR1]
    nlinarith [norm_nonneg (R₁ - d₂' • rectIndicator S₂' T₂')]

/-! ### Sections 2.2 & 3.1: Signed Cut Norm Equivalences -/

/-- `SgnCut(A) = LeftSgnCut(A) = max_{s ∈ σ(m)} ‖Aᵀ s‖₁` (Section 3.1). -/
theorem signedCutNorm_eq_leftSgnCut {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm A =
      Finset.univ.sup' Finset.univ_nonempty fun s : SignBitset m ↦
        l1Norm (Aᵀ *ᵥ signVecToReal s) := by
  apply le_antisymm
  · obtain ⟨s, t, hst⟩ := exists_eq_signedCutNorm A
    rw [← hst]
    calc
      signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t)
        = (Aᵀ *ᵥ signVecToReal s) ⬝ᵥ signVecToReal t := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = signVecToReal t ⬝ᵥ (Aᵀ *ᵥ signVecToReal s) := dotProduct_comm _ _
      _ ≤ l1Norm (Aᵀ *ᵥ signVecToReal s) := dotProduct_signVecToReal_le_l1Norm t _
      _ ≤ _ := Finset.le_sup' (f := fun s' : SignBitset m ↦ l1Norm (Aᵀ *ᵥ signVecToReal s'))
          (Finset.mem_univ s)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
    let t := signBitsetOfVec (Aᵀ *ᵥ signVecToReal s)
    calc
      l1Norm (Aᵀ *ᵥ signVecToReal s)
        = signVecToReal t ⬝ᵥ (Aᵀ *ᵥ signVecToReal s) := (dotProduct_signBitsetOfVec _).symm
      _ = signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t) := by
          rw [dotProduct_comm, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ ≤ signedCutNorm A := dotProduct_mulVec_le_signedCutNorm A s t

/-- `SgnCut(A) = RightSgnCut(A) = max_{t ∈ σ(n)} ‖A t‖₁` (Section 3.1). -/
theorem signedCutNorm_eq_rightSgnCut {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm A =
      Finset.univ.sup' Finset.univ_nonempty fun t : SignBitset n ↦
        l1Norm (A *ᵥ signVecToReal t) := by
  rw [show signedCutNorm A = A.linfToL1Norm from rfl, Matrix.linfToL1Norm_eq_sup_sum_abs]
  have hval : ∀ t : SignBitset n,
      (∑ i : Fin m, |∑ j : Fin n, A i j * (signBitsetEquivUnits n t j : ℝ)|) =
        l1Norm (A *ᵥ signVecToReal t) := by
    intro t
    rw [l1Norm_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, signBitsetEquivUnits_apply_coe]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    have hle := Finset.le_sup' (f := fun t : SignBitset n ↦ l1Norm (A *ᵥ signVecToReal t))
      (Finset.mem_univ ((signBitsetEquivUnits n).symm x))
    have hrew := hval ((signBitsetEquivUnits n).symm x)
    rw [(signBitsetEquivUnits n).apply_symm_apply] at hrew
    linarith
  · refine Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ ?_
    have hle := Finset.le_sup'
      (f := fun x : Fin n → ℤˣ ↦ ∑ i : Fin m, |∑ j : Fin n, A i j * (x j : ℝ)|)
      (Finset.mem_univ (signBitsetEquivUnits n t))
    linarith [hval t]

/-- For all `x ∈ [-1, 1]^m` and `y ∈ [-1, 1]^n`, `⟨x, A y⟩ ≤ ‖A‖_■` (Section 2.2). -/
theorem dotProduct_mulVec_le_signedCutNorm_of_mem_Icc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hy : ∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) :
    x ⬝ᵥ (A *ᵥ y) ≤ signedCutNorm A := by
  let s := signBitsetOfVec (A *ᵥ y)
  let t := signBitsetOfVec (Aᵀ *ᵥ signVecToReal s)
  calc
    x ⬝ᵥ (A *ᵥ y) ≤ l1Norm (A *ᵥ y) := dotProduct_le_l1Norm_of_mem_Icc hx
    _ = signVecToReal s ⬝ᵥ (A *ᵥ y) := (dotProduct_signBitsetOfVec _).symm
    _ = y ⬝ᵥ (Aᵀ *ᵥ signVecToReal s) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ ≤ l1Norm (Aᵀ *ᵥ signVecToReal s) := dotProduct_le_l1Norm_of_mem_Icc hy
    _ = signVecToReal t ⬝ᵥ (Aᵀ *ᵥ signVecToReal s) := (dotProduct_signBitsetOfVec _).symm
    _ = signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t) := by
        rw [dotProduct_comm, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    _ ≤ signedCutNorm A := dotProduct_mulVec_le_signedCutNorm A s t

/-- Section 2.2: `‖A‖_■ = max_{x ∈ [-1, 1]^m, y ∈ [-1, 1]^n} ⟨x, A y⟩`. -/
theorem signedCutNorm_eq_sSup_box {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm A =
      sSup { r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
        (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) ∧
          r = x ⬝ᵥ (A *ᵥ y) } := by
  obtain ⟨s, t, hst⟩ := exists_eq_signedCutNorm A
  symm
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨signedCutNorm A, signVecToReal s, signVecToReal t,
      signVecToReal_mem_Icc s, signVecToReal_mem_Icc t, hst.symm⟩
  · rintro _ ⟨x, y, hx, hy, rfl⟩
    exact dotProduct_mulVec_le_signedCutNorm_of_mem_Icc A hx hy
  · intro w hw
    exact ⟨signedCutNorm A, ⟨signVecToReal s, signVecToReal t,
      signVecToReal_mem_Icc s, signVecToReal_mem_Icc t, hst.symm⟩, hw⟩

/-- Section 2.2: `‖A‖_■ = ‖A‖_{∞ → 1}`, where `‖A‖_{∞ → 1}` is the Mathlib operator norm of
`A : (ℝ^n, ‖·‖_∞) →L[ℝ] (ℝ^m, ‖·‖₁)`. -/
theorem signedCutNorm_eq_inftyToOneOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm A = ‖matrixInftyToOneOp A‖ := by
  apply le_antisymm
  · rw [signedCutNorm_eq_rightSgnCut]
    refine Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ ?_
    let y : WithLp ⊤ (Fin n → ℝ) := WithLp.toLp ⊤ (signVecToReal t)
    have hy_norm : ‖y‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine Real.iSup_le (fun j ↦ ?_) zero_le_one
      change |signVecToReal t j| ≤ 1
      simp [signVecToReal_apply]
    calc
      l1Norm (A *ᵥ signVecToReal t) = ‖matrixInftyToOneOp A y‖ :=
        (matrixInftyToOneOp_norm_apply A y).symm
      _ ≤ ‖matrixInftyToOneOp A‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ y
      _ ≤ ‖matrixInftyToOneOp A‖ * 1 :=
        mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
      _ = ‖matrixInftyToOneOp A‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_bound _ (signedCutNorm_nonneg A) fun y ↦ ?_
    by_cases hy0 : ‖y‖ = 0
    · have hyz : y = 0 := norm_eq_zero.mp hy0
      simp [hyz]
    · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
      let u : Fin n → ℝ := ‖y‖⁻¹ • y.ofLp
      have hu : ∀ j, u j ∈ Set.Icc (-1 : ℝ) 1 := by
        intro j
        rw [Set.mem_Icc, ← abs_le]
        have hj : |y.ofLp j| ≤ ‖y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
        calc
          |u j| = |‖y‖⁻¹ * y.ofLp j| := rfl
          _ = ‖y‖⁻¹ * |y.ofLp j| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hypos)]
          _ ≤ ‖y‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr (le_of_lt hypos))
          _ = 1 := inv_mul_cancel₀ hy0
      have hscale : A *ᵥ y.ofLp = ‖y‖ • (A *ᵥ u) := by
        dsimp only [u]
        rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hy0, one_smul]
      have hle : l1Norm (A *ᵥ u) ≤ signedCutNorm A := by
        rw [← dotProduct_signBitsetOfVec]
        exact dotProduct_mulVec_le_signedCutNorm_of_mem_Icc A
          (signVecToReal_mem_Icc _) hu
      calc
        ‖matrixInftyToOneOp A y‖ = l1Norm (A *ᵥ y.ofLp) := matrixInftyToOneOp_norm_apply A y
        _ = ‖y‖ * l1Norm (A *ᵥ u) := by
          rw [hscale, l1Norm_smul, abs_of_pos hypos]
        _ ≤ ‖y‖ * signedCutNorm A := mul_le_mul_of_nonneg_left hle (le_of_lt hypos)
        _ = signedCutNorm A * ‖y‖ := mul_comm _ _

/-- In contrast to `FK₁(A)` (`fk_one_not_solved_by_cutNorm`), the 1-width signed cut program
`SC₁(A)` is solved directly by any maximizer `(s, t)` of `‖A‖_■` with scalar
`c = ‖A‖_■ / (m n)` (Sections 2.2 and 3). -/
theorem sc_one_solved_by_signedCutNorm {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    let mn : ℝ := (m : ℝ) * (n : ℝ)
    (∀ (s : SignBitset m) (t : SignBitset n) (c : ℝ),
      ‖A‖ ^ 2 - (signedCutNorm A) ^ 2 / mn ≤
        ‖A - c • Matrix.vecMulVec (signVecToReal s) (signVecToReal t)‖ ^ 2) ∧
    (∀ (s : SignBitset m) (t : SignBitset n),
      signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t) = signedCutNorm A →
      ‖A - (signedCutNorm A / mn) •
          Matrix.vecMulVec (signVecToReal s) (signVecToReal t)‖ ^ 2 =
        ‖A‖ ^ 2 - (signedCutNorm A) ^ 2 / mn) := by
  intro mn
  have hmn_pos : 0 < mn := by
    have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [mn]
    positivity
  have hmn_ne : mn ≠ 0 := ne_of_gt hmn_pos
  have hexpand : ∀ (s : SignBitset m) (t : SignBitset n) (c : ℝ),
      ‖A - c • Matrix.vecMulVec (signVecToReal s) (signVecToReal t)‖ ^ 2 =
        ‖A‖ ^ 2 - 2 * c * (signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t)) + c ^ 2 * mn := by
    intro s t c
    rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_sub_left, frobeniusInner_sub_right,
      frobeniusInner_sub_right, frobeniusInner_smul_left, frobeniusInner_smul_right,
      frobeniusInner_smul_right, frobeniusInner_smul_left, frobeniusInner_vecMulVec_left,
      frobeniusInner_vecMulVec_right, ← frobeniusNorm_sq_eq_frobeniusInner A,
      ← frobeniusNorm_sq_eq_frobeniusInner
        (Matrix.vecMulVec (signVecToReal s) (signVecToReal t)),
      frobeniusNorm_sq_vecMulVec_sign]
    dsimp only [mn]
    ring
  constructor
  · intro s t c
    rw [hexpand]
    set v := signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t)
    have hv : |v| ≤ signedCutNorm A := abs_dotProduct_mulVec_le_signedCutNorm A s t
    have hvsq : v ^ 2 ≤ (signedCutNorm A) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg v) hv
      simpa [sq, sq_abs] using this
    have hquad : ‖A‖ ^ 2 - v ^ 2 / mn ≤ ‖A‖ ^ 2 - 2 * c * v + c ^ 2 * mn := by
      have hdiff : (‖A‖ ^ 2 - 2 * c * v + c ^ 2 * mn) - (‖A‖ ^ 2 - v ^ 2 / mn) =
          (c * mn - v) ^ 2 / mn := by
        field_simp [hmn_ne]
        ring
      have hnn : 0 ≤ (c * mn - v) ^ 2 / mn := by positivity
      linarith
    have hdiv : v ^ 2 / mn ≤ (signedCutNorm A) ^ 2 / mn :=
      div_le_div_of_nonneg_right hvsq (le_of_lt hmn_pos)
    linarith
  · intro s t hst
    rw [hexpand, hst]
    field_simp [hmn_ne]
    ring

/-! ### Norm Properties, Parseval Identity, and Cut-Norm Comparisons -/

/-- `‖0‖_■ = 0`. -/
@[simp]
theorem signedCutNorm_zero (m n : ℕ) : signedCutNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  apply le_antisymm
  · refine signedCutNorm_le_of_forall _ fun s t ↦ ?_
    simp
  · exact signedCutNorm_nonneg _

/-- `‖-A‖_■ = ‖A‖_■`. -/
@[simp]
theorem signedCutNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm (-A) = signedCutNorm A := by
  rw [signedCutNorm_eq_inftyToOneOpNorm, signedCutNorm_eq_inftyToOneOpNorm]
  have hneg : matrixInftyToOneOp (-A) = -matrixInftyToOneOp A := by
    ext x i
    simp [matrixInftyToOneOp_apply, Matrix.neg_mulVec]
  rw [hneg, norm_neg]

/-- `‖c • A‖_■ = |c| * ‖A‖_■`. -/
theorem signedCutNorm_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm (c • A) = |c| * signedCutNorm A := by
  rw [signedCutNorm_eq_inftyToOneOpNorm, signedCutNorm_eq_inftyToOneOpNorm]
  have hsmul : matrixInftyToOneOp (c • A) = c • matrixInftyToOneOp A := by
    ext x i
    simp [matrixInftyToOneOp_apply, Matrix.smul_mulVec]
  rw [hsmul, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality `‖A + B‖_■ ≤ ‖A‖_■ + ‖B‖_■`. -/
theorem signedCutNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm (A + B) ≤ signedCutNorm A + signedCutNorm B := by
  rw [signedCutNorm_eq_inftyToOneOpNorm, signedCutNorm_eq_inftyToOneOpNorm,
    signedCutNorm_eq_inftyToOneOpNorm]
  have hadd : matrixInftyToOneOp (A + B) = matrixInftyToOneOp A + matrixInftyToOneOp B := by
    ext x i
    simp [matrixInftyToOneOp_apply, Matrix.add_mulVec]
  rw [hadd]
  exact norm_add_le _ _

/-- Transpose invariance `‖Aᵀ‖_■ = ‖A‖_■`. -/
theorem signedCutNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm Aᵀ = signedCutNorm A :=
  Matrix.linfToL1Norm_transpose A

/-- Orthogonality of sign coordinates summed over `SignBitset n`:
`∑ s : SignBitset n, s i * s i' = if i = i' then 2^n else 0`. -/
theorem sum_signBitset_mul {n : ℕ} (i i' : Fin n) :
    ∑ s : SignBitset n, signVecToReal s i * signVecToReal s i' =
      if i = i' then (2 : ℝ) ^ n else 0 := by
  by_cases h : i = i'
  · subst h
    simp [signVecToReal_apply]
  · simp only [h, ↓reduceIte]
    let flip : SignBitset n → SignBitset n := fun s k ↦ if k = i then !(s k) else s k
    have hflip_invol : Function.Involutive flip := by
      intro s
      ext k
      by_cases hk : k = i <;> simp [flip, hk]
    have hsum_eq :
        ∑ s : SignBitset n, signVecToReal s i * signVecToReal s i' =
          ∑ s : SignBitset n, signVecToReal (flip s) i * signVecToReal (flip s) i' :=
      (Fintype.sum_equiv hflip_invol.toPerm _ _ fun _ ↦ rfl).symm
    have hneg :
        ∀ s : SignBitset n,
          signVecToReal (flip s) i * signVecToReal (flip s) i' =
            -(signVecToReal s i * signVecToReal s i') := by
      intro s
      have hne : i' ≠ i := Ne.symm h
      simp [flip, signVecToReal_apply, hne]
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
    linarith

/-- Parseval identity for the rank-1 sign matrix frame:
`∑_{s ∈ σ(m), t ∈ σ(n)} ⟨s, A t⟩² = 2^{m + n} ‖A‖_F²`. -/
theorem sum_sq_dotProduct_mulVec_sign {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ s : SignBitset m, ∑ t : SignBitset n,
        (signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t)) ^ 2 =
      (2 : ℝ) ^ (m + n) * ‖A‖ ^ 2 := by
  have hexpand : ∀ (s : SignBitset m) (t : SignBitset n),
      (signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin n, ∑ i' : Fin m, ∑ j' : Fin n,
          (signVecToReal s i * signVecToReal s i') *
          (signVecToReal t j * signVecToReal t j') *
          (A i j * A i' j') := by
    intro s t
    have hlin : signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t) =
        ∑ i : Fin m, ∑ j : Fin n, signVecToReal s i * signVecToReal t j * A i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hlin, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap :
      (∑ t : SignBitset n, ∑ s : SignBitset m,
        ∑ i : Fin m, ∑ j : Fin n, ∑ i' : Fin m, ∑ j' : Fin n,
          (signVecToReal s i * signVecToReal s i') *
          (signVecToReal t j * signVecToReal t j') *
          (A i j * A i' j')) =
      ∑ i : Fin m, ∑ j : Fin n, ∑ i' : Fin m, ∑ j' : Fin n,
        (∑ s : SignBitset m, signVecToReal s i * signVecToReal s i') *
        (∑ t : SignBitset n, signVecToReal t j * signVecToReal t j') *
        (A i j * A i' j') := by
    calc
      (∑ t : SignBitset n, ∑ s : SignBitset m,
        ∑ i : Fin m, ∑ j : Fin n, ∑ i' : Fin m, ∑ j' : Fin n,
          (signVecToReal s i * signVecToReal s i') *
          (signVecToReal t j * signVecToReal t j') *
          (A i j * A i' j'))
        = ∑ i : Fin m, ∑ j : Fin n, ∑ i' : Fin m, ∑ j' : Fin n,
            ∑ t : SignBitset n, ∑ s : SignBitset m,
              (signVecToReal s i * signVecToReal s i') *
              (signVecToReal t j * signVecToReal t j') *
              (A i j * A i' j') := by
          simp_rw [Finset.sum_comm (s := Finset.univ (α := SignBitset m))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  rw [hswap]
  simp_rw [sum_signBitset_mul]
  rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [pow_add]

/-- Sharp lower bound: `‖A‖_F ≤ ‖A‖_■` for every matrix `A ∈ ℝ^{m × n}`. -/
theorem frobeniusNorm_le_signedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ≤ signedCutNorm A := by
  have hsum := sum_sq_dotProduct_mulVec_sign A
  have hub :
      ∑ s : SignBitset m, ∑ t : SignBitset n,
          (signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t)) ^ 2 ≤
        (2 : ℝ) ^ (m + n) * (signedCutNorm A) ^ 2 := by
    calc
      ∑ s : SignBitset m, ∑ t : SignBitset n,
          (signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t)) ^ 2
        ≤ ∑ _s : SignBitset m, ∑ _t : SignBitset n, (signedCutNorm A) ^ 2 := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
          have h := abs_dotProduct_mulVec_le_signedCutNorm A s t
          have := mul_self_le_mul_self (abs_nonneg _) h
          simpa [sq, sq_abs] using this
      _ = (2 : ℝ) ^ (m + n) * (signedCutNorm A) ^ 2 := by
          simp [pow_add, mul_assoc]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + n) := by positivity
  have hsq : ‖A‖ ^ 2 ≤ (signedCutNorm A) ^ 2 := by nlinarith
  nlinarith [norm_nonneg A, signedCutNorm_nonneg A]

/-- Definiteness of the signed cut norm: `‖A‖_■ = 0 ↔ A = 0`. -/
theorem signedCutNorm_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hle := frobeniusNorm_le_signedCutNorm A
    have hfn : ‖A‖ = 0 := le_antisymm (h ▸ hle) (norm_nonneg A)
    exact norm_eq_zero.mp hfn
  · rintro rfl
    exact signedCutNorm_zero m n

/-- Upper bound `‖A‖_■ ≤ √(m n) · ‖A‖_F` via Cauchy–Schwarz. -/
theorem signedCutNorm_le_sqrt_mul_frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm A ≤ Real.sqrt ((m : ℝ) * (n : ℝ)) * ‖A‖ := by
  obtain ⟨s, t, hst⟩ := exists_eq_signedCutNorm A
  rw [← hst, ← frobeniusInner_vecMulVec_left, frobeniusInner_eq_inner_euclidean]
  have hcs := real_inner_le_norm
    (toMatrixEuclidean (Matrix.vecMulVec (signVecToReal s) (signVecToReal t)))
    (toMatrixEuclidean A)
  rw [← frobeniusNorm_eq_euclideanNorm, ← frobeniusNorm_eq_euclideanNorm] at hcs
  have hnorm_st :
      ‖Matrix.vecMulVec (signVecToReal s) (signVecToReal t)‖ =
        Real.sqrt ((m : ℝ) * (n : ℝ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), frobeniusNorm_sq_vecMulVec_sign]
  simpa [hnorm_st] using hcs

/-- The unsigned cut norm is bounded above by the signed cut norm: `‖A‖_□ ≤ ‖A‖_■`. -/
theorem unsignedCutNorm_le_signedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    unsignedCutNorm A ≤ signedCutNorm A :=
  Matrix.cutNorm_le_linfToL1Norm A

/-- The signed cut norm is at most `4` times the unsigned cut norm: `‖A‖_■ ≤ 4 ‖A‖_□`. -/
theorem signedCutNorm_le_four_mul_unsignedCutNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    signedCutNorm A ≤ 4 * unsignedCutNorm A :=
  Matrix.linfToL1Norm_le_four_mul_cutNorm A

end Papers.arxiv_2410_01799
