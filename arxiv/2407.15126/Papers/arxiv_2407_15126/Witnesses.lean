module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Li Yang, "Quantum Truncated
   Differential and Boomerang Attack", arXiv:2407.15126, https://arxiv.org/abs/2407.15126.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Papers.arxiv_2407_15126.BernsteinVazirani
public import Papers.arxiv_2407_15126.Boomerang
public import Papers.arxiv_2407_15126.Defs
public import Papers.arxiv_2407_15126.TruncatedDifferential

import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses and Sharpness Examples

This module provides concrete, non-degenerate intended-domain witnesses certifying that the
hypotheses of every main theorem in `Papers.arxiv_2407_15126` are jointly satisfiable on
nontrivial nonlinear Boolean functions, keyed block ciphers, and boomerang decompositions:

* `bent2`: the 2-bit bent function `f(x₀, x₁) = x₀ ∧ x₁`, jointly witnessing Theorem 1 and
  Theorem 2 (`γ_f = 1/2 < 1`, `Δx = (1, 0) ∉ D_f^0`).
* `theorem_1_universal_quantifier_counterexample`: verifies on `bent2` (`q = 1`, `ε = 1/3`) that
  the bound `1 - exp(-2 q ε^2)` of Theorem 1 (`main.tex:245-249`) holds in its pointwise soundness
  form (`theorem_1`), whereas quantifying universally over all `Δx ∈ Z^0` inside the probability
  fails without a union-bound factor.
* `nonlinearCipher2`: a 2-bit block, 2-bit key nonlinear cipher
  (`E_k(x) = (x₀ ⊕ k₀, (x₀ ∧ x₁) ⊕ k₁)`) admitting a nontrivial truncated differential `(a, b)`
  with `1` predicted bit (`d = 1`) and `1` unpredicted bit (`*`), jointly witnessing SNR
  (`S/N = 2 > 1`), `ValidAlg2Output`, Theorem 3, and Algorithm 3 (`alg3_soundness`), as well as a
  concrete non-degenerate `IsRightQuadruple`.
-/

public section

namespace Papers.arxiv_2407_15126

open Cslib Cslib.BitString Finset

/-! ### Bent Function Witness for Theorems 1–2 and Universal-Quantifier Counterexample -/

/-- The 2-bit nonlinear bent function `f(x₀, x₁) = x₀ ∧ x₁`. -/
def bent2 : BooleanFunction 2 :=
  fun x ↦ x 0 && x 1

/-- The nonzero input difference `Δx = (true, false) ∈ 𝔽₂²`. -/
def nonzeroDiff2 : BitString 2 :=
  fun i ↦ i = 0

/-- For `bent2` and any nonzero `Δx ∈ 𝔽₂²`, the differential probability
`boolDiffProb bent2 Δx false` equals `1 / 2`. -/
theorem bent2_boolDiffProb_false {Δx : BitString 2} (hΔ : Δx ≠ 0) :
    boolDiffProb bent2 Δx false = 1 / 2 := by
  rw [boolDiffProb_eq_div]
  have hcard : #(Finset.univ.filter fun x : BitString 2 ↦ (bent2 (x + Δx) ^^ bent2 x) = false) =
      2 := by
    have h01 : Δx 0 = true ∨ Δx 1 = true := by
      by_contra h
      push Not at h
      apply hΔ
      funext i
      fin_cases i
      · exact Bool.eq_false_iff.mpr h.1
      · exact Bool.eq_false_iff.mpr h.2
    have hcases : ∀ a b : Bool, (a = true ∨ b = true) →
        #(Finset.univ.filter fun x : BitString 2 ↦
          (bent2 (x + fun i ↦ if i = 0 then a else b) ^^ bent2 x) = false) = 2 := by
      decide
    have hΔeq : Δx = fun i : Fin 2 ↦ if i = 0 then Δx 0 else Δx 1 := by
      funext i
      fin_cases i <;> rfl
    rw [hΔeq]
    exact hcases (Δx 0) (Δx 1) h01
  rw [hcard]
  norm_num

/-- `nonzeroDiff2` is nonzero. -/
theorem nonzeroDiff2_ne_zero : nonzeroDiff2 ≠ 0 := by
  intro h
  have h0 : nonzeroDiff2 0 = false := congrFun h 0
  simp [nonzeroDiff2] at h0

/-- `nonzeroDiff2 ∉ D_{bent2}^0`. -/
theorem nonzeroDiff2_notMem_completeDiffSet_bent2 :
    nonzeroDiff2 ∉ completeDiffSet bent2 false := by
  rw [mem_completeDiffSet_iff_boolDiffProb_eq_one, bent2_boolDiffProb_false nonzeroDiff2_ne_zero]
  norm_num

/-- `maxNonCompleteDiffProb bent2 ≤ 1 / 2` (so `a₀ = 1 / 2 < 1` witnesses Theorem 2). -/
theorem maxNonCompleteDiffProb_bent2_le : maxNonCompleteDiffProb bent2 ≤ 1 / 2 := by
  refine maxNonCompleteDiffProb_le_of_forall bent2 (by norm_num) fun Δx hΔx i ↦ ?_
  have hne : Δx ≠ 0 := by
    intro h0
    subst h0
    exact hΔx (mem_completeDiff.mpr (Or.inl (zero_mem_completeDiffSet_false bent2)))
  have hf : boolDiffProb bent2 Δx false = 1 / 2 := bent2_boolDiffProb_false hne
  have ht : boolDiffProb bent2 Δx true = 1 / 2 := by
    have := boolDiffProb_add_compl bent2 Δx
    linarith
  cases i <;> linarith

/-- Joint intended-domain witness for **Theorem 1** and **Theorem 2** on the nonlinear bent
function `bent2` (`n = 2`, `γ_f ≤ 1/2 < 1`, `Δx = (1, 0) ∉ D_f^0`). -/
theorem witness_theorems_1_and_2 :
    ((alg1SamplesPMF bent2 2).toOuterMeasure
      {W | nonzeroDiff2 ∈ alg1SolSet W false →
        1 - boolDiffProb bent2 nonzeroDiff2 false < 1 / 3}).toReal >
        1 - Real.exp (-2 * (2 : ℝ) * (1 / 3 : ℝ) ^ 2) ∧
    ((alg1SamplesPMF bent2 2).toOuterMeasure
      {W | alg1Outputs W ∧ nonzeroDiff2 ∈ alg1SolSet W false}).toReal ≤ (1 / 2 : ℝ) ^ 2 :=
  ⟨theorem_1 (by omega) bent2 nonzeroDiff2 false (by norm_num) (by norm_num),
   theorem_2_and_alg1Outputs (by omega) bent2 maxNonCompleteDiffProb_bent2_le
     nonzeroDiff2_notMem_completeDiffSet_bent2⟩

/-- Counterexample clarifying the universal-quantifier reading of Theorem 1 (`main.tex:245-249`):
for `bent2` with `q = 1` and `ε = 1/3`, every possible BV sample `W : Fin 1 → BitString 2` leaves
a nonzero vector `Δx ∈ alg1SolSet W false` with `1 - boolDiffProb bent2 Δx false = 1/2 ≥ 1/3`, so
`Pr[∀ Δx ∈ Z^0, 1 - boolDiffProb bent2 Δx false < 1/3] = 0 < 1 - exp(-2 · 1 · (1/3)^2)`. -/
theorem theorem_1_universal_quantifier_counterexample :
    ((alg1SamplesPMF bent2 1).toOuterMeasure
      {W | ∀ Δx ∈ alg1SolSet W false, 1 - boolDiffProb bent2 Δx false < 1 / 3}).toReal = 0 ∧
    (0 : ℝ) < 1 - Real.exp (-2 * (1 : ℝ) * (1 / 3 : ℝ) ^ 2) := by
  constructor
  · have hempty :
        {W : Fin 1 → BitString 2 |
          ∀ Δx ∈ alg1SolSet W false, 1 - boolDiffProb bent2 Δx false < 1 / 3} = ∅ := by
      ext W
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      have hex : ∃ Δx : BitString 2, Δx ≠ 0 ∧ Δx ⬝ᵥ W 0 = false := by
        have hdec : ∀ u : BitString 2, ∃ Δx : BitString 2, Δx ≠ 0 ∧ Δx ⬝ᵥ u = false := by decide
        exact hdec (W 0)
      obtain ⟨Δx, hne, hdot⟩ := hex
      refine ⟨Δx, mem_alg1SolSet.mpr fun l ↦ by fin_cases l; exact hdot, ?_⟩
      rw [bent2_boolDiffProb_false hne]
      norm_num
    rw [hempty]
    have h0 : (alg1SamplesPMF bent2 1).toOuterMeasure ∅ = 0 := by simp
    rw [h0, ENNReal.toReal_zero]
  · have hlt : Real.exp (-2 * (1 : ℝ) * (1 / 3 : ℝ) ^ 2) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    linarith

/-! ### Nonlinear Keyed Cipher Witness for SNR, Theorem 3, and Algorithm 3 -/

/-- A concrete 2-bit block, 2-bit key nonlinear cipher:
`E_k(x₀, x₁) = (x₀ ⊕ k₀, (x₀ ∧ x₁) ⊕ k₁)`.
Bit 0 is affine with differential probability `1` for `(1, 0) → 1` across all keys, while bit 1 is
nonlinear with differential probability `1/2`. -/
def nonlinearCipher2 : BitString 2 → BitString 2 → BitString 2 :=
  fun k x i ↦ if i = 0 then x 0 ^^ k 0 else (x 0 && x 1) ^^ k 1

/-- The truncated output difference `(1, *)` predicting bit `0` as `true` and leaving bit `1`
unpredicted. -/
def truncOut2 : TruncatedDiff 2 :=
  fun i ↦ if i = 0 then some true else none

/-- For every key `k ∈ 𝔽₂²`, the truncated differential `(nonzeroDiff2, truncOut2)` of
`nonlinearCipher2 k` has exact probability `1`. -/
theorem nonlinearCipher2_exactTruncDiffProb (k : BitString 2) :
    exactTruncDiffProb (nonlinearCipher2 k) nonzeroDiff2 truncOut2 = 1 := by
  rw [exactTruncDiffProb_eq_div]
  have hall :
      (Finset.univ.filter fun x : BitString 2 ↦
        truncOut2.Agrees (nonlinearCipher2 k (x + nonzeroDiff2) + nonlinearCipher2 k x)) =
      Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i b hi
    fin_cases i
    · simp only [truncOut2, Fin.zero_eta, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      change ((x 0 ^^ true) ^^ k 0) ^^ (x 0 ^^ k 0) = true
      cases x 0 <;> cases k 0 <;> rfl
    · simp [truncOut2] at hi
  rw [hall, Finset.card_univ, BitString.card]
  norm_num

/-- Concrete intended-domain witness for SNR (`main.tex:363-366`), `ValidAlg2Output` non-vacuity,
**Theorem 3** (`n = 2`, `m = 2`, `σ = 3/4`, `τ = 2`, `q = 256`), and **Algorithm 3** (`r = 2`). -/
theorem witness_snr_theorem_3_and_alg3 :
    (1 < snr 4 1 (avgCountPerPair truncOut2 4) 1) ∧
    (∃ ω : Fin 2 → Fin 256 → BitString (2 + 2),
      ValidAlg2Output ω (3 / 4) nonzeroDiff2 truncOut2) ∧
    (((alg2PMF nonlinearCipher2 (3 / 4) 256).toOuterMeasure
      {out | ∀ a b, out = some (a, b) →
        ∃ S : Finset (BitString 2), (#S : ℝ) / (2 ^ 2 : ℝ) > 1 - 1 / 2 ∧
          ∀ k ∈ S, exactTruncDiffProb (nonlinearCipher2 k) a b > 3 / 4}).toReal >
        1 - (2 : ℝ) * Real.exp (-(2 : ℝ))) ∧
    (((alg3PMF 2 (fun _ ↦ nonlinearCipher2) (fun _ ↦ nonlinearCipher2) (3 / 4) 256).toOuterMeasure
      {out | ∀ D, out = some D →
        1 ≤ D.upperRounds ∧ D.upperRounds ≤ 2 ∧
        D.lowerRounds = 2 - D.upperRounds ∧
        IsGoodBoomerang nonlinearCipher2 nonlinearCipher2 (3 / 4) 2 D}).toReal >
        1 - 2 * (2 : ℝ) * (2 : ℝ) * Real.exp (-(2 : ℝ))) := by
  have hpred : predictedCount truncOut2 = 1 := by
    rw [predictedCount_eq_card_support]
    have hsupp : truncOut2.support = {0} := by
      ext i
      fin_cases i <;> simp [truncOut2]
    rw [hsupp, Finset.card_singleton]
  have hsnr : 1 < snr 4 1 (avgCountPerPair truncOut2 4) 1 :=
    snr_gt_one truncOut2 (σ := 3 / 4) (by norm_num) (by norm_num) (by rw [hpred]; norm_num)
  have hvalid : ∃ ω : Fin 2 → Fin 256 → BitString (2 + 2),
      ValidAlg2Output ω (3 / 4) nonzeroDiff2 truncOut2 := by
    let u0 : BitString (2 + 2) := fun i ↦ i.1 = 0
    refine ⟨fun _ _ ↦ u0, validAlg2Output_iff.mpr ⟨{0}, Finset.singleton_nonempty 0, ?_, ?_, ?_⟩⟩
    · norm_num
    · refine ⟨nonzeroDiff2, nonzeroDiff2_ne_zero, fun j hj ↦ ?_⟩
      rw [Finset.mem_singleton.mp hj]
      refine mem_alg2SolUnion.mpr (Or.inr (mem_alg2SolSet.mpr fun _ ↦ ?_))
      decide
    · intro j
      fin_cases j
      · simp only [Fin.zero_eta, Finset.mem_singleton, ↓reduceIte]
        refine ⟨true, mem_alg2SolSet.mpr fun _ ↦ ?_, rfl⟩
        decide
      · simp [truncOut2]
  have hq : (2 : ℝ) ^ 2 * (2 : ℝ) ^ 3 / (2 * (1 - 3 / 4 : ℝ) ^ 2) ≤ (256 : ℕ) := by norm_num
  have hthm3 := theorem_3 (n := 2) (m := 2) (q := 256) (by omega) nonlinearCipher2
    (σ := 3 / 4) (τ := 2) (by norm_num) (by norm_num) (by norm_num) hq
  have halg3 := alg3_soundness (n := 2) (m := 2) (q := 256) (r := 2) (by omega) (by omega)
    (fun _ ↦ nonlinearCipher2) (fun _ ↦ nonlinearCipher2)
    (σ := 3 / 4) (τ := 2) (by norm_num) (by norm_num) (by norm_num) hq
  exact ⟨hsnr, hvalid, hthm3, halg3⟩

/-- Concrete non-degenerate intended-domain witness for `IsRightQuadruple` and
`boomerang_middle_cancellation` on `n = 2` with four distinct plaintexts `P, P', Q, Q'`. -/
theorem witness_right_quadruple :
    ∃ (E₁ E₂ : BitString 2 → BitString 2) (Δx Δy Γx Γy : TruncatedDiff 2)
      (P P' Q Q' : BitString 2),
      P ≠ P' ∧ P ≠ Q ∧ P' ≠ Q' ∧ Q ≠ Q' ∧
      Δy.support ⊆ Γy.support ∧
      IsRightQuadruple E₁ E₂ Δx Δy Γx Γy P P' Q Q' := by
  let E₁ : BitString 2 → BitString 2 := fun x i ↦ if i = 0 then x 0 else x 1 ^^ x 0
  let E₂ : BitString 2 → BitString 2 := fun y i ↦ if i = 0 then y 0 ^^ y 1 else y 1
  let Δx : TruncatedDiff 2 := ofComplete nonzeroDiff2
  let Δy : TruncatedDiff 2 := truncOut2
  let Γx : TruncatedDiff 2 := ofComplete (fun _ ↦ true)
  let Γy : TruncatedDiff 2 := ofComplete (fun i ↦ i = 1)
  let P : BitString 2 := 0
  let P' : BitString 2 := nonzeroDiff2
  let Q : BitString 2 := fun i ↦ i = 1
  let Q' : BitString 2 := fun _ ↦ true
  refine ⟨E₁, E₂, Δx, Δy, Γx, Γy, P, P', Q, Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · simp [Γy]
  · rw [isRightQuadruple_iff]
    have hPP' : Δy.Agrees (E₁ P + E₁ P') := by
      intro i b hi
      fin_cases i
      · simp only [Δy, truncOut2, Fin.zero_eta, ↓reduceIte, Option.some.injEq] at hi
        subst hi
        decide
      · simp [Δy, truncOut2] at hi
    have hPQ : Γy.Agrees (E₁ P + E₁ Q) := agrees_ofComplete_iff _ _ |>.mpr (by decide)
    have hP'Q' : Γy.Agrees (E₁ P' + E₁ Q') := agrees_ofComplete_iff _ _ |>.mpr (by decide)
    refine ⟨agrees_ofComplete_iff _ _ |>.mpr (by decide), hPP',
      agrees_ofComplete_iff _ _ |>.mpr (by decide),
      boomerang_middle_cancellation E₁ (by simp [Γy]) hPP' hPQ hP'Q',
      agrees_ofComplete_iff _ _ |>.mpr (by decide), hPQ,
      agrees_ofComplete_iff _ _ |>.mpr (by decide), hP'Q'⟩

end Papers.arxiv_2407_15126
