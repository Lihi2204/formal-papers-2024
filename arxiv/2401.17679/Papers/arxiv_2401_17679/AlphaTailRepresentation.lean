module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.AlphaConvergents
public import Papers.arxiv_2401_17679.ContinuedFractionBridge
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Continued Fraction Tail Representation for $\alpha$-Continued Fractions

Formalization of Section 3, Remark 3.7 item 2 (`BCM.tex:633-650`) of Bakhtawar--Carminati--Marmi
(`arXiv:2401.17679v2`): for every $\alpha \in (0, 1]$, irrational $x$, and step $N \in \mathbb{N}$,
the iterate $A_\alpha^N(x)$ admits a continued fraction tail representation
$[0; b, b', a_K, a_{K+1}, \dots]$ driven by a state automaton `cfState α x N = (b, b', K)`
whose large partial quotients recover regular convergents of `Int.fract x`.

## Main declarations

- `cfA`, `cfTailSeq`, `cfTailEval`, `cfState`, `cfBound` (with `*_def` equations): regular digit
  stream, tail sequence, tail evaluation, automaton state, and threshold $\lfloor 1/\alpha \rfloor
  + 1$.
- `cfTailEval_bounds`, `alphaStep_of_inv`, `cfState_inv`: bounds and invariant for `cfState`.
- `exists_alphaOrbit_eq_cf_tail`: Section 3 Remark 3.7 item 2 (`BCM.tex:633-650`).
- `cfState_convergents_of_large`, `cfState_hits_large`: convergent matching and hitting lemmas
  for large regular partial quotients.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`):
- Section 3, Remark 3.7 item 2 (`BCM.tex:633-650`): `cfState`, `cfState_inv`,
  `exists_alphaOrbit_eq_cf_tail`.
-/

public section

open Finset Set
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Continued Fraction Tail Automaton and Representation -/

section AlphaTailRepresentation

/-- Regular continued fraction digits of the fractional part of $x$. -/
noncomputable def cfA (x : ℝ) : ℕ → ℕ := GenContFract.cfDigit (Int.fract x)

theorem cfA_def (x : ℝ) : cfA x = GenContFract.cfDigit (Int.fract x) := by rfl

theorem cfA_apply (x : ℝ) (n : ℕ) : cfA x n = GenContFract.cfDigit (Int.fract x) n := by rfl

/-- Continued fraction digit sequence of the tail $[0; b, b', a_K, a_{K+1}, \dots]$. -/
noncomputable def cfTailSeq (x : ℝ) (b b' K : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => b
  | 2 => b'
  | j + 3 => cfA x (K + j)

theorem cfTailSeq_def (x : ℝ) (b b' K : ℕ) : cfTailSeq x b b' K = fun j ↦
    if j = 0 then 0 else if j = 1 then b else if j = 2 then b' else cfA x (K + (j - 3)) := by
  ext j; rcases j with _ | _ | _ | m <;> simp [cfTailSeq]

@[simp]
theorem cfTailSeq_zero (x : ℝ) (b b' K : ℕ) : cfTailSeq x b b' K 0 = 0 := by rfl

@[simp]
theorem cfTailSeq_one (x : ℝ) (b b' K : ℕ) : cfTailSeq x b b' K 1 = b := by rfl

@[simp]
theorem cfTailSeq_two (x : ℝ) (b b' K : ℕ) : cfTailSeq x b b' K 2 = b' := by rfl

@[simp]
theorem cfTailSeq_add_three (x : ℝ) (b b' K j : ℕ) :
    cfTailSeq x b b' K (j + 3) = cfA x (K + j) := by rfl

private lemma one_le_cfTailSeq {x : ℝ} (hx : Irrational x) {b b' K : ℕ}
    (hb : 1 ≤ b) (hb' : 1 ≤ b') (hK : 1 ≤ K) : ∀ i, 1 ≤ i → 1 ≤ cfTailSeq x b b' K i
  | 0, hi => absurd hi (by omega)
  | 1, _ => hb | 2, _ => hb' | _ + 3, _ => one_le_cfDigit_fract hx (by omega)

private lemma infEvalInt_congr_pos {a₀ : ℤ} {a a' : ℕ → ℕ} (h : ∀ i, 1 ≤ i → a i = a' i) :
    GenContFract.infEvalInt a₀ a = GenContFract.infEvalInt a₀ a' := by
  have heq : GenContFract.finEvalInt a₀ a = GenContFract.finEvalInt a₀ a' := by
    ext n; simp only [GenContFract.finEvalInt_def, GenContFract.finEvalList_def, List.map_map]
    congr 2; exact List.map_congr_left fun i _ ↦ by simp [h (i + 1) (by omega)]
  simp only [GenContFract.infEvalInt_def, heq]

/-- Real value $[0; b, b', a_K, a_{K+1}, \dots]$ of the continued fraction tail. -/
noncomputable def cfTailEval (x : ℝ) (b b' K : ℕ) : ℝ :=
  GenContFract.infEvalInt 0 (cfTailSeq x b b' K)

theorem cfTailEval_def (x : ℝ) (b b' K : ℕ) :
    cfTailEval x b b' K = GenContFract.infEvalInt 0 (cfTailSeq x b b' K) := by rfl

/-- Standard unit-interval and one-step reciprocal bounds for `cfTailEval x b b' K`. -/
theorem cfTailEval_bounds {x : ℝ} (hx : Irrational x) (b b' K : ℕ)
    (hb : 1 ≤ b) (hb' : 1 ≤ b') (hK : 1 ≤ K) :
    0 < cfTailEval x b b' K ∧ cfTailEval x b b' K < 1 ∧
      ((b : ℝ) + 1)⁻¹ < cfTailEval x b b' K ∧ cfTailEval x b b' K < (b : ℝ)⁻¹ :=
  have ha := one_le_cfTailSeq hx hb hb' hK
  ⟨GenContFract.infEvalInt_zero_pos ha, GenContFract.infEvalInt_zero_lt_one ha,
    by simpa [cfTailEval, cfTailSeq] using GenContFract.inv_add_one_lt_infEvalInt_zero ha,
    by simpa [cfTailEval, cfTailSeq] using GenContFract.infEvalInt_zero_lt_inv ha⟩

private lemma cfTailEval_eq_inv_add {x : ℝ} (hx : Irrational x) (b b' K : ℕ)
    (hb : 1 ≤ b) (hb' : 1 ≤ b') (hK : 1 ≤ K) :
    cfTailEval x b b' K = ((b : ℝ) + cfTailEval x b' (cfA x K) (K + 1))⁻¹ := by
  have ha := one_le_cfTailSeq hx hb hb' hK
  have hrec := GenContFract.infEvalInt_eq_add_inv 0 ha
  rw [Int.cast_zero, zero_add, GenContFract.infEvalInt_eq_add (a₀ := (cfTailSeq x b b' K 1 : ℤ))
    (fun i hi ↦ ha (i + 1) (by omega)), Int.cast_natCast] at hrec
  have hcongr : GenContFract.infEvalInt 0 (fun i ↦ cfTailSeq x b b' K (i + 1)) =
      cfTailEval x b' (cfA x K) (K + 1) := infEvalInt_congr_pos fun i hi ↦ by
    rcases i with _ | _ | _ | m <;> first | omega | rfl | (simp only [cfTailSeq]; congr 1; omega)
  rwa [show cfTailSeq x b b' K 1 = b from rfl, hcongr] at hrec

private lemma one_sub_cfTailEval {x : ℝ} (hx : Irrational x) {b' K : ℕ}
    (hb' : 1 ≤ b') (hK : 1 ≤ K) : 1 - cfTailEval x b' (cfA x K) (K + 1) =
      if b' = 1 then cfTailEval x (1 + cfA x K) (cfA x (K + 1)) (K + 2)
      else cfTailEval x 1 (b' - 1) K := by
  have haK := one_le_cfDigit_fract hx hK
  have haK1 := one_le_cfDigit_fract hx (by omega : 1 ≤ K + 1)
  have haK2 := one_le_cfDigit_fract hx (by omega : 1 ≤ K + 2)
  split_ifs with h1
  · subst h1
    have hw := (cfTailEval_bounds hx (cfA x (K + 1)) (cfA x (K + 2)) (K + 3)
      haK1 haK2 (by omega)).1
    rw [cfTailEval_eq_inv_add hx 1 (cfA x K) (K + 1) le_rfl haK (by omega),
      cfTailEval_eq_inv_add hx (cfA x K) (cfA x (K + 1)) (K + 2) haK haK1 (by omega),
      cfTailEval_eq_inv_add hx (1 + cfA x K) (cfA x (K + 1)) (K + 2) (by omega) haK1 (by omega),
      Nat.cast_add, Nat.cast_one]
    change 1 - (1 + ((cfA x K : ℝ) +
      cfTailEval x (cfA x (K + 1)) (cfA x (K + 2)) (K + 3))⁻¹)⁻¹ =
      (1 + (cfA x K : ℝ) + cfTailEval x (cfA x (K + 1)) (cfA x (K + 2)) (K + 3))⁻¹
    generalize cfTailEval x (cfA x (K + 1)) (cfA x (K + 2)) (K + 3) = w at hw ⊢
    have : (1 : ℝ) ≤ cfA x K := by exact_mod_cast haK
    field_simp [show (cfA x K : ℝ) + w ≠ 0 by linarith,
      show 1 + ((cfA x K : ℝ) + w)⁻¹ ≠ 0 by positivity,
      show 1 + (cfA x K : ℝ) + w ≠ 0 by linarith]; ring
  · have hw := (cfTailEval_bounds hx (cfA x K) (cfA x (K + 1)) (K + 2) haK haK1 (by omega)).1
    rw [cfTailEval_eq_inv_add hx b' (cfA x K) (K + 1) hb' haK (by omega),
      cfTailEval_eq_inv_add hx 1 (b' - 1) K le_rfl (by omega) hK,
      cfTailEval_eq_inv_add hx (b' - 1) (cfA x K) (K + 1) (by omega) haK (by omega),
      Nat.cast_sub hb', Nat.cast_one]
    change 1 - ((b' : ℝ) + cfTailEval x (cfA x K) (cfA x (K + 1)) (K + 2))⁻¹ =
      (1 + ((b' : ℝ) - 1 + cfTailEval x (cfA x K) (cfA x (K + 1)) (K + 2))⁻¹)⁻¹
    generalize cfTailEval x (cfA x K) (cfA x (K + 1)) (K + 2) = w at hw ⊢
    have : (1 : ℝ) < b' := by exact_mod_cast (by omega : 1 < b')
    have hbw : 0 < (b' : ℝ) - 1 + w := by linarith
    field_simp [show (b' : ℝ) + w ≠ 0 by linarith, hbw.ne',
      show 1 + ((b' : ℝ) - 1 + w)⁻¹ ≠ 0 by have := inv_pos.mpr hbw; linarith]; ring

private noncomputable def alphaMat (α x : ℝ) (N : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![alphaSign α x N * alphaNumPrev α x N, alphaNumSeq α x N;
     alphaSign α x N * alphaDenPrev α x N, alphaDenSeq α x N]

private noncomputable def regMat (x : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![1, ⌊x⌋; 0, 1]
  | m + 1 => regMat x m * !![0, 1; 1, (cfA x (m + 1) : ℤ)]

private def cfStepMat (b b' : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, (b' : ℤ); (b : ℤ), (b : ℤ) * (b' : ℤ) + 1]

private lemma alphaMat_succ (α x : ℝ) (N : ℕ) : alphaMat α x (N + 1) =
    alphaMat α x N * !![0, 1; alphaSign α x (N + 1), alphaDigit α x (N + 1)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_two, alphaNumSeq_succ, alphaDenSeq_succ]
  all_goals ring

private lemma regMat_succ (x : ℝ) : ∀ m : ℕ, regMat x (m + 1) =
    !![GenContFract.cfNumSeqInt ⌊x⌋ (cfA x) m, GenContFract.cfNumSeqInt ⌊x⌋ (cfA x) (m + 1);
       (GenContFract.cfDenSeq (cfA x) m : ℤ), (GenContFract.cfDenSeq (cfA x) (m + 1) : ℤ)]
  | 0 => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [regMat, Matrix.mul_apply, Fin.sum_univ_two,
      GenContFract.cfNumSeqInt_one, GenContFract.cfDenSeq_one, cfA_apply]; ring
  | m + 1 => by
    have ih := regMat_succ x m; nth_rw 1 [regMat]; rw [ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      GenContFract.cfNumSeqInt_add_two, GenContFract.cfDenSeq_add_two, cfA_apply]; all_goals ring

private lemma regMat_col_one (x : ℝ) : ∀ m : ℕ,
    regMat x m 0 1 = GenContFract.cfNumSeqInt ⌊x⌋ (cfA x) m ∧
    regMat x m 1 1 = (GenContFract.cfDenSeq (cfA x) m : ℤ)
  | 0 => by simp [regMat]
  | m + 1 => by simp [regMat_succ]

private lemma cfStepMat_eq_mul (b b' : ℕ) :
    cfStepMat b b' = !![0, 1; 1, (b : ℤ)] * !![0, 1; 1, (b' : ℤ)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cfStepMat, Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma step_neg_mul_cfStepMat_sub (b : ℕ) {b' : ℕ} (hb' : 1 ≤ b') :
    !![0, 1; (-1 : ℤ), (b : ℤ) + 1] * cfStepMat 1 (b' - 1) = cfStepMat b b' := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cfStepMat, Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_sub hb']; ring

private lemma step_neg_mul_cfStepMat_one (b c c' : ℕ) :
    !![0, 1; (-1 : ℤ), (b : ℤ) + 1] * cfStepMat (1 + c) c' = cfStepMat b 1 * cfStepMat c c' := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cfStepMat, Matrix.mul_apply, Fin.sum_univ_two]; all_goals ring

private lemma cfStepMat_add_cancel {A B : Matrix (Fin 2) (Fin 2) ℤ} {c c' k : ℕ}
    (h : A * cfStepMat (c + k) c' = B * cfStepMat c c') : A 0 1 = B 0 1 ∧ A 1 1 = B 1 1 := by
  have hsplit : cfStepMat (c + k) c' = !![1, 0; (k : ℤ), 1] * cfStepMat c c' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cfStepMat, Matrix.mul_apply, Fin.sum_univ_two]; all_goals ring
  set Sinv : Matrix (Fin 2) (Fin 2) ℤ := !![(c : ℤ) * c' + 1, -(c' : ℤ); -(c : ℤ), 1]
  have hinv : cfStepMat c c' * Sinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cfStepMat, Sinv, Matrix.mul_apply, Fin.sum_univ_two]; all_goals ring
  rw [hsplit, ← mul_assoc] at h
  have hmul : A * !![1, 0; (k : ℤ), 1] = B := by simpa [hinv, mul_assoc] using congrArg (· * Sinv) h
  have h01 := congrFun (congrFun hmul 0) 1; have h11 := congrFun (congrFun hmul 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add] at h01 h11
  exact ⟨h01, h11⟩

/-- Automaton state `(b, b', K)` tracking the continued fraction tail representation
`alphaOrbit α x N = cfTailEval x b b' K` for $\alpha \in (0, 1]$. -/
noncomputable def cfState (α x : ℝ) : ℕ → ℕ × ℕ × ℕ
  | 0 => if Int.fract x < alphaBar α then (cfA x 1, cfA x 2, 3) else (1 + cfA x 2, cfA x 3, 4)
  | N + 1 => let st := cfState α x N
    if cfTailEval x st.2.1 (cfA x st.2.2) (st.2.2 + 1) < α then (st.2.1, cfA x st.2.2, st.2.2 + 1)
    else if 1 < st.2.1 then (1, st.2.1 - 1, st.2.2)
    else (1 + cfA x st.2.2, cfA x (st.2.2 + 1), st.2.2 + 2)

theorem cfState_def (α x : ℝ) (N : ℕ) :
    cfState α x N = match N with
      | 0 => if Int.fract x < alphaBar α then (cfA x 1, cfA x 2, 3) else (1 + cfA x 2, cfA x 3, 4)
      | r + 1 => let st := cfState α x r
        if cfTailEval x st.2.1 (cfA x st.2.2) (st.2.2 + 1) < α then
          (st.2.1, cfA x st.2.2, st.2.2 + 1)
        else if 1 < st.2.1 then (1, st.2.1 - 1, st.2.2)
        else (1 + cfA x st.2.2, cfA x (st.2.2 + 1), st.2.2 + 2) := by
  cases N <;> rfl

@[simp]
theorem cfState_zero (α x : ℝ) :
    cfState α x 0 =
      if Int.fract x < alphaBar α then (cfA x 1, cfA x 2, 3)
      else (1 + cfA x 2, cfA x 3, 4) := by rfl

@[simp]
theorem cfState_succ (α x : ℝ) (N : ℕ) :
    cfState α x (N + 1) =
      let st := cfState α x N
      if cfTailEval x st.2.1 (cfA x st.2.2) (st.2.2 + 1) < α then
        (st.2.1, cfA x st.2.2, st.2.2 + 1)
      else if 1 < st.2.1 then (1, st.2.1 - 1, st.2.2)
      else (1 + cfA x st.2.2, cfA x (st.2.2 + 1), st.2.2 + 2) := by rfl

private lemma cfState_succ_lt {α x : ℝ} {N b b' K : ℕ} (hst : cfState α x N = (b, b', K))
    (hz : cfTailEval x b' (cfA x K) (K + 1) < α) : cfState α x (N + 1) = (b', cfA x K, K + 1) := by
  dsimp [cfState]; rw [hst]; exact ite_eq_left_iff.mpr fun h ↦ absurd hz h

private lemma cfState_succ_ge_gt {α x : ℝ} {N b b' K : ℕ} (hst : cfState α x N = (b, b', K))
    (hz : α ≤ cfTailEval x b' (cfA x K) (K + 1)) (hb' : 1 < b') :
    cfState α x (N + 1) = (1, b' - 1, K) := by
  dsimp [cfState]; rw [hst]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz),
    ite_eq_left_iff.mpr fun h ↦ absurd hb' h]

private lemma cfState_succ_ge_one {α x : ℝ} {N b b' K : ℕ} (hst : cfState α x N = (b, b', K))
    (hz : α ≤ cfTailEval x b' (cfA x K) (K + 1)) (hb' : b' = 1) :
    cfState α x (N + 1) = (1 + cfA x K, cfA x (K + 1), K + 2) := by
  dsimp [cfState]; rw [hst]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Threshold $\lfloor 1/\alpha \rfloor + 1$ above which partial quotients in `cfState` recover
regular continued fraction quotients of `Int.fract x`. -/
noncomputable def cfBound (α : ℝ) : ℕ := Nat.floor (1 / α) + 1

theorem cfBound_def (α : ℝ) : cfBound α = Nat.floor (1 / α) + 1 := by rfl

private lemma cfA_one_eq_one_of_alphaBar_le {α x : ℝ} (hx : Irrational x)
    (hle : alphaBar α ≤ Int.fract x) : cfA x 1 = 1 := by
  have ha : ∀ j, 1 ≤ j → 1 ≤ cfA x j := fun j hj ↦ one_le_cfDigit_fract hx hj
  have hfx := GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg x,
    Int.fract_lt_one x⟩ ha
  have hinv : Int.fract x < (cfA x 1 : ℝ)⁻¹ := by
    rw [hfx]; exact GenContFract.infEvalInt_zero_lt_inv ha
  have hlt : (cfA x 1 : ℝ) < 2 := by
    by_contra hge; push Not at hge
    have : (cfA x 1 : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hge
    linarith [one_half_le_alphaBar α]
  have : cfA x 1 < 2 := by exact_mod_cast hlt
  have := ha 1 le_rfl; omega

/-- One-step transition of `alphaDigit`, `alphaSign`, and `alphaOrbit` given
`(alphaOrbit α x N)⁻¹ = b + z` with `z ∈ (0, 1)`. -/
theorem alphaStep_of_inv {α x : ℝ} {N b : ℕ} {z : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hN : alphaOrbit α x N ≠ 0) (hinv : (alphaOrbit α x N)⁻¹ = b + z) (hz0 : 0 < z) (hz1 : z < 1) :
    (z < α → alphaDigit α x (N + 1) = b ∧ alphaSign α x (N + 1) = 1 ∧
      alphaOrbit α x (N + 1) = z) ∧
    (α ≤ z → alphaDigit α x (N + 1) = b + 1 ∧ alphaSign α x (N + 1) = -1 ∧
      alphaOrbit α x (N + 1) = 1 - z) := by
  have heq : (alphaOrbit α x N)⁻¹ - α + 1 = ((b : ℤ) : ℝ) + (z - α + 1) := by
    rw [hinv]; push_cast; ring
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hfl : ⌊(alphaOrbit α x N)⁻¹ - α + 1⌋ = (b : ℤ) := by
      rw [heq, Int.floor_intCast_add]
      have : ⌊z - α + 1⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩; omega
    have hd : alphaDigit α x (N + 1) = b := by simpa [alphaDigit_succ, hN] using hfl
    have hs : alphaSign α x (N + 1) = 1 := by
      rw [alphaSign_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hN, hd, hinv]
      exact ite_eq_left_iff.mpr fun h ↦ by push_cast at h; linarith
    refine ⟨hd, hs, ?_⟩
    rw [alphaOrbit_succ, alphaGaussMap_of_ne_zero hN, hfl, hinv,
      show (b : ℝ) + z - ((b : ℤ) : ℝ) = z by push_cast; ring, abs_of_pos hz0]
  · have hfl : ⌊(alphaOrbit α x N)⁻¹ - α + 1⌋ = (b : ℤ) + 1 := by
      rw [heq, Int.floor_intCast_add]
      have : ⌊z - α + 1⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩; omega
    have hd : alphaDigit α x (N + 1) = (b : ℤ) + 1 := by simpa [alphaDigit_succ, hN] using hfl
    have hs : alphaSign α x (N + 1) = -1 := by
      rw [alphaSign_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hN, hd, hinv]
      exact ite_eq_right_iff.mpr fun h ↦ by push_cast at h; linarith
    refine ⟨hd, hs, ?_⟩
    rw [alphaOrbit_succ, alphaGaussMap_of_ne_zero hN, hfl, hinv,
      show (b : ℝ) + z - ((b : ℤ) + 1 : ℤ) = z - 1 by push_cast; ring,
      abs_of_neg (sub_neg.mpr hz1), neg_sub]

private lemma cfState_inv_zero {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : Irrational x) :
    let st := cfState α x 0
    1 ≤ st.1 ∧ 1 ≤ st.2.1 ∧ 3 ≤ st.2.2 ∧ alphaOrbit α x 0 = cfTailEval x st.1 st.2.1 st.2.2 ∧
    alphaMat α x 0 * cfStepMat st.1 st.2.1 = regMat x (st.2.2 - 1) ∧ st.2.1 ≤ cfA x (st.2.2 - 1) ∧
    (st.2.1 < cfA x (st.2.2 - 1) → st.1 = 1 ∧ cfA x (st.2.2 - 1) ≤ cfBound α) ∧
    (st.2.1 = cfA x (st.2.2 - 1) → st.1 = cfA x (st.2.2 - 2) ∨ st.1 = cfA x (st.2.2 - 2) + 1 ∨
      (st.1 < cfA x (st.2.2 - 2) ∧ cfA x (st.2.2 - 2) ≤ cfBound α)) := by
  have ha : ∀ j, 1 ≤ j → 1 ≤ cfA x j := fun j hj ↦ one_le_cfDigit_fract hx hj
  have hfx_mem : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hfx_tail : Int.fract x = cfTailEval x (cfA x 1) (cfA x 2) 3 := by
    rw [GenContFract.eq_infEvalInt_of_one_le_cfDigit hfx_mem ha]
    exact infEvalInt_congr_pos fun i hi ↦ by
      rcases i with _ | _ | _ | m <;> first | omega | rfl | (simp only [cfTailSeq]; congr 1; omega)
  have hbar1 := alphaBar_le_one hα0.le hα1; have hbar_half := one_half_le_alphaBar α
  have hsp : x - alphaBar α + 1 = (⌊x⌋ : ℝ) + (Int.fract x - alphaBar α + 1) := by
    rw [Int.fract]; ring
  by_cases hlt : Int.fract x < alphaBar α
  · have hst : cfState α x 0 = (cfA x 1, cfA x 2, 3) := by
      dsimp [cfState]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have hfl : ⌊x - alphaBar α + 1⌋ = ⌊x⌋ := by
      rw [hsp, Int.floor_intCast_add]
      have : ⌊Int.fract x - alphaBar α + 1⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [hfx_mem.1, hbar1], by push_cast; linarith⟩; omega
    have hd0 : alphaDigit α x 0 = ⌊x⌋ := by simpa [alphaDigit_zero] using hfl
    have hs0 : alphaSign α x 0 = 1 := by
      rw [alphaSign_zero, hd0]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Int.floor_le x) h
    have horb0 : alphaOrbit α x 0 = cfTailEval x (cfA x 1) (cfA x 2) 3 := by
      rw [alphaOrbit_zero, alphaMod_def, hfl,
        abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x)), ← Int.fract, hfx_tail]
    have hmat0 : alphaMat α x 0 * cfStepMat (cfA x 1) (cfA x 2) = regMat x 2 := by
      have hm : alphaMat α x 0 = regMat x 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [alphaMat, regMat, hs0, hd0]
      rw [hm, cfStepMat_eq_mul, ← mul_assoc]; rfl
    rw [hst]; dsimp only; exact ⟨ha 1 le_rfl, ha 2 (by omega), le_rfl, horb0, hmat0, le_rfl,
      fun h ↦ absurd h (lt_irrefl _), fun _ ↦ Or.inl rfl⟩
  · push Not at hlt
    have hst : cfState α x 0 = (1 + cfA x 2, cfA x 3, 4) := by
      dsimp [cfState]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt)
    have ha1_eq := cfA_one_eq_one_of_alphaBar_le hx hlt
    have hfl : ⌊x - alphaBar α + 1⌋ = ⌊x⌋ + 1 := by
      rw [hsp, Int.floor_intCast_add]
      have : ⌊Int.fract x - alphaBar α + 1⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [hfx_mem.2]⟩; omega
    have hd0 : alphaDigit α x 0 = ⌊x⌋ + 1 := by simpa [alphaDigit_zero] using hfl
    have hs0 : alphaSign α x 0 = -1 := by
      rw [alphaSign_zero, hd0]; exact ite_eq_right_iff.mpr fun h ↦ by
        have := Int.lt_floor_add_one x; push_cast at h; linarith
    have horb0 : alphaOrbit α x 0 = cfTailEval x (1 + cfA x 2) (cfA x 3) 4 := by
      rw [alphaOrbit_zero, alphaMod_def, hfl]
      have hneg : x - ((⌊x⌋ + 1 : ℤ) : ℝ) < 0 := by
        have := Int.lt_floor_add_one x; push_cast; linarith
      rw [abs_of_neg hneg, show -(x - ((⌊x⌋ + 1 : ℤ) : ℝ)) = 1 - Int.fract x by
        rw [Int.fract]; push_cast; ring, hfx_tail, ha1_eq]
      simpa using one_sub_cfTailEval hx (b' := 1) (K := 2) le_rfl (by omega)
    have hmat0 : alphaMat α x 0 * cfStepMat (1 + cfA x 2) (cfA x 3) = regMat x 3 := by
      change alphaMat α x 0 * cfStepMat (1 + cfA x 2) (cfA x 3) = regMat x 0 *
        !![0, 1; 1, (cfA x 1 : ℤ)] * !![0, 1; 1, (cfA x 2 : ℤ)] * !![0, 1; 1, (cfA x 3 : ℤ)]
      rw [ha1_eq, mul_assoc (regMat x 0 * _), ← cfStepMat_eq_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [alphaMat, regMat, cfStepMat, hs0, hd0, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals ring
    rw [hst]; dsimp only; exact ⟨by omega, ha 3 (by omega), by omega, horb0, hmat0, le_rfl,
      fun h ↦ absurd h (lt_irrefl _), fun _ ↦ Or.inr (Or.inl (by ring))⟩

private lemma cfState_inv_aux {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : Irrational x) :
    ∀ N : ℕ, let st := cfState α x N
      1 ≤ st.1 ∧ 1 ≤ st.2.1 ∧ 3 ≤ st.2.2 ∧ alphaOrbit α x N = cfTailEval x st.1 st.2.1 st.2.2 ∧
      alphaMat α x N * cfStepMat st.1 st.2.1 = regMat x (st.2.2 - 1) ∧ st.2.1 ≤ cfA x (st.2.2 - 1) ∧
      (st.2.1 < cfA x (st.2.2 - 1) → st.1 = 1 ∧ cfA x (st.2.2 - 1) ≤ cfBound α) ∧
      (st.2.1 = cfA x (st.2.2 - 1) → st.1 = cfA x (st.2.2 - 2) ∨ st.1 = cfA x (st.2.2 - 2) + 1 ∨
        (st.1 < cfA x (st.2.2 - 2) ∧ cfA x (st.2.2 - 2) ≤ cfBound α))
  | 0 => cfState_inv_zero hα0 hα1 hx
  | N + 1 => by
    have ha : ∀ j, 1 ≤ j → 1 ≤ cfA x j := fun j hj ↦ one_le_cfDigit_fract hx hj
    have ih := cfState_inv_aux hα0 hα1 hx N
    obtain ⟨b, b', K, hstN⟩ : ∃ b b' K, cfState α x N = (b, b', K) := ⟨_, _, _, rfl⟩
    rw [hstN] at ih; rcases ih with ⟨hb, hb', hK, horbN, hmatN, hb'_le, hb'_lt_imp, _⟩
    dsimp only at hb hb' hK horbN hmatN hb'_le hb'_lt_imp
    set z : ℝ := cfTailEval x b' (cfA x K) (K + 1)
    obtain ⟨hz_pos, hz_lt1, _, hz_lt_inv⟩ :=
      cfTailEval_bounds hx b' (cfA x K) (K + 1) hb' (ha K (by omega)) (by omega)
    have hinvN : (alphaOrbit α x N)⁻¹ = (b : ℝ) + z := by
      rw [horbN, cfTailEval_eq_inv_add hx b b' K hb hb' (by omega), inv_inv]
    have hstep := alphaStep_of_inv hα0 hα1 (irrational_alphaOrbit hx N).ne_zero hinvN hz_pos hz_lt1
    by_cases hz_lt : z < α
    · obtain ⟨hd, hs, horb⟩ := hstep.1 hz_lt
      have hmat : alphaMat α x (N + 1) * cfStepMat b' (cfA x K) = regMat x K := by
        rw [alphaMat_succ, hs, hd, mul_assoc, cfStepMat_eq_mul b' (cfA x K),
          ← mul_assoc !![0, 1; 1, (b : ℤ)], ← cfStepMat_eq_mul b b', ← mul_assoc, hmatN,
          show K = (K - 1) + 1 by omega]; rfl
      rw [cfState_succ_lt hstN hz_lt]; dsimp only
      refine ⟨hb', ha K (by omega), by omega, horb,
        by simpa [show K + 1 - 1 = K by omega] using hmat, le_rfl,
        fun h ↦ absurd h (lt_irrefl _), fun _ ↦ ?_⟩
      rw [show K + 1 - 2 = K - 1 by omega]
      exact (eq_or_lt_of_le hb'_le).elim Or.inl fun hLt ↦ Or.inr (Or.inr ⟨hLt, (hb'_lt_imp hLt).2⟩)
    · push Not at hz_lt; obtain ⟨hd, hs, horb⟩ := hstep.2 hz_lt
      have hb'_bound : b' ≤ cfBound α := by
        have h1 : (b' : ℝ) < 1 / α := by
          rw [lt_div_iff₀ hα0, mul_comm, ← lt_div_iff₀ (by exact_mod_cast hb' : (0 : ℝ) < b'),
            one_div]
          exact hz_lt.trans_lt hz_lt_inv
        have h2 : 1 / α < (cfBound α : ℝ) := by
          rw [cfBound, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (1 / α)
        exact_mod_cast (h1.trans h2).le
      have h1sub := one_sub_cfTailEval hx hb' (by omega : 1 ≤ K)
      by_cases hb'1 : 1 < b'
      · have hmat : alphaMat α x (N + 1) * cfStepMat 1 (b' - 1) = regMat x (K - 1) := by
          rw [alphaMat_succ, hs, hd, mul_assoc, step_neg_mul_cfStepMat_sub b hb', hmatN]
        have horb_tail : alphaOrbit α x (N + 1) = cfTailEval x 1 (b' - 1) K := by
          rw [horb, show (z : ℝ) = cfTailEval x b' (cfA x K) (K + 1) from rfl, h1sub]
          exact ite_eq_right_iff.mpr fun h ↦ by omega
        have hlt_new : b' - 1 < cfA x (K - 1) := by omega
        rw [cfState_succ_ge_gt hstN hz_lt hb'1]; dsimp only
        exact ⟨le_rfl, by omega, hK, horb_tail, hmat, hlt_new.le,
          fun _ ↦ ⟨rfl, (eq_or_lt_of_le hb'_le).elim (· ▸ hb'_bound) fun hLt ↦ (hb'_lt_imp hLt).2⟩,
          fun hEq ↦ absurd hEq hlt_new.ne⟩
      · have hb'eq : b' = 1 := by omega
        have hmat : alphaMat α x (N + 1) * cfStepMat (1 + cfA x K) (cfA x (K + 1)) =
            regMat x (K + 1) := by
          rw [alphaMat_succ, hs, hd, mul_assoc, step_neg_mul_cfStepMat_one, ← mul_assoc,
            show cfStepMat b 1 = cfStepMat b b' by rw [hb'eq], hmatN, cfStepMat_eq_mul, ← mul_assoc]
          have hregK : regMat x (K - 1) * !![0, 1; 1, (cfA x K : ℤ)] = regMat x K := by
            rw [show K = (K - 1) + 1 by omega]; rfl
          rw [hregK]; rfl
        have horb_tail : alphaOrbit α x (N + 1) =
            cfTailEval x (1 + cfA x K) (cfA x (K + 1)) (K + 2) := by
          rw [horb, show (z : ℝ) = cfTailEval x b' (cfA x K) (K + 1) from rfl, h1sub]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hb'eq h
        rw [cfState_succ_ge_one hstN hz_lt hb'eq]; dsimp only
        refine ⟨by omega, ha (K + 1) (by omega), by omega, horb_tail,
          by simpa [show K + 2 - 1 = K + 1 by omega] using hmat, le_rfl,
          fun h ↦ absurd h (lt_irrefl _), fun _ ↦ ?_⟩
        rw [show K + 2 - 2 = K by omega]; exact Or.inr (Or.inl (by ring))

/-- Invariant for `cfState α x N`: positive leading tail digits, `3 ≤ st.2.2`, exact tail
representation `alphaOrbit α x N = cfTailEval x st.1 st.2.1 st.2.2`, and partial-quotient bounds
against `cfA` and `cfBound α`. -/
theorem cfState_inv {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : Irrational x) (N : ℕ) :
    let st := cfState α x N
    1 ≤ st.1 ∧ 1 ≤ st.2.1 ∧ 3 ≤ st.2.2 ∧ alphaOrbit α x N = cfTailEval x st.1 st.2.1 st.2.2 ∧
    st.2.1 ≤ cfA x (st.2.2 - 1) ∧
    (st.2.1 < cfA x (st.2.2 - 1) → st.1 = 1 ∧ cfA x (st.2.2 - 1) ≤ cfBound α) ∧
    (st.2.1 = cfA x (st.2.2 - 1) → st.1 = cfA x (st.2.2 - 2) ∨ st.1 = cfA x (st.2.2 - 2) + 1 ∨
      (st.1 < cfA x (st.2.2 - 2) ∧ cfA x (st.2.2 - 2) ≤ cfBound α)) := by
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8⟩ := cfState_inv_aux hα0 hα1 hx N
  exact ⟨h1, h2, h3, h4, h6, h7, h8⟩

/-- Tail representation for $\alpha$-continued fraction iterates across all
$\alpha \in (0, 1]$ and $x \in \mathbb{R} \setminus \mathbb{Q}$. -/
theorem exists_alphaOrbit_eq_cf_tail {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (N : ℕ) :
    ∃ (b b' K : ℕ), 1 ≤ b ∧ 1 ≤ b' ∧ 1 ≤ K ∧ alphaOrbit α x N = GenContFract.infEvalInt 0 fun j ↦
      if j = 0 then 0 else if j = 1 then b else if j = 2 then b'
      else GenContFract.cfDigit (Int.fract x) (K + (j - 3)) := by
  have hinv := cfState_inv hα0 hα1 hx N
  refine ⟨(cfState α x N).1, (cfState α x N).2.1, (cfState α x N).2.2, hinv.1, hinv.2.1,
    by omega, ?_⟩; rw [hinv.2.2.2.1, cfTailEval, cfTailSeq_def, cfA_def]

/-- When `(cfState α x N).1 > cfBound α`, the $\alpha$-convergent `(alphaNumSeq, alphaDenSeq)` at
time `N` matches the regular convergent `(cfNumSeqInt, cfDenSeq)` at index `(cfState α x N).2.2 - 3`
and the leading digit equals `a_{m+1}` or `a_{m+1} + 1`. -/
theorem cfState_convergents_of_large {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) {N : ℕ} (hbig : cfBound α < (cfState α x N).1) :
    (cfState α x N).2.1 = cfA x ((cfState α x N).2.2 - 3 + 2) ∧
    ((cfState α x N).1 = cfA x ((cfState α x N).2.2 - 3 + 1) ∨
      (cfState α x N).1 = cfA x ((cfState α x N).2.2 - 3 + 1) + 1) ∧
    alphaNumSeq α x N = GenContFract.cfNumSeqInt ⌊x⌋ (cfA x) ((cfState α x N).2.2 - 3) ∧
    alphaDenSeq α x N = (GenContFract.cfDenSeq (cfA x) ((cfState α x N).2.2 - 3) : ℤ) := by
  have hinv := cfState_inv_aux hα0 hα1 hx N
  obtain ⟨b, b', K, hst⟩ : ∃ b b' K, cfState α x N = (b, b', K) := ⟨_, _, _, rfl⟩
  rw [hst] at hinv hbig ⊢; dsimp only at hinv hbig ⊢
  rcases hinv with ⟨_, _, hK, _, hmat, hb'_le, hb'_lt_imp, hb'_eq_imp⟩; set m := K - 3
  have hb'_eq : b' = cfA x (m + 2) := (eq_or_lt_of_le hb'_le).elim
    (fun hEq ↦ by rwa [show K - 1 = m + 2 by omega] at hEq)
    fun hLt ↦ absurd (hb'_lt_imp hLt).1 (by omega)
  have hb_cases : b = cfA x (m + 1) ∨ b = cfA x (m + 1) + 1 := by
    have hdisj := hb'_eq_imp (by rw [show K - 1 = m + 2 by omega]; exact hb'_eq)
    rw [show K - 2 = m + 1 by omega] at hdisj
    rcases hdisj with h0 | h1 | ⟨_, _⟩; exacts [Or.inl h0, Or.inr h1, absurd hbig (by omega)]
  have hmat_m : alphaMat α x N * cfStepMat b (cfA x (m + 2)) =
      regMat x m * cfStepMat (cfA x (m + 1)) (cfA x (m + 2)) := by
    rw [← hb'_eq, hmat, show K - 1 = m + 2 by omega, cfStepMat_eq_mul, regMat, regMat, mul_assoc,
      show m + 1 + 1 = m + 2 by ring, hb'_eq]
  have hcol := hb_cases.elim
    (fun h0 ↦ cfStepMat_add_cancel (k := 0) (by simpa [h0] using hmat_m))
    (fun h1 ↦ cfStepMat_add_cancel (k := 1) (by simpa [h1] using hmat_m))
  exact ⟨hb'_eq, hb_cases, hcol.1.trans (regMat_col_one x m).1, hcol.2.trans (regMat_col_one x m).2⟩

private lemma cfState_progress {α x : ℝ} :
    ∀ b' N : ℕ, 1 ≤ b' → (cfState α x N).2.1 = b' →
      ∃ N' : ℕ, N ≤ N' ∧ (cfState α x N).2.2 < (cfState α x N').2.2 := by
  intro b'; induction b' using Nat.strongRecOn with
  | ind b' ih =>
    intro N hb'_pos hb'
    obtain ⟨b, b₁, K, hstN⟩ : ∃ b b₁ K, cfState α x N = (b, b₁, K) := ⟨_, _, _, rfl⟩
    rw [hstN] at hb' ⊢; dsimp only at hb' ⊢; subst hb'
    by_cases hz : cfTailEval x b₁ (cfA x K) (K + 1) < α
    · exact ⟨N + 1, Nat.le_succ N, by rw [cfState_succ_lt hstN hz]; dsimp only; omega⟩
    · push Not at hz
      by_cases hb1 : 1 < b₁
      · have hstep := cfState_succ_ge_gt hstN hz hb1
        obtain ⟨N', hNN', hlt⟩ := ih (b₁ - 1) (by omega) (N + 1) (by omega) (by rw [hstep])
        exact ⟨N', (Nat.le_succ N).trans hNN', by rwa [hstep] at hlt⟩
      · exact ⟨N + 1, Nat.le_succ N, by
          rw [cfState_succ_ge_one hstN hz (by omega)]; dsimp only; omega⟩

private lemma exists_cfState_K_ge {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : Irrational x)
    (T : ℕ) : ∃ N : ℕ, T ≤ (cfState α x N).2.2 := by
  induction T with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ T ih => obtain ⟨N, _⟩ := ih; obtain ⟨N', _, hlt⟩ :=
      cfState_progress _ N (cfState_inv hα0 hα1 hx N).2.1 rfl; exact ⟨N', by omega⟩

/-- Every sufficiently large regular partial quotient `cfBound α + 3 ≤ cfA x (m + 1)` is visited
by `cfState α x k` at tail index `m + 3`. -/
theorem cfState_hits_large {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) {m : ℕ} (hm : cfBound α + 3 ≤ cfA x (m + 1)) :
    ∃ k : ℕ, (cfState α x k).2.2 = m + 3 ∧
      ((cfState α x k).1 = cfA x (m + 1) ∨ (cfState α x k).1 = cfA x (m + 1) + 1) := by
  classical
  have hcf2 : 2 ≤ cfBound α := by
    have := Nat.le_floor (a := 1 / α) (n := 1) (by simpa using (one_le_div hα0).mpr hα1)
    dsimp [cfBound]; omega
  set k := Nat.find (exists_cfState_K_ge hα0 hα1 hx (m + 3))
  have hk_ge : m + 3 ≤ (cfState α x k).2.2 := Nat.find_spec (exists_cfState_K_ge hα0 hα1 hx (m + 3))
  cases hk_zero : k with
  | zero =>
    by_cases hlt : Int.fract x < alphaBar α
    · have hst0 : cfState α x 0 = (cfA x 1, cfA x 2, 3) := by
        dsimp [cfState]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      rw [hk_zero, hst0] at hk_ge; dsimp only at hk_ge; have hm0 : m = 0 := by omega
      exact ⟨0, by rw [hst0, hm0], Or.inl (by rw [hst0, hm0])⟩
    · push Not at hlt; have ha1 := cfA_one_eq_one_of_alphaBar_le hx hlt
      have hst0 : cfState α x 0 = (1 + cfA x 2, cfA x 3, 4) := by
        dsimp [cfState]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt)
      rw [hk_zero, hst0] at hk_ge; dsimp only at hk_ge
      have hm1 : m = 1 := by
        by_contra
        have hm0 : m = 0 := by omega
        rw [hm0, zero_add, ha1] at hm; omega
      exact ⟨0, by rw [hst0, hm1], Or.inr (by rw [hst0, hm1]; dsimp only; ring)⟩
  | succ r =>
    have hr_lt : (cfState α x r).2.2 < m + 3 := not_le.mp (Nat.find_min
      (exists_cfState_K_ge hα0 hα1 hx (m + 3)) ((Nat.lt_succ_self r).trans_eq hk_zero.symm))
    have hinv_r := cfState_inv_aux hα0 hα1 hx r
    obtain ⟨b, b', K, hst_r⟩ : ∃ b b' K, cfState α x r = (b, b', K) := ⟨_, _, _, rfl⟩
    rw [hst_r] at hinv_r hr_lt; dsimp only at hinv_r hr_lt
    rcases hinv_r with ⟨_, hb'_pos, _, _, _, hb'_le, hb'_lt_imp, _⟩
    have hb'_eq : K - 1 = m + 1 → b' = cfA x (m + 1) := fun hK ↦
      (eq_or_lt_of_le hb'_le).elim (fun hEq ↦ by rwa [hK] at hEq) fun hL ↦ by
        have := (hb'_lt_imp hL).2; rw [hK] at this; omega
    by_cases hz : cfTailEval x b' (cfA x K) (K + 1) < α
    · have hst_s := cfState_succ_lt hst_r hz
      have hKr : K = m + 2 := by
        have h' := hk_ge; rw [hk_zero, hst_s] at h'; dsimp only at h'; omega
      exact ⟨k, by rw [hk_zero, hst_s]; dsimp only; omega,
        Or.inl (by rw [hk_zero, hst_s]; exact hb'_eq (by omega))⟩
    · push Not at hz
      by_cases hb1 : 1 < b'
      · exfalso; have hst_s := cfState_succ_ge_gt hst_r hz hb1
        rw [hk_zero, hst_s] at hk_ge; dsimp only at hk_ge; omega
      · have hst_s := cfState_succ_ge_one hst_r hz (by omega)
        have hKr_ne : K ≠ m + 2 := fun hEq ↦ by have := hb'_eq (by omega); omega
        have hKr : K = m + 1 := by
          have h' := hk_ge; rw [hk_zero, hst_s] at h'; dsimp only at h'; omega
        exact ⟨k, by rw [hk_zero, hst_s]; dsimp only; omega,
          Or.inr (by rw [hk_zero, hst_s, hKr]; dsimp only; ring)⟩

end AlphaTailRepresentation

end Papers.arxiv_2401_17679
