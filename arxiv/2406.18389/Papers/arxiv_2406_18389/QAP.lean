module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Wu, Erwu Liu, Xinglin Gong, Rui Wang,
   "Blockchain Based Zero-Knowledge Proof of Location in IoT", arXiv:2406.18389,
   https://arxiv.org/abs/2406.18389, DOI: https://doi.org/10.1109/ICC40277.2020.9149366.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.PolynomialAgreement
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Quadratic Arithmetic Programs (QAP) for zk-PoL

Formalizes the Quadratic Arithmetic Program (QAP) formulation from Sections II.B and III.B of
Wei Wu, Erwu Liu, Xinglin Gong, and Rui Wang, *Blockchain Based Zero-Knowledge Proof of Location
in IoT* (`arXiv:2406.18389`, `main.tex`, Eqs. (2)–(6), (15), (19)).

## Main definitions

* `Papers.arxiv_2406_18389.QAP`: a Quadratic Arithmetic Program over a commutative ring `F`
  with `n + 1` variable polynomials (`0` for the constant pseudo-variable `1`, `1..m` for public
  inputs, `m+1..n` for private witness variables) and `d` gate evaluation points.
* `Papers.arxiv_2406_18389.QAP.targetPoly`: target polynomial
  `t(x) = ∏ k : Fin d, (x - gatePoints k)` (`main.tex:129`).
* `Papers.arxiv_2406_18389.QAP.leftAssignment`, `rightAssignment`, `outAssignment` and their
  verifier/prover splits `leftVerifier`, `leftProver`, etc. (`main.tex:132, 319–363`).
* `Papers.arxiv_2406_18389.QAP.Satisfies`: divisibility criterion
  `v 0 = 1 ∧ t(x) ∣ L(x) R(x) - O(x)` (`main.tex:126`).
* `Papers.arxiv_2406_18389.QAP.SatisfiesGates`: pointwise gate-correctness criterion
  `v 0 = 1 ∧ ∀ k, L(c_k) R(c_k) = O(c_k)` (`main.tex:119, 123`).

## Main results

* `Papers.arxiv_2406_18389.qap_satisfies_iff_satisfiesGates`: over a field with distinct gate
  points, QAP polynomial divisibility is equivalent to pointwise gate satisfaction.
* `Papers.arxiv_2406_18389.standardGatePoints_injective_of_charZero` and
  `standardGatePoints_injective_of_lt_char`: distinctness of the standard gate points `1, ..., d`.
* `Papers.arxiv_2406_18389.QAP.targetPoly_mul_quotientPoly`, `QAP.quotientPoly_unique`, and
  `QAP.natDegree_quotientPoly_le`: existence, uniqueness, and degree bound for the quotient
  polynomial `h(x) = (L(x) R(x) - O(x)) / t(x)` (`main.tex:315`).
* `Papers.arxiv_2406_18389.qap_eval_soundness_bound`: univariate Schwartz–Zippel soundness bound
  for random point evaluation (`main.tex:149`), proved via
  `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq`.
* `Papers.arxiv_2406_18389.eq4_product_breaks_linearity`: concrete counterexample demonstrating
  that the literal `\prod` typo in Eq. (4) (`main.tex:134`) violates the linear consistency
  identity of Eq. (5) (`main.tex:141`).
* `Papers.arxiv_2406_18389.sampleQAP_satisfies`: concrete non-degenerate QAP witness over
  `ZMod 7` with `m = 1`, `n = 3`, `d = 2`.
-/

public section

namespace Papers.arxiv_2406_18389

open Polynomial
open scoped ENNReal

/-- A Quadratic Arithmetic Program over a commutative ring `F` (`main.tex:122–137, 281–285`).
Index `0` represents the constant pseudo-variable `1`, indices `1, ..., m` represent public
inputs, and indices `m + 1, ..., n` represent private witness variables. -/
@[ext]
structure QAP (F : Type*) [CommRing F] (m n d : ℕ) where
  /-- Left-operand variable polynomials `l_i(x)` for `i ∈ {0, ..., n}`. -/
  leftPoly : Fin (n + 1) → F[X]
  /-- Right-operand variable polynomials `r_i(x)` for `i ∈ {0, ..., n}`. -/
  rightPoly : Fin (n + 1) → F[X]
  /-- Output variable polynomials `o_i(x)` for `i ∈ {0, ..., n}`. -/
  outPoly : Fin (n + 1) → F[X]
  /-- Gate evaluation points `c_1, ..., c_d ∈ F` (taken as `1, ..., d` in `main.tex:123`). -/
  gatePoints : Fin d → F

/-- Standard gate evaluation points `k ↦ (k + 1 : F)` for `k ∈ {0, ..., d - 1}`, corresponding
to `x = 1, ..., d` in `main.tex:123, 129`. -/
@[expose]
def standardGatePoints (F : Type*) [Semiring F] (d : ℕ) : Fin d → F :=
  fun k ↦ ((k.1 + 1 : ℕ) : F)

/-- Evaluation formula for `standardGatePoints`. -/
theorem standardGatePoints_apply (F : Type*) [Semiring F] (d : ℕ) (k : Fin d) :
    standardGatePoints F d k = ((k.1 + 1 : ℕ) : F) :=
  rfl

/-- In characteristic zero, the standard gate points `1, ..., d` are pairwise distinct. -/
theorem standardGatePoints_injective_of_charZero (F : Type*) [Semiring F] [CharZero F] (d : ℕ) :
    Function.Injective (standardGatePoints F d) := by
  intro i j hij
  have hnat : i.1 + 1 = j.1 + 1 := Nat.cast_injective hij
  exact Fin.ext (Nat.succ.inj hnat)

private theorem eq_of_natCast_eq_of_lt_char {F : Type*} [CommRing F] {p : ℕ} [CharP F p]
    {a b : ℕ} (ha : a < p) (hb : b < p) (hab : (a : F) = (b : F)) : a = b := by
  rcases le_total a b with hle | hle
  · have hsub : ((b - a : ℕ) : F) = 0 := by
      rw [Nat.cast_sub hle, hab, sub_self]
    have hdvd : p ∣ b - a := (CharP.cast_eq_zero_iff F p (b - a)).mp hsub
    have hlt : b - a < p := lt_of_le_of_lt (Nat.sub_le b a) hb
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hsub : ((a - b : ℕ) : F) = 0 := by
      rw [Nat.cast_sub hle, hab, sub_self]
    have hdvd : p ∣ a - b := (CharP.cast_eq_zero_iff F p (a - b)).mp hsub
    have hlt : a - b < p := lt_of_le_of_lt (Nat.sub_le a b) ha
    have hzero : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

/-- In characteristic `p > d`, the standard gate points `1, ..., d` are pairwise distinct. -/
theorem standardGatePoints_injective_of_lt_char (F : Type*) [CommRing F] {p : ℕ} [CharP F p]
    {d : ℕ} (hd : d < p) : Function.Injective (standardGatePoints F d) := by
  intro i j hij
  have hi : i.1 + 1 < p := Nat.lt_of_le_of_lt i.2 hd
  have hj : j.1 + 1 < p := Nat.lt_of_le_of_lt j.2 hd
  have hnat := eq_of_natCast_eq_of_lt_char hi hj hij
  exact Fin.ext (Nat.succ.inj hnat)

namespace QAP

section CommRing

variable {F : Type*} [CommRing F] {m n d : ℕ}

/-- Target polynomial `t(x) = ∏_{k=1}^d (x - c_k)` (`main.tex:129`). -/
noncomputable def targetPoly (Q : QAP F m n d) : F[X] :=
  ∏ k : Fin d, (X - C (Q.gatePoints k))

/-- `targetPoly` is monic. -/
theorem targetPoly_monic (Q : QAP F m n d) : Q.targetPoly.Monic :=
  monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (Q.gatePoints k)

/-- `targetPoly` is nonzero over any nontrivial commutative ring. -/
theorem targetPoly_ne_zero [Nontrivial F] (Q : QAP F m n d) : Q.targetPoly ≠ 0 :=
  Q.targetPoly_monic.ne_zero

/-- The degree of `targetPoly` equals the number of gates `d` over any nontrivial ring. -/
theorem targetPoly_natDegree [Nontrivial F] (Q : QAP F m n d) :
    Q.targetPoly.natDegree = d := by
  classical
  unfold targetPoly
  rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (Q.gatePoints k)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

/-- Evaluation of `targetPoly` at any point `s ∈ F`. -/
theorem eval_targetPoly (Q : QAP F m n d) (s : F) :
    Q.targetPoly.eval s = ∏ k : Fin d, (s - Q.gatePoints k) := by
  simp only [targetPoly, eval_prod, eval_sub, eval_X, eval_C]

/-- `targetPoly` vanishes at every gate point `Q.gatePoints k`. -/
theorem eval_targetPoly_gatePoints (Q : QAP F m n d) (k : Fin d) :
    Q.targetPoly.eval (Q.gatePoints k) = 0 := by
  rw [eval_targetPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)

/-- Full left-operand polynomial `L(x) = ∑_{i=0}^n v_i l_i(x)` (`main.tex:132`, sum reading
consistent with `main.tex:131, 320`). -/
noncomputable def leftAssignment (Q : QAP F m n d) (v : Fin (n + 1) → F) : F[X] :=
  ∑ i : Fin (n + 1), C (v i) * Q.leftPoly i

/-- Full right-operand polynomial `R(x) = ∑_{i=0}^n v_i r_i(x)`. -/
noncomputable def rightAssignment (Q : QAP F m n d) (v : Fin (n + 1) → F) : F[X] :=
  ∑ i : Fin (n + 1), C (v i) * Q.rightPoly i

/-- Full output polynomial `O(x) = ∑_{i=0}^n v_i o_i(x)`. -/
noncomputable def outAssignment (Q : QAP F m n d) (v : Fin (n + 1) → F) : F[X] :=
  ∑ i : Fin (n + 1), C (v i) * Q.outPoly i

/-- Verifier (public) left polynomial `L_v(x) = ∑_{i=0}^m v_i l_i(x)` (`main.tex:363`). -/
noncomputable def leftVerifier (Q : QAP F m n d) (hm : m ≤ n) (pub : Fin (m + 1) → F) : F[X] :=
  ∑ i : Fin (m + 1), C (pub i) * Q.leftPoly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩

/-- Verifier (public) right polynomial `R_v(x) = ∑_{i=0}^m v_i r_i(x)` (`main.tex:363`). -/
noncomputable def rightVerifier (Q : QAP F m n d) (hm : m ≤ n) (pub : Fin (m + 1) → F) : F[X] :=
  ∑ i : Fin (m + 1), C (pub i) * Q.rightPoly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩

/-- Verifier (public) output polynomial `O_v(x) = ∑_{i=0}^m v_i o_i(x)` (`main.tex:363`). -/
noncomputable def outVerifier (Q : QAP F m n d) (hm : m ≤ n) (pub : Fin (m + 1) → F) : F[X] :=
  ∑ i : Fin (m + 1), C (pub i) * Q.outPoly ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩

/-- Prover (private) left polynomial `L_p(x) = ∑_{j=m+1}^n v_j l_j(x)` (`main.tex:320`). -/
noncomputable def leftProver (Q : QAP F m n d) (hm : m ≤ n) (wit : Fin (n - m) → F) : F[X] :=
  ∑ j : Fin (n - m), C (wit j) * Q.leftPoly ⟨m + 1 + j.1, by omega⟩

/-- Prover (private) right polynomial `R_p(x) = ∑_{j=m+1}^n v_j r_j(x)` (`main.tex:326`). -/
noncomputable def rightProver (Q : QAP F m n d) (hm : m ≤ n) (wit : Fin (n - m) → F) : F[X] :=
  ∑ j : Fin (n - m), C (wit j) * Q.rightPoly ⟨m + 1 + j.1, by omega⟩

/-- Prover (private) output polynomial `O_p(x) = ∑_{j=m+1}^n v_j o_j(x)` (`main.tex:326`). -/
noncomputable def outProver (Q : QAP F m n d) (hm : m ≤ n) (wit : Fin (n - m) → F) : F[X] :=
  ∑ j : Fin (n - m), C (wit j) * Q.outPoly ⟨m + 1 + j.1, by omega⟩

/-- Public prefix `(v_0, ..., v_m)` of a full variable assignment `v`. -/
@[expose]
def publicSlice {m n : ℕ} (hm : m ≤ n) (v : Fin (n + 1) → F) : Fin (m + 1) → F :=
  fun i ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩

/-- Private witness suffix `(v_{m+1}, ..., v_n)` of a full variable assignment `v`
(`main.tex:308`). -/
@[expose]
def witnessSlice {m n : ℕ} (hm : m ≤ n) (v : Fin (n + 1) → F) : Fin (n - m) → F :=
  fun j ↦ v ⟨m + 1 + j.1, by omega⟩

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {m n : ℕ} (hm : m ≤ n)
    (f : Fin (n + 1) → M) :
    ∑ i : Fin (n + 1), f i =
      (∑ i : Fin (m + 1), f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hm)⟩) +
      (∑ j : Fin (n - m), f ⟨m + 1 + j.1, by omega⟩) := by
  have hlen : n + 1 = (m + 1) + (n - m) := by omega
  let e : Fin ((m + 1) + (n - m)) ≃ Fin (n + 1) := finCongr hlen.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  congr 1

/-- Splitting `L(x) = L_v(x) + L_p(x)` (`main.tex:360`). -/
theorem leftAssignment_eq_add (Q : QAP F m n d) (hm : m ≤ n) (v : Fin (n + 1) → F) :
    Q.leftAssignment v = Q.leftVerifier hm (publicSlice hm v) +
      Q.leftProver hm (witnessSlice hm v) :=
  sum_fin_split hm (fun i ↦ C (v i) * Q.leftPoly i)

/-- Splitting `R(x) = R_v(x) + R_p(x)` (`main.tex:360`). -/
theorem rightAssignment_eq_add (Q : QAP F m n d) (hm : m ≤ n) (v : Fin (n + 1) → F) :
    Q.rightAssignment v = Q.rightVerifier hm (publicSlice hm v) +
      Q.rightProver hm (witnessSlice hm v) :=
  sum_fin_split hm (fun i ↦ C (v i) * Q.rightPoly i)

/-- Splitting `O(x) = O_v(x) + O_p(x)` (`main.tex:360`). -/
theorem outAssignment_eq_add (Q : QAP F m n d) (hm : m ≤ n) (v : Fin (n + 1) → F) :
    Q.outAssignment v = Q.outVerifier hm (publicSlice hm v) +
      Q.outProver hm (witnessSlice hm v) :=
  sum_fin_split hm (fun i ↦ C (v i) * Q.outPoly i)

private theorem eval_sum_C_mul {ι : Type*} [Fintype ι] (c : ι → F) (p : ι → F[X]) (s : F) :
    (∑ i : ι, C (c i) * p i).eval s = ∑ i : ι, c i * (p i).eval s := by
  change (evalRingHom s) (∑ i : ι, C (c i) * p i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, coe_evalRingHom, eval_C]

/-- Evaluation of `leftAssignment` at `s ∈ F`. -/
theorem eval_leftAssignment (Q : QAP F m n d) (v : Fin (n + 1) → F) (s : F) :
    (Q.leftAssignment v).eval s = ∑ i : Fin (n + 1), v i * (Q.leftPoly i).eval s :=
  eval_sum_C_mul v Q.leftPoly s

/-- Evaluation of `rightAssignment` at `s ∈ F`. -/
theorem eval_rightAssignment (Q : QAP F m n d) (v : Fin (n + 1) → F) (s : F) :
    (Q.rightAssignment v).eval s = ∑ i : Fin (n + 1), v i * (Q.rightPoly i).eval s :=
  eval_sum_C_mul v Q.rightPoly s

/-- Evaluation of `outAssignment` at `s ∈ F`. -/
theorem eval_outAssignment (Q : QAP F m n d) (v : Fin (n + 1) → F) (s : F) :
    (Q.outAssignment v).eval s = ∑ i : Fin (n + 1), v i * (Q.outPoly i).eval s :=
  eval_sum_C_mul v Q.outPoly s

/-- Evaluation of `leftVerifier` at `s ∈ F`. -/
theorem eval_leftVerifier (Q : QAP F m n d) (hm : m ≤ n) (pub : Fin (m + 1) → F) (s : F) :
    (Q.leftVerifier hm pub).eval s =
      ∑ i : Fin (m + 1), pub i * (Q.leftPoly ⟨i.1, Nat.lt_of_lt_of_le i.2
        (Nat.succ_le_succ hm)⟩).eval s :=
  eval_sum_C_mul pub _ s

/-- Evaluation of `rightVerifier` at `s ∈ F`. -/
theorem eval_rightVerifier (Q : QAP F m n d) (hm : m ≤ n) (pub : Fin (m + 1) → F) (s : F) :
    (Q.rightVerifier hm pub).eval s =
      ∑ i : Fin (m + 1), pub i * (Q.rightPoly ⟨i.1, Nat.lt_of_lt_of_le i.2
        (Nat.succ_le_succ hm)⟩).eval s :=
  eval_sum_C_mul pub _ s

/-- Evaluation of `outVerifier` at `s ∈ F`. -/
theorem eval_outVerifier (Q : QAP F m n d) (hm : m ≤ n) (pub : Fin (m + 1) → F) (s : F) :
    (Q.outVerifier hm pub).eval s =
      ∑ i : Fin (m + 1), pub i * (Q.outPoly ⟨i.1, Nat.lt_of_lt_of_le i.2
        (Nat.succ_le_succ hm)⟩).eval s :=
  eval_sum_C_mul pub _ s

/-- Evaluation of `leftProver` at `s ∈ F`. -/
theorem eval_leftProver (Q : QAP F m n d) (hm : m ≤ n) (wit : Fin (n - m) → F) (s : F) :
    (Q.leftProver hm wit).eval s =
      ∑ j : Fin (n - m), wit j * (Q.leftPoly ⟨m + 1 + j.1, by omega⟩).eval s :=
  eval_sum_C_mul wit _ s

/-- Evaluation of `rightProver` at `s ∈ F`. -/
theorem eval_rightProver (Q : QAP F m n d) (hm : m ≤ n) (wit : Fin (n - m) → F) (s : F) :
    (Q.rightProver hm wit).eval s =
      ∑ j : Fin (n - m), wit j * (Q.rightPoly ⟨m + 1 + j.1, by omega⟩).eval s :=
  eval_sum_C_mul wit _ s

/-- Evaluation of `outProver` at `s ∈ F`. -/
theorem eval_outProver (Q : QAP F m n d) (hm : m ≤ n) (wit : Fin (n - m) → F) (s : F) :
    (Q.outProver hm wit).eval s =
      ∑ j : Fin (n - m), wit j * (Q.outPoly ⟨m + 1 + j.1, by omega⟩).eval s :=
  eval_sum_C_mul wit _ s

/-- Residual polynomial `p(x) = L(x) R(x) - O(x)` (`main.tex:126`). -/
noncomputable def residualPoly (Q : QAP F m n d) (v : Fin (n + 1) → F) : F[X] :=
  Q.leftAssignment v * Q.rightAssignment v - Q.outAssignment v

/-- Evaluation of `residualPoly` at `s ∈ F`. -/
theorem eval_residualPoly (Q : QAP F m n d) (v : Fin (n + 1) → F) (s : F) :
    (Q.residualPoly v).eval s =
      (Q.leftAssignment v).eval s * (Q.rightAssignment v).eval s - (Q.outAssignment v).eval s := by
  simp only [residualPoly, eval_sub, eval_mul]

/-- Consistency polynomial `Z(x) = ∑_{i=0}^n v_i (β_l l_i(x) + β_r r_i(x) + β_o o_i(x))`
(Section II.B, `main.tex:141`). -/
noncomputable def consistencyPoly (Q : QAP F m n d) (β_l β_r β_o : F) (v : Fin (n + 1) → F) :
    F[X] :=
  ∑ i : Fin (n + 1),
    C (v i) * (C β_l * Q.leftPoly i + C β_r * Q.rightPoly i + C β_o * Q.outPoly i)

/-- Linearity of the variable consistency polynomial (`main.tex:141`):
`Z(x) = β_l L(x) + β_r R(x) + β_o O(x)`. -/
theorem consistencyPoly_eq_linear_comb (Q : QAP F m n d) (β_l β_r β_o : F)
    (v : Fin (n + 1) → F) :
    Q.consistencyPoly β_l β_r β_o v =
      C β_l * Q.leftAssignment v + C β_r * Q.rightAssignment v + C β_o * Q.outAssignment v := by
  simp only [consistencyPoly, leftAssignment, rightAssignment, outAssignment, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Polynomial divisibility form of QAP satisfaction (`main.tex:126, 137`):
`v_0 = 1` and `t(x) ∣ L(x) R(x) - O(x)`. -/
def Satisfies (Q : QAP F m n d) (v : Fin (n + 1) → F) : Prop :=
  v 0 = 1 ∧ Q.targetPoly ∣ Q.residualPoly v

/-- Semantic characterization of `QAP.Satisfies`. -/
theorem satisfies_iff (Q : QAP F m n d) (v : Fin (n + 1) → F) :
    Q.Satisfies v ↔ v 0 = 1 ∧ Q.targetPoly ∣ Q.residualPoly v :=
  Iff.rfl

/-- Pointwise gate-correctness form of QAP satisfaction (`main.tex:119, 123`):
`v_0 = 1` and `L(c_k) R(c_k) = O(c_k)` at every gate `k ∈ {1, ..., d}`. -/
def SatisfiesGates (Q : QAP F m n d) (v : Fin (n + 1) → F) : Prop :=
  v 0 = 1 ∧ ∀ k : Fin d,
    (Q.leftAssignment v).eval (Q.gatePoints k) * (Q.rightAssignment v).eval (Q.gatePoints k) =
      (Q.outAssignment v).eval (Q.gatePoints k)

/-- Semantic characterization of `QAP.SatisfiesGates`. -/
theorem satisfiesGates_iff (Q : QAP F m n d) (v : Fin (n + 1) → F) :
    Q.SatisfiesGates v ↔ v 0 = 1 ∧ ∀ k : Fin d,
      (Q.leftAssignment v).eval (Q.gatePoints k) * (Q.rightAssignment v).eval (Q.gatePoints k) =
        (Q.outAssignment v).eval (Q.gatePoints k) :=
  Iff.rfl

/-- Quotient polynomial `h(x) = (L(x) R(x) - O(x)) /ₘ t(x)` via monic Euclidean division
(`main.tex:315`). -/
noncomputable def quotientPoly (Q : QAP F m n d) (v : Fin (n + 1) → F) : F[X] :=
  Q.residualPoly v /ₘ Q.targetPoly

/-- If `Q.Satisfies v`, then `t(x) * h(x) = L(x) R(x) - O(x)` (`main.tex:126, 315`). -/
theorem targetPoly_mul_quotientPoly (Q : QAP F m n d) {v : Fin (n + 1) → F}
    (hv : Q.Satisfies v) :
    Q.targetPoly * Q.quotientPoly v = Q.residualPoly v := by
  have hmod : Q.residualPoly v %ₘ Q.targetPoly = 0 :=
    (modByMonic_eq_zero_iff_dvd Q.targetPoly_monic).mpr hv.2
  have hdiv := modByMonic_add_div (Q.residualPoly v) Q.targetPoly
  rw [hmod, zero_add] at hdiv
  exact hdiv

/-- Degree bound on the quotient polynomial `h(x)` when all variable polynomials have degree
`≤ d` (and `outPoly` has degree `≤ 2 * d`): `natDegree (quotientPoly v) ≤ d`. -/
theorem natDegree_quotientPoly_le [IsDomain F] (Q : QAP F m n d) {v : Fin (n + 1) → F}
    (hL : ∀ i, (Q.leftPoly i).natDegree ≤ d)
    (hR : ∀ i, (Q.rightPoly i).natDegree ≤ d)
    (hO : ∀ i, (Q.outPoly i).natDegree ≤ 2 * d) :
    (Q.quotientPoly v).natDegree ≤ d := by
  have hLsum : (Q.leftAssignment v).natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (natDegree_C_mul_le _ _).trans (hL i)
  have hRsum : (Q.rightAssignment v).natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (natDegree_C_mul_le _ _).trans (hR i)
  have hOsum : (Q.outAssignment v).natDegree ≤ 2 * d := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (natDegree_C_mul_le _ _).trans (hO i)
  have hres : (Q.residualPoly v).natDegree ≤ 2 * d := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hOsum)
    exact natDegree_mul_le.trans (by omega)
  rw [quotientPoly, natDegree_divByMonic _ Q.targetPoly_monic, Q.targetPoly_natDegree]
  omega

end CommRing

section Field

variable {F : Type*} [Field F] {m n d : ℕ}

private theorem prod_X_sub_C_dvd_of_eval_eq_zero {ι : Type*} (s : Finset ι) (c : ι → F)
    (hc : Set.InjOn c s) {p : F[X]} (hp : ∀ i ∈ s, p.eval (c i) = 0) :
    (∏ i ∈ s, (X - C (c i))) ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : (X - C (c a)) ∣ p :=
      dvd_iff_isRoot.mpr (hp a (Finset.mem_insert_self a t))
    obtain ⟨q, rfl⟩ := hpa
    refine mul_dvd_mul_left (X - C (c a)) ?_
    refine ih (hc.mono (Finset.subset_insert a t)) fun i hi ↦ ?_
    have h0 : ((X - C (c a)) * q).eval (c i) = 0 := hp i (Finset.mem_insert_of_mem hi)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h0
    have hne : c i - c a ≠ 0 := by
      intro heq
      have hci : c i = c a := sub_eq_zero.mp heq
      have hia : i = a := hc (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a t) hci
      exact ha (hia ▸ hi)
    exact (mul_eq_zero.mp h0).resolve_left hne

/-- **QAP Equisatisfiability (Eq. (2) ↔ Eq. (3), `main.tex:119–129`)**:
Over a field `F`, when the gate evaluation points `Q.gatePoints` are pairwise distinct, an
assignment satisfies the QAP divisibility relation `t(x) ∣ L(x) R(x) - O(x)` if and only if
every gate `k ∈ {1, ..., d}` satisfies `L(c_k) R(c_k) = O(c_k)`. -/
theorem satisfies_iff_satisfiesGates (Q : QAP F m n d)
    (hinj : Function.Injective Q.gatePoints) (v : Fin (n + 1) → F) :
    Q.Satisfies v ↔ Q.SatisfiesGates v := by
  constructor
  · rintro ⟨hv0, h, hh⟩
    refine ⟨hv0, fun k ↦ ?_⟩
    have hev := congr_arg (Polynomial.eval (Q.gatePoints k)) hh
    rw [eval_residualPoly, eval_mul, Q.eval_targetPoly_gatePoints k, zero_mul] at hev
    exact sub_eq_zero.mp hev
  · rintro ⟨hv0, hgates⟩
    refine ⟨hv0, ?_⟩
    refine prod_X_sub_C_dvd_of_eval_eq_zero Finset.univ Q.gatePoints
      hinj.injOn fun k _ ↦ ?_
    rw [eval_residualPoly, hgates k, sub_self]

/-- Uniqueness of the QAP quotient polynomial `h(x)` (`main.tex:315`):
whenever `t(x) * h = L(x) R(x) - O(x)`, `h` equals `(L(x) R(x) - O(x)) /ₘ t(x)`. -/
theorem quotientPoly_unique (Q : QAP F m n d) {v : Fin (n + 1) → F} {h : F[X]}
    (hh : Q.targetPoly * h = Q.residualPoly v) :
    h = Q.quotientPoly v := by
  have hmod : Q.residualPoly v %ₘ Q.targetPoly = 0 :=
    (modByMonic_eq_zero_iff_dvd Q.targetPoly_monic).mpr ⟨h, hh.symm⟩
  have hdiv := modByMonic_add_div (Q.residualPoly v) Q.targetPoly
  rw [hmod, zero_add] at hdiv
  exact mul_left_cancel₀ Q.targetPoly_ne_zero (hh.trans hdiv.symm)

/-- **QAP Random-Point Evaluation Soundness (Eq. (6), `main.tex:146–151`)**:
Over a finite field `F`, if a candidate assignment `v` and quotient `h` do not satisfy the
polynomial identity `L(x) R(x) - O(x) = t(x) h(x)` (in particular, whenever `t ∤ L R - O`),
then the probability over a uniformly random `s ∈ F` that the evaluation check
`L(s) R(s) - O(s) = t(s) h(s)` passes is at most `D / |F|`, where
`D = max (deg (L R - O)) (deg (t h))`. -/
theorem eval_soundness_bound [Fintype F] (Q : QAP F m n d) (v : Fin (n + 1) → F) (h : F[X])
    (hne : Q.residualPoly v ≠ Q.targetPoly * h) :
    (Cslib.Probability.PMF.uniformOfFintype F).toOuterMeasure
        {s : F | (Q.leftAssignment v).eval s * (Q.rightAssignment v).eval s -
            (Q.outAssignment v).eval s = Q.targetPoly.eval s * h.eval s} ≤
      ((max (Q.residualPoly v).natDegree (Q.targetPoly * h).natDegree : ℕ) : ℝ≥0∞) /
        Fintype.card F := by
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne
    (le_max_left _ _) (le_max_right _ _) fun s hs ↦ ?_
  rw [eval_residualPoly, eval_mul]
  exact hs

end Field

end QAP

/-- Re-exported alias for `QAP.satisfies_iff_satisfiesGates` (`main.tex:119–129`). -/
theorem qap_satisfies_iff_satisfiesGates {F : Type*} [Field F] {m n d : ℕ}
    (Q : QAP F m n d) (hinj : Function.Injective Q.gatePoints) (v : Fin (n + 1) → F) :
    Q.Satisfies v ↔ Q.SatisfiesGates v :=
  Q.satisfies_iff_satisfiesGates hinj v

/-- Re-exported alias for `QAP.eval_soundness_bound` (`main.tex:146–151`). -/
theorem qap_eval_soundness_bound {F : Type*} [Field F] [Fintype F] {m n d : ℕ}
    (Q : QAP F m n d) (v : Fin (n + 1) → F) (h : F[X])
    (hne : Q.residualPoly v ≠ Q.targetPoly * h) :
    (Cslib.Probability.PMF.uniformOfFintype F).toOuterMeasure
        {s : F | (Q.leftAssignment v).eval s * (Q.rightAssignment v).eval s -
            (Q.outAssignment v).eval s = Q.targetPoly.eval s * h.eval s} ≤
      ((max (Q.residualPoly v).natDegree (Q.targetPoly * h).natDegree : ℕ) : ℝ≥0∞) /
        Fintype.card F :=
  Q.eval_soundness_bound v h hne

/-! ### Non-degenerate Intended-Domain QAP Witness (`ZMod 7`, `m = 1`, `n = 3`, `d = 2`) -/

/-- A concrete two-gate QAP over `ZMod 7` with `m = 1` public input (`v₁`), `2` private witness
variables (`v₂`, `v₃`), and `d = 2` gates at `x = 1, 2`:
- Gate 1 (`x = 1`): `v₁ * v₂ = v₃`
- Gate 2 (`x = 2`): `(1 + v₂) * v₁ = v₃ + v₁` (equivalently `v₂ * v₁ = v₃`).
Polynomials are Lagrange-interpolated over `{1, 2}` in `ZMod 7`. -/
@[expose]
noncomputable def sampleQAP : QAP (ZMod 7) 1 3 2 where
  leftPoly
    | ⟨0, _⟩ => X - C 1
    | ⟨1, _⟩ => C 2 - X
    | ⟨2, _⟩ => X - C 1
    | ⟨3, _⟩ => 0
  rightPoly
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => X - C 1
    | ⟨2, _⟩ => C 2 - X
    | ⟨3, _⟩ => 0
  outPoly
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => X - C 1
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => C 1
  gatePoints := standardGatePoints (ZMod 7) 2

/-- Concrete satisfying assignment for `sampleQAP`: `v = (1, 2, 3, 6)` in `ZMod 7`
(`2 * 3 = 6` at gate 1 and `(1 + 3) * 2 = 8 = 1 = 6 + 2` mod 7 at gate 2). -/
@[expose]
def sampleWitness : Fin 4 → ZMod 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 6

/-- The standard gate points `1, 2` of `sampleQAP` in `ZMod 7` are distinct. -/
theorem sampleQAP_gatePoints_injective : Function.Injective sampleQAP.gatePoints :=
  standardGatePoints_injective_of_lt_char (ZMod 7) (p := 7) (by decide)

/-- Non-degenerate intended-domain witness: `sampleWitness` satisfies `sampleQAP` over `ZMod 7`,
establishing joint non-vacuity of `QAP.Satisfies` and `QAP.SatisfiesGates`. -/
theorem sampleQAP_satisfies : sampleQAP.Satisfies sampleWitness := by
  have hgates : sampleQAP.SatisfiesGates sampleWitness := by
    refine ⟨rfl, fun k ↦ ?_⟩
    fin_cases k
    · simp only [QAP.eval_leftAssignment, QAP.eval_rightAssignment, QAP.eval_outAssignment]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [sampleQAP, sampleWitness, standardGatePoints, Fin.isValue,
        eval_sub, eval_X, eval_C, eval_zero]
      decide
    · simp only [QAP.eval_leftAssignment, QAP.eval_rightAssignment, QAP.eval_outAssignment]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [sampleQAP, sampleWitness, standardGatePoints, Fin.isValue,
        eval_sub, eval_X, eval_C, eval_zero]
      decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (sampleQAP.satisfies_iff_satisfiesGates sampleQAP_gatePoints_injective _).mpr hgates

private theorem natDegree_X_sub_C_le_two {R : Type*} [CommRing R] (a : R) :
    (X - C a).natDegree ≤ 2 :=
  (natDegree_sub_le X (C a)).trans (max_le (natDegree_X_le.trans (by decide))
    ((natDegree_C a).le.trans (by decide)))

private theorem natDegree_C_sub_X_le_two {R : Type*} [CommRing R] (a : R) :
    (C a - X).natDegree ≤ 2 :=
  (natDegree_sub_le (C a) X).trans (max_le ((natDegree_C a).le.trans (by decide))
    (natDegree_X_le.trans (by decide)))

/-- Degree bound for `sampleQAP` variable polynomials (`≤ 2`). -/
theorem sampleQAP_degree_bounds :
    (∀ i, (sampleQAP.leftPoly i).natDegree ≤ 2) ∧
    (∀ i, (sampleQAP.rightPoly i).natDegree ≤ 2) ∧
    (∀ i, (sampleQAP.outPoly i).natDegree ≤ 4) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact natDegree_X_sub_C_le_two _
    · exact natDegree_C_sub_X_le_two _
    · exact natDegree_X_sub_C_le_two _
    · simp [sampleQAP]
  · fin_cases i
    · simp [sampleQAP]
    · exact natDegree_X_sub_C_le_two _
    · exact natDegree_C_sub_X_le_two _
    · simp [sampleQAP]
  · fin_cases i
    · simp [sampleQAP]
    · exact (natDegree_X_sub_C_le_two _).trans (by decide)
    · simp [sampleQAP]
    · exact (natDegree_C (1 : ZMod 7)).le.trans (by decide)

/-- Second distinct satisfying witness for `sampleQAP` sharing the exact same public input
`(v₀, v₁) = (1, 2)`: `v' = (1, 2, 4, 1)` (`2 * 4 = 8 ≡ 1 mod 7`). -/
@[expose]
def sampleWitnessAlt : Fin 4 → ZMod 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 1

/-- `sampleWitness` and `sampleWitnessAlt` agree on the public slice `(v₀, v₁) = (1, 2)`. -/
theorem sampleWitness_publicSlice_eq_alt :
    QAP.publicSlice (m := 1) (by decide) sampleWitness =
      QAP.publicSlice (m := 1) (by decide) sampleWitnessAlt := by
  funext i; fin_cases i <;> rfl

/-- `sampleWitnessAlt` also satisfies `sampleQAP` over `ZMod 7`. -/
theorem sampleQAP_satisfies_alt : sampleQAP.Satisfies sampleWitnessAlt := by
  have hgates : sampleQAP.SatisfiesGates sampleWitnessAlt := by
    refine ⟨rfl, fun k ↦ ?_⟩
    fin_cases k
    · simp only [QAP.eval_leftAssignment, QAP.eval_rightAssignment, QAP.eval_outAssignment]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [sampleQAP, sampleWitnessAlt, standardGatePoints, Fin.isValue,
        eval_sub, eval_X, eval_C, eval_zero]
      decide
    · simp only [QAP.eval_leftAssignment, QAP.eval_rightAssignment, QAP.eval_outAssignment]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [sampleQAP, sampleWitnessAlt, standardGatePoints, Fin.isValue,
        eval_sub, eval_X, eval_C, eval_zero]
      decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (sampleQAP.satisfies_iff_satisfiesGates sampleQAP_gatePoints_injective _).mpr hgates

/-- At `s = 3`, `sampleQAP.targetPoly.eval 3 = (3 - 1)(3 - 2) = 2 ≠ 0` in `ZMod 7`. -/
theorem sampleQAP_eval_targetPoly_three_ne_zero : sampleQAP.targetPoly.eval 3 ≠ 0 := by
  rw [QAP.eval_targetPoly, Fin.prod_univ_two]
  simp only [sampleQAP, standardGatePoints, Fin.isValue]
  decide

/-- At `s = 3`, the private right-prover polynomial of `sampleWitness` is nonzero (`= 4 ≠ 0`). -/
theorem sampleQAP_eval_rightProver_witness_three_ne_zero :
    (sampleQAP.rightProver (by decide)
      (QAP.witnessSlice (by decide) sampleWitness)).eval 3 ≠ 0 := by
  rw [QAP.eval_rightProver, Fin.sum_univ_two]
  simp only [sampleQAP, sampleWitness, QAP.witnessSlice, Fin.isValue,
    eval_sub, eval_X, eval_C, eval_zero]
  decide

/-- At `s = 3`, `sampleWitness` and `sampleWitnessAlt` evaluate to distinct values of
`sampleQAP.leftProver` (`6 ≠ 1` in `ZMod 7`). -/
theorem sampleQAP_eval_leftProver_witness_ne_alt :
    (sampleQAP.leftProver (by decide) (QAP.witnessSlice (by decide) sampleWitness)).eval 3 ≠
      (sampleQAP.leftProver (by decide)
        (QAP.witnessSlice (by decide) sampleWitnessAlt)).eval 3 := by
  rw [QAP.eval_leftProver, QAP.eval_leftProver, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [sampleQAP, sampleWitness, sampleWitnessAlt, QAP.witnessSlice, Fin.isValue,
    eval_sub, eval_X, eval_C, eval_zero]
  decide

/-! ### Source Discrepancy Witness for Eq. (4) (`main.tex:132–144`) -/

/-- Literal product reading of Eq. (4) (`main.tex:134`):
`L_prod(x) = ∏_{i=0}^n (v_i * l_i(x))` instead of `∑_{i=0}^n v_i l_i(x)`. -/
noncomputable def literalProductLeft {F : Type*} [CommRing F] {m n d : ℕ}
    (Q : QAP F m n d) (v : Fin (n + 1) → F) : F[X] :=
  ∏ i : Fin (n + 1), C (v i) * Q.leftPoly i

/-- **Formalization Note Witness (Eq. (4) vs Eq. (5), `main.tex:132–144`)**:
In `main.tex:134`, Eq. (4) prints `L(x) = \prod_{i=0}^n v_i l_i(x)` (whereas the preceding
sentence at `main.tex:131` calls it a "sum" and Eq. (20) at `main.tex:320` writes `\sum`).
Under the literal `\prod` reading, the variable consistency linearity identity
`∑_{i=0}^n v_i (β_l l_i + β_r r_i + β_o o_i) = β_l L_prod + β_r R_prod + β_o O_prod`
of Eq. (5) (`main.tex:141`) fails on `sampleQAP` with `sampleWitness` and `(1, 0, 0)`. -/
theorem eq4_product_breaks_linearity :
    sampleQAP.consistencyPoly 1 0 0 sampleWitness ≠
      C (1 : ZMod 7) * literalProductLeft sampleQAP sampleWitness := by
  intro h
  have hev := congr_arg (Polynomial.eval (1 : ZMod 7)) h
  have hL : (sampleQAP.consistencyPoly 1 0 0 sampleWitness).eval 1 = 2 := by
    rw [sampleQAP.consistencyPoly_eq_linear_comb]
    simp only [eval_add, eval_mul, eval_C, zero_mul, add_zero, one_mul, QAP.eval_leftAssignment]
    rw [Fin.sum_univ_four]
    simp only [sampleQAP, sampleWitness, Fin.isValue, eval_sub, eval_X, eval_C, eval_zero]
    decide
  have hR : (C (1 : ZMod 7) * literalProductLeft sampleQAP sampleWitness).eval 1 = 0 := by
    simp only [literalProductLeft, eval_mul, eval_C, one_mul, eval_prod]
    rw [Fin.prod_univ_four]
    simp only [sampleQAP, sampleWitness, Fin.isValue, eval_sub, eval_X, eval_C, eval_zero,
      mul_zero]
  rw [hL, hR] at hev
  exact absurd hev (by decide)

end Papers.arxiv_2406_18389
