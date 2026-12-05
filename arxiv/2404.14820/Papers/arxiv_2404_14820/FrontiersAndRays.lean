module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori, Kazuyuki Sekitani, "Variants
   of the slacks-based measure with assurance region and zeros in input-output data",
   arXiv:2404.14820, https://arxiv.org/abs/2404.14820. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14820.Defs

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frontier Equivalence, Ray Duals, and Lemma 3.ineff

Formalizes LP duality foundations, frontier equivalence, and ray-maximization from Sections 3–4
of Hori and Sekitani (`arXiv:2404.14820`):

- `ConeDualValid`, `coneDualValid_pps_le`: dual cone of separating weights `(v, u)` over the
  production possibility set `T`.
- `exists_pos_separating_weights_of_mem_weakFrontier`, `lemma3_ineff` (`\eqref{partialW=S}`):
  coincidence of weak and strong frontiers on `ℝ^m × (ℝ^s_+ \ {0})` via `LinearProgramming`.
- `not_lemma3_without_VconNonempty` and `not_theorem4_without_VconNonempty`: counterexamples for
  literal `\eqref{Vcon}` omitting nonemptiness (`P = [1]`).
- `rayMaxIn`, `rayMaxOut`, `rayMaxInUnit`, `rayMaxOutUnit`: ray LP attainment, dual formulas,
  and strong-frontier projection properties.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_14820

section ConeDual

/-- Dual cone of valid assurance-region separating weight pairs `(v, u)`:
`v ≥ 0`, `u ≥ 0`, `u ⬝ᵥ Y j ≤ v ⬝ᵥ X j` for all DMUs `j`, `Pᵀ *ᵥ v ≤ 0`, and `Qᵀ *ᵥ u ≤ 0`. -/
@[expose] def ConeDualValid {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (v : Fin m → ℝ) (u : Fin s → ℝ) : Prop :=
  IsNonnegVec v ∧ IsNonnegVec u ∧
    (∀ j, u ⬝ᵥ Y j ≤ v ⬝ᵥ X j) ∧
    (∀ a, (Pᵀ *ᵥ v) a ≤ 0) ∧
    (∀ b, (Qᵀ *ᵥ u) b ≤ 0)

lemma coneDualValid_def {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (v : Fin m → ℝ) (u : Fin s → ℝ) :
    ConeDualValid X Y P Q v u =
      (IsNonnegVec v ∧ IsNonnegVec u ∧
        (∀ j, u ⬝ᵥ Y j ≤ v ⬝ᵥ X j) ∧
        (∀ a, (Pᵀ *ᵥ v) a ≤ 0) ∧
        (∀ b, (Qᵀ *ᵥ u) b ≤ 0)) := rfl

@[simp]
lemma coneDualValid_iff {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {v : Fin m → ℝ} {u : Fin s → ℝ} :
    ConeDualValid X Y P Q v u ↔
      IsNonnegVec v ∧ IsNonnegVec u ∧
        (∀ j, u ⬝ᵥ Y j ≤ v ⬝ᵥ X j) ∧
        (∀ a, (Pᵀ *ᵥ v) a ≤ 0) ∧
        (∀ b, (Qᵀ *ᵥ u) b ≤ 0) := .rfl

/-- Every dual cone vector `(v, u)` satisfies `u ⬝ᵥ y ≤ v ⬝ᵥ x` on the entire PPS `T`. -/
theorem coneDualValid_pps_le {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {v : Fin m → ℝ} {u : Fin s → ℝ}
    (hvu : ConeDualValid X Y P Q v u)
    {xy : (Fin m → ℝ) × (Fin s → ℝ)} (hxy : xy ∈ pps X Y P Q) :
    u ⬝ᵥ xy.2 ≤ v ⬝ᵥ xy.1 := by
  obtain ⟨hv, hu, hXY, hP, hQ⟩ := hvu
  obtain ⟨lam, alpha, beta, hlam, ha, hb, hxLe, hyLe⟩ := hxy
  have hvx : (∑ j, lam j * (v ⬝ᵥ X j)) - alpha ⬝ᵥ (Pᵀ *ᵥ v) ≤ v ⬝ᵥ xy.1 := by
    have h1 : ∑ i, v i * ((∑ j, lam j * X j i) - (P *ᵥ alpha) i) ≤ ∑ i, v i * xy.1 i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxLe i) (hv i)
    have h2 : ∑ i, v i * ((∑ j, lam j * X j i) - (P *ᵥ alpha) i) =
        (∑ j, lam j * (v ⬝ᵥ X j)) - alpha ⬝ᵥ (Pᵀ *ᵥ v) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, dotProduct,
        Matrix.mulVec, Matrix.transpose_apply]
      congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [show v ⬝ᵥ xy.1 = ∑ i, v i * xy.1 i from rfl]
  have huy : u ⬝ᵥ xy.2 ≤ (∑ j, lam j * (u ⬝ᵥ Y j)) + beta ⬝ᵥ (Qᵀ *ᵥ u) := by
    have h1 : ∑ r, u r * xy.2 r ≤ ∑ r, u r * ((∑ j, lam j * Y j r) + (Q *ᵥ beta) r) :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hyLe r) (hu r)
    have h2 : ∑ r, u r * ((∑ j, lam j * Y j r) + (Q *ᵥ beta) r) =
        (∑ j, lam j * (u ⬝ᵥ Y j)) + beta ⬝ᵥ (Qᵀ *ᵥ u) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, dotProduct,
        Matrix.mulVec, Matrix.transpose_apply]
      congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [show u ⬝ᵥ xy.2 = ∑ r, u r * xy.2 r from rfl]
  have hSum : ∑ j, lam j * (u ⬝ᵥ Y j) ≤ ∑ j, lam j * (v ⬝ᵥ X j) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hXY j) (hlam j)
  have hAlpha : alpha ⬝ᵥ (Pᵀ *ᵥ v) ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha a) (hP a)
  have hBeta : beta ⬝ᵥ (Qᵀ *ᵥ u) ≤ 0 :=
    Finset.sum_nonpos fun b _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb b) (hQ b)
  linarith

/-- Strict positivity of `w ⬝ᵥ z` for `w > 0`, `z ≥ 0`, `z ≠ 0`. -/
lemma dotProduct_pos_of_isPosVec_nonneg_ne_zero {k : ℕ}
    {w z : Fin k → ℝ} (hw : IsPosVec w) (hz : IsNonnegVec z) (hne : z ≠ 0) :
    0 < w ⬝ᵥ z := by
  have hex : ∃ i, 0 < z i := by
    by_contra hAll
    push Not at hAll
    exact hne (funext fun i ↦ le_antisymm (hAll i) (hz i))
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (hz i))
    ⟨i₀, Finset.mem_univ _, mul_pos (hw i₀) hi₀⟩

/-- Existence of a strictly positive output weight vector `u > 0` with `Qᵀ *ᵥ u ≤ 0` under
`\eqref{Ucon}`. -/
lemma exists_u_pos_of_ucon {s q : ℕ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hU : SatisfiesUcon Q) :
    ∃ u : Fin s → ℝ, IsPosVec u ∧ ∀ b, (Qᵀ *ᵥ u) b ≤ 0 := by
  obtain ⟨⟨u, hu0, huQ, hune⟩, hImp⟩ := hU
  exact ⟨u, hImp u hu0 huQ hune, huQ⟩

/-- Existence of a strictly positive input weight vector `v > 0` with `Pᵀ *ᵥ v ≤ 0` under
`\eqref{Vcon}` and `VconNonempty`. -/
lemma exists_v_pos_of_vcon {m p : ℕ} {P : Matrix (Fin m) (Fin p) ℝ}
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) :
    ∃ v : Fin m → ℝ, IsPosVec v ∧ ∀ a, (Pᵀ *ᵥ v) a ≤ 0 := by
  obtain ⟨v, hv0, hvP, hvne⟩ := hVne
  rcases hV v hv0 hvP with hPos | rfl
  · exact ⟨v, hPos, hvP⟩
  · exact absurd rfl hvne

end ConeDual

section RayLP

private abbrev RayRow (n m s p q : ℕ) :=
  Fin m ⊕ Fin s ⊕ Fin n ⊕ Fin p ⊕ Fin q

private abbrev RayCol (n p q : ℕ) :=
  Fin n ⊕ Fin p ⊕ Fin q ⊕ Unit

private noncomputable def rayLPMatrix {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (dIn : Fin m → ℝ) (dOut : Fin s → ℝ) :
    Matrix (RayRow n m s p q) (RayCol n p q) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | .inl i, .inl j => -X j i
    | .inl i, .inr (.inl a) => P i a
    | .inl _, .inr (.inr (.inl _)) => 0
    | .inl i, .inr (.inr (.inr ())) => -dIn i
    | .inr (.inl r), .inl j => Y j r
    | .inr (.inl _), .inr (.inl _) => 0
    | .inr (.inl r), .inr (.inr (.inl b)) => Q r b
    | .inr (.inl r), .inr (.inr (.inr ())) => -dOut r
    | .inr (.inr (.inl j)), .inl j' => if j = j' then 1 else 0
    | .inr (.inr (.inl _)), .inr _ => 0
    | .inr (.inr (.inr (.inl a))), .inr (.inl a') => if a = a' then 1 else 0
    | .inr (.inr (.inr (.inl _))), .inl _ => 0
    | .inr (.inr (.inr (.inl _))), .inr (.inr _) => 0
    | .inr (.inr (.inr (.inr b))), .inr (.inr (.inl b')) => if b = b' then 1 else 0
    | .inr (.inr (.inr (.inr _))), .inl _ => 0
    | .inr (.inr (.inr (.inr _))), .inr (.inl _) => 0
    | .inr (.inr (.inr (.inr _))), .inr (.inr (.inr ())) => 0

private def rayLPRhs {n m s p q : ℕ} (x : Fin m → ℝ) (y : Fin s → ℝ) :
    RayRow n m s p q → ℝ
  | .inl i => -x i
  | .inr (.inl r) => y r
  | .inr (.inr _) => 0

private def rayLPCost {n p q : ℕ} : RayCol n p q → ℝ
  | .inr (.inr (.inr ())) => -1
  | _ => 0

private def mkRayPrimal {n p q : ℕ} (lam : Fin n → ℝ) (alpha : Fin p → ℝ)
    (beta : Fin q → ℝ) (delta : ℝ) : RayCol n p q → ℝ
  | .inl j => lam j
  | .inr (.inl a) => alpha a
  | .inr (.inr (.inl b)) => beta b
  | .inr (.inr (.inr ())) => delta

private lemma rayLPCost_dot_mkRayPrimal {n p q : ℕ} (lam : Fin n → ℝ)
    (alpha : Fin p → ℝ) (beta : Fin q → ℝ) (delta : ℝ) :
    (rayLPCost : RayCol n p q → ℝ) ⬝ᵥ mkRayPrimal lam alpha beta delta = -delta := by
  simp [dotProduct, Fintype.sum_sum_type, rayLPCost, mkRayPrimal]

private lemma rayLPCost_dot_eq_neg {n p q : ℕ} (w : RayCol n p q → ℝ) :
    (rayLPCost : RayCol n p q → ℝ) ⬝ᵥ w = -w (.inr (.inr (.inr ()))) := by
  have hwEq : w = mkRayPrimal (fun j ↦ w (.inl j)) (fun a ↦ w (.inr (.inl a)))
      (fun b ↦ w (.inr (.inr (.inl b)))) (w (.inr (.inr (.inr ())))) := by
    ext (j | a | b | u) <;> simp [mkRayPrimal]
  nth_rw 1 [hwEq]
  exact rayLPCost_dot_mkRayPrimal _ _ _ _

private lemma sum_neg_mul_eq_neg_dot {k : ℕ} (a b : Fin k → ℝ) :
    ∑ i : Fin k, -a i * b i = -(b ⬝ᵥ a) := by
  simp only [neg_mul, Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma sum_mul_comm_eq_dot {k : ℕ} (a b : Fin k → ℝ) :
    ∑ i : Fin k, a i * b i = b ⬝ᵥ a :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma rayLP_mulVec_primal_inl {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (dIn : Fin m → ℝ) (dOut : Fin s → ℝ)
    (lam : Fin n → ℝ) (alpha : Fin p → ℝ) (beta : Fin q → ℝ) (delta : ℝ) (i : Fin m) :
    (rayLPMatrix X Y P Q dIn dOut *ᵥ mkRayPrimal lam alpha beta delta) (.inl i) =
      -((∑ j, lam j * X j i) - (P *ᵥ alpha) i + delta * dIn i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    rayLPMatrix, Matrix.of_apply, mkRayPrimal, zero_mul, Finset.sum_const_zero]
  have h1 : ∑ j, -X j i * lam j = -∑ j, lam j * X j i := by
    simp only [neg_mul, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h2 : ∑ a, P i a * alpha a = (P *ᵥ alpha) i := rfl
  rw [h1, h2]; ring

private lemma rayLP_mulVec_primal_inr_inl {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (dIn : Fin m → ℝ) (dOut : Fin s → ℝ)
    (lam : Fin n → ℝ) (alpha : Fin p → ℝ) (beta : Fin q → ℝ) (delta : ℝ) (r : Fin s) :
    (rayLPMatrix X Y P Q dIn dOut *ᵥ mkRayPrimal lam alpha beta delta) (.inr (.inl r)) =
      (∑ j, lam j * Y j r) + (Q *ᵥ beta) r - delta * dOut r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    rayLPMatrix, Matrix.of_apply, mkRayPrimal, zero_mul, Finset.sum_const_zero]
  have h1 : ∑ j, Y j r * lam j = ∑ j, lam j * Y j r :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h2 : ∑ b, Q r b * beta b = (Q *ᵥ beta) r := rfl
  rw [h1, h2]; ring

private lemma isUnrestrictedIneqPrimalFeasible_rayLP_mk {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x dIn : Fin m → ℝ} {y dOut : Fin s → ℝ}
    {lam : Fin n → ℝ} {alpha : Fin p → ℝ} {beta : Fin q → ℝ} {delta : ℝ}
    (hlam : IsNonnegVec lam) (ha : IsNonnegVec alpha) (hb : IsNonnegVec beta)
    (hx : ∀ i, (∑ j, lam j * X j i) - (P *ᵥ alpha) i ≤ x i - delta * dIn i)
    (hy : ∀ r, y r + delta * dOut r ≤ (∑ j, lam j * Y j r) + (Q *ᵥ beta) r) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (rayLPMatrix X Y P Q dIn dOut) (rayLPRhs x y)
      (mkRayPrimal lam alpha beta delta) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  rintro (i | r | j | a | b)
  · rw [rayLP_mulVec_primal_inl, rayLPRhs]; linarith [hx i]
  · rw [rayLP_mulVec_primal_inr_inl, rayLPRhs]; linarith [hy r]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rayLPMatrix, mkRayPrimal,
      rayLPRhs, hlam j]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rayLPMatrix, mkRayPrimal,
      rayLPRhs, ha a]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rayLPMatrix, mkRayPrimal,
      rayLPRhs, hb b]

private lemma mem_pps_of_isUnrestrictedIneqPrimalFeasible_rayLP {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x dIn : Fin m → ℝ} {y dOut : Fin s → ℝ} {w : RayCol n p q → ℝ}
    (hw : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (rayLPMatrix X Y P Q dIn dOut) (rayLPRhs x y) w) :
    (x - w (.inr (.inr (.inr ()))) • dIn, y + w (.inr (.inr (.inr ()))) • dOut) ∈
      pps X Y P Q := by
  let lam : Fin n → ℝ := fun j ↦ w (.inl j)
  let alpha : Fin p → ℝ := fun a ↦ w (.inr (.inl a))
  let beta : Fin q → ℝ := fun b ↦ w (.inr (.inr (.inl b)))
  let delta : ℝ := w (.inr (.inr (.inr ())))
  have hwEq : w = mkRayPrimal lam alpha beta delta := by
    ext (j | a | b | u) <;> simp [lam, alpha, beta, delta, mkRayPrimal]
  rw [hwEq] at hw
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff] at hw
  refine ⟨lam, alpha, beta, ?_, ?_, ?_, fun i ↦ ?_, fun r ↦ ?_⟩
  · intro j; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rayLPMatrix, mkRayPrimal,
      rayLPRhs] using hw (.inr (.inr (.inl j)))
  · intro a; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rayLPMatrix, mkRayPrimal,
      rayLPRhs] using hw (.inr (.inr (.inr (.inl a))))
  · intro b; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rayLPMatrix, mkRayPrimal,
      rayLPRhs] using hw (.inr (.inr (.inr (.inr b))))
  · have hi := hw (.inl i)
    rw [rayLP_mulVec_primal_inl, rayLPRhs] at hi
    change _ ≤ x i - delta * dIn i
    linarith
  · have hr := hw (.inr (.inl r))
    rw [rayLP_mulVec_primal_inr_inl, rayLPRhs] at hr
    change y r + delta * dOut r ≤ _
    linarith

private noncomputable def mkRayDual {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (v : Fin m → ℝ) (u : Fin s → ℝ) : RayRow n m s p q → ℝ
  | .inl i => v i
  | .inr (.inl r) => u r
  | .inr (.inr (.inl j)) => v ⬝ᵥ X j - u ⬝ᵥ Y j
  | .inr (.inr (.inr (.inl a))) => -(Pᵀ *ᵥ v) a
  | .inr (.inr (.inr (.inr b))) => -(Qᵀ *ᵥ u) b

private lemma rayLPRhs_dot_mkRayDual {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (v : Fin m → ℝ) (u : Fin s → ℝ) :
    (rayLPRhs x y : RayRow n m s p q → ℝ) ⬝ᵥ mkRayDual X Y P Q v u =
      u ⬝ᵥ y - v ⬝ᵥ x := by
  simp only [dotProduct, Fintype.sum_sum_type, rayLPRhs, mkRayDual, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [sum_neg_mul_eq_neg_dot x v, sum_mul_comm_eq_dot y u]
  simp only [dotProduct]
  ring

private lemma isUnrestrictedIneqDualFeasible_mkRayDual {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {dIn : Fin m → ℝ} {dOut : Fin s → ℝ} {v : Fin m → ℝ} {u : Fin s → ℝ}
    (hvu : ConeDualValid X Y P Q v u) (hNorm : v ⬝ᵥ dIn + u ⬝ᵥ dOut = 1) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible
      (rayLPMatrix X Y P Q dIn dOut) rayLPCost (mkRayDual X Y P Q v u) := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
  refine ⟨?_, ?_⟩
  · ext (j | a | b | dummy)
    · simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
        rayLPMatrix, Matrix.of_apply, mkRayDual, rayLPCost, zero_mul, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
      rw [sum_neg_mul_eq_neg_dot (X j) v, sum_mul_comm_eq_dot (Y j) u]
      simp only [dotProduct]
      ring
    · simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
        rayLPMatrix, Matrix.of_apply, mkRayDual, rayLPCost, zero_mul, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
      have h1 : ∑ i, P i a * v i = (Pᵀ *ᵥ v) a := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [h1]; ring
    · simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
        rayLPMatrix, Matrix.of_apply, mkRayDual, rayLPCost, zero_mul, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add]
      have h1 : ∑ r, Q r b * u r = (Qᵀ *ᵥ u) b := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [h1]; ring
    · simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
        rayLPMatrix, Matrix.of_apply, mkRayDual, rayLPCost, zero_mul, Finset.sum_const_zero,
        add_zero]
      rw [sum_neg_mul_eq_neg_dot dIn v, sum_neg_mul_eq_neg_dot dOut u]
      linarith
  · rintro (i | r | j | a | b)
    · exact hvu.1 i
    · exact hvu.2.1 r
    · exact sub_nonneg.mpr (hvu.2.2.1 j)
    · exact neg_nonneg.mpr (hvu.2.2.2.1 a)
    · exact neg_nonneg.mpr (hvu.2.2.2.2 b)

private lemma rayDual_extract {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x dIn : Fin m → ℝ} {y dOut : Fin s → ℝ} {z : RayRow n m s p q → ℝ}
    (hz : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (rayLPMatrix X Y P Q dIn dOut) rayLPCost z) :
    let v : Fin m → ℝ := fun i ↦ z (.inl i)
    let u : Fin s → ℝ := fun r ↦ z (.inr (.inl r))
    ConeDualValid X Y P Q v u ∧ v ⬝ᵥ dIn + u ⬝ᵥ dOut = 1 ∧
      (rayLPRhs x y : RayRow n m s p q → ℝ) ⬝ᵥ z = u ⬝ᵥ y - v ⬝ᵥ x := by
  intro v u
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hz
  obtain ⟨hEq, hNonneg⟩ := hz
  refine ⟨⟨fun i ↦ hNonneg (.inl i), fun r ↦ hNonneg (.inr (.inl r)), fun j ↦ ?_,
    fun a ↦ ?_, fun b ↦ ?_⟩, ?_, ?_⟩
  · have hj := congrFun hEq (.inl j)
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
      rayLPMatrix, Matrix.of_apply, rayLPCost, zero_mul, ite_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero] at hj
    have hs := hNonneg (.inr (.inr (.inl j)))
    have h1 : ∑ i, -X j i * z (.inl i) = -(v ⬝ᵥ X j) := sum_neg_mul_eq_neg_dot (X j) v
    have h2 : ∑ r, Y j r * z (.inr (.inl r)) = u ⬝ᵥ Y j := sum_mul_comm_eq_dot (Y j) u
    linarith
  · have ha := congrFun hEq (.inr (.inl a))
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
      rayLPMatrix, Matrix.of_apply, rayLPCost, zero_mul, ite_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero] at ha
    have hs := hNonneg (.inr (.inr (.inr (.inl a))))
    have h1 : ∑ i, P i a * z (.inl i) = (Pᵀ *ᵥ v) a := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v]
    linarith
  · have hb := congrFun hEq (.inr (.inr (.inl b)))
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
      rayLPMatrix, Matrix.of_apply, rayLPCost, zero_mul, ite_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add] at hb
    have hs := hNonneg (.inr (.inr (.inr (.inr b))))
    have h1 : ∑ r, Q r b * z (.inr (.inl r)) = (Qᵀ *ᵥ u) b := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, u]
    linarith
  · have hu := congrFun hEq (.inr (.inr (.inr ())))
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
      rayLPMatrix, Matrix.of_apply, rayLPCost, zero_mul, Finset.sum_const_zero,
      add_zero] at hu
    have h1 : ∑ i, -dIn i * z (.inl i) = -(v ⬝ᵥ dIn) := sum_neg_mul_eq_neg_dot dIn v
    have h2 : ∑ r, -dOut r * z (.inr (.inl r)) = -(u ⬝ᵥ dOut) := sum_neg_mul_eq_neg_dot dOut u
    linarith
  · simp only [dotProduct, Fintype.sum_sum_type, rayLPRhs, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [sum_neg_mul_eq_neg_dot x v, sum_mul_comm_eq_dot y u]
    simp only [dotProduct]
    ring

end RayLP

section Lemma3Ineff

/-- Any point `(x, y) ∈ ∂^w(T) ∩ (ℝ^m × (ℝ^s_+ \ {0}))` admits strictly positive separating
assurance-region weights `(v*, u*)` supporting `(x, y)` (`manuscript_0419.tex:947-999`). -/
theorem exists_pos_separating_weights_of_mem_weakFrontier {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hy : IsNonnegVec y) (hyNe : y ≠ 0)
    (hW : (x, y) ∈ weakFrontier (pps X Y P Q)) :
    ∃ (v : Fin m → ℝ) (u : Fin s → ℝ),
      IsPosVec v ∧ IsPosVec u ∧ ConeDualValid X Y P Q v u ∧ v ⬝ᵥ x = u ⬝ᵥ y := by
  obtain ⟨hT, hWeak⟩ := hW
  obtain ⟨lam₀, α₀, β₀, hlam₀, hα₀, hβ₀, hx₀, hy₀⟩ := hT
  let d1m : Fin m → ℝ := fun _ ↦ 1
  let d1s : Fin s → ℝ := fun _ ↦ 1
  have hP0 : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (rayLPMatrix X Y P Q d1m d1s) (rayLPRhs x y)
      (mkRayPrimal lam₀ α₀ β₀ 0) :=
    isUnrestrictedIneqPrimalFeasible_rayLP_mk hlam₀ hα₀ hβ₀
      (fun i ↦ by simpa [d1m] using hx₀ i) (fun r ↦ by simpa [d1s] using hy₀ r)
  have hBdd : ∀ w, LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (rayLPMatrix X Y P Q d1m d1s) (rayLPRhs x y) w → 0 ≤ rayLPCost ⬝ᵥ w := by
    intro w hw
    let phi : ℝ := w (.inr (.inr (.inr ())))
    have hCost : rayLPCost ⬝ᵥ w = -phi := rayLPCost_dot_eq_neg w
    rw [hCost]
    by_contra hNeg
    push Not at hNeg
    have hPhi : 0 < phi := by linarith
    have hInT := mem_pps_of_isUnrestrictedIneqPrimalFeasible_rayLP hw
    refine hWeak _ (fun i ↦ ?_) (fun r ↦ ?_) hInT
    · change x i - phi * d1m i < x i
      dsimp [d1m]; linarith
    · change y r < y r + phi * d1s r
      dsimp [d1s]; linarith
  obtain ⟨z, hzD, hzVal⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le
      ⟨_, hP0⟩ hBdd
  obtain ⟨hCone, hSum, hObj⟩ := rayDual_extract (x := x) (y := y) hzD
  rw [hObj] at hzVal
  have hLe0 : (rayLPRhs x y : RayRow n m s p q → ℝ) ⬝ᵥ z ≤
      rayLPCost ⬝ᵥ mkRayPrimal lam₀ α₀ β₀ 0 :=
    LinearProgramming.unrestrictedIneq_weak_duality hP0 hzD
  rw [hObj, rayLPCost_dot_mkRayPrimal, neg_zero] at hLe0
  have hEq : (fun i ↦ z (.inl i)) ⬝ᵥ x = (fun r ↦ z (.inr (.inl r))) ⬝ᵥ y := by linarith
  let v : Fin m → ℝ := fun i ↦ z (.inl i)
  let u : Fin s → ℝ := fun r ↦ z (.inr (.inl r))
  have hvNe : v ≠ 0 := by
    intro hv0
    have hSumU : ∑ r, u r = 1 := by
      have hSum' : v ⬝ᵥ d1m + u ⬝ᵥ d1s = 1 := hSum
      simpa [dotProduct, d1m, d1s, hv0] using hSum'
    have huNe : u ≠ 0 := by
      intro hu0
      simp [hu0] at hSumU
    have huPos : IsPosVec u := hU.2 u hCone.2.1 hCone.2.2.2.2 huNe
    have huy : 0 < u ⬝ᵥ y := dotProduct_pos_of_isPosVec_nonneg_ne_zero huPos hy hyNe
    have hEq0 : v ⬝ᵥ x = 0 := by simp [hv0]
    linarith
  have hvPos : IsPosVec v := by
    rcases hV v hCone.1 hCone.2.2.2.1 with hP | hv0
    · exact hP
    · exact absurd hv0 hvNe
  have huNe : u ≠ 0 := by
    intro hu0
    have hvx : v ⬝ᵥ x = 0 := by
      have : u ⬝ᵥ y = 0 := by simp [hu0]
      linarith
    obtain ⟨uBar, huBarPos, huBarQ⟩ := exists_u_pos_of_ucon hU
    let t : ℝ := if hn : n = 0 then 1 else
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩)
        fun j ↦ (v ⬝ᵥ X j) / max 1 (uBar ⬝ᵥ Y j)
    have htPos : 0 < t := by
      dsimp [t]
      split_ifs with hn
      · exact zero_lt_one
      · rw [Finset.lt_inf'_iff]
        intro j _
        refine div_pos (dotProduct_pos_of_isPosVec_nonneg_ne_zero hvPos (hX j).1 (hX j).2) ?_
        exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have htLe : ∀ j : Fin n, (t • uBar) ⬝ᵥ Y j ≤ v ⬝ᵥ X j := by
      intro j
      have hn : n ≠ 0 := Nat.ne_of_gt (Fin.pos j)
      have htJ : t ≤ (v ⬝ᵥ X j) / max 1 (uBar ⬝ᵥ Y j) := by
        dsimp [t]
        split_ifs with h0
        · exact absurd h0 hn
        · exact Finset.inf'_le _ (Finset.mem_univ j)
      have hMaxPos : 0 < max 1 (uBar ⬝ᵥ Y j) :=
        lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have h1 : t * max 1 (uBar ⬝ᵥ Y j) ≤ v ⬝ᵥ X j := (le_div_iff₀ hMaxPos).mp htJ
      have h2 : (t • uBar) ⬝ᵥ Y j = t * (uBar ⬝ᵥ Y j) := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      rw [h2]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) htPos.le).trans h1
    have hBarValid : ConeDualValid X Y P Q v (t • uBar) :=
      ⟨hCone.1, fun r ↦ mul_nonneg htPos.le (huBarPos r).le, htLe, hCone.2.2.2.1, fun b ↦ by
        have hEqQ : (Qᵀ *ᵥ (t • uBar)) b = t * (Qᵀ *ᵥ uBar) b := by
          simp [Matrix.mulVec_smul]
        rw [hEqQ]
        exact mul_nonpos_of_nonneg_of_nonpos htPos.le (huBarQ b)⟩
    have hTIn : (x, y) ∈ pps X Y P Q := ⟨lam₀, α₀, β₀, hlam₀, hα₀, hβ₀, hx₀, hy₀⟩
    have hLeDot := coneDualValid_pps_le hBarValid hTIn
    have huyPos : 0 < (t • uBar) ⬝ᵥ y := by
      have : (t • uBar) ⬝ᵥ y = t * (uBar ⬝ᵥ y) := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      rw [this]
      exact mul_pos htPos (dotProduct_pos_of_isPosVec_nonneg_ne_zero huBarPos hy hyNe)
    linarith
  have huPos : IsPosVec u := hU.2 u hCone.2.1 hCone.2.2.2.2 huNe
  exact ⟨v, u, hvPos, huPos, hCone, hEq⟩

/-- **Lemma 3.ineff** (`\label{Le3.ineff}`, `manuscript_0419.tex:427-440`):
Under `\eqref{Vcon}` (`SatisfiesVcon P`) and `\eqref{Ucon}` (`SatisfiesUcon Q`),
`∂^s(T) ∩ (ℝ^m × (ℝ^s_+ \ {0})) = ∂^w(T) ∩ (ℝ^m × (ℝ^s_+ \ {0}))`. -/
theorem lemma3_ineff {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hU : SatisfiesUcon Q) :
    strongFrontier (pps X Y P Q) ∩
        {xy | IsNonnegVec xy.2 ∧ xy.2 ≠ 0} =
      weakFrontier (pps X Y P Q) ∩
        {xy | IsNonnegVec xy.2 ∧ xy.2 ≠ 0} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hS, hy, hyNe⟩
    exact ⟨strongFrontier_subset_weakFrontier (pps X Y P Q) hS, hy, hyNe⟩
  · rintro ⟨hW, hy, hyNe⟩
    refine ⟨⟨hW.1, fun ⟨x', y'⟩ hx' hy' hNe hx'T ↦ ?_⟩, hy, hyNe⟩
    obtain ⟨v, u, hvPos, huPos, hCone, hEq⟩ :=
      exists_pos_separating_weights_of_mem_weakFrontier hX hV hU hy hyNe hW
    have hGe := coneDualValid_pps_le hCone hx'T
    have hStrict : v ⬝ᵥ x' - u ⬝ᵥ y' < v ⬝ᵥ x - u ⬝ᵥ y := by
      have hvLe : v ⬝ᵥ x' ≤ v ⬝ᵥ x :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le
      have huLe : u ⬝ᵥ y ≤ u ⬝ᵥ y' :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le
      rcases hNe with hNex | hNey
      · have hex : ∃ i, x' i < x i := by
          by_contra hAll; push Not at hAll
          exact hNex (funext fun i ↦ le_antisymm (hx' i) (hAll i))
        obtain ⟨i₀, hi₀⟩ := hex
        have hvLt : v ⬝ᵥ x' < v ⬝ᵥ x :=
          Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hx' i) (hvPos i).le)
            ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hi₀ (hvPos i₀)⟩
        linarith
      · have hex : ∃ r, y r < y' r := by
          by_contra hAll; push Not at hAll
          exact hNey (funext fun r ↦ le_antisymm (hAll r) (hy' r))
        obtain ⟨r₀, hr₀⟩ := hex
        have huLt : u ⬝ᵥ y < u ⬝ᵥ y' :=
          Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (hy' r) (huPos r).le)
            ⟨r₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hr₀ (huPos r₀)⟩
        linarith
    linarith

/-- Specialization of `lemma3_ineff` to strictly positive DMU inputs `X j > 0`. -/
lemma lemma3_ineff_of_pos {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsPosVec (X j)) (hV : SatisfiesVcon P) (hU : SatisfiesUcon Q) :
    strongFrontier (pps X Y P Q) ∩ {xy | IsNonnegVec xy.2 ∧ xy.2 ≠ 0} =
      weakFrontier (pps X Y P Q) ∩ {xy | IsNonnegVec xy.2 ∧ xy.2 ≠ 0} :=
  lemma3_ineff (fun j ↦ ⟨(hX j).to_isNonnegVec, (hX j).ne_zero⟩) hV hU

end Lemma3Ineff

section Case1VconNonemptyCounterexample

private def ce1X : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
private def ce1Y : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
private def ce1P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
private def ce1Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-1]]

private lemma ce1P_satisfiesVcon : SatisfiesVcon ce1P := by
  intro v hv hvP
  right
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h0 := hv 0
  have h1 := hvP 0
  have hp : (ce1Pᵀ *ᵥ v) 0 = v 0 := by simp [ce1P, Matrix.mulVec, dotProduct]
  rw [Pi.zero_apply]
  exact le_antisymm (by linarith) h0

private lemma ce1P_not_satisfiesVconNonempty : ¬ SatisfiesVconNonempty ce1P := by
  rintro ⟨v, hv, hvP, hne⟩
  rcases ce1P_satisfiesVcon v hv hvP with hPos | rfl
  · have h1 := hvP 0
    have hp : (ce1Pᵀ *ᵥ v) 0 = v 0 := by simp [ce1P, Matrix.mulVec, dotProduct]
    linarith [hPos 0]
  · exact hne rfl

private lemma ce1Q_satisfiesUcon : SatisfiesUcon ce1Q := by
  refine ⟨⟨![1], fun r ↦ by fin_cases r; norm_num, fun b ↦ by
      fin_cases b; simp [ce1Q, Matrix.mulVec, dotProduct], fun h ↦ by
      have := congrFun h 0; norm_num at this⟩,
    fun u hu _ hne r ↦ ?_⟩
  have hr : r = 0 := Subsingleton.elim r 0
  subst hr
  exact lt_of_le_of_ne (hu 0) fun h0 ↦ hne (funext fun r' ↦ by
    have : r' = 0 := Subsingleton.elim r' 0; subst this; exact h0.symm)

private lemma ce1_pps_eq_univ : pps ce1X ce1Y ce1P ce1Q = Set.univ := by
  ext ⟨x, y⟩
  simp only [Set.mem_univ, iff_true, mem_pps_iff]
  let lam0 := max 0 (y 0)
  let alp0 := max 0 (lam0 - x 0)
  refine ⟨![lam0], ![alp0], ![0], fun j ↦ by fin_cases j; exact le_max_left _ _,
    fun a ↦ by fin_cases a; exact le_max_left _ _, fun b ↦ by fin_cases b; exact le_rfl,
    fun i ↦ ?_, fun r ↦ ?_⟩
  · fin_cases i
    have hx : lam0 - alp0 ≤ x 0 := by linarith [le_max_right 0 (lam0 - x 0)]
    simpa [ce1X, ce1P, Matrix.mulVec, dotProduct, lam0, alp0] using hx
  · fin_cases r
    have hy : y 0 ≤ lam0 := le_max_right 0 (y 0)
    simp [ce1Y, ce1Q, Matrix.mulVec, dotProduct, hy]

/-- Counterexample (`\eqref{Vcon}` missing nonemptiness, `manuscript_0419.tex:431`):
Even on `1 × 1` positive data `X = [1], Y = [1]`, matrices `P = [1], Q = [-1]` satisfy literal
`\eqref{Vcon}` (`SatisfiesVcon`) and `\eqref{Ucon}` (`SatisfiesUcon`), yet `T = ℝ × ℝ` and
`∂^s(T) = ∂^w(T) = ∅`, refuting literal Lemma 3 (`CompDm`) and Theorem 4 without
`\eqref{VconNonempty}`. -/
theorem not_lemma3_without_VconNonempty :
    ∃ (n m s p q : ℕ) (_ : NeZero n) (_ : NeZero m) (_ : NeZero s)
      (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
      (x : Fin m → ℝ) (y : Fin s → ℝ),
      (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      SatisfiesVcon P ∧ SatisfiesUcon Q ∧ ¬ SatisfiesVconNonempty P ∧
      (x, y) ∈ posDomain X Y P Q ∧
      strongFrontier (pps X Y P Q) = ∅ ∧
      (∀ i : Fin m, ¬ BddAbove {delta : ℝ |
        (x - (delta * x i) • Pi.single i 1, y) ∈ pps X Y P Q}) := by
  refine ⟨1, 1, 1, 1, 1, inferInstance, inferInstance, inferInstance,
    ce1X, ce1Y, ce1P, ce1Q, ![1], ![1], ?_, ce1P_satisfiesVcon, ce1Q_satisfiesUcon,
    ce1P_not_satisfiesVconNonempty, ?_, ?_, ?_⟩
  · intro j; fin_cases j; exact ⟨fun i ↦ by fin_cases i; norm_num [ce1X],
      fun r ↦ by fin_cases r; norm_num [ce1Y]⟩
  · refine ⟨?_, fun i ↦ by fin_cases i; norm_num, fun r ↦ by fin_cases r; norm_num⟩
    rw [ce1_pps_eq_univ]; trivial
  · ext xy; simp only [Set.mem_empty_iff_false, iff_false, mem_strongFrontier_iff, not_and]
    intro _ hS
    refine hS (xy.1 - 1, xy.2) (fun i ↦ by simp) (fun r ↦ le_rfl) ?_ ?_
    · left; intro hEq; have h0 := congrFun hEq 0
      simp only [Pi.sub_apply, Pi.one_apply] at h0; linarith
    · rw [ce1_pps_eq_univ]; trivial
  · intro i ⟨M, hM⟩
    have hIn : (![1] - ((M + 1) * (![1] : Fin 1 → ℝ) i) • Pi.single i 1, ![1]) ∈
        pps ce1X ce1Y ce1P ce1Q := by rw [ce1_pps_eq_univ]; trivial
    have hLe : M + 1 ≤ M := by
      have := hM hIn
      simpa using this
    linarith

/-- Counterexample showing `F_S` collapses to `0` (`sSup ∅ = 0`) under literal `\eqref{Vcon}` and
`\eqref{Ucon}` without `VconNonempty`, refuting Theorem 4 (`\eqref{F_S}`) without nonemptiness. -/
theorem not_theorem4_without_VconNonempty :
    ∃ (n m s p q : ℕ) (_ : NeZero n) (_ : NeZero m) (_ : NeZero s)
      (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
      (x : Fin m → ℝ) (y : Fin s → ℝ),
      (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      SatisfiesVcon P ∧ SatisfiesUcon Q ∧
      (x, y) ∈ posDomain X Y P Q ∧
      F_S X Y P Q x y = 0 := by
  refine ⟨1, 1, 1, 1, 1, inferInstance, inferInstance, inferInstance,
    ce1X, ce1Y, ce1P, ce1Q, ![1], ![1], ?_, ce1P_satisfiesVcon, ce1Q_satisfiesUcon,
    ?_, ?_⟩
  · intro j; fin_cases j; exact ⟨fun i ↦ by fin_cases i; norm_num [ce1X],
      fun r ↦ by fin_cases r; norm_num [ce1Y]⟩
  · refine ⟨?_, fun i ↦ by fin_cases i; norm_num, fun r ↦ by fin_cases r; norm_num⟩
    rw [ce1_pps_eq_univ]; trivial
  · rw [F_S_def]
    have hEmpty : {val : ℝ | ∃ dMinus dPlus,
        FrontierSlackFeasible ce1X ce1Y ce1P ce1Q ![1] ![1] dMinus dPlus ∧
        val = gMinus ![1] dMinus * gPlus ![1] dPlus} = ∅ := by
      ext val
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨dM, dP, ⟨_, _, _, hAll⟩, _⟩
      refine hAll (![1] - dM - 1, ![1] + dP)
        (fun i ↦ by simp only [Pi.sub_apply, Pi.one_apply]; linarith) (fun r ↦ le_rfl) ?_ ?_
      · left; intro hEq; have h0 := congrFun hEq 0
        simp only [Pi.sub_apply, Pi.one_apply] at h0; linarith
      · rw [ce1_pps_eq_univ]; trivial
    rw [hEmpty, Real.sSup_empty]

end Case1VconNonemptyCounterexample

section RayOptimization

/-- Maximal fractional input contraction along coordinate `i`:
`max {δ | (x - δ • (x i • single i 1), y) ∈ T}`. -/
@[expose] noncomputable def rayMaxIn {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) : ℝ :=
  sSup {delta : ℝ | (x - (delta * x i) • Pi.single i 1, y) ∈ pps X Y P Q}

/-- Maximal fractional output expansion along coordinate `r`:
`max {δ | (x, y + δ • (y r • single r 1)) ∈ T}`. -/
@[expose] noncomputable def rayMaxOut {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) : ℝ :=
  sSup {delta : ℝ | (x, y + (delta * y r) • Pi.single r 1) ∈ pps X Y P Q}

/-- Unscaled input distance to the boundary along coordinate `i`:
`max {c | (x - c • single i 1, y) ∈ T}`. -/
@[expose] noncomputable def rayMaxInUnit {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (i : Fin m) : ℝ :=
  sSup {c : ℝ | (x - c • Pi.single i 1, y) ∈ pps X Y P Q}

/-- Unscaled output distance to the boundary along coordinate `r`:
`max {c | (x, y + c • single r 1) ∈ T}`. -/
@[expose] noncomputable def rayMaxOutUnit {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (r : Fin s) : ℝ :=
  sSup {c : ℝ | (x, y + c • Pi.single r 1) ∈ pps X Y P Q}

/-- Strong LP duality for the unscaled input ray problem `rayMaxInUnit`. -/
lemma rayMaxInUnit_eq_dual {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q) (i : Fin m) :
    (x - (rayMaxInUnit X Y P Q x y i) • Pi.single i 1, y) ∈ pps X Y P Q ∧
      ∃ (v : Fin m → ℝ) (u : Fin s → ℝ),
        ConeDualValid X Y P Q v u ∧ v i = 1 ∧
          rayMaxInUnit X Y P Q x y i = v ⬝ᵥ x - u ⬝ᵥ y ∧
          (∀ v' u', ConeDualValid X Y P Q v' u' → v' i = 1 →
            v ⬝ᵥ x - u ⬝ᵥ y ≤ v' ⬝ᵥ x - u' ⬝ᵥ y) := by
  let dIn : Fin m → ℝ := Pi.single i 1
  obtain ⟨lam₀, α₀, β₀, hlam₀, hα₀, hβ₀, hx₀, hy₀⟩ := hxT
  have hP0 : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (rayLPMatrix X Y P Q dIn 0) (rayLPRhs x y)
      (mkRayPrimal lam₀ α₀ β₀ 0) :=
    isUnrestrictedIneqPrimalFeasible_rayLP_mk hlam₀ hα₀ hβ₀
      (fun k ↦ by simpa [dIn] using hx₀ k) (fun r ↦ by simpa using hy₀ r)
  obtain ⟨v₀, hv₀Pos, hv₀P⟩ := exists_v_pos_of_vcon hV hVne
  let vScale : Fin m → ℝ := (1 / v₀ i) • v₀
  have hvScaleValid : ConeDualValid X Y P Q vScale 0 := by
    refine ⟨fun k ↦ mul_nonneg (div_nonneg zero_le_one (hv₀Pos i).le) (hv₀Pos k).le,
      fun _ ↦ le_rfl, fun j ↦ ?_, fun a ↦ ?_, fun b ↦ by simp⟩
    · simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (div_nonneg zero_le_one (hv₀Pos i).le) (hv₀Pos k).le) ((hX j) k)
    · rw [Matrix.mulVec_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (hv₀Pos i).le) (hv₀P a)
  have hNorm0 : vScale ⬝ᵥ dIn + (0 : Fin s → ℝ) ⬝ᵥ 0 = 1 := by
    classical
    simp [dIn, vScale, dotProduct, Pi.single_apply, (hv₀Pos i).ne']
  have hD0 := isUnrestrictedIneqDualFeasible_mkRayDual hvScaleValid hNorm0
  obtain ⟨wStar, zStar, hwOpt, hzOpt, hGap⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      ⟨_, hP0⟩ ⟨_, hD0⟩
  let cStar : ℝ := wStar (.inr (.inr (.inr ())))
  obtain ⟨hCone, hNorm, hObj⟩ := rayDual_extract (x := x) (y := y) hzOpt.1
  let vStar : Fin m → ℝ := fun k ↦ zStar (.inl k)
  let uStar : Fin s → ℝ := fun r ↦ zStar (.inr (.inl r))
  have hvi1 : vStar i = 1 := by
    classical
    simpa [dIn, dotProduct, Pi.single_apply, vStar] using hNorm
  have hcEqVu : cStar = vStar ⬝ᵥ x - uStar ⬝ᵥ y := by
    have hCost : rayLPCost ⬝ᵥ wStar = -cStar := rayLPCost_dot_eq_neg wStar
    linarith [hCost, hObj, hGap]
  have hcIsLub : IsLUB {c : ℝ | (x - c • Pi.single i 1, y) ∈ pps X Y P Q} cStar := by
    refine IsGreatest.isLUB ⟨?_, ?_⟩
    · have hIn := mem_pps_of_isUnrestrictedIneqPrimalFeasible_rayLP hwOpt.1
      simpa [dIn, cStar] using hIn
    · rintro c ⟨lam, α, β, hlam, hα, hβ, hxL, hyL⟩
      have hPc := isUnrestrictedIneqPrimalFeasible_rayLP_mk (dIn := dIn) (dOut := 0)
        hlam hα hβ (fun k ↦ by simpa [dIn] using hxL k) (fun r ↦ by simpa using hyL r)
      have hLe := hwOpt.le_dotProduct hPc
      rw [rayLPCost_dot_mkRayPrimal] at hLe
      have hCost : rayLPCost ⬝ᵥ wStar = -cStar := rayLPCost_dot_eq_neg wStar
      linarith
  have hSupEq : rayMaxInUnit X Y P Q x y i = cStar := by
    rw [rayMaxInUnit]
    exact hcIsLub.csSup_eq ⟨cStar, by
      simpa [Set.mem_ofPred_eq, dIn, cStar] using
        mem_pps_of_isUnrestrictedIneqPrimalFeasible_rayLP hwOpt.1⟩
  rw [hSupEq]
  refine ⟨by simpa [dIn, cStar] using mem_pps_of_isUnrestrictedIneqPrimalFeasible_rayLP hwOpt.1,
    vStar, uStar, hCone, hvi1, hcEqVu, fun v' u' hv' hvi' ↦ ?_⟩
  have hNorm' : v' ⬝ᵥ dIn + u' ⬝ᵥ 0 = 1 := by
    classical
    simp [dIn, dotProduct, Pi.single_apply, hvi']
  have hD' := isUnrestrictedIneqDualFeasible_mkRayDual (dIn := dIn) (dOut := 0) hv' hNorm'
  have hLe := hzOpt.dotProduct_le hD'
  rw [hObj, rayLPRhs_dot_mkRayDual] at hLe
  linarith

/-- Strong LP duality for the unscaled output ray problem `rayMaxOutUnit`. -/
lemma rayMaxOutUnit_eq_dual {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q) (r : Fin s) :
    (x, y + (rayMaxOutUnit X Y P Q x y r) • Pi.single r 1) ∈ pps X Y P Q ∧
      ∃ (v : Fin m → ℝ) (u : Fin s → ℝ),
        ConeDualValid X Y P Q v u ∧ u r = 1 ∧
          rayMaxOutUnit X Y P Q x y r = v ⬝ᵥ x - u ⬝ᵥ y ∧
          (∀ v' u', ConeDualValid X Y P Q v' u' → u' r = 1 →
            v ⬝ᵥ x - u ⬝ᵥ y ≤ v' ⬝ᵥ x - u' ⬝ᵥ y) := by
  let dOut : Fin s → ℝ := Pi.single r 1
  obtain ⟨lam₀, α₀, β₀, hlam₀, hα₀, hβ₀, hx₀, hy₀⟩ := hxT
  have hP0 : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (rayLPMatrix X Y P Q 0 dOut) (rayLPRhs x y)
      (mkRayPrimal lam₀ α₀ β₀ 0) :=
    isUnrestrictedIneqPrimalFeasible_rayLP_mk hlam₀ hα₀ hβ₀
      (fun k ↦ by simpa using hx₀ k) (fun r' ↦ by simpa [dOut] using hy₀ r')
  obtain ⟨v₀, hv₀Pos, hv₀P⟩ := exists_v_pos_of_vcon hV hVne
  obtain ⟨u₀, hu₀Pos, hu₀Q⟩ := exists_u_pos_of_ucon hU
  let uScale : Fin s → ℝ := (1 / u₀ r) • u₀
  let M : ℝ := ∑ j : Fin n, |uScale ⬝ᵥ Y j| / (v₀ ⬝ᵥ X j)
  have hMNonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦
    div_nonneg (abs_nonneg _) (dotProduct_pos_of_isPosVec_nonneg_ne_zero hv₀Pos
      (hX j).1 (hX j).2).le
  let vScale : Fin m → ℝ := M • v₀
  have hvScaleValid : ConeDualValid X Y P Q vScale uScale := by
    refine ⟨fun k ↦ mul_nonneg hMNonneg (hv₀Pos k).le,
      fun l ↦ mul_nonneg (div_nonneg zero_le_one (hu₀Pos r).le) (hu₀Pos l).le,
      fun j ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
    · have hvxPos : 0 < v₀ ⬝ᵥ X j :=
        dotProduct_pos_of_isPosVec_nonneg_ne_zero hv₀Pos (hX j).1 (hX j).2
      have hTermLe : |uScale ⬝ᵥ Y j| / (v₀ ⬝ᵥ X j) ≤ M :=
        Finset.single_le_sum (f := fun j' ↦ |uScale ⬝ᵥ Y j'| / (v₀ ⬝ᵥ X j'))
          (fun j' _ ↦ div_nonneg (abs_nonneg _)
            (dotProduct_pos_of_isPosVec_nonneg_ne_zero hv₀Pos (hX j').1 (hX j').2).le)
          (Finset.mem_univ j)
      have hMul : |uScale ⬝ᵥ Y j| ≤ M * (v₀ ⬝ᵥ X j) :=
        (div_le_iff₀ hvxPos).mp hTermLe
      have hDot : vScale ⬝ᵥ X j = M * (v₀ ⬝ᵥ X j) := by
        simp [vScale, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hDot]
      exact (le_abs_self _).trans hMul
    · rw [Matrix.mulVec_smul]
      exact mul_nonpos_of_nonneg_of_nonpos hMNonneg (hv₀P a)
    · rw [Matrix.mulVec_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (hu₀Pos r).le) (hu₀Q b)
  have hNorm0 : vScale ⬝ᵥ 0 + uScale ⬝ᵥ dOut = 1 := by
    classical
    simp [dOut, uScale, dotProduct, Pi.single_apply, (hu₀Pos r).ne']
  have hD0 := isUnrestrictedIneqDualFeasible_mkRayDual hvScaleValid hNorm0
  obtain ⟨wStar, zStar, hwOpt, hzOpt, hGap⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      ⟨_, hP0⟩ ⟨_, hD0⟩
  let cStar : ℝ := wStar (.inr (.inr (.inr ())))
  obtain ⟨hCone, hNorm, hObj⟩ := rayDual_extract (x := x) (y := y) hzOpt.1
  let vStar : Fin m → ℝ := fun k ↦ zStar (.inl k)
  let uStar : Fin s → ℝ := fun l ↦ zStar (.inr (.inl l))
  have hur1 : uStar r = 1 := by
    classical
    simpa [dOut, dotProduct, Pi.single_apply, uStar] using hNorm
  have hcEqVu : cStar = vStar ⬝ᵥ x - uStar ⬝ᵥ y := by
    have hCost : rayLPCost ⬝ᵥ wStar = -cStar := rayLPCost_dot_eq_neg wStar
    linarith [hCost, hObj, hGap]
  have hcIsLub : IsLUB {c : ℝ | (x, y + c • Pi.single r 1) ∈ pps X Y P Q} cStar := by
    refine IsGreatest.isLUB ⟨?_, ?_⟩
    · have hIn := mem_pps_of_isUnrestrictedIneqPrimalFeasible_rayLP hwOpt.1
      simpa [dOut, cStar] using hIn
    · rintro c ⟨lam, α, β, hlam, hα, hβ, hxL, hyL⟩
      have hPc := isUnrestrictedIneqPrimalFeasible_rayLP_mk (dIn := 0) (dOut := dOut)
        hlam hα hβ (fun k ↦ by simpa using hxL k) (fun r' ↦ by simpa [dOut] using hyL r')
      have hLe := hwOpt.le_dotProduct hPc
      rw [rayLPCost_dot_mkRayPrimal] at hLe
      have hCost : rayLPCost ⬝ᵥ wStar = -cStar := rayLPCost_dot_eq_neg wStar
      linarith
  have hSupEq : rayMaxOutUnit X Y P Q x y r = cStar := by
    rw [rayMaxOutUnit]
    exact hcIsLub.csSup_eq ⟨cStar, by
      simpa [Set.mem_ofPred_eq, dOut, cStar] using
        mem_pps_of_isUnrestrictedIneqPrimalFeasible_rayLP hwOpt.1⟩
  rw [hSupEq]
  refine ⟨by simpa [dOut, cStar] using mem_pps_of_isUnrestrictedIneqPrimalFeasible_rayLP hwOpt.1,
    vStar, uStar, hCone, hur1, hcEqVu, fun v' u' hv' hur' ↦ ?_⟩
  have hNorm' : v' ⬝ᵥ 0 + u' ⬝ᵥ dOut = 1 := by
    classical
    simp [dOut, dotProduct, Pi.single_apply, hur']
  have hD' := isUnrestrictedIneqDualFeasible_mkRayDual (dIn := 0) (dOut := dOut) hv' hNorm'
  have hLe := hzOpt.dotProduct_le hD'
  rw [hObj, rayLPRhs_dot_mkRayDual] at hLe
  linarith

/-- Scaling relation between `rayMaxIn` and `rayMaxInUnit` whenever `0 < x i`. -/
lemma rayMaxIn_eq_rayMaxInUnit_div {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    {i : Fin m} (hxi : 0 < x i) :
    rayMaxIn X Y P Q x y i = rayMaxInUnit X Y P Q x y i / x i := by
  obtain ⟨hInT, v, u, hCone, hvi, _, _⟩ := rayMaxInUnit_eq_dual hX hV hVne hxT i
  have hLub : IsLUB {delta : ℝ | (x - (delta * x i) • Pi.single i 1, y) ∈ pps X Y P Q}
      (rayMaxInUnit X Y P Q x y i / x i) := by
    refine IsGreatest.isLUB ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, div_mul_cancel₀ _ hxi.ne']
      exact hInT
    · intro delta hdelta
      simp only [Set.mem_ofPred_eq] at hdelta
      rw [le_div_iff₀ hxi]
      have hLeVu := coneDualValid_pps_le hCone hdelta
      have hDot : v ⬝ᵥ (x - (delta * x i) • Pi.single i 1) =
          v ⬝ᵥ x - delta * x i := by
        classical
        simp [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_sub, Finset.sum_sub_distrib, hvi]
      rw [hDot] at hLeVu
      have hLe0 := coneDualValid_pps_le hCone hxT
      have hBase : rayMaxInUnit X Y P Q x y i = v ⬝ᵥ x - u ⬝ᵥ y := by
        obtain ⟨_, v', u', _, _, hEq', hMin'⟩ := rayMaxInUnit_eq_dual hX hV hVne hxT i
        have h1 : v' ⬝ᵥ x - u' ⬝ᵥ y ≤ v ⬝ᵥ x - u ⬝ᵥ y := hMin' v u hCone hvi
        have h2 : v ⬝ᵥ x - u ⬝ᵥ y ≤ rayMaxInUnit X Y P Q x y i := by
          have hDot1 : v ⬝ᵥ (x - rayMaxInUnit X Y P Q x y i • Pi.single i 1) =
              v ⬝ᵥ x - rayMaxInUnit X Y P Q x y i := by
            classical
            simp [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              mul_sub, Finset.sum_sub_distrib, hvi]
          linarith [coneDualValid_pps_le hCone hInT]
        linarith
      linarith
  rw [rayMaxIn]
  exact hLub.csSup_eq ⟨0, by simpa using hxT⟩

/-- Scaling relation between `rayMaxOut` and `rayMaxOutUnit` whenever `0 < y r`. -/
lemma rayMaxOut_eq_rayMaxOutUnit_div {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    {r : Fin s} (hyr : 0 < y r) :
    rayMaxOut X Y P Q x y r = rayMaxOutUnit X Y P Q x y r / y r := by
  obtain ⟨hOutT, v, u, hCone, hur, hEqVu, _⟩ := rayMaxOutUnit_eq_dual hX hV hVne hU hxT r
  have hLub : IsLUB {delta : ℝ | (x, y + (delta * y r) • Pi.single r 1) ∈ pps X Y P Q}
      (rayMaxOutUnit X Y P Q x y r / y r) := by
    refine IsGreatest.isLUB ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, div_mul_cancel₀ _ hyr.ne']
      exact hOutT
    · intro delta hdelta
      simp only [Set.mem_ofPred_eq] at hdelta
      rw [le_div_iff₀ hyr]
      have hLeVu := coneDualValid_pps_le hCone hdelta
      have hDot : u ⬝ᵥ (y + (delta * y r) • Pi.single r 1) =
          u ⬝ᵥ y + delta * y r := by
        classical
        simp [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_add, Finset.sum_add_distrib, hur]
      rw [hDot] at hLeVu
      linarith
  rw [rayMaxOut]
  exact hLub.csSup_eq ⟨0, by simpa using hxT⟩

/-- Attainment, nonnegativity, and strong-frontier membership for the maximal input ray
contraction `rayMaxIn X Y P Q x y i`. -/
lemma rayMaxIn_attained_and_mem_strongFrontier {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    (hy : IsNonnegVec y) (hyNe : y ≠ 0) {i : Fin m} (hxi : 0 < x i) :
    0 ≤ rayMaxIn X Y P Q x y i ∧
      (x - (rayMaxIn X Y P Q x y i * x i) • Pi.single i 1, y) ∈
        strongFrontier (pps X Y P Q) ∧
      ∀ delta : ℝ, (x - (delta * x i) • Pi.single i 1, y) ∈ pps X Y P Q →
        delta ≤ rayMaxIn X Y P Q x y i := by
  obtain ⟨hInT, v, u, hCone, hvi, hEqVu, _⟩ :=
    rayMaxInUnit_eq_dual (fun j ↦ (hX j).1) hV hVne hxT i
  have hDiv := rayMaxIn_eq_rayMaxInUnit_div (fun j ↦ (hX j).1) hV hVne hxT hxi
  have hUnitNonneg : 0 ≤ rayMaxInUnit X Y P Q x y i := by
    rw [hEqVu]
    exact sub_nonneg.mpr (coneDualValid_pps_le hCone hxT)
  have hNonneg : 0 ≤ rayMaxIn X Y P Q x y i := by
    rw [hDiv]; exact div_nonneg hUnitNonneg hxi.le
  have hPtIn : (x - (rayMaxIn X Y P Q x y i * x i) • Pi.single i 1, y) ∈ pps X Y P Q := by
    rwa [hDiv, div_mul_cancel₀ _ hxi.ne']
  have hWeak : (x - (rayMaxIn X Y P Q x y i * x i) • Pi.single i 1, y) ∈
      weakFrontier (pps X Y P Q) := by
    refine ⟨hPtIn, fun ⟨x', y'⟩ hx' hy' hx'T ↦ ?_⟩
    have hEps : 0 < (x i - rayMaxIn X Y P Q x y i * x i) - x' i := sub_pos.mpr (by
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] using hx' i)
    let c' := rayMaxInUnit X Y P Q x y i + ((x i - rayMaxIn X Y P Q x y i * x i) - x' i)
    have hc'In : (x - c' • Pi.single i 1, y) ∈ pps X Y P Q := by
      refine pps_mono hx'T (fun k ↦ ?_) (fun r ↦ (hy' r).le)
      by_cases hk : k = i
      · subst hk
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, c']
        rw [hDiv, div_mul_cancel₀ _ hxi.ne']
        linarith
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hk, mul_zero,
          sub_zero]
        exact (hx' k).le.trans (by
          simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hk])
    have hc'Le : c' ≤ v ⬝ᵥ x - u ⬝ᵥ y := by
      have h1 := coneDualValid_pps_le hCone hc'In
      have hDot : v ⬝ᵥ (x - c' • Pi.single i 1) = v ⬝ᵥ x - c' := by
        classical
        simp [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_sub, Finset.sum_sub_distrib, hvi]
      rw [hDot] at h1
      linarith
    linarith [hEqVu]
  have hStrong : (x - (rayMaxIn X Y P Q x y i * x i) • Pi.single i 1, y) ∈
      strongFrontier (pps X Y P Q) := by
    have hMem : (x - (rayMaxIn X Y P Q x y i * x i) • Pi.single i 1, y) ∈
        weakFrontier (pps X Y P Q) ∩ {xy | IsNonnegVec xy.2 ∧ xy.2 ≠ 0} :=
      ⟨hWeak, hy, hyNe⟩
    rw [← lemma3_ineff hX hV hU] at hMem
    exact hMem.1
  refine ⟨hNonneg, hStrong, fun delta hdelta ↦ ?_⟩
  rw [hDiv, le_div_iff₀ hxi]
  have h1 := coneDualValid_pps_le hCone hdelta
  have hDot : v ⬝ᵥ (x - (delta * x i) • Pi.single i 1) = v ⬝ᵥ x - delta * x i := by
    classical
    simp [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_sub, Finset.sum_sub_distrib, hvi]
  rw [hDot] at h1
  linarith

/-- Attainment, nonnegativity, and strong-frontier membership for the maximal output ray
expansion `rayMaxOut X Y P Q x y r`. -/
lemma rayMaxOut_attained_and_mem_strongFrontier {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    (hy : IsNonnegVec y) {r : Fin s} (hyr : 0 < y r) :
    0 ≤ rayMaxOut X Y P Q x y r ∧
      (x, y + (rayMaxOut X Y P Q x y r * y r) • Pi.single r 1) ∈
        strongFrontier (pps X Y P Q) ∧
      ∀ delta : ℝ, (x, y + (delta * y r) • Pi.single r 1) ∈ pps X Y P Q →
        delta ≤ rayMaxOut X Y P Q x y r := by
  obtain ⟨hOutT, v, u, hCone, hur, hEqVu, _⟩ :=
    rayMaxOutUnit_eq_dual hX hV hVne hU hxT r
  have hDiv := rayMaxOut_eq_rayMaxOutUnit_div hX hV hVne hU hxT hyr
  have hUnitNonneg : 0 ≤ rayMaxOutUnit X Y P Q x y r := by
    rw [hEqVu]
    exact sub_nonneg.mpr (coneDualValid_pps_le hCone hxT)
  have hNonneg : 0 ≤ rayMaxOut X Y P Q x y r := by
    rw [hDiv]; exact div_nonneg hUnitNonneg hyr.le
  have hPtIn : (x, y + (rayMaxOut X Y P Q x y r * y r) • Pi.single r 1) ∈ pps X Y P Q := by
    rwa [hDiv, div_mul_cancel₀ _ hyr.ne']
  have hWeak : (x, y + (rayMaxOut X Y P Q x y r * y r) • Pi.single r 1) ∈
      weakFrontier (pps X Y P Q) := by
    refine ⟨hPtIn, fun ⟨x', y'⟩ hx' hy' hx'T ↦ ?_⟩
    have hEps : 0 < y' r - (y r + rayMaxOut X Y P Q x y r * y r) := sub_pos.mpr (by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] using hy' r)
    let c' := rayMaxOutUnit X Y P Q x y r + (y' r - (y r + rayMaxOut X Y P Q x y r * y r))
    have hc'In : (x, y + c' • Pi.single r 1) ∈ pps X Y P Q := by
      refine pps_mono hx'T (fun k ↦ (hx' k).le) (fun l ↦ ?_)
      by_cases hl : l = r
      · subst hl
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, c']
        rw [hDiv, div_mul_cancel₀ _ hyr.ne']
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hl, mul_zero,
          add_zero]
        have hlt := hy' l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hl, mul_zero,
          add_zero] at hlt
        exact hlt.le
    have hc'Le : c' ≤ v ⬝ᵥ x - u ⬝ᵥ y := by
      have h1 := coneDualValid_pps_le hCone hc'In
      have hDot : u ⬝ᵥ (y + c' • Pi.single r 1) = u ⬝ᵥ y + c' := by
        classical
        simp [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_add, Finset.sum_add_distrib, hur]
      rw [hDot] at h1
      linarith
    linarith [hEqVu]
  have hyOutNonneg : IsNonnegVec (y + (rayMaxOut X Y P Q x y r * y r) • Pi.single r 1) := by
    intro l
    by_cases hl : l = r
    · subst hl
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      nlinarith [hy l]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hl, mul_zero,
        add_zero]
      exact hy l
  have hyOutNe : y + (rayMaxOut X Y P Q x y r * y r) • Pi.single r 1 ≠ 0 := by
    intro h0
    have hr0 := congrFun h0 r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Pi.zero_apply] at hr0
    nlinarith
  have hStrong : (x, y + (rayMaxOut X Y P Q x y r * y r) • Pi.single r 1) ∈
      strongFrontier (pps X Y P Q) := by
    have hMem : (x, y + (rayMaxOut X Y P Q x y r * y r) • Pi.single r 1) ∈
        weakFrontier (pps X Y P Q) ∩ {xy | IsNonnegVec xy.2 ∧ xy.2 ≠ 0} :=
      ⟨hWeak, hyOutNonneg, hyOutNe⟩
    rw [← lemma3_ineff hX hV hU] at hMem
    exact hMem.1
  refine ⟨hNonneg, hStrong, fun delta hdelta ↦ ?_⟩
  rw [hDiv, le_div_iff₀ hyr]
  have h1 := coneDualValid_pps_le hCone hdelta
  have hDot : u ⬝ᵥ (y + (delta * y r) • Pi.single r 1) = u ⬝ᵥ y + delta * y r := by
    classical
    simp [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_add, Finset.sum_add_distrib, hur]
  rw [hDot] at h1
  linarith

end RayOptimization

end Papers.arxiv_2404_14820
