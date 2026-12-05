module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Su, Yongjiao Li, Zhu Cao, "Gait-Based
   Privacy Protection for Smart Wearable Devices", arXiv:2402.15797v1,
   https://arxiv.org/abs/2402.15797v1, DOI: https://doi.org/10.1109/JIOT.2023.3296650. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Stochastic Orthogonal Transformation (SOT) Scheme, Algorithm 1, and IND-CPA Refutation

This module formalizes:

1. **Biological template distance & inner-product lifting** (Section III.C, Eqs. (28)–(30),
   `main.tex:280-294`): `templateDist`, `expandRef`, `expandIdf`, and
   `inner_expandRef_expandIdf`.
2. **Single- and multi-parameter SOT encryption and matching** (Section III.C, Eqs. (31)–(35),
   Remark, and Section IV.A Eq. (38), `main.tex:298-334,483-489`): `insertAt`, `sotExtendRef`,
   `sotExtendIdf`, `sotEncrypt`, `sot_inner_encrypted`, `sot_match_iff`,
   `sotEncrypt_apply_last`, and `sotMulti_inner_encrypted`.
3. **Algorithm 1 (SOT preprocessing for BBE)** (Section III.D, Algorithm 1,
   `main.tex:422-445`): `algo1Preprocess`, `algo1_inner_eq_zero_iff`, and
   `algo1_sot_encrypted_inner_eq_zero_iff`.
4. **Section IV.A IND-CPA security experiment (Definition 1) and refutation**
   (`main.tex:454-496`): formalizes the 5-step CPA experiment with oracle access to
   `Enc_sk(·)` (`SOTCPAAdversary`, `sotCPAGame`, `SOTIndCPASecureFixedPos`,
   `SOTIndCPASecureRandomPos`) and proves unconditionally under standard Lean axioms that SOT is
   **not** IND-CPA secure under either Section III.C's secret-key position `p`
   (`not_sotIndCPASecure_fixedPos`, constant guessing advantage `1/2`) or Section IV.A's fresh
   uniform position `p` per encryption (`not_sotIndCPASecure_randomPos`, guessing advantage
   `≥ 1 / (2 * (n + 3))`), using a single-query collinearity adversary
   (`sotCollinearityAdversary`). Also verifies the literal ciphertext-equality collision
   calculation of `main.tex:491` (`sot_collision_prob_eq`,
   `sot_collision_prob_benchmark_bounds`) and provides a concrete joint non-vacuity witness
   (`sot_refutation_nonvacuity`).
-/

public section

namespace Papers.arxiv_2402_15797

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### Biological Template Distance & Lifting (Eqs. (28)–(30)) -/

/-- The biological template distance `D(x, y) = ‖x - y‖₂²` between two gait templates
`x, y ∈ ℝⁿ` (`main.tex:280-284`). -/
noncomputable def templateDist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - y‖ ^ 2

/-- Coordinate expansion `D(x, y) = ∑_{i=1}^n (x_i - y_i)²` (`main.tex:282`). -/
theorem templateDist_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    templateDist x y = ∑ i : Fin n, (x i - y i) ^ 2 := by
  rw [templateDist, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Biological template distance is nonnegative. -/
theorem templateDist_nonneg {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ templateDist x y :=
  sq_nonneg _

/-- Reference expansion `x' = (x₁, …, xₙ, 1, ∑ xᵢ²) ∈ ℝ^{n+2}` (Eq. (29), `main.tex:287`). -/
noncomputable def expandRef {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (fun i : Fin (n + 2) =>
    if h : i.val < n then x ⟨i.val, h⟩
    else if i.val = n then 1
    else ∑ j : Fin n, (x j) ^ 2)

/-- Identification expansion `y' = (-2y₁, …, -2yₙ, ∑ yᵢ², 1) ∈ ℝ^{n+2}`
(Eq. (30), `main.tex:288`). -/
noncomputable def expandIdf {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (fun i : Fin (n + 2) =>
    if h : i.val < n then -2 * y ⟨i.val, h⟩
    else if i.val = n then ∑ j : Fin n, (y j) ^ 2
    else 1)

/-- Coordinate formula for `expandRef` on the first `n` coordinates. -/
@[simp] theorem expandRef_cast {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    expandRef x ⟨i.val, by omega⟩ = x i := by
  simp [expandRef, i.isLt]

/-- Coordinate formula for `expandRef` at index `n` (the constant entry `1`). -/
@[simp] theorem expandRef_entry_n {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    expandRef x ⟨n, by omega⟩ = 1 := by
  simp [expandRef]

/-- Coordinate formula for `expandRef` at index `n + 1` (the squared norm entry). -/
@[simp] theorem expandRef_entry_n_succ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    expandRef x ⟨n + 1, by omega⟩ = ∑ j : Fin n, (x j) ^ 2 := by
  simp [expandRef]

/-- Coordinate formula for `expandIdf` on the first `n` coordinates. -/
@[simp] theorem expandIdf_cast {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    expandIdf y ⟨i.val, by omega⟩ = -2 * y i := by
  simp [expandIdf, i.isLt]

/-- Coordinate formula for `expandIdf` at index `n` (the squared norm entry). -/
@[simp] theorem expandIdf_entry_n {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    expandIdf y ⟨n, by omega⟩ = ∑ j : Fin n, (y j) ^ 2 := by
  simp [expandIdf]

/-- Coordinate formula for `expandIdf` at index `n + 1` (the constant entry `1`). -/
@[simp] theorem expandIdf_entry_n_succ {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    expandIdf y ⟨n + 1, by omega⟩ = 1 := by
  simp [expandIdf]

/-- Inner-product identity `⟨x', y'⟩ = D(x, y)` (`main.tex:290-294`). -/
theorem inner_expandRef_expandIdf {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪expandRef x, expandIdf y⟫ = templateDist x y := by
  rw [PiLp.inner_apply, templateDist_eq_sum]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin n,
      ⟪expandRef x (Fin.castSucc (Fin.castSucc i)),
        expandIdf y (Fin.castSucc (Fin.castSucc i))⟫ =
        -2 * x i * y i := by
    intro i
    change (expandIdf y ⟨i.val, by omega⟩) * (expandRef x ⟨i.val, by omega⟩) = -2 * x i * y i
    rw [expandIdf_cast, expandRef_cast]
    ring
  have hn : ⟪expandRef x (Fin.castSucc (Fin.last n)),
      expandIdf y (Fin.castSucc (Fin.last n))⟫ = ∑ j : Fin n, (y j) ^ 2 := by
    change (expandIdf y ⟨n, by omega⟩) * (expandRef x ⟨n, by omega⟩) = ∑ j : Fin n, (y j) ^ 2
    rw [expandIdf_entry_n, expandRef_entry_n, mul_one]
  have hn1 : ⟪expandRef x (Fin.last (n + 1)), expandIdf y (Fin.last (n + 1))⟫ =
      ∑ j : Fin n, (x j) ^ 2 := by
    change (expandIdf y ⟨n + 1, by omega⟩) * (expandRef x ⟨n + 1, by omega⟩) =
      ∑ j : Fin n, (x j) ^ 2
    rw [expandIdf_entry_n_succ, expandRef_entry_n_succ, one_mul]
  simp_rw [hcast]
  rw [hn, hn1]
  have hexp : ∑ i : Fin n, (x i - y i) ^ 2 =
      (∑ i : Fin n, -2 * x i * y i) + (∑ i : Fin n, (y i) ^ 2) + ∑ i : Fin n, (x i) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exact hexp.symm

/-! ### Position Insertion & SOT Encryption (Eqs. (31)–(35), Eq. (38)) -/

/-- Insert scalar `c` at position `p : Fin (m + 1)` into `v : EuclideanSpace ℝ (Fin m)`. -/
noncomputable def insertAt {m : ℕ} (p : Fin (m + 1)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (p.insertNth c v.ofLp)

/-- Evaluating `insertAt p c v` at the insertion index `p` yields `c`. -/
@[simp] theorem insertAt_apply_same {m : ℕ} (p : Fin (m + 1)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    insertAt p c v p = c := by
  simp [insertAt]

/-- Evaluating `insertAt p c v` at `p.succAbove j` recovers `v j`. -/
@[simp] theorem insertAt_apply_succAbove {m : ℕ} (p : Fin (m + 1)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    insertAt p c v (p.succAbove j) = v j := by
  simp [insertAt]

/-- Inner product of two vectors with constants inserted at the same position `p`. -/
theorem inner_insertAt {m : ℕ} (p : Fin (m + 1)) (a b : ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪insertAt p a u, insertAt p b v⟫ = ⟪u, v⟫ + a * b := by
  rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ p, PiLp.inner_apply]
  simp only [insertAt_apply_same, insertAt_apply_succAbove, RCLike.inner_apply, conj_trivial]
  ring

/-- Extended reference template `t_ref'` obtained by inserting `a` at position `p` into
`expandRef t` (Eq. (31), `main.tex:298-305`). -/
noncomputable def sotExtendRef {n : ℕ} (p : Fin (n + 3)) (a : ℝ)
    (t : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 3)) :=
  insertAt p a (expandRef t)

/-- Extended identification template `t_idf'` obtained by inserting `b` at position `p` into
`expandIdf t` (Eq. (33), `main.tex:314-318`). -/
noncomputable def sotExtendIdf {n : ℕ} (p : Fin (n + 3)) (b : ℝ)
    (t : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 3)) :=
  insertAt p b (expandIdf t)

/-- Verification of Eq. (31) (`p = n + 3`, 0-indexed `Fin.last (n + 2)`): `a` is appended at the
end of `expandRef t`. -/
theorem sotExtendRef_last_end {n : ℕ} (a : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    sotExtendRef (Fin.last (n + 2)) a t (Fin.last (n + 2)) = a ∧
      ∀ j : Fin (n + 2), sotExtendRef (Fin.last (n + 2)) a t (Fin.castSucc j) = expandRef t j := by
  refine ⟨insertAt_apply_same _ _ _, fun j => ?_⟩
  rw [sotExtendRef, ← Fin.succAbove_last]
  exact insertAt_apply_succAbove (Fin.last (n + 2)) a (expandRef t) j

/-- Verification of the `p = 1` example (`main.tex:305`, 0-indexed `0`): `a` is prepended at
index `0`. -/
theorem sotExtendRef_zero_front {n : ℕ} (a : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    sotExtendRef 0 a t 0 = a ∧
      ∀ j : Fin (n + 2), sotExtendRef 0 a t j.succ = expandRef t j := by
  refine ⟨insertAt_apply_same _ _ _, fun j => ?_⟩
  rw [sotExtendRef, ← Fin.succAbove_zero]
  exact insertAt_apply_succAbove (0 : Fin (n + 3)) a (expandRef t) j

/-- SOT linear encryption `t_enc = α * v × M` (row vector times orthogonal matrix `M`)
(Eqs. (32) & (34), `main.tex:309,322`). -/
noncomputable def sotEncrypt {m : ℕ} (M : Matrix.orthogonalGroup (Fin m) ℝ) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j => α * (v.ofLp ᵥ* M.1) j)

/-- Coordinate formula for `sotEncrypt`. -/
@[simp] theorem sotEncrypt_apply {m : ℕ} (M : Matrix.orthogonalGroup (Fin m) ℝ) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    sotEncrypt M α v j = α * ∑ i : Fin m, v i * M.1 i j := by
  simp [sotEncrypt, Matrix.vecMul, dotProduct]

/-- Inner-product scaling property of `sotEncrypt` for any orthogonal matrix `M ∈ O(m)`. -/
theorem inner_sotEncrypt {m : ℕ} (M : Matrix.orthogonalGroup (Fin m) ℝ) (α₁ α₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪sotEncrypt M α₁ u, sotEncrypt M α₂ v⟫ = (α₁ * α₂) * ⟪u, v⟫ := by
  have hM : M.1 * M.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M.1)).mp M.2
  have hdot : (u.ofLp ᵥ* M.1) ⬝ᵥ (v.ofLp ᵥ* M.1) = u.ofLp ⬝ᵥ v.ofLp := by
    calc (u.ofLp ᵥ* M.1) ⬝ᵥ (v.ofLp ᵥ* M.1)
        = (u.ofLp ᵥ* M.1) ⬝ᵥ (M.1ᵀ *ᵥ v.ofLp) := by rw [Matrix.mulVec_transpose]
      _ = u.ofLp ⬝ᵥ (M.1 *ᵥ (M.1ᵀ *ᵥ v.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = u.ofLp ⬝ᵥ ((M.1 * M.1ᵀ) *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = u.ofLp ⬝ᵥ v.ofLp := by rw [hM, Matrix.one_mulVec]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hlhs : ∑ j : Fin m, ⟪sotEncrypt M α₁ u j, sotEncrypt M α₂ v j⟫ =
      (α₁ * α₂) * ((u.ofLp ᵥ* M.1) ⬝ᵥ (v.ofLp ᵥ* M.1)) := by
    simp only [sotEncrypt, RCLike.inner_apply, conj_trivial, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hrhs : ∑ j : Fin m, ⟪u j, v j⟫ = u.ofLp ⬝ᵥ v.ofLp := by
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hlhs, hdot, hrhs]

/-- Norm scaling of `sotEncrypt`: `‖sotEncrypt M α v‖ = |α| * ‖v‖`. -/
theorem norm_sotEncrypt {m : ℕ} (M : Matrix.orthogonalGroup (Fin m) ℝ) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖sotEncrypt M α v‖ = |α| * ‖v‖ := by
  have hsq : ‖sotEncrypt M α v‖ ^ 2 = (|α| * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sotEncrypt, real_inner_self_eq_norm_sq, mul_pow, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq

/-- SOT identification inner-product identity (generalizing Eq. (35), `main.tex:328`):
`⟨α₁ t_ref' M, α₂ t_idf' M⟩ = α₁ α₂ (D + a b)` for arbitrary insertion position `p`. -/
theorem sot_inner_encrypted {n : ℕ} (M : Matrix.orthogonalGroup (Fin (n + 3)) ℝ)
    (p : Fin (n + 3)) (α₁ α₂ a b : ℝ) (tRef tIdf : EuclideanSpace ℝ (Fin n)) :
    ⟪sotEncrypt M α₁ (sotExtendRef p a tRef), sotEncrypt M α₂ (sotExtendIdf p b tIdf)⟫ =
      (α₁ * α₂) * (templateDist tRef tIdf + a * b) := by
  rw [inner_sotEncrypt, sotExtendRef, sotExtendIdf, inner_insertAt, inner_expandRef_expandIdf]

/-- Exact statement of Eq. (35) (`main.tex:328`) when both templates share scaling factor `α`. -/
theorem sot_inner_encrypted_same_alpha {n : ℕ} (M : Matrix.orthogonalGroup (Fin (n + 3)) ℝ)
    (p : Fin (n + 3)) (α a b : ℝ) (tRef tIdf : EuclideanSpace ℝ (Fin n)) :
    ⟪sotEncrypt M α (sotExtendRef p a tRef), sotEncrypt M α (sotExtendIdf p b tIdf)⟫ =
      α ^ 2 * (templateDist tRef tIdf + a * b) := by
  rw [sot_inner_encrypted, sq]

/-- SOT matching equivalence (`main.tex:331`): for positive scalars `α₁, α₂ > 0`, the encrypted
inner product is nonpositive iff `D(t_ref, t_idf) ≤ -a b`. -/
theorem sot_match_iff {n : ℕ} (M : Matrix.orthogonalGroup (Fin (n + 3)) ℝ)
    (p : Fin (n + 3)) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (a b : ℝ)
    (tRef tIdf : EuclideanSpace ℝ (Fin n)) :
    ⟪sotEncrypt M α₁ (sotExtendRef p a tRef), sotEncrypt M α₂ (sotExtendIdf p b tIdf)⟫ ≤ 0 ↔
      templateDist tRef tIdf ≤ -(a * b) := by
  rw [sot_inner_encrypted]
  have hpos : 0 < α₁ * α₂ := mul_pos hα₁ hα₂
  constructor
  · intro h
    have hle : templateDist tRef tIdf + a * b ≤ 0 := by nlinarith
    linarith
  · intro h
    have hle : templateDist tRef tIdf + a * b ≤ 0 := by linarith
    nlinarith

/-- Componentwise expansion Eq. (38) (`main.tex:485-487`) for `p = n + 3` (`Fin.last (n + 2)`). -/
theorem sotEncrypt_apply_last {n : ℕ} (M : Matrix.orthogonalGroup (Fin (n + 3)) ℝ)
    (α a : ℝ) (t : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 3)) :
    sotEncrypt M α (sotExtendRef (Fin.last (n + 2)) a t) j =
      α * (∑ k : Fin n, t k * M.1 ⟨k.val, by omega⟩ j) +
      α * M.1 ⟨n, by omega⟩ j +
      α * M.1 ⟨n + 1, by omega⟩ j * (∑ k : Fin n, (t k) ^ 2) +
      α * M.1 ⟨n + 2, by omega⟩ j * a := by
  rw [sotEncrypt_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlast : sotExtendRef (Fin.last (n + 2)) a t (Fin.last (n + 2)) = a :=
    (sotExtendRef_last_end a t).1
  have hprev : ∀ r : Fin (n + 2),
      sotExtendRef (Fin.last (n + 2)) a t (Fin.castSucc r) = expandRef t r :=
    (sotExtendRef_last_end a t).2
  have hk : ∀ k : Fin n,
      sotExtendRef (Fin.last (n + 2)) a t (Fin.castSucc (Fin.castSucc (Fin.castSucc k))) *
        M.1 (Fin.castSucc (Fin.castSucc (Fin.castSucc k))) j =
      t k * M.1 ⟨k.val, by omega⟩ j := by
    intro k
    rw [hprev]
    exact congrArg (· * M.1 ⟨k.val, by omega⟩ j) (expandRef_cast t k)
  have hn : sotExtendRef (Fin.last (n + 2)) a t (Fin.castSucc (Fin.castSucc (Fin.last n))) = 1 := by
    rw [hprev]
    exact expandRef_entry_n t
  have hn1 : sotExtendRef (Fin.last (n + 2)) a t (Fin.castSucc (Fin.last (n + 1))) =
      ∑ k : Fin n, (t k) ^ 2 := by
    rw [hprev]
    exact expandRef_entry_n_succ t
  simp_rw [hk]
  rw [hlast, hn, hn1]
  have hf1 : Fin.castSucc (Fin.castSucc (Fin.last n)) = (⟨n, by omega⟩ : Fin (n + 3)) := rfl
  have hf2 : Fin.castSucc (Fin.last (n + 1)) = (⟨n + 1, by omega⟩ : Fin (n + 3)) := rfl
  have hf3 : Fin.last (n + 2) = (⟨n + 2, by omega⟩ : Fin (n + 3)) := rfl
  rw [hf1, hf2, hf3]
  ring

/-! ### Multi-Parameter SOT Extension (Remark, `main.tex:333-334`) -/

/-- Extended reference template with `m` parameters `a₁, …, aₘ` placed at positions determined by
a secret permutation `π` of `Fin (n + 2 + m)` (Remark, `main.tex:333-334`). -/
noncomputable def sotMultiExtendRef {n m : ℕ} (π : Equiv.Perm (Fin (n + 2 + m)))
    (a : Fin m → ℝ) (t : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 2 + m)) :=
  WithLp.toLp 2 (fun j => Fin.append (expandRef t).ofLp a (π j))

/-- Extended identification template with `m` parameters `b₁, …, bₘ` placed at corresponding
positions under `π` (Remark, `main.tex:333-334`). -/
noncomputable def sotMultiExtendIdf {n m : ℕ} (π : Equiv.Perm (Fin (n + 2 + m)))
    (b : Fin m → ℝ) (t : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 2 + m)) :=
  WithLp.toLp 2 (fun j => Fin.append (expandIdf t).ofLp b (π j))

/-- Multi-parameter SOT inner-product identity (Remark, `main.tex:333-334`):
`⟨t_enc, t_enc'⟩ = α₁ α₂ (D + ∑_{k=1}^m a_k b_k)`. -/
theorem sotMulti_inner_encrypted {n m : ℕ}
    (M : Matrix.orthogonalGroup (Fin (n + 2 + m)) ℝ)
    (π : Equiv.Perm (Fin (n + 2 + m))) (α₁ α₂ : ℝ) (a b : Fin m → ℝ)
    (tRef tIdf : EuclideanSpace ℝ (Fin n)) :
    ⟪sotEncrypt M α₁ (sotMultiExtendRef π a tRef),
      sotEncrypt M α₂ (sotMultiExtendIdf π b tIdf)⟫ =
      (α₁ * α₂) * (templateDist tRef tIdf + ∑ k : Fin m, a k * b k) := by
  rw [inner_sotEncrypt]
  congr 1
  rw [PiLp.inner_apply, ← inner_expandRef_expandIdf, PiLp.inner_apply]
  have hperm :
      ∑ j : Fin (n + 2 + m),
        ⟪sotMultiExtendRef π a tRef j, sotMultiExtendIdf π b tIdf j⟫ =
      ∑ j : Fin (n + 2 + m),
        Fin.append (expandIdf tIdf).ofLp b j * Fin.append (expandRef tRef).ofLp a j := by
    refine Equiv.sum_comp π (fun j =>
      Fin.append (expandIdf tIdf).ofLp b j * Fin.append (expandRef tRef).ofLp a j)
  rw [hperm, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, RCLike.inner_apply, conj_trivial]
  congr 1
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ### Algorithm 1: SOT Preprocessing for BBE (`main.tex:422-445`) -/

/-- Algorithm 1 (`main.tex:422-445`): preprocess biometric templates `w, z ∈ ℝⁿ` with parameters
`a, b` so that the updated pair `(w', z')` is orthogonal whenever `d = D(w, z) + a b ≤ 0`. -/
noncomputable def algo1Preprocess {n : ℕ} (a b : ℝ) (w z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 3)) × EuclideanSpace ℝ (Fin (n + 3)) :=
  let wInit := sotExtendRef (Fin.last (n + 2)) a w
  let zInit := sotExtendIdf (Fin.last (n + 2)) b z
  if templateDist w z + a * b ≤ 0 then
    (wInit, sotExtendIdf (Fin.last (n + 2)) (-(templateDist w z) / a) z)
  else
    (wInit, zInit)

/-- When `a ≠ 0` and `d = D(w, z) + a b ≤ 0`, Algorithm 1 produces orthogonal vectors
`⟨w', z'⟩ = 0`. -/
theorem algo1_inner_eq_zero_of_le {n : ℕ} {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (w z : EuclideanSpace ℝ (Fin n)) (hd : templateDist w z + a * b ≤ 0) :
    ⟪(algo1Preprocess a b w z).1, (algo1Preprocess a b w z).2⟫ = 0 := by
  simp only [algo1Preprocess, hd, ↓reduceIte, sotExtendRef, sotExtendIdf, inner_insertAt,
    inner_expandRef_expandIdf]
  field_simp [ha]
  ring

/-- When `d = D(w, z) + a b > 0`, Algorithm 1 leaves `z` unchanged and `⟨w', z'⟩ = d > 0`. -/
theorem algo1_inner_eq_of_gt {n : ℕ} (a b : ℝ) (w z : EuclideanSpace ℝ (Fin n))
    (hd : 0 < templateDist w z + a * b) :
    ⟪(algo1Preprocess a b w z).1, (algo1Preprocess a b w z).2⟫ = templateDist w z + a * b := by
  have hnot : ¬ templateDist w z + a * b ≤ 0 := not_le.mpr hd
  simp only [algo1Preprocess, hnot, ↓reduceIte, sotExtendRef, sotExtendIdf, inner_insertAt,
    inner_expandRef_expandIdf]

/-- Exact characterization of Algorithm 1: for `a ≠ 0`, `⟨w', z'⟩ = 0 ↔ D(w, z) + a b ≤ 0`. -/
theorem algo1_inner_eq_zero_iff {n : ℕ} {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (w z : EuclideanSpace ℝ (Fin n)) :
    ⟪(algo1Preprocess a b w z).1, (algo1Preprocess a b w z).2⟫ = 0 ↔
      templateDist w z + a * b ≤ 0 := by
  constructor
  · intro h0
    by_contra hlt
    have hpos : 0 < templateDist w z + a * b := lt_of_not_ge hlt
    rw [algo1_inner_eq_of_gt a b w z hpos] at h0
    linarith
  · exact algo1_inner_eq_zero_of_le ha b w z

/-- After encrypting the Algorithm 1 outputs with SOT (`M ∈ O(n+3)`, `α₁, α₂ > 0`), the
encrypted templates are orthogonal iff `D(w, z) + a b ≤ 0` (`main.tex:420`). -/
theorem algo1_sot_encrypted_inner_eq_zero_iff {n : ℕ}
    (M : Matrix.orthogonalGroup (Fin (n + 3)) ℝ) {α₁ α₂ a : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (ha : a ≠ 0) (b : ℝ)
    (w z : EuclideanSpace ℝ (Fin n)) :
    ⟪sotEncrypt M α₁ (algo1Preprocess a b w z).1,
      sotEncrypt M α₂ (algo1Preprocess a b w z).2⟫ = 0 ↔
      templateDist w z + a * b ≤ 0 := by
  rw [inner_sotEncrypt, mul_eq_zero]
  have hα : α₁ * α₂ ≠ 0 := mul_ne_zero (ne_of_gt hα₁) (ne_of_gt hα₂)
  simp only [hα, false_or, algo1_inner_eq_zero_iff ha b w z]

/-! ### Section IV.A: SOT IND-CPA Experiment (Definition 1) & Refutation -/

/-- Secret key of the SOT scheme (`main.tex:298-324`): orthogonal matrix `M ∈ O(n+3)`, secret
insertion position `p : Fin (n + 3)`, and positive threshold constant `a > 0`. -/
@[ext] structure SOTKey (n : ℕ) where
  /-- Secret orthogonal encryption matrix `M ∈ O(n + 3)`. -/
  M : Matrix.orthogonalGroup (Fin (n + 3)) ℝ
  /-- Secret insertion position `p ∈ {0, …, n + 2}`. -/
  pos : Fin (n + 3)
  /-- Positive parameter `a > 0`. -/
  paramA : ℝ
  /-- Positivity of `paramA`. -/
  paramA_pos : 0 < paramA

/-- Positive scaling factor type `{α : ℝ // 0 < α}` for fresh per-encryption SOT randomness. -/
abbrev PosReal : Type := {α : ℝ // 0 < α}

/-- SOT encryption oracle under Section III.C (`main.tex:298-314`): secret key fixes `(M, p, a)`
and each encryption draws a fresh positive scalar `α` from `αDist`. -/
noncomputable def sotEncFixedPos {n : ℕ} (αDist : PMF PosReal) (sk : SOTKey n)
    (t : EuclideanSpace ℝ (Fin n)) : PMF (EuclideanSpace ℝ (Fin (n + 3))) :=
  αDist.map fun α => sotEncrypt sk.M α.1 (sotExtendRef sk.pos sk.paramA t)

/-- SOT encryption oracle under Section IV.A's stronger randomization reading (`main.tex:491`):
each encryption draws both a fresh uniform position `p ∈ Fin (n + 3)` and a fresh positive
scalar `α` from `αDist`. -/
noncomputable def sotEncRandomPos {n : ℕ} (αDist : PMF PosReal) (sk : SOTKey n)
    (t : EuclideanSpace ℝ (Fin n)) : PMF (EuclideanSpace ℝ (Fin (n + 3))) :=
  (PMF.uniformOfFintype (Fin (n + 3))).bind fun p =>
    αDist.map fun α => sotEncrypt sk.M α.1 (sotExtendRef p sk.paramA t)

/-- Oracle signature for adaptive encryption queries `Enc_sk(·)` on `n`-dimensional templates. -/
abbrev SOTOracleSpec (n : ℕ) : OracleSpec (EuclideanSpace ℝ (Fin n)) :=
  fun _ => EuclideanSpace ℝ (Fin (n + 3))

/-- An adaptive IND-CPA adversary against SOT (`main.tex:458-465`) with saved state `St`:
stage 1 queries `Enc_sk(·)` and outputs `(t₀, t₁, st)`; stage 2 receives `st` and the challenge
ciphertext `c*`, may continue querying `Enc_sk(·)`, and outputs its guess `B' : Bool`. -/
structure SOTCPAAdversary (n : ℕ) (St : Type) where
  /-- Step (2): query `Enc_sk(·)` and produce challenge templates `(t₀, t₁)` plus saved state. -/
  choose : OracleComp (SOTOracleSpec n)
    ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × St)
  /-- Step (4): given saved state and challenge ciphertext `c*`, query `Enc_sk(·)` and guess. -/
  guess : St → EuclideanSpace ℝ (Fin (n + 3)) → OracleComp (SOTOracleSpec n) Bool

/-- The 5-step IND-CPA experiment `CPA_A` of Section IV.A (`main.tex:458-465`) for any key
generator `keyDist` and encryption oracle `encOracle`:
(1) draw `sk ← keyDist`; (2) run `A.choose` with oracle `encOracle sk` to obtain `((t₀, t₁), st)`;
(3) sample uniform `B ← Bool` and compute `c* ← encOracle sk (if B then t₁ else t₀)`;
(4) run `A.guess st c*` with oracle `encOracle sk` to obtain `B'`; (5) return `B' == B`. -/
noncomputable def sotCPAGame {n : ℕ} {St : Type}
    (keyDist : PMF (SOTKey n))
    (encOracle : SOTKey n → EuclideanSpace ℝ (Fin n) → PMF (EuclideanSpace ℝ (Fin (n + 3))))
    (A : SOTCPAAdversary n St) : Game :=
  keyDist.bind fun sk =>
    (OracleComp.evalWith (encOracle sk) A.choose).bind fun ⟨⟨t₀, t₁⟩, st⟩ =>
      (PMF.uniformOfFintype Bool).bind fun b =>
        (encOracle sk (if b then t₁ else t₀)).bind fun ct =>
          (OracleComp.evalWith (encOracle sk) (A.guess st ct)).map fun b' => b' == b

/-- Definition 1 (`main.tex:469-472`) for SOT with fixed secret-key position `p`: the guessing
advantage `|Pr[CPA_A(λ) = 1] - 1/2|` is negligible for every admissible adversary family `A`. -/
def SOTIndCPASecureFixedPos (dim : ℕ → ℕ)
    (keyDist : ∀ l, PMF (SOTKey (dim l)))
    (αDist : ℕ → PMF PosReal)
    {St : ℕ → Type} (Admissible : (∀ l, SOTCPAAdversary (dim l) (St l)) → Prop) : Prop :=
  ∀ A, Admissible A →
    Negligible fun l =>
      Game.guessingAdvantage (sotCPAGame (keyDist l) (sotEncFixedPos (αDist l)) (A l))

/-- Definition 1 (`main.tex:469-472`) for SOT with fresh uniform position `p` per encryption. -/
def SOTIndCPASecureRandomPos (dim : ℕ → ℕ)
    (keyDist : ∀ l, PMF (SOTKey (dim l)))
    (αDist : ℕ → PMF PosReal)
    {St : ℕ → Type} (Admissible : (∀ l, SOTCPAAdversary (dim l) (St l)) → Prop) : Prop :=
  ∀ A, Admissible A →
    Negligible fun l =>
      Game.guessingAdvantage (sotCPAGame (keyDist l) (sotEncRandomPos (αDist l)) (A l))

/-! #### Geometric Collinearity Lemmas -/

/-- `expandRef t` is always nonzero (its `n`-th coordinate is `1`). -/
theorem expandRef_ne_zero {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) :
    expandRef t ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => v ⟨n, by omega⟩) h
  simp only [PiLp.zero_apply, expandRef_entry_n] at h1
  norm_num at h1

/-- `sotExtendRef p a t` is always nonzero because the `1`-entry of `expandRef t` survives
insertion. -/
theorem sotExtendRef_ne_zero {n : ℕ} (p : Fin (n + 3)) (a : ℝ)
    (t : EuclideanSpace ℝ (Fin n)) :
    sotExtendRef p a t ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => v (p.succAbove ⟨n, by omega⟩)) h
  simp only [PiLp.zero_apply, sotExtendRef, insertAt_apply_succAbove, expandRef_entry_n] at h1
  norm_num at h1

/-- Unit normalization `v / ‖v‖` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def unitNormalize {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (‖v‖⁻¹) • v

/-- Positive scaling commutes out of `unitNormalize`. -/
theorem unitNormalize_smul_pos {m : ℕ} {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin m)) :
    unitNormalize (c • v) = unitNormalize v := by
  simp only [unitNormalize, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv_rev, smul_smul]
  congr 1
  field_simp [ne_of_gt hc]

/-- `sotEncrypt M α v` is a positive scalar multiple of `sotEncrypt M 1 v`. -/
theorem sotEncrypt_eq_smul_one {m : ℕ} (M : Matrix.orthogonalGroup (Fin m) ℝ) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    sotEncrypt M α v = α • sotEncrypt M 1 v := by
  ext j
  simp [sotEncrypt]

/-- `sotEncrypt M 1` is linear in `v`. -/
private lemma sotEncrypt_one_smul {m : ℕ} (M : Matrix.orthogonalGroup (Fin m) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    sotEncrypt M 1 (c • v) = c • sotEncrypt M 1 v := by
  ext j
  simp only [sotEncrypt_apply, PiLp.smul_apply, smul_eq_mul, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- `sotEncrypt M 1` is injective because `M` is orthogonal (`M Mᵀ = 1`). -/
theorem sotEncrypt_one_injective {m : ℕ} (M : Matrix.orthogonalGroup (Fin m) ℝ) :
    Function.Injective (sotEncrypt M 1) := by
  intro u v huv
  have hlin : sotEncrypt M 1 (u - v) = sotEncrypt M 1 u - sotEncrypt M 1 v := by
    ext j
    simp only [sotEncrypt_apply, PiLp.sub_apply, one_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsub : ‖sotEncrypt M 1 (u - v)‖ = 0 := by
    rw [hlin, huv, sub_self, norm_zero]
  rw [norm_sotEncrypt, abs_one, one_mul, norm_eq_zero, sub_eq_zero] at hsub
  exact hsub

/-- **Fixed-position collinearity characterization**: for any orthogonal `M`, fixed position `p`,
and positive scalars `α₀, α₁ > 0`, the unit-normalized SOT ciphertexts of `t₀` and `t₁` are
equal if and only if `t₀ = t₁`. -/
theorem unitNormalize_sotEncrypt_eq_iff {n : ℕ}
    (M : Matrix.orthogonalGroup (Fin (n + 3)) ℝ) (p : Fin (n + 3))
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (a : ℝ)
    (t₀ t₁ : EuclideanSpace ℝ (Fin n)) :
    unitNormalize (sotEncrypt M α₁ (sotExtendRef p a t₁)) =
      unitNormalize (sotEncrypt M α₀ (sotExtendRef p a t₀)) ↔ t₁ = t₀ := by
  rw [sotEncrypt_eq_smul_one M α₁, sotEncrypt_eq_smul_one M α₀,
    unitNormalize_smul_pos hα₁, unitNormalize_smul_pos hα₀]
  constructor
  · intro heq
    have hv₀ : 0 < ‖sotExtendRef p a t₀‖ := norm_pos_iff.mpr (sotExtendRef_ne_zero p a t₀)
    have hv₁ : 0 < ‖sotExtendRef p a t₁‖ := norm_pos_iff.mpr (sotExtendRef_ne_zero p a t₁)
    have hn₀ : ‖sotEncrypt M 1 (sotExtendRef p a t₀)‖ = ‖sotExtendRef p a t₀‖ := by
      rw [norm_sotEncrypt, abs_one, one_mul]
    have hn₁ : ‖sotEncrypt M 1 (sotExtendRef p a t₁)‖ = ‖sotExtendRef p a t₁‖ := by
      rw [norm_sotEncrypt, abs_one, one_mul]
    set c : ℝ := ‖sotExtendRef p a t₁‖ / ‖sotExtendRef p a t₀‖
    have hscaled : sotEncrypt M 1 (sotExtendRef p a t₁) =
        sotEncrypt M 1 (c • sotExtendRef p a t₀) := by
      have h1 : (‖sotExtendRef p a t₁‖⁻¹) • sotEncrypt M 1 (sotExtendRef p a t₁) =
          (‖sotExtendRef p a t₀‖⁻¹) • sotEncrypt M 1 (sotExtendRef p a t₀) := by
        simpa only [unitNormalize, hn₀, hn₁] using heq
      have h2 := congrArg (‖sotExtendRef p a t₁‖ • ·) h1
      simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt hv₁), one_smul] at h2
      rw [sotEncrypt_one_smul, h2]
      simp only [c, div_eq_mul_inv]
    have hext := sotEncrypt_one_injective M hscaled
    have hidx : sotExtendRef p a t₁ (p.succAbove ⟨n, by omega⟩) =
        (c • sotExtendRef p a t₀) (p.succAbove ⟨n, by omega⟩) :=
      congrArg (fun v => v (p.succAbove ⟨n, by omega⟩)) hext
    simp only [sotExtendRef, PiLp.smul_apply, smul_eq_mul, insertAt_apply_succAbove,
      expandRef_entry_n, mul_one] at hidx
    have hc1 : c = 1 := hidx.symm
    rw [hc1, one_smul] at hext
    ext i
    have hi := congrArg (fun v => v (p.succAbove ⟨i.val, by omega⟩)) hext
    simpa only [sotExtendRef, insertAt_apply_succAbove, expandRef_cast] using hi
  · rintro rfl
    rfl

/-- Canonical basis template `e₀ = (1, 0, …, 0) ∈ ℝⁿ`. -/
noncomputable def basisTemplateZero (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => if i.val = 0 then 1 else 0)

private lemma support_card_insertAt_of_ne_zero {m : ℕ} (p : Fin (m + 1)) {a : ℝ} (ha : a ≠ 0)
    (v : EuclideanSpace ℝ (Fin m)) :
    (Finset.univ.filter (fun j : Fin (m + 1) => insertAt p a v j ≠ 0)).card =
      (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card + 1 := by
  classical
  have hsplit :
      Finset.univ.filter (fun j : Fin (m + 1) => insertAt p a v j ≠ 0) =
        insert p ((Finset.univ.filter (fun j : Fin m => v j ≠ 0)).map
          ⟨p.succAbove, Fin.succAbove_right_injective⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    by_cases hjp : j = p
    · subst hjp
      simp [ha]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjp
      simp only [hjp, false_or, insertAt_apply_succAbove]
      constructor
      · intro hk
        exact ⟨k, hk, rfl⟩
      · rintro ⟨k', hk', hEq⟩
        rwa [Fin.succAbove_right_injective hEq] at hk'
  have hp_not_mem : p ∉ (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).map
      ⟨p.succAbove, Fin.succAbove_right_injective⟩ := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, not_exists, not_and]
    intro k _ hk
    exact Fin.succAbove_ne p k hk
  rw [hsplit, Finset.card_insert_of_notMem hp_not_mem, Finset.card_map]

private lemma support_card_expandRef_zero (n : ℕ) :
    (Finset.univ.filter (fun j : Fin (n + 2) =>
      expandRef (0 : EuclideanSpace ℝ (Fin n)) j ≠ 0)).card = 1 := by
  classical
  have hset :
      Finset.univ.filter (fun j : Fin (n + 2) => expandRef (0 : EuclideanSpace ℝ (Fin n)) j ≠ 0) =
        {⟨n, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    by_cases h1 : j.val < n
    · have h0 : expandRef (0 : EuclideanSpace ℝ (Fin n)) j = 0 := by
        simpa using expandRef_cast (0 : EuclideanSpace ℝ (Fin n)) ⟨j.val, h1⟩
      rw [h0]
      constructor
      · intro hc; exact absurd rfl hc
      · intro hEq; omega
    · by_cases h2 : j.val = n
      · have hj : j = ⟨n, by omega⟩ := Fin.ext h2
        rw [hj, expandRef_entry_n]
        simp
      · have hjval : j.val = n + 1 := by omega
        have hj : j = ⟨n + 1, by omega⟩ := Fin.ext hjval
        rw [hj, expandRef_entry_n_succ]
        simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, not_true_eq_false, false_iff]
        omega
  rw [hset, Finset.card_singleton]

private lemma support_card_expandRef_basis {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun j : Fin (n + 2) =>
      expandRef (basisTemplateZero n) j ≠ 0)).card = 3 := by
  classical
  have hsum_sq : ∑ j : Fin n, (basisTemplateZero n j) ^ 2 = 1 := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [basisTemplateZero]
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [basisTemplateZero, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hset :
      Finset.univ.filter (fun j : Fin (n + 2) => expandRef (basisTemplateZero n) j ≠ 0) =
        {⟨0, by omega⟩, ⟨n, by omega⟩, ⟨n + 1, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    by_cases h0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      have hev : expandRef (basisTemplateZero n) j = 1 := by
        simpa [hj, basisTemplateZero] using expandRef_cast (basisTemplateZero n) ⟨0, hn⟩
      rw [hev]
      simp [h0]
    · by_cases h1 : j.val < n
      · have hev : expandRef (basisTemplateZero n) j = 0 := by
          have := expandRef_cast (basisTemplateZero n) ⟨j.val, h1⟩
          simpa [basisTemplateZero, h0] using this
        rw [hev]
        constructor
        · intro hc; exact absurd rfl hc
        · intro hEq; omega
      · by_cases h2 : j.val = n
        · have hj : j = ⟨n, by omega⟩ := Fin.ext h2
          rw [hj, expandRef_entry_n]
          simp
        · have hjval : j.val = n + 1 := by omega
          have hj : j = ⟨n + 1, by omega⟩ := Fin.ext hjval
          rw [hj, expandRef_entry_n_succ, hsum_sq]
          simp
  rw [hset]
  have hne1 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨n, by omega⟩ := by
    intro h; have hv : (0 : ℕ) = n := congrArg Fin.val h; omega
  have hne2 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
    intro h; have hv : (0 : ℕ) = n + 1 := congrArg Fin.val h; omega
  have hne3 : (⟨n, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
    intro h; have hv : n = n + 1 := congrArg Fin.val h; omega
  have hm1 : (⟨0, by omega⟩ : Fin (n + 2)) ∉ ({⟨n, by omega⟩, ⟨n + 1, by omega⟩} :
      Finset (Fin (n + 2))) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hne1, hne2⟩
  have hm2 : (⟨n, by omega⟩ : Fin (n + 2)) ∉ ({⟨n + 1, by omega⟩} : Finset (Fin (n + 2))) := by
    rw [Finset.mem_singleton]
    exact hne3
  rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2, Finset.card_singleton]

/-- **Cross-position non-collinearity**: for any `n ≥ 1`, `a > 0`, orthogonal `M`, arbitrary
positions `p₀, p₁ : Fin (n + 3)`, and arbitrary positive scalars `α₀, α₁ > 0`, the encrypted
basis template `e₀` is NEVER collinear with the encrypted zero template `0`, because their
preimages have support cardinalities `4` and `2`, respectively. -/
theorem unitNormalize_sotEncrypt_basis_ne_zero {n : ℕ} (hn : 0 < n)
    (M : Matrix.orthogonalGroup (Fin (n + 3)) ℝ) (p₀ p₁ : Fin (n + 3))
    {α₀ α₁ a : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (ha : 0 < a) :
    unitNormalize (sotEncrypt M α₁ (sotExtendRef p₁ a (basisTemplateZero n))) ≠
      unitNormalize (sotEncrypt M α₀ (sotExtendRef p₀ a 0)) := by
  intro heq
  rw [sotEncrypt_eq_smul_one M α₁, sotEncrypt_eq_smul_one M α₀,
    unitNormalize_smul_pos hα₁, unitNormalize_smul_pos hα₀] at heq
  have hv₀ : 0 < ‖sotExtendRef p₀ a 0‖ := norm_pos_iff.mpr (sotExtendRef_ne_zero p₀ a 0)
  have hv₁ : 0 < ‖sotExtendRef p₁ a (basisTemplateZero n)‖ :=
    norm_pos_iff.mpr (sotExtendRef_ne_zero p₁ a (basisTemplateZero n))
  have hn₀ : ‖sotEncrypt M 1 (sotExtendRef p₀ a 0)‖ = ‖sotExtendRef p₀ a 0‖ := by
    rw [norm_sotEncrypt, abs_one, one_mul]
  have hn₁ : ‖sotEncrypt M 1 (sotExtendRef p₁ a (basisTemplateZero n))‖ =
      ‖sotExtendRef p₁ a (basisTemplateZero n)‖ := by
    rw [norm_sotEncrypt, abs_one, one_mul]
  set c : ℝ := ‖sotExtendRef p₁ a (basisTemplateZero n)‖ / ‖sotExtendRef p₀ a 0‖
  have hc : c ≠ 0 := div_ne_zero (ne_of_gt hv₁) (ne_of_gt hv₀)
  have hscaled : sotEncrypt M 1 (sotExtendRef p₁ a (basisTemplateZero n)) =
      sotEncrypt M 1 (c • sotExtendRef p₀ a 0) := by
    have h1 : (‖sotExtendRef p₁ a (basisTemplateZero n)‖⁻¹) •
          sotEncrypt M 1 (sotExtendRef p₁ a (basisTemplateZero n)) =
        (‖sotExtendRef p₀ a 0‖⁻¹) • sotEncrypt M 1 (sotExtendRef p₀ a 0) := by
      simpa only [unitNormalize, hn₀, hn₁] using heq
    have h2 := congrArg (‖sotExtendRef p₁ a (basisTemplateZero n)‖ • ·) h1
    simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt hv₁), one_smul] at h2
    rw [sotEncrypt_one_smul, h2]
    simp only [c, div_eq_mul_inv]
  have hext := sotEncrypt_one_injective M hscaled
  classical
  have hcard_eq :
      (Finset.univ.filter (fun j : Fin (n + 3) =>
        sotExtendRef p₁ a (basisTemplateZero n) j ≠ 0)).card =
      (Finset.univ.filter (fun j : Fin (n + 3) => sotExtendRef p₀ a 0 j ≠ 0)).card := by
    have hfilt :
        Finset.univ.filter (fun j : Fin (n + 3) =>
          sotExtendRef p₁ a (basisTemplateZero n) j ≠ 0) =
        Finset.univ.filter (fun j : Fin (n + 3) => sotExtendRef p₀ a 0 j ≠ 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hext]
      simp [PiLp.smul_apply, hc]
    exact congrArg Finset.card hfilt
  rw [sotExtendRef, sotExtendRef,
    support_card_insertAt_of_ne_zero p₁ (ne_of_gt ha),
    support_card_insertAt_of_ne_zero p₀ (ne_of_gt ha),
    support_card_expandRef_basis hn,
    support_card_expandRef_zero n] at hcard_eq
  omega

/-! #### Explicit Single-Query Collinearity Adversary & IND-CPA Refutations -/

/-- Explicit single-query collinearity adversary against SOT (`n ≥ 1`):
queries `Enc_sk(0)` once to obtain `c₀`, submits challenge pair `(0, e₀)`, and outputs `false`
(guessing `B = 0`) iff `unitNormalize c* = unitNormalize c₀`, otherwise outputs `true`. -/
noncomputable def sotCollinearityAdversary (n : ℕ) :
    SOTCPAAdversary n (EuclideanSpace ℝ (Fin (n + 3))) where
  choose := do
    let c₀ ← OracleComp.query (0 : EuclideanSpace ℝ (Fin n))
    pure ((0, basisTemplateZero n), c₀)
  guess := fun c₀ ct => by
    classical
    exact pure (decide (unitNormalize ct ≠ unitNormalize c₀))

private lemma evalWith_collinearity_choose {n : ℕ}
    (enc : EuclideanSpace ℝ (Fin n) → PMF (EuclideanSpace ℝ (Fin (n + 3)))) :
    OracleComp.evalWith enc (sotCollinearityAdversary n).choose =
      (enc 0).map fun c₀ => ((0, basisTemplateZero n), c₀) := by
  change (enc 0).bind (fun c₀ => PMF.pure ((0, basisTemplateZero n), c₀)) =
    (enc 0).map fun c₀ => ((0, basisTemplateZero n), c₀)
  rfl

/-- Under Section III.C's fixed secret-key position `p`, `sotCollinearityAdversary` wins the SOT
IND-CPA experiment with probability `1` (guessing advantage `1/2`), for ANY key distribution and
ANY positive scalar distribution `αDist`. -/
theorem sotCPAGameFixedPos_collinearity_eq_true {n : ℕ} (hn : 0 < n)
    (keyDist : PMF (SOTKey n)) (αDist : PMF PosReal) :
    sotCPAGame keyDist (sotEncFixedPos αDist) (sotCollinearityAdversary n) = PMF.pure true := by
  classical
  have hstep : ∀ sk : SOTKey n, ∀ α₀ : PosReal, ∀ b : Bool, ∀ α₁ : PosReal,
      (decide (unitNormalize (sotEncrypt sk.M α₁.1
          (sotExtendRef sk.pos sk.paramA (if b then basisTemplateZero n else 0))) ≠
        unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef sk.pos sk.paramA 0))) == b) = true := by
    intro sk α₀ b α₁
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_false, Bool.not_eq_true',
        decide_eq_false_iff_not, not_not]
      exact (unitNormalize_sotEncrypt_eq_iff sk.M sk.pos α₀.2 α₁.2 sk.paramA 0 0).mpr rfl
    · simp only [↓reduceIte, beq_true, decide_eq_true_eq]
      exact unitNormalize_sotEncrypt_basis_ne_zero hn sk.M sk.pos sk.pos α₀.2 α₁.2 sk.paramA_pos
  have hsk : ∀ sk : SOTKey n,
      (OracleComp.evalWith (sotEncFixedPos αDist sk)
        (sotCollinearityAdversary n).choose).bind
        (fun ⟨⟨t₀, t₁⟩, st⟩ =>
          (PMF.uniformOfFintype Bool).bind fun b =>
            (sotEncFixedPos αDist sk (if b then t₁ else t₀)).bind fun ct =>
              (OracleComp.evalWith (sotEncFixedPos αDist sk)
                ((sotCollinearityAdversary n).guess st ct)).map fun b' => b' == b) =
        PMF.pure true := by
    intro sk
    rw [evalWith_collinearity_choose]
    simp only [sotCollinearityAdversary, OracleComp.evalWith_pure, PMF.pure_map, PMF.bind_map,
      Function.comp_def, sotEncFixedPos]
    have hinner : ∀ α₀ : PosReal,
        ((PMF.uniformOfFintype Bool).bind fun b =>
          αDist.bind fun α₁ =>
            PMF.pure (decide (unitNormalize (sotEncrypt sk.M α₁.1
              (sotExtendRef sk.pos sk.paramA (if b then basisTemplateZero n else 0))) ≠
              unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef sk.pos sk.paramA 0))) == b)) =
          PMF.pure true := by
      intro α₀
      simp only [hstep, PMF.bind_const]
    simp only [hinner, PMF.bind_const]
  simp only [sotCPAGame, hsk, PMF.bind_const]

/-- Exact guessing advantage `1/2` of `sotCollinearityAdversary` under fixed secret-key position
`p`. -/
theorem sotCPAGameFixedPos_collinearity_advantage {n : ℕ} (hn : 0 < n)
    (keyDist : PMF (SOTKey n)) (αDist : PMF PosReal) :
    Game.guessingAdvantage
      (sotCPAGame keyDist (sotEncFixedPos αDist) (sotCollinearityAdversary n)) = 1 / 2 := by
  rw [sotCPAGameFixedPos_collinearity_eq_true hn keyDist αDist]
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage]
  simp [Game.succProbability]
  norm_num

/-- **Refutation of Section IV.A / Definition 1 (`main.tex:469-494`) under Section III.C's
fixed secret-key position `p`**: for any template-length schedule with `dim l ≥ 1`, any key
distributions, any positive scalar distributions, and any adversary class containing
`sotCollinearityAdversary`, the SOT scheme is **not** IND-CPA secure. -/
theorem not_sotIndCPASecure_fixedPos (dim : ℕ → ℕ) (hdim : ∀ l, 0 < dim l)
    (keyDist : ∀ l, PMF (SOTKey (dim l)))
    (αDist : ℕ → PMF PosReal)
    {Admissible : (∀ l, SOTCPAAdversary (dim l) (EuclideanSpace ℝ (Fin (dim l + 3)))) → Prop}
    (hAdm : Admissible (fun l => sotCollinearityAdversary (dim l))) :
    ¬ SOTIndCPASecureFixedPos dim keyDist αDist Admissible := by
  intro hSec
  have hneg := hSec (fun l => sotCollinearityAdversary (dim l)) hAdm
  have hconst : (fun l => Game.guessingAdvantage
      (sotCPAGame (keyDist l) (sotEncFixedPos (αDist l)) (sotCollinearityAdversary (dim l)))) =
      fun _ => (1 / 2 : ℝ≥0) := by
    funext l
    exact sotCPAGameFixedPos_collinearity_advantage (hdim l) (keyDist l) (αDist l)
  rw [hconst] at hneg
  exact not_negligible_const (c := 1 / 2) (by norm_num) hneg

/-- Under Section IV.A's fresh uniform position `p` per encryption (`main.tex:491`), the same
single-query collinearity adversary achieves success probability at least
`1/2 + 1 / (2 * (n + 3))` (guessing advantage at least `1 / (2 * (n + 3))`). -/
theorem sotCPAGameRandomPos_collinearity_advantage_ge {n : ℕ} (hn : 0 < n)
    (keyDist : PMF (SOTKey n)) (αDist : PMF PosReal) :
    (1 : ℝ≥0) / (2 * (n + 3 : ℝ≥0)) ≤
      Game.guessingAdvantage
        (sotCPAGame keyDist (sotEncRandomPos αDist) (sotCollinearityAdversary n)) := by
  classical
  set G : Game := sotCPAGame keyDist (sotEncRandomPos αDist) (sotCollinearityAdversary n)
  have hlower : ((1 : ℝ≥0∞) / 2 + (1 : ℝ≥0∞) / (2 * (n + 3 : ℕ))) ≤ G true := by
    have hsk : ∀ sk : SOTKey n,
        ((1 : ℝ≥0∞) / 2 + (1 : ℝ≥0∞) / (2 * (n + 3 : ℕ))) ≤
          ((sotEncRandomPos αDist sk 0).bind fun c₀ =>
            (PMF.uniformOfFintype Bool).bind fun b =>
              (sotEncRandomPos αDist sk (if b then basisTemplateZero n else 0)).bind fun ct =>
                PMF.pure (decide (unitNormalize ct ≠ unitNormalize c₀) == b)) true := by
      intro sk
      simp only [sotEncRandomPos, PMF.bind_bind, PMF.bind_map]
      have hper : ∀ (p₀ : Fin (n + 3)) (α₀ : PosReal),
          ((1 : ℝ≥0∞) / 2 + (1 : ℝ≥0∞) / (2 * (n + 3 : ℕ))) ≤
            ((PMF.uniformOfFintype Bool).bind fun b =>
              (PMF.uniformOfFintype (Fin (n + 3))).bind fun p₁ =>
                αDist.bind fun α₁ =>
                  PMF.pure (decide (unitNormalize (sotEncrypt sk.M α₁.1
                    (sotExtendRef p₁ sk.paramA (if b then basisTemplateZero n else 0))) ≠
                    unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef p₀ sk.paramA 0))) == b))
              true := by
        intro p₀ α₀
        rw [PMF.bind_apply, tsum_bool]
        have htrue_branch :
            ((PMF.uniformOfFintype (Fin (n + 3))).bind fun p₁ =>
              αDist.bind fun α₁ =>
                PMF.pure (decide (unitNormalize (sotEncrypt sk.M α₁.1
                  (sotExtendRef p₁ sk.paramA (basisTemplateZero n))) ≠
                  unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef p₀ sk.paramA 0))) == true))
              true = 1 := by
          have hall : ∀ (p₁ : Fin (n + 3)) (α₁ : PosReal),
              (decide (unitNormalize (sotEncrypt sk.M α₁.1
                (sotExtendRef p₁ sk.paramA (basisTemplateZero n))) ≠
                unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef p₀ sk.paramA 0))) == true) =
              true := by
            intro p₁ α₁
            simp only [beq_true, decide_eq_true_eq]
            exact unitNormalize_sotEncrypt_basis_ne_zero hn sk.M p₀ p₁ α₀.2 α₁.2 sk.paramA_pos
          simp only [hall, PMF.bind_const, PMF.pure_apply_self]
        have hfalse_branch :
            ((n + 3 : ℕ) : ℝ≥0∞)⁻¹ ≤
              ((PMF.uniformOfFintype (Fin (n + 3))).bind fun p₁ =>
                αDist.bind fun α₁ =>
                  PMF.pure (decide (unitNormalize (sotEncrypt sk.M α₁.1
                    (sotExtendRef p₁ sk.paramA 0)) ≠
                    unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef p₀ sk.paramA 0))) == false))
                true := by
          rw [PMF.bind_apply]
          have hsingle := le_tsum (f := fun p₁ : Fin (n + 3) =>
            PMF.uniformOfFintype (Fin (n + 3)) p₁ *
              (αDist.bind fun α₁ =>
                PMF.pure (decide (unitNormalize (sotEncrypt sk.M α₁.1
                  (sotExtendRef p₁ sk.paramA 0)) ≠
                  unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef p₀ sk.paramA 0))) == false))
                true) p₀
          refine le_trans ?_ hsingle
          have hsame :
              (αDist.bind fun α₁ =>
                PMF.pure (decide (unitNormalize (sotEncrypt sk.M α₁.1
                  (sotExtendRef p₀ sk.paramA 0)) ≠
                  unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef p₀ sk.paramA 0))) == false))
                true = 1 := by
            have hall : ∀ α₁ : PosReal,
                (decide (unitNormalize (sotEncrypt sk.M α₁.1
                  (sotExtendRef p₀ sk.paramA 0)) ≠
                  unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef p₀ sk.paramA 0))) == false) =
                true := by
              intro α₁
              simp only [beq_false, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
              exact (unitNormalize_sotEncrypt_eq_iff sk.M p₀ α₀.2 α₁.2 sk.paramA 0 0).mpr rfl
            simp only [hall, PMF.bind_const, PMF.pure_apply_self]
          rw [hsame, mul_one, PMF.uniformOfFintype_apply, Fintype.card_fin]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [htrue_branch, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
          Fintype.card_bool, Nat.cast_ofNat, mul_one]
        have hmul : (2 : ℝ≥0∞)⁻¹ * ((n + 3 : ℕ) : ℝ≥0∞)⁻¹ ≤
            (2 : ℝ≥0∞)⁻¹ * ((PMF.uniformOfFintype (Fin (n + 3))).bind fun p₁ =>
              αDist.bind fun α₁ =>
                PMF.pure (decide (unitNormalize (sotEncrypt sk.M α₁.1
                  (sotExtendRef p₁ sk.paramA 0)) ≠
                  unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef p₀ sk.paramA 0))) == false))
              true :=
          mul_le_mul_right hfalse_branch _
        have hrew : (1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3)) =
            (2 : ℝ≥0∞)⁻¹ * ((n + 3 : ℕ) : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
          rw [add_comm, one_div, one_div, ENNReal.mul_inv (Or.inl (by norm_num))
            (Or.inl ENNReal.ofNat_ne_top)]
        rw [hrew]
        exact add_le_add_left hmul _
      rw [PMF.bind_apply]
      have h1 : ∀ p₀ : Fin (n + 3),
          ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3))) ≤
            (αDist.bind fun α₀ =>
              (PMF.uniformOfFintype Bool).bind fun b =>
                (PMF.uniformOfFintype (Fin (n + 3))).bind fun p₁ =>
                  αDist.bind fun α₁ =>
                    PMF.pure (decide (unitNormalize (sotEncrypt sk.M α₁.1
                      (sotExtendRef p₁ sk.paramA (if b then basisTemplateZero n else 0))) ≠
                      unitNormalize (sotEncrypt sk.M α₀.1 (sotExtendRef p₀ sk.paramA 0))) == b))
              true := by
        intro p₀
        rw [PMF.bind_apply]
        calc ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3)))
            = (∑' α₀, αDist α₀) * ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3))) := by
                rw [PMF.tsum_coe, one_mul]
          _ = ∑' α₀, αDist α₀ * ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3))) := by
                rw [ENNReal.tsum_mul_right]
          _ ≤ _ := tsum_le_tsum (fun α₀ => mul_le_mul_right (hper p₀ α₀) _)
      calc ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3)))
          = (∑' p₀, PMF.uniformOfFintype (Fin (n + 3)) p₀) *
              ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3))) := by
              rw [PMF.tsum_coe, one_mul]
        _ = ∑' p₀, PMF.uniformOfFintype (Fin (n + 3)) p₀ *
              ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3))) := by
              rw [ENNReal.tsum_mul_right]
        _ ≤ _ := tsum_le_tsum (fun p₀ => mul_le_mul_right (h1 p₀) _)
    change ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3))) ≤
      (sotCPAGame keyDist (sotEncRandomPos αDist) (sotCollinearityAdversary n)) true
    have hsk_eval : ∀ sk : SOTKey n,
        (OracleComp.evalWith (sotEncRandomPos αDist sk)
          (sotCollinearityAdversary n).choose).bind
          (fun ⟨⟨t₀, t₁⟩, st⟩ =>
            (PMF.uniformOfFintype Bool).bind fun b =>
              (sotEncRandomPos αDist sk (if b then t₁ else t₀)).bind fun ct =>
                (OracleComp.evalWith (sotEncRandomPos αDist sk)
                  ((sotCollinearityAdversary n).guess st ct)).map fun b' => b' == b) =
        (sotEncRandomPos αDist sk 0).bind fun c₀ =>
          (PMF.uniformOfFintype Bool).bind fun b =>
            (sotEncRandomPos αDist sk (if b then basisTemplateZero n else 0)).bind fun ct =>
              PMF.pure (decide (unitNormalize ct ≠ unitNormalize c₀) == b) := by
      intro sk
      rw [evalWith_collinearity_choose]
      simp only [sotCollinearityAdversary, OracleComp.evalWith_pure, PMF.pure_map, PMF.bind_map,
        Function.comp_def]
    simp only [sotCPAGame, hsk_eval]
    rw [PMF.bind_apply]
    calc ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3)))
        = (∑' sk, keyDist sk) * ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3))) := by
            rw [PMF.tsum_coe, one_mul]
      _ = ∑' sk, keyDist sk * ((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3))) := by
            rw [ENNReal.tsum_mul_right]
      _ ≤ _ := tsum_le_tsum (fun sk => mul_le_mul_right (hsk sk) _)
  have hreal : (1 : ℝ) / 2 + 1 / (2 * ((n : ℝ) + 3)) ≤ (Game.succProbability G : ℝ) := by
    have htoReal := ENNReal.toReal_mono (G.apply_ne_top true) hlower
    rw [Game.coe_succProbability]
    have hlhs : (((1 : ℝ≥0∞) / 2 + 1 / (2 * ↑(n + 3)))).toReal =
        (1 : ℝ) / 2 + 1 / (2 * ((n : ℝ) + 3)) := by
      rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_div, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_ofNat]
    rwa [hlhs] at htoReal
  rw [← NNReal.coe_le_coe, Game.coe_guessingAdvantage]
  push_cast
  have hsub : (1 : ℝ) / (2 * ((n : ℝ) + 3)) ≤ (Game.succProbability G : ℝ) - 1 / 2 := by
    linarith
  exact hsub.trans (le_abs_self _)

/-- **Refutation of Section IV.A / Definition 1 (`main.tex:469-494`) under fresh uniform
position `p` per encryption**: for any polynomially bounded template-length schedule `dim` with
`1 ≤ dim l` (including the constant `dim l = 600` used in Section IV.A and V.B), the SOT scheme
is **not** IND-CPA secure. -/
theorem not_sotIndCPASecure_randomPos (dim : ℕ → ℕ) (hdim : ∀ l, 0 < dim l)
    (hpoly : PolynomiallyBounded dim)
    (keyDist : ∀ l, PMF (SOTKey (dim l)))
    (αDist : ℕ → PMF PosReal)
    {Admissible : (∀ l, SOTCPAAdversary (dim l) (EuclideanSpace ℝ (Fin (dim l + 3)))) → Prop}
    (hAdm : Admissible (fun l => sotCollinearityAdversary (dim l))) :
    ¬ SOTIndCPASecureRandomPos dim keyDist αDist Admissible := by
  intro hSec
  have hneg := hSec (fun l => sotCollinearityAdversary (dim l)) hAdm
  have hp : PolynomiallyBounded (fun l => 4 * (dim l + 3)) := by
    obtain ⟨d, hd⟩ := hpoly
    refine ⟨d + 3, ?_⟩
    filter_upwards [hd, Filter.eventually_ge_atTop 4] with l hl hl4
    have h1 : dim l + 3 ≤ l ^ d + 3 := Nat.add_le_add_right hl 3
    have h2 : 4 * (dim l + 3) ≤ 4 * l ^ d + 12 := by omega
    have h3 : 4 * l ^ d + 12 ≤ l ^ 3 * l ^ d := by
      have hpow : 1 ≤ l ^ d := Nat.one_le_pow d l (by omega)
      have hl3 : 16 ≤ l ^ 3 := by
        calc 16 ≤ 4 ^ 3 := by norm_num
          _ ≤ l ^ 3 := Nat.pow_le_pow_left hl4 3
      nlinarith
    calc 4 * (dim l + 3) ≤ l ^ 3 * l ^ d := le_trans h2 h3
      _ = l ^ (d + 3) := by rw [pow_add, mul_comm]
  have hpos : ∀ l, 0 < 4 * (dim l + 3) := fun l => by omega
  have hev := hneg.eventually_le_inv_polynomial hp hpos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hle := hN N le_rfl
  have hge := sotCPAGameRandomPos_collinearity_advantage_ge (hdim N) (keyDist N) (αDist N)
  have hge_real : (1 : ℝ) / (2 * ((dim N : ℝ) + 3)) ≤
      (Game.guessingAdvantage
        (sotCPAGame (keyDist N) (sotEncRandomPos (αDist N))
          (sotCollinearityAdversary (dim N))) : ℝ) := by
    exact_mod_cast hge
  have hcast : (4 * (dim N + 3) : ℕ) = (4 : ℝ) * ((dim N : ℝ) + 3) := by push_cast; ring
  rw [hcast] at hle
  have hposd : (0 : ℝ) < (dim N : ℝ) + 3 := by positivity
  have hstrict : (1 : ℝ) / (4 * ((dim N : ℝ) + 3)) < 1 / (2 * ((dim N : ℝ) + 3)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  linarith

/-! #### Arithmetic Verification of the Collision Formula (`main.tex:491`, Table IV) -/

/-- Verification of the algebraic collision probability identity stated in `main.tex:491`:
`(1 / (n + 3)) * (1 / 2) * (2⁻ˡ)² = (1 / (n + 3)) * 2^{-(2l + 1)}`.
As proved above, this literal-equality probability does not bound IND-CPA advantage. -/
theorem sot_collision_prob_eq (n l : ℕ) :
    (1 / ((n : ℝ) + 3)) * (1 / 2) * ((2 : ℝ) ^ (-(l : ℤ))) ^ 2 =
      (1 / ((n : ℝ) + 3)) * (2 : ℝ) ^ (-(2 * (l : ℤ) + 1)) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_natCast ((2 : ℝ) ^ (-(l : ℤ))) 2, ← zpow_mul]
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
  rw [hhalf, mul_assoc, ← zpow_add₀ h2]
  congr 2
  omega

/-- Numerical verification of `main.tex:491` and Table IV (`λ = 128`, `n = 600`):
`(1 / 603) * 2^{-257} ∈ (2^{-267}, 2^{-266})`. -/
theorem sot_collision_prob_benchmark_bounds :
    (2 : ℝ) ^ (-267 : ℤ) < (1 / ((600 : ℝ) + 3)) * (2 : ℝ) ^ (-(2 * (128 : ℤ) + 1)) ∧
      (1 / ((600 : ℝ) + 3)) * (2 : ℝ) ^ (-(2 * (128 : ℤ) + 1)) < (2 : ℝ) ^ (-266 : ℤ) := by
  have h512 : (512 : ℝ) < 603 := by norm_num
  have h1024 : (603 : ℝ) < 1024 := by norm_num
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (-257 : ℤ) := by positivity
  have heq : (-(2 * (128 : ℤ) + 1) : ℤ) = -257 := by norm_num
  rw [heq, show (600 : ℝ) + 3 = 603 by norm_num]
  constructor
  · have h1 : (2 : ℝ) ^ (-267 : ℤ) = (1 / 1024) * (2 : ℝ) ^ (-257 : ℤ) := by
      have : (1 / 1024 : ℝ) = (2 : ℝ) ^ (-10 : ℤ) := by norm_num
      rw [this, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [h1]
    exact mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (by norm_num) h1024) hpow
  · have h2 : (2 : ℝ) ^ (-266 : ℤ) = (1 / 512) * (2 : ℝ) ^ (-257 : ℤ) := by
      have : (1 / 512 : ℝ) = (2 : ℝ) ^ (-9 : ℤ) := by norm_num
      rw [this, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [h2]
    exact mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (by norm_num) h512) hpow

/-! #### Joint Non-Vacuity Witness for the SOT Refutation Theorems -/

/-- Concrete intended-domain witness (`n = 600`, `M = I`, `p = 602`, `a = 1`, `α = 1`) showing
that all standing and local hypotheses of both `not_sotIndCPASecure_fixedPos` and
`not_sotIndCPASecure_randomPos` are jointly inhabited. -/
theorem sot_refutation_nonvacuity :
    ∃ (dim : ℕ → ℕ) (keyDist : ∀ l, PMF (SOTKey (dim l))) (αDist : ℕ → PMF PosReal),
      (∀ l, 0 < dim l) ∧
      PolynomiallyBounded dim ∧
      ¬ SOTIndCPASecureFixedPos dim keyDist αDist
          (St := fun l => EuclideanSpace ℝ (Fin (dim l + 3))) (fun _ => True) ∧
      ¬ SOTIndCPASecureRandomPos dim keyDist αDist
          (St := fun l => EuclideanSpace ℝ (Fin (dim l + 3))) (fun _ => True) := by
  let dim : ℕ → ℕ := fun _ => 600
  have hdim : ∀ l, 0 < dim l := fun _ => by norm_num [dim]
  have hpoly : PolynomiallyBounded dim := by
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 600] with l hl
    simpa [dim] using hl
  let sk : ∀ l, SOTKey (dim l) := fun _ =>
    { M := 1
      pos := Fin.last 602
      paramA := 1
      paramA_pos := one_pos }
  let keyDist : ∀ l, PMF (SOTKey (dim l)) := fun l => PMF.pure (sk l)
  let αDist : ℕ → PMF PosReal := fun _ => PMF.pure ⟨1, one_pos⟩
  exact ⟨dim, keyDist, αDist, hdim, hpoly,
    not_sotIndCPASecure_fixedPos dim hdim keyDist αDist trivial,
    not_sotIndCPASecure_randomPos dim hdim hpoly keyDist αDist trivial⟩

end Papers.arxiv_2402_15797
