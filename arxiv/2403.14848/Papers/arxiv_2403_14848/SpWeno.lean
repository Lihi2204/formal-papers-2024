module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, "Learning WENO
   for Entropy Stable Schemes to Solve Conservation Laws", arXiv:2403.14848,
   https://arxiv.org/abs/2403.14848, DOI: https://doi.org/10.1137/24m1697566. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign-Preserving WENO Reconstructions and Feasible Perturbation Regions

This module formalizes under standard Lean axioms the sign-preserving third-order WENO
interface reconstruction theory, perturbation parameterizations, SP-WENO and SP-WENOc schemes,
and feasible perturbation regions for entropy stable conservation law discretizations.

## Main declarations

* `Papers.«arxiv-2403.14848».ifaceJump`, `Papers.«arxiv-2403.14848».ifaceAvg`,
  `Papers.«arxiv-2403.14848».HasSignProperty`, `Papers.«arxiv-2403.14848».HasVecSignProperty`:
  undivided jump/average, Leibniz rule `ifaceJump_mul`, telescoping sums, and sign property.
* `Papers.«arxiv-2403.14848».weno3Left`, `Papers.«arxiv-2403.14848».weno3Right`,
  `Papers.«arxiv-2403.14848».reconMapP`, `Papers.«arxiv-2403.14848».guardedRecon`,
  `Papers.«arxiv-2403.14848».guardedReconJump`: third-order WENO reconstructions and exactness.
* `Papers.«arxiv-2403.14848».jumpRatioPlus`, `Papers.«arxiv-2403.14848».jumpRatioMinusNext`,
  `Papers.«arxiv-2403.14848».psiRatioPlus`, `Papers.«arxiv-2403.14848».psiRatioMinus`,
  `Papers.«arxiv-2403.14848».IsConsistentPerturbation`,
  `Papers.«arxiv-2403.14848».signPropFactor`: jump ratios, consistency, three-jump bound,
  inner-jump monotonicity, and negation/mirror symmetry principles.
* `Papers.«arxiv-2403.14848».spWenoPerturbations`, `Papers.«arxiv-2403.14848».spWenoRecon`,
  `Papers.«arxiv-2403.14848».spWenoJump`: classical SP-WENO and all six enumerated properties.
* `Papers.«arxiv-2403.14848».InCRegion`, `Papers.«arxiv-2403.14848».spWenocG`,
  `Papers.«arxiv-2403.14848».spWenocUnclippedPerturbations`,
  `Papers.«arxiv-2403.14848».spWenocClampedPerturbations`: SP-WENOc unclipped and clamped
  perturbations, retained properties, and explicit C-region counterexamples.
* `Papers.«arxiv-2403.14848».spWenoL`, `Papers.«arxiv-2403.14848».IsSignFeasible`: functional
  $\mathcal{L}$, convexity, Case 2/3 half-planes, and all ten feasible-region table cases.

## Source correspondence

Formalizes `arXiv:2403.14848`: `manuscript.tex` line 72, `\label{lem:es_condition}`
(`\eqref{sign_prop}`), `\label{sec:sign_pre_weno}`, `\eqref{eqn:weno_recon}`,
`\eqref{eqn:spweno_wts}`, `\eqref{eqn:net_recon}`, Remark 2, `\label{sec:sp_weno}`,
`\eqref{eqn:psi_pm}`, `\eqref{recon_jump}`, `\eqref{eqn:sign_prop_constraint}`,
`\eqref{neg_sym}`, `\eqref{mirror_prop}`, `\eqref{inner_jump_cond}`, `\eqref{jump_bound}`,
`\label{sec:sp_wenoc}`, `\label{sec:feasible_region}`, `\label{def:feasible}`, and
`supplement.tex` `\label{sec:theta_cases}`, `\eqref{eqn:L}`, `\label{tab:feasible}`,
`\label{lem:stability}`, `\eqref{eqn:stability}`.

## Formalization notes

In `manuscript.tex` (`arXiv:2403.14848`, Section 3.2, lines 223–225),
$\overline{C}_1, \overline{C}_2$ are written without clamping to $[-3/8, 1/8]$, whereas line 232
states that SP-WENOc retains consistency. On `[-14/5, -1, 1, 5]`, the unclipped perturbation
formula violates consistency (`spWenocUnclippedCounterexample_discrepancy`). Clamping into
$[-3/8, 1/8]$ (`spWenocClampedPerturbations`) restores consistency and the other four retained
properties while still exceeding $2|\Delta z_{i+1/2}|$ on `[17, -1, 1, 5]`
(`spWenocClampedCounterexample_jump_gt`).
-/

public section
namespace Papers.arxiv_2403_14848

/-! ### Undivided Interface Jump, Average, and Sign Property -/

/-- Undivided jump $\Delta q_{i+1/2} = q_{i+1} - q_i$ across cell interface $i + 1/2$. -/
def ifaceJump {E : Type*} [Sub E] (q : ℤ → E) (i : ℤ) : E := q (i + 1) - q i
theorem ifaceJump_def {E : Type*} [Sub E] (q : ℤ → E) (i : ℤ) :
    ifaceJump q i = q (i + 1) - q i := by rfl
@[simp, grind =] theorem ifaceJump_apply {E : Type*} [Sub E] (q : ℤ → E) (i : ℤ) :
    ifaceJump q i = q (i + 1) - q i := by rfl
/-- Arithmetic average $\overline{q}_{i+1/2} = \frac{1}{2}(q_{i+1} + q_i)$ across $i + 1/2$. -/
noncomputable def ifaceAvg {E : Type*} [Add E] [SMul ℝ E] (q : ℤ → E) (i : ℤ) : E :=
  (2⁻¹ : ℝ) • (q (i + 1) + q i)
theorem ifaceAvg_def {E : Type*} [Add E] [SMul ℝ E] (q : ℤ → E) (i : ℤ) :
    ifaceAvg q i = (2⁻¹ : ℝ) • (q (i + 1) + q i) := by rfl
@[simp, grind =] theorem ifaceAvg_apply {E : Type*} [Add E] [SMul ℝ E] (q : ℤ → E) (i : ℤ) :
    ifaceAvg q i = (2⁻¹ : ℝ) • (q (i + 1) + q i) := by rfl
theorem ifaceAvg_real_eq (q : ℤ → ℝ) (i : ℤ) : ifaceAvg q i = (q (i + 1) + q i) / 2 := by
  simp only [ifaceAvg_apply, smul_eq_mul]; ring
theorem ifaceJump_const {E : Type*} [AddGroup E] (c : E) (i : ℤ) :
    ifaceJump (fun _ ↦ c) i = 0 := by rw [ifaceJump_def, sub_self]
theorem ifaceJump_zero {E : Type*} [AddGroup E] (i : ℤ) : ifaceJump (0 : ℤ → E) i = 0 := by
  rw [ifaceJump_def]; exact sub_self 0
theorem ifaceJump_neg {E : Type*} [AddCommGroup E] (q : ℤ → E) (i : ℤ) :
    ifaceJump (-q) i = -ifaceJump q i := by
  simp only [ifaceJump_apply, Pi.neg_apply, neg_sub_neg, neg_sub]
theorem ifaceJump_add {E : Type*} [AddCommGroup E] (p q : ℤ → E) (i : ℤ) :
    ifaceJump (p + q) i = ifaceJump p i + ifaceJump q i := by
  simp only [ifaceJump_apply, Pi.add_apply]; abel
theorem ifaceJump_sub {E : Type*} [AddCommGroup E] (p q : ℤ → E) (i : ℤ) :
    ifaceJump (p - q) i = ifaceJump p i - ifaceJump q i := by
  simp only [ifaceJump_apply, Pi.sub_apply]; abel
theorem ifaceJump_smul {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] (r : R) (q : ℤ → E)
    (i : ℤ) : ifaceJump (r • q) i = r • ifaceJump q i := by
  simp only [ifaceJump_apply, Pi.smul_apply, smul_sub]
theorem ifaceAvg_const {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : E) (i : ℤ) :
    ifaceAvg (fun _ ↦ c) i = c := by rw [ifaceAvg_def, ← two_smul ℝ c, smul_smul]; norm_num
theorem ifaceAvg_neg {E : Type*} [AddCommGroup E] [Module ℝ E] (q : ℤ → E) (i : ℤ) :
    ifaceAvg (-q) i = -ifaceAvg q i := by
  simp only [ifaceAvg_apply, Pi.neg_apply, ← neg_add, smul_neg]
theorem ifaceAvg_add {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : ℤ → E) (i : ℤ) :
    ifaceAvg (p + q) i = ifaceAvg p i + ifaceAvg q i := by
  simp only [ifaceAvg_apply, Pi.add_apply, ← smul_add]; congr 1; abel
/-- Discrete Leibniz rule for the undivided interface jump of a scalar product. -/
theorem ifaceJump_mul (a b : ℤ → ℝ) (i : ℤ) :
    ifaceJump (fun j ↦ a j * b j) i =
      ifaceAvg a i * ifaceJump b i + ifaceAvg b i * ifaceJump a i := by
  simp only [ifaceJump_apply, ifaceAvg_apply, smul_eq_mul]; ring
/-- Telescoping sum of backward differences $f(i) - f(i - 1)$ over $[m, n]$ for $m \le n + 1$. -/
theorem spWeno_sum_Icc_sub_pred {E : Type*} [AddCommGroup E] (f : ℤ → E) {m n : ℤ}
    (hmn : m ≤ n + 1) : ∑ i ∈ Finset.Icc m n, (f i - f (i - 1)) = f n - f (m - 1) := by
  have hk : (n + 1 - m : ℤ) = ((n + 1 - m).toNat : ℤ) := (Int.toNat_of_nonneg (by linarith)).symm
  rw [show Finset.Icc m n =
    (Finset.range (n + 1 - m).toNat).map (Nat.castEmbedding.trans (addLeftEmbedding m)) from rfl,
    Finset.sum_map]
  simp_rw [show ∀ k : ℕ, f ((Nat.castEmbedding.trans (addLeftEmbedding m)) k) -
      f ((Nat.castEmbedding.trans (addLeftEmbedding m)) k - 1) =
    f (m + ((k + 1 : ℕ) : ℤ) - 1) - f (m + (k : ℤ) - 1) from fun k ↦ by
      simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
        Nat.cast_add, Nat.cast_one]
      rw [show m + ((k : ℤ) + 1) - 1 = m + (k : ℤ) by ring]]
  rw [Finset.sum_range_sub (fun k : ℕ ↦ f (m + (k : ℤ) - 1)) (n + 1 - m).toNat, ← hk,
    show m + (n + 1 - m) - 1 = n by ring, show m + (0 : ℕ) - 1 = m - 1 by simp]
theorem spWeno_sum_Icc_sub_pred_of_le {E : Type*} [AddCommGroup E] (f : ℤ → E) {m n : ℤ}
    (hmn : m ≤ n) : ∑ i ∈ Finset.Icc m n, (f i - f (i - 1)) = f n - f (m - 1) :=
  spWeno_sum_Icc_sub_pred f (by linarith)
theorem ifaceJump_sum_Icc_of_le_add_one {E : Type*} [AddCommGroup E] (q : ℤ → E) {m n : ℤ}
    (hmn : m ≤ n + 1) : ∑ i ∈ Finset.Icc m n, ifaceJump q i = q (n + 1) - q m := by
  have h := spWeno_sum_Icc_sub_pred (fun i ↦ q (i + 1)) hmn
  simp_rw [show ∀ i : ℤ, q (i + 1) - q (i - 1 + 1) = ifaceJump q i from fun i ↦ by
    rw [sub_add_cancel, ifaceJump_def]] at h
  rwa [sub_add_cancel] at h
/-- Telescoping sum of undivided interface jumps over $[m, n]$ for $m \le n$. -/
theorem ifaceJump_sum_Icc {E : Type*} [AddCommGroup E] (q : ℤ → E) {m n : ℤ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Icc m n, ifaceJump q i = q (n + 1) - q m :=
  ifaceJump_sum_Icc_of_le_add_one q (by linarith)

/-- Scalar sign property relating an undivided jump `dz` and a reconstructed jump `jumpZ`. -/
def HasSignProperty (dz jumpZ : ℝ) : Prop := 0 ≤ dz * jumpZ ∧ (dz = 0 → jumpZ = 0)
theorem hasSignProperty_def (dz jumpZ : ℝ) :
    HasSignProperty dz jumpZ ↔ 0 ≤ dz * jumpZ ∧ (dz = 0 → jumpZ = 0) := by rfl
@[simp, grind =] theorem hasSignProperty_iff (dz jumpZ : ℝ) :
    HasSignProperty dz jumpZ ↔ 0 ≤ dz * jumpZ ∧ (dz = 0 → jumpZ = 0) := by rfl

/-- Componentwise sign property for $d$-component scaled entropy-variable jumps. -/
def HasVecSignProperty {d : ℕ} (dz jumpZ : Fin d → ℝ) : Prop :=
  ∀ m : Fin d, HasSignProperty (dz m) (jumpZ m)
theorem hasVecSignProperty_def {d : ℕ} (dz jumpZ : Fin d → ℝ) :
    HasVecSignProperty dz jumpZ ↔ ∀ m : Fin d, HasSignProperty (dz m) (jumpZ m) := by rfl
@[simp, grind =] theorem hasVecSignProperty_iff {d : ℕ} (dz jumpZ : Fin d → ℝ) :
    HasVecSignProperty dz jumpZ ↔ ∀ m : Fin d, HasSignProperty (dz m) (jumpZ m) := by rfl

theorem hasSignProperty_zero_right (dz : ℝ) : HasSignProperty dz 0 := by
  rw [hasSignProperty_def]; exact ⟨by simp, fun _ ↦ rfl⟩
theorem hasSignProperty_refl (dz : ℝ) : HasSignProperty dz dz := by
  rw [hasSignProperty_def]; exact ⟨mul_self_nonneg dz, id⟩

/-- `HasSignProperty dz jumpZ` holds iff `jumpZ` is a nonnegative multiple of `dz`. -/
theorem hasSignProperty_iff_exists_nonneg_mul (dz jumpZ : ℝ) :
    HasSignProperty dz jumpZ ↔ ∃ c : ℝ, 0 ≤ c ∧ jumpZ = c * dz := by
  rw [hasSignProperty_def]; constructor
  · rintro ⟨hmul, hzero⟩
    by_cases hdz : dz = 0
    · exact ⟨0, le_refl 0, by simp [hzero hdz]⟩
    · refine ⟨jumpZ / dz, ?_, (div_mul_cancel₀ jumpZ hdz).symm⟩
      rw [show jumpZ / dz = (dz * jumpZ) / dz ^ 2 by field_simp [hdz]]
      exact div_nonneg hmul (sq_pos_of_ne_zero hdz).le
  · rintro ⟨c, hc, rfl⟩
    exact ⟨by rw [show dz * (c * dz) = c * dz ^ 2 by ring]; exact mul_nonneg hc (sq_nonneg dz),
      fun hdz ↦ by simp [hdz]⟩

/-- Characterization of `HasSignProperty` in terms of `Real.sign`. -/
theorem hasSignProperty_iff_real_sign (dz jumpZ : ℝ) :
    HasSignProperty dz jumpZ ↔
      (jumpZ = 0 ∨ Real.sign jumpZ = Real.sign dz) ∧ (dz = 0 → jumpZ = 0) := by
  rw [hasSignProperty_def]
  rcases lt_trichotomy dz 0 with hdn | rfl | hdp <;>
    rcases lt_trichotomy jumpZ 0 with hjn | rfl | hjp
  · simp [Real.sign_of_neg hdn, Real.sign_of_neg hjn, ne_of_lt hdn,
      (mul_pos_of_neg_of_neg hdn hjn).le]
  · simp
  · simp [Real.sign_of_neg hdn, Real.sign_of_pos hjp, ne_of_lt hdn, ne_of_gt hjp,
      show ¬ 0 ≤ dz * jumpZ from not_le_of_gt (mul_neg_of_neg_of_pos hdn hjp)]; norm_num
  · simp [ne_of_lt hjn]
  · simp
  · simp [ne_of_gt hjp]
  · simp [Real.sign_of_pos hdp, Real.sign_of_neg hjn, ne_of_gt hdp, ne_of_lt hjn,
      show ¬ 0 ≤ dz * jumpZ from not_le_of_gt (mul_neg_of_pos_of_neg hdp hjn)]; norm_num
  · simp
  · simp [Real.sign_of_pos hdp, Real.sign_of_pos hjp, ne_of_gt hdp, (mul_pos hdp hjp).le]

/-- Exact equality `Real.sign jumpZ = Real.sign dz` when nonzero `dz` gives nonzero `jumpZ`. -/
theorem real_sign_eq_of_hasSignProperty {dz jumpZ : ℝ} (hsp : HasSignProperty dz jumpZ)
    (hnz : dz ≠ 0 → jumpZ ≠ 0) : Real.sign jumpZ = Real.sign dz := by
  obtain ⟨hor, hzero⟩ := (hasSignProperty_iff_real_sign dz jumpZ).mp hsp
  by_cases hdz : dz = 0
  · rw [hdz, hzero hdz]
  · exact hor.resolve_left (hnz hdz)

/-! ### Third-Order WENO Interface Reconstructions and Perturbation Parameterization -/

/-- Four-cell stencil $[z_{i-1}, z_i, z_{i+1}, z_{i+2}]$ centered about interface $i + 1/2$. -/
def gridStencil (z : ℤ → ℝ) (i : ℤ) : Fin 4 → ℝ := ![z (i - 1), z i, z (i + 1), z (i + 2)]
theorem gridStencil_def (z : ℤ → ℝ) (i : ℤ) :
    gridStencil z i = ![z (i - 1), z i, z (i + 1), z (i + 2)] := by rfl
@[simp, grind =] theorem gridStencil_zero (z : ℤ → ℝ) (i : ℤ) :
    gridStencil z i 0 = z (i - 1) := by rfl
@[simp, grind =] theorem gridStencil_one (z : ℤ → ℝ) (i : ℤ) : gridStencil z i 1 = z i := by rfl
@[simp, grind =] theorem gridStencil_two (z : ℤ → ℝ) (i : ℤ) :
    gridStencil z i 2 = z (i + 1) := by rfl
@[simp, grind =] theorem gridStencil_three (z : ℤ → ℝ) (i : ℤ) :
    gridStencil z i 3 = z (i + 2) := by rfl
/-- Left undivided stencil jump $\Delta z_{i-1/2} = X_1 - X_0$. -/
def stencilJumpLeft (X : Fin 4 → ℝ) : ℝ := X 1 - X 0
theorem stencilJumpLeft_def (X : Fin 4 → ℝ) : stencilJumpLeft X = X 1 - X 0 := by rfl
/-- Central undivided stencil jump $\Delta z_{i+1/2} = X_2 - X_1$. -/
def stencilJumpMid (X : Fin 4 → ℝ) : ℝ := X 2 - X 1
theorem stencilJumpMid_def (X : Fin 4 → ℝ) : stencilJumpMid X = X 2 - X 1 := by rfl
/-- Right undivided stencil jump $\Delta z_{i+3/2} = X_3 - X_2$. -/
def stencilJumpRight (X : Fin 4 → ℝ) : ℝ := X 3 - X 2
theorem stencilJumpRight_def (X : Fin 4 → ℝ) : stencilJumpRight X = X 3 - X 2 := by rfl
@[simp, grind =] theorem stencilJumpLeft_vecCons (a b c d : ℝ) :
    stencilJumpLeft ![a, b, c, d] = b - a := by rfl
@[simp, grind =] theorem stencilJumpMid_vecCons (a b c d : ℝ) :
    stencilJumpMid ![a, b, c, d] = c - b := by rfl
@[simp, grind =] theorem stencilJumpRight_vecCons (a b c d : ℝ) :
    stencilJumpRight ![a, b, c, d] = d - c := by rfl
@[simp, grind =] theorem stencilJumpLeft_gridStencil (z : ℤ → ℝ) (i : ℤ) :
    stencilJumpLeft (gridStencil z i) = ifaceJump z (i - 1) := by
  rw [stencilJumpLeft_def, gridStencil_one, gridStencil_zero, ifaceJump_def, sub_add_cancel]
@[simp, grind =] theorem stencilJumpMid_gridStencil (z : ℤ → ℝ) (i : ℤ) :
    stencilJumpMid (gridStencil z i) = ifaceJump z i := by rfl
@[simp, grind =] theorem stencilJumpRight_gridStencil (z : ℤ → ℝ) (i : ℤ) :
    stencilJumpRight (gridStencil z i) = ifaceJump z (i + 1) := by
  rw [stencilJumpRight_def, gridStencil_three, gridStencil_two, ifaceJump_def, add_assoc]; norm_num
@[simp, grind =] theorem stencilJumpLeft_neg (X : Fin 4 → ℝ) :
    stencilJumpLeft (-X) = -stencilJumpLeft X := by
  simp only [stencilJumpLeft_def, Pi.neg_apply]; ring
@[simp, grind =] theorem stencilJumpMid_neg (X : Fin 4 → ℝ) :
    stencilJumpMid (-X) = -stencilJumpMid X := by
  simp only [stencilJumpMid_def, Pi.neg_apply]; ring
@[simp, grind =] theorem stencilJumpRight_neg (X : Fin 4 → ℝ) :
    stencilJumpRight (-X) = -stencilJumpRight X := by
  simp only [stencilJumpRight_def, Pi.neg_apply]; ring
/-- Left third-order WENO interface value $z_{i+1/2}^-$. -/
noncomputable def weno3Left (w0 w1 zIm1 zI zIp1 : ℝ) : ℝ :=
  (w0 * (zI + zIp1) + w1 * (3 * zI - zIm1)) / 2
theorem weno3Left_def (w0 w1 zIm1 zI zIp1 : ℝ) :
    weno3Left w0 w1 zIm1 zI zIp1 = (w0 * (zI + zIp1) + w1 * (3 * zI - zIm1)) / 2 := by rfl
@[simp, grind =] theorem weno3Left_apply (w0 w1 zIm1 zI zIp1 : ℝ) :
    weno3Left w0 w1 zIm1 zI zIp1 = (w0 * (zI + zIp1) + w1 * (3 * zI - zIm1)) / 2 := by rfl
/-- Right third-order WENO interface value $z_{i+1/2}^+$. -/
noncomputable def weno3Right (wt0 wt1 zI zIp1 zIp2 : ℝ) : ℝ :=
  (wt0 * (3 * zIp1 - zIp2) + wt1 * (zI + zIp1)) / 2
theorem weno3Right_def (wt0 wt1 zI zIp1 zIp2 : ℝ) :
    weno3Right wt0 wt1 zI zIp1 zIp2 = (wt0 * (3 * zIp1 - zIp2) + wt1 * (zI + zIp1)) / 2 := by rfl
@[simp, grind =] theorem weno3Right_apply (wt0 wt1 zI zIp1 zIp2 : ℝ) :
    weno3Right wt0 wt1 zI zIp1 zIp2 = (wt0 * (3 * zIp1 - zIp2) + wt1 * (zI + zIp1)) / 2 := by rfl
/-- Perturbed left primary WENO weight $w_0(C_1) = 3/4 + 2 C_1$. -/
noncomputable def spWenoW0 (c1 : ℝ) : ℝ := 3 / 4 + 2 * c1
theorem spWenoW0_def (c1 : ℝ) : spWenoW0 c1 = 3 / 4 + 2 * c1 := by rfl
@[simp, grind =] theorem spWenoW0_apply (c1 : ℝ) : spWenoW0 c1 = 3 / 4 + 2 * c1 := by rfl
/-- Perturbed left complementary WENO weight $w_1(C_1) = 1 - w_0(C_1)$. -/
noncomputable def spWenoW1 (c1 : ℝ) : ℝ := 1 - spWenoW0 c1
theorem spWenoW1_def (c1 : ℝ) : spWenoW1 c1 = 1 - spWenoW0 c1 := by rfl
@[simp, grind =] theorem spWenoW1_apply (c1 : ℝ) : spWenoW1 c1 = 1 - spWenoW0 c1 := by rfl
/-- Perturbed right primary WENO weight $\tilde{w}_0(C_2) = 1/4 - 2 C_2$. -/
noncomputable def spWenoWt0 (c2 : ℝ) : ℝ := 1 / 4 - 2 * c2
theorem spWenoWt0_def (c2 : ℝ) : spWenoWt0 c2 = 1 / 4 - 2 * c2 := by rfl
@[simp, grind =] theorem spWenoWt0_apply (c2 : ℝ) : spWenoWt0 c2 = 1 / 4 - 2 * c2 := by rfl
/-- Perturbed right complementary WENO weight $\tilde{w}_1(C_2) = 1 - \tilde{w}_0(C_2)$. -/
noncomputable def spWenoWt1 (c2 : ℝ) : ℝ := 1 - spWenoWt0 c2
theorem spWenoWt1_def (c2 : ℝ) : spWenoWt1 c2 = 1 - spWenoWt0 c2 := by rfl
@[simp, grind =] theorem spWenoWt1_apply (c2 : ℝ) : spWenoWt1 c2 = 1 - spWenoWt0 c2 := by rfl
/-- Unconditional third-order WENO reconstruction operator $\mathcal{P}(X, (C_1, C_2))$. -/
noncomputable def reconMapP (X : Fin 4 → ℝ) (c : ℝ × ℝ) : ℝ × ℝ :=
  (weno3Left (spWenoW0 c.1) (spWenoW1 c.1) (X 0) (X 1) (X 2),
   weno3Right (spWenoWt0 c.2) (spWenoWt1 c.2) (X 1) (X 2) (X 3))
theorem reconMapP_def (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    reconMapP X c = (weno3Left (spWenoW0 c.1) (spWenoW1 c.1) (X 0) (X 1) (X 2),
      weno3Right (spWenoWt0 c.2) (spWenoWt1 c.2) (X 1) (X 2) (X 3)) := by rfl
@[simp, grind =] theorem reconMapP_fst (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    (reconMapP X c).1 = weno3Left (spWenoW0 c.1) (spWenoW1 c.1) (X 0) (X 1) (X 2) := by rfl
@[simp, grind =] theorem reconMapP_snd (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    (reconMapP X c).2 = weno3Right (spWenoWt0 c.2) (spWenoWt1 c.2) (X 1) (X 2) (X 3) := by rfl
/-- Guarded interface reconstruction returning $(z_i, z_{i+1})$ when $\Delta z_{i+1/2} = 0$. -/
noncomputable def guardedRecon (X : Fin 4 → ℝ) (c : ℝ × ℝ) : ℝ × ℝ :=
  if stencilJumpMid X = 0 then (X 1, X 2) else reconMapP X c
theorem guardedRecon_def (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    guardedRecon X c = if stencilJumpMid X = 0 then (X 1, X 2) else reconMapP X c := by rfl
@[simp, grind =] theorem guardedRecon_of_eq_zero {X : Fin 4 → ℝ} (h : stencilJumpMid X = 0)
    (c : ℝ × ℝ) : guardedRecon X c = (X 1, X 2) := by rw [guardedRecon_def, ite_eq_left h]
@[simp, grind =] theorem guardedRecon_of_ne_zero {X : Fin 4 → ℝ} (h : stencilJumpMid X ≠ 0)
    (c : ℝ × ℝ) : guardedRecon X c = reconMapP X c := by rw [guardedRecon_def, ite_eq_right h]
/-- Reconstructed interface jump $\llbracket z \rrbracket_{i+1/2} = z_{i+1/2}^+ - z_{i+1/2}^-$. -/
noncomputable def guardedReconJump (X : Fin 4 → ℝ) (c : ℝ × ℝ) : ℝ :=
  (guardedRecon X c).2 - (guardedRecon X c).1
theorem guardedReconJump_def (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    guardedReconJump X c = (guardedRecon X c).2 - (guardedRecon X c).1 := by rfl
@[simp, grind =] theorem guardedReconJump_of_eq_zero {X : Fin 4 → ℝ} (h : stencilJumpMid X = 0)
    (c : ℝ × ℝ) : guardedReconJump X c = 0 := by
  rw [guardedReconJump_def, guardedRecon_of_eq_zero h]; rwa [← stencilJumpMid_def]
/-- Perturbation decomposition of the left WENO reconstruction. -/
theorem reconMapP_fst_eq (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    (reconMapP X c).1 =
      (-X 0 + 6 * X 1 + 3 * X 2) / 8 + c.1 * (stencilJumpMid X - stencilJumpLeft X) := by
  simp only [reconMapP_fst, weno3Left_apply, spWenoW0_apply, spWenoW1_apply,
    stencilJumpMid_def, stencilJumpLeft_def]; ring
/-- Perturbation decomposition of the right WENO reconstruction. -/
theorem reconMapP_snd_eq (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    (reconMapP X c).2 =
      (3 * X 1 + 6 * X 2 - X 3) / 8 + c.2 * (stencilJumpRight X - stencilJumpMid X) := by
  simp only [reconMapP_snd, weno3Right_apply, spWenoWt0_apply, spWenoWt1_apply,
    stencilJumpRight_def, stencilJumpMid_def]; ring
/-- Exact reproduction of all quadratic polynomials at $c = (0, 0)$ by `reconMapP`. -/
theorem reconMapP_quadratic_zero (a b d x0 h : ℝ) :
    let p : ℝ → ℝ := fun x ↦ a * (x - x0) ^ 2 + b * (x - x0) + d
    reconMapP ![p (x0 - 3 * h / 2), p (x0 - h / 2), p (x0 + h / 2), p (x0 + 3 * h / 2)] (0, 0) =
      (p x0, p x0) := by
  intro p; ext <;> simp only [reconMapP_fst, reconMapP_snd, weno3Left_apply, weno3Right_apply,
    spWenoW0_apply, spWenoW1_apply, spWenoWt0_apply, spWenoWt1_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, p] <;> ring
/-- Exact reproduction of quadratic polynomials with $b \ne 0, h \ne 0$ at $(0, 0)$ by
`guardedRecon`. -/
theorem guardedRecon_quadratic_zero {a b d x0 h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) :
    let p : ℝ → ℝ := fun x ↦ a * (x - x0) ^ 2 + b * (x - x0) + d
    guardedRecon ![p (x0 - 3 * h / 2), p (x0 - h / 2), p (x0 + h / 2), p (x0 + 3 * h / 2)] (0, 0) =
      (p x0, p x0) := by
  intro p
  have hmid :
      stencilJumpMid ![p (x0 - 3 * h / 2), p (x0 - h / 2), p (x0 + h / 2), p (x0 + 3 * h / 2)] ≠
        0 := by
    rw [stencilJumpMid_vecCons, show p (x0 + h / 2) - p (x0 - h / 2) = b * h by dsimp [p]; ring]
    exact mul_ne_zero hb hh
  rw [guardedRecon_of_ne_zero hmid]; exact reconMapP_quadratic_zero a b d x0 h
/-- Exact reproduction of every affine function by `guardedRecon` for all $c \in \mathbb{R}^2$. -/
theorem guardedRecon_affine (b d x0 h : ℝ) (c : ℝ × ℝ) :
    let p : ℝ → ℝ := fun x ↦ b * (x - x0) + d
    guardedRecon ![p (x0 - 3 * h / 2), p (x0 - h / 2), p (x0 + h / 2), p (x0 + 3 * h / 2)] c =
      (p x0, p x0) := by
  intro p; rw [guardedRecon_def]; split_ifs with hmid
  · rw [stencilJumpMid_vecCons] at hmid
    have hbh : b * h = 0 := by dsimp only [p] at hmid; linarith
    ext <;> dsimp only [Matrix.cons_val_one, Matrix.cons_val, p]
    · rw [show b * (x0 - h / 2 - x0) + d = -(b * h) / 2 + d by ring, hbh]; ring
    · rw [show b * (x0 + h / 2 - x0) + d = (b * h) / 2 + d by ring, hbh]; ring
  · ext <;> simp only [reconMapP_fst, reconMapP_snd, weno3Left_apply, weno3Right_apply,
      spWenoW0_apply, spWenoW1_apply, spWenoWt0_apply, spWenoWt1_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, p] <;> ring
theorem guardedReconJump_affine (b d x0 h : ℝ) (c : ℝ × ℝ) :
    let p : ℝ → ℝ := fun x ↦ b * (x - x0) + d
    guardedReconJump ![p (x0 - 3 * h / 2), p (x0 - h / 2), p (x0 + h / 2), p (x0 + 3 * h / 2)] c =
      0 := by intro p; rw [guardedReconJump_def, guardedRecon_affine]; exact sub_self _

/-! ### Jump Ratios, $\psi^{\pm}$, Reconstructed Jump Formula, Consistency, and Bounds -/

/-- Left jump ratio $\theta_i^+ = \Delta z_{i-1/2} / \Delta z_{i+1/2}$. -/
noncomputable def jumpRatioPlus (X : Fin 4 → ℝ) : ℝ := stencilJumpLeft X / stencilJumpMid X
theorem jumpRatioPlus_def (X : Fin 4 → ℝ) :
    jumpRatioPlus X = stencilJumpLeft X / stencilJumpMid X := by rfl
@[simp, grind =] theorem jumpRatioPlus_apply (X : Fin 4 → ℝ) :
    jumpRatioPlus X = stencilJumpLeft X / stencilJumpMid X := by rfl
theorem jumpRatioPlus_eq_one_div (X : Fin 4 → ℝ) :
    jumpRatioPlus X = 1 / (stencilJumpMid X / stencilJumpLeft X) := by
  rw [jumpRatioPlus_def, one_div_div]
theorem jumpRatioMinus_mul_jumpRatioPlus {X : Fin 4 → ℝ} (hL : stencilJumpLeft X ≠ 0)
    (hM : stencilJumpMid X ≠ 0) :
    (stencilJumpMid X / stencilJumpLeft X) * jumpRatioPlus X = 1 := by
  rw [jumpRatioPlus_def]; field_simp [hL, hM]
/-- Right jump ratio $\theta_{i+1}^- = \Delta z_{i+3/2} / \Delta z_{i+1/2}$. -/
noncomputable def jumpRatioMinusNext (X : Fin 4 → ℝ) : ℝ := stencilJumpRight X / stencilJumpMid X
theorem jumpRatioMinusNext_def (X : Fin 4 → ℝ) :
    jumpRatioMinusNext X = stencilJumpRight X / stencilJumpMid X := by rfl
@[simp, grind =] theorem jumpRatioMinusNext_apply (X : Fin 4 → ℝ) :
    jumpRatioMinusNext X = stencilJumpRight X / stencilJumpMid X := by rfl
/-- Interface ratio $\psi^+(\theta_i^+, \theta_{i+1}^-) = (1 - \theta_{i+1}^-)/(1 - \theta_i^+)$. -/
noncomputable def psiRatioPlus (thetaPlus thetaMinus : ℝ) : ℝ :=
  (1 - thetaMinus) / (1 - thetaPlus)
theorem psiRatioPlus_def (thetaPlus thetaMinus : ℝ) :
    psiRatioPlus thetaPlus thetaMinus = (1 - thetaMinus) / (1 - thetaPlus) := by rfl
@[simp, grind =] theorem psiRatioPlus_apply (thetaPlus thetaMinus : ℝ) :
    psiRatioPlus thetaPlus thetaMinus = (1 - thetaMinus) / (1 - thetaPlus) := by rfl
/-- Reciprocal interface ratio $\psi^-(\theta_i^+, \theta_{i+1}^-) = 1 / \psi^+$. -/
noncomputable def psiRatioMinus (thetaPlus thetaMinus : ℝ) : ℝ :=
  1 / psiRatioPlus thetaPlus thetaMinus
theorem psiRatioMinus_def (thetaPlus thetaMinus : ℝ) :
    psiRatioMinus thetaPlus thetaMinus = 1 / psiRatioPlus thetaPlus thetaMinus := by rfl
@[simp, grind =] theorem psiRatioMinus_apply (thetaPlus thetaMinus : ℝ) :
    psiRatioMinus thetaPlus thetaMinus = 1 / psiRatioPlus thetaPlus thetaMinus := by rfl
theorem psiRatioMinus_eq_psiRatioPlus_swap (a b : ℝ) : psiRatioMinus a b = psiRatioPlus b a := by
  rw [psiRatioMinus_def, psiRatioPlus_def, psiRatioPlus_def, one_div_div]
theorem psiRatioPlus_mul_psiRatioMinus {a b : ℝ} (ha : a ≠ 1) (hb : b ≠ 1) :
    psiRatioPlus a b * psiRatioMinus a b = 1 := by
  rw [psiRatioMinus_def, psiRatioPlus_def]
  field_simp [sub_ne_zero.mpr ha.symm, sub_ne_zero.mpr hb.symm]
/-- Consistency box $[-3/8, 1/8]^2$ for WENO weight perturbations $(C_1, C_2)$. -/
def IsConsistentPerturbation (c : ℝ × ℝ) : Prop :=
  -3 / 8 ≤ c.1 ∧ c.1 ≤ 1 / 8 ∧ -3 / 8 ≤ c.2 ∧ c.2 ≤ 1 / 8
theorem isConsistentPerturbation_def (c : ℝ × ℝ) :
    IsConsistentPerturbation c ↔ -3 / 8 ≤ c.1 ∧ c.1 ≤ 1 / 8 ∧ -3 / 8 ≤ c.2 ∧ c.2 ≤ 1 / 8 := by rfl
@[simp, grind =] theorem isConsistentPerturbation_iff (c : ℝ × ℝ) :
    IsConsistentPerturbation c ↔ -3 / 8 ≤ c.1 ∧ c.1 ≤ 1 / 8 ∧ -3 / 8 ≤ c.2 ∧ c.2 ≤ 1 / 8 := by rfl
/-- Perturbation consistency is equivalent to all four WENO weights lying in $[0, 1]$. -/
theorem isConsistentPerturbation_iff_weights (c : ℝ × ℝ) :
    IsConsistentPerturbation c ↔
      0 ≤ spWenoW0 c.1 ∧ spWenoW0 c.1 ≤ 1 ∧ 0 ≤ spWenoW1 c.1 ∧ spWenoW1 c.1 ≤ 1 ∧
      0 ≤ spWenoWt0 c.2 ∧ spWenoWt0 c.2 ≤ 1 ∧ 0 ≤ spWenoWt1 c.2 ∧ spWenoWt1 c.2 ≤ 1 := by
  simp only [isConsistentPerturbation_iff, spWenoW1_apply, spWenoW0_apply,
    spWenoWt1_apply, spWenoWt0_apply]
  exact ⟨fun ⟨h1l, h1u, h2l, h2u⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨hw0l, _, hw1l, _, hwt0l, hwt0u, _, _⟩ ↦
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
/-- Sign-property factor $\tilde{w}_0(C_2)(1 - \theta_{i+1}^-) + w_1(C_1)(1 - \theta_i^+)$. -/
noncomputable def signPropFactor (thetaPlus thetaMinus : ℝ) (c : ℝ × ℝ) : ℝ :=
  spWenoWt0 c.2 * (1 - thetaMinus) + spWenoW1 c.1 * (1 - thetaPlus)
theorem signPropFactor_def (thetaPlus thetaMinus : ℝ) (c : ℝ × ℝ) :
    signPropFactor thetaPlus thetaMinus c =
      spWenoWt0 c.2 * (1 - thetaMinus) + spWenoW1 c.1 * (1 - thetaPlus) := by rfl
@[simp, grind =] theorem signPropFactor_apply (thetaPlus thetaMinus : ℝ) (c : ℝ × ℝ) :
    signPropFactor thetaPlus thetaMinus c =
      spWenoWt0 c.2 * (1 - thetaMinus) + spWenoW1 c.1 * (1 - thetaPlus) := by rfl
/-- Exact three-jump linear expansion of the unguarded WENO jump for any stencil $X$. -/
theorem reconMapP_jump_eq_linear (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    (reconMapP X c).2 - (reconMapP X c).1 =
      (c.1 - 1 / 8) * stencilJumpLeft X + (1 / 4 - c.1 - c.2) * stencilJumpMid X +
        (c.2 - 1 / 8) * stencilJumpRight X := by
  rw [reconMapP_snd_eq, reconMapP_fst_eq, stencilJumpLeft_def, stencilJumpMid_def,
    stencilJumpRight_def]; ring
theorem guardedReconJump_eq_linear_of_ne_zero {X : Fin 4 → ℝ} (hM : stencilJumpMid X ≠ 0)
    (c : ℝ × ℝ) : guardedReconJump X c =
      (c.1 - 1 / 8) * stencilJumpLeft X + (1 / 4 - c.1 - c.2) * stencilJumpMid X +
        (c.2 - 1 / 8) * stencilJumpRight X := by
  rw [guardedReconJump_def, guardedRecon_of_ne_zero hM, reconMapP_jump_eq_linear]
/-- Factorization of `guardedReconJump X c` via `signPropFactor` when $\Delta z_{i+1/2} \ne 0$. -/
theorem guardedReconJump_eq_signPropFactor {X : Fin 4 → ℝ} (hM : stencilJumpMid X ≠ 0)
    (c : ℝ × ℝ) : guardedReconJump X c =
      (1 / 2) * signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) c * stencilJumpMid X := by
  rw [guardedReconJump_eq_linear_of_ne_zero hM, signPropFactor_def, spWenoWt0_def, spWenoW1_def,
    spWenoW0_def, jumpRatioPlus_def, jumpRatioMinusNext_def]; field_simp [hM]; ring
/-- For $\Delta z_{i+1/2} \ne 0$, `guardedReconJump` satisfies `HasSignProperty` iff
`0 ≤ signPropFactor`. -/
theorem hasSignProperty_guardedReconJump_iff_of_ne_zero {X : Fin 4 → ℝ}
    (hM : stencilJumpMid X ≠ 0) (c : ℝ × ℝ) :
    HasSignProperty (stencilJumpMid X) (guardedReconJump X c) ↔
      0 ≤ signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) c := by
  rw [hasSignProperty_def, guardedReconJump_eq_signPropFactor hM]
  have hsq : 0 < stencilJumpMid X ^ 2 := sq_pos_of_ne_zero hM
  rw [show stencilJumpMid X *
      ((1 / 2) * signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) c * stencilJumpMid X) =
    (stencilJumpMid X ^ 2 / 2) * signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) c by ring]
  exact ⟨fun ⟨hmul, _⟩ ↦ nonneg_of_mul_nonneg_right hmul (by positivity),
    fun hsf ↦ ⟨mul_nonneg (by positivity) hsf, fun h0 ↦ (hM h0).elim⟩⟩
theorem hasSignProperty_guardedReconJump_of_eq_zero {X : Fin 4 → ℝ} (hM : stencilJumpMid X = 0)
    (c : ℝ × ℝ) : HasSignProperty (stencilJumpMid X) (guardedReconJump X c) := by
  rw [guardedReconJump_of_eq_zero hM]; exact hasSignProperty_zero_right _
theorem hasSignProperty_guardedReconJump_of_signPropFactor_nonneg {X : Fin 4 → ℝ} {c : ℝ × ℝ}
    (hsf : 0 ≤ signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) c) :
    HasSignProperty (stencilJumpMid X) (guardedReconJump X c) := by
  by_cases hM : stencilJumpMid X = 0
  · exact hasSignProperty_guardedReconJump_of_eq_zero hM c
  · exact (hasSignProperty_guardedReconJump_iff_of_ne_zero hM c).mpr hsf

/-- General consistent-perturbation three-jump bound on `|guardedReconJump X c|`. -/
theorem abs_guardedReconJump_le {X : Fin 4 → ℝ} {c : ℝ × ℝ} (hc : IsConsistentPerturbation c) :
    |guardedReconJump X c| ≤
      (1 / 2) * |stencilJumpLeft X| + |stencilJumpMid X| + (1 / 2) * |stencilJumpRight X| := by
  by_cases hM : stencilJumpMid X = 0
  · rw [guardedReconJump_of_eq_zero hM, abs_zero]; positivity
  · obtain ⟨h1l, h1u, h2l, h2u⟩ := (isConsistentPerturbation_def c).mp hc
    rw [guardedReconJump_eq_linear_of_ne_zero hM]
    have hc1 : |c.1 - 1 / 8| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc2 : |c.2 - 1 / 8| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcm : |1 / 4 - c.1 - c.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(c.1 - 1 / 8) * stencilJumpLeft X + (1 / 4 - c.1 - c.2) * stencilJumpMid X +
            (c.2 - 1 / 8) * stencilJumpRight X|
      _ ≤ |c.1 - 1 / 8| * |stencilJumpLeft X| + |1 / 4 - c.1 - c.2| * |stencilJumpMid X| +
          |c.2 - 1 / 8| * |stencilJumpRight X| := by
            simp only [← abs_mul]
            linarith [abs_add_le
                ((c.1 - 1 / 8) * stencilJumpLeft X + (1 / 4 - c.1 - c.2) * stencilJumpMid X)
                ((c.2 - 1 / 8) * stencilJumpRight X),
              abs_add_le ((c.1 - 1 / 8) * stencilJumpLeft X)
                ((1 / 4 - c.1 - c.2) * stencilJumpMid X)]
      _ ≤ (1 / 2) * |stencilJumpLeft X| + 1 * |stencilJumpMid X| +
          (1 / 2) * |stencilJumpRight X| := by gcongr
      _ = (1 / 2) * |stencilJumpLeft X| + |stencilJumpMid X| +
          (1 / 2) * |stencilJumpRight X| := by ring

/-- General inner-jump monotonicity condition for any consistent perturbations `cLeft`, `cRight`. -/
theorem guardedRecon_innerJump_sign_eq (z : ℤ → ℝ) (i : ℤ) {cLeft cRight : ℝ × ℝ}
    (hcL : IsConsistentPerturbation cLeft) (hcR : IsConsistentPerturbation cRight)
    (hSign : Real.sign (ifaceJump z i) = Real.sign (ifaceJump z (i - 1))) :
    Real.sign ((guardedRecon (gridStencil z i) cRight).1 -
      (guardedRecon (gridStencil z (i - 1)) cLeft).2) = Real.sign (ifaceJump z i) := by
  set dR := ifaceJump z i; set dL := ifaceJump z (i - 1)
  have hmidR : stencilJumpMid (gridStencil z i) = dR := stencilJumpMid_gridStencil z i
  have hmidL : stencilJumpMid (gridStencil z (i - 1)) = dL := stencilJumpMid_gridStencil z (i - 1)
  by_cases hdR : dR = 0
  · have hdL : dL = 0 := Real.sign_eq_zero_iff.mp (by rw [← hSign, hdR, Real.sign_zero])
    rw [guardedRecon_of_eq_zero (hmidR.trans hdR), guardedRecon_of_eq_zero (hmidL.trans hdL)]
    simp [gridStencil_one, gridStencil_two, sub_add_cancel, hdR]
  · have hdL : dL ≠ 0 := fun h0 ↦
      hdR (Real.sign_eq_zero_iff.mp (by rw [hSign, h0, Real.sign_zero]))
    rw [guardedRecon_of_ne_zero (hmidR ▸ hdR), guardedRecon_of_ne_zero (hmidL ▸ hdL)]
    obtain ⟨hcL1l, hcL1u, hcL2l, hcL2u⟩ := (isConsistentPerturbation_def cLeft).mp hcL
    obtain ⟨hcR1l, hcR1u, hcR2l, hcR2u⟩ := (isConsistentPerturbation_def cRight).mp hcR
    rw [show (reconMapP (gridStencil z i) cRight).1 -
        (reconMapP (gridStencil z (i - 1)) cLeft).2 =
      (1 / 2 + cRight.1 - cLeft.2) * dR + (1 / 2 + cLeft.2 - cRight.1) * dL by
      simp only [reconMapP_fst, reconMapP_snd, weno3Left_apply, weno3Right_apply,
        spWenoW0_apply, spWenoW1_apply, spWenoWt0_apply, spWenoWt1_apply, gridStencil_zero,
        gridStencil_one, gridStencil_two, gridStencil_three, dR, dL, ifaceJump_apply]
      rw [sub_add_cancel i 1, show i - 1 + 2 = i + 1 by ring]; ring]
    set α := 1 / 2 + cRight.1 - cLeft.2; set β := 1 / 2 + cLeft.2 - cRight.1
    have hα : 0 ≤ α := by dsimp [α]; linarith
    have hβ : 0 ≤ β := by dsimp [β]; linarith
    have hsum : α + β = 1 := by dsimp [α, β]; ring
    rcases lt_or_gt_of_ne hdR with hdR_neg | hdR_pos
    · have hdL_neg : dL < 0 := (lt_or_gt_of_ne hdL).resolve_right fun hlp ↦ by
        rw [Real.sign_of_neg hdR_neg, Real.sign_of_pos hlp] at hSign; norm_num at hSign
      have hle : α * dR + β * dL ≤ (α + β) * max dR dL := by
        linarith [mul_le_mul_of_nonneg_left (le_max_left dR dL) hα,
          mul_le_mul_of_nonneg_left (le_max_right dR dL) hβ]
      rw [hsum, one_mul] at hle
      rw [Real.sign_of_neg (lt_of_le_of_lt hle (max_lt hdR_neg hdL_neg)), Real.sign_of_neg hdR_neg]
    · have hdL_pos : 0 < dL := (lt_or_gt_of_ne hdL).resolve_left fun hln ↦ by
        rw [Real.sign_of_pos hdR_pos, Real.sign_of_neg hln] at hSign; norm_num at hSign
      have hge : (α + β) * min dR dL ≤ α * dR + β * dL := by
        linarith [mul_le_mul_of_nonneg_left (min_le_left dR dL) hα,
          mul_le_mul_of_nonneg_left (min_le_right dR dL) hβ]
      rw [hsum, one_mul] at hge
      rw [Real.sign_of_pos (lt_of_lt_of_le (lt_min hdR_pos hdL_pos) hge), Real.sign_of_pos hdR_pos]

/-- Reversed four-cell stencil $[X_3, X_2, X_1, X_0]$ mirrored across interface $i + 1/2$. -/
def mirrorStencil (X : Fin 4 → ℝ) : Fin 4 → ℝ := ![X 3, X 2, X 1, X 0]
theorem mirrorStencil_def (X : Fin 4 → ℝ) : mirrorStencil X = ![X 3, X 2, X 1, X 0] := by rfl
@[simp, grind =] theorem mirrorStencil_zero (X : Fin 4 → ℝ) : mirrorStencil X 0 = X 3 := by rfl
@[simp, grind =] theorem mirrorStencil_one (X : Fin 4 → ℝ) : mirrorStencil X 1 = X 2 := by rfl
@[simp, grind =] theorem mirrorStencil_two (X : Fin 4 → ℝ) : mirrorStencil X 2 = X 1 := by rfl
@[simp, grind =] theorem mirrorStencil_three (X : Fin 4 → ℝ) : mirrorStencil X 3 = X 0 := by rfl
@[simp, grind =] theorem stencilJumpLeft_mirrorStencil (X : Fin 4 → ℝ) :
    stencilJumpLeft (mirrorStencil X) = -stencilJumpRight X := by
  simp only [stencilJumpLeft_def, stencilJumpRight_def, mirrorStencil_one, mirrorStencil_zero]; ring
@[simp, grind =] theorem stencilJumpMid_mirrorStencil (X : Fin 4 → ℝ) :
    stencilJumpMid (mirrorStencil X) = -stencilJumpMid X := by
  simp only [stencilJumpMid_def, mirrorStencil_two, mirrorStencil_one]; ring
@[simp, grind =] theorem stencilJumpRight_mirrorStencil (X : Fin 4 → ℝ) :
    stencilJumpRight (mirrorStencil X) = -stencilJumpLeft X := by
  simp only [stencilJumpRight_def, stencilJumpLeft_def, mirrorStencil_three, mirrorStencil_two]
  ring
theorem jumpRatioPlus_neg (X : Fin 4 → ℝ) :
    jumpRatioPlus (-X) = jumpRatioPlus X := by simp [neg_div_neg_eq]
theorem jumpRatioMinusNext_neg (X : Fin 4 → ℝ) :
    jumpRatioMinusNext (-X) = jumpRatioMinusNext X := by simp [neg_div_neg_eq]
theorem jumpRatioPlus_mirrorStencil (X : Fin 4 → ℝ) :
    jumpRatioPlus (mirrorStencil X) = jumpRatioMinusNext X := by simp [neg_div_neg_eq]
theorem jumpRatioMinusNext_mirrorStencil (X : Fin 4 → ℝ) :
    jumpRatioMinusNext (mirrorStencil X) = jumpRatioPlus X := by simp [neg_div_neg_eq]
theorem reconMapP_neg (X : Fin 4 → ℝ) (c : ℝ × ℝ) : reconMapP (-X) c = -reconMapP X c := by
  ext <;> simp only [reconMapP_fst, reconMapP_snd, weno3Left_apply, weno3Right_apply,
    Pi.neg_apply, Prod.fst_neg, Prod.snd_neg] <;> ring
theorem guardedRecon_neg (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    guardedRecon (-X) c = -guardedRecon X c := by
  by_cases hM : stencilJumpMid X = 0
  · rw [guardedRecon_of_eq_zero (by rw [stencilJumpMid_neg, hM, neg_zero]),
      guardedRecon_of_eq_zero hM]; ext <;> simp
  · rw [guardedRecon_of_ne_zero (by rw [stencilJumpMid_neg]; exact neg_ne_zero.mpr hM),
      guardedRecon_of_ne_zero hM, reconMapP_neg]
theorem guardedReconJump_neg (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    guardedReconJump (-X) c = -guardedReconJump X c := by
  rw [guardedReconJump_def, guardedRecon_neg, guardedReconJump_def]
  simp only [Prod.snd_neg, Prod.fst_neg]; ring
theorem reconMapP_mirrorStencil (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    reconMapP (mirrorStencil X) c.swap = (reconMapP X c).swap := by
  ext <;> simp only [reconMapP_fst, reconMapP_snd, weno3Left_apply, weno3Right_apply,
    spWenoW0_apply, spWenoW1_apply, spWenoWt0_apply, spWenoWt1_apply, mirrorStencil_zero,
    mirrorStencil_one, mirrorStencil_two, mirrorStencil_three, Prod.fst_swap, Prod.snd_swap] <;>
    ring
theorem guardedRecon_mirrorStencil (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    guardedRecon (mirrorStencil X) c.swap = (guardedRecon X c).swap := by
  by_cases hM : stencilJumpMid X = 0
  · rw [guardedRecon_of_eq_zero (by rw [stencilJumpMid_mirrorStencil, hM, neg_zero]),
      guardedRecon_of_eq_zero hM]; simp
  · rw [guardedRecon_of_ne_zero (by rw [stencilJumpMid_mirrorStencil]; exact neg_ne_zero.mpr hM),
      guardedRecon_of_ne_zero hM, reconMapP_mirrorStencil]
theorem guardedReconJump_mirrorStencil (X : Fin 4 → ℝ) (c : ℝ × ℝ) :
    guardedReconJump (mirrorStencil X) c.swap = -guardedReconJump X c := by
  rw [guardedReconJump_def, guardedRecon_mirrorStencil, guardedReconJump_def]
  simp only [Prod.snd_swap, Prod.fst_swap]; ring
/-- Sufficient feature-invariance condition for negation symmetry of `guardedRecon`. -/
theorem negation_symmetry_of_feature_map (F : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ) (X : Fin 4 → ℝ) :
    let C : (Fin 4 → ℝ) → ℝ × ℝ := fun Y ↦
      F (jumpRatioPlus Y) (jumpRatioMinusNext Y) |stencilJumpMid Y| (|Y 1| + |Y 2|)
    C (-X) = C X ∧ guardedRecon (-X) (C (-X)) = -guardedRecon X (C X) := by
  intro C; have hC : C (-X) = C X := by dsimp only [C]; simp [abs_neg]
  exact ⟨hC, by rw [hC, guardedRecon_neg]⟩
/-- Sufficient feature-swap condition $C_1(a,b,s,t) = C_2(b,a,s,t)$ for the mirror property. -/
theorem mirror_property_of_feature_swap (c1Feat c2Feat : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hSwap : ∀ a b s t : ℝ, c1Feat a b s t = c2Feat b a s t) (X : Fin 4 → ℝ) :
    let C : (Fin 4 → ℝ) → ℝ × ℝ := fun Y ↦
      (c1Feat (jumpRatioPlus Y) (jumpRatioMinusNext Y) |stencilJumpMid Y| (|Y 1| + |Y 2|),
       c2Feat (jumpRatioPlus Y) (jumpRatioMinusNext Y) |stencilJumpMid Y| (|Y 1| + |Y 2|))
    C (mirrorStencil X) = (C X).swap ∧
      guardedRecon (mirrorStencil X) (C (mirrorStencil X)) = (guardedRecon X (C X)).swap := by
  intro C
  have hC : C (mirrorStencil X) = (C X).swap := by
    dsimp only [C]
    simp only [jumpRatioPlus_mirrorStencil, jumpRatioMinusNext_mirrorStencil,
      stencilJumpMid_mirrorStencil, abs_neg, mirrorStencil_one, mirrorStencil_two]
    rw [add_comm |X 2| |X 1|, hSwap, ← hSwap (jumpRatioPlus X) (jumpRatioMinusNext X)]; rfl
  exact ⟨hC, by rw [hC, guardedRecon_mirrorStencil]⟩

/-! ### SP-WENO Formulation and Its Six Enumerated Properties -/

/-- Auxiliary ratio $\kappa^+(\theta_i^+, \theta_{i+1}^-)$. -/
noncomputable def spWenoKappaPlus (thetaPlus thetaMinus : ℝ) : ℝ :=
  if thetaPlus ≠ 1 ∧ psiRatioPlus thetaPlus thetaMinus ≠ -1 then
    1 / (1 + psiRatioPlus thetaPlus thetaMinus) else 1
theorem spWenoKappaPlus_def (thetaPlus thetaMinus : ℝ) :
    spWenoKappaPlus thetaPlus thetaMinus =
      if thetaPlus ≠ 1 ∧ psiRatioPlus thetaPlus thetaMinus ≠ -1 then
        1 / (1 + psiRatioPlus thetaPlus thetaMinus) else 1 := by rfl
theorem spWenoKappaPlus_of_cond {thetaPlus thetaMinus : ℝ}
    (h1 : thetaPlus ≠ 1) (h2 : psiRatioPlus thetaPlus thetaMinus ≠ -1) :
    spWenoKappaPlus thetaPlus thetaMinus = 1 / (1 + psiRatioPlus thetaPlus thetaMinus) := by
  rw [spWenoKappaPlus_def, ite_eq_left ⟨h1, h2⟩]
/-- Auxiliary ratio $\kappa^-(\theta_i^+, \theta_{i+1}^-)$ defined by swapping jump ratios. -/
noncomputable def spWenoKappaMinus (thetaPlus thetaMinus : ℝ) : ℝ :=
  spWenoKappaPlus thetaMinus thetaPlus
theorem spWenoKappaMinus_def (thetaPlus thetaMinus : ℝ) :
    spWenoKappaMinus thetaPlus thetaMinus = spWenoKappaPlus thetaMinus thetaPlus := by rfl
@[simp, grind =] theorem spWenoKappaMinus_apply (thetaPlus thetaMinus : ℝ) :
    spWenoKappaMinus thetaPlus thetaMinus = spWenoKappaPlus thetaMinus thetaPlus := by rfl
/-- Classical SP-WENO left perturbation $C_1(\theta_i^+, \theta_{i+1}^-)$. -/
noncomputable def spWenoC1 (thetaPlus thetaMinus : ℝ) : ℝ :=
  if thetaPlus = 1 then -3 / 8
  else if psiRatioPlus thetaPlus thetaMinus < 0 then
    if psiRatioPlus thetaPlus thetaMinus = -1 then 0
    else (1 / 8) * (spWenoKappaPlus thetaPlus thetaMinus /
      (spWenoKappaPlus thetaPlus thetaMinus ^ 2 + spWenoKappaMinus thetaPlus thetaMinus ^ 2))
  else if |thetaPlus| ≤ 1 then -3 / 8 else 1 / 8
theorem spWenoC1_def (thetaPlus thetaMinus : ℝ) :
    spWenoC1 thetaPlus thetaMinus =
      if thetaPlus = 1 then -3 / 8
      else if psiRatioPlus thetaPlus thetaMinus < 0 then
        if psiRatioPlus thetaPlus thetaMinus = -1 then 0
        else (1 / 8) * (spWenoKappaPlus thetaPlus thetaMinus /
          (spWenoKappaPlus thetaPlus thetaMinus ^ 2 + spWenoKappaMinus thetaPlus thetaMinus ^ 2))
      else if |thetaPlus| ≤ 1 then -3 / 8 else 1 / 8 := by rfl
/-- Classical SP-WENO right perturbation $C_2(\theta_i^+, \theta_{i+1}^-)$. -/
noncomputable def spWenoC2 (thetaPlus thetaMinus : ℝ) : ℝ := spWenoC1 thetaMinus thetaPlus
theorem spWenoC2_def (thetaPlus thetaMinus : ℝ) :
    spWenoC2 thetaPlus thetaMinus = spWenoC1 thetaMinus thetaPlus := by rfl
@[simp, grind =] theorem spWenoC2_apply (thetaPlus thetaMinus : ℝ) :
    spWenoC2 thetaPlus thetaMinus = spWenoC1 thetaMinus thetaPlus := by rfl
/-- Classical SP-WENO perturbation pair $(C_1, C_2)$ evaluated on stencil $X$. -/
noncomputable def spWenoPerturbations (X : Fin 4 → ℝ) : ℝ × ℝ :=
  (spWenoC1 (jumpRatioPlus X) (jumpRatioMinusNext X),
   spWenoC2 (jumpRatioPlus X) (jumpRatioMinusNext X))
theorem spWenoPerturbations_def (X : Fin 4 → ℝ) :
    spWenoPerturbations X = (spWenoC1 (jumpRatioPlus X) (jumpRatioMinusNext X),
      spWenoC2 (jumpRatioPlus X) (jumpRatioMinusNext X)) := by rfl
@[simp, grind =] theorem spWenoPerturbations_fst (X : Fin 4 → ℝ) :
    (spWenoPerturbations X).1 = spWenoC1 (jumpRatioPlus X) (jumpRatioMinusNext X) := by rfl
@[simp, grind =] theorem spWenoPerturbations_snd (X : Fin 4 → ℝ) :
    (spWenoPerturbations X).2 = spWenoC2 (jumpRatioPlus X) (jumpRatioMinusNext X) := by rfl
/-- Classical SP-WENO guarded interface reconstruction $(z_{i+1/2}^-, z_{i+1/2}^+)$. -/
noncomputable def spWenoRecon (X : Fin 4 → ℝ) : ℝ × ℝ := guardedRecon X (spWenoPerturbations X)
theorem spWenoRecon_def (X : Fin 4 → ℝ) :
    spWenoRecon X = guardedRecon X (spWenoPerturbations X) := by rfl
@[simp, grind =] theorem spWenoRecon_apply (X : Fin 4 → ℝ) :
    spWenoRecon X = guardedRecon X (spWenoPerturbations X) := by rfl
/-- Classical SP-WENO reconstructed jump $\llbracket z \rrbracket_{i+1/2}$. -/
noncomputable def spWenoJump (X : Fin 4 → ℝ) : ℝ := guardedReconJump X (spWenoPerturbations X)
theorem spWenoJump_def (X : Fin 4 → ℝ) :
    spWenoJump X = guardedReconJump X (spWenoPerturbations X) := by rfl
@[simp, grind =] theorem spWenoJump_apply (X : Fin 4 → ℝ) :
    spWenoJump X = guardedReconJump X (spWenoPerturbations X) := by rfl
/-- The C-region where one jump ratio lies below $1$ and the other lies above $1$. -/
def InCRegion (thetaPlus thetaMinus : ℝ) : Prop :=
  (thetaPlus < 1 ∧ 1 < thetaMinus) ∨ (1 < thetaPlus ∧ thetaMinus < 1)
theorem inCRegion_def (thetaPlus thetaMinus : ℝ) :
    InCRegion thetaPlus thetaMinus ↔
      (thetaPlus < 1 ∧ 1 < thetaMinus) ∨ (1 < thetaPlus ∧ thetaMinus < 1) := by rfl
@[simp, grind =] theorem inCRegion_iff (thetaPlus thetaMinus : ℝ) :
    InCRegion thetaPlus thetaMinus ↔
      (thetaPlus < 1 ∧ 1 < thetaMinus) ∨ (1 < thetaPlus ∧ thetaMinus < 1) := by rfl
/-- Decidability of `InCRegion` on real jump ratios. -/
noncomputable instance instDecidableInCRegion (thetaPlus thetaMinus : ℝ) :
    Decidable (InCRegion thetaPlus thetaMinus) := by classical exact inferInstance
theorem inCRegion_swap_iff (a b : ℝ) : InCRegion b a ↔ InCRegion a b := by
  simp only [inCRegion_iff]; tauto
theorem inCRegion_iff_psiRatioPlus_neg (a b : ℝ) :
    InCRegion a b ↔ a ≠ 1 ∧ psiRatioPlus a b < 0 := by
  rw [inCRegion_def, psiRatioPlus_def]; constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨ne_of_lt ha, div_neg_of_neg_of_pos (by linarith) (by linarith)⟩
    · exact ⟨ne_of_gt ha, div_neg_of_pos_of_neg (by linarith) (by linarith)⟩
  · rintro ⟨ha, hpsi⟩
    rcases lt_or_gt_of_ne ha with ha_lt | ha_gt
    · refine Or.inl ⟨ha_lt, ?_⟩
      by_contra hnb; push Not at hnb
      linarith [div_nonneg (by linarith : 0 ≤ 1 - b) (by linarith : 0 ≤ 1 - a)]
    · refine Or.inr ⟨ha_gt, ?_⟩
      by_contra hnb; push Not at hnb
      linarith [div_nonneg_of_nonpos (by linarith : 1 - b ≤ 0) (by linarith : 1 - a ≤ 0)]
private lemma spWenoC1_of_psi_neg_ne_neg_one {a b : ℝ} (ha : a ≠ 1)
    (hpsi : psiRatioPlus a b < 0) (hne : psiRatioPlus a b ≠ -1) :
    spWenoC1 a b = (1 / 8) * ((1 + psiRatioPlus a b) / (1 + psiRatioPlus a b ^ 2)) := by
  have hC : InCRegion a b := (inCRegion_iff_psiRatioPlus_neg a b).mpr ⟨ha, hpsi⟩
  obtain ⟨hb, _⟩ := (inCRegion_iff_psiRatioPlus_neg b a).mp ((inCRegion_swap_iff a b).mpr hC)
  have hpsi_nz : psiRatioPlus a b ≠ 0 := ne_of_lt hpsi
  have hpsib_eq : psiRatioPlus b a = 1 / psiRatioPlus a b := by
    rw [← psiRatioMinus_eq_psiRatioPlus_swap, psiRatioMinus_def]
  have hneb : psiRatioPlus b a ≠ -1 := by
    rw [hpsib_eq]; intro hEq; apply hne
    have hmul := congrArg (· * psiRatioPlus a b) hEq
    change (1 / psiRatioPlus a b) * psiRatioPlus a b = (-1) * psiRatioPlus a b at hmul
    rw [one_div_mul_cancel hpsi_nz] at hmul; linarith
  have h1p : 1 + psiRatioPlus a b ≠ 0 := fun h0 ↦ hne (by linarith)
  have hk2 : spWenoKappaPlus b a = psiRatioPlus a b / (1 + psiRatioPlus a b) := by
    rw [spWenoKappaPlus_of_cond hb hneb, hpsib_eq,
      show 1 + 1 / psiRatioPlus a b = (1 + psiRatioPlus a b) / psiRatioPlus a b by
        field_simp [hpsi_nz]; ring, one_div_div]
  have hden : 1 + psiRatioPlus a b ^ 2 ≠ 0 := by positivity
  rw [spWenoC1_def, ite_eq_right ha, ite_eq_left hpsi, ite_eq_right hne,
    spWenoKappaMinus_def, spWenoKappaPlus_of_cond ha hne, hk2]; field_simp [h1p, hden]
private lemma spWenoC1_bounds (a b : ℝ) : -3 / 8 ≤ spWenoC1 a b ∧ spWenoC1 a b ≤ 1 / 8 := by
  by_cases ha : a = 1
  · rw [spWenoC1_def, ite_eq_left ha]; constructor <;> norm_num
  · by_cases hpsi : psiRatioPlus a b < 0
    · by_cases hne : psiRatioPlus a b = -1
      · rw [spWenoC1_def, ite_eq_right ha, ite_eq_left hpsi, ite_eq_left hne]; norm_num
      · rw [spWenoC1_of_psi_neg_ne_neg_one ha hpsi hne]
        set p := psiRatioPlus a b
        have hden : 0 < 1 + p ^ 2 := by positivity
        have hdiv_l : -3 ≤ (1 + p) / (1 + p ^ 2) :=
          (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg (p + 1 / 6)])
        have hdiv_u : (1 + p) / (1 + p ^ 2) ≤ 1 :=
          (div_le_one hden).mpr (by nlinarith [sq_nonneg p])
        exact ⟨by linarith, by linarith⟩
    · rw [spWenoC1_def, ite_eq_right ha, ite_eq_right hpsi]; split_ifs <;> norm_num
/-- SP-WENO Property 1 (Consistency): `spWenoPerturbations X` lies in $[-3/8, 1/8]^2$. -/
theorem spWenoPerturbations_consistent (X : Fin 4 → ℝ) :
    IsConsistentPerturbation (spWenoPerturbations X) := by
  rw [isConsistentPerturbation_def, spWenoPerturbations_def]
  exact ⟨(spWenoC1_bounds _ _).1, (spWenoC1_bounds _ _).2,
    (spWenoC1_bounds _ _).1, (spWenoC1_bounds _ _).2⟩

/-- In the C-region, `signPropFactor` vanishes on the classical SP-WENO perturbations. -/
theorem signPropFactor_spWeno_of_inCRegion {a b : ℝ} (hC : InCRegion a b) :
    signPropFactor a b (spWenoC1 a b, spWenoC2 a b) = 0 := by
  obtain ⟨ha, hpsi⟩ := (inCRegion_iff_psiRatioPlus_neg a b).mp hC
  obtain ⟨hb, hpsib⟩ := (inCRegion_iff_psiRatioPlus_neg b a).mp ((inCRegion_swap_iff a b).mpr hC)
  have hrel : 1 - b = psiRatioPlus a b * (1 - a) := by
    rw [psiRatioPlus_def, div_mul_cancel₀ _ (sub_ne_zero.mpr ha.symm)]
  have hpsib_eq : psiRatioPlus b a = 1 / psiRatioPlus a b := by
    rw [← psiRatioMinus_eq_psiRatioPlus_swap, psiRatioMinus_def]
  by_cases hne : psiRatioPlus a b = -1
  · have hneb : psiRatioPlus b a = -1 := by rw [hpsib_eq, hne]; norm_num
    rw [spWenoC2_def, spWenoC1_def, ite_eq_right ha, ite_eq_left hpsi, ite_eq_left hne,
      spWenoC1_def, ite_eq_right hb, ite_eq_left hpsib, ite_eq_left hneb,
      signPropFactor_def, spWenoWt0_def, spWenoW1_def, spWenoW0_def, hrel, hne]; ring
  · have hpsi_nz : psiRatioPlus a b ≠ 0 := ne_of_lt hpsi
    have hneb : psiRatioPlus b a ≠ -1 := by
      rw [hpsib_eq]; intro hEq; apply hne
      have hmul := congrArg (· * psiRatioPlus a b) hEq
      change (1 / psiRatioPlus a b) * psiRatioPlus a b = (-1) * psiRatioPlus a b at hmul
      rw [one_div_mul_cancel hpsi_nz] at hmul; linarith
    rw [spWenoC2_def, spWenoC1_of_psi_neg_ne_neg_one ha hpsi hne,
      spWenoC1_of_psi_neg_ne_neg_one hb hpsib hneb, hpsib_eq,
      signPropFactor_def, spWenoWt0_def, spWenoW1_def, spWenoW0_def, hrel]
    have hden : 1 + psiRatioPlus a b ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (1 / psiRatioPlus a b) ^ 2 ≠ 0 := by positivity
    field_simp [hpsi_nz, hden, hden2]; ring

private lemma spWeno_term_bounds_of_psi_nonneg {a b : ℝ} (hpsi : 0 ≤ psiRatioPlus a b) :
    0 ≤ spWenoW1 (spWenoC1 a b) * (1 - a) ∧ spWenoW1 (spWenoC1 a b) * (1 - a) ≤ 2 := by
  by_cases ha : a = 1
  · subst ha; simp
  · rw [spWenoC1_def, ite_eq_right ha, ite_eq_right (not_lt.mpr hpsi)]
    split_ifs with habs
    · obtain ⟨hal, hau⟩ := abs_le.mp habs
      rw [spWenoW1_def, spWenoW0_def]; constructor <;> linarith
    · rw [spWenoW1_def, spWenoW0_def]; norm_num

private lemma signPropFactor_spWeno_bounds (a b : ℝ) :
    0 ≤ signPropFactor a b (spWenoC1 a b, spWenoC2 a b) ∧
      signPropFactor a b (spWenoC1 a b, spWenoC2 a b) ≤ 4 := by
  by_cases hC : InCRegion a b
  · rw [signPropFactor_spWeno_of_inCRegion hC]; norm_num
  · have hpsi_a : 0 ≤ psiRatioPlus a b := by
      by_cases ha : a = 1
      · rw [psiRatioPlus_def, ha, sub_self, div_zero]
      · by_contra hneg; push Not at hneg
        exact hC ((inCRegion_iff_psiRatioPlus_neg a b).mpr ⟨ha, hneg⟩)
    have hpsi_b : 0 ≤ psiRatioPlus b a := by
      by_cases hb : b = 1
      · rw [psiRatioPlus_def, hb, sub_self, div_zero]
      · by_contra hneg; push Not at hneg
        exact hC ((inCRegion_swap_iff a b).mp
          ((inCRegion_iff_psiRatioPlus_neg b a).mpr ⟨hb, hneg⟩))
    obtain ⟨h1l, h1u⟩ := spWeno_term_bounds_of_psi_nonneg hpsi_a
    obtain ⟨h2l, h2u⟩ := spWeno_term_bounds_of_psi_nonneg hpsi_b
    rw [signPropFactor_def, show spWenoWt0 (spWenoC2 a b) = spWenoW1 (spWenoC1 b a) by
      rw [spWenoC2_def, spWenoWt0_def, spWenoW1_def, spWenoW0_def]; ring]
    exact ⟨by linarith, by linarith⟩

/-- SP-WENO Property 2 (Sign Property): `spWenoJump X` satisfies `HasSignProperty`. -/
theorem spWenoJump_hasSignProperty (X : Fin 4 → ℝ) :
    HasSignProperty (stencilJumpMid X) (spWenoJump X) := by
  rw [spWenoJump_def, spWenoPerturbations_def]
  exact hasSignProperty_guardedReconJump_of_signPropFactor_nonneg
    (signPropFactor_spWeno_bounds (jumpRatioPlus X) (jumpRatioMinusNext X)).1

theorem spWenoJump_eq_zero_of_inCRegion {X : Fin 4 → ℝ}
    (hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)) : spWenoJump X = 0 := by
  rw [spWenoJump_def]
  by_cases hM : stencilJumpMid X = 0
  · exact guardedReconJump_of_eq_zero hM _
  · rw [guardedReconJump_eq_signPropFactor hM, spWenoPerturbations_def,
      signPropFactor_spWeno_of_inCRegion hC]; ring

/-- SP-WENO Property 3 (Negation Symmetry) of perturbations, reconstruction, and jump. -/
@[simp, grind =] theorem spWenoPerturbations_neg (X : Fin 4 → ℝ) :
    spWenoPerturbations (-X) = spWenoPerturbations X := by
  rw [spWenoPerturbations_def, spWenoPerturbations_def, jumpRatioPlus_neg, jumpRatioMinusNext_neg]
theorem spWenoRecon_neg (X : Fin 4 → ℝ) : spWenoRecon (-X) = -spWenoRecon X := by
  rw [spWenoRecon_def, spWenoPerturbations_neg, guardedRecon_neg, ← spWenoRecon_def]
theorem spWenoJump_neg (X : Fin 4 → ℝ) : spWenoJump (-X) = -spWenoJump X := by
  rw [spWenoJump_def, spWenoPerturbations_neg, guardedReconJump_neg, ← spWenoJump_def]

/-- SP-WENO Property 4 (Mirror Property) of perturbations and reconstruction. -/
theorem spWenoPerturbations_mirrorStencil (X : Fin 4 → ℝ) :
    spWenoPerturbations (mirrorStencil X) = (spWenoPerturbations X).swap := by
  simp [spWenoPerturbations_def]
theorem spWenoRecon_mirrorStencil (X : Fin 4 → ℝ) :
    spWenoRecon (mirrorStencil X) = (spWenoRecon X).swap := by
  rw [spWenoRecon_def, spWenoPerturbations_mirrorStencil, guardedRecon_mirrorStencil,
    ← spWenoRecon_def]

/-- SP-WENO Property 5 (Inner Jump Condition) on any grid $z : \mathbb{Z} \to \mathbb{R}$. -/
theorem spWeno_innerJump_sign_eq (z : ℤ → ℝ) (i : ℤ)
    (hSign : Real.sign (ifaceJump z i) = Real.sign (ifaceJump z (i - 1))) :
    Real.sign ((spWenoRecon (gridStencil z i)).1 - (spWenoRecon (gridStencil z (i - 1))).2) =
      Real.sign (ifaceJump z i) := by
  rw [spWenoRecon_def, spWenoRecon_def]
  exact guardedRecon_innerJump_sign_eq z i
    (spWenoPerturbations_consistent _) (spWenoPerturbations_consistent _) hSign

/-- SP-WENO Property 6 (Sharp Jump Bound): $|\llbracket z \rrbracket_{i+1/2}| \le
2 |\Delta z_{i+1/2}|$. -/
theorem abs_spWenoJump_le (X : Fin 4 → ℝ) : |spWenoJump X| ≤ 2 * |stencilJumpMid X| := by
  rw [spWenoJump_def]
  by_cases hM : stencilJumpMid X = 0
  · rw [guardedReconJump_of_eq_zero hM, hM, abs_zero, mul_zero]
  · obtain ⟨hsf0, hsf4⟩ := signPropFactor_spWeno_bounds (jumpRatioPlus X) (jumpRatioMinusNext X)
    rw [guardedReconJump_eq_signPropFactor hM, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), spWenoPerturbations_def, abs_of_nonneg hsf0]
    nlinarith [abs_nonneg (stencilJumpMid X)]

/-! ### SP-WENOc Formulation, Source Discrepancy Counterexample, and Clamped Repair -/

/-- Cubic interface jump modifier $\mathcal{G}(X)$ used in SP-WENOc. -/
noncomputable def spWenocG (X : Fin 4 → ℝ) : ℝ :=
  (min (|stencilJumpMid X| / (0.5 * (|X 1| + |X 2|))) |stencilJumpMid X|) ^ 3
theorem spWenocG_def (X : Fin 4 → ℝ) :
    spWenocG X = (min (|stencilJumpMid X| / (0.5 * (|X 1| + |X 2|))) |stencilJumpMid X|) ^ 3 := by
  rfl
@[simp, grind =] theorem spWenocG_apply (X : Fin 4 → ℝ) :
    spWenocG X = (min (|stencilJumpMid X| / (0.5 * (|X 1| + |X 2|))) |stencilJumpMid X|) ^ 3 := by
  rfl

theorem spWenocG_nonneg (X : Fin 4 → ℝ) : 0 ≤ spWenocG X := by
  rw [spWenocG_def]
  exact pow_nonneg (le_min (div_nonneg (abs_nonneg _) (by positivity)) (abs_nonneg _)) 3
theorem spWenocG_pos_of_ne_zero {X : Fin 4 → ℝ} (hM : stencilJumpMid X ≠ 0) :
    0 < spWenocG X := by
  rw [spWenocG_def]
  have habs : 0 < |stencilJumpMid X| := abs_pos.mpr hM
  have htri : |stencilJumpMid X| ≤ |X 1| + |X 2| := by
    rw [stencilJumpMid_def]; linarith [abs_sub (X 2) (X 1)]
  exact pow_pos (lt_min (div_pos habs (by linarith)) habs) 3
theorem spWenocG_le_eight (X : Fin 4 → ℝ) : spWenocG X ≤ 8 := by
  by_cases hM : stencilJumpMid X = 0
  · rw [spWenocG_def, hM, abs_zero, zero_div, min_self]; norm_num
  · rw [spWenocG_def]
    have habs : 0 < |stencilJumpMid X| := abs_pos.mpr hM
    have htri : |stencilJumpMid X| ≤ |X 1| + |X 2| := by
      rw [stencilJumpMid_def]; linarith [abs_sub (X 2) (X 1)]
    have hden : 0 < 0.5 * (|X 1| + |X 2|) := by linarith
    have hq : |stencilJumpMid X| / (0.5 * (|X 1| + |X 2|)) ≤ 2 :=
      (div_le_iff₀ hden).mpr (by linarith)
    exact le_trans (pow_le_pow_left₀ (le_min (div_nonneg habs.le hden.le) habs.le)
      (le_trans (min_le_left _ _) hq) 3) (by norm_num)

theorem spWenocG_neg (X : Fin 4 → ℝ) : spWenocG (-X) = spWenocG X := by
  simp [abs_neg]
theorem spWenocG_mirrorStencil (X : Fin 4 → ℝ) :
    spWenocG (mirrorStencil X) = spWenocG X := by
  simp only [spWenocG_def, stencilJumpMid_mirrorStencil, abs_neg,
    mirrorStencil_one, mirrorStencil_two]; rw [add_comm |X 2| |X 1|]

/-- Unclipped SP-WENOc perturbations $(\overline{C}_1, \overline{C}_2)$ in the C-region. -/
noncomputable def spWenocUnclippedPerturbations (X : Fin 4 → ℝ) : ℝ × ℝ :=
  if InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X) then
    ((spWenoPerturbations X).1 - (1 / 4) * (spWenocG X / (1 - jumpRatioPlus X)),
     (spWenoPerturbations X).2 - (1 / 4) * (spWenocG X / (1 - jumpRatioMinusNext X)))
  else spWenoPerturbations X
theorem spWenocUnclippedPerturbations_def (X : Fin 4 → ℝ) :
    spWenocUnclippedPerturbations X =
      if InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X) then
        ((spWenoPerturbations X).1 - (1 / 4) * (spWenocG X / (1 - jumpRatioPlus X)),
         (spWenoPerturbations X).2 - (1 / 4) * (spWenocG X / (1 - jumpRatioMinusNext X)))
      else spWenoPerturbations X := by rfl
theorem spWenocUnclippedPerturbations_of_inCRegion {X : Fin 4 → ℝ}
    (hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)) :
    spWenocUnclippedPerturbations X =
      ((spWenoPerturbations X).1 - (1 / 4) * (spWenocG X / (1 - jumpRatioPlus X)),
       (spWenoPerturbations X).2 - (1 / 4) * (spWenocG X / (1 - jumpRatioMinusNext X))) := by
  rw [spWenocUnclippedPerturbations_def, ite_eq_left hC]
theorem spWenocUnclippedPerturbations_of_not_inCRegion {X : Fin 4 → ℝ}
    (hC : ¬ InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)) :
    spWenocUnclippedPerturbations X = spWenoPerturbations X := by
  rw [spWenocUnclippedPerturbations_def, ite_eq_right hC]
theorem stencilJumpMid_ne_zero_of_inCRegion {X : Fin 4 → ℝ}
    (hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)) : stencilJumpMid X ≠ 0 := by
  intro hM; rw [inCRegion_def, jumpRatioPlus_def, jumpRatioMinusNext_def, hM, div_zero, div_zero]
    at hC; rcases hC with ⟨_, h⟩ | ⟨h, _⟩ <;> norm_num at h
theorem signPropFactor_spWenocUnclipped_of_inCRegion {X : Fin 4 → ℝ}
    (hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)) :
    signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) (spWenocUnclippedPerturbations X) =
      signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) (spWenoPerturbations X) +
        spWenocG X := by
  have hC0 := (inCRegion_def _ _).mp hC
  have ha : 1 - jumpRatioPlus X ≠ 0 := by rcases hC0 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hb : 1 - jumpRatioMinusNext X ≠ 0 := by rcases hC0 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  rw [spWenocUnclippedPerturbations_of_inCRegion hC, signPropFactor_def, signPropFactor_def,
    spWenoWt0_def, spWenoWt0_def, spWenoW1_def, spWenoW1_def, spWenoW0_def, spWenoW0_def]
  field_simp [ha, hb]; ring
/-- Exact C-region jump formula and nonvanishing for unclipped SP-WENOc. -/
theorem guardedReconJump_spWenocUnclipped_of_inCRegion {X : Fin 4 → ℝ}
    (hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)) :
    guardedReconJump X (spWenocUnclippedPerturbations X) =
        (1 / 2) * (signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) (spWenoPerturbations X) +
          spWenocG X) * stencilJumpMid X ∧
      guardedReconJump X (spWenocUnclippedPerturbations X) =
        (1 / 2) * spWenocG X * stencilJumpMid X ∧
      guardedReconJump X (spWenocUnclippedPerturbations X) ≠ 0 := by
  have hM : stencilJumpMid X ≠ 0 := stencilJumpMid_ne_zero_of_inCRegion hC
  have h1 : guardedReconJump X (spWenocUnclippedPerturbations X) =
      (1 / 2) * (signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) (spWenoPerturbations X) +
        spWenocG X) * stencilJumpMid X := by
    rw [guardedReconJump_eq_signPropFactor hM, signPropFactor_spWenocUnclipped_of_inCRegion hC]
  have h2 : guardedReconJump X (spWenocUnclippedPerturbations X) =
      (1 / 2) * spWenocG X * stencilJumpMid X := by
    rw [h1, spWenoPerturbations_def, signPropFactor_spWeno_of_inCRegion hC, zero_add]
  exact ⟨h1, h2, h2 ▸ mul_ne_zero
    (mul_ne_zero (by norm_num) (ne_of_gt (spWenocG_pos_of_ne_zero hM))) hM⟩
theorem spWenocUnclipped_hasSignProperty (X : Fin 4 → ℝ) :
    HasSignProperty (stencilJumpMid X) (guardedReconJump X (spWenocUnclippedPerturbations X)) := by
  by_cases hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)
  · apply hasSignProperty_guardedReconJump_of_signPropFactor_nonneg
    rw [signPropFactor_spWenocUnclipped_of_inCRegion hC, spWenoPerturbations_def,
      signPropFactor_spWeno_of_inCRegion hC, zero_add]; exact spWenocG_nonneg X
  · rw [spWenocUnclippedPerturbations_of_not_inCRegion hC, ← spWenoJump_def]
    exact spWenoJump_hasSignProperty X
theorem spWenocUnclipped_neg (X : Fin 4 → ℝ) :
    spWenocUnclippedPerturbations (-X) = spWenocUnclippedPerturbations X ∧
      guardedRecon (-X) (spWenocUnclippedPerturbations (-X)) =
        -guardedRecon X (spWenocUnclippedPerturbations X) := by
  have hP : spWenocUnclippedPerturbations (-X) = spWenocUnclippedPerturbations X := by
    by_cases hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)
    · rw [spWenocUnclippedPerturbations_of_inCRegion
          (by rwa [jumpRatioPlus_neg, jumpRatioMinusNext_neg]),
        spWenocUnclippedPerturbations_of_inCRegion hC,
        spWenoPerturbations_neg, spWenocG_neg, jumpRatioPlus_neg, jumpRatioMinusNext_neg]
    · rw [spWenocUnclippedPerturbations_of_not_inCRegion
          (by rwa [jumpRatioPlus_neg, jumpRatioMinusNext_neg]),
        spWenocUnclippedPerturbations_of_not_inCRegion hC, spWenoPerturbations_neg]
  exact ⟨hP, by rw [hP, guardedRecon_neg]⟩
theorem spWenocUnclipped_mirrorStencil (X : Fin 4 → ℝ) :
    spWenocUnclippedPerturbations (mirrorStencil X) = (spWenocUnclippedPerturbations X).swap ∧
      guardedRecon (mirrorStencil X) (spWenocUnclippedPerturbations (mirrorStencil X)) =
        (guardedRecon X (spWenocUnclippedPerturbations X)).swap := by
  have hP : spWenocUnclippedPerturbations (mirrorStencil X) =
      (spWenocUnclippedPerturbations X).swap := by
    by_cases hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)
    · rw [spWenocUnclippedPerturbations_of_inCRegion
          (by rw [jumpRatioPlus_mirrorStencil, jumpRatioMinusNext_mirrorStencil]
              exact (inCRegion_swap_iff _ _).mpr hC),
        spWenocUnclippedPerturbations_of_inCRegion hC, spWenoPerturbations_mirrorStencil,
        spWenocG_mirrorStencil, jumpRatioPlus_mirrorStencil, jumpRatioMinusNext_mirrorStencil]; rfl
    · rw [spWenocUnclippedPerturbations_of_not_inCRegion
          (by rw [jumpRatioPlus_mirrorStencil, jumpRatioMinusNext_mirrorStencil, inCRegion_swap_iff]
              exact hC),
        spWenocUnclippedPerturbations_of_not_inCRegion hC, spWenoPerturbations_mirrorStencil]
  exact ⟨hP, by rw [hP, guardedRecon_mirrorStencil]⟩
theorem abs_guardedReconJump_spWenocUnclipped_le (X : Fin 4 → ℝ) :
    |guardedReconJump X (spWenocUnclippedPerturbations X)| ≤ 4 * |stencilJumpMid X| := by
  by_cases hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)
  · obtain ⟨_, hEq, _⟩ := guardedReconJump_spWenocUnclipped_of_inCRegion hC
    rw [hEq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (spWenocG_nonneg X)]
    nlinarith [spWenocG_le_eight X, abs_nonneg (stencilJumpMid X)]
  · rw [spWenocUnclippedPerturbations_of_not_inCRegion hC, ← spWenoJump_def]
    linarith [abs_spWenoJump_le X, abs_nonneg (stencilJumpMid X)]
/-- Explicit C-region stencil $[-14/5, -1, 1, 5]$ witnessing unclipped SP-WENOc inconsistency. -/
noncomputable def spWenocUnclippedCounterexample : Fin 4 → ℝ := ![-14 / 5, -1, 1, 5]
theorem spWenocUnclippedCounterexample_def :
    spWenocUnclippedCounterexample = ![-14 / 5, -1, 1, 5] := by rfl

/-- On `[-14/5, -1, 1, 5]`, unclipped SP-WENOc lies in `InCRegion` yet violates consistency and
exceeds $2|\Delta z_{i+1/2}|$. -/
theorem spWenocUnclippedCounterexample_discrepancy :
    InCRegion (jumpRatioPlus spWenocUnclippedCounterexample)
        (jumpRatioMinusNext spWenocUnclippedCounterexample) ∧
      ¬ IsConsistentPerturbation
        (spWenocUnclippedPerturbations spWenocUnclippedCounterexample) ∧
      2 * |stencilJumpMid spWenocUnclippedCounterexample| <
        |guardedReconJump spWenocUnclippedCounterexample
          (spWenocUnclippedPerturbations spWenocUnclippedCounterexample)| := by
  have hM : stencilJumpMid spWenocUnclippedCounterexample = 2 := by
    rw [spWenocUnclippedCounterexample_def, stencilJumpMid_vecCons]; norm_num
  have hjp : jumpRatioPlus spWenocUnclippedCounterexample = 9 / 10 := by
    rw [jumpRatioPlus_def, hM, spWenocUnclippedCounterexample_def, stencilJumpLeft_vecCons]
    norm_num
  have hjm : jumpRatioMinusNext spWenocUnclippedCounterexample = 2 := by
    rw [jumpRatioMinusNext_def, hM, spWenocUnclippedCounterexample_def, stencilJumpRight_vecCons]
    norm_num
  have hC : InCRegion (jumpRatioPlus spWenocUnclippedCounterexample)
      (jumpRatioMinusNext spWenocUnclippedCounterexample) := by
    rw [inCRegion_def, hjp, hjm]; left; norm_num
  have hG : spWenocG spWenocUnclippedCounterexample = 8 := by
    rw [spWenocG_def, hM, spWenocUnclippedCounterexample_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val]; norm_num
  refine ⟨hC, fun hcons ↦ ?_, ?_⟩
  · obtain ⟨h1l, _, _, _⟩ := (isConsistentPerturbation_def _).mp hcons
    rw [spWenocUnclippedPerturbations_of_inCRegion hC, spWenoPerturbations_fst, hjp, hjm, hG,
      spWenoC1_of_psi_neg_ne_neg_one (by norm_num)
        (by rw [psiRatioPlus_def]; norm_num) (by rw [psiRatioPlus_def]; norm_num),
      psiRatioPlus_def] at h1l; norm_num at h1l
  · obtain ⟨_, hEq, _⟩ := guardedReconJump_spWenocUnclipped_of_inCRegion hC
    rw [hEq, hG, hM]; norm_num
/-- Coordinatewise clamped SP-WENOc perturbations $C_k^\# = \min(\max(\overline{C}_k,-3/8),1/8)$. -/
noncomputable def spWenocClampedPerturbations (X : Fin 4 → ℝ) : ℝ × ℝ :=
  (min (max (spWenocUnclippedPerturbations X).1 (-3 / 8)) (1 / 8),
   min (max (spWenocUnclippedPerturbations X).2 (-3 / 8)) (1 / 8))
theorem spWenocClampedPerturbations_def (X : Fin 4 → ℝ) :
    spWenocClampedPerturbations X =
      (min (max (spWenocUnclippedPerturbations X).1 (-3 / 8)) (1 / 8),
       min (max (spWenocUnclippedPerturbations X).2 (-3 / 8)) (1 / 8)) := by rfl
@[simp, grind =] theorem spWenocClampedPerturbations_fst (X : Fin 4 → ℝ) :
    (spWenocClampedPerturbations X).1 =
      min (max (spWenocUnclippedPerturbations X).1 (-3 / 8)) (1 / 8) := by rfl
@[simp, grind =] theorem spWenocClampedPerturbations_snd (X : Fin 4 → ℝ) :
    (spWenocClampedPerturbations X).2 =
      min (max (spWenocUnclippedPerturbations X).2 (-3 / 8)) (1 / 8) := by rfl
/-- Clamped SP-WENOc Retained Property 1 (Consistency). -/
theorem spWenocClampedPerturbations_consistent (X : Fin 4 → ℝ) :
    IsConsistentPerturbation (spWenocClampedPerturbations X) := by
  rw [isConsistentPerturbation_def, spWenocClampedPerturbations_def]
  exact ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _,
    le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
private lemma clamp_shift_mul_le {c g t : ℝ} (hl : -3 / 8 ≤ c) (hu : c ≤ 1 / 8) (hg : 0 ≤ g)
    (ht : t ≠ 0) : c * t ≤ min (max (c - (1 / 4) * (g / (-t))) (-3 / 8)) (1 / 8) * t := by
  rcases lt_or_gt_of_ne ht with htn | htp
  · have hsub : 0 ≤ (1 / 4) * (g / (-t)) := mul_nonneg (by norm_num) (div_nonneg hg (by linarith))
    nlinarith [le_trans (min_le_left (max (c - (1 / 4) * (g / (-t))) (-3 / 8)) (1 / 8))
      (max_le (by linarith) hl)]
  · have hsub : (1 / 4) * (g / (-t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonneg_of_nonpos hg (by linarith))
    nlinarith [le_min (le_trans (by linarith : c ≤ c - (1 / 4) * (g / (-t)))
      (le_max_left _ (-3 / 8))) hu]
/-- Clamped SP-WENOc Retained Property 2 (Sign Property). -/
theorem spWenocClamped_hasSignProperty (X : Fin 4 → ℝ) :
    HasSignProperty (stencilJumpMid X) (guardedReconJump X (spWenocClampedPerturbations X)) := by
  obtain ⟨hc1l, hc1u, hc2l, hc2u⟩ :=
    (isConsistentPerturbation_def _).mp (spWenoPerturbations_consistent X)
  by_cases hC : InCRegion (jumpRatioPlus X) (jumpRatioMinusNext X)
  · apply hasSignProperty_guardedReconJump_of_signPropFactor_nonneg
    have hsf0 : signPropFactor (jumpRatioPlus X) (jumpRatioMinusNext X) (spWenoPerturbations X) =
        0 := by rw [spWenoPerturbations_def, signPropFactor_spWeno_of_inCRegion hC]
    have hC0 := (inCRegion_def _ _).mp hC
    have h1 := clamp_shift_mul_le hc1l hc1u (spWenocG_nonneg X)
      (by rcases hC0 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith : jumpRatioPlus X - 1 ≠ 0)
    have h2 := clamp_shift_mul_le hc2l hc2u (spWenocG_nonneg X)
      (by rcases hC0 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith : jumpRatioMinusNext X - 1 ≠ 0)
    rw [neg_sub] at h1 h2
    rw [spWenocClampedPerturbations_def, spWenocUnclippedPerturbations_of_inCRegion hC, ← hsf0,
      signPropFactor_def, signPropFactor_def, spWenoWt0_def, spWenoWt0_def, spWenoW1_def,
      spWenoW1_def, spWenoW0_def, spWenoW0_def]; dsimp only; linarith
  · rw [show spWenocClampedPerturbations X = spWenoPerturbations X by
      rw [spWenocClampedPerturbations_def, spWenocUnclippedPerturbations_of_not_inCRegion hC,
        max_eq_left hc1l, min_eq_left hc1u, max_eq_left hc2l, min_eq_left hc2u], ← spWenoJump_def]
    exact spWenoJump_hasSignProperty X
/-- Clamped SP-WENOc Retained Property 3 (Negation Symmetry). -/
theorem spWenocClamped_neg (X : Fin 4 → ℝ) :
    spWenocClampedPerturbations (-X) = spWenocClampedPerturbations X ∧
      guardedRecon (-X) (spWenocClampedPerturbations (-X)) =
        -guardedRecon X (spWenocClampedPerturbations X) ∧
      guardedReconJump (-X) (spWenocClampedPerturbations (-X)) =
        -guardedReconJump X (spWenocClampedPerturbations X) := by
  have hP : spWenocClampedPerturbations (-X) = spWenocClampedPerturbations X := by
    rw [spWenocClampedPerturbations_def, (spWenocUnclipped_neg X).1,
      ← spWenocClampedPerturbations_def]
  exact ⟨hP, by rw [hP, guardedRecon_neg], by rw [hP, guardedReconJump_neg]⟩
/-- Clamped SP-WENOc Retained Property 4 (Mirror Property). -/
theorem spWenocClamped_mirrorStencil (X : Fin 4 → ℝ) :
    spWenocClampedPerturbations (mirrorStencil X) = (spWenocClampedPerturbations X).swap ∧
      guardedRecon (mirrorStencil X) (spWenocClampedPerturbations (mirrorStencil X)) =
        (guardedRecon X (spWenocClampedPerturbations X)).swap := by
  have hP : spWenocClampedPerturbations (mirrorStencil X) =
      (spWenocClampedPerturbations X).swap := by
    rw [spWenocClampedPerturbations_def, spWenocClampedPerturbations_def,
      (spWenocUnclipped_mirrorStencil X).1]; rfl
  exact ⟨hP, by rw [hP, guardedRecon_mirrorStencil]⟩
/-- Clamped SP-WENOc Retained Property 5 (Inner Jump Condition). -/
theorem spWenocClamped_innerJump_sign_eq (z : ℤ → ℝ) (i : ℤ)
    (hSign : Real.sign (ifaceJump z i) = Real.sign (ifaceJump z (i - 1))) :
    Real.sign ((guardedRecon (gridStencil z i) (spWenocClampedPerturbations (gridStencil z i))).1 -
      (guardedRecon (gridStencil z (i - 1))
        (spWenocClampedPerturbations (gridStencil z (i - 1)))).2) = Real.sign (ifaceJump z i) :=
  guardedRecon_innerJump_sign_eq z i
    (spWenocClampedPerturbations_consistent _) (spWenocClampedPerturbations_consistent _) hSign
/-- Explicit C-region stencil $[17, -1, 1, 5]$ exceeding $2|\Delta z_{i+1/2}|$ after clamping. -/
noncomputable def spWenocClampedCounterexample : Fin 4 → ℝ := ![17, -1, 1, 5]
theorem spWenocClampedCounterexample_def : spWenocClampedCounterexample = ![17, -1, 1, 5] := by rfl
/-- On `[17, -1, 1, 5]`, clamped SP-WENOc lies in `InCRegion` and exceeds $2|\Delta z_{i+1/2}|$. -/
theorem spWenocClampedCounterexample_jump_gt :
    InCRegion (jumpRatioPlus spWenocClampedCounterexample)
        (jumpRatioMinusNext spWenocClampedCounterexample) ∧
      2 * |stencilJumpMid spWenocClampedCounterexample| <
        |guardedReconJump spWenocClampedCounterexample
          (spWenocClampedPerturbations spWenocClampedCounterexample)| := by
  have hM : stencilJumpMid spWenocClampedCounterexample = 2 := by
    rw [spWenocClampedCounterexample_def, stencilJumpMid_vecCons]; norm_num
  have hjp : jumpRatioPlus spWenocClampedCounterexample = -9 := by
    rw [jumpRatioPlus_def, hM, spWenocClampedCounterexample_def, stencilJumpLeft_vecCons]; norm_num
  have hjm : jumpRatioMinusNext spWenocClampedCounterexample = 2 := by
    rw [jumpRatioMinusNext_def, hM, spWenocClampedCounterexample_def, stencilJumpRight_vecCons]
    norm_num
  have hC : InCRegion (jumpRatioPlus spWenocClampedCounterexample)
      (jumpRatioMinusNext spWenocClampedCounterexample) := by
    rw [inCRegion_def, hjp, hjm]; left; norm_num
  have hG : spWenocG spWenocClampedCounterexample = 8 := by
    rw [spWenocG_def, hM, spWenocClampedCounterexample_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val]; norm_num
  refine ⟨hC, ?_⟩
  have hc1 : (spWenoPerturbations spWenocClampedCounterexample).1 = 45 / 404 := by
    rw [spWenoPerturbations_fst, hjp, hjm, spWenoC1_of_psi_neg_ne_neg_one (by norm_num)
      (by rw [psiRatioPlus_def]; norm_num) (by rw [psiRatioPlus_def]; norm_num), psiRatioPlus_def]
    norm_num
  have hc2 : (spWenoPerturbations spWenocClampedCounterexample).2 = -9 / 808 := by
    rw [spWenoPerturbations_snd, spWenoC2_def, hjp, hjm,
      spWenoC1_of_psi_neg_ne_neg_one (by norm_num)
        (by rw [psiRatioPlus_def]; norm_num) (by rw [psiRatioPlus_def]; norm_num),
      psiRatioPlus_def]; norm_num
  have hclamp :
      spWenocClampedPerturbations spWenocClampedCounterexample = (-179 / 2020, 1 / 8) := by
    rw [spWenocClampedPerturbations_def, spWenocUnclippedPerturbations_of_inCRegion hC,
      hc1, hc2, hG, hjp, hjm]; ext <;> dsimp only
    · rw [max_eq_left (by norm_num), min_eq_left (by norm_num)]; norm_num
    · rw [max_eq_left (by norm_num), min_eq_right (by norm_num)]
  rw [guardedReconJump_eq_signPropFactor (by rw [hM]; norm_num), hclamp, signPropFactor_def,
    spWenoWt0_def, spWenoW1_def, spWenoW0_def, hjp, hjm, hM]; norm_num

/-! ### Feasible Perturbation Regions and Complete Case Classification -/

/-- Affine functional $\mathcal{L}(\theta_i^+, \theta_{i+1}^-; C_1, C_2)$ governing the C-region
boundary $\mathcal{L} = 1$. -/
noncomputable def spWenoL (thetaPlus thetaMinus : ℝ) (c : ℝ × ℝ) : ℝ :=
  if psiRatioPlus thetaPlus thetaMinus = -1 then c.1 - c.2 + 1
  else c.1 / ((1 / 8) * (1 + psiRatioPlus thetaPlus thetaMinus)) +
    c.2 / ((1 / 8) * (1 + psiRatioMinus thetaPlus thetaMinus))
theorem spWenoL_def (thetaPlus thetaMinus : ℝ) (c : ℝ × ℝ) :
    spWenoL thetaPlus thetaMinus c =
      if psiRatioPlus thetaPlus thetaMinus = -1 then c.1 - c.2 + 1
      else c.1 / ((1 / 8) * (1 + psiRatioPlus thetaPlus thetaMinus)) +
        c.2 / ((1 / 8) * (1 + psiRatioMinus thetaPlus thetaMinus)) := by rfl
theorem spWenoL_of_eq_neg_one {thetaPlus thetaMinus : ℝ}
    (h : psiRatioPlus thetaPlus thetaMinus = -1) (c : ℝ × ℝ) :
    spWenoL thetaPlus thetaMinus c = c.1 - c.2 + 1 := by rw [spWenoL_def, ite_eq_left h]
theorem spWenoL_of_ne_neg_one {thetaPlus thetaMinus : ℝ}
    (h : psiRatioPlus thetaPlus thetaMinus ≠ -1) (c : ℝ × ℝ) :
    spWenoL thetaPlus thetaMinus c = c.1 / ((1 / 8) * (1 + psiRatioPlus thetaPlus thetaMinus)) +
      c.2 / ((1 / 8) * (1 + psiRatioMinus thetaPlus thetaMinus)) := by
  rw [spWenoL_def, ite_eq_right h]
/-- Fundamental identity relating `signPropFactor` and `spWenoL` when $\psi^+ \ne -1$. -/
theorem signPropFactor_eq_spWenoL_of_ne_neg_one {thetaPlus thetaMinus : ℝ}
    (ha : thetaPlus ≠ 1) (hb : thetaMinus ≠ 1)
    (hpsi : psiRatioPlus thetaPlus thetaMinus ≠ -1) (c : ℝ × ℝ) :
    signPropFactor thetaPlus thetaMinus c =
      ((2 - thetaPlus - thetaMinus) / 4) * (1 - spWenoL thetaPlus thetaMinus c) := by
  have ha' : 1 - thetaPlus ≠ 0 := sub_ne_zero.mpr ha.symm
  have hb' : 1 - thetaMinus ≠ 0 := sub_ne_zero.mpr hb.symm
  have hsum : 2 - thetaPlus - thetaMinus ≠ 0 := fun h0 ↦
    hpsi (by rw [psiRatioPlus_def, show 1 - thetaMinus = -(1 - thetaPlus) by linarith,
      neg_div_self ha'])
  rw [spWenoL_of_ne_neg_one hpsi,
    show 1 + psiRatioPlus thetaPlus thetaMinus = (2 - thetaPlus - thetaMinus) / (1 - thetaPlus) by
      rw [psiRatioPlus_def]; field_simp [ha']; ring,
    show 1 + psiRatioMinus thetaPlus thetaMinus = (2 - thetaPlus - thetaMinus) / (1 - thetaMinus) by
      rw [psiRatioMinus_eq_psiRatioPlus_swap, psiRatioPlus_def]; field_simp [hb']; ring,
    signPropFactor_def, spWenoWt0_def, spWenoW1_def, spWenoW0_def]
  field_simp [ha', hb', hsum]; ring
/-- Fundamental identity relating `signPropFactor` and `spWenoL` when $\psi^+ = -1$. -/
theorem signPropFactor_eq_spWenoL_of_eq_neg_one {thetaPlus thetaMinus : ℝ}
    (ha : thetaPlus ≠ 1) (hpsi : psiRatioPlus thetaPlus thetaMinus = -1) (c : ℝ × ℝ) :
    signPropFactor thetaPlus thetaMinus c =
      2 * (1 - thetaPlus) * (1 - spWenoL thetaPlus thetaMinus c) := by
  have ha' : 1 - thetaPlus ≠ 0 := sub_ne_zero.mpr ha.symm
  have hrel : 1 - thetaMinus = -(1 - thetaPlus) := by
    rw [psiRatioPlus_def] at hpsi; linarith [(div_eq_iff ha').mp hpsi]
  rw [spWenoL_of_eq_neg_one hpsi, signPropFactor_def, spWenoWt0_def, spWenoW1_def,
    spWenoW0_def, hrel]; ring
/-- Consistency and sign-property feasibility predicate at $(\theta_i^+, \theta_{i+1}^-)$. -/
def IsSignFeasible (thetaPlus thetaMinus : ℝ) (c : ℝ × ℝ) : Prop :=
  IsConsistentPerturbation c ∧ 0 ≤ signPropFactor thetaPlus thetaMinus c
theorem isSignFeasible_def (thetaPlus thetaMinus : ℝ) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔
      IsConsistentPerturbation c ∧ 0 ≤ signPropFactor thetaPlus thetaMinus c := by rfl
@[simp, grind =] theorem isSignFeasible_iff (thetaPlus thetaMinus : ℝ) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔
      IsConsistentPerturbation c ∧ 0 ≤ signPropFactor thetaPlus thetaMinus c := by rfl
/-- Convexity of the feasible perturbation set `{c | IsSignFeasible thetaPlus thetaMinus c}`. -/
theorem convex_isSignFeasible (thetaPlus thetaMinus : ℝ) :
    Convex ℝ {c : ℝ × ℝ | IsSignFeasible thetaPlus thetaMinus c} := by
  rw [convex_iff_add_mem]; intro x hx y hy u v hu hv huv
  obtain ⟨⟨hx1l, hx1u, hx2l, hx2u⟩, hxsf⟩ := (isSignFeasible_def _ _ x).mp hx
  obtain ⟨⟨hy1l, hy1u, hy2l, hy2u⟩, hysf⟩ := (isSignFeasible_def _ _ y).mp hy
  change IsSignFeasible thetaPlus thetaMinus (u • x + v • y)
  rw [isSignFeasible_def, isConsistentPerturbation_def]
  refine ⟨⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith,
    by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith,
    by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith,
    by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith⟩, ?_⟩
  have hv_eq : v = 1 - u := by linarith
  rw [show signPropFactor thetaPlus thetaMinus (u • x + v • y) =
      u * signPropFactor thetaPlus thetaMinus x + v * signPropFactor thetaPlus thetaMinus y by
    subst hv_eq; simp only [signPropFactor_apply, spWenoWt0_apply, spWenoW1_apply, spWenoW0_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring]
  exact add_nonneg (mul_nonneg hu hxsf) (mul_nonneg hv hysf)
theorem spWenoPerturbations_isSignFeasible (X : Fin 4 → ℝ) :
    IsSignFeasible (jumpRatioPlus X) (jumpRatioMinusNext X) (spWenoPerturbations X) := by
  rw [isSignFeasible_def, spWenoPerturbations_def]
  exact ⟨(spWenoPerturbations_def X) ▸ spWenoPerturbations_consistent X,
    (signPropFactor_spWeno_bounds (jumpRatioPlus X) (jumpRatioMinusNext X)).1⟩
private lemma neg_psi_sub_mul_eq {p c1 c2 : ℝ} (hp : p ≠ 0) :
    (-p) * (c2 - ((1 / 8) * (1 + 1 / p) - c1 * (1 / p))) = (1 / 8) * (1 + p) - (c1 + c2 * p) := by
  have hp1 : p * (1 / p) = 1 := mul_one_div_cancel hp
  calc (-p) * (c2 - ((1 / 8) * (1 + 1 / p) - c1 * (1 / p)))
    _ = -c2 * p + (1 / 8) * p + ((1 / 8) - c1) * (p * (1 / p)) := by ring
    _ = (1 / 8) * (1 + p) - (c1 + c2 * p) := by rw [hp1]; ring
/-- Unified affine half-plane characterizations of `0 ≤ signPropFactor` in Case 2. -/
theorem signPropFactor_nonneg_case2_iff {thetaPlus thetaMinus : ℝ}
    (ha : thetaPlus < 1) (hb : 1 < thetaMinus) (c : ℝ × ℝ) :
    (0 ≤ signPropFactor thetaPlus thetaMinus c ↔
        c.1 + c.2 * psiRatioPlus thetaPlus thetaMinus ≤
          (1 / 8) * (1 + psiRatioPlus thetaPlus thetaMinus)) ∧
      (c.1 + c.2 * psiRatioPlus thetaPlus thetaMinus ≤
          (1 / 8) * (1 + psiRatioPlus thetaPlus thetaMinus) ↔
        (1 / 8) * (1 + psiRatioMinus thetaPlus thetaMinus) -
            c.1 * psiRatioMinus thetaPlus thetaMinus ≤ c.2) := by
  have ha_pos : 0 < 1 - thetaPlus := by linarith
  have hpsi_neg : psiRatioPlus thetaPlus thetaMinus < 0 := by
    rw [psiRatioPlus_def]; exact div_neg_of_neg_of_pos (by linarith) ha_pos
  have hsf_eq : signPropFactor thetaPlus thetaMinus c =
      2 * (1 - thetaPlus) * ((1 / 8) * (1 + psiRatioPlus thetaPlus thetaMinus) -
        (c.1 + c.2 * psiRatioPlus thetaPlus thetaMinus)) := by
    rw [signPropFactor_def, spWenoWt0_def, spWenoW1_def, spWenoW0_def, psiRatioPlus_def]
    field_simp [ne_of_gt ha_pos]; ring
  refine ⟨by rw [hsf_eq]; exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_right h (by linarith)],
      fun h ↦ mul_nonneg (by linarith) (by linarith)⟩, ?_⟩
  rw [psiRatioMinus_def]
  set p := psiRatioPlus thetaPlus thetaMinus
  have hprod := neg_psi_sub_mul_eq (ne_of_lt hpsi_neg) (c1 := c.1) (c2 := c.2)
  constructor
  · intro h
    have hpos : 0 ≤ (-p) * (c.2 - ((1 / 8) * (1 + 1 / p) - c.1 * (1 / p))) := by
      rw [hprod]; linarith
    linarith [nonneg_of_mul_nonneg_right hpos (by linarith : 0 < -p)]
  · intro h
    have hpos : 0 ≤ (-p) * (c.2 - ((1 / 8) * (1 + 1 / p) - c.1 * (1 / p))) :=
      mul_nonneg (by linarith) (by linarith)
    rw [hprod] at hpos; linarith
/-- Unified affine half-plane characterizations of `0 ≤ signPropFactor` in Case 3. -/
theorem signPropFactor_nonneg_case3_iff {thetaPlus thetaMinus : ℝ}
    (ha : 1 < thetaPlus) (hb : thetaMinus < 1) (c : ℝ × ℝ) :
    (0 ≤ signPropFactor thetaPlus thetaMinus c ↔
        (1 / 8) * (1 + psiRatioPlus thetaPlus thetaMinus) ≤
          c.1 + c.2 * psiRatioPlus thetaPlus thetaMinus) ∧
      ((1 / 8) * (1 + psiRatioPlus thetaPlus thetaMinus) ≤
          c.1 + c.2 * psiRatioPlus thetaPlus thetaMinus ↔
        c.2 ≤ (1 / 8) * (1 + psiRatioMinus thetaPlus thetaMinus) -
          c.1 * psiRatioMinus thetaPlus thetaMinus) := by
  have ha_neg : 1 - thetaPlus < 0 := by linarith
  have hpsi_neg : psiRatioPlus thetaPlus thetaMinus < 0 := by
    rw [psiRatioPlus_def]; exact div_neg_of_pos_of_neg (by linarith) ha_neg
  have hsf_eq : signPropFactor thetaPlus thetaMinus c =
      2 * (thetaPlus - 1) * ((c.1 + c.2 * psiRatioPlus thetaPlus thetaMinus) -
        (1 / 8) * (1 + psiRatioPlus thetaPlus thetaMinus)) := by
    rw [signPropFactor_def, spWenoWt0_def, spWenoW1_def, spWenoW0_def, psiRatioPlus_def]
    field_simp [ne_of_lt ha_neg]; ring
  refine ⟨by rw [hsf_eq]; exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_right h (by linarith)],
      fun h ↦ mul_nonneg (by linarith) (by linarith)⟩, ?_⟩
  rw [psiRatioMinus_def]
  set p := psiRatioPlus thetaPlus thetaMinus
  have hprod : (-p) * (((1 / 8) * (1 + 1 / p) - c.1 * (1 / p)) - c.2) =
      (c.1 + c.2 * p) - (1 / 8) * (1 + p) := by
    linarith [neg_psi_sub_mul_eq (ne_of_lt hpsi_neg) (c1 := c.1) (c2 := c.2)]
  constructor
  · intro h
    have hpos : 0 ≤ (-p) * (((1 / 8) * (1 + 1 / p) - c.1 * (1 / p)) - c.2) := by
      rw [hprod]; linarith
    linarith [nonneg_of_mul_nonneg_right hpos (by linarith : 0 < -p)]
  · intro h
    have hpos : 0 ≤ (-p) * (((1 / 8) * (1 + 1 / p) - c.1 * (1 / p)) - c.2) :=
      mul_nonneg (by linarith) (by linarith)
    rw [hprod] at hpos; linarith
/-- Feasible-region Case 1 ($\theta_i^+ > 1, \theta_{i+1}^- > 1$): $c = (1/8, 1/8)$ and
$\tilde{w}_0 = w_1 = 0$. -/
theorem isSignFeasible_case1 {thetaPlus thetaMinus : ℝ}
    (ha : 1 < thetaPlus) (hb : 1 < thetaMinus) (c : ℝ × ℝ) :
    (IsSignFeasible thetaPlus thetaMinus c ↔ c = (1 / 8, 1 / 8)) ∧
      (c = (1 / 8, 1 / 8) ↔ spWenoWt0 c.2 = 0 ∧ spWenoW1 c.1 = 0) := by
  refine ⟨?_, by
    rw [Prod.ext_iff, spWenoWt0_def, spWenoW1_def, spWenoW0_def]; dsimp only
    exact ⟨fun ⟨hc1, hc2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hwt, hw⟩ ↦ ⟨by linarith, by linarith⟩⟩⟩
  rw [isSignFeasible_def, isConsistentPerturbation_def, signPropFactor_def,
    spWenoWt0_def, spWenoW1_def, spWenoW0_def]; constructor
  · rintro ⟨⟨_, h1u, _, h2u⟩, hsf⟩
    have ht1 : (1 / 4 - 2 * c.2) * (1 - thetaMinus) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have ht2 : (1 - (3 / 4 + 2 * c.1)) * (1 - thetaPlus) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hc2 : 1 / 4 - 2 * c.2 = 0 :=
      (mul_eq_zero.mp (by linarith : (1 / 4 - 2 * c.2) * (1 - thetaMinus) = 0)).resolve_right
        (by linarith)
    have hc1 : 1 - (3 / 4 + 2 * c.1) = 0 :=
      (mul_eq_zero.mp
        (by linarith : (1 - (3 / 4 + 2 * c.1)) * (1 - thetaPlus) = 0)).resolve_right (by linarith)
    ext <;> dsimp only <;> linarith
  · rintro rfl; exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by linarith⟩
/-- Feasible-region Case 2a ($\theta_i^+ < 1, \theta_{i+1}^- > 1, -1 \le \psi^+$): consistency and
$\mathcal{L} \le 1$. -/
theorem isSignFeasible_case2a {thetaPlus thetaMinus : ℝ}
    (ha : thetaPlus < 1) (hb : 1 < thetaMinus)
    (hpsi_ge : -1 ≤ psiRatioPlus thetaPlus thetaMinus) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔
      IsConsistentPerturbation c ∧ spWenoL thetaPlus thetaMinus c ≤ 1 := by
  rw [isSignFeasible_def]; refine and_congr_right fun _ ↦ ?_
  rcases eq_or_lt_of_le hpsi_ge with hEq | hgt
  · rw [signPropFactor_eq_spWenoL_of_eq_neg_one (ne_of_lt ha) hEq.symm]
    exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_right h (by linarith)],
      fun h ↦ mul_nonneg (by linarith) (by linarith)⟩
  · rw [signPropFactor_eq_spWenoL_of_ne_neg_one (ne_of_lt ha) (ne_of_gt hb) (ne_of_gt hgt)]
    have hpos : 0 < (2 - thetaPlus - thetaMinus) / 4 := by
      rw [psiRatioPlus_def, lt_div_iff₀ (by linarith : 0 < 1 - thetaPlus)] at hgt; linarith
    exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_right h hpos],
      fun h ↦ mul_nonneg hpos.le (by linarith)⟩
/-- Feasible-region Case 2b ($\theta_i^+ < 1, \theta_{i+1}^- > 1, \psi^+ < -1$): consistency and
$\mathcal{L} \ge 1$. -/
theorem isSignFeasible_case2b {thetaPlus thetaMinus : ℝ}
    (ha : thetaPlus < 1) (hb : 1 < thetaMinus)
    (hpsi : psiRatioPlus thetaPlus thetaMinus < -1) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔
      IsConsistentPerturbation c ∧ 1 ≤ spWenoL thetaPlus thetaMinus c := by
  rw [isSignFeasible_def,
    signPropFactor_eq_spWenoL_of_ne_neg_one (ne_of_lt ha) (ne_of_gt hb) (ne_of_lt hpsi)]
  refine and_congr_right fun _ ↦ ?_
  have hneg : (2 - thetaPlus - thetaMinus) / 4 < 0 := by
    rw [psiRatioPlus_def, div_lt_iff₀ (by linarith : 0 < 1 - thetaPlus)] at hpsi; linarith
  refine ⟨fun h ↦ ?_, fun h ↦ mul_nonneg_of_nonpos_of_nonpos hneg.le (by linarith)⟩
  by_contra hlt; push Not at hlt
  linarith [mul_neg_of_neg_of_pos hneg (by linarith : 0 < 1 - spWenoL thetaPlus thetaMinus c)]
/-- Feasible-region Case 3a ($\theta_i^+ > 1, \theta_{i+1}^- < 1, -1 \le \psi^+$): consistency and
$\mathcal{L} \ge 1$. -/
theorem isSignFeasible_case3a {thetaPlus thetaMinus : ℝ}
    (ha : 1 < thetaPlus) (hb : thetaMinus < 1)
    (hpsi_ge : -1 ≤ psiRatioPlus thetaPlus thetaMinus) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔
      IsConsistentPerturbation c ∧ 1 ≤ spWenoL thetaPlus thetaMinus c := by
  rw [isSignFeasible_def]; refine and_congr_right fun _ ↦ ?_
  rcases eq_or_lt_of_le hpsi_ge with hEq | hgt
  · rw [signPropFactor_eq_spWenoL_of_eq_neg_one (ne_of_gt ha) hEq.symm]
    have hneg : 2 * (1 - thetaPlus) < 0 := by linarith
    refine ⟨fun h ↦ ?_, fun h ↦ mul_nonneg_of_nonpos_of_nonpos hneg.le (by linarith)⟩
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_neg_of_pos hneg (by linarith : 0 < 1 - spWenoL thetaPlus thetaMinus c)]
  · rw [signPropFactor_eq_spWenoL_of_ne_neg_one (ne_of_gt ha) (ne_of_lt hb) (ne_of_gt hgt)]
    have hneg : (2 - thetaPlus - thetaMinus) / 4 < 0 := by
      rw [psiRatioPlus_def, lt_div_iff_of_neg (by linarith : 1 - thetaPlus < 0)] at hgt; linarith
    refine ⟨fun h ↦ ?_, fun h ↦ mul_nonneg_of_nonpos_of_nonpos hneg.le (by linarith)⟩
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_neg_of_pos hneg (by linarith : 0 < 1 - spWenoL thetaPlus thetaMinus c)]
/-- Feasible-region Case 3b ($\theta_i^+ > 1, \theta_{i+1}^- < 1, \psi^+ < -1$): consistency and
$\mathcal{L} \le 1$. -/
theorem isSignFeasible_case3b {thetaPlus thetaMinus : ℝ}
    (ha : 1 < thetaPlus) (hb : thetaMinus < 1)
    (hpsi : psiRatioPlus thetaPlus thetaMinus < -1) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔
      IsConsistentPerturbation c ∧ spWenoL thetaPlus thetaMinus c ≤ 1 := by
  rw [isSignFeasible_def,
    signPropFactor_eq_spWenoL_of_ne_neg_one (ne_of_gt ha) (ne_of_lt hb) (ne_of_lt hpsi)]
  refine and_congr_right fun _ ↦ ?_
  have hpos : 0 < (2 - thetaPlus - thetaMinus) / 4 := by
    rw [psiRatioPlus_def, div_lt_iff_of_neg (by linarith : 1 - thetaPlus < 0)] at hpsi; linarith
  exact ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_right h hpos],
    fun h ↦ mul_nonneg hpos.le (by linarith)⟩
/-- Feasible-region Case 4a ($\theta_{i+1}^- = 1, \theta_i^+ > 1$): $C_1 = 1/8$ and
$-3/8 \le C_2 \le 1/8$. -/
theorem isSignFeasible_case4a {thetaPlus thetaMinus : ℝ}
    (hb : thetaMinus = 1) (ha : 1 < thetaPlus) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔ c.1 = 1 / 8 ∧ -3 / 8 ≤ c.2 ∧ c.2 ≤ 1 / 8 := by
  rw [isSignFeasible_def, isConsistentPerturbation_def, signPropFactor_def, hb, sub_self,
    mul_zero, zero_add, spWenoW1_def, spWenoW0_def]; constructor
  · rintro ⟨⟨_, h1u, h2l, h2u⟩, hsf⟩
    have hle : (1 - (3 / 4 + 2 * c.1)) * (1 - thetaPlus) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hc1 : 1 - (3 / 4 + 2 * c.1) = 0 :=
      (mul_eq_zero.mp (by linarith : (1 - (3 / 4 + 2 * c.1)) * (1 - thetaPlus) = 0)).resolve_right
        (by linarith)
    exact ⟨by linarith, h2l, h2u⟩
  · rintro ⟨hc1, h2l, h2u⟩; exact ⟨⟨by linarith, by linarith, h2l, h2u⟩, by rw [hc1]; norm_num⟩
/-- Feasible-region Case 4b ($\theta_{i+1}^- = 1, \theta_i^+ \le 1$): consistency alone. -/
theorem isSignFeasible_case4b {thetaPlus thetaMinus : ℝ}
    (hb : thetaMinus = 1) (ha : thetaPlus ≤ 1) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔ IsConsistentPerturbation c := by
  rw [isSignFeasible_def]; refine and_iff_left_of_imp fun hc ↦ ?_
  obtain ⟨_, h1u, _, _⟩ := (isConsistentPerturbation_def c).mp hc
  rw [signPropFactor_def, hb, sub_self, mul_zero, zero_add, spWenoW1_def, spWenoW0_def]
  exact mul_nonneg (by linarith) (by linarith)
/-- Feasible-region Case 5a ($\theta_i^+ = 1, \theta_{i+1}^- > 1$): $-3/8 \le C_1 \le 1/8$ and
$C_2 = 1/8$. -/
theorem isSignFeasible_case5a {thetaPlus thetaMinus : ℝ}
    (ha : thetaPlus = 1) (hb : 1 < thetaMinus) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔ -3 / 8 ≤ c.1 ∧ c.1 ≤ 1 / 8 ∧ c.2 = 1 / 8 := by
  rw [isSignFeasible_def, isConsistentPerturbation_def, signPropFactor_def, ha, sub_self,
    mul_zero, add_zero, spWenoWt0_def]; constructor
  · rintro ⟨⟨h1l, h1u, _, h2u⟩, hsf⟩
    have hle : (1 / 4 - 2 * c.2) * (1 - thetaMinus) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hc2 : 1 / 4 - 2 * c.2 = 0 :=
      (mul_eq_zero.mp (by linarith : (1 / 4 - 2 * c.2) * (1 - thetaMinus) = 0)).resolve_right
        (by linarith)
    exact ⟨h1l, h1u, by linarith⟩
  · rintro ⟨h1l, h1u, hc2⟩; exact ⟨⟨h1l, h1u, by linarith, by linarith⟩, by rw [hc2]; norm_num⟩
/-- Feasible-region Case 5b ($\theta_i^+ = 1, \theta_{i+1}^- \le 1$): consistency alone. -/
theorem isSignFeasible_case5b {thetaPlus thetaMinus : ℝ}
    (ha : thetaPlus = 1) (hb : thetaMinus ≤ 1) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔ IsConsistentPerturbation c := by
  rw [isSignFeasible_def]; refine and_iff_left_of_imp fun hc ↦ ?_
  obtain ⟨_, _, _, h2u⟩ := (isConsistentPerturbation_def c).mp hc
  rw [signPropFactor_def, ha, sub_self, mul_zero, add_zero, spWenoWt0_def]
  exact mul_nonneg (by linarith) (by linarith)
/-- Feasible-region Case 6 ($\theta_i^+ < 1, \theta_{i+1}^- < 1$): consistency alone. -/
theorem isSignFeasible_case6 {thetaPlus thetaMinus : ℝ}
    (ha : thetaPlus < 1) (hb : thetaMinus < 1) (c : ℝ × ℝ) :
    IsSignFeasible thetaPlus thetaMinus c ↔ IsConsistentPerturbation c := by
  rw [isSignFeasible_def]; refine and_iff_left_of_imp fun hc ↦ ?_
  obtain ⟨_, h1u, _, h2u⟩ := (isConsistentPerturbation_def c).mp hc
  rw [signPropFactor_def, spWenoWt0_def, spWenoW1_def, spWenoW0_def]
  exact add_nonneg (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith))
end Papers.arxiv_2403_14848
