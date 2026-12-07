module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v2), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2403_04213.WMinusModule
import Mathlib.Tactic.LinearCombination

/-!
# Rank-One $\mathcal{U}(\mathfrak{h})$-Modules over $\mathcal{W}(-1)$: Claims 4.1–4.2

Formalization of the normalized action polynomials $Y_{i,m}(t) = \lambda^{-i} L_{i,m} \cdot 1$,
the fundamental difference equations `\eqref{Lj1,Li-j0}`–`\eqref{add-eqa-j=i}`, Claim 4.1
(`\label{cliam-4.1}`), Claim 4.2 (`\label{cliam-4.2}`), and the $N = 3$ algebraic system
(`\label{exam-N=3}`) from Section 4 of Chunguang Xia, Tianyu Ma, Xiao Dong, and Mingjing Zhang
(`arXiv:2403.04213v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».wMinusY`: normalized action polynomial
  $Y_{i,m}(t) = \lambda^{-i} L_{i,m} \cdot 1$.
- `Papers.«arxiv-2403.04213».wMinus_add_eqa` and
  `Papers.«arxiv-2403.04213».wMinus_add_eqa_j_eq_i`: difference equations `\eqref{add-eqa}` and
  `\eqref{add-eqa-j=i}` satisfied by $Y_{i,1}(t)$.
- `Papers.«arxiv-2403.04213».claim_4_1`: degree and leading-coefficient invariance
  $\deg Y_{i,1}(t) = \deg Y_{0,1}(t)$ and $a_{N_i}^{(i)} = a_{N_0}^{(0)}$ (`\label{cliam-4.1}`).
- `Papers.«arxiv-2403.04213».example_N_eq_3`: explicit $N = 3$ systems for $\alpha \neq 0$ and
  $\alpha = 0$ forcing $a_3^{(0)} = 0$ (`\label{exam-N=3}`).
- `Papers.«arxiv-2403.04213».claim_4_2`: impossibility of $N = \deg Y_{0,1}(t) \ge 3$, i.e.,
  $\deg Y_{0,1}(t) \le 2$ (`\label{cliam-4.2}`).

## Source correspondence

- `main.tex`: Section 4 (`L702–L800`, `L870–L894`),
  `\eqref{start-equations}`, `\eqref{Lj1,Li-j0}`, `\eqref{L-i0,Li0}`, `\eqref{L01,Li0}`,
  `\eqref{add-eqa}`, `\eqref{add-eqa-j=i}`, `\label{cliam-4.1}`, `\label{cliam-4.2}`,
  `\eqref{deformation-eqa-j=1}`, `\label{exam-N=3}`.
-/

public section

namespace Papers.arxiv_2403_04213

/-! ### Normalized action polynomials and bracket identities -/

/-- Normalized action polynomial $Y_{i,m}(t) = \lambda^{-i} L_{i,m} \cdot 1$. -/
noncomputable def wMinusY
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam : ℂ) (i : ℤ) (m : ℕ) : Polynomial ℂ :=
  lam ^ (-i) • φ ⁅WAlg.gen .minus i m, φ.symm 1⁆

/-- Definitional unfolding of `wMinusY`. -/
lemma wMinusY_def
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam : ℂ) :
    wMinusY φ lam = fun i m ↦ lam ^ (-i) • φ ⁅WAlg.gen .minus i m, φ.symm 1⁆ := by
  funext i m; rw [wMinusY]

/-- Evaluating `wMinusY` at `(i, m)`. -/
@[simp]
lemma wMinusY_apply
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam : ℂ) (i : ℤ) (m : ℕ) :
    wMinusY φ lam i m = lam ^ (-i) • φ ⁅WAlg.gen .minus i m, φ.symm 1⁆ := by
  rw [wMinusY]

private abbrev VirAction
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) : Prop :=
  ∀ (i : ℤ) (k : ℕ),
    φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ k

/-- Expressing `φ ⁅WAlg.gen .minus i m, φ.symm 1⁆` in terms of `wMinusY φ lam i m`. -/
lemma action_one_eq_C_mul_wMinusY
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam : ℂ) (hlam : lam ≠ 0) (i : ℤ) (m : ℕ) :
    φ ⁅WAlg.gen .minus i m, φ.symm 1⁆ = Polynomial.C (lam ^ i) * wMinusY φ lam i m := by
  rw [wMinusY_apply, ← Polynomial.smul_eq_C_mul, smul_smul, ← zpow_add₀ hlam,
    add_neg_cancel, zpow_zero, one_smul]

private lemma action_gen_zero
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hVir : VirAction φ lam α)
    (i : ℤ) (f : Polynomial ℂ) :
    φ ⁅WAlg.gen .minus i 0, φ.symm f⁆ =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        f.comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, lie_add, map_add, hp, hq, Polynomial.add_comp, mul_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, lie_smul,
      map_smul, hVir i k, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
    ring

private lemma action_gen_zero_zero
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hVir : VirAction φ lam α) (f : Polynomial ℂ) :
    φ ⁅WAlg.gen .minus 0 0, φ.symm f⁆ = Polynomial.X * f := by
  rw [action_gen_zero φ lam α hVir 0 f]; simp

private lemma action_mul_X
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hVir : VirAction φ lam α)
    (i : ℤ) (m : ℕ) (f : Polynomial ℂ) :
    φ ⁅WAlg.gen .minus i m, φ.symm (Polynomial.X * f)⁆ =
      (Polynomial.X - Polynomial.C (i : ℂ)) * φ ⁅WAlg.gen .minus i m, φ.symm f⁆ -
        (m : ℂ) • φ ⁅WAlg.gen .minus i (m + 1), φ.symm f⁆ := by
  have hX : φ.symm (Polynomial.X * f) = ⁅WAlg.gen .minus 0 0, φ.symm f⁆ := by
    apply φ.injective; rw [φ.apply_symm_apply, action_gen_zero_zero φ lam α hVir f]
  rw [hX, leibniz_lie (WAlg.gen .minus i m) (WAlg.gen .minus 0 0) (φ.symm f)]
  have hbr : ⁅WAlg.gen .minus i m, WAlg.gen .minus 0 0⁆ =
      (-(i : ℂ)) • WAlg.gen .minus i m - (m : ℂ) • WAlg.gen .minus i (m + 1) := by
    rw [WAlg.bracket_wMinus_gen]; simp
  have h00 : φ ⁅WAlg.gen .minus 0 0, ⁅WAlg.gen .minus i m, φ.symm f⁆⁆ =
      Polynomial.X * φ ⁅WAlg.gen .minus i m, φ.symm f⁆ := by
    conv_lhs => rw [← φ.symm_apply_apply ⁅WAlg.gen .minus i m, φ.symm f⁆]
    exact action_gen_zero_zero φ lam α hVir _
  rw [hbr, map_add, sub_lie, smul_lie, smul_lie, map_sub, map_smul, map_smul, h00,
    Polynomial.smul_eq_C_mul, Polynomial.C_neg]
  ring

private lemma action_gen_one_linear
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0) (hVir : VirAction φ lam α)
    (j : ℤ) (c d : ℂ) :
    φ ⁅WAlg.gen .minus j 1, φ.symm (Polynomial.C c * (Polynomial.X + Polynomial.C d))⁆ =
      Polynomial.C (c * lam ^ j) *
        ((Polynomial.X - Polynomial.C (j : ℂ) + Polynomial.C d) * wMinusY φ lam j 1 -
          wMinusY φ lam j 2) := by
  have hrew : Polynomial.C c * (Polynomial.X + Polynomial.C d) =
      c • (Polynomial.X * 1 + d • (1 : Polynomial ℂ)) := by
    simp only [Polynomial.smul_eq_C_mul]; ring
  rw [hrew, map_smul, lie_smul, map_smul, map_add, lie_add, map_add, map_smul, lie_smul,
    map_smul, action_mul_X φ lam α hVir j 1 1,
    action_one_eq_C_mul_wMinusY φ lam hlam j 1,
    action_one_eq_C_mul_wMinusY φ lam hlam j 2]
  simp only [Nat.cast_one, one_smul, Polynomial.smul_eq_C_mul, map_mul]
  ring

private lemma action_bracket_gen_one_zero
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0) (hVir : VirAction φ lam α)
    (a b : ℤ) :
    Polynomial.C (lam ^ (-(a + b))) *
        φ ⁅⁅WAlg.gen .minus a 1, WAlg.gen .minus b 0⁆, φ.symm 1⁆ =
      (Polynomial.X - Polynomial.C (a : ℂ) - Polynomial.C ((b : ℂ) * α)) *
          wMinusY φ lam a 1 -
        (Polynomial.X - Polynomial.C ((b : ℂ) * α)) *
          (wMinusY φ lam a 1).comp (Polynomial.X - Polynomial.C (b : ℂ)) -
        wMinusY φ lam a 2 := by
  have hbr :
      Polynomial.C (lam ^ (-(a + b))) *
          (φ ⁅WAlg.gen .minus a 1, φ.symm (φ ⁅WAlg.gen .minus b 0, φ.symm 1⁆)⁆ -
            φ ⁅WAlg.gen .minus b 0, φ.symm (φ ⁅WAlg.gen .minus a 1, φ.symm 1⁆)⁆) =
        Polynomial.C (lam ^ (-(a + b))) *
          φ ⁅⁅WAlg.gen .minus a 1, WAlg.gen .minus b 0⁆, φ.symm 1⁆ := by
    congr 1
    rw [φ.symm_apply_apply, φ.symm_apply_apply,
      leibniz_lie (WAlg.gen .minus a 1) (WAlg.gen .minus b 0) (φ.symm 1), map_add]
    abel
  have hb1 : φ ⁅WAlg.gen .minus b 0, φ.symm 1⁆ =
      Polynomial.C (lam ^ b) * (Polynomial.X + Polynomial.C (-((b : ℂ) * α))) := by
    have hv := hVir b 0
    simp only [pow_zero, mul_one] at hv
    rw [hv, sub_eq_add_neg, map_neg]
  have hinv : Polynomial.C (lam ^ (-(a + b))) * Polynomial.C (lam ^ (a + b)) = 1 := by
    rw [← map_mul, ← zpow_add₀ hlam, neg_add_cancel, zpow_zero, map_one]
  have hterm1 : φ ⁅WAlg.gen .minus a 1, φ.symm (φ ⁅WAlg.gen .minus b 0, φ.symm 1⁆)⁆ =
      Polynomial.C (lam ^ (a + b)) *
        ((Polynomial.X - Polynomial.C (a : ℂ) - Polynomial.C ((b : ℂ) * α)) *
            wMinusY φ lam a 1 -
          wMinusY φ lam a 2) := by
    rw [hb1, action_gen_one_linear φ lam α hlam hVir a (lam ^ b) (-((b : ℂ) * α)),
      ← zpow_add₀ hlam, add_comm b a]
    simp only [map_neg, sub_eq_add_neg]
  have hterm2 : φ ⁅WAlg.gen .minus b 0, φ.symm (φ ⁅WAlg.gen .minus a 1, φ.symm 1⁆)⁆ =
      Polynomial.C (lam ^ (a + b)) *
        ((Polynomial.X - Polynomial.C ((b : ℂ) * α)) *
          (wMinusY φ lam a 1).comp (Polynomial.X - Polynomial.C (b : ℂ))) := by
    rw [action_one_eq_C_mul_wMinusY φ lam hlam a 1, action_gen_zero φ lam α hVir b,
      Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc,
      mul_right_comm _ (Polynomial.X - Polynomial.C ((b : ℂ) * α)),
      ← map_mul, ← zpow_add₀ hlam, add_comm b a, mul_assoc]
  rw [hterm1, hterm2, mul_sub, ← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hbr
  linear_combination -hbr

/-- Virasoro action formula for `wMinusY` at $m = 0$: $Y_{i,0}(t) = t - i\alpha$. -/
lemma wMinusY_zero
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i : ℤ) :
    wMinusY φ lam i 0 = Polynomial.X - Polynomial.C ((i : ℂ) * α) := by
  have hv := hVir i 0
  simp only [pow_zero, mul_one] at hv
  rw [wMinusY_apply, hv, ← Polynomial.smul_eq_C_mul, smul_smul, ← zpow_add₀ hlam,
    neg_add_cancel, zpow_zero, one_smul]

/-- Normalized shift-difference equation for $Y_{j,1}(t)$ and $Y_{i,1}(t)$ derived from
$[L_{j,1}, L_{i-j,0}] = (i - 2j)L_{i,1} - L_{i,2}$ applied to $1$. -/
theorem wMinus_eq_Lj1_Limj0
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i j : ℤ) :
    (Polynomial.X - Polynomial.C (j : ℂ) - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
        wMinusY φ lam j 1 -
      (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
        (wMinusY φ lam j 1).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) -
      wMinusY φ lam j 2 =
    ((i - 2 * j : ℤ) : ℂ) • wMinusY φ lam i 1 - wMinusY φ lam i 2 := by
  have h := action_bracket_gen_one_zero φ lam α hlam hVir j (i - j)
  have hbr : ⁅WAlg.gen .minus j 1, WAlg.gen .minus (i - j) 0⁆ =
      ((i - 2 * j : ℤ) : ℂ) • WAlg.gen .minus i 1 - WAlg.gen .minus i 2 := by
    rw [WAlg.bracket_wMinus_gen]
    have h1 : i - j - j = i - 2 * j := by ring
    have h2 : j + (i - j) = i := by ring
    rw [h1, h2]; simp
  have hinv : Polynomial.C (lam ^ (-i)) * Polynomial.C (lam ^ i) = 1 := by
    rw [← map_mul, ← zpow_add₀ hlam, neg_add_cancel, zpow_zero, map_one]
  rw [add_sub_cancel, hbr, sub_lie, smul_lie, map_sub, map_smul,
    action_one_eq_C_mul_wMinusY φ lam hlam i 1,
    action_one_eq_C_mul_wMinusY φ lam hlam i 2,
    Polynomial.smul_eq_C_mul, mul_sub] at h
  have h1 : Polynomial.C (lam ^ (-i)) *
      (Polynomial.C ((i - 2 * j : ℤ) : ℂ) * (Polynomial.C (lam ^ i) * wMinusY φ lam i 1)) =
      ((i - 2 * j : ℤ) : ℂ) • wMinusY φ lam i 1 := by
    rw [Polynomial.smul_eq_C_mul]
    calc
      Polynomial.C (lam ^ (-i)) *
          (Polynomial.C ((i - 2 * j : ℤ) : ℂ) * (Polynomial.C (lam ^ i) * wMinusY φ lam i 1))
          = (Polynomial.C (lam ^ (-i)) * Polynomial.C (lam ^ i)) *
              (Polynomial.C ((i - 2 * j : ℤ) : ℂ) * wMinusY φ lam i 1) := by ring
      _ = _ := by rw [hinv, one_mul]
  have h2 : Polynomial.C (lam ^ (-i)) * (Polynomial.C (lam ^ i) * wMinusY φ lam i 2) =
      wMinusY φ lam i 2 := by
    rw [← mul_assoc, hinv, one_mul]
  rw [h1, h2] at h
  exact h.symm

/-- Normalized shift-difference equation for $Y_{j,1}(t)$ and $Y_{0,1}(t)$ derived from
$[L_{-j,0}, L_{j,1}] = 2jL_{0,1} + L_{0,2}$ applied to $1$. -/
theorem wMinus_eq_Lmj0_Lj1
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (j : ℤ) :
    (Polynomial.X + Polynomial.C ((j : ℂ) * α)) *
        (wMinusY φ lam j 1).comp (Polynomial.X + Polynomial.C (j : ℂ)) -
      (Polynomial.X - Polynomial.C (j : ℂ) + Polynomial.C ((j : ℂ) * α)) *
        wMinusY φ lam j 1 +
      wMinusY φ lam j 2 =
    (2 * (j : ℂ)) • wMinusY φ lam 0 1 + wMinusY φ lam 0 2 := by
  have h := action_bracket_gen_one_zero φ lam α hlam hVir j (-j)
  have hbr : ⁅WAlg.gen .minus j 1, WAlg.gen .minus (-j) 0⁆ =
      -((2 * (j : ℂ)) • WAlg.gen .minus 0 1 + WAlg.gen .minus 0 2) := by
    rw [← lie_skew, WAlg.bracket_wMinus_gen]
    have h1 : ((j - -j : ℤ) : ℂ) = 2 * (j : ℂ) := by push_cast; ring
    have h2 : (((0 : ℕ) - (1 : ℕ) : ℤ) : ℂ) = -1 := by norm_num
    rw [neg_add_cancel, zero_add, h1, h2]; simp [sub_eq_add_neg]
  rw [add_neg_cancel, neg_zero, zpow_zero, map_one, one_mul, hbr, neg_lie, add_lie, smul_lie,
    map_neg, map_add, map_smul, action_one_eq_C_mul_wMinusY φ lam hlam 0 1,
    action_one_eq_C_mul_wMinusY φ lam hlam 0 2] at h
  simp only [zpow_zero, map_one, one_mul, Int.cast_neg, neg_mul, map_neg, sub_neg_eq_add,
    Polynomial.smul_eq_C_mul] at h ⊢
  linear_combination h

/-- Difference equation for $Y_{0,1}(t)$ and $Y_{i,1}(t)$ obtained by setting $j = 0$ in
`wMinus_eq_Lj1_Limj0`. -/
theorem wMinus_eq_L01_Li0
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i : ℤ) :
    (Polynomial.X - Polynomial.C ((i : ℂ) * α)) * wMinusY φ lam 0 1 -
      (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (wMinusY φ lam 0 1).comp (Polynomial.X - Polynomial.C (i : ℂ)) -
      wMinusY φ lam 0 2 =
    (i : ℂ) • wMinusY φ lam i 1 - wMinusY φ lam i 2 := by
  simpa using wMinus_eq_Lj1_Limj0 φ lam α hlam hVir i 0

/-- Combined difference equation eliminating the $m = 2$ terms $Y_{\bullet,2}(t)$ from
`wMinus_eq_Lj1_Limj0`, `wMinus_eq_Lmj0_Lj1`, and `wMinus_eq_L01_Li0`. -/
theorem wMinus_add_eqa
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i j : ℤ) :
    (Polynomial.X + Polynomial.C ((j : ℂ) * α)) *
        (wMinusY φ lam j 1).comp (Polynomial.X + Polynomial.C (j : ℂ)) -
      Polynomial.C ((i : ℂ) * α) * wMinusY φ lam j 1 -
      (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
        (wMinusY φ lam j 1).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) +
      Polynomial.C (2 * (j : ℂ)) * wMinusY φ lam i 1 =
    (Polynomial.X - Polynomial.C ((i : ℂ) * α) + Polynomial.C (2 * (j : ℂ))) *
        wMinusY φ lam 0 1 -
      (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (wMinusY φ lam 0 1).comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  have h1 := wMinus_eq_Lj1_Limj0 φ lam α hlam hVir i j
  have h2 := wMinus_eq_Lmj0_Lj1 φ lam α hlam hVir j
  have h3 := wMinus_eq_L01_Li0 φ lam α hlam hVir i
  simp only [Polynomial.smul_eq_C_mul, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    map_sub, map_mul, map_ofNat] at h1 h2 h3 ⊢
  linear_combination h1 + h2 - h3

/-- Specialized difference equation obtained by setting $j = i$ in `wMinus_add_eqa`. -/
theorem wMinus_add_eqa_j_eq_i
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i : ℤ) :
    (Polynomial.X + Polynomial.C ((i : ℂ) * α)) *
        (wMinusY φ lam i 1).comp (Polynomial.X + Polynomial.C (i : ℂ)) -
      (Polynomial.X + Polynomial.C ((i : ℂ) * α) - Polynomial.C (2 * (i : ℂ))) *
        wMinusY φ lam i 1 =
    (Polynomial.X - Polynomial.C ((i : ℂ) * α) + Polynomial.C (2 * (i : ℂ))) *
        wMinusY φ lam 0 1 -
      (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (wMinusY φ lam 0 1).comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  have h := wMinus_add_eqa φ lam α hlam hVir i i
  simp only [sub_self, Int.cast_zero, zero_mul, map_zero, sub_zero, Polynomial.comp_X] at h
  linear_combination h

/-! ### Polynomial shift-difference calculus and Claim 4.1 -/

private lemma choose_sub_one_cast (N : ℕ) (hN : 1 ≤ N) :
    (N.choose (N - 1) : ℂ) = (N : ℂ) := by
  rw [Nat.choose_symm hN, Nat.choose_one_right]

private lemma choose_sub_two_cast (N : ℕ) (hN : 2 ≤ N) :
    (N.choose (N - 2) : ℂ) = (N : ℂ) * ((N : ℂ) - 1) / 2 := by
  rw [← Nat.choose_symm (by omega : N - 2 ≤ N), show N - (N - 2) = 2 by omega]
  have h2 : (N.choose 2 * 2 : ℂ) = ((N * (N - 1) : ℕ) : ℂ) := by
    have hmul := Nat.add_one_mul_choose_eq (N - 1) 1
    rw [show N - 1 + 1 = N by omega, Nat.choose_one_right] at hmul
    exact_mod_cast hmul.symm
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h2
  linear_combination h2 / 2

private lemma choose_sub_three_cast (N : ℕ) (hN : 3 ≤ N) :
    (N.choose (N - 3) : ℂ) = (N : ℂ) * ((N : ℂ) - 1) * ((N : ℂ) - 2) / 6 := by
  rw [← Nat.choose_symm (by omega : N - 3 ≤ N), show N - (N - 3) = 3 by omega]
  have h3 : (N.choose 3 * 3 : ℂ) = ((N * (N - 1).choose 2 : ℕ) : ℂ) := by
    have hmul := Nat.add_one_mul_choose_eq (N - 1) 2
    rw [show N - 1 + 1 = N by omega] at hmul
    exact_mod_cast hmul.symm
  have h2 := choose_sub_two_cast (N - 1) (by omega)
  rw [← Nat.choose_symm (by omega : N - 1 - 2 ≤ N - 1),
    show N - 1 - (N - 1 - 2) = 2 by omega] at h2
  rw [Nat.cast_mul] at h3
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h2
  linear_combination h3 / 3 + (N : ℂ) * h2 / 3

private lemma sum_range_succ_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ}
    (h : a = b + 1) :
    ∑ r ∈ Finset.range a, f r = (∑ r ∈ Finset.range b, f r) + f b := by
  subst h; exact Finset.sum_range_succ f b

private lemma coeff_comp_X_add_C (P : Polynomial ℂ) (K n : ℕ) (hdeg : P.natDegree ≤ K) (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff n =
      ∑ r ∈ Finset.range (K + 1), P.coeff r * (c ^ (r - n) * (r.choose n : ℂ)) := by
  have hexp : P.comp (Polynomial.X + Polynomial.C c) =
      ∑ r ∈ Finset.range (K + 1),
        Polynomial.C (P.coeff r) * (Polynomial.X + Polynomial.C c) ^ r := by
    conv_lhs => rw [Polynomial.as_sum_range' P (K + 1) (by omega), Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp]
  rw [hexp, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]

private lemma coeff_comp_gt (P : Polynomial ℂ) (K n : ℕ) (hdeg : P.natDegree ≤ K) (hn : K < n)
    (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff n = 0 := by
  rw [coeff_comp_X_add_C P K n hdeg c]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrK : r ≤ K := by have := Finset.mem_range.mp hr; omega
  simp [Nat.choose_eq_zero_of_lt (by omega : r < n)]

private lemma coeff_comp_top (P : Polynomial ℂ) (K : ℕ) (hdeg : P.natDegree ≤ K) (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff K = P.coeff K := by
  rw [coeff_comp_X_add_C P K K hdeg c, Finset.sum_range_succ,
    Finset.sum_eq_zero fun r hr ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]]
  simp

private lemma coeff_comp_sub_one (P : Polynomial ℂ) (K : ℕ) (hdeg : P.natDegree ≤ K)
    (hK : 1 ≤ K) (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff (K - 1) =
      P.coeff (K - 1) + P.coeff K * (c * (K : ℂ)) := by
  rw [coeff_comp_X_add_C P K (K - 1) hdeg c, sum_range_succ_eq _ rfl,
    sum_range_succ_eq _ (show K = (K - 1) + 1 by omega),
    Finset.sum_eq_zero fun r hr ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]]
  simp [show K - (K - 1) = 1 by omega, choose_sub_one_cast K hK]

private lemma coeff_comp_sub_two (P : Polynomial ℂ) (K : ℕ) (hdeg : P.natDegree ≤ K)
    (hK : 2 ≤ K) (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff (K - 2) =
      P.coeff (K - 2) + P.coeff (K - 1) * (c * ((K - 1 : ℕ) : ℂ)) +
        P.coeff K * (c ^ 2 * ((K : ℂ) * ((K : ℂ) - 1) / 2)) := by
  rw [coeff_comp_X_add_C P K (K - 2) hdeg c, sum_range_succ_eq _ rfl,
    sum_range_succ_eq _ (show K = (K - 1) + 1 by omega),
    sum_range_succ_eq _ (show K - 1 = (K - 2) + 1 by omega),
    Finset.sum_eq_zero fun r hr ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]]
  have hch1 : ((K - 1).choose (K - 2) : ℂ) = ((K - 1 : ℕ) : ℂ) := by
    simpa [show K - 1 - 1 = K - 2 by omega] using choose_sub_one_cast (K - 1) (by omega)
  rw [show K - (K - 2) = 2 by omega, show K - 1 - (K - 2) = 1 by omega, Nat.sub_self,
    pow_zero, pow_one, Nat.choose_self, Nat.cast_one, mul_one, mul_one, zero_add, hch1,
    choose_sub_two_cast K hK]

private lemma coeff_comp_sub_three (P : Polynomial ℂ) (K : ℕ) (hdeg : P.natDegree ≤ K)
    (hK : 3 ≤ K) (c : ℂ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff (K - 3) =
      P.coeff (K - 3) + P.coeff (K - 2) * (c * ((K - 2 : ℕ) : ℂ)) +
        P.coeff (K - 1) * (c ^ 2 * (((K - 1 : ℕ) : ℂ) * (((K - 1 : ℕ) : ℂ) - 1) / 2)) +
        P.coeff K * (c ^ 3 * ((K : ℂ) * ((K : ℂ) - 1) * ((K : ℂ) - 2) / 6)) := by
  rw [coeff_comp_X_add_C P K (K - 3) hdeg c, sum_range_succ_eq _ rfl,
    sum_range_succ_eq _ (show K = (K - 1) + 1 by omega),
    sum_range_succ_eq _ (show K - 1 = (K - 2) + 1 by omega),
    sum_range_succ_eq _ (show K - 2 = (K - 3) + 1 by omega),
    Finset.sum_eq_zero fun r hr ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]]
  have hch1 : ((K - 2).choose (K - 3) : ℂ) = ((K - 2 : ℕ) : ℂ) := by
    simpa [show K - 2 - 1 = K - 3 by omega] using choose_sub_one_cast (K - 2) (by omega)
  have hch2 : ((K - 1).choose (K - 3) : ℂ) =
      ((K - 1 : ℕ) : ℂ) * (((K - 1 : ℕ) : ℂ) - 1) / 2 := by
    simpa [show K - 1 - 2 = K - 3 by omega] using choose_sub_two_cast (K - 1) (by omega)
  rw [show K - (K - 3) = 3 by omega, show K - 1 - (K - 3) = 2 by omega,
    show K - 2 - (K - 3) = 1 by omega, Nat.sub_self, pow_zero, pow_one, Nat.choose_self,
    Nat.cast_one, mul_one, mul_one, zero_add, hch1, hch2, choose_sub_three_cast K hK]

private noncomputable def shiftPair (c₁ d₁ c₂ d₂ : ℂ) (P : Polynomial ℂ) : Polynomial ℂ :=
  (Polynomial.X + Polynomial.C c₁) * P.comp (Polynomial.X + Polynomial.C d₁) -
    (Polynomial.X + Polynomial.C c₂) * P.comp (Polynomial.X + Polynomial.C d₂)

private lemma coeff_X_mul (Q : Polynomial ℂ) (m : ℕ) :
    (Polynomial.X * Q).coeff m = if m = 0 then 0 else Q.coeff (m - 1) := by
  cases m with | zero => simp | succ k => simp

private lemma coeff_X_add_C_mul (c : ℂ) (Q : Polynomial ℂ) (m : ℕ) :
    ((Polynomial.X + Polynomial.C c) * Q).coeff m =
      (if m = 0 then 0 else Q.coeff (m - 1)) + c * Q.coeff m := by
  rw [add_mul, Polynomial.coeff_add, coeff_X_mul, Polynomial.coeff_C_mul]

private lemma shiftPair_coeff_gt (c₁ d₁ c₂ d₂ : ℂ) (P : Polynomial ℂ) (K m : ℕ)
    (hdeg : P.natDegree ≤ K) (hm : K < m) :
    (shiftPair c₁ d₁ c₂ d₂ P).coeff m = 0 := by
  dsimp only [shiftPair]
  rw [Polynomial.coeff_sub, coeff_X_add_C_mul, coeff_X_add_C_mul,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    coeff_comp_gt P K m hdeg hm, coeff_comp_gt P K m hdeg hm]
  by_cases hm1 : m = K + 1
  · subst hm1; simp [coeff_comp_top P K hdeg]
  · simp [coeff_comp_gt P K (m - 1) hdeg (by omega)]

private lemma shiftPair_coeff_top (c₁ d₁ c₂ d₂ : ℂ) (P : Polynomial ℂ) (K : ℕ)
    (hdeg : P.natDegree ≤ K) :
    (shiftPair c₁ d₁ c₂ d₂ P).coeff K =
      ((K : ℂ) * (d₁ - d₂) + (c₁ - c₂)) * P.coeff K := by
  dsimp only [shiftPair]
  rw [Polynomial.coeff_sub, coeff_X_add_C_mul, coeff_X_add_C_mul]
  cases K with
  | zero =>
    simp only [↓reduceIte, zero_add, CharP.cast_eq_zero, zero_mul]
    rw [coeff_comp_top P 0 hdeg d₁, coeff_comp_top P 0 hdeg d₂]; ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [coeff_comp_sub_one P (k + 1) hdeg (by omega) d₁,
      coeff_comp_sub_one P (k + 1) hdeg (by omega) d₂,
      coeff_comp_top P (k + 1) hdeg d₁, coeff_comp_top P (k + 1) hdeg d₂]
    simp only [Nat.add_sub_cancel]; ring

/-- For all $i \in \mathbb{Z}$, $\deg Y_{i,1}(t) = \deg Y_{0,1}(t)$ and the leading
coefficient of $Y_{i,1}(t)$ equals that of $Y_{0,1}(t)$. -/
theorem claim_4_1
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    [LieModule ℂ WMinus M] (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i : ℤ) :
    (wMinusY φ lam i 1).natDegree = (wMinusY φ lam 0 1).natDegree ∧
      (wMinusY φ lam i 1).leadingCoeff = (wMinusY φ lam 0 1).leadingCoeff := by
  by_cases hi : i = 0
  · subst hi; exact ⟨rfl, rfl⟩
  · have hi_ne : (i : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hi
    set Pi := wMinusY φ lam i 1
    set P0 := wMinusY φ lam 0 1
    set Ni := Pi.natDegree
    set N0 := P0.natDegree
    have heq :
        shiftPair ((i : ℂ) * α) (i : ℂ) ((i : ℂ) * α - 2 * (i : ℂ)) 0 Pi =
          -shiftPair (-(i : ℂ) * α) (-(i : ℂ)) (-(i : ℂ) * α + 2 * (i : ℂ)) 0 P0 := by
      have h := wMinus_add_eqa_j_eq_i φ lam α hlam hVir i
      dsimp only [shiftPair, Pi, P0]
      simp only [map_zero, add_zero, Polynomial.comp_X, sub_eq_add_neg, neg_mul,
        map_add, map_neg] at h ⊢
      linear_combination h
    have hcoeff_L : ∀ K, Pi.natDegree ≤ K →
        (shiftPair ((i : ℂ) * α) (i : ℂ) ((i : ℂ) * α - 2 * (i : ℂ)) 0 Pi).coeff K =
          ((K : ℂ) + 2) * (i : ℂ) * Pi.coeff K := fun K hK ↦ by
      rw [shiftPair_coeff_top _ _ _ _ Pi K hK]; ring
    have hcoeff_R : ∀ K, P0.natDegree ≤ K →
        (-shiftPair (-(i : ℂ) * α) (-(i : ℂ)) (-(i : ℂ) * α + 2 * (i : ℂ)) 0 P0).coeff K =
          ((K : ℂ) + 2) * (i : ℂ) * P0.coeff K := fun K hK ↦ by
      rw [Polynomial.coeff_neg, shiftPair_coeff_top _ _ _ _ P0 K hK]; ring
    have hfac_ne : ∀ K : ℕ, ((K : ℂ) + 2) * (i : ℂ) ≠ 0 := fun K ↦
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (K + 1)) hi_ne
    by_cases hP0 : P0 = 0
    · have hL0 : shiftPair ((i : ℂ) * α) (i : ℂ) ((i : ℂ) * α - 2 * (i : ℂ)) 0 Pi = 0 := by
        rw [heq, hP0]; simp [shiftPair]
      have hci : ((Ni : ℂ) + 2) * (i : ℂ) * Pi.coeff Ni = 0 := by
        rw [← hcoeff_L Ni (le_refl Ni), hL0, Polynomial.coeff_zero]
      have hPi0 : Pi = 0 :=
        Polynomial.leadingCoeff_eq_zero.mp ((mul_eq_zero.mp hci).resolve_left (hfac_ne Ni))
      simp [Ni, N0, hPi0, hP0]
    · have hP0_lead : P0.coeff N0 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      have hN0_le : N0 ≤ Ni := by
        by_contra! hlt
        have hgt := shiftPair_coeff_gt ((i : ℂ) * α) (i : ℂ) ((i : ℂ) * α - 2 * (i : ℂ)) 0
          Pi Ni N0 (le_refl Ni) hlt
        rw [heq, hcoeff_R N0 (le_refl N0)] at hgt
        exact hP0_lead ((mul_eq_zero.mp hgt).resolve_left (hfac_ne N0))
      have hNi_le : Ni ≤ N0 := by
        by_contra! hlt
        have hgt :
            (-shiftPair (-(i : ℂ) * α) (-(i : ℂ)) (-(i : ℂ) * α + 2 * (i : ℂ)) 0 P0).coeff Ni =
              0 := by
          rw [Polynomial.coeff_neg, shiftPair_coeff_gt _ _ _ _ P0 N0 Ni (le_refl N0) hlt, neg_zero]
        rw [← heq, hcoeff_L Ni (le_refl Ni)] at hgt
        have hPi0 : Pi = 0 :=
          Polynomial.leadingCoeff_eq_zero.mp ((mul_eq_zero.mp hgt).resolve_left (hfac_ne Ni))
        have : Ni = 0 := by simp [Ni, hPi0]
        omega
      have hdeg_eq : Ni = N0 := le_antisymm hNi_le hN0_le
      refine ⟨hdeg_eq, ?_⟩
      have htop := congrArg (fun p : Polynomial ℂ ↦ p.coeff N0) heq
      rw [hcoeff_L N0 (by omega), hcoeff_R N0 (le_refl N0)] at htop
      have hceq : Pi.coeff N0 = P0.coeff N0 := mul_left_cancel₀ (hfac_ne N0) htop
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff]
      change Pi.coeff Ni = P0.coeff N0
      rw [hdeg_eq, hceq]

/-! ### Difference polynomial `diffPoly` and Example $N = 3$ -/

private noncomputable def twoY (Y0 Y1 : Polynomial ℂ) (α : ℂ) (i : ℤ) : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C ((i : ℂ) * α) + 2) * Y0 -
    (Polynomial.X - Polynomial.C ((i : ℂ) * α)) * Y0.comp (Polynomial.X - Polynomial.C (i : ℂ)) -
    (Polynomial.X + Polynomial.C α) * Y1.comp (Polynomial.X + 1) +
    Polynomial.C ((i : ℂ) * α) * Y1 +
    (Polynomial.X - Polynomial.C (((i - 1 : ℤ) : ℂ) * α)) *
      Y1.comp (Polynomial.X - Polynomial.C ((i - 1 : ℤ) : ℂ))

private noncomputable def diffPoly (Y0 Y1 : Polynomial ℂ) (α : ℂ) (i j : ℤ) : Polynomial ℂ :=
  (Polynomial.X + Polynomial.C ((j : ℂ) * α)) *
      (twoY Y0 Y1 α j).comp (Polynomial.X + Polynomial.C (j : ℂ)) -
    Polynomial.C ((i : ℂ) * α) * twoY Y0 Y1 α j -
    (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
      (twoY Y0 Y1 α j).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) +
    Polynomial.C (2 * (j : ℂ)) * twoY Y0 Y1 α i -
    2 * ((Polynomial.X - Polynomial.C ((i : ℂ) * α) + Polynomial.C (2 * (j : ℂ))) * Y0 -
      (Polynomial.X - Polynomial.C ((i : ℂ) * α)) * Y0.comp (Polynomial.X - Polynomial.C (i : ℂ)))

private lemma twoY_wMinusY
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0) (hVir : VirAction φ lam α)
    (i : ℤ) :
    (2 : ℂ) • wMinusY φ lam i 1 = twoY (wMinusY φ lam 0 1) (wMinusY φ lam 1 1) α i := by
  have h := wMinus_add_eqa φ lam α hlam hVir i 1
  simp only [Int.cast_one, one_mul, mul_one, Polynomial.C_1, Polynomial.smul_eq_C_mul,
    Polynomial.C_ofNat] at h ⊢
  dsimp only [twoY]
  linear_combination h

private lemma diffPoly_wMinusY
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0) (hVir : VirAction φ lam α)
    (i j : ℤ) :
    diffPoly (wMinusY φ lam 0 1) (wMinusY φ lam 1 1) α i j = 0 := by
  have heq := wMinus_add_eqa φ lam α hlam hVir i j
  have h2j := twoY_wMinusY φ lam α hlam hVir j
  have h2i := twoY_wMinusY φ lam α hlam hVir i
  have hcomp1 :
      (twoY (wMinusY φ lam 0 1) (wMinusY φ lam 1 1) α j).comp
          (Polynomial.X + Polynomial.C (j : ℂ)) =
        2 * (wMinusY φ lam j 1).comp (Polynomial.X + Polynomial.C (j : ℂ)) := by
    rw [← h2j, Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_ofNat]
  have hcomp2 :
      (twoY (wMinusY φ lam 0 1) (wMinusY φ lam 1 1) α j).comp
          (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) =
        2 * (wMinusY φ lam j 1).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) := by
    rw [← h2j, Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_ofNat]
  rw [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat] at h2j h2i
  dsimp only [diffPoly]
  rw [hcomp1, hcomp2, ← h2j, ← h2i]
  linear_combination 2 * heq

private lemma eval_twoY (P Q : Polynomial ℂ) (α : ℂ) (k : ℤ) (x : ℂ) :
    (twoY P Q α k).eval x =
      (x - (k : ℂ) * α + 2) * P.eval x - (x - (k : ℂ) * α) * P.eval (x - (k : ℂ)) -
        (x + α) * Q.eval (x + 1) + (k : ℂ) * α * Q.eval x +
        (x - ((k - 1 : ℤ) : ℂ) * α) * Q.eval (x - ((k - 1 : ℤ) : ℂ)) := by
  dsimp only [twoY]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one]

private lemma derivative_twoY (Y0 Y1 : Polynomial ℂ) (α : ℂ) (k : ℤ) :
    Polynomial.derivative (twoY Y0 Y1 α k) =
      Y0 + (Polynomial.X - Polynomial.C ((k : ℂ) * α) + 2) * Polynomial.derivative Y0 -
        Y0.comp (Polynomial.X - Polynomial.C (k : ℂ)) -
        (Polynomial.X - Polynomial.C ((k : ℂ) * α)) *
          (Polynomial.derivative Y0).comp (Polynomial.X - Polynomial.C (k : ℂ)) -
        Y1.comp (Polynomial.X + Polynomial.C 1) -
        (Polynomial.X + Polynomial.C α) *
          (Polynomial.derivative Y1).comp (Polynomial.X + Polynomial.C 1) +
        Polynomial.C ((k : ℂ) * α) * Polynomial.derivative Y1 +
        Y1.comp (Polynomial.X - Polynomial.C ((k - 1 : ℤ) : ℂ)) +
        (Polynomial.X - Polynomial.C (((k - 1 : ℤ) : ℂ) * α)) *
          (Polynomial.derivative Y1).comp (Polynomial.X - Polynomial.C ((k - 1 : ℤ) : ℂ)) := by
  have h1 : (Polynomial.X + 1 : Polynomial ℂ) = Polynomial.X + Polynomial.C 1 := by simp
  have hd_add : ∀ (P : Polynomial ℂ) (c : ℂ),
      Polynomial.derivative (P.comp (Polynomial.X + Polynomial.C c)) =
        (Polynomial.derivative P).comp (Polynomial.X + Polynomial.C c) := fun P c ↦ by
    rw [Polynomial.derivative_comp]; simp
  have hd_sub : ∀ (P : Polynomial ℂ) (c : ℂ),
      Polynomial.derivative (P.comp (Polynomial.X - Polynomial.C c)) =
        (Polynomial.derivative P).comp (Polynomial.X - Polynomial.C c) := fun P c ↦ by
    rw [sub_eq_add_neg, ← map_neg, hd_add]
  dsimp only [twoY]
  rw [h1]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_ofNat, hd_sub, hd_add]
  ring

private lemma deriv_eval_twoY (P Q : Polynomial ℂ) (α : ℂ) (k : ℤ) (x : ℂ) :
    (Polynomial.derivative (twoY P Q α k)).eval x =
      P.eval x + (x - (k : ℂ) * α + 2) * (Polynomial.derivative P).eval x -
        P.eval (x - (k : ℂ)) -
        (x - (k : ℂ) * α) * (Polynomial.derivative P).eval (x - (k : ℂ)) -
        Q.eval (x + 1) - (x + α) * (Polynomial.derivative Q).eval (x + 1) +
        (k : ℂ) * α * (Polynomial.derivative Q).eval x +
        Q.eval (x - ((k - 1 : ℤ) : ℂ)) +
        (x - ((k - 1 : ℤ) : ℂ) * α) * (Polynomial.derivative Q).eval (x - ((k - 1 : ℤ) : ℂ)) := by
  rw [derivative_twoY]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]

private lemma eval_diffPoly_zero (Y0 Y1 : Polynomial ℂ) (α : ℂ) (i j : ℤ) :
    (diffPoly Y0 Y1 α i j).eval 0 =
      ((j : ℂ) * α) * (twoY Y0 Y1 α j).eval (j : ℂ) -
        ((i : ℂ) * α) * (twoY Y0 Y1 α j).eval 0 +
        (((i - j : ℤ) : ℂ) * α) * (twoY Y0 Y1 α j).eval (-((i - j : ℤ) : ℂ)) +
        (2 * (j : ℂ)) * (twoY Y0 Y1 α i).eval 0 -
        2 * ((-((i : ℂ) * α) + 2 * (j : ℂ)) * Y0.eval 0 +
          ((i : ℂ) * α) * Y0.eval (-(i : ℂ))) := by
  dsimp only [diffPoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, zero_add, zero_sub]
  ring

private lemma deriv_eval_diffPoly_zero (Y0 Y1 : Polynomial ℂ) (α : ℂ) (i j : ℤ) :
    (Polynomial.derivative (diffPoly Y0 Y1 α i j)).eval 0 =
      (twoY Y0 Y1 α j).eval (j : ℂ) +
        ((j : ℂ) * α) * (Polynomial.derivative (twoY Y0 Y1 α j)).eval (j : ℂ) -
        ((i : ℂ) * α) * (Polynomial.derivative (twoY Y0 Y1 α j)).eval 0 -
        (twoY Y0 Y1 α j).eval (-((i - j : ℤ) : ℂ)) +
        (((i - j : ℤ) : ℂ) * α) *
          (Polynomial.derivative (twoY Y0 Y1 α j)).eval (-((i - j : ℤ) : ℂ)) +
        (2 * (j : ℂ)) * (Polynomial.derivative (twoY Y0 Y1 α i)).eval 0 -
        2 * (Y0.eval 0 + (-((i : ℂ) * α) + 2 * (j : ℂ)) * (Polynomial.derivative Y0).eval 0 -
          Y0.eval (-(i : ℂ)) + ((i : ℂ) * α) * (Polynomial.derivative Y0).eval (-(i : ℂ))) := by
  have hd_add : ∀ (P : Polynomial ℂ) (c : ℂ),
      Polynomial.derivative (P.comp (Polynomial.X + Polynomial.C c)) =
        (Polynomial.derivative P).comp (Polynomial.X + Polynomial.C c) := fun P c ↦ by
    rw [Polynomial.derivative_comp]; simp
  have hd_sub : ∀ (P : Polynomial ℂ) (c : ℂ),
      Polynomial.derivative (P.comp (Polynomial.X - Polynomial.C c)) =
        (Polynomial.derivative P).comp (Polynomial.X - Polynomial.C c) := fun P c ↦ by
    rw [sub_eq_add_neg, ← map_neg, hd_add]
  dsimp only [diffPoly]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_ofNat, hd_add, hd_sub,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_zero,
    Polynomial.eval_one, zero_add, zero_sub, zero_mul]
  ring

private lemma cubic_eval_and_deriv (P : Polynomial ℂ) (hdeg : P.natDegree ≤ 3) :
    (∀ x : ℂ, P.eval x =
        P.coeff 0 + P.coeff 1 * x + P.coeff 2 * x ^ 2 + P.coeff 3 * x ^ 3) ∧
      (∀ x : ℂ, (Polynomial.derivative P).eval x =
        P.coeff 1 + 2 * P.coeff 2 * x + 3 * P.coeff 3 * x ^ 2) := by
  have hP : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (P.coeff 3) * Polynomial.X ^ 3 := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (by omega : P.natDegree < 4)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · conv_lhs => rw [hP]
    simp [pow_succ]
  · have hder : Polynomial.derivative P =
        Polynomial.C (P.coeff 1) + Polynomial.C (2 * P.coeff 2) * Polynomial.X +
          Polynomial.C (3 * P.coeff 3) * Polynomial.X ^ 2 := by
      conv_lhs => rw [hP]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
        Polynomial.derivative_X, Polynomial.derivative_pow, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    rw [hder]; simp [pow_two]

/-- For $N = 3$, both the $\alpha \neq 0$ four-equation system and the $\alpha = 0$ two-equation
system force $a_3^{(0)} = 0$. -/
theorem example_N_eq_3 (a3 a20 a21 α : ℂ) :
    (α ≠ 0 →
      (1 + 2 * α) * (2 * (a20 - a21) - 3 * (1 + α) * a3) = 0 →
      (1 + 2 * α) * (a20 - a21) - (1 + 3 * α + 8 * α ^ 2) * a3 = 0 →
      2 * (a20 - a21) - 3 * (1 + α) * a3 = 0 →
      (1 - α) * (a20 - a21) - a3 = 0 →
      a3 = 0) ∧
    (α = 0 →
      2 * (a20 - a21) - 3 * a3 = 0 →
      (a20 - a21) - a3 = 0 →
      a3 = 0) := by
  refine ⟨fun _ _ h2 h3 h4 ↦ ?_, fun _ h1 h2 ↦ ?_⟩
  · have h22 : (22 : ℂ) * a3 = 0 := by
      linear_combination
        (-6 * (7 + 9 * α)) * h2 +
        (3 * (7 + 9 * α) * (1 + 2 * α) - (43 + 90 * α) * (1 - α)) * h3 +
        (2 * (43 + 90 * α)) * h4
    exact (mul_eq_zero.mp h22).resolve_left (by norm_num)
  · linear_combination 2 * h2 - h1

/-- When $N = \deg Y_{0,1}(t) = 3$, the coefficients $a_3^{(0)}$, $a_2^{(0)}$, and $a_2^{(1)}$
satisfy both the $\alpha \neq 0$ four-equation system and the $\alpha = 0$ two-equation system. -/
theorem wMinus_natDegree_three_system
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    [LieModule ℂ WMinus M] (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (hN3 : (wMinusY φ lam 0 1).natDegree = 3) :
    let a3 := (wMinusY φ lam 0 1).coeff 3
    let a20 := (wMinusY φ lam 0 1).coeff 2
    let a21 := (wMinusY φ lam 1 1).coeff 2
    (α ≠ 0 →
      (1 + 2 * α) * (2 * (a20 - a21) - 3 * (1 + α) * a3) = 0 ∧
      (1 + 2 * α) * (a20 - a21) - (1 + 3 * α + 8 * α ^ 2) * a3 = 0 ∧
      2 * (a20 - a21) - 3 * (1 + α) * a3 = 0 ∧
      (1 - α) * (a20 - a21) - a3 = 0) ∧
    (α = 0 →
      2 * (a20 - a21) - 3 * a3 = 0 ∧
      (a20 - a21) - a3 = 0) := by
  intro a3 a20 a21
  set Y0 := wMinusY φ lam 0 1
  set Y1 := wMinusY φ lam 1 1
  have hc1 := claim_4_1 M φ lam α hlam hVir 1
  have hY1_deg : Y1.natDegree = 3 := hc1.1.trans hN3
  have hY1_c3 : Y1.coeff 3 = a3 := by
    have h0 : Y0.leadingCoeff = a3 := by rw [Polynomial.leadingCoeff, hN3]
    have h1 : Y1.leadingCoeff = Y1.coeff 3 := by rw [Polynomial.leadingCoeff, hY1_deg]
    rw [← h1, hc1.2, h0]
  have hD0 : ∀ i j : ℤ, (diffPoly Y0 Y1 α i j).eval 0 = 0 := fun i j ↦ by
    rw [diffPoly_wMinusY φ lam α hlam hVir i j, Polynomial.eval_zero]
  have hD1 : ∀ i j : ℤ, (Polynomial.derivative (diffPoly Y0 Y1 α i j)).eval 0 = 0 := fun i j ↦ by
    rw [diffPoly_wMinusY φ lam α hlam hVir i j, Polynomial.derivative_zero, Polynomial.eval_zero]
  obtain ⟨hY0_ev, hY0_der⟩ := cubic_eval_and_deriv Y0 (by omega)
  obtain ⟨hY1_ev, hY1_der⟩ := cubic_eval_and_deriv Y1 (by omega)
  have hE1_11 := hD1 1 1; have hE1_21 := hD1 2 1; have hE1_12 := hD1 1 2
  rw [deriv_eval_diffPoly_zero] at hE1_11 hE1_21 hE1_12
  simp only [eval_twoY, deriv_eval_twoY, hY0_ev, hY0_der, hY1_ev, hY1_der, hY1_c3]
    at hE1_11 hE1_21 hE1_12
  have heq1_raw : 4 * ((1 + 2 * α) * (2 * (a20 - a21) - 3 * (1 + α) * a3)) = 0 := by
    linear_combination -hE1_21 + 2 * hE1_11
  have heq2_raw : 6 * ((1 + 2 * α) * (a20 - a21) - (1 + 3 * α + 8 * α ^ 2) * a3) = 0 := by
    linear_combination hE1_12 - 2 * hE1_11
  refine ⟨fun hα ↦ ?_, fun hα0 ↦ ?_⟩
  · have hE0_11 := hD0 1 1; have hE0_21 := hD0 2 1; have hE0_31 := hD0 3 1
    have hE0_12 := hD0 1 2; have hE0_13 := hD0 1 3
    rw [eval_diffPoly_zero] at hE0_11 hE0_21 hE0_31 hE0_12 hE0_13
    simp only [eval_twoY, hY0_ev, hY1_ev, hY1_c3] at hE0_11 hE0_21 hE0_31 hE0_12 hE0_13
    have heq3_raw : (24 * α) * (2 * (a20 - a21) - 3 * (1 + α) * a3) = 0 := by
      linear_combination 2 * hE0_31 - 6 * hE0_21 + 6 * hE0_11
    have heq4_raw : (48 * α) * ((1 - α) * (a20 - a21) - a3) = 0 := by
      linear_combination 2 * hE0_13 - 6 * hE0_12 + 6 * hE0_11
    exact ⟨(mul_eq_zero.mp heq1_raw).resolve_left (by norm_num),
      (mul_eq_zero.mp heq2_raw).resolve_left (by norm_num),
      (mul_eq_zero.mp heq3_raw).resolve_left (mul_ne_zero (by norm_num) hα),
      (mul_eq_zero.mp heq4_raw).resolve_left (mul_ne_zero (by norm_num) hα)⟩
  · subst hα0
    refine ⟨?_, ?_⟩
    · linear_combination (1 / 4 : ℂ) * heq1_raw
    · linear_combination (1 / 6 : ℂ) * heq2_raw

private lemma natDegree_three_false
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    [LieModule ℂ WMinus M] (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : VirAction φ lam α) (hN3 : (wMinusY φ lam 0 1).natDegree = 3) :
    False := by
  have hsys := wMinus_natDegree_three_system M φ lam α hlam hVir hN3
  have hex := example_N_eq_3 ((wMinusY φ lam 0 1).coeff 3) ((wMinusY φ lam 0 1).coeff 2)
    ((wMinusY φ lam 1 1).coeff 2) α
  have hc3 : (wMinusY φ lam 0 1).coeff 3 = 0 := by
    by_cases hα : α = 0
    · obtain ⟨h1, h2⟩ := hsys.2 hα; exact hex.2 hα h1 h2
    · obtain ⟨h1, h2, h3, h4⟩ := hsys.1 hα; exact hex.1 hα h1 h2 h3 h4
  have hne : wMinusY φ lam 0 1 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hN3; omega
  have hlc : (wMinusY φ lam 0 1).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [Polynomial.leadingCoeff, hN3] at hlc
  exact hlc hc3

/-! ### Impossibility of $N \ge 4$ and Claim 4.2 -/

private lemma shiftPair_coeffs (c₁ d₁ c₂ d₂ : ℂ) (R : Polynomial ℂ) (N : ℕ)
    (hR : R.natDegree ≤ N) (hN : 4 ≤ N) :
    let S := shiftPair c₁ d₁ c₂ d₂ R
    S.coeff N = ((N : ℂ) * (d₁ - d₂) + (c₁ - c₂)) * R.coeff N ∧
      S.coeff (N - 1) =
        ((N : ℂ) * ((N : ℂ) - 1) / 2 * (d₁ ^ 2 - d₂ ^ 2) +
            (N : ℂ) * (c₁ * d₁ - c₂ * d₂)) * R.coeff N +
          (((N : ℂ) - 1) * (d₁ - d₂) + (c₁ - c₂)) * R.coeff (N - 1) ∧
      S.coeff (N - 2) =
        ((N : ℂ) * ((N : ℂ) - 1) * ((N : ℂ) - 2) / 6 * (d₁ ^ 3 - d₂ ^ 3) +
            (N : ℂ) * ((N : ℂ) - 1) / 2 * (c₁ * d₁ ^ 2 - c₂ * d₂ ^ 2)) * R.coeff N +
          (((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 * (d₁ ^ 2 - d₂ ^ 2) +
            ((N : ℂ) - 1) * (c₁ * d₁ - c₂ * d₂)) * R.coeff (N - 1) +
          (((N : ℂ) - 2) * (d₁ - d₂) + (c₁ - c₂)) * R.coeff (N - 2) := by
  dsimp only
  have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hN2 : ((N - 2 : ℕ) : ℂ) = (N : ℂ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine ⟨shiftPair_coeff_top c₁ d₁ c₂ d₂ R N hR, ?_, ?_⟩
  · dsimp only [shiftPair]
    rw [Polynomial.coeff_sub, coeff_X_add_C_mul, coeff_X_add_C_mul,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      show N - 1 - 1 = N - 2 by omega,
      coeff_comp_sub_two R N hR (by omega) d₁, coeff_comp_sub_two R N hR (by omega) d₂,
      coeff_comp_sub_one R N hR (by omega) d₁, coeff_comp_sub_one R N hR (by omega) d₂, hN1]
    ring
  · dsimp only [shiftPair]
    rw [Polynomial.coeff_sub, coeff_X_add_C_mul, coeff_X_add_C_mul,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      show N - 2 - 1 = N - 3 by omega,
      coeff_comp_sub_three R N hR (by omega) d₁, coeff_comp_sub_three R N hR (by omega) d₂,
      coeff_comp_sub_two R N hR (by omega) d₁, coeff_comp_sub_two R N hR (by omega) d₂, hN1, hN2]
    ring

private lemma twoY_coeffs_of_eq_top (p q : Polynomial ℂ) (N : ℕ)
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (htop : p.coeff N = q.coeff N)
    (hN : 4 ≤ N) (α : ℂ) (k : ℤ) :
    let Y := twoY p q α k
    Y.natDegree ≤ N ∧
      Y.coeff N = 2 * q.coeff N ∧
      Y.coeff (N - 1) =
        ((k : ℂ) * ((N : ℂ) - 1) + 2) * p.coeff (N - 1) -
          (k : ℂ) * ((N : ℂ) - 1) * q.coeff (N - 1) -
          (k : ℂ) * (N : ℂ) * (2 * α + (N : ℂ) - 1) * q.coeff N ∧
      Y.coeff (N - 2) =
        ((k : ℂ) * ((N : ℂ) - 2) + 2) * p.coeff (N - 2) -
          (k : ℂ) * ((N : ℂ) - 2) * q.coeff (N - 2) -
          (k : ℂ) ^ 2 * ((N : ℂ) - 1) * (2 * α + (N : ℂ) - 2) / 2 * p.coeff (N - 1) +
          (k : ℂ) * ((k : ℂ) - 2) * ((N : ℂ) - 1) * (2 * α + (N : ℂ) - 2) / 2 * q.coeff (N - 1) +
          (k : ℂ) * ((k : ℂ) - 1) * (N : ℂ) * ((N : ℂ) - 1) / 2 *
            (3 * α + (N : ℂ) - 2) * q.coeff N := by
  dsimp only
  have heq : twoY p q α k =
      shiftPair (-(k : ℂ) * α + 2) 0 (-(k : ℂ) * α) (-(k : ℂ)) p +
        shiftPair (-(((k - 1 : ℤ) : ℂ) * α)) (-((k - 1 : ℤ) : ℂ)) α 1 q +
        Polynomial.C ((k : ℂ) * α) * q := by
    dsimp only [twoY, shiftPair]
    simp only [map_zero, add_zero, Polynomial.comp_X, sub_eq_add_neg, neg_mul, map_add, map_neg,
      Polynomial.C_1, Polynomial.C_ofNat]
    ring
  have hdeg : (twoY p q α k).natDegree ≤ N := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    have h1 := shiftPair_coeff_gt (-(k : ℂ) * α + 2) 0 (-(k : ℂ) * α) (-(k : ℂ)) p N m hp hm
    have h2 := shiftPair_coeff_gt (-(((k - 1 : ℤ) : ℂ) * α)) (-((k - 1 : ℤ) : ℂ)) α 1 q N m hq hm
    rw [heq, Polynomial.coeff_add, Polynomial.coeff_add, h1, h2, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    ring
  obtain ⟨hpN, hp1, hp2⟩ :=
    shiftPair_coeffs (-(k : ℂ) * α + 2) 0 (-(k : ℂ) * α) (-(k : ℂ)) p N hp hN
  obtain ⟨hqN, hq1, hq2⟩ :=
    shiftPair_coeffs (-(((k - 1 : ℤ) : ℂ) * α)) (-((k - 1 : ℤ) : ℂ)) α 1 q N hq hN
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · rw [heq, Polynomial.coeff_add, Polynomial.coeff_add, hpN, hqN, Polynomial.coeff_C_mul, htop]
    push_cast; ring
  · rw [heq, Polynomial.coeff_add, Polynomial.coeff_add, hp1, hq1, Polynomial.coeff_C_mul, htop]
    push_cast; ring
  · rw [heq, Polynomial.coeff_add, Polynomial.coeff_add, hp2, hq2, Polynomial.coeff_C_mul, htop]
    push_cast; ring

private lemma diffPoly_coeffs_sub_one_and_two (p q : Polynomial ℂ) (N : ℕ)
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (htop : p.coeff N = q.coeff N)
    (hN : 4 ≤ N) (α : ℂ) :
    (diffPoly p q α 1 1).coeff (N - 1) =
      -((N - 1 : ℕ) : ℂ) *
        ((N : ℂ) * ((N : ℂ) + 2 * α - 1) * q.coeff N -
          ((N + 1 : ℕ) : ℂ) * (p.coeff (N - 1) - q.coeff (N - 1))) ∧
    ((diffPoly p q α 1 2).coeff (N - 2) - 2 * (diffPoly p q α 1 1).coeff (N - 2)) =
      -((N : ℂ) * ((N : ℂ) - 1)) *
        ((8 * α ^ 2 + (5 * (N : ℂ) - 12) * α + ((N : ℂ) - 2) ^ 2) * q.coeff N -
          (2 * α + (N : ℂ) - 2) * (p.coeff (N - 1) - q.coeff (N - 1))) := by
  obtain ⟨hY1_deg, hY1_N, hY1_1, hY1_2⟩ := twoY_coeffs_of_eq_top p q N hp hq htop hN α 1
  obtain ⟨hY2_deg, hY2_N, hY2_1, hY2_2⟩ := twoY_coeffs_of_eq_top p q N hp hq htop hN α 2
  have hdiff_eq : ∀ i j : ℤ, diffPoly p q α i j =
      shiftPair ((j : ℂ) * α) (j : ℂ) (-(((i - j : ℤ) : ℂ) * α)) (-((i - j : ℤ) : ℂ))
        (twoY p q α j) -
        Polynomial.C ((i : ℂ) * α) * twoY p q α j +
        Polynomial.C (2 * (j : ℂ)) * twoY p q α i -
        2 * shiftPair (-(i : ℂ) * α + 2 * (j : ℂ)) 0 (-(i : ℂ) * α) (-(i : ℂ)) p := by
    intro i j; dsimp only [diffPoly, shiftPair]
    simp only [map_zero, add_zero, Polynomial.comp_X, sub_eq_add_neg, neg_mul, map_add, map_neg]
    ring
  obtain ⟨_, h11_1, h11_2⟩ :=
    shiftPair_coeffs (1 * α) 1 (-((1 - 1 : ℤ) * α)) (-(1 - 1 : ℤ)) (twoY p q α 1) N hY1_deg hN
  obtain ⟨_, h12_1, h12_2⟩ :=
    shiftPair_coeffs (2 * α) 2 (-((1 - 2 : ℤ) * α)) (-(1 - 2 : ℤ)) (twoY p q α 2) N hY2_deg hN
  obtain ⟨_, hp1_1, hp1_2⟩ := shiftPair_coeffs (-1 * α + 2 * 1) 0 (-1 * α) (-1) p N hp hN
  obtain ⟨_, hp2_1, hp2_2⟩ := shiftPair_coeffs (-1 * α + 2 * 2) 0 (-1 * α) (-1) p N hp hN
  refine ⟨?_, ?_⟩
  · rw [hdiff_eq 1 1]
    simp only [Int.cast_one, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_ofNat_mul, h11_1, hp1_1, hY1_N, hY1_1, htop,
      Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast; ring
  · rw [hdiff_eq 1 2, hdiff_eq 1 1]
    simp only [Int.cast_one, Int.cast_ofNat, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_ofNat_mul, h12_2, h11_2, hp2_2, hp1_2,
      hY2_N, hY2_1, hY2_2, hY1_N, hY1_1, hY1_2, htop]
    push_cast; ring

private lemma poly_eq_zero_of_eval_natCast (p : Polynomial ℂ)
    (h : ∀ n : ℕ, p.eval (n : ℂ) = 0) : p = 0 :=
  Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (ι := Fin (p.natDegree + 1))
    (Nat.cast_injective.comp Fin.val_injective) (fun k ↦ h k.1) (by simp)

private lemma coeff_one_comp_C_add_C_mul_X (P : Polynomial ℂ) (a b : ℂ) :
    (P.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).coeff 1 =
      b * (Polynomial.derivative P).eval a := by
  have hc1 : ∀ q : Polynomial ℂ, q.coeff 1 = (Polynomial.derivative q).eval 0 := fun q ↦ by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
  rw [hc1, Polynomial.derivative_comp]
  have hd : Polynomial.derivative (Polynomial.C a + Polynomial.C b * Polynomial.X) =
      Polynomial.C b := by simp
  rw [hd, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    mul_zero, add_zero]

private noncomputable def twoYZeroPoly (P Q : Polynomial ℂ) (α : ℂ) : Polynomial ℂ :=
  (-Polynomial.C α * Polynomial.X + 2) * Polynomial.C (P.eval 0) +
    Polynomial.C α * Polynomial.X * P.comp (-Polynomial.X) -
    Polynomial.C (α * Q.eval 1) +
    Polynomial.C α * Polynomial.X * Polynomial.C (Q.eval 0) -
    Polynomial.C α * (Polynomial.X - 1) * Q.comp (1 - Polynomial.X)

private noncomputable def polyInI (Y0 Y1 : Polynomial ℂ) (α : ℂ) (j : ℤ) : Polynomial ℂ :=
  let Gj := twoY Y0 Y1 α j
  Polynomial.C ((j : ℂ) * α * Gj.eval (j : ℂ)) -
    Polynomial.C (α * Gj.eval 0) * Polynomial.X +
    Polynomial.C α * (Polynomial.X - Polynomial.C (j : ℂ)) *
      Gj.comp (Polynomial.C (j : ℂ) - Polynomial.X) +
    Polynomial.C (2 * (j : ℂ)) * twoYZeroPoly Y0 Y1 α -
    2 * ((-Polynomial.C α * Polynomial.X + Polynomial.C (2 * (j : ℂ))) *
      Polynomial.C (Y0.eval 0) + Polynomial.C α * Polynomial.X * Y0.comp (-Polynomial.X))

private lemma polyInI_eval_int (Y0 Y1 : Polynomial ℂ) (α : ℂ) (i j : ℤ) :
    (polyInI Y0 Y1 α j).eval (i : ℂ) = (diffPoly Y0 Y1 α i j).eval 0 := by
  rw [eval_diffPoly_zero]
  have htwo : (twoYZeroPoly Y0 Y1 α).eval (i : ℂ) = (twoY Y0 Y1 α i).eval 0 := by
    rw [eval_twoY]
    dsimp only [twoYZeroPoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_ofNat,
      Polynomial.eval_one, zero_add, zero_sub, Int.cast_sub, Int.cast_one]
    have hneg : -((i : ℂ) - 1) = 1 - (i : ℂ) := by ring
    rw [hneg]; ring
  dsimp only [polyInI]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_ofNat,
    Int.cast_sub, htwo]
  have h1 : (j : ℂ) - (i : ℂ) = -((i : ℂ) - (j : ℂ)) := by ring
  rw [h1]; ring

private noncomputable def opJ (P Q : Polynomial ℂ) (α : ℂ) : Polynomial ℂ :=
  -Polynomial.C α * Polynomial.X * P.comp (-Polynomial.X) +
    Polynomial.C α * (Polynomial.X - 1) * Q.comp (1 - Polynomial.X) +
    (2 * Polynomial.X - Polynomial.C α * Polynomial.X + 2) * P +
    Polynomial.X * (Polynomial.X - Polynomial.C α * Polynomial.X + 2) * Polynomial.derivative P -
    (2 * Polynomial.X + Polynomial.C α) * Q.comp (Polynomial.X + 1) -
    Polynomial.X * (Polynomial.X + Polynomial.C α) *
      (Polynomial.derivative Q).comp (Polynomial.X + 1) +
    Polynomial.C α * Polynomial.X * Q +
    Polynomial.C α * Polynomial.X ^ 2 * Polynomial.derivative Q

private noncomputable def lowPoly (P Q : Polynomial ℂ) (α : ℂ) : Polynomial ℂ :=
  Polynomial.C α *
    ((Polynomial.C α * Polynomial.X - 2) * Polynomial.C (P.eval 0) +
      Polynomial.C (α * Q.eval 1) -
      Polynomial.C α * Polynomial.X * Polynomial.C (Q.eval 0) -
      (Polynomial.X - Polynomial.C α * Polynomial.X) * Polynomial.C (P.eval 0) +
      (Polynomial.X - Polynomial.C α * (Polynomial.X - 1)) * Polynomial.C (Q.eval 1) +
      Polynomial.X * (-Polynomial.C (P.eval 0) -
        (Polynomial.X - Polynomial.C α * Polynomial.X) *
          Polynomial.C ((Polynomial.derivative P).eval 0) +
        Polynomial.C (Q.eval 1) +
        (Polynomial.X - Polynomial.C α * (Polynomial.X - 1)) *
          Polynomial.C ((Polynomial.derivative Q).eval 1))) +
    2 * Polynomial.X * Polynomial.C (α * (Q.eval 0 - Q.eval 1 - (Polynomial.derivative Q).eval 1))

private lemma lowPoly_natDegree_le_two (P Q : Polynomial ℂ) (α : ℂ) :
    (lowPoly P Q α).natDegree ≤ 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  have hlin :
      lowPoly P Q α =
        Polynomial.C (α * (-2 * P.eval 0 + 2 * α * Q.eval 1)) +
          Polynomial.C (α * ((2 * α - 2) * P.eval 0 - α * Q.eval 0 + (2 - α) * Q.eval 1 +
            α * (Polynomial.derivative Q).eval 1) +
            2 * (α * (Q.eval 0 - Q.eval 1 - (Polynomial.derivative Q).eval 1))) * Polynomial.X +
          Polynomial.C (α * ((α - 1) * (Polynomial.derivative P).eval 0 +
            (1 - α) * (Polynomial.derivative Q).eval 1)) * Polynomial.X ^ 2 := by
    dsimp only [lowPoly]
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
    ring
  rw [hlin]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  ring

private lemma polyInI_coeff_one_eq_eval (P Q : Polynomial ℂ) (α : ℂ) (j : ℤ) :
    (polyInI P Q α j).coeff 1 = (Polynomial.C α * opJ P Q α + lowPoly P Q α).eval (j : ℂ) := by
  set Gj := twoY P Q α j
  have hGj_0 : (Gj.comp (Polynomial.C (j : ℂ) - Polynomial.X)).coeff 0 = Gj.eval (j : ℂ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp
  have hGj_1 : (Gj.comp (Polynomial.C (j : ℂ) - Polynomial.X)).coeff 1 =
      -(Polynomial.derivative Gj).eval (j : ℂ) := by
    have hc : Gj.comp (Polynomial.C (j : ℂ) - Polynomial.X) =
        Gj.comp (Polynomial.C (j : ℂ) + Polynomial.C (-1) * Polynomial.X) := by
      congr 1; simp [sub_eq_add_neg]
    rw [hc, coeff_one_comp_C_add_C_mul_X]; ring
  have hP0_0 : (P.comp (-Polynomial.X)).coeff 0 = P.eval 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp
  have hQ1_0 : (Q.comp (1 - Polynomial.X)).coeff 0 = Q.eval 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp
  have hQ1_1 : (Q.comp (1 - Polynomial.X)).coeff 1 = -(Polynomial.derivative Q).eval 1 := by
    have hc : Q.comp (1 - Polynomial.X) =
        Q.comp (Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X) := by
      congr 1; simp [sub_eq_add_neg]
    rw [hc, coeff_one_comp_C_add_C_mul_X]; ring
  have hmulP : (Polynomial.C α * Polynomial.X * P.comp (-Polynomial.X)).coeff 1 = α * P.eval 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, coeff_X_mul]; simp [hP0_0]
  have hCXC : ∀ a b : ℂ, (Polynomial.C a * Polynomial.X * Polynomial.C b).coeff 1 = a * b :=
    fun a b ↦ by rw [mul_assoc, Polynomial.coeff_C_mul, coeff_X_mul]; simp
  have hCC : ∀ a b : ℂ, (Polynomial.C a * Polynomial.C b).coeff 1 = 0 := fun a b ↦ by
    rw [← map_mul, Polynomial.coeff_C]; simp
  have hterm3 :
      (Polynomial.C α * (Polynomial.X - Polynomial.C (j : ℂ)) *
        Gj.comp (Polynomial.C (j : ℂ) - Polynomial.X)).coeff 1 =
      α * (Gj.eval (j : ℂ) + (j : ℂ) * (Polynomial.derivative Gj).eval (j : ℂ)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub, coeff_X_mul,
      Polynomial.coeff_C_mul]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hGj_0, hGj_1]; ring
  have hterm4 : (twoYZeroPoly P Q α).coeff 1 =
      α * (Q.eval 0 - Q.eval 1 - (Polynomial.derivative Q).eval 1) := by
    have hmulQ : (Polynomial.C α * (Polynomial.X - 1) * Q.comp (1 - Polynomial.X)).coeff 1 =
        α * (Q.eval 1 + (Polynomial.derivative Q).eval 1) := by
      rw [mul_assoc, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub, coeff_X_mul, one_mul]
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hQ1_0, hQ1_1]; ring
    have hlin4 :
        (-Polynomial.C α * Polynomial.X + 2) * Polynomial.C (P.eval 0) =
          Polynomial.C (-α) * Polynomial.X * Polynomial.C (P.eval 0) +
            Polynomial.C 2 * Polynomial.C (P.eval 0) := by
      simp only [map_neg, Polynomial.C_ofNat]; ring
    dsimp only [twoYZeroPoly]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add,
      hlin4, Polynomial.coeff_add, hCXC, hCC, hmulP, hmulQ, Polynomial.coeff_C, hCXC]
    simp only [one_ne_zero, ↓reduceIte]; ring
  have hterm5 :
      (2 * ((-Polynomial.C α * Polynomial.X + Polynomial.C (2 * (j : ℂ))) *
        Polynomial.C (P.eval 0) + Polynomial.C α * Polynomial.X * P.comp (-Polynomial.X))).coeff 1 =
      0 := by
    have hlin5 :
        (-Polynomial.C α * Polynomial.X + Polynomial.C (2 * (j : ℂ))) * Polynomial.C (P.eval 0) =
          Polynomial.C (-α) * Polynomial.X * Polynomial.C (P.eval 0) +
            Polynomial.C (2 * (j : ℂ)) * Polynomial.C (P.eval 0) := by
      simp only [map_neg]; ring
    rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_add, hlin5, Polynomial.coeff_add,
      hCXC, hCC, hmulP]
    ring
  have hcoeff1 : (polyInI P Q α j).coeff 1 =
      α * (-Gj.eval 0 + Gj.eval (j : ℂ) + (j : ℂ) * (Polynomial.derivative Gj).eval (j : ℂ)) +
        2 * (j : ℂ) * (α * (Q.eval 0 - Q.eval 1 - (Polynomial.derivative Q).eval 1)) := by
    dsimp only [polyInI]
    change (Polynomial.C ((j : ℂ) * α * Gj.eval (j : ℂ)) -
      Polynomial.C (α * Gj.eval 0) * Polynomial.X +
      Polynomial.C α * (Polynomial.X - Polynomial.C (j : ℂ)) *
        Gj.comp (Polynomial.C (j : ℂ) - Polynomial.X) +
      Polynomial.C (2 * (j : ℂ)) * twoYZeroPoly P Q α - _).coeff 1 = _
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, one_ne_zero, ↓reduceIte, hterm3, hterm4, hterm5]
    ring
  rw [hcoeff1]
  have hGj0 := eval_twoY P Q α j 0
  have hGjj := eval_twoY P Q α j (j : ℂ)
  have hGjd := deriv_eval_twoY P Q α j (j : ℂ)
  simp only [zero_sub, zero_add, sub_self, Int.cast_sub, Int.cast_one] at hGj0 hGjj hGjd
  have hneg : -((j : ℂ) - 1) = 1 - (j : ℂ) := by ring
  have h1 : (j : ℂ) - ((j : ℂ) - 1) = 1 := by ring
  rw [hneg] at hGj0; rw [h1] at hGjj hGjd
  change (Gj.eval 0 = _) at hGj0; change (Gj.eval (j : ℂ) = _) at hGjj
  change ((Polynomial.derivative Gj).eval (j : ℂ) = _) at hGjd
  rw [hGj0, hGjj, hGjd]
  dsimp only [opJ, lowPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_one]
  ring

private lemma coeff_comp_neg_X (H : Polynomial ℂ) (m : ℕ) :
    (H.comp (-Polynomial.X)).coeff m = (-1 : ℂ) ^ m * H.coeff m := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hf, hg, Polynomial.coeff_add]; ring
  | monomial n c =>
    have hneg1 : (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1) * Polynomial.X := by simp
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, hneg1, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma coeff_linear_mul (a b : ℂ) (R : Polynomial ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) * R).coeff N =
      a * R.coeff (N - 1) + b * R.coeff N := by
  rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    coeff_X_mul, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma coeff_quad_mul (a b : ℂ) (R : Polynomial ℂ) (N : ℕ) (hN : 2 ≤ N) :
    (Polynomial.X * (Polynomial.C a * Polynomial.X + Polynomial.C b) * R).coeff N =
      a * R.coeff (N - 2) + b * R.coeff (N - 1) := by
  have h : Polynomial.X * (Polynomial.C a * Polynomial.X + Polynomial.C b) * R =
      Polynomial.C a * (Polynomial.X ^ 2 * R) + Polynomial.C b * (Polynomial.X * R) := by ring
  rw [h, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
    coeff_X_mul, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma opJ_coeff_top (P Q : Polynomial ℂ) (N : ℕ)
    (hQ : Q.natDegree ≤ N) (htop : P.coeff N = Q.coeff N)
    (hN : 4 ≤ N) (α : ℂ) :
    (opJ P Q α).coeff N =
      ((N + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (N - 1) * α + 2 - (N : ℂ) - α) * Q.coeff N +
        ((-1 : ℂ) ^ N * α + ((N + 1 : ℕ) : ℂ) - (N : ℂ) * α) *
          (P.coeff (N - 1) - Q.coeff (N - 1)) := by
  have h1sub : Q.comp (1 - Polynomial.X) =
      (Q.comp (Polynomial.X + Polynomial.C 1)).comp (-Polynomial.X) := by
    rw [Polynomial.comp_assoc]; congr 1; simp [sub_eq_add_neg]; ring
  have hQ_1sub : ∀ m, (Q.comp (1 - Polynomial.X)).coeff m =
      (-1 : ℂ) ^ m * (Q.comp (Polynomial.X + Polynomial.C 1)).coeff m := fun m ↦ by
    rw [h1sub, coeff_comp_neg_X]
  have hdQ_deg : (Polynomial.derivative Q).natDegree ≤ N - 1 :=
    (Polynomial.natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hQ 1)
  have hpow : (-1 : ℂ) ^ N = -((-1 : ℂ) ^ (N - 1)) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    ring
  have hdQ_sub1 : ((Polynomial.derivative Q).comp (Polynomial.X + Polynomial.C 1)).coeff (N - 2) =
      ((N - 1 : ℕ) : ℂ) * Q.coeff (N - 1) + (N : ℂ) * ((N - 1 : ℕ) : ℂ) * Q.coeff N := by
    rw [show N - 2 = (N - 1) - 1 by omega,
      coeff_comp_sub_one (Polynomial.derivative Q) (N - 1) hdQ_deg (by omega) 1,
      show N - 1 - 1 = N - 2 by omega, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      show N - 2 + 1 = N - 1 by omega, show N - 1 + 1 = N by omega,
      Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast; ring
  have hdQ_top : ((Polynomial.derivative Q).comp (Polynomial.X + Polynomial.C 1)).coeff (N - 1) =
      (N : ℂ) * Q.coeff N := by
    rw [coeff_comp_top (Polynomial.derivative Q) (N - 1) hdQ_deg 1,
      Polynomial.coeff_derivative, show N - 1 + 1 = N by omega,
      Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast; ring
  have hrew :
      opJ P Q α =
        Polynomial.C (-α) * (Polynomial.X * P.comp (-Polynomial.X)) +
          (Polynomial.C α * Polynomial.X + Polynomial.C (-α)) * Q.comp (1 - Polynomial.X) +
          (Polynomial.C (2 - α) * Polynomial.X + Polynomial.C 2) * P +
          Polynomial.X * (Polynomial.C (1 - α) * Polynomial.X + Polynomial.C 2) *
            Polynomial.derivative P -
          (Polynomial.C 2 * Polynomial.X + Polynomial.C α) *
            Q.comp (Polynomial.X + Polynomial.C 1) -
          Polynomial.X * (Polynomial.C 1 * Polynomial.X + Polynomial.C α) *
            (Polynomial.derivative Q).comp (Polynomial.X + Polynomial.C 1) +
          Polynomial.C α * (Polynomial.X * Q) +
          Polynomial.C α * (Polynomial.X ^ 2 * Polynomial.derivative Q) := by
    dsimp only [opJ]
    simp only [map_neg, map_sub, map_one, Polynomial.C_ofNat]
    ring
  rw [hrew]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_X_mul,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : N ≠ 0), coeff_comp_neg_X,
    coeff_linear_mul _ _ _ N (by omega), coeff_quad_mul _ _ _ N (by omega),
    Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ N) h,
    hQ_1sub (N - 1), hQ_1sub N, coeff_comp_sub_one Q N hQ (by omega) 1,
    coeff_comp_top Q N hQ 1, hdQ_sub1, hdQ_top, Polynomial.coeff_derivative,
    show N - 2 + 1 = N - 1 by omega, show N - 1 + 1 = N by omega,
    hpow, htop, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)]
  push_cast; ring

private lemma quad_common_root_elim {α aN A1 B1 C1 A2 B2 C2 u1 v1 u0 v0 : ℂ}
    (hα : α ≠ 0) (haN : aN ≠ 0)
    (hQ1 : (A1 * α ^ 2 + B1 * α + C1) * aN = 0)
    (hQ2 : (A2 * α ^ 2 + B2 * α + C2) * aN = 0)
    (hA : u1 * A1 + v1 * A2 = 0)
    (hC : u0 * C1 + v0 * C2 = 0)
    (hres : (u0 * A1 + v0 * A2) * (u1 * C1 + v1 * C2) -
      (u1 * B1 + v1 * B2) * (u0 * B1 + v0 * B2) ≠ 0) : False := by
  set L1_a := u1 * B1 + v1 * B2
  set L1_b := u1 * C1 + v1 * C2
  set L0_a := u0 * A1 + v0 * A2
  set L0_b := u0 * B1 + v0 * B2
  have hL1 : (L1_a * α + L1_b) * aN = 0 := by
    have h0 : (u1 * A1 + v1 * A2) * α ^ 2 * aN = 0 := by rw [hA]; ring
    dsimp only [L1_a, L1_b]
    linear_combination u1 * hQ1 + v1 * hQ2 - h0
  have hL0 : (L0_a * α + L0_b) * aN = 0 := by
    have h0 : (u0 * C1 + v0 * C2) * aN = 0 := by rw [hC]; ring
    have hmul : α * ((L0_a * α + L0_b) * aN) = 0 := by
      dsimp only [L0_a, L0_b]
      linear_combination u0 * hQ1 + v0 * hQ2 - h0
    exact (mul_eq_zero.mp hmul).resolve_left hα
  have hbez : (L0_a * L1_b - L1_a * L0_b) * aN = 0 := by
    linear_combination L0_a * hL1 - L1_a * hL0
  exact haN ((mul_eq_zero.mp hbez).resolve_left hres)

private lemma natDegree_ge_four_false
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    [LieModule ℂ WMinus M] (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : VirAction φ lam α) (hN4 : 4 ≤ (wMinusY φ lam 0 1).natDegree) :
    False := by
  set Y0 := wMinusY φ lam 0 1
  set Y1 := wMinusY φ lam 1 1
  set N := Y0.natDegree
  have hY0_ne : Y0 ≠ 0 := by
    intro h0; have hN0 : N = 0 := by dsimp [N]; rw [h0, Polynomial.natDegree_zero]
    omega
  set aN := Y0.coeff N
  have haN_ne : aN ≠ 0 := by
    have hlc : Y0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hY0_ne
    rw [Polynomial.leadingCoeff] at hlc; exact hlc
  have hc1 := claim_4_1 M φ lam α hlam hVir 1
  have hY1_deg : Y1.natDegree = N := hc1.1
  have hY1_cN : Y1.coeff N = aN := by
    have h0 : Y0.leadingCoeff = aN := rfl
    have h1 : Y1.leadingCoeff = Y1.coeff N := by rw [Polynomial.leadingCoeff, hY1_deg]
    rw [← h1, hc1.2, h0]
  set aNm1 := Y0.coeff (N - 1)
  set bNm1 := Y1.coeff (N - 1)
  have hd_zero : ∀ i j : ℤ, diffPoly Y0 Y1 α i j = 0 := diffPoly_wMinusY φ lam α hlam hVir
  obtain ⟨hc_sub1, hc_sub2⟩ :=
    diffPoly_coeffs_sub_one_and_two Y0 Y1 N (le_refl N) (by omega) hY1_cN.symm hN4 α
  have hc_Nm1 :
      ((N + 1 : ℕ) : ℂ) * (aNm1 - bNm1) = (N : ℂ) * ((N : ℂ) + 2 * α - 1) * aN := by
    have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N - 1)) (hd_zero 1 1)
    rw [Polynomial.coeff_zero, hc_sub1] at h0
    have hNm1_ne : ((N - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod : ((N - 1 : ℕ) : ℂ) *
        (((N + 1 : ℕ) : ℂ) * (aNm1 - bNm1) - (N : ℂ) * ((N : ℂ) + 2 * α - 1) * aN) = 0 := by
      change -((N - 1 : ℕ) : ℂ) * ((N : ℂ) * ((N : ℂ) + 2 * α - 1) * Y1.coeff N -
        ((N + 1 : ℕ) : ℂ) * (aNm1 - bNm1)) = 0 at h0
      rw [hY1_cN] at h0; linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hNm1_ne)
  have hQ1 :
      ((4 * (N : ℂ) + 8) * α ^ 2 + ((N : ℂ) ^ 2 - (N : ℂ) - 12) * α +
        (-2 * ((N : ℂ) - 2))) * aN = 0 := by
    have h11 := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N - 2)) (hd_zero 1 1)
    have h12 := congrArg (fun p : Polynomial ℂ ↦ p.coeff (N - 2)) (hd_zero 1 2)
    have hcomb : (diffPoly Y0 Y1 α 1 2).coeff (N - 2) -
        2 * (diffPoly Y0 Y1 α 1 1).coeff (N - 2) = 0 := by rw [h11, h12]; simp
    rw [hc_sub2, hY1_cN] at hcomb
    have hmul_Np1 :
        -((N : ℂ) * ((N : ℂ) - 1)) *
          (((4 * (N : ℂ) + 8) * α ^ 2 + ((N : ℂ) ^ 2 - (N : ℂ) - 12) * α +
            (-2 * ((N : ℂ) - 2))) * aN) = 0 := by
      push_cast at hc_Nm1 hcomb ⊢
      linear_combination ((N : ℂ) + 1) * hcomb -
        ((N : ℂ) * ((N : ℂ) - 1) * (2 * α + (N : ℂ) - 2)) * hc_Nm1
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNm1_ne : (N : ℂ) - 1 ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ N)]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp hmul_Np1).resolve_left (neg_ne_zero.mpr (mul_ne_zero hN_ne hNm1_ne))
  by_cases hα : α = 0
  · subst hα
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at hQ1
    have hNm2_ne : (N : ℂ) - 2 ≠ 0 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_sub (by omega : 2 ≤ N)]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact haN_ne ((mul_eq_zero.mp hQ1).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hNm2_ne))
  · have hpolyI_zero : ∀ j : ℤ, polyInI Y0 Y1 α j = 0 := fun j ↦
      poly_eq_zero_of_eval_natCast _ fun n ↦ by
        rw [← Int.cast_natCast, polyInI_eval_int, hd_zero (n : ℤ) j, Polynomial.eval_zero]
    have hpolyJ_zero : Polynomial.C α * opJ Y0 Y1 α + lowPoly Y0 Y1 α = 0 :=
      poly_eq_zero_of_eval_natCast _ fun n ↦ by
        rw [← Int.cast_natCast, ← polyInI_coeff_one_eq_eval, hpolyI_zero (n : ℤ),
          Polynomial.coeff_zero]
    have hcoeffN : (Polynomial.C α * opJ Y0 Y1 α + lowPoly Y0 Y1 α).coeff N = 0 := by
      rw [hpolyJ_zero, Polynomial.coeff_zero]
    have hlowN : (lowPoly Y0 Y1 α).coeff N = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((lowPoly_natDegree_le_two Y0 Y1 α).trans_lt (by omega))
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hlowN, add_zero] at hcoeffN
    have hopJ_N : (opJ Y0 Y1 α).coeff N = 0 := (mul_eq_zero.mp hcoeffN).resolve_left hα
    rw [opJ_coeff_top Y0 Y1 N (by omega) hY1_cN.symm hN4 α, hY1_cN] at hopJ_N
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNp1_ne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hN_even : Even N := ⟨k, hk⟩
      have hNm1_odd : Odd (N - 1) := ⟨k - 1, by omega⟩
      rw [hN_even.neg_one_pow, hNm1_odd.neg_one_pow] at hopJ_N
      have hQ2_even :
          (2 * (N : ℂ) * ((N : ℂ) - 1) * α ^ 2 +
            ((N : ℂ) * ((N : ℂ) - 1) ^ 2 + 2 * ((N : ℂ) + 1)) * α +
            (-2 * ((N : ℂ) + 1))) * aN = 0 := by
        push_cast at hc_Nm1 hopJ_N ⊢
        linear_combination -((N : ℂ) + 1) * hopJ_N +
          ((N : ℂ) + 1 - ((N : ℂ) - 1) * α) * hc_Nm1
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN4
      refine quad_common_root_elim hα haN_ne hQ1 hQ2_even
        (u1 := -(N : ℂ) * ((N : ℂ) - 1)) (v1 := 2 * (N : ℂ) + 4)
        (u0 := (N : ℂ) + 1) (v0 := -((N : ℂ) - 2)) (by ring) (by ring) ?_
      have hid :
          (((N : ℂ) + 1) * (4 * (N : ℂ) + 8) +
              (-((N : ℂ) - 2)) * (2 * (N : ℂ) * ((N : ℂ) - 1))) *
            ((-(N : ℂ) * ((N : ℂ) - 1)) * (-2 * ((N : ℂ) - 2)) +
              (2 * (N : ℂ) + 4) * (-2 * ((N : ℂ) + 1))) -
          ((-(N : ℂ) * ((N : ℂ) - 1)) * ((N : ℂ) ^ 2 - (N : ℂ) - 12) +
              (2 * (N : ℂ) + 4) * ((N : ℂ) * ((N : ℂ) - 1) ^ 2 + 2 * ((N : ℂ) + 1))) *
            (((N : ℂ) + 1) * ((N : ℂ) ^ 2 - (N : ℂ) - 12) +
              (-((N : ℂ) - 2)) * ((N : ℂ) * ((N : ℂ) - 1) ^ 2 + 2 * ((N : ℂ) + 1))) =
          (N : ℂ) * ((N : ℂ) + 1) ^ 2 *
            (((m ^ 5 + 15 * m ^ 4 + 91 * m ^ 3 + 297 * m ^ 2 + 556 * m + 456 : ℕ) : ℂ)) := by
        rw [hm]; push_cast; ring
      rw [hid]
      exact mul_ne_zero (mul_ne_zero hN_ne (pow_ne_zero 2 hNp1_ne))
        (Nat.cast_ne_zero.mpr (by omega))
    · have hN_odd : Odd N := ⟨k, hk⟩
      have hNm1_even : Even (N - 1) := ⟨k, by omega⟩
      have hN5 : 5 ≤ N := by omega
      rw [hN_odd.neg_one_pow, hNm1_even.neg_one_pow] at hopJ_N
      have hQ2_odd :
          (2 * (N : ℂ) * α ^ 2 + (N : ℂ) * ((N : ℂ) - 3) * α + (-2 : ℂ)) * aN = 0 := by
        have hmul :
            -((N : ℂ) + 1) *
              ((2 * (N : ℂ) * α ^ 2 + (N : ℂ) * ((N : ℂ) - 3) * α + (-2 : ℂ)) * aN) = 0 := by
          push_cast at hc_Nm1 hopJ_N ⊢
          linear_combination ((N : ℂ) + 1) * hopJ_N - ((N : ℂ) + 1) * (1 - α) * hc_Nm1
        exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hNp1_ne)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN5
      refine quad_common_root_elim hα haN_ne hQ1 hQ2_odd
        (u1 := (N : ℂ)) (v1 := -(2 * (N : ℂ) + 4))
        (u0 := 1) (v0 := -((N : ℂ) - 2)) (by ring) (by ring) ?_
      have hid :
          ((1 : ℂ) * (4 * (N : ℂ) + 8) + (-((N : ℂ) - 2)) * (2 * (N : ℂ))) *
            ((N : ℂ) * (-2 * ((N : ℂ) - 2)) + (-(2 * (N : ℂ) + 4)) * (-2 : ℂ)) -
          ((N : ℂ) * ((N : ℂ) ^ 2 - (N : ℂ) - 12) +
              (-(2 * (N : ℂ) + 4)) * ((N : ℂ) * ((N : ℂ) - 3))) *
            ((1 : ℂ) * ((N : ℂ) ^ 2 - (N : ℂ) - 12) +
              (-((N : ℂ) - 2)) * ((N : ℂ) * ((N : ℂ) - 3))) =
          -(((N : ℂ) + 1) *
            (((m ^ 5 + 17 * m ^ 4 + 107 * m ^ 3 + 325 * m ^ 2 + 536 * m + 366 : ℕ) : ℂ))) := by
        rw [hm]; push_cast; ring
      rw [hid]
      exact neg_ne_zero.mpr (mul_ne_zero hNp1_ne (Nat.cast_ne_zero.mpr (by omega)))

/-- The case $N = \deg Y_{0,1}(t) \ge 3$ is impossible, i.e., $\deg Y_{0,1}(t) \le 2$. -/
theorem claim_4_2
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    [LieModule ℂ WMinus M] (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k) :
    (wMinusY φ lam 0 1).natDegree ≤ 2 := by
  by_contra! hN3
  by_cases h3 : (wMinusY φ lam 0 1).natDegree = 3
  · exact natDegree_three_false φ lam α hlam hVir h3
  · exact natDegree_ge_four_false φ lam α hlam hVir (by omega)

end Papers.arxiv_2403_04213
