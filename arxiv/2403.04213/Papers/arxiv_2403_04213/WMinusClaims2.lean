module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v1), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04213.WMinusModule
public import Papers.arxiv_2403_04213.WMinusClaims1
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Rank-One $\mathcal{W}(-1)$-Modules: Claims 4.3, 4.4, and 4.5

Formalization of Claims 4.3, 4.4, and 4.5 from Section 4 of Chunguang Xia, Tianyu Ma, Xiao Dong,
and Mingjing Zhang, *Representations of non-finitely graded Lie algebras related to Virasoro
algebra* (`arXiv:2403.04213v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».claim_4_3`: impossibility of $N = \deg Y_{0,1}(t) = 2$
  (`\label{cliam-4.3}`).
- `Papers.«arxiv-2403.04213».claim_4_4`: linear form
  $Y_{i,m}(t) = \beta_m(t - i\alpha) + \gamma_m$ with $\beta_0 = 1$, $\gamma_0 = 0$ when $N \le 1$
  (`\label{cliam-4.4}`).
- `Papers.«arxiv-2403.04213».claim_4_5`: closed-form formulas $\beta_m = \beta_1^m$ and
  $\gamma_m = -m\alpha\beta_1^{m+1}$ (`\label{cliam-4.5}`).

## Source correspondence

- `main.tex`: Section 4 (`L801–L868`), `\label{cliam-4.3}`,
  `\label{cliam-4.4}`, `\label{cliam-4.5}`, `\eqref{start-equations-m}`.
-/

public section

namespace Papers.arxiv_2403_04213

/-! ### Normalized action polynomials and $m$-level bracket identities -/

private lemma binWMinus_one_right (m : ℕ) : binWMinus m 1 = m := by
  cases m with
  | zero => simp
  | succ m => simp [binWMinus_succ_left]

private lemma action_gen_zero
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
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

private lemma action_X_eq_C_mul_wMinusY
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (j : ℤ) (m : ℕ) :
    φ ⁅WAlg.gen .minus j m, φ.symm Polynomial.X⁆ =
      Polynomial.C (lam ^ j) *
        ((Polynomial.X - Polynomial.C (j : ℂ)) * wMinusY φ lam j m -
          Polynomial.C (m : ℂ) * wMinusY φ lam j (m + 1)) := by
  have h1 := lemma_wMinus_action_on_tk_of_vir M φ lam α hVir j m 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, binWMinus_zero_right,
    Nat.choose_zero_right, mul_one, tsub_zero, one_smul, add_zero, pow_one, Nat.factorial_one,
    binWMinus_one_right, Nat.choose_self, tsub_self] at h1
  rw [h1, action_one_eq_C_mul_wMinusY φ lam hlam j m,
    action_one_eq_C_mul_wMinusY φ lam hlam j (m + 1), Polynomial.smul_eq_C_mul]
  simp only [map_mul, map_neg, map_one]
  ring

private lemma action_bracket_eq
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (x y : WMinus) (f : Polynomial ℂ) :
    φ ⁅⁅x, y⁆, φ.symm f⁆ =
      φ ⁅x, φ.symm (φ ⁅y, φ.symm f⁆)⁆ - φ ⁅y, φ.symm (φ ⁅x, φ.symm f⁆)⁆ := by
  rw [φ.symm_apply_apply, φ.symm_apply_apply]
  have hsub : ⁅⁅x, y⁆, φ.symm f⁆ = ⁅x, ⁅y, φ.symm f⁆⁆ - ⁅y, ⁅x, φ.symm f⁆⁆ :=
    eq_sub_of_add_eq (leibniz_lie x y (φ.symm f)).symm
  rw [hsub, map_sub]

private lemma Lj_m_Limj_0
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i j : ℤ) (m : ℕ) :
    (Polynomial.X - Polynomial.C (j : ℂ) - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
        wMinusY φ lam j m -
      (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
        (wMinusY φ lam j m).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) -
      Polynomial.C (m : ℂ) * wMinusY φ lam j (m + 1) =
    Polynomial.C ((i - 2 * j : ℤ) : ℂ) * wMinusY φ lam i m -
      Polynomial.C (m : ℂ) * wMinusY φ lam i (m + 1) := by
  have hbr := action_bracket_eq φ (WAlg.gen .minus j m) (WAlg.gen .minus (i - j) 0) 1
  have hgen : ⁅WAlg.gen .minus j m, WAlg.gen .minus (i - j) 0⁆ =
      ((i - 2 * j : ℤ) : ℂ) • WAlg.gen .minus i m - (m : ℂ) • WAlg.gen .minus i (m + 1) := by
    rw [WAlg.bracket_wMinus_gen]
    have h1 : (i - j) - j = i - 2 * j := by ring
    have h2 : j + (i - j) = i := by ring
    rw [h1, h2, add_zero]
    simp
  have hrhs : lam ^ (-i) • φ ⁅⁅WAlg.gen .minus j m, WAlg.gen .minus (i - j) 0⁆, φ.symm 1⁆ =
      Polynomial.C ((i - 2 * j : ℤ) : ℂ) * wMinusY φ lam i m -
        Polynomial.C (m : ℂ) * wMinusY φ lam i (m + 1) := by
    rw [hgen, sub_lie, smul_lie, smul_lie, map_sub, map_smul, map_smul, smul_sub,
      smul_comm (lam ^ (-i)), smul_comm (lam ^ (-i)), ← wMinusY_apply, ← wMinusY_apply,
      ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul]
  have hv := hVir (i - j) 0
  simp only [pow_zero, mul_one] at hv
  have hp : Polynomial.C (lam ^ (-i)) *
      (Polynomial.C (lam ^ (i - j)) * Polynomial.C (lam ^ j)) = 1 := by
    rw [← map_mul, ← map_mul, ← zpow_add₀ hlam, ← zpow_add₀ hlam]
    have hexp : -i + (i - j + j) = 0 := by ring
    rw [hexp, zpow_zero, map_one]
  have hterm1 :
      lam ^ (-i) •
          φ ⁅WAlg.gen .minus j m, φ.symm (φ ⁅WAlg.gen .minus (i - j) 0, φ.symm 1⁆)⁆ =
        (Polynomial.X - Polynomial.C (j : ℂ) - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
          wMinusY φ lam j m - Polynomial.C (m : ℂ) * wMinusY φ lam j (m + 1) := by
    rw [hv]
    have hlin : Polynomial.C (lam ^ (i - j)) *
        (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) =
        (lam ^ (i - j)) • Polynomial.X -
          (lam ^ (i - j) * (((i - j : ℤ) : ℂ) * α)) • (1 : Polynomial ℂ) := by
      simp only [Polynomial.smul_eq_C_mul, map_mul]
      ring
    rw [hlin, map_sub, map_smul, map_smul, lie_sub, lie_smul, lie_smul, map_sub, map_smul,
      map_smul, action_X_eq_C_mul_wMinusY φ lam α hlam hVir j m,
      action_one_eq_C_mul_wMinusY φ lam hlam j m]
    have hsmul : ∀ (c : ℂ) (q : Polynomial ℂ), c • q = Polynomial.C c * q :=
      fun c _ ↦ Polynomial.smul_eq_C_mul c
    rw [hsmul (lam ^ (-i)), hsmul (lam ^ (i - j)),
      hsmul (lam ^ (i - j) * (((i - j : ℤ) : ℂ) * α)), map_mul]
    calc
      Polynomial.C (lam ^ (-i)) *
          (Polynomial.C (lam ^ (i - j)) *
            (Polynomial.C (lam ^ j) *
              ((Polynomial.X - Polynomial.C (j : ℂ)) * wMinusY φ lam j m -
                Polynomial.C (m : ℂ) * wMinusY φ lam j (m + 1))) -
          Polynomial.C (lam ^ (i - j)) * Polynomial.C (((i - j : ℤ) : ℂ) * α) *
            (Polynomial.C (lam ^ j) * wMinusY φ lam j m))
        = (Polynomial.C (lam ^ (-i)) * (Polynomial.C (lam ^ (i - j)) * Polynomial.C (lam ^ j))) *
            ((Polynomial.X - Polynomial.C (j : ℂ) - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
              wMinusY φ lam j m - Polynomial.C (m : ℂ) * wMinusY φ lam j (m + 1)) := by ring
      _ = _ := by rw [hp, one_mul]
  have hterm2 :
      lam ^ (-i) •
          φ ⁅WAlg.gen .minus (i - j) 0, φ.symm (φ ⁅WAlg.gen .minus j m, φ.symm 1⁆)⁆ =
        (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
          (wMinusY φ lam j m).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) := by
    rw [action_one_eq_C_mul_wMinusY φ lam hlam j m, action_gen_zero φ lam α hVir (i - j),
      Polynomial.mul_comp, Polynomial.C_comp]
    have hsmul : ∀ (c : ℂ) (q : Polynomial ℂ), c • q = Polynomial.C c * q :=
      fun c _ ↦ Polynomial.smul_eq_C_mul c
    rw [hsmul (lam ^ (-i))]
    calc
      Polynomial.C (lam ^ (-i)) *
          (Polynomial.C (lam ^ (i - j)) *
            (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
            (Polynomial.C (lam ^ j) *
              (wMinusY φ lam j m).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ))))
        = (Polynomial.C (lam ^ (-i)) * (Polynomial.C (lam ^ (i - j)) * Polynomial.C (lam ^ j))) *
            ((Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
              (wMinusY φ lam j m).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ))) := by ring
      _ = _ := by rw [hp, one_mul]
  have hlhs := congrArg (fun p : Polynomial ℂ ↦ lam ^ (-i) • p) hbr
  rw [smul_sub, hterm1, hterm2, hrhs] at hlhs
  rw [sub_right_comm]
  exact hlhs.symm

private lemma Lmj_0_Lj_m
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (j : ℤ) (m : ℕ) :
    (Polynomial.X + Polynomial.C ((j : ℂ) * α)) *
        (wMinusY φ lam j m).comp (Polynomial.X + Polynomial.C (j : ℂ)) -
      (Polynomial.X - Polynomial.C (j : ℂ) + Polynomial.C ((j : ℂ) * α)) * wMinusY φ lam j m +
      Polynomial.C (m : ℂ) * wMinusY φ lam j (m + 1) =
    Polynomial.C (2 * (j : ℂ)) * wMinusY φ lam 0 m +
      Polynomial.C (m : ℂ) * wMinusY φ lam 0 (m + 1) := by
  have h := Lj_m_Limj_0 φ lam α hlam hVir 0 j m
  have h1 : Polynomial.C (((0 - j : ℤ) : ℂ) * α) = -Polynomial.C ((j : ℂ) * α) := by
    rw [← map_neg]; congr 1; push_cast; ring
  have h2 : Polynomial.C ((0 - j : ℤ) : ℂ) = -Polynomial.C (j : ℂ) := by
    rw [← map_neg]; congr 1; push_cast; ring
  have h3 : Polynomial.C ((0 - 2 * j : ℤ) : ℂ) = -Polynomial.C (2 * (j : ℂ)) := by
    rw [← map_neg]; congr 1; push_cast; ring
  rw [h1, h2, h3] at h
  simp only [sub_neg_eq_add] at h
  linear_combination -h

private lemma L0_m_Li_0
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i : ℤ) (m : ℕ) :
    (Polynomial.X - Polynomial.C ((i : ℂ) * α)) * wMinusY φ lam 0 m -
      (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (wMinusY φ lam 0 m).comp (Polynomial.X - Polynomial.C (i : ℂ)) -
      Polynomial.C (m : ℂ) * wMinusY φ lam 0 (m + 1) =
    Polynomial.C (i : ℂ) * wMinusY φ lam i m -
      Polynomial.C (m : ℂ) * wMinusY φ lam i (m + 1) := by
  have h := Lj_m_Limj_0 φ lam α hlam hVir i 0 m
  simpa using h

private lemma add_eqa_m
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i j : ℤ) (m : ℕ) :
    (Polynomial.X + Polynomial.C ((j : ℂ) * α)) *
        (wMinusY φ lam j m).comp (Polynomial.X + Polynomial.C (j : ℂ)) -
      Polynomial.C ((i : ℂ) * α) * wMinusY φ lam j m -
      (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
        (wMinusY φ lam j m).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) +
      Polynomial.C (2 * (j : ℂ)) * wMinusY φ lam i m =
    (Polynomial.X - Polynomial.C ((i : ℂ) * α) + Polynomial.C (2 * (j : ℂ))) * wMinusY φ lam 0 m -
      (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (wMinusY φ lam 0 m).comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  have h1 := Lj_m_Limj_0 φ lam α hlam hVir i j m
  have h2 := Lmj_0_Lj_m φ lam α hlam hVir j m
  have h3 := L0_m_Li_0 φ lam α hlam hVir i m
  have hc1 : (Polynomial.C ((j : ℂ) * α) + Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
      wMinusY φ lam j m = Polynomial.C ((i : ℂ) * α) * wMinusY φ lam j m := by
    congr 1; rw [← map_add]; congr 1; push_cast; ring
  have hc2 : (Polynomial.C ((i - 2 * j : ℤ) : ℂ) - Polynomial.C (i : ℂ)) *
      wMinusY φ lam i m =
      -Polynomial.C (2 * (j : ℂ)) * wMinusY φ lam i m := by
    congr 1; rw [← map_sub, ← map_neg]; congr 1; push_cast; ring
  linear_combination h1 + h2 - h3 + hc1 + hc2

private lemma add_eqa_m_j_eq_i
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i : ℤ) (m : ℕ) :
    (Polynomial.X + Polynomial.C ((i : ℂ) * α)) *
        (wMinusY φ lam i m).comp (Polynomial.X + Polynomial.C (i : ℂ)) -
      (Polynomial.X + Polynomial.C ((i : ℂ) * α) - Polynomial.C (2 * (i : ℂ))) *
        wMinusY φ lam i m =
    (Polynomial.X - Polynomial.C ((i : ℂ) * α) + Polynomial.C (2 * (i : ℂ))) * wMinusY φ lam 0 m -
      (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (wMinusY φ lam 0 m).comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  have h := add_eqa_m φ lam α hlam hVir i i m
  simp only [sub_self, Int.cast_zero, zero_mul, map_zero, sub_zero, Polynomial.comp_X] at h
  linear_combination h

/-! ### Polynomial truncation and Taylor-shift coefficient helpers -/

private lemma eq_linear_of_natDegree_le_one {p : Polynomial ℂ} (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2)]

private lemma eq_quadratic_of_natDegree_le_two {p : Polynomial ℂ} (hp : p.natDegree ≤ 2) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 3)]

private lemma coeff_quad_eq_zero (a b c : ℂ) {n : ℕ} (hn : 2 < n) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X +
      Polynomial.C c * Polynomial.X ^ 2).coeff n = 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> first | omega | ring

private lemma hasseDeriv_natDegree_le (p : Polynomial ℂ) (m D : ℕ) (hp : p.natDegree ≤ D) :
    (Polynomial.hasseDeriv m p).natDegree ≤ D - m := by
  rw [Polynomial.hasseDeriv_apply, Polynomial.sum_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
  exact (Polynomial.natDegree_monomial_le _).trans
    (Nat.sub_le_sub_right ((Polynomial.le_natDegree_of_mem_supp _ hi).trans hp) m)

private lemma hasseDeriv_eval_three (p : Polynomial ℂ) (d : ℕ)
    (hp : p.natDegree ≤ d + 3) (r : ℂ) :
    (Polynomial.hasseDeriv d p).eval r =
      p.coeff d + ((d + 1 : ℕ) : ℂ) * p.coeff (d + 1) * r +
        ((d + 2).choose 2 : ℂ) * p.coeff (d + 2) * r ^ 2 +
        ((d + 3).choose 3 : ℂ) * p.coeff (d + 3) * r ^ 3 := by
  have hd : (Polynomial.hasseDeriv d p).natDegree < 4 := by
    have := hasseDeriv_natDegree_le p d (d + 3) hp
    omega
  rw [Polynomial.eval_eq_sum_range' hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
    mul_one, pow_one]
  have h1 : 1 + d = d + 1 := by omega
  have h2 : 2 + d = d + 2 := by omega
  have h3 : 3 + d = d + 3 := by omega
  have hc1 : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
  have hc2 : (d + 2).choose d = (d + 2).choose 2 := by
    rw [← Nat.choose_symm (by omega : d ≤ d + 2), show d + 2 - d = 2 by omega]
  have hc3 : (d + 3).choose d = (d + 3).choose 3 := by
    rw [← Nat.choose_symm (by omega : d ≤ d + 3), show d + 3 - d = 3 by omega]
  rw [h1, h2, h3, hc1, hc2, hc3]

private lemma hasseDeriv_eval_two (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d + 3) (r : ℂ) :
    (Polynomial.hasseDeriv (d + 1) p).eval r =
      p.coeff (d + 1) + ((d + 2 : ℕ) : ℂ) * p.coeff (d + 2) * r +
        ((d + 3).choose 2 : ℂ) * p.coeff (d + 3) * r ^ 2 := by
  have hd : (Polynomial.hasseDeriv (d + 1) p).natDegree < 3 := by
    have := hasseDeriv_natDegree_le p (d + 1) (d + 3) hp
    omega
  rw [Polynomial.eval_eq_sum_range' hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
    mul_one, pow_one]
  have h1 : 1 + (d + 1) = d + 2 := by omega
  have h2 : 2 + (d + 1) = d + 3 := by omega
  have hc1 : (d + 2).choose (d + 1) = d + 2 := Nat.choose_succ_self_right (d + 1)
  have hc2 : (d + 3).choose (d + 1) = (d + 3).choose 2 := by
    rw [← Nat.choose_symm (by omega : d + 1 ≤ d + 3), show d + 3 - (d + 1) = 2 by omega]
  rw [h1, h2, hc1, hc2]

private lemma two_mul_choose_two (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ (n + 2) 1, Nat.choose_one_right, mul_add, ih]
    ring

private lemma six_mul_choose_three (n : ℕ) :
    6 * (n + 3).choose 3 = (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h2 := two_mul_choose_two (n + 1)
    rw [Nat.choose_succ_succ (n + 3) 2, mul_add, ih,
      show 6 * (n + 3).choose 2 = 3 * (2 * (n + 3).choose 2) by ring, h2]
    ring

private lemma coeff_linear_mul_comp_succ (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d + 3)
    (a r : ℂ) :
    ((Polynomial.X + Polynomial.C a) * p.comp (Polynomial.X + Polynomial.C r)).coeff (d + 1) =
      p.coeff d + (((d + 1 : ℕ) : ℂ) * r + a) * p.coeff (d + 1) +
        (((d + 2).choose 2 : ℂ) * r ^ 2 + a * ((d + 2 : ℕ) : ℂ) * r) * p.coeff (d + 2) +
        (((d + 3).choose 3 : ℂ) * r ^ 3 + a * ((d + 3).choose 2 : ℂ) * r ^ 2) *
          p.coeff (d + 3) := by
  change ((Polynomial.X + Polynomial.C a) * Polynomial.taylor r p).coeff (d + 1) = _
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
    Polynomial.taylor_coeff, Polynomial.taylor_coeff,
    hasseDeriv_eval_three p d hp r, hasseDeriv_eval_two p d hp r]
  ring

private lemma coeff_linear_mul_sub_comp_succ (p : Polynomial ℂ) (d : ℕ)
    (hp : p.natDegree ≤ d + 3) (a r : ℂ) :
    ((Polynomial.X - Polynomial.C a) * p.comp (Polynomial.X - Polynomial.C r)).coeff (d + 1) =
      p.coeff d + (((d + 1 : ℕ) : ℂ) * (-r) + (-a)) * p.coeff (d + 1) +
        (((d + 2).choose 2 : ℂ) * (-r) ^ 2 + (-a) * ((d + 2 : ℕ) : ℂ) * (-r)) * p.coeff (d + 2) +
        (((d + 3).choose 3 : ℂ) * (-r) ^ 3 + (-a) * ((d + 3).choose 2 : ℂ) * (-r) ^ 2) *
          p.coeff (d + 3) := by
  have h1 : Polynomial.X - Polynomial.C a = Polynomial.X + Polynomial.C (-a) := by
    rw [map_neg, sub_eq_add_neg]
  have h2 : Polynomial.X - Polynomial.C r = Polynomial.X + Polynomial.C (-r) := by
    rw [map_neg, sub_eq_add_neg]
  rw [h1, h2]
  exact coeff_linear_mul_comp_succ p d hp (-a) (-r)

private noncomputable def shiftOp (α : ℂ) (P : Polynomial ℂ) (i j : ℤ) : Polynomial ℂ :=
  (Polynomial.X + Polynomial.C ((j : ℂ) * α)) * P.comp (Polynomial.X + Polynomial.C (j : ℂ)) -
    (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
      P.comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) -
    Polynomial.X * P +
    (Polynomial.X - Polynomial.C ((i : ℂ) * α)) * P.comp (Polynomial.X - Polynomial.C (i : ℂ))

private lemma coeff_shiftOp_succ_of_le (α : ℂ) (P : Polynomial ℂ) (i j : ℤ) (d : ℕ)
    (hP : P.natDegree ≤ d + 3) :
    6 * (shiftOp α P i j).coeff (d + 1) =
      6 * ((d + 2 : ℕ) : ℂ) * (((d + 2 : ℕ) : ℂ) - 1 + 2 * α) *
        (i : ℂ) * (j : ℂ) * P.coeff (d + 2) +
      3 * ((d + 3 : ℕ) : ℂ) * (((d + 3 : ℕ) : ℂ) - 1) * (((d + 3 : ℕ) : ℂ) - 2 + 3 * α) *
        (i : ℂ) * (j : ℂ) * ((j : ℂ) - (i : ℂ)) * P.coeff (d + 3) := by
  have h1 := coeff_linear_mul_comp_succ P d hP ((j : ℂ) * α) (j : ℂ)
  have h2 := coeff_linear_mul_sub_comp_succ P d hP (((i - j : ℤ) : ℂ) * α) ((i - j : ℤ) : ℂ)
  have h3 := coeff_linear_mul_sub_comp_succ P d hP ((i : ℂ) * α) (i : ℂ)
  have hX : (Polynomial.X * P).coeff (d + 1) = P.coeff d := Polynomial.coeff_X_mul P d
  have hc2 : (2 : ℂ) * ((d + 2).choose 2 : ℂ) = ((d + 2 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) := by
    exact_mod_cast two_mul_choose_two d
  have hc2' : (2 : ℂ) * ((d + 3).choose 2 : ℂ) = ((d + 3 : ℕ) : ℂ) * ((d + 2 : ℕ) : ℂ) := by
    exact_mod_cast two_mul_choose_two (d + 1)
  have hc3 : (6 : ℂ) * ((d + 3).choose 3 : ℂ) =
      ((d + 3 : ℕ) : ℂ) * ((d + 2 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) := by
    exact_mod_cast six_mul_choose_three d
  simp only [shiftOp, Polynomial.coeff_sub, Polynomial.coeff_add, h1, h2, h3, hX]
  push_cast
  calc
    6 * (P.coeff d + (((d : ℂ) + 1) * ↑j + ↑j * α) * P.coeff (d + 1) +
        (↑((d + 2).choose 2) * ↑j ^ 2 + ↑j * α * ((d : ℂ) + 2) * ↑j) * P.coeff (d + 2) +
        (↑((d + 3).choose 3) * ↑j ^ 3 + ↑j * α * ↑((d + 3).choose 2) * ↑j ^ 2) * P.coeff (d + 3) -
      (P.coeff d + (((d : ℂ) + 1) * -(↑i - ↑j) + -((↑i - ↑j) * α)) * P.coeff (d + 1) +
        (↑((d + 2).choose 2) * (-(↑i - ↑j)) ^ 2 +
          -((↑i - ↑j) * α) * ((d : ℂ) + 2) * -(↑i - ↑j)) * P.coeff (d + 2) +
        (↑((d + 3).choose 3) * (-(↑i - ↑j)) ^ 3 +
          -((↑i - ↑j) * α) * ↑((d + 3).choose 2) * (-(↑i - ↑j)) ^ 2) * P.coeff (d + 3)) -
      P.coeff d +
      (P.coeff d + (((d : ℂ) + 1) * -↑i + -(↑i * α)) * P.coeff (d + 1) +
        (↑((d + 2).choose 2) * (-↑i) ^ 2 + -(↑i * α) * ((d : ℂ) + 2) * -↑i) * P.coeff (d + 2) +
        (↑((d + 3).choose 3) * (-↑i) ^ 3 + -(↑i * α) * ↑((d + 3).choose 2) * (-↑i) ^ 2) *
          P.coeff (d + 3)))
      = (3 * (2 * ↑((d + 2).choose 2)) * (↑j ^ 2 - (↑i - ↑j) ^ 2 + ↑i ^ 2) +
          6 * ((d : ℂ) + 2) * α * (↑j ^ 2 - (↑i - ↑j) ^ 2 + ↑i ^ 2)) * P.coeff (d + 2) +
        ((6 * ↑((d + 3).choose 3)) * (↑j ^ 3 + (↑i - ↑j) ^ 3 - ↑i ^ 3) +
          3 * (2 * ↑((d + 3).choose 2)) * α * (↑j ^ 3 + (↑i - ↑j) ^ 3 - ↑i ^ 3)) *
          P.coeff (d + 3) := by
          ring
    _ = _ := by
      rw [hc2, hc2', hc3]
      push_cast
      ring

private lemma coeff_shiftOp_sub_one (α : ℂ) (P : Polynomial ℂ) (i j : ℤ) {D : ℕ}
    (hD : P.natDegree ≤ D) (hD1 : 1 ≤ D) :
    (shiftOp α P i j).coeff (D - 1) =
      (D : ℂ) * ((D : ℂ) - 1 + 2 * α) * (i : ℂ) * (j : ℂ) * P.coeff D := by
  rcases D with _ | _ | d
  · omega
  · change (shiftOp α P i j).coeff 0 = _
    conv_lhs => rw [eq_linear_of_natDegree_le_one hD, Polynomial.coeff_zero_eq_eval_zero]
    simp only [shiftOp, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    ring
  · have hP3 : P.natDegree ≤ d + 3 := by omega
    have hcoeff : P.coeff (d + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h := coeff_shiftOp_succ_of_le α P i j d hP3
    rw [hcoeff, mul_zero, add_zero] at h
    have h6 : (6 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h6
    rw [show d + 1 + 1 - 1 = d + 1 by omega, h]
    push_cast
    ring

private lemma coeff_shiftOp_diff_sub_two (α : ℂ) (P : Polynomial ℂ) {D : ℕ}
    (hD : P.natDegree ≤ D) (hD2 : 2 ≤ D) :
    (shiftOp α P 1 2 - 2 * shiftOp α P 1 1).coeff (D - 2) =
      (D : ℂ) * ((D : ℂ) - 1) * ((D : ℂ) - 2 + 3 * α) * P.coeff D := by
  rcases D with _ | _ | _ | d
  · omega
  · omega
  · change (shiftOp α P 1 2 - 2 * shiftOp α P 1 1).coeff 0 = _
    conv_lhs => rw [eq_quadratic_of_natDegree_le_two hD, Polynomial.coeff_zero_eq_eval_zero]
    simp only [shiftOp, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_ofNat]
    push_cast
    ring
  · have hP3 : P.natDegree ≤ d + 3 := hD
    have h12 := coeff_shiftOp_succ_of_le α P 1 2 d hP3
    have h11 := coeff_shiftOp_succ_of_le α P 1 1 d hP3
    have h6 : (6 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h6
    rw [show d + 1 + 1 + 1 - 2 = d + 1 by omega, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
      mul_sub, h12, show 6 * (2 * (shiftOp α P 1 1).coeff (d + 1)) =
        2 * (6 * (shiftOp α P 1 1).coeff (d + 1)) by ring, h11]
    push_cast
    ring

private noncomputable def shiftDefect (α : ℂ) (Q : ℤ → Polynomial ℂ) (i j : ℤ) :
    Polynomial ℂ :=
  (Polynomial.X + Polynomial.C ((j : ℂ) * α)) *
      (Q j).comp (Polynomial.X + Polynomial.C (j : ℂ)) -
    Polynomial.C ((i : ℂ) * α) * Q j -
    (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
      (Q j).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) +
    Polynomial.C (2 * (j : ℂ)) * Q i

private lemma shiftOp_add_shiftDefect
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (P : Polynomial ℂ) (Q : ℤ → Polynomial ℂ)
    (hdecomp : ∀ k : ℤ, wMinusY φ lam k 2 = P + Q k) (hQ0 : Q 0 = 0) (i j : ℤ) :
    shiftOp α P i j + shiftDefect α Q i j = 0 := by
  have h := add_eqa_m φ lam α hlam hVir i j 2
  rw [hdecomp j, hdecomp i, hdecomp 0, hQ0, add_zero] at h
  simp only [Polynomial.add_comp] at h
  dsimp [shiftOp, shiftDefect]
  linear_combination h

private lemma shiftDefect_quad (α : ℂ) (Q : ℤ → Polynomial ℂ) (i j : ℤ)
    (u0 u1 u2 v0 v1 v2 : ℂ)
    (hQj :
      Q j = Polynomial.C u0 + Polynomial.C u1 * Polynomial.X + Polynomial.C u2 * Polynomial.X ^ 2)
    (hQi :
      Q i = Polynomial.C v0 + Polynomial.C v1 * Polynomial.X + Polynomial.C v2 * Polynomial.X ^ 2) :
    shiftDefect α Q i j =
      Polynomial.C (2 * (j : ℂ) * v0 +
          u1 * (-α * (i : ℂ) ^ 2 + 2 * α * (i : ℂ) * (j : ℂ)) +
          u2 * (α * (i : ℂ) ^ 3 - 3 * α * (i : ℂ) ^ 2 * (j : ℂ) +
            3 * α * (i : ℂ) * (j : ℂ) ^ 2)) +
        Polynomial.C ((i : ℂ) * u1 + 2 * (j : ℂ) * v1 +
          u2 * (-2 * α * (i : ℂ) ^ 2 + 4 * α * (i : ℂ) * (j : ℂ) -
            (i : ℂ) ^ 2 + 2 * (i : ℂ) * (j : ℂ))) * Polynomial.X +
        Polynomial.C (2 * ((i : ℂ) * u2 + (j : ℂ) * v2)) * Polynomial.X ^ 2 := by
  dsimp [shiftDefect]
  rw [hQj, hQi]
  push_cast
  simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.pow_comp, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
    Polynomial.C_pow, Polynomial.C_ofNat]
  ring

/-! ### Claim 4.3: Impossibility of $N = 2$ -/

/-- The quadratic case $\deg Y_{0,1}(t) = 2$ is impossible. -/
theorem claim_4_3
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (hN2 : (lam ^ (-0 : ℤ) • φ ⁅WAlg.gen .minus 0 1, φ.symm 1⁆).natDegree = 2) :
    False := by
  let y := wMinusY φ lam
  let a2 : ℂ := (y 0 1).coeff 2
  have hy01_deg : (y 0 1).natDegree = 2 := by simpa [y] using hN2
  have hy01_ne : y 0 1 ≠ 0 := by
    intro h0
    have hd : (y 0 1).natDegree = 0 := by simp [h0]
    omega
  have ha2_ne : a2 ≠ 0 := by
    have hlc : (y 0 1).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hy01_ne
    simpa [a2, Polynomial.leadingCoeff, hy01_deg] using hlc
  have hyi1 : ∀ i : ℤ, (y i 1).natDegree = 2 ∧ (y i 1).coeff 2 = a2 := by
    intro i
    obtain ⟨hdeg, hlc⟩ := claim_4_1 M φ lam α hlam hVir i
    refine ⟨hdeg.trans hy01_deg, ?_⟩
    have hci : (y i 1).leadingCoeff = (y i 1).coeff 2 := by
      rw [Polynomial.leadingCoeff, hdeg.trans hy01_deg]
    have hc0 : (y 0 1).leadingCoeff = (y 0 1).coeff 2 := by
      rw [Polynomial.leadingCoeff, hy01_deg]
    rw [← hci, hlc, hc0]
  have hy01_eq : y 0 1 = Polynomial.C ((y 0 1).coeff 0) +
      Polynomial.C ((y 0 1).coeff 1) * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 := by
    simpa [a2] using eq_quadratic_of_natDegree_le_two (by omega : (y 0 1).natDegree ≤ 2)
  have hyk1_eq : ∀ k : ℤ, y k 1 = Polynomial.C ((y k 1).coeff 0) +
      Polynomial.C ((y k 1).coeff 1) * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 := by
    intro k
    have hk_deg : (y k 1).natDegree = 2 := (hyi1 k).1
    simpa [(hyi1 k).2] using eq_quadratic_of_natDegree_le_two (by omega : (y k 1).natDegree ≤ 2)
  let P : Polynomial ℂ := y 0 2
  let Q : ℤ → Polynomial ℂ := fun k ↦
    Polynomial.C (k : ℂ) * y k 1 -
      (Polynomial.X - Polynomial.C ((k : ℂ) * α)) *
        (y 0 1 - (y 0 1).comp (Polynomial.X - Polynomial.C (k : ℂ)))
  have hyk2 : ∀ k : ℤ, y k 2 = P + Q k := by
    intro k
    have h := L0_m_Li_0 φ lam α hlam hVir k 1
    simp only [Nat.cast_one, map_one] at h
    dsimp [P, Q, y]
    linear_combination h
  have hQ0 : Q 0 = 0 := by
    dsimp [Q]
    simp
  have hQ_quad : ∀ k : ℤ,
      Q k = Polynomial.C ((k : ℂ) * (y k 1).coeff 0 +
          (k : ℂ) * α * ((k : ℂ) * (y 0 1).coeff 1 - (k : ℂ) ^ 2 * a2)) +
        Polynomial.C ((k : ℂ) * (y k 1).coeff 1 - (k : ℂ) * (y 0 1).coeff 1 +
          (k : ℂ) ^ 2 * a2 + 2 * (k : ℂ) ^ 2 * α * a2) * Polynomial.X +
        Polynomial.C (-(k : ℂ) * a2) * Polynomial.X ^ 2 := by
    intro k
    dsimp [Q]
    conv_lhs => rw [hyk1_eq k, hy01_eq]
    simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.pow_comp, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, Polynomial.C_ofNat]
    ring
  have hG_quad : ∀ i j : ℤ, ∃ g0 g1 : ℂ,
      shiftDefect α Q i j = Polynomial.C g0 + Polynomial.C g1 * Polynomial.X +
        Polynomial.C (-4 * (i : ℂ) * (j : ℂ) * a2) * Polynomial.X ^ 2 := by
    intro i j
    refine ⟨2 * (j : ℂ) * ((i : ℂ) * (y i 1).coeff 0 +
          (i : ℂ) * α * ((i : ℂ) * (y 0 1).coeff 1 - (i : ℂ) ^ 2 * a2)) +
        ((j : ℂ) * (y j 1).coeff 1 - (j : ℂ) * (y 0 1).coeff 1 +
          (j : ℂ) ^ 2 * a2 + 2 * (j : ℂ) ^ 2 * α * a2) *
          (-α * (i : ℂ) ^ 2 + 2 * α * (i : ℂ) * (j : ℂ)) +
        (-(j : ℂ) * a2) * (α * (i : ℂ) ^ 3 - 3 * α * (i : ℂ) ^ 2 * (j : ℂ) +
          3 * α * (i : ℂ) * (j : ℂ) ^ 2),
      (i : ℂ) * ((j : ℂ) * (y j 1).coeff 1 - (j : ℂ) * (y 0 1).coeff 1 +
          (j : ℂ) ^ 2 * a2 + 2 * (j : ℂ) ^ 2 * α * a2) +
        2 * (j : ℂ) * ((i : ℂ) * (y i 1).coeff 1 - (i : ℂ) * (y 0 1).coeff 1 +
          (i : ℂ) ^ 2 * a2 + 2 * (i : ℂ) ^ 2 * α * a2) +
        (-(j : ℂ) * a2) * (-2 * α * (i : ℂ) ^ 2 + 4 * α * (i : ℂ) * (j : ℂ) -
          (i : ℂ) ^ 2 + 2 * (i : ℂ) * (j : ℂ)), ?_⟩
    rw [shiftDefect_quad α Q i j _ _ (-(j : ℂ) * a2) _ _ (-(i : ℂ) * a2) (hQ_quad j) (hQ_quad i)]
    congr 3
    ring
  have hX2_0 : (Polynomial.X ^ 2 : Polynomial ℂ).coeff 0 = 0 := by simp
  have hX2_1 : (Polynomial.X ^ 2 : Polynomial ℂ).coeff 1 = 0 := by simp
  have hX2_2 : (Polynomial.X ^ 2 : Polynomial ℂ).coeff 2 = 1 := by simp
  by_cases hP2 : P.natDegree ≤ 2
  · have hP_eq := eq_quadratic_of_natDegree_le_two hP2
    have hQ1 := hQ_quad 1
    have hy12_eq : y 1 2 = Polynomial.C (P.coeff 0 + ((y 1 1).coeff 0 +
          α * ((y 0 1).coeff 1 - a2))) +
        Polynomial.C (P.coeff 1 + ((y 1 1).coeff 1 - (y 0 1).coeff 1 +
          a2 + 2 * α * a2)) * Polynomial.X +
        Polynomial.C (P.coeff 2 - a2) * Polynomial.X ^ 2 := by
      conv_lhs => rw [hyk2 1, hP_eq, hQ1]
      simp only [Int.cast_one, one_mul, one_pow, Polynomial.C_add, Polynomial.C_sub,
        Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat, Polynomial.C_1]
      ring
    have heq := add_eqa_m_j_eq_i φ lam α hlam hVir 1 2
    change (Polynomial.X + Polynomial.C (((1 : ℤ) : ℂ) * α)) *
        (y 1 2).comp (Polynomial.X + Polynomial.C ((1 : ℤ) : ℂ)) -
      (Polynomial.X + Polynomial.C (((1 : ℤ) : ℂ) * α) -
        Polynomial.C (2 * ((1 : ℤ) : ℂ))) * y 1 2 =
      (Polynomial.X - Polynomial.C (((1 : ℤ) : ℂ) * α) +
        Polynomial.C (2 * ((1 : ℤ) : ℂ))) * P -
        (Polynomial.X - Polynomial.C (((1 : ℤ) : ℂ) * α)) *
          P.comp (Polynomial.X - Polynomial.C ((1 : ℤ) : ℂ)) at heq
    conv_lhs at heq => rw [hy12_eq]
    conv_rhs at heq => rw [hP_eq]
    have hexp := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) heq
    simp only [Int.cast_one, one_mul, mul_one, Polynomial.add_comp, Polynomial.C_comp,
      Polynomial.mul_comp, Polynomial.X_comp, Polynomial.pow_comp, Polynomial.C_1] at hexp
    have hl :
        (Polynomial.X + Polynomial.C α) *
            (Polynomial.C (P.coeff 0 + ((y 1 1).coeff 0 + α * ((y 0 1).coeff 1 - a2))) +
              Polynomial.C (P.coeff 1 + ((y 1 1).coeff 1 - (y 0 1).coeff 1 + a2 + 2 * α * a2)) *
                (Polynomial.X + 1) +
              Polynomial.C (P.coeff 2 - a2) * (Polynomial.X + 1) ^ 2) -
          (Polynomial.X + Polynomial.C α - Polynomial.C 2) *
            (Polynomial.C (P.coeff 0 + ((y 1 1).coeff 0 + α * ((y 0 1).coeff 1 - a2))) +
              Polynomial.C (P.coeff 1 + ((y 1 1).coeff 1 - (y 0 1).coeff 1 + a2 + 2 * α * a2)) *
                Polynomial.X +
              Polynomial.C (P.coeff 2 - a2) * Polynomial.X ^ 2) =
          Polynomial.C (α * (P.coeff 1 + ((y 1 1).coeff 1 - (y 0 1).coeff 1 + a2 + 2 * α * a2)) +
            α * (P.coeff 2 - a2) +
            2 * (P.coeff 0 + ((y 1 1).coeff 0 + α * ((y 0 1).coeff 1 - a2)))) +
          Polynomial.C (3 * (P.coeff 1 + ((y 1 1).coeff 1 - (y 0 1).coeff 1 + a2 + 2 * α * a2)) +
            (1 + 2 * α) * (P.coeff 2 - a2)) * Polynomial.X +
          Polynomial.C (4 * (P.coeff 2 - a2)) * Polynomial.X ^ 2 := by
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_ofNat,
        Polynomial.C_1]
      ring
    have hr :
        (Polynomial.X - Polynomial.C α + Polynomial.C 2) *
            (Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
              Polynomial.C (P.coeff 2) * Polynomial.X ^ 2) -
          (Polynomial.X - Polynomial.C α) *
            (Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * (Polynomial.X - 1) +
              Polynomial.C (P.coeff 2) * (Polynomial.X - 1) ^ 2) =
          Polynomial.C (2 * P.coeff 0 - α * P.coeff 1 + α * P.coeff 2) +
          Polynomial.C (3 * P.coeff 1 - (1 + 2 * α) * P.coeff 2) * Polynomial.X +
          Polynomial.C (4 * P.coeff 2) * Polynomial.X ^ 2 := by
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_ofNat,
        Polynomial.C_1]
      ring
    rw [hl, hr] at hexp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, hX2_2, Nat.reduceEqDiff, ↓reduceIte,
      mul_zero, zero_add, mul_one] at hexp
    apply ha2_ne
    linear_combination -hexp / 4
  · push Not at hP2
    by_cases hP3 : P.natDegree = 3
    · have ha1k : ∀ k : ℤ,
          3 * (k : ℂ) * (y k 1).coeff 1 =
            3 * (k : ℂ) * (y 0 1).coeff 1 - 2 * (k : ℂ) ^ 2 * (1 + 2 * α) * a2 := by
        intro k
        have heq := add_eqa_m_j_eq_i φ lam α hlam hVir k 1
        change (Polynomial.X + Polynomial.C ((k : ℂ) * α)) *
            (y k 1).comp (Polynomial.X + Polynomial.C (k : ℂ)) -
          (Polynomial.X + Polynomial.C ((k : ℂ) * α) - Polynomial.C (2 * (k : ℂ))) * y k 1 =
          (Polynomial.X - Polynomial.C ((k : ℂ) * α) + Polynomial.C (2 * (k : ℂ))) * y 0 1 -
            (Polynomial.X - Polynomial.C ((k : ℂ) * α)) *
              (y 0 1).comp (Polynomial.X - Polynomial.C (k : ℂ)) at heq
        rw [hyk1_eq k, hy01_eq] at heq
        have hl :
            (Polynomial.X + Polynomial.C ((k : ℂ) * α)) *
                (Polynomial.C ((y k 1).coeff 0) +
                  Polynomial.C ((y k 1).coeff 1) * (Polynomial.X + Polynomial.C (k : ℂ)) +
                  Polynomial.C a2 * (Polynomial.X + Polynomial.C (k : ℂ)) ^ 2) -
              (Polynomial.X + Polynomial.C ((k : ℂ) * α) - Polynomial.C (2 * (k : ℂ))) *
                (Polynomial.C ((y k 1).coeff 0) +
                  Polynomial.C ((y k 1).coeff 1) * Polynomial.X +
                  Polynomial.C a2 * Polynomial.X ^ 2) =
              Polynomial.C ((k : ℂ) ^ 2 * α * (y k 1).coeff 1 +
                (k : ℂ) ^ 3 * α * a2 + 2 * (k : ℂ) * (y k 1).coeff 0) +
              Polynomial.C (3 * (k : ℂ) * (y k 1).coeff 1 +
                (k : ℂ) ^ 2 * (1 + 2 * α) * a2) * Polynomial.X +
              Polynomial.C (4 * (k : ℂ) * a2) * Polynomial.X ^ 2 := by
          simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat,
            Polynomial.C_1]
          ring
        have hr :
            (Polynomial.X - Polynomial.C ((k : ℂ) * α) + Polynomial.C (2 * (k : ℂ))) *
                (Polynomial.C ((y 0 1).coeff 0) +
                  Polynomial.C ((y 0 1).coeff 1) * Polynomial.X +
                  Polynomial.C a2 * Polynomial.X ^ 2) -
              (Polynomial.X - Polynomial.C ((k : ℂ) * α)) *
                (Polynomial.C ((y 0 1).coeff 0) +
                  Polynomial.C ((y 0 1).coeff 1) * (Polynomial.X - Polynomial.C (k : ℂ)) +
                  Polynomial.C a2 * (Polynomial.X - Polynomial.C (k : ℂ)) ^ 2) =
              Polynomial.C (2 * (k : ℂ) * (y 0 1).coeff 0 -
                (k : ℂ) ^ 2 * α * (y 0 1).coeff 1 + (k : ℂ) ^ 3 * α * a2) +
              Polynomial.C (3 * (k : ℂ) * (y 0 1).coeff 1 +
                (k : ℂ) ^ 2 * (-1 - 2 * α) * a2) * Polynomial.X +
              Polynomial.C (4 * (k : ℂ) * a2) * Polynomial.X ^ 2 := by
          simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
            Polynomial.C_pow, Polynomial.C_ofNat, Polynomial.C_1]
          ring
        have hexp := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) heq
        simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
          Polynomial.X_comp, Polynomial.pow_comp] at hexp
        rw [hl, hr] at hexp
        simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, hX2_1, one_ne_zero, ↓reduceIte, mul_one, mul_zero,
          zero_add, add_zero] at hexp
        linear_combination hexp
      let c3 : ℂ := P.coeff 3
      have hc2_11 : 6 * (1 + α) * c3 - 4 * a2 = 0 := by
        have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2)
          (shiftOp_add_shiftDefect φ lam α hlam hVir P Q hyk2 hQ0 1 1)
        have hs := coeff_shiftOp_sub_one α P 1 1 (by omega : P.natDegree ≤ 3) (by omega)
        obtain ⟨_, _, hg⟩ := hG_quad 1 1
        have hgc : (shiftDefect α Q 1 1).coeff 2 = -4 * a2 := by
          rw [hg, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          norm_num
        rw [show 3 - 1 = 2 by omega] at hs
        rw [Polynomial.coeff_add, Polynomial.coeff_zero, hs, hgc] at h0
        push_cast at h0
        change 3 * (3 - 1 + 2 * α) * 1 * 1 * c3 + -4 * a2 = 0 at h0
        linear_combination h0
      have hG_c1 : ∀ i j : ℤ,
          3 * (shiftDefect α Q i j).coeff 1 =
            5 * ((i : ℂ) - (j : ℂ)) * (i : ℂ) * (j : ℂ) * (1 + 2 * α) * a2 := by
        intro i j
        have hquad := shiftDefect_quad α Q i j _ _ (-(j : ℂ) * a2) _ _ (-(i : ℂ) * a2)
          (hQ_quad j) (hQ_quad i)
        have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hquad
        simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, hX2_1, one_ne_zero, ↓reduceIte, mul_one, mul_zero,
          zero_add, add_zero] at hc
        have h3i := ha1k i
        have h3j := ha1k j
        rw [hc]
        linear_combination (i : ℂ) * h3j + 2 * (j : ℂ) * h3i
      have htot_c1 : ∀ i j : ℤ,
          12 * (1 + 2 * α) * (i : ℂ) * (j : ℂ) * P.coeff 2 +
            18 * (1 + 3 * α) * (i : ℂ) * (j : ℂ) * ((j : ℂ) - (i : ℂ)) * c3 +
            10 * ((i : ℂ) - (j : ℂ)) * (i : ℂ) * (j : ℂ) * (1 + 2 * α) * a2 = 0 := by
        intro i j
        have h0 := congrArg (fun p : Polynomial ℂ ↦ 6 * p.coeff 1)
          (shiftOp_add_shiftDefect φ lam α hlam hVir P Q hyk2 hQ0 i j)
        have hs := coeff_shiftOp_succ_of_le α P i j 0 (by omega : P.natDegree ≤ 0 + 3)
        have hg := hG_c1 i j
        simp only [Nat.zero_add, Polynomial.coeff_add, Polynomial.coeff_zero, mul_zero] at h0 hs
        change 6 * (shiftOp α P i j).coeff 1 =
          6 * ((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) - 1 + 2 * α) * (i : ℂ) * (j : ℂ) * P.coeff 2 +
          3 * ((3 : ℕ) : ℂ) * (((3 : ℕ) : ℂ) - 1) * (((3 : ℕ) : ℂ) - 2 + 3 * α) *
            (i : ℂ) * (j : ℂ) * ((j : ℂ) - (i : ℂ)) * c3 at hs
        push_cast at hs
        have hcomb :
            6 * (shiftOp α P i j).coeff 1 + 2 * (3 * (shiftDefect α Q i j).coeff 1) = 0 := by
          linear_combination h0
        rw [hs, hg] at hcomb
        linear_combination hcomb
      have he11 := htot_c1 1 1
      have he12 := htot_c1 1 2
      push_cast at he11 he12
      have hpoly1 : (10 * α ^ 2 - 3 * α - 1) * a2 = 0 := by
        linear_combination -(1 + α) / 4 * (he12 - 2 * he11) + (3 / 2) * (1 + 3 * α) * hc2_11
      have hq1 : 10 * α ^ 2 - 3 * α - 1 = 0 := (mul_eq_zero.mp hpoly1).resolve_right ha2_ne
      have hα_ne : α ≠ 0 := fun h ↦ by rw [h] at hq1; norm_num at hq1
      let Pcub : Polynomial ℂ :=
        Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
          Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3
      have hP_cub : P = Pcub := by
        ext n
        rcases n with _ | _ | _ | _ | n
        · simp [Pcub]
        · simp [Pcub]
        · simp [Pcub]
        · simp [Pcub, c3]
        · simp [Pcub, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 4)]
      let v0 : ℂ := (y 1 1).coeff 0 + α * ((y 0 1).coeff 1 - a2)
      let F0 : Polynomial ℂ :=
        3 * (Polynomial.C α * (Polynomial.X * P +
          (1 - Polynomial.X) * P.comp (Polynomial.X - 1) - Polynomial.C (P.eval (-1)))) +
        Polynomial.C (6 * v0 - 3 * α * a2) * Polynomial.X +
        Polynomial.C (8 * α * a2 - 2 * α ^ 2 * a2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * α * (1 + 2 * α) * a2 - 9 * α * a2) * Polynomial.X ^ 3
      have hF0_eval : ∀ n : ℕ, F0.eval (n : ℂ) = 0 := by
        intro n
        have h0 := congrArg (fun p : Polynomial ℂ ↦ 3 * p.coeff 0)
          (shiftOp_add_shiftDefect φ lam α hlam hVir P Q hyk2 hQ0 1 (n : ℤ))
        have hsd := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0)
          (shiftDefect_quad α Q 1 (n : ℤ) _ _ (-((n : ℤ) : ℂ) * a2) _ _ (-((1 : ℤ) : ℂ) * a2)
            (hQ_quad (n : ℤ)) (hQ_quad 1))
        simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, hX2_0, mul_zero, add_zero, Int.cast_one, Int.cast_natCast,
          one_ne_zero, ↓reduceIte] at hsd
        have hso : (shiftOp α P 1 (n : ℤ)).coeff 0 =
            α * ((n : ℂ) * P.eval (n : ℂ) + (1 - (n : ℂ)) * P.eval ((n : ℂ) - 1) -
              P.eval (-1)) := by
          rw [Polynomial.coeff_zero_eq_eval_zero]
          dsimp [shiftOp]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, Int.cast_sub,
            Int.cast_one, Int.cast_natCast, one_mul, zero_add, zero_mul, sub_zero]
          have harg : (0 : ℂ) - (1 - (n : ℂ)) = (n : ℂ) - 1 := by ring
          have harg2 : (0 : ℂ) - 1 = -1 := by ring
          rw [harg, harg2]; ring
        have han := ha1k (n : ℤ)
        rw [Int.cast_natCast] at han
        dsimp [F0, v0]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.coeff_add, Polynomial.coeff_zero,
          mul_zero] at h0 ⊢
        rw [hso, hsd] at h0
        linear_combination h0 + (α - 2 * α * (n : ℂ)) * han
      have hF0_zero : F0 = 0 :=
        Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero F0 (ι := Fin (F0.natDegree + 1))
          (Nat.cast_injective.comp Fin.val_injective) (fun r ↦ hF0_eval r.1) (by simp)
      have hF0_c3 : F0.coeff 3 = 0 := by rw [hF0_zero, Polynomial.coeff_zero]
      have hF0_exp : F0.coeff 3 = 12 * α * c3 + (2 * α * (1 + 2 * α) * a2 - 9 * α * a2) := by
        have hP_part :
            Polynomial.X * P + (1 - Polynomial.X) * P.comp (Polynomial.X - 1) =
              Polynomial.C (P.coeff 0 - P.coeff 1 + P.coeff 2 - c3) +
                Polynomial.C (2 * P.coeff 1 - 3 * P.coeff 2 + 4 * c3) * Polynomial.X +
                Polynomial.C (3 * P.coeff 2 - 6 * c3) * Polynomial.X ^ 2 +
                Polynomial.C (4 * c3) * Polynomial.X ^ 3 := by
          conv_lhs => rw [hP_cub]; dsimp [Pcub]
          simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
            Polynomial.X_comp, Polynomial.pow_comp, Polynomial.C_add, Polynomial.C_sub,
            Polynomial.C_mul, Polynomial.C_ofNat]
          ring
        dsimp [F0]
        rw [hP_part]
        simp only [mul_sub, mul_add, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_ofNat_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        norm_num
        ring
      rw [hF0_exp] at hF0_c3
      have hlin3 : 12 * c3 + (4 * α - 7) * a2 = 0 := by
        apply mul_left_cancel₀ hα_ne
        linear_combination hF0_c3
      have hpoly2 : (4 * α ^ 2 - 3 * α + 1) * a2 = 0 := by
        linear_combination (1 + α) * hlin3 - 2 * hc2_11
      have hq2 : 4 * α ^ 2 - 3 * α + 1 = 0 := (mul_eq_zero.mp hpoly2).resolve_right ha2_ne
      have h9α : 9 * α = 7 := by linear_combination 2 * hq1 - 5 * hq2
      have hnum : (88 : ℂ) = 0 := by
        linear_combination 81 * hq2 -
          (4 * (9 * α) + 1) * (by linear_combination h9α : 9 * α - 7 = 0)
      norm_num at hnum
    · let D : ℕ := P.natDegree
      have hD4 : 4 ≤ D := by omega
      have hP_ne : P ≠ 0 := by
        intro h0
        have hd : D = 0 := by simp [D, h0]
        omega
      let cD : ℂ := P.coeff D
      have hcD_ne : cD ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      have h1 : ((D : ℂ) - 1 + 2 * α) * cD = 0 := by
        have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff (D - 1))
          (shiftOp_add_shiftDefect φ lam α hlam hVir P Q hyk2 hQ0 1 1)
        obtain ⟨_, _, hg⟩ := hG_quad 1 1
        have hgc : (shiftDefect α Q 1 1).coeff (D - 1) = 0 := by
          rw [hg]
          exact coeff_quad_eq_zero _ _ _ (by omega)
        have hs := coeff_shiftOp_sub_one α P 1 1 le_rfl (by omega)
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero, hgc, add_zero] at h0
        rw [h0] at hs
        have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h11 : ((1 : ℤ) : ℂ) = 1 := Int.cast_one
        rw [h11, mul_one, mul_one] at hs
        exact mul_left_cancel₀ hD0 (by linear_combination -hs)
      have h2 : ((D : ℂ) - 2 + 3 * α) * cD = 0 := by
        have hsub : (shiftOp α P 1 2 - 2 * shiftOp α P 1 1) +
            (shiftDefect α Q 1 2 - 2 * shiftDefect α Q 1 1) = 0 := by
          have ha := shiftOp_add_shiftDefect φ lam α hlam hVir P Q hyk2 hQ0 1 2
          have hb := shiftOp_add_shiftDefect φ lam α hlam hVir P Q hyk2 hQ0 1 1
          linear_combination ha - 2 * hb
        have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff (D - 2)) hsub
        obtain ⟨_, _, hg12⟩ := hG_quad 1 2
        obtain ⟨_, _, hg11⟩ := hG_quad 1 1
        have hgc : (shiftDefect α Q 1 2 - 2 * shiftDefect α Q 1 1).coeff (D - 2) = 0 := by
          by_cases hD4_eq : D = 4
          · rw [hD4_eq, show (4 : ℕ) - 2 = 2 by rfl, Polynomial.coeff_sub,
              Polynomial.coeff_ofNat_mul, hg12, hg11]
            simp only [Int.cast_one, Int.cast_ofNat, Polynomial.coeff_add, Polynomial.coeff_C,
              Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
              OfNat.ofNat_ne_zero, ↓reduceIte, zero_add, mul_one]
            simp only [show ¬(1 = 2) by decide, ↓reduceIte, mul_zero, zero_add]
            ring
          · have hd2 : 2 < D - 2 := by omega
            rw [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, hg12, hg11,
              coeff_quad_eq_zero _ _ _ hd2, coeff_quad_eq_zero _ _ _ hd2]
            ring
        have hs := coeff_shiftOp_diff_sub_two α P le_rfl (by omega)
        simp only [Polynomial.coeff_add, Polynomial.coeff_zero, hgc, add_zero] at h0
        rw [h0] at hs
        have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hDm1 : (D : ℂ) - 1 ≠ 0 := by
          intro h
          have : (D : ℂ) = ((1 : ℕ) : ℂ) := by simpa using sub_eq_zero.mp h
          have : D = 1 := Nat.cast_inj.mp this
          omega
        exact mul_left_cancel₀ hD0 (mul_left_cancel₀ hDm1 (by linear_combination -hs))
      have hsum : ((D : ℂ) + 1) * cD = 0 := by
        linear_combination 3 * h1 - 2 * h2
      have hDp1 : (D : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : D + 1 ≠ 0)
      exact hcD_ne (mul_left_cancel₀ hDp1 (hsum.trans (mul_zero _).symm))

/-! ### Claim 4.4: Linear form for $N \le 1$ -/

/-- If $N = \deg Y_{0,1}(t) \le 1$, then there exist sequences $\beta_m, \gamma_m \in \mathbb{C}$
with $\beta_0 = 1$ and $\gamma_0 = 0$ such that $Y_{i,m}(t) = \beta_m(t - i\alpha) + \gamma_m$ for
all $m \in \mathbb{N}$ and $i \in \mathbb{Z}$. -/
theorem claim_4_4
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (hdeg1 : (lam ^ (-0 : ℤ) • φ ⁅WAlg.gen .minus 0 1, φ.symm 1⁆).natDegree ≤ 1) :
    ∃ β γ : ℕ → ℂ, β 0 = 1 ∧ γ 0 = 0 ∧
      ∀ (m : ℕ) (i : ℤ),
        lam ^ (-i) • φ ⁅WAlg.gen .minus i m, φ.symm 1⁆ =
          Polynomial.C (β m) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) +
            Polynomial.C (γ m) := by
  let y := wMinusY φ lam
  let β : ℕ → ℂ := fun m ↦ (y 0 m).coeff 1
  let γ : ℕ → ℂ := fun m ↦ (y 0 m).coeff 0
  have hy01_deg : (y 0 1).natDegree ≤ 1 := by simpa [y] using hdeg1
  have hci1 : ∀ i : ℤ,
      (y i 1).natDegree = (y 0 1).natDegree ∧ (y i 1).leadingCoeff = (y 0 1).leadingCoeff :=
    claim_4_1 M φ lam α hlam hVir
  have hyi0 : ∀ i : ℤ, y i 0 = Polynomial.X - Polynomial.C ((i : ℂ) * α) := by
    intro i
    have hv := hVir i 0
    simp only [pow_zero, mul_one] at hv
    dsimp [y]
    rw [wMinusY_apply, hv, ← Polynomial.smul_eq_C_mul, smul_smul, ← zpow_add₀ hlam,
      neg_add_cancel, zpow_zero, one_smul]
  have hy00 : y 0 0 = Polynomial.X := by simpa using hyi0 0
  have hβ0 : β 0 = 1 := by dsimp [β]; rw [hy00]; simp
  have hγ0 : γ 0 = 0 := by dsimp [γ]; rw [hy00]; simp
  refine ⟨β, γ, hβ0, hγ0, ?_⟩
  intro m
  induction m with
  | zero =>
    intro i
    rw [← wMinusY_apply (φ := φ) (lam := lam)]
    change y i 0 =
      Polynomial.C (β 0) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) + Polynomial.C (γ 0)
    rw [hyi0 i, hβ0, hγ0]
    simp
  | succ m ih =>
    cases m with
    | zero =>
      have hy01_eq : y 0 1 = Polynomial.C (γ 1) + Polynomial.C (β 1) * Polynomial.X :=
        eq_linear_of_natDegree_le_one hy01_deg
      intro i
      obtain ⟨hdeg_i, hlc_i⟩ := hci1 i
      have hdeg_i1 : (y i 1).natDegree ≤ 1 := by omega
      have hcoeff1_i : (y i 1).coeff 1 = β 1 := by
        by_cases h0 : (y 0 1).natDegree = 0
        · have hi0 : (y i 1).natDegree = 0 := hdeg_i.trans h0
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (y i 1).natDegree < 1)]
          dsimp [β]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (y 0 1).natDegree < 1)]
        · have h1 : (y 0 1).natDegree = 1 := by omega
          have hi1 : (y i 1).natDegree = 1 := hdeg_i.trans h1
          have hci : (y i 1).leadingCoeff = (y i 1).coeff 1 := by
            rw [Polynomial.leadingCoeff, hi1]
          have hc0 : (y 0 1).leadingCoeff = (y 0 1).coeff 1 := by
            rw [Polynomial.leadingCoeff, h1]
          dsimp [β]
          rw [← hci, hlc_i, hc0]
      have hyi1_eq :
          y i 1 = Polynomial.C ((y i 1).coeff 0) + Polynomial.C (β 1) * Polynomial.X := by
        simpa [hcoeff1_i] using eq_linear_of_natDegree_le_one hdeg_i1
      by_cases hi : i = 0
      · subst hi
        rw [← wMinusY_apply (φ := φ) (lam := lam)]
        change y 0 1 =
          Polynomial.C (β 1) * (Polynomial.X - Polynomial.C ((0 : ℤ) * α)) + Polynomial.C (γ 1)
        rw [hyi1_eq]
        dsimp [γ]
        simp only [Int.cast_zero, zero_mul, map_zero, sub_zero]
        ring
      · have heq := add_eqa_m_j_eq_i φ lam α hlam hVir i 1
        change (Polynomial.X + Polynomial.C ((i : ℂ) * α)) *
            (y i 1).comp (Polynomial.X + Polynomial.C (i : ℂ)) -
          (Polynomial.X + Polynomial.C ((i : ℂ) * α) - Polynomial.C (2 * (i : ℂ))) * y i 1 =
          (Polynomial.X - Polynomial.C ((i : ℂ) * α) + Polynomial.C (2 * (i : ℂ))) * y 0 1 -
            (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
              (y 0 1).comp (Polynomial.X - Polynomial.C (i : ℂ)) at heq
        rw [hyi1_eq, hy01_eq] at heq
        have hexp := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) heq
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C] at hexp
        have h2i : 2 * (i : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hi)
        have ha0 : (y i 1).coeff 0 = γ 1 - (i : ℂ) * α * β 1 := by
          apply mul_left_cancel₀ h2i
          linear_combination hexp
        rw [← wMinusY_apply (φ := φ) (lam := lam)]
        change y i 1 =
          Polynomial.C (β 1) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) + Polynomial.C (γ 1)
        rw [hyi1_eq, ha0]
        simp only [Polynomial.C_sub, Polynomial.C_mul]
        ring
    | succ k =>
      let c : ℂ := γ (k + 1) / ((k + 1 : ℕ) : ℂ)
      have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hy_shift : ∀ i : ℤ, y i (k + 2) = y 0 (k + 2) + Polynomial.C ((i : ℂ) * c) := by
        intro i
        have h := L0_m_Li_0 φ lam α hlam hVir i (k + 1)
        change (Polynomial.X - Polynomial.C ((i : ℂ) * α)) * y 0 (k + 1) -
            (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
              (y 0 (k + 1)).comp (Polynomial.X - Polynomial.C (i : ℂ)) -
            Polynomial.C ((k + 1 : ℕ) : ℂ) * y 0 (k + 2) =
          Polynomial.C (i : ℂ) * y i (k + 1) -
            Polynomial.C ((k + 1 : ℕ) : ℂ) * y i (k + 2) at h
        have ih0 :
            y 0 (k + 1) = Polynomial.C (β (k + 1)) * Polynomial.X + Polynomial.C (γ (k + 1)) := by
          simpa [y] using ih 0
        have ih_i :
            y i (k + 1) =
              Polynomial.C (β (k + 1)) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) +
                Polynomial.C (γ (k + 1)) := by
          simpa [y] using ih i
        rw [ih0, ih_i] at h
        simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
          Polynomial.X_comp] at h
        have hmul_eq : Polynomial.C ((k + 1 : ℕ) : ℂ) * y i (k + 2) =
            Polynomial.C ((k + 1 : ℕ) : ℂ) *
              (y 0 (k + 2) + Polynomial.C ((i : ℂ) * c)) := by
          have hc_eq : ((k + 1 : ℕ) : ℂ) * c = γ (k + 1) := mul_div_cancel₀ _ hk_ne
          rw [mul_add, ← map_mul, show ((k + 1 : ℕ) : ℂ) * ((i : ℂ) * c) =
            (i : ℂ) * (((k + 1 : ℕ) : ℂ) * c) by ring, hc_eq, map_mul]
          linear_combination h
        have hC_ne : (Polynomial.C ((k + 1 : ℕ) : ℂ) : Polynomial ℂ) ≠ 0 :=
          Polynomial.C_ne_zero.mpr hk_ne
        exact mul_left_cancel₀ hC_ne hmul_eq
      let P : Polynomial ℂ := y 0 (k + 2)
      have hshift_eq : ∀ i j : ℤ,
          shiftOp α P i j + Polynomial.C (2 * (i : ℂ) * (j : ℂ) * c) = 0 := by
        intro i j
        have h := add_eqa_m φ lam α hlam hVir i j (k + 2)
        change (Polynomial.X + Polynomial.C ((j : ℂ) * α)) *
            (y j (k + 2)).comp (Polynomial.X + Polynomial.C (j : ℂ)) -
          Polynomial.C ((i : ℂ) * α) * y j (k + 2) -
          (Polynomial.X - Polynomial.C (((i - j : ℤ) : ℂ) * α)) *
            (y j (k + 2)).comp (Polynomial.X - Polynomial.C ((i - j : ℤ) : ℂ)) +
          Polynomial.C (2 * (j : ℂ)) * y i (k + 2) =
          (Polynomial.X - Polynomial.C ((i : ℂ) * α) + Polynomial.C (2 * (j : ℂ))) * y 0 (k + 2) -
            (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
              (y 0 (k + 2)).comp (Polynomial.X - Polynomial.C (i : ℂ)) at h
        rw [hy_shift j, hy_shift i] at h
        simp only [Polynomial.add_comp, Polynomial.C_comp] at h
        dsimp [shiftOp, P]
        push_cast at h ⊢
        simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_ofNat] at h ⊢
        linear_combination h
      have hP_deg : P.natDegree ≤ 1 := by
        by_contra hP
        push Not at hP
        let D : ℕ := P.natDegree
        have hD2 : 2 ≤ D := hP
        have hP_ne : P ≠ 0 := by
          intro h0
          have hd : D = 0 := by simp [D, h0]
          omega
        let aD : ℂ := P.coeff D
        have haD_ne : aD ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
        have h1 : ((D : ℂ) - 1 + 2 * α) * aD = 0 := by
          have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff (D - 1)) (hshift_eq 1 1)
          have hd1 : D - 1 ≠ 0 := by omega
          simp only [Polynomial.coeff_add, Polynomial.coeff_C, hd1, ↓reduceIte,
            add_zero, Polynomial.coeff_zero] at h0
          have hs := coeff_shiftOp_sub_one α P 1 1 le_rfl (by omega)
          rw [h0] at hs
          have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h11 : ((1 : ℤ) : ℂ) = 1 := Int.cast_one
          rw [h11, mul_one, mul_one] at hs
          exact mul_left_cancel₀ hD0 (by linear_combination -hs)
        have h2 : ((D : ℂ) - 2 + 3 * α) * aD = 0 := by
          have hsub : shiftOp α P 1 2 - 2 * shiftOp α P 1 1 = 0 := by
            have ha := hshift_eq 1 2
            have hb := hshift_eq 1 1
            push_cast at ha hb
            simp only [Polynomial.C_mul, Polynomial.C_ofNat, Polynomial.C_1] at ha hb
            linear_combination ha - 2 * hb
          have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff (D - 2)) hsub
          simp only [Polynomial.coeff_zero] at h0
          have hs := coeff_shiftOp_diff_sub_two α P le_rfl hD2
          rw [h0] at hs
          have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hDm1 : (D : ℂ) - 1 ≠ 0 := by
            intro h
            have h1' : (D : ℂ) = ((1 : ℕ) : ℂ) := by simpa using sub_eq_zero.mp h
            have : D = 1 := Nat.cast_inj.mp h1'
            omega
          exact mul_left_cancel₀ hD0 (mul_left_cancel₀ hDm1 (by linear_combination -hs))
        have hsum : ((D + 1 : ℕ) : ℂ) * aD = 0 := by
          push_cast
          linear_combination 3 * h1 - 2 * h2
        have hDp1 : ((D + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact haD_ne (mul_left_cancel₀ hDp1 (hsum.trans (mul_zero _).symm))
      have hP_lin : P = Polynomial.C (γ (k + 2)) + Polynomial.C (β (k + 2)) * Polynomial.X :=
        eq_linear_of_natDegree_le_one hP_deg
      have hc_val : c = -(α * β (k + 2)) := by
        have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) (hshift_eq 1 1)
        dsimp [shiftOp] at h0
        rw [hP_lin] at h0
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at h0
        push_cast at h0
        linear_combination h0 / 2
      intro i
      rw [← wMinusY_apply (φ := φ) (lam := lam)]
      change y i (k + 2) = _
      rw [hy_shift i]
      change P + Polynomial.C ((i : ℂ) * c) = _
      rw [hP_lin, hc_val]
      simp only [Polynomial.C_mul, Polynomial.C_neg]
      ring

/-! ### Claim 4.5: Closed-form formulas for $\beta_m$ and $\gamma_m$ -/

/-- For sequences $(\beta_m)_{m \ge 0}$ and $(\gamma_m)_{m \ge 0}$ with $\beta_0 = 1$,
$\gamma_0 = 0$, and $Y_{i,m}(t) = \beta_m(t - i\alpha) + \gamma_m$, we have $\beta_m = \beta_1^m$
and $\gamma_m = -m\alpha\beta_1^{m+1}$ for all $m \in \mathbb{N}$. -/
theorem claim_4_5
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule WMinus M] [LieModule ℂ WMinus M]
    (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ) (hlam : lam ≠ 0)
    (hVir : ∀ (i : ℤ) (k : ℕ),
      φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
        Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (β γ : ℕ → ℂ) (h0 : β 0 = 1) (hg0 : γ 0 = 0)
    (h44 : ∀ (m : ℕ) (i : ℤ),
      lam ^ (-i) • φ ⁅WAlg.gen .minus i m, φ.symm 1⁆ =
        Polynomial.C (β m) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) + Polynomial.C (γ m)) :
    (∀ m : ℕ, β m = (β 1) ^ m) ∧ (∀ m : ℕ, γ m = -(m : ℂ) * α * (β 1) ^ (m + 1)) := by
  have hy0 : ∀ m : ℕ,
      wMinusY φ lam 0 m = Polynomial.C (β m) * Polynomial.X + Polynomial.C (γ m) := by
    intro m
    simpa using h44 m 0
  have hy1 : ∀ m : ℕ,
      wMinusY φ lam 1 m =
        Polynomial.C (β m) * (Polynomial.X - Polynomial.C α) + Polynomial.C (γ m) := by
    intro m
    simpa using h44 m 1
  have hβ : ∀ m : ℕ, β m = (β 1) ^ m := by
    refine sequence_problem β h0 fun m n ↦ ?_
    have hbr := action_bracket_eq φ (WAlg.gen .minus 0 m) (WAlg.gen .minus 1 n) 1
    have hgen : ⁅WAlg.gen .minus 0 m, WAlg.gen .minus 1 n⁆ =
        WAlg.gen .minus 1 (m + n) + ((n : ℂ) - m) • WAlg.gen .minus 1 (m + n + 1) := by
      rw [WAlg.bracket_wMinus_gen]
      have h1 : ((1 - 0 : ℤ) : ℂ) = 1 := by norm_num
      have h2 : -((m - n : ℤ) : ℂ) = (n : ℂ) - m := by push_cast; ring
      rw [zero_add, h1, one_smul, sub_eq_add_neg, ← neg_smul, h2]
    have hrhs :
        lam ^ (-1 : ℤ) • φ ⁅⁅WAlg.gen .minus 0 m, WAlg.gen .minus 1 n⁆, φ.symm 1⁆ =
          wMinusY φ lam 1 (m + n) + ((n : ℂ) - m) • wMinusY φ lam 1 (m + n + 1) := by
      rw [hgen, add_lie, smul_lie, map_add, map_smul, smul_add, smul_comm (lam ^ (-1 : ℤ)),
        ← wMinusY_apply, ← wMinusY_apply]
    have hp : Polynomial.C (lam ^ (-1 : ℤ)) * Polynomial.C (lam ^ (1 : ℤ)) = 1 := by
      rw [← map_mul, ← zpow_add₀ hlam, neg_add_cancel, zpow_zero, map_one]
    have hsmul : ∀ (c : ℂ) (q : Polynomial ℂ), c • q = Polynomial.C c * q :=
      fun c _ ↦ Polynomial.smul_eq_C_mul c
    have hterm1 :
        lam ^ (-1 : ℤ) •
            φ ⁅WAlg.gen .minus 0 m, φ.symm (φ ⁅WAlg.gen .minus 1 n, φ.symm 1⁆)⁆ =
          Polynomial.C (β n) *
              (Polynomial.X * wMinusY φ lam 0 m -
                Polynomial.C (m : ℂ) * wMinusY φ lam 0 (m + 1)) +
            Polynomial.C (γ n - α * β n) * wMinusY φ lam 0 m := by
      rw [action_one_eq_C_mul_wMinusY φ lam hlam 1 n, hy1 n]
      have hlin : Polynomial.C (lam ^ (1 : ℤ)) *
          (Polynomial.C (β n) * (Polynomial.X - Polynomial.C α) + Polynomial.C (γ n)) =
          (lam ^ (1 : ℤ) * β n) • Polynomial.X +
            (lam ^ (1 : ℤ) * (γ n - α * β n)) • (1 : Polynomial ℂ) := by
        simp only [Polynomial.smul_eq_C_mul, map_mul, map_sub]
        ring
      rw [hlin, map_add, map_smul, map_smul, lie_add, lie_smul, lie_smul, map_add, map_smul,
        map_smul, action_X_eq_C_mul_wMinusY φ lam α hlam hVir 0 m,
        action_one_eq_C_mul_wMinusY φ lam hlam 0 m]
      rw [hsmul (lam ^ (-1 : ℤ)), hsmul (lam ^ (1 : ℤ) * β n),
        hsmul (lam ^ (1 : ℤ) * (γ n - α * β n))]
      simp only [Int.cast_zero, map_zero, sub_zero, zpow_zero, map_one, one_mul, map_mul]
      calc
        Polynomial.C (lam ^ (-1 : ℤ)) *
            (Polynomial.C (lam ^ (1 : ℤ)) * Polynomial.C (β n) *
              (Polynomial.X * wMinusY φ lam 0 m -
                Polynomial.C (m : ℂ) * wMinusY φ lam 0 (m + 1)) +
            Polynomial.C (lam ^ (1 : ℤ)) * Polynomial.C (γ n - α * β n) * wMinusY φ lam 0 m)
          = (Polynomial.C (lam ^ (-1 : ℤ)) * Polynomial.C (lam ^ (1 : ℤ))) *
              (Polynomial.C (β n) *
                (Polynomial.X * wMinusY φ lam 0 m -
                  Polynomial.C (m : ℂ) * wMinusY φ lam 0 (m + 1)) +
              Polynomial.C (γ n - α * β n) * wMinusY φ lam 0 m) := by ring
        _ = _ := by rw [hp, one_mul]
    have hterm2 :
        lam ^ (-1 : ℤ) •
            φ ⁅WAlg.gen .minus 1 n, φ.symm (φ ⁅WAlg.gen .minus 0 m, φ.symm 1⁆)⁆ =
          Polynomial.C (β m) *
              ((Polynomial.X - 1) * wMinusY φ lam 1 n -
                Polynomial.C (n : ℂ) * wMinusY φ lam 1 (n + 1)) +
            Polynomial.C (γ m) * wMinusY φ lam 1 n := by
      rw [action_one_eq_C_mul_wMinusY φ lam hlam 0 m, hy0 m]
      have hlin : Polynomial.C (lam ^ (0 : ℤ)) *
          (Polynomial.C (β m) * Polynomial.X + Polynomial.C (γ m)) =
          (β m) • Polynomial.X + (γ m) • (1 : Polynomial ℂ) := by
        simp only [Polynomial.smul_eq_C_mul, zpow_zero, map_one, one_mul, mul_one]
      rw [hlin, map_add, map_smul, map_smul, lie_add, lie_smul, lie_smul, map_add, map_smul,
        map_smul, action_X_eq_C_mul_wMinusY φ lam α hlam hVir 1 n,
        action_one_eq_C_mul_wMinusY φ lam hlam 1 n]
      rw [hsmul (lam ^ (-1 : ℤ)), hsmul (β m), hsmul (γ m)]
      simp only [Int.cast_one, map_one]
      calc
        Polynomial.C (lam ^ (-1 : ℤ)) *
            (Polynomial.C (β m) *
              (Polynomial.C (lam ^ (1 : ℤ)) *
                ((Polynomial.X - 1) * wMinusY φ lam 1 n -
                  Polynomial.C (n : ℂ) * wMinusY φ lam 1 (n + 1))) +
            Polynomial.C (γ m) * (Polynomial.C (lam ^ (1 : ℤ)) * wMinusY φ lam 1 n))
          = (Polynomial.C (lam ^ (-1 : ℤ)) * Polynomial.C (lam ^ (1 : ℤ))) *
              (Polynomial.C (β m) *
                ((Polynomial.X - 1) * wMinusY φ lam 1 n -
                  Polynomial.C (n : ℂ) * wMinusY φ lam 1 (n + 1)) +
              Polynomial.C (γ m) * wMinusY φ lam 1 n) := by ring
        _ = _ := by rw [hp, one_mul]
    have hlhs := congrArg (fun p : Polynomial ℂ ↦ lam ^ (-1 : ℤ) • p) hbr
    simp only [smul_sub, hterm1, hterm2, hrhs, hy0, hy1, Polynomial.smul_eq_C_mul] at hlhs
    have hc1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) hlhs
    have hleft_poly :
        Polynomial.C (β n) *
            (Polynomial.X * (Polynomial.C (β m) * Polynomial.X + Polynomial.C (γ m)) -
              Polynomial.C (m : ℂ) *
                (Polynomial.C (β (m + 1)) * Polynomial.X + Polynomial.C (γ (m + 1)))) +
          Polynomial.C (γ n - α * β n) *
            (Polynomial.C (β m) * Polynomial.X + Polynomial.C (γ m)) -
        (Polynomial.C (β m) *
            ((Polynomial.X - 1) * (Polynomial.C (β n) * (Polynomial.X - Polynomial.C α) +
                Polynomial.C (γ n)) -
              Polynomial.C (n : ℂ) * (Polynomial.C (β (n + 1)) * (Polynomial.X - Polynomial.C α) +
                Polynomial.C (γ (n + 1)))) +
          Polynomial.C (γ m) *
            (Polynomial.C (β n) * (Polynomial.X - Polynomial.C α) + Polynomial.C (γ n))) =
          Polynomial.C (-(m : ℂ) * β n * γ (m + 1) + (γ n - α * β n) * γ m -
            β m * (α * β n - γ n + (n : ℂ) * α * β (n + 1) - (n : ℂ) * γ (n + 1)) -
            γ m * (γ n - α * β n)) +
          Polynomial.C (β n * β m + (n : ℂ) * β m * β (n + 1) -
            (m : ℂ) * β n * β (m + 1)) * Polynomial.X := by
      simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg]
      ring
    have hright_poly :
        Polynomial.C (β (m + n)) * (Polynomial.X - Polynomial.C α) + Polynomial.C (γ (m + n)) +
          Polynomial.C ((n : ℂ) - m) *
            (Polynomial.C (β (m + n + 1)) * (Polynomial.X - Polynomial.C α) +
              Polynomial.C (γ (m + n + 1))) =
          Polynomial.C (γ (m + n) - α * β (m + n) +
            ((n : ℂ) - m) * (γ (m + n + 1) - α * β (m + n + 1))) +
          Polynomial.C (β (m + n) + ((n : ℂ) - m) * β (m + n + 1)) * Polynomial.X := by
      simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_mul]
      ring
    rw [hleft_poly, hright_poly] at hc1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, one_ne_zero, ↓reduceIte, mul_one, zero_add] at hc1
    exact hc1
  refine ⟨hβ, fun m ↦ ?_⟩
  cases m with
  | zero => simp [hg0]
  | succ m =>
    have h := L0_m_Li_0 φ lam α hlam hVir 1 (m + 1)
    simp only [hy0, hy1] at h
    have hc0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C] at hc0
    push_cast at hc0
    have hγ_eq : γ (m + 1) = -((m + 1 : ℕ) : ℂ) * α * β (m + 2) := by
      push_cast
      linear_combination -hc0
    rw [hγ_eq, hβ (m + 2)]

end Papers.arxiv_2403_04213
