module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittoria Bonanzinga, Shalom Eliahou, "On
   the Gotzmann threshold of monomials", arXiv:2403.09497, https://arxiv.org/abs/2403.09497,
   DOI: https://doi.org/10.1007/s10801-025-01475-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09497.ZMinStep

/-!
# The Polynomials `h(t)`, `k(t)` and the Threshold Formula `τ_n(u₀)`

This module formalizes Sections 4.4–4.5 of V. Bonanzinga and S. Eliahou, *"On the Gotzmann
threshold of monomials"* (`arXiv:2403.09497`), on top of `Papers.arxiv_2403_09497.ZMinStep`.

## Main results

* Section 4.4 (the polynomials `h(t)` and `k(t)` and main threshold theorems):
  * Discrete derivatives: `fFun_succ`, `hFun_succ`, `kFun_succ`, `fFun_sub_hFun_eq_const`,
    `kFun_eq_add_of_le`.
  * Interpolating rational polynomials: `hPoly`, `kPoly`, `hPoly_def`, `kPoly_def`, `hPoly_eval`,
    `kPoly_eval`, `hPoly_natDegree_le`, `hPoly_natDegree_eq_of_pos`, `kPoly_natDegree`,
    `kPoly_leadingCoeff`, `fPoly_sub_hPoly_eval`.
  * Main threshold characterizations: `hFun_le_fFun_of_isGotzmann`, `isGotzmann_snoc_of_le_kFun`,
    `fFun_sub_hFun_nonneg`, `isGotzmann_snoc_iff_nat`, `isGotzmann_snoc_iff_poly`,
    `tildeMonomial_last_eq_zero_of_isGotzmann_snoc_zero`, `tau_eq_poly_eval_zero`,
    `threshold_snoc_zero_eq_of_zExists`, `threshold_snoc_zero_eq_int_of_zExists`.
* Section 4.5 (running example `n = 5`, `u₀ = x_2^2 x_4`):
  * `example_x2_sq_x4_mg0`, `example_x2_sq_x4_fFun`, `example_x2_sq_x4_wTarget`,
    `example_x2_sq_x4_zMin`, `example_x2_sq_x4_hFun_kFun`, `example_x2_sq_x4_threshold`.

## Source correspondence

* `main.tex`:
  * Proposition `\label{prop Delta f}` (`lines 863–896`): `fFun_succ`, `hFun_succ`,
    `fFun_sub_hFun_eq_const`.
  * Corollary (`lines 898–901`): `kFun_succ`, `kFun_eq_add_of_le`, `hPoly`, `kPoly`,
    `hPoly_eval`, `kPoly_eval`, `hPoly_natDegree_le`, `hPoly_natDegree_eq_of_pos`,
    `kPoly_natDegree`, `kPoly_leadingCoeff`.
  * Theorem `\label{thm k(t)}` (`lines 909–979`): `hFun_le_fFun_of_isGotzmann`,
    `isGotzmann_snoc_of_le_kFun`, `isGotzmann_snoc_iff_nat`, `isGotzmann_snoc_iff_poly`.
  * Theorem `\label{thm tau(u0)}` (`lines 982–1011`):
    `tildeMonomial_last_eq_zero_of_isGotzmann_snoc_zero`, `tau_eq_poly_eval_zero`,
    `threshold_snoc_zero_eq_of_zExists`, `threshold_snoc_zero_eq_int_of_zExists`.
  * Section 4.5 (`lines 1015–1073`): `example_x2_sq_x4_mg0`, `example_x2_sq_x4_fFun`,
    `example_x2_sq_x4_wTarget`, `example_x2_sq_x4_zMin`, `example_x2_sq_x4_hFun_kFun`,
    `example_x2_sq_x4_threshold`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_09497

open Finset MvPolynomial PaperLib.MvPolynomial

/-! ### 1. Discrete derivatives and the polynomials `hPoly`, `kPoly` -/

/-- Discrete forward difference of `fFun u₀`: `fFun u₀ (t + 1) = fFun u₀ t + (wTarget u₀ t).degree`.
-/
theorem fFun_succ {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    fFun u₀ (t + 1) = fFun u₀ t + (wTarget u₀ t).degree := by
  rw [fFun_def, target_def, ← finsuppSnoc_add_single_last, mg_add_last, ← target_def,
    target_eq_snoc_wTarget_fFun, sigma_snoc, finsuppSnoc_last]

/-- Discrete forward difference of `hFun u₀` whenever `zExists u₀ t` holds. -/
theorem hFun_succ {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (hz : zExists u₀ t) :
    hFun u₀ (t + 1) = hFun u₀ t + (wTarget u₀ t).degree := by
  rw [hFun_def, (zMin_succ hz).2, ← finsuppSnoc_add_single_last,
    lexCost_add_single_last (zMin_degree hz) (toLex_le_zMin hz), lexCost_zMin_eq_snoc hz,
    sigma_snoc, finsuppSnoc_last]

/-- Discrete forward difference of `kFun u₀` whenever `zExists u₀ t` holds. -/
theorem kFun_succ {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (hz : zExists u₀ t) :
    kFun u₀ (t + 1) = kFun u₀ t + 1 := by
  rw [kFun_def, (zMin_succ hz).2, Finsupp.add_apply, Finsupp.single_eq_same, kFun_def]

private lemma zExists_and_fFun_sub_hFun_add {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t₁ : ℕ}
    (hz : zExists u₀ t₁) (d : ℕ) :
    zExists u₀ (t₁ + d) ∧
      (fFun u₀ (t₁ + d) : ℚ) - (hFun u₀ (t₁ + d) : ℚ) =
        (fFun u₀ t₁ : ℚ) - (hFun u₀ t₁ : ℚ) := by
  induction d with
  | zero => exact ⟨hz, rfl⟩
  | succ d ih =>
    rcases ih with ⟨hz_d, hconst⟩
    refine ⟨(zMin_succ hz_d).1, ?_⟩
    have hf := congrArg (Nat.cast (R := ℚ)) (fFun_succ u₀ (t₁ + d))
    have hh := congrArg (Nat.cast (R := ℚ)) (hFun_succ hz_d)
    push_cast at hf hh
    change ((fFun u₀ (t₁ + d + 1) : ℚ) - (hFun u₀ (t₁ + d + 1) : ℚ)) = _
    linarith

/-- For `zExists u₀ t₁` and `t₁ ≤ t₂`, the difference `fFun u₀ t - hFun u₀ t` in `ℚ` is
constant. -/
theorem fFun_sub_hFun_eq_const {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t₁ t₂ : ℕ}
    (hz : zExists u₀ t₁) (hle : t₁ ≤ t₂) :
    (fFun u₀ t₂ : ℚ) - (hFun u₀ t₂ : ℚ) = (fFun u₀ t₁ : ℚ) - (hFun u₀ t₁ : ℚ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (zExists_and_fFun_sub_hFun_add hz d).2

/-- For `zExists u₀ t₁` and `t₁ ≤ t₂`, `kFun u₀ t₂ = kFun u₀ t₁ + (t₂ - t₁)`. -/
theorem kFun_eq_add_of_le {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t₁ t₂ : ℕ}
    (hz : zExists u₀ t₁) (hle : t₁ ≤ t₂) :
    kFun u₀ t₂ = kFun u₀ t₁ + (t₂ - t₁) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hz_d : zExists u₀ (t₁ + d) := (zExists_and_fFun_sub_hFun_add hz d).1
    rw [← add_assoc, kFun_succ hz_d, ih, add_assoc]

/-- The rational polynomial `hPoly u₀ ∈ ℚ[X]` interpolating `t ↦ (hFun u₀ t : ℚ)` for
`t ≥ gotzmannThreshold u₀`. -/
noncomputable def hPoly {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) : Polynomial ℚ :=
  fPoly u₀ -
    Polynomial.C ((fFun u₀ (gotzmannThreshold u₀) : ℚ) - (hFun u₀ (gotzmannThreshold u₀) : ℚ))

/-- Definitional expansion of `hPoly`. -/
theorem hPoly_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) :
    hPoly u₀ =
      fPoly u₀ -
        Polynomial.C
          ((fFun u₀ (gotzmannThreshold u₀) : ℚ) - (hFun u₀ (gotzmannThreshold u₀) : ℚ)) := by
  rw [hPoly]

/-- The linear monic polynomial `kPoly u₀ ∈ ℚ[X]` interpolating `t ↦ (kFun u₀ t : ℚ)` for
`t ≥ gotzmannThreshold u₀`. -/
noncomputable def kPoly {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) : Polynomial ℚ :=
  Polynomial.X +
    Polynomial.C ((kFun u₀ (gotzmannThreshold u₀) : ℚ) - (gotzmannThreshold u₀ : ℚ))

/-- Definitional expansion of `kPoly`. -/
theorem kPoly_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) :
    kPoly u₀ =
      Polynomial.X +
        Polynomial.C ((kFun u₀ (gotzmannThreshold u₀) : ℚ) - (gotzmannThreshold u₀ : ℚ)) := by
  rw [kPoly]

/-- For every `t ≥ gotzmannThreshold u₀`, `(hFun u₀ t : ℚ) = (hPoly u₀).eval (t : ℚ)`. -/
theorem hPoly_eval {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (ht : gotzmannThreshold u₀ ≤ t) :
    (hFun u₀ t : ℚ) = (hPoly u₀).eval (t : ℚ) := by
  rw [hPoly_def, Polynomial.eval_sub, Polynomial.eval_C, ← fPoly_eval u₀ t]
  have hconst := fFun_sub_hFun_eq_const (zExists_of_ge_threshold (u₀ := u₀) le_rfl) ht
  linarith

/-- For every `t ≥ gotzmannThreshold u₀`, `(kFun u₀ t : ℚ) = (kPoly u₀).eval (t : ℚ)`. -/
theorem kPoly_eval {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (ht : gotzmannThreshold u₀ ≤ t) :
    (kFun u₀ t : ℚ) = (kPoly u₀).eval (t : ℚ) := by
  rw [kPoly_def, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    kFun_eq_add_of_le (zExists_of_ge_threshold (u₀ := u₀) le_rfl) ht]
  have hcast : ((t - gotzmannThreshold u₀ : ℕ) : ℚ) = (t : ℚ) - (gotzmannThreshold u₀ : ℚ) :=
    Nat.cast_sub ht
  push_cast
  rw [hcast]
  ring

/-- The degree of `hPoly u₀` is at most `n`. -/
theorem hPoly_natDegree_le {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) : (hPoly u₀).natDegree ≤ n := by
  rw [hPoly_def, Polynomial.natDegree_sub_C]
  exact fPoly_natDegree_le u₀

/-- Whenever `1 ≤ (fPoly u₀).natDegree`, `(hPoly u₀).natDegree = (fPoly u₀).natDegree`. -/
theorem hPoly_natDegree_eq_of_pos {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ}
    (hf : 1 ≤ (fPoly u₀).natDegree) :
    (hPoly u₀).natDegree = (fPoly u₀).natDegree := by
  rw [hPoly_def]
  refine Polynomial.natDegree_sub_eq_left_of_natDegree_lt ?_
  rw [Polynomial.natDegree_C]
  exact hf

/-- The polynomial `kPoly u₀` has degree `1`. -/
theorem kPoly_natDegree {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) : (kPoly u₀).natDegree = 1 := by
  rw [kPoly_def, Polynomial.natDegree_X_add_C]

/-- The polynomial `kPoly u₀` is monic (`leadingCoeff = 1`). -/
theorem kPoly_leadingCoeff {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) : (kPoly u₀).leadingCoeff = 1 := by
  rw [kPoly_def]
  exact (Polynomial.monic_X_add_C _).leadingCoeff

/-- The difference `(fPoly u₀).eval x - (hPoly u₀).eval x` is constant for all `x : ℚ`. -/
theorem fPoly_sub_hPoly_eval {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (x : ℚ) :
    (fPoly u₀).eval x - (hPoly u₀).eval x =
      (fFun u₀ (gotzmannThreshold u₀) : ℚ) - (hFun u₀ (gotzmannThreshold u₀) : ℚ) := by
  rw [hPoly_def, Polynomial.eval_sub, Polynomial.eval_C]
  ring

/-! ### 2. Main threshold theorems `thm k(t)` and `thm tau(u0)` -/

private lemma lexCost_zMin_tildeMonomial_of_isGotzmann (K : Type*) [Field K] {n : ℕ}
    {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (h : IsGotzmannMonomial K (finsuppSnoc u₀ t)) :
    zExists u₀ t ∧ hFun u₀ t ≤ fFun u₀ t ∧
      toLex (zMin u₀ t) ≤ toLex (tildeMonomial (finsuppSnoc u₀ t)) ∧
      lexCost (zMin u₀ t) (tildeMonomial (finsuppSnoc u₀ t)) =
        Finsupp.single (Fin.last (n + 1)) (fFun u₀ t - hFun u₀ t) := by
  let u := finsuppSnoc u₀ t
  let v := tildeMonomial u
  have hmc : target u₀ t = lexCost u v := by
    rw [target_def, (thm_VB K u).mp h, mcMonomial_def]
  have hv_mem : v ∈ zCand u₀ t := by
    refine mem_zCand.mpr ⟨degree_tildeMonomial u, toLex_le_tildeMonomial u, ?_⟩
    rw [← hmc, wTarget_def]
  have hz : zExists u₀ t := zExists_def u₀ t |>.mpr ⟨v, hv_mem⟩
  have hzv : toLex (zMin u₀ t) ≤ toLex v := zMin_le_of_mem_zCand hv_mem
  have hadd : lexCost u v = lexCost u (zMin u₀ t) + lexCost (zMin u₀ t) v :=
    lexCost_add_of_le (zMin_degree hz).symm
      ((zMin_degree hz).trans (degree_tildeMonomial u).symm) (toLex_le_zMin hz) hzv
  rw [← hmc, target_eq_snoc_wTarget_fFun, lexCost_zMin_eq_snoc hz] at hadd
  have hlast := DFunLike.congr_fun hadd (Fin.last (n + 1))
  simp only [finsuppSnoc_last, Finsupp.add_apply] at hlast
  have hhf : hFun u₀ t ≤ fFun u₀ t := by omega
  have hcost : lexCost (zMin u₀ t) v =
      Finsupp.single (Fin.last (n + 1)) (fFun u₀ t - hFun u₀ t) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Finsupp.single_eq_same]; omega
    · have hj := DFunLike.congr_fun hadd j.castSucc
      simp only [finsuppSnoc_castSucc, Finsupp.add_apply] at hj
      rw [Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne]
      omega
  exact ⟨hz, hhf, hzv, hcost⟩

/-- If `finsuppSnoc u₀ t` is a Gotzmann monomial over `K`, then `zExists u₀ t`, `hFun u₀ t ≤
fFun u₀ t`, and `fFun u₀ t - hFun u₀ t ≤ kFun u₀ t`. -/
theorem hFun_le_fFun_of_isGotzmann {K : Type*} [Field K] {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (h : IsGotzmannMonomial K (finsuppSnoc u₀ t)) :
    zExists u₀ t ∧ hFun u₀ t ≤ fFun u₀ t ∧ fFun u₀ t - hFun u₀ t ≤ kFun u₀ t := by
  obtain ⟨hz, hhf, hzv, hcost⟩ := lexCost_zMin_tildeMonomial_of_isGotzmann K h
  have hdeg : (tildeMonomial (finsuppSnoc u₀ t)).degree = (zMin u₀ t).degree :=
    (degree_tildeMonomial _).trans (zMin_degree hz).symm
  have hk := (lexCost_eq_single_last_le hdeg hzv hcost).1
  rw [← kFun_def] at hk
  exact ⟨hz, hhf, hk⟩

/-- Sufficient condition for `finsuppSnoc u₀ t` to be Gotzmann over `K`: `zExists u₀ t`,
`hFun u₀ t ≤ fFun u₀ t`, and `fFun u₀ t - hFun u₀ t ≤ kFun u₀ t`. -/
theorem isGotzmann_snoc_of_le_kFun (K : Type*) [Field K] {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (hz : zExists u₀ t) (hhf : hFun u₀ t ≤ fFun u₀ t)
    (hfk : fFun u₀ t - hFun u₀ t ≤ kFun u₀ t) :
    IsGotzmannMonomial K (finsuppSnoc u₀ t) := by
  rw [kFun_def] at hfk
  obtain ⟨v₁, hv₁_deg, hv₁_lex, hv₁_cost⟩ :=
    (lemma_power_le (zMin u₀ t) (fFun u₀ t - hFun u₀ t)).mpr hfk
  refine (cor_equiv_gotzmann K (finsuppSnoc u₀ t)).mpr
    ⟨v₁, hv₁_deg.trans (zMin_degree hz), le_trans (toLex_le_zMin hz) hv₁_lex, ?_⟩
  have hadd := lexCost_add_of_le (zMin_degree hz).symm hv₁_deg.symm
    (toLex_le_zMin hz) hv₁_lex
  rw [hadd, lexCost_zMin_eq_snoc hz, hv₁_cost, finsuppSnoc_add_single_last,
    Nat.add_sub_cancel' hhf, ← target_eq_snoc_wTarget_fFun, target_def]

/-- At `t₀ = gotzmannThreshold u₀`, we always have `hFun u₀ t₀ ≤ fFun u₀ t₀`. -/
theorem fFun_sub_hFun_nonneg {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) :
    hFun u₀ (gotzmannThreshold u₀) ≤ fFun u₀ (gotzmannThreshold u₀) := by
  let t₀ := gotzmannThreshold u₀
  let T := max t₀ (gotzmannThreshold (finsuppSnoc u₀ 0))
  have hgotz : IsGotzmannMonomial ℚ (finsuppSnoc u₀ T) := by
    have hsnoc : finsuppSnoc u₀ T = finsuppSnoc u₀ 0 + Finsupp.single (Fin.last (n + 1)) T := by
      rw [finsuppSnoc_add_single_last, zero_add]
    rw [hsnoc]
    exact (isGotzmannMonomial_add_single_last_iff_le ℚ (finsuppSnoc u₀ 0) T).mpr (le_max_right _ _)
  have hT_le := (hFun_le_fFun_of_isGotzmann hgotz).2.1
  have hconst := fFun_sub_hFun_eq_const (zExists_of_ge_threshold (u₀ := u₀) le_rfl)
    (le_max_left t₀ (gotzmannThreshold (finsuppSnoc u₀ 0)))
  have hT_q : (hFun u₀ T : ℚ) ≤ (fFun u₀ T : ℚ) := Nat.cast_le.mpr hT_le
  have ht₀_q : (hFun u₀ t₀ : ℚ) ≤ (fFun u₀ t₀ : ℚ) := by linarith
  exact Nat.cast_le.mp ht₀_q

/-- Natural-number Gotzmann threshold criterion for `t ≥ gotzmannThreshold u₀`. -/
theorem isGotzmann_snoc_iff_nat (K : Type*) [Field K] {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (ht : gotzmannThreshold u₀ ≤ t) :
    IsGotzmannMonomial K (finsuppSnoc u₀ t) ↔ fFun u₀ t - hFun u₀ t ≤ kFun u₀ t := by
  constructor
  · intro h
    exact (hFun_le_fFun_of_isGotzmann h).2.2
  · intro hfk
    have hconst := fFun_sub_hFun_eq_const (zExists_of_ge_threshold (u₀ := u₀) le_rfl) ht
    have hbase : (hFun u₀ (gotzmannThreshold u₀) : ℚ) ≤ (fFun u₀ (gotzmannThreshold u₀) : ℚ) :=
      Nat.cast_le.mpr (fFun_sub_hFun_nonneg u₀)
    have hhf_q : (hFun u₀ t : ℚ) ≤ (fFun u₀ t : ℚ) := by linarith
    have hhf : hFun u₀ t ≤ fFun u₀ t := Nat.cast_le.mp hhf_q
    exact isGotzmann_snoc_of_le_kFun K (zExists_of_ge_threshold ht) hhf hfk

/-- Polynomial characterization of Gotzmann monomials `u₀ x_{n+2}^t`: `finsuppSnoc u₀ t` is
Gotzmann over `K` if and only if `(fPoly u₀).eval t - (hPoly u₀).eval t ≤ (kPoly u₀).eval t`. -/
theorem isGotzmann_snoc_iff_poly (K : Type*) [Field K] {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ)
    (t : ℕ) :
    IsGotzmannMonomial K (finsuppSnoc u₀ t) ↔
      (fPoly u₀).eval (t : ℚ) - (hPoly u₀).eval (t : ℚ) ≤ (kPoly u₀).eval (t : ℚ) := by
  by_cases ht : gotzmannThreshold u₀ ≤ t
  · rw [isGotzmann_snoc_iff_nat K ht, fPoly_sub_hPoly_eval]
    have hconst := fFun_sub_hFun_eq_const (zExists_of_ge_threshold (u₀ := u₀) le_rfl) ht
    have hbase : (hFun u₀ (gotzmannThreshold u₀) : ℚ) ≤ (fFun u₀ (gotzmannThreshold u₀) : ℚ) :=
      Nat.cast_le.mpr (fFun_sub_hFun_nonneg u₀)
    have hhf_q : (hFun u₀ t : ℚ) ≤ (fFun u₀ t : ℚ) := by linarith
    have hhf : hFun u₀ t ≤ fFun u₀ t := Nat.cast_le.mp hhf_q
    rw [← hconst, ← Nat.cast_sub hhf, ← kPoly_eval ht]
    exact Nat.cast_le.symm
  · have ht_lt : t < gotzmannThreshold u₀ := not_le.mp ht
    have hthr_pos : 1 ≤ gotzmannThreshold u₀ := by omega
    have hlhs : ¬ IsGotzmannMonomial K (finsuppSnoc u₀ t) := fun h ↦ by
      have hge := (zExists_iff_threshold_le u₀ t).mp (hFun_le_fFun_of_isGotzmann h).1
      omega
    have hk_zero : kFun u₀ (gotzmannThreshold u₀) = 0 := kFun_eq_zero_at_threshold hthr_pos
    have hrhs : ¬ ((fPoly u₀).eval (t : ℚ) - (hPoly u₀).eval (t : ℚ) ≤
        (kPoly u₀).eval (t : ℚ)) := by
      rw [fPoly_sub_hPoly_eval, kPoly_def, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, hk_zero, Nat.cast_zero]
      have hbase : (hFun u₀ (gotzmannThreshold u₀) : ℚ) ≤
          (fFun u₀ (gotzmannThreshold u₀) : ℚ) :=
        Nat.cast_le.mpr (fFun_sub_hFun_nonneg u₀)
      have ht_q : (t : ℚ) < (gotzmannThreshold u₀ : ℚ) := Nat.cast_lt.mpr ht_lt
      linarith
    exact ⟨fun h ↦ False.elim (hlhs h), fun h ↦ False.elim (hrhs h)⟩

private lemma prefixSum_last_eq_castSucc_add {n : ℕ} (w : Fin (n + 2) →₀ ℕ) :
    prefixSum w (Fin.last (n + 1)) =
      prefixSum w (Fin.last n).castSucc + w (Fin.last (n + 1)) := by
  simp only [prefixSum_apply]
  have hIic : Iic (Fin.last (n + 1)) =
      insert (Fin.last (n + 1)) (Iic (Fin.last n).castSucc) := by
    ext j
    simp only [mem_Iic, mem_insert]
    refine Fin.lastCases ?_ (fun a ↦ ?_) j
    · simp
    · simp [(Fin.castSucc_lt_last a).ne, Fin.le_last a, Fin.le_last]
  rw [hIic, sum_insert (by simp), add_comm]

/-- If `finsuppSnoc u₀ 0` is a Gotzmann monomial over `ℚ`, then `tildeMonomial (finsuppSnoc u₀ 0)`
has exponent `0` in `x_{n+2}`. -/
theorem tildeMonomial_last_eq_zero_of_isGotzmann_snoc_zero {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ}
    (h : IsGotzmannMonomial ℚ (finsuppSnoc u₀ 0)) :
    (tildeMonomial (finsuppSnoc u₀ 0)) (Fin.last (n + 1)) = 0 := by
  let u := finsuppSnoc u₀ 0
  let v := tildeMonomial u
  let lastIdx : Fin (n + 2) := Fin.last (n + 1)
  have hborel_last : ∀ w ∈ borelExpFinset u, w lastIdx = 0 := fun w hw ↦ by
    obtain ⟨hw_deg, hw_ps⟩ := mem_borelExpFinset.mp hw
    have hps_cast := hw_ps (Fin.last n).castSucc
    have hps_u : prefixSum u (Fin.last n).castSucc = u₀.degree := by
      have hlast : prefixSum u₀ (Fin.last n) = u₀.degree := by
        rw [show Fin.last n = ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ from rfl]
        exact prefixSum_last (Nat.succ_pos n) u₀
      rw [show u = finsuppSnoc u₀ 0 from rfl, prefixSum_finsuppSnoc, finsuppSnoc_castSucc, hlast]
    have hps_w : prefixSum w lastIdx = w.degree := by
      dsimp only [lastIdx]
      rw [show Fin.last (n + 1) = ⟨(n + 2) - 1, Nat.sub_lt (Nat.succ_pos (n + 1)) Nat.one_pos⟩
        from rfl]
      exact prefixSum_last (Nat.succ_pos (n + 1)) w
    have hsplit : prefixSum w lastIdx = prefixSum w (Fin.last n).castSucc + w lastIdx :=
      prefixSum_last_eq_castSucc_add w
    have hu_deg : u.degree = u₀.degree := by
      rw [show u = finsuppSnoc u₀ 0 from rfl, degree_snoc, zero_add]
    omega
  have hborel_card : #{w ∈ borelExpFinset u | lastVarIdx w = lastIdx} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw hlv
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [lastVarIdx_zero] at hlv
      have h0 : (0 : Fin (n + 2)).val = lastIdx.val := congrArg Fin.val hlv
      simp [lastIdx] at h0
    · have hpos := apply_lastVarIdx_pos hw0
      rw [hlv, hborel_last w hw] at hpos
      exact Nat.lt_irrefl 0 hpos
  have hmg : maxgenExp (gapsFinset u) = maxgenExp (cogapsFinset u) := by
    rw [← mgMonomial_def, ← mcMonomial_eq_maxgenExp_cogapsFinset]
    exact (thm_VB ℚ u).mp h
  have hfib : #{w ∈ gapsFinset u | lastVarIdx w = lastIdx} =
      #{w ∈ cogapsFinset u | lastVarIdx w = lastIdx} :=
    (maxgenExp_eq_iff.mp hmg) lastIdx
  have hsplit_card : ∀ S : Finset (Fin (n + 2) →₀ ℕ), S ⊆ lexUpperSeg u →
      #{w ∈ S | lastVarIdx w = lastIdx} +
        #{w ∈ lexUpperSeg u \ S | lastVarIdx w = lastIdx} =
      #{w ∈ lexUpperSeg u | lastVarIdx w = lastIdx} := fun S hS ↦ by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun w hw1 hw2 ↦
      (mem_sdiff.mp (mem_filter.mp hw2).1).2 (mem_filter.mp hw1).1)]
    congr 1
    ext w
    simp only [mem_union, mem_filter, mem_sdiff]
    constructor
    · rintro (⟨hwS, hj⟩ | ⟨⟨hwU, _⟩, hj⟩)
      · exact ⟨hS hwS, hj⟩
      · exact ⟨hwU, hj⟩
    · rintro ⟨hwU, hj⟩
      by_cases hwS : w ∈ S
      · exact Or.inl ⟨hwS, hj⟩
      · exact Or.inr ⟨⟨hwU, hwS⟩, hj⟩
  have hsub_v : lexUpperSeg v ⊆ lexUpperSeg u := fun z hz ↦ by
    obtain ⟨hz_deg, hz_le⟩ := mem_lexUpperSeg.mp hz
    exact mem_lexUpperSeg.mpr
      ⟨hz_deg.trans (degree_tildeMonomial u), le_trans (toLex_le_tildeMonomial u) hz_le⟩
  have h1 := hsplit_card (borelExpFinset u) (borelExpFinset_subset_lexUpperSeg u)
  have h2 := hsplit_card (lexUpperSeg v) hsub_v
  rw [← gapsFinset_def] at h1
  rw [← cogapsFinset_eq_sdiff] at h2
  have hv_card : #{w ∈ lexUpperSeg v | lastVarIdx w = lastIdx} = 0 := by omega
  have hlv_ne : lastVarIdx v ≠ lastIdx := fun hlv ↦ by
    have hpos : 0 < #{w ∈ lexUpperSeg v | lastVarIdx w = lastIdx} :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨self_mem_lexUpperSeg v, hlv⟩⟩
    omega
  by_contra hne
  have hge := le_lastVarIdx_of_apply_pos (Nat.pos_of_ne_zero hne)
  exact hlv_ne (le_antisymm (Fin.le_last _) hge)

/-- The Gotzmann threshold of `u₀` in `S_{n+2}` equals
`(fPoly u₀).eval 0 - (hPoly u₀).eval 0 - (kPoly u₀).eval 0`. -/
theorem tau_eq_poly_eval_zero {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) :
    (gotzmannThreshold (finsuppSnoc u₀ 0) : ℚ) =
      (fPoly u₀).eval 0 - (hPoly u₀).eval 0 - (kPoly u₀).eval 0 := by
  let τ := gotzmannThreshold (finsuppSnoc u₀ 0)
  let t₀ := gotzmannThreshold u₀
  have hrhs_eval : (fPoly u₀).eval 0 - (hPoly u₀).eval 0 - (kPoly u₀).eval 0 =
      ((fFun u₀ t₀ : ℚ) - (hFun u₀ t₀ : ℚ)) - ((kFun u₀ t₀ : ℚ) - (t₀ : ℚ)) := by
    rw [fPoly_sub_hPoly_eval, kPoly_def, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add]
  rcases Nat.eq_zero_or_pos τ with hτ0 | hτ_pos
  · have ht₀_zero : t₀ = 0 := Nat.le_zero.mp (hτ0 ▸ threshold_mono_snoc u₀)
    have hgotz0 : IsGotzmannMonomial ℚ (finsuppSnoc u₀ 0) :=
      (isGotzmann_iff_threshold_eq_zero ℚ _).mpr hτ0
    obtain ⟨hz0, hhf0, hzv0, hcost0⟩ := lexCost_zMin_tildeMonomial_of_isGotzmann ℚ hgotz0
    have hdeg0 : (tildeMonomial (finsuppSnoc u₀ 0)).degree = (zMin u₀ 0).degree :=
      (degree_tildeMonomial _).trans (zMin_degree hz0).symm
    obtain ⟨hfk, htilde_eq⟩ := lexCost_eq_single_last_le hdeg0 hzv0 hcost0
    rw [← kFun_def] at hfk
    have hpred_snoc :
        tildeMonomial (finsuppSnoc u₀ 0) =
          finsuppSnoc (finsuppInit (zMin u₀ 0) + Finsupp.single (Fin.last n)
            (fFun u₀ 0 - hFun u₀ 0)) (kFun u₀ 0 - (fFun u₀ 0 - hFun u₀ 0)) := by
      have hiter := lexPred_iterate_finsuppSnoc (finsuppInit (zMin u₀ 0)) hfk
      rw [kFun_def, finsuppSnoc_init_last, ← kFun_def] at hiter
      exact htilde_eq.trans hiter
    have hlast0 := tildeMonomial_last_eq_zero_of_isGotzmann_snoc_zero hgotz0
    have hsub0 : kFun u₀ 0 - (fFun u₀ 0 - hFun u₀ 0) = 0 := by
      simpa [hpred_snoc] using hlast0
    have hk_eq : kFun u₀ 0 = fFun u₀ 0 - hFun u₀ 0 :=
      le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub0) hfk
    have hk_q := congrArg (Nat.cast (R := ℚ)) hk_eq
    rw [Nat.cast_sub hhf0] at hk_q
    rw [hrhs_eval, ht₀_zero]
    change (τ : ℚ) = _
    rw [hτ0]
    simp [hk_q]
  · let D : ℤ := (fFun u₀ t₀ : ℤ) - (hFun u₀ t₀ : ℤ) - ((kFun u₀ t₀ : ℤ) - (t₀ : ℤ))
    have hD_q : (D : ℚ) = (fPoly u₀).eval 0 - (hPoly u₀).eval 0 - (kPoly u₀).eval 0 := by
      rw [hrhs_eval]
      push_cast [D]
      rfl
    have hiff : ∀ s : ℕ, IsGotzmannMonomial ℚ (finsuppSnoc u₀ s) ↔ (D : ℚ) ≤ (s : ℚ) := fun s ↦ by
      rw [isGotzmann_snoc_iff_poly, fPoly_sub_hPoly_eval, kPoly_def, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have hD_s : (D : ℚ) =
          ((fFun u₀ t₀ : ℚ) - (hFun u₀ t₀ : ℚ)) - ((kFun u₀ t₀ : ℚ) - (t₀ : ℚ)) := by
        push_cast [D]; rfl
      constructor <;> intro hs <;> linarith
    have hgotz_τ : IsGotzmannMonomial ℚ (finsuppSnoc u₀ τ) := by
      rw [finsuppSnoc_eq_add_single]
      exact (isGotzmannMonomial_add_single_last_iff_le ℚ (finsuppSnoc u₀ 0) τ).mpr le_rfl
    have hnot_τ1 : ¬ IsGotzmannMonomial ℚ (finsuppSnoc u₀ (τ - 1)) := by
      rw [finsuppSnoc_eq_add_single, isGotzmannMonomial_add_single_last_iff_le ℚ (finsuppSnoc u₀ 0)]
      change ¬ (τ ≤ τ - 1)
      omega
    have hle_τ : D ≤ (τ : ℤ) := Int.cast_le.mp ((hiff τ).mp hgotz_τ)
    have hgt_τ1 : ((τ - 1 : ℕ) : ℤ) < D := by
      exact Int.cast_lt.mp (lt_of_not_ge fun hle ↦ hnot_τ1 ((hiff (τ - 1)).mpr hle))
    have hcast_τ1 : ((τ - 1 : ℕ) : ℤ) = (τ : ℤ) - 1 := by
      have h1 : 1 ≤ τ := hτ_pos
      omega
    have hD_eq : (τ : ℤ) = D := by omega
    have hD_eq_q := congrArg (Int.cast (R := ℚ)) hD_eq
    push_cast at hD_eq_q
    change (τ : ℚ) = _
    rw [hD_eq_q, hD_q]

/-- Whenever `zExists u₀ t` holds, `(gotzmannThreshold (finsuppSnoc u₀ 0) : ℚ)` equals
`(fFun u₀ t : ℚ) - (hFun u₀ t : ℚ) - ((kFun u₀ t : ℚ) - (t : ℚ))`. -/
theorem threshold_snoc_zero_eq_of_zExists {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (hz : zExists u₀ t) :
    (gotzmannThreshold (finsuppSnoc u₀ 0) : ℚ) =
      (fFun u₀ t : ℚ) - (hFun u₀ t : ℚ) - ((kFun u₀ t : ℚ) - (t : ℚ)) := by
  have ht : gotzmannThreshold u₀ ≤ t := (zExists_iff_threshold_le u₀ t).mp hz
  let t₀ := gotzmannThreshold u₀
  have hfh := fFun_sub_hFun_eq_const (zExists_of_ge_threshold (u₀ := u₀) le_rfl) ht
  have hk := congrArg (Nat.cast (R := ℚ))
    (kFun_eq_add_of_le (zExists_of_ge_threshold (u₀ := u₀) le_rfl) ht)
  have hsub : ((t - t₀ : ℕ) : ℚ) = (t : ℚ) - (t₀ : ℚ) := Nat.cast_sub ht
  push_cast at hk
  rw [hsub] at hk
  rw [tau_eq_poly_eval_zero, fPoly_sub_hPoly_eval, kPoly_def, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, zero_add]
  change ((fFun u₀ t₀ : ℚ) - (hFun u₀ t₀ : ℚ)) - ((kFun u₀ t₀ : ℚ) - (t₀ : ℚ)) = _
  linarith

/-- Integer-valued threshold formula whenever `zExists u₀ t` holds. -/
theorem threshold_snoc_zero_eq_int_of_zExists {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (hz : zExists u₀ t) :
    (gotzmannThreshold (finsuppSnoc u₀ 0) : ℤ) =
      (fFun u₀ t : ℤ) - (hFun u₀ t : ℤ) - ((kFun u₀ t : ℤ) - (t : ℤ)) := by
  exact_mod_cast threshold_snoc_zero_eq_of_zExists hz

/-! ### 3. Example `n = 5`, `u₀ = x_2^2 x_4` giving `τ_5(x_2^2 x_4) = 6` -/

private lemma card_borelExpFinset_single_one_fin5 (m : ℕ) :
    #(borelExpFinset (Finsupp.single (1 : Fin 5) m)) = m + 1 := by
  let imgFun : ℕ → Fin 5 →₀ ℕ := fun a ↦ Finsupp.single 0 a + Finsupp.single 1 (m - a)
  have himg : borelExpFinset (Finsupp.single (1 : Fin 5) m) =
      (Finset.range (m + 1)).image imgFun := by
    ext v
    simp only [mem_borelExpFinset, mem_image, mem_range]
    constructor
    · rintro ⟨hv_deg, hv_ps⟩
      have hv_sum : v 0 + v 1 + v 2 + v 3 + v 4 = m := by
        rw [Finsupp.degree_single] at hv_deg
        rw [Finsupp.degree_apply] at hv_deg
        have hsum : ∑ i ∈ v.support, v i = ∑ i : Fin 5, v i :=
          sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi
        rw [hsum, Fin.sum_univ_five] at hv_deg
        exact hv_deg
      have h1 := hv_ps 1
      have hIic1 : Iic (1 : Fin 5) = {0, 1} := by decide
      rw [prefixSum_single, prefixSum_apply, hIic1, sum_pair (by decide)] at h1
      simp only [Fin.reduceLE, ↓reduceIte] at h1
      have hv0_le : v 0 ≤ m := by omega
      refine ⟨v 0, Nat.lt_succ_of_le hv0_le, ?_⟩
      ext i
      fin_cases i <;> simp [imgFun] <;> omega
    · rintro ⟨a, ha, rfl⟩
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp ha
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [imgFun, map_add, Finsupp.degree_single]
        omega
      · rw [prefixSum_add, Finsupp.add_apply, prefixSum_single, prefixSum_single, prefixSum_single]
        fin_cases i <;> simp <;> omega
  have hinj : Function.Injective imgFun := fun a₁ a₂ heq ↦ by
    have h0 := DFunLike.congr_fun heq 0
    simpa [imgFun] using h0
  rw [himg, card_image_of_injective _ hinj, card_range]

/-- Example (`n = 5`, `u₀ = x_2^2 x_4`): `mgMonomial (finsuppSnoc u₀ 0) = x_3 x_4^2 x_5^5`. -/
theorem example_x2_sq_x4_mg0 :
    mgMonomial (finsuppSnoc (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) 0) =
      Finsupp.single 2 1 + Finsupp.single 3 2 + Finsupp.single 4 5 := by
  let u : Fin 5 →₀ ℕ := finsuppSnoc (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) 0
  let idx : Fin 3 → Fin 5 := fun i ↦ if i.val < 2 then 1 else 3
  have hidx : Monotone idx := fun i j hij ↦ by
    dsimp only [idx]
    split_ifs <;> first | exact le_rfl | decide | omega
  have hu : u = ∑ i : Fin 3, Finsupp.single (idx i) 1 := by
    ext j
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Fin.sum_univ_three]
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [show u = finsuppSnoc (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) 0 from rfl,
        finsuppSnoc_last]
      simp [idx]
    · rw [show u = finsuppSnoc (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) 0 from rfl,
        finsuppSnoc_castSucc]
      fin_cases k <;> simp [idx]
  have hdeg : u.degree = 3 := by
    rw [hu, map_sum]
    simp [Finsupp.degree_single]
  have hmg := mg_eq_prod (idx := fun i : Fin u.degree ↦ idx (Fin.cast hdeg i))
    (fun i j hij ↦ hidx (Fin.le_def.mpr hij))
    (hu.trans (Fintype.sum_equiv (finCongr hdeg) _ _ fun _ ↦ rfl).symm)
  rw [hmg]
  have h0 : (∑ r : Fin 1, Finsupp.single (idx ⟨r.val, by omega⟩) 1) =
      Finsupp.single (1 : Fin 5) 1 := by
    rw [Fin.sum_univ_one]; rfl
  have h1 : (∑ r : Fin 2, Finsupp.single (idx ⟨r.val, by omega⟩) 1) =
      Finsupp.single (1 : Fin 5) 2 := by
    rw [Fin.sum_univ_two]
    ext j; fin_cases j <;> simp [idx]
  have hIoi1 : Finset.Ioi (1 : Fin 5) = {2, 3, 4} := by decide
  have hIoi3 : Finset.Ioi (3 : Fin 5) = {4} := by decide
  have hrhs : (∑ k : Fin (u.degree - 1),
      (#(borelExpFinset
          (∑ r : Fin (k.val + 1), Finsupp.single (idx (Fin.cast hdeg ⟨r.val, by omega⟩)) 1)) - 1) •
        ∑ j ∈ Finset.Ioi (idx (Fin.cast hdeg ⟨k.val + 1, by omega⟩)),
          Finsupp.single j
            (((u.degree - (k.val + 1)) +
              (j.val - (idx (Fin.cast hdeg ⟨k.val + 1, by omega⟩)).val) - 2).choose
              (u.degree - (k.val + 1) - 1))) =
      Finsupp.single (2 : Fin 5) 1 + Finsupp.single 3 2 + Finsupp.single 4 5 := by
    let F : Fin (u.degree - 1) → Fin 5 →₀ ℕ := fun k ↦
      (#(borelExpFinset
          (∑ r : Fin (k.val + 1), Finsupp.single (idx (Fin.cast hdeg ⟨r.val, by omega⟩)) 1)) - 1) •
        ∑ j ∈ Finset.Ioi (idx (Fin.cast hdeg ⟨k.val + 1, by omega⟩)),
          Finsupp.single j
            (((u.degree - (k.val + 1)) +
              (j.val - (idx (Fin.cast hdeg ⟨k.val + 1, by omega⟩)).val) - 2).choose
              (u.degree - (k.val + 1) - 1))
    change ∑ k : Fin (u.degree - 1), F k = _
    have hsplit : (∑ k : Fin (u.degree - 1), F k) =
        F ⟨0, by omega⟩ + F ⟨1, by omega⟩ := by
      have hfin : u.degree - 1 = 2 := by omega
      rw [Fintype.sum_equiv (finCongr hfin) F (fun k ↦ F (Fin.cast hfin.symm k)) fun _ ↦ rfl,
        Fin.sum_univ_two]
      rfl
    rw [hsplit]
    have hF0 : F ⟨0, by omega⟩ =
        Finsupp.single (2 : Fin 5) 1 + Finsupp.single 3 2 + Finsupp.single 4 3 := by
      dsimp only [F]
      have hs0 : (∑ r : Fin 1, Finsupp.single (idx (Fin.cast hdeg ⟨r.val, by omega⟩)) 1) =
          Finsupp.single (1 : Fin 5) 1 := h0
      have hi1 : idx (Fin.cast hdeg ⟨1, by omega⟩) = 1 := rfl
      rw [hs0, card_borelExpFinset_single_one_fin5 1, hi1, hIoi1]
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      have hv2 : (u.degree - 1 + (2 - 1) - 2).choose (u.degree - 1 - 1) = 1 := by
        rw [hdeg]; decide
      have hv3 : (u.degree - 1 + (3 - 1) - 2).choose (u.degree - 1 - 1) = 2 := by
        rw [hdeg]; decide
      have hv4 : (u.degree - 1 + (4 - 1) - 2).choose (u.degree - 1 - 1) = 3 := by
        rw [hdeg]; decide
      change (2 - 1) • (Finsupp.single 2 ((u.degree - 1 + (2 - 1) - 2).choose (u.degree - 1 - 1)) +
          (Finsupp.single 3 ((u.degree - 1 + (3 - 1) - 2).choose (u.degree - 1 - 1)) +
            Finsupp.single 4 ((u.degree - 1 + (4 - 1) - 2).choose (u.degree - 1 - 1)))) = _
      rw [hv2, hv3, hv4, show 2 - 1 = 1 from rfl, one_smul, add_assoc]
    have hF1 : F ⟨1, by omega⟩ = Finsupp.single (4 : Fin 5) 2 := by
      dsimp only [F]
      have hs1 : (∑ r : Fin 2, Finsupp.single (idx (Fin.cast hdeg ⟨r.val, by omega⟩)) 1) =
          Finsupp.single (1 : Fin 5) 2 := h1
      have hi2 : idx (Fin.cast hdeg ⟨2, by omega⟩) = 3 := rfl
      rw [hs1, card_borelExpFinset_single_one_fin5 2, hi2, hIoi3, sum_singleton]
      have hv4 : (u.degree - 2 + (4 - 3) - 2).choose (u.degree - 2 - 1) = 1 := by
        rw [hdeg]; decide
      change (3 - 1) • Finsupp.single 4 ((u.degree - 2 + (4 - 3) - 2).choose (u.degree - 2 - 1)) = _
      rw [hv4]
      ext j; fin_cases j <;> simp
    rw [hF0, hF1]
    ext j; fin_cases j <;> simp
  exact hrhs

private lemma example_x2_sq_x4_target (t : ℕ) :
    target (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) t =
      Finsupp.single 2 1 + Finsupp.single 3 (t + 2) +
        Finsupp.single 4 ((t + 1).choose 2 + 2 * t + 5) := by
  induction t with
  | zero =>
    rw [target_def, example_x2_sq_x4_mg0]
    simp
  | succ t ih =>
    rw [target_eq_iterate, Function.iterate_succ_apply', ← target_eq_iterate, ih,
      prefixSum_add, prefixSum_add]
    ext i
    rw [Finsupp.add_apply, Finsupp.add_apply, prefixSum_single, prefixSum_single, prefixSum_single]
    have hch : (t + 1 + 1).choose 2 = (t + 1).choose 2 + (t + 1) := by
      rw [Nat.choose_succ_succ (t + 1) 1, Nat.choose_one_right, add_comm]
    fin_cases i <;> simp [hch] <;> omega

/-- Example (`n = 5`, `u₀ = x_2^2 x_4`): `fFun u₀ t = (t + 1).choose 2 + 2 * t + 5`. -/
theorem example_x2_sq_x4_fFun (t : ℕ) :
    fFun (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) t =
      (t + 1).choose 2 + 2 * t + 5 := by
  rw [fFun_def, example_x2_sq_x4_target]
  simp

/-- Example (`n = 5`, `u₀ = x_2^2 x_4`): `wTarget u₀ t = x_3 x_4^{t+2}`. -/
theorem example_x2_sq_x4_wTarget (t : ℕ) :
    wTarget (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) t =
      Finsupp.single 2 1 + Finsupp.single 3 (t + 2) := by
  rw [wTarget_def, example_x2_sq_x4_target]
  ext i
  fin_cases i <;> simp [finsuppInit_apply]

private lemma example_x2_sq_x4_lexCost_y (t : ℕ) :
    let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 3 1
    let y : Fin 5 →₀ ℕ := Finsupp.single 1 3 + Finsupp.single 3 t
    y.degree = (finsuppSnoc u₀ t).degree ∧
      toLex (finsuppSnoc u₀ t) ≤ toLex y ∧
      lexCost (finsuppSnoc u₀ t) y =
        Finsupp.single 2 1 + Finsupp.single 3 (t + 1) +
          Finsupp.single 4 ((t + 1).choose 2 + 2 * t) := by
  intro u₀ y
  let u := finsuppSnoc u₀ t
  let v₁ : Fin 5 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 3 (t + 1)
  let v₂ : Fin 5 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 (t + 1)
  let v₃ : Fin 5 →₀ ℕ := Finsupp.single 1 3 + Finsupp.single 4 t
  have huv₁_snoc : v₁ = finsuppSnoc (u₀ + Finsupp.single (Fin.last 3) t) (t - t) := by
    rw [Nat.sub_self]
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [finsuppSnoc_last]; simp [v₁]
    · rw [finsuppSnoc_castSucc]; fin_cases j <;> simp [v₁, u₀]; omega
  have huv₁_lex : toLex u ≤ toLex v₁ := by
    have hiter := lexPred_iterate_finsuppSnoc u₀ (le_refl t)
    rw [← huv₁_snoc] at hiter
    exact hiter ▸ toLex_le_lexPred_iterate u t
  have hcost_uv₁ : lexCost u v₁ = Finsupp.single 4 t := by
    have hcost := lexCost_finsuppSnoc_single_last u₀ (le_refl t)
    rw [← huv₁_snoc] at hcost
    exact hcost
  have hv₁v₂_lex : toLex v₁ ≤ toLex v₂ := by
    refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨2, fun j hj ↦ ?_, ?_⟩)
    · have hj2 : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
      rcases hj2 with rfl | rfl <;> simp [v₁, v₂]
    · simp [v₁, v₂]
  have hcost_v₁v₂ : lexCost v₁ v₂ =
      Finsupp.single 3 (t + 1) + Finsupp.single 4 ((t + 1).choose 2) := by
    have hp := prop_partial (Finsupp.single (1 : Fin 5) 2) (m := 3) (by decide)
      (fun j hj ↦ by fin_cases j <;> simp_all) (k := t + 1) (l := t + 1) le_rfl
    have h2 : (⟨↑(3 : Fin 5) - 1, by omega⟩ : Fin 5) = 2 := by decide
    rw [h2] at hp
    change lexCost v₁ (v₂ + Finsupp.single 3 (t + 1 - (t + 1))) = _ at hp
    rw [Nat.sub_self, Finsupp.single_zero, add_zero] at hp
    rw [hp]
    have hIoi3 : Finset.Ioi (3 : Fin 5) = {4} := by decide
    rw [hIoi3, sum_singleton]
    simp
  have hpred_v₂ : lexPred v₂ = v₃ := by
    have hp := lexPred_mul_pow (u₀ := Finsupp.single (1 : Fin 5) 2) (m := 2) (by decide)
      (fun j hj ↦ by fin_cases j <;> simp_all) (a := t + 1) (by omega)
    rw [show v₂ = Finsupp.single (1 : Fin 5) 2 + Finsupp.single 2 (t + 1) from rfl, hp]
    ext i; fin_cases i <;> simp [v₃]
  have hv₂_ne : v₂ ≠ Finsupp.single 0 v₂.degree := fun h0 ↦ by
    have h2 := DFunLike.congr_fun h0 2; simp [v₂] at h2
  have hlv_v₂ : lastVarIdx v₂ = 2 := by
    refine le_antisymm ?_ (le_lastVarIdx_of_apply_pos (by simp [v₂]))
    by_contra hlt; rw [not_le] at hlt
    have hne0 : v₂ ≠ 0 := fun h0 ↦ by have h := DFunLike.congr_fun h0 2; simp [v₂] at h
    have hpos := apply_lastVarIdx_pos hne0
    have hz : v₂ (lastVarIdx v₂) = 0 := by
      have hlt_val : 2 < (lastVarIdx v₂).val := hlt
      have hlt5 : (lastVarIdx v₂).val < 5 := (lastVarIdx v₂).isLt
      rcases (by omega : (lastVarIdx v₂).val = (3 : Fin 5).val ∨
          (lastVarIdx v₂).val = (4 : Fin 5).val) with h | h
      · rw [Fin.ext h]; simp [v₂]
      · rw [Fin.ext h]; simp [v₂]
    omega
  have hv₂v₃_lex : toLex v₂ ≤ toLex v₃ := hpred_v₂ ▸ (lt_lexPred hv₂_ne).le
  have hcost_v₂v₃ : lexCost v₂ v₃ = Finsupp.single 2 1 := by
    rw [← hpred_v₂, lexCost_lexPred hv₂_ne, hlv_v₂]
  have hy_snoc : y =
      finsuppSnoc (Finsupp.single (1 : Fin 4) 3 + Finsupp.single (Fin.last 3) t) 0 := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [finsuppSnoc_last]; simp [y]
    · rw [finsuppSnoc_castSucc]; fin_cases j <;> simp [y]
  have hv₃_snoc : v₃ = finsuppSnoc (Finsupp.single (1 : Fin 4) 3) t := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [finsuppSnoc_last]; simp [v₃]
    · rw [finsuppSnoc_castSucc]; fin_cases j <;> simp [v₃]
  have hv₃y_lex : toLex v₃ ≤ toLex y := by
    have hiter := lexPred_iterate_finsuppSnoc (Finsupp.single (1 : Fin 4) 3) (le_refl t)
    rw [Nat.sub_self, ← hv₃_snoc, ← hy_snoc] at hiter
    exact hiter ▸ toLex_le_lexPred_iterate v₃ t
  have hcost_v₃y : lexCost v₃ y = Finsupp.single 4 t := by
    have hcost := lexCost_finsuppSnoc_single_last (Finsupp.single (1 : Fin 4) 3) (le_refl t)
    rw [Nat.sub_self, ← hv₃_snoc, ← hy_snoc] at hcost
    exact hcost
  have hdeg_u : u.degree = t + 3 := by
    simp only [u, u₀, degree_snoc, map_add, Finsupp.degree_single]
  have hdeg_v₁ : v₁.degree = t + 3 := by
    simp only [v₁, map_add, Finsupp.degree_single]; omega
  have hdeg_v₂ : v₂.degree = t + 3 := by
    simp only [v₂, map_add, Finsupp.degree_single]; omega
  have hdeg_v₃ : v₃.degree = t + 3 := by
    simp only [v₃, map_add, Finsupp.degree_single]; omega
  have hdeg_y : y.degree = t + 3 := by
    simp only [y, map_add, Finsupp.degree_single]; omega
  refine ⟨by rw [hdeg_y, hdeg_u],
    le_trans huv₁_lex (le_trans hv₁v₂_lex (le_trans hv₂v₃_lex hv₃y_lex)), ?_⟩
  rw [lexCost_add_of_le (hdeg_u.trans hdeg_v₁.symm) (hdeg_v₁.trans hdeg_y.symm) huv₁_lex
      (le_trans hv₁v₂_lex (le_trans hv₂v₃_lex hv₃y_lex)),
    lexCost_add_of_le (hdeg_v₁.trans hdeg_v₂.symm) (hdeg_v₂.trans hdeg_y.symm) hv₁v₂_lex
      (le_trans hv₂v₃_lex hv₃y_lex),
    lexCost_add_of_le (hdeg_v₂.trans hdeg_v₃.symm) (hdeg_v₃.trans hdeg_y.symm) hv₂v₃_lex hv₃y_lex,
    hcost_uv₁, hcost_v₁v₂, hcost_v₂v₃, hcost_v₃y]
  ext i
  fin_cases i <;> simp
  omega

private lemma choose_two_add_eq_sub (t : ℕ) :
    (t + 1).choose 2 + 2 * t = (t + 3).choose 2 - 3 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hle : 3 ≤ (t + 3).choose 2 := by
      have h3 : (3 : ℕ).choose 2 = 3 := by decide
      exact h3 ▸ Nat.choose_le_choose 2 (by omega)
    have hch1 : (t + 2).choose 2 = (t + 1).choose 2 + (t + 1) := by
      rw [Nat.choose_succ_succ (t + 1) 1, Nat.choose_one_right, add_comm]
    have hch2 : (t + 4).choose 2 = (t + 3).choose 2 + (t + 3) := by
      rw [Nat.choose_succ_succ (t + 3) 1, Nat.choose_one_right, add_comm]
    rw [show t + 1 + 1 = t + 2 from rfl, show t + 1 + 3 = t + 4 from rfl, hch1, hch2]
    omega

private lemma example_x2_sq_x4_pred_y {t : ℕ} (ht : 1 ≤ t) :
    let y : Fin 5 →₀ ℕ := Finsupp.single 1 3 + Finsupp.single 3 t
    y ≠ Finsupp.single 0 y.degree ∧ lastVarIdx y = 3 ∧
      lexPred y = Finsupp.single 1 3 + Finsupp.single 2 1 + Finsupp.single 4 (t - 1) := by
  intro y
  have hy_ne : y ≠ Finsupp.single 0 y.degree := fun h0 ↦ by
    have h3 := DFunLike.congr_fun h0 3; simp [y] at h3; omega
  have hlv_y : lastVarIdx y = 3 := by
    refine le_antisymm ?_ (le_lastVarIdx_of_apply_pos (by simp [y]; omega))
    by_contra hlt; rw [not_le] at hlt
    have hne0 : y ≠ 0 := fun h0 ↦ by have h := DFunLike.congr_fun h0 3; simp [y] at h; omega
    have hpos := apply_lastVarIdx_pos hne0
    have hy4 : lastVarIdx y = 4 := le_antisymm (Fin.le_last _) hlt
    rw [hy4] at hpos; simp [y] at hpos
  have hpred_y : lexPred y =
      Finsupp.single (1 : Fin 5) 3 + Finsupp.single 2 1 + Finsupp.single 4 (t - 1) := by
    have hp := lexPred_mul_pow (u₀ := Finsupp.single (1 : Fin 5) 3) (m := 3) (by decide)
      (fun j hj ↦ by fin_cases j <;> simp_all) ht
    rw [show y = Finsupp.single (1 : Fin 5) 3 + Finsupp.single 3 t from rfl, hp]
    ext i; fin_cases i <;> simp
  exact ⟨hy_ne, hlv_y, hpred_y⟩

/-- Example (`n = 5`, `u₀ = x_2^2 x_4`): for `t ≥ 1`, `z_5(t) = x_2^3 x_3 x_5^{t-1}`. -/
theorem example_x2_sq_x4_zMin {t : ℕ} (ht : 1 ≤ t) :
    zExists (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) t ∧
      zMin (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) t =
        Finsupp.single 1 3 + Finsupp.single 2 1 + Finsupp.single 4 (t - 1) := by
  let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 3 1
  let y : Fin 5 →₀ ℕ := Finsupp.single 1 3 + Finsupp.single 3 t
  obtain ⟨hy_deg, huy_lex, hcost_uy⟩ := example_x2_sq_x4_lexCost_y t
  obtain ⟨hy_ne, hlv_y, hpred_y⟩ := example_x2_sq_x4_pred_y ht
  have hw_pred : finsuppInit (lexCost (finsuppSnoc u₀ t) (lexPred y)) = wTarget u₀ t := by
    have hadd := lexCost_add_of_le hy_deg.symm (degree_lexPred y).symm
      huy_lex (lt_lexPred hy_ne).le
    rw [hadd, hcost_uy, lexCost_lexPred hy_ne, hlv_y, example_x2_sq_x4_wTarget]
    ext i; fin_cases i <;> simp [finsuppInit_apply]
  have hres := eq_zMin_of_pred_step hy_deg huy_lex (by rw [hlv_y]; decide) hy_ne hw_pred
  rwa [hpred_y] at hres

/-- Example (`n = 5`, `u₀ = x_2^2 x_4`): for `t ≥ 1`, `hFun u₀ t = (t + 3).choose 2 - 3` and
`kFun u₀ t = t - 1`. -/
theorem example_x2_sq_x4_hFun_kFun {t : ℕ} (ht : 1 ≤ t) :
    hFun (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) t = (t + 3).choose 2 - 3 ∧
      kFun (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) t = t - 1 := by
  let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 3 1
  let y : Fin 5 →₀ ℕ := Finsupp.single 1 3 + Finsupp.single 3 t
  obtain ⟨hy_deg, huy_lex, hcost_uy⟩ := example_x2_sq_x4_lexCost_y t
  obtain ⟨_, hz_eq⟩ := example_x2_sq_x4_zMin ht
  obtain ⟨hy_ne, hlv_y, hpred_y⟩ := example_x2_sq_x4_pred_y ht
  have hpred_eq : lexPred y = zMin u₀ t := hpred_y.trans hz_eq.symm
  have hh : hFun u₀ t = (t + 3).choose 2 - 3 := by
    rw [hFun_def, ← hpred_eq, lexCost_add_of_le hy_deg.symm (degree_lexPred y).symm
        huy_lex (lt_lexPred hy_ne).le, hcost_uy, lexCost_lexPred hy_ne, hlv_y]
    simp [choose_two_add_eq_sub t]
  have hk : kFun u₀ t = t - 1 := by
    rw [kFun_def, hz_eq]; simp
  exact ⟨hh, hk⟩

/-- Example (`n = 5`, `u₀ = x_2^2 x_4`): the Gotzmann threshold is `τ_5(x_2^2 x_4) = 6`. -/
theorem example_x2_sq_x4_threshold :
    gotzmannThreshold (finsuppSnoc (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 1) 0) = 6 := by
  let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 3 1
  have hz1 : zExists u₀ 1 := (example_x2_sq_x4_zMin le_rfl).1
  have hf1 : fFun u₀ 1 = 8 := by rw [example_x2_sq_x4_fFun 1]; decide
  have hh1 : hFun u₀ 1 = 3 := by
    rw [(example_x2_sq_x4_hFun_kFun (t := 1) le_rfl).1]; decide
  have hk1 : kFun u₀ 1 = 0 := (example_x2_sq_x4_hFun_kFun (t := 1) le_rfl).2
  have hint := threshold_snoc_zero_eq_int_of_zExists hz1
  dsimp only [u₀] at hint
  rw [hf1, hh1, hk1] at hint
  omega

end Papers.arxiv_2403_09497
