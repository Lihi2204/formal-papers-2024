module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2403_14307.BetheIFT

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Bethe Pressure Stationarity, Exact Derivatives, and Continuity

Completes Step 3 of Theorem `main:pressure` and the external-field derivative remark
(`arXiv:2403.14307v1`, `Draft2.tex` Section 4.2):
- Stationarity of `bethePressure` in the cavity messages $\boldsymbol{z}$ at any BP fixed point
  (`hasFDerivAt_bethePressure_z_eq_zero`, Eq. `eq:derivative_implicit2`).
- Exact coupling and external-field derivatives (`hasDerivAt_bethePressure_betaEntry`,
  `hasDerivAt_bethePressure_scale`, `hasDerivAt_bethePressure_field`, Eqs. `derivative_functional`,
  `Draft2.tex:1264, 1370-1396, 1410-1415`).
- Continuity of $t \mapsto p(t\boldsymbol{\beta}, \boldsymbol{h})$ on $[0, 1]$
  (`continuousOn_bethePressure_scale`).

## Main declarations
- `hasDerivAt_bethePressure_curve`, `hasFDerivAt_bethePressure_z_eq_zero`,
  `hasDerivAt_bethePressure_betaEntry`, `hasDerivAt_bethePressure_scale`,
  `continuousOn_bethePressure_scale`, `hasDerivAt_bethePressure_field`.

## Source correspondence (`Draft2.tex`, `arXiv:2403.14307v1`)
- Section 4.2 (`Draft2.tex:1262-1266`, `1326-1396`, `1410-1415`).
- Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix Set
open scoped Topology

/-! ### 4. Bethe Pressure Stationarity, Exact Derivatives, and Continuity -/

section BethePressureDerivatives

private noncomputable def betheXVec {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) (a : Fin n) :
    (Σ b : Fin n, Fin (k a b)) → ℝ :=
  fun j ↦ if hb : k j.1 a ≠ 0 then Real.tanh (β a j.1) * Real.tanh (z ⟨(j.1, a), hb⟩) else 0

private lemma abs_betheXVec_lt_one {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) (a : Fin n)
    (j : Σ b : Fin n, Fin (k a b)) : |betheXVec k β z a j| < 1 := by
  dsimp only [betheXVec]; by_cases hb : k j.1 a ≠ 0
  · rw [dite_eq_left hb]; exact abs_lt.mpr (tanh_mul_tanh_mem_Ioo _ _)
  · rw [dite_eq_right hb, abs_zero]; exact zero_lt_one

private lemma betheKPlus_xVec_eq {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) (β : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) (z : EdgeIdx k → ℝ) (a : Fin n) :
    betheKPlus Finset.univ (betheXVec k β z a) (h a) =
      Real.exp (h a) * ∏ b : Fin n,
        (if hb : k b a ≠ 0 then (1 + Real.tanh (β a b) * Real.tanh (z ⟨(b, a), hb⟩)) ^ k a b
         else 1) +
      Real.exp (-h a) * ∏ b : Fin n,
        (if hb : k b a ≠ 0 then (1 - Real.tanh (β a b) * Real.tanh (z ⟨(b, a), hb⟩)) ^ k a b
         else 1) := by
  rw [betheKPlus_def]; congr 2
  · rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun b _ ↦ ?_
    by_cases hb : k b a ≠ 0
    · dsimp only [betheXVec]
      simp_rw [dite_eq_left hb]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have hab : k a b = 0 := by by_contra hne; exact hb ((hsym a b).mp hne)
      simp [betheXVec, hb, hab]
  · rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun b _ ↦ ?_
    by_cases hb : k b a ≠ 0
    · dsimp only [betheXVec]
      simp_rw [dite_eq_left hb]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have hab : k a b = 0 := by by_contra hne; exact hb ((hsym a b).mp hne)
      simp [betheXVec, hb, hab]

private lemma sum_artanh_betheXVec {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) (a : Fin n) :
    (∑ l : Σ b : Fin n, Fin (k a b), Real.artanh (betheXVec k β z a l)) =
      ∑ c : Fin n,
        if hc : k c a ≠ 0 then (k a c : ℝ) * cavityF (β a c) (z ⟨(c, a), hc⟩) else 0 := by
  rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : k c a ≠ 0
  · dsimp only [betheXVec]
    simp_rw [dite_eq_left hc]
    rw [cavityF_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · simp [betheXVec, hc]

private lemma betheG_xVec_univ {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (z : EdgeIdx k → ℝ) (a : Fin n) :
    betheG Finset.univ (betheXVec k β z a) (h a) = rootMagnetization k β h z a := by
  rw [betheG_eq_tanh (fun j _ ↦ abs_betheXVec_lt_one k β z a j), rootMagnetization_def,
    rootCavity_def, sum_artanh_betheXVec]

private lemma betheG_xVec_erase {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (z : EdgeIdx k → ℝ) (a : Fin n)
    (j : Σ b : Fin n, Fin (k a b)) (hab : k a j.1 ≠ 0) :
    betheG (Finset.univ.erase j) (betheXVec k β z a) (h a) =
      Real.tanh (bpStep k β h z ⟨(a, j.1), hab⟩) := by
  classical
  rw [betheG_eq_tanh (fun l _ ↦ abs_betheXVec_lt_one k β z a l), bpStep_def]
  congr 2
  have hsum := Finset.add_sum_erase Finset.univ
    (fun l : Σ b : Fin n, Fin (k a b) ↦ Real.artanh (betheXVec k β z a l)) (Finset.mem_univ j)
  have htot := sum_artanh_betheXVec k β z a
  have hsub : (∑ c : Fin n, if hc : k c a ≠ 0 then
        ((k a c - if j.1 = c then 1 else 0 : ℕ) : ℝ) * cavityF (β a c) (z ⟨(c, a), hc⟩) else 0) =
      (∑ c : Fin n, if hc : k c a ≠ 0 then
        (k a c : ℝ) * cavityF (β a c) (z ⟨(c, a), hc⟩) else 0) -
      Real.artanh (betheXVec k β z a j) := by
    have hsplit : ∀ c : Fin n,
        (if hc : k c a ≠ 0 then
          ((k a c - if j.1 = c then 1 else 0 : ℕ) : ℝ) *
            cavityF (β a c) (z ⟨(c, a), hc⟩) else 0) =
        (if hc : k c a ≠ 0 then (k a c : ℝ) * cavityF (β a c) (z ⟨(c, a), hc⟩) else 0) -
        (if j.1 = c then Real.artanh (betheXVec k β z a j) else 0) := fun c ↦ by
      by_cases hjc : j.1 = c
      · subst hjc; by_cases hc : k j.1 a ≠ 0
        · dsimp only [betheXVec]
          rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hc, ite_eq_left rfl, ite_eq_left rfl,
            Nat.cast_sub (Nat.pos_of_ne_zero hab), Nat.cast_one, cavityF_def]
          ring
        · simp [hc, betheXVec]
      · simp [hjc]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_eq_left trivial]
  change ∑ l ∈ Finset.univ.erase j, Real.artanh (betheXVec k β z a l) = _
  dsimp only; linarith

private lemma hasDerivAt_tanh_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.tanh (f s)) ((1 - Real.tanh (f t) ^ 2) * f') t :=
  (by rw [Real.one_sub_tanh_sq]; exact Real.hasDerivAt_tanh (f t) :
    HasDerivAt Real.tanh (1 - Real.tanh (f t) ^ 2) (f t)).comp t hf

private lemma hasDerivAt_half_log_one_sub_tanh_sq {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.log (1 - Real.tanh (f s) ^ 2) / 2) (-Real.tanh (f t) * f') t := by
  have hpos : 0 < 1 - Real.tanh (f t) ^ 2 := by
    rw [Real.one_sub_tanh_sq]; exact div_pos zero_lt_one (pow_pos (Real.cosh_pos _) 2)
  have hsq : HasDerivAt (fun s ↦ Real.tanh (f s) ^ 2)
      (2 * Real.tanh (f t) * ((1 - Real.tanh (f t) ^ 2) * f')) t := by
    simpa using (hasDerivAt_tanh_comp hf).fun_pow 2
  refine (((hsq.const_sub 1).log hpos.ne').div_const 2).congr_deriv ?_; field_simp [hpos.ne']

/-- Master chain-rule differentiation of `bethePressure` along any differentiable curve
$(\boldsymbol{\beta}(s), \boldsymbol{h}(s), \boldsymbol{z}(s))$ passing through a belief-propagation
fixed point at $s = t_0$: all $\boldsymbol{z}'(t_0)$ contributions cancel identically. -/
theorem hasDerivAt_bethePressure_curve {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α)
    (βc : ℝ → Matrix (Fin n) (Fin n) ℝ) (β' : Matrix (Fin n) (Fin n) ℝ)
    (hc : ℝ → Fin n → ℝ) (h' : Fin n → ℝ)
    (zc : ℝ → EdgeIdx k → ℝ) (z' : EdgeIdx k → ℝ) (t₀ : ℝ)
    (hβ_symm : ∀ a b, βc t₀ a b = βc t₀ b a)
    (hz_fp : IsBPFixedPoint k (βc t₀) (hc t₀) (zc t₀))
    (hβd : ∀ a b, HasDerivAt (fun s ↦ βc s a b) (β' a b) t₀)
    (hhd : ∀ a, HasDerivAt (fun s ↦ hc s a) (h' a) t₀)
    (hzd : ∀ e, HasDerivAt (fun s ↦ zc s e) (z' e) t₀) :
    HasDerivAt (fun s ↦ bethePressure k α (βc s) (hc s) (zc s))
      ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
          (if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
            (α a : ℝ) * (k a b : ℝ) * β' a b *
              edgeCorrelationLimit k (βc t₀) (zc t₀) a b hab.1 hab.2
          else 0) +
        ∑ a : Fin n, (α a : ℝ) * h' a * rootMagnetization k (βc t₀) (hc t₀) (zc t₀) a) t₀ := by
  classical
  let θ : Fin n → Fin n → ℝ := fun a b ↦ Real.tanh (βc t₀ a b)
  let θ' : Fin n → Fin n → ℝ := fun a b ↦ (1 - θ a b ^ 2) * β' a b
  let m : EdgeIdx k → ℝ := fun e ↦ Real.tanh (zc t₀ e)
  let m' : EdgeIdx k → ℝ := fun e ↦ (1 - m e ^ 2) * z' e
  have hden_pos : ∀ (a b : Fin n) (hab : k a b ≠ 0 ∧ k b a ≠ 0),
      0 < 1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩ := fun a b hab ↦ by
    have ht0 := abs_tanh_lt_one (βc t₀ a b)
    have ht1 := abs_tanh_lt_one (zc t₀ ⟨(a, b), hab.1⟩)
    have ht2 := abs_tanh_lt_one (zc t₀ ⟨(b, a), hab.2⟩)
    have hnn0 := abs_nonneg (Real.tanh (βc t₀ a b))
    have hnn1 := abs_nonneg (Real.tanh (zc t₀ ⟨(a, b), hab.1⟩))
    have hnn01 := mul_nonneg hnn0 hnn1
    have hlt : |θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩| < 1 := by
      dsimp only [θ, m]; rw [abs_mul, abs_mul]; nlinarith
    linarith [(abs_lt.mp hlt).1]
  have hd_edge : HasDerivAt
      (fun s ↦ -(1 / 2 : ℝ) * ∑ a : Fin n, (α a : ℝ) * ∑ b : Fin n,
        if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
          (k a b : ℝ) * (Real.log (1 - Real.tanh (βc s a b) ^ 2) / 2 +
            Real.log (1 + Real.tanh (βc s a b) *
              Real.tanh (zc s ⟨(a, b), hab.1⟩) * Real.tanh (zc s ⟨(b, a), hab.2⟩)))
        else 0)
      (-(1 / 2 : ℝ) * ∑ a : Fin n, (α a : ℝ) * ∑ b : Fin n,
        if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
          (k a b : ℝ) * (-θ a b * β' a b +
            (θ' a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩ +
              θ a b * m' ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩ +
              θ a b * m ⟨(a, b), hab.1⟩ * m' ⟨(b, a), hab.2⟩) /
              (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩))
        else 0) t₀ := by
    refine (HasDerivAt.fun_sum fun a _ ↦
      (HasDerivAt.fun_sum fun b _ ↦ ?_).const_mul (α a : ℝ)).const_mul (-(1 / 2 : ℝ))
    by_cases hab : k a b ≠ 0 ∧ k b a ≠ 0
    · simp_rw [dite_eq_left hab]
      have h2 := (((hasDerivAt_tanh_comp (hβd a b)).fun_mul
        (hasDerivAt_tanh_comp (hzd ⟨(a, b), hab.1⟩))).fun_mul
        (hasDerivAt_tanh_comp (hzd ⟨(b, a), hab.2⟩))).const_add 1 |>.log (hden_pos a b hab).ne'
      refine (((hasDerivAt_half_log_one_sub_tanh_sq (hβd a b)).fun_add h2).const_mul
        (k a b : ℝ)).congr_deriv ?_
      dsimp only [θ, θ', m, m']; ring
    · simp_rw [dite_eq_right hab]; exact hasDerivAt_const t₀ (0 : ℝ)
  have hd_vert_a : ∀ a : Fin n, HasDerivAt
      (fun s ↦ Real.log (betheKPlus Finset.univ (betheXVec k (βc s) (zc s) a) (hc s a)))
      (h' a * rootMagnetization k (βc t₀) (hc t₀) (zc t₀) a +
        ∑ b : Fin n, if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
          (k a b : ℝ) * (θ' a b * m ⟨(b, a), hab.2⟩ + θ a b * m' ⟨(b, a), hab.2⟩) *
            (m ⟨(a, b), hab.1⟩ / (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩))
        else 0) t₀ := fun a ↦ by
    let x' : (Σ b : Fin n, Fin (k a b)) → ℝ := fun j ↦
      if hb : k j.1 a ≠ 0 then θ' a j.1 * m ⟨(j.1, a), hb⟩ + θ a j.1 * m' ⟨(j.1, a), hb⟩ else 0
    have hdx : ∀ j : Σ b : Fin n, Fin (k a b),
        HasDerivAt (fun s ↦ betheXVec k (βc s) (zc s) a j) (x' j) t₀ := fun j ↦ by
      dsimp only [betheXVec, x']; by_cases hb : k j.1 a ≠ 0
      · simp_rw [dite_eq_left hb]
        exact ((hasDerivAt_tanh_comp (hβd a j.1)).fun_mul
          (hasDerivAt_tanh_comp (hzd ⟨(j.1, a), hb⟩))).congr_deriv (by ring)
      · simp_rw [dite_eq_right hb]; exact hasDerivAt_const t₀ (0 : ℝ)
    have hdp : HasDerivAt (fun s ↦ ∏ j ∈ Finset.univ, (1 + betheXVec k (βc s) (zc s) a j))
        (∑ j ∈ Finset.univ, (∏ l ∈ Finset.univ.erase j, (1 + betheXVec k (βc t₀) (zc t₀) a l)) *
          x' j) t₀ :=
      HasDerivAt.fun_finsetProd fun j _ ↦ (hdx j).const_add 1
    have hdm : HasDerivAt (fun s ↦ ∏ j ∈ Finset.univ, (1 - betheXVec k (βc s) (zc s) a j))
        (∑ j ∈ Finset.univ, (∏ l ∈ Finset.univ.erase j, (1 - betheXVec k (βc t₀) (zc t₀) a l)) *
          (-x' j)) t₀ :=
      HasDerivAt.fun_finsetProd fun j _ ↦ by simpa using (hdx j).const_sub 1
    have hdKP : HasDerivAt (fun s ↦ betheKPlus Finset.univ (betheXVec k (βc s) (zc s) a) (hc s a))
        (h' a * betheKMinus Finset.univ (betheXVec k (βc t₀) (zc t₀) a) (hc t₀ a) +
          ∑ j : Σ b : Fin n, Fin (k a b),
            x' j * betheKMinus (Finset.univ.erase j) (betheXVec k (βc t₀) (zc t₀) a)
              (hc t₀ a)) t₀ := by
      simp_rw [betheKPlus_def]
      refine (((hhd a).exp.fun_mul hdp).fun_add ((hhd a).fun_neg.exp.fun_mul hdm)).congr_deriv ?_
      simp only [betheKMinus_def, Finset.mul_sum, mul_sub, mul_neg]
      have hsum_eq :
          (∑ j : Σ b : Fin n, Fin (k a b),
            (x' j * (Real.exp (hc t₀ a) * ∏ l ∈ Finset.univ.erase j,
              (1 + betheXVec k (βc t₀) (zc t₀) a l)) -
            x' j * (Real.exp (-hc t₀ a) * ∏ l ∈ Finset.univ.erase j,
              (1 - betheXVec k (βc t₀) (zc t₀) a l)))) =
          (∑ j : Σ b : Fin n, Fin (k a b),
            Real.exp (hc t₀ a) * ((∏ l ∈ Finset.univ.erase j,
              (1 + betheXVec k (βc t₀) (zc t₀) a l)) * x' j)) +
          (∑ j : Σ b : Fin n, Fin (k a b),
            -(Real.exp (-hc t₀ a) * ((∏ l ∈ Finset.univ.erase j,
              (1 - betheXVec k (βc t₀) (zc t₀) a l)) * x' j))) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [hsum_eq]
    have hKP_pos : 0 < betheKPlus Finset.univ (betheXVec k (βc t₀) (zc t₀) a) (hc t₀ a) :=
      betheKPlus_pos (s := Finset.univ)
        (fun j _ ↦ abs_betheXVec_lt_one k (βc t₀) (zc t₀) a j) (hc t₀ a)
    refine (hdKP.log hKP_pos.ne').congr_deriv ?_
    rw [add_div, mul_div_assoc, ← betheG_def, betheG_xVec_univ, Finset.sum_div]
    congr 1; rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : k a b ≠ 0 ∧ k b a ≠ 0
    · rw [dite_eq_left hab]
      have hterm_r : ∀ r : Fin (k a b),
          x' ⟨b, r⟩ * betheKMinus (Finset.univ.erase ⟨b, r⟩)
              (betheXVec k (βc t₀) (zc t₀) a) (hc t₀ a) /
            betheKPlus Finset.univ (betheXVec k (βc t₀) (zc t₀) a) (hc t₀ a) =
          (θ' a b * m ⟨(b, a), hab.2⟩ + θ a b * m' ⟨(b, a), hab.2⟩) *
            (m ⟨(a, b), hab.1⟩ / (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩)) :=
        fun r ↦ by
          rw [mul_div_assoc, betheKMinus_div_betheKPlus (Finset.mem_univ ⟨b, r⟩)
            (fun j _ ↦ abs_betheXVec_lt_one k (βc t₀) (zc t₀) a j) (hc t₀ a),
            betheG_xVec_erase k (βc t₀) (hc t₀) (zc t₀) a ⟨b, r⟩ hab.1,
            (isBPFixedPoint_iff k (βc t₀) (hc t₀)).mp hz_fp ⟨(a, b), hab.1⟩]
          dsimp only [x', betheXVec, θ, m]
          rw [dite_eq_left hab.2, dite_eq_left hab.2]; ring
      simp only [hterm_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc]
    · rw [dite_eq_right hab]
      have hkab : k a b = 0 := by by_contra hne; exact hab ⟨hne, (hf.k_ne_zero_iff a b).mp hne⟩
      refine Finset.sum_eq_zero fun r _ ↦ Fin.elim0 (hkab ▸ r)
  have hd_vert : HasDerivAt
      (fun s ↦ ∑ a : Fin n, (α a : ℝ) *
        Real.log (betheKPlus Finset.univ (betheXVec k (βc s) (zc s) a) (hc s a)))
      (∑ a : Fin n, (α a : ℝ) * (h' a * rootMagnetization k (βc t₀) (hc t₀) (zc t₀) a +
        ∑ b : Fin n, if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
          (k a b : ℝ) * (θ' a b * m ⟨(b, a), hab.2⟩ + θ a b * m' ⟨(b, a), hab.2⟩) *
            (m ⟨(a, b), hab.1⟩ / (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩))
        else 0)) t₀ :=
    HasDerivAt.fun_sum fun a _ ↦ (hd_vert_a a).const_mul (α a : ℝ)
  have hd_tot := hd_edge.fun_add hd_vert
  simp_rw [betheKPlus_xVec_eq hf.k_ne_zero_iff, ← bethePressure_def] at hd_tot
  refine hd_tot.congr_deriv ?_
  let T₂ : Fin n → Fin n → ℝ := fun a b ↦ if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
    (α a : ℝ) * (k a b : ℝ) * (θ a b * m' ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩ /
      (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩)) else 0
  let T₃ : Fin n → Fin n → ℝ := fun a b ↦ if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
    (α a : ℝ) * (k a b : ℝ) * (θ a b * m ⟨(a, b), hab.1⟩ * m' ⟨(b, a), hab.2⟩ /
      (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩)) else 0
  have hm'_symm : (∑ a : Fin n, ∑ b : Fin n, T₂ a b) = ∑ a : Fin n, ∑ b : Fin n, T₃ a b := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [T₂, T₃]; by_cases hab : k a b ≠ 0 ∧ k b a ≠ 0
    · rw [dite_eq_left ⟨hab.2, hab.1⟩, dite_eq_left hab,
        show (α b : ℝ) * (k b a : ℝ) = (α a : ℝ) * (k a b : ℝ) by
          exact_mod_cast (hf.detailed_balance a b).symm,
        show θ b a = θ a b by dsimp only [θ]; rw [hβ_symm b a]]; ring_nf
    · rw [dite_eq_right fun h ↦ hab ⟨h.2, h.1⟩, dite_eq_right hab]
  have hmain :
      (-(1 / 2 : ℝ) * ∑ a : Fin n, (α a : ℝ) * ∑ b : Fin n, if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
        (k a b : ℝ) * (-θ a b * β' a b +
          (θ' a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩ +
            θ a b * m' ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩ +
            θ a b * m ⟨(a, b), hab.1⟩ * m' ⟨(b, a), hab.2⟩) /
            (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩)) else 0) +
      (∑ a : Fin n, (α a : ℝ) * ∑ b : Fin n, if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
        (k a b : ℝ) * (θ' a b * m ⟨(b, a), hab.2⟩ + θ a b * m' ⟨(b, a), hab.2⟩) *
          (m ⟨(a, b), hab.1⟩ / (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩)) else 0) +
      ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, T₂ a b) -
      ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, T₃ a b) =
      (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
        (α a : ℝ) * (k a b : ℝ) * β' a b *
          edgeCorrelationLimit k (βc t₀) (zc t₀) a b hab.1 hab.2 else 0 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [T₂, T₃]; by_cases hab : k a b ≠ 0 ∧ k b a ≠ 0
    · rw [dite_eq_left hab, dite_eq_left hab, dite_eq_left hab, dite_eq_left hab,
        dite_eq_left hab, edgeCorrelationLimit_eq_div]
      have hd := (hden_pos a b hab).ne'
      dsimp only [θ, θ', m] at hd ⊢; field_simp [hd]; ring
    · simp [hab]
  have hv_dist :
      (∑ a : Fin n, (α a : ℝ) * (h' a * rootMagnetization k (βc t₀) (hc t₀) (zc t₀) a +
        ∑ b : Fin n, if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
          (k a b : ℝ) * (θ' a b * m ⟨(b, a), hab.2⟩ + θ a b * m' ⟨(b, a), hab.2⟩) *
            (m ⟨(a, b), hab.1⟩ / (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩)) else 0)) =
      (∑ a : Fin n, (α a : ℝ) * h' a * rootMagnetization k (βc t₀) (hc t₀) (zc t₀) a) +
      (∑ a : Fin n, (α a : ℝ) * ∑ b : Fin n, if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
        (k a b : ℝ) * (θ' a b * m ⟨(b, a), hab.2⟩ + θ a b * m' ⟨(b, a), hab.2⟩) *
          (m ⟨(a, b), hab.1⟩ / (1 + θ a b * m ⟨(a, b), hab.1⟩ * m ⟨(b, a), hab.2⟩)) else 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc]
  linarith

private lemma hasDerivAt_bethePressure_of_diff_z {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α)
    (βc : ℝ → Matrix (Fin n) (Fin n) ℝ) (β' : Matrix (Fin n) (Fin n) ℝ)
    (hc : ℝ → Fin n → ℝ) (h' : Fin n → ℝ) (zc : ℝ → EdgeIdx k → ℝ) (t₀ : ℝ)
    (hβ_symm : ∀ a b, βc t₀ a b = βc t₀ b a)
    (hz_fp : IsBPFixedPoint k (βc t₀) (hc t₀) (zc t₀))
    (hβd : ∀ a b, HasDerivAt (fun s ↦ βc s a b) (β' a b) t₀)
    (hhd : ∀ a, HasDerivAt (fun s ↦ hc s a) (h' a) t₀)
    (hdiff : DifferentiableAt ℝ zc t₀) :
    HasDerivAt (fun s ↦ bethePressure k α (βc s) (hc s) (zc s))
      ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
          (if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
            (α a : ℝ) * (k a b : ℝ) * β' a b *
              edgeCorrelationLimit k (βc t₀) (zc t₀) a b hab.1 hab.2
          else 0) +
        ∑ a : Fin n, (α a : ℝ) * h' a * rootMagnetization k (βc t₀) (hc t₀) (zc t₀) a) t₀ :=
  hasDerivAt_bethePressure_curve hf βc β' hc h' zc (fun e ↦ deriv (fun s ↦ zc s e) t₀) t₀
    hβ_symm hz_fp hβd hhd fun e ↦ (differentiableAt_pi.mp hdiff e).hasDerivAt

/-- Stationarity of `bethePressure` with respect to the cavity messages $\boldsymbol{z}$ at any
belief-propagation fixed point (`Draft2.tex:1370-1386`, Eq. `eq:derivative_implicit2`). -/
theorem hasFDerivAt_bethePressure_z_eq_zero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ} {z : EdgeIdx k → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ_symm : ∀ a b, β a b = β b a)
    (hz_fp : IsBPFixedPoint k β h z) :
    HasFDerivAt (fun w : EdgeIdx k → ℝ ↦ bethePressure k α β h w)
      (0 : (EdgeIdx k → ℝ) →L[ℝ] ℝ) z := by
  have hcoord : ∀ e : EdgeIdx k, DifferentiableAt ℝ (fun w : EdgeIdx k → ℝ ↦ w e) z := fun e ↦
    differentiableAt_pi.mp
      (differentiableAt_id : DifferentiableAt ℝ (fun w : EdgeIdx k → ℝ ↦ w) z) e
  have hdiff : DifferentiableAt ℝ (fun w : EdgeIdx k → ℝ ↦ bethePressure k α β h w) z := by
    rw [show (fun w : EdgeIdx k → ℝ ↦ bethePressure k α β h w) = fun w ↦
        (-(1 / 2 : ℝ) * ∑ a : Fin n, (α a : ℝ) * ∑ b : Fin n,
          if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
            (k a b : ℝ) * (Real.log (1 - Real.tanh (β a b) ^ 2) / 2 +
              Real.log (1 + Real.tanh (β a b) *
                Real.tanh (w ⟨(a, b), hab.1⟩) * Real.tanh (w ⟨(b, a), hab.2⟩))) else 0) +
        ∑ a : Fin n, (α a : ℝ) * Real.log (betheKPlus Finset.univ (betheXVec k β w a) (h a)) from
      funext fun w ↦ by simp only [bethePressure_def, betheKPlus_xVec_eq hf.k_ne_zero_iff]]
    refine ((DifferentiableAt.fun_sum fun a _ ↦
      (DifferentiableAt.fun_sum fun b _ ↦ ?_).const_mul _).const_mul _).fun_add
      (DifferentiableAt.fun_sum fun a _ ↦ ?_)
    · by_cases hab : k a b ≠ 0 ∧ k b a ≠ 0
      · simp_rw [dite_eq_left hab]
        have hpos : 0 < 1 + Real.tanh (β a b) * Real.tanh (z ⟨(a, b), hab.1⟩) *
            Real.tanh (z ⟨(b, a), hab.2⟩) := by
          have ht0 := abs_tanh_lt_one (β a b)
          have ht1 := abs_tanh_lt_one (z ⟨(a, b), hab.1⟩)
          have ht2 := abs_tanh_lt_one (z ⟨(b, a), hab.2⟩)
          have h12 := mul_le_mul_of_nonneg_left ht1.le (abs_nonneg (Real.tanh (β a b)))
          have h123 := mul_le_mul_of_nonneg_left ht2.le
            (mul_nonneg (abs_nonneg (Real.tanh (β a b)))
              (abs_nonneg (Real.tanh (z ⟨(a, b), hab.1⟩))))
          have hlt : |Real.tanh (β a b) * Real.tanh (z ⟨(a, b), hab.1⟩) *
              Real.tanh (z ⟨(b, a), hab.2⟩)| < 1 := by
            rw [abs_mul, abs_mul]; linarith
          linarith [(abs_lt.mp hlt).1]
        have ht1 := (Real.hasDerivAt_tanh _).differentiableAt.comp z (hcoord ⟨(a, b), hab.1⟩)
        have ht2 := (Real.hasDerivAt_tanh _).differentiableAt.comp z (hcoord ⟨(b, a), hab.2⟩)
        exact (((ht1.const_mul _).fun_mul ht2).const_add 1 |>.log hpos.ne').const_add _
          |>.const_mul _
      · simp_rw [dite_eq_right hab]; exact differentiableAt_const _
    · have hKP_pos : 0 < betheKPlus Finset.univ (betheXVec k β z a) (h a) :=
        betheKPlus_pos (s := Finset.univ) (fun j _ ↦ abs_betheXVec_lt_one k β z a j) (h a)
      have hdx : ∀ j : Σ b : Fin n, Fin (k a b),
          DifferentiableAt ℝ (fun w : EdgeIdx k → ℝ ↦ betheXVec k β w a j) z := fun j ↦ by
        dsimp only [betheXVec]; by_cases hb : k j.1 a ≠ 0
        · simp_rw [dite_eq_left hb]
          exact ((Real.hasDerivAt_tanh _).differentiableAt.comp z (hcoord _)).const_mul _
        · simp_rw [dite_eq_right hb]; exact differentiableAt_const _
      have hKP : DifferentiableAt ℝ
          (fun w : EdgeIdx k → ℝ ↦ betheKPlus Finset.univ (betheXVec k β w a) (h a)) z := by
        simp_rw [betheKPlus_def]
        have hprod : ∀ (u : Finset (Σ b : Fin n, Fin (k a b)))
            (g : (Σ b : Fin n, Fin (k a b)) → (EdgeIdx k → ℝ) → ℝ),
            (∀ j ∈ u, DifferentiableAt ℝ (g j) z) →
            DifferentiableAt ℝ (fun w : EdgeIdx k → ℝ ↦ ∏ j ∈ u, g j w) z := by
          intro u g hg; classical
          induction u using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            simp_rw [Finset.prod_insert hj]
            exact (hg j (Finset.mem_insert_self j s)).mul
              (ih fun l hl ↦ hg l (Finset.mem_insert_of_mem hl))
        have hp1 := hprod Finset.univ (fun j w ↦ 1 + betheXVec k β w a j) fun j _ ↦
          (differentiableAt_const (1 : ℝ)).add (hdx j)
        have hp2 := hprod Finset.univ (fun j w ↦ 1 - betheXVec k β w a j) fun j _ ↦
          (differentiableAt_const (1 : ℝ)).sub (hdx j)
        exact (hp1.const_mul _).fun_add (hp2.const_mul _)
      exact (hKP.log hKP_pos.ne').const_mul _
  have hzero : fderiv ℝ (fun w : EdgeIdx k → ℝ ↦ bethePressure k α β h w) z = 0 := by
    ext v
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • v) v (0 : ℝ) := by
      simpa only [one_smul, add_comm z, id_eq] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const v).add_const z
    have hf0 : HasFDerivAt (fun w : EdgeIdx k → ℝ ↦ bethePressure k α β h w)
        (fderiv ℝ (fun w : EdgeIdx k → ℝ ↦ bethePressure k α β h w) z) (z + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hd1 : HasDerivAt (fun s : ℝ ↦ bethePressure k α β h (z + s • v))
        ((fderiv ℝ (fun w : EdgeIdx k → ℝ ↦ bethePressure k α β h w) z) v) (0 : ℝ) := by
      simpa only [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 hline
    have hd2 : HasDerivAt (fun s : ℝ ↦ bethePressure k α β h (z + s • v)) 0 0 := by
      simpa using hasDerivAt_bethePressure_curve hf (fun _ ↦ β) 0 (fun _ ↦ h) 0
        (fun s ↦ z + s • v) v 0 hβ_symm (by simpa using hz_fp)
        (fun a b ↦ hasDerivAt_const 0 (β a b)) (fun a ↦ hasDerivAt_const 0 (h a))
        (fun e ↦ by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v e)).const_add (z e))
    exact hd1.unique hd2
  simpa only [hzero] using hdiff.hasFDerivAt

private lemma edgeCorrelationLimit_symm {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, β a b = β b a) (z : EdgeIdx k → ℝ)
    (a b : Fin n) (hab : k a b ≠ 0) (hba : k b a ≠ 0) :
    edgeCorrelationLimit k β z a b hab hba = edgeCorrelationLimit k β z b a hba hab := by
  rw [edgeCorrelationLimit_eq_div, edgeCorrelationLimit_eq_div, hβ a b]; ring

private lemma symmIndicator_eq_zero {n : ℕ} {a b c d : Fin n} (h : s(c, d) ≠ s(a, b)) :
    symmIndicator a b c d = 0 := by
  rw [symmIndicator_def, ite_eq_right h]

private lemma sum_symm_mul_symmIndicator {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ a b, F a b = F b a) (b b' : Fin n) :
    (1 / 2 : ℝ) * ∑ a : Fin n, ∑ c : Fin n, F a c * symmIndicator b b' a c =
      F b b' / (if b = b' then (2 : ℝ) else 1) := by
  by_cases hEq : b = b'
  · subst hEq
    have hterm : ∀ a c : Fin n,
        F a c * symmIndicator b b a c = if a = b then (if c = b then F b b else 0) else 0 :=
      fun a c ↦ by
        rw [symmIndicator_def]; by_cases ha : a = b <;> by_cases hc : c = b <;> simp [ha, hc]
    simp [hterm]; ring
  · have hterm : ∀ a c : Fin n, F a c * symmIndicator b b' a c =
        (if a = b then (if c = b' then F b b' else 0) else 0) +
        (if a = b' then (if c = b then F b' b else 0) else 0) := fun a c ↦ by
      rw [symmIndicator_def]; by_cases ha : a = b <;> by_cases hc : c = b' <;>
        by_cases ha' : a = b' <;> by_cases hc' : c = b <;>
        simp [ha, hc, ha', hc', hEq, Ne.symm hEq]
    simp [hterm, Finset.sum_add_distrib, hEq, hF b' b]; ring

/-- Partial derivative of the Bethe pressure $p(\boldsymbol{\beta}, \boldsymbol{h})$ with respect to
a single symmetric coupling entry $\beta_{bb'}$ (`Draft2.tex:1264`, Eq. `derivative_functional`). -/
theorem hasDerivAt_bethePressure_betaEntry {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a)))
    {b b' : Fin n} (hbb' : k b b' ≠ 0) (hb'b : k b' b ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦ bethePressure k α (β + s • symmIndicator b b') h
        (bpPosFixedPoint k (β + s • symmIndicator b b') h))
      (((α b : ℝ) * (k b b' : ℝ) / (if b = b' then (2 : ℝ) else 1)) *
        edgeCorrelationLimit k β (bpPosFixedPoint k β h) b b' hbb' hb'b) 0 := by
  have hcurve := hasDerivAt_bethePressure_of_diff_z hf (fun s : ℝ ↦ β + s • symmIndicator b b')
    (symmIndicator b b') (fun _ ↦ h) 0
    (fun s : ℝ ↦ bpPosFixedPoint k (β + s • symmIndicator b b') h) (0 : ℝ)
    (by simpa using hβ.symm) (by simpa using isBPFixedPoint_bpPosFixedPoint hβ.nonneg)
    (fun a c ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (symmIndicator b b' a c)).const_add (β a c))
    (fun a ↦ hasDerivAt_const (0 : ℝ) (h a))
    (differentiableAt_bpPosFixedPoint_betaEntry hf hβ hh hbb')
  refine hcurve.congr_deriv ?_
  simp only [Pi.zero_apply, zero_smul, add_zero, mul_zero, zero_mul, Finset.sum_const_zero]
  let F : Fin n → Fin n → ℝ := fun a c ↦
    if hac : k a c ≠ 0 ∧ k c a ≠ 0 then
      (α a : ℝ) * (k a c : ℝ) *
        edgeCorrelationLimit k β (bpPosFixedPoint k β h) a c hac.1 hac.2
    else 0
  have hF_symm : ∀ a c, F a c = F c a := fun a c ↦ by
    dsimp only [F]; by_cases hac : k a c ≠ 0 ∧ k c a ≠ 0
    · rw [dite_eq_left hac, dite_eq_left ⟨hac.2, hac.1⟩,
        show (α a : ℝ) * (k a c : ℝ) = (α c : ℝ) * (k c a : ℝ) by
          exact_mod_cast hf.detailed_balance a c, edgeCorrelationLimit_symm k hβ.symm]
    · rw [dite_eq_right hac, dite_eq_right fun h ↦ hac ⟨h.2, h.1⟩]
  have hrew : (∑ a : Fin n, ∑ c : Fin n, if hac : k a c ≠ 0 ∧ k c a ≠ 0 then
        (α a : ℝ) * (k a c : ℝ) * symmIndicator b b' a c *
          edgeCorrelationLimit k β (bpPosFixedPoint k β h) a c hac.1 hac.2 else 0) =
      ∑ a : Fin n, ∑ c : Fin n, F a c * symmIndicator b b' a c :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      dsimp only [F]; split_ifs <;> ring
  rw [hrew, sum_symm_mul_symmIndicator F hF_symm b b']
  dsimp only [F]; rw [dite_eq_left ⟨hbb', hb'b⟩]; ring

/-- Derivative of $s \mapsto p(s\boldsymbol{\beta}, \boldsymbol{h})$ along the coupling ray at every
$t > 0$. -/
theorem hasDerivAt_bethePressure_scale {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a)))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ bethePressure k α (s • β) h (bpPosFixedPoint k (s • β) h))
      (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        β a b * ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
          (if hab : k a b ≠ 0 then
            edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h) a b hab
              ((hf.k_ne_zero_iff a b).mp hab)
          else 0)) t := by
  have hβt_nn : ∀ a b, 0 ≤ (t • β) a b := fun a b ↦ mul_nonneg ht.le (hβ.nonneg a b)
  have hβt_symm : ∀ a b, (t • β) a b = (t • β) b a := fun a b ↦ by simp [hβ.symm a b]
  have hcurve := hasDerivAt_bethePressure_of_diff_z hf (fun s ↦ s • β) β (fun _ ↦ h) 0
    (fun s ↦ bpPosFixedPoint k (s • β) h) t
    hβt_symm (isBPFixedPoint_bpPosFixedPoint hβt_nn)
    (fun a b ↦ by simpa using (hasDerivAt_id t).mul_const (β a b))
    (fun a ↦ hasDerivAt_const t (h a))
    (differentiableAt_bpPosFixedPoint_scale hf hβ hh ht)
  refine hcurve.congr_deriv ?_
  simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  let F : Fin n → Fin n → ℝ := fun a b ↦
    if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
      (α a : ℝ) * (k a b : ℝ) * β a b *
        edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h) a b hab.1 hab.2
    else 0
  have hF_symm : ∀ a b, F a b = F b a := fun a b ↦ by
    dsimp only [F]; by_cases hab : k a b ≠ 0 ∧ k b a ≠ 0
    · rw [dite_eq_left hab, dite_eq_left ⟨hab.2, hab.1⟩,
        show (α a : ℝ) * (k a b : ℝ) = (α b : ℝ) * (k b a : ℝ) by
          exact_mod_cast hf.detailed_balance a b, hβ.symm a b, edgeCorrelationLimit_symm k hβt_symm]
    · rw [dite_eq_right hab, dite_eq_right fun h ↦ hab ⟨h.2, h.1⟩]
  have htri : (1 / 2 : ℝ) * ∑ a : Fin n, ∑ c : Fin n, F a c =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        F a b / (if a = b then (2 : ℝ) else 1) := by
    have hsplit : ∀ a : Fin n, (∑ c : Fin n, F a c) =
        (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ a ≤ c), F a c) +
        (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < a), F a c) := fun a ↦ by
      simpa only [not_le] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin n ↦ a ≤ c) (F a)).symm
    have hlt_eq : (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < a), F a c) =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a < b), F a b := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        by_cases hlt : a < b <;> simp [hlt, hF_symm]
    have hle_split : ∀ a : Fin n,
        (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b), F a b) +
        (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a < b), F a b) =
        2 * ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
          F a b / (if a = b then (2 : ℝ) else 1) := fun a ↦ by
      simp only [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [hlt, hlt.le, hlt.ne]; ring
      · simp; ring
      · simp [not_le.mpr hgt, not_lt.mpr hgt.le]
    simp_rw [hsplit, Finset.sum_add_distrib, hlt_eq, ← Finset.sum_add_distrib, hle_split,
      ← Finset.mul_sum]; ring
  rw [htri]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [F]; by_cases hab : k a b ≠ 0
  · rw [dite_eq_left ⟨hab, (hf.k_ne_zero_iff a b).mp hab⟩, dite_eq_left hab]; ring
  · rw [dite_eq_right fun h ↦ hab h.1, dite_eq_right hab, zero_div, mul_zero]

private lemma continuous_bethePressure_prod {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α) (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    Continuous (fun p : ℝ × (EdgeIdx k → ℝ) ↦ bethePressure k α (p.1 • β) h p.2) := by
  simp_rw [bethePressure_def]
  refine (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
    continuous_const.mul (continuous_finsetSum _ fun b _ ↦ ?_))).add
    (continuous_finsetSum _ fun a _ ↦ continuous_const.mul ?_)
  · by_cases hab : k a b ≠ 0 ∧ k b a ≠ 0
    · simp_rw [dite_eq_left hab]
      have h1 : Continuous (fun p : ℝ × (EdgeIdx k → ℝ) ↦
          Real.log (1 - Real.tanh ((p.1 • β) a b) ^ 2) / 2) := by
        refine (Continuous.log ?_ fun p ↦ ?_).div_const 2
        · exact continuous_const.sub
            ((Real.continuous_tanh.comp (continuous_fst.mul continuous_const)).pow 2)
        · dsimp only [Matrix.smul_apply, smul_eq_mul]
          rw [Real.one_sub_tanh_sq]; exact (div_pos zero_lt_one (pow_pos (Real.cosh_pos _) 2)).ne'
      have h2 : Continuous (fun p : ℝ × (EdgeIdx k → ℝ) ↦
          Real.log (1 + Real.tanh ((p.1 • β) a b) *
            Real.tanh (p.2 ⟨(a, b), hab.1⟩) * Real.tanh (p.2 ⟨(b, a), hab.2⟩))) := by
        refine Continuous.log (continuous_const.add
          (((Real.continuous_tanh.comp (continuous_fst.mul continuous_const)).mul
            (Real.continuous_tanh.comp ((continuous_apply _).comp continuous_snd))).mul
            (Real.continuous_tanh.comp ((continuous_apply _).comp continuous_snd)))) fun p ↦ ?_
        have hlt : |Real.tanh ((p.1 • β) a b) * Real.tanh (p.2 ⟨(a, b), hab.1⟩) *
              Real.tanh (p.2 ⟨(b, a), hab.2⟩)| < 1 := by
          have ht0 := abs_tanh_lt_one ((p.1 • β) a b)
          have ht1 := abs_tanh_lt_one (p.2 ⟨(a, b), hab.1⟩)
          have ht2 := abs_tanh_lt_one (p.2 ⟨(b, a), hab.2⟩)
          have h12 := mul_le_mul_of_nonneg_left ht1.le
            (abs_nonneg (Real.tanh ((p.1 • β) a b)))
          have h123 := mul_le_mul_of_nonneg_left ht2.le
            (mul_nonneg (abs_nonneg (Real.tanh ((p.1 • β) a b)))
              (abs_nonneg (Real.tanh (p.2 ⟨(a, b), hab.1⟩))))
          rw [abs_mul, abs_mul]; linarith
        linarith [(abs_lt.mp hlt).1]
      exact continuous_const.mul (h1.add h2)
    · simp_rw [dite_eq_right hab]; exact continuous_const
  · have hKP_cont : Continuous (fun p : ℝ × (EdgeIdx k → ℝ) ↦
        betheKPlus Finset.univ (betheXVec k (p.1 • β) p.2 a) (h a)) := by
      simp_rw [betheKPlus_def]
      have hxj : ∀ j : Σ b : Fin n, Fin (k a b),
          Continuous (fun p : ℝ × (EdgeIdx k → ℝ) ↦ betheXVec k (p.1 • β) p.2 a j) := fun j ↦ by
        dsimp only [betheXVec]; by_cases hb : k j.1 a ≠ 0
        · simp_rw [dite_eq_left hb]
          exact (Real.continuous_tanh.comp (continuous_fst.mul continuous_const)).mul
            (Real.continuous_tanh.comp ((continuous_apply _).comp continuous_snd))
        · simp_rw [dite_eq_right hb]; exact continuous_const
      exact (continuous_const.mul (continuous_finsetProd _ fun j _ ↦
          continuous_const.add (hxj j))).add
        (continuous_const.mul (continuous_finsetProd _ fun j _ ↦
          continuous_const.sub (hxj j)))
    simpa only [betheKPlus_xVec_eq hf.k_ne_zero_iff] using
      hKP_cont.log fun p ↦ (betheKPlus_pos (fun j _ ↦ abs_betheXVec_lt_one _ _ _ _ j) _).ne'

/-- Continuity of $t \mapsto p(t\boldsymbol{\beta}, \boldsymbol{h})$ on $[0, 1]$ (including the
endpoint $t = 0$). -/
theorem continuousOn_bethePressure_scale {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a))) :
    ContinuousOn (fun t : ℝ ↦ bethePressure k α (t • β) h (bpPosFixedPoint k (t • β) h))
      (Set.Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · have hz_tend : Filter.Tendsto (fun s : ℝ ↦ bpPosFixedPoint k (s • β) h)
        (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 fun e : EdgeIdx k ↦ h e.1.1) := by
      rw [tendsto_pi_nhds]; intro e
      let C : ℝ := ∑ c : Fin n, if k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) * β e.1.1 c else 0
      have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          h e.1.1 - s * C ≤ bpPosFixedPoint k (s • β) h e ∧
          bpPosFixedPoint k (s • β) h e ≤ h e.1.1 + s * C := fun s hs ↦ by
        have hsβ : ∀ a b, 0 ≤ (s • β) a b := fun a b ↦ mul_nonneg hs.1 (hβ.nonneg a b)
        have htend_s := tendsto_pi_nhds.mp (tendsto_bpIterReal_top k h hsβ) e
        have hsum_eq : (∑ c : Fin n, if k c e.1.1 ≠ 0 then
              ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) * (s • β) e.1.1 c else 0) =
            s * C := by
          dsimp only [C]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hc : k c e.1.1 ≠ 0
          · rw [ite_eq_left hc, ite_eq_left hc, Matrix.smul_apply, smul_eq_mul]; ring
          · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
        rw [bpPosFixedPoint_def]
        exact ⟨ge_of_tendsto htend_s (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ by
            have := (bpIterReal_bounds k h hsβ (fun _ ↦ ⊤) hm e).1
            rw [hsum_eq] at this; exact this⟩),
          le_of_tendsto htend_s (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ by
            have := (bpIterReal_bounds k h hsβ (fun _ ↦ ⊤) hm e).2
            rw [hsum_eq] at this; exact this⟩)⟩
      have hid : Filter.Tendsto (fun s : ℝ ↦ s) (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 (0 : ℝ)) :=
        continuousWithinAt_id
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [zero_mul, sub_zero] using (tendsto_const_nhds.sub (hid.mul_const C)))
        (by simpa only [zero_mul, add_zero] using (tendsto_const_nhds.add (hid.mul_const C)))
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hbd s hs).1)
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hbd s hs).2)
    have h0eq : bethePressure k α ((0 : ℝ) • β) h (fun e ↦ h e.1.1) =
        bethePressure k α ((0 : ℝ) • β) h (bpPosFixedPoint k ((0 : ℝ) • β) h) := by
      simp only [zero_smul, bethePressure_zero_beta hf]
    simpa only [ContinuousWithinAt, Function.comp_def, id_eq, h0eq] using
      (continuous_bethePressure_prod hf β h).continuousAt.tendsto.comp
        ((continuousWithinAt_id (s := Set.Icc (0 : ℝ) 1) (x := (0 : ℝ))).prodMk_nhds hz_tend)
  · exact (hasDerivAt_bethePressure_scale hf hβ hh htpos).continuousAt.continuousWithinAt

/-- Partial derivative of the Bethe pressure $p(\boldsymbol{\beta}, \boldsymbol{h})$ with respect to
external field $h_a$ equals $\alpha_a \tanh(z_a)$ (`Draft2.tex:1410-1415`). -/
theorem hasDerivAt_bethePressure_field {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ c : Fin n, 0 < h c) ∨
      ((∀ c : Fin n, 0 ≤ h c) ∧ (∃ c₀ : Fin n, 0 < h c₀) ∧ (∀ c : Fin n, 2 ≤ classDeg k c)))
    (a : Fin n) :
    HasDerivAt
      (fun x : ℝ ↦ bethePressure k α β (Function.update h a x)
        (bpPosFixedPoint k β (Function.update h a x)))
      ((α a : ℝ) * rootMagnetization k β h (bpPosFixedPoint k β h) a) (h a) := by
  have hupd0 : Function.update h a (h a) = h := Function.update_eq_self a h
  have hcurve := hasDerivAt_bethePressure_of_diff_z hf (fun _ ↦ β) 0
    (fun x ↦ Function.update h a x) (fun c ↦ if c = a then 1 else 0)
    (fun x ↦ bpPosFixedPoint k β (Function.update h a x)) (h a)
    hβ.symm (by simpa only [hupd0] using isBPFixedPoint_bpPosFixedPoint hβ.nonneg)
    (fun b c ↦ hasDerivAt_const (h a) (β b c))
    (fun c ↦ by
      by_cases hca : c = a
      · subst hca; simpa using hasDerivAt_id' (h c)
      · simpa [hca] using hasDerivAt_const (h a) (h c))
    (differentiableAt_bpPosFixedPoint_field hf hβ hh a)
  refine hcurve.congr_deriv ?_
  have h0sum : ∀ a₁ : Fin n, (∑ b₁ : Fin n, if hab : k a₁ b₁ ≠ 0 ∧ k b₁ a₁ ≠ 0 then
      (α a₁ : ℝ) * (k a₁ b₁ : ℝ) * (0 : Matrix (Fin n) (Fin n) ℝ) a₁ b₁ *
        edgeCorrelationLimit k β (bpPosFixedPoint k β (Function.update h a (h a)))
          a₁ b₁ hab.1 hab.2 else 0) = 0 :=
    fun a₁ ↦ Finset.sum_eq_zero fun b₁ _ ↦ by split_ifs <;> simp
  simp_rw [h0sum, Finset.sum_const_zero, mul_zero, zero_add, hupd0]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ a) hnot

end BethePressureDerivatives

end Papers.arxiv_2403_14307
