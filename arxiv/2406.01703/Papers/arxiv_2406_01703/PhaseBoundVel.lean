module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.EnsembleAlg
public import Papers.arxiv_2406_01703.MonotoneInteraction
public import Papers.arxiv_2406_01703.System

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Pointwise Velocity and Ensemble Estimates for Delayed Kuramoto Oscillators

This module develops the structural constants, extremal natural-frequency bounds, permuted
ensemble time derivatives, and pointwise upper/lower velocity estimates needed for Lemma 2.3 of
Carty, Choi, Cicolani, and Pignotti (`arXiv:2406.01703v1`, Section 2).

## Main declarations

* `Papers.«arxiv-2406.01703».kuramotoC`, `kuramotoC_def`, `kuramotoC_pos`: the structural
  constant $c := (\bar{a}_1 + 1)\,\xi / \sin\xi$.
* `Papers.«arxiv-2406.01703».maxNatFreq`, `minNatFreq`, `maxNatFreq_sub_minNatFreq_le`: extremal
  natural frequencies and spread bound $\Omega_M - \Omega_m \le D(\Omega)$.
* `Papers.«arxiv-2406.01703».hasDerivAt_permQ`, `upperEnsemble_vel_le`,
  `lowerEnsemble_last_vel_ge`, `pointwise_permQ_vel_le`: time differentiation of permuted
  convex-combination ensembles and pointwise upper/lower velocity estimates.

## Source correspondence

* Section 2, Lemma 2.3 (`\label{Main_Strong}`, `\label{claim_main}`, `\label{ineq_Q0}`):
  `kuramotoC`, `maxNatFreq`, `minNatFreq`, `hasDerivAt_permQ`, `upperEnsemble_vel_le`,
  `lowerEnsemble_last_vel_ge`, `pointwise_permQ_vel_le`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Filter Finset Metric Real Set
open scoped Topology

section ConstantsAndParameters

/-- Structural constant `c := (upperCoeff N η 0 + 1) * ξ / Real.sin ξ` appearing in the
strongly connected phase-diameter estimate. -/
noncomputable def kuramotoC (N : ℕ) (η ξ : ℝ) : ℝ :=
  (upperCoeff N η 0 + 1) * ξ / Real.sin ξ

/-- Definitional unfolding of `kuramotoC`. -/
theorem kuramotoC_def (N : ℕ) (η ξ : ℝ) :
    kuramotoC N η ξ = (upperCoeff N η 0 + 1) * ξ / Real.sin ξ :=
  rfl

/-- Strict positivity of `kuramotoC N η ξ` when `0 ≤ η` and `0 < ξ < Real.pi`. -/
theorem kuramotoC_pos (N : ℕ) {η ξ : ℝ} (hη : 0 ≤ η) (hξ_pos : 0 < ξ) (hξ_pi : ξ < Real.pi) :
    0 < kuramotoC N η ξ := by
  rw [kuramotoC_def]
  have h1 : 0 < upperCoeff N η 0 + 1 := by linarith [upperCoeff_nonneg N hη 0]
  have hsin : 0 < Real.sin ξ := Real.sin_pos_of_pos_of_lt_pi hξ_pos hξ_pi
  positivity

/-- Maximum natural frequency `Ω_M := max_i Ω_i` (and `0` when `N = 0`). -/
noncomputable def maxNatFreq {N : ℕ} (Ω : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ Ω
  else 0

/-- Supremum characterization of `maxNatFreq` when `Fin N` is nonempty. -/
theorem maxNatFreq_def {N : ℕ} [Nonempty (Fin N)] (Ω : Fin N → ℝ) :
    maxNatFreq Ω = (Finset.univ : Finset (Fin N)).sup' Finset.univ_nonempty Ω := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [maxNatFreq, dite_eq_left hN]

/-- Every natural frequency `Ω i` is bounded above by `maxNatFreq Ω`. -/
theorem le_maxNatFreq {N : ℕ} (Ω : Fin N → ℝ) (i : Fin N) : Ω i ≤ maxNatFreq Ω := by
  let _ : Nonempty (Fin N) := ⟨i⟩
  rw [maxNatFreq_def]
  exact Finset.le_sup' Ω (Finset.mem_univ i)

/-- Minimum natural frequency `Ω_m := min_i Ω_i` (and `0` when `N = 0`). -/
noncomputable def minNatFreq {N : ℕ} (Ω : Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ Ω
  else 0

/-- Infimum characterization of `minNatFreq` when `Fin N` is nonempty. -/
theorem minNatFreq_def {N : ℕ} [Nonempty (Fin N)] (Ω : Fin N → ℝ) :
    minNatFreq Ω = (Finset.univ : Finset (Fin N)).inf' Finset.univ_nonempty Ω := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [minNatFreq, dite_eq_left hN]

/-- Every natural frequency `Ω i` is bounded below by `minNatFreq Ω`. -/
theorem minNatFreq_le {N : ℕ} (Ω : Fin N → ℝ) (i : Fin N) : minNatFreq Ω ≤ Ω i := by
  let _ : Nonempty (Fin N) := ⟨i⟩
  rw [minNatFreq_def]
  exact Finset.inf'_le Ω (Finset.mem_univ i)

/-- The spread `maxNatFreq Ω - minNatFreq Ω` is bounded above by `natFreqDiam Ω`. -/
theorem maxNatFreq_sub_minNatFreq_le {N : ℕ} (Ω : Fin N → ℝ) :
    maxNatFreq Ω - minNatFreq Ω ≤ natFreqDiam Ω := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [maxNatFreq_def, minNatFreq_def]
    obtain ⟨i_max, -, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Ω
    obtain ⟨i_min, -, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty Ω
    rw [hmax, hmin]
    exact (le_abs_self _).trans (abs_sub_le_natFreqDiam Ω i_max i_min)
  · rw [maxNatFreq, minNatFreq, dite_eq_right hN, dite_eq_right hN, sub_zero]
    exact natFreqDiam_nonneg Ω

private lemma maxNatFreq_neg {N : ℕ} (Ω : Fin N → ℝ) :
    maxNatFreq (fun i => -Ω i) = -minNatFreq Ω := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [maxNatFreq_def, minNatFreq_def]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => neg_le_neg (Finset.inf'_le Ω (Finset.mem_univ i))
    · rw [neg_le]
      refine Finset.le_inf' _ _ fun i _ =>
        neg_le.mp (Finset.le_sup' (fun j => -Ω j) (Finset.mem_univ i))
  · rw [maxNatFreq, minNatFreq, dite_eq_right hN, dite_eq_right hN, neg_zero]

private lemma vecDiam_perm {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    vecDiam (fun k => x (σ k)) = vecDiam x :=
  vecDiam_comp_perm x σ

private lemma two_lt_kuramotoC {N : ℕ} (hN : 2 ≤ N) {η ξ : ℝ} (hη : 2 < η)
    (hξ_pos : 0 < ξ) (hξ_pi : ξ < Real.pi) :
    2 < kuramotoC N η ξ := by
  rw [kuramotoC_def]
  have hη_nn : 0 ≤ η := by linarith
  have huc_eq : upperCoeff N η 0 = η * ((2 * N - 0 : ℕ) : ℝ) * (upperCoeff N η 1 + 1) :=
    upperCoeff_of_lt (by omega : 0 + 1 < N)
  have h2N : (4 : ℝ) ≤ ((2 * N - 0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * N - 0)
  have huc1 : 1 ≤ upperCoeff N η 1 + 1 := by linarith [upperCoeff_nonneg N hη_nn 1]
  have h4η : 8 < η * ((2 * N - 0 : ℕ) : ℝ) := by nlinarith
  have huc0 : 8 < upperCoeff N η 0 := by
    rw [huc_eq]
    nlinarith
  have h1 : 2 < upperCoeff N η 0 + 1 := by linarith
  have hsin_pos : 0 < Real.sin ξ := Real.sin_pos_of_pos_of_lt_pi hξ_pos hξ_pi
  have hdiv : 1 < ξ / Real.sin ξ := (one_lt_div hsin_pos).mpr (Real.sin_lt hξ_pos)
  calc
    (2 : ℝ) = 2 * 1 := (mul_one 2).symm
    _ < (upperCoeff N η 0 + 1) * (ξ / Real.sin ξ) :=
        mul_lt_mul' h1.le hdiv (by norm_num) (by linarith)
    _ = (upperCoeff N η 0 + 1) * ξ / Real.sin ξ := by ring

/-- Lower bound `2 < η` whenever `0 ≤ ζ < ξ` and `η` exceeds `2 / (1 - ζ / ξ)` via the
three-way `max` threshold. -/
lemma two_lt_eta_of_max {ζ ξ Rωτ η : ℝ} (hζ : 0 ≤ ζ) (hζξ : ζ < ξ)
    (hη : max (1 / Real.sin ξ) (max (1 / Real.cos Rωτ) (2 / (1 - ζ / ξ))) < η) :
    2 < η := by
  have hξ_pos : 0 < ξ := lt_of_le_of_lt hζ hζξ
  have h1sub_pos : 0 < 1 - ζ / ξ := sub_pos.mpr ((div_lt_one hξ_pos).mpr hζξ)
  have h1sub_le : 1 - ζ / ξ ≤ 1 := sub_le_self 1 (div_nonneg hζ hξ_pos.le)
  have h2_le : 2 ≤ 2 / (1 - ζ / ξ) := (le_div_iff₀ h1sub_pos).mpr (by linarith)
  exact lt_of_le_of_lt h2_le (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hη)

/-- Algebraic parameter consequences of the small-delay and large-coupling inequalities for
`2 ≤ N`, yielding `Rωτ < (ζ - D0) / 2`, `Rωτ < Real.pi / 4`, `1 / 2 < Real.cos Rωτ`, and
strict asymptotic contraction below `(1 - 2 / η) * dInf < ζ`. -/
lemma lemma23_params {N : ℕ} (hN : 2 ≤ N) {D0 ζ ξ dInf η κ A Rωτ : ℝ}
    (hD0_nn : 0 ≤ D0) (hD0ζ : D0 < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_pi : dInf < Real.pi / 2) (hdInf_D0 : dInf < D0)
    (hκ : 0 < κ) (hA_nn : 0 ≤ A) (hRωτ_nn : 0 ≤ Rωτ) (hdelay : dInf + Rωτ < Real.pi / 2)
    (hη : max (1 / Real.sin ξ) (max (1 / Real.cos Rωτ) (2 / (1 - ζ / ξ))) < η)
    (htan : Real.tan Rωτ <
      (1 - 2 / η) * dInf / ((1 + ζ / (ζ - D0)) * 2 * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hκ_low :
      (1 + ζ / (ζ - D0)) *
        (A * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ / (2 * Real.cos Rωτ)) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    Rωτ < (ζ - D0) / 2 ∧ Rωτ < Real.pi / 4 ∧ 1 / 2 < Real.cos Rωτ ∧
      A * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ / (2 * κ * Real.cos Rωτ) < (1 - 2 / η) * dInf ∧
      (1 - 2 / η) * dInf < ζ ∧ ζ / (1 - 2 / η) < ξ := by
  have hζ_pos : 0 < ζ := lt_of_le_of_lt hD0_nn hD0ζ
  have hξ_pos : 0 < ξ := lt_trans hζ_pos hζξ
  have hη_gt2 : 2 < η := two_lt_eta_of_max hζ_pos.le hζξ hη
  have hη_pos : 0 < η := by linarith
  have hβ_pos : 0 < 1 - 2 / η := sub_pos.mpr ((div_lt_one hη_pos).mpr hη_gt2)
  have hβ_lt1 : 1 - 2 / η < 1 := sub_lt_self 1 (div_pos two_pos hη_pos)
  have hc_gt2 : 2 < kuramotoC N η ξ := two_lt_kuramotoC hN hη_gt2 hξ_pos hξ
  have hc_pos : 0 < kuramotoC N η ξ := by linarith
  have hNm1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by linarith
  have hζD0_pos : 0 < ζ - D0 := sub_pos.mpr hD0ζ
  have h1plus_ge2 : 2 ≤ 1 + ζ / (ζ - D0) := by
    have : 1 ≤ ζ / (ζ - D0) := (one_le_div hζD0_pos).mpr (by linarith)
    linarith
  have hle_tan : Rωτ ≤ Real.tan Rωτ := Real.le_tan hRωτ_nn (by linarith)
  have htan_quarter : Real.tan Rωτ < 1 / 4 := by
    have hdInf_lt2 : dInf < 2 := by
      have hpi2 : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
      linarith
    have hnum_lt : (1 - 2 / η) * dInf < 2 := by nlinarith
    have h4 : (4 : ℝ) ≤ (1 + ζ / (ζ - D0)) * 2 := by linarith
    have h4N : (4 : ℝ) ≤ (1 + ζ / (ζ - D0)) * 2 * ((N - 1 : ℕ) : ℝ) := by nlinarith
    have hden_gt : 8 < (1 + ζ / (ζ - D0)) * 2 * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ := by
      nlinarith
    have hdiv_lt :
        (1 - 2 / η) * dInf / ((1 + ζ / (ζ - D0)) * 2 * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ) <
          2 / 8 :=
      (div_lt_div_of_pos_right hnum_lt (by positivity)).trans
        (div_lt_div_of_pos_left zero_lt_two (by positivity) hden_gt)
    linarith
  have hRωτ_pi4 : Rωτ < Real.pi / 4 := by linarith [Real.two_le_pi]
  have hcos_gt : 1 / 2 < Real.cos Rωτ := by
    have hpi3 : Rωτ < Real.pi / 3 := by linarith [Real.two_le_pi]
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hRωτ_nn (by linarith [Real.pi_pos]) hpi3
    rwa [Real.cos_pi_div_three] at hlt
  have hcos_pos : 0 < Real.cos Rωτ := by linarith
  have hRωτ_zeta : Rωτ < (ζ - D0) / 2 := by
    have h2ζ_pos : 0 < 2 * ζ - D0 := by linarith
    have hnum_lt : (1 - 2 / η) * dInf < 2 * ζ - D0 := by nlinarith
    have h2Nc_gt2 : 2 < 2 * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ := by nlinarith
    have hden_eq :
        (1 + ζ / (ζ - D0)) * 2 * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ =
          (2 * ζ - D0) / (ζ - D0) * (2 * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ) := by
      field_simp; ring
    have hden_gt :
        (2 * ζ - D0) / (ζ - D0) * 2 <
          (1 + ζ / (ζ - D0)) * 2 * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ := by
      rw [hden_eq]
      exact mul_lt_mul_of_pos_left h2Nc_gt2 (div_pos h2ζ_pos hζD0_pos)
    have hrhs_lt :
        (1 - 2 / η) * dInf / ((1 + ζ / (ζ - D0)) * 2 * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ) <
          (2 * ζ - D0) / ((2 * ζ - D0) / (ζ - D0) * 2) :=
      (div_lt_div_of_pos_right hnum_lt (by positivity)).trans
        (div_lt_div_of_pos_left h2ζ_pos (by positivity) hden_gt)
    have hsimp : (2 * ζ - D0) / ((2 * ζ - D0) / (ζ - D0) * 2) = (ζ - D0) / 2 := by
      field_simp
    linarith
  have hβdInf_pos : 0 < (1 - 2 / η) * dInf := mul_pos hβ_pos hdInf_pos
  let L : ℝ := A * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ / (2 * κ * Real.cos Rωτ)
  have hL_nn : 0 ≤ L := by positivity
  have hL_eq :
      A * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ / (2 * Real.cos Rωτ) = κ * L := by
    dsimp only [L]; field_simp
  have hL_lt : L < (1 - 2 / η) * dInf := by
    have hκ_div : (1 + ζ / (ζ - D0)) * (κ * L) / ((1 - 2 / η) * dInf) < κ := by
      simpa only [hL_eq, mul_one_div] using hκ_low
    have hmul : (1 + ζ / (ζ - D0)) * (κ * L) < κ * ((1 - 2 / η) * dInf) :=
      (div_lt_iff₀ hβdInf_pos).mp hκ_div
    have hle : κ * L ≤ (1 + ζ / (ζ - D0)) * (κ * L) :=
      le_mul_of_one_le_left (mul_nonneg hκ.le hL_nn) (by linarith)
    exact (mul_lt_mul_iff_right₀ hκ).mp (lt_of_le_of_lt hle hmul)
  have hβdInf_lt_ζ : (1 - 2 / η) * dInf < ζ := by nlinarith
  have hζ_div_lt_ξ : ζ / (1 - 2 / η) < ξ := by
    rw [div_lt_iff₀ hβ_pos]
    have h1sub_pos : 0 < 1 - ζ / ξ := sub_pos.mpr ((div_lt_one hξ_pos).mpr hζξ)
    have hη_gt : 2 / (1 - ζ / ξ) < η :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hη
    have hη_gt' : 2 / η < 1 - ζ / ξ := (div_lt_comm₀ h1sub_pos hη_pos).mp hη_gt
    have hζξ_lt : ζ / ξ < 1 - 2 / η := by linarith
    have hmul := mul_lt_mul_of_pos_left hζξ_lt hξ_pos
    rwa [mul_div_cancel₀ _ hξ_pos.ne'] at hmul
  exact ⟨hRωτ_zeta, hRωτ_pi4, hcos_gt, hL_lt, hβdInf_lt_ζ, hζ_div_lt_ξ⟩

end ConstantsAndParameters

section PointwiseDerivativeAndEnsembles

private lemma continuousOn_finset_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {f : α → ℝ → ℝ} {u : Set ℝ} (hf : ∀ a ∈ s, ContinuousOn (f a) u) :
    ContinuousOn (fun t => s.sup' hs fun a => f a t) u := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs' ih =>
    simp_rw [Finset.sup'_cons hs']
    exact (hf a (Finset.mem_cons_self a s)).sup (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

private lemma continuousOn_upperEnsemble {N : ℕ} (η : ℝ) {x : Fin N → ℝ → ℝ} {s : Set ℝ}
    (hx : ∀ i, ContinuousOn (x i) s) :
    ∀ d : ℕ, ∀ m : ℕ, N - m = d → m < N →
      ContinuousOn (fun t => upperEnsemble N η (fun k => x k t) m) s
  | 0, m, hd, hm => by omega
  | d + 1, m, hd, hm => by
    by_cases hm1 : m + 1 < N
    · have ih := continuousOn_upperEnsemble η hx d (m + 1) (by omega) hm1
      have heq : (fun t => upperEnsemble N η (fun k => x k t) m) =
          fun t => (upperCoeff N η m * upperEnsemble N η (fun k => x k t) (m + 1) +
            x ⟨m, Nat.lt_of_succ_lt hm1⟩ t) / (upperCoeff N η m + 1) := by
        ext t; exact upperEnsemble_of_lt hm1
      rw [heq]
      exact ((continuousOn_const.mul ih).add (hx ⟨m, Nat.lt_of_succ_lt hm1⟩)).div_const _
    · have hN : 0 < N := by omega
      have hm_eq : m = N - 1 := by omega
      subst hm_eq
      have heq : (fun t => upperEnsemble N η (fun k => x k t) (N - 1)) =
          x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
        ext t; exact upperEnsemble_last hN η (fun k => x k t)
      rw [heq]; exact hx _

private lemma continuousOn_permQ {N : ℕ} (η : ℝ) (σ : Equiv.Perm (Fin N)) {θ : Fin N → ℝ → ℝ}
    {s : Set ℝ} (hθ : ∀ i, ContinuousOn (θ i) s) :
    ContinuousOn (fun t => permQ η σ (fun i => θ i t)) s := by
  by_cases hN : 0 < N
  · have hu := continuousOn_upperEnsemble η (fun k => hθ (σ k)) N 0 (Nat.sub_zero N) hN
    have hl_eq : (fun t => lowerEnsemble N η (fun k => θ (σ k) t) (N - 1)) =
        fun t => upperEnsemble N η (fun k => θ (σ (Fin.rev k)) t) (N - 1 - (N - 1)) := by
      ext t; exact lowerEnsemble_eq_upperEnsemble_rev η _ (Nat.sub_lt hN zero_lt_one)
    have hl : ContinuousOn (fun t => lowerEnsemble N η (fun k => θ (σ k) t) (N - 1)) s := by
      rw [hl_eq]
      exact continuousOn_upperEnsemble η (fun k => hθ (σ (Fin.rev k)))
        (N - (N - 1 - (N - 1))) (N - 1 - (N - 1)) rfl (by omega)
    have heq : (fun t => permQ η σ (fun i => θ i t)) =
        fun t => upperEnsemble N η (fun k => θ (σ k) t) 0 -
          lowerEnsemble N η (fun k => θ (σ k) t) (N - 1) := by
      ext t; exact permQ_def η σ (fun i => θ i t)
    rw [heq]; exact hu.sub hl
  · have hN0 : N = 0 := by omega
    subst hN0
    simp_rw [permQ_zero_dim]
    exact continuousOn_const

/-- Continuity on `s` of `t ↦ qFunc η (fun i => θ i t)` whenever each `θ i` is continuous on `s`. -/
lemma continuousOn_qTheta {N : ℕ} (η : ℝ) {θ : Fin N → ℝ → ℝ} {s : Set ℝ}
    (hθ : ∀ i, ContinuousOn (θ i) s) :
    ContinuousOn (fun t => qFunc η (fun i => θ i t)) s := by
  have heq : (fun t => qFunc η (fun i => θ i t)) =
      fun t => (Finset.univ : Finset (Equiv.Perm (Fin N))).sup' Finset.univ_nonempty
        fun σ => permQ η σ (fun i => θ i t) := by
    ext t; exact qFunc_def η (fun i => θ i t)
  rw [heq]
  exact continuousOn_finset_sup' Finset.univ Finset.univ_nonempty fun σ _ =>
    continuousOn_permQ η σ hθ

private lemma hasDerivWithinAt_upperEnsemble {N : ℕ} (η : ℝ) {f : Fin N → ℝ → ℝ}
    {f' : Fin N → ℝ} {s : Set ℝ} {t : ℝ} (hf : ∀ k, HasDerivWithinAt (f k) (f' k) s t) :
    ∀ d : ℕ, ∀ m : ℕ, N - m = d → m < N →
      HasDerivWithinAt (fun u => upperEnsemble N η (fun k => f k u) m)
        (upperEnsemble N η f' m) s t
  | 0, m, hd, hm => by omega
  | d + 1, m, hd, hm => by
    by_cases hm1 : m + 1 < N
    · have ih := hasDerivWithinAt_upperEnsemble η hf d (m + 1) (by omega) hm1
      have heq : (fun u => upperEnsemble N η (fun k => f k u) m) =
          fun u => (upperCoeff N η m * upperEnsemble N η (fun k => f k u) (m + 1) +
            f ⟨m, Nat.lt_of_succ_lt hm1⟩ u) / (upperCoeff N η m + 1) := by
        ext u; exact upperEnsemble_of_lt hm1
      rw [heq, upperEnsemble_of_lt hm1]
      exact ((ih.const_mul (upperCoeff N η m)).add (hf ⟨m, Nat.lt_of_succ_lt hm1⟩)).div_const _
    · have hN : 0 < N := by omega
      have hm_eq : m = N - 1 := by omega
      subst hm_eq
      have heq : (fun u => upperEnsemble N η (fun k => f k u) (N - 1)) =
          f ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
        ext u; exact upperEnsemble_last hN η (fun k => f k u)
      rw [heq, upperEnsemble_last hN]; exact hf _

/-- Forward derivative within `s` of the permuted ensemble difference
`u ↦ permQ η σ (fun i => f i u)`. -/
lemma hasDerivWithinAt_permQ {N : ℕ} (η : ℝ) (σ : Equiv.Perm (Fin N))
    {f : Fin N → ℝ → ℝ} {f' : Fin N → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivWithinAt (f i) (f' i) s t) :
    HasDerivWithinAt (fun u => permQ η σ (fun i => f i u)) (permQ η σ f') s t := by
  by_cases hN : 0 < N
  · have hu := hasDerivWithinAt_upperEnsemble η (fun k => hf (σ k)) N 0 (Nat.sub_zero N) hN
    have hlt : N - 1 < N := Nat.sub_lt hN zero_lt_one
    have hl_eq : (fun u => lowerEnsemble N η (fun k => f (σ k) u) (N - 1)) =
        fun u => upperEnsemble N η (fun k => f (σ (Fin.rev k)) u) (N - 1 - (N - 1)) := by
      ext u; exact lowerEnsemble_eq_upperEnsemble_rev η (fun k => f (σ k) u) hlt
    have hl :
        HasDerivWithinAt (fun u => lowerEnsemble N η (fun k => f (σ k) u) (N - 1))
          (lowerEnsemble N η (f' ∘ σ) (N - 1)) s t := by
      rw [hl_eq, lowerEnsemble_eq_upperEnsemble_rev η (f' ∘ σ) hlt]
      exact hasDerivWithinAt_upperEnsemble η (fun k => hf (σ (Fin.rev k)))
        (N - (N - 1 - (N - 1))) (N - 1 - (N - 1)) rfl (by omega)
    have heq : (fun u => permQ η σ (fun i => f i u)) =
        fun u => upperEnsemble N η (fun k => f (σ k) u) 0 -
          lowerEnsemble N η (fun k => f (σ k) u) (N - 1) := by
      ext u; exact permQ_def η σ (fun i => f i u)
    rw [heq, permQ_def]; exact hu.sub hl
  · have hN0 : N = 0 := by omega
    subst hN0
    simp_rw [permQ_zero_dim]
    exact hasDerivWithinAt_const t s 0

/-- Time derivative of the permuted ensemble difference `permQ η σ (fun i => θ i s)` at `t > 0`
along any Kuramoto solution. -/
theorem hasDerivAt_permQ {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (η : ℝ)
    (σ : Equiv.Perm (Fin N)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => permQ η σ (fun i => θ i s))
      (permQ η σ (fun i => kuramotoVel θ i t)) t :=
  (hasDerivWithinAt_permQ η σ fun i =>
    (hasDerivAt_kuramotoVel hsol i ht).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds ht)

private lemma sub_sin_le_sum_lowerNeighborSin_of_lt_xi {N : ℕ} (hN : 2 ≤ N)
    {G : Digraph (Fin N)} (hG : G.IsStronglyConnected) {θ : Fin N → ℝ} (hθ : Monotone θ)
    {ξ η : ℝ} (hd : vecDiam θ < ξ) (hξ : ξ < Real.pi)
    (hη_sin : 1 / Real.sin ξ < η) (hη_two : 2 < η) (n : Fin N) :
    ∀ d : ℕ, ∀ k : Fin N, (N - 1) - k.val = d → n ≤ k →
      Real.sin (θ ⟨N - 1, by omega⟩ - θ (barK G n)) -
          Real.sin (θ k - θ (barK G n)) ≤
        ∑ x ∈ (Finset.univ.filter (n ≤ ·)).filter (k < ·),
          η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) := by
  have hbar_le : barK G n ≤ n := barK_le hG hN n
  have hterm_nn : ∀ x : Fin N, 0 ≤ η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) := fun x =>
    mul_nonneg (pow_nonneg (by linarith) _)
      (neg_nonneg.mpr (lowerNeighborSin_nonpos G hθ (lt_trans hd hξ) x))
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hd_eq hnk
    by_cases hlast : k.val = N - 1
    · have hk_eq : k = ⟨N - 1, by omega⟩ := Fin.ext hlast
      rw [hk_eq, sub_self]
      exact Finset.sum_nonneg fun x _ => hterm_nn x
    · by_cases hhalf : Real.pi / 2 ≤ θ k - θ (barK G n)
      · have hle_last : k ≤ ⟨N - 1, by omega⟩ :=
          Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt)
        have hmono_diff := sub_le_sub_right (hθ hle_last) (θ (barK G n))
        have hlt_pi : θ ⟨N - 1, by omega⟩ - θ (barK G n) ≤ Real.pi := by
          linarith [abs_sub_le_vecDiam θ ⟨N - 1, by omega⟩ (barK G n),
            le_abs_self (θ ⟨N - 1, by omega⟩ - θ (barK G n))]
        have hsin_le :
            Real.sin (θ ⟨N - 1, by omega⟩ - θ (barK G n)) ≤
              Real.sin (θ k - θ (barK G n)) := by
          rw [← Real.sin_pi_sub, ← Real.sin_pi_sub (θ k - θ (barK G n))]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        linarith [Finset.sum_nonneg fun x (_ : x ∈ (Finset.univ.filter (n ≤ ·)).filter (k < ·)) =>
          hterm_nn x]
      · push Not at hhalf
        let k' : Fin N := ⟨k.val + 1, by omega⟩
        have hnot := not_isGeneralRoot_Ici_of_isStronglyConnected hG (by simp [k'] : 0 < k'.val)
        rw [isGeneralRoot_def] at hnot
        push Not at hnot
        obtain ⟨i, hk'i, _, m, hm_not, hadj⟩ := hnot
        have hki : k < i := by
          change k.val < i.val
          have : k'.val ≤ i.val := hk'i
          simp only [k'] at this; omega
        have hmk : m ≤ k := by
          change m.val ≤ k.val
          by_contra hlt
          exact not_lt.mpr (Fin.le_def.mpr (Nat.le_sub_one_of_lt m.isLt))
            (hm_not (by simp only [k', Fin.le_def]; omega))
        have hmi : m ≤ i := le_trans hmk hki.le
        have hni : n ≤ i := le_trans hnk hki.le
        have hih := ih ((N - 1) - i.val) (by have : k.val < i.val := hki; omega) i rfl hni
        have hsin_le : Real.sin (θ i - θ m) ≤ -lowerNeighborSin G θ i := by
          have hadj_le := lowerNeighborSin_le_of_adj θ hadj hmi
          rw [show θ i - θ m = -(θ m - θ i) by ring, Real.sin_neg]
          linarith
        have hpow : η ≤ η ^ (i.val - n.val) := by
          have h1 : n.val ≤ k.val := hnk
          have h2 : k.val < i.val := hki
          calc
            η = η ^ 1 := (pow_one η).symm
            _ ≤ η ^ (i.val - n.val) := pow_le_pow_right₀ (by linarith) (by omega)
        have hnn_low : 0 ≤ -lowerNeighborSin G θ i :=
          neg_nonneg.mpr (lowerNeighborSin_nonpos G hθ (lt_trans hd hξ) i)
        have him_nn : 0 ≤ θ i - θ m := sub_nonneg.mpr (hθ hmi)
        have him_lt_ξ : θ i - θ m < ξ := by
          linarith [abs_sub_le_vecDiam θ i m, le_abs_self (θ i - θ m)]
        have hstep_sin :
            Real.sin (θ i - θ (barK G n)) - Real.sin (θ k - θ (barK G n)) ≤
              η * Real.sin (θ i - θ m) := by
          by_cases him_half : θ i - θ m ≤ Real.pi / 2
          · have hjordan := Real.mul_le_sin him_nn him_half
            have hsin_nn : 0 ≤ Real.sin (θ i - θ m) :=
              Real.sin_nonneg_of_nonneg_of_le_pi him_nn (by linarith)
            have h1_lt : θ i - θ m ≤ (Real.pi / 2) * Real.sin (θ i - θ m) := by
              have heq : (Real.pi / 2) * ((2 / Real.pi) * (θ i - θ m)) = θ i - θ m := by
                field_simp
              calc
                θ i - θ m = (Real.pi / 2) * ((2 / Real.pi) * (θ i - θ m)) := heq.symm
                _ ≤ (Real.pi / 2) * Real.sin (θ i - θ m) :=
                    mul_le_mul_of_nonneg_left hjordan (by positivity)
            have hlip :
                Real.sin (θ i - θ (barK G n)) - Real.sin (θ k - θ (barK G n)) ≤ θ i - θ k := by
              have habs := Real.abs_sin_sub_sin_le
                (θ i - θ (barK G n)) (θ k - θ (barK G n))
              have hdiff : (θ i - θ (barK G n)) - (θ k - θ (barK G n)) = θ i - θ k := by ring
              rw [hdiff, abs_of_nonneg (sub_nonneg.mpr (hθ hki.le))] at habs
              exact (le_abs_self _).trans habs
            have hθmk := hθ hmk
            have hpi2_η : Real.pi / 2 ≤ η := by linarith [Real.pi_lt_four]
            calc
              Real.sin (θ i - θ (barK G n)) - Real.sin (θ k - θ (barK G n))
                  ≤ θ i - θ k := hlip
              _ ≤ θ i - θ m := by linarith
              _ ≤ (Real.pi / 2) * Real.sin (θ i - θ m) := h1_lt
              _ ≤ η * Real.sin (θ i - θ m) := mul_le_mul_of_nonneg_right hpi2_η hsin_nn
          · push Not at him_half
            have hsin_gt : Real.sin ξ < Real.sin (θ i - θ m) := by
              rw [← Real.sin_pi_sub ξ, ← Real.sin_pi_sub (θ i - θ m)]
              exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
                (by linarith) (by linarith) (by linarith)
            have hsinξ_pos : 0 < Real.sin ξ :=
              Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt him_nn him_lt_ξ) hξ
            have h1_lt_ηsin : 1 < η * Real.sin (θ i - θ m) := by
              have hηs : 1 < η * Real.sin ξ := (div_lt_iff₀ hsinξ_pos).mp hη_sin
              nlinarith
            have hsin_k_nn : 0 ≤ Real.sin (θ k - θ (barK G n)) :=
              Real.sin_nonneg_of_nonneg_of_le_pi
                (sub_nonneg.mpr (hθ (le_trans hbar_le hnk))) (by linarith [Real.pi_pos])
            linarith [Real.sin_le_one (θ i - θ (barK G n))]
        have hstep :
            Real.sin (θ i - θ (barK G n)) - Real.sin (θ k - θ (barK G n)) ≤
              η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) :=
          hstep_sin.trans ((mul_le_mul_of_nonneg_left hsin_le (by linarith)).trans
            (mul_le_mul_of_nonneg_right hpow hnn_low))
        let S_k := (Finset.univ.filter (n ≤ ·)).filter (k < ·)
        let S_i := (Finset.univ.filter (n ≤ ·)).filter (i < ·)
        have hi_mem : i ∈ S_k :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩, hki⟩
        have hsub : S_i ⊆ S_k.erase i := fun x hx =>
          Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hx).2, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ x, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩,
              lt_trans hki (Finset.mem_filter.mp hx).2⟩⟩
        have hsum_le :
            η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) +
                ∑ x ∈ S_i, η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) ≤
              ∑ x ∈ S_k, η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) := by
          rw [← Finset.add_sum_erase S_k
            (fun x => η ^ (x.val - n.val) * (-lowerNeighborSin G θ x)) hi_mem]
          exact add_le_add_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hterm_nn x) _
        linarith

private lemma sum_lowerNeighborSin_le_of_lt_xi {N : ℕ} (hN : 2 ≤ N)
    {G : Digraph (Fin N)} (hG : G.IsStronglyConnected) {θ : Fin N → ℝ} (hθ : Monotone θ)
    {ξ η : ℝ} (hd : vecDiam θ < ξ) (hξ : ξ < Real.pi)
    (hη_sin : 1 / Real.sin ξ < η) (hη_two : 2 < η) (n : Fin N) :
    ∑ i ∈ Finset.univ.filter (n ≤ ·),
      η ^ (i.val - n.val) * lowerNeighborSin G θ i ≤
    Real.sin (θ (barK G n) - θ ⟨N - 1, by omega⟩) := by
  let last : Fin N := ⟨N - 1, by omega⟩
  let S := Finset.univ.filter (n ≤ ·)
  have hterm_nn : ∀ x : Fin N, 0 ≤ η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) := fun x =>
    mul_nonneg (pow_nonneg (by linarith) _)
      (neg_nonneg.mpr (lowerNeighborSin_nonpos G hθ (lt_trans hd hξ) x))
  obtain ⟨i_r, hni_r, hadj_r⟩ := exists_adj_barK hG hN n
  have htail := sub_sin_le_sum_lowerNeighborSin_of_lt_xi hN hG hθ hd hξ hη_sin hη_two n
    ((N - 1) - i_r.val) i_r rfl hni_r
  have hhead :
      Real.sin (θ i_r - θ (barK G n)) ≤
        η ^ (i_r.val - n.val) * (-lowerNeighborSin G θ i_r) := by
    have hadj_le := lowerNeighborSin_le_of_adj θ hadj_r (le_trans (barK_le hG hN n) hni_r)
    have hsin_le : Real.sin (θ i_r - θ (barK G n)) ≤ -lowerNeighborSin G θ i_r := by
      rw [show θ i_r - θ (barK G n) = -(θ (barK G n) - θ i_r) by ring, Real.sin_neg]
      linarith
    have hnn_low : 0 ≤ -lowerNeighborSin G θ i_r :=
      neg_nonneg.mpr (lowerNeighborSin_nonpos G hθ (lt_trans hd hξ) i_r)
    exact hsin_le.trans ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith)) hnn_low))
  have hsub : S.filter (i_r < ·) ⊆ S.erase i_r := fun x hx =>
    Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hx).1⟩
  have hsum_neg :
      Real.sin (θ last - θ (barK G n)) ≤
        ∑ i ∈ S, η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) := by
    calc
      Real.sin (θ last - θ (barK G n))
          = Real.sin (θ i_r - θ (barK G n)) +
              (Real.sin (θ last - θ (barK G n)) - Real.sin (θ i_r - θ (barK G n))) := by ring
      _ ≤ η ^ (i_r.val - n.val) * (-lowerNeighborSin G θ i_r) +
            ∑ x ∈ S.filter (i_r < ·), η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) :=
          add_le_add hhead htail
      _ ≤ η ^ (i_r.val - n.val) * (-lowerNeighborSin G θ i_r) +
            ∑ x ∈ S.erase i_r, η ^ (x.val - n.val) * (-lowerNeighborSin G θ x) :=
          add_le_add_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hterm_nn x) _
      _ = ∑ i ∈ S, η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) :=
          Finset.add_sum_erase S (fun x => η ^ (x.val - n.val) * (-lowerNeighborSin G θ x))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i_r, hni_r⟩)
  have hneg_sum :
      ∑ i ∈ S, η ^ (i.val - n.val) * (-lowerNeighborSin G θ i) =
        - ∑ i ∈ S, η ^ (i.val - n.val) * lowerNeighborSin G θ i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hneg_sin :
      Real.sin (θ last - θ (barK G n)) = -Real.sin (θ (barK G n) - θ last) := by
    rw [show θ last - θ (barK G n) = -(θ (barK G n) - θ last) by ring, Real.sin_neg]
  rw [hneg_sum, hneg_sin] at hsum_neg
  linarith

/-- Right-hand velocity vector field evaluated directly on phase trajectory `θ` at time `t`. -/
noncomputable def kuramotoRightVel {N : ℕ} (G : Digraph (Fin N)) (Ω : Fin N → ℝ)
    (κ : ℝ) (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  Ω i + (κ / (N - 1)) *
    ∑ j : Fin N,
      if j ≠ i then adjIndicator G i j * Real.sin (θ j (t - τMat i j) - θ i t) else 0

/-- Forward derivative within `[0, ∞)` in terms of `kuramotoRightVel`. -/
lemma hasDerivWithinAt_rightVel {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (θ i) (kuramotoRightVel G Ω κ τMat θ i t) (Set.Ici 0) t := by
  have hd := hsol.hasDerivWithinAt i ht
  rwa [kuramotoRHS_historySegment] at hd

private lemma rightVel_perm_le {N : ℕ} (hN : 2 ≤ N) (G : Digraph (Fin N)) (Ω : Fin N → ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ)
    (σ : Equiv.Perm (Fin N)) (t : ℝ) {ξ Rωτ : ℝ}
    (hmono : Monotone (fun k => θ (σ k) t)) (hd : phaseDiam θ t < ξ) (hξ : ξ < Real.pi)
    (hRωτ_nn : 0 ≤ Rωτ) (hRωτ_lt : Rωτ < Real.pi / 4)
    (hdelay_sub : ∀ i j, |θ j (t - τMat i j) - θ j t| ≤ Rωτ) (k : Fin N) :
    kuramotoRightVel G Ω κ τMat θ (σ k) t ≤
      maxNatFreq Ω + κ * Real.sin Rωτ +
        (κ * Real.cos Rωτ / ((N - 1 : ℕ) : ℝ)) *
          lowerNeighborSin (G.mapEquiv σ.symm) (fun j => θ (σ j) t) k +
        (κ / ((N - 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.univ.filter (k < ·), Real.sin (θ (σ j) t - θ (σ k) t) := by
  classical
  let y : Fin N → ℝ := fun j => θ (σ j) t
  let G' : Digraph (Fin N) := G.mapEquiv σ.symm
  have hcos_pos : 0 < Real.cos Rωτ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_nn : 0 ≤ Real.sin Rωτ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hRωτ_nn (by linarith [Real.pi_pos])
  have hy_diam : vecDiam y < ξ := by
    rw [vecDiam_perm (fun i => θ i t) σ, ← phaseDiam_def]; exact hd
  have hsin_nonpos_of_le : ∀ j ≤ k, Real.sin (y j - y k) ≤ 0 := by
    intro j hjk
    have h2 : y k - y j ≤ Real.pi := by
      linarith [abs_sub_le_phaseDiam θ t (σ k) (σ j), le_abs_self (y k - y j)]
    rw [show y j - y k = -(y k - y j) by ring, Real.sin_neg]
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (hmono hjk)) h2]
  have hterm_decomp :
      ∀ j : Fin N,
        adjIndicator G' k j * Real.sin (θ (σ j) (t - τMat (σ k) (σ j)) - y k) ≤
          adjIndicator G' k j * Real.sin (y j - y k) *
              Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j) +
            Real.sin Rωτ := by
    intro j
    let Δ := θ (σ j) (t - τMat (σ k) (σ j)) - y j
    have hΔ : |Δ| ≤ Rωτ := hdelay_sub (σ k) (σ j)
    have harg : θ (σ j) (t - τMat (σ k) (σ j)) - y k = (y j - y k) + Δ := by
      dsimp only [Δ]; ring
    have hsin_Δ : |Real.sin Δ| ≤ Real.sin Rωτ := by
      refine abs_le.mpr ⟨?_, Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, (abs_le.mp hΔ).1]) (by linarith [Real.pi_pos])
        (abs_le.mp hΔ).2⟩
      rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos, (abs_le.mp hΔ).2])
        (abs_le.mp hΔ).1
    have hcos_sin_le : Real.cos (y j - y k) * Real.sin Δ ≤ Real.sin Rωτ := by
      calc
        Real.cos (y j - y k) * Real.sin Δ ≤ |Real.cos (y j - y k) * Real.sin Δ| := le_abs_self _
        _ = |Real.cos (y j - y k)| * |Real.sin Δ| := abs_mul _ _
        _ ≤ 1 * Real.sin Rωτ :=
            mul_le_mul (Real.abs_cos_le_one _) hsin_Δ (abs_nonneg _) zero_le_one
        _ = Real.sin Rωτ := one_mul _
    have hadj_le : adjIndicator G' k j * (Real.cos (y j - y k) * Real.sin Δ) ≤ Real.sin Rωτ := by
      by_cases hcs : 0 ≤ Real.cos (y j - y k) * Real.sin Δ
      · exact (mul_le_mul_of_nonneg_right (adjIndicator_le_one G' k j) hcs).trans
          (by linarith)
      · exact (mul_nonpos_of_nonneg_of_nonpos (adjIndicator_nonneg G' k j)
          (by linarith)).trans hsin_nn
    rw [harg, Real.sin_add, mul_add, ← mul_assoc]
    linarith
  have hcos_lb : ∀ j : Fin N, Real.cos Rωτ ≤ Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j) := by
    intro j
    calc
      Real.cos Rωτ ≤ Real.cos |θ (σ j) (t - τMat (σ k) (σ j)) - y j| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
          (hdelay_sub (σ k) (σ j))
      _ = Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j) := Real.cos_abs _
  let E := Finset.univ.erase k
  have hE_split : E = E.filter (· ≤ k) ∪ Finset.univ.filter (k < ·) := by
    ext j
    simp only [E, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and, ne_eq]
    exact ⟨fun h => (lt_or_gt_of_ne h).imp (fun hlt => ⟨hlt.ne, hlt.le⟩) id,
      fun h => h.elim (fun h1 => h1.1) ne_of_gt⟩
  have hE_disj : Disjoint (E.filter (· ≤ k)) (Finset.univ.filter (k < ·)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact not_lt.mpr (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
  have hlow_sum :
      ∑ j ∈ E.filter (· ≤ k),
        adjIndicator G' k j * Real.sin (y j - y k) *
          Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j) ≤
        Real.cos Rωτ * lowerNeighborSin G' y k := by
    let S' := (influenceNeighbors G' k).filter (· < k)
    have hstep1 :
        ∑ j ∈ E.filter (· ≤ k),
          adjIndicator G' k j * Real.sin (y j - y k) *
            Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j) ≤
          Real.cos Rωτ * ∑ j ∈ S', Real.sin (y j - y k) := by
      rw [Finset.mul_sum]
      have hsub_eq :
          ∑ j ∈ S', Real.cos Rωτ * Real.sin (y j - y k) =
            ∑ j ∈ E.filter (· ≤ k),
              adjIndicator G' k j * (Real.cos Rωτ * Real.sin (y j - y k)) := by
        have hadj_mul : ∀ j : Fin N,
            adjIndicator G' k j * (Real.cos Rωτ * Real.sin (y j - y k)) =
              if G'.Adj k j then Real.cos Rωτ * Real.sin (y j - y k) else 0 := by
          intro j; rw [adjIndicator_def]; split_ifs <;> ring
        simp_rw [hadj_mul, ← Finset.sum_filter]
        have hfilt : (E.filter (· ≤ k)).filter (G'.Adj k) = S' := by
          ext j
          simp only [E, S', Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            mem_influenceNeighbors, and_true, ne_eq]
          exact ⟨fun ⟨⟨hne, hle⟩, hadj⟩ => ⟨hadj, lt_of_le_of_ne hle hne⟩,
            fun ⟨hadj, hlt⟩ => ⟨⟨hlt.ne, hlt.le⟩, hadj⟩⟩
        rw [hfilt]
      rw [hsub_eq]
      refine Finset.sum_le_sum fun j hj => ?_
      calc
        adjIndicator G' k j * Real.sin (y j - y k) *
            Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j)
            ≤ adjIndicator G' k j * Real.sin (y j - y k) * Real.cos Rωτ :=
              mul_le_mul_of_nonpos_left (hcos_lb j)
                (mul_nonpos_of_nonneg_of_nonpos (adjIndicator_nonneg G' k j)
                  (hsin_nonpos_of_le j (Finset.mem_filter.mp hj).2))
        _ = adjIndicator G' k j * (Real.cos Rωτ * Real.sin (y j - y k)) := by ring
    have hstep2 : ∑ j ∈ S', Real.sin (y j - y k) ≤ lowerNeighborSin G' y k := by
      by_cases hS' : S'.Nonempty
      · obtain ⟨j₀, hj₀, hj₀_min⟩ :=
          Finset.exists_min_image S' (fun j => Real.sin (y j - y k)) hS'
        have hj₀_mem := Finset.mem_filter.mp hj₀
        have hj₀k : j₀ ≤ k := hj₀_mem.2.le
        have hmin_le : Real.sin (y j₀ - y k) ≤ lowerNeighborSin G' y k := by
          rw [lowerNeighborSin_def]
          dsimp only
          have hS_ne : ((influenceNeighbors G' k).filter (· ≤ k)).Nonempty :=
            ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_mem.1, hj₀k⟩⟩
          rw [dite_eq_left hS_ne]
          refine Finset.le_inf' hS_ne _ fun j hj => ?_
          rw [Finset.mem_filter] at hj
          rcases eq_or_lt_of_le hj.2 with rfl | hjk
          · rw [sub_self, Real.sin_zero]
            exact hsin_nonpos_of_le j₀ hj₀k
          · exact hj₀_min j (Finset.mem_filter.mpr ⟨hj.1, hjk⟩)
        rw [← Finset.add_sum_erase S' (fun j => Real.sin (y j - y k)) hj₀]
        have hrest_nonpos : ∑ j ∈ S'.erase j₀, Real.sin (y j - y k) ≤ 0 :=
          Finset.sum_nonpos fun j hj =>
            hsin_nonpos_of_le j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'
        rw [hS', Finset.sum_empty, lowerNeighborSin_def]
        dsimp only
        split_ifs with hS
        · refine Finset.le_inf' hS _ fun j hj => ?_
          have hj' := Finset.mem_filter.mp hj
          have hjk_eq : j = k := by
            by_contra hne
            have hjS' : j ∈ S' := Finset.mem_filter.mpr ⟨hj'.1, lt_of_le_of_ne hj'.2 hne⟩
            rw [hS'] at hjS'
            exact Finset.notMem_empty j hjS'
          rw [hjk_eq, sub_self, Real.sin_zero]
        · exact le_rfl
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hcos_pos.le)
  have hhigh_sum :
      ∑ j ∈ Finset.univ.filter (k < ·),
        adjIndicator G' k j * Real.sin (y j - y k) *
          Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j) ≤
        ∑ j ∈ Finset.univ.filter (k < ·), Real.sin (y j - y k) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hkj : k < j := (Finset.mem_filter.mp hj).2
    have hsin_nn : 0 ≤ Real.sin (y j - y k) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (hmono hkj.le)) (by
        linarith [abs_sub_le_phaseDiam θ t (σ j) (σ k), le_abs_self (y j - y k)])
    have hprod_nn : 0 ≤ adjIndicator G' k j * Real.sin (y j - y k) :=
      mul_nonneg (adjIndicator_nonneg G' k j) hsin_nn
    calc
      adjIndicator G' k j * Real.sin (y j - y k) *
          Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j)
          ≤ (adjIndicator G' k j * Real.sin (y j - y k)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one _) hprod_nn
      _ ≤ (1 * Real.sin (y j - y k)) * 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (adjIndicator_le_one G' k j) hsin_nn) zero_le_one
      _ = Real.sin (y j - y k) := by ring
  have hsum_full :
      (∑ j : Fin N,
        if j ≠ σ k then
          adjIndicator G (σ k) j * Real.sin (θ j (t - τMat (σ k) j) - θ (σ k) t)
        else 0) ≤
      Real.cos Rωτ * lowerNeighborSin G' y k +
        (∑ j ∈ Finset.univ.filter (k < ·), Real.sin (y j - y k)) +
        ((N - 1 : ℕ) : ℝ) * Real.sin Rωτ := by
    rw [← Equiv.sum_comp σ]
    have hrewrite :
        (∑ j : Fin N,
          if σ j ≠ σ k then
            adjIndicator G (σ k) (σ j) * Real.sin (θ (σ j) (t - τMat (σ k) (σ j)) - y k)
          else 0) =
        ∑ j ∈ E, adjIndicator G' k j * Real.sin (θ (σ j) (t - τMat (σ k) (σ j)) - y k) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [E, σ.injective.ne_iff]) fun _ _ => rfl
    rw [hrewrite]
    calc
      ∑ j ∈ E, adjIndicator G' k j * Real.sin (θ (σ j) (t - τMat (σ k) (σ j)) - y k)
          ≤ ∑ j ∈ E,
              (adjIndicator G' k j * Real.sin (y j - y k) *
                Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j) + Real.sin Rωτ) :=
            Finset.sum_le_sum fun j _ => hterm_decomp j
      _ = (∑ j ∈ E.filter (· ≤ k),
            adjIndicator G' k j * Real.sin (y j - y k) *
              Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j)) +
          (∑ j ∈ Finset.univ.filter (k < ·),
            adjIndicator G' k j * Real.sin (y j - y k) *
              Real.cos (θ (σ j) (t - τMat (σ k) (σ j)) - y j)) +
          ∑ _j ∈ E, Real.sin Rωτ := by
            rw [Finset.sum_add_distrib]
            nth_rw 1 [hE_split]
            rw [Finset.sum_union hE_disj]
      _ ≤ Real.cos Rωτ * lowerNeighborSin G' y k +
            (∑ j ∈ Finset.univ.filter (k < ·), Real.sin (y j - y k)) +
            ((N - 1 : ℕ) : ℝ) * Real.sin Rωτ := by
            have hcard : ∑ _j ∈ E, Real.sin Rωτ = ((N - 1 : ℕ) : ℝ) * Real.sin Rωτ := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                Finset.card_fin, nsmul_eq_mul]
            rw [hcard]
            exact add_le_add (add_le_add hlow_sum hhigh_sum) le_rfl
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hNm1_eq : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [kuramotoRightVel, hNm1_eq]
  have hΩ := le_maxNatFreq Ω (σ k)
  have hmul :
      (κ / ((N - 1 : ℕ) : ℝ)) *
        (Real.cos Rωτ * lowerNeighborSin G' y k +
          (∑ j ∈ Finset.univ.filter (k < ·), Real.sin (y j - y k)) +
          ((N - 1 : ℕ) : ℝ) * Real.sin Rωτ) =
      κ * Real.sin Rωτ +
        (κ * Real.cos Rωτ / ((N - 1 : ℕ) : ℝ)) * lowerNeighborSin G' y k +
        (κ / ((N - 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.univ.filter (k < ·), Real.sin (y j - y k) := by
    field_simp; ring
  have hscaled := mul_le_mul_of_nonneg_left hsum_full (div_nonneg hκ hNm1_pos.le)
  linarith

private lemma upperEnsemble_rightVel_le {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ) (σ : Equiv.Perm (Fin N)) (t : ℝ)
    {ξ η : ℝ} (hmono : Monotone (fun k => θ (σ k) t)) (hd : phaseDiam θ t < ξ)
    (hξ : ξ < Real.pi) (hη_sin : 1 / Real.sin ξ < η)
    (hη_cos : 1 / Real.cos (velBound Ω κ * maxDelay τMat) < η) (hη_two : 2 < η)
    (hRωτ_nn : 0 ≤ velBound Ω κ * maxDelay τMat)
    (hRωτ_lt : velBound Ω κ * maxDelay τMat < Real.pi / 4)
    (hdelay_sub : ∀ i j, |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat) :
    ∀ d : ℕ, ∀ m : ℕ, (N - 1) - m = d → ∀ hm : m < N,
      upperEnsemble N η (fun k => kuramotoRightVel G Ω κ τMat θ (σ k) t) m ≤
        maxNatFreq Ω + κ * Real.sin (velBound Ω κ * maxDelay τMat) +
          (κ * Real.cos (velBound Ω κ * maxDelay τMat) /
            (((N - 1 : ℕ) : ℝ) * (upperCoeff N η m + 1))) *
            ∑ i ∈ Finset.univ.filter (⟨m, hm⟩ ≤ ·),
              η ^ (i.val - m) *
                lowerNeighborSin (G.mapEquiv σ.symm) (fun k => θ (σ k) t) i
  | 0, m, hd_eq, hm => by
    have hm_eq : m = N - 1 := by omega
    subst hm_eq
    have hN_pos : 0 < N := by omega
    have huc : upperCoeff N η (N - 1) = 0 := upperCoeff_of_le (by omega)
    rw [upperEnsemble_last hN_pos, huc, zero_add, mul_one]
    let last : Fin N := ⟨N - 1, hm⟩
    have hfilt_last : Finset.univ.filter (last ≤ ·) = {last} := by
      ext i
      have hi : i.val < N := i.isLt
      have hl : last.val = N - 1 := rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hfilt_gt : Finset.univ.filter (last < ·) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
      exact Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)
    have hlast_val : last.val - (N - 1) = 0 := Nat.sub_self (N - 1)
    rw [hfilt_last, Finset.sum_singleton, hlast_val, pow_zero, one_mul]
    have hbase := rightVel_perm_le hN G Ω hκ τMat θ σ t hmono hd hξ hRωτ_nn hRωτ_lt
      hdelay_sub last
    rw [hfilt_gt, Finset.sum_empty, mul_zero, add_zero] at hbase
    exact hbase
  | d + 1, m, hd_eq, hm => by
    have hm1 : m + 1 < N := by omega
    have ih := upperEnsemble_rightVel_le hN hG Ω hκ τMat θ σ t hmono hd hξ hη_sin hη_cos hη_two
      hRωτ_nn hRωτ_lt hdelay_sub d (m + 1) (by omega) hm1
    let Rω := velBound Ω κ
    let τ := maxDelay τMat
    let y : Fin N → ℝ := fun k => θ (σ k) t
    let G' : Digraph (Fin N) := G.mapEquiv σ.symm
    let m₀ : Fin N := ⟨m, hm⟩
    let m₁ : Fin N := ⟨m + 1, hm1⟩
    let last : Fin N := ⟨N - 1, by omega⟩
    let S₁ : ℝ := ∑ i ∈ Finset.univ.filter (m₁ ≤ ·),
      η ^ (i.val - (m + 1)) * lowerNeighborSin G' y i
    have hG' : G'.IsStronglyConnected := Digraph.isStronglyConnected_mapEquiv_iff.mpr hG
    have hy_diam : vecDiam y < ξ := by
      rw [vecDiam_perm (fun i => θ i t) σ, ← phaseDiam_def]; exact hd
    have hS₁_le : S₁ ≤ Real.sin (y (barK G' m₁) - y last) :=
      sum_lowerNeighborSin_le_of_lt_xi hN hG' hmono hy_diam hξ hη_sin hη_two m₁
    have hS₁_nonpos : S₁ ≤ 0 := Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) _)
        (lowerNeighborSin_nonpos G' hmono (lt_trans hy_diam hξ) i)
    have hcos_pos : 0 < Real.cos (Rω * τ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hηcos_gt1 : 1 < η * Real.cos (Rω * τ) := (div_lt_iff₀ hcos_pos).mp hη_cos
    have hkbar_le_m₀ : barK G' m₁ ≤ m₀ := by
      change (barK G' m₁).val ≤ m
      have hlt : (barK G' m₁).val < m₁.val := barK_lt hG' (by simp [m₁])
      have hm1v : m₁.val = m + 1 := rfl
      omega
    have htail_nonpos :
        (2 * N - m - 1 : ℝ) * (η * Real.cos (Rω * τ) * S₁) +
          ∑ j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y j - y m₀) ≤ 0 := by
      have hcard_le :
          ((Finset.univ.filter (m₀ < ·)).card : ℝ) ≤ ((N - 1 - m : ℕ) : ℝ) := by
        have hsub : Finset.univ.filter (m₀ < ·) ⊆ Finset.univ.filter (m₁ ≤ ·) := fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
        have hcard_m1 : (Finset.univ.filter (m₁ ≤ ·)).card = N - 1 - m := by
          have heq : (Finset.univ.filter (m₁ ≤ ·)).card = (Finset.Ico (m + 1) N).card :=
            Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
              (fun _ _ _ _ h => Fin.ext h)
              (fun j hj => ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩, rfl⟩)
          rw [heq, Nat.card_Ico]; omega
        exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard_m1
      have h2N_real : (2 : ℝ) * ((N - 1 - m : ℕ) : ℝ) ≤ (2 * N - m - 1 : ℝ) := by
        have hcast : ((2 * (N - 1 - m) + (m + 1) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (N - 1 - m) + (m + 1) ≤ 2 * N)
        push_cast at hcast; linarith
      have hNm1_real : ((N - 1 - m : ℕ) : ℝ) ≤ (2 * N - m - 1 : ℝ) := by
        have : (0 : ℝ) ≤ ((N - 1 - m : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hS₁_neg : Real.sin (y (barK G' m₁) - y last) =
          -Real.sin (y last - y (barK G' m₁)) := by
        rw [show y (barK G' m₁) - y last = -(y last - y (barK G' m₁)) by ring, Real.sin_neg]
      have hprod_nonpos : η * Real.cos (Rω * τ) * S₁ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hS₁_nonpos
      by_cases hhalf : y last - y (barK G' m₁) ≤ Real.pi / 2
      · have hdiff_nn : 0 ≤ y last - y (barK G' m₁) :=
          sub_nonneg.mpr (hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (barK G' m₁).isLt)))
        have hsin_diff_nn : 0 ≤ Real.sin (y last - y (barK G' m₁)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hdiff_nn (by linarith [Real.pi_pos])
        have hsum_j :
            ∑ j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y j - y m₀) ≤
              ((N - 1 - m : ℕ) : ℝ) * Real.sin (y last - y (barK G' m₁)) := by
          calc
            ∑ j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y j - y m₀)
                ≤ ∑ _j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y last - y (barK G' m₁)) :=
                  Finset.sum_le_sum fun j hj => Real.sin_le_sin_of_le_of_le_pi_div_two
                    (by linarith [sub_nonneg.mpr (hmono (Finset.mem_filter.mp hj).2.le),
                      Real.pi_pos])
                    hhalf
                    (sub_le_sub (hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)))
                      (hmono hkbar_le_m₀))
            _ = ((Finset.univ.filter (m₀ < ·)).card : ℝ) *
                  Real.sin (y last - y (barK G' m₁)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((N - 1 - m : ℕ) : ℝ) * Real.sin (y last - y (barK G' m₁)) :=
                mul_le_mul_of_nonneg_right hcard_le hsin_diff_nn
        have h1 := mul_le_mul_of_nonpos_right hNm1_real hprod_nonpos
        have h2 : η * Real.cos (Rω * τ) * S₁ ≤ -Real.sin (y last - y (barK G' m₁)) := by
          have ha : η * Real.cos (Rω * τ) * S₁ ≤
              η * Real.cos (Rω * τ) * (-Real.sin (y last - y (barK G' m₁))) := by
            rw [← hS₁_neg]; exact mul_le_mul_of_nonneg_left hS₁_le (by positivity)
          nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (N - 1 - m))
        linarith
      · push Not at hhalf
        have hsum_j :
            ∑ j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y j - y m₀) ≤
              ((N - 1 - m : ℕ) : ℝ) := by
          calc
            ∑ j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y j - y m₀)
                ≤ ∑ _j ∈ Finset.univ.filter (m₀ < ·), (1 : ℝ) :=
                  Finset.sum_le_sum fun _ _ => Real.sin_le_one _
            _ = ((Finset.univ.filter (m₀ < ·)).card : ℝ) := by simp
            _ ≤ ((N - 1 - m : ℕ) : ℝ) := hcard_le
        have hdiff_lt_ξ : y last - y (barK G' m₁) < ξ := by
          linarith [abs_sub_le_phaseDiam θ t (σ last) (σ (barK G' m₁)),
            le_abs_self (y last - y (barK G' m₁))]
        have hsin_gt : Real.sin ξ < Real.sin (y last - y (barK G' m₁)) := by
          rw [← Real.sin_pi_sub ξ, ← Real.sin_pi_sub (y last - y (barK G' m₁))]
          exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
            (by linarith) (by linarith) (by linarith)
        have hsinξ_pos : 0 < Real.sin ξ :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hξ
        have hηsin_gt1 : 1 < η * Real.sin (y last - y (barK G' m₁)) := by
          have hηs : 1 < η * Real.sin ξ := (div_lt_iff₀ hsinξ_pos).mp hη_sin
          nlinarith
        have hcos_gt : 1 / 2 < Real.cos (Rω * τ) := by
          have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hRωτ_nn (by linarith [Real.pi_pos])
            (by linarith [Real.two_le_pi] : Rω * τ < Real.pi / 3)
          rwa [Real.cos_pi_div_three] at hlt
        have h2ηcossin_gt1 :
            1 < 2 * η * Real.cos (Rω * τ) * Real.sin (y last - y (barK G' m₁)) := by
          nlinarith
        have h1 := mul_le_mul_of_nonpos_right h2N_real hprod_nonpos
        have h2 : 2 * (η * Real.cos (Rω * τ) * S₁) ≤ -1 := by
          have ha : η * Real.cos (Rω * τ) * S₁ ≤
              η * Real.cos (Rω * τ) * (-Real.sin (y last - y (barK G' m₁))) := by
            rw [← hS₁_neg]; exact mul_le_mul_of_nonneg_left hS₁_le (by positivity)
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (N - 1 - m))
        linarith
    have hsingle := rightVel_perm_le hN G Ω hκ τMat θ σ t hmono hd hξ hRωτ_nn hRωτ_lt
      hdelay_sub m₀
    let am := upperCoeff N η m
    let am1 := upperCoeff N η (m + 1)
    have hη_nn : 0 ≤ η := by linarith
    have ham1_pos : 0 < am1 + 1 := by linarith [upperCoeff_nonneg N hη_nn (m + 1)]
    have ham_eq : am = η * (2 * N - m : ℕ) * (am1 + 1) := upperCoeff_of_lt hm1
    have ham_pos : 0 < am + 1 := by linarith [upperCoeff_nonneg N hη_nn m]
    have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
    have hsum_shift :
        η * S₁ + lowerNeighborSin G' y m₀ =
          ∑ i ∈ Finset.univ.filter (m₀ ≤ ·),
            η ^ (i.val - m) * lowerNeighborSin G' y i := by
      have hfilt_eq : Finset.univ.filter (m₀ ≤ ·) = insert m₀ (Finset.univ.filter (m₁ ≤ ·)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_def]
        have hm₀v : m₀.val = m := rfl
        have hm₁v : m₁.val = m + 1 := rfl
        rw [hm₀v, hm₁v]
        omega
      have hm₀_not_mem : m₀ ∉ Finset.univ.filter (m₁ ≤ ·) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact Fin.lt_def.mpr (by simp [m₀, m₁])
      rw [hfilt_eq, Finset.sum_insert hm₀_not_mem]
      have hm₀_term : η ^ (m₀.val - m) * lowerNeighborSin G' y m₀ = lowerNeighborSin G' y m₀ := by
        simp [m₀]
      rw [hm₀_term, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hm₁i : m₁.val ≤ i.val := (Finset.mem_filter.mp hi).2
      have hm₁v : m₁.val = m + 1 := rfl
      have hexp : i.val - m = (i.val - (m + 1)) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [upperEnsemble_of_lt hm1]
    have ham_nn : 0 ≤ am := upperCoeff_nonneg N hη_nn m
    have hcomb1 :
        (am * upperEnsemble N η (fun k => kuramotoRightVel G Ω κ τMat θ (σ k) t) (m + 1) +
            kuramotoRightVel G Ω κ τMat θ (σ m₀) t) / (am + 1) ≤
          (am * (maxNatFreq Ω + κ * Real.sin (Rω * τ) +
              (κ * Real.cos (Rω * τ) / (((N - 1 : ℕ) : ℝ) * (am1 + 1))) * S₁) +
            (maxNatFreq Ω + κ * Real.sin (Rω * τ) +
              (κ * Real.cos (Rω * τ) / ((N - 1 : ℕ) : ℝ)) * lowerNeighborSin G' y m₀ +
              (κ / ((N - 1 : ℕ) : ℝ)) *
                ∑ j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y j - y m₀))) / (am + 1) := by
      gcongr
    have h2Nm_cast : ((2 * N - m : ℕ) : ℝ) = 2 * (N : ℝ) - (m : ℝ) := by
      have hcast : ((2 * N - m + m : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by
        congr 1; omega
      push_cast at hcast; linarith
    have halg :
        (am * (maxNatFreq Ω + κ * Real.sin (Rω * τ) +
            (κ * Real.cos (Rω * τ) / (((N - 1 : ℕ) : ℝ) * (am1 + 1))) * S₁) +
          (maxNatFreq Ω + κ * Real.sin (Rω * τ) +
            (κ * Real.cos (Rω * τ) / ((N - 1 : ℕ) : ℝ)) * lowerNeighborSin G' y m₀ +
            (κ / ((N - 1 : ℕ) : ℝ)) *
              ∑ j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y j - y m₀))) / (am + 1) =
        maxNatFreq Ω + κ * Real.sin (Rω * τ) +
          (κ * Real.cos (Rω * τ) / (((N - 1 : ℕ) : ℝ) * (am + 1))) *
            (η * S₁ + lowerNeighborSin G' y m₀) +
          (κ / (((N - 1 : ℕ) : ℝ) * (am + 1))) *
            ((2 * N - m - 1 : ℝ) * (η * Real.cos (Rω * τ) * S₁) +
              ∑ j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y j - y m₀)) := by
      have ham_eq' : am = η * (2 * (N : ℝ) - (m : ℝ)) * (am1 + 1) := by
        rw [ham_eq, h2Nm_cast]
      have ham_ne' : η * (2 * (N : ℝ) - (m : ℝ)) * (am1 + 1) + 1 ≠ 0 :=
        ham_eq' ▸ ham_pos.ne'
      have ham1_ne : am1 + 1 ≠ 0 := ham1_pos.ne'
      have hNm1_ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := hNm1_pos.ne'
      rw [ham_eq']
      field_simp; ring
    have hlast_le :
        (κ / (((N - 1 : ℕ) : ℝ) * (am + 1))) *
          ((2 * N - m - 1 : ℝ) * (η * Real.cos (Rω * τ) * S₁) +
            ∑ j ∈ Finset.univ.filter (m₀ < ·), Real.sin (y j - y m₀)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) htail_nonpos
    rw [halg, hsum_shift] at hcomb1
    exact hcomb1.trans (by linarith)

/-- Top-down inductive velocity estimate for `upperEnsemble N η _ m` along `kuramotoVel` on a
strongly connected digraph when `θ (σ ·) t` is monotone, `phaseDiam θ t < ξ`, and delayed
phase differences at time `t` are bounded by `velBound Ω κ * maxDelay τMat`. -/
theorem upperEnsemble_vel_le {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (τMat : Fin N → Fin N → ℝ) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (σ : Equiv.Perm (Fin N)) {t : ℝ} (ht : 0 < t) {ξ η : ℝ}
    (hmono : Monotone (fun k => θ (σ k) t)) (hd : phaseDiam θ t < ξ) (hξ : ξ < Real.pi)
    (hη_sin : 1 / Real.sin ξ < η)
    (hη_cos : 1 / Real.cos (velBound Ω κ * maxDelay τMat) < η) (hη_two : 2 < η)
    (hRωτ_nn : 0 ≤ velBound Ω κ * maxDelay τMat)
    (hRωτ_lt : velBound Ω κ * maxDelay τMat < Real.pi / 4)
    (hdelay_sub : ∀ i j, |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat)
    {m : ℕ} (hm : m < N) :
    upperEnsemble N η (fun k => kuramotoVel θ (σ k) t) m ≤
      maxNatFreq Ω + κ * Real.sin (velBound Ω κ * maxDelay τMat) +
        (κ * Real.cos (velBound Ω κ * maxDelay τMat) /
          (((N - 1 : ℕ) : ℝ) * (upperCoeff N η m + 1))) *
          ∑ i ∈ Finset.univ.filter (⟨m, hm⟩ ≤ ·),
            η ^ (i.val - m) *
              (let S : Finset (Fin N) := ((influenceNeighbors G (σ i)).image σ.symm).filter (· ≤ i)
               if h : S.Nonempty then S.inf' h (fun j => Real.sin (θ (σ j) t - θ (σ i) t))
               else 0) := by
  have heq : (fun k => kuramotoVel θ (σ k) t) =
      fun k => kuramotoRightVel G Ω κ τMat θ (σ k) t :=
    funext fun k => kuramotoVel_of_pos hsol (σ k) ht
  have hlow_eq :
      ∀ i : Fin N,
        lowerNeighborSin (G.mapEquiv σ.symm) (fun k => θ (σ k) t) i =
          (let S : Finset (Fin N) := ((influenceNeighbors G (σ i)).image σ.symm).filter (· ≤ i)
           if h : S.Nonempty then S.inf' h (fun j => Real.sin (θ (σ j) t - θ (σ i) t))
           else 0) := by
    intro i
    rw [lowerNeighborSin_def]
    have hS : (influenceNeighbors (G.mapEquiv σ.symm) i).filter (· ≤ i) =
        ((influenceNeighbors G (σ i)).image σ.symm).filter (· ≤ i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_image, mem_influenceNeighbors,
        Digraph.mapEquiv_adj, Equiv.symm_symm]
      constructor
      · rintro ⟨hadj, hji⟩
        exact ⟨⟨σ j, hadj, σ.symm_apply_apply j⟩, hji⟩
      · rintro ⟨⟨u, hadj, rfl⟩, hji⟩
        simpa using ⟨hadj, hji⟩
    simp only [hS]
  have hub := upperEnsemble_rightVel_le hN hG Ω hκ τMat θ σ t hmono hd hξ hη_sin hη_cos hη_two
    hRωτ_nn hRωτ_lt hdelay_sub ((N - 1) - m) m rfl hm
  rw [heq]
  simpa only [hlow_eq] using hub

private lemma upperEnsemble_neg {N : ℕ} (η : ℝ) (x : Fin N → ℝ) :
    ∀ d : ℕ, ∀ m : ℕ, N - m = d → m < N →
      upperEnsemble N η (fun k => -x k) m = -upperEnsemble N η x m
  | 0, m, hd, hm => by omega
  | d + 1, m, hd, hm => by
    by_cases hm1 : m + 1 < N
    · have ih := upperEnsemble_neg η x d (m + 1) (by omega) hm1
      rw [upperEnsemble_of_lt hm1, upperEnsemble_of_lt hm1, ih]
      ring
    · have hN : 0 < N := by omega
      have hm_eq : m = N - 1 := by omega
      subst hm_eq
      rw [upperEnsemble_last hN, upperEnsemble_last hN]

private lemma lowerEnsemble_last_rightVel_ge {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ) (σ : Equiv.Perm (Fin N)) (t : ℝ)
    {ξ η : ℝ} (hmono : Monotone (fun k => θ (σ k) t)) (hd : phaseDiam θ t < ξ)
    (hξ : ξ < Real.pi) (hη_sin : 1 / Real.sin ξ < η)
    (hη_cos : 1 / Real.cos (velBound Ω κ * maxDelay τMat) < η) (hη_two : 2 < η)
    (hRωτ_nn : 0 ≤ velBound Ω κ * maxDelay τMat)
    (hRωτ_lt : velBound Ω κ * maxDelay τMat < Real.pi / 4)
    (hdelay_sub : ∀ i j, |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat) :
    minNatFreq Ω - κ * Real.sin (velBound Ω κ * maxDelay τMat) +
        (κ * Real.cos (velBound Ω κ * maxDelay τMat) /
          (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1))) *
          Real.sin (θ (σ ⟨N - 1, by omega⟩) t - θ (σ ⟨0, by omega⟩) t) ≤
      lowerEnsemble N η (fun k => kuramotoRightVel G Ω κ τMat θ (σ k) t) (N - 1) := by
  let Ω' : Fin N → ℝ := fun i => -Ω i
  let θ' : Fin N → ℝ → ℝ := fun i s => -θ i s
  let σ' : Equiv.Perm (Fin N) := σ * Fin.revPerm
  have hvel_eq : ∀ i, kuramotoRightVel G Ω' κ τMat θ' i t = -kuramotoRightVel G Ω κ τMat θ i t := by
    intro i
    simp only [kuramotoRightVel, Ω', θ']
    have hsum_eq :
        (∑ j : Fin N,
          if j ≠ i then adjIndicator G i j * Real.sin (-θ j (t - τMat i j) - -θ i t) else 0) =
        -∑ j : Fin N,
          if j ≠ i then adjIndicator G i j * Real.sin (θ j (t - τMat i j) - θ i t) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [show -θ j (t - τMat i j) - -θ i t = -(θ j (t - τMat i j) - θ i t) by ring,
          Real.sin_neg]
        ring
      · simp
    rw [hsum_eq]; ring
  have hRω_eq : velBound Ω' κ = velBound Ω κ := by
    have hN_pos : 0 < N := by omega
    let _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    simp only [velBound_def, Ω', abs_neg]
  have hdiam_eq : phaseDiam θ' t = phaseDiam θ t := by
    have hN_pos : 0 < N := by omega
    let _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    simp only [phaseDiam_def, vecDiam_def, θ']
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p _ => ?_
      rw [show -θ p.1 t - -θ p.2 t = -(θ p.1 t - θ p.2 t) by ring, abs_neg]
      exact Finset.le_sup' (fun q : Fin N × Fin N => |θ q.1 t - θ q.2 t|) (Finset.mem_univ p)
    · refine Finset.sup'_le _ _ fun p _ => ?_
      have habs := Finset.le_sup' (fun q : Fin N × Fin N => |-θ q.1 t - -θ q.2 t|)
        (Finset.mem_univ p)
      rwa [show -θ p.1 t - -θ p.2 t = -(θ p.1 t - θ p.2 t) by ring, abs_neg] at habs
  have hmono' : Monotone (fun k => θ' (σ' k) t) := by
    intro a b hab
    dsimp only [θ', σ']
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.revPerm_apply]
    exact neg_le_neg (hmono (Fin.rev_le_rev.mpr hab))
  have hdelay' : ∀ i j, |θ' j (t - τMat i j) - θ' j t| ≤ velBound Ω' κ * maxDelay τMat := by
    intro i j
    rw [hRω_eq, show θ' j (t - τMat i j) - θ' j t = -(θ j (t - τMat i j) - θ j t) by ring, abs_neg]
    exact hdelay_sub i j
  have hup := upperEnsemble_rightVel_le hN hG Ω' hκ τMat θ' σ' t hmono'
    (hdiam_eq ▸ hd) hξ hη_sin (hRω_eq ▸ hη_cos) hη_two (hRω_eq ▸ hRωτ_nn)
    (hRω_eq ▸ hRωτ_lt) hdelay' (N - 1) 0 (Nat.sub_zero _) (by omega)
  let G' : Digraph (Fin N) := G.mapEquiv σ'.symm
  have hG' : G'.IsStronglyConnected := Digraph.isStronglyConnected_mapEquiv_iff.mpr hG
  have hy'_diam : vecDiam (fun k => θ' (σ' k) t) < ξ := by
    rw [vecDiam_perm (fun i => θ' i t) σ', ← phaseDiam_def, hdiam_eq]
    exact hd
  have hN_pos : 0 < N := by omega
  have hsum_le := sum_lowerNeighborSin_le_of_lt_xi hN hG' hmono' hy'_diam hξ hη_sin hη_two
    ⟨0, hN_pos⟩
  have hbk0_le : (barK G' ⟨0, hN_pos⟩).val ≤ 0 := barK_le hG' hN ⟨0, hN_pos⟩
  have hbk0 : barK G' ⟨0, hN_pos⟩ = ⟨0, hN_pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hbk0_le)
  rw [hbk0] at hsum_le
  have h0_rev : σ' ⟨0, hN_pos⟩ = σ ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩ := by
    dsimp only [σ']
    rw [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    congr 1
  have hlast_rev : σ' ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩ = σ ⟨0, hN_pos⟩ := by
    dsimp only [σ']
    rw [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  have hsin_eq :
      Real.sin (θ' (σ' ⟨0, by omega⟩) t - θ' (σ' ⟨N - 1, by omega⟩) t) =
        -Real.sin (θ (σ ⟨N - 1, by omega⟩) t - θ (σ ⟨0, by omega⟩) t) := by
    rw [h0_rev, hlast_rev]
    dsimp only [θ']
    rw [show -θ (σ ⟨N - 1, by omega⟩) t - -θ (σ ⟨0, by omega⟩) t =
      -(θ (σ ⟨N - 1, by omega⟩) t - θ (σ ⟨0, by omega⟩) t) by ring, Real.sin_neg]
  have hlow_eq :
      lowerEnsemble N η (fun k => kuramotoRightVel G Ω κ τMat θ (σ k) t) (N - 1) =
        -upperEnsemble N η (fun k => kuramotoRightVel G Ω' κ τMat θ' (σ' k) t) 0 := by
    have hlt : N - 1 < N := Nat.sub_lt (by omega) zero_lt_one
    rw [lowerEnsemble_eq_upperEnsemble_rev η _ hlt, Nat.sub_self,
      ← upperEnsemble_neg η _ N 0 (Nat.sub_zero N) (by omega)]
    congr 1; ext k; dsimp only [σ']
    rw [Function.comp_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply, hvel_eq, neg_neg]
  have hcos_pos : 0 < Real.cos (velBound Ω κ * maxDelay τMat) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hη_nn : 0 ≤ η := by linarith
  have h1 : 0 < upperCoeff N η 0 + 1 := by linarith [upperCoeff_nonneg N hη_nn 0]
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hpref_nn :
      0 ≤ κ * Real.cos (velBound Ω κ * maxDelay τMat) /
        (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1)) := by
    positivity
  have hcomb :
      upperEnsemble N η (fun k => kuramotoRightVel G Ω' κ τMat θ' (σ' k) t) 0 ≤
        -minNatFreq Ω + κ * Real.sin (velBound Ω κ * maxDelay τMat) -
          (κ * Real.cos (velBound Ω κ * maxDelay τMat) /
            (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1))) *
            Real.sin (θ (σ ⟨N - 1, by omega⟩) t - θ (σ ⟨0, by omega⟩) t) := by
    rw [maxNatFreq_neg, hRω_eq] at hup
    have hmul_le := mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsin_eq) hpref_nn
    linarith
  rw [hlow_eq]; linarith

/-- Symmetric bottom-up velocity lower bound for `lowerEnsemble N η _ (N - 1)` on a strongly
connected digraph, derived by negation and index-reversal duality from `upperEnsemble_vel_le`. -/
theorem lowerEnsemble_last_vel_ge {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (τMat : Fin N → Fin N → ℝ) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (σ : Equiv.Perm (Fin N)) {t : ℝ} (ht : 0 < t) {ξ η : ℝ}
    (hmono : Monotone (fun k => θ (σ k) t)) (hd : phaseDiam θ t < ξ) (hξ : ξ < Real.pi)
    (hη_sin : 1 / Real.sin ξ < η)
    (hη_cos : 1 / Real.cos (velBound Ω κ * maxDelay τMat) < η) (hη_two : 2 < η)
    (hRωτ_nn : 0 ≤ velBound Ω κ * maxDelay τMat)
    (hRωτ_lt : velBound Ω κ * maxDelay τMat < Real.pi / 4)
    (hdelay_sub : ∀ i j, |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat) :
    minNatFreq Ω - κ * Real.sin (velBound Ω κ * maxDelay τMat) +
        (κ * Real.cos (velBound Ω κ * maxDelay τMat) /
          (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1))) *
          Real.sin (θ (σ ⟨N - 1, by omega⟩) t - θ (σ ⟨0, by omega⟩) t) ≤
      lowerEnsemble N η (fun k => kuramotoVel θ (σ k) t) (N - 1) := by
  have heq : (fun k => kuramotoVel θ (σ k) t) =
      fun k => kuramotoRightVel G Ω κ τMat θ (σ k) t :=
    funext fun k => kuramotoVel_of_pos hsol (σ k) ht
  rw [heq]
  exact lowerEnsemble_last_rightVel_ge hN hG Ω hκ τMat θ σ t hmono hd hξ hη_sin hη_cos hη_two
    hRωτ_nn hRωτ_lt hdelay_sub

/-- Pointwise differential inequality for `permQ η σ` along `kuramotoRightVel` on a strongly
connected digraph when `σ` sorts `θ · t` monotonically, `phaseDiam θ t < ξ`, and delayed
phase lags are bounded by `velBound Ω κ * maxDelay τMat`. -/
lemma pointwise_permQ_rightVel_le {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ) (σ : Equiv.Perm (Fin N)) (t : ℝ)
    {ξ η : ℝ} (hmono : Monotone (fun k => θ (σ k) t)) (hd : phaseDiam θ t < ξ)
    (hξ : ξ < Real.pi) (hη_sin : 1 / Real.sin ξ < η)
    (hη_cos : 1 / Real.cos (velBound Ω κ * maxDelay τMat) < η) (hη_two : 2 < η)
    (hRωτ_nn : 0 ≤ velBound Ω κ * maxDelay τMat)
    (hRωτ_lt : velBound Ω κ * maxDelay τMat < Real.pi / 4)
    (hdelay_sub : ∀ i j, |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat) :
    permQ η σ (fun i => kuramotoRightVel G Ω κ τMat θ i t) ≤
      natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat) -
        (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
          (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) *
          qFunc η (fun i => θ i t) := by
  have hN_pos : 0 < N := by omega
  let _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  let y : Fin N → ℝ := fun k => θ (σ k) t
  let G' : Digraph (Fin N) := G.mapEquiv σ.symm
  have hG' : G'.IsStronglyConnected := Digraph.isStronglyConnected_mapEquiv_iff.mpr hG
  have hy_diam : vecDiam y < ξ := by
    rw [vecDiam_perm (fun i => θ i t) σ, ← phaseDiam_def]; exact hd
  have hup := upperEnsemble_rightVel_le hN hG Ω hκ τMat θ σ t hmono hd hξ hη_sin hη_cos hη_two
    hRωτ_nn hRωτ_lt hdelay_sub (N - 1) 0 (Nat.sub_zero _) hN_pos
  have hsum_le := sum_lowerNeighborSin_le_of_lt_xi hN hG' hmono hy_diam hξ hη_sin hη_two
    ⟨0, hN_pos⟩
  have hbk0_le : (barK G' ⟨0, hN_pos⟩).val ≤ 0 := barK_le hG' hN ⟨0, hN_pos⟩
  have hbk0 : barK G' ⟨0, hN_pos⟩ = ⟨0, hN_pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hbk0_le)
  rw [hbk0] at hsum_le
  have hcos_pos : 0 < Real.cos (velBound Ω κ * maxDelay τMat) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hη_nn : 0 ≤ η := by linarith
  have h1 : 0 < upperCoeff N η 0 + 1 := by linarith [upperCoeff_nonneg N hη_nn 0]
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hpref_nn :
      0 ≤ κ * Real.cos (velBound Ω κ * maxDelay τMat) /
        (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1)) := by
    positivity
  have hsin_neg :
      Real.sin (y ⟨0, hN_pos⟩ - y ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩) =
        -Real.sin (y ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩ - y ⟨0, hN_pos⟩) := by
    rw [show y ⟨0, hN_pos⟩ - y ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩ =
      -(y ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩ - y ⟨0, hN_pos⟩) by ring, Real.sin_neg]
  have hup_sin :
      upperEnsemble N η (fun k => kuramotoRightVel G Ω κ τMat θ (σ k) t) 0 ≤
        maxNatFreq Ω + κ * Real.sin (velBound Ω κ * maxDelay τMat) -
          (κ * Real.cos (velBound Ω κ * maxDelay τMat) /
            (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1))) *
            Real.sin (y ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩ - y ⟨0, hN_pos⟩) := by
    have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsin_neg) hpref_nn
    linarith
  have hlow := lowerEnsemble_last_rightVel_ge hN hG Ω hκ τMat θ σ t hmono hd hξ hη_sin hη_cos
    hη_two hRωτ_nn hRωτ_lt hdelay_sub
  have hdiff_diam :
      y ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩ - y ⟨0, hN_pos⟩ = phaseDiam θ t := by
    rw [← vecDiam_eq_last_sub_first y hmono, vecDiam_perm (fun i => θ i t) σ, ← phaseDiam_def]
  have hξ_pos : 0 < ξ := lt_of_le_of_lt (phaseDiam_nonneg θ t) hd
  have hsinξ_pos : 0 < Real.sin ξ := Real.sin_pos_of_pos_of_lt_pi hξ_pos hξ
  have hsin_conc : (Real.sin ξ / ξ) * phaseDiam θ t ≤ Real.sin (phaseDiam θ t) := by
    have hconc := strictConcaveOn_sin_Icc.concaveOn
    have ha_nn : 0 ≤ 1 - phaseDiam θ t / ξ :=
      sub_nonneg.mpr ((div_le_one hξ_pos).mpr hd.le)
    have hb_nn : 0 ≤ phaseDiam θ t / ξ := div_nonneg (phaseDiam_nonneg θ t) hξ_pos.le
    have hcomb : (1 - phaseDiam θ t / ξ) • (0 : ℝ) + (phaseDiam θ t / ξ) • ξ = phaseDiam θ t := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ _ hξ_pos.ne'
    have hineq := hconc.2 ⟨le_rfl, Real.pi_pos.le⟩ ⟨hξ_pos.le, hξ.le⟩ ha_nn hb_nn (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at hineq
    linarith [show (phaseDiam θ t / ξ) * Real.sin ξ = (Real.sin ξ / ξ) * phaseDiam θ t by ring]
  have hsin_q : (Real.sin ξ / ξ) * qFunc η (fun i => θ i t) ≤ Real.sin (phaseDiam θ t) :=
    (mul_le_mul_of_nonneg_left (qFunc_le_vecDiam hN (by linarith : 1 < η) (fun i => θ i t))
      (div_nonneg hsinξ_pos.le hξ_pos.le)).trans hsin_conc
  have hΩ_spread := maxNatFreq_sub_minNatFreq_le Ω
  have hcoeff_eq :
      (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
          (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1))) * (Real.sin ξ / ξ) =
        2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
          (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ) := by
    rw [kuramotoC_def]
    have h1_ne : upperCoeff N η 0 + 1 ≠ 0 := h1.ne'
    have hNm1 : ((N - 1 : ℕ) : ℝ) ≠ 0 := hNm1_pos.ne'
    field_simp
  have hmul_sin := mul_le_mul_of_nonneg_left hsin_q (by positivity :
    0 ≤ 2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
      (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1)))
  rw [← mul_assoc, hcoeff_eq] at hmul_sin
  rw [permQ_def]
  change upperEnsemble N η (fun k => kuramotoRightVel G Ω κ τMat θ (σ k) t) 0 -
      lowerEnsemble N η (fun k => kuramotoRightVel G Ω κ τMat θ (σ k) t) (N - 1) ≤ _
  rw [hdiff_diam] at hup_sin hlow
  have h2x :
      (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
          (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1))) * Real.sin (phaseDiam θ t) =
        2 * ((κ * Real.cos (velBound Ω κ * maxDelay τMat) /
          (((N - 1 : ℕ) : ℝ) * (upperCoeff N η 0 + 1))) * Real.sin (phaseDiam θ t)) := by
    ring
  linarith

/-- Pointwise differential inequality for `permQ η σ` along the velocity vector at any time
`t > 0` on a strongly connected digraph where `σ` sorts `θ · t` monotonically,
`phaseDiam θ t < ξ`, and delayed phase lags are bounded by `velBound Ω κ * maxDelay τMat`. -/
theorem pointwise_permQ_vel_le {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (τMat : Fin N → Fin N → ℝ) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (σ : Equiv.Perm (Fin N)) {t : ℝ} (ht : 0 < t) {ξ η : ℝ}
    (hmono : Monotone (fun k => θ (σ k) t)) (hd : phaseDiam θ t < ξ) (hξ : ξ < Real.pi)
    (hη_sin : 1 / Real.sin ξ < η)
    (hη_cos : 1 / Real.cos (velBound Ω κ * maxDelay τMat) < η) (hη_two : 2 < η)
    (hRωτ_nn : 0 ≤ velBound Ω κ * maxDelay τMat)
    (hRωτ_lt : velBound Ω κ * maxDelay τMat < Real.pi / 4)
    (hdelay_sub : ∀ i j, |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat) :
    permQ η σ (fun i => kuramotoVel θ i t) ≤
      natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat) -
        (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
          (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) *
          qFunc η (fun i => θ i t) := by
  have heq : (fun i => kuramotoVel θ i t) =
      fun i => kuramotoRightVel G Ω κ τMat θ i t :=
    funext fun i => kuramotoVel_of_pos hsol i ht
  rw [heq]
  exact pointwise_permQ_rightVel_le hN hG Ω hκ τMat θ σ t hmono hd hξ hη_sin hη_cos hη_two
    hRωτ_nn hRωτ_lt hdelay_sub

end PointwiseDerivativeAndEnsembles

end Papers.arxiv_2406_01703
