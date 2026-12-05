module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2407_14175.AccumulatedError
public import Papers.arxiv_2407_14175.QuantizationProjection

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Plain Parameter Algorithm (PPA): Grid, Tail Propagation, and Non-Asymptotic Error Bounds

This module formalizes the linear quantization grid $\xi_{\mathrm{lin}}(m, w, z)$, the Plain
Parameter Algorithm (PPA) iteration, one-step tail propagation through the DBO, explicit tail
functional bounds, and the non-asymptotic projection error bounds of `arXiv:2407.14175v1`.

## Main declarations

- `Papers.«arxiv-2407.14175».xiLin`, `Papers.«arxiv-2407.14175».xiLin_center`,
  `Papers.«arxiv-2407.14175».xiLin_halfWidth_of_two_le`,
  `Papers.«arxiv-2407.14175».xiLin_delta_of_two_le`: evenly spaced linear quantization grid
  $\xi_{\mathrm{lin}}(m, w, z)$.
- `Papers.«arxiv-2407.14175».DistributionalMDP.ppaIter`,
  `Papers.«arxiv-2407.14175».ppaDelta`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ae_ppaIter_mem_Icc`: the PPA iteration sequence
  (`\label{def:plain}`), mesh width $\delta(k)$, and compact support.
- `Papers.«arxiv-2407.14175».DistributionalMDP.tailW_dbo_ppaIter_le`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.tailL_dbo_ppaIter_le`: one-step tail propagation
  through the DBO (`\label{lemma:Tetatail}`).
- `Papers.«arxiv-2407.14175».tailW_le_of_poly`, `Papers.«arxiv-2407.14175».tailW_le_of_exp`,
  `Papers.«arxiv-2407.14175».tailW_eq_zero_of_ae_abs_sub_le`,
  `Papers.«arxiv-2407.14175».tailL_le_of_poly`, `Papers.«arxiv-2407.14175».tailL_le_of_exp`,
  `Papers.«arxiv-2407.14175».tailL_eq_zero_of_ae_abs_sub_le`: explicit tail functional bounds
  (`\label{lemma:tail_bound}`).
- `Papers.«arxiv-2407.14175».DistributionalMDP.shiftedPolyMoment`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.shiftedExpMoment`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_wOT_le_poly`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_wOT_le_exp`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_wOT_le_bounded`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_lBeta_le_poly`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_lBeta_le_exp`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_lBeta_le_bounded`: shifted moment
  constants and non-asymptotic projection error bounds (`\label{thm:bounds}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`):
- Section 4.1 opening (`\label{sec:plain}`, `\label{def:plain}`),
- Appendix B (`\label{lemma:Tetatail}`, `\label{lemma:tail_bound}`, `\label{thm:bounds}`).

## Formalization notes

In `\label{lemma:tail_bound}`(b) (line 1006), the hypothesis is stated as $1 \le 1/\beta < \alpha$
(requiring $\beta \le 1$), while `\label{thm:bounds}`(b) (line 1033) invokes it for $\beta \ge 1$
and $\beta > 1/\alpha$. The bound holds for all $\beta > 0$ with $1/\beta < \alpha$, which is
formalized in `tailL_le_of_poly`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-! ### 1. Linear Quantization Grid $\xi_{\mathrm{lin}}(m, w, z)$ (`\label{sec:plain}`) -/

private lemma sub_one_pos_of_two_le {m : ℕ} (hm2 : 2 ≤ m) : (0 : ℝ) < (m : ℝ) - 1 := by
  linarith [(Nat.ofNat_le_cast.mpr hm2 : (2 : ℝ) ≤ m)]

/-- Evenly spaced linear quantization grid $\xi_{\mathrm{lin}}(m, w, z) \in \Xi_m$ centered at
$z$ with half-width $w \ge 0$ (`\label{sec:plain}`): for $m = 1$, $x_0 = z$; for $m \ge 2$,
$x_i = z + \frac{2i - (m - 1)}{m - 1} w$ and $y_i = z + \frac{2i + 1 - (m - 1)}{m - 1} w$. -/
def xiLin (m : ℕ) (hm : 1 ≤ m) (w : ℝ) (hw : 0 ≤ w) (z : ℝ) : GridParam m where
  hm := hm
  x i := if 2 ≤ m then z + ((2 * (i.1 : ℝ) - ((m : ℝ) - 1)) / ((m : ℝ) - 1)) * w else z
  y i := z + ((2 * (i.1 : ℝ) + 1 - ((m : ℝ) - 1)) / ((m : ℝ) - 1)) * w
  x_le_y i := by
    have hm2 : 2 ≤ m := by have := i.2; omega
    have hm1 := sub_one_pos_of_two_le hm2
    simp only [hm2, ↓reduceIte]
    have hfrac :
        (2 * (i.1 : ℝ) - ((m : ℝ) - 1)) / ((m : ℝ) - 1) ≤
          (2 * (i.1 : ℝ) + 1 - ((m : ℝ) - 1)) / ((m : ℝ) - 1) := by
      rw [div_le_div_iff_of_pos_right hm1]; linarith
    linarith [mul_le_mul_of_nonneg_right hfrac hw]
  y_le_x i := by
    have hm2 : 2 ≤ m := by have := i.2; omega
    have hm1 := sub_one_pos_of_two_le hm2
    simp only [hm2, ↓reduceIte]
    have hfrac :
        (2 * (i.1 : ℝ) + 1 - ((m : ℝ) - 1)) / ((m : ℝ) - 1) ≤
          (2 * (((i.1 + 1 : ℕ) : ℝ)) - ((m : ℝ) - 1)) / ((m : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_one, div_le_div_iff_of_pos_right hm1]; linarith
    linarith [mul_le_mul_of_nonneg_right hfrac hw]

lemma xiLin_x_of_eq_one {m : ℕ} (hm : 1 ≤ m) (h1 : m = 1) (w : ℝ) (hw : 0 ≤ w) (z : ℝ)
    (i : Fin m) :
    (xiLin m hm w hw z).x i = z := by
  have hnot : ¬ (2 ≤ m) := by omega
  unfold xiLin; simp [hnot]

lemma xiLin_x_of_two_le {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) (w : ℝ) (hw : 0 ≤ w) (z : ℝ)
    (i : Fin m) :
    (xiLin m hm w hw z).x i =
      z + ((2 * (i.1 : ℝ) - ((m : ℝ) - 1)) / ((m : ℝ) - 1)) * w := by
  unfold xiLin; simp [hm2]

lemma xiLin_y_apply {m : ℕ} (hm : 1 ≤ m) (w : ℝ) (hw : 0 ≤ w) (z : ℝ) (i : Fin (m - 1)) :
    (xiLin m hm w hw z).y i =
      z + ((2 * (i.1 : ℝ) + 1 - ((m : ℝ) - 1)) / ((m : ℝ) - 1)) * w := by
  unfold xiLin; rfl

/-- The midpoint of `xiLin m hm w hw z` equals $z$ for all $m \ge 1$. -/
@[simp]
theorem xiLin_center {m : ℕ} (hm : 1 ≤ m) (w : ℝ) (hw : 0 ≤ w) (z : ℝ) :
    (xiLin m hm w hw z).center = z := by
  rw [GridParam.center_def]
  rcases (by omega : m = 1 ∨ 2 ≤ m) with h1 | hm2
  · rw [xiLin_x_of_eq_one hm h1, xiLin_x_of_eq_one hm h1]; ring
  · rw [xiLin_x_of_two_le hm hm2, xiLin_x_of_two_le hm hm2]
    dsimp only
    rw [Nat.cast_sub hm, Nat.cast_one, Nat.cast_zero]
    ring

/-- The half-width of `xiLin m hm w hw z` equals $w$ for all $m \ge 2$. -/
@[simp]
theorem xiLin_halfWidth_of_two_le {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) (w : ℝ) (hw : 0 ≤ w)
    (z : ℝ) :
    (xiLin m hm w hw z).halfWidth = w := by
  rw [GridParam.halfWidth_def, xiLin_x_of_two_le hm hm2, xiLin_x_of_two_le hm hm2]
  dsimp only
  rw [Nat.cast_sub hm, Nat.cast_one, Nat.cast_zero]
  have hm1 : (m : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hm2).ne'
  field_simp [hm1]; ring

lemma xiLin_halfWidth_of_eq_one {m : ℕ} (hm : 1 ≤ m) (h1 : m = 1) (w : ℝ) (hw : 0 ≤ w) (z : ℝ) :
    (xiLin m hm w hw z).halfWidth = 0 := by
  rw [GridParam.halfWidth_def, xiLin_x_of_eq_one hm h1, xiLin_x_of_eq_one hm h1]; ring

lemma xiLin_halfWidth_le {m : ℕ} (hm : 1 ≤ m) (w : ℝ) (hw : 0 ≤ w) (z : ℝ) :
    (xiLin m hm w hw z).halfWidth ≤ w := by
  rcases (by omega : m = 1 ∨ 2 ≤ m) with h1 | hm2
  · rwa [xiLin_halfWidth_of_eq_one hm h1]
  · rw [xiLin_halfWidth_of_two_le hm hm2]

/-- The mesh width of `xiLin m hm w hw z` equals $2w / (m - 1)$ for all $m \ge 2$. -/
theorem xiLin_delta_of_two_le {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) (w : ℝ) (hw : 0 ≤ w) (z : ℝ) :
    (xiLin m hm w hw z).delta = 2 * w / ((m : ℝ) - 1) := by
  have hm1 := sub_one_pos_of_two_le hm2
  have hconst : ∀ i : Fin (m - 1),
      |(xiLin m hm w hw z).x ⟨i.1 + 1, by omega⟩ - (xiLin m hm w hw z).x ⟨i.1, by omega⟩| =
        2 * w / ((m : ℝ) - 1) := by
    intro i
    rw [xiLin_x_of_two_le hm hm2, xiLin_x_of_two_le hm hm2]
    dsimp only
    rw [Nat.cast_add, Nat.cast_one]
    have hdiff :
        (z + ((2 * ((i.1 : ℝ) + 1) - ((m : ℝ) - 1)) / ((m : ℝ) - 1)) * w) -
          (z + ((2 * (i.1 : ℝ) - ((m : ℝ) - 1)) / ((m : ℝ) - 1)) * w) =
          2 * w / ((m : ℝ) - 1) := by
      field_simp [hm1.ne']; ring
    rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two hw) hm1.le)]
  refine le_antisymm ?_ ?_
  · rw [GridParam.delta_def, dite_eq_left hm2]
    exact Finset.sup'_le _ _ fun i _ ↦ le_of_eq (hconst i)
  · rw [← hconst ⟨0, by omega⟩]
    exact (xiLin m hm w hw z).abs_x_sub_le_delta ⟨0, by omega⟩

/-! ### 2. Plain Parameter Algorithm (PPA) (`\label{def:plain}`) -/

/-- Mesh width $\delta(k) = \frac{2 W(k)}{M(k) - 1}$ for $M(k) \ge 2$ (`0` when $M(k) \le 1$)
(`\label{sec:plain}`). -/
def ppaDelta (M : ℕ → ℕ) (W : ℕ → ℝ) (k : ℕ) : ℝ :=
  if 2 ≤ M k then 2 * W k / ((M k : ℝ) - 1) else 0

lemma ppaDelta_def (M : ℕ → ℕ) (W : ℕ → ℝ) (k : ℕ) :
    ppaDelta M W k = if 2 ≤ M k then 2 * W k / ((M k : ℝ) - 1) else 0 := by
  unfold ppaDelta; rfl

lemma ppaDelta_of_two_le {M : ℕ → ℕ} {W : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ M k) :
    ppaDelta M W k = 2 * W k / ((M k : ℝ) - 1) := by
  rw [ppaDelta_def, ite_eq_left hk]

lemma ppaDelta_nonneg {M : ℕ → ℕ} {W : ℕ → ℝ} (hW : ∀ k, 0 ≤ W k) (k : ℕ) :
    0 ≤ ppaDelta M W k := by
  rw [ppaDelta_def]; split_ifs with hk
  · exact div_nonneg (mul_nonneg zero_le_two (hW k)) (sub_one_pos_of_two_le hk).le
  · exact le_rfl

lemma xiLin_delta_eq_ppaDelta (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (z : ℝ) (k : ℕ) :
    (xiLin (M k) (hM k) (W k) (hW k) z).delta = ppaDelta M W k := by
  rw [ppaDelta_def]
  split_ifs with hm2
  · exact xiLin_delta_of_two_le (hM k) hm2 (W k) (hW k) z
  · exact (xiLin (M k) (hM k) (W k) (hW k) z).delta_of_eq_one (by have := hM k; omega)

namespace DistributionalMDP

section PPADef

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Plain Parameter Algorithm (PPA) iterates (`\label{def:plain}`): $\eta^{(0)}_s = \delta_z$
and $\eta^{(k+1)}_s = \Pi(\mathcal{T}_s \eta^{(k)}, \xi_{\mathrm{lin}}(M(k + 1), W(k + 1), z))$.
-/
def ppaIter (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) :
    ℕ → S → ProbabilityMeasure ℝ
  | 0 => fun _ ↦ diracProb z
  | k + 1 => fun s ↦
      quantProj (mdp.dbo (ppaIter M hM W hW z k) s)
        (xiLin (M (k + 1)) (hM (k + 1)) (W (k + 1)) (hW (k + 1)) z)

@[simp]
lemma ppaIter_zero (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) :
    mdp.ppaIter M hM W hW z 0 = fun _ ↦ diracProb z := by
  unfold ppaIter; rfl

@[simp]
lemma ppaIter_succ (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ)
    (k : ℕ) :
    mdp.ppaIter M hM W hW z (k + 1) = fun s ↦
      quantProj (mdp.dbo (mdp.ppaIter M hM W hW z k) s)
        (xiLin (M (k + 1)) (hM (k + 1)) (W (k + 1)) (hW (k + 1)) z) := by
  conv_lhs => unfold ppaIter

/-- PPA coincides with the general DDP iteration (`ddpIter`) on the dependent parameter space
$\Sigma_{m \in \mathbb{N}} \Xi_m$. -/
lemma ppaIter_eq_ddpIter (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (z : ℝ) (n : ℕ) :
    mdp.ppaIter M hM W hW z n =
      mdp.ddpIter (fun μ (ξ : Σ m, GridParam m) ↦ quantProj μ ξ.2)
        (fun _ _ k ↦ ⟨M k, xiLin (M k) (hM k) (W k) (hW k) z⟩) (fun _ ↦ diracProb z) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [ppaIter_succ, ddpIter_succ, ddpStep_def, ih]

/-- For every $k \in \mathbb{N}$ and $s \in \mathcal{S}$, the PPA iterate $\eta^{(k)}_s$ is almost
surely supported on $[z - W(k), z + W(k)]$. -/
theorem ae_ppaIter_mem_Icc (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (z : ℝ) (k : ℕ) (s : S) :
    ∀ᵐ t ∂(mdp.ppaIter M hM W hW z k s : Measure ℝ), t ∈ Set.Icc (z - W k) (z + W k) := by
  cases k with
  | zero =>
    rw [ppaIter_zero, coe_diracProb]
    exact (ae_dirac_iff (measurableSet_Icc : MeasurableSet (Set.Icc (z - W 0) (z + W 0)))).mpr
      ⟨by linarith [hW 0], by linarith [hW 0]⟩
  | succ k =>
    rw [ppaIter_succ]
    let ξ := xiLin (M (k + 1)) (hM (k + 1)) (W (k + 1)) (hW (k + 1)) z
    refine (ae_quantProj_mem_Icc (mdp.dbo (mdp.ppaIter M hM W hW z k) s) ξ).mono fun t ht ↦ ?_
    have hw_le : ξ.halfWidth ≤ W (k + 1) :=
      xiLin_halfWidth_le (hM (k + 1)) (W (k + 1)) (hW (k + 1)) z
    rw [xiLin_center] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end PPADef

/-! ### 3. One-Step Tail Propagation Through the DBO (`\label{lemma:Tetatail}`) -/

section TailPropagation

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

private lemma measure_conv_scale_abs_sub_gt_le (r_meas η_meas : Measure ℝ)
    [IsProbabilityMeasure η_meas]
    {γ z w_prev w x : ℝ} (hγ0 : 0 ≤ γ) (hw_le : w_prev ≤ w)
    (hη : ∀ᵐ y ∂η_meas, y ∈ Set.Icc (z - w_prev) (z + w_prev)) :
    (r_meas ∗ (η_meas.map (fun y ↦ γ * y))) {t : ℝ | w + x < |t - z|} ≤
      r_meas {r : ℝ | (1 - γ) * w + x < |r - (1 - γ) * z|} := by
  have hm_scale : Measurable (fun y : ℝ ↦ γ * y) := by fun_prop
  have hm_set : MeasurableSet {t : ℝ | w + x < |t - z|} :=
    measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  have hconv_eq : (r_meas ∗ (η_meas.map (fun y ↦ γ * y))) {t : ℝ | w + x < |t - z|} =
      (r_meas.prod η_meas) {p : ℝ × ℝ | w + x < |(p.1 + γ * p.2) - z|} := by
    rw [Measure.conv, Measure.map_apply measurable_add hm_set]
    have hprod : r_meas.prod (η_meas.map (fun y ↦ γ * y)) =
        (r_meas.prod η_meas).map (Prod.map id (fun y ↦ γ * y)) := by
      simpa using Measure.map_prod_map r_meas η_meas measurable_id hm_scale
    rw [hprod, Measure.map_apply (measurable_id.prodMap hm_scale)
      (hm_set.preimage measurable_add)]
    rfl
  rw [hconv_eq]
  let B' : Set ℝ := {r : ℝ | (1 - γ) * w + x < |r - (1 - γ) * z|}
  let E : Set ℝ := {y : ℝ | ¬ y ∈ Set.Icc (z - w_prev) (z + w_prev)}
  have hsub : {p : ℝ × ℝ | w + x < |(p.1 + γ * p.2) - z|} ⊆
      (B' ×ˢ Set.univ) ∪ (Set.univ ×ˢ E) := by
    intro ⟨r, y⟩ hlt
    by_cases hy : y ∈ Set.Icc (z - w_prev) (z + w_prev)
    · left
      refine ⟨?_, Set.mem_univ y⟩
      simp only [Set.mem_ofPred_eq, B'] at hlt ⊢
      have hy_abs : |y - z| ≤ w := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have htri : |(r + γ * y) - z| ≤ |r - (1 - γ) * z| + γ * |y - z| := by
        calc |(r + γ * y) - z| = |(r - (1 - γ) * z) + γ * (y - z)| := by ring_nf
          _ ≤ |r - (1 - γ) * z| + |γ * (y - z)| := abs_add_le _ _
          _ = |r - (1 - γ) * z| + γ * |y - z| := by rw [abs_mul, abs_of_nonneg hγ0]
      nlinarith
    · exact Or.inr ⟨Set.mem_univ r, hy⟩
  calc (r_meas.prod η_meas) {p : ℝ × ℝ | w + x < |(p.1 + γ * p.2) - z|}
      ≤ (r_meas.prod η_meas) ((B' ×ˢ Set.univ) ∪ (Set.univ ×ˢ E)) := measure_mono hsub
    _ ≤ (r_meas.prod η_meas) (B' ×ˢ Set.univ) + (r_meas.prod η_meas) (Set.univ ×ˢ E) :=
        measure_union_le _ _
    _ = r_meas B' := by
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
          ae_iff.mp hη, mul_zero, add_zero]

private lemma measurable_tail_prob (μ : ProbabilityMeasure ℝ) (z w : ℝ) :
    Measurable (fun x : ℝ ↦ (μ : Measure ℝ) {t : ℝ | w + x < |t - z|}) :=
  Antitone.measurable fun _ _ hab ↦
    measure_mono fun _ ht ↦ lt_of_le_of_lt (by linarith) (Set.mem_ofPred.mp ht)

/-- One-step $w_\beta$ tail propagation through the DBO (`\label{lemma:Tetatail}`):
if $W(k - 1) \le W(k)$, then
$\mathrm{tail}_{w_\beta}(\mathcal{T}_s \eta^{(k-1)}, z, W(k)) \le
\max_{(a, \bar{s})} \mathrm{tail}_{w_\beta}(\mathcal{L}(R_{sa\bar{s}}),
(1 - \gamma) z, (1 - \gamma) W(k))$. -/
theorem tailW_dbo_ppaIter_le (β : ℝ) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) {k : ℕ} (hW_le : W (k - 1) ≤ W k) (s : S) :
    tailW β (mdp.dbo (mdp.ppaIter M hM W hW z (k - 1)) s) z (W k) ≤
      Finset.univ.sup fun p : A × S ↦
        tailW β (mdp.r s p.1 p.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k) := by
  let ηprev := mdp.ppaIter M hM W hW z (k - 1)
  have hpt : ∀ x : ℝ,
      ENNReal.ofReal (x ^ (β - 1)) *
          (mdp.dbo ηprev s : Measure ℝ) {t : ℝ | W k + x < |t - z|} ≤
        ∑ p : A × S, mdp.transitionEWeight s p.1 p.2 *
          (ENNReal.ofReal (x ^ (β - 1)) *
            (mdp.r s p.1 p.2 : Measure ℝ)
              {r : ℝ | (1 - mdp.γ) * W k + x < |r - (1 - mdp.γ) * z|}) := by
    intro x
    rw [dbo_apply_set, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' _ ↦ ?_
    have hconv := measure_conv_scale_abs_sub_gt_le (mdp.r s a s' : Measure ℝ)
      (ηprev s' : Measure ℝ) mdp.γ_nonneg hW_le (mdp.ae_ppaIter_mem_Icc M hM W hW z (k - 1) s')
      (x := x)
    calc ENNReal.ofReal (x ^ (β - 1)) *
          (mdp.transitionEWeight s a s' *
            ((mdp.r s a s' : Measure ℝ) ∗ ((ηprev s' : Measure ℝ).map (fun y ↦ mdp.γ * y)))
              {t : ℝ | W k + x < |t - z|})
        = mdp.transitionEWeight s a s' *
            (ENNReal.ofReal (x ^ (β - 1)) *
              ((mdp.r s a s' : Measure ℝ) ∗ ((ηprev s' : Measure ℝ).map (fun y ↦ mdp.γ * y)))
                {t : ℝ | W k + x < |t - z|}) := by ring
      _ ≤ mdp.transitionEWeight s a s' *
            (ENNReal.ofReal (x ^ (β - 1)) *
              (mdp.r s a s' : Measure ℝ)
                {r : ℝ | (1 - mdp.γ) * W k + x < |r - (1 - mdp.γ) * z|}) := by gcongr
  have hmeas : ∀ p : A × S, Measurable fun x : ℝ ↦
      mdp.transitionEWeight s p.1 p.2 *
        (ENNReal.ofReal (x ^ (β - 1)) *
          (mdp.r s p.1 p.2 : Measure ℝ)
            {r : ℝ | (1 - mdp.γ) * W k + x < |r - (1 - mdp.γ) * z|}) := fun p ↦
    measurable_const.mul ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (measurable_tail_prob (mdp.r s p.1 p.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)))
  rw [tailW_def]
  calc ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ (β - 1)) *
            (mdp.dbo ηprev s : Measure ℝ) {t : ℝ | W k + x < |t - z|}
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ∑ p : A × S, mdp.transitionEWeight s p.1 p.2 *
            (ENNReal.ofReal (x ^ (β - 1)) *
              (mdp.r s p.1 p.2 : Measure ℝ)
                {r : ℝ | (1 - mdp.γ) * W k + x < |r - (1 - mdp.γ) * z|}) :=
        setLIntegral_mono' measurableSet_Ioi fun x _ ↦ hpt x
    _ = ∑ p : A × S, mdp.transitionEWeight s p.1 p.2 *
          tailW β (mdp.r s p.1 p.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k) := by
        rw [lintegral_finsetSum Finset.univ fun p _ ↦ hmeas p]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp_meas : Measurable fun x : ℝ ↦
            ENNReal.ofReal (x ^ (β - 1)) *
              (mdp.r s p.1 p.2 : Measure ℝ)
                {r : ℝ | (1 - mdp.γ) * W k + x < |r - (1 - mdp.γ) * z|} :=
          (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
            (measurable_tail_prob (mdp.r s p.1 p.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k))
        rw [tailW_def, lintegral_const_mul _ hp_meas]
    _ ≤ ∑ p : A × S, mdp.transitionEWeight s p.1 p.2 *
          (Finset.univ.sup fun q : A × S ↦
            tailW β (mdp.r s q.1 q.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul_right (Finset.le_sup (f := fun q : A × S ↦
            tailW β (mdp.r s q.1 q.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k))
            (Finset.mem_univ p)) _
    _ = Finset.univ.sup fun q : A × S ↦
          tailW β (mdp.r s q.1 q.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k) := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type, mdp.sum_transitionEWeight s, one_mul]

/-- Corollary of `tailW_dbo_ppaIter_le` evaluated at the center and half-width of
`xiLin (M k) (hM k) (W k) (hW k) z` when `2 ≤ M k`. -/
lemma tailW_dbo_ppaIter_xiLin_le (β : ℝ) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) {k : ℕ} (hm2 : 2 ≤ M k) (hW_le : W (k - 1) ≤ W k)
    (s : S) :
    let ξ := xiLin (M k) (hM k) (W k) (hW k) z
    tailW β (mdp.dbo (mdp.ppaIter M hM W hW z (k - 1)) s) ξ.center ξ.halfWidth ≤
      Finset.univ.sup fun p : A × S ↦
        tailW β (mdp.r s p.1 p.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k) := by
  dsimp only
  rw [xiLin_center, xiLin_halfWidth_of_two_le (hM k) hm2]
  exact mdp.tailW_dbo_ppaIter_le β M hM W hW z hW_le s

/-- One-step $\ell_\beta$ ($\beta \ge 1$) tail propagation through the DBO
(`\label{lemma:Tetatail}`): if $W(k - 1) \le W(k)$, then
$\mathrm{tail}_{\ell_\beta}(\mathcal{T}_s \eta^{(k-1)}, z, W(k)) \le
\max_{(a, \bar{s})} \mathrm{tail}_{\ell_\beta}(\mathcal{L}(R_{sa\bar{s}}),
(1 - \gamma) z, (1 - \gamma) W(k))$. -/
theorem tailL_dbo_ppaIter_le {β : ℝ} (hβ1 : 1 ≤ β) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) {k : ℕ} (hW_le : W (k - 1) ≤ W k) (s : S) :
    tailL β (mdp.dbo (mdp.ppaIter M hM W hW z (k - 1)) s) z (W k) ≤
      Finset.univ.sup fun p : A × S ↦
        tailL β (mdp.r s p.1 p.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  let ηprev := mdp.ppaIter M hM W hW z (k - 1)
  let Q : A × S → ℝ → ℝ≥0∞ := fun p x ↦
    (mdp.r s p.1 p.2 : Measure ℝ) {r : ℝ | (1 - mdp.γ) * W k + x < |r - (1 - mdp.γ) * z|}
  have hQ_ne_top : ∀ p x, Q p x ≠ ∞ := fun p x ↦ measure_ne_top _ _
  have hpt : ∀ x : ℝ,
      ((mdp.dbo ηprev s : Measure ℝ) {t : ℝ | W k + x < |t - z|}) ^ β ≤
        ∑ p : A × S, mdp.transitionEWeight s p.1 p.2 * Q p x ^ β := by
    intro x
    have hprob_le : (mdp.dbo ηprev s : Measure ℝ) {t : ℝ | W k + x < |t - z|} ≤
        ∑ p : A × S, mdp.transitionEWeight s p.1 p.2 * Q p x := by
      rw [dbo_apply_set, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_
      refine mul_le_mul_right ?_ _
      exact measure_conv_scale_abs_sub_gt_le (mdp.r s a s' : Measure ℝ)
        (ηprev s' : Measure ℝ) mdp.γ_nonneg hW_le (mdp.ae_ppaIter_mem_Icc M hM W hW z (k - 1) s')
    have hsum_eq : (∑ p : A × S, mdp.transitionEWeight s p.1 p.2 * Q p x) =
        ENNReal.ofReal (∑ p : A × S, mdp.transitionWeight s p.1 p.2 * (Q p x).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun p _ ↦ mul_nonneg (mdp.transitionWeight_nonneg s p.1 p.2) ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ENNReal.ofReal_mul (mdp.transitionWeight_nonneg s p.1 p.2), ofReal_transitionWeight,
        ENNReal.ofReal_toReal (hQ_ne_top p x)]
    have hjens : (∑ p : A × S, mdp.transitionWeight s p.1 p.2 * (Q p x).toReal) ^ β ≤
        ∑ p : A × S, mdp.transitionWeight s p.1 p.2 * (Q p x).toReal ^ β := by
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ β) := convexOn_rpow hβ1
      have hw_sum : ∑ p : A × S, mdp.transitionWeight s p.1 p.2 = 1 := by
        rw [Fintype.sum_prod_type, mdp.sum_transitionWeight s]
      simpa [smul_eq_mul] using hconv.map_sum_le (t := Finset.univ)
        (w := fun p : A × S ↦ mdp.transitionWeight s p.1 p.2)
        (p := fun p : A × S ↦ (Q p x).toReal)
        (fun p _ ↦ mdp.transitionWeight_nonneg s p.1 p.2) hw_sum
        (fun p _ ↦ Set.mem_Ici.mpr ENNReal.toReal_nonneg)
    refine (ENNReal.rpow_le_rpow hprob_le hβ0.le).trans ?_
    rw [hsum_eq, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun p _ ↦
        mul_nonneg (mdp.transitionWeight_nonneg s p.1 p.2) ENNReal.toReal_nonneg) hβ0.le]
    refine (ENNReal.ofReal_le_ofReal hjens).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ ↦
      mul_nonneg (mdp.transitionWeight_nonneg s p.1 p.2)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ENNReal.ofReal_mul (mdp.transitionWeight_nonneg s p.1 p.2), ofReal_transitionWeight,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ0.le,
      ENNReal.ofReal_toReal (hQ_ne_top p x)]
  have hmeas : ∀ p : A × S, Measurable fun x : ℝ ↦
      mdp.transitionEWeight s p.1 p.2 * Q p x ^ β := fun p ↦
    measurable_const.mul
      ((measurable_tail_prob (mdp.r s p.1 p.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)).pow_const β)
  rw [tailL_def]
  calc ∫⁻ x in Set.Ioi (0 : ℝ),
          ((mdp.dbo ηprev s : Measure ℝ) {t : ℝ | W k + x < |t - z|}) ^ β
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ∑ p : A × S, mdp.transitionEWeight s p.1 p.2 * Q p x ^ β :=
        setLIntegral_mono' measurableSet_Ioi fun x _ ↦ hpt x
    _ = ∑ p : A × S, mdp.transitionEWeight s p.1 p.2 *
          tailL β (mdp.r s p.1 p.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k) := by
        rw [lintegral_finsetSum Finset.univ fun p _ ↦ hmeas p]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [tailL_def, lintegral_const_mul _
          ((measurable_tail_prob (mdp.r s p.1 p.2) ((1 - mdp.γ) * z)
            ((1 - mdp.γ) * W k)).pow_const β)]
    _ ≤ ∑ p : A × S, mdp.transitionEWeight s p.1 p.2 *
          (Finset.univ.sup fun q : A × S ↦
            tailL β (mdp.r s q.1 q.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul_right (Finset.le_sup (f := fun q : A × S ↦
            tailL β (mdp.r s q.1 q.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k))
            (Finset.mem_univ p)) _
    _ = Finset.univ.sup fun q : A × S ↦
          tailL β (mdp.r s q.1 q.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k) := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type, mdp.sum_transitionEWeight s, one_mul]

/-- Corollary of `tailL_dbo_ppaIter_le` evaluated at the center and half-width of
`xiLin (M k) (hM k) (W k) (hW k) z` when `2 ≤ M k`. -/
lemma tailL_dbo_ppaIter_xiLin_le {β : ℝ} (hβ1 : 1 ≤ β) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) {k : ℕ} (hm2 : 2 ≤ M k) (hW_le : W (k - 1) ≤ W k)
    (s : S) :
    let ξ := xiLin (M k) (hM k) (W k) (hW k) z
    tailL β (mdp.dbo (mdp.ppaIter M hM W hW z (k - 1)) s) ξ.center ξ.halfWidth ≤
      Finset.univ.sup fun p : A × S ↦
        tailL β (mdp.r s p.1 p.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k) := by
  dsimp only
  rw [xiLin_center, xiLin_halfWidth_of_two_le (hM k) hm2]
  exact mdp.tailL_dbo_ppaIter_le hβ1 M hM W hW z hW_le s

end TailPropagation

end DistributionalMDP

/-! ### 4. Tail Functional Bounds (`\label{lemma:tail_bound}`) -/

section TailBounds

private lemma meas_abs_sub_gt_le_poly {α : ℝ} (hα : 0 < α) (μ : ProbabilityMeasure ℝ) (z : ℝ)
    {r : ℝ} (hr : 0 < r) :
    (μ : Measure ℝ) {t : ℝ | r < |t - z|} ≤
      ENNReal.ofReal (r ^ (-α)) * ∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ) := by
  have h1 : ENNReal.ofReal (r ^ α) * (μ : Measure ℝ) {t : ℝ | r < |t - z|} ≤
      ∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ) := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' (measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
      fun t ht ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have hlt : r < |t - z| := Set.mem_ofPred.mp ht
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (t - z)) hα.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hlt.le hα.le)
  have hmul := mul_le_mul_right h1 (ENNReal.ofReal (r ^ (-α)))
  have hinv : ENNReal.ofReal (r ^ (-α)) * ENNReal.ofReal (r ^ α) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  rwa [← mul_assoc, hinv, one_mul] at hmul

private lemma meas_abs_sub_gt_le_exp {lam : ℝ} (hlam : 0 < lam) (μ : ProbabilityMeasure ℝ)
    (z r : ℝ) :
    (μ : Measure ℝ) {t : ℝ | r < |t - z|} ≤
      ENNReal.ofReal (Real.exp (-(lam * r))) *
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ) := by
  have h1 : ENNReal.ofReal (Real.exp (lam * r)) * (μ : Measure ℝ) {t : ℝ | r < |t - z|} ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ) := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' (measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
      fun t ht ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have hlt : r < |t - z| := Set.mem_ofPred.mp ht
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hlam.le))
  have hmul := mul_le_mul_right h1 (ENNReal.ofReal (Real.exp (-(lam * r))))
  have hinv : ENNReal.ofReal (Real.exp (-(lam * r))) * ENNReal.ofReal (Real.exp (lam * r)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  rwa [← mul_assoc, hinv, one_mul] at hmul

private lemma lintegral_rpow_mul_add_rpow_Ioi {β α w : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hw : 0 < w) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ (β - 1) * (w + x) ^ (-α))) =
      ENNReal.ofReal (ProbabilityTheory.beta β (α - β) / w ^ (α - β)) := by
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  let g : ℝ → ℝ := fun x ↦ x ^ (β - 1) * (w + x) ^ (-α)
  have hint_unit : IntegrableOn
      (fun u : ℝ ↦ u ^ (β - 1) * (1 + u) ^ (-(β + (α - β)))) (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_one_add_rpow_iff hβ).mpr hαβ
  have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
      g (w * u) = w ^ (β - 1 - α) * (u ^ (β - 1) * (1 + u) ^ (-(β + (α - β)))) := by
    intro u hu
    have hu_pos : 0 < u := hu
    dsimp only [g]
    rw [Real.mul_rpow hw.le hu_pos.le, show w + w * u = w * (1 + u) by ring,
      Real.mul_rpow hw.le (by linarith), show -(β + (α - β)) = -α by ring,
      show β - 1 - α = (β - 1) + (-α) by ring, Real.rpow_add hw]
    ring
  have hint_scaled : IntegrableOn (fun u : ℝ ↦ g (w * u)) (Set.Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hint_unit.const_mul (w ^ (β - 1 - α)))
      (fun u hu ↦ (hcongr u hu).symm) measurableSet_Ioi
  have hint_g : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    simpa [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff g 0 hw).mp hint_scaled
  have hval_scaled : ∫ u in Set.Ioi (0 : ℝ), g (w * u) =
      w ^ (β - 1 - α) * ProbabilityTheory.beta β (α - β) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      TauCeti.integral_rpow_mul_one_add_rpow hβ hαβ]
  have hcomp := integral_comp_mul_left_Ioi g 0 hw
  rw [mul_zero, smul_eq_mul] at hcomp
  have hint_val : ∫ x in Set.Ioi (0 : ℝ), g x = ProbabilityTheory.beta β (α - β) / w ^ (α - β) := by
    calc ∫ x in Set.Ioi (0 : ℝ), g x
        = w * (w⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x) := by field_simp [hw.ne']
      _ = w * (w ^ (β - 1 - α) * ProbabilityTheory.beta β (α - β)) := by rw [← hcomp, hval_scaled]
      _ = ProbabilityTheory.beta β (α - β) / w ^ (α - β) := by
          rw [← mul_assoc, ← Real.rpow_one_add' hw.le (by linarith : 1 + (β - 1 - α) ≠ 0),
            show 1 + (β - 1 - α) = -(α - β) by ring, Real.rpow_neg hw.le]
          ring
  rw [← hint_val, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_g]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (by linarith [hx.out]) _)

private lemma lintegral_rpow_mul_exp_neg_mul_Ioi {β lam w : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ (β - 1) * Real.exp (-(lam * (w + x))))) =
      ENNReal.ofReal (Real.Gamma β / (lam ^ β * Real.exp (lam * w))) := by
  let h : ℝ → ℝ := fun x ↦ x ^ (β - 1) * Real.exp (-(lam * x))
  have hint_gam : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (β - 1)) (Set.Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent hβ
  have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
      h (lam⁻¹ * u) = lam⁻¹ ^ (β - 1) * (Real.exp (-u) * u ^ (β - 1)) := by
    intro u hu
    have hu_pos : 0 < u := hu
    dsimp only [h]
    rw [Real.mul_rpow (inv_pos.mpr hlam).le hu_pos.le,
      show -(lam * (lam⁻¹ * u)) = -u by field_simp [hlam.ne']]
    ring
  have hint_scaled : IntegrableOn (fun u : ℝ ↦ h (lam⁻¹ * u)) (Set.Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hint_gam.const_mul (lam⁻¹ ^ (β - 1)))
      (fun u hu ↦ (hcongr u hu).symm) measurableSet_Ioi
  have hint_h : IntegrableOn h (Set.Ioi (0 : ℝ)) := by
    simpa [mul_zero] using
      (integrableOn_Ioi_comp_mul_left_iff h 0 (inv_pos.mpr hlam)).mp hint_scaled
  have hcomp := integral_comp_mul_left_Ioi h 0 (inv_pos.mpr hlam)
  rw [mul_zero, inv_inv, smul_eq_mul] at hcomp
  have hval_h : ∫ x in Set.Ioi (0 : ℝ), h x = Real.Gamma β / lam ^ β := by
    have hval_scaled : ∫ u in Set.Ioi (0 : ℝ), h (lam⁻¹ * u) = lam⁻¹ ^ (β - 1) * Real.Gamma β := by
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        ← Real.Gamma_eq_integral hβ]
    calc ∫ x in Set.Ioi (0 : ℝ), h x
        = lam⁻¹ * (lam * ∫ x in Set.Ioi (0 : ℝ), h x) := by field_simp [hlam.ne']
      _ = lam⁻¹ * (lam⁻¹ ^ (β - 1) * Real.Gamma β) := by rw [← hcomp, hval_scaled]
      _ = Real.Gamma β / lam ^ β := by
          rw [← mul_assoc, Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le,
            ← Real.rpow_neg_one lam, ← Real.rpow_add hlam, show -1 + -(β - 1) = -β by ring,
            Real.rpow_neg hlam.le]
          ring
  have heq_fn : (fun x : ℝ ↦ x ^ (β - 1) * Real.exp (-(lam * (w + x)))) =
      fun x ↦ Real.exp (-(lam * w)) * h x := by
    ext x; dsimp only [h]; rw [mul_add, neg_add, Real.exp_add]; ring
  have hint_fn : IntegrableOn (fun x : ℝ ↦ x ^ (β - 1) * Real.exp (-(lam * (w + x))))
      (Set.Ioi (0 : ℝ)) := by
    rw [heq_fn]; exact hint_h.const_mul _
  have hint_val :
      ∫ x in Set.Ioi (0 : ℝ), x ^ (β - 1) * Real.exp (-(lam * (w + x))) =
        Real.Gamma β / (lam ^ β * Real.exp (lam * w)) := by
    rw [heq_fn, integral_const_mul, hval_h, Real.exp_neg]; ring
  rw [← hint_val, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_fn]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le

private lemma lintegral_add_rpow_Ioi {p w : ℝ} (hp : 1 < p) (hw : 0 < w) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((w + x) ^ (-p))) =
      ENNReal.ofReal (1 / ((p - 1) * w ^ (p - 1))) := by
  have hint_add : IntegrableOn (fun x : ℝ ↦ (w + x) ^ (-p)) (Set.Ioi (0 : ℝ)) := by
    simpa [add_comm] using integrableOn_add_rpow_Ioi_of_lt (a := -p) (c := 0) (m := w)
      (by linarith) (by linarith)
  have hshift : ∫ x in Set.Ioi (0 : ℝ), (w + x) ^ (-p) = ∫ t in Set.Ioi w, t ^ (-p) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self ((Set.Ioi w).indicator (fun t : ℝ ↦ t ^ (-p))) w]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
    · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx),
        Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (by linarith))]
  have hint_val : ∫ x in Set.Ioi (0 : ℝ), (w + x) ^ (-p) = 1 / ((p - 1) * w ^ (p - 1)) := by
    rw [hshift, integral_Ioi_rpow_of_lt (by linarith) hw, show -p + 1 = -(p - 1) by ring,
      Real.rpow_neg hw.le]
    field_simp [(sub_pos.mpr hp).ne', (Real.rpow_pos_of_pos hw (p - 1)).ne']
  rw [← hint_val, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_add]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact Real.rpow_nonneg (by linarith [hx.out]) _

private lemma lintegral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * (w + x))))) =
      ENNReal.ofReal (1 / (a * Real.exp (a * w))) := by
  have heq_fn : (fun x : ℝ ↦ Real.exp (-(a * (w + x)))) =
      fun x ↦ Real.exp (-(a * w)) * Real.exp (-a * x) := by
    ext x; rw [mul_add, neg_add, Real.exp_add, neg_mul]
  have hint_fn : IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * (w + x)))) (Set.Ioi (0 : ℝ)) := by
    rw [heq_fn]
    exact (integrableOn_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 0).const_mul _
  have hint_val : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * (w + x))) =
      1 / (a * Real.exp (a * w)) := by
    rw [heq_fn, integral_const_mul, integral_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 0,
      mul_zero, Real.exp_zero, Real.exp_neg]
    field_simp [ha.ne', (Real.exp_pos (a * w)).ne']
  rw [← hint_val, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_fn]
  exact ae_of_all _ fun _ ↦ (Real.exp_pos _).le

/-- Polynomial tail bound for $\mathrm{tail}_{w_\beta}(\mu, z, w)$ (`\label{lemma:tail_bound}`(a1)):
for $0 < \beta < \alpha$ and $w > 0$,
$\mathrm{tail}_{w_\beta}(\mu, z, w) \le \frac{\mathrm{B}(\beta, \alpha - \beta)}{w^{\alpha - \beta}}
\mathbb{E}[|X - z|^\alpha]$. -/
theorem tailW_le_of_poly {β α w : ℝ} (hβ : 0 < β) (hβα : β < α) (hw : 0 < w)
    (μ : ProbabilityMeasure ℝ) (z : ℝ) :
    tailW β μ z w ≤ ENNReal.ofReal (ProbabilityTheory.beta β (α - β) / w ^ (α - β)) *
      ∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ) := by
  have hα : 0 < α := hβ.trans hβα
  rw [tailW_def]
  calc ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ (β - 1)) * (μ : Measure ℝ) {t : ℝ | w + x < |t - z|}
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ (β - 1) * (w + x) ^ (-α)) *
            ∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        have hwx : 0 < w + x := by linarith [hx.out]
        refine (mul_le_mul_right (meas_abs_sub_gt_le_poly hα μ z hwx) _).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.out.le _)]
    _ = (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ (β - 1) * (w + x) ^ (-α))) *
          ∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ) :=
        lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal (ProbabilityTheory.beta β (α - β) / w ^ (α - β)) *
          ∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ) := by
        rw [lintegral_rpow_mul_add_rpow_Ioi hβ hβα hw]

/-- Exponential tail bound for $\mathrm{tail}_{w_\beta}(\mu, z, w)$
(`\label{lemma:tail_bound}`(a2)): for $\lambda > 0$, $\beta > 0$, and $w \in \mathbb{R}$,
$\mathrm{tail}_{w_\beta}(\mu, z, w) \le
\frac{\Gamma(\beta)}{\lambda^\beta \exp(\lambda w)} \mathbb{E}[\exp(\lambda |X - z|)]$. -/
theorem tailW_le_of_exp {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (w : ℝ)
    (μ : ProbabilityMeasure ℝ) (z : ℝ) :
    tailW β μ z w ≤ ENNReal.ofReal (Real.Gamma β / (lam ^ β * Real.exp (lam * w))) *
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ) := by
  rw [tailW_def]
  calc ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ (β - 1)) * (μ : Measure ℝ) {t : ℝ | w + x < |t - z|}
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ (β - 1) * Real.exp (-(lam * (w + x)))) *
            ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        refine (mul_le_mul_right (meas_abs_sub_gt_le_exp hlam μ z (w + x)) _).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.out.le _)]
    _ = (∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ (β - 1) * Real.exp (-(lam * (w + x))))) *
          ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ) :=
        lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal (Real.Gamma β / (lam ^ β * Real.exp (lam * w))) *
          ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ) := by
        rw [lintegral_rpow_mul_exp_neg_mul_Ioi hβ hlam]

/-- Bounded-support vanishing for `tailW` (`\label{lemma:tail_bound}`(a3)): if
$|t - z| \le w$ $\mu$-a.e., then `tailW β μ z w = 0`. -/
theorem tailW_eq_zero_of_ae_abs_sub_le (β : ℝ) {μ : ProbabilityMeasure ℝ} {z w : ℝ}
    (hsupp : ∀ᵐ t ∂(μ : Measure ℝ), |t - z| ≤ w) :
    tailW β μ z w = 0 :=
  tailW_eq_zero_of_ae_mem_Icc β (hsupp.mono fun _ ht ↦
    ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩)

/-- Polynomial tail bound for $\mathrm{tail}_{\ell_\beta}(\mu, z, w)$
(`\label{lemma:tail_bound}`(b1)): for $\beta > 0$, $\alpha > 1/\beta$, and $w > 0$,
$\mathrm{tail}_{\ell_\beta}(\mu, z, w) \le
\frac{\mathbb{E}[|X - z|^\alpha]^\beta}{(\alpha\beta - 1) w^{\alpha\beta - 1}}$. -/
theorem tailL_le_of_poly {β α w : ℝ} (hβ : 0 < β) (hαβ : 1 / β < α) (hw : 0 < w)
    (μ : ProbabilityMeasure ℝ) (z : ℝ) :
    tailL β μ z w ≤ ENNReal.ofReal (1 / ((α * β - 1) * w ^ (α * β - 1))) *
      (∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ)) ^ β := by
  have h1lt : 1 < α * β := by rwa [div_lt_iff₀ hβ] at hαβ
  have hα : 0 < α := by nlinarith
  rw [tailL_def]
  calc ∫⁻ x in Set.Ioi (0 : ℝ), ((μ : Measure ℝ) {t : ℝ | w + x < |t - z|}) ^ β
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((w + x) ^ (-(α * β))) *
            (∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ)) ^ β := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        have hwx : 0 < w + x := by linarith [hx.out]
        refine (ENNReal.rpow_le_rpow (meas_abs_sub_gt_le_poly hα μ z hwx) hβ.le).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hβ.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hwx.le _) hβ.le,
          ← Real.rpow_mul hwx.le, neg_mul]
    _ = (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((w + x) ^ (-(α * β)))) *
          (∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ)) ^ β :=
        lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal (1 / ((α * β - 1) * w ^ (α * β - 1))) *
          (∫⁻ t : ℝ, ‖t - z‖ₑ ^ α ∂(μ : Measure ℝ)) ^ β := by
        rw [lintegral_add_rpow_Ioi h1lt hw]

/-- Exponential tail bound for $\mathrm{tail}_{\ell_\beta}(\mu, z, w)$
(`\label{lemma:tail_bound}`(b2)): for $\lambda > 0$, $\beta > 0$, and $w \in \mathbb{R}$,
$\mathrm{tail}_{\ell_\beta}(\mu, z, w) \le
\frac{\mathbb{E}[\exp(\lambda |X - z|)]^\beta}{\lambda\beta \exp(\lambda \beta w)}$. -/
theorem tailL_le_of_exp {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (w : ℝ)
    (μ : ProbabilityMeasure ℝ) (z : ℝ) :
    tailL β μ z w ≤ ENNReal.ofReal (1 / (lam * β * Real.exp (lam * β * w))) *
      (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ)) ^ β := by
  have hlb : 0 < lam * β := mul_pos hlam hβ
  rw [tailL_def]
  calc ∫⁻ x in Set.Ioi (0 : ℝ), ((μ : Measure ℝ) {t : ℝ | w + x < |t - z|}) ^ β
      ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(lam * β * (w + x)))) *
            (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ)) ^ β := by
        refine setLIntegral_mono' measurableSet_Ioi fun x _ ↦ ?_
        refine (ENNReal.rpow_le_rpow (meas_abs_sub_gt_le_exp hlam μ z (w + x)) hβ.le).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hβ.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hβ.le,
          ← Real.exp_mul, show -(lam * (w + x)) * β = -(lam * β * (w + x)) by ring]
    _ = (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * β * (w + x))))) *
          (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ)) ^ β :=
        lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal (1 / (lam * β * Real.exp (lam * β * w))) *
          (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - z|)) ∂(μ : Measure ℝ)) ^ β := by
        rw [lintegral_exp_neg_mul_Ioi hlb w]

/-- Bounded-support vanishing for `tailL` (`\label{lemma:tail_bound}`(b3)): if $\beta > 0$ and
$|t - z| \le w$ $\mu$-a.e., then `tailL β μ z w = 0`. -/
theorem tailL_eq_zero_of_ae_abs_sub_le {β : ℝ} (hβ : 0 < β) {μ : ProbabilityMeasure ℝ} {z w : ℝ}
    (hsupp : ∀ᵐ t ∂(μ : Measure ℝ), |t - z| ≤ w) :
    tailL β μ z w = 0 :=
  tailL_eq_zero_of_ae_mem_Icc hβ (hsupp.mono fun _ ht ↦
    ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩)

end TailBounds

/-! ### 5. Shifted Moments & Non-Asymptotic Projection Error Bounds (`\label{thm:bounds}`) -/

namespace DistributionalMDP

section ProjectionErrorBounds

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Shifted polynomial moment constant
$P(z, \alpha) = \max_{s, a, \bar{s}} \mathbb{E}[|R_{sa\bar{s}} - (1 - \gamma) z|^\alpha]$
(`\label{app:bounds}`, line 1018). -/
def shiftedPolyMoment (z α : ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun p : S × A × S ↦
    ∫⁻ t : ℝ, ‖t - (1 - mdp.γ) * z‖ₑ ^ α ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)

lemma shiftedPolyMoment_def (z α : ℝ) :
    mdp.shiftedPolyMoment z α = Finset.univ.sup fun p : S × A × S ↦
      ∫⁻ t : ℝ, ‖t - (1 - mdp.γ) * z‖ₑ ^ α ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ) := by
  unfold shiftedPolyMoment; rfl

/-- Shifted exponential moment constant
$E(z, \lambda) = \max_{s, a, \bar{s}} \mathbb{E}[\exp(\lambda |R_{sa\bar{s}} - (1 - \gamma) z|)]$
(`\label{app:bounds}`, line 1018). -/
def shiftedExpMoment (z lam : ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun p : S × A × S ↦
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - (1 - mdp.γ) * z|))
      ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)

lemma shiftedExpMoment_def (z lam : ℝ) :
    mdp.shiftedExpMoment z lam = Finset.univ.sup fun p : S × A × S ↦
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - (1 - mdp.γ) * z|))
        ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ) := by
  unfold shiftedExpMoment; rfl

private lemma add_rpow_le_two_rpow_mul {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    (a + b) ^ α ≤ 2 ^ α * (a ^ α + b ^ α) := by
  have hmax : (max a b) ^ α ≤ a ^ α + b ^ α := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha α]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb α]
  calc (a + b) ^ α
      ≤ (2 * max a b) ^ α :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hα
    _ = 2 ^ α * (max a b) ^ α := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ α * (a ^ α + b ^ α) := mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two α)

/-- `(A1.P\alpha)` holds iff `mdp.shiftedPolyMoment z α ≠ ∞` (line 1020). -/
theorem hasPolyMoment_iff_shiftedPolyMoment_ne_top {α : ℝ} (hα : 0 < α) (z : ℝ) :
    mdp.HasPolyMoment α ↔ mdp.shiftedPolyMoment z α ≠ ∞ := by
  rw [mdp.hasPolyMoment_iff_integrable hα, shiftedPolyMoment_def, ne_eq, Finset.sup_eq_top_iff]
  push Not
  let c : ℝ := (1 - mdp.γ) * z
  constructor
  · intro hint p _
    have hp := hint p.1 p.2.1 p.2.2
    have hpt : ∀ t : ℝ, ‖t - c‖ₑ ^ α ≤
        ENNReal.ofReal (2 ^ α) * (‖|t| ^ α‖ₑ + ENNReal.ofReal (|c| ^ α)) := by
      intro t
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (t - c)) hα.le,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
        ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg t) _)
          (Real.rpow_nonneg (abs_nonneg c) _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub t c) hα.le).trans
        (add_rpow_le_two_rpow_mul (abs_nonneg t) (abs_nonneg c) hα.le)
    refine (lt_of_le_of_lt (lintegral_mono hpt) ?_).ne
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right _ measurable_const,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hp.hasFiniteIntegral, ENNReal.ofReal_lt_top⟩)
  · intro hne s a s'
    have hlt := (hne (s, a, s') (Finset.mem_univ _)).lt_top
    have hpt : ∀ t : ℝ, ‖|t| ^ α‖ₑ ≤
        ENNReal.ofReal (2 ^ α) * (‖t - c‖ₑ ^ α + ENNReal.ofReal (|c| ^ α)) := by
      intro t
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (t - c)) hα.le,
        ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg c) _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |t| ≤ |t - c| + |c| := by simpa using abs_add_le (t - c) c
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hα.le).trans
        (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg c) hα.le)
    refine ⟨by fun_prop, lt_of_le_of_lt (lintegral_mono hpt) ?_⟩
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right _ measurable_const,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.ofReal_lt_top⟩)

/-- `(A1.E\lambda)` holds iff `mdp.shiftedExpMoment z lam ≠ ∞` (line 1020). -/
theorem hasExpMoment_iff_shiftedExpMoment_ne_top {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    mdp.HasExpMoment lam ↔ mdp.shiftedExpMoment z lam ≠ ∞ := by
  rw [hasExpMoment_def, shiftedExpMoment_def, ne_eq, Finset.sup_eq_top_iff]
  push Not
  let c : ℝ := (1 - mdp.γ) * z
  constructor
  · intro hexp p _
    have hp := hexp p.1 p.2.1 p.2.2
    have hpt : ∀ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - c|)) ≤
        ENNReal.ofReal (Real.exp (lam * |c|)) * ‖Real.exp (lam * |t|)‖ₑ := by
      intro t
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      nlinarith [abs_sub t c]
    refine (lt_of_le_of_lt (lintegral_mono hpt) ?_).ne
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.hasFiniteIntegral
  · intro hne s a s'
    have hlt := (hne (s, a, s') (Finset.mem_univ _)).lt_top
    have hpt : ∀ t : ℝ, ‖Real.exp (lam * |t|)‖ₑ ≤
        ENNReal.ofReal (Real.exp (lam * |c|)) * ENNReal.ofReal (Real.exp (lam * |t - c|)) := by
      intro t
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have htri : |t| ≤ |t - c| + |c| := by simpa using abs_add_le (t - c) c
      nlinarith
    refine ⟨by fun_prop, lt_of_le_of_lt (lintegral_mono hpt) ?_⟩
    rw [lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

private lemma projError_ppaIter_wOT_le_tail {β : ℝ} (hβ : 0 < β) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) {k : ℕ} (hk : 1 ≤ k) (hm2 : 2 ≤ M k)
    (hW_le : W (k - 1) ≤ W k) :
    mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k ≤
      4 * max (ENNReal.ofReal (ppaDelta M W k ^ (β / max 1 β)))
        ((Finset.univ.sup fun p : S × A × S ↦
          tailW β (mdp.r p.1 p.2.1 p.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) ^
          (1 / max 1 β)) := by
  rw [projError_def, stateSupDist_le_iff]
  intro s
  have hstep : mdp.ppaIter M hM W hW z k s =
      quantProj (mdp.dbo (mdp.ppaIter M hM W hW z (k - 1)) s)
        (xiLin (M k) (hM k) (W k) (hW k) z) := by
    rcases k with _ | j
    · omega
    · simp
  rw [hstep]
  refine (wOT_quantProj_le hβ _ _).trans ?_
  rw [xiLin_delta_eq_ppaDelta]
  refine mul_le_mul_right (max_le_max le_rfl (ENNReal.rpow_le_rpow ?_ (by positivity))) 4
  refine (mdp.tailW_dbo_ppaIter_xiLin_le β M hM W hW z hm2 hW_le s).trans ?_
  exact Finset.sup_le fun p _ ↦
    Finset.le_sup (f := fun q : S × A × S ↦
      tailW β (mdp.r q.1 q.2.1 q.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k))
      (Finset.mem_univ (s, p.1, p.2))

private lemma projError_ppaIter_lBeta_le_tail {β : ℝ} (hβ1 : 1 ≤ β) (M : ℕ → ℕ)
    (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hm2 : 2 ≤ M k) (hW_le : W (k - 1) ≤ W k) :
    mdp.projError (lBeta β) (mdp.ppaIter M hM W hW z) k ≤
      4 * max (ENNReal.ofReal (ppaDelta M W k ^ (1 / β)))
        ((Finset.univ.sup fun p : S × A × S ↦
          tailL β (mdp.r p.1 p.2.1 p.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) ^
          (1 / β)) := by
  rw [projError_def, stateSupDist_le_iff]
  intro s
  have hstep : mdp.ppaIter M hM W hW z k s =
      quantProj (mdp.dbo (mdp.ppaIter M hM W hW z (k - 1)) s)
        (xiLin (M k) (hM k) (W k) (hW k) z) := by
    rcases k with _ | j
    · omega
    · simp
  rw [hstep]
  refine (lBeta_quantProj_le hβ1 _ _).trans ?_
  rw [xiLin_delta_eq_ppaDelta]
  refine mul_le_mul_right (max_le_max le_rfl (ENNReal.rpow_le_rpow ?_ (by positivity))) 4
  refine (mdp.tailL_dbo_ppaIter_xiLin_le hβ1 M hM W hW z hm2 hW_le s).trans ?_
  exact Finset.sup_le fun p _ ↦
    Finset.le_sup (f := fun q : S × A × S ↦
      tailL β (mdp.r q.1 q.2.1 q.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k))
      (Finset.mem_univ (s, p.1, p.2))

/-- Theorem 30(a1) (`\label{thm:bounds}`): non-asymptotic $w_\beta$ projection-error bound under
polynomial moment exponent $\alpha > \beta$. -/
theorem projError_ppaIter_wOT_le_poly {β α : ℝ} (hβ : 0 < β) (hβα : β < α)
    (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ)
    (hW_mono : Monotone W) {k : ℕ} (hk : 1 ≤ k) (hm2 : 2 ≤ M k) (hWk : 0 < W k) :
    mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k ≤
      4 * max (ENNReal.ofReal (ppaDelta M W k ^ (β / max 1 β)))
        ((ENNReal.ofReal (ProbabilityTheory.beta β (α - β)) * mdp.shiftedPolyMoment z α) ^
            (1 / max 1 β) *
          ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-((α - β) / max 1 β)))) := by
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  have hw_pos : 0 < (1 - mdp.γ) * W k := mul_pos h1γ hWk
  refine (mdp.projError_ppaIter_wOT_le_tail hβ M hM W hW z hk hm2
    (hW_mono (Nat.sub_le k 1))).trans (mul_le_mul_right (max_le_max le_rfl ?_) 4)
  have htail_le : (Finset.univ.sup fun p : S × A × S ↦
      tailW β (mdp.r p.1 p.2.1 p.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) ≤
      (ENNReal.ofReal (ProbabilityTheory.beta β (α - β)) * mdp.shiftedPolyMoment z α) *
        ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α - β))) := by
    refine Finset.sup_le fun p _ ↦ (tailW_le_of_poly hβ hβα hw_pos _ _).trans ?_
    have hconst :
        ENNReal.ofReal (ProbabilityTheory.beta β (α - β) / ((1 - mdp.γ) * W k) ^ (α - β)) =
          ENNReal.ofReal (ProbabilityTheory.beta β (α - β)) *
            ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α - β))) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hw_pos.le,
        ENNReal.ofReal_mul (ProbabilityTheory.beta_pos hβ (sub_pos.mpr hβα)).le]
    rw [hconst]
    have hsup := Finset.le_sup (f := fun q : S × A × S ↦
      ∫⁻ t : ℝ, ‖t - (1 - mdp.γ) * z‖ₑ ^ α ∂(mdp.r q.1 q.2.1 q.2.2 : Measure ℝ))
      (Finset.mem_univ p)
    rw [← shiftedPolyMoment_def] at hsup
    calc ENNReal.ofReal (ProbabilityTheory.beta β (α - β)) *
            ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α - β))) *
            ∫⁻ t : ℝ, ‖t - (1 - mdp.γ) * z‖ₑ ^ α ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)
        ≤ ENNReal.ofReal (ProbabilityTheory.beta β (α - β)) *
            ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α - β))) * mdp.shiftedPolyMoment z α := by
          gcongr
      _ = ENNReal.ofReal (ProbabilityTheory.beta β (α - β)) * mdp.shiftedPolyMoment z α *
            ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α - β))) := by ring
  refine (ENNReal.rpow_le_rpow htail_le (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hw_pos.le _) (by positivity),
    ← Real.rpow_mul hw_pos.le, show -(α - β) * (1 / max 1 β) = -((α - β) / max 1 β) by ring]

/-- Theorem 30(a2) (`\label{thm:bounds}`): non-asymptotic $w_\beta$ projection-error bound under
exponential moment rate $\lambda > 0$. -/
theorem projError_ppaIter_wOT_le_exp {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ)
    (hW_mono : Monotone W) {k : ℕ} (hk : 1 ≤ k) (hm2 : 2 ≤ M k) :
    mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k ≤
      4 * max (ENNReal.ofReal (ppaDelta M W k ^ (β / max 1 β)))
        ((ENNReal.ofReal (Real.Gamma β * lam ^ (-β)) * mdp.shiftedExpMoment z lam) ^
            (1 / max 1 β) *
          ENNReal.ofReal (Real.exp (-(lam * (1 - mdp.γ) / max 1 β * W k)))) := by
  refine (mdp.projError_ppaIter_wOT_le_tail hβ M hM W hW z hk hm2
    (hW_mono (Nat.sub_le k 1))).trans (mul_le_mul_right (max_le_max le_rfl ?_) 4)
  have htail_le : (Finset.univ.sup fun p : S × A × S ↦
      tailW β (mdp.r p.1 p.2.1 p.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) ≤
      (ENNReal.ofReal (Real.Gamma β * lam ^ (-β)) * mdp.shiftedExpMoment z lam) *
        ENNReal.ofReal (Real.exp (-(lam * ((1 - mdp.γ) * W k)))) := by
    refine Finset.sup_le fun p _ ↦ (tailW_le_of_exp hlam hβ ((1 - mdp.γ) * W k) _ _).trans ?_
    have hconst : ENNReal.ofReal (Real.Gamma β / (lam ^ β * Real.exp (lam * ((1 - mdp.γ) * W k)))) =
        ENNReal.ofReal (Real.Gamma β * lam ^ (-β)) *
          ENNReal.ofReal (Real.exp (-(lam * ((1 - mdp.γ) * W k)))) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.Gamma_pos_of_pos hβ).le
        (Real.rpow_nonneg hlam.le _)), Real.rpow_neg hlam.le, Real.exp_neg]
      congr 1; ring
    rw [hconst]
    have hsup := Finset.le_sup (f := fun q : S × A × S ↦
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - (1 - mdp.γ) * z|))
        ∂(mdp.r q.1 q.2.1 q.2.2 : Measure ℝ))
      (Finset.mem_univ p)
    rw [← shiftedExpMoment_def] at hsup
    calc ENNReal.ofReal (Real.Gamma β * lam ^ (-β)) *
            ENNReal.ofReal (Real.exp (-(lam * ((1 - mdp.γ) * W k)))) *
            ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - (1 - mdp.γ) * z|))
              ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)
        ≤ ENNReal.ofReal (Real.Gamma β * lam ^ (-β)) *
            ENNReal.ofReal (Real.exp (-(lam * ((1 - mdp.γ) * W k)))) *
            mdp.shiftedExpMoment z lam := by gcongr
      _ = ENNReal.ofReal (Real.Gamma β * lam ^ (-β)) * mdp.shiftedExpMoment z lam *
            ENNReal.ofReal (Real.exp (-(lam * ((1 - mdp.γ) * W k)))) := by ring
  refine (ENNReal.rpow_le_rpow htail_le (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
  congr 3; ring

/-- Theorem 30(a3) (`\label{thm:bounds}`): non-asymptotic $w_\beta$ projection-error bound when
$R_{sa\bar{s}} / (1 - \gamma) \in [z - W(k), z + W(k)]$ almost surely. -/
theorem projError_ppaIter_wOT_le_bounded {β : ℝ} (hβ : 0 < β) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W) {k : ℕ} (hk : 1 ≤ k)
    (hm2 : 2 ≤ M k)
    (hsupp : ∀ s a s', ∀ᵐ r ∂(mdp.r s a s' : Measure ℝ),
      r / (1 - mdp.γ) ∈ Set.Icc (z - W k) (z + W k)) :
    mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k ≤
      4 * ENNReal.ofReal (ppaDelta M W k ^ (β / max 1 β)) := by
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  have hzero : (Finset.univ.sup fun p : S × A × S ↦
      tailW β (mdp.r p.1 p.2.1 p.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) = 0 := by
    refine le_antisymm (Finset.sup_le fun p _ ↦ le_of_eq ?_) (zero_le ..)
    refine tailW_eq_zero_of_ae_abs_sub_le β ((hsupp p.1 p.2.1 p.2.2).mono fun r hr ↦ ?_)
    have h1 : (1 - mdp.γ) * (z - W k) ≤ r := by
      have := (le_div_iff₀' h1γ).mp hr.1; linarith
    have h2 : r ≤ (1 - mdp.γ) * (z + W k) := by
      have := (div_le_iff₀' h1γ).mp hr.2; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (mdp.projError_ppaIter_wOT_le_tail hβ M hM W hW z hk hm2
    (hW_mono (Nat.sub_le k 1))).trans_eq ?_
  have hm_pos : 0 < 1 / max (1 : ℝ) β := by positivity
  rw [hzero, ENNReal.zero_rpow_of_pos hm_pos, max_eq_left (zero_le ..)]

/-- Theorem 30(b1) (`\label{thm:bounds}`): non-asymptotic $\ell_\beta$ ($\beta \ge 1$)
projection-error bound under polynomial moment exponent $\alpha > 1/\beta$. -/
theorem projError_ppaIter_lBeta_le_poly {β α : ℝ} (hβ1 : 1 ≤ β) (hαβ : 1 / α < β)
    (hα : 0 < α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ)
    (hW_mono : Monotone W) {k : ℕ} (hk : 1 ≤ k) (hm2 : 2 ≤ M k) (hWk : 0 < W k) :
    mdp.projError (lBeta β) (mdp.ppaIter M hM W hW z) k ≤
      4 * max (ENNReal.ofReal (ppaDelta M W k ^ (1 / β)))
        (ENNReal.ofReal ((α * β - 1) ^ (-(1 / β))) * mdp.shiftedPolyMoment z α *
          ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α - 1 / β)))) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  have hβα : 1 / β < α := by
    rw [div_lt_iff₀ hβ0]; rw [div_lt_iff₀ hα] at hαβ; linarith
  have h1lt : 1 < α * β := by rwa [div_lt_iff₀ hβ0] at hβα
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  have hw_pos : 0 < (1 - mdp.γ) * W k := mul_pos h1γ hWk
  refine (mdp.projError_ppaIter_lBeta_le_tail hβ1 M hM W hW z hk hm2
    (hW_mono (Nat.sub_le k 1))).trans (mul_le_mul_right (max_le_max le_rfl ?_) 4)
  have htail_le : (Finset.univ.sup fun p : S × A × S ↦
      tailL β (mdp.r p.1 p.2.1 p.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) ≤
      (ENNReal.ofReal ((α * β - 1)⁻¹) * mdp.shiftedPolyMoment z α ^ β) *
        ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α * β - 1))) := by
    refine Finset.sup_le fun p _ ↦ (tailL_le_of_poly hβ0 hβα hw_pos _ _).trans ?_
    have hconst : ENNReal.ofReal (1 / ((α * β - 1) * ((1 - mdp.γ) * W k) ^ (α * β - 1))) =
        ENNReal.ofReal ((α * β - 1)⁻¹) * ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α * β - 1))) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr h1lt).le), Real.rpow_neg hw_pos.le]
      congr 1; field_simp
    rw [hconst]
    have hsup := Finset.le_sup (f := fun q : S × A × S ↦
      ∫⁻ t : ℝ, ‖t - (1 - mdp.γ) * z‖ₑ ^ α ∂(mdp.r q.1 q.2.1 q.2.2 : Measure ℝ))
      (Finset.mem_univ p)
    rw [← shiftedPolyMoment_def] at hsup
    have hpow := ENNReal.rpow_le_rpow hsup hβ0.le
    calc ENNReal.ofReal ((α * β - 1)⁻¹) *
            ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α * β - 1))) *
            (∫⁻ t : ℝ, ‖t - (1 - mdp.γ) * z‖ₑ ^ α ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)) ^ β
        ≤ ENNReal.ofReal ((α * β - 1)⁻¹) *
            ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α * β - 1))) *
            mdp.shiftedPolyMoment z α ^ β := by gcongr
      _ = (ENNReal.ofReal ((α * β - 1)⁻¹) * mdp.shiftedPolyMoment z α ^ β) *
            ENNReal.ofReal (((1 - mdp.γ) * W k) ^ (-(α * β - 1))) := by ring
  refine (ENNReal.rpow_le_rpow htail_le (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hβ0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (sub_pos.mpr h1lt).le) (by positivity),
    ← Real.rpow_neg_one (α * β - 1), ← Real.rpow_mul (sub_pos.mpr h1lt).le, neg_one_mul,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hw_pos.le _) (by positivity),
    ← Real.rpow_mul hw_pos.le]
  have hexp : -(α * β - 1) * (1 / β) = -(α - 1 / β) := by field_simp [hβ0.ne']
  rw [hexp]

/-- Theorem 30(b2) (`\label{thm:bounds}`): non-asymptotic $\ell_\beta$ ($\beta \ge 1$)
projection-error bound under exponential moment rate $\lambda > 0$. -/
theorem projError_ppaIter_lBeta_le_exp {β lam : ℝ} (hβ1 : 1 ≤ β) (hlam : 0 < lam)
    (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ)
    (hW_mono : Monotone W) {k : ℕ} (hk : 1 ≤ k) (hm2 : 2 ≤ M k) :
    mdp.projError (lBeta β) (mdp.ppaIter M hM W hW z) k ≤
      4 * max (ENNReal.ofReal (ppaDelta M W k ^ (1 / β)))
        (ENNReal.ofReal ((lam * β) ^ (-(1 / β))) * mdp.shiftedExpMoment z lam *
          ENNReal.ofReal (Real.exp (-(lam * (1 - mdp.γ) * W k)))) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  have hlb : 0 < lam * β := mul_pos hlam hβ0
  refine (mdp.projError_ppaIter_lBeta_le_tail hβ1 M hM W hW z hk hm2
    (hW_mono (Nat.sub_le k 1))).trans (mul_le_mul_right (max_le_max le_rfl ?_) 4)
  have htail_le : (Finset.univ.sup fun p : S × A × S ↦
      tailL β (mdp.r p.1 p.2.1 p.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) ≤
      (ENNReal.ofReal ((lam * β)⁻¹) * mdp.shiftedExpMoment z lam ^ β) *
        ENNReal.ofReal (Real.exp (-(lam * β * ((1 - mdp.γ) * W k)))) := by
    refine Finset.sup_le fun p _ ↦ (tailL_le_of_exp hlam hβ0 ((1 - mdp.γ) * W k) _ _).trans ?_
    have hconst : ENNReal.ofReal (1 / (lam * β * Real.exp (lam * β * ((1 - mdp.γ) * W k)))) =
        ENNReal.ofReal ((lam * β)⁻¹) *
          ENNReal.ofReal (Real.exp (-(lam * β * ((1 - mdp.γ) * W k)))) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlb.le), Real.exp_neg]
      congr 1; field_simp
    rw [hconst]
    have hsup := Finset.le_sup (f := fun q : S × A × S ↦
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - (1 - mdp.γ) * z|))
        ∂(mdp.r q.1 q.2.1 q.2.2 : Measure ℝ))
      (Finset.mem_univ p)
    rw [← shiftedExpMoment_def] at hsup
    have hpow := ENNReal.rpow_le_rpow hsup hβ0.le
    calc ENNReal.ofReal ((lam * β)⁻¹) *
            ENNReal.ofReal (Real.exp (-(lam * β * ((1 - mdp.γ) * W k)))) *
            (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (lam * |t - (1 - mdp.γ) * z|))
              ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)) ^ β
        ≤ ENNReal.ofReal ((lam * β)⁻¹) *
            ENNReal.ofReal (Real.exp (-(lam * β * ((1 - mdp.γ) * W k)))) *
            mdp.shiftedExpMoment z lam ^ β := by gcongr
      _ = (ENNReal.ofReal ((lam * β)⁻¹) * mdp.shiftedExpMoment z lam ^ β) *
            ENNReal.ofReal (Real.exp (-(lam * β * ((1 - mdp.γ) * W k)))) := by ring
  refine (ENNReal.rpow_le_rpow htail_le (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hβ0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hlb.le) (by positivity),
    ← Real.rpow_neg_one (lam * β), ← Real.rpow_mul hlb.le, neg_one_mul,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
  have hexp : -(lam * β * ((1 - mdp.γ) * W k)) * (1 / β) = -(lam * (1 - mdp.γ) * W k) := by
    field_simp [hβ0.ne']
  rw [hexp]

/-- Theorem 30(b3) (`\label{thm:bounds}`): non-asymptotic $\ell_\beta$ ($\beta \ge 1$)
projection-error bound when $R_{sa\bar{s}} / (1 - \gamma) \in [z - W(k), z + W(k)]$
almost surely. -/
theorem projError_ppaIter_lBeta_le_bounded {β : ℝ} (hβ1 : 1 ≤ β) (M : ℕ → ℕ)
    (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    {k : ℕ} (hk : 1 ≤ k) (hm2 : 2 ≤ M k)
    (hsupp : ∀ s a s', ∀ᵐ r ∂(mdp.r s a s' : Measure ℝ),
      r / (1 - mdp.γ) ∈ Set.Icc (z - W k) (z + W k)) :
    mdp.projError (lBeta β) (mdp.ppaIter M hM W hW z) k ≤
      4 * ENNReal.ofReal (ppaDelta M W k ^ (1 / β)) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  have hzero : (Finset.univ.sup fun p : S × A × S ↦
      tailL β (mdp.r p.1 p.2.1 p.2.2) ((1 - mdp.γ) * z) ((1 - mdp.γ) * W k)) = 0 := by
    refine le_antisymm (Finset.sup_le fun p _ ↦ le_of_eq ?_) (zero_le ..)
    refine tailL_eq_zero_of_ae_abs_sub_le hβ0 ((hsupp p.1 p.2.1 p.2.2).mono fun r hr ↦ ?_)
    have h1 : (1 - mdp.γ) * (z - W k) ≤ r := by
      have := (le_div_iff₀' h1γ).mp hr.1; linarith
    have h2 : r ≤ (1 - mdp.γ) * (z + W k) := by
      have := (div_le_iff₀' h1γ).mp hr.2; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (mdp.projError_ppaIter_lBeta_le_tail hβ1 M hM W hW z hk hm2
    (hW_mono (Nat.sub_le k 1))).trans_eq ?_
  rw [hzero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hβ0), max_eq_left (zero_le ..)]

end ProjectionErrorBounds

end DistributionalMDP

end Papers.arxiv_2407_14175
