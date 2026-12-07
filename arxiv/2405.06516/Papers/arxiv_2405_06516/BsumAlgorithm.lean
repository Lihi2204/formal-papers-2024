module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Tong Zhang,
   Gaojie Chen, Ju Liu, P. C. Ching, "An Efficient Sum-Rate Maximization Algorithm for Fluid
   Antenna-Assisted ISAC System", arXiv:2405.06516 (v3), https://arxiv.org/abs/2405.06516.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2405_06516.SystemModel
public import Papers.arxiv_2405_06516.WmmsePda
public import Papers.arxiv_2405_06516.ApvMinorization

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (PDA), Exact-Distance Descent, and 4-Block BSUM–EPG Cycle

Formalization of the exact geometric probing distance (`probingDistSq`), extrapolated PDA
iteration properties (Algorithm 1, `CL2024_FA.tex:269-282`), exact geometric distance PDA descent
(Eq. (8), `CL2024_FA.tex:211-216`) without non-orthogonality guards on the updated beamformer,
the LoS WMMSE coordinate-derivative bridge, and the 4-block BSUM outer cycle alternating
`(u, rho, w, t)` with EPG (`CL2024_FA.tex:186-193`, `286-295`).

## Main declarations

- `Papers.arxiv_2405_06516.probingDistSq`, `Papers.arxiv_2405_06516.probingDistSq_nonneg`,
  `Papers.arxiv_2405_06516.probingDistSq_eq_projProbingRankOne`,
  `Papers.arxiv_2405_06516.probingDistSq_le_of_mem`, and
  `Papers.arxiv_2405_06516.probingDistSq_achieved_of_zero`: exact squared Euclidean distance
  $\mathrm{dist}^2(\boldsymbol{\xi}, \mathcal{C}_t)$ for all $\boldsymbol{\xi}$ including
  $S(\boldsymbol{\xi}) = 0$.
- `Papers.arxiv_2405_06516.pdaExactPenalizedObj`: exact-distance penalized PDA objective (Eq. (8))
  using `probingDistSq` so that the probing penalty is exact even at $S(\mathbf{w}) = 0$.
- `Papers.arxiv_2405_06516.pdaExactPenalizedObj_le_pdaSurrogateUpperBound` and
  `Papers.arxiv_2405_06516.pda_bsum_block_descent_exactDist`: global distance majorization and
  monotone 3-block BSUM descent for `pdaExactPenalizedObj` without requiring
  $S(\mathbf{w}^{\mathrm{next}}) > 0$.
- `Papers.arxiv_2405_06516.pdaStep_isGlobalMin`,
  `Papers.arxiv_2405_06516.pdaStep_eq_pdaClosedFormUpdate_one`,
  `Papers.arxiv_2405_06516.pdaStep_majorized_descent`, and
  `Papers.arxiv_2405_06516.pdaStep_one_bsum_descent`: global surrogate optimality, unextrapolated
  step equivalence at $i = 1$ (or $\mathbf{w}^{i} = \mathbf{w}^{i-1}$), general extrapolated
  majorized descent, and initial 3-block descent for Algorithm 1 (`pdaStep`).
- `Papers.arxiv_2405_06516.wmmseObj_losChannel_eq` and
  `Papers.arxiv_2405_06516.hasDerivAt_wmmseObj_losChannel_coord`: exact equivalence between
  `wmmseObj` on LoS channels and `wmmseQuadPart` up to a $\mathbf{t}$-independent constant, and
  coordinate partial derivatives of `wmmseObj` matching `epgGradWmmse`.
- `Papers.arxiv_2405_06516.bsum_four_block_descent_cycle`: combined 4-block `(u, rho, w, t)`
  BSUM outer cycle with EPG feasibility preservation and monotone objective descent.
-/

public section

namespace Papers.arxiv_2405_06516

open scoped ComplexConjugate Matrix

/-! ### Exact squared probing distance $\mathrm{dist}^2(\boldsymbol{\xi}, \mathcal{C}_t)$ -/

/-- Exact squared Euclidean distance
$\mathrm{dist}^2(\boldsymbol{\xi}, \mathcal{C}_t) =
\inf_{\mathbf{w} \in \mathcal{C}_t} \sum_{k=1}^K \|\boldsymbol{\xi}_k - \mathbf{w}_k\|_2^2$
for $\mathbf{a} \ne \mathbf{0}$ and $P_t > 0$, valid for all $\boldsymbol{\xi}$ including the
orthogonal case $S(\boldsymbol{\xi}) = 0$. -/
@[expose] noncomputable def probingDistSq {M K : ℕ} (a : EuclideanSpace ℂ (Fin M))
    (P_t : ℝ) (xi : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  if P_t ≤ probingEnergy a xi then 0
  else (Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) ^ 2 / ‖a‖ ^ 2

/-- Non-negativity of `probingDistSq`. -/
theorem probingDistSq_nonneg {M K : ℕ} (a : EuclideanSpace ℂ (Fin M))
    (P_t : ℝ) (xi : Fin K → EuclideanSpace ℂ (Fin M)) :
    0 ≤ probingDistSq a P_t xi := by
  dsimp [probingDistSq]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- On the non-orthogonal regime $S(\boldsymbol{\xi}) > 0$, `probingDistSq` agrees identically
with the squared distance to `projProbingRankOne`. -/
theorem probingDistSq_eq_projProbingRankOne {M K : ℕ} {a : EuclideanSpace ℂ (Fin M)}
    (ha : a ≠ 0) {P_t : ℝ} (hPt : 0 < P_t) {xi : Fin K → EuclideanSpace ℂ (Fin M)}
    (hS_pos : 0 < probingEnergy a xi) :
    probingDistSq a P_t xi =
      ∑ k : Fin K, ‖xi k - projProbingRankOne a P_t xi k‖ ^ 2 := by
  by_cases hfe : P_t ≤ probingEnergy a xi
  · dsimp [probingDistSq]
    rw [projProbingRankOne_of_le _ hfe]
    split_ifs
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
  · push Not at hfe
    have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
    dsimp [probingDistSq]
    split_ifs with hle
    · exfalso; linarith
    have hterm : ∀ k : Fin K,
        ‖xi k - projProbingRankOne a P_t xi k‖ ^ 2 =
          (Real.sqrt (P_t / probingEnergy a xi) - 1) ^ 2 / ‖a‖ ^ 2 *
            ‖inner ℂ a (xi k)‖ ^ 2 := by
      intro k
      rw [projProbingRankOne_active_eq ha hPt hS_pos hfe k, sub_add_cancel_left, norm_neg,
        norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      field_simp [ne_of_gt ha_sq_pos]
    simp_rw [hterm, ← Finset.mul_sum]
    change (Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) ^ 2 / ‖a‖ ^ 2 =
      (Real.sqrt (P_t / probingEnergy a xi) - 1) ^ 2 / ‖a‖ ^ 2 * probingEnergy a xi
    rw [Real.sqrt_div (le_of_lt hPt)]
    have hS_sq : Real.sqrt (probingEnergy a xi) ^ 2 = probingEnergy a xi :=
      Real.sq_sqrt (le_of_lt hS_pos)
    have hS_ne : Real.sqrt (probingEnergy a xi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS_pos)
    calc (Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) ^ 2 / ‖a‖ ^ 2
        = ((Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) /
            Real.sqrt (probingEnergy a xi)) ^ 2 / ‖a‖ ^ 2 *
            Real.sqrt (probingEnergy a xi) ^ 2 := by
            field_simp [hS_ne, ne_of_gt ha_sq_pos]
      _ = (Real.sqrt P_t / Real.sqrt (probingEnergy a xi) - 1) ^ 2 / ‖a‖ ^ 2 *
            probingEnergy a xi := by
            rw [hS_sq, div_sub_one hS_ne]

/-- Universal lower bound: for every $\boldsymbol{\xi}$ (including $S(\boldsymbol{\xi}) = 0$) and
every $\mathbf{w}$ satisfying $P_t \le S(\mathbf{w})$, `probingDistSq` bounds the squared distance
$\sum_{k=1}^K \|\boldsymbol{\xi}_k - \mathbf{w}_k\|_2^2$ from below. -/
theorem probingDistSq_le_of_mem {M K : ℕ} {a : EuclideanSpace ℂ (Fin M)} (ha : a ≠ 0)
    {P_t : ℝ} (hPt : 0 < P_t) (xi : Fin K → EuclideanSpace ℂ (Fin M))
    {w : Fin K → EuclideanSpace ℂ (Fin M)} (hw : P_t ≤ probingEnergy a w) :
    probingDistSq a P_t xi ≤ ∑ k : Fin K, ‖xi k - w k‖ ^ 2 := by
  by_cases hfe : P_t ≤ probingEnergy a xi
  · dsimp [probingDistSq]
    split_ifs
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · push Not at hfe
    have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
    have hS_nonneg : 0 ≤ probingEnergy a xi := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcoord_lb : ∀ k : Fin K,
        (‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖) ^ 2 / ‖a‖ ^ 2 ≤ ‖xi k - w k‖ ^ 2 := by
      intro k
      have hcs : ‖inner ℂ a (xi k - w k)‖ ≤ ‖a‖ * ‖xi k - w k‖ := norm_inner_le_norm _ _
      have hcs_sq : ‖inner ℂ a (xi k - w k)‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖xi k - w k‖ ^ 2 := by
        nlinarith [norm_nonneg (inner ℂ a (xi k - w k)), norm_nonneg a, norm_nonneg (xi k - w k)]
      have hrev1 : ‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖ ≤ ‖inner ℂ a (xi k - w k)‖ := by
        rw [inner_sub_right, norm_sub_rev]
        exact norm_sub_norm_le _ _
      have hrev2 : ‖inner ℂ a (xi k)‖ - ‖inner ℂ a (w k)‖ ≤ ‖inner ℂ a (xi k - w k)‖ := by
        rw [inner_sub_right]
        exact norm_sub_norm_le _ _
      have hrev_sq : (‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖) ^ 2 ≤
          ‖inner ℂ a (xi k - w k)‖ ^ 2 := by
        nlinarith [norm_nonneg (inner ℂ a (xi k - w k))]
      rw [div_le_iff₀ ha_sq_pos]
      linarith
    have hsum_lb :
        (∑ k : Fin K, (‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖) ^ 2) / ‖a‖ ^ 2 ≤
          ∑ k : Fin K, ‖xi k - w k‖ ^ 2 := by
      rw [div_le_iff₀ ha_sq_pos, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := hcoord_lb k
      rw [div_le_iff₀ ha_sq_pos] at hk
      linarith
    have hcs_cross :
        ∑ k : Fin K, ‖inner ℂ a (w k)‖ * ‖inner ℂ a (xi k)‖ ≤
          Real.sqrt (probingEnergy a w) * Real.sqrt (probingEnergy a xi) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun k ↦ ‖inner ℂ a (w k)‖) (fun k ↦ ‖inner ℂ a (xi k)‖)
    have hquad_w : (Real.sqrt P_t - Real.sqrt (probingEnergy a xi)) ^ 2 ≤
        (Real.sqrt (probingEnergy a w) - Real.sqrt (probingEnergy a xi)) ^ 2 := by
      have h1 : Real.sqrt (probingEnergy a xi) ≤ Real.sqrt P_t :=
        Real.sqrt_le_sqrt (le_of_lt hfe)
      have h2 : Real.sqrt P_t ≤ Real.sqrt (probingEnergy a w) := Real.sqrt_le_sqrt hw
      nlinarith
    have hsum_expand : ∑ k : Fin K, (‖inner ℂ a (w k)‖ - ‖inner ℂ a (xi k)‖) ^ 2 =
        probingEnergy a w - 2 * (∑ k : Fin K, ‖inner ℂ a (w k)‖ * ‖inner ℂ a (xi k)‖) +
          probingEnergy a xi := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rfl
    have hquad_expand : (Real.sqrt (probingEnergy a w) - Real.sqrt (probingEnergy a xi)) ^ 2 =
        probingEnergy a w - 2 * (Real.sqrt (probingEnergy a w) * Real.sqrt (probingEnergy a xi)) +
          probingEnergy a xi := by
      have hw_nonneg : 0 ≤ probingEnergy a w := le_trans (le_of_lt hPt) hw
      rw [sub_sq, Real.sq_sqrt hw_nonneg, Real.sq_sqrt hS_nonneg]
      ring
    dsimp [probingDistSq]
    split_ifs with hle
    · exfalso; linarith
    refine le_trans (div_le_div_of_nonneg_right ?_ (le_of_lt ha_sq_pos)) hsum_lb
    rw [hsum_expand]
    linarith

/-- Achievability of `probingDistSq` in the orthogonal case $S(\boldsymbol{\xi}) = 0$: adding
$\frac{\sqrt{P_t}}{\|\mathbf{a}\|_2^2}\mathbf{a}$ to user $0$ gives a feasible point in
$\mathcal{C}_t$ attaining exact squared distance `probingDistSq a P_t xi = P_t / ‖a‖^2`. -/
theorem probingDistSq_achieved_of_zero {M K : ℕ} (hK : 0 < K)
    {a : EuclideanSpace ℂ (Fin M)} (ha : a ≠ 0) {P_t : ℝ} (hPt : 0 < P_t)
    {xi : Fin K → EuclideanSpace ℂ (Fin M)} (hS_zero : probingEnergy a xi = 0) :
    let k0 : Fin K := ⟨0, hK⟩
    let w : Fin K → EuclideanSpace ℂ (Fin M) :=
      fun k ↦ xi k + if k = k0 then ((Real.sqrt P_t / ‖a‖ ^ 2 : ℝ) : ℂ) • a else 0
    P_t ≤ probingEnergy a w ∧
      ∑ k : Fin K, ‖xi k - w k‖ ^ 2 = probingDistSq a P_t xi := by
  intro k0 w
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
  have hinner_zero : ∀ k : Fin K, inner ℂ a (xi k) = 0 := by
    have hsum : ∑ k : Fin K, ‖inner ℂ a (xi k)‖ ^ 2 = 0 := hS_zero
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum
    intro k
    have hk := hsum k (Finset.mem_univ k)
    rw [sq_eq_zero_iff, norm_eq_zero] at hk
    exact hk
  have hinner_w : ∀ k : Fin K,
      inner ℂ a (w k) = if k = k0 then ((Real.sqrt P_t : ℝ) : ℂ) else 0 := by
    intro k
    dsimp [w]
    rw [inner_add_right, hinner_zero k, zero_add]
    split_ifs with hk
    · rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hr : (Real.sqrt P_t / ‖a‖ ^ 2) * ‖a‖ ^ 2 = Real.sqrt P_t :=
        div_mul_cancel₀ _ (ne_of_gt ha_sq_pos)
      calc (((Real.sqrt P_t / ‖a‖ ^ 2 : ℝ) : ℂ) * ((‖a‖ : ℂ) ^ 2))
          = (((Real.sqrt P_t / ‖a‖ ^ 2) * ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ((Real.sqrt P_t : ℝ) : ℂ) := by rw [hr]
    · simp
  have hfeas : probingEnergy a w = P_t := by
    rw [probingEnergy_def]
    have hterm : ∀ k : Fin K,
        ‖inner ℂ a (w k)‖ ^ 2 = if k = k0 then P_t else 0 := by
      intro k
      rw [hinner_w k]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (le_of_lt hPt)]
      · simp
    simp_rw [hterm]
    simp
  have hdist : ∑ k : Fin K, ‖xi k - w k‖ ^ 2 = probingDistSq a P_t xi := by
    have hterm : ∀ k : Fin K,
        ‖xi k - w k‖ ^ 2 = if k = k0 then P_t / ‖a‖ ^ 2 else 0 := by
      intro k
      dsimp [w]
      rw [sub_add_cancel_left, norm_neg]
      split_ifs
      · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          div_pow, Real.sq_sqrt (le_of_lt hPt)]
        field_simp [ne_of_gt ha_sq_pos]
      · simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp [probingDistSq]
    rw [hS_zero]
    split_ifs with hle
    · exfalso; linarith
    · rw [Real.sqrt_zero, sub_zero, Real.sq_sqrt (le_of_lt hPt)]
  exact ⟨hfeas.ge, hdist⟩

/-! ### Exact-distance PDA penalized objective and unconditional 3-block descent -/

/-- Exact-distance penalized PDA objective (`CL2024_FA.tex:214`, `op:pri_proj`):
$\mathcal{F}(\mathbf{w}, \mathbf{t}, \mathbf{u}, \boldsymbol{\rho}) +
\bar{\rho}\,\mathrm{dist}^2(\mathbf{w}, \mathcal{C}_{\mathsf{BS}}) +
\bar{\rho}\,\mathrm{dist}^2(\mathbf{w}, \mathcal{C}_t)$,
using `probingDistSq` so that $\mathrm{dist}^2(\mathbf{w}, \mathcal{C}_t)$ is exact for all
$\mathbf{w}$ including the orthogonal case $S(\mathbf{w}) = 0$. -/
@[expose] noncomputable def pdaExactPenalizedObj {M K : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta P_max P_t rhoBar : ℝ) (t : Fin M → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ) : ℝ :=
  wmmseObj h sigmaSq w u rho +
    rhoBar *
      ((∑ k : Fin K, ‖w k - projBsPower P_max w k‖ ^ 2) +
        probingDistSq (steeringVec lam theta t) P_t w)

/-- On the non-orthogonal regime $S(\mathbf{w}) > 0$, `pdaExactPenalizedObj` coincides identically
with `pdaPenalizedObj`. -/
theorem pdaExactPenalizedObj_eq_pdaPenalizedObj {M K : ℕ} (hM : 1 ≤ M)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta P_max : ℝ) {P_t : ℝ} (hPt : 0 < P_t) (rhoBar : ℝ) (t : Fin M → ℝ)
    {w : Fin K → EuclideanSpace ℂ (Fin M)}
    (hSw_pos : 0 < probingEnergy (steeringVec lam theta t) w)
    (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t w u rho =
      pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t w u rho := by
  dsimp [pdaExactPenalizedObj]
  rw [pdaPenalizedObj_def]
  rw [probingDistSq_eq_projProbingRankOne (steeringVec_ne_zero hM lam theta t) hPt hSw_pos]

/-- Universal distance majorization (`CL2024_FA.tex:223-226`, `eq:dis_maj_w`):
for any anchor $\tilde{\mathbf{w}}$ with $S(\tilde{\mathbf{w}}) > 0$, `pdaSurrogateUpperBound`
globally upper-bounds `pdaExactPenalizedObj` at every $\mathbf{w}$ without requiring
$S(\mathbf{w}) > 0$. -/
theorem pdaExactPenalizedObj_le_pdaSurrogateUpperBound {M K : ℕ} (hM : 1 ≤ M)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta : ℝ) {P_max P_t rhoBar : ℝ} (hPmax : 0 ≤ P_max) (hPt : 0 < P_t)
    (hrhoBar : 0 ≤ rhoBar) (t : Fin M → ℝ)
    {wTilde : Fin K → EuclideanSpace ℂ (Fin M)}
    (hSwT_pos : 0 < probingEnergy (steeringVec lam theta t) wTilde)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ) :
    pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t w u rho ≤
      pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t wTilde w u rho := by
  dsimp [pdaExactPenalizedObj]
  rw [pdaSurrogateUpperBound_def]
  have ha_ne : steeringVec lam theta t ≠ 0 := steeringVec_ne_zero hM lam theta t
  have hbs_mem : projBsPower P_max wTilde ∈ bsPowerSet P_max := projBsPower_mem hPmax wTilde
  have h1 : ∑ k : Fin K, ‖w k - projBsPower P_max w k‖ ^ 2 ≤
      ∑ k : Fin K, ‖w k - projBsPower P_max wTilde k‖ ^ 2 :=
    projBsPower_isBestApprox hPmax w hbs_mem
  have ht_mem : P_t ≤ probingEnergy (steeringVec lam theta t)
      (projProbingRankOne (steeringVec lam theta t) P_t wTilde) := by
    by_cases hfe : P_t ≤ probingEnergy (steeringVec lam theta t) wTilde
    · rw [projProbingRankOne_of_le _ hfe]
      exact hfe
    · push Not at hfe
      exact (projProbingRankOne_kkt ha_ne hPt hSwT_pos hfe).2.1.symm.le
  have h2 : probingDistSq (steeringVec lam theta t) P_t w ≤
      ∑ k : Fin K, ‖w k - projProbingRankOne (steeringVec lam theta t) P_t wTilde k‖ ^ 2 :=
    probingDistSq_le_of_mem ha_ne hPt w ht_mem
  have hsum_le :
      (∑ k : Fin K, ‖w k - projBsPower P_max w k‖ ^ 2) +
        probingDistSq (steeringVec lam theta t) P_t w ≤
      (∑ k : Fin K, ‖w k - projBsPower P_max wTilde k‖ ^ 2) +
        ∑ k : Fin K, ‖w k - projProbingRankOne (steeringVec lam theta t) P_t wTilde k‖ ^ 2 :=
    add_le_add h1 h2
  nlinarith

/-- Monotone 3-block BSUM descent across $(\mathbf{u}, \boldsymbol{\rho}, \mathbf{w})$ for the
exact-distance penalized PDA objective `pdaExactPenalizedObj`, without requiring any
non-orthogonality precondition on $\mathbf{w}^{\mathrm{next}}$ (`CL2024_FA.tex:186-191`,
`214-268`). -/
theorem pda_bsum_block_descent_exactDist {M K : ℕ} (hM : 1 ≤ M)
    (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (lam theta : ℝ) {P_max P_t rhoBar : ℝ} (hPmax : 0 ≤ P_max) (hPt : 0 < P_t)
    (hrhoBar : 0 < rhoBar) (t : Fin M → ℝ)
    (wPrev : Fin K → EuclideanSpace ℂ (Fin M)) (uPrev : Fin K → ℂ)
    {rhoPrev : Fin K → ℝ} (hrhoPrev : ∀ k, 0 < rhoPrev k)
    (hSwPrev_pos : 0 < probingEnergy (steeringVec lam theta t) wPrev) :
    let uNext := wmmseOptU h sigmaSq wPrev
    let rhoNext := wmmseOptRho h sigmaSq wPrev
    let wNext := pdaClosedFormUpdate (wmmseMatrixA h uNext rhoNext) (wmmseVecB h uNext rhoNext)
      (projBsPower P_max wPrev) (projProbingRankOne (steeringVec lam theta t) P_t wPrev) rhoBar
    pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wNext uNext rhoNext ≤
      pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uPrev rhoPrev := by
  intro uNext rhoNext wNext
  have hrhoNext_pos : ∀ k, 0 < rhoNext k := fun k ↦
    (wmmseOptRho_eq_one_add_sinr h hsigma wPrev k).2.1
  have hu_step :
      pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoPrev ≤
        pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uPrev rhoPrev := by
    dsimp [pdaExactPenalizedObj]
    linarith [wmmseObj_le_of_wmmseOptU h hsigma wPrev uPrev (fun k ↦ le_of_lt (hrhoPrev k))]
  have hrho_step :
      pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoNext ≤
        pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoPrev := by
    dsimp [pdaExactPenalizedObj]
    linarith [wmmseObj_le_of_wmmseOptRho h hsigma wPrev hrhoPrev]
  have hw_step :
      pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wNext uNext rhoNext ≤
        pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoNext := by
    calc pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wNext uNext rhoNext
        ≤ pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t
            wPrev wNext uNext rhoNext :=
          pdaExactPenalizedObj_le_pdaSurrogateUpperBound hM h sigmaSq lam theta hPmax hPt
            (le_of_lt hrhoBar) t hSwPrev_pos wNext uNext rhoNext
      _ = pdaSurrogateObj (wmmseMatrixA h uNext rhoNext) (wmmseVecB h uNext rhoNext)
            (projBsPower P_max wPrev)
            (projProbingRankOne (steeringVec lam theta t) P_t wPrev) rhoBar wNext +
          ∑ k : Fin K, (rhoNext k * (1 + Complex.normSq (uNext k) * sigmaSq k) -
            Real.log (rhoNext k)) :=
          pdaSurrogateUpperBound_eq_pdaSurrogateObj h sigmaSq lam theta P_max P_t rhoBar t
            wPrev wNext uNext rhoNext
      _ ≤ pdaSurrogateObj (wmmseMatrixA h uNext rhoNext) (wmmseVecB h uNext rhoNext)
            (projBsPower P_max wPrev)
            (projProbingRankOne (steeringVec lam theta t) P_t wPrev) rhoBar wPrev +
          ∑ k : Fin K, (rhoNext k * (1 + Complex.normSq (uNext k) * sigmaSq k) -
            Real.log (rhoNext k)) := by
          linarith [pdaClosedFormUpdate_isGlobalMin
            (wmmseMatrixA_isHermitian h uNext rhoNext)
            (wmmseMatrixA_posSemidef h uNext (fun k ↦ le_of_lt (hrhoNext_pos k)))
            (wmmseVecB h uNext rhoNext) (projBsPower P_max wPrev)
            (projProbingRankOne (steeringVec lam theta t) P_t wPrev) hrhoBar wPrev]
      _ = pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t
            wPrev wPrev uNext rhoNext :=
          (pdaSurrogateUpperBound_eq_pdaSurrogateObj h sigmaSq lam theta P_max P_t rhoBar t
            wPrev wPrev uNext rhoNext).symm
      _ = pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoNext :=
          pdaSurrogateUpperBound_self_eq h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoNext
      _ = pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uNext rhoNext :=
          (pdaExactPenalizedObj_eq_pdaPenalizedObj hM h sigmaSq lam theta P_max hPt rhoBar t
            hSwPrev_pos uNext rhoNext).symm
  linarith

/-! ### Algorithm 1 (`pdaStep`) global optimality, initialization, and majorized descent -/

/-- Global surrogate optimality of every extrapolated Algorithm 1 iterate (`CL2024_FA.tex:275-277`):
`pdaStep` globally minimizes `pdaSurrogateObj` anchored at the Nesterov-extrapolated point
$\mathbf{z}^i = \mathbf{w}^i + \frac{i-1}{i+2}(\mathbf{w}^i - \mathbf{w}^{i-1})$. -/
theorem pdaStep_isGlobalMin {M K : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA_herm : A.IsHermitian) (hA_psd : ∀ x : Fin M → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re)
    (b : Fin K → EuclideanSpace ℂ (Fin M)) (lam theta P_max P_t : ℝ)
    {rhoBar : ℝ} (hrho : 0 < rhoBar) (t : Fin M → ℝ) (i : ℕ)
    (wPrev wCurr w : Fin K → EuclideanSpace ℂ (Fin M)) :
    let beta := (((i : ℝ) - 1) / ((i : ℝ) + 2) : ℝ)
    let z : Fin K → EuclideanSpace ℂ (Fin M) :=
      fun k ↦ wCurr k + ((beta : ℝ) : ℂ) • (wCurr k - wPrev k)
    pdaSurrogateObj A b (projBsPower P_max z)
        (projProbingRankOne (steeringVec lam theta t) P_t z) rhoBar
        (pdaStep A b lam theta P_max P_t rhoBar t i wPrev wCurr) ≤
      pdaSurrogateObj A b (projBsPower P_max z)
        (projProbingRankOne (steeringVec lam theta t) P_t z) rhoBar w := by
  exact pdaClosedFormUpdate_isGlobalMin hA_herm hA_psd b _ _ hrho w

/-- At the initial Algorithm 1 loop index $i = 1$ (`CL2024_FA.tex:273-277`), the extrapolation
coefficient $\frac{i-1}{i+2}$ vanishes, so `pdaStep` reduces to the unextrapolated closed-form
PDA update at `wCurr`. -/
theorem pdaStep_eq_pdaClosedFormUpdate_one {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → EuclideanSpace ℂ (Fin M)) (lam theta P_max P_t rhoBar : ℝ)
    (t : Fin M → ℝ) (wPrev wCurr : Fin K → EuclideanSpace ℂ (Fin M)) :
    pdaStep A b lam theta P_max P_t rhoBar t 1 wPrev wCurr =
      pdaClosedFormUpdate A b (projBsPower P_max wCurr)
        (projProbingRankOne (steeringVec lam theta t) P_t wCurr) rhoBar := by
  have hz : (fun k ↦ wCurr k +
      ((((((1 : ℕ) : ℝ) - 1) / (((1 : ℕ) : ℝ) + 2) : ℝ) : ℝ) : ℂ) • (wCurr k - wPrev k)) =
      wCurr := by
    ext k m
    norm_num
  rw [pdaStep_def]
  dsimp only
  rw [hz]

/-- Whenever $\mathbf{w}^i = \mathbf{w}^{i-1}$ (as at Algorithm 1 initialization
$\mathbf{w}^0 = \mathbf{w}^1$, `CL2024_FA.tex:273`), `pdaStep` reduces to the unextrapolated
closed-form PDA update at `wCurr`. -/
theorem pdaStep_eq_pdaClosedFormUpdate_of_eq {M K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (b : Fin K → EuclideanSpace ℂ (Fin M)) (lam theta P_max P_t rhoBar : ℝ)
    (t : Fin M → ℝ) (i : ℕ) (wCurr : Fin K → EuclideanSpace ℂ (Fin M)) :
    pdaStep A b lam theta P_max P_t rhoBar t i wCurr wCurr =
      pdaClosedFormUpdate A b (projBsPower P_max wCurr)
        (projProbingRankOne (steeringVec lam theta t) P_t wCurr) rhoBar := by
  have hz : (fun k ↦ wCurr k +
      ((((i : ℝ) - 1) / ((i : ℝ) + 2) : ℝ) : ℂ) • (wCurr k - wCurr k)) = wCurr := by
    ext k m
    simp
  rw [pdaStep_def]
  dsimp only
  rw [hz]

/-- Majorization-minimization descent from the extrapolated point $\mathbf{z}^i$ for any
iteration $i \in \mathbb{N}$ of Algorithm 1 (`CL2024_FA.tex:275-277`): whenever
$S(\mathbf{z}^i) > 0$, `pdaExactPenalizedObj` at $\mathbf{w}^{i+1} = \mathrm{pdaStep}(\dots)$
is bounded above by `pdaExactPenalizedObj` at $\mathbf{z}^i$. -/
theorem pdaStep_majorized_descent {M K : ℕ} (hM : 1 ≤ M)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (sigmaSq : Fin K → ℝ)
    (lam theta : ℝ) {P_max P_t rhoBar : ℝ} (hPmax : 0 ≤ P_max) (hPt : 0 < P_t)
    (hrhoBar : 0 < rhoBar) (t : Fin M → ℝ) (i : ℕ)
    (wPrev wCurr : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) {rho : Fin K → ℝ} (hrho : ∀ k, 0 < rho k)
    (hSz_pos : 0 < probingEnergy (steeringVec lam theta t)
      (fun k ↦ wCurr k + ((((i : ℝ) - 1) / ((i : ℝ) + 2) : ℝ) : ℂ) • (wCurr k - wPrev k))) :
    let beta := (((i : ℝ) - 1) / ((i : ℝ) + 2) : ℝ)
    let z : Fin K → EuclideanSpace ℂ (Fin M) :=
      fun k ↦ wCurr k + ((beta : ℝ) : ℂ) • (wCurr k - wPrev k)
    let wNext := pdaStep (wmmseMatrixA h u rho) (wmmseVecB h u rho)
      lam theta P_max P_t rhoBar t i wPrev wCurr
    pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wNext u rho ≤
      pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t z u rho := by
  intro beta z wNext
  calc pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wNext u rho
      ≤ pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t z wNext u rho :=
        pdaExactPenalizedObj_le_pdaSurrogateUpperBound hM h sigmaSq lam theta hPmax hPt
          (le_of_lt hrhoBar) t hSz_pos wNext u rho
    _ = pdaSurrogateObj (wmmseMatrixA h u rho) (wmmseVecB h u rho)
          (projBsPower P_max z)
          (projProbingRankOne (steeringVec lam theta t) P_t z) rhoBar wNext +
        ∑ k : Fin K, (rho k * (1 + Complex.normSq (u k) * sigmaSq k) - Real.log (rho k)) :=
        pdaSurrogateUpperBound_eq_pdaSurrogateObj h sigmaSq lam theta P_max P_t rhoBar t
          z wNext u rho
    _ ≤ pdaSurrogateObj (wmmseMatrixA h u rho) (wmmseVecB h u rho)
          (projBsPower P_max z)
          (projProbingRankOne (steeringVec lam theta t) P_t z) rhoBar z +
        ∑ k : Fin K, (rho k * (1 + Complex.normSq (u k) * sigmaSq k) - Real.log (rho k)) := by
        linarith [pdaStep_isGlobalMin (wmmseMatrixA_isHermitian h u rho)
          (wmmseMatrixA_posSemidef h u fun k ↦ le_of_lt (hrho k)) (wmmseVecB h u rho)
          lam theta P_max P_t hrhoBar t i wPrev wCurr z]
    _ = pdaSurrogateUpperBound h sigmaSq lam theta P_max P_t rhoBar t z z u rho :=
        (pdaSurrogateUpperBound_eq_pdaSurrogateObj h sigmaSq lam theta P_max P_t rhoBar t
          z z u rho).symm
    _ = pdaPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t z u rho :=
        pdaSurrogateUpperBound_self_eq h sigmaSq lam theta P_max P_t rhoBar t z u rho
    _ = pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t z u rho :=
        (pdaExactPenalizedObj_eq_pdaPenalizedObj hM h sigmaSq lam theta P_max hPt rhoBar t
          hSz_pos u rho).symm

/-- Monotone 3-block BSUM descent for the initial step of Algorithm 1 ($i = 1$ with
$\mathbf{w}^0 = \mathbf{w}^1$, `CL2024_FA.tex:273-277`). -/
theorem pdaStep_one_bsum_descent {M K : ℕ} (hM : 1 ≤ M)
    (h : Fin K → EuclideanSpace ℂ (Fin M))
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (lam theta : ℝ) {P_max P_t rhoBar : ℝ} (hPmax : 0 ≤ P_max) (hPt : 0 < P_t)
    (hrhoBar : 0 < rhoBar) (t : Fin M → ℝ)
    (wPrev : Fin K → EuclideanSpace ℂ (Fin M)) (uPrev : Fin K → ℂ)
    {rhoPrev : Fin K → ℝ} (hrhoPrev : ∀ k, 0 < rhoPrev k)
    (hSwPrev_pos : 0 < probingEnergy (steeringVec lam theta t) wPrev) :
    let uNext := wmmseOptU h sigmaSq wPrev
    let rhoNext := wmmseOptRho h sigmaSq wPrev
    let wNext := pdaStep (wmmseMatrixA h uNext rhoNext) (wmmseVecB h uNext rhoNext)
      lam theta P_max P_t rhoBar t 1 wPrev wPrev
    pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wNext uNext rhoNext ≤
      pdaExactPenalizedObj h sigmaSq lam theta P_max P_t rhoBar t wPrev uPrev rhoPrev := by
  intro uNext rhoNext wNext
  rw [show wNext = pdaClosedFormUpdate (wmmseMatrixA h uNext rhoNext) (wmmseVecB h uNext rhoNext)
      (projBsPower P_max wPrev) (projProbingRankOne (steeringVec lam theta t) P_t wPrev) rhoBar
    from pdaStep_eq_pdaClosedFormUpdate_one _ _ _ _ _ _ _ _ _ _]
  exact pda_bsum_block_descent_exactDist hM h hsigma lam theta hPmax hPt hrhoBar t
    wPrev uPrev hrhoPrev hSwPrev_pos

/-! ### LoS WMMSE bridge and 4-block `(u, rho, w, t)` BSUM outer cycle -/

/-- Exact bridge between `wmmseObj` on LoS channels
$\mathbf{h}_k(\mathbf{t}) = \delta_k \mathbf{a}(\mathbf{t}, \theta_k)$ and `wmmseQuadPart`:
the difference is the $\mathbf{t}$-independent sum
$\sum_{k=1}^K \left(\rho_k(1 + |u_k|^2\sigma_k^2) - \log \rho_k\right)$. -/
theorem wmmseObj_losChannel_eq {M K : ℕ} (lam : ℝ) (thetaU : Fin K → ℝ)
    (delta : Fin K → ℂ) (sigmaSq : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ)
    (t : Fin M → ℝ) :
    wmmseObj (fun k ↦ losChannel lam (thetaU k) (delta k) t) sigmaSq w u rho =
      wmmseQuadPart lam thetaU delta w u rho t +
        ∑ k : Fin K, (rho k * (1 + Complex.normSq (u k) * sigmaSq k) - Real.log (rho k)) := by
  set h : Fin K → EuclideanSpace ℂ (Fin M) := fun k ↦ losChannel lam (thetaU k) (delta k) t
  rw [wmmseObj_eq_quadForm]
  have hquad_mat :
      ∑ k : Fin K, (star (w k : Fin M → ℂ) ⬝ᵥ (wmmseMatrixA h u rho *ᵥ (w k : Fin M → ℂ))).re =
        ∑ k : Fin K, rho k * Complex.normSq (u k) * Complex.normSq (delta k) *
          (∑ i : Fin K, realTrigF lam (thetaU k) (w i) t) := by
    have hterm : ∀ k : Fin K,
        (star (w k : Fin M → ℂ) ⬝ᵥ (wmmseMatrixA h u rho *ᵥ (w k : Fin M → ℂ))).re =
          ∑ j : Fin K, rho j * Complex.normSq (u j) * Complex.normSq (delta j) *
            realTrigF lam (thetaU j) (w k) t := by
      intro k
      rw [wmmseMatrixA_def]
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hrank : (star (w k : Fin M → ℂ) ⬝ᵥ
          ((Matrix.of fun m n ↦ h j m * star (h j n)) *ᵥ (w k : Fin M → ℂ))).re =
            ‖inner ℂ (h j) (w k)‖ ^ 2 := by
        have hdot_eq : (star (w k : Fin M → ℂ) ⬝ᵥ
            ((Matrix.of fun m n ↦ h j m * star (h j n)) *ᵥ (w k : Fin M → ℂ))) =
            star (inner ℂ (h j) (w k)) * inner ℂ (h j) (w k) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, PiLp.inner_apply,
            RCLike.inner_apply, starRingEnd_apply, star_sum, star_mul, star_star,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
        have hmul : star (inner ℂ (h j) (w k)) * inner ℂ (h j) (w k) =
            ((‖inner ℂ (h j) (w k)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hdot_eq, hmul, Complex.ofReal_re]
      have hnorm_los : ‖inner ℂ (h j) (w k)‖ ^ 2 =
          Complex.normSq (delta j) * realTrigF lam (thetaU j) (w k) t := by
        dsimp [h]
        rw [losChannel_def]
        rw [inner_smul_left, Complex.norm_mul, mul_pow, Complex.norm_conj,
          Complex.normSq_eq_norm_sq, normSq_inner_steeringVec_eq_realTrigF]
      rw [hrank, hnorm_los]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hlin : ∀ k : Fin K,
      (inner ℂ (wmmseVecB h u rho k) (w k)).re =
        rho k * (star (u k) * star (delta k) *
          inner ℂ (steeringVec lam (thetaU k) t) (w k)).re := by
    intro k
    rw [wmmseVecB_def]
    dsimp [h]
    rw [losChannel_def, ← Complex.coe_smul (rho k), inner_smul_left, inner_smul_left,
      inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    simp only [starRingEnd_apply, mul_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hquad_mat]
  rw [wmmseQuadPart_def]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp_rw [hlin]
  ring

/-- Exact $m$-th coordinate partial derivative of `wmmseObj` along LoS channels
$\mathbf{h}_k(\mathbf{t}) = \delta_k \mathbf{a}(\mathbf{t}, \theta_k)$ equals `epgGradWmmse`
(`CL2024_FA.tex:314-320`). -/
theorem hasDerivAt_wmmseObj_losChannel_coord {M K : ℕ} (lam : ℝ) (thetaU : Fin K → ℝ)
    (delta : Fin K → ℂ) (sigmaSq : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin M)) (u : Fin K → ℂ) (rho : Fin K → ℝ)
    (t : Fin M → ℝ) (m : Fin M) :
    HasDerivAt
      (fun s : ℝ ↦ wmmseObj (fun k ↦ losChannel lam (thetaU k) (delta k) (Function.update t m s))
        sigmaSq w u rho)
      (epgGradWmmse lam thetaU delta w u rho t m) (t m) := by
  have hfun :
      (fun s : ℝ ↦ wmmseObj (fun k ↦ losChannel lam (thetaU k) (delta k) (Function.update t m s))
        sigmaSq w u rho) =
      (fun s : ℝ ↦ wmmseQuadPart lam thetaU delta w u rho (Function.update t m s) +
        ∑ k : Fin K, (rho k * (1 + Complex.normSq (u k) * sigmaSq k) - Real.log (rho k))) := by
    ext s
    exact wmmseObj_losChannel_eq lam thetaU delta sigmaSq w u rho (Function.update t m s)
  rw [hfun]
  exact (hasDerivAt_wmmseQuadPart_coord lam thetaU delta w u rho t m).add_const _

/-- Combined 4-block $(\mathbf{u}, \boldsymbol{\rho}, \mathbf{w}, \mathbf{t})$ BSUM outer cycle
(`CL2024_FA.tex:186-193`, Eqs. (7a)–(7d)) paired with the EPG APV projection (`epgStep`):
starting from feasible $(\mathbf{w}^{\ell}, \mathbf{t}^{\ell})$ and updating $\mathbf{u}^{\ell+1}$
(`wmmseOptU`), $\boldsymbol{\rho}^{\ell+1}$ (`wmmseOptRho`), any feasible $\mathbf{w}^{\ell+1} \in
\mathcal{C}_{\mathsf{BS}} \cap \mathcal{C}_{t^{\ell}}$ achieving WMMSE descent at
$\mathbf{t}^{\ell}$, and $\mathbf{t}^{\ell+1} = (\mathrm{epgStep} \dots).1$ achieving line-search
descent of `wmmseQuadPart`, the updated pair $(\mathbf{w}^{\ell+1}, \mathbf{t}^{\ell+1})$
remains jointly primal-feasible ($\mathbf{t}^{\ell+1} \in \mathcal{C}_{\mathsf{FR}} \cap
\mathcal{C}_{\mathsf{AC}}$ and $\mathbf{w}^{\ell+1} \in \mathcal{C}_{t^{\ell+1}}$) and
monotonically decreases `wmmseObj`. -/
theorem bsum_four_block_descent_cycle {M K : ℕ}
    (lam theta P_max P_t D D0 : ℝ) (thetaU : Fin K → ℝ) (delta : Fin K → ℂ)
    {sigmaSq : Fin K → ℝ} (hsigma : ∀ k, 0 < sigmaSq k)
    (wPrev : Fin K → EuclideanSpace ℂ (Fin M)) (uPrev : Fin K → ℂ)
    {rhoPrev : Fin K → ℝ} (hrhoPrev : ∀ k, 0 < rhoPrev k)
    {tCurr : Fin M → ℝ} (zCurr : Fin M → ℝ) (eta : ℝ) (i : ℕ)
    (hapvCurr : tCurr ∈ apvFeasibleSet D D0)
    (wNext : Fin K → EuclideanSpace ℂ (Fin M))
    (hwNext_bs : wNext ∈ bsPowerSet P_max)
    (hwNext_probe : wNext ∈ probingSet lam theta P_t tCurr)
    (hw_desc :
      let hCurr := fun k ↦ losChannel lam (thetaU k) (delta k) tCurr
      let uNext := wmmseOptU hCurr sigmaSq wPrev
      let rhoNext := wmmseOptRho hCurr sigmaSq wPrev
      wmmseObj hCurr sigmaSq wNext uNext rhoNext ≤ wmmseObj hCurr sigmaSq wPrev uNext rhoNext)
    (ht_desc :
      let hCurr := fun k ↦ losChannel lam (thetaU k) (delta k) tCurr
      let uNext := wmmseOptU hCurr sigmaSq wPrev
      let rhoNext := wmmseOptRho hCurr sigmaSq wPrev
      let tNext := (epgStep lam theta P_t D D0 thetaU delta wNext uNext rhoNext eta i tCurr zCurr).1
      wmmseQuadPart lam thetaU delta wNext uNext rhoNext tNext ≤
        wmmseQuadPart lam thetaU delta wNext uNext rhoNext tCurr) :
    let hCurr := fun k ↦ losChannel lam (thetaU k) (delta k) tCurr
    let uNext := wmmseOptU hCurr sigmaSq wPrev
    let rhoNext := wmmseOptRho hCurr sigmaSq wPrev
    let tNext := (epgStep lam theta P_t D D0 thetaU delta wNext uNext rhoNext eta i tCurr zCurr).1
    let hNext := fun k ↦ losChannel lam (thetaU k) (delta k) tNext
    (wNext ∈ bsPowerSet P_max ∧
      tNext ∈ apvFeasibleSet D D0 ∧
      wNext ∈ probingSet lam theta P_t tNext) ∧
      wmmseObj hNext sigmaSq wNext uNext rhoNext ≤
        wmmseObj hCurr sigmaSq wPrev uPrev rhoPrev := by
  intro hCurr uNext rhoNext tNext hNext
  have hepg := epgStep_fst_mem lam theta P_t D D0 thetaU delta
    wNext uNext rhoNext eta i zCurr hwNext_probe hapvCurr
  refine ⟨⟨hwNext_bs, hepg.1.2, hepg.2⟩, ?_⟩
  have hu_step :
      wmmseObj hCurr sigmaSq wPrev uNext rhoPrev ≤ wmmseObj hCurr sigmaSq wPrev uPrev rhoPrev :=
    wmmseObj_le_of_wmmseOptU hCurr hsigma wPrev uPrev (fun k ↦ le_of_lt (hrhoPrev k))
  have hrho_step :
      wmmseObj hCurr sigmaSq wPrev uNext rhoNext ≤ wmmseObj hCurr sigmaSq wPrev uNext rhoPrev :=
    wmmseObj_le_of_wmmseOptRho hCurr hsigma wPrev hrhoPrev
  have ht_obj_step :
      wmmseObj hNext sigmaSq wNext uNext rhoNext ≤ wmmseObj hCurr sigmaSq wNext uNext rhoNext := by
    rw [show wmmseObj hNext sigmaSq wNext uNext rhoNext =
        wmmseQuadPart lam thetaU delta wNext uNext rhoNext tNext +
          ∑ k : Fin K, (rhoNext k * (1 + Complex.normSq (uNext k) * sigmaSq k) -
            Real.log (rhoNext k)) from
      wmmseObj_losChannel_eq lam thetaU delta sigmaSq wNext uNext rhoNext tNext]
    rw [show wmmseObj hCurr sigmaSq wNext uNext rhoNext =
        wmmseQuadPart lam thetaU delta wNext uNext rhoNext tCurr +
          ∑ k : Fin K, (rhoNext k * (1 + Complex.normSq (uNext k) * sigmaSq k) -
            Real.log (rhoNext k)) from
      wmmseObj_losChannel_eq lam thetaU delta sigmaSq wNext uNext rhoNext tCurr]
    linarith
  linarith

end Papers.arxiv_2405_06516
