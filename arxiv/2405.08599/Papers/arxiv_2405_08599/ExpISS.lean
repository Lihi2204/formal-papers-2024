module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2405_08599.SmallGainErrata

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.Real.ExtremaDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hop-Weighted eISS Lyapunov Function and Global Exponential ISS of Perturbed DBMC

This module constructs an explicit hop-weighted implication-form exponential input-to-state
stability (eISS) Lyapunov function $V(e) = \max_{i \in V} r^{-\ell(i)} |e_i|$ (Eq. (52)) for the
perturbed DBMC protocol Eq. (34) and error
system Eqs. (37)–(39) (`\label{eq:tran}`–`\label{eq:overall}`) with directed-edge input carrier
`G.Dart → ℝ` (Eq. (36)), proves Theorem 5 in both the
Clarke generalized gradient sense (Definition 5, Eqs. (41)–(42)
`\label{eq:radial}`) and upper-right Dini sense (Remark 5),
and proves global exponential ISS (Definition 4, Eq. (40) `\label{eq:expISS}`)
for Eq. (34) under Assumption 3 and for Eq. (43) (`\label{eq:abs-protocol}`,
Remark 6 `\label{re:ltz}`) from arbitrary source-pinned initial states.

## Main declarations

- `hopDecayBase`, `hopWeightedLyapunov`, `hopWeightedLyapunov_norm_bounds`,
  `hopWeightedLyapunov_lipschitz`: hop-decay base $r = \zeta^{-1 / (2(\mathcal{D}(G) - 1))} > 1$,
  Lyapunov function Eq. (52), linear bounds Eq. (41), and
  `1`-Lipschitzness.
- `nonnegStateErrorDomain`, `sourceZeroErrorDomain`, `errorVec_mem_nonnegStateErrorDomain`,
  `errorVec_mem_nonnegStateErrorDomain_of_isCaratheodorySol`,
  `errorSol_mem_nonnegStateErrorDomain_of_isPerturbedEdgeWeight`: forward-invariant error domains.
- `hopWeightedLyapunov_isExpISSLyapunovDini`, `hopWeightedLyapunov_isExpISSLyapunovClarke`,
  `hopWeightedLyapunov_abs_isExpISSLyapunovDini`, `hopWeightedLyapunov_abs_isExpISSLyapunovClarke`,
  `theorem5_small_gain_eISSLyapunov`: eISS Lyapunov theorems for Eqs. (34) and (43) and Theorem 5.
- `isExpISSOn_perturbedErrorVecField`, `isExpISSOn_absErrorVecField`, `expISS_bound_of_nonnegInit`,
  `expISS_bound_of_nonnegInit_of_isCaratheodorySol`, `expISS_bound_absDbmc`,
  `expISS_bound_absDbmc_of_isCaratheodorySol`, `absDbmc_exists_nonnegTime_eq_perturbed`,
  `absDbmc_exists_nonnegTime_eq_perturbed_of_isCaratheodorySol`: Carathéodory `IsExpISSOn`, full
  $t \ge 0$ uniform expISS bounds, and Remark 6 finite-entering-time companions.
- `expISS_joint_hypotheses_witness`: non-degenerate joint-hypothesis witness.

## Source correspondence

Corresponds to `manuscript.tex` lines 702–854 and 1125–1135:
- Eqs. (34)–(39) (`\label{eq:per-protocol}`–`\label{eq:overall}`), Definition 4
  (`\label{def:expISS}`, Eq. (40) `\label{eq:expISS}`), Definition 5 (`\label{def:eISS}`, Eqs.
  (41)–(42) `\label{eq:radial}`), Remark 5, Assumption 3, Remark 6 (`\label{re:ltz}`, Eq. (43)
  `\label{eq:abs-protocol}`), Eq. (44), Lemma 11 (`\label{le:trajectory}`, Eqs. (45)–(46)), Eqs.
  (47)–(51), Lemma
  12, and Theorem 5 (`\label{th:small}`, Eq. (52) `\label{eq:V}`).

## Formalization notes

Theorem 5 holds as stated for all $1 < \eta < 1/\zeta$, and
`hopWeightedLyapunov` Eq. (52) satisfies the implication-form eISS Lyapunov
conditions for all $\eta > 0$ (both for Eq. (34) on `nonnegStateErrorDomain` and on all
$t \ge 0$ for Eq. (43) on `sourceZeroErrorDomain`), bypassing Lemma 12.
-/

public section

namespace Papers.arxiv_2405_08599

open Filter Set SimpleGraph Topology

section HopWeightedLyapunov

variable {V : Type*}

/-- Hop-decay base $r = \zeta^{-1 / (2(\mathcal{D}(G) - 1))} > 1$ used to weight nodes by their
longest-shortest-path hop layer $\ell(i) \in \{0, \dots, \mathcal{D}(G) - 1\}$. -/
noncomputable def hopDecayBase (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (ζ : ℝ) : ℝ :=
  ζ ^ (-(1 / (2 * ((effectiveDiameter G w S - 1 : ℕ) : ℝ))))

lemma hopDecayBase_def (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) (ζ : ℝ) :
    hopDecayBase G w S ζ = ζ ^ (-(1 / (2 * ((effectiveDiameter G w S - 1 : ℕ) : ℝ)))) := by rfl

/-- Under `IsDBMCGraph` and `IsNonParentGainRatio`, `1 < hopDecayBase G w S ζ`. -/
theorem one_lt_hopDecayBase {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) :
    1 < hopDecayBase G w S ζ := by
  have hD : 2 ≤ effectiveDiameter G w S := two_le_effectiveDiameter hG
  have hD1 : (0 : ℝ) < ((effectiveDiameter G w S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : -(1 / (2 * ((effectiveDiameter G w S - 1 : ℕ) : ℝ))) < 0 := by
    have : 0 < 1 / (2 * ((effectiveDiameter G w S - 1 : ℕ) : ℝ)) := by positivity
    linarith
  exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hζ.pos hζ.lt_one hexp

theorem hopDecayBase_pos {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) :
    0 < hopDecayBase G w S ζ :=
  zero_lt_one.trans (one_lt_hopDecayBase hG hζ)

/-- The key geometric identity $\zeta \cdot r^{\mathcal{D}(G) - 1} = \sqrt{\zeta} < 1$ for
$r = \text{hopDecayBase}$. -/
theorem mul_hopDecayBase_pow_eq_sqrt {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) :
    ζ * (hopDecayBase G w S ζ) ^ (effectiveDiameter G w S - 1) = Real.sqrt ζ := by
  have hD : 2 ≤ effectiveDiameter G w S := two_le_effectiveDiameter hG
  have hD1_ne : ((effectiveDiameter G w S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (hopDecayBase G w S ζ) ^ (effectiveDiameter G w S - 1) = ζ ^ (-(1 / 2 : ℝ)) := by
    rw [hopDecayBase_def, ← Real.rpow_natCast, ← Real.rpow_mul hζ.pos.le]
    congr 1; field_simp [hD1_ne]
  rw [hpow, Real.sqrt_eq_rpow]
  have h1 : ζ * ζ ^ (-(1 / 2 : ℝ)) = ζ ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := by
    conv_lhs => lhs; rw [← Real.rpow_one ζ]
    rw [← Real.rpow_add hζ.pos]
  rw [h1]; congr 1; norm_num

/-- Explicit hop-weighted eISS Lyapunov function
$V(e) = \max_{i \in V} r^{-\ell(i)} |e_i|$ (Eq. (52), with
$\sigma_i(s) = r^{\ell(i)} s$). -/
noncomputable def hopWeightedLyapunov [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) (ζ : ℝ) (e : V → ℝ) : ℝ :=
  if hne : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' hne (fun i ↦
      (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i|)
  else 0

lemma hopWeightedLyapunov_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) (ζ : ℝ) (e : V → ℝ) :
    hopWeightedLyapunov G w S ζ e =
      if hne : (Finset.univ : Finset V).Nonempty then
        Finset.univ.sup' hne (fun i ↦
          (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i|)
      else 0 := by rfl

lemma hopWeightedLyapunov_eq_sup' [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) (ζ : ℝ) (e : V → ℝ) :
    hopWeightedLyapunov G w S ζ e =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty) (fun i ↦
        (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i|) := by
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hG.nonempty
  simp [hopWeightedLyapunov_def, hne]

theorem hopWeightedLyapunov_nonneg [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) (e : V → ℝ) :
    0 ≤ hopWeightedLyapunov G w S ζ e := by
  have : Nonempty V := hG.nonempty
  let i₀ : V := Classical.arbitrary V
  rw [hopWeightedLyapunov_eq_sup' hG]
  exact le_trans
    (mul_nonneg (zpow_nonneg (hopDecayBase_pos hG hζ).le _) (abs_nonneg (e i₀)))
    (Finset.le_sup'
      (fun i ↦ (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i|)
      (Finset.mem_univ i₀))

theorem le_hopWeightedLyapunov [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) (ζ : ℝ) (e : V → ℝ) (i : V) :
    (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i| ≤
      hopWeightedLyapunov G w S ζ e := by
  rw [hopWeightedLyapunov_eq_sup' hG]
  exact Finset.le_sup'
    (fun j ↦ (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S j : ℤ)) * |e j|)
    (Finset.mem_univ i)

/-- Continuity of `hopWeightedLyapunov G w S ζ` on `V → ℝ` (Definition 5). -/
theorem continuous_hopWeightedLyapunov [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) (ζ : ℝ) :
    Continuous (hopWeightedLyapunov G w S ζ) := by
  classical
  have hne0 : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hG.nonempty
  have heq : hopWeightedLyapunov G w S ζ = fun e ↦ Finset.univ.sup' hne0 (fun i ↦
      (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i|) := by
    ext e; exact hopWeightedLyapunov_eq_sup' hG ζ e
  rw [heq]
  suffices ∀ (s : Finset V) (hs : s.Nonempty),
      Continuous fun e : V → ℝ ↦ s.sup' hs (fun i ↦
        (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i|) from
    this Finset.univ hne0
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s _ ih =>
    let g : V → (V → ℝ) → ℝ := fun i e ↦
      (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i|
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · have hsup_eq : (fun e : V → ℝ ↦ (insert a (∅ : Finset V)).sup' hs (fun i ↦ g i e)) =
          fun e ↦ g a e := by
        ext e; simp
      rw [hsup_eq]
      exact (continuous_abs.comp (continuous_apply a)).const_mul _
    · have hsup_eq : (fun e : V → ℝ ↦ (insert a s).sup' hs (fun i ↦ g i e)) =
          fun e ↦ g a e ⊔ s.sup' hs' (fun i ↦ g i e) := by
        ext e; exact Finset.sup'_insert hs' (fun i ↦ g i e)
      rw [hsup_eq]
      exact ((continuous_abs.comp (continuous_apply a)).const_mul _).max (ih hs')

/-- Linear norm sandwich bounds $\underline{\omega} \|e\| \le V(e) \le 1 \cdot \|e\|$
(Eq. (41), with $b = 1$, $\underline{\omega} = r^{-(\mathcal{D}(G)-1)}$,
and $\bar{\omega} = 1$). -/
theorem hopWeightedLyapunov_norm_bounds [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    (e : V → ℝ) :
    (hopDecayBase G w S ζ) ^ (-((effectiveDiameter G w S - 1 : ℕ) : ℤ)) * ‖e‖ ≤
        hopWeightedLyapunov G w S ζ e ∧
      hopWeightedLyapunov G w S ζ e ≤ 1 * ‖e‖ := by
  have : Nonempty V := hG.nonempty
  have hr_gt : 1 < hopDecayBase G w S ζ := one_lt_hopDecayBase hG hζ
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |e j|)
    have hnorm_le_ei : ‖e‖ ≤ |e i| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg (e i))).mpr fun j ↦ by
        simpa [Real.norm_eq_abs, hi] using Finset.le_sup' (fun k ↦ |e k|) (Finset.mem_univ j)
    have hD : maxShortestPathHops G w S i ≤ effectiveDiameter G w S - 1 := by
      have hlt := maxShortestPathHops_lt_effectiveDiameter hG i; omega
    have hzpow : (hopDecayBase G w S ζ) ^ (-((effectiveDiameter G w S - 1 : ℕ) : ℤ)) ≤
        (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) :=
      zpow_le_zpow_right₀ hr_gt.le (by omega)
    calc (hopDecayBase G w S ζ) ^ (-((effectiveDiameter G w S - 1 : ℕ) : ℤ)) * ‖e‖
        ≤ (hopDecayBase G w S ζ) ^ (-((effectiveDiameter G w S - 1 : ℕ) : ℤ)) * |e i| :=
          mul_le_mul_of_nonneg_left hnorm_le_ei (zpow_nonneg (zero_lt_one.trans hr_gt).le _)
      _ ≤ (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i| :=
          mul_le_mul_of_nonneg_right hzpow (abs_nonneg _)
      _ ≤ hopWeightedLyapunov G w S ζ e := le_hopWeightedLyapunov hG ζ e i
  · rw [one_mul, hopWeightedLyapunov_eq_sup' hG, Finset.sup'_le_iff]
    intro i _
    have hzpow : (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ hr_gt.le (by omega : -(maxShortestPathHops G w S i : ℤ) ≤ 0)
    have hnorm : |e i| ≤ ‖e‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm e i
    calc (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i|
        ≤ 1 * ‖e‖ := mul_le_mul hzpow hnorm (abs_nonneg _) zero_le_one
      _ = ‖e‖ := one_mul _

private lemma hopWeightedLyapunov_add_le [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    (e₁ e₂ : V → ℝ) :
    hopWeightedLyapunov G w S ζ (e₁ + e₂) ≤
      hopWeightedLyapunov G w S ζ e₁ + hopWeightedLyapunov G w S ζ e₂ := by
  have hr_pos : 0 < hopDecayBase G w S ζ := hopDecayBase_pos hG hζ
  rw [hopWeightedLyapunov_eq_sup' hG, Finset.sup'_le_iff]
  intro i _
  have hw_nonneg : 0 ≤ (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) :=
    zpow_nonneg hr_pos.le _
  calc (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |(e₁ + e₂) i|
      ≤ (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * (|e₁ i| + |e₂ i|) := by
        rw [Pi.add_apply]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hw_nonneg
    _ ≤ hopWeightedLyapunov G w S ζ e₁ + hopWeightedLyapunov G w S ζ e₂ := by
        linarith [le_hopWeightedLyapunov hG ζ e₁ i, le_hopWeightedLyapunov hG ζ e₂ i]

private lemma hopWeightedLyapunov_smul_of_nonneg [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {c : ℝ} (hc : 0 ≤ c) (ζ : ℝ) (e : V → ℝ) :
    hopWeightedLyapunov G w S ζ (c • e) = c * hopWeightedLyapunov G w S ζ e := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp [hopWeightedLyapunov_eq_sup' hG]
  · apply le_antisymm
    · rw [hopWeightedLyapunov_eq_sup' hG, Finset.sup'_le_iff]
      intro i _; rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos]
      nlinarith [le_hopWeightedLyapunov hG ζ e i]
    · rw [← le_div_iff₀' hpos, hopWeightedLyapunov_eq_sup' hG, Finset.sup'_le_iff]
      intro i _; rw [le_div_iff₀' hpos]
      have h1 : c * ((hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i|) =
          (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |(c • e) i| := by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos]; ring
      rw [h1]; exact le_hopWeightedLyapunov hG ζ (c • e) i

/-- Global `1`-Lipschitz continuity of `hopWeightedLyapunov G w S ζ` on `V → ℝ`. -/
theorem hopWeightedLyapunov_lipschitz [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {S : Set V} (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) :
    LipschitzWith 1 (hopWeightedLyapunov G w S ζ) := by
  refine LipschitzWith.of_dist_le_mul fun e₁ e₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have hsub : ∀ a b : V → ℝ,
      hopWeightedLyapunov G w S ζ a - hopWeightedLyapunov G w S ζ b ≤ ‖a - b‖ := fun a b ↦ by
    have h1 : hopWeightedLyapunov G w S ζ a ≤
        hopWeightedLyapunov G w S ζ b + hopWeightedLyapunov G w S ζ (a - b) := by
      have ha : a = b + (a - b) := (add_sub_cancel b a).symm
      calc hopWeightedLyapunov G w S ζ a
          = hopWeightedLyapunov G w S ζ (b + (a - b)) := by rw [← ha]
        _ ≤ hopWeightedLyapunov G w S ζ b + hopWeightedLyapunov G w S ζ (a - b) :=
            hopWeightedLyapunov_add_le hG hζ b (a - b)
    linarith [(hopWeightedLyapunov_norm_bounds hG hζ (a - b)).2]
  exact ⟨hsub e₁ e₂, by rw [norm_sub_rev]; exact hsub e₂ e₁⟩

end HopWeightedLyapunov

section ActiveNodeDriftAndLyapunov

variable {V : Type*}

private lemma isCaratheodorySol_of_hasDerivWithinAt_of_supNormBounded
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopologyEither ℝ E] [NormedAddCommGroup U]
    {F : E → U → E} {η : ℝ} (hLip : ∀ x y u, ‖F x u - F y u‖ ≤ 2 * |η| * ‖x - y‖)
    (hZero : ∀ u, ‖F 0 u‖ ≤ ‖F 0 0‖ + |η| * ‖u‖)
    {u : ℝ → U} (hu : SupNormBoundedInput u) {e : ℝ → E}
    (he : ∀ t ≥ 0, HasDerivWithinAt e (F (e t) (u t)) (Set.Ici 0) t) :
    IsCaratheodorySol F u (e 0) e := by
  have he_cont : ContinuousOn e (Set.Ici 0) := fun t ht ↦ (he t ht).continuousWithinAt
  obtain ⟨M, hM⟩ := (supNormBoundedInput_iff u).mp hu
  refine isCaratheodorySol_of_hasDerivWithinAt he fun t ht ↦ ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (he_cont.mono Set.Icc_subset_Ici_self)
  have hae_eq : (fun s ↦ F (e s) (u s)) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 t)]
      deriv e := by
    have hne : ∀ᵐ s ∂MeasureTheory.volume, s ≠ t := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae hne] with s hs hst
    rw [Set.uIoc_of_le ht] at hs
    exact ((he s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).deriv.symm
  rw [intervalIntegrable_iff]
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
    ((aestronglyMeasurable_deriv e _).congr hae_eq.symm)
    (2 * |η| * C + (‖F 0 0‖ + |η| * max M 0)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
  rw [min_eq_left ht, max_eq_right ht] at hs
  have h1 := hLip (e s) 0 (u s); rw [sub_zero] at h1
  have hu_le : ‖u s‖ ≤ max M 0 := (hM s hs.1.le).trans (le_max_left M 0)
  calc ‖F (e s) (u s)‖ = ‖(F (e s) (u s) - F 0 (u s)) + F 0 (u s)‖ := by rw [sub_add_cancel]
    _ ≤ ‖F (e s) (u s) - F 0 (u s)‖ + ‖F 0 (u s)‖ := norm_add_le _ _
    _ ≤ 2 * |η| * ‖e s‖ + (‖F 0 0‖ + |η| * ‖u s‖) := add_le_add h1 (hZero (u s))
    _ ≤ 2 * |η| * C + (‖F 0 0‖ + |η| * max M 0) := by gcongr; exact hC s ⟨hs.1.le, hs.2⟩

/-- Standing invariant error domain $\{e \mid (\forall i \in S,\, e_i = 0) \wedge
\forall i \in V,\, x_i^* + e_i \ge 0\}$ corresponding to Assumption 3 and
source-node initialization $x_i(0) = 0$ on $S$. -/
def nonnegStateErrorDomain (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V) : Set (V → ℝ) :=
  {e : V → ℝ | (∀ i ∈ S, e i = 0) ∧ ∀ i : V, 0 ≤ sourceDist G w S i + e i}

@[grind =]
lemma mem_nonnegStateErrorDomain_iff (G : SimpleGraph V) (w : V → V → ℝ) (S : Set V)
    (e : V → ℝ) :
    e ∈ nonnegStateErrorDomain G w S ↔
      (∀ i ∈ S, e i = 0) ∧ ∀ i : V, 0 ≤ sourceDist G w S i + e i := by exact Iff.rfl

/-- Source-pinned error domain $\{e \mid \forall i \in S,\, e_i = 0\}$ for the absolute-value
protocol Eq. (43) without requiring initial state nonnegativity. -/
def sourceZeroErrorDomain (S : Set V) : Set (V → ℝ) :=
  {e : V → ℝ | ∀ i ∈ S, e i = 0}

@[grind =]
lemma mem_sourceZeroErrorDomain_iff (S : Set V) (e : V → ℝ) :
    e ∈ sourceZeroErrorDomain S ↔ ∀ i ∈ S, e i = 0 := by exact Iff.rfl

lemma sourceZeroErrorDomain_mem_of_isCaratheodorySol_perturbed [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {u : ℝ → G.Dart → ℝ} {e₀ : V → ℝ} {e : ℝ → V → ℝ}
    (he : IsCaratheodorySol (perturbedErrorVecField G w S η) u e₀ e)
    (he₀ : e₀ ∈ sourceZeroErrorDomain S) :
    ∀ t ≥ 0, e t ∈ sourceZeroErrorDomain S := by
  intro t ht i hi
  exact source_error_eq_zero_of_isCaratheodorySol G w S η he hi (he₀ i hi) (t := t) ht

lemma sourceZeroErrorDomain_mem_of_isCaratheodorySol_abs [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {u : ℝ → G.Dart → ℝ} {e₀ : V → ℝ} {e : ℝ → V → ℝ}
    (he : IsCaratheodorySol (absErrorVecField G w S η) u e₀ e)
    (he₀ : e₀ ∈ sourceZeroErrorDomain S) :
    ∀ t ≥ 0, e t ∈ sourceZeroErrorDomain S := by
  intro t ht i hi
  exact he.eval_const_of_zero (fun s _ ↦ absErrorVecField_of_mem G w S η (e s) (u s) hi) t ht ▸
    he₀ i hi

/-- Forward invariance of `nonnegStateErrorDomain G w S` for Carathéodory solutions `e` to
`perturbedErrorVecField` driven by `s ↦ edgeWeightDeviation G w (wPert s)` with
`IsPerturbedEdgeWeight G wMin wMax wPert`. -/
theorem errorSol_mem_nonnegStateErrorDomain_of_isPerturbedEdgeWeight [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert)
    {η : ℝ} (hη : 0 < η) {e₀ : V → ℝ} {e : ℝ → V → ℝ}
    (he : IsCaratheodorySol (perturbedErrorVecField G w S η)
      (fun s ↦ edgeWeightDeviation G w (wPert s)) e₀ e)
    (he₀ : e₀ ∈ nonnegStateErrorDomain G w S) {t : ℝ} (ht : 0 ≤ t) :
    e t ∈ nonnegStateErrorDomain G w S := by
  classical
  have : Nonempty V := hG.nonempty
  let hne0 : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hG.nonempty
  have heS := sourceZeroErrorDomain_mem_of_isCaratheodorySol_perturbed G w S η he he₀.1
  let g : (V → ℝ) → ℝ := fun z ↦ Finset.univ.sup' hne0 (fun j ↦ -(sourceDist G w S j + z j))
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    have hsub : ∀ a b : V → ℝ, g a - g b ≤ ‖a - b‖ := fun a b ↦ by
      rw [sub_le_iff_le_add]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hj1 := Finset.le_sup' (fun k ↦ -(sourceDist G w S k + b k)) (Finset.mem_univ j)
      have hj2 : -(a j - b j) ≤ ‖a - b‖ :=
        (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - b) j)
      linarith
    exact ⟨hsub z₁ z₂, by rw [norm_sub_rev]; exact hsub z₂ z₁⟩
  let negMax : ℝ → ℝ := g ∘ e
  have hnegMax0 : negMax 0 ≤ 0 := by
    dsimp only [negMax, Function.comp_apply]; rw [he.init]
    exact Finset.sup'_le _ _ fun j _ ↦ by linarith [he₀.2 j]
  have hderiv : ∀ T ≥ 0, ∀ᵐ s ∂MeasureTheory.volume,
      s ∈ Set.Ioo 0 T → 0 < negMax s → deriv negMax s ≤ 0 := fun T hT ↦ by
    filter_upwards [he.ae_hasDerivAt hT, he.ae_hasDerivAt_comp_lipschitz hg_lip hT] with
      s hs_e hs_nm hs_mem hpos
    have harg : (Finset.univ.filter fun j ↦ -(sourceDist G w S j + e s j) = negMax s).Nonempty := by
      obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' hne0 (fun k ↦ -(sourceDist G w S k + e s k))
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩
    let xVec : V → ℝ := fun k ↦ sourceDist G w S k + e s k
    have hcoord : ∀ j : V, HasDerivWithinAt (fun r ↦ -(sourceDist G w S j + e r j))
        (-perturbedDbmcVecField G (wPert s) S η xVec j) (Set.Ioi s) s := fun j ↦ by
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt).comp_hasDerivAt s
        (hs_e hs_mem)
      have hvec : perturbedErrorVecField G w S η (e s) (edgeWeightDeviation G w (wPert s)) j =
          perturbedDbmcVecField G (wPert s) S η xVec j := by
        by_cases hj : j ∈ S <;>
          simp [hj, xVec, dbmcNeighborMin_deviatedWeight_edgeWeightDeviation]
      exact hvec ▸ ((h1.const_add (sourceDist G w S j)).neg).hasDerivWithinAt
    rw [deriv_eq_of_hasDerivAt_of_hasDerivWithinAt_Ioi (hs_nm hs_mem)
      (Real.hasDerivWithinAt_sup'_Ioi hcoord harg), Finset.sup'_le_iff]
    intro j hj_mem
    have hj_eq : -xVec j = negMax s := (Finset.mem_filter.mp hj_mem).2
    have hj_neg : xVec j < 0 := by linarith
    have hjS : j ∉ S := fun hj_in ↦ by
      have : sourceDist G w S j = 0 := sourceDist_eq_zero_of_mem hG hj_in
      have : e s j = 0 := heS s hs_mem.1.le j hj_in
      dsimp [xVec] at hj_neg; linarith
    obtain ⟨k, hadj, hk_eq⟩ := exists_adj_dbmcNeighborMin_perturbed_eq hG (wPert s) xVec j
    have hkj : xVec j ≤ xVec k := by
      have hle : -xVec k ≤ negMax s :=
        Finset.le_sup' (fun m ↦ -(sourceDist G w S m + e s m)) (Finset.mem_univ k)
      dsimp [xVec] at hle; linarith
    have hmin_ge : xVec j + wMin ≤ dbmcNeighborMin G (wPert s) xVec j := by
      rw [hk_eq]; linarith [hwPert.le_weight hs_mem.1.le hadj]
    rw [perturbedDbmcVecField_of_notMem G (wPert s) S η xVec hjS]
    nlinarith [hwPert.wMin_pos]
  have hle0 : negMax t ≤ 0 := nonpos_of_ac_ae_deriv_nonpos_when_pos
    (hg_lip.continuous.comp_continuousOn he.continuousOn) hnegMax0
    (fun a b ha hab ↦ he.absolutelyContinuousOnInterval_comp_lipschitz hg_lip ha hab) hderiv t ht
  refine ⟨heS t ht, fun i ↦ ?_⟩
  have hi_le : -(sourceDist G w S i + e t i) ≤ negMax t :=
    Finset.le_sup' (fun m ↦ -(sourceDist G w S m + e t m)) (Finset.mem_univ i)
  linarith

/-- Forward invariance of `nonnegStateErrorDomain G w S` for Carathéodory solutions `x` to
`perturbedDbmcVecField` Eq. (34) with `x₀ i = 0` on `S` and `IsNonnegInit x₀`. -/
theorem errorVec_mem_nonnegStateErrorDomain_of_isCaratheodorySol [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert)
    {η : ℝ} (hη : 0 < η) {x₀ : V → ℝ} {x : ℝ → V → ℝ}
    (hx : IsCaratheodorySol (fun y p ↦ perturbedDbmcVecField G p S η y) wPert x₀ x)
    (hxS : ∀ i ∈ S, x₀ i = 0) (hx₀ : IsNonnegInit x₀) {t : ℝ} (ht : 0 ≤ t) :
    errorVec G w S (x t) ∈ nonnegStateErrorDomain G w S :=
  errorSol_mem_nonnegStateErrorDomain_of_isPerturbedEdgeWeight hG hwPert hη
    (isCaratheodorySol_errorVec_of_perturbedDbmc G w wPert S η hx)
    ⟨fun i hi ↦ by rw [errorVec_of_mem_sources hG x₀ hi, hxS i hi],
      fun i ↦ by rw [errorVec_apply, add_sub_cancel]; exact (isNonnegInit_iff x₀).mp hx₀ i⟩ ht

/-- Forward invariance of `nonnegStateErrorDomain G w S` along any classical `HasDerivWithinAt`
solution `x` to perturbed DBMC Eq. (34) with `x 0 i = 0` on `S` and `IsNonnegInit (x 0)`. -/
theorem errorVec_mem_nonnegStateErrorDomain [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert)
    {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (perturbedDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    (hxS : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsNonnegInit (x 0)) {t : ℝ} (ht : 0 ≤ t) :
    errorVec G w S (x t) ∈ nonnegStateErrorDomain G w S :=
  errorSol_mem_nonnegStateErrorDomain_of_isPerturbedEdgeWeight hG hwPert hη
    (isCaratheodorySol_of_hasDerivWithinAt_of_supNormBounded
      (norm_perturbedErrorVecField_sub_le G w S η) (norm_perturbedErrorVecField_zero_le G w S η)
      (hwPert.supNormBoundedInput_edgeWeightDeviation w)
      (fun s hs ↦ hasDerivWithinAt_errorVec_of_perturbedDbmc G w wPert S η (hx s hs)))
    ⟨fun i hi ↦ by rw [errorVec_of_mem_sources hG (x 0) hi, hxS i hi],
      fun i ↦ by rw [errorVec_apply, add_sub_cancel]; exact (isNonnegInit_iff (x 0)).mp hx₀ i⟩ ht

/-- Contraction factor $\theta = \max(r^{-1}, \sqrt{\zeta}) \in (0, 1)$ governing one-step
neighbor error dominance in `hopWeightedLyapunov`. -/
private noncomputable def hopContractionFactor (G : SimpleGraph V) (w : V → V → ℝ)
    (S : Set V) (ζ : ℝ) : ℝ :=
  max (hopDecayBase G w S ζ)⁻¹ (Real.sqrt ζ)

private lemma hopContractionFactor_lt_one {G : SimpleGraph V} {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) :
    hopContractionFactor G w S ζ < 1 :=
  max_lt (inv_lt_one_of_one_lt₀ (one_lt_hopDecayBase hG hζ))
    (by simpa using Real.sqrt_lt_sqrt hζ.pos.le hζ.lt_one)

private lemma hopWeightedLyapunov_argmax_neighbor_bounds [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {ζ : ℝ}
    (hζ : IsNonParentGainRatio G w S ζ) {e : V → ℝ} {uNorm : ℝ}
    (himp : (2 / (1 - hopContractionFactor G w S ζ)) * uNorm ≤ hopWeightedLyapunov G w S ζ e)
    {i : V}
    (hi_max : (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i| =
      hopWeightedLyapunov G w S ζ e) :
    uNorm ≤ ((1 - hopContractionFactor G w S ζ) / 2) * |e i| ∧
      (∀ j ∈ trueParents G w S i, |e j| ≤ hopContractionFactor G w S ζ * |e i|) ∧
      (∀ j : V, ζ * |e j| ≤ hopContractionFactor G w S ζ * |e i|) := by
  let r := hopDecayBase G w S ζ
  let θ := hopContractionFactor G w S ζ
  have hr_gt := one_lt_hopDecayBase hG hζ; have hr_pos := zero_lt_one.trans hr_gt
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (hopContractionFactor_lt_one hG hζ)
  have hw_i_le_one : r ^ (-(maxShortestPathHops G w S i : ℤ)) ≤ 1 := by
    simpa using zpow_le_zpow_right₀ hr_gt.le (by omega : -(maxShortestPathHops G w S i : ℤ) ≤ 0)
  have hu_le_ei : uNorm ≤ ((1 - θ) / 2) * |e i| := by
    have h1 : uNorm ≤ ((1 - θ) / 2) * hopWeightedLyapunov G w S ζ e := by
      have hmul := mul_le_mul_of_nonneg_left himp (div_pos h1θ_pos two_pos).le
      rwa [← mul_assoc, show ((1 - θ) / 2) * (2 / (1 - θ)) = 1 by field_simp [h1θ_pos.ne'],
        one_mul] at hmul
    have h2 : hopWeightedLyapunov G w S ζ e ≤ |e i| :=
      hi_max ▸ mul_le_of_le_one_left (abs_nonneg _) hw_i_le_one
    nlinarith
  have htrue_bound : ∀ j ∈ trueParents G w S i, |e j| ≤ θ * |e i| := fun j hj ↦ by
    have hj_lt := maxShortestPathHops_lt_of_mem_trueParents hG hj
    have hj_V := le_hopWeightedLyapunov hG ζ e j; rw [← hi_max] at hj_V
    have hsplit : r ^ (-(maxShortestPathHops G w S j : ℤ) - 1) =
        r ^ (-(maxShortestPathHops G w S j : ℤ)) * r⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hr_pos.ne', zpow_neg_one]
    have hstep1 : r ^ (-(maxShortestPathHops G w S j : ℤ)) * |e j| ≤
        r ^ (-(maxShortestPathHops G w S j : ℤ)) * (r⁻¹ * |e i|) :=
      hj_V.trans (by
        rw [← mul_assoc, ← hsplit]
        exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hr_gt.le (by omega)) (abs_nonneg _))
    exact ((mul_le_mul_iff_of_pos_left (zpow_pos hr_pos _)).mp hstep1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hzeta_bound : ∀ j : V, ζ * |e j| ≤ θ * |e i| := fun j ↦ by
    have hlt := maxShortestPathHops_lt_effectiveDiameter hG j
    have hj_V := le_hopWeightedLyapunov hG ζ e j; rw [← hi_max] at hj_V
    have h1 : r ^ (-((effectiveDiameter G w S - 1 : ℕ) : ℤ)) * |e j| ≤ |e i| :=
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hr_gt.le (by omega)) (abs_nonneg _)).trans
        (hj_V.trans (by simpa using mul_le_mul_of_nonneg_right hw_i_le_one (abs_nonneg _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (zpow_pos hr_pos ((effectiveDiameter G w S -
      1 : ℕ) : ℤ)).le
    rw [← mul_assoc, ← zpow_add₀ hr_pos.ne', add_neg_cancel, zpow_zero, one_mul, zpow_natCast] at h2
    calc ζ * |e j| ≤ ζ * (r ^ (effectiveDiameter G w S - 1) * |e i|) :=
          mul_le_mul_of_nonneg_left h2 hζ.pos.le
      _ = Real.sqrt ζ * |e i| := by
          rw [← mul_assoc, mul_hopDecayBase_pow_eq_sqrt hG hζ]
      _ ≤ θ * |e i| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  exact ⟨hu_le_ei, htrue_bound, hzeta_bound⟩

private lemma hopWeightedLyapunov_field_drift_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    {η : ℝ} (hη : 0 < η) (g : (V → ℝ) → (V → ℝ)) (hg0 : g 0 = sourceDist G w S)
    (F : (V → ℝ) → (G.Dart → ℝ) → (V → ℝ))
    (hF_mem : ∀ e u {i}, i ∈ S → F e u i = 0)
    (hF_notMem : ∀ e u {i}, i ∉ S → F e u i =
      -η * (sourceDist G w S i + e i - dbmcNeighborMin G (deviatedWeight G w u) (g e) i))
    {e : V → ℝ} (heS : ∀ i ∈ S, e i = 0)
    (hg_lower : ∀ j : V, sourceDist G w S j - g e j ≤ |e j|)
    (hg_upper : ∀ j : V, g e j ≤ sourceDist G w S j + |e j|)
    (hg_nonneg : ∀ j : V, 0 ≤ g e j)
    {u₀ : G.Dart → ℝ} {uNorm : ℝ} (huNorm : 0 ≤ uNorm) (hu : ∀ d : G.Dart, |u₀ d| ≤ uNorm)
    (himp : (2 / (1 - hopContractionFactor G w S ζ)) * uNorm ≤ hopWeightedLyapunov G w S ζ e)
    {i : V}
    (hi_max : (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i| =
      hopWeightedLyapunov G w S ζ e) :
    (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) *
        (if 0 < e i then F e u₀ i else if e i < 0 then -F e u₀ i else |F e u₀ i|) ≤
      -(η * (1 - hopContractionFactor G w S ζ) / 2) * hopWeightedLyapunov G w S ζ e := by
  classical
  let r := hopDecayBase G w S ζ; let θ := hopContractionFactor G w S ζ
  have hr_pos := hopDecayBase_pos hG hζ
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (hopContractionFactor_lt_one hG hζ)
  rcases (hopWeightedLyapunov_nonneg hG hζ e).eq_or_lt with hV0 | hVpos
  · have hu0 : uNorm = 0 := by nlinarith [div_pos two_pos h1θ_pos]
    have hu₀0 : u₀ = 0 := by ext d; exact abs_nonpos_iff.mp (hu0 ▸ hu d)
    have he0 : e = 0 := by
      ext k; have hk := le_hopWeightedLyapunov hG ζ e k; rw [← hV0] at hk
      exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hk (zpow_pos hr_pos _))
    subst he0; subst hu₀0
    have hF0 : F 0 0 i = 0 := by
      by_cases hi : i ∈ S
      · exact hF_mem 0 0 hi
      · rw [hF_notMem 0 0 hi, hg0, dbmcNeighborMin_deviatedWeight_zero,
          dbmcNeighborMin_sourceDist_eq hG hi]; simp
    simp [hF0, ← hV0]
  · have hei_ne : e i ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, mul_zero] at hi_max; linarith
    have hiS : i ∉ S := fun hi_in ↦ hei_ne (heS i hi_in)
    have hw_i_pos : 0 < r ^ (-(maxShortestPathHops G w S i : ℤ)) := zpow_pos hr_pos _
    obtain ⟨hu_le_ei, htrue_bound, hzeta_bound⟩ :=
      hopWeightedLyapunov_argmax_neighbor_bounds hG hζ himp hi_max
    rcases lt_or_gt_of_ne hei_ne with hneg | hpos
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hneg (not_lt.mpr h.le)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]
      obtain ⟨j, hjCur⟩ :=
        curParents_perturbed_nonempty_of_notMem hG (deviatedWeight G w u₀) (g e) hiS
      obtain ⟨_, hadj, hmin⟩ := (mem_curParents_iff G (deviatedWeight G w u₀) S (g e) i j).mp hjCur
      rw [deviatedWeight_of_adj G w u₀ hadj] at hmin
      have hu_ij : -u₀ ⟨(i, j), hadj⟩ ≤ uNorm := (neg_le_abs _).trans (hu ⟨(i, j), hadj⟩)
      have hei_abs : |e i| = -e i := abs_of_neg hneg
      have hF_bound : -F e u₀ i ≤ -(η * (1 - θ) / 2) * |e i| := by
        rw [hF_notMem e u₀ hiS]
        by_cases hjTrue : j ∈ trueParents G w S i
        · obtain ⟨_, _, hdist⟩ := (mem_trueParents_iff G w S i j).mp hjTrue
          have hj_diff := hg_lower j; have hej_le := htrue_bound j hjTrue; nlinarith
        · have hratio := hζ.le_mul hadj hjTrue
          have hw_nonneg := hG.isPosEdgeWeight.nonneg hadj
          have hrem_nonneg : 0 ≤ (1 - ζ) * (g e j + w i j) :=
            mul_nonneg (by linarith [hζ.lt_one]) (by linarith [hg_nonneg j])
          have hzeta_diff : ζ * (sourceDist G w S j - g e j) ≤ θ * |e i| :=
            (mul_le_mul_of_nonneg_left (hg_lower j) hζ.pos.le).trans (hzeta_bound j)
          nlinarith
      calc r ^ (-(maxShortestPathHops G w S i : ℤ)) * (-F e u₀ i)
          ≤ r ^ (-(maxShortestPathHops G w S i : ℤ)) * (-(η * (1 - θ) / 2) * |e i|) :=
            mul_le_mul_of_nonneg_left hF_bound hw_i_pos.le
        _ = -(η * (1 - θ) / 2) * hopWeightedLyapunov G w S ζ e := by rw [← hi_max]; ring
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
      obtain ⟨j, hjTrue, _⟩ := exists_mem_trueParents_maxShortestPathHops_eq hG hiS
      obtain ⟨_, hadj, hdist⟩ := (mem_trueParents_iff G w S i j).mp hjTrue
      have hej_le := htrue_bound j hjTrue; have hj_up := hg_upper j
      have hu_ij : u₀ ⟨(i, j), hadj⟩ ≤ uNorm := (le_abs_self _).trans (hu ⟨(i, j), hadj⟩)
      have hei_abs : |e i| = e i := abs_of_pos hpos
      have hmin := dbmcNeighborMin_le_add_weight G (deviatedWeight G w u₀) (g e) hadj
      rw [deviatedWeight_of_adj G w u₀ hadj] at hmin
      have hF_bound : F e u₀ i ≤ -(η * (1 - θ) / 2) * |e i| := by
        rw [hF_notMem e u₀ hiS]; nlinarith
      calc r ^ (-(maxShortestPathHops G w S i : ℤ)) * F e u₀ i
          ≤ r ^ (-(maxShortestPathHops G w S i : ℤ)) * (-(η * (1 - θ) / 2) * |e i|) :=
            mul_le_mul_of_nonneg_left hF_bound hw_i_pos.le
        _ = -(η * (1 - θ) / 2) * hopWeightedLyapunov G w S ζ e := by rw [← hi_max]; ring

private lemma hopWeightedLyapunov_active_drift_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    {η : ℝ} (hη : 0 < η) {e : V → ℝ} (he : e ∈ nonnegStateErrorDomain G w S)
    {u₀ : G.Dart → ℝ} {uNorm : ℝ} (huNorm : 0 ≤ uNorm) (hu : ∀ d : G.Dart, |u₀ d| ≤ uNorm)
    (himp : (2 / (1 - hopContractionFactor G w S ζ)) * uNorm ≤ hopWeightedLyapunov G w S ζ e)
    {i : V} (hi_max : (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i| =
      hopWeightedLyapunov G w S ζ e) :
    (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) *
        (if 0 < e i then perturbedErrorVecField G w S η e u₀ i
         else if e i < 0 then -perturbedErrorVecField G w S η e u₀ i
         else |perturbedErrorVecField G w S η e u₀ i|) ≤
      -(η * (1 - hopContractionFactor G w S ζ) / 2) * hopWeightedLyapunov G w S ζ e :=
  hopWeightedLyapunov_field_drift_le hG hζ hη (fun z k ↦ sourceDist G w S k + z k)
    (by ext k; simp) (perturbedErrorVecField G w S η)
    (fun e u {_} hi ↦ perturbedErrorVecField_of_mem G w S η e u hi)
    (fun e u {_} hi ↦ perturbedErrorVecField_of_notMem G w S η e u hi)
    he.1 (fun j ↦ by simpa using neg_le_abs (e j))
    (fun j ↦ by simpa using le_abs_self (e j)) he.2 huNorm hu himp hi_max

private lemma hopWeightedLyapunov_abs_active_drift_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    {η : ℝ} (hη : 0 < η) {e : V → ℝ} (he : e ∈ sourceZeroErrorDomain S)
    {u₀ : G.Dart → ℝ} {uNorm : ℝ} (huNorm : 0 ≤ uNorm) (hu : ∀ d : G.Dart, |u₀ d| ≤ uNorm)
    (himp : (2 / (1 - hopContractionFactor G w S ζ)) * uNorm ≤ hopWeightedLyapunov G w S ζ e)
    {i : V} (hi_max : (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i| =
      hopWeightedLyapunov G w S ζ e) :
    (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) *
        (if 0 < e i then absErrorVecField G w S η e u₀ i
         else if e i < 0 then -absErrorVecField G w S η e u₀ i
         else |absErrorVecField G w S η e u₀ i|) ≤
      -(η * (1 - hopContractionFactor G w S ζ) / 2) * hopWeightedLyapunov G w S ζ e :=
  hopWeightedLyapunov_field_drift_le hG hζ hη (fun z k ↦ |sourceDist G w S k + z k|)
    (by ext k; simp [abs_of_nonneg (sourceDist_nonneg hG k)]) (absErrorVecField G w S η)
    (fun e u {_} hi ↦ absErrorVecField_of_mem G w S η e u hi)
    (fun e u {_} hi ↦ absErrorVecField_of_notMem G w S η e u hi) he
    (fun j ↦ by
      have htri : |sourceDist G w S j| ≤ |sourceDist G w S j + e j| + |-e j| := by
        simpa using abs_add_le (sourceDist G w S j + e j) (-e j)
      rw [abs_of_nonneg (sourceDist_nonneg hG j), abs_neg] at htri; linarith)
    (fun j ↦ by
      calc |sourceDist G w S j + e j| ≤ |sourceDist G w S j| + |e j| := abs_add_le _ _
        _ = sourceDist G w S j + |e j| := by rw [abs_of_nonneg (sourceDist_nonneg hG j)])
    (fun j ↦ abs_nonneg _) huNorm hu himp hi_max

private lemma hasDerivWithinAt_abs_Ioi_of_Ioi {f : ℝ → ℝ} {f' θ : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ioi θ) θ) :
    HasDerivWithinAt (fun t ↦ |f t|)
      (if 0 < f θ then f' else if f θ < 0 then -f' else |f'|) (Set.Ioi θ) θ := by
  split_ifs with hpos hneg
  · have hev : ∀ᶠ t in 𝓝[>] θ, 0 < f t :=
      hf.continuousWithinAt.preimage_mem_nhdsWithin (Ioi_mem_nhds hpos)
    exact hf.congr_of_eventuallyEq (hev.mono fun _ ht ↦ abs_of_pos ht) (abs_of_pos hpos)
  · have hev : ∀ᶠ t in 𝓝[>] θ, f t < 0 :=
      hf.continuousWithinAt.preimage_mem_nhdsWithin (Iio_mem_nhds hneg)
    exact hf.neg.congr_of_eventuallyEq (hev.mono fun _ ht ↦ abs_of_neg ht) (abs_of_neg hneg)
  · have hzero : f θ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl θ)]
    have hcont : Tendsto (fun t ↦ |slope f θ t|) (𝓝[>] θ) (𝓝 |f'|) :=
      continuous_abs.continuousAt.tendsto.comp
        ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl θ)).mp hf)
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : θ < t)
    simp [slope_def_field, hzero, abs_div, abs_of_pos (sub_pos.mpr ht)]

private lemma hasDerivWithinAt_hopWeightedLyapunov_Ioi [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) (ζ : ℝ)
    {e : ℝ → V → ℝ} {v : V → ℝ} {t : ℝ} (he : HasDerivWithinAt e v (Set.Ioi t) t) :
    ∃ d : ℝ,
      (∃ i : V,
        (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e t i| =
          hopWeightedLyapunov G w S ζ (e t) ∧
        d = (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) *
          (if 0 < e t i then v i else if e t i < 0 then -v i else |v i|)) ∧
      HasDerivWithinAt (fun s ↦ hopWeightedLyapunov G w S ζ (e s)) d (Set.Ioi t) t := by
  have : Nonempty V := hG.nonempty
  let r : ℝ := hopDecayBase G w S ζ
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hG.nonempty
  let f : V → ℝ → ℝ := fun i s ↦ r ^ (-(maxShortestPathHops G w S i : ℤ)) * |e s i|
  let f' : V → ℝ := fun i ↦ r ^ (-(maxShortestPathHops G w S i : ℤ)) *
    (if 0 < e t i then v i else if e t i < 0 then -v i else |v i|)
  have hf_deriv : ∀ i : V, HasDerivWithinAt (f i) (f' i) (Set.Ioi t) t := fun i ↦ by
    have hcoord : HasDerivWithinAt (fun s ↦ e s i) (v i) (Set.Ioi t) t := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt).comp_hasDerivWithinAt t he
    exact (hasDerivWithinAt_abs_Ioi_of_Ioi hcoord).const_mul _
  have hargmax : (Finset.univ.filter fun i ↦ f i t =
    Finset.univ.sup' hne (fun j ↦ f j t)).Nonempty := by
    obtain ⟨i₀, hi₀, heq₀⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ f j t)
    exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, heq₀.symm⟩⟩
  let argmax := Finset.univ.filter fun i ↦ f i t = Finset.univ.sup' hne (fun j ↦ f j t)
  obtain ⟨i_max, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' hargmax f'
  have hi_sup : f i_max t = hopWeightedLyapunov G w S ζ (e t) := by
    rw [hopWeightedLyapunov_eq_sup' hG]; exact (Finset.mem_filter.mp hi_mem).2
  have hhd := Real.hasDerivWithinAt_sup'_Ioi hf_deriv hargmax
  have hcongr : (fun s ↦ Finset.univ.sup' hne (fun i ↦ f i s)) =
      fun s ↦ hopWeightedLyapunov G w S ζ (e s) := by
    ext s; exact (hopWeightedLyapunov_eq_sup' hG ζ (e s)).symm
  rw [hcongr] at hhd
  exact ⟨argmax.sup' hargmax f', ⟨i_max, hi_sup, hi_eq⟩, hhd⟩

private lemma fderiv_hopWeightedLyapunov_sub_le [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S) {ζ : ℝ}
    (hζ : IsNonParentGainRatio G w S ζ) {y : V → ℝ}
    (hy : DifferentiableAt ℝ (hopWeightedLyapunov G w S ζ) y) (z : V → ℝ) :
    fderiv ℝ (hopWeightedLyapunov G w S ζ) y (z - y) ≤
      hopWeightedLyapunov G w S ζ z - hopWeightedLyapunov G w S ζ y := by
  let Vlyap := hopWeightedLyapunov G w S ζ
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • (z - y)) (z - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
  have hy0 : HasFDerivAt Vlyap (fderiv ℝ Vlyap y) (y + (0 : ℝ) • (z - y)) := by
    simpa using hy.hasFDerivAt
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hy0.comp_hasDerivAt 0 hline)).mono_left
    (nhdsWithin_mono 0 (fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne'))
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hs_pos : 0 < s := hs.1
  have hconv_pt : y + s • (z - y) = (1 - s) • y + s • z := by ext k; simp; ring
  have hV_le : Vlyap (y + s • (z - y)) ≤ (1 - s) * Vlyap y + s * Vlyap z := by
    rw [hconv_pt]; dsimp only [Vlyap]
    calc hopWeightedLyapunov G w S ζ ((1 - s) • y + s • z)
        ≤ hopWeightedLyapunov G w S ζ ((1 - s) • y) + hopWeightedLyapunov G w S ζ (s • z) :=
          hopWeightedLyapunov_add_le hG hζ _ _
      _ = (1 - s) * hopWeightedLyapunov G w S ζ y + s * hopWeightedLyapunov G w S ζ z := by
          rw [hopWeightedLyapunov_smul_of_nonneg hG (sub_nonneg.mpr hs.2.le),
            hopWeightedLyapunov_smul_of_nonneg hG hs_pos.le]
  rw [slope_def_field, sub_zero, div_le_iff₀ hs_pos]
  simp only [Vlyap, Function.comp_def, zero_smul, add_zero] at hV_le ⊢; linarith

private lemma hopWeightedLyapunov_isExpISSLyapunovDini_of_drift [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    {η : ℝ} (hη : 0 < η) (F : (V → ℝ) → (G.Dart → ℝ) → (V → ℝ)) (Dom : Set (V → ℝ))
    (hdrift : ∀ {e : V → ℝ}, e ∈ Dom → ∀ (u₀ : G.Dart → ℝ) (uNorm : ℝ), 0 ≤ uNorm →
      (∀ d : G.Dart, |u₀ d| ≤ uNorm) →
      (2 / (1 - hopContractionFactor G w S ζ)) * uNorm ≤ hopWeightedLyapunov G w S ζ e →
      ∀ {i : V},
        (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i| =
          hopWeightedLyapunov G w S ζ e →
        (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) *
          (if 0 < e i then F e u₀ i else if e i < 0 then -F e u₀ i else |F e u₀ i|) ≤
          -(η * (1 - hopContractionFactor G w S ζ) / 2) * hopWeightedLyapunov G w S ζ e) :
    IsExpISSLyapunovDini F Dom (hopWeightedLyapunov G w S ζ) := by
  let θ := hopContractionFactor G w S ζ
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (hopContractionFactor_lt_one hG hζ)
  rw [isExpISSLyapunovDini_iff]
  refine ⟨continuous_hopWeightedLyapunov hG ζ, fun e ↦ hopWeightedLyapunov_nonneg hG hζ e,
    (hopDecayBase G w S ζ) ^ (-((effectiveDiameter G w S - 1 : ℕ) : ℤ)),
    zpow_pos (hopDecayBase_pos hG hζ) _, 1, zero_lt_one, 1, zero_lt_one,
    η * (1 - θ) / 2, by positivity, fun s ↦ (2 / (1 - θ)) * s,
    ODE.isClassKInf_mul_left (div_pos two_pos h1θ_pos),
    fun e _ ↦ by simpa only [Real.rpow_one] using hopWeightedLyapunov_norm_bounds hG hζ e,
    fun e₀ _ u hu e he heDom T hT ↦ ?_⟩
  filter_upwards [he.ae_hasDerivAt hT] with t ht ht_oo himp
  obtain ⟨d, ⟨_, hi_max, hd_eq⟩, hhd⟩ :=
    hasDerivWithinAt_hopWeightedLyapunov_Ioi hG ζ (ht ht_oo).hasDerivWithinAt
  have hd_le := hdrift (heDom t ht_oo.1.le) (u t) (inputSupNorm u)
    (inputSupNorm_nonneg hu.supNormBoundedInput)
    (abs_dart_le_inputSupNorm hu.supNormBoundedInput ht_oo.1.le) himp hi_max
  rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hhd).1, EReal.coe_le_coe_iff, hd_eq]
  simpa [neg_mul] using hd_le

private lemma hopWeightedLyapunov_isExpISSLyapunovClarke_of_drift [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ)
    {η : ℝ} (hη : 0 < η) (F : (V → ℝ) → (G.Dart → ℝ) → (V → ℝ)) (Dom : Set (V → ℝ))
    (hdrift : ∀ {e : V → ℝ}, e ∈ Dom → ∀ (u₀ : G.Dart → ℝ) (uNorm : ℝ), 0 ≤ uNorm →
      (∀ d : G.Dart, |u₀ d| ≤ uNorm) →
      (2 / (1 - hopContractionFactor G w S ζ)) * uNorm ≤ hopWeightedLyapunov G w S ζ e →
      ∀ {i : V},
        (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e i| =
          hopWeightedLyapunov G w S ζ e →
        (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) *
          (if 0 < e i then F e u₀ i else if e i < 0 then -F e u₀ i else |F e u₀ i|) ≤
          -(η * (1 - hopContractionFactor G w S ζ) / 2) * hopWeightedLyapunov G w S ζ e) :
    IsExpISSLyapunovClarke F Dom (hopWeightedLyapunov G w S ζ) := by
  let r := hopDecayBase G w S ζ; let θ := hopContractionFactor G w S ζ
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (hopContractionFactor_lt_one hG hζ)
  rw [isExpISSLyapunovClarke_iff_pointwise]
  refine ⟨continuous_hopWeightedLyapunov hG ζ, fun e ↦ hopWeightedLyapunov_nonneg hG hζ e,
    r ^ (-((effectiveDiameter G w S - 1 : ℕ) : ℤ)), zpow_pos (hopDecayBase_pos hG hζ) _,
    1, zero_lt_one, 1, zero_lt_one, η * (1 - θ) / 2, by positivity,
    fun s ↦ (2 / (1 - θ)) * s, ODE.isClassKInf_mul_left (div_pos two_pos h1θ_pos),
    fun e _ ↦ by simpa only [Real.rpow_one] using hopWeightedLyapunov_norm_bounds hG hζ e,
    fun e he u₀ himp φ hφ ↦ ?_⟩
  let v := F e u₀; let curve : ℝ → V → ℝ := fun s ↦ e + s • v
  have hcurve_deriv : HasDerivWithinAt curve v (Set.Ioi (0 : ℝ)) 0 :=
    (show HasDerivAt curve v 0 by
      simpa [curve] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add e).hasDerivWithinAt
  obtain ⟨d, ⟨i_max, hi_max, hd_eq⟩, hhd⟩ :=
    hasDerivWithinAt_hopWeightedLyapunov_Ioi hG ζ hcurve_deriv
  have hi_max_e : r ^ (-(maxShortestPathHops G w S i_max : ℤ)) * |e i_max| =
      hopWeightedLyapunov G w S ζ e := by simpa [curve] using hi_max
  have hd_le : d ≤ -(η * (1 - θ) / 2) * hopWeightedLyapunov G w S ζ e := by
    have hcurve0 : curve 0 = e := by simp [curve]
    rw [hd_eq, hcurve0]
    exact hdrift he u₀ ‖u₀‖ (norm_nonneg u₀)
      (fun m ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm u₀ m) himp hi_max_e
  have hconv_set : Convex ℝ {ψ : (V → ℝ) →L[ℝ] ℝ | ψ v ≤ d} := by
    intro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab
    have h1 : ψ₁ v ≤ d := hψ₁; have h2 : ψ₂ v ≤ d := hψ₂
    have hcomb : a * d + b * d = d := by linear_combination d * hab
    change (a • ψ₁ + b • ψ₂) v ≤ d; simp only [add_apply, smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  refine le_trans (convexHull_min (fun ψ hψ ↦ ?_) hconv_set hφ) hd_le
  rcases hψ with ⟨seq, hdiff, hseq_tend, hfderiv_tend⟩
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp hhd) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have harg_tend : Tendsto (fun k ↦ curve h - seq k) atTop (𝓝 (h • v)) := by
    have hsub_eq : curve h - e = h • v := by simp [curve]
    exact hsub_eq ▸ tendsto_const_nhds.sub hseq_tend
  have hseq_sub_tend : Tendsto (fun k ↦ (fderiv ℝ (hopWeightedLyapunov G w S ζ) (seq k))
      (curve h - seq k)) atTop (𝓝 (ψ (h • v))) := by
    have hprod : Tendsto (fun k ↦ (fderiv ℝ (hopWeightedLyapunov G w S ζ) (seq k),
        curve h - seq k)) atTop (𝓝 (ψ, h • v)) := by
      rw [nhds_prod_eq]; exact hfderiv_tend.prodMk harg_tend
    simpa only [Function.comp_def] using
      (isBoundedBilinearMap_apply.continuous.tendsto (ψ, h • v)).comp hprod
  have hrhs_tend : Tendsto (fun k ↦ hopWeightedLyapunov G w S ζ (curve h) -
      hopWeightedLyapunov G w S ζ (seq k)) atTop
      (𝓝 (hopWeightedLyapunov G w S ζ (curve h) - hopWeightedLyapunov G w S ζ (curve 0))) := by
    have hcurve0 : curve 0 = e := by simp [curve]
    rw [hcurve0]
    exact tendsto_const_nhds.sub
      ((continuous_hopWeightedLyapunov hG ζ).continuousAt.tendsto.comp hseq_tend)
  have hlim := le_of_tendsto_of_tendsto hseq_sub_tend hrhs_tend
    (Eventually.of_forall fun k ↦ fderiv_hopWeightedLyapunov_sub_le hG hζ (hdiff k) (curve h))
  simp only [map_smul, smul_eq_mul] at hlim
  rw [slope_def_field, sub_zero, le_div_iff₀ hh, mul_comm]; exact hlim

/-- **Dini Implication-Form eISS Lyapunov Theorem** (Theorem 5, and Remark 5): for all $\eta >
0$, `hopWeightedLyapunov G w S ζ` is a Carathéodory
upper-right Dini eISS Lyapunov function for `perturbedErrorVecField` on `nonnegStateErrorDomain`. -/
theorem hopWeightedLyapunov_isExpISSLyapunovDini [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    IsExpISSLyapunovDini (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S)
      (hopWeightedLyapunov G w S ζ) :=
  hopWeightedLyapunov_isExpISSLyapunovDini_of_drift hG hζ hη
    (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S)
    (fun {_} he _ _ huNorm hu himp {_} hi_max ↦
      hopWeightedLyapunov_active_drift_le hG hζ hη he huNorm hu himp hi_max)

/-- **Clarke Implication-Form eISS Lyapunov Theorem** (Theorem 5, and
Definition 5, Eqs. (41)–(42) `\label{eq:radial}`): for all
$\eta > 0$, `hopWeightedLyapunov G w S ζ` is a Clarke eISS Lyapunov function for
`perturbedErrorVecField` on `nonnegStateErrorDomain`. -/
theorem hopWeightedLyapunov_isExpISSLyapunovClarke [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    IsExpISSLyapunovClarke (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S)
      (hopWeightedLyapunov G w S ζ) :=
  hopWeightedLyapunov_isExpISSLyapunovClarke_of_drift hG hζ hη
    (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S)
    (fun {_} he _ _ huNorm hu himp {_} hi_max ↦
      hopWeightedLyapunov_active_drift_le hG hζ hη he huNorm hu himp hi_max)

/-- **Dini Implication-Form eISS Lyapunov Theorem for Eq. (43)** (`absErrorVecField`): for all
$\eta > 0$, `hopWeightedLyapunov G w S ζ` is a Carathéodory upper-right Dini eISS Lyapunov function
on `sourceZeroErrorDomain S` without state nonnegativity. -/
theorem hopWeightedLyapunov_abs_isExpISSLyapunovDini [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    IsExpISSLyapunovDini (absErrorVecField G w S η) (sourceZeroErrorDomain S)
      (hopWeightedLyapunov G w S ζ) :=
  hopWeightedLyapunov_isExpISSLyapunovDini_of_drift hG hζ hη
    (absErrorVecField G w S η) (sourceZeroErrorDomain S)
    (fun {_} he _ _ huNorm hu himp {_} hi_max ↦
      hopWeightedLyapunov_abs_active_drift_le hG hζ hη he huNorm hu himp hi_max)

/-- **Clarke Implication-Form eISS Lyapunov Theorem for Eq. (43)** (`absErrorVecField`): for all
$\eta > 0$, `hopWeightedLyapunov G w S ζ` is a Clarke eISS Lyapunov function on
`sourceZeroErrorDomain S` without state nonnegativity. -/
theorem hopWeightedLyapunov_abs_isExpISSLyapunovClarke [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    IsExpISSLyapunovClarke (absErrorVecField G w S η) (sourceZeroErrorDomain S)
      (hopWeightedLyapunov G w S ζ) :=
  hopWeightedLyapunov_isExpISSLyapunovClarke_of_drift hG hζ hη
    (absErrorVecField G w S η) (sourceZeroErrorDomain S)
    (fun {_} he _ _ huNorm hu himp {_} hi_max ↦
      hopWeightedLyapunov_abs_active_drift_le hG hζ hη he huNorm hu himp hi_max)

/-- **Theorem 5 (`\label{th:small}`, lines 843–845)**: under Assumptions 1 and 3 (`IsDBMCGraph` and
`nonnegStateErrorDomain`), for any $0 < \eta$ (generalizing the paper's $1 < \eta < 1/\zeta$), the
perturbed DBMC error system Eq. (39) with input carrier `G.Dart → ℝ` admits
`hopWeightedLyapunov G w S ζ` (Eq. (52)) as an implication-form eISS Lyapunov
function in both the Clarke sense (Definition 5, Eqs. (41)–(42)) and the
upper-right Dini sense (Remark 5). -/
theorem theorem5_small_gain_eISSLyapunov [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    IsExpISSLyapunovClarke (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S)
        (hopWeightedLyapunov G w S ζ) ∧
      IsExpISSLyapunovDini (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S)
        (hopWeightedLyapunov G w S ζ) :=
  ⟨hopWeightedLyapunov_isExpISSLyapunovClarke hG hζ hη,
   hopWeightedLyapunov_isExpISSLyapunovDini hG hζ hη⟩

end ActiveNodeDriftAndLyapunov

section GlobalExpISS

variable {V : Type*}

/-- Along any classical solution `x` to Eq. (43) on `Set.Ici 0`, `e t := errorVec G w S (x t)`
solves `e'(t) = absErrorVecField G w S η (e t) (edgeWeightDeviation G w (wPert t))`. -/
theorem hasDerivWithinAt_errorVec_of_absDbmc [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (wPert : ℝ → V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {x : ℝ → V → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (absDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ errorVec G w S (x s))
      (absErrorVecField G w S η (errorVec G w S (x t)) (edgeWeightDeviation G w (wPert t)))
      (Set.Ici 0) t := by
  have heq : (fun s ↦ errorVec G w S (x s)) = fun s ↦ x s - sourceDist G w S := by
    ext s i; simp [errorVec_apply]
  rw [heq, absErrorVecField_eq_absDbmcVecField]
  exact hx.sub_const (sourceDist G w S)

/-- Along any Carathéodory solution `x` to Eq. (43) on `[0, ∞)`, `s ↦ errorVec G w S (x s)` is a
Carathéodory solution to `absErrorVecField` driven by `s ↦ edgeWeightDeviation G w (wPert s)`. -/
theorem isCaratheodorySol_errorVec_of_absDbmc [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (wPert : ℝ → V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {x₀ : V → ℝ} {x : ℝ → V → ℝ}
    (hx : IsCaratheodorySol (fun y p ↦ absDbmcVecField G p S η y) wPert x₀ x) :
    IsCaratheodorySol (absErrorVecField G w S η)
      (fun s ↦ edgeWeightDeviation G w (wPert s)) (errorVec G w S x₀)
      (fun s ↦ errorVec G w S (x s)) := by
  have heq_fun : (fun s ↦ errorVec G w S (x s)) = fun s ↦ x s - sourceDist G w S := by
    ext s i; simp [errorVec_apply]
  have hvec : (fun s ↦ absErrorVecField G w S η (errorVec G w S (x s))
      (edgeWeightDeviation G w (wPert s))) =
      fun s ↦ absDbmcVecField G (wPert s) S η (x s) := by
    ext s i; exact congr_fun (absErrorVecField_eq_absDbmcVecField G w (wPert s) S η (x s)) i
  refine ⟨?_, fun {t} ht ↦ ?_, fun {t} ht ↦ ?_⟩
  · rw [heq_fun]; exact hx.continuousOn.sub continuousOn_const
  · rw [hvec]; exact hx.intervalIntegrable ht
  · rw [hvec]; ext i
    have hxi := congr_fun (hx.eq_add_integral ht) i
    simp only [errorVec_apply, Pi.add_apply] at hxi ⊢
    have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) i) (hx.intervalIntegrable ht)
    change (∫ s in (0 : ℝ)..t, absDbmcVecField G (wPert s) S η (x s) i) =
      (∫ s in (0 : ℝ)..t, absDbmcVecField G (wPert s) S η (x s)) i at hproj
    rw [← hproj] at hxi; linarith

/-- **Domain-Restricted Carathéodory Exponential ISS for Perturbed DBMC Error System**
(Definition 4, Eq. (40) `\label{eq:expISS}`). -/
theorem isExpISSOn_perturbedErrorVecField [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    IsExpISSOn (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S) :=
  isExpISSOn_of_isExpISSLyapunovDini_of_lipschitz
    (fun e₀ _ _ hu ↦ forwardComplete_perturbedErrorVecField G w S η e₀ hu)
    (hopWeightedLyapunov_lipschitz hG hζ)
    (hopWeightedLyapunov_isExpISSLyapunovDini hG hζ hη)

/-- **Carathéodory Exponential ISS for the Absolute-Value Error System** (Eq. (43), and
Definition 4, Eq. (40) `\label{eq:expISS}`). -/
theorem isExpISSOn_absErrorVecField [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    IsExpISSOn (absErrorVecField G w S η) {e₀ : V → ℝ | ∀ i ∈ S, e₀ i = 0} :=
  isExpISSOn_of_isExpISSLyapunovDini_of_lipschitz
    (fun e₀ _ _ hu ↦ forwardComplete_absErrorVecField G w S η e₀ hu)
    (hopWeightedLyapunov_lipschitz hG hζ)
    (hopWeightedLyapunov_abs_isExpISSLyapunovDini hG hζ hη)

private lemma exists_expISS_constants_of_isCaratheodorySol_drift [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
      ∀ {F : (V → ℝ) → (G.Dart → ℝ) → (V → ℝ)} {e₀ : V → ℝ} {e : ℝ → V → ℝ}
        {u : ℝ → G.Dart → ℝ},
        SupNormBoundedInput u → IsCaratheodorySol F u e₀ e →
        (∀ s ≥ 0, ∀ {i : V},
          (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) * |e s i| =
            hopWeightedLyapunov G w S ζ (e s) →
          (2 / (1 - hopContractionFactor G w S ζ)) * inputSupNorm u ≤
            hopWeightedLyapunov G w S ζ (e s) →
          (hopDecayBase G w S ζ) ^ (-(maxShortestPathHops G w S i : ℤ)) *
            (if 0 < e s i then F (e s) (u s) i
             else if e s i < 0 then -F (e s) (u s) i
             else |F (e s) (u s) i|) ≤
            -(η * (1 - hopContractionFactor G w S ζ) / 2) *
              hopWeightedLyapunov G w S ζ (e s)) →
        ∀ t ≥ 0, ‖e t‖ ≤ c * Real.exp (-p * t) * ‖e₀‖ + lamU (inputSupNorm u) := by
  let r := hopDecayBase G w S ζ; let θ := hopContractionFactor G w S ζ
  let wLow := r ^ (-((effectiveDiameter G w S - 1 : ℕ) : ℤ))
  let p := η * (1 - θ) / 2; let χ : ℝ → ℝ := fun s ↦ (2 / (1 - θ)) * s
  let c := 1 / wLow; let lamU : ℝ → ℝ := fun s ↦ c * χ s
  have hwLow_pos : 0 < wLow := zpow_pos (hopDecayBase_pos hG hζ) _
  have hc_pos : 0 < c := div_pos zero_lt_one hwLow_pos
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (hopContractionFactor_lt_one hG hζ)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hχ_kInf : ODE.IsClassKInf χ := ODE.isClassKInf_mul_left (div_pos two_pos h1θ_pos)
  refine ⟨c, hc_pos, p, hp_pos, lamU, hχ_kInf.isClassK.const_mul hc_pos,
    fun {F e₀ e u} hu he hdrift t ht ↦ ?_⟩
  let Vlyap := hopWeightedLyapunov G w S ζ; let B := χ (inputSupNorm u)
  have hB : 0 ≤ B := hχ_kInf.isClassK.nonneg (inputSupNorm_nonneg hu)
  have hLip := hopWeightedLyapunov_lipschitz hG hζ
  have hV_decay : Vlyap (e t) ≤ Vlyap (e 0) * Real.exp (-p * t) + B := by
    refine le_mul_exp_add_of_ac_imp hp_pos hB (hopWeightedLyapunov_nonneg hG hζ (e 0))
      ((continuous_hopWeightedLyapunov hG ζ).comp_continuousOn he.continuousOn)
      (fun a b ha hab ↦ he.absolutelyContinuousOnInterval_comp_lipschitz hLip ha hab)
      (fun T hT ↦ ?_) t ht
    filter_upwards [he.ae_hasDerivAt hT, he.ae_hasDerivAt_comp_lipschitz hLip hT] with
      s hs_e hs_v hs_oo hB_le
    obtain ⟨d, ⟨_, hi_max, hd_eq⟩, hhd⟩ :=
      hasDerivWithinAt_hopWeightedLyapunov_Ioi hG ζ (hs_e hs_oo).hasDerivWithinAt
    rw [deriv_eq_of_hasDerivAt_of_hasDerivWithinAt_Ioi (hs_v hs_oo) hhd, hd_eq]
    exact hdrift s hs_oo.1.le hi_max hB_le
  have hbound_t := (hopWeightedLyapunov_norm_bounds hG hζ (e t)).1
  have hbound_0 := (hopWeightedLyapunov_norm_bounds hG hζ e₀).2
  rw [he.init] at hV_decay
  have hVt_le : Vlyap (e t) ≤ ‖e₀‖ * Real.exp (-p * t) + B := by
    have := (Real.exp_pos (-p * t)).le; nlinarith
  have hnorm_le : ‖e t‖ ≤ c * Vlyap (e t) := by
    rw [show c = 1 / wLow from rfl, one_div, inv_mul_eq_div, le_div_iff₀ hwLow_pos]; linarith
  calc ‖e t‖ ≤ c * Vlyap (e t) := hnorm_le
    _ ≤ c * (‖e₀‖ * Real.exp (-p * t) + B) := mul_le_mul_of_nonneg_left hVt_le hc_pos.le
    _ = c * Real.exp (-p * t) * ‖e₀‖ + lamU (inputSupNorm u) := by dsimp [lamU, B]; ring

/-- Unconditional Carathéodory exponential ISS bound for `absErrorVecField` from any
source-pinned initial error `e₀` and arbitrary `IsLInfInput` input `u : ℝ → G.Dart → ℝ`. -/
theorem expISS_bound_absErrorVecField_of_isCaratheodorySol [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
      ∀ {e₀ : V → ℝ}, (∀ i ∈ S, e₀ i = 0) →
        ∀ {u : ℝ → G.Dart → ℝ}, IsLInfInput u →
          ∀ {e : ℝ → V → ℝ}, IsCaratheodorySol (absErrorVecField G w S η) u e₀ e →
            ∀ t ≥ 0, ‖e t‖ ≤ c * Real.exp (-p * t) * ‖e₀‖ + lamU (inputSupNorm u) := by
  obtain ⟨_, c, hc, p, hp, lamU, hlamU, hbound⟩ :=
    (isExpISSOn_iff _ _).mp (isExpISSOn_absErrorVecField hG hζ hη)
  exact ⟨c, hc, p, hp, lamU, hlamU, fun {e₀} he₀ {u} hu {e} he t ht ↦
    hbound e₀ he₀ u hu e he
      (sourceZeroErrorDomain_mem_of_isCaratheodorySol_abs G w S η he he₀) t ht⟩

/-- **Carathéodory Global Exponential ISS for Perturbed DBMC** (Definition 4,
Eq. (40) `\label{eq:expISS}`): uniform `(c, p, lamU)` independent of `wMin, wMax, wPert, x₀, x,
  t`. -/
theorem expISS_bound_of_nonnegInit_of_isCaratheodorySol [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
      ∀ {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ},
        IsPerturbedEdgeWeight G wMin wMax wPert →
        IsLInfInput (fun s ↦ edgeWeightDeviation G w (wPert s)) →
        ∀ {x₀ : V → ℝ} {x : ℝ → V → ℝ},
          IsCaratheodorySol (fun y p ↦ perturbedDbmcVecField G p S η y) wPert x₀ x →
          (∀ i ∈ S, x₀ i = 0) → IsNonnegInit x₀ →
          ∀ t ≥ 0, ‖errorVec G w S (x t)‖ ≤
            c * Real.exp (-p * t) * ‖errorVec G w S x₀‖ +
              lamU (inputSupNorm (fun s ↦ edgeWeightDeviation G w (wPert s))) := by
  obtain ⟨_, c, hc, p, hp, lamU, hlamU, hbound⟩ :=
    (isExpISSOn_iff _ _).mp (isExpISSOn_perturbedErrorVecField hG hζ hη)
  refine ⟨c, hc, p, hp, lamU, hlamU, fun {_ _ wPert} hwPert hu {x₀ x} hx hxS hx₀ t ht ↦ ?_⟩
  have he₀ : errorVec G w S x₀ ∈ nonnegStateErrorDomain G w S :=
    ⟨fun i hi ↦ by rw [errorVec_of_mem_sources hG x₀ hi, hxS i hi],
      fun i ↦ by rw [errorVec_apply, add_sub_cancel]; exact (isNonnegInit_iff x₀).mp hx₀ i⟩
  have he := isCaratheodorySol_errorVec_of_perturbedDbmc G w wPert S η hx
  exact hbound (errorVec G w S x₀) he₀ _ hu _ he
    (fun s hs ↦ errorSol_mem_nonnegStateErrorDomain_of_isPerturbedEdgeWeight hG hwPert hη he he₀ hs)
    t ht

/-- **Carathéodory Global Exponential ISS for the Absolute-Value Protocol Eq. (43)** (Remark 6,
Definition 4 `\label{def:expISS}`, Eq. (40) `\label{eq:expISS}`): uniform
`(c, p, lamU)` giving the full `∀ t ≥ 0` bound in terms of `‖errorVec G w S x₀‖`. -/
theorem expISS_bound_absDbmc_of_isCaratheodorySol [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
      ∀ {wPert : ℝ → V → V → ℝ},
        IsLInfInput (fun s ↦ edgeWeightDeviation G w (wPert s)) →
        ∀ {x₀ : V → ℝ} {x : ℝ → V → ℝ},
          IsCaratheodorySol (fun y p ↦ absDbmcVecField G p S η y) wPert x₀ x →
          (∀ i ∈ S, x₀ i = 0) →
          ∀ t ≥ 0, ‖errorVec G w S (x t)‖ ≤
            c * Real.exp (-p * t) * ‖errorVec G w S x₀‖ +
              lamU (inputSupNorm (fun s ↦ edgeWeightDeviation G w (wPert s))) := by
  obtain ⟨c, hc, p, hp, lamU, hlamU, hbound⟩ :=
    expISS_bound_absErrorVecField_of_isCaratheodorySol hG hζ hη
  refine ⟨c, hc, p, hp, lamU, hlamU, fun {wPert} hu {x₀ x} hx hxS t ht ↦ ?_⟩
  exact hbound (fun i hi ↦ by rw [errorVec_of_mem_sources hG x₀ hi, hxS i hi]) hu
    (isCaratheodorySol_errorVec_of_absDbmc G w wPert S η hx) t ht

/-- **Global Exponential ISS for Perturbed DBMC (Definition 4, Eq. (40)
`\label{eq:expISS}`)**: uniform `(c, p, lamU)` independent of `wMin, wMax, wPert, x, t` for all
classical `HasDerivWithinAt` solutions `x` to Eq. (34) obeying `IsPerturbedEdgeWeight` (Eq. (35)),
`x 0 i = 0` on `S`, and Assumption 3 (`IsNonnegInit (x 0)`). -/
theorem expISS_bound_of_nonnegInit [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
      ∀ {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ},
        IsPerturbedEdgeWeight G wMin wMax wPert →
        ∀ {x : ℝ → V → ℝ},
          (∀ t ≥ 0, HasDerivWithinAt x (perturbedDbmcVecField G (wPert t) S η (x t))
            (Set.Ici 0) t) →
          (∀ i ∈ S, x 0 i = 0) → IsNonnegInit (x 0) →
          ∀ t ≥ 0, ‖errorVec G w S (x t)‖ ≤
            c * Real.exp (-p * t) * ‖errorVec G w S (x 0)‖ +
              lamU (inputSupNorm (fun s ↦ edgeWeightDeviation G w (wPert s))) := by
  obtain ⟨c, hc, p, hp, lamU, hlamU, hbound⟩ :=
    exists_expISS_constants_of_isCaratheodorySol_drift hG hζ hη
  refine ⟨c, hc, p, hp, lamU, hlamU, fun {_ _ wPert} hwPert {x} hx hxS hx₀ t ht ↦ ?_⟩
  let u : ℝ → G.Dart → ℝ := fun s ↦ edgeWeightDeviation G w (wPert s)
  have hu : SupNormBoundedInput u := hwPert.supNormBoundedInput_edgeWeightDeviation w
  have he_cara := isCaratheodorySol_of_hasDerivWithinAt_of_supNormBounded
    (norm_perturbedErrorVecField_sub_le G w S η) (norm_perturbedErrorVecField_zero_le G w S η)
    hu (fun s hs ↦ hasDerivWithinAt_errorVec_of_perturbedDbmc G w wPert S η (hx s hs))
  exact hbound hu he_cara (fun s hs {i} hi_max himp ↦
    hopWeightedLyapunov_active_drift_le hG hζ hη
      (errorVec_mem_nonnegStateErrorDomain hG hwPert hη hx hxS hx₀ hs)
      (inputSupNorm_nonneg hu) (abs_dart_le_inputSupNorm hu hs) himp hi_max) t ht

/-- **Global Exponential ISS for the Absolute-Value Protocol Eq. (43)** (Remark 6,
Definition 4 `\label{def:expISS}`, Eq. (40) `\label{eq:expISS}`): uniform `(c, p, lamU)` giving
the full `∀ t ≥ 0` bound in terms of `‖errorVec G w S (x 0)‖` for classical `HasDerivWithinAt`
solutions from arbitrary initial states `x 0` with `x 0 i = 0` on `S`. -/
theorem expISS_bound_absDbmc [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {ζ : ℝ} (hζ : IsNonParentGainRatio G w S ζ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
      ∀ {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ},
        IsPerturbedEdgeWeight G wMin wMax wPert →
        ∀ {x : ℝ → V → ℝ},
          (∀ t ≥ 0, HasDerivWithinAt x (absDbmcVecField G (wPert t) S η (x t))
            (Set.Ici 0) t) →
          (∀ i ∈ S, x 0 i = 0) →
          ∀ t ≥ 0, ‖errorVec G w S (x t)‖ ≤
            c * Real.exp (-p * t) * ‖errorVec G w S (x 0)‖ +
              lamU (inputSupNorm (fun s ↦ edgeWeightDeviation G w (wPert s))) := by
  obtain ⟨c, hc, p, hp, lamU, hlamU, hbound⟩ :=
    exists_expISS_constants_of_isCaratheodorySol_drift hG hζ hη
  refine ⟨c, hc, p, hp, lamU, hlamU, fun {_ _ wPert} hwPert {x} hx hxS t ht ↦ ?_⟩
  let u : ℝ → G.Dart → ℝ := fun s ↦ edgeWeightDeviation G w (wPert s)
  have hu : SupNormBoundedInput u := hwPert.supNormBoundedInput_edgeWeightDeviation w
  have he_cara := isCaratheodorySol_of_hasDerivWithinAt_of_supNormBounded
    (norm_absErrorVecField_sub_le G w S η) (norm_absErrorVecField_zero_le G w S η)
    hu (fun s hs ↦ hasDerivWithinAt_errorVec_of_absDbmc G w wPert S η (hx s hs))
  have hxS_all : ∀ s ≥ 0, ∀ i ∈ S, errorVec G w S (x s) i = 0 := fun s hs i hi ↦ by
    rw [errorVec_of_mem_sources hG (x s) hi]
    exact eq_zero_of_mem_sources_of_absDbmc G wPert S η hx hi (hxS i hi) hs
  exact hbound hu he_cara (fun s hs {i} hi_max himp ↦
    hopWeightedLyapunov_abs_active_drift_le hG hζ hη (hxS_all s hs)
      (inputSupNorm_nonneg hu) (abs_dart_le_inputSupNorm hu hs) himp hi_max) t ht

/-- **Remark 6 Finite-Entering-Time Companion (Classical)**. -/
theorem absDbmc_exists_nonnegTime_eq_perturbed [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ}
    (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert) {η : ℝ} (hη : 0 < η)
    {x : ℝ → V → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (absDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    (hxS : ∀ i ∈ S, x 0 i = 0) :
    ∃ T₀ ≥ 0, (∀ t ≥ T₀, ∀ i : V, 0 ≤ x t i) ∧
      (∀ t ≥ T₀, absDbmcVecField G (wPert t) S η (x t) =
        perturbedDbmcVecField G (wPert t) S η (x t)) := by
  let hNe : (Finset.univ : Finset V).Nonempty := @Finset.univ_nonempty V _ hG.nonempty
  refine ⟨absDbmcNonnegTime hNe wMin η (x 0), absDbmcNonnegTime_nonneg hNe wMin η (x 0),
    fun t ht i ↦ nonneg_of_absDbmc_of_ge_nonnegTime hG hwPert hη hx hxS ht i,
    fun t ht ↦ absDbmcVecField_eq_perturbedDbmcVecField_of_ge_nonnegTime hG hwPert hη hx hxS ht⟩

private lemma le_mul_exp_of_ac_ae_deriv_le_neg_mul {ψ : ℝ → ℝ} {η : ℝ}
    (hac : ∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval ψ a b)
    (hderiv : ∀ T ≥ 0, ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioo 0 T → deriv ψ s ≤ -η * ψ s)
    {t : ℝ} (ht : 0 ≤ t) :
    ψ t ≤ Real.exp (-η * t) * ψ 0 := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp
  · let g : ℝ → ℝ := fun s ↦ Real.exp (η * s)
    have hg_ac : AbsolutelyContinuousOnInterval g 0 t :=
      (show ContDiff ℝ 1 g by fun_prop).contDiffOn.absolutelyContinuousOnInterval
    have hftc := hg_ac.integral_deriv_mul_eq_sub (hac 0 t le_rfl hpos.le)
    have hint_nonpos : ∫ s in (0 : ℝ)..t, (deriv g s * ψ s + g s * deriv ψ s) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hpos.le]
      refine MeasureTheory.setIntegral_nonpos_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ s ∂MeasureTheory.volume, s ≠ t := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hderiv t hpos.le, hne] with s hs hst hs_mem
      have hds := hs ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hst⟩
      have hdg : deriv g s = η * Real.exp (η * s) := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul η).exp.deriv
      rw [hdg, show η * Real.exp (η * s) * ψ s + Real.exp (η * s) * deriv ψ s =
        Real.exp (η * s) * (η * ψ s + deriv ψ s) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hle : Real.exp (η * t) * ψ t ≤ ψ 0 := by
      dsimp only [g] at hftc hint_nonpos
      rw [show Real.exp (η * 0) = 1 by simp, one_mul] at hftc
      have _hsub : Real.exp (η * t) * ψ t - ψ 0 ≤ 0 := by
        calc Real.exp (η * t) * ψ t - ψ 0
            = ∫ s in (0 : ℝ)..t,
                deriv (fun r ↦ Real.exp (η * r)) s * ψ s + Real.exp (η * s) * deriv ψ s :=
              hftc.symm
          _ ≤ 0 := hint_nonpos
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-η * t)).le
    rwa [← mul_assoc, ← Real.exp_add, show -η * t + η * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul

/-- Carathéodory exponential lower bound for non-source nodes under Eq. (43)
(`absDbmcVecField`): $x_i(t) \ge e^{-\eta t}(x_i(0) - w_{\min}) + w_{\min}$. -/
theorem exp_lower_bound_absDbmc_of_isCaratheodorySol [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ}
    (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert) {η : ℝ} (hη : 0 < η)
    {x₀ : V → ℝ} {x : ℝ → V → ℝ}
    (hx : IsCaratheodorySol (fun y p ↦ absDbmcVecField G p S η y) wPert x₀ x)
    {i : V} (hi : i ∉ S) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-η * t) * (x₀ i - wMin) + wMin ≤ x t i := by
  let g : (V → ℝ) → ℝ := fun z ↦ wMin - z i
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
      show g a - g b = -(a i - b i) by dsimp [g]; ring, abs_neg]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - b) i
  have hderiv : ∀ T ≥ 0, ∀ᵐ s ∂MeasureTheory.volume,
      s ∈ Set.Ioo 0 T → deriv (g ∘ x) s ≤ -η * (g ∘ x) s := fun T hT ↦ by
    filter_upwards [hx.ae_hasDerivAt hT] with s hs hs_oo
    have hcoord : HasDerivAt (fun r ↦ x r i) (absDbmcVecField G (wPert s) S η (x s) i) s := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt).comp_hasDerivAt s (hs hs_oo)
    have hψ : HasDerivAt (g ∘ x) (-absDbmcVecField G (wPert s) S η (x s) i) s :=
      (hcoord.const_sub wMin).congr_deriv (by ring)
    have hmin := wMin_le_dbmcNeighborMin_abs hG hwPert hs_oo.1.le (x s) i
    rw [hψ.deriv, absDbmcVecField_of_notMem G (wPert s) S η (x s) hi]; dsimp [g]; nlinarith
  have hbound := le_mul_exp_of_ac_ae_deriv_le_neg_mul
    (fun a b ha hab ↦ hx.absolutelyContinuousOnInterval_comp_lipschitz hg_lip ha hab) hderiv ht
  dsimp [g] at hbound; rw [hx.init] at hbound; linarith

/-- **Remark 6 Finite-Entering-Time Companion (Carathéodory)**. -/
theorem absDbmc_exists_nonnegTime_eq_perturbed_of_isCaratheodorySol [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert)
    {η : ℝ} (hη : 0 < η) {x₀ : V → ℝ} {x : ℝ → V → ℝ}
    (hx : IsCaratheodorySol (fun y p ↦ absDbmcVecField G p S η y) wPert x₀ x)
    (hxS : ∀ i ∈ S, x₀ i = 0) :
    ∃ T₀ ≥ 0, (∀ t ≥ T₀, ∀ i : V, 0 ≤ x t i) ∧
      (∀ t ≥ T₀, absDbmcVecField G (wPert t) S η (x t) =
        perturbedDbmcVecField G (wPert t) S η (x t)) := by
  let hNe : (Finset.univ : Finset V).Nonempty := @Finset.univ_nonempty V _ hG.nonempty
  let T₀ := absDbmcNonnegTime hNe wMin η x₀
  have hnonneg : ∀ t ≥ T₀, ∀ i : V, 0 ≤ x t i := fun t ht i ↦ by
    have ht0 : 0 ≤ t := (absDbmcNonnegTime_nonneg hNe wMin η x₀).trans ht
    by_cases hi : i ∈ S
    · rw [hx.eval_const_of_zero
        (fun s _ ↦ absDbmcVecField_of_mem G (wPert s) S η (x s) hi) t ht0, hxS i hi]
    · have hlow := exp_lower_bound_absDbmc_of_isCaratheodorySol hG hwPert hη hx hi ht0
      by_cases hneg : x₀ i < 0
      · have hw := hwPert.wMin_pos; have hnum : 0 < wMin - x₀ i := by linarith
        have h1 := Finset.le_sup' (s := Finset.univ)
          (f := fun j ↦ if x₀ j < 0 then (1 / η) * Real.log ((wMin - x₀ j) / wMin) else 0)
          (Finset.mem_univ i)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)] at h1
        have ht_ge : (1 / η) * Real.log ((wMin - x₀ i) / wMin) ≤ t := by
          rw [show T₀ = _ from absDbmcNonnegTime_def _ _ _ _] at ht
          exact (h1.trans (le_max_right _ _)).trans ht
        have hlog_le : Real.log ((wMin - x₀ i) / wMin) ≤ η * t := by
          have hmul := mul_le_mul_of_nonneg_left ht_ge hη.le
          rwa [← mul_assoc, mul_one_div_cancel hη.ne', one_mul] at hmul
        have hexp_le : Real.exp (-η * t) ≤ wMin / (wMin - x₀ i) := by
          calc Real.exp (-η * t) ≤ Real.exp (-Real.log ((wMin - x₀ i) / wMin)) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = wMin / (wMin - x₀ i) := by
                rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        have hmul2 := (mul_le_mul_of_nonneg_right hexp_le hnum.le).trans_eq
          (div_mul_cancel₀ wMin hnum.ne')
        linarith [show Real.exp (-η * t) * (x₀ i - wMin) =
          -(Real.exp (-η * t) * (wMin - x₀ i)) by ring]
      · push Not at hneg
        have hexp_le : Real.exp (-η * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-η * t), hwPert.wMin_pos,
          show Real.exp (-η * t) * (x₀ i - wMin) + wMin =
            Real.exp (-η * t) * x₀ i + wMin * (1 - Real.exp (-η * t)) by ring]
  exact ⟨T₀, absDbmcNonnegTime_nonneg hNe wMin η x₀, hnonneg, fun t ht ↦
    absDbmcVecField_eq_perturbedDbmcVecField_of_nonneg G (wPert t) S η (hnonneg t ht)⟩

end GlobalExpISS

section JointHypothesesWitness

private def triWeight (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
  else 0

private noncomputable def triPertWeight (t : ℝ) (i j : Fin 3) : ℝ :=
  triWeight i j + (if i < j then (1 / 4 : ℝ) else (-1 / 8 : ℝ)) / (t ^ 2 + 1)

private lemma isDBMCGraph_tri : IsDBMCGraph (⊤ : SimpleGraph (Fin 3)) triWeight {0} := by
  rw [isDBMCGraph_iff]
  refine ⟨inferInstance, ⟨fun i j ↦ ?_⟩, ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩,
    ⟨0, rfl⟩, fun h ↦ by have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ trivial; simp at this⟩
  · by_cases hij : i = j
    · subst hij; exact Reachable.refl i
    · exact Adj.reachable hij
  · fin_cases i <;> fin_cases j <;> simp [triWeight] at hij ⊢
  · fin_cases i <;> fin_cases j <;> simp [triWeight]

private lemma sourceDist_tri : sourceDist (⊤ : SimpleGraph (Fin 3)) triWeight {0} = ![0, 1, 2] := by
  refine (eq_sourceDist_of_bellman isDBMCGraph_tri (fun i hi ↦ by simp at hi; simp [hi])
    fun i hi ↦ ?_).symm
  fin_cases i
  · exact absurd rfl hi
  · refine ⟨fun j _ ↦ ?_, 0, by simp, by simp [triWeight]⟩
    fin_cases j <;> simp [triWeight]
  · refine ⟨fun j _ ↦ ?_, 1, by simp, by simp [triWeight]; norm_num⟩
    fin_cases j <;> simp [triWeight] <;> norm_num

private lemma isNonParentGainRatio_tri :
    IsNonParentGainRatio (⊤ : SimpleGraph (Fin 3)) triWeight {0} (2 / 3) := by
  rw [isNonParentGainRatio_iff]
  refine ⟨by norm_num, by norm_num, fun i l hadj hnot ↦ ?_⟩
  rw [mem_trueParents_iff, sourceDist_tri] at hnot
  rw [sourceDist_tri]
  fin_cases i <;> fin_cases l
  · exact absurd rfl hadj.ne
  · simp [triWeight]
  · suffices h : (0 : ℝ) ≤ 2 / 3 * (2 + 3) by simpa [triWeight] using h
    norm_num
  · exfalso; exact hnot ⟨by simp, hadj, by simp [triWeight]⟩
  · exact absurd rfl hadj.ne
  · suffices h : (1 : ℝ) ≤ 2 / 3 * (2 + 1) by simpa [triWeight] using h
    norm_num
  · simp [triWeight]
  · exfalso; exact hnot ⟨by simp, hadj, by simp [triWeight]; norm_num⟩
  · exact absurd rfl hadj.ne

private lemma isPerturbedEdgeWeight_tri :
    IsPerturbedEdgeWeight (⊤ : SimpleGraph (Fin 3)) (1 / 2) 4 triPertWeight := by
  rw [isPerturbedEdgeWeight_iff]
  refine ⟨by norm_num, by norm_num, fun t _ i j hadj ↦ ?_⟩
  have hden : (1 : ℝ) ≤ t ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg t)
  have hdiv_pos : 0 < 1 / (t ^ 2 + 1) := div_pos zero_lt_one (by linarith)
  have hdiv_le : 1 / (t ^ 2 + 1) ≤ 1 := (div_le_one (by linarith)).mpr hden
  have hw1 : 1 ≤ triWeight i j := by
    fin_cases i <;> fin_cases j <;> simp [triWeight] at hadj ⊢
  have hw3 : triWeight i j ≤ 3 := by
    fin_cases i <;> fin_cases j <;> simp [triWeight] at hadj ⊢
  dsimp [triPertWeight]; split_ifs
  · constructor
    · rw [show (1 / 4 : ℝ) / (t ^ 2 + 1) = (1 / 4) * (1 / (t ^ 2 + 1)) by ring]; nlinarith
    · rw [show (1 / 4 : ℝ) / (t ^ 2 + 1) = (1 / 4) * (1 / (t ^ 2 + 1)) by ring]; nlinarith
  · constructor
    · rw [show (-1 / 8 : ℝ) / (t ^ 2 + 1) = (-1 / 8) * (1 / (t ^ 2 + 1)) by ring]; nlinarith
    · rw [show (-1 / 8 : ℝ) / (t ^ 2 + 1) = (-1 / 8) * (1 / (t ^ 2 + 1)) by ring]; nlinarith

private lemma continuous_triPertDev :
    Continuous
      (fun s : ℝ ↦ edgeWeightDeviation (⊤ : SimpleGraph (Fin 3)) triWeight (triPertWeight s)) := by
  refine continuous_pi fun d ↦ ?_
  simp only [edgeWeightDeviation_apply, triPertWeight, add_sub_cancel_left]
  exact continuous_const.div ((continuous_pow 2).add continuous_const) (fun s ↦ by positivity)

private lemma nonautFlowGlobal_sol_pair
    (F : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hcont : Continuous (Function.uncurry (fun s (y : Fin 3 → ℝ) ↦ F y (triPertWeight s))))
    (hLip : ∀ s (y₁ y₂ : Fin 3 → ℝ), ‖F y₁ (triPertWeight s) - F y₂ (triPertWeight s)‖ ≤
      2 * |(5 / 4 : ℝ)| * ‖y₁ - y₂‖)
    (x₀ : Fin 3 → ℝ) :
    let x := ODE.nonautFlowGlobal (fun s y ↦ F y (triPertWeight s)) 0 x₀
    x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt x (F (x t) (triPertWeight t)) (Set.Ici 0) t) ∧
      IsCaratheodorySol (fun y p ↦ F y p) triPertWeight (x 0) x := by
  intro x
  have hderiv : ∀ t ≥ 0, HasDerivWithinAt x (F (x t) (triPertWeight t)) (Set.Ici 0) t :=
    fun t _ ↦ (ODE.hasDerivAt_nonautFlowGlobal hcont hLip 0 x₀ t).hasDerivWithinAt
  have hcont_x : Continuous x := continuous_iff_continuousAt.mpr fun s ↦
    (ODE.hasDerivAt_nonautFlowGlobal hcont hLip 0 x₀ s).continuousAt
  refine ⟨ODE.nonautFlowGlobal_init _ 0 _, hderiv,
    isCaratheodorySol_of_hasDerivWithinAt hderiv fun t _ ↦
      (hcont.comp (continuous_id.prodMk hcont_x)).intervalIntegrable 0 t⟩

/-- **Joint Non-Vacuity Witness**: simultaneous realization of all hypotheses and conclusions of
`theorem5_small_gain_eISSLyapunov`, `isExpISSOn_perturbedErrorVecField`,
`isExpISSOn_absErrorVecField`, `expISS_bound_of_nonnegInit`,
`expISS_bound_of_nonnegInit_of_isCaratheodorySol`, `expISS_bound_absDbmc`, and
`expISS_bound_absDbmc_of_isCaratheodorySol` on a nontrivial 3-vertex weighted graph with
$S = \{0\}$, $\zeta = 2/3$, $\eta = 5/4$, time-varying asymmetric perturbations, and mixed-sign
initial states. -/
theorem expISS_joint_hypotheses_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (w : Fin 3 → Fin 3 → ℝ)
      (S : Set (Fin 3)) (_ : DecidablePred (· ∈ S)) (ζ η wMin wMax : ℝ)
      (wPert : ℝ → Fin 3 → Fin 3 → ℝ) (x xAbs : ℝ → Fin 3 → ℝ),
      IsDBMCGraph G w S ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
      IsNonParentGainRatio G w S ζ ∧ 1 < η ∧ η < 1 / ζ ∧
      IsPerturbedEdgeWeight G wMin wMax wPert ∧
      wPert 0 0 1 ≠ wPert 0 1 0 ∧ wPert 1 0 1 ≠ wPert 0 0 1 ∧
      IsLInfInput (fun s ↦ edgeWeightDeviation G w (wPert s)) ∧
      (∀ t ≥ 0, HasDerivWithinAt x (perturbedDbmcVecField G (wPert t) S η (x t))
        (Set.Ici 0) t) ∧
      IsCaratheodorySol (fun y p ↦ perturbedDbmcVecField G p S η y) wPert (x 0) x ∧
      (∀ i ∈ S, x 0 i = 0) ∧ IsNonnegInit (x 0) ∧ errorVec G w S (x 0) ≠ 0 ∧
      (∀ t ≥ 0, HasDerivWithinAt xAbs (absDbmcVecField G (wPert t) S η (xAbs t))
        (Set.Ici 0) t) ∧
      IsCaratheodorySol (fun y p ↦ absDbmcVecField G p S η y) wPert (xAbs 0) xAbs ∧
      (∀ i ∈ S, xAbs 0 i = 0) ∧ (∃ i : Fin 3, xAbs 0 i < 0) ∧
      (IsExpISSLyapunovClarke (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S)
        (hopWeightedLyapunov G w S ζ) ∧
       IsExpISSLyapunovDini (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S)
        (hopWeightedLyapunov G w S ζ)) ∧
      IsExpISSOn (perturbedErrorVecField G w S η) (nonnegStateErrorDomain G w S) ∧
      IsExpISSOn (absErrorVecField G w S η) {e₀ : Fin 3 → ℝ | ∀ i ∈ S, e₀ i = 0} := by
  let G : SimpleGraph (Fin 3) := ⊤; let S : Set (Fin 3) := {0}
  let ζ : ℝ := 2 / 3; let η : ℝ := 5 / 4
  let x₀ : Fin 3 → ℝ := ![0, 2, 5]; let x₀Abs : Fin 3 → ℝ := ![0, -1, 4]
  have hcont_err : Continuous (fun z : Fin 3 → ℝ ↦ errorVec G triWeight S z) := by
    rw [show errorVec G triWeight S = fun z ↦ z - sourceDist G triWeight S by
      ext z k; simp [errorVec_apply]]
    exact continuous_id.sub continuous_const
  have hcont_pert : Continuous (Function.uncurry
      (fun s (y : Fin 3 → ℝ) ↦ perturbedDbmcVecField G (triPertWeight s) S η y)) := by
    have heq : Function.uncurry
        (fun s (y : Fin 3 → ℝ) ↦ perturbedDbmcVecField G (triPertWeight s) S η y) =
        fun p : ℝ × (Fin 3 → ℝ) ↦ perturbedErrorVecField G triWeight S η
          (errorVec G triWeight S p.2) (edgeWeightDeviation G triWeight (triPertWeight p.1)) := by
      ext ⟨s, y⟩ i
      exact (congr_fun (perturbedErrorVecField_eq_perturbedDbmcVecField G triWeight
        (triPertWeight s) S η y) i).symm
    rw [heq]
    exact (continuous_perturbedErrorVecField G triWeight S η).comp
      ((hcont_err.comp continuous_snd).prodMk (continuous_triPertDev.comp continuous_fst))
  have hcont_abs : Continuous (Function.uncurry
      (fun s (y : Fin 3 → ℝ) ↦ absDbmcVecField G (triPertWeight s) S η y)) := by
    have heq : Function.uncurry
        (fun s (y : Fin 3 → ℝ) ↦ absDbmcVecField G (triPertWeight s) S η y) =
        fun p : ℝ × (Fin 3 → ℝ) ↦ absErrorVecField G triWeight S η
          (errorVec G triWeight S p.2) (edgeWeightDeviation G triWeight (triPertWeight p.1)) := by
      ext ⟨s, y⟩ i; exact (congr_fun
        (absErrorVecField_eq_absDbmcVecField G triWeight (triPertWeight s) S η y) i).symm
    rw [heq]
    exact (continuous_absErrorVecField G triWeight S η).comp
      ((hcont_err.comp continuous_snd).prodMk (continuous_triPertDev.comp continuous_fst))
  let x := ODE.nonautFlowGlobal (fun s y ↦ perturbedDbmcVecField G (triPertWeight s) S η y) 0 x₀
  let xAbs := ODE.nonautFlowGlobal (fun s y ↦ absDbmcVecField G (triPertWeight s) S η y) 0 x₀Abs
  obtain ⟨hx0, hx_deriv, hx_cara⟩ := nonautFlowGlobal_sol_pair
    (fun y p ↦ perturbedDbmcVecField G p S η y) hcont_pert
    (fun s y₁ y₂ ↦ norm_perturbedDbmcVecField_sub_le G (triPertWeight s) S η y₁ y₂) x₀
  obtain ⟨hx0Abs, hxAbs_deriv, hxAbs_cara⟩ := nonautFlowGlobal_sol_pair
    (fun y p ↦ absDbmcVecField G p S η y) hcont_abs
    (fun s y₁ y₂ ↦ norm_absDbmcVecField_sub_le G (triPertWeight s) S η y₁ y₂) x₀Abs
  have hu_linf : IsLInfInput (fun s ↦ edgeWeightDeviation G triWeight (triPertWeight s)) :=
    IsLInfInput.of_continuousOn
      (isPerturbedEdgeWeight_tri.supNormBoundedInput_edgeWeightDeviation triWeight)
      continuous_triPertDev.continuousOn
  have herr_ne : errorVec G triWeight S (x 0) ≠ 0 := by
    intro h0; have h1 := congr_fun h0 1
    rw [show x 0 = x₀ from hx0, errorVec_apply, sourceDist_tri] at h1
    simp [x₀] at h1; norm_num at h1
  refine ⟨G, inferInstance, triWeight, S, inferInstance, ζ, η, 1 / 2, 4, triPertWeight,
    x, xAbs, isDBMCGraph_tri, ⟨0, rfl⟩, ⟨1, by simp [S]⟩, isNonParentGainRatio_tri,
    by norm_num [η], by norm_num [η, ζ], isPerturbedEdgeWeight_tri, ?_, ?_, hu_linf,
    hx_deriv, hx_cara, fun i hi ↦ ?_, ?_, herr_ne, hxAbs_deriv, hxAbs_cara, fun i hi ↦ ?_,
    ⟨1, by rw [show xAbs 0 = x₀Abs from hx0Abs]; simp [x₀Abs]⟩,
    theorem5_small_gain_eISSLyapunov isDBMCGraph_tri isNonParentGainRatio_tri
      (by norm_num [η]),
    isExpISSOn_perturbedErrorVecField isDBMCGraph_tri isNonParentGainRatio_tri (by norm_num [η]),
    isExpISSOn_absErrorVecField isDBMCGraph_tri isNonParentGainRatio_tri (by norm_num [η])⟩
  · simp [triPertWeight, triWeight]; norm_num
  · simp [triPertWeight, triWeight]; norm_num
  · simp only [S, Set.mem_singleton_iff] at hi; rw [hi, show x 0 = x₀ from hx0]; simp [x₀]
  · rw [isNonnegInit_iff, show x 0 = x₀ from hx0]; intro i; fin_cases i <;> simp [x₀]
  · simp only [S, Set.mem_singleton_iff] at hi; rw [hi, show xAbs 0 =
    x₀Abs from hx0Abs]; simp [x₀Abs]

end JointHypothesesWitness

end Papers.arxiv_2405_08599
