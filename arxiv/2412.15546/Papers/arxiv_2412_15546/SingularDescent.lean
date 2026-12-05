module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v1), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_15546.DeSingularitySubgradient

import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Singular Descent Directions and the $p = q = 1$ Soft-Thresholded Repair

Descent theorems along `-desingDir` ($1 < p < 2$ and sharp $p = q = 1$ coordinate regimes),
unconditional singular descent along `-repairedDesingDir` using `Real.softThreshold` across
$1 \le p < 2$ and $1 \le q \le p$, and an explicit three-point non-collinear counterexample showing
that the unthresholded `desingDir 1 1` can strictly increase `weberCost 1 1`.

## Main declarations

- `Papers.arxiv_2412_15546.exists_step_lt_of_hasDerivWithinAt_neg`: strict descent from strictly
  negative one-sided directional derivatives on `Set.Ici 0`.
- `Papers.arxiv_2412_15546.exists_step_weberCost_desingDir_lt_of_one_lt_p`,
  `Papers.arxiv_2412_15546.exists_step_weberCost_desingDir_lt_one_one`,
  `Papers.arxiv_2412_15546.exists_step_weberCost_desingDir_lt_one_one_of_forall_lt`: descent
  guarantees along `-desingDir`.
- `Papers.arxiv_2412_15546.exists_step_weberCost_repairedDesingDir_lt`: unconditional singular
  descent along `-repairedDesingDir` for all `1 ≤ p < 2`, `1 ≤ q ≤ p`.
- `Papers.arxiv_2412_15546.exists_counterexample_desingDir_one_one`: three-point non-collinear
  counterexample at `p = q = 1` where `-desingDir 1 1` increases `weberCost 1 1`.

## Source correspondence

- `arXiv:2412.15546v1` (`AAAI_qppnwaws.tex`):
  - Section 3.2 & Supplementary Section B.4: `exists_step_lt_of_hasDerivWithinAt_neg`,
    `exists_step_weberCost_desingDir_lt_*`, and `exists_step_weberCost_repairedDesingDir_lt`.

## Formalization Notes

- For $p = q = 1$, Eq. (11) sets $\mathscr{D}_{1,1}(\mathbf{y}) =
  \nabla D_{1,1}(\mathbf{y})$, and Supplementary Section B.4 (`\label{sm_thm:singmin}`, line 1364)
  infers $|(\nabla D_{1,1}(\mathbf{y}))^{(t)}| > a^{(t)}$ for all $t$ from non-minimality, whereas
  the negation of Eq. (25) only gives $\exists t$ with
  $|(\nabla D_{1,1}(\mathbf{y}))^{(t)}| > a^{(t)}$. `exists_counterexample_desingDir_one_one`
  constructs three non-collinear points in $\mathbb{R}^2$ with positive weights where
  `desingDir 1 1` strictly increases `weberCost 1 1` for every positive step size;
  `exists_step_weberCost_desingDir_lt_one_one` states the sharp directional condition, and
  `exists_step_weberCost_repairedDesingDir_lt` proves unconditional descent for
  `repairedDesingDir`.
- In `exists_step_weberCost_desingDir_lt_one_one`, the mathematically superfluous hypotheses
  `∀ i, 0 < ξ i` and `y ∈ singularSet x` are omitted (both are retained in the corollary
  `exists_step_weberCost_desingDir_lt_one_one_of_forall_lt`, where they guarantee nonnegativity
  of `singularWeightSum` and nonemptiness of the coordinate index set).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### Theorem 5 (Repaired): Descent at Singular Points -/

section SingularDescent

/-- If `lam ↦ f (y - lam • dir)` has strictly negative right derivative at `0` on `Ici 0`, then
sufficiently small positive step sizes strictly decrease `f`. -/
theorem exists_step_lt_of_hasDerivWithinAt_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {y dir : E} {slope : ℝ}
    (hf : HasDerivWithinAt (fun lam : ℝ ↦ f (y - lam • dir)) slope (Ici 0) 0)
    (hslope : slope < 0) :
    ∃ lam_star > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam_star → f (y - lam • dir) < f y := by
  have hev : ∀ᶠ lam in 𝓝[>] 0, _root_.slope (fun s : ℝ ↦ f (y - s • dir)) 0 lam < 0 :=
    hf.Ioi_of_Ici.limsup_slope_le' (lt_irrefl 0) hslope
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨δ / 2, half_pos hδ_pos, fun lam hlam_pos hlam_le ↦ ?_⟩
  have hmem : lam ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
    refine ⟨?_, hlam_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
    linarith
  have hlt : _root_.slope (fun s : ℝ ↦ f (y - s • dir)) 0 lam < 0 := hδ hmem
  rw [slope_def_field, sub_zero, zero_smul, sub_zero, div_lt_iff₀ hlam_pos, zero_mul, sub_lt_zero]
    at hlt
  exact hlt

private lemma exists_step_lt_of_hasGradientAt_ne_zero {m d : ℕ} {p q : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ} {y g : EuclideanSpace ℝ (Fin d)}
    (hg : HasGradientAt (weberCost p q x ξ) g y) (hne : g ≠ 0) :
    ∃ lam_star > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam_star →
      weberCost p q x ξ (y - lam • g) < weberCost p q x ξ y := by
  have hline : HasDerivAt (fun lam : ℝ ↦ weberCost p q x ξ (y + lam • (-g))) (-‖g‖ ^ 2) 0 := by
    have hd := hg.hasFDerivAt.hasLineDerivAt (-g)
    dsimp only [HasLineDerivAt] at hd
    refine hd.congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  have hd : HasDerivWithinAt (fun lam : ℝ ↦ weberCost p q x ξ (y - lam • g))
      (-‖g‖ ^ 2) (Ici 0) 0 := by
    simpa only [smul_neg, ← sub_eq_add_neg] using hline.hasDerivWithinAt
  have hneg : -‖g‖ ^ 2 < 0 := by
    have hnorm : 0 < ‖g‖ := norm_pos_iff.2 hne
    nlinarith
  exact exists_step_lt_of_hasDerivWithinAt_neg hd hneg

/-- For `1 < p < 2` and `1 ≤ q ≤ p`, at any non-minimal singular point `y`,
moving along `-desingDir p q x ξ y` strictly decreases `weberCost p q x ξ` for all sufficiently
small positive steps. -/
theorem exists_step_weberCost_desingDir_lt_of_one_lt_p {m d : ℕ} {p q : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ singularSet x)
    (hmin : ¬ IsMinOn (weberCost p q x ξ) Set.univ y) :
    ∃ lam_star > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam_star →
      weberCost p q x ξ (y - lam • desingDir p q x ξ y) < weberCost p q x ξ y := by
  have hξ_nonneg : ∀ i, 0 ≤ ξ i := fun i ↦ (hξ i).le
  rcases hq1.eq_or_lt with rfl | hq_lt
  · by_cases hy_range : y ∈ Set.range x
    · obtain ⟨l, rfl⟩ := hy_range
      let r : ℝ := p / (p - 1)
      have hp_conj : p.HolderConjugate r :=
        (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
      let g := desingSubgrad p 1 x ξ (x l)
      let dir := signedRpowVec (r / p) g
      have hdir_eq : desingDir p 1 x ξ (x l) = dir :=
        desingDir_of_data rfl hp1 hp2 x ξ ⟨l, rfl⟩
      have hgt : ξ l < lpNorm r g := by
        by_contra! hle
        exact hmin ((isMinOn_weberCost_one_at_dataPoint_iff hp_conj x hinj hξ l).2 hle)
      have hg_pos : 0 < lpNorm r g := (hξ l).trans hgt
      have hd : HasDerivWithinAt (fun lam : ℝ ↦ weberCost p 1 x ξ (x l - lam • dir))
          (⟪g, -dir⟫_ℝ + ξ l * lpNorm p (-dir)) (Ici 0) 0 := by
        have h := hasDerivWithinAt_weberCost_one_at_dataPoint_Ici hp1 x hinj ξ l (-dir)
        simpa only [smul_neg, ← sub_eq_add_neg] using h
      have hslope_neg : ⟪g, -dir⟫_ℝ + ξ l * lpNorm p (-dir) < 0 := by
        rw [inner_neg_right, lpNorm_neg, inner_signedRpowVec hp_conj g,
          lpNorm_signedRpowVec hp_conj g]
        have hexp : r / p + 1 = r := by rw [hp_conj.symm.div_conj_eq_sub_one, sub_add_cancel]
        have hpow : lpNorm r g ^ r = lpNorm r g ^ (r / p) * lpNorm r g := by
          calc lpNorm r g ^ r = lpNorm r g ^ (r / p + 1) := by rw [hexp]
            _ = lpNorm r g ^ (r / p) * lpNorm r g := by rw [Real.rpow_add hg_pos, Real.rpow_one]
        rw [hpow, show -(lpNorm r g ^ (r / p) * lpNorm r g) + ξ l * lpNorm r g ^ (r / p) =
          lpNorm r g ^ (r / p) * (ξ l - lpNorm r g) by ring]
        exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hg_pos _) (sub_neg.2 hgt)
      rw [hdir_eq]
      exact exists_step_lt_of_hasDerivWithinAt_neg hd hslope_neg
    · have hdir_eq : desingDir p 1 x ξ y = desingSubgrad p 1 x ξ y :=
        desingDir_of_not_data_or_ne_one ξ (Or.inl hy_range)
      have hne : desingSubgrad p 1 x ξ y ≠ 0 := fun heq ↦
        hmin ((isMinOn_weberCost_one_of_notMem_range_iff hp1 x hξ_nonneg hy_range).2 heq)
      rw [hdir_eq]
      exact exists_step_lt_of_hasGradientAt_ne_zero
        (hasGradientAt_weberCost_of_notMem_range hp1 le_rfl x ξ hy_range) hne
  · have hdir_eq : desingDir p q x ξ y = desingSubgrad p q x ξ y :=
      desingDir_of_not_data_or_ne_one ξ (Or.inr hq_lt.ne')
    have hne : desingSubgrad p q x ξ y ≠ 0 := fun heq ↦
      hmin ((isMinOn_weberCost_of_one_lt_q_iff hp1 hq_lt x hξ_nonneg y).2 heq)
    rw [hdir_eq]
    exact exists_step_lt_of_hasGradientAt_ne_zero
      (hasGradientAt_weberCost_of_one_lt_q hp1 hq_lt x ξ y) hne

/-- For `p = q = 1`, under the sharp coordinate condition
`0 < ∑ t, |desingSubgrad 1 1 x ξ y t| * (|desingSubgrad 1 1 x ξ y t| - a t)`
where `a t = singularWeightSum 1 x ξ y t`, moving along `-desingDir 1 1 x ξ y` strictly decreases
`weberCost 1 1 x ξ` for sufficiently small positive steps. -/
theorem exists_step_weberCost_desingDir_lt_one_one {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (hsharp : 0 < ∑ t : Fin d, |desingSubgrad 1 1 x ξ y t| *
      (|desingSubgrad 1 1 x ξ y t| - singularWeightSum 1 x ξ y t)) :
    ∃ lam_star > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam_star →
      weberCost 1 1 x ξ (y - lam • desingDir 1 1 x ξ y) < weberCost 1 1 x ξ y := by
  let g := desingSubgrad 1 1 x ξ y
  have hdir_eq : desingDir 1 1 x ξ y = g := by
    classical
    rw [desingDir_def, ite_eq_right_iff]
    rintro ⟨-, h1, -⟩
    exact False.elim (lt_irrefl _ h1)
  have hd : HasDerivWithinAt (fun lam : ℝ ↦ weberCost 1 1 x ξ (y - lam • g))
      (⟪g, -g⟫_ℝ + ∑ t : Fin d, singularWeightSum 1 x ξ y t * |-g t|) (Ici 0) 0 := by
    have h := hasDerivWithinAt_weberCost_one_one_Ici x ξ y (-g)
    simpa only [smul_neg, ← sub_eq_add_neg, PiLp.neg_apply] using h
  have hslope_neg : ⟪g, -g⟫_ℝ + ∑ t : Fin d, singularWeightSum 1 x ξ y t * |-g t| < 0 := by
    have hslope_eq : ⟪g, -g⟫_ℝ + ∑ t : Fin d, singularWeightSum 1 x ξ y t * |-g t| =
        -∑ t : Fin d, |g t| * (|g t| - singularWeightSum 1 x ξ y t) := by
      rw [inner_neg_right, PiLp.inner_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, abs_neg]
      rw [← abs_mul_abs_self (g t)]
      ring
    rw [hslope_eq]
    exact neg_lt_zero.2 hsharp
  rw [hdir_eq]
  exact exists_step_lt_of_hasDerivWithinAt_neg hd hslope_neg

/-- When `singularWeightSum 1 x ξ y t < |desingSubgrad 1 1 x ξ y t|` on every coordinate `t`,
`desingDir 1 1` yields strict descent for sufficiently small positive step sizes. -/
theorem exists_step_weberCost_desingDir_lt_one_one_of_forall_lt {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ singularSet x)
    (hlt : ∀ t : Fin d, singularWeightSum 1 x ξ y t < |desingSubgrad 1 1 x ξ y t|) :
    ∃ lam_star > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam_star →
      weberCost 1 1 x ξ (y - lam • desingDir 1 1 x ξ y) < weberCost 1 1 x ξ y := by
  obtain ⟨_, t₀, _⟩ := mem_singularSet_iff.1 hy
  have hsharp : 0 < ∑ t : Fin d, |desingSubgrad 1 1 x ξ y t| *
      (|desingSubgrad 1 1 x ξ y t| - singularWeightSum 1 x ξ y t) := by
    refine Finset.sum_pos (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ t₀⟩
    have ha : 0 ≤ singularWeightSum 1 x ξ y t :=
      singularWeightSum_nonneg 1 x (fun i ↦ (hξ i).le) y t
    exact mul_pos (ha.trans_lt (hlt t)) (sub_pos.2 (hlt t))
  exact exists_step_weberCost_desingDir_lt_one_one x ξ y hsharp

/-- Unconditionally for all `1 ≤ p < 2`, `1 ≤ q ≤ p`, injective data points
`x`, positive weights `ξ`, and every non-minimal singular point `y ∈ singularSet x`, moving along
`-repairedDesingDir p q x ξ y` strictly decreases `weberCost p q x ξ` for sufficiently small
positive steps. -/
theorem exists_step_weberCost_repairedDesingDir_lt {m d : ℕ} {p q : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p < 2) (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective x) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ singularSet x)
    (hmin : ¬ IsMinOn (weberCost p q x ξ) Set.univ y) :
    ∃ lam_star > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam_star →
      weberCost p q x ξ (y - lam • repairedDesingDir p q x ξ y) < weberCost p q x ξ y := by
  rcases hp1.eq_or_lt with rfl | hp_lt
  · have hq : q = 1 := le_antisymm hqp hq1
    subst hq
    let dir := repairedDesingDir 1 1 x ξ y
    have hnot_all : ¬ ∀ t : Fin d,
        |desingSubgrad 1 1 x ξ y t| ≤ singularWeightSum 1 x ξ y t := fun hall ↦
      hmin ((isMinOn_weberCost_one_one_iff x (fun i ↦ (hξ i).le) y).2 hall)
    push Not at hnot_all
    obtain ⟨t₀, ht₀⟩ := hnot_all
    have ha_nn (t : Fin d) : 0 ≤ singularWeightSum 1 x ξ y t :=
      singularWeightSum_nonneg 1 x (fun i ↦ (hξ i).le) y t
    have hdir_t₀ : dir t₀ ≠ 0 := by
      rw [repairedDesingDir_one_one_apply, ne_eq, Real.softThreshold_eq_zero_iff (ha_nn t₀)]
      exact not_le_of_gt ht₀
    have hsum_pos : 0 < ∑ t : Fin d,
        (Real.softThreshold (singularWeightSum 1 x ξ y t) (desingSubgrad 1 1 x ξ y t)) ^ 2 := by
      refine Finset.sum_pos' (fun t _ ↦ sq_nonneg _) ⟨t₀, Finset.mem_univ t₀, ?_⟩
      simpa only [dir, repairedDesingDir_one_one_apply] using sq_pos_of_ne_zero hdir_t₀
    have hd : HasDerivWithinAt (fun lam : ℝ ↦ weberCost 1 1 x ξ (y - lam • dir))
        (⟪desingSubgrad 1 1 x ξ y, -dir⟫_ℝ +
          ∑ t : Fin d, singularWeightSum 1 x ξ y t * |-dir t|) (Ici 0) 0 := by
      have h := hasDerivWithinAt_weberCost_one_one_Ici x ξ y (-dir)
      simpa only [smul_neg, ← sub_eq_add_neg, PiLp.neg_apply] using h
    have hslope_neg : ⟪desingSubgrad 1 1 x ξ y, -dir⟫_ℝ +
        ∑ t : Fin d, singularWeightSum 1 x ξ y t * |-dir t| < 0 := by
      have hslope_eq : ⟪desingSubgrad 1 1 x ξ y, -dir⟫_ℝ +
            ∑ t : Fin d, singularWeightSum 1 x ξ y t * |-dir t| =
          -∑ t : Fin d,
            (Real.softThreshold (singularWeightSum 1 x ξ y t)
              (desingSubgrad 1 1 x ξ y t)) ^ 2 := by
        rw [inner_neg_right, PiLp.inner_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, abs_neg, dir, repairedDesingDir_one_one_apply]
        rw [← mul_real_softThreshold_sub_abs (ha_nn t)]
        ring
      rw [hslope_eq]
      exact neg_lt_zero.2 hsum_pos
    exact exists_step_lt_of_hasDerivWithinAt_neg hd hslope_neg
  · rw [repairedDesingDir_eq_desingDir_of_one_lt_p hp_lt q x ξ y]
    exact exists_step_weberCost_desingDir_lt_of_one_lt_p hp_lt hp2 hq1 hqp x hinj hξ hy hmin

/-- Explicit non-collinear three-point configuration in `ℝ^2` with positive weights and a
non-minimal singular point `y` where `desingDir 1 1` strictly increases `weberCost 1 1` for every
positive step size. -/
theorem exists_counterexample_desingDir_one_one :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      Function.Injective x ∧ ¬ Collinear ℝ (Set.range x) ∧ (∀ i, 0 < ξ i) ∧
      y ∈ singularSet x ∧ ¬ IsMinOn (weberCost 1 1 x ξ) Set.univ y ∧
      ∀ lam : ℝ, 0 < lam →
        weberCost 1 1 x ξ y < weberCost 1 1 x ξ (y - lam • desingDir 1 1 x ξ y) := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    WithLp.toLp 2 fun t ↦
      if (i : ℕ) = 0 then (if (t : ℕ) = 0 then 0 else 1)
      else if (i : ℕ) = 1 then -1
      else if (t : ℕ) = 0 then 1 else -1
  let ξ : Fin 3 → ℝ := fun i ↦ if (i : ℕ) = 0 then 5 else if (i : ℕ) = 1 then 4 else 2
  let y : EuclideanSpace ℝ (Fin 2) := 0
  refine ⟨x, ξ, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (simp only [x, Fin.val_zero] at h0; norm_num at h0)
  · intro hcol
    obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (Set.range x)).1 hcol
    obtain ⟨r₀, hr₀⟩ := hv (x 0) ⟨0, rfl⟩
    obtain ⟨r₁, hr₁⟩ := hv (x 1) ⟨1, rfl⟩
    obtain ⟨r₂, hr₂⟩ := hv (x 2) ⟨2, rfl⟩
    have h10 : x 1 - x 0 = (r₁ - r₀) • v := by
      rw [hr₁, hr₀, vadd_eq_add, vadd_eq_add, sub_smul]; abel
    have h21 : x 2 - x 1 = (r₂ - r₁) • v := by
      rw [hr₂, hr₁, vadd_eq_add, vadd_eq_add, sub_smul]; abel
    have h10_1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h10
    have h21_0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h21
    have h21_1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h21
    simp only [x, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one,
      Fin.val_two] at h10_1 h21_0 h21_1
    norm_num at h10_1 h21_0 h21_1
    have hv1 : v 1 ≠ 0 := fun h ↦ by rw [h, mul_zero] at h10_1; norm_num at h10_1
    have hr12 : r₂ = r₁ := sub_eq_zero.1 (h21_1.resolve_right hv1)
    rw [hr12, sub_self, zero_mul] at h21_0
    norm_num at h21_0
  · intro i; fin_cases i <;> norm_num [ξ]
  · exact mem_singularSet_iff.2 ⟨0, 0, by simp [x, y]⟩
  · intro hmin
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun t ↦ if (t : ℕ) = 0 then 0 else -1
    have hle := isMinOn_iff.1 hmin z (mem_univ z)
    rw [weberCost_one_one_eq_sum_coords, weberCost_one_one_eq_sum_coords] at hle
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, x, ξ, y, z, PiLp.zero_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two] at hle
    norm_num at hle
  · intro lam hlam
    have hdir_eq : desingDir 1 1 x ξ y = desingSubgrad 1 1 x ξ y := by
      classical
      rw [desingDir_def, ite_eq_right_iff]
      rintro ⟨-, h1, -⟩
      exact False.elim (lt_irrefl _ h1)
    have hg0 : desingSubgrad 1 1 x ξ y 0 = 2 := by
      rw [desingSubgrad_one_one_apply]
      have hs : (singularPoints x y 0)ᶜ = ({1, 2} : Finset (Fin 3)) := by
        ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, y]
      rw [hs]; simp [ξ, x, y]; norm_num
    have hg1 : desingSubgrad 1 1 x ξ y 1 = 1 := by
      rw [desingSubgrad_one_one_apply]
      have hs : (singularPoints x y 1)ᶜ = Finset.univ := by
        ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, y]
      rw [hs, Fin.sum_univ_three]; simp [ξ, x, y]; norm_num
    have hy_val : weberCost 1 1 x ξ y = 17 := by
      rw [weberCost_one_one_eq_sum_coords]
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, x, ξ, y, PiLp.zero_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    rw [hy_val, hdir_eq, weberCost_one_one_eq_sum_coords]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hg0, hg1, x, ξ, y, PiLp.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    have ha1 : |lam| = lam := abs_of_pos hlam
    have ha2 : |-lam - 1| = lam + 1 := by
      rw [show -lam - 1 = -(lam + 1) by ring, abs_neg, abs_of_pos (by linarith)]
    have ha3 : 1 - 2 * lam ≤ |-(lam * 2) + 1| := by
      rw [show -(lam * 2) + 1 = 1 - 2 * lam by ring]; exact le_abs_self _
    have ha4 : 1 - lam ≤ |-lam + 1| := by
      rw [show -lam + 1 = 1 - lam by ring]; exact le_abs_self _
    have ha5 : |-(lam * 2) - 1| = 2 * lam + 1 := by
      rw [show -(lam * 2) - 1 = -(2 * lam + 1) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith

end SingularDescent

end Papers.arxiv_2412_15546
