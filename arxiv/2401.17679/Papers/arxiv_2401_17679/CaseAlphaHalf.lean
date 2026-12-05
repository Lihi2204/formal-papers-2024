module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.AlphaConvergents
public import Papers.arxiv_2401_17679.LowerSemicontinuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Global Minimum of the Nearest-Integer Brjuno Function ($\alpha = 1/2$)

Formalization of Subsection 5.2 of Bakhtawar–Carminati–Marmi
(`arXiv:2401.17679v2`, `BCM.tex:1078-1175`), showing that the
nearest-integer Brjuno function $B_{1/2}$ attains its unique global minimum on $(0, 1/2)$ (and hence
its global minimum on $[0, 1]$ and $\mathbb{R}$) at the silver number $\gamma = \sqrt{2} - 1$.

## Main declarations

- `exists_isMinOn_brjunoFun_half_Icc`: Step 1 (`BCM.tex:1100-1102`) —
  $C := \inf_{x \in [0, 1]} B_{1/2}(x) < \top$ is attained at some $r \in (0, 1/2)$, which is
  irrational.
- `brjunoFun_half_ge_partialSum_div_of_isMinOn`: Step 2 (`\label{P3}`, `BCM.tex:1105-1117`) —
  lower bound $B_{1/2}(r) \ge B_{1/2}^{(K)}(r) / (1 - \beta_K(r))$ for any minimizer
  $r \in (0, 1/2)$ and every $K \in \mathbb{N}$.
- `alphaOrbit_half_silverInv`, `alphaBeta_half_silverInv`,
  `brjunoFun_half_silverInv_eq_partialSum_div`: Step 3 (`\label{P4}`, `BCM.tex:1119-1131`) —
  exact formulas $B_{1/2}(\gamma) = B_{1/2}^{(K)}(\gamma) / (1 - \beta_K(\gamma))$ for all
  $K \in \mathbb{N}$.
- `silverInv_le_of_isMinOn_brjunoFun_half`: Step 4 (`\label{P5}`, `BCM.tex:1133-1152`) — every
  minimizer $r \in (0, 1/2)$ satisfies $\gamma \le r$.
- `eq_silverInv_of_isMinOn_brjunoFun_half`: Proposition 5.4 (`BCM.tex:1154-1174`) — every
  minimizer $r \in (0, 1/2)$ satisfies $r = \gamma$.
- `isMinOn_brjunoFun_half_silverInv`, `brjunoFun_half_gt_silverInv_of_ne`,
  `brjunoFun_half_ge_silverInv`: Theorem 5.3 (`\label{minima}`, `BCM.tex:1087-1088`) — $B_{1/2}$
  attains its unique global minimum on $(0, 1/2)$ at $\gamma$, and
  $B_{1/2}(\gamma) \le B_{1/2}(x)$ for all $x \in \mathbb{R}$.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`, Subsection 5.2 `\label{Ca2}`,
`BCM.tex:1078-1175`):
- Theorem 5.3 (`\label{minima}`, `BCM.tex:1087-1088`): `isMinOn_brjunoFun_half_silverInv`,
  `brjunoFun_half_gt_silverInv_of_ne`, `brjunoFun_half_min_Icc`, `brjunoFun_half_ge_silverInv`.
- Step 1 (`BCM.tex:1100-1102`): `sInf_brjunoFun_half_Icc_lt_top`,
  `exists_isMinOn_brjunoFun_half_Icc`.
- Step 2 (`\label{P3}`, `BCM.tex:1105-1117`): `one_sub_alphaBeta_half_pos`,
  `brjunoFun_half_ge_partialSum_div_of_isMinOn`.
- Step 3 (`\label{P4}`, `BCM.tex:1119-1131`): `alphaOrbit_half_silverInv`,
  `alphaBeta_half_silverInv`, `brjunoFun_half_silverInv_eq_partialSum_div`.
- Step 4 (`\label{P5}`, `BCM.tex:1133-1152`): `silverInv_le_of_isMinOn_brjunoFun_half`.
- Proposition 5.4 (`BCM.tex:1154-1174`): `eq_silverInv_of_isMinOn_brjunoFun_half`.

## Formalization notes

None in the formalized statements; the informal display at the start of the proof of Proposition 5.4
(`BCM.tex:1158`) writes $\gamma > r$ where $\gamma \ge r$ (from monotonicity of $f$ on $(2/5, 1/2)$,
`BCM.tex:1173`) is what is proved and combined with Step 4 ($r \ge \gamma$) to conclude
$r = \gamma$. Also Step 2 (`\label{P3}`, `BCM.tex:1105-1117`) omits the standing hypothesis that
$r \in (0, 1/2)$ minimizes $B_{1/2}$ from its statement while using $C = B_{1/2}(r)$ in its proof
(`BCM.tex:1115`), which is included explicitly here.
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Auxiliary Identities and Calculus Monotonicity Lemmas -/

section Helpers

private lemma irrational_silverInv : Irrational silverInv := by
  rw [silverInv_def]
  simpa [sub_eq_add_neg] using irrational_sqrt_two.add_intCast (-1)

private lemma brjunoFun_half_silverInv_ne_top : brjunoFun (1 / 2) silverInv ≠ ⊤ := by
  rw [brjunoFun_half_silverInv]
  exact ENNReal.ofReal_ne_top

private lemma isMinOn_half_Icc_of_half {r : ℝ}
    (hmin : ∀ x ∈ Icc (0 : ℝ) (1 / 2), brjunoFun (1 / 2) r ≤ brjunoFun (1 / 2) x) :
    IsMinOn (brjunoFun (1 / 2)) (Icc (0 : ℝ) 1) r := by
  intro x hx
  change brjunoFun (1 / 2) r ≤ brjunoFun (1 / 2) x
  rcases le_or_gt x (1 / 2) with hx_le | hx_gt
  · exact hmin x ⟨hx.1, hx_le⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [brjunoFun_one]; exact le_top
    · have hx'_mem : 1 - x ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have hsym : brjunoFun (1 / 2) x = brjunoFun (1 / 2) (1 - x) := by
        have h1 : brjunoFun (1 / 2) (1 - (1 - x)) = brjunoFun (1 / 2) (1 - x) :=
          brjunoFun_one_sub_of_mem_Ioo le_rfl (by norm_num) (by linarith) (by linarith)
        simpa using h1
      rw [hsym]
      exact hmin (1 - x) hx'_mem

private lemma brjunoFun_half_ne_top_of_isMinOn {r : ℝ} (_hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (hmin : IsMinOn (brjunoFun (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) r) :
    brjunoFun (1 / 2) r ≠ ⊤ := by
  have hle : brjunoFun (1 / 2) r ≤ brjunoFun (1 / 2) silverInv :=
    hmin ⟨silverInv_pos, silverInv_lt_one_half⟩
  exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr brjunoFun_half_silverInv_ne_top)).ne

private lemma irrational_of_isMinOn_half {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (hmin : IsMinOn (brjunoFun (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) r) :
    Irrational r := by
  by_contra hnot
  have hne := brjunoFun_half_ne_top_of_isMinOn hr hmin
  rw [brjunoFun_of_not_irrational hnot] at hne
  exact hne rfl

private lemma alphaGaussMap_half_of_mem_Ioo {x : ℝ} (hx0 : 2 / 5 < x) (hx1 : x < 1 / 2) :
    alphaGaussMap (1 / 2) x = 1 / x - 2 := by
  have hx_pos : 0 < x := by linarith
  rw [alphaGaussMap_of_ne_zero hx_pos.ne']
  have hinv_gt : 2 < x⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hx_pos]; linarith
  have hinv_lt : x⁻¹ < 5 / 2 := by
    rw [inv_lt_comm₀ hx_pos (by norm_num)]; linarith
  have hfl : ⌊x⁻¹ - 1 / 2 + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl, Int.cast_ofNat, abs_of_pos (by linarith), one_div]

private lemma alphaBeta_half_two_of_mem_Ioo {x : ℝ} (hx0 : 2 / 5 < x) (hx1 : x < 1 / 2) :
    alphaBeta (1 / 2) x 2 = 1 - 2 * x := by
  have hx_pos : 0 < x := by linarith
  have hmod : alphaMod (1 / 2) x = x := alphaMod_eq_self (by norm_num) hx_pos.le hx1
  rw [alphaBeta_succ, alphaBeta_succ, alphaBeta_zero, one_mul, alphaOrbit_zero, hmod,
    alphaOrbit_succ, alphaOrbit_zero, hmod, alphaGaussMap_half_of_mem_Ioo hx0 hx1]
  field_simp [hx_pos.ne']

private lemma brjunoPartialSum_half_one_div_of_mem_Ioo {x : ℝ} (hx0 : 2 / 5 < x)
    (hx1 : x < 1 / 2) :
    brjunoPartialSum (1 / 2) x 1 / (1 - alphaBeta (1 / 2) x 2) =
      -Real.log x / (2 * x) + (1 / 2) * Real.log (x / (1 - 2 * x)) := by
  have hx_pos : 0 < x := by linarith
  have h12x : 0 < 1 - 2 * x := by linarith
  have hmod : alphaMod (1 / 2) x = x := alphaMod_eq_self (by norm_num) hx_pos.le hx1
  have hA : alphaGaussMap (1 / 2) x = (1 - 2 * x) / x := by
    rw [alphaGaussMap_half_of_mem_Ioo hx0 hx1]
    field_simp [hx_pos.ne']
  have hA_pos : 0 < (1 - 2 * x) / x := div_pos h12x hx_pos
  rw [brjunoPartialSum_succ, brjunoPartialSum_zero, alphaBeta_half_two_of_mem_Ioo hx0 hx1,
    alphaBeta_succ, alphaBeta_zero, one_mul, alphaOrbit_succ, alphaOrbit_zero, hmod, hA]
  have hlog1 : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log (1 / ((1 - 2 * x) / x)) = Real.log (x / (1 - 2 * x)) := by
    rw [one_div_div]
  rw [hlog1, hlog2, show 1 - (1 - 2 * x) = 2 * x by ring]
  field_simp [hx_pos.ne']

private lemma strictAntiOn_prop5_aux :
    StrictAntiOn (fun x : ℝ ↦ -Real.log x / (1 - x)) (Ioo 0 (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / 2)) ?_ ?_
  · have hlog : ContinuousOn Real.log (Ioo 0 (1 / 2)) :=
      Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne'
    exact hlog.neg.div (continuous_const.sub continuous_id).continuousOn
      fun x hx ↦ (by linarith [hx.2] : 1 - x ≠ 0)
  · intro x hx
    rw [interior_Ioo] at hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.log t / (1 - t))
        ((-(x⁻¹) * (1 - x) - (-Real.log x) * (-1)) / (1 - x) ^ 2) x :=
      ((Real.hasDerivAt_log hx0.ne').neg).div ((hasDerivAt_id x).const_sub 1) h1x.ne'
    rw [hd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos h1x)
    have hinv_gt : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr (by linarith [hx.2])
    have hlog_lt : Real.log x⁻¹ < x⁻¹ - 1 :=
      Real.log_lt_sub_one_of_pos (inv_pos.mpr hx0) hinv_gt.ne'
    rw [Real.log_inv] at hlog_lt
    have hnum : -(x⁻¹) * (1 - x) - -Real.log x * -1 = -Real.log x - (x⁻¹ - 1) := by
      field_simp [hx0.ne']; ring
    linarith

private lemma prop6_g_pos_of_mem_Ico {x : ℝ} (hx0 : 2 / 5 ≤ x) (hx1 : x < 1 / 2) :
    0 < (1 - 2 * x) * Real.log x + 3 * x - 1 := by
  let g : ℝ → ℝ := fun t ↦ (1 - 2 * t) * Real.log t + 3 * t - 1
  have hg_mono : StrictMonoOn g (Ico (2 / 5) (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico (2 / 5) (1 / 2)) ?_ ?_
    · have hlog : ContinuousOn Real.log (Ico (2 / 5) (1 / 2)) :=
        Real.continuousOn_log.mono fun x hx ↦ (by linarith [hx.1] : (0 : ℝ) < x).ne'
      exact (((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.mul hlog).add
        (continuous_const.mul continuous_id).continuousOn).sub continuousOn_const
    · intro t ht
      rw [interior_Ico] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hd : HasDerivAt g
          ((-(2 * 1) * Real.log t + (1 - 2 * t) * t⁻¹) + 3 * 1 - 0) t :=
        ((((hasDerivAt_id t).const_mul 2).const_sub 1).mul
          (Real.hasDerivAt_log ht0.ne')).add ((hasDerivAt_id t).const_mul 3) |>.sub
          (hasDerivAt_const t 1)
      rw [hd.deriv]
      have ht_lt1 : t < 1 := by linarith [ht.2]
      have hlog_neg : Real.log t < 0 := Real.log_neg ht0 ht_lt1
      have hid : (-(2 * 1) * Real.log t + (1 - 2 * t) * t⁻¹) + 3 * 1 - 0 =
          -2 * Real.log t + t⁻¹ + 1 := by
        field_simp [ht0.ne']; ring
      have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht0
      linarith
  have hg_base : 0 < g (2 / 5) := by
    dsimp [g]
    have hlog_gt : Real.log (2 / 5 : ℝ) > -1 := by
      have hlog_five_lt : Real.log 5 < 1.609437913 :=
        Real.log_five_lt_d9.trans (by norm_num)
      have hlog_two_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith
    have h125 : (1 - 2 * (2 / 5 : ℝ)) = 1 / 5 := by norm_num
    rw [h125]
    linarith
  rcases eq_or_lt_of_le hx0 with rfl | hgt
  · exact hg_base
  · exact hg_base.trans (hg_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hgt)

private lemma strictMonoOn_prop6_aux :
    StrictMonoOn (fun x : ℝ ↦ -Real.log x / (2 * x) + (1 / 2) * Real.log (x / (1 - 2 * x)))
      (Ioo (2 / 5) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (2 / 5) (1 / 2)) ?_ ?_
  · have hlog1 : ContinuousOn Real.log (Ioo (2 / 5) (1 / 2)) :=
      Real.continuousOn_log.mono fun x hx ↦ (by linarith [hx.1] : (0 : ℝ) < x).ne'
    have hpart1 : ContinuousOn (fun x : ℝ ↦ -Real.log x / (2 * x)) (Ioo (2 / 5) (1 / 2)) :=
      hlog1.neg.div (continuous_const.mul continuous_id).continuousOn
        fun x hx ↦ (by linarith [hx.1] : 2 * x ≠ 0)
    have hquot : ContinuousOn (fun x : ℝ ↦ x / (1 - 2 * x)) (Ioo (2 / 5) (1 / 2)) :=
      continuous_id.continuousOn.div
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        fun x hx ↦ (by linarith [hx.2] : 1 - 2 * x ≠ 0)
    have hlog2 : ContinuousOn (fun x : ℝ ↦ Real.log (x / (1 - 2 * x))) (Ioo (2 / 5) (1 / 2)) :=
      Real.continuousOn_log.comp hquot fun x hx ↦
        div_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    exact hpart1.add (continuousOn_const.mul hlog2)
  · intro x hx
    rw [interior_Ioo] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h12x : 0 < 1 - 2 * x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log t / (2 * t))
        ((-(x⁻¹) * (2 * x) - (-Real.log x) * (2 * 1)) / (2 * x) ^ 2) x :=
      ((Real.hasDerivAt_log hx0.ne').neg).div ((hasDerivAt_id x).const_mul 2) (by positivity)
    have hq : HasDerivAt (fun t : ℝ ↦ t / (1 - 2 * t))
        ((1 * (1 - 2 * x) - x * (-(2 * 1))) / (1 - 2 * x) ^ 2) x :=
      (hasDerivAt_id x).div (((hasDerivAt_id x).const_mul 2).const_sub 1) h12x.ne'
    have hlogq : HasDerivAt (fun t : ℝ ↦ Real.log (t / (1 - 2 * t)))
        (((1 * (1 - 2 * x) - x * (-(2 * 1))) / (1 - 2 * x) ^ 2) / (x / (1 - 2 * x))) x :=
      hq.log (div_pos hx0 h12x).ne'
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * Real.log (t / (1 - 2 * t)))
        ((1 / 2) * (((1 * (1 - 2 * x) - x * (-(2 * 1))) / (1 - 2 * x) ^ 2) /
          (x / (1 - 2 * x)))) x :=
      hlogq.const_mul (1 / 2)
    have hd : HasDerivAt
        (fun t : ℝ ↦ -Real.log t / (2 * t) + (1 / 2) * Real.log (t / (1 - 2 * t)))
        (((-(x⁻¹) * (2 * x) - (-Real.log x) * (2 * 1)) / (2 * x) ^ 2) +
          (1 / 2) * (((1 * (1 - 2 * x) - x * (-(2 * 1))) / (1 - 2 * x) ^ 2) /
            (x / (1 - 2 * x)))) x :=
      h1.add h2
    rw [hd.deriv]
    have hrat_eq :
        (-(x⁻¹) * (2 * x) - -Real.log x * (2 * 1)) / (2 * x) ^ 2 +
          1 / 2 *
            (((1 * (1 - 2 * x) - x * -(2 * 1)) / (1 - 2 * x) ^ 2) / (x / (1 - 2 * x))) =
          ((1 - 2 * x) * Real.log x + 3 * x - 1) / (2 * x ^ 2 * (1 - 2 * x)) := by
      have hdiv_ne : x / (1 - 2 * x) ≠ 0 := (div_pos hx0 h12x).ne'
      have h12x' : 1 - x * 2 ≠ 0 := by linarith
      field_simp [hx0.ne', h12x.ne', h12x', hdiv_ne]
      ring
    rw [hrat_eq]
    exact div_pos (prop6_g_pos_of_mem_Ico hx.1.le hx.2) (by positivity)

end Helpers

/-! ### Step 1, Steps 2–4, and Proposition 5.4 (`BCM.tex:1099-1174`) -/

section Propositions

/-- **Step 1** (`BCM.tex:1099-1102`, finiteness of the infimum on $[0, 1]$):
$C := \inf_{x \in [0, 1]} B_{1/2}(x) < \top$. -/
theorem sInf_brjunoFun_half_Icc_lt_top :
    sInf (brjunoFun (1 / 2) '' Icc (0 : ℝ) 1) < ⊤ := by
  have hle : sInf (brjunoFun (1 / 2) '' Icc (0 : ℝ) 1) ≤ brjunoFun (1 / 2) silverInv :=
    sInf_le ⟨silverInv, ⟨silverInv_pos.le, silverInv_lt_one_half.le.trans (by norm_num)⟩, rfl⟩
  exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr brjunoFun_half_silverInv_ne_top)

/-- **Step 1** (`BCM.tex:1100-1102`): the infimum $C := \inf_{x \in [0, 1]} B_{1/2}(x)$ is
attained at some $r \in (0, 1/2)$, which is irrational and minimizes $B_{1/2}$ on $[0, 1]$. -/
theorem exists_isMinOn_brjunoFun_half_Icc :
    ∃ r ∈ Ioo (0 : ℝ) (1 / 2),
      brjunoFun (1 / 2) r = sInf (brjunoFun (1 / 2) '' Icc (0 : ℝ) 1) ∧
      IsMinOn (brjunoFun (1 / 2)) (Icc (0 : ℝ) 1) r ∧
      Irrational r := by
  obtain ⟨r, hr, hmin_half⟩ :=
    exists_isMinOn_brjunoFun_Ioo (1 / 2 : ℚ) (by norm_num) (by norm_num)
  norm_num at hr hmin_half
  have hmin_Icc : IsMinOn (brjunoFun (1 / 2)) (Icc (0 : ℝ) 1) r :=
    isMinOn_half_Icc_of_half fun x hx ↦ hmin_half x hx.1 hx.2
  have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans (by norm_num)⟩
  have hsInf : brjunoFun (1 / 2) r = sInf (brjunoFun (1 / 2) '' Icc (0 : ℝ) 1) := by
    apply le_antisymm
    · refine le_sInf ?_
      rintro y ⟨x, hx, rfl⟩
      exact hmin_Icc hx
    · exact sInf_le ⟨r, hr_Icc, rfl⟩
  have hmin_Ioo : IsMinOn (brjunoFun (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) r :=
    fun x hx ↦ hmin_Icc ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
  have hirr : Irrational r := irrational_of_isMinOn_half hr hmin_Ioo
  exact ⟨r, hr, hsInf, hmin_Icc, hirr⟩

/-- Auxiliary positivity: for any irrational $r \in (0, 1/2)$ and $K \in \mathbb{N}$,
$1 - \beta_K(r) > 0$ (recall `alphaBeta (1/2) r (K + 1)` denotes $\beta_K(r)$). -/
theorem one_sub_alphaBeta_half_pos {r : ℝ} (hr_irr : Irrational r) (K : ℕ) :
    0 < 1 - alphaBeta (1 / 2) r (K + 1) := by
  have hbeta_le := alphaBeta_le_silverInv_pow (α := 1 / 2) (x := r) le_rfl
    (by linarith [one_half_lt_goldenInv]) hr_irr K
  have hpow_le : silverInv ^ K ≤ (1 : ℝ) := pow_le_one₀ silverInv_pos.le
    (silverInv_lt_one_half.le.trans (by norm_num))
  have hhalf_le : (1 / 2 : ℝ) * silverInv ^ K ≤ 1 / 2 := by linarith
  linarith

/-- **Step 2** (`\label{P3}`, `BCM.tex:1105-1117`): if $r \in (0, 1/2)$ minimizes $B_{1/2}$
on $(0, 1/2)$, then for every $K \in \mathbb{N}$,
$$B_{1/2}(r) \ge \frac{B_{1/2}^{(K)}(r)}{1 - \beta_K(r)}$$
(expressed both on `.toReal` and in `ℝ≥0∞`). -/
theorem brjunoFun_half_ge_partialSum_div_of_isMinOn {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (hmin : IsMinOn (brjunoFun (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) r) (K : ℕ) :
    brjunoPartialSum (1 / 2) r K / (1 - alphaBeta (1 / 2) r (K + 1)) ≤
        (brjunoFun (1 / 2) r).toReal ∧
      ENNReal.ofReal (brjunoPartialSum (1 / 2) r K / (1 - alphaBeta (1 / 2) r (K + 1))) ≤
        brjunoFun (1 / 2) r := by
  have hirr : Irrational r := irrational_of_isMinOn_half hr hmin
  have hne_top : brjunoFun (1 / 2) r ≠ ⊤ := brjunoFun_half_ne_top_of_isMinOn hr hmin
  have heq := brjunoFun_eq_partialSum_add le_rfl (by norm_num) hirr hr.1 hr.2 K
  set y : ℝ := (alphaGaussMap (1 / 2))^[K + 1] r
  have hy_orb : y = alphaOrbit (1 / 2) r (K + 1) :=
    (alphaOrbit_eq_iterate (by norm_num) hr.1.le hr.2 (K + 1)).symm
  have hy_irr : Irrational y := by
    rw [hy_orb]; exact irrational_alphaOrbit hirr (K + 1)
  have hy_pos : 0 < y := by
    rw [hy_orb]; exact alphaOrbit_pos_of_irrational (α := 1 / 2) hirr (K + 1)
  have hy_lt : y < 1 / 2 := by
    rw [hy_orb, alphaOrbit_succ]
    have hprev_irr : Irrational (alphaOrbit (1 / 2) r K) := irrational_alphaOrbit hirr K
    exact alphaGaussMap_lt_of_irrational le_rfl hprev_irr
  have hmin_y : brjunoFun (1 / 2) r ≤ brjunoFun (1 / 2) y := hmin ⟨hy_pos, hy_lt⟩
  have hbeta_nonneg : 0 ≤ alphaBeta (1 / 2) r (K + 1) := alphaBeta_nonneg (1 / 2) r (K + 1)
  have hps_nonneg : 0 ≤ brjunoPartialSum (1 / 2) r K :=
    brjunoPartialSum_nonneg le_rfl (by norm_num) hirr K
  have h1_sub_pos : 0 < 1 - alphaBeta (1 / 2) r (K + 1) :=
    one_sub_alphaBeta_half_pos hirr K
  have hlow_enn :
      ENNReal.ofReal (brjunoPartialSum (1 / 2) r K) +
        ENNReal.ofReal (alphaBeta (1 / 2) r (K + 1)) * brjunoFun (1 / 2) r ≤
      brjunoFun (1 / 2) r := by
    calc
      ENNReal.ofReal (brjunoPartialSum (1 / 2) r K) +
          ENNReal.ofReal (alphaBeta (1 / 2) r (K + 1)) * brjunoFun (1 / 2) r ≤
        ENNReal.ofReal (brjunoPartialSum (1 / 2) r K) +
          ENNReal.ofReal (alphaBeta (1 / 2) r (K + 1)) * brjunoFun (1 / 2) y :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin_y bot_le)
      _ = brjunoFun (1 / 2) r := heq.symm
  have hlow_real :
      brjunoPartialSum (1 / 2) r K +
        alphaBeta (1 / 2) r (K + 1) * (brjunoFun (1 / 2) r).toReal ≤
      (brjunoFun (1 / 2) r).toReal := by
    have hsum_ne :
        ENNReal.ofReal (brjunoPartialSum (1 / 2) r K) +
          ENNReal.ofReal (alphaBeta (1 / 2) r (K + 1)) * brjunoFun (1 / 2) r ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top⟩
    have hto := ENNReal.toReal_mono hne_top hlow_enn
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top),
      ENNReal.toReal_ofReal hps_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hbeta_nonneg] at hto
  have hdiv_le : brjunoPartialSum (1 / 2) r K / (1 - alphaBeta (1 / 2) r (K + 1)) ≤
      (brjunoFun (1 / 2) r).toReal := by
    rw [div_le_iff₀ h1_sub_pos]
    linarith
  refine ⟨hdiv_le, ?_⟩
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal hdiv_le

/-- **Step 3** (`\label{P4}`, `BCM.tex:1119-1131`, orbit invariance at $\gamma$):
$x_n(\gamma) = \gamma$ for all $n \in \mathbb{N}$ when $\alpha = 1/2$. -/
theorem alphaOrbit_half_silverInv (n : ℕ) : alphaOrbit (1 / 2) silverInv n = silverInv := by
  induction n with
  | zero =>
    rw [alphaOrbit_zero]
    exact alphaMod_eq_self (by norm_num) silverInv_pos.le silverInv_lt_one_half
  | succ n ih =>
    rw [alphaOrbit_succ, ih]
    exact alphaGaussMap_silverInv silverInv_lt_one_half one_half_lt_goldenInv

/-- **Step 3** (`\label{P4}`, `BCM.tex:1119-1131`, orbit product at $\gamma$):
$\beta_{n-1}(\gamma) = \gamma^n$ for all $n \in \mathbb{N}$ when $\alpha = 1/2$. -/
theorem alphaBeta_half_silverInv (n : ℕ) : alphaBeta (1 / 2) silverInv n = silverInv ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [alphaBeta_succ, ih, alphaOrbit_half_silverInv, pow_succ]

/-- **Step 3** (`\label{P4}`, `BCM.tex:1119-1131`): for every $K \in \mathbb{N}$,
$$B_{1/2}(\gamma) = \frac{B_{1/2}^{(K)}(\gamma)}{1 - \beta_K(\gamma)}$$
(on `.toReal` and in `ℝ≥0∞`). -/
theorem brjunoFun_half_silverInv_eq_partialSum_div (K : ℕ) :
    (brjunoFun (1 / 2) silverInv).toReal =
        brjunoPartialSum (1 / 2) silverInv K / (1 - alphaBeta (1 / 2) silverInv (K + 1)) ∧
      brjunoFun (1 / 2) silverInv =
        ENNReal.ofReal
          (brjunoPartialSum (1 / 2) silverInv K / (1 - alphaBeta (1 / 2) silverInv (K + 1))) := by
  have heq := brjunoFun_eq_partialSum_add (α := 1 / 2) le_rfl (by norm_num)
    irrational_silverInv silverInv_pos silverInv_lt_one_half K
  have hiter : (alphaGaussMap (1 / 2))^[K + 1] silverInv = silverInv := by
    rw [← alphaOrbit_eq_iterate (by norm_num) silverInv_pos.le silverInv_lt_one_half (K + 1)]
    exact alphaOrbit_half_silverInv (K + 1)
  rw [hiter] at heq
  have h1_sub_pos : 0 < 1 - alphaBeta (1 / 2) silverInv (K + 1) :=
    one_sub_alphaBeta_half_pos irrational_silverInv K
  have hto_eq : (brjunoFun (1 / 2) silverInv).toReal =
      brjunoPartialSum (1 / 2) silverInv K +
        alphaBeta (1 / 2) silverInv (K + 1) * (brjunoFun (1 / 2) silverInv).toReal := by
    have hps_nonneg : 0 ≤ brjunoPartialSum (1 / 2) silverInv K :=
      brjunoPartialSum_nonneg le_rfl (by norm_num) irrational_silverInv K
    have hbeta_nonneg : 0 ≤ alphaBeta (1 / 2) silverInv (K + 1) :=
      alphaBeta_nonneg (1 / 2) silverInv (K + 1)
    have h := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top brjunoFun_half_silverInv_ne_top),
      ENNReal.toReal_ofReal hps_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hbeta_nonneg] at h
    exact h
  have hdiv : (brjunoFun (1 / 2) silverInv).toReal =
      brjunoPartialSum (1 / 2) silverInv K / (1 - alphaBeta (1 / 2) silverInv (K + 1)) := by
    rw [eq_div_iff h1_sub_pos.ne']
    linarith
  refine ⟨hdiv, ?_⟩
  rw [← hdiv, ENNReal.ofReal_toReal brjunoFun_half_silverInv_ne_top]

/-- **Step 4** (`\label{P5}`, `BCM.tex:1133-1152`): if $r \in (0, 1/2)$ minimizes $B_{1/2}$
on $(0, 1/2)$, then $\gamma \le r$. -/
theorem silverInv_le_of_isMinOn_brjunoFun_half {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (hmin : IsMinOn (brjunoFun (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) r) :
    silverInv ≤ r := by
  have hr_le_g : brjunoFun (1 / 2) r ≤ brjunoFun (1 / 2) silverInv :=
    hmin ⟨silverInv_pos, silverInv_lt_one_half⟩
  have hr_toReal_le : (brjunoFun (1 / 2) r).toReal ≤ (brjunoFun (1 / 2) silverInv).toReal :=
    ENNReal.toReal_mono brjunoFun_half_silverInv_ne_top hr_le_g
  have hP3 := (brjunoFun_half_ge_partialSum_div_of_isMinOn hr hmin 0).1
  have hP4 := (brjunoFun_half_silverInv_eq_partialSum_div 0).1
  have hsimp : ∀ x : ℝ, 0 < x → x < 1 / 2 →
      brjunoPartialSum (1 / 2) x 0 / (1 - alphaBeta (1 / 2) x 1) = -Real.log x / (1 - x) := by
    intro x hx0 hx1
    have hmod : alphaMod (1 / 2) x = x := alphaMod_eq_self (by norm_num) hx0.le hx1
    rw [brjunoPartialSum_zero, alphaBeta_succ, alphaBeta_zero, one_mul, alphaOrbit_zero, hmod,
      one_div, Real.log_inv]
  rw [hsimp r hr.1 hr.2] at hP3
  rw [hsimp silverInv silverInv_pos silverInv_lt_one_half] at hP4
  have hle_h : -Real.log r / (1 - r) ≤ -Real.log silverInv / (1 - silverInv) := by linarith
  by_contra hlt
  push Not at hlt
  have hgt_h : -Real.log silverInv / (1 - silverInv) < -Real.log r / (1 - r) :=
    strictAntiOn_prop5_aux hr ⟨silverInv_pos, silverInv_lt_one_half⟩ hlt
  linarith

/-- **Proposition 5.4** (`BCM.tex:1154-1174`): if $r \in (0, 1/2)$ minimizes $B_{1/2}$
on $(0, 1/2)$, then $r = \gamma$. -/
theorem eq_silverInv_of_isMinOn_brjunoFun_half {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (hmin : IsMinOn (brjunoFun (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) r) :
    r = silverInv := by
  have hge : silverInv ≤ r := silverInv_le_of_isMinOn_brjunoFun_half hr hmin
  have hr_gt_25 : 2 / 5 < r := two_fifths_lt_silverInv.trans_le hge
  have hr_le_g : brjunoFun (1 / 2) r ≤ brjunoFun (1 / 2) silverInv :=
    hmin ⟨silverInv_pos, silverInv_lt_one_half⟩
  have hr_toReal_le : (brjunoFun (1 / 2) r).toReal ≤ (brjunoFun (1 / 2) silverInv).toReal :=
    ENNReal.toReal_mono brjunoFun_half_silverInv_ne_top hr_le_g
  have hP3 := (brjunoFun_half_ge_partialSum_div_of_isMinOn hr hmin 1).1
  have hP4 := (brjunoFun_half_silverInv_eq_partialSum_div 1).1
  rw [brjunoPartialSum_half_one_div_of_mem_Ioo hr_gt_25 hr.2] at hP3
  rw [brjunoPartialSum_half_one_div_of_mem_Ioo two_fifths_lt_silverInv silverInv_lt_one_half]
    at hP4
  have hle_f :
      -Real.log r / (2 * r) + (1 / 2) * Real.log (r / (1 - 2 * r)) ≤
        -Real.log silverInv / (2 * silverInv) +
          (1 / 2) * Real.log (silverInv / (1 - 2 * silverInv)) := by
    linarith
  have hr_le : r ≤ silverInv := by
    by_contra hlt
    push Not at hlt
    have hgt_f := strictMonoOn_prop6_aux
      ⟨two_fifths_lt_silverInv, silverInv_lt_one_half⟩ ⟨hr_gt_25, hr.2⟩ hlt
    linarith
  exact le_antisymm hr_le hge

end Propositions

/-! ### Theorem 5.3 (`\label{minima}`, `BCM.tex:1087-1088`): Global Minimum of $B_{1/2}$ -/

section MainTheorem

/-- **Theorem 5.3** (`\label{minima}`, `BCM.tex:1087-1088`, global minimum on $(0, 1/2)$):
$B_{1/2}(\gamma) \le B_{1/2}(x)$ for all $x \in (0, 1/2)$. -/
theorem isMinOn_brjunoFun_half_silverInv :
    IsMinOn (brjunoFun (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) silverInv := by
  obtain ⟨r, hr, _, hmin_Icc, _⟩ := exists_isMinOn_brjunoFun_half_Icc
  have hmin_Ioo : IsMinOn (brjunoFun (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) r :=
    fun x hx ↦ hmin_Icc ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
  have hr_eq : r = silverInv := eq_silverInv_of_isMinOn_brjunoFun_half hr hmin_Ioo
  rwa [hr_eq] at hmin_Ioo

/-- **Theorem 5.3** (`\label{minima}`, `BCM.tex:1087-1088`, strict uniqueness on $(0, 1/2)$):
for all $x \in (0, 1/2)$ with $x \neq \gamma$, $B_{1/2}(\gamma) < B_{1/2}(x)$. -/
theorem brjunoFun_half_gt_silverInv_of_ne {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2))
    (hne : x ≠ silverInv) :
    brjunoFun (1 / 2) silverInv < brjunoFun (1 / 2) x := by
  refine lt_of_le_of_ne (isMinOn_brjunoFun_half_silverInv hx) fun heq ↦ hne ?_
  have hmin_x : IsMinOn (brjunoFun (1 / 2)) (Ioo (0 : ℝ) (1 / 2)) x := fun y hy ↦ by
    rw [← heq]
    exact isMinOn_brjunoFun_half_silverInv hy
  exact eq_silverInv_of_isMinOn_brjunoFun_half hx hmin_x

/-- **Theorem 5.3** (`\label{minima}`, `BCM.tex:1087-1088`, global minimum on $[0, 1]$):
$B_{1/2}(\gamma) \le B_{1/2}(x)$ for all $x \in [0, 1]$. -/
theorem brjunoFun_half_min_Icc :
    ∀ x ∈ Icc (0 : ℝ) 1, brjunoFun (1 / 2) silverInv ≤ brjunoFun (1 / 2) x := by
  refine isMinOn_half_Icc_of_half fun x hx ↦ ?_
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [brjunoFun_zero]; exact le_top
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, brjunoFun_rat]; exact le_top
    · exact isMinOn_brjunoFun_half_silverInv ⟨hx0, hx1⟩

/-- **Theorem 5.3** (`\label{minima}`, `BCM.tex:1087-1088`, global minimum on $\mathbb{R}$):
$B_{1/2}(\gamma) \le B_{1/2}(x)$ for all $x \in \mathbb{R}$. -/
theorem brjunoFun_half_ge_silverInv (x : ℝ) :
    brjunoFun (1 / 2) silverInv ≤ brjunoFun (1 / 2) x := by
  have hmod_eq : alphaMod 1 x = x - (⌊x⌋ : ℝ) := by
    rw [alphaMod_of_ge_half (by norm_num)]
    have hfl : ⌊x - 1 + 1⌋ = ⌊x⌋ := by ring_nf
    rw [hfl, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  have hper : brjunoFun (1 / 2) (alphaMod 1 x) = brjunoFun (1 / 2) x := by
    have h1 := brjunoFun_add_intCast (1 / 2) (alphaMod 1 x) ⌊x⌋
    nth_rw 1 [hmod_eq] at h1
    rw [sub_add_cancel] at h1
    exact h1.symm
  rw [← hper]
  exact brjunoFun_half_min_Icc (alphaMod 1 x) (alphaMod_mem_Icc (by norm_num) x)

end MainTheorem

end Papers.arxiv_2401_17679
