module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import PaperLib.Analysis.PDE.WeylChamber.Comparability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2401_03957.DihedralThreeLargeSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Large-Argument Case (A) Estimates and Boundary Discontinuity for $I_2(3)$

Develops the coordinate diffeomorphism $\Phi(s, T, U) = (s, 2 T / (1 - s), 2 U / (1 + s))$,
boundary limits of $S^*(s, T, U)$, counterexamples refuting `\eqref{big2}` at $s = -1$ and the
continuous-extension claim for $P^*$ on $\overline{\mathcal{R}^*}$, boundary positivity of
$G_s(T) = \partial_U S^*(s, T, 0)$, and uniform two-sided comparability
$G(s, X, Y) \simeq (1 - s^2) X Y$ on `dihedralThreeLargeCaseA`.

## Main declarations

* `Papers.«arxiv-2401.03957».dihedralThreePhiStar`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeRegionStar`,
  `Papers.«arxiv-2401.03957».dihedralThreePhiStar_mem_regionA_iff`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeSStar`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargePStar`,
  `Papers.«arxiv-2401.03957».tendsto_dihedralThreeLargeSStar_one`,
  `Papers.«arxiv-2401.03957».tendsto_dihedralThreeLargeSStar_neg_one`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeSStar_neg_one_limit_ne`,
  `Papers.«arxiv-2401.03957».not_exists_continuousOn_closure_dihedralThreeLargePStar`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeGs`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeGs_pos`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeLargeSStar`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeLargePStar`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeLargeP`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeLargeS`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeG_caseA`.

## Source correspondence & errata (`arXiv:2401.03957v1`)

* Section 5.2 (`\label{ssec:second}`), Case (A), `\eqref{A3}`–`\eqref{A5}`, and `\eqref{big2}`.
* `\eqref{big2}` (line 1219) writes $S^*(\pm 1, T, U) = (1 - e^{\mp T})(1 - e^{\mp U})$, which at
  $s = -1$ gives $(1 - e^T)(1 - e^U)$ rather than $(1 - e^{-T})(1 - e^{-U})$
  (`tendsto_dihedralThreeLargeSStar_neg_one`, `dihedralThreeLargeSStar_neg_one_limit_ne`).
* Line 1234 claims $P^*$ extends continuously to $\overline{\mathcal{R}^*}$, refuted along rays
  $q_c(s) = (s, c(1 - s), 1/2)$ (`not_exists_continuousOn_closure_dihedralThreeLargePStar`);
  `\eqref{A3}` ($P^* \simeq 1$) holds unconditionally
  (`isUniformlyComparableOn_dihedralThreeLargePStar`).
-/

@[expose] public section

namespace Papers.arxiv_2401_03957

open WeylChamber

section CaseACoordinatesAndBounds

/-- Coordinate diffeomorphism $\Phi(s, T, U) = (s, 2 T / (1 - s), 2 U / (1 + s))$ on $|s| < 1$. -/
noncomputable def dihedralThreePhiStar (s T U : ℝ) : ℝ × ℝ × ℝ :=
  (s, 2 * T / (1 - s), 2 * U / (1 + s))

theorem dihedralThreePhiStar_def (s T U : ℝ) :
    dihedralThreePhiStar s T U = (s, 2 * T / (1 - s), 2 * U / (1 + s)) := rfl

/-- Transformed domain $\mathcal{R}^* = \Phi^{-1}(\mathcal{R})$ in $(s, T, U)$ coordinates. -/
def dihedralThreeLargeRegionStar : Set (ℝ × ℝ × ℝ) :=
  {q | |q.1| < 1 ∧ 0 < q.2.1 ∧ q.2.1 < 1 ∧ 0 < q.2.2 ∧ q.2.2 < 1 ∧
    1 ≤ q.2.1 / (1 - q.1) + q.2.2 / (1 + q.1)}

theorem dihedralThreeLargeRegionStar_def : dihedralThreeLargeRegionStar =
    {q : ℝ × ℝ × ℝ | |q.1| < 1 ∧ 0 < q.2.1 ∧ q.2.1 < 1 ∧ 0 < q.2.2 ∧ q.2.2 < 1 ∧
      1 ≤ q.2.1 / (1 - q.1) + q.2.2 / (1 + q.1)} := rfl

@[simp, grind =] theorem mem_dihedralThreeLargeRegionStar_iff {q : ℝ × ℝ × ℝ} :
    q ∈ dihedralThreeLargeRegionStar ↔
      |q.1| < 1 ∧ 0 < q.2.1 ∧ q.2.1 < 1 ∧ 0 < q.2.2 ∧ q.2.2 < 1 ∧
        1 ≤ q.2.1 / (1 - q.1) + q.2.2 / (1 + q.1) := Iff.rfl

/-- Pullback equivalence: $\Phi(s, T, U) \in \mathcal{R}$ iff $(s, T, U) \in \mathcal{R}^*$. -/
theorem dihedralThreePhiStar_mem_regionA_iff {s T U : ℝ} :
    dihedralThreePhiStar s T U ∈ dihedralThreeLargeRegionA ↔
      (s, T, U) ∈ dihedralThreeLargeRegionStar := by
  simp only [dihedralThreePhiStar_def, mem_dihedralThreeLargeRegionA_iff,
    mem_dihedralThreeLargeRegionStar_iff]
  constructor
  · rintro ⟨hs, hX, hY, hXY, hT, hU⟩
    obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
    have h1s : 0 < 1 - s := by linarith
    have h1ps : 0 < 1 + s := by linarith
    rw [show (1 - s) / 2 * (2 * T / (1 - s)) = T by field_simp] at hT
    rw [show (1 + s) / 2 * (2 * U / (1 + s)) = U by field_simp] at hU
    rw [show 2 * T / (1 - s) + 2 * U / (1 + s) = 2 * (T / (1 - s) + U / (1 + s)) by ring] at hXY
    exact ⟨hs, by linarith [(div_pos_iff_of_pos_right h1s).mp hX], hT,
      by linarith [(div_pos_iff_of_pos_right h1ps).mp hY], hU, by linarith⟩
  · rintro ⟨hs, hT0, hT1, hU0, hU1, hTU⟩
    obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
    have h1s : 0 < 1 - s := by linarith
    have h1ps : 0 < 1 + s := by linarith
    refine ⟨hs, by positivity, by positivity, by linarith [show 2 * T / (1 - s) +
      2 * U / (1 + s) = 2 * (T / (1 - s) + U / (1 + s)) by ring], ?_, ?_⟩
    · rwa [show (1 - s) / 2 * (2 * T / (1 - s)) = T by field_simp]
    · rwa [show (1 + s) / 2 * (2 * U / (1 + s)) = U by field_simp]

/-- Rescaled numerator $S^*(s, T, U)$ in $(s, T, U)$ coordinates. -/
noncomputable def dihedralThreeLargeSStar (s T U : ℝ) : ℝ :=
  1 - Real.exp (-(2 * T / (1 - s)) - 2 * U / (1 + s)) -
    Real.exp (-T) * (1 - Real.exp (-(2 * U / (1 + s)))) -
    Real.exp (-U) * (1 - Real.exp (-(2 * T / (1 - s))))

theorem dihedralThreeLargeSStar_def (s T U : ℝ) : dihedralThreeLargeSStar s T U =
    1 - Real.exp (-(2 * T / (1 - s)) - 2 * U / (1 + s)) -
      Real.exp (-T) * (1 - Real.exp (-(2 * U / (1 + s)))) -
      Real.exp (-U) * (1 - Real.exp (-(2 * T / (1 - s)))) := rfl

/-- On $|s| < 1$, $S^*(s, T, U) = S(\Phi(s, T, U))$. -/
theorem dihedralThreeLargeSStar_eq_comp {s : ℝ} (hs : |s| < 1) (T U : ℝ) :
    dihedralThreeLargeSStar s T U =
      dihedralThreeLargeS s (2 * T / (1 - s)) (2 * U / (1 + s)) := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 1 - s ≠ 0 := by linarith
  have h1ps : 1 + s ≠ 0 := by linarith
  rw [dihedralThreeLargeSStar_def, dihedralThreeLargeS_def,
    show -(1 - s) / 2 * (2 * T / (1 - s)) = -T by field_simp,
    show -(1 + s) / 2 * (2 * U / (1 + s)) = -U by field_simp,
    show -(2 * T / (1 - s) + 2 * U / (1 + s)) = -(2 * T / (1 - s)) - 2 * U / (1 + s) by ring]

/-- Difference-of-products decomposition for $S^*(s, T, U)$. -/
theorem dihedralThreeLargeSStar_sub_eq (s T U : ℝ) : dihedralThreeLargeSStar s T U =
    (1 - Real.exp (-T)) * (1 - Real.exp (-U)) -
      (Real.exp (-T) - Real.exp (-(2 * T / (1 - s)))) *
        (Real.exp (-U) - Real.exp (-(2 * U / (1 + s)))) := by
  rw [dihedralThreeLargeSStar_def,
    show -(2 * T / (1 - s)) - 2 * U / (1 + s) = -(2 * T / (1 - s)) + -(2 * U / (1 + s)) by ring,
    Real.exp_add]; ring

/-- Transformed series factor $P^* = P \circ \Phi$ on $\mathbb{R}^3$. -/
noncomputable def dihedralThreeLargePStar (q : ℝ × ℝ × ℝ) : ℝ :=
  let p := dihedralThreePhiStar q.1 q.2.1 q.2.2
  dihedralThreeLargeP p.1 p.2.1 p.2.2

theorem dihedralThreeLargePStar_def (q : ℝ × ℝ × ℝ) : dihedralThreeLargePStar q =
    dihedralThreeLargeP q.1 (2 * q.2.1 / (1 - q.1)) (2 * q.2.2 / (1 + q.1)) := rfl

/-- Factorization $S^*(s, T, U) = 4 T U P^*(s, T, U)$ for $|s| < 1$. -/
theorem dihedralThreeLargeSStar_eq {s : ℝ} (hs : |s| < 1) (T U : ℝ) :
    dihedralThreeLargeSStar s T U = 4 * T * U * dihedralThreeLargePStar (s, T, U) := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 1 - s ≠ 0 := by linarith
  have h1ps : 1 + s ≠ 0 := by linarith
  rw [dihedralThreeLargeSStar_eq_comp hs, dihedralThreeLargeS_eq, dihedralThreeLargePStar_def]
  congr 1; field_simp; ring

/-- Boundary limit at $s = 1$: $\lim_{s \to 1^-} S^*(s, T, U) = (1 - e^{-T})(1 - e^{-U})$. -/
theorem tendsto_dihedralThreeLargeSStar_one {T : ℝ} (hT : 0 ≤ T) (U : ℝ) :
    Filter.Tendsto (fun s ↦ dihedralThreeLargeSStar s T U)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 - Real.exp (-T)) * (1 - Real.exp (-U)))) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp [dihedralThreeLargeSStar_sub_eq]
  · simp_rw [dihedralThreeLargeSStar_sub_eq]
    have hsub : Filter.Tendsto (fun s : ℝ ↦ 1 - s)
        (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,
        eventually_nhdsWithin_of_forall fun _ hs ↦
          Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hs))⟩
      have hc : ContinuousAt (fun s : ℝ ↦ 1 - s) 1 := continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hexpA : Filter.Tendsto (fun s : ℝ ↦ Real.exp (-(2 * T / (1 - s))))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      simp_rw [div_eq_mul_inv]
      exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hsub)))
    have hexpB : Filter.Tendsto (fun s : ℝ ↦ Real.exp (-U) - Real.exp (-(2 * U / (1 + s))))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ Real.exp (-U) - Real.exp (-(2 * U / (1 + s)))) 1 :=
        continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).neg)
      simpa [show (1 : ℝ) + 1 = 2 by norm_num, mul_div_cancel_left₀ U two_ne_zero] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 - Real.exp (-T)) * (1 - Real.exp (-U)))).sub
        (((tendsto_const_nhds (x := Real.exp (-T))).sub hexpA).mul hexpB)

/-- Boundary limit at $s = -1$: $\lim_{s \to (-1)^+} S^*(s, T, U) = (1 - e^{-T})(1 - e^{-U})$. -/
theorem tendsto_dihedralThreeLargeSStar_neg_one (T : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    Filter.Tendsto (fun s ↦ dihedralThreeLargeSStar s T U)
      (nhdsWithin (-1) (Set.Ioi (-1))) (nhds ((1 - Real.exp (-T)) * (1 - Real.exp (-U)))) := by
  have hsymm : (fun s ↦ dihedralThreeLargeSStar s T U) =
      (fun s ↦ dihedralThreeLargeSStar s U T) ∘ (fun s ↦ -s) := by
    funext s; dsimp only [Function.comp_apply]; simp only [dihedralThreeLargeSStar_sub_eq]
    rw [show 1 - -s = 1 + s by ring, show 1 + -s = 1 - s by ring]; ring
  have hneg : Filter.Tendsto (fun s : ℝ ↦ -s)
      (nhdsWithin (-1) (Set.Ioi (-1))) (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun _ hs ↦ Set.mem_Iio.mpr (by linarith [Set.mem_Ioi.mp hs])⟩
    have hc : ContinuousAt (fun s : ℝ ↦ -s) (-1) := continuousAt_id.neg
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [hsymm, mul_comm (1 - Real.exp (-T))]
  exact (tendsto_dihedralThreeLargeSStar_one hU T).comp hneg

/-- Counterexample at $T = U = 1 / 2$: $(1 - e^{-1/2})^2 \ne (1 - e^{1/2})^2$. -/
theorem dihedralThreeLargeSStar_neg_one_limit_ne :
    (1 - Real.exp (-(1 / 2 : ℝ))) * (1 - Real.exp (-(1 / 2 : ℝ))) ≠
      (1 - Real.exp (1 / 2 : ℝ)) * (1 - Real.exp (1 / 2 : ℝ)) := by
  have hpos : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have he : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he1 : 1 < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.mpr zero_lt_one
  intro heq; have hpos2 := mul_pos hpos hpos
  nlinarith [show 1 - Real.exp (1 / 2 : ℝ) =
    -Real.exp (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2 : ℝ))) by linarith]

/-- For $c \ge 1$ and $s \in (1 - 1 / (2 c), 1)$, $(s, c (1 - s), 1 / 2) \in \mathcal{R}^*$. -/
theorem mem_dihedralThreeLargeRegionStar_ray {c s : ℝ} (hc : 1 ≤ c)
    (hs : s ∈ Set.Ioo (1 - 1 / (2 * c)) 1) :
    (s, c * (1 - s), (1 : ℝ) / 2) ∈ dihedralThreeLargeRegionStar := by
  obtain ⟨hs_lo, hs_hi⟩ := hs
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have h1s : 0 < 1 - s := sub_pos.mpr hs_hi
  have h2c : 1 / (2 * c) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have hT_lt : c * (1 - s) < 1 := by
    have hm := mul_lt_mul_of_pos_left (by linarith : 1 - s < 1 / (2 * c)) hc0
    rw [show c * (1 / (2 * c)) = 1 / 2 by field_simp] at hm; linarith
  rw [mem_dihedralThreeLargeRegionStar_iff]
  refine ⟨abs_lt.mpr ⟨by linarith, hs_hi⟩, mul_pos hc0 h1s, hT_lt, by norm_num, by norm_num, ?_⟩
  have hdiv : c * (1 - s) / (1 - s) = c := mul_div_cancel_right₀ c h1s.ne'
  have hposU : 0 < ((1 : ℝ) / 2) / (1 + s) := div_pos (by norm_num) (by linarith)
  linarith

/-- The boundary point $(1, 0, 1 / 2)$ lies in `closure dihedralThreeLargeRegionStar`. -/
theorem mem_closure_dihedralThreeLargeRegionStar_boundary :
    ((1 : ℝ), (0 : ℝ), (1 : ℝ) / 2) ∈ closure dihedralThreeLargeRegionStar := by
  let seq : ℕ → ℝ × ℝ × ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 5), 1 / ((n : ℝ) + 5), 1 / 2)
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 5)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 5 tendsto_natCast_atTop_atTop)
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 5)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  refine mem_closure_of_tendsto (h1.prodMk_nhds (hinv.prodMk_nhds tendsto_const_nhds))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hn : (0 : ℝ) < (n : ℝ) + 5 := by positivity
  have h1' : 1 / ((n : ℝ) + 5) < 1 / (2 * (1 : ℝ)) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hmem := mem_dihedralThreeLargeRegionStar_ray (c := 1)
    (s := 1 - 1 / ((n : ℝ) + 5)) le_rfl ⟨by linarith, by linarith [one_div_pos.mpr hn]⟩
  simpa [seq] using hmem

/-- Directional limit of `dihedralThreeLargePStar` along $q_c(s) = (s, c (1 - s), 1 / 2)$ as
$s \to 1^-$. -/
theorem tendsto_dihedralThreeLargePStar_ray {c : ℝ} (hc : 1 ≤ c) :
    Filter.Tendsto (fun s ↦ dihedralThreeLargePStar (s, c * (1 - s), 1 / 2))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((1 - Real.exp (-1 / 2)) / 2 -
        Real.exp (-1 / 2) * (1 - Real.exp (-2 * c)) / (8 * c))) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  let h : ℝ → ℝ := fun s ↦ 1 - Real.exp (-(2 * c) - 1 / (1 + s)) -
      Real.exp (-(c * (1 - s))) * (1 - Real.exp (-(1 / (1 + s)))) -
      Real.exp (-(1 / 2 : ℝ)) * (1 - Real.exp (-(2 * c)))
  have hh1 : h 1 = 0 := by
    dsimp only [h]
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
      show -(2 * c) - 1 / (2 : ℝ) = -(2 * c) + -(1 / 2 : ℝ) by ring, Real.exp_add]; ring
  have hd_inv : HasDerivAt (fun s : ℝ ↦ -(1 / (1 + s))) (1 / 4) 1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 1 :=
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id' 1)).congr_deriv (by ring)
    exact ((h1.inv (by norm_num)).neg.congr_deriv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [one_div])
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * c) - 1 / (1 + s)))
      (Real.exp (-(2 * c) - 1 / 2) * (1 / 4)) 1 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num, sub_eq_add_neg] using
      (((hasDerivAt_const (1 : ℝ) (-(2 * c))).fun_add hd_inv).congr_deriv (by ring)).exp
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(c * (1 - s)))) c 1 := by
    simpa using ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub
      (hasDerivAt_id' 1)).const_mul c).neg.congr_deriv (by ring)).exp
  have hdh : HasDerivAt h (-c * (1 - Real.exp (-(1 / 2 : ℝ))) +
      Real.exp (-(1 / 2 : ℝ)) * (1 - Real.exp (-(2 * c))) / 4) 1 := by
    have hd3 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-(1 / (1 + s))))
        (-(Real.exp (-(1 / 2 : ℝ)) * (1 / 4))) 1 := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
        (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub hd_inv.exp
    have hprod := hd2.fun_mul hd3
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul,
      show (1 : ℝ) + 1 = 2 by norm_num] at hprod
    refine ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub hd1).fun_sub hprod).fun_sub
      (hasDerivAt_const (1 : ℝ)
        (Real.exp (-(1 / 2 : ℝ)) * (1 - Real.exp (-(2 * c)))))).congr_deriv ?_
    rw [show -(2 * c) - (1 : ℝ) / 2 = -(2 * c) + -(1 / 2 : ℝ) by ring, Real.exp_add]; ring
  have hslope : Filter.Tendsto (fun s ↦ (-1 / (2 * c)) * ((h s - h 1) / (s - 1)))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((1 - Real.exp (-1 / 2)) / 2 -
        Real.exp (-1 / 2) * (1 - Real.exp (-2 * c)) / (8 * c))) := by
    have hm := (tendsto_const_nhds (x := -1 / (2 * c))).mul (hdh.tendsto_slope.mono_left
      (nhdsWithin_mono 1 fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Iio.mp hx).ne))
    simp only [slope_def_field] at hm
    rwa [show (-1 / (2 * c)) * (-c * (1 - Real.exp (-(1 / 2 : ℝ))) +
        Real.exp (-(1 / 2 : ℝ)) * (1 - Real.exp (-(2 * c))) / 4) =
      (1 - Real.exp (-1 / 2)) / 2 - Real.exp (-1 / 2) * (1 - Real.exp (-2 * c)) / (8 * c) by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, show -2 * c = -(2 * c) by ring]
        field_simp; ring] at hm
  refine hslope.congr' ?_
  filter_upwards [mem_nhdsWithin.mpr ⟨Set.Ioi (-1), isOpen_Ioi, by norm_num, fun _ hs ↦ hs⟩]
    with s ⟨hs_lo, hs_hi⟩
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs_hi).ne'
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_hi.ne
  have hS := dihedralThreeLargeSStar_eq (abs_lt.mpr ⟨hs_lo, hs_hi⟩) (c * (1 - s)) (1 / 2)
  have hSc : dihedralThreeLargeSStar s (c * (1 - s)) (1 / 2) = h s := by
    rw [dihedralThreeLargeSStar_def]; dsimp only [h]
    rw [show 2 * (c * (1 - s)) / (1 - s) = 2 * c by field_simp,
      show 2 * ((1 : ℝ) / 2) / (1 + s) = 1 / (1 + s) by ring]
  rw [hSc, show 4 * (c * (1 - s)) * (1 / 2 : ℝ) = -2 * c * (s - 1) by ring] at hS
  rw [hh1, sub_zero, hS]; field_simp

/-- `dihedralThreeLargePStar` admits no continuous extension to
`closure dihedralThreeLargeRegionStar`. -/
theorem not_exists_continuousOn_closure_dihedralThreeLargePStar :
    ¬ ∃ F : ℝ × ℝ × ℝ → ℝ, ContinuousOn F (closure dihedralThreeLargeRegionStar) ∧
      Set.EqOn F dihedralThreeLargePStar dihedralThreeLargeRegionStar := by
  rintro ⟨F, hFcont, hFeq⟩
  let sSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 5)
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 5)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 5 tendsto_natCast_atTop_atTop)
  have hs_tend : Filter.Tendsto sSeq Filter.atTop (nhdsWithin 1 (Set.Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [sSeq] using tendsto_const_nhds.sub hinv,
      Filter.Eventually.of_forall fun n ↦ Set.mem_Iio.mpr (by
        dsimp only [sSeq]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 5)])⟩
  have hlim : ∀ c : ℝ, 1 ≤ c → c ≤ 2 →
      F (1, 0, 1 / 2) = (1 - Real.exp (-1 / 2)) / 2 -
        Real.exp (-1 / 2) * (1 - Real.exp (-2 * c)) / (8 * c) := fun c hc1 hc2 ↦ by
    let qSeq : ℕ → ℝ × ℝ × ℝ := fun n ↦ (sSeq n, c * (1 - sSeq n), 1 / 2)
    have hmem : ∀ n, qSeq n ∈ dihedralThreeLargeRegionStar := fun n ↦
      mem_dihedralThreeLargeRegionStar_ray hc1
        ⟨by dsimp only [sSeq]
            have hlt : 1 / ((n : ℝ) + 5) < 1 / (2 * c) :=
              one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            linarith,
          by dsimp only [sSeq]
             linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 5)]⟩
    have hq_tend : Filter.Tendsto qSeq Filter.atTop
        (nhdsWithin (1, 0, 1 / 2) (closure dihedralThreeLargeRegionStar)) :=
      tendsto_nhdsWithin_iff.mpr ⟨Filter.Tendsto.prodMk_nhds
          (by simpa [sSeq] using tendsto_const_nhds.sub hinv)
          (Filter.Tendsto.prodMk_nhds
            ((by simpa using tendsto_const_nhds.mul hinv :
                Filter.Tendsto (fun n : ℕ ↦ c * (1 / ((n : ℝ) + 5))) Filter.atTop (nhds 0)).congr
              fun n ↦ by dsimp only [sSeq]; ring) tendsto_const_nhds),
        Filter.Eventually.of_forall fun n ↦ subset_closure (hmem n)⟩
    have hFa := (hFcont (1, 0, 1 / 2) mem_closure_dihedralThreeLargeRegionStar_boundary).tendsto
    exact tendsto_nhds_unique (hFa.comp hq_tend)
      (((tendsto_dihedralThreeLargePStar_ray hc1).comp hs_tend).congr fun n ↦ (hFeq (hmem n)).symm)
  have h1 := hlim 1 le_rfl (by norm_num)
  have h2 := hlim 2 (by norm_num) le_rfl
  have hanti := strictAntiOn_dihedralThreeExpNegQuot (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (4 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
  simp only [dihedralThreeExpNegQuot_def] at hanti
  have hmul := mul_lt_mul_of_pos_left (by linarith : (1 - Real.exp (-4)) / 16 <
    (1 - Real.exp (-2)) / 8) (Real.exp_pos (-1 / 2 : ℝ))
  rw [show -2 * (1 : ℝ) = -2 by norm_num, show (8 : ℝ) * 1 = 8 by norm_num] at h1
  rw [show -2 * (2 : ℝ) = -4 by norm_num, show (8 : ℝ) * 2 = 16 by norm_num] at h2
  rw [mul_div_assoc', mul_div_assoc'] at hmul; linarith

/-- Boundary derivative profile $G_s(T)$ of $U \mapsto S^*(s, T, U)$ at $U = 0$. -/
noncomputable def dihedralThreeLargeGs (s T : ℝ) : ℝ :=
  (1 - s) / (1 + s) * Real.exp (-(2 * T / (1 - s))) + 1 - 2 / (1 + s) * Real.exp (-T)

theorem dihedralThreeLargeGs_def (s T : ℝ) : dihedralThreeLargeGs s T =
    (1 - s) / (1 + s) * Real.exp (-(2 * T / (1 - s))) + 1 - 2 / (1 + s) * Real.exp (-T) := rfl

/-- At $U = 0$, $\partial_U S^*(s, T, 0) = G_s(T)$ for $|s| < 1$. -/
theorem hasDerivAt_dihedralThreeLargeSStar_U_zero {s : ℝ} (hs : |s| < 1) (T : ℝ) :
    HasDerivAt (fun U ↦ dihedralThreeLargeSStar s T U) (dihedralThreeLargeGs s T) 0 := by
  have h1ps : 1 + s ≠ 0 := by linarith [(abs_lt.mp hs).1]
  have hd1 : HasDerivAt (fun U : ℝ ↦ 1 - Real.exp (-U)) 1 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_neg (0 : ℝ)).exp)
  have hd2 : HasDerivAt (fun U : ℝ ↦ Real.exp (-U) - Real.exp (-(2 * U / (1 + s))))
      (-1 + 2 / (1 + s)) 0 := by
    have hlin : HasDerivAt (fun U : ℝ ↦ -(2 * U / (1 + s))) (-(2 / (1 + s))) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).div_const (1 + s)).neg).congr_deriv (by ring)
    have hsub := ((hasDerivAt_neg (0 : ℝ)).exp).fun_sub hlin.exp
    simp only [neg_zero, mul_zero, zero_div, Real.exp_zero] at hsub
    exact hsub.congr_deriv (by ring)
  rw [show (fun U ↦ dihedralThreeLargeSStar s T U) = fun U ↦
      (1 - Real.exp (-T)) * (1 - Real.exp (-U)) -
        (Real.exp (-T) - Real.exp (-(2 * T / (1 - s)))) *
          (Real.exp (-U) - Real.exp (-(2 * U / (1 + s)))) from
    funext (dihedralThreeLargeSStar_sub_eq s T)]
  refine ((hd1.const_mul (1 - Real.exp (-T))).fun_sub
    (hd2.const_mul (Real.exp (-T) - Real.exp (-(2 * T / (1 - s)))))).congr_deriv ?_
  rw [dihedralThreeLargeGs_def]; field_simp; ring

/-- Simple-zero positivity: $0 < G_s(T)$ for $|s| < 1$ and $T > 0$. -/
theorem dihedralThreeLargeGs_pos {s T : ℝ} (hs : |s| < 1) (hT : 0 < T) :
    0 < dihedralThreeLargeGs s T := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hd : ∀ x : ℝ, HasDerivAt (dihedralThreeLargeGs s)
      (2 / (1 + s) * (Real.exp (-x) - Real.exp (-(2 * x / (1 - s))))) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(2 * t / (1 - s))) (-(2 / (1 - s))) x :=
      ((((hasDerivAt_id' x).const_mul 2).div_const (1 - s)).neg).congr_deriv (by ring)
    rw [show dihedralThreeLargeGs s = fun t ↦
        (1 - s) / (1 + s) * Real.exp (-(2 * t / (1 - s))) + 1 - 2 / (1 + s) * Real.exp (-t) from
      funext (dihedralThreeLargeGs_def s)]
    refine (((hlin.exp.const_mul ((1 - s) / (1 + s))).fun_add
      (hasDerivAt_const x (1 : ℝ))).fun_sub
      (((hasDerivAt_neg x).exp).const_mul (2 / (1 + s)))).congr_deriv ?_
    field_simp; ring
  have hmono : StrictMonoOn (dihedralThreeLargeGs s) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hd x).deriv]
        have hx0 : 0 < x := hx
        have hlt : x < 2 * x / (1 - s) := by rw [lt_div_iff₀ h1s]; nlinarith
        exact mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have h0 : dihedralThreeLargeGs s 0 = 0 := by
    rw [dihedralThreeLargeGs_def]; simp; field_simp; ring
  simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT.le) hT

private lemma dihedralThreeLargeSStar_factor {s T U : ℝ} (hs : |s| < 1) (hT : 0 < T)
    (hU : 0 < U) : dihedralThreeLargeSStar s T U =
      (1 - Real.exp (-T)) * (1 - Real.exp (-U)) *
        (1 - (dihedralThreeExpNegQuot ((1 + s) / (1 - s) * T) /
            dihedralThreeExpPosQuot T) *
          (dihedralThreeExpNegQuot ((1 - s) / (1 + s) * U) /
            dihedralThreeExpPosQuot U)) := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have h1s_ne : 1 - s ≠ 0 := h1s.ne'
  have h1ps_ne : 1 + s ≠ 0 := h1ps.ne'
  have hdiff : ∀ x α : ℝ, 0 < x → 0 < α →
      Real.exp (-x) - Real.exp (-((1 + α) * x)) =
        α * (1 - Real.exp (-x)) *
          (dihedralThreeExpNegQuot (α * x) / dihedralThreeExpPosQuot x) := fun x α hx hα ↦ by
    rw [dihedralThreeExpNegQuot_def, dihedralThreeExpPosQuot_def]
    have h1 : 1 - Real.exp (-x) = Real.exp (-x) * (Real.exp x - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-x) - Real.exp (-((1 + α) * x)) =
        Real.exp (-x) * (1 - Real.exp (-(α * x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hex_ne : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
    have hx_ne : x ≠ 0 := hx.ne'
    rw [h1, h2]; field_simp
  have hA := hdiff T ((1 + s) / (1 - s)) hT (by positivity)
  have hB := hdiff U ((1 - s) / (1 + s)) hU (by positivity)
  rw [show (1 + (1 + s) / (1 - s)) * T = 2 * T / (1 - s) by field_simp; ring] at hA
  rw [show (1 + (1 - s) / (1 + s)) * U = 2 * U / (1 + s) by field_simp; ring] at hB
  rw [dihedralThreeLargeSStar_sub_eq, hA, hB]; field_simp

/-- Uniform comparability $S^*(s, T, U) \simeq T U$ on `dihedralThreeLargeRegionStar`. -/
theorem isUniformlyComparableOn_dihedralThreeLargeSStar :
    IsUniformlyComparableOn dihedralThreeLargeRegionStar
      (fun q ↦ dihedralThreeLargeSStar q.1 q.2.1 q.2.2) (fun q ↦ q.2.1 * q.2.2) := by
  set θ : ℝ :=
    max (1 / dihedralThreeExpPosQuot (1 / 2)) (dihedralThreeExpNegQuot (1 / 2))
  have hθ_lt : θ < 1 := (dihedralThreeExpNegQuot_div_expPosQuot_le zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).2
  have he1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨(1 - Real.exp (-1)) ^ 2 * (1 - θ), 1, mul_pos (sq_pos_of_pos he1) (sub_pos.mpr hθ_lt),
    zero_lt_one, ?_⟩
  rintro ⟨s, T, U⟩ hq
  rw [mem_dihedralThreeLargeRegionStar_iff] at hq; dsimp only at hq ⊢
  obtain ⟨hs, hT0, hT1, hU0, hU1, hTU⟩ := hq
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hq_bds : ∀ x α : ℝ, 0 < x → 0 < α →
      0 < dihedralThreeExpNegQuot (α * x) / dihedralThreeExpPosQuot x ∧
        dihedralThreeExpNegQuot (α * x) / dihedralThreeExpPosQuot x < 1 :=
    fun x α hx hα ↦ ⟨div_pos (dihedralThreeExpNegQuot_pos (mul_pos hα hx))
        (dihedralThreeExpPosQuot_pos hx),
      (div_lt_one (dihedralThreeExpPosQuot_pos hx)).mpr
        ((dihedralThreeExpNegQuot_lt_one (mul_pos hα hx)).trans
          (one_lt_dihedralThreeExpPosQuot hx))⟩
  obtain ⟨hqA_pos, hqA_lt1⟩ := hq_bds T ((1 + s) / (1 - s)) hT0 (by positivity)
  obtain ⟨hqB_pos, hqB_lt1⟩ := hq_bds U ((1 - s) / (1 + s)) hU0 (by positivity)
  have hprod_le : (dihedralThreeExpNegQuot ((1 + s) / (1 - s) * T) /
        dihedralThreeExpPosQuot T) *
      (dihedralThreeExpNegQuot ((1 - s) / (1 + s) * U) / dihedralThreeExpPosQuot U) ≤ θ := by
    rcases le_or_gt (1 / 2) (T / (1 - s)) with hA_ge | hA_lt
    · have hsumA : 1 ≤ (1 + s) / (1 - s) * T + T := by
        have h2 : (1 + s) / (1 - s) * T + T = 2 * (T / (1 - s)) := by field_simp; ring
        linarith
      exact (mul_le_mul_of_nonneg_left hqB_lt1.le hqA_pos.le).trans
        (by rw [mul_one]
            exact (dihedralThreeExpNegQuot_div_expPosQuot_le zero_lt_one
              (by positivity) hT0 hsumA).1)
    · have hsumB : 1 ≤ (1 - s) / (1 + s) * U + U := by
        have h2 : (1 - s) / (1 + s) * U + U = 2 * (U / (1 + s)) := by
          have h1ps_ne : 1 + s ≠ 0 := h1ps.ne'; field_simp; ring
        linarith
      exact (mul_le_mul_of_nonneg_right hqA_lt1.le hqB_pos.le).trans
        (by rw [one_mul]
            exact (dihedralThreeExpNegQuot_div_expPosQuot_le zero_lt_one
              (by positivity) hU0 hsumB).1)
  obtain ⟨hT_lo, hT_hi⟩ := one_sub_exp_neg_bounds_unit hT0 hT1.le
  obtain ⟨hU_lo, hU_hi⟩ := one_sub_exp_neg_bounds_unit hU0 hU1.le
  have h1T : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT0))
  have h1U : 0 < 1 - Real.exp (-U) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hU0))
  rw [dihedralThreeLargeSStar_factor hs hT0 hU0]
  refine ⟨mul_pos hT0 hU0, ?_, ?_⟩
  · calc (1 - Real.exp (-1)) ^ 2 * (1 - θ) * (T * U)
        = (((1 - Real.exp (-1)) * T) * ((1 - Real.exp (-1)) * U)) * (1 - θ) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hT_lo hU_lo (by positivity) h1T.le) (by linarith)
            (sub_pos.mpr hθ_lt).le (mul_pos h1T h1U).le
  · calc _ ≤ (1 - Real.exp (-T)) * (1 - Real.exp (-U)) * 1 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (mul_pos h1T h1U).le
      _ ≤ 1 * (T * U) := by rw [mul_one, one_mul]; exact mul_le_mul hT_hi hU_hi h1U.le hT0.le

/-- Uniform comparability $P^* \simeq 1$ on `dihedralThreeLargeRegionStar`. -/
theorem isUniformlyComparableOn_dihedralThreeLargePStar :
    IsUniformlyComparableOn dihedralThreeLargeRegionStar
      dihedralThreeLargePStar (fun _ ↦ 1) := by
  have h4 : IsUniformlyComparableOn dihedralThreeLargeRegionStar
      (fun q ↦ q.2.1 * q.2.2) (fun q ↦ 4 * (q.2.1 * q.2.2)) :=
    ⟨4, by norm_num, fun q hq ↦ by
      rw [mem_dihedralThreeLargeRegionStar_iff] at hq
      have hp : 0 < q.2.1 * q.2.2 := mul_pos hq.2.1 hq.2.2.2.1
      exact ⟨by positivity, by linarith, by linarith⟩⟩
  have hS : IsUniformlyComparableOn dihedralThreeLargeRegionStar
      (fun q ↦ 4 * q.2.1 * q.2.2 * dihedralThreeLargePStar q)
      (fun q ↦ 4 * (q.2.1 * q.2.2)) :=
    (IsUniformlyComparableOn.congr (fun q hq ↦ by
      rw [mem_dihedralThreeLargeRegionStar_iff] at hq
      exact dihedralThreeLargeSStar_eq hq.1 q.2.1 q.2.2) (fun _ _ ↦ rfl)).mp
      (isUniformlyComparableOn_dihedralThreeLargeSStar.trans h4)
  have hden : IsUniformlyComparableOn dihedralThreeLargeRegionStar
      (fun q ↦ 4 * (q.2.1 * q.2.2)) (fun q ↦ 4 * (q.2.1 * q.2.2)) :=
    IsUniformlyComparableOn.refl fun q hq ↦ by
      rw [mem_dihedralThreeLargeRegionStar_iff] at hq
      exact mul_pos (by norm_num) (mul_pos hq.2.1 hq.2.2.2.1)
  refine (IsUniformlyComparableOn.congr (fun q hq ↦ ?_) (fun q hq ↦ ?_)).mp (hS.div hden)
  · rw [mem_dihedralThreeLargeRegionStar_iff] at hq
    have hne : 4 * (q.2.1 * q.2.2) ≠ 0 := (mul_pos (by norm_num) (mul_pos hq.2.1 hq.2.2.2.1)).ne'
    rw [show 4 * q.2.1 * q.2.2 * dihedralThreeLargePStar q =
      dihedralThreeLargePStar q * (4 * (q.2.1 * q.2.2)) by ring]
    exact mul_div_cancel_right₀ _ hne
  · rw [mem_dihedralThreeLargeRegionStar_iff] at hq
    exact div_self (mul_pos (by norm_num) (mul_pos hq.2.1 hq.2.2.2.1)).ne'

/-- Uniform comparability $P(s, X, Y) \simeq 1$ on `dihedralThreeLargeRegionA`. -/
theorem isUniformlyComparableOn_dihedralThreeLargeP :
    IsUniformlyComparableOn dihedralThreeLargeRegionA
      (fun p ↦ dihedralThreeLargeP p.1 p.2.1 p.2.2) (fun _ ↦ 1) := by
  let ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, (1 - p.1) / 2 * p.2.1, (1 + p.1) / 2 * p.2.2)
  have hmaps : Set.MapsTo ψ dihedralThreeLargeRegionA dihedralThreeLargeRegionStar := by
    rintro ⟨s, X, Y⟩ hp
    rw [mem_dihedralThreeLargeRegionA_iff] at hp; obtain ⟨hs, hX, hY, _, hT, hU⟩ := hp
    obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
    have h1s : 0 < 1 - s := by linarith
    have h1ps : 0 < 1 + s := by linarith
    rw [mem_dihedralThreeLargeRegionStar_iff]
    refine ⟨hs, mul_pos (half_pos h1s) hX, hT, mul_pos (half_pos h1ps) hY, hU, ?_⟩
    dsimp only [ψ]; field_simp [h1s.ne', h1ps.ne']; linarith
  refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).mp
    (isUniformlyComparableOn_dihedralThreeLargePStar.comp_mapsTo hmaps)
  rw [mem_dihedralThreeLargeRegionA_iff] at hp; obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hp.1
  have h1s : 1 - p.1 ≠ 0 := by linarith
  have h1ps : 1 + p.1 ≠ 0 := by linarith
  simp only [dihedralThreeLargePStar_def, ψ]
  rw [show 2 * ((1 - p.1) / 2 * p.2.1) / (1 - p.1) = p.2.1 by field_simp,
    show 2 * ((1 + p.1) / 2 * p.2.2) / (1 + p.1) = p.2.2 by field_simp]

/-- Uniform comparability $S(s, X, Y) \simeq (1 - s^2) X Y$ on `dihedralThreeLargeRegionA`. -/
theorem isUniformlyComparableOn_dihedralThreeLargeS :
    IsUniformlyComparableOn dihedralThreeLargeRegionA
      (fun p ↦ dihedralThreeLargeS p.1 p.2.1 p.2.2)
      (fun p ↦ (1 - p.1 ^ 2) * p.2.1 * p.2.2) := by
  have hbase : IsUniformlyComparableOn dihedralThreeLargeRegionA
      (fun p ↦ (1 - p.1 ^ 2) * p.2.1 * p.2.2) (fun p ↦ (1 - p.1 ^ 2) * p.2.1 * p.2.2) :=
    IsUniformlyComparableOn.refl fun p hp ↦ by
      rw [mem_dihedralThreeLargeRegionA_iff] at hp
      exact mul_pos (mul_pos (by nlinarith [abs_lt.mp hp.1]) hp.2.1) hp.2.2.1
  refine (IsUniformlyComparableOn.congr (fun p _ ↦ (dihedralThreeLargeS_eq p.1 p.2.1 p.2.2).symm)
    (fun p _ ↦ mul_one _)).mp (hbase.mul isUniformlyComparableOn_dihedralThreeLargeP)

/-- Case (A) comparability: $G(s, X, Y) \simeq (1 - s^2) X Y$ on `dihedralThreeLargeCaseA`. -/
theorem isUniformlyComparableOn_dihedralThreeG_caseA :
    IsUniformlyComparableOn dihedralThreeLargeCaseA
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ (1 - p.1 ^ 2) * p.2.1 * p.2.2) := by
  let dbl : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, 2 * p.2.1, 2 * p.2.2)
  have hmaps : Set.MapsTo dbl dihedralThreeLargeCaseA dihedralThreeLargeRegionA := by
    rintro ⟨s, X, Y⟩ hp
    rw [mem_dihedralThreeLargeCaseA_iff, mem_dihedralThreeLargeRegion_iff] at hp
    obtain ⟨⟨hs, hX, hY, hXY⟩, h1, h2⟩ := hp
    rw [mem_dihedralThreeLargeRegionA_iff]
    exact ⟨hs, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hS2 : IsUniformlyComparableOn dihedralThreeLargeCaseA
      (fun p ↦ dihedralThreeLargeS p.1 (2 * p.2.1) (2 * p.2.2))
      (fun p ↦ 4 * ((1 - p.1 ^ 2) * p.2.1 * p.2.2)) :=
    (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) (fun p _ ↦ by dsimp only [dbl]; ring)).mp
      (isUniformlyComparableOn_dihedralThreeLargeS.comp_mapsTo hmaps)
  have hden : IsUniformlyComparableOn dihedralThreeLargeCaseA
      (fun p ↦ 1 - Real.exp (-2 * (p.2.1 + p.2.2))) (fun _ ↦ 4) := by
    rw [isUniformlyComparableOn_iff_exists_pos]
    have he2 : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    refine ⟨(1 - Real.exp (-2)) / 4, 1 / 4, by positivity, by norm_num, ?_⟩
    rintro ⟨s, X, Y⟩ hp
    rw [mem_dihedralThreeLargeCaseA_iff, mem_dihedralThreeLargeRegion_iff] at hp
    have hexp_le : Real.exp (-2 * (X + Y)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by linarith [hp.1.2.2.2])
    exact ⟨by norm_num, by linarith, by linarith [Real.exp_pos (-2 * (X + Y))]⟩
  refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun p _ ↦ by ring)).mp (hS2.div hden)
  rw [mem_dihedralThreeLargeCaseA_iff, mem_dihedralThreeLargeRegion_iff] at hp
  exact (dihedralThreeG_eq_dihedralThreeLargeS (add_pos hp.1.2.1 hp.1.2.2.1).ne').symm

end CaseACoordinatesAndBounds

end Papers.arxiv_2401_03957
