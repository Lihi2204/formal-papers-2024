module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2405_15992.MultiIndexCalculus
public import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Smooth Plateau and Tensor Bumps for `arXiv:2405.15992v1`

This module formalizes the smooth 1D plateau bump and $d$-dimensional tensor bump of Appendix C.1.1
(`subsec:partition_cube`, `paper.tex` lines 956–991):

* Smooth plateau bumps `plateauBump γ` ($\sigma_\gamma \in C^\infty_c(\mathbb{R})$) supported in
  `[0, 1]`, equal to `1` on `[(1 - γ) / 2, (1 + γ) / 2]`, satisfying
  $|\sigma_\gamma^{(\ell)}(x)| \le \beta_\ell (1 - \gamma)^{-\ell}$ with $\beta_0 = 1$, together
  with `not_continuousAt_literalPaperSigmaGamma` verifying that the literal 5-branch formula
  printed in `paper.tex` lines 965–972 jumps from `1` to `0` at `(1 + γ) / 2`.
* Tensor-product bumps `cubeTensorBump` ($\phi_\gamma$, eq. C.1) and the dimension-independent
  derivative constant `cubeBumpConst k` ($\Gamma(k)$) satisfying
  $\|D^\nu \phi_\gamma\|_\infty \le \Gamma(k) / (1 - \gamma)^k$ for all $|\nu|_1 \le k$.

## Main declarations

* `Papers.«arxiv-2405.15992».not_continuousAt_literalPaperSigmaGamma`
* `Papers.«arxiv-2405.15992».plateauBump`, `Papers.«arxiv-2405.15992».plateauBumpBeta`,
  `Papers.«arxiv-2405.15992».abs_iteratedDeriv_plateauBump_le`
* `Papers.«arxiv-2405.15992».cubeTensorBump`, `Papers.«arxiv-2405.15992».cubeBumpConst`,
  `Papers.«arxiv-2405.15992».abs_multiPartialDeriv_cubeTensorBump_le`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`), Appendix C.1.1, lines
  956–991: eq. `eq:bound_phi_der` (C.1).

## Formalization notes

* In `paper.tex` lines 965–974 (`arXiv:2405.15992v1`), the explicit 5-branch formula for
  $\sigma_\gamma$ writes $\frac{2}{1-\gamma} x - \frac{\gamma-1}{1-\gamma}$ on
  $(\frac{1+\gamma}{2}, 1)$, which exceeds `1` so $\varphi$ vanishes identically there and makes
  the literal formula discontinuous at $\frac{1+\gamma}{2}$
  (`not_continuousAt_literalPaperSigmaGamma`; moreover $\varphi''(0) = -2 e^{-1} \ne 0$ prevents
  gluing $e\varphi$ directly to `1` in $C^2$). Constructing `plateauBump` from
  `Real.smoothTransition` realizes $\sigma_\gamma \in C^\infty_c(\mathbb{R})$ with every stated
  support, plateau, and derivative bound. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology

/-! ### Smooth 1D Plateau Bump $\sigma_\gamma$ and Literal-Formula Discrepancy -/

/-- Literal Gaussian bump function $\varphi(x) = e^{-1/(1 - x^2)} \mathbf{1}_{(-1, 1)}(x)$. -/
def literalPaperBump (x : ℝ) : ℝ :=
  if -1 < x ∧ x < 1 then Real.exp (-(1 / (1 - x ^ 2))) else 0

/-- Literal five-branch piecewise bump function `σ_γ` with asymmetric right-tail shift. -/
def literalPaperSigmaGamma (γ x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x < (1 - γ) / 2 then Real.exp 1 * literalPaperBump (2 / (1 - γ) * x - 1)
  else if x ≤ (1 + γ) / 2 then 1
  else if x < 1 then Real.exp 1 * literalPaperBump (2 / (1 - γ) * x - (γ - 1) / (1 - γ))
  else 0

/-- For every $\gamma \in (0, 1)$, the literal five-branch formula `literalPaperSigmaGamma γ` is
discontinuous at $x = (1 + \gamma) / 2$, hence not in $C^\infty_c(\mathbb{R})$. -/
theorem not_continuousAt_literalPaperSigmaGamma {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ ContinuousAt (literalPaperSigmaGamma γ) ((1 + γ) / 2) := by
  intro hcont
  have hval : literalPaperSigmaGamma γ ((1 + γ) / 2) = 1 := by
    have h1 : ¬ ((1 + γ) / 2 ≤ 0) := by linarith
    have h2 : ¬ ((1 + γ) / 2 < (1 - γ) / 2) := by linarith
    simp [literalPaperSigmaGamma, h1, h2]
  have hgt_zero : ∀ x > (1 + γ) / 2, literalPaperSigmaGamma γ x = 0 := by
    intro x hx
    have hx0 : ¬ (x ≤ 0) := by linarith
    have hx1 : ¬ (x < (1 - γ) / 2) := by linarith
    have hx2 : ¬ (x ≤ (1 + γ) / 2) := not_le.mpr hx
    by_cases hx3 : x < 1
    · have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
      have harg : 1 < 2 / (1 - γ) * x - (γ - 1) / (1 - γ) := by
        have hfr : (γ - 1) / (1 - γ) = -1 := by field_simp; ring
        have hpos : 0 < 2 / (1 - γ) * x := mul_pos (div_pos two_pos h1m) (by linarith)
        linarith
      have hbump : literalPaperBump (2 / (1 - γ) * x - (γ - 1) / (1 - γ)) = 0 := by
        simp [literalPaperBump, not_lt.mpr harg.le]
      simp [literalPaperSigmaGamma, hx0, hx1, hx2, hx3, hbump]
    · simp [literalPaperSigmaGamma, hx0, hx1, hx2, hx3]
  have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun m : ℕ ↦ (1 + γ) / 2 + 1 / ((m : ℝ) + 1))
      atTop (𝓝 ((1 + γ) / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 + γ) / 2)).add h0
  have hlim := hcont.tendsto.comp htend
  have hconst : (literalPaperSigmaGamma γ ∘ fun m : ℕ ↦ (1 + γ) / 2 + 1 / ((m : ℝ) + 1)) =
      fun _ ↦ 0 := by
    ext m
    exact hgt_zero _ (lt_add_of_pos_right _ (by positivity))
  rw [hconst, hval] at hlim
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h01

/-- Smooth 1D plateau bump $\sigma_\gamma \in C^\infty_c(\mathbb{R})$ (`0 < γ < 1`), supported in
`[0, 1]` and equal to `1` on `[(1 - γ) / 2, (1 + γ) / 2]`. -/
def plateauBump (γ x : ℝ) : ℝ :=
  Real.smoothTransition (2 / (1 - γ) * x) * Real.smoothTransition (2 / (1 - γ) * (1 - x))

theorem plateauBump_def (γ x : ℝ) :
    plateauBump γ x =
      Real.smoothTransition (2 / (1 - γ) * x) *
        Real.smoothTransition (2 / (1 - γ) * (1 - x)) := by rfl

theorem plateauBump_nonneg (γ x : ℝ) : 0 ≤ plateauBump γ x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem plateauBump_le_one (γ x : ℝ) : plateauBump γ x ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem plateauBump_eq_zero_of_notMem_Ioo {γ x : ℝ} (hγ : γ < 1) (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
    plateauBump γ x = 0 := by
  have hden : 0 < 2 / (1 - γ) := div_pos two_pos (sub_pos.mpr hγ)
  by_cases hx0 : x ≤ 0
  · have h1 : 2 / (1 - γ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hden.le hx0
    rw [plateauBump_def, Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  · push Not at hx0
    have hx1 : 1 ≤ x := by
      by_contra hlt
      push Not at hlt
      exact hx ⟨hx0, hlt⟩
    have h2 : 2 / (1 - γ) * (1 - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hden.le (sub_nonpos.mpr hx1)
    rw [plateauBump_def, Real.smoothTransition.zero_of_nonpos h2, mul_zero]

theorem plateauBump_eq_one_of_mem_Icc {γ x : ℝ} (hγ : γ < 1)
    (hx : x ∈ Set.Icc ((1 - γ) / 2) ((1 + γ) / 2)) :
    plateauBump γ x = 1 := by
  have hleft : 1 ≤ 2 / (1 - γ) * x := by
    have h1m : 0 < 1 - γ := sub_pos.mpr hγ
    calc
      (1 : ℝ) = 2 / (1 - γ) * ((1 - γ) / 2) := by field_simp
      _ ≤ 2 / (1 - γ) * x := mul_le_mul_of_nonneg_left hx.1 (by positivity)
  have hright : 1 ≤ 2 / (1 - γ) * (1 - x) := by
    have h1m : 0 < 1 - γ := sub_pos.mpr hγ
    have h1x : (1 - γ) / 2 ≤ 1 - x := by linarith [hx.2]
    calc
      (1 : ℝ) = 2 / (1 - γ) * ((1 - γ) / 2) := by field_simp
      _ ≤ 2 / (1 - γ) * (1 - x) := mul_le_mul_of_nonneg_left h1x (by positivity)
  rw [plateauBump_def, Real.smoothTransition.one_of_one_le hleft,
    Real.smoothTransition.one_of_one_le hright, mul_one]

theorem contDiff_plateauBump (γ : ℝ) {n : ℕ∞} : ContDiff ℝ n (plateauBump γ) := by
  refine (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul ?_
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))

theorem hasCompactSupport_plateauBump {γ : ℝ} (hγ : γ < 1) :
    HasCompactSupport (plateauBump γ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx ↦ ?_
  by_contra hnot
  exact hx (plateauBump_eq_zero_of_notMem_Ioo hγ fun hioo ↦ hnot ⟨hioo.1.le, hioo.2.le⟩)

theorem iteratedDeriv_plateauBump_eq_zero_of_notMem_Ioo {γ : ℝ} (hγ : γ < 1) (ℓ : ℕ) {x : ℝ}
    (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv ℓ (plateauBump γ) x = 0 := by
  have hcont : Continuous (iteratedDeriv ℓ (plateauBump γ)) :=
    (contDiff_plateauBump γ (n := (⊤ : ℕ∞))).continuous_iteratedDeriv ℓ (by simp)
  have hzero_lt : ∀ y < (0 : ℝ), iteratedDeriv ℓ (plateauBump γ) y = 0 := by
    intro y hy
    have hev : plateauBump γ =ᶠ[𝓝 y] (0 : ℝ → ℝ) := by
      filter_upwards [gt_mem_nhds hy] with z hz
      exact plateauBump_eq_zero_of_notMem_Ioo hγ fun h ↦ hz.not_gt h.1
    simpa using hev.iteratedDeriv_eq ℓ
  have hzero_gt : ∀ y > (1 : ℝ), iteratedDeriv ℓ (plateauBump γ) y = 0 := by
    intro y hy
    have hev : plateauBump γ =ᶠ[𝓝 y] (0 : ℝ → ℝ) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      exact plateauBump_eq_zero_of_notMem_Ioo hγ fun h ↦ hz.not_gt h.2
    simpa using hev.iteratedDeriv_eq ℓ
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases lt_trichotomy x 0 with hlt | rfl | hpos
  · exact hzero_lt x hlt
  · have htend : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa using h0.neg
    have hlim := hcont.continuousAt.tendsto.comp htend
    have hconst : (iteratedDeriv ℓ (plateauBump γ) ∘ fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) =
        fun _ ↦ 0 := by
      ext n
      exact hzero_lt _ (neg_neg_of_pos (by positivity))
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · have hx1 : 1 ≤ x := by
      by_contra hlt
      push Not at hlt
      exact hx ⟨hpos, hlt⟩
    rcases hx1.eq_or_lt with rfl | hgt
    · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      have hlim := hcont.continuousAt.tendsto.comp htend
      have hconst : (iteratedDeriv ℓ (plateauBump γ) ∘ fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) =
          fun _ ↦ 0 := by
        ext n
        exact hzero_gt _ (lt_add_of_pos_right 1 (by positivity))
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · exact hzero_gt x hgt

private def smoothTransitionDerivSup (ℓ : ℕ) : ℝ :=
  sSup ((fun u : ℝ ↦ |iteratedDeriv ℓ Real.smoothTransition u|) '' Set.Icc 0 1)

private lemma abs_iteratedDeriv_smoothTransition_le (m : ℕ) (u : ℝ) :
    |iteratedDeriv (m + 1) Real.smoothTransition u| ≤ smoothTransitionDerivSup (m + 1) := by
  have hcont : Continuous (fun z : ℝ ↦ |iteratedDeriv (m + 1) Real.smoothTransition z|) :=
    continuous_abs.comp ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv
      (m + 1) (by simp))
  have hbdd : BddAbove
      ((fun z : ℝ ↦ |iteratedDeriv (m + 1) Real.smoothTransition z|) '' Set.Icc 0 1) :=
    (isCompact_Icc.image hcont).bddAbove
  have h0_le : 0 ≤ smoothTransitionDerivSup (m + 1) := by
    refine (abs_nonneg (iteratedDeriv (m + 1) Real.smoothTransition 0)).trans ?_
    exact le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · exact le_csSup hbdd ⟨u, hu, rfl⟩
  · rcases not_and_or.mp hu with hu0 | hu1
    · push Not at hu0
      have hev : Real.smoothTransition =ᶠ[𝓝 u] (0 : ℝ → ℝ) := by
        filter_upwards [gt_mem_nhds hu0] with z hz
        exact Real.smoothTransition.zero_of_nonpos hz.le
      have hzero : iteratedDeriv (m + 1) Real.smoothTransition u = 0 := by
        simpa using hev.iteratedDeriv_eq (m + 1)
      simpa [hzero] using h0_le
    · push Not at hu1
      have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hu1] with z hz
        exact Real.smoothTransition.one_of_one_le hz.le
      have hc : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
        ext z
        exact deriv_const z (1 : ℝ)
      have hzero : iteratedDeriv (m + 1) Real.smoothTransition u = 0 := by
        rw [hev.iteratedDeriv_eq (m + 1), iteratedDeriv_succ', hc]
        simp
      simpa [hzero] using h0_le

/-- Derivative growth constants $\beta_\ell > 0$ depending only on $\ell$, with $\beta_0 = 1$. -/
def plateauBumpBeta : ℕ → ℝ
  | 0 => 1
  | m + 1 => max 1 (2 ^ (m + 1) * smoothTransitionDerivSup (m + 1))

@[simp]
theorem plateauBumpBeta_zero : plateauBumpBeta 0 = 1 := by rfl

theorem one_le_plateauBumpBeta (ℓ : ℕ) : 1 ≤ plateauBumpBeta ℓ := by
  cases ℓ with
  | zero => exact le_rfl
  | succ m => exact le_max_left _ _

theorem plateauBumpBeta_pos (ℓ : ℕ) : 0 < plateauBumpBeta ℓ :=
  zero_lt_one.trans_le (one_le_plateauBumpBeta ℓ)

/-- Uniform bound $|\sigma_\gamma^{(\ell)}(x)| \le \beta_\ell / (1 - \gamma)^\ell$ for all
$\gamma \in (0, 1)$, $\ell \in \mathbb{N}$, and $x \in \mathbb{R}$. -/
theorem abs_iteratedDeriv_plateauBump_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ℓ : ℕ) (x : ℝ) :
    |iteratedDeriv ℓ (plateauBump γ) x| ≤ plateauBumpBeta ℓ / (1 - γ) ^ ℓ := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  cases ℓ with
  | zero =>
    simp [abs_of_nonneg (plateauBump_nonneg γ x), plateauBump_le_one γ x]
  | succ m =>
    by_cases hx : x ≤ 1 / 2
    · have hlt : x < (1 + γ) / 2 := by linarith
      have hev : plateauBump γ =ᶠ[𝓝 x] fun y : ℝ ↦
          Real.smoothTransition ((2 / (1 - γ)) * y) := by
        filter_upwards [gt_mem_nhds hlt] with y hy
        have hright : 1 ≤ 2 / (1 - γ) * (1 - y) := by
          have h1y : (1 - γ) / 2 ≤ 1 - y := by linarith
          calc
            (1 : ℝ) = 2 / (1 - γ) * ((1 - γ) / 2) := by field_simp
            _ ≤ 2 / (1 - γ) * (1 - y) := mul_le_mul_of_nonneg_left h1y (by positivity)
        rw [plateauBump_def, Real.smoothTransition.one_of_one_le hright, mul_one]
      have hder : iteratedDeriv (m + 1) (plateauBump γ) x =
          (2 / (1 - γ)) ^ (m + 1) *
            iteratedDeriv (m + 1) Real.smoothTransition ((2 / (1 - γ)) * x) := by
        rw [hev.iteratedDeriv_eq (m + 1)]
        simpa [smul_eq_mul] using congrFun (TauCeti.iteratedDeriv_comp_mul_left
          (m + 1) (2 / (1 - γ)) Real.smoothTransition) x
      rw [hder, abs_mul, abs_of_pos (pow_pos (div_pos two_pos h1m) _), div_pow]
      have hsup := abs_iteratedDeriv_smoothTransition_le m ((2 / (1 - γ)) * x)
      calc
        2 ^ (m + 1) / (1 - γ) ^ (m + 1) *
            |iteratedDeriv (m + 1) Real.smoothTransition ((2 / (1 - γ)) * x)|
          ≤ (2 ^ (m + 1) * smoothTransitionDerivSup (m + 1)) / (1 - γ) ^ (m + 1) := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsup (by positivity))
              (by positivity)
        _ ≤ plateauBumpBeta (m + 1) / (1 - γ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    · push Not at hx
      have hgt : (1 - γ) / 2 < x := by linarith
      have hev : plateauBump γ =ᶠ[𝓝 x] fun y : ℝ ↦
          Real.smoothTransition ((-2 / (1 - γ)) * y + 2 / (1 - γ)) := by
        filter_upwards [lt_mem_nhds hgt] with y hy
        have hleft : 1 ≤ 2 / (1 - γ) * y := by
          calc
            (1 : ℝ) = 2 / (1 - γ) * ((1 - γ) / 2) := by field_simp
            _ ≤ 2 / (1 - γ) * y := mul_le_mul_of_nonneg_left hy.le (by positivity)
        have harg : 2 / (1 - γ) * (1 - y) = (-2 / (1 - γ)) * y + 2 / (1 - γ) := by ring
        rw [plateauBump_def, Real.smoothTransition.one_of_one_le hleft, one_mul, harg]
      have hder : iteratedDeriv (m + 1) (plateauBump γ) x =
          (-2 / (1 - γ)) ^ (m + 1) *
            iteratedDeriv (m + 1) Real.smoothTransition ((-2 / (1 - γ)) * x + 2 / (1 - γ)) := by
        rw [hev.iteratedDeriv_eq (m + 1)]
        let g : ℝ → ℝ := fun z ↦ Real.smoothTransition (z + 2 / (1 - γ))
        have hg : iteratedDeriv (m + 1) (fun y : ℝ ↦ g ((-2 / (1 - γ)) * y)) x =
            (-2 / (1 - γ)) ^ (m + 1) * iteratedDeriv (m + 1) g ((-2 / (1 - γ)) * x) := by
          simpa [smul_eq_mul] using congrFun (TauCeti.iteratedDeriv_comp_mul_left
            (m + 1) (-2 / (1 - γ)) g) x
        have hg2 : iteratedDeriv (m + 1) g ((-2 / (1 - γ)) * x) =
            iteratedDeriv (m + 1) Real.smoothTransition ((-2 / (1 - γ)) * x + 2 / (1 - γ)) :=
          congrFun (iteratedDeriv_comp_add_const (m + 1) Real.smoothTransition (2 / (1 - γ))) _
        exact hg.trans (by rw [hg2])
      have habs_pow : |(-2 / (1 - γ)) ^ (m + 1)| = 2 ^ (m + 1) / (1 - γ) ^ (m + 1) := by
        rw [abs_pow, abs_div, abs_neg, abs_of_pos two_pos, abs_of_pos h1m, div_pow]
      rw [hder, abs_mul, habs_pow]
      have hsup := abs_iteratedDeriv_smoothTransition_le m ((-2 / (1 - γ)) * x + 2 / (1 - γ))
      calc
        2 ^ (m + 1) / (1 - γ) ^ (m + 1) *
            |iteratedDeriv (m + 1) Real.smoothTransition ((-2 / (1 - γ)) * x + 2 / (1 - γ))|
          ≤ (2 ^ (m + 1) * smoothTransitionDerivSup (m + 1)) / (1 - γ) ^ (m + 1) := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsup (by positivity))
              (by positivity)
        _ ≤ plateauBumpBeta (m + 1) / (1 - γ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Tensor-Product Bump $\phi_\gamma$ on $\mathbb{R}^d$ -/

/-- Tensor-product bump $\phi_\gamma(x) = \prod_{i=1}^d \sigma_\gamma(x_i)$. -/
def cubeTensorBump (d : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, plateauBump γ (x i)

theorem cubeTensorBump_def (d : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cubeTensorBump d γ x = ∏ i : Fin d, plateauBump γ (x i) := by rfl

theorem cubeTensorBump_nonneg {d : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cubeTensorBump d γ x :=
  Finset.prod_nonneg fun i _ ↦ plateauBump_nonneg γ (x i)

theorem cubeTensorBump_le_one {d : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cubeTensorBump d γ x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ plateauBump_nonneg γ (x i)) fun i _ ↦ plateauBump_le_one γ (x i)

/-- Dimension-independent derivative constant $\Gamma(k) > 0$ for tensor-product plateau
bumps. -/
def cubeBumpConst (k : ℕ) : ℝ :=
  ((Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ plateauBumpBeta) ^ k

theorem one_le_cubeBumpConst (k : ℕ) : 1 ≤ cubeBumpConst k := by
  refine one_le_pow₀ ?_
  exact (one_le_plateauBumpBeta 0).trans
    (Finset.le_sup' plateauBumpBeta (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

theorem cubeBumpConst_pos (k : ℕ) : 0 < cubeBumpConst k :=
  zero_lt_one.trans_le (one_le_cubeBumpConst k)

theorem prod_plateauBumpBeta_div_le {d k : ℕ} {γ : ℝ} (_hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ν : Fin d → ℕ} (hν : multiIndexLen ν ≤ k) :
    (∏ i : Fin d, if ν i = 0 then (1 : ℝ) else plateauBumpBeta (ν i) / (1 - γ) ^ (ν i)) ≤
      cubeBumpConst k / (1 - γ) ^ k := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1m_le : 1 - γ ≤ 1 := by linarith
  have hν_sum : ∑ i : Fin d, ν i ≤ k := by rwa [← multiIndexLen_def]
  set B : ℝ := (Finset.range (k + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ plateauBumpBeta
  have hB1 : 1 ≤ B := (one_le_plateauBumpBeta 0).trans
    (Finset.le_sup' plateauBumpBeta (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ ν i ≠ 0
  have hS_card : S.card ≤ k := by
    have hsum : S.card ≤ ∑ i ∈ S, ν i := by
      simpa using Finset.sum_le_sum fun i hi ↦
        Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2
    exact hsum.trans ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hν_sum)
  have hnum : (∏ i : Fin d, if ν i = 0 then (1 : ℝ) else plateauBumpBeta (ν i)) ≤ B ^ k := by
    have hsplit : (∏ i : Fin d, if ν i = 0 then (1 : ℝ) else plateauBumpBeta (ν i)) =
        ∏ i ∈ S, plateauBumpBeta (ν i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ ν i ≠ 0)]
      have h1 : (∏ i ∈ S, if ν i = 0 then (1 : ℝ) else plateauBumpBeta (ν i)) =
          ∏ i ∈ S, plateauBumpBeta (ν i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : ν i ≠ 0 := (Finset.mem_filter.mp hi).2
        simp [hne]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ ν i ≠ 0),
          if ν i = 0 then (1 : ℝ) else plateauBumpBeta (ν i)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have heq : ν i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        simp [heq]
      rw [h1, h2, mul_one]
    rw [hsplit]
    calc
      (∏ i ∈ S, plateauBumpBeta (ν i))
        ≤ ∏ _i ∈ S, B := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ (plateauBumpBeta_pos _).le) fun i _ ↦ ?_
          have hi : ν i < k + 1 := Nat.lt_succ_of_le
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hν_sum)
          exact Finset.le_sup' plateauBumpBeta (Finset.mem_range.mpr hi)
      _ = B ^ S.card := by simp
      _ ≤ B ^ k := pow_le_pow_right₀ hB1 hS_card
  have hden : (1 - γ) ^ k ≤ ∏ i : Fin d, (1 - γ) ^ (ν i) := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one h1m.le h1m_le hν_sum
  have hlhs : (∏ i : Fin d, if ν i = 0 then (1 : ℝ)
      else plateauBumpBeta (ν i) / (1 - γ) ^ (ν i)) =
      (∏ i : Fin d, if ν i = 0 then (1 : ℝ) else plateauBumpBeta (ν i)) /
        ∏ i : Fin d, (1 - γ) ^ (ν i) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h0 : ν i = 0 <;> simp [h0]
  rw [hlhs]
  exact div_le_div₀ (cubeBumpConst_pos k).le hnum (pow_pos h1m k) hden

/-- Derivative bound $\|D^\nu \phi_\gamma\|_\infty \le \Gamma(k) / (1 - \gamma)^k$ for all
$|\nu|_1 \le k$. -/
theorem abs_multiPartialDeriv_cubeTensorBump_le {d k : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ν : Fin d → ℕ} (hν : ν ∈ multiIndexFinset d k) (x : EuclideanSpace ℝ (Fin d)) :
    |multiPartialDeriv ν (cubeTensorBump d γ) x| ≤ cubeBumpConst k / (1 - γ) ^ k := by
  change |multiPartialDeriv ν (fun y ↦ ∏ i : Fin d, plateauBump γ (y i)) x| ≤ _
  rw [multiPartialDeriv_sepProd, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans
    (prod_plateauBumpBeta_div_le hγ0 hγ1 (mem_multiIndexFinset_iff.mp hν))
  by_cases h0 : ν i = 0
  · simp [h0, abs_of_nonneg (plateauBump_nonneg γ (x i)), plateauBump_le_one γ (x i)]
  · simp only [h0, ↓reduceIte]
    exact abs_iteratedDeriv_plateauBump_le hγ0 hγ1 (ν i) (x i)

end Papers.arxiv_2405_15992

end
