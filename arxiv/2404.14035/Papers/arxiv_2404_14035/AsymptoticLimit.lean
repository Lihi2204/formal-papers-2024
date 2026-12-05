module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Barril, Àngel Calsina, József Z.
   Farkas, "A stochastic population model with hierarchic size-structure", arXiv:2404.14035,
   https://arxiv.org/abs/2404.14035, DOI: https://doi.org/10.1007/s12190-024-02187-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14035.GammaRiemannLimit
public import Papers.arxiv_2404_14035.StationaryBirthRate

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Stochastic Stationary Size Distribution and Large-Area Deterministic Limit

Formalization of the stochastic stationary size density, the large-area deterministic limit of the
stochastic reproduction functional and stationary birth rate (Theorem 2), the asymptotic transfer
for asymptotically equivalent birth rates (Remark 1), and counterexamples to the typographical
$z \to 0^+$ limit condition for Carles Barril, Àngel Calsina, and József Z. Farkas, *A stochastic
population model with hierarchic size-structure* (`arXiv:2404.14035`), proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2404.14035».stochExpectedSizeInv`,
  `Papers.«arxiv-2404.14035».stochExpectedSizeInv_def`,
  `Papers.«arxiv-2404.14035».stochExpectedSizeInv_apply`,
  `Papers.«arxiv-2404.14035».stochSizeDensity`,
  `Papers.«arxiv-2404.14035».stochSizeDensity_def`,
  `Papers.«arxiv-2404.14035».stochSizeDensity_apply`,
  `Papers.«arxiv-2404.14035».hasDerivAt_stochExpectedSize`,
  `Papers.«arxiv-2404.14035».strictMonoOn_stochExpectedSize`,
  `Papers.«arxiv-2404.14035».bijOn_stochExpectedSize_Ici`,
  `Papers.«arxiv-2404.14035».stochSizeDensity_eq`: inverse expected size-at-age map, derivative,
  strict monotonicity, bijectivity, and explicit stochastic stationary size density.
- `Papers.«arxiv-2404.14035».tendsto_stochReproductionNumber_mul_area`,
  `Papers.«arxiv-2404.14035».tendsto_stochStationaryBirthRate_div_area_of_strictAntiOn`,
  `Papers.«arxiv-2404.14035».tendsto_stochStationaryBirthRate_div_area`,
  `Papers.«arxiv-2404.14035».tendsto_trueQuasiStationary_div_area_of_equiv`: large-area
  reproduction-number limit, Theorem 2 convergence $\bar{B}(A) / A \to \bar{b}$, and Remark 1
  asymptotic transfer.
- `Papers.«arxiv-2404.14035».not_exists_pos_antitoneOn_tendsto_zero_nhdsGT`,
  `Papers.«arxiv-2404.14035».jumpAtZeroGrowth`,
  `Papers.«arxiv-2404.14035».jumpAtZeroGrowth_def`,
  `Papers.«arxiv-2404.14035».jumpAtZeroGrowth_apply`,
  `Papers.«arxiv-2404.14035».basicReproductionNumber_jumpAtZeroGrowth_gt_one`,
  `Papers.«arxiv-2404.14035».jumpAtZeroGrowth_props`,
  `Papers.«arxiv-2404.14035».not_exists_pos_detStationaryBirthRate_jumpAtZeroGrowth`,
  `Papers.«arxiv-2404.14035».tendsto_stochStationaryBirthRate_div_area_jumpAtZeroGrowth`:
  Note 1 counterexamples to the $z \to 0^+$ limit condition.

## Source correspondence

Labels in `new-arxive-BCF-stochastic.tex` (`arXiv:2404.14035`):

- `\label{sizeDistSth}`: `stochExpectedSizeInv`, `stochSizeDensity`,
  `hasDerivAt_stochExpectedSize`, `strictMonoOn_stochExpectedSize`, `bijOn_stochExpectedSize_Ici`,
  `stochSizeDensity_eq`.
- `\label{formalComparison}`, `\label{ThmAsyLimit}`, `\label{limitBtilde}`, `\label{RiemLimit}`,
  `\label{leqRdet}`, `\label{StoToDetBRlimit}`: `tendsto_stochReproductionNumber_mul_area`,
  `tendsto_stochStationaryBirthRate_div_area_of_strictAntiOn`,
  `tendsto_stochStationaryBirthRate_div_area`.
- `\label{remarkBAprox}`, `\label{equivBaprox}`:
  `tendsto_trueQuasiStationary_div_area_of_equiv`.

## Formalization notes

- **Typographical limit $z \to 0$ vs. $z \to \infty$ in `\label{ThmAsyLimit}`**: Section 3,
  Theorem 2 writes "$g$ be decreasing and such that $g(z) \to 0$ as $z \to 0$" instead of
  $z \to \infty$. Under the paper's standing positivity assumption on $g$, no strictly positive
  antitone function on $[0, \infty)$ can tend to $0$ as $z \to 0^+$
  (`not_exists_pos_antitoneOn_tendsto_zero_nhdsGT`); even relaxing positivity on $(0, \infty)$ to
  nonnegativity via `jumpAtZeroGrowth` ($1$ for $z \le 0$, $0$ for $z > 0$) gives $R_0 = 2 > 1$ at
  $\beta_0 = 2, \mu = 1$ with no positive deterministic stationary birth rate $\bar{b}$ and
  $\bar{B}(A) / A \to 0$ (`not_exists_pos_detStationaryBirthRate_jumpAtZeroGrowth`,
  `tendsto_stochStationaryBirthRate_div_area_jumpAtZeroGrowth`). Replacing $z \to 0$ by
  $z \to \infty$ yields Theorem 2 (`tendsto_stochStationaryBirthRate_div_area_of_strictAntiOn`, and
  under weak antitonicity with right-continuity at $0$,
  `tendsto_stochStationaryBirthRate_div_area`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2404_14035

/-! ### Private auxiliary lemmas -/

private lemma bdd_of_antitone_tendsto_zero {gSeq : ℕ → ℝ} (hAnti : Antitone gSeq)
    (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) : ∃ C, ∀ m, |gSeq m| ≤ C :=
  ⟨gSeq 0, fun m ↦ by
    have ⟨hnn, hle⟩ := nonneg_and_bdd_of_antitone_tendsto_zero hAnti hLim m
    rwa [abs_of_nonneg hnn]⟩

private lemma nonneg_seq_of_antitone_tendsto_zero {gSeq : ℕ → ℝ} (hAnti : Antitone gSeq)
    (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) (m : ℕ) : 0 ≤ gSeq m :=
  (nonneg_and_bdd_of_antitone_tendsto_zero hAnti hLim m).1

private lemma rpow_sub_one_mul_self {y : ℝ} (hy : 0 < y) (s : ℝ) :
    y ^ (s - 1) * y = y ^ s := by
  conv_lhs => rhs; rw [← Real.rpow_one y]
  rw [← Real.rpow_add hy, sub_add_cancel]

private lemma summable_of_abs_le_const_mul_pow_div_factorial {f : ℕ → ℝ} (C r : ℝ)
    (hf : ∀ m : ℕ, |f m| ≤ C * (r ^ m / (m.factorial : ℝ))) : Summable f :=
  ((Real.summable_pow_div_factorial r).mul_left C).of_norm_bounded fun m ↦
    (Real.norm_eq_abs _).symm ▸ hf m

private lemma pos_params_of_R₀_gt_one {β₀ g₀ mu : ℝ} (hmu : 0 < mu) (hg0_nn : 0 ≤ g₀)
    (hR₀ : 1 < β₀ * g₀ / mu ^ 2) : 0 < β₀ ∧ 0 < g₀ := by
  have hprod : mu ^ 2 < β₀ * g₀ := by linarith [(lt_div_iff₀ (sq_pos_of_pos hmu)).mp hR₀]
  have hg0 : 0 < g₀ := by
    rcases hg0_nn.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, mul_zero] at hprod; linarith [sq_pos_of_pos hmu]
    · exact hpos
  exact ⟨pos_of_mul_pos_left ((sq_pos_of_pos hmu).trans hprod) hg0.le, hg0⟩

private lemma hasDerivAt_c_exp_neg_mul (c mu a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * Real.exp (-(mu * t))) (-(mu * c * Real.exp (-(mu * a)))) a := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(mu * t)) (-mu) a := by
    simpa using ((hasDerivAt_id a).const_mul mu).fun_neg
  exact (hlin.exp.const_mul c).congr_deriv (by ring)

private lemma upperIncompleteGamma_diff_nonneg {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
      Real.upperIncompleteGamma (m : ℝ) (lam / mu) := by
  have hc : 0 < lam / mu := div_pos hlam hmu
  have hle : (lam / mu) * Real.exp (-(mu * a)) ≤ lam / mu :=
    mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le ha)))
  exact sub_nonneg.mpr ((Real.strictAntiOn_upperIncompleteGamma_Ioi (m : ℝ)).antitoneOn
    (mul_pos hc (Real.exp_pos _)) hc hle)

private lemma antitone_seq_of_antitoneOn {g : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hAnti : AntitoneOn g (Set.Ici 0)) : Antitone (fun m : ℕ ↦ g ((m : ℝ) / A)) :=
  fun m n hmn ↦ hAnti (div_nonneg (Nat.cast_nonneg m) hA.le)
    (div_nonneg (Nat.cast_nonneg n) hA.le) (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hA.le)

private lemma tendsto_seq_of_tendsto {g : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ ↦ g ((m : ℝ) / A)) Filter.atTop (nhds 0) :=
  hLim.comp (Filter.Tendsto.atTop_div_const hA tendsto_natCast_atTop_atTop)

/-! ### 1. Stochastic Stationary Size Distribution -/

/-- Inverse expected-size-at-age map $\bar{s}^{-1}(\cdot; B)$ on $[0, \infty)$. -/
def stochExpectedSizeInv (gSeq : ℕ → ℝ) (lam mu x : ℝ) : ℝ :=
  Function.invFunOn (stochExpectedSize gSeq lam mu) (Set.Ici 0) x
theorem stochExpectedSizeInv_def (gSeq : ℕ → ℝ) (lam mu x : ℝ) :
    stochExpectedSizeInv gSeq lam mu x =
      Function.invFunOn (stochExpectedSize gSeq lam mu) (Set.Ici 0) x := by rfl
@[simp, grind =] theorem stochExpectedSizeInv_apply (gSeq : ℕ → ℝ) (lam mu x : ℝ) :
    stochExpectedSizeInv gSeq lam mu x =
      Function.invFunOn (stochExpectedSize gSeq lam mu) (Set.Ici 0) x := by rfl

/-- Stochastic stationary size density
$\bar{U}(x) = \frac{B}{\mu} \nu(\bar{s}^{-1}(x; B)) \frac{\mathrm{d}}{\mathrm{d}x}
\bar{s}^{-1}(x; B)$. -/
def stochSizeDensity (gSeq : ℕ → ℝ) (mu B x : ℝ) : ℝ :=
  (B / mu) * ageDensity mu (stochExpectedSizeInv gSeq B mu x) *
    deriv (stochExpectedSizeInv gSeq B mu) x
theorem stochSizeDensity_def (gSeq : ℕ → ℝ) (mu B x : ℝ) : stochSizeDensity gSeq mu B x =
    (B / mu) * ageDensity mu (stochExpectedSizeInv gSeq B mu x) *
      deriv (stochExpectedSizeInv gSeq B mu) x := by rfl
@[simp, grind =] theorem stochSizeDensity_apply (gSeq : ℕ → ℝ) (mu B x : ℝ) :
    stochSizeDensity gSeq mu B x =
      (B / mu) * ageDensity mu (stochExpectedSizeInv gSeq B mu x) *
        deriv (stochExpectedSizeInv gSeq B mu) x := by rfl

private lemma stochExpectedSize_zero (gSeq : ℕ → ℝ) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hgBdd : ∃ C, ∀ m, |gSeq m| ≤ C) : stochExpectedSize gSeq lam mu 0 = 0 := by
  rw [stochExpectedSize_eq_tsum_upperIncompleteGamma gSeq hgBdd hlam hmu le_rfl]; simp

private lemma stochExpectedSize_nonneg {gSeq : ℕ → ℝ} (hgNN : ∀ m, 0 ≤ gSeq m)
    (hgBdd : ∃ C, ∀ m, |gSeq m| ≤ C) {lam mu a : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (ha : 0 ≤ a) : 0 ≤ stochExpectedSize gSeq lam mu a := by
  rw [stochExpectedSize_eq_tsum_upperIncompleteGamma gSeq hgBdd hlam hmu ha]
  exact mul_nonneg (by positivity) (tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg (hgNN m)
    (by positivity)) (upperIncompleteGamma_diff_nonneg hlam hmu m ha))

/-- Derivative of the stochastic expected size at age $\bar{s}(a; \lambda, \mu)$
at every $a > 0$. -/
theorem hasDerivAt_stochExpectedSize {gSeq : ℕ → ℝ} {lam mu a : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (ha : 0 < a) : HasDerivAt (stochExpectedSize gSeq lam mu)
      (∑' m : ℕ, gSeq m * (1 / (m.factorial : ℝ)) * ((lam / mu) * Real.exp (-(mu * a))) ^ m *
        Real.exp (-((lam / mu) * Real.exp (-(mu * a))))) a := by
  obtain ⟨C, hC⟩ := bdd_of_antitone_tendsto_zero hAnti hLim
  let c : ℝ := lam / mu; have hc : 0 < c := div_pos hlam hmu
  let S : ℕ → ℝ → ℝ := fun m t ↦ (1 / mu) * (gSeq m * (1 / (m.factorial : ℝ)) *
    (Real.upperIncompleteGamma (m : ℝ) (c * Real.exp (-(mu * t))) -
      Real.upperIncompleteGamma (m : ℝ) c))
  let S' : ℕ → ℝ → ℝ := fun m t ↦ gSeq m * (1 / (m.factorial : ℝ)) *
    (c * Real.exp (-(mu * t))) ^ m * Real.exp (-(c * Real.exp (-(mu * t))))
  have hS_deriv : ∀ m t, t ∈ Set.Ioi (0 : ℝ) → HasDerivAt (S m) (S' m t) t := fun m t _ ↦ by
    have harg_pos : 0 < c * Real.exp (-(mu * t)) := mul_pos hc (Real.exp_pos _)
    refine ((((Real.hasDerivAt_upperIncompleteGamma (m : ℝ) harg_pos).comp t
      (hasDerivAt_c_exp_neg_mul c mu t)).sub_const (Real.upperIncompleteGamma (m : ℝ) c)).const_mul
      (gSeq m * (1 / (m.factorial : ℝ))) |>.const_mul (1 / mu)).congr_deriv ?_
    dsimp only [S']; rw [← Real.rpow_natCast (c * Real.exp (-(mu * t))) m,
      ← rpow_sub_one_mul_self harg_pos (m : ℝ)]; field_simp [hmu.ne']
  have hS_bound : ∀ m t, t ∈ Set.Ioi (0 : ℝ) → ‖S' m t‖ ≤ C * (c ^ m / (m.factorial : ℝ)) :=
    fun m t ht ↦ by
      have harg_pos : 0 < c * Real.exp (-(mu * t)) := mul_pos hc (Real.exp_pos _)
      have harg_le := mul_le_of_le_one_right hc.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le (ht : 0 < t).le)))
      have hexp_le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg_pos.le)
      rw [Real.norm_eq_abs]; dsimp only [S']
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr
        m.factorial_pos : (0 : ℝ) < m.factorial)), abs_of_nonneg (pow_nonneg harg_pos.le m),
        abs_of_pos (Real.exp_pos _)]
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (hC m) (by positivity : (0 : ℝ) ≤
        1 / (m.factorial : ℝ))) (pow_le_pow_left₀ harg_pos.le harg_le m)
        (pow_nonneg harg_pos.le m) (mul_nonneg hC0 (by positivity))
      exact (mul_le_mul h2 hexp_le (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hC0 (by positivity)) (pow_nonneg hc.le m))).trans_eq (by ring)
  refine (hasDerivAt_tsum_of_isPreconnected ((Real.summable_pow_div_factorial c).mul_left C)
    isOpen_Ioi isPreconnected_Ioi hS_deriv hS_bound ha
    ((summable_stochExpectedSize_term gSeq ⟨C, hC⟩ hlam hmu ha.le).mul_left (1 / mu))
    ha).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ha] with t ht
  rw [stochExpectedSize_eq_tsum_upperIncompleteGamma gSeq ⟨C, hC⟩ hlam hmu ht.le, ← tsum_mul_left]

private lemma deriv_stochExpectedSize_pos {gSeq : ℕ → ℝ} {lam mu a : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hg0 : 0 < gSeq 0) (ha : 0 < a) : 0 < deriv (stochExpectedSize gSeq lam mu) a := by
  have hgNN := nonneg_seq_of_antitone_tendsto_zero hAnti hLim
  obtain ⟨C, hC⟩ := bdd_of_antitone_tendsto_zero hAnti hLim
  rw [(hasDerivAt_stochExpectedSize hlam hmu hAnti hLim ha).deriv]
  let c : ℝ := lam / mu
  have harg_pos : 0 < c * Real.exp (-(mu * a)) := mul_pos (div_pos hlam hmu) (Real.exp_pos _)
  have hsumm : Summable fun m : ℕ ↦ gSeq m * (1 / (m.factorial : ℝ)) *
      ((lam / mu) * Real.exp (-(mu * a))) ^ m * Real.exp (-((lam / mu) * Real.exp (-(mu * a)))) :=
    summable_of_abs_le_const_mul_pow_div_factorial
      (C * Real.exp (-(c * Real.exp (-(mu * a))))) (c * Real.exp (-(mu * a))) fun m ↦ by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr
        m.factorial_pos : (0 : ℝ) < m.factorial)), abs_of_nonneg (pow_nonneg harg_pos.le m),
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC m) (by positivity)) (pow_nonneg harg_pos.le m))
        (Real.exp_pos _).le).trans_eq (by ring)
  refine hsumm.tsum_pos (fun m ↦ mul_nonneg (mul_nonneg (mul_nonneg (hgNN m) (by positivity))
    (pow_nonneg harg_pos.le m)) (Real.exp_pos _).le) 0 ?_
  simpa using mul_pos hg0 (Real.exp_pos _)

private lemma continuousOn_stochExpectedSize_Ici {gSeq : ℕ → ℝ} {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) :
    ContinuousOn (stochExpectedSize gSeq lam mu) (Set.Ici 0) := by
  have hgNN := nonneg_seq_of_antitone_tendsto_zero hAnti hLim
  obtain ⟨C, hC⟩ := bdd_of_antitone_tendsto_zero hAnti hLim
  let c : ℝ := lam / mu; have hc : 0 < c := div_pos hlam hmu
  intro a ha
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
  · let S : ℕ → ℝ → ℝ := fun m t ↦ gSeq m * (1 / (m.factorial : ℝ)) *
      (Real.upperIncompleteGamma (m : ℝ) (c * Real.exp (-(mu * t))) -
        Real.upperIncompleteGamma (m : ℝ) c)
    have hS_cont : ∀ m : ℕ, ContinuousOn (S m) (Set.Icc 0 1) := fun m ↦
      (((Real.continuousOn_upperIncompleteGamma_Ioi (m : ℝ)).comp_continuous (by fun_prop)
        fun t ↦ mul_pos hc (Real.exp_pos _)).sub continuous_const).const_mul _ |>.continuousOn
    have hS_bound : ∀ m t, t ∈ Set.Icc (0 : ℝ) 1 → ‖S m t‖ ≤ S m 1 := fun m t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hgNN m) (by positivity))
        (upperIncompleteGamma_diff_nonneg hlam hmu m ht.1))]
      have hgam_le : Real.upperIncompleteGamma (m : ℝ) (c * Real.exp (-(mu * t))) ≤
          Real.upperIncompleteGamma (m : ℝ) (c * Real.exp (-(mu * 1))) :=
        (Real.strictAntiOn_upperIncompleteGamma_Ioi (m : ℝ)).antitoneOn
          (mul_pos hc (Real.exp_pos _)) (mul_pos hc (Real.exp_pos _))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hc.le)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hgam_le
        (Real.upperIncompleteGamma (m : ℝ) c)) (mul_nonneg (hgNN m) (by positivity))
    have hsum_cont : ContinuousOn (fun t : ℝ ↦ (1 / mu) * ∑' m : ℕ, S m t) (Set.Icc 0 1) :=
      continuousOn_const.mul (continuousOn_tsum hS_cont
        (summable_stochExpectedSize_term gSeq ⟨C, hC⟩ hlam hmu zero_le_one) hS_bound)
    refine ((hsum_cont 0 ⟨le_rfl, zero_le_one⟩).congr (fun t ht ↦ by
      rw [stochExpectedSize_eq_tsum_upperIncompleteGamma gSeq ⟨C, hC⟩ hlam hmu ht.1])
      (by rw [stochExpectedSize_eq_tsum_upperIncompleteGamma gSeq ⟨C, hC⟩ hlam hmu le_rfl])
      ).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
  · exact (hasDerivAt_stochExpectedSize hlam hmu hAnti hLim ha_pos).continuousAt.continuousWithinAt

/-- Strict monotonicity of $\bar{s}(\cdot; \lambda, \mu)$ on $[0, \infty)$. -/
theorem strictMonoOn_stochExpectedSize {gSeq : ℕ → ℝ} {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hg0 : 0 < gSeq 0) : StrictMonoOn (stochExpectedSize gSeq lam mu) (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_stochExpectedSize_Ici hlam hmu hAnti hLim)
    fun a ha ↦ deriv_stochExpectedSize_pos hlam hmu hAnti hLim hg0 (by rwa [interior_Ici] at ha)

private lemma upperIncompleteGamma_zero_sub_ge_exp_neg_one_log {c m0 u : ℝ} (hu : 0 < u)
    (hm0 : u ≤ m0) (hm0_1 : m0 ≤ 1) (hc : m0 ≤ c) : Real.exp (-1) * Real.log (m0 / u) ≤
      Real.upperIncompleteGamma 0 u - Real.upperIncompleteGamma 0 c := by
  have hm0_pos : 0 < m0 := hu.trans_le hm0
  have hgam_mono := sub_nonneg.mpr ((Real.strictAntiOn_upperIncompleteGamma_Ioi 0).antitoneOn
    hm0_pos (hm0_pos.trans_le hc) hc)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-t)) (Set.uIcc u m0) :=
    Set.uIcc_of_le hm0 ▸ fun _ ht ↦ ((continuousAt_rpow_const _ _ (Or.inl
      (hu.trans_le ht.1).ne')).mul
        (continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
    (Real.hasDerivAt_upperIncompleteGamma
    0 (hu.trans_le (Set.uIcc_of_le hm0 ▸ ht).1)).neg.congr_deriv (by ring)) hcont.intervalIntegrable
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-1) * t⁻¹) volume u m0 :=
    (intervalIntegral.intervalIntegrable_inv (by rw [Set.uIcc_of_le hm0]; intro t ht; exact
      (hu.trans_le ht.1).ne') (by rw [Set.uIcc_of_le hm0]; exact continuousOn_id)).const_mul _
  have hlow : ∫ t in u..m0, Real.exp (-1) * t⁻¹ ≤
      Real.upperIncompleteGamma 0 u - Real.upperIncompleteGamma 0 m0 := by
    rw [show Real.upperIncompleteGamma 0 u - Real.upperIncompleteGamma 0 m0 =
      (-Real.upperIncompleteGamma 0) m0 - (-Real.upperIncompleteGamma 0) u from by dsimp; ring,
      ← hftc]
    refine intervalIntegral.integral_mono_on hm0 hinv_int hcont.intervalIntegrable fun t ht ↦ ?_
    rw [zero_sub, Real.rpow_neg_one, mul_comm (Real.exp (-1)) t⁻¹]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2.trans hm0_1]))
      (inv_nonneg.mpr (hu.trans_le ht.1).le)
  have hnot0 : (0 : ℝ) ∉ Set.uIcc u m0 := by
    rw [Set.uIcc_of_le hm0]; exact fun h ↦ absurd h.1 (not_le.mpr hu)
  rw [intervalIntegral.integral_const_mul, integral_inv hnot0] at hlow; linarith

private lemma tendsto_stochExpectedSize_atTop {gSeq : ℕ → ℝ} {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hg0 : 0 < gSeq 0) :
    Filter.Tendsto (stochExpectedSize gSeq lam mu) Filter.atTop Filter.atTop := by
  have hgNN := nonneg_seq_of_antitone_tendsto_zero hAnti hLim
  obtain ⟨C, hC⟩ := bdd_of_antitone_tendsto_zero hAnti hLim
  let c : ℝ := lam / mu; have hc : 0 < c := div_pos hlam hmu
  let m0 : ℝ := min c 1; have hm0 : 0 < m0 := lt_min hc zero_lt_one
  have h0_bound : ∀ a ≥ 0, (gSeq 0 / mu) * Real.exp (-1) *
      Real.log (m0 / (c * Real.exp (-(mu * a)))) ≤ stochExpectedSize gSeq lam mu a := fun a ha ↦ by
    have ha_pos : 0 < c * Real.exp (-(mu * a)) := mul_pos hc (Real.exp_pos _)
    by_cases hcmp : c * Real.exp (-(mu * a)) ≤ m0
    · have h0_le : (1 / mu) * (gSeq 0 * (Real.upperIncompleteGamma 0 (c * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma 0 c)) ≤ stochExpectedSize gSeq lam mu a := by
        rw [stochExpectedSize_eq_tsum_upperIncompleteGamma gSeq ⟨C, hC⟩ hlam hmu ha]
        have hsum0 := (summable_stochExpectedSize_term gSeq ⟨C, hC⟩ hlam hmu ha).le_tsum 0
          fun m _ ↦ mul_nonneg (mul_nonneg (hgNN m) (by positivity))
            (upperIncompleteGamma_diff_nonneg hlam hmu m ha)
        simp only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hsum0
        exact mul_le_mul_of_nonneg_left hsum0 (by positivity)
      have hgam := upperIncompleteGamma_zero_sub_ge_exp_neg_one_log ha_pos hcmp
        (min_le_right c 1) (min_le_left c 1)
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgam (hgNN 0))
        (one_div_pos.mpr hmu).le |>.trans h0_le
      calc (gSeq 0 / mu) * Real.exp (-1) * Real.log (m0 / (c * Real.exp (-(mu * a))))
        _ = (1 / mu) * (gSeq 0 * (Real.exp (-1) * Real.log (m0 / (c * Real.exp (-(mu * a)))))) :=
            by ring
        _ ≤ stochExpectedSize gSeq lam mu a := hmul
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (div_nonneg (hgNN 0) hmu.le) (Real.exp_pos _).le)
        (Real.log_nonpos (div_nonneg hm0.le ha_pos.le)
          ((div_le_one ha_pos).mpr (not_le.mp hcmp).le))).trans
        (stochExpectedSize_nonneg hgNN ⟨C, hC⟩ hlam hmu ha)
  have hlim_lb : Filter.Tendsto
      (fun a : ℝ ↦ (gSeq 0 / mu) * Real.exp (-1) * Real.log (m0 / (c * Real.exp (-(mu * a)))))
      Filter.atTop Filter.atTop :=
    by have hadd := Filter.Tendsto.const_mul_atTop (mul_pos (div_pos hg0 hmu) (Real.exp_pos (-1)))
        (Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hmu tendsto_id)
          (tendsto_const_nhds (x := Real.log (m0 / c))))
       refine hadd.congr fun a ↦ ?_
       dsimp only [Function.comp_def, id]
       rw [show m0 / (c * Real.exp (-(mu * a))) = (m0 / c) * Real.exp (mu * a) by
         rw [Real.exp_neg]; field_simp [hc.ne'],
         Real.log_mul (div_pos hm0 hc).ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
  exact tendsto_atTop_mono' Filter.atTop (eventually_ge_atTop (0 : ℝ) |>.mono h0_bound) hlim_lb

/-- Bijectivity of $\bar{s}(\cdot; \lambda, \mu)$ from $[0, \infty)$ onto $[0, \infty)$. -/
theorem bijOn_stochExpectedSize_Ici {gSeq : ℕ → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hg0 : 0 < gSeq 0) : Set.BijOn (stochExpectedSize gSeq lam mu) (Set.Ici 0) (Set.Ici 0) := by
  have hSM := strictMonoOn_stochExpectedSize hlam hmu hAnti hLim hg0
  have hs0 := stochExpectedSize_zero gSeq hlam hmu (bdd_of_antitone_tendsto_zero hAnti hLim)
  refine ⟨fun a ha ↦ hs0.symm.le.trans (hSM.monotoneOn le_rfl ha ha), hSM.injOn, fun x hx ↦ ?_⟩
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp
    ((tendsto_stochExpectedSize_atTop hlam hmu hAnti hLim hg0).eventually (eventually_ge_atTop x))
  obtain ⟨a, haIcc, haEq⟩ := intermediate_value_Icc (le_max_right A₀ 0)
    ((continuousOn_stochExpectedSize_Ici hlam hmu hAnti hLim).mono fun y hy ↦ hy.1)
    ⟨hs0.le.trans hx, hA₀ (max A₀ 0) (le_max_left A₀ 0)⟩
  exact ⟨a, haIcc.1, haEq⟩

/-- Explicit evaluation of the stochastic stationary size density for $x > 0$:
$\bar{U}(x) = \frac{B e^{-\mu \bar{s}^{-1}(x; B)}}{\bar{s}'(\bar{s}^{-1}(x; B); B)}$. -/
theorem stochSizeDensity_eq {gSeq : ℕ → ℝ} {mu B x : ℝ} (hmu : 0 < mu) (hB : 0 < B)
    (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) (hg0 : 0 < gSeq 0)
    (hx : 0 < x) : stochSizeDensity gSeq mu B x =
      B * Real.exp (-(mu * stochExpectedSizeInv gSeq B mu x)) /
        deriv (stochExpectedSize gSeq B mu) (stochExpectedSizeInv gSeq B mu x) := by
  have hBij := bijOn_stochExpectedSize_Ici hB hmu hAnti hLim hg0
  have hInv := hBij.invOn_invFunOn; have hSM := strictMonoOn_stochExpectedSize hB hmu hAnti hLim hg0
  set s := stochExpectedSize gSeq B mu; set sInv := stochExpectedSizeInv gSeq B mu
  have ha₀_mem : sInv x ∈ Set.Ici (0 : ℝ) := hBij.surjOn.mapsTo_invFunOn hx.le
  have hs_a₀ : s (sInv x) = x := hInv.2 hx.le
  have hs0 : s 0 = 0 := stochExpectedSize_zero gSeq hB hmu (bdd_of_antitone_tendsto_zero hAnti hLim)
  have ha₀_pos : 0 < sInv x := (Set.mem_Ici.mp ha₀_mem).eq_or_lt.elim
    (fun h0 ↦ by rw [← h0, hs0] at hs_a₀; linarith) id
  have hContInv : ContinuousAt sInv x := by
    rw [ContinuousAt, tendsto_order]; refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · have hLo : s (max l 0) < x :=
        (hSM (le_max_right l 0) ha₀_mem (max_lt hl ha₀_pos)).trans_eq hs_a₀
      have hLo0 := hs0.symm.le.trans (hSM.monotoneOn le_rfl (le_max_right l 0) (le_max_right l 0))
      filter_upwards [Ioi_mem_nhds hLo] with y hy
      refine (le_max_left l 0).trans_lt ?_; by_contra hNot; push Not at hNot
      linarith [hSM.monotoneOn (hBij.surjOn.mapsTo_invFunOn (hLo0.trans (le_of_lt hy)))
        (le_max_right l 0) hNot, hInv.2 (hLo0.trans (le_of_lt hy)), Set.mem_Ioi.mp hy]
    · filter_upwards [Ioo_mem_nhds hx (hs_a₀.symm.trans_lt (hSM ha₀_mem (ha₀_pos.trans hu).le hu))]
        with y hy; by_contra hNot; push Not at hNot
      linarith [hSM.monotoneOn (ha₀_pos.trans hu).le (hBij.surjOn.mapsTo_invFunOn hy.1.le) hNot,
        hInv.2 hy.1.le, hy.2]
  have hderiv_s := hasDerivAt_stochExpectedSize hB hmu hAnti hLim ha₀_pos
  have hderiv_ne := (deriv_stochExpectedSize_pos hB hmu hAnti hLim hg0 ha₀_pos).ne'
  have hDerivInv := HasDerivAt.of_local_left_inverse hContInv
    (by rw [hderiv_s.deriv]; exact hderiv_s : HasDerivAt s (deriv s (sInv x)) (sInv x))
    hderiv_ne ((eventually_gt_nhds hx).mono fun _ hy ↦ hInv.2 hy.le)
  rw [stochSizeDensity_def, ageDensity_of_nonneg ha₀_pos.le, hDerivInv.deriv]
  change (B / mu) * (mu * Real.exp (-(mu * sInv x))) * (deriv s (sInv x))⁻¹ = _
  field_simp [hmu.ne', hderiv_ne]

/-! ### 2. Large-Area Deterministic Limit and Asymptotic Transfer -/

private lemma gammaPoissonSum_scaled_eq {β₀ : ℝ} {g : ℝ → ℝ} {mu b A : ℝ}
    (hmu : 0 < mu) (hb : 0 < b) (hA : 0 < A) (hgNN : ∀ m : ℕ, 0 ≤ g ((m : ℝ) / A))
    (hgBdd : ∃ C, ∀ m : ℕ, |g ((m : ℝ) / A)| ≤ C) :
    stochReproductionNumber β₀ (fun m ↦ g ((m : ℝ) / A)) mu (b * A) =
      (β₀ / mu ^ 2) * gammaPoissonSum (fun y : ℝ ↦ g ((b / mu) * y)) ((b / mu) * A) := by
  rw [stochReproductionNumber_eq_tsum_lowerIncompleteGamma β₀ hmu (mul_pos hb hA) hgNN hgBdd,
    gammaPoissonSum_apply, show b * A / mu = (b / mu) * A by ring]
  have hrew : (∑' m : ℕ, (g ((m : ℝ) / A) / (m.factorial : ℝ)) *
        TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) ((b / mu) * A)) =
      ∑' m : ℕ, g ((b / mu) * ((m : ℝ) / ((b / mu) * A))) *
        (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) ((b / mu) * A) / (m.factorial : ℝ)) :=
    tsum_congr fun m ↦ by
      have harg : (b / mu) * ((m : ℝ) / ((b / mu) * A)) = (m : ℝ) / A := by
        have hbm_ne := (div_pos hb hmu).ne'; have hA_ne := hA.ne'; field_simp [hbm_ne, hA_ne]
      rw [harg]; ring
  rw [hrew]; field_simp [hmu.ne', hb.ne', hA.ne']

/-- Large-area limit of the stochastic reproduction functional: for $\mu > 0$, $b > 0$, and
antitone $g$ on $[0, \infty)$ tending to $0$ at $+\infty$,
$\lim_{A \to \infty} R(b A; g(\cdot / A)) = R_{\mathrm{det}}(b; g)$. -/
theorem tendsto_stochReproductionNumber_mul_area (β₀ : ℝ) {g : ℝ → ℝ} {mu b : ℝ}
    (hmu : 0 < mu) (hb : 0 < b) (hAnti : AntitoneOn g (Set.Ici 0))
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun A : ℝ ↦ stochReproductionNumber β₀ (fun m ↦ g ((m : ℝ) / A)) mu (b * A))
      Filter.atTop (nhds (detReproductionNumber β₀ g mu b)) := by
  have hgNonneg := nonneg_of_antitoneOn_tendsto_zero hAnti hLim
  have hgBdd_real : ∃ M : ℝ, ∀ z : ℝ, 0 ≤ z → |g z| ≤ M :=
    ⟨g 0, fun z hz ↦ by rw [abs_of_nonneg (hgNonneg z hz)]; exact hAnti le_rfl hz hz⟩
  let G : ℝ → ℝ := fun y ↦ g ((b / mu) * y)
  have hbm : 0 < b / mu := div_pos hb hmu
  have hG_bdd : ∃ M : ℝ, ∀ y : ℝ, 0 ≤ y → |G y| ≤ M :=
    let ⟨M, hM⟩ := hgBdd_real; ⟨M, fun y hy ↦ hM _ (mul_nonneg hbm.le hy)⟩
  have hG_anti : AntitoneOn G (Set.Icc 0 1) := fun y₁ hy₁ y₂ hy₂ hle ↦
    hAnti (mul_nonneg hbm.le hy₁.1) (mul_nonneg hbm.le hy₂.1) (mul_le_mul_of_nonneg_left hle hbm.le)
  have hComp := ((tendsto_gammaPoissonSum_of_antitoneOn hG_bdd hG_anti).comp
    (Filter.Tendsto.const_mul_atTop hbm tendsto_id)).const_mul (β₀ / mu ^ 2)
  have hIntEq : (β₀ / mu ^ 2) * ∫ y in (0 : ℝ)..1, G y = detReproductionNumber β₀ g mu b := by
    rw [detReproductionNumber_eq_integral β₀ hmu hb hAnti hgNonneg]
    have h := intervalIntegral.integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := 1) hbm.ne'
    simp only [mul_zero, mul_one] at h
    have hsub : (∫ y in (0 : ℝ)..1, G y) = (mu / b) * ∫ x in (0 : ℝ)..(b / mu), g x := by
      simpa [G, div_eq_mul_inv, mul_comm, mul_assoc] using h
    rw [hsub]; field_simp [hmu.ne', hb.ne']
  rw [hIntEq] at hComp
  refine hComp.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun A hA ↦ ?_)
  obtain ⟨M, hM⟩ := hgBdd_real
  exact (gammaPoissonSum_scaled_eq hmu hb hA (fun m ↦ hgNonneg _
    (div_nonneg (Nat.cast_nonneg m) hA.le)) ⟨M, fun m ↦ hM _
    (div_nonneg (Nat.cast_nonneg m) hA.le)⟩).symm

private lemma detReproductionNumber_lt_one_iff_gt_of_strictAntiOn {β₀ : ℝ} {g : ℝ → ℝ} {mu b : ℝ}
    (hmu : 0 < mu) (hStrict : StrictAntiOn g (Set.Ici 0))
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2)
    {bBar : ℝ} (hbBar_pos : 0 < bBar) (hbBar_eq : detReproductionNumber β₀ g mu bBar = 1) :
    (0 < b → b < bBar → 1 < detReproductionNumber β₀ g mu b) ∧
      (bBar < b → detReproductionNumber β₀ g mu b < 1) := by
  have hNonneg := nonneg_of_antitoneOn_tendsto_zero hStrict.antitoneOn hLim
  obtain ⟨hβ₀_pos, hg0_pos⟩ := pos_params_of_R₀_gt_one hmu (hNonneg 0 le_rfl) hR₀
  have hS := strictAntiOn_detReproductionNumber_of_strictAntiOn hβ₀_pos hmu hStrict hNonneg
  exact ⟨fun hb hlt ↦ hbBar_eq.symm.trans_lt (hS hb hbBar_pos hlt),
    fun hgt ↦ (hS hbBar_pos (hbBar_pos.trans hgt) hgt).trans_eq hbBar_eq⟩

private lemma tendsto_stochStationaryBirthRate_div_area_of_dichotomy {β₀ : ℝ} {g : ℝ → ℝ}
    {mu bBar : ℝ} (hmu : 0 < mu) (hAnti : AntitoneOn g (Set.Ici 0))
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2)
    (hbBar_pos : 0 < bBar) (hLo : ∀ b : ℝ, 0 < b → b < bBar → 1 < detReproductionNumber β₀ g mu b)
    (hHi : ∀ b : ℝ, bBar < b → detReproductionNumber β₀ g mu b < 1) :
    Filter.Tendsto (fun A : ℝ ↦ stochStationaryBirthRate β₀ g mu A / A)
      Filter.atTop (nhds bBar) := by
  obtain ⟨hβ₀_pos, hg0_pos⟩ := pos_params_of_R₀_gt_one hmu
    (nonneg_of_antitoneOn_tendsto_zero hAnti hLim 0 le_rfl) hR₀
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min ε (bBar / 2); let b₁ : ℝ := bBar - δ; let b₂ : ℝ := bBar + δ
  have hδ_pos : 0 < δ := lt_min hε (half_pos hbBar_pos)
  have hb₁_pos : 0 < b₁ := by dsimp only [b₁, δ]; linarith [min_le_right ε (bBar / 2)]
  have hb₂_pos : 0 < b₂ := by dsimp only [b₂]; linarith
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp ((tendsto_stochReproductionNumber_mul_area β₀ hmu hb₁_pos
    hAnti hLim).eventually (Ioi_mem_nhds (hLo b₁ hb₁_pos (by dsimp only [b₁]; linarith))))
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp ((tendsto_stochReproductionNumber_mul_area β₀ hmu hb₂_pos
    hAnti hLim).eventually (Iio_mem_nhds (hHi b₂ (by dsimp only [b₂]; linarith))))
  refine ⟨max 1 (max A₁ A₂), fun A hA ↦ ?_⟩
  have hA_pos : 0 < A := zero_lt_one.trans_le ((le_max_left _ _).trans hA)
  have hB_pos := stochStationaryBirthRate_pos hmu hA_pos hAnti hLim hR₀
  have hB_eq := stochReproductionNumber_stochStationaryBirthRate hmu hA_pos hAnti hLim hR₀
  have hStrictR := strictAntiOn_stochReproductionNumber hβ₀_pos hmu
    (antitone_seq_of_antitoneOn hA_pos hAnti) (tendsto_seq_of_tendsto hA_pos hLim)
    (by simpa using hg0_pos)
  have hR₁_gt := hA₁ A ((le_max_left A₁ A₂).trans ((le_max_right 1 _).trans hA))
  have hR₂_lt := hA₂ A ((le_max_right A₁ A₂).trans ((le_max_right 1 _).trans hA))
  have hb₁_A_lt : b₁ * A < stochStationaryBirthRate β₀ g mu A := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hB_eq] at hR₁_gt; linarith
    · linarith [hStrictR hB_pos (mul_pos hb₁_pos hA_pos) hlt]
  have hB_lt_b₂_A : stochStationaryBirthRate β₀ g mu A < b₂ * A := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hB_eq] at hR₂_lt; linarith
    · linarith [hStrictR (mul_pos hb₂_pos hA_pos) hB_pos hlt]
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hdiv1 := (lt_div_iff₀ hA_pos).mpr hb₁_A_lt; have hdiv2 := (div_lt_iff₀ hA_pos).mpr hB_lt_b₂_A
  dsimp only [b₁, b₂] at hdiv1 hdiv2; constructor <;> linarith [min_le_left ε (bBar / 2)]

/-- Large-area deterministic limit of the scaled stochastic stationary birth rate for a strictly
decreasing growth rate $g$ on $[0, \infty)$ with $g(z) \to 0$ as $z \to \infty$ and $R_0 > 1$:
for any positive deterministic stationary birth rate $\bar{b}$, $\bar{B}(A) / A \to \bar{b}$ as
$A \to \infty$. -/
theorem tendsto_stochStationaryBirthRate_div_area_of_strictAntiOn
    {β₀ : ℝ} {g : ℝ → ℝ} {mu bBar : ℝ}
    (hMu : 0 < mu) (hAnti : StrictAntiOn g (Set.Ici 0))
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0))
    (hR₀ : 1 < basicReproductionNumber (fun x ↦ β₀ * x) g mu 0)
    (hbBar_pos : 0 < bBar)
    (hbBar : detRenewalRHS (fun x ↦ β₀ * x) g mu 0 (fun _ ↦ bBar) 0 = bBar) :
    Filter.Tendsto (fun A : ℝ ↦ stochStationaryBirthRate β₀ g mu A / A)
      Filter.atTop (nhds bBar) := by
  rw [basicReproductionNumber_linear g hMu] at hR₀
  have hEq_one : detReproductionNumber β₀ g mu bBar = 1 := by
    have h1 := (detRenewalRHS_const_eq_self_iff (β := fun x ↦ β₀ * x) (g := g)
      (xₘ := 0) (bBar := bBar) (t := 0) hbBar_pos hMu).mp hbBar
    rw [detReproductionNumber_def, ← integral_const_mul]
    exact (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring).trans h1.symm
  exact tendsto_stochStationaryBirthRate_div_area_of_dichotomy hMu hAnti.antitoneOn hLim hR₀
    hbBar_pos
    (fun b hb hlt ↦ (detReproductionNumber_lt_one_iff_gt_of_strictAntiOn (b := b)
      hMu hAnti hLim hR₀ hbBar_pos hEq_one).1 hb hlt)
    (fun b hgt ↦ (detReproductionNumber_lt_one_iff_gt_of_strictAntiOn (b := b)
      hMu hAnti hLim hR₀ hbBar_pos hEq_one).2 hgt)

/-- Large-area deterministic limit of the scaled stochastic stationary birth rate for an antitone
growth rate $g$ on $[0, \infty)$ that is right-continuous at $0$ with $g(z) \to 0$ as
$z \to \infty$ and $R_0 > 1$: $\lim_{A \to \infty} \bar{B}(A) / A = \bar{b}$
(`detStationaryBirthRate`). -/
theorem tendsto_stochStationaryBirthRate_div_area {β₀ : ℝ} {g : ℝ → ℝ} {mu : ℝ}
    (hMu : 0 < mu) (hAnti : AntitoneOn g (Set.Ici 0))
    (hCont0 : ContinuousWithinAt g (Set.Ici 0) 0)
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0))
    (hR₀ : 1 < basicReproductionNumber (fun x ↦ β₀ * x) g mu 0) :
    Filter.Tendsto (fun A : ℝ ↦ stochStationaryBirthRate β₀ g mu A / A)
      Filter.atTop (nhds (detStationaryBirthRate β₀ g mu)) := by
  rw [basicReproductionNumber_linear g hMu] at hR₀
  exact tendsto_stochStationaryBirthRate_div_area_of_dichotomy hMu hAnti hLim hR₀
    (detStationaryBirthRate_pos hMu hAnti hCont0 hLim hR₀)
    (fun b hb hlt ↦ gt_one_of_lt_detStationaryBirthRate hMu hAnti hCont0 hLim hR₀ hb hlt)
    (fun b hgt ↦ lt_one_of_detStationaryBirthRate_lt hMu hAnti hCont0 hLim hR₀ hgt)

/-- Asymptotic transfer for an asymptotically equivalent birth rate: if
$\bar{B}_*(A) / \bar{B}(A) \to 1$ and $\bar{B}(A) / A \to \bar{b}$ as $A \to \infty$, then
$\bar{B}_*(A) / A \to \bar{b}$. -/
theorem tendsto_trueQuasiStationary_div_area_of_equiv {BStar : ℝ → ℝ} {β₀ : ℝ} {g : ℝ → ℝ}
    {mu bBar : ℝ}
    (hEquiv : Filter.Tendsto (fun A : ℝ ↦ BStar A / stochStationaryBirthRate β₀ g mu A)
      Filter.atTop (nhds 1))
    (hLim : Filter.Tendsto (fun A : ℝ ↦ stochStationaryBirthRate β₀ g mu A / A)
      Filter.atTop (nhds bBar)) :
    Filter.Tendsto (fun A : ℝ ↦ BStar A / A) Filter.atTop (nhds bBar) := by
  have hB_ne : ∀ᶠ A in Filter.atTop, stochStationaryBirthRate β₀ g mu A ≠ 0 :=
    (hEquiv.eventually (Ioi_mem_nhds zero_lt_one)).mono fun _ hpos hzero ↦ by
      rw [hzero, div_zero] at hpos; exact lt_irrefl 0 hpos
  have hmul := hEquiv.mul hLim; rw [one_mul] at hmul
  exact hmul.congr' (hB_ne.mono fun A hAne ↦ by field_simp [hAne])

/-! ### 3. Counterexamples to the $z \to 0^+$ Limit Condition -/

/-- No strictly positive antitone function on $[0, \infty)$ can converge to $0$ as $z \to 0^+$. -/
theorem not_exists_pos_antitoneOn_tendsto_zero_nhdsGT :
    ¬ ∃ g : ℝ → ℝ, (∀ z : ℝ, 0 ≤ z → 0 < g z) ∧ AntitoneOn g (Set.Ici 0) ∧
      Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rintro ⟨g, hpos, hAnti, hLim⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hLim.eventually (Iio_mem_nhds (hpos 1 zero_le_one))))
  set x : ℝ := min (δ / 2) 1; have hx_pos : 0 < x := lt_min (half_pos hδ_pos) zero_lt_one
  have hx_ball : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact (min_le_left _ _).trans_lt
      (half_lt_self hδ_pos)
  linarith [hδ hx_ball hx_pos, hAnti hx_pos.le zero_le_one (min_le_right _ _)]

/-- Step growth function dropping at zero: $g(z) = 1$ for $z \le 0$ and $0$ for $z > 0$. -/
def jumpAtZeroGrowth (z : ℝ) : ℝ := if z ≤ 0 then 1 else 0
theorem jumpAtZeroGrowth_def (z : ℝ) : jumpAtZeroGrowth z = if z ≤ 0 then 1 else 0 := by rfl
@[simp, grind =] theorem jumpAtZeroGrowth_apply (z : ℝ) :
    jumpAtZeroGrowth z = if z ≤ 0 then 1 else 0 := by rfl

/-- For $\beta_0 = 2$ and $\mu = 1$, `jumpAtZeroGrowth` satisfies $R_0 = 2 > 1$. -/
theorem basicReproductionNumber_jumpAtZeroGrowth_gt_one :
    1 < basicReproductionNumber (fun x ↦ 2 * x) jumpAtZeroGrowth 1 0 := by
  rw [basicReproductionNumber_linear jumpAtZeroGrowth zero_lt_one]; norm_num [jumpAtZeroGrowth_def]

/-- `jumpAtZeroGrowth` is nonnegative and antitone on $[0, \infty)$ with $g(z) \to 0$ as
$z \to 0^+$. -/
theorem jumpAtZeroGrowth_props :
    (∀ z : ℝ, 0 ≤ z → 0 ≤ jumpAtZeroGrowth z) ∧ AntitoneOn jumpAtZeroGrowth (Set.Ici 0) ∧
      Filter.Tendsto jumpAtZeroGrowth (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  ⟨fun z _ ↦ by rw [jumpAtZeroGrowth_def]; split_ifs <;> norm_num,
   fun x _ y _ hxy ↦ by rw [jumpAtZeroGrowth_def, jumpAtZeroGrowth_def]; split_ifs <;> linarith,
   tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
     (Eventually.of_forall fun _ hz ↦ by simp [not_le.mpr (Set.mem_Ioi.mp hz)]))⟩

/-- Under $\beta_0 = 2$ and $\mu = 1$, `jumpAtZeroGrowth` has no positive deterministic
stationary birth rate $\bar{b} > 0$. -/
theorem not_exists_pos_detStationaryBirthRate_jumpAtZeroGrowth :
    ¬ ∃ b : ℝ, 0 < b ∧ detReproductionNumber 2 jumpAtZeroGrowth 1 b = 1 := by
  rintro ⟨b, hb, hEq⟩
  have ⟨hnn, hAnti, _⟩ := jumpAtZeroGrowth_props
  rw [detReproductionNumber_eq_integral 2 zero_lt_one hb hAnti hnn, show ∫ x in (0 : ℝ)..(b / 1),
    jumpAtZeroGrowth x = 0 by rw [div_one, intervalIntegral.integral_of_le hb.le]; exact
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [not_le.mpr hx.1], mul_zero] at hEq
  norm_num at hEq

/-- Under $\beta_0 = 2$ and $\mu = 1$, the stochastic stationary birth rate $\bar{B}(A) / A$ for
`jumpAtZeroGrowth` converges to $0$ as $A \to \infty$. -/
theorem tendsto_stochStationaryBirthRate_div_area_jumpAtZeroGrowth :
    Filter.Tendsto (fun A : ℝ ↦ stochStationaryBirthRate 2 jumpAtZeroGrowth 1 A / A)
      Filter.atTop (nhds 0) := by
  have ⟨hnn, hAnti, _⟩ := jumpAtZeroGrowth_props
  have hSeq_lim : Filter.Tendsto jumpAtZeroGrowth Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hz ↦ by
      simp [not_le.mpr hz])
  have hR₀ : (1 : ℝ) < 2 * jumpAtZeroGrowth 0 / 1 ^ 2 := by norm_num [jumpAtZeroGrowth_def]
  have hB_le : ∀ A ≥ (1 : ℝ), 0 ≤ stochStationaryBirthRate 2 jumpAtZeroGrowth 1 A / A ∧
      stochStationaryBirthRate 2 jumpAtZeroGrowth 1 A / A ≤ 2 / A := fun A hA ↦ by
    have hA_pos : 0 < A := zero_lt_one.trans_le hA
    have hB_pos := stochStationaryBirthRate_pos zero_lt_one hA_pos hAnti hSeq_lim hR₀
    have hB_eq := stochReproductionNumber_stochStationaryBirthRate zero_lt_one hA_pos hAnti
      hSeq_lim hR₀
    set B := stochStationaryBirthRate 2 jumpAtZeroGrowth 1 A
    rw [stochReproductionNumber_eq_tsum_lowerIncompleteGamma 2 zero_lt_one hB_pos
      (fun m ↦ hnn _ (div_nonneg (Nat.cast_nonneg m) hA_pos.le)) ⟨1, fun m ↦ by
        rw [jumpAtZeroGrowth_def]; split_ifs <;> norm_num⟩, div_one, show (∑' m : ℕ,
        (jumpAtZeroGrowth ((m : ℝ) / A) / (m.factorial : ℝ)) *
          TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) B) = 1 - Real.exp (-B) by
        rw [tsum_eq_single 0 (fun m hm ↦ by simp [not_le.mpr (div_pos (Nat.cast_pos.mpr
          (Nat.pos_of_ne_zero hm)) hA_pos)])]; simp [TauCeti.lowerIncompleteGamma_one hB_pos.le],
      mul_one] at hB_eq
    have hexp_nn := (Real.exp_pos (-B)).le
    have h1 : 1 * B = 2 * (1 - Real.exp (-B)) := by field_simp [hB_pos.ne'] at hB_eq; linarith
    exact ⟨div_nonneg hB_pos.le hA_pos.le, div_le_div_of_nonneg_right (by linarith) hA_pos.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun A hA ↦ (hB_le A hA).1)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun A hA ↦ (hB_le A hA).2)

end Papers.arxiv_2404_14035

end
