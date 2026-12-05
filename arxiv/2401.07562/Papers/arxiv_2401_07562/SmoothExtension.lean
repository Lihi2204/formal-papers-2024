module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris. J. Oates, Toni Karvonen, Aretha L.
   Teckentrup, Marina Strocchi, Steven A. Niederer, "Probabilistic Richardson Extrapolation",
   arXiv:2401.07562 (v1), https://arxiv.org/abs/2401.07562v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_07562.ObjectivePriorSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Continuum Extensions of Discrete Sequences and GP Romberg Integration

Formalizes Section 2.5 and Appendix B.7 of Oates et al., *Probabilistic Richardson
Extrapolation* (`arXiv:2401.07562v1`), under standard Lean axioms:
* **Proposition 6**: `minCoord`, `minCoord_le`, `le_minCoord_iff`,
  `lt_minCoord_iff`, `exists_contDiff_smoothExtension`,
  `mem_naInformedSpace_of_scaledError_kolmogorov`, `exists_rkhs_smoothExtension`,
  `exists_naInformed_kolmogorov`.
* **Corollary 7 & benchmarks**:
  `tendsto_normalizedError_of_secondOrder`, `geometricSeq_satisfies_secondOrder`,
  `harmonicSeq_satisfies_secondOrder_one`, `three_le_harmonicSeq_diffRatio`,
  `not_tendsto_harmonicSeq_diffRatio_of_two_le`.
* **Example 8**: `trapezoidalRule`, `rombergTestFun`,
  `integral_rombergTestFun`, `trapezoidalRule_rombergTestFun`, `rombergExtension`,
  `rombergExtension_of_ne_zero`, `rombergExtension_zero_eq_integral`, `rombergExtension_inv_nat`,
  `rombergNormalizedError`, `rombergNormalizedError_of_ne_zero`,
  `rombergExtension_eq_add_sq_mul_normalizedError`, `contDiffOn_rombergNormalizedError`,
  `rombergGlobalNormalizedError`, `contDiff_rombergGlobalNormalizedError`,
  `rombergGlobalExtension`, `rombergGlobalExtension_zero`, `rombergGlobalExtension_inv_nat`,
  `exists_rkhs_rombergSmoothExtension`, `not_tendsto_romberg_discrete_diffRatio_three`.

## Formalization Notes
1. **Section 2.5, line 494 (`arXiv:2401.07562v1`)**: $x_n = 1/(n+1)$ satisfies Corollary 7 for
   $p = 1$, whereas $(x_n^{p+1} - x_{n+1}^{p+1})(x_n - x_{n+1})^{-p} \ge 3$ for all $p \ge 2$
   (`three_le_harmonicSeq_diffRatio`, `not_tendsto_harmonicSeq_diffRatio_of_two_le`).
2. **Section 2.5, Example 8 (`\label{ex: Romberg}`, line 511, `arXiv:2401.07562v1`)**: along
   $x_n = 1/(n+2)$ with $r = 2, p = 3$, $|e_n - e_{n+1}| / (x_n - x_{n+1})^3 \not\to 0$
   (`not_tendsto_romberg_discrete_diffRatio_three`); `rombergNormalizedError` is real-analytic on
   $(-\pi/5, \pi/5)$ (`contDiffOn_rombergNormalizedError`), and smooth cutoff blending gives a
   global $C^\infty(\mathbb{R})$ normalized error interpolating all $n \ge 1$ on arbitrary domains
   (`contDiff_rombergGlobalNormalizedError`, `exists_rkhs_rombergSmoothExtension`).
-/

@[expose] public section
open Set Filter Function Matrix InnerProductSpace Asymptotics
open scoped Topology BigOperators ContDiff Real InnerProductSpace
namespace Papers.arxiv_2401_07562

/-! ### 1. Multivariate $p$-Smooth Continuum Extension -/
section SmoothExtension
/-- Minimum coordinate $\min(\mathbf{z}) = \min_i z_i$ of $\mathbf{z} \in \mathbb{R}^d$. -/
def minCoord {d : ℕ} [NeZero d] (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i
/-- `minCoord z` bounds every coordinate `z i` from below. -/
lemma minCoord_le {d : ℕ} [NeZero d] (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    minCoord z ≤ z i := Finset.inf'_le _ (Finset.mem_univ i)
/-- Lower-bound characterization of `minCoord`. -/
@[simp, grind =] lemma le_minCoord_iff {d : ℕ} [NeZero d] {c : ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    c ≤ minCoord z ↔ ∀ i, c ≤ z i := by unfold minCoord; simp
/-- Strict lower-bound characterization of `minCoord`. -/
@[simp, grind =] lemma lt_minCoord_iff {d : ℕ} [NeZero d] {c : ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    c < minCoord z ↔ ∀ i, c < z i := by unfold minCoord; simp
private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable abbrev coord {d : ℕ} (i : Fin d) : Vec d →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i
private lemma pos_of_anti {u : ℕ → ℝ} (ha : ∀ n, u (n + 1) < u n) (hl : Tendsto u atTop (𝓝 0))
    (n : ℕ) : 0 < u n := lt_of_le_of_lt (le_of_tendsto hl <| eventually_atTop.mpr
  ⟨n + 1, fun _ hm ↦ (strictAnti_nat_of_succ_lt ha).antitone hm⟩) (ha n)
private noncomputable def boxStep (d : ℕ) (w : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, Real.smoothTransition (w i)
private lemma contDiff_boxStep (d : ℕ) {n : ℕ∞} : ContDiff ℝ n (boxStep d) :=
  contDiff_prod fun i _ ↦ (Real.smoothTransition.contDiff (n := n)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff
private noncomputable def diagScale {d : ℕ} (s : Fin d → ℝ) : Vec d →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ s i • coord i
private noncomputable def cellStep {d : ℕ} (x : ℕ → Vec d) (k : ℕ) (z : Vec d) : ℝ :=
  boxStep d (diagScale (fun i ↦ (x k i - x (k + 1) i)⁻¹) (z - x (k + 1)))
private lemma contDiff_cellStep {d : ℕ} (x : ℕ → Vec d) (k : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (cellStep x k) :=
  (contDiff_boxStep d).comp ((diagScale _).contDiff.comp (contDiff_id.sub contDiff_const))
private lemma cellStep_zero_le {d : ℕ} {x : ℕ → Vec d} (ha : ∀ n i, x (n + 1) i < x n i) {k : ℕ}
    {z : Vec d} {i : Fin d} (hzi : z i ≤ x (k + 1) i) : cellStep x k z = 0 := by
  unfold cellStep boxStep; exact Finset.prod_eq_zero (Finset.mem_univ i) <|
    Real.smoothTransition.zero_of_nonpos <| mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (sub_pos.mpr (ha k i)).le) (sub_nonpos.mpr hzi)
private lemma cellStep_one_ge {d : ℕ} {x : ℕ → Vec d} (ha : ∀ n i, x (n + 1) i < x n i) {k : ℕ}
    {z : Vec d} (hz : ∀ i, x k i ≤ z i) : cellStep x k z = 1 := by
  unfold cellStep boxStep; refine Finset.prod_eq_one fun i _ ↦ Real.smoothTransition.one_of_one_le
    (by change 1 ≤ (x k i - x (k + 1) i)⁻¹ * (z i - x (k + 1) i); rw [← div_eq_inv_mul,
      one_le_div (sub_pos.mpr (ha k i))]; linarith [hz i])
private lemma le_succ_of_cellStep_deriv_ne_zero {d : ℕ} {x : ℕ → Vec d}
    (ha : ∀ n i, x (n + 1) i < x n i) {m k k' : ℕ} (hm : 1 ≤ m) {z : Vec d}
    (hk : iteratedFDeriv ℝ m (cellStep x k) z ≠ 0)
    (hk' : iteratedFDeriv ℝ m (cellStep x k') z ≠ 0) : k' ≤ k + 1 := by
  by_contra hlt; have hge (i : Fin d) : x (k + 1) i ≤ z i := by
    by_contra h; refine hk ?_; have hev : cellStep x k =ᶠ[𝓝 z] (0 : Vec d → ℝ) := by
      filter_upwards [(isOpen_lt (coord i).continuous continuous_const).mem_nhds (not_le.mp h)]
        with u hu; exact cellStep_zero_le ha (le_of_lt hu)
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  have hz (i : Fin d) : x k' i < z i := lt_of_lt_of_le
    ((strictAnti_nat_of_succ_lt (f := fun n ↦ x n i) fun n ↦ ha n i) (by omega)) (hge i)
  have hev : cellStep x k' =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_all.mpr fun i ↦ (isOpen_lt continuous_const
      (coord i).continuous).mem_nhds (hz i)] with u hu; exact cellStep_one_ge ha fun i ↦ (hu i).le
  exact hk' (by
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]; rfl)
private lemma norm_iteratedFDeriv_cellStep_le {d : ℕ} [NeZero d] {x : ℕ → Vec d}
    (ha : ∀ n i, x (n + 1) i < x n i) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (z : Vec d),
      ‖iteratedFDeriv ℝ m (cellStep x k) z‖ ≤ C / minCoord (x k - x (k + 1)) ^ m := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := (-2 : ℝ)) (b := 2)
    ).exists_bound_of_continuousOn
      ((contDiff_boxStep d (n := (m : ℕ∞))).continuous_iteratedFDeriv le_rfl).norm.continuousOn
  let C : ℝ := max C₀ 0; have hC : 0 ≤ C := le_max_right _ _
  have h1d (t : ℝ) : ∃ c ∈ Set.Icc (-2 : ℝ) 2,
      ∀ᶠ r in 𝓝 t, Real.smoothTransition r = Real.smoothTransition (r - (t - c)) := by
    by_cases hn : t < -2
    · refine ⟨-2, ⟨le_rfl, by norm_num⟩, ?_⟩
      filter_upwards [gt_mem_nhds (by linarith : t < t + 1)] with r hr
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    · by_cases hp : 2 < t
      · refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
        filter_upwards [lt_mem_nhds (by linarith : t - 1 < t)] with r hr
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith)]
      · exact ⟨t, ⟨not_lt.mp hn, not_lt.mp hp⟩, Eventually.of_forall fun r ↦ by simp⟩
  have hb (w : Fin d → ℝ) : ‖iteratedFDeriv ℝ m (boxStep d) w‖ ≤ C := by
    choose c hc_mem hc_ev using fun i ↦ h1d (w i)
    have hev : boxStep d =ᶠ[𝓝 w] fun u ↦ boxStep d (u - (w - c)) := by
      filter_upwards [eventually_all.mpr fun i ↦
        (continuous_apply i).continuousAt.eventually (hc_ev i)] with u hu
      exact Finset.prod_congr rfl fun i _ ↦ hu i
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_comp_sub, sub_sub_cancel]
    have hw := hC₀ c fun i _ ↦ hc_mem i; rw [Real.norm_of_nonneg (norm_nonneg _)] at hw
    exact hw.trans (le_max_left _ _)
  refine ⟨C, hC, fun k z ↦ ?_⟩; let L := diagScale (fun i : Fin d ↦ (x k i - x (k + 1) i)⁻¹)
  have hδ : 0 < minCoord (x k - x (k + 1)) := lt_minCoord_iff.mpr fun i ↦ sub_pos.mpr (ha k i)
  have hL : ‖L‖ ≤ (minCoord (x k - x (k + 1)))⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le) fun u ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg u))).mpr fun i ↦ by
        have hui : ‖u i‖ ≤ ‖u‖ := by
          rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (u i))]; exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (f := fun j ↦ ‖u j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i))
        change ‖(x k i - x (k + 1) i)⁻¹ * u i‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr (ha k i)).le)]
        exact mul_le_mul (inv_anti₀ hδ (minCoord_le (x k - x (k + 1)) i)) hui (norm_nonneg _)
          (inv_nonneg.mpr hδ.le)
  change ‖iteratedFDeriv ℝ m (fun u ↦ (boxStep d ∘ L) (u - x (k + 1))) z‖ ≤ _
  rw [iteratedFDeriv_comp_sub,
    L.iteratedFDeriv_comp_right (contDiff_boxStep d (n := (m : ℕ∞))) _ le_rfl]
  calc ‖(iteratedFDeriv ℝ m (boxStep d) (L (z - x (k + 1)))).compContinuousLinearMap fun _ ↦ L‖
      ≤ C * (minCoord (x k - x (k + 1)))⁻¹ ^ m := by
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_fin]; exact mul_le_mul (hb _)
          (pow_le_pow_left₀ (norm_nonneg L) hL m) (pow_nonneg (norm_nonneg L) m) hC
    _ = C / minCoord (x k - x (k + 1)) ^ m := by rw [inv_pow, div_eq_mul_inv]
/-- Globally $C^p$ multivariate smooth extension of a scalar sequence along $\mathbf{x}_n \to
\mathbf{0}$ when $|e_n - e_{n+1}| / \min(\mathbf{x}_n - \mathbf{x}_{n+1})^p \to 0$. -/
theorem exists_contDiff_smoothExtension {d p : ℕ} [NeZero d] (hp : 1 ≤ p)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hx_anti : ∀ n i, x (n + 1) i < x n i)
    (hx_lim : Tendsto x atTop (𝓝 0)) {eSeq : ℕ → ℝ}
    (he : Tendsto (fun n ↦ |eSeq n - eSeq (n + 1)| / minCoord (x n - x (n + 1)) ^ p) atTop (𝓝 0)) :
    ∃ (e : EuclideanSpace ℝ (Fin d) → ℝ) (e_inf : ℝ),
      Tendsto eSeq atTop (𝓝 e_inf) ∧ ContDiff ℝ p e ∧ e 0 = e_inf ∧ ∀ n : ℕ, e (x n) = eSeq n := by
  classical
  have hxi (i : Fin d) : Tendsto (fun n ↦ x n i) atTop (𝓝 0) :=
    ((coord i).continuous.tendsto 0).comp hx_lim
  have hx_pos (n : ℕ) (i : Fin d) : 0 < x n i := pos_of_anti (fun m ↦ hx_anti m i) (hxi i) n
  let δ : ℕ → ℝ := fun n ↦ minCoord (x n - x (n + 1))
  have hδ_pos (n : ℕ) : 0 < δ n := lt_minCoord_iff.mpr fun i ↦ sub_pos.mpr (hx_anti n i)
  have hδ_le0 (n : ℕ) : δ n ≤ x n 0 - x (n + 1) 0 := minCoord_le (x n - x (n + 1)) 0
  have hδ_ev1 : ∀ᶠ n in atTop, δ n ≤ 1 := by
    filter_upwards [(hxi 0).eventually (gt_mem_nhds zero_lt_one)] with n (hn : x n 0 < 1)
    linarith [hδ_le0 n, hx_pos (n + 1) 0]
  have hstep : Summable (fun n ↦ x n 0 - x (n + 1) 0) :=
    ((hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ (sub_pos.mpr (hx_anti n 0)).le) (x 0 0)).mpr <| by
      simp_rw [Finset.sum_range_sub' (fun k ↦ x k 0)]
      simpa using (tendsto_const_nhds (x := x 0 0)).sub (hxi 0)).summable
  have habs_sum : Summable (fun n ↦ |eSeq n - eSeq (n + 1)|) := by
    refine Summable.of_norm_bounded_eventually_nat hstep ?_
    filter_upwards [hδ_ev1, he.eventually (gt_mem_nhds zero_lt_one)] with n hδ1 hrat
    rw [Real.norm_eq_abs, abs_abs]; exact (((div_lt_one (pow_pos (hδ_pos n) p)).mp hrat).le.trans
      (pow_le_of_le_one (hδ_pos n).le hδ1 (by omega))).trans (hδ_le0 n)
  have hsum : Summable (fun n ↦ eSeq n - eSeq (n + 1)) := habs_sum.of_abs
  let e_inf : ℝ := eSeq 0 - ∑' k, (eSeq k - eSeq (k + 1))
  have he_lim : Tendsto eSeq atTop (𝓝 e_inf) :=
    ((tendsto_const_nhds (x := eSeq 0)).sub hsum.hasSum.tendsto_sum_nat).congr fun N ↦ by
      rw [Finset.sum_range_sub' eSeq N]; ring
  let term : ℕ → Vec d → ℝ := fun k z ↦ (eSeq k - eSeq (k + 1)) * cellStep x k z
  have ht_le (k : ℕ) (z : Vec d) : ‖term k z‖ ≤ |eSeq k - eSeq (k + 1)| := by
    rw [Real.norm_eq_abs]; dsimp [term, cellStep, boxStep]
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
      (fun i _ ↦ Real.smoothTransition.nonneg _) fun i _ ↦ Real.smoothTransition.le_one _)
  have ht_sum (z : Vec d) : Summable (fun k ↦ term k z) :=
    Summable.of_norm_bounded habs_sum fun k ↦ ht_le k z
  let s : Vec d → ℝ := fun z ↦ ∑' k, term k z; let e : Vec d → ℝ := fun z ↦ e_inf + s z
  have he_zero : e 0 = e_inf := by
    simp [e, s, term, fun k ↦ cellStep_zero_le hx_anti (i := 0) (z := 0) (hx_pos (k + 1) 0).le]
  have he_nodes (n : ℕ) : e (x n) = eSeq n := by
    have hlow : ∀ k ∈ Finset.range n, term k (x n) = 0 := fun k hk ↦ by
      dsimp [term]; rw [cellStep_zero_le hx_anti (i := 0) ((strictAnti_nat_of_succ_lt
        (f := fun m ↦ x m 0) fun m ↦ hx_anti m 0).antitone
          (Nat.succ_le_of_lt (Finset.mem_range.mp hk))), mul_zero]
    have hhigh (k : ℕ) : term (k + n) (x n) = eSeq (k + n) - eSeq (k + n + 1) := by
      dsimp [term]; rw [cellStep_one_ge hx_anti fun i ↦ (strictAnti_nat_of_succ_lt
        (f := fun m ↦ x m i) fun m ↦ hx_anti m i).antitone (Nat.le_add_left n k), mul_one]
    have htsum_eq : s (x n) = ∑' k, (eSeq (k + n) - eSeq (k + n + 1)) := by
      dsimp [s]; rw [← (ht_sum (x n)).sum_add_tsum_nat_add n, Finset.sum_eq_zero hlow, zero_add]
      exact tsum_congr hhigh
    dsimp [e, e_inf]; linarith [hsum.sum_add_tsum_nat_add n, Finset.sum_range_sub' eSeq n]
  let partialS : ℕ → Vec d → ℝ := fun N z ↦ ∑ k ∈ Finset.range N, term k z
  have hp_smooth (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (partialS N) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_cellStep x k)
  let P : Vec d → FormalMultilinearSeries ℝ (Vec d) ℝ := fun z ↦ fun
    | 0 => (continuousMultilinearCurryFin0 ℝ (Vec d) ℝ).symm (s z)
    | m + 1 => ∑' k : ℕ, (eSeq k - eSeq (k + 1)) • iteratedFDeriv ℝ (m + 1) (cellStep x k) z
  have hp_deriv (N m : ℕ) (z : Vec d) : iteratedFDeriv ℝ (m + 1) (partialS N) z = ∑ k ∈
      Finset.range N, (eSeq k - eSeq (k + 1)) • iteratedFDeriv ℝ (m + 1) (cellStep x k) z := by
    have hs (S : Finset ℕ) : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (fun w ↦ ∑ k ∈ S, term k w) :=
      ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_cellStep x k)
    dsimp only [partialS]; induction Finset.range N using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have hf : (fun w ↦ ∑ k ∈ insert a t, term k w) = term a + fun w ↦ ∑ k ∈ t, term k w := by
        ext w; simp [Finset.sum_insert ha]
      have hta : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (term a) :=
        contDiff_const.mul (contDiff_cellStep x a)
      rw [hf, iteratedFDeriv_add_apply hta.contDiffAt (hs t).contDiffAt, Finset.sum_insert ha, ← ih]
      congr 1; exact iteratedFDeriv_const_smul_apply (a := eSeq a - eSeq (a + 1))
        (contDiff_cellStep x a (n := ((m + 1 : ℕ) : ℕ∞))).contDiffAt
  have hunif (m : ℕ) (hmp : m ≤ p) :
      TendstoUniformly (fun N z ↦ iteratedFDeriv ℝ m (partialS N) z) (fun z ↦ P z m) atTop := by
    cases m with
    | zero =>
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      have htail : Tendsto (fun N ↦ ∑' k, |eSeq (k + N) - eSeq (k + N + 1)|) atTop (𝓝 0) := by
        simp_rw [fun N ↦ eq_sub_iff_add_eq'.mpr (habs_sum.sum_add_tsum_nat_add N)]; simpa using
          (tendsto_const_nhds (x := ∑' k, |eSeq k - eSeq (k + 1)|)).sub
            habs_sum.hasSum.tendsto_sum_nat
      filter_upwards [htail.eventually (gt_mem_nhds hε)] with N hN z
      have hpN0 : iteratedFDeriv ℝ 0 (partialS N) z =
          (continuousMultilinearCurryFin0 ℝ (Vec d) ℝ).symm (partialS N z) := by
        rw [iteratedFDeriv_zero_eq_comp]; rfl
      change dist (P z 0) (iteratedFDeriv ℝ 0 (partialS N) z) < ε
      have hdiff_s : s z - partialS N z = ∑' k, term (k + N) z := by
        dsimp [s, partialS]; linarith [(ht_sum z).sum_add_tsum_nat_add N]
      rw [hpN0, show P z 0 = (continuousMultilinearCurryFin0 ℝ (Vec d) ℝ).symm (s z) from rfl,
        dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, hdiff_s]
      have hsh := (ht_sum z).comp_injective (add_left_injective N)
      exact lt_of_le_of_lt ((norm_tsum_le_tsum_norm hsh.norm).trans <| Summable.tsum_le_tsum
        (fun k ↦ ht_le (k + N) z) hsh.norm (habs_sum.comp_injective (add_left_injective N))) hN
    | succ m =>
      obtain ⟨C, hC, hCb⟩ := norm_iteratedFDeriv_cellStep_le hx_anti (m + 1)
      let u : ℕ → ℝ := fun k ↦ C * (|eSeq k - eSeq (k + 1)| / δ k ^ p)
      have hu_lim : Tendsto u atTop (𝓝 0) := by simpa [u] using he.const_mul C
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hδ_ev1
      have ht_norm (k : ℕ) (hk : K₁ ≤ k) (z : Vec d) :
          ‖(eSeq k - eSeq (k + 1)) • iteratedFDeriv ℝ (m + 1) (cellStep x k) z‖ ≤ u k := by
        rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left ((hCb k z).trans
          (div_le_div_of_nonneg_left hC (pow_pos (hδ_pos k) p)
            (pow_le_pow_of_le_one (hδ_pos k).le (hK₁ k hk) hmp))) (abs_nonneg _)).trans_eq
              (by dsimp [u]; ring)
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hu_lim.eventually (gt_mem_nhds (half_pos hε)))
      refine eventually_atTop.mpr ⟨max K₁ K₂, fun N hN z ↦ ?_⟩
      let g : ℕ → (Vec d) [×(m + 1)]→L[ℝ] ℝ :=
        fun k ↦ (eSeq k - eSeq (k + 1)) • iteratedFDeriv ℝ (m + 1) (cellStep x k) z
      rw [show P z (m + 1) = ∑' k, g k from rfl, hp_deriv N m z, dist_eq_norm]
      change ‖(∑' k, g k) - ∑ k ∈ Finset.range N, g k‖ < ε
      let k₀ := if hex : ∃ k, iteratedFDeriv ℝ (m + 1) (cellStep x k) z ≠ 0 then Nat.find hex else 0
      have hsupp (k : ℕ) (hk_not : k ∉ ({k₀, k₀ + 1} : Finset ℕ)) : g k = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
        by_cases hzero : iteratedFDeriv ℝ (m + 1) (cellStep x k) z = 0
        · simp [g, hzero]
        · exfalso; have hex : ∃ j, iteratedFDeriv ℝ (m + 1) (cellStep x j) z ≠ 0 := ⟨k, hzero⟩
          simp only [k₀, hex, ↓reduceDIte] at hk_not; have := le_succ_of_cellStep_deriv_ne_zero
            hx_anti (Nat.succ_pos m) (Nat.find_spec hex) hzero; have := Nat.find_min' hex hzero
          omega
      have hg_eq (k : ℕ) :
          g k = (if k = k₀ then g k₀ else 0) + (if k = k₀ + 1 then g (k₀ + 1) else 0) := by
        rcases eq_or_ne k k₀ with rfl | h0
        · simp
        · rcases eq_or_ne k (k₀ + 1) with rfl | h1
          · simp
          · simp [h0, h1, hsupp k (by simp [h0, h1])]
      have htsum_g : ∑' k, g k = g k₀ + g (k₀ + 1) :=
        (tsum_eq_sum hsupp).trans (Finset.sum_pair (by omega))
      have hsum_g : ∑ k ∈ Finset.range N, g k =
          (if k₀ < N then g k₀ else 0) + (if k₀ + 1 < N then g (k₀ + 1) else 0) :=
        (Finset.sum_congr rfl fun k _ ↦ hg_eq k).trans (by simp [Finset.sum_add_distrib])
      have hbd (j : ℕ) : ‖g j - if j < N then g j else 0‖ < ε / 2 := by
        split_ifs with hj
        · simp [half_pos hε]
        · rw [sub_zero]; exact lt_of_le_of_lt (ht_norm j ((le_max_left K₁ K₂).trans (hN.trans
            (not_lt.mp hj))) z) (hK₂ j ((le_max_right K₁ K₂).trans (hN.trans (not_lt.mp hj))))
      rw [htsum_g, hsum_g, add_sub_add_comm]; exact (norm_add_le _ _).trans_lt
        (by linarith [hbd k₀, hbd (k₀ + 1)])
  have hftaylor : HasFTaylorSeriesUpTo (p : ℕ∞) s P :=
    ⟨fun z ↦ (continuousMultilinearCurryFin0 ℝ (Vec d) ℝ).apply_symm_apply (s z), fun m hm z ↦ by
      have hm_lt : m < p := by exact_mod_cast hm
      exact hasFDerivAt_of_tendstoUniformly ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) ↦ Vec d) ℝ).isometry.uniformContinuous.comp_tendstoUniformly
          (hunif (m + 1) (by omega))) (fun N y ↦ (hp_smooth N).ftaylorSeries.fderiv m
            (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) y)
              (fun y ↦ (hunif m (by omega)).tendsto_at y) z, fun m hm ↦
      (hunif m (by exact_mod_cast hm)).continuous <| (Eventually.of_forall fun N ↦
        (hp_smooth N).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).frequently⟩
  exact ⟨e, e_inf, he_lim, contDiff_const.add hftaylor.contDiff, he_zero, he_nodes⟩
private lemma exists_scaledError_kolmogorov_le {α : Type*} {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) (h : hke.KolmogorovSpace) :
    let : RKHS ℝ hke.KolmogorovSpace α ℝ := hke.rkhs
    let hkb := posSemidef_scaledErrorKernel b hke
    let : RKHS ℝ hkb.KolmogorovSpace α ℝ := hkb.rkhs
    ∃ g : hkb.KolmogorovSpace, (∀ x : α, g x = b x * h x) ∧ ‖g‖ ≤ ‖h‖ := by
  let : RKHS ℝ hke.KolmogorovSpace α ℝ := hke.rkhs
  let hkb := posSemidef_scaledErrorKernel b hke
  let : RKHS ℝ hkb.KolmogorovSpace α ℝ := hkb.rkhs
  let φ : α → hke.KolmogorovSpace := fun x ↦ b x • hke.kolmogorovFeature x
  have hφ (x y : α) : ⟪φ x, φ y⟫_ℝ = scaledErrorKernel b ke x y := by
    simp only [φ, real_inner_smul_left, real_inner_smul_right, hke.inner_kolmogorovFeature,
      scaledErrorKernel_def]
    ring
  let T_iso := hkb.kolmogorovIsometry φ hφ
  let T := T_iso.toContinuousLinearMap
  let g : hkb.KolmogorovSpace := T.adjoint h
  have hg_eval (x : α) : g x = b x * h x := by
    rw [hkb.rkhs_apply, ContinuousLinearMap.adjoint_inner_right,
      show T (hkb.kolmogorovFeature x) = φ x from hkb.kolmogorovIsometry_apply φ hφ x]
    simp only [φ, real_inner_smul_left, hke.rkhs_apply]
  have hg_norm : ‖g‖ ≤ ‖h‖ := by
    have hsq : ‖g‖ ^ 2 ≤ ‖g‖ * ‖h‖ :=
      calc ‖g‖ ^ 2 = ⟪g, T.adjoint h⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
        _ = ⟪T g, h⟫_ℝ := ContinuousLinearMap.adjoint_inner_right T g h
        _ ≤ ‖T g‖ * ‖h‖ := real_inner_le_norm (T g) h
        _ = ‖g‖ * ‖h‖ := by rw [show T g = T_iso g from rfl, T_iso.norm_map]
    rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
    · rw [← hg0]; exact norm_nonneg h
    · nlinarith
  exact ⟨g, hg_eval, hg_norm⟩
/-- For any positive-semidefinite kernel $k_e$, error-bound function $b$ with $b(z_0) = 0$, shift
$\mu \in \mathbb{R}$, and $h \in \mathcal{H}_{k_e}$, the function $x \mapsto \mu + b(x) h(x)$
belongs to `naInformedSpace` for `scaledErrorKernel b ke` with seminorm at most $\|h\|$. -/
theorem mem_naInformedSpace_of_scaledError_kolmogorov {α : Type*} {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) {z₀ : α} (hb₀ : b z₀ = 0) (μ : ℝ) (h : hke.KolmogorovSpace) :
    let : RKHS ℝ hke.KolmogorovSpace α ℝ := hke.rkhs
    let hkb := posSemidef_scaledErrorKernel b hke
    let : RKHS ℝ hkb.KolmogorovSpace α ℝ := hkb.rkhs
    (fun x ↦ μ + b x * h x) ∈ naInformedSpace hkb.KolmogorovSpace ∧
      naInformedSeminorm hkb.KolmogorovSpace z₀ (fun x ↦ μ + b x * h x) ≤ ‖h‖ := by
  intro _ hkb _
  obtain ⟨g, hg_eval, hg_norm⟩ := exists_scaledError_kolmogorov_le (b := b) hke h
  have hfg : (fun x ↦ μ + b x * h x) = fun x ↦ μ + g x := by ext x; rw [hg_eval x]
  have hmem : (fun x ↦ μ + g x) ∈ naInformedSpace hkb.KolmogorovSpace :=
    (mem_naInformedSpace_iff_exists_centered hkb.rkhs_kernel_one hb₀).mpr ⟨g, fun _ ↦ by
      rw [apply_eq_zero_of_scaledErrorKernel_zero hkb.KolmogorovSpace hkb.rkhs_kernel_one hb₀ g,
        add_zero]⟩
  rw [hfg]
  exact ⟨hmem, (naInformedSeminorm_const_add hkb.rkhs_kernel_one hb₀ μ g).trans_le hg_norm⟩
/-- Multivariate $p$-smooth continuum extension in $\mathcal{H}_{k_e}(\mathcal{X})$ and
`naInformedSpace`, bounding `naInformedSeminorm` by $\|h\|$. -/
theorem exists_rkhs_smoothExtension {d p : ℕ} [NeZero d] (hp : 1 ≤ p)
    {X : Set (EuclideanSpace ℝ (Fin d))} {ke : ↥X → ↥X → ℝ} (hke : Matrix.PosSemidef ke)
    (hCp : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ p g X → ∃ h : hke.KolmogorovSpace,
      let : RKHS ℝ hke.KolmogorovSpace ↥X ℝ := hke.rkhs; ∀ u : ↥X, h u = g u.1)
    {b : EuclideanSpace ℝ (Fin d) → ℝ} (hb0 : b 0 = 0) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx_mem : ∀ n, x n ∈ X) (hx_anti : ∀ n i, x (n + 1) i < x n i)
    (hx_lim : Tendsto x atTop (𝓝 0)) {y : ℕ → ℝ} {y_inf : ℝ} (hy_lim : Tendsto y atTop (𝓝 y_inf))
    (hbx : ∀ n, b (x n) ≠ 0) (he : Tendsto (fun n ↦
      |(y n - y_inf) / b (x n) - (y (n + 1) - y_inf) / b (x (n + 1))| /
        minCoord (x n - x (n + 1)) ^ p) atTop (𝓝 0)) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : hke.KolmogorovSpace),
      let : RKHS ℝ hke.KolmogorovSpace ↥X ℝ := hke.rkhs
      let hkb := posSemidef_scaledErrorKernel (fun u : ↥X ↦ b u.1) hke
      let : RKHS ℝ hkb.KolmogorovSpace ↥X ℝ := hkb.rkhs
      f 0 = y_inf ∧ (∀ n : ℕ, f (x n) = y n) ∧ Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f 0)) ∧
      (∀ n : ℕ, h ⟨x n, hx_mem n⟩ = (y n - y_inf) / b (x n)) ∧
      (∀ u : ↥X, f u.1 = f 0 + b u.1 * h u) ∧
      (∀ h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X,
        (fun u : ↥X ↦ f u.1) ∈ naInformedSpace hkb.KolmogorovSpace ∧
          naInformedSeminorm hkb.KolmogorovSpace ⟨0, h0⟩ (fun u : ↥X ↦ f u.1) ≤ ‖h‖) := by
  obtain ⟨e, -, -, he_smooth, -, he_nodes⟩ := exists_contDiff_smoothExtension hp hx_anti hx_lim he
  obtain ⟨h, hh⟩ := hCp e he_smooth.contDiffOn
  let : RKHS ℝ hke.KolmogorovSpace ↥X ℝ := hke.rkhs
  let f : Vec d → ℝ := fun z ↦ y_inf + b z * e z
  have hf0 : f 0 = y_inf := by simp [f, hb0]
  have hfn (n : ℕ) : f (x n) = y n := by dsimp [f]; rw [he_nodes n, mul_div_cancel₀ _ (hbx n)]; ring
  have hfeq : (fun u : ↥X ↦ f u.1) = fun u : ↥X ↦ f 0 + b u.1 * h u := by
    ext u; rw [hf0, hh u]
  refine ⟨f, h, hf0, hfn, by simp_rw [hfn, hf0]; exact hy_lim,
    fun n ↦ (hh ⟨x n, hx_mem n⟩).trans (he_nodes n), fun u ↦ congrFun hfeq u, fun h0 ↦ ?_⟩
  rw [hfeq]
  exact mem_naInformedSpace_of_scaledError_kolmogorov (b := fun u : ↥X ↦ b u.1) hke
    (z₀ := ⟨0, h0⟩) hb0 (f 0) h
/-- Any function $u \mapsto y_\infty + b(u) h(u)$ with $h \in \mathcal{H}_{k_e}(\mathcal{X})$ lies
in the Kolmogorov RKHS of `naInformedKernel σ k₀ b ke` whenever $\sigma \ne 0$ and $k_0 \ne 0$. -/
theorem exists_naInformed_kolmogorov {α : Type*} {ke : α → α → ℝ} (hke : Matrix.PosSemidef ke)
    (b : α → ℝ) {σ k₀ : ℝ} (hσ : σ ≠ 0) (hk₀ : k₀ ≠ 0) (y_inf : ℝ) (h : hke.KolmogorovSpace) :
    let hk := posSemidef_naInformedKernel σ k₀ b hke
    let : RKHS ℝ hke.KolmogorovSpace α ℝ := hke.rkhs
    let : RKHS ℝ hk.KolmogorovSpace α ℝ := hk.rkhs
    ∃ F : hk.KolmogorovSpace, ∀ u : α, F u = y_inf + b u * h u := by
  let : RKHS ℝ hke.KolmogorovSpace α ℝ := hke.rkhs
  let hk := posSemidef_naInformedKernel σ k₀ b hke; let : RKHS ℝ hk.KolmogorovSpace α ℝ := hk.rkhs
  let φ : α → WithLp 2 (ℝ × hke.KolmogorovSpace) :=
    fun u ↦ WithLp.toLp 2 (σ * k₀, (σ * b u) • hke.kolmogorovFeature u)
  have hφ (u v : α) : ⟪φ u, φ v⟫_ℝ = naInformedKernel σ k₀ b ke u v := by
    rw [WithLp.prod_inner_apply]; simp only [φ, RCLike.inner_apply, conj_trivial,
      real_inner_smul_left, real_inner_smul_right, hke.inner_kolmogorovFeature,
      naInformedKernel_def, scaledErrorKernel_def]; ring
  let T := (hk.kolmogorovIsometry φ hφ).toContinuousLinearMap
  refine ⟨T.adjoint (WithLp.toLp 2 (y_inf / (σ * k₀), σ⁻¹ • h)), fun u ↦ ?_⟩
  rw [hk.rkhs_apply, ContinuousLinearMap.adjoint_inner_right,
    show T (hk.kolmogorovFeature u) = φ u from hk.kolmogorovIsometry_apply φ hφ u,
    WithLp.prod_inner_apply]
  simp only [φ, RCLike.inner_apply, conj_trivial, real_inner_smul_left, real_inner_smul_right]
  rw [div_mul_cancel₀ y_inf (mul_ne_zero hσ hk₀), show σ⁻¹ * (σ * b u *
    ⟪hke.kolmogorovFeature u, h⟫_ℝ) = b u * h u by rw [hke.rkhs_apply]; field_simp [hσ]]
end SmoothExtension

/-! ### 2. Univariate Polynomial Expansion Conditions and Sequence Benchmarks -/
section SecondOrderAndBenchmarks
/-- Sufficient conditions in dimension $d = 1$ for $|e_n - e_{n+1}| / (x_n - x_{n+1})^p \to 0$
under $y_n = y_\infty + C_1 x_n^r + C_2 x_n^{r + p + 1} + O(x_n^{r + p + 2})$. -/
theorem tendsto_normalizedError_of_secondOrder {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) {x y : ℕ → ℝ}
    (hx_anti : ∀ n, x (n + 1) < x n) (hx_lim : Tendsto x atTop (𝓝 0))
    (hx_diff : Tendsto (fun n ↦ (x n ^ (p + 1) - x (n + 1) ^ (p + 1)) / (x n - x (n + 1)) ^ p)
      atTop (𝓝 0))
    (hx_tail : Tendsto (fun n ↦ x (n + 1) ^ (p + 2) / (x (n + 1) - x n) ^ p) atTop (𝓝 0))
    {y_inf C₁ C₂ : ℝ} (hy : (fun n ↦ y n - (y_inf + C₁ * x n ^ r + C₂ * x n ^ (r + p + 1)))
      =O[atTop] (fun n ↦ x n ^ (r + p + 2))) :
    Tendsto y atTop (𝓝 y_inf) ∧ Tendsto (fun n ↦ |(y n - y_inf) / x n ^ r -
      (y (n + 1) - y_inf) / x (n + 1) ^ r| / (x n - x (n + 1)) ^ p) atTop (𝓝 0) := by
  have hx_pos : ∀ n, 0 < x n := pos_of_anti hx_anti hx_lim
  let R : ℕ → ℝ := fun n ↦ y n - (y_inf + C₁ * x n ^ r + C₂ * x n ^ (r + p + 1))
  have hy_eq (n : ℕ) : y n = y_inf + C₁ * x n ^ r + C₂ * x n ^ (r + p + 1) + R n := by
    dsimp [R]; ring
  have hR_lim : Tendsto R atTop (𝓝 0) :=
    hy.trans_tendsto <| by simpa [zero_pow (by omega : r + p + 2 ≠ 0)] using hx_lim.pow (r + p + 2)
  have hy_lim : Tendsto y atTop (𝓝 y_inf) := by
    have h1 : Tendsto (fun n ↦ C₁ * x n ^ r) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : r ≠ 0)] using (hx_lim.pow r).const_mul C₁
    have h2 : Tendsto (fun n ↦ C₂ * x n ^ (r + p + 1)) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : r + p + 1 ≠ 0)] using (hx_lim.pow (r + p + 1)).const_mul C₂
    simpa using
      ((((tendsto_const_nhds (x := y_inf)).add h1).add h2).add hR_lim).congr fun n ↦ (hy_eq n).symm
  obtain ⟨M, -, hM_ev⟩ := hy.exists_nonneg; rw [Asymptotics.isBigOWith_iff] at hM_ev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hM_ev
  have ht_pos : Tendsto (fun n ↦ x (n + 1) ^ (p + 2) / (x n - x (n + 1)) ^ p) atTop (𝓝 0) := by
    have hn := hx_tail.norm; rw [norm_zero] at hn; exact hn.congr fun n ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx_pos (n + 1)) (p + 2)), abs_pow,
        abs_sub_comm, abs_of_pos (sub_pos.mpr (hx_anti n))]
  have hh_pos : Tendsto (fun n ↦ x n ^ (p + 2) / (x n - x (n + 1)) ^ p) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (2 : ℝ) ^ p * x n ^ 2) atTop (𝓝 0) := by
      simpa using (hx_lim.pow 2).const_mul ((2 : ℝ) ^ p)
    have h2' : Tendsto (fun n ↦ (2 : ℝ) ^ p * x n ^ 2 +
        (2 : ℝ) ^ (p + 2) * (x (n + 1) ^ (p + 2) / (x n - x (n + 1)) ^ p)) atTop (𝓝 0) := by
      simpa using h1.add (ht_pos.const_mul ((2 : ℝ) ^ (p + 2)))
    refine squeeze_zero (fun n ↦ div_nonneg (pow_nonneg (hx_pos n).le _)
      (pow_nonneg (sub_pos.mpr (hx_anti n)).le p)) (fun n ↦ ?_) h2'
    have hdp : 0 < x n - x (n + 1) := sub_pos.mpr (hx_anti n)
    by_cases hhalf : x (n + 1) ≤ x n / 2
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (div_nonneg
        (pow_nonneg (hx_pos (n + 1)).le _) (pow_nonneg hdp.le p)))
      exact (div_le_div_of_nonneg_left (pow_nonneg (hx_pos n).le _) (pow_pos (half_pos (hx_pos n))
        p) (pow_le_pow_left₀ (half_pos (hx_pos n)).le (by linarith) p)).trans_eq
          (by rw [div_pow, pow_add]; field_simp [pow_ne_zero p (hx_pos n).ne'])
    · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sq_nonneg _)) ?_
      rw [← mul_div_assoc, ← mul_pow]; exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (hx_pos n).le (by linarith) (p + 2)) (pow_nonneg hdp.le p)
  have hup_lim : Tendsto (fun n ↦ |C₂| * ((x n ^ (p + 1) - x (n + 1) ^ (p + 1)) /
      (x n - x (n + 1)) ^ p) + M * (x n ^ (p + 2) / (x n - x (n + 1)) ^ p) +
      M * (x (n + 1) ^ (p + 2) / (x n - x (n + 1)) ^ p)) atTop (𝓝 0) := by
    simpa using ((hx_diff.const_mul |C₂|).add (hh_pos.const_mul M)).add (ht_pos.const_mul M)
  refine ⟨hy_lim, squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (abs_nonneg _)
    (pow_nonneg (sub_pos.mpr (hx_anti n)).le p)) (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩) hup_lim⟩
  have he_eq (m : ℕ) : (y m - y_inf) / x m ^ r = C₁ + C₂ * x m ^ (p + 1) + R m / x m ^ r := by
    rw [hy_eq m, show r + p + 1 = r + (p + 1) by omega, pow_add (x m) r (p + 1)]
    field_simp [pow_ne_zero r (hx_pos m).ne']; ring
  have hR_div (m : ℕ) (hm : N₀ ≤ m) : |R m / x m ^ r| ≤ M * x m ^ (p + 2) := by
    have hb := hN₀ m hm; simp only [Real.norm_eq_abs, abs_of_pos (pow_pos (hx_pos m) _)] at hb
    rw [abs_div, abs_of_pos (pow_pos (hx_pos m) r), div_le_iff₀ (pow_pos (hx_pos m) r)]
    exact hb.trans_eq (by rw [show r + p + 2 = (p + 2) + r by omega, pow_add]; ring)
  rw [he_eq n, he_eq (n + 1), show C₁ + C₂ * x n ^ (p + 1) + R n / x n ^ r -
    (C₁ + C₂ * x (n + 1) ^ (p + 1) + R (n + 1) / x (n + 1) ^ r) =
    C₂ * (x n ^ (p + 1) - x (n + 1) ^ (p + 1)) + R n / x n ^ r - R (n + 1) / x (n + 1) ^ r by ring]
  have hp1_pos : 0 ≤ x n ^ (p + 1) - x (n + 1) ^ (p + 1) :=
    sub_nonneg.mpr (pow_le_pow_left₀ (hx_pos (n + 1)).le (hx_anti n).le (p + 1))
  have ht1 := abs_sub (C₂ * (x n ^ (p + 1) - x (n + 1) ^ (p + 1)) + R n / x n ^ r)
    (R (n + 1) / x (n + 1) ^ r)
  have ht2 := abs_add_le (C₂ * (x n ^ (p + 1) - x (n + 1) ^ (p + 1))) (R n / x n ^ r)
  rw [abs_mul, abs_of_nonneg hp1_pos] at ht2
  have habs : |C₂ * (x n ^ (p + 1) - x (n + 1) ^ (p + 1)) + R n / x n ^ r -
      R (n + 1) / x (n + 1) ^ r| ≤ |C₂| * (x n ^ (p + 1) - x (n + 1) ^ (p + 1)) +
        M * x n ^ (p + 2) + M * x (n + 1) ^ (p + 2) := by
    linarith [hR_div n hn, hR_div (n + 1) (by omega)]
  exact (div_le_div_of_nonneg_right habs (pow_nonneg (sub_pos.mpr (hx_anti n)).le p)).trans_eq
    (by ring)
/-- Geometric sequences $x_n = (\lambda^{n+1})^{-1}$ ($\lambda > 1$) satisfy all asymptotic
difference-quotient hypotheses for every $p \in \mathbb{N}$. -/
theorem geometricSeq_satisfies_secondOrder {lam : ℝ} (hlam : 1 < lam) (p : ℕ) :
    let x : ℕ → ℝ := fun n ↦ (lam ^ (n + 1))⁻¹
    (∀ n, x (n + 1) < x n) ∧ Tendsto x atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (x n ^ (p + 1) - x (n + 1) ^ (p + 1)) / (x n - x (n + 1)) ^ p) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ x (n + 1) ^ (p + 2) / (x (n + 1) - x n) ^ p) atTop (𝓝 0) := by
  let q : ℝ := lam⁻¹; have hq_pos : 0 < q := inv_pos.mpr (zero_lt_one.trans hlam)
  have hq_lt : q < 1 := inv_lt_one_of_one_lt₀ hlam; let x : ℕ → ℝ := fun n ↦ (lam ^ (n + 1))⁻¹
  have hx_eq (n : ℕ) : x n = q ^ (n + 1) := (inv_pow lam (n + 1)).symm
  have hx_succ (n : ℕ) : x (n + 1) = q * x n := by rw [hx_eq (n + 1), hx_eq n, pow_succ']
  have hx_pos (n : ℕ) : 0 < x n := by rw [hx_eq]; exact pow_pos hq_pos (n + 1)
  have hx_anti (n : ℕ) : x (n + 1) < x n := by
    rw [hx_succ]; exact mul_lt_of_lt_one_left (hx_pos n) hq_lt
  have hx_lim : Tendsto x atTop (𝓝 0) := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le
    hq_lt).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ (hx_eq n).symm
  refine ⟨hx_anti, hx_lim, ?_, ?_⟩
  · have hfn : (fun n ↦ (x n ^ (p + 1) - x (n + 1) ^ (p + 1)) / (x n - x (n + 1)) ^ p) =
        fun n ↦ ((1 - q ^ (p + 1)) / (1 - q) ^ p) * x n := by
      ext n
      rw [hx_succ n, show x n - q * x n = (1 - q) * x n by ring, mul_pow, mul_pow,
        pow_succ (x n) p]
      field_simp [sub_ne_zero.mpr hq_lt.ne', (hx_pos n).ne']
    rw [hfn]; simpa using hx_lim.const_mul ((1 - q ^ (p + 1)) / (1 - q) ^ p)
  · have hfn : (fun n ↦ x (n + 1) ^ (p + 2) / (x (n + 1) - x n) ^ p) =
        fun n ↦ (q ^ (p + 2) / (q - 1) ^ p) * x n ^ 2 := by
      ext n
      rw [hx_succ n, show q * x n - x n = (q - 1) * x n by ring, mul_pow, mul_pow,
        pow_add (x n) p 2]
      field_simp [sub_ne_zero.mpr hq_lt.ne, (hx_pos n).ne']
    rw [hfn]; simpa using (hx_lim.pow 2).const_mul (q ^ (p + 2) / (q - 1) ^ p)
/-- The harmonic sequence $x_n = 1 / (n + 1)$ satisfies the univariate difference-quotient
hypotheses when $p = 1$. -/
theorem harmonicSeq_satisfies_secondOrder_one :
    let x : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    (∀ n, x (n + 1) < x n) ∧ Tendsto x atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (x n ^ 2 - x (n + 1) ^ 2) / (x n - x (n + 1)) ^ 1) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ x (n + 1) ^ 3 / (x (n + 1) - x n) ^ 1) atTop (𝓝 0) := by
  let x : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hx_lim : Tendsto x atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_anti (n : ℕ) : x (n + 1) < x n := by
    dsimp [x]; push_cast; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨hx_anti, hx_lim, ?_, ?_⟩
  · rw [show (fun n ↦ (x n ^ 2 - x (n + 1) ^ 2) / (x n - x (n + 1)) ^ 1) = fun n ↦ x n + x (n + 1)
      by ext n; rw [pow_one, sq_sub_sq, mul_div_cancel_right₀ _ (sub_pos.mpr (hx_anti n)).ne']]
    simpa using hx_lim.add (hx_lim.comp (tendsto_add_atTop_nat 1))
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hx_lim.comp (tendsto_add_atTop_nat 1))
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [Real.norm_eq_abs, show x (n + 1) ^ 3 / (x (n + 1) - x n) ^ 1 =
      -(((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2) by dsimp [x]; push_cast; field_simp [hn1.ne', hn2.ne']
                                              ring,
      abs_neg, abs_of_pos (div_pos hn1 (pow_pos hn2 2))]
    change ((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2 ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1); push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, div_le_div_iff₀ (pow_pos hn2 2) hn2]; nlinarith
/-- Lower bound $\ge 3$ on $(x_n^{p+1} - x_{n+1}^{p+1}) / (x_n - x_{n+1})^p$ for $x_n = 1/(n+1)$
and $p \ge 2$. -/
theorem three_le_harmonicSeq_diffRatio {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    let x : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    3 ≤ (x n ^ (p + 1) - x (n + 1) ^ (p + 1)) / (x n - x (n + 1)) ^ p := by
  dsimp only; let a : ℝ := 1 / ((n : ℝ) + 1); let b : ℝ := 1 / ((n : ℝ) + 2)
  rw [show 1 / (((n + 1 : ℕ) : ℝ) + 1) = b by dsimp [b]; push_cast; ring]
  change 3 ≤ (a ^ (p + 1) - b ^ (p + 1)) / (a - b) ^ p
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hab : a - b = a * b := by dsimp [a, b]; field_simp [hn1.ne', hn2.ne']; ring
  have hab_pos : 0 < a - b := by rw [hab]; exact mul_pos (one_div_pos.mpr hn1) (one_div_pos.mpr hn2)
  rw [le_div_iff₀ (pow_pos hab_pos p)]; induction p, hp using Nat.le_induction with
  | base =>
    have hid : a ^ 3 - b ^ 3 - 3 * (a - b) ^ 2 =
        (a - b) ^ 3 + 3 * (a * b - (a - b)) * (a - b) := by ring
    simp only [← hab, sub_self, mul_zero, zero_mul, add_zero] at hid
    change 3 * (a - b) ^ 2 ≤ a ^ 3 - b ^ 3; linarith [pow_nonneg hab_pos.le 3]
  | succ k _ ih =>
    have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_one hn2]; linarith
    have hab_le_a : a - b ≤ a := by
      rw [hab]; exact mul_le_of_le_one_right (one_div_pos.mpr hn1).le hb1
    have hstep : 3 * (a - b) ^ (k + 1) ≤ a * (3 * (a - b) ^ k) := by
      rw [pow_succ', show 3 * ((a - b) * (a - b) ^ k) = (a - b) * (3 * (a - b) ^ k) by ring]
      exact mul_le_mul_of_nonneg_right hab_le_a (mul_nonneg (by norm_num) (pow_nonneg hab_pos.le k))
    have hid : a ^ (k + 2) - b ^ (k + 2) =
        a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b) := by ring
    nlinarith [one_div_pos.mpr hn1, mul_nonneg (pow_nonneg (one_div_pos.mpr hn2).le (k + 1))
      hab_pos.le]
/-- For $p \ge 2$, $x_n = 1/(n+1)$ does not satisfy
$(x_n^{p+1} - x_{n+1}^{p+1}) / (x_n - x_{n+1})^p \to 0$. -/
theorem not_tendsto_harmonicSeq_diffRatio_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    let x : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    ¬ Tendsto (fun n ↦ (x n ^ (p + 1) - x (n + 1) ^ (p + 1)) / (x n - x (n + 1)) ^ p)
        atTop (𝓝 0) := by
  intro x hlim; obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  linarith [three_le_harmonicSeq_diffRatio hp N, hN N le_rfl]
end SecondOrderAndBenchmarks

/-! ### 3. GP Romberg Trapezoidal Integration -/
section GPRomberg
/-- Composite $n$-panel trapezoidal quadrature rule on $[0, 1]$. -/
noncomputable def trapezoidalRule (ψ : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * (ψ 0 / 2 + (∑ k ∈ Finset.Ico 1 n, ψ ((k : ℝ) / (n : ℝ))) + ψ 1 / 2)
/-- Test integrand $\psi(t) = \sin(10 t) + t^2$ on $[0, 1]$ for GP Romberg integration. -/
noncomputable def rombergTestFun (t : ℝ) : ℝ := Real.sin (10 * t) + t ^ 2
/-- Pointwise evaluation of `rombergTestFun`. -/
@[simp, grind =] lemma rombergTestFun_apply (t : ℝ) :
    rombergTestFun t = Real.sin (10 * t) + t ^ 2 := rfl
/-- Exact integral $\int_0^1 (\sin(10 t) + t^2)\,dt = \frac{1}{3} + \frac{1 - \cos 10}{10}$. -/
theorem integral_rombergTestFun :
    ∫ t in (0 : ℝ)..1, rombergTestFun t = 1 / 3 + (1 - Real.cos 10) / 10 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ -Real.cos (10 * s) / 10 + s ^ 3 / 3) (rombergTestFun t) t := fun t _ ↦
    (((by simpa using (hasDerivAt_id t).const_mul (10 : ℝ) :
      HasDerivAt (fun s ↦ 10 * s) 10 t).cos.neg.div_const 10).congr_deriv (by ring)).add
      (((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring))
  have hcont : Continuous rombergTestFun := by
    unfold rombergTestFun; fun_prop
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp; ring
/-- Closed-form identity for the trapezoidal rule on `rombergTestFun` for all $n \ge 2$. -/
theorem trapezoidalRule_rombergTestFun {n : ℕ} (hn : 2 ≤ n) :
    trapezoidalRule rombergTestFun n = 1 / 3 + 1 / (6 * (n : ℝ) ^ 2) +
      ((1 - Real.cos 10) / 10) * ((5 / (n : ℝ)) * Real.cos (5 / (n : ℝ)) /
        Real.sin (5 / (n : ℝ))) := by
  have hsq_sum {m : ℕ} (hm : 1 ≤ m) :
      6 * (∑ k ∈ Finset.Ico 1 m, (k : ℝ) ^ 2) = ((m : ℝ) - 1) * (m : ℝ) * (2 * (m : ℝ) - 1) := by
    induction m with
    | zero => omega
    | succ j ih =>
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · have hj1 := Nat.one_le_iff_ne_zero.mpr hj
        rw [Finset.sum_Ico_succ_top hj1, mul_add, ih hj1]; push_cast; ring
  have hsin_sum {m : ℕ} (hm : 1 ≤ m) (α : ℝ) : 2 * Real.sin α *
      (∑ k ∈ Finset.Ico 1 m, Real.sin (2 * (k : ℝ) * α)) =
        Real.cos α - Real.cos ((2 * (m : ℝ) - 1) * α) := by
    induction m with
    | zero => omega
    | succ j ih =>
      rcases eq_or_ne j 0 with rfl | hj
      · rw [show (2 * ((0 + 1 : ℕ) : ℝ) - 1) * α = α by push_cast; ring]; simp
      · have hj1 := Nat.one_le_iff_ne_zero.mpr hj
        rw [Finset.sum_Ico_succ_top hj1, mul_add, ih hj1, show 2 * Real.sin α *
          Real.sin (2 * (j : ℝ) * α) = Real.cos ((2 * (j : ℝ) - 1) * α) -
            Real.cos ((2 * (j : ℝ) + 1) * α) by
          rw [show (2 * (j : ℝ) - 1) * α = 2 * (j : ℝ) * α - α by ring,
            show (2 * (j : ℝ) + 1) * α = 2 * (j : ℝ) * α + α by ring, Real.cos_sub, Real.cos_add]
          ring]
        push_cast; rw [show (2 * ((j : ℝ) + 1) - 1) * α = (2 * (j : ℝ) + 1) * α by ring]; ring
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let α : ℝ := 5 / (n : ℝ); have hα_le : α ≤ 5 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hsin_ne : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
    (div_pos (by norm_num) hn_pos) (by linarith [Real.pi_gt_three])).ne'
  have h2nα : 2 * (n : ℝ) * α = 10 := by dsimp [α]; field_simp [hn_pos.ne']; ring
  have hsum_split : (∑ k ∈ Finset.Ico 1 n, rombergTestFun ((k : ℝ) / (n : ℝ))) =
      (∑ k ∈ Finset.Ico 1 n, Real.sin (2 * (k : ℝ) * α)) +
        (∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [rombergTestFun_apply, div_pow]; congr 2; dsimp [α]; ring
  have hsin_eval : Real.sin 0 / 2 + (∑ k ∈ Finset.Ico 1 n, Real.sin (2 * (k : ℝ) * α)) +
      Real.sin 10 / 2 = (1 - Real.cos 10) * Real.cos α / (2 * Real.sin α) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hsin_ne), Real.sin_zero, zero_div, zero_add, add_mul,
      mul_comm _ (2 * Real.sin α), hsin_sum hn1 α,
      show (2 * (n : ℝ) - 1) * α = 10 - α by linear_combination h2nα, Real.cos_sub]; ring
  have hsq_eval : (0 : ℝ) ^ 2 / 2 + (∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2) / (n : ℝ) ^ 2 +
      (1 : ℝ) ^ 2 / 2 = (n : ℝ) / 3 + 1 / (6 * (n : ℝ)) := by
    rw [show (∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2) =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 by linarith [hsq_sum hn1]]
    field_simp [hn_pos.ne']; ring
  unfold trapezoidalRule; rw [show rombergTestFun 0 / 2 + (∑ k ∈ Finset.Ico 1 n,
    rombergTestFun ((k : ℝ) / (n : ℝ))) + rombergTestFun 1 / 2 = (Real.sin 0 / 2 +
      (∑ k ∈ Finset.Ico 1 n, Real.sin (2 * (k : ℝ) * α)) + Real.sin 10 / 2) + ((0 : ℝ) ^ 2 / 2 +
        (∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2) / (n : ℝ) ^ 2 + (1 : ℝ) ^ 2 / 2) by
    rw [hsum_split, rombergTestFun_apply, rombergTestFun_apply, mul_zero, mul_one]; ring,
    hsin_eval, hsq_eval]; dsimp [α]; field_simp [hn_pos.ne', hsin_ne]; ring
/-- Continuum extension $f : \mathbb{R} \to \mathbb{R}$ of the trapezoidal rule for
`rombergTestFun`. -/
noncomputable def rombergExtension (x : ℝ) : ℝ :=
  if x = 0 then 1 / 3 + (1 - Real.cos 10) / 10 else 1 / 3 + x ^ 2 / 6 +
    ((1 - Real.cos 10) / 10) * ((5 * x) * Real.cos (5 * x) / Real.sin (5 * x))
/-- Evaluation of `rombergExtension` at $0$. -/
@[simp, grind =] lemma rombergExtension_zero :
    rombergExtension 0 = 1 / 3 + (1 - Real.cos 10) / 10 := by simp [rombergExtension]
/-- Evaluation of `rombergExtension` away from $0$. -/
lemma rombergExtension_of_ne_zero {x : ℝ} (hx : x ≠ 0) : rombergExtension x = 1 / 3 + x ^ 2 / 6 +
    ((1 - Real.cos 10) / 10) * ((5 * x) * Real.cos (5 * x) / Real.sin (5 * x)) := by
  simp [rombergExtension, hx]
/-- `rombergExtension 0` equals $\int_0^1 \psi(t)\,dt$. -/
theorem rombergExtension_zero_eq_integral :
    rombergExtension 0 = ∫ t in (0 : ℝ)..1, rombergTestFun t :=
  rombergExtension_zero.trans integral_rombergTestFun.symm
/-- `rombergExtension (1 / n)` interpolates `trapezoidalRule rombergTestFun n` for $n \ge 2$. -/
theorem rombergExtension_inv_nat {n : ℕ} (hn : 2 ≤ n) :
    rombergExtension (1 / (n : ℝ)) = trapezoidalRule rombergTestFun n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [rombergExtension_of_ne_zero (one_div_ne_zero hn_pos.ne'), trapezoidalRule_rombergTestFun hn,
    show 5 * (1 / (n : ℝ)) = 5 / (n : ℝ) by ring,
    show (1 / (n : ℝ)) ^ 2 / 6 = 1 / (6 * (n : ℝ) ^ 2) by ring]
/-- Normalized error $e(x) = (f(x) - f(0)) / x^2$ of `rombergExtension`, extended to $x = 0$. -/
noncomputable def rombergNormalizedError (x : ℝ) : ℝ :=
  if x = 0 then 1 / 6 - 5 * (1 - Real.cos 10) / 6
  else (rombergExtension x - rombergExtension 0) / x ^ 2
/-- Evaluation of `rombergNormalizedError` at $0$. -/
@[simp, grind =] lemma rombergNormalizedError_zero :
    rombergNormalizedError 0 = 1 / 6 - 5 * (1 - Real.cos 10) / 6 := by simp [rombergNormalizedError]
/-- Evaluation of `rombergNormalizedError` away from $0$. -/
lemma rombergNormalizedError_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    rombergNormalizedError x = (rombergExtension x - rombergExtension 0) / x ^ 2 := by
  simp [rombergNormalizedError, hx]
/-- Exact error-bound factorization $f(x) = f(0) + x^2 e(x)$ for all $x \in \mathbb{R}$. -/
theorem rombergExtension_eq_add_sq_mul_normalizedError (x : ℝ) :
    rombergExtension x = rombergExtension 0 + x ^ 2 * rombergNormalizedError x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [rombergNormalizedError_of_ne_zero hx, mul_div_cancel₀ _ (pow_ne_zero 2 hx)]; ring
private noncomputable def cotSlope : ℝ → ℝ :=
  dslope (dslope (fun u : ℝ ↦ Real.cos u - Real.sinc u) 0) 0
private lemma analyticAt_sinc (u : ℝ) : AnalyticAt ℝ Real.sinc u := by
  rw [Real.sinc_eq_dslope]; exact Real.analyticAt_sin.dslope 0
private lemma analyticAt_cotSlope (u : ℝ) : AnalyticAt ℝ cotSlope u :=
  (((fun v ↦ (Real.analyticAt_cos.sub (analyticAt_sinc v)).dslope 0) u).dslope 0)
private lemma cotSlope_ne_zero {u : ℝ} (hu : u ≠ 0) :
    cotSlope u = (u * Real.cos u - Real.sin u) / u ^ 3 := by
  let g : ℝ → ℝ := fun w ↦ Real.cos w - Real.sinc w
  have hg_diff : DifferentiableAt ℝ g 0 :=
    (Real.analyticAt_cos.sub (analyticAt_sinc 0)).differentiableAt
  have hneg := (by simpa using hg_diff.hasDerivAt : HasDerivAt g (deriv g 0) (-(0 : ℝ))).comp
    (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
  have heq : HasDerivAt (fun w ↦ g (-w)) (deriv g 0) 0 := by
    simpa [show ∀ w, g (-w) = g w from fun w ↦ by simp [g]] using hg_diff.hasDerivAt
  have hd1_zero : dslope g 0 0 = 0 := by rw [dslope_same]; linarith [hneg.unique heq]
  unfold cotSlope; rw [dslope_of_ne _ hu, slope_def_field, hd1_zero, sub_zero, sub_zero,
    dslope_of_ne _ hu, slope_def_field, Real.cos_zero, Real.sinc_zero, sub_self, sub_zero, sub_zero,
    Real.sinc_of_ne_zero hu]; field_simp [hu]
private lemma cotSlope_zero : cotSlope 0 = -1 / 3 := by
  have hc_lim : Tendsto cotSlope (𝓝[≠] 0) (𝓝 (cotSlope 0)) :=
    (analyticAt_cotSlope 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsq0 : Tendsto (fun u : ℝ ↦ (5 / 96 + 1 / 100 : ℝ) * u ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).const_mul (5 / 96 + 1 / 100 : ℝ)
  refine tendsto_nhds_unique hc_lim <| tendsto_sub_nhds_zero_iff.mp <|
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hsq0.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_abs continuous_const).mem_nhds (show |(0 : ℝ)| < 1 by norm_num))]
    with u (hu_ne : u ≠ 0) (hu1 : |u| < 1)
  rw [Real.norm_eq_abs, cotSlope_ne_zero hu_ne, show (u * Real.cos u - Real.sin u) / u ^ 3 -
    (-1 / 3) = (u * (Real.cos u - (1 - u ^ 2 / 2)) - (Real.sin u - (u - u ^ 3 / 6))) / u ^ 3 by
      field_simp [hu_ne]; ring, abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hu_ne) 3)]
  have ht := abs_sub (u * (Real.cos u - (1 - u ^ 2 / 2))) (Real.sin u - (u - u ^ 3 / 6))
  rw [abs_mul] at ht
  have hmul : |u| * |Real.cos u - (1 - u ^ 2 / 2)| ≤ (5 / 96) * |u| ^ 5 :=
    (mul_le_mul_of_nonneg_left (Real.cos_bound hu1.le) (abs_nonneg u)).trans_eq (by ring)
  have hp5 : (5 / 96 + 1 / 100) * |u| ^ 5 = (5 / 96 + 1 / 100) * u ^ 2 * |u| ^ 3 := by
    rw [show (5 : ℕ) = 2 + 3 from rfl, pow_add, sq_abs]; ring
  linarith [Real.sin_bound hu1.le]
private lemma contDiffOn_rombergNormalizedError_Ioo :
    ContDiffOn ℝ ∞ rombergNormalizedError (Set.Ioo (-Real.pi / 5) (Real.pi / 5)) := by
  let G : ℝ → ℝ := fun x ↦
    1 / 6 + (5 * (1 - Real.cos 10) / 2) * (cotSlope (5 * x) / Real.sinc (5 * x))
  let U : Set ℝ := Set.Ioo (-Real.pi / 5) (Real.pi / 5)
  have heq_on : Set.EqOn rombergNormalizedError G U := fun x hx ↦ by
    have habs : |5 * x| < Real.pi := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [rombergNormalizedError_zero, G, mul_zero, cotSlope_zero, Real.sinc_zero]; ring
    · set u : ℝ := 5 * x with hu_def; have hu0 : u ≠ 0 := mul_ne_zero (by norm_num) hx0
      have hsin_ne : Real.sin u ≠ 0 := by
        have hp := Real.sinc_pos habs; rw [Real.sinc_of_ne_zero hu0] at hp
        intro h0; rw [h0, zero_div] at hp; exact lt_irrefl 0 hp
      rw [rombergNormalizedError_of_ne_zero hx0, rombergExtension_of_ne_zero hx0,
        rombergExtension_zero]; dsimp [G]; rw [← hu_def, cotSlope_ne_zero hu0,
          Real.sinc_of_ne_zero hu0, show x ^ 2 = u ^ 2 / 25 by rw [hu_def]; ring]
      field_simp [hu0, hsin_ne]; ring
  have hG_smooth : ContDiffOn ℝ ∞ G U := fun x hx ↦ by
    have habs : |5 * x| < Real.pi := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlin : AnalyticAt ℝ (fun y : ℝ ↦ 5 * y) x := analyticAt_const.mul analyticAt_id
    exact (analyticAt_const.add <| analyticAt_const.mul <| ((analyticAt_cotSlope (5 * x)).comp
      hlin).div ((analyticAt_sinc (5 * x)).comp hlin)
        (Real.sinc_pos habs).ne').contDiffAt.contDiffWithinAt
  exact hG_smooth.congr heq_on
/-- `rombergNormalizedError` is real-analytic across $0$ and $C^\infty$ on $[0, 1/2]$. -/
theorem contDiffOn_rombergNormalizedError :
    ContDiffOn ℝ ∞ rombergNormalizedError (Set.Icc 0 (1 / 2)) :=
  contDiffOn_rombergNormalizedError_Ioo.mono fun x hx ↦
    ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩
/-- Smooth cutoff on $\mathbb{R}$ equal to $1$ on $[-1/2, 1/2]$ and $0$ outside $(-3/5, 3/5)$. -/
noncomputable def rombergCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition ((9 / 25 - t ^ 2) / (9 / 25 - 1 / 4))
private lemma contDiff_rombergCutoff : ContDiff ℝ ∞ rombergCutoff := by
  unfold rombergCutoff
  exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const (9 / 25 - 1 / 4))
private lemma rombergCutoff_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : rombergCutoff t = 1 := by
  unfold rombergCutoff
  have hsq : t ^ 2 ≤ 1 / 4 := by
    have hp := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at hp; linarith
  exact Real.smoothTransition.one_of_one_le
    ((one_le_div (by norm_num : (0 : ℝ) < 9 / 25 - 1 / 4)).mpr (by linarith))
private lemma rombergCutoff_eq_zero {t : ℝ} (ht : 3 / 5 ≤ |t|) : rombergCutoff t = 0 := by
  unfold rombergCutoff
  have hsq : 9 / 25 ≤ t ^ 2 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 5) ht 2
    rw [sq_abs] at hp; linarith
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
/-- Globally $C^\infty$ normalized trapezoidal error on $\mathbb{R}$, smoothly blending
`rombergNormalizedError` on $[-1/2, 1/2]$ with the $n = 1$ residual outside $(-3/5, 3/5)$. -/
noncomputable def rombergGlobalNormalizedError (t : ℝ) : ℝ :=
  let e₁ := trapezoidalRule rombergTestFun 1 - ∫ s in (0 : ℝ)..1, rombergTestFun s
  if |t| < 31 / 50 then
    rombergCutoff t * rombergNormalizedError t + (1 - rombergCutoff t) * e₁
  else e₁
/-- `rombergGlobalNormalizedError` is globally $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_rombergGlobalNormalizedError : ContDiff ℝ ∞ rombergGlobalNormalizedError := by
  let e₁ := trapezoidalRule rombergTestFun 1 - ∫ s in (0 : ℝ)..1, rombergTestFun s
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < 31 / 50
  · have hx_ioo : x ∈ Set.Ioo (-Real.pi / 5) (Real.pi / 5) := by
      have habs := abs_lt.mp hx
      exact ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩
    have hsm : ContDiffAt ℝ ∞
        (fun t ↦ rombergCutoff t * rombergNormalizedError t + (1 - rombergCutoff t) * e₁) x :=
      (contDiff_rombergCutoff.contDiffAt.mul
        ((contDiffOn_rombergNormalizedError_Ioo x hx_ioo).contDiffAt
          (isOpen_Ioo.mem_nhds hx_ioo))).add
        ((contDiffAt_const.sub contDiff_rombergCutoff.contDiffAt).mul contDiffAt_const)
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with t ht
    dsimp only [rombergGlobalNormalizedError, e₁]
    simp only [ht, ↓reduceIte]
  · have hx_gt : 3 / 5 < |x| := by linarith
    refine (contDiffAt_const (c := e₁)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx_gt] with t ht
    have hcut : rombergCutoff t = 0 := rombergCutoff_eq_zero ht.le
    dsimp only [rombergGlobalNormalizedError, e₁]
    split_ifs
    · rw [hcut]; ring
    · rfl
/-- Global continuum extension $f(\mathbf{z}) = \int_0^1 \psi(s)\,ds + z_0^2 e_{\mathrm{glob}}(z_0)$
on $\mathbb{R}^1$ interpolating `trapezoidalRule rombergTestFun n` for all $n \ge 1$. -/
noncomputable def rombergGlobalExtension (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (∫ s in (0 : ℝ)..1, rombergTestFun s) + (z 0) ^ 2 * rombergGlobalNormalizedError (z 0)
/-- Evaluation of `rombergGlobalExtension` at $\mathbf{0}$. -/
@[simp, grind =] lemma rombergGlobalExtension_zero :
    rombergGlobalExtension 0 = ∫ s in (0 : ℝ)..1, rombergTestFun s := by
  simp [rombergGlobalExtension]
/-- `rombergGlobalExtension` interpolates `trapezoidalRule rombergTestFun n` for every $n \ge 1$. -/
theorem rombergGlobalExtension_inv_nat {n : ℕ} (hn : 1 ≤ n) :
    rombergGlobalExtension (EuclideanSpace.single 0 (1 / (n : ℝ))) =
      trapezoidalRule rombergTestFun n := by
  have hz0 : (EuclideanSpace.single (0 : Fin 1) (1 / (n : ℝ)) : EuclideanSpace ℝ (Fin 1)) 0 =
      1 / (n : ℝ) := by simp
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : ¬ |(1 : ℝ)| < 31 / 50 := by norm_num
    rw [rombergGlobalExtension, hz0]; norm_num [rombergGlobalNormalizedError, h1]
  · have ht_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have ht_le : 1 / (n : ℝ) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by exact_mod_cast hn2)
    have habs_le : |1 / (n : ℝ)| ≤ 1 / 2 := by rwa [abs_of_pos ht_pos]
    have habs_lt : |1 / (n : ℝ)| < 31 / 50 := by linarith
    have hglob :
        rombergGlobalNormalizedError (1 / (n : ℝ)) = rombergNormalizedError (1 / (n : ℝ)) := by
      dsimp only [rombergGlobalNormalizedError]
      simp only [habs_lt, ↓reduceIte, rombergCutoff_eq_one habs_le]
      ring
    rw [rombergGlobalExtension, hz0, hglob, ← rombergExtension_zero_eq_integral,
      ← rombergExtension_eq_add_sq_mul_normalizedError, rombergExtension_inv_nat hn2]
/-- Global RKHS smooth extension for GP Romberg integration on any domain $\mathcal{X} \subseteq
\mathbb{R}^1$, interpolating `trapezoidalRule rombergTestFun n` for all $n \ge 1$ and bounding
`naInformedSeminorm` by $\|h\|$. -/
theorem exists_rkhs_rombergSmoothExtension (p : ℕ) {X : Set (EuclideanSpace ℝ (Fin 1))}
    {ke : ↥X → ↥X → ℝ} (hke : Matrix.PosSemidef ke)
    (hCp : ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiffOn ℝ p g X → ∃ h : hke.KolmogorovSpace,
      let : RKHS ℝ hke.KolmogorovSpace ↥X ℝ := hke.rkhs; ∀ u : ↥X, h u = g u.1) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (h : hke.KolmogorovSpace),
      let : RKHS ℝ hke.KolmogorovSpace ↥X ℝ := hke.rkhs
      let hkb := posSemidef_scaledErrorKernel (fun u : ↥X ↦ (u.1 0) ^ 2) hke
      let : RKHS ℝ hkb.KolmogorovSpace ↥X ℝ := hkb.rkhs
      f 0 = ∫ t in (0 : ℝ)..1, rombergTestFun t ∧
      (∀ n : ℕ, 1 ≤ n →
        f (EuclideanSpace.single 0 (1 / (n : ℝ))) = trapezoidalRule rombergTestFun n) ∧
      (∀ u : ↥X, f u.1 = f 0 + (u.1 0) ^ 2 * h u) ∧
      (∀ h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X,
        (fun u : ↥X ↦ f u.1) ∈ naInformedSpace hkb.KolmogorovSpace ∧
          naInformedSeminorm hkb.KolmogorovSpace ⟨0, h0⟩ (fun u : ↥X ↦ f u.1) ≤ ‖h‖) := by
  let eVec : Vec 1 → ℝ := fun z ↦ rombergGlobalNormalizedError (z 0)
  have he_sm : ContDiffOn ℝ p eVec X :=
    ((contDiff_rombergGlobalNormalizedError.comp (coord (0 : Fin 1)).contDiff).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  obtain ⟨h, hh⟩ := hCp eVec he_sm
  let : RKHS ℝ hke.KolmogorovSpace ↥X ℝ := hke.rkhs
  let f : Vec 1 → ℝ := rombergGlobalExtension
  have hf0 : f 0 = ∫ t in (0 : ℝ)..1, rombergTestFun t := rombergGlobalExtension_zero
  have hfeq : (fun u : ↥X ↦ f u.1) = fun u : ↥X ↦ f 0 + (u.1 0) ^ 2 * h u := by
    ext u; rw [hf0, hh u]; rfl
  refine ⟨f, h, hf0, fun n hn ↦ rombergGlobalExtension_inv_nat hn, fun u ↦ congrFun hfeq u,
    fun h0 ↦ ?_⟩
  have hb0 : (fun u : ↥X ↦ (u.1 0) ^ 2) ⟨0, h0⟩ = 0 := by simp
  rw [hfeq]
  exact mem_naInformedSpace_of_scaledError_kolmogorov (b := fun u : ↥X ↦ (u.1 0) ^ 2) hke
    (z₀ := ⟨0, h0⟩) hb0 (f 0) h
private lemma cos_ten_lt_one : 0 < 1 - Real.cos 10 := by
  have hsin_pos : 0 < Real.sin (5 - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])
  have hsin5 : Real.sin 5 = -Real.sin (5 - Real.pi) :=
    (congrArg Real.sin (show (5 : ℝ) = (5 - Real.pi) + Real.pi by ring)).trans
      (Real.sin_add_pi (5 - Real.pi))
  have hid : 1 - Real.cos 10 = 2 * Real.sin 5 ^ 2 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.cos_two_mul', Real.cos_sq']; ring
  linarith [sq_pos_of_ne_zero (by rw [hsin5]; linarith : Real.sin 5 ≠ 0)]
private lemma romberg_quad_upper {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    (u * Real.cos u - Real.sin u) / (u ^ 2 * Real.sin u) + 1 / 3 ≤ -(1 / 600 : ℝ) * u ^ 2 := by
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_gt_three])
  have hden_pos : 0 < 3 * u ^ 2 * Real.sin u := by positivity
  have hsu := abs_le.mp (Real.sin_bound (by rw [abs_of_pos hu0]; linarith : |u| ≤ 1))
  have hsw := (abs_le.mp (Real.sin_bound
    (by rw [abs_of_pos (half_pos hu0)]; linarith : |u / 2| ≤ 1))).1
  rw [abs_of_pos hu0] at hsu; rw [abs_of_pos (half_pos hu0)] at hsw
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hu3 : u ^ 3 ≤ u / 4 := by nlinarith [hu2]
  have hu4 : u ^ 4 ≤ 1 / 16 := by nlinarith [hu2]
  have hu5 : u ^ 5 ≤ u / 16 := (show u ^ 5 = u ^ 4 * u by ring) ▸
    (mul_le_mul_of_nonneg_right hu4 hu0.le).trans_eq (by ring)
  let A : ℝ := u / 2 - u ^ 3 / 48 - u ^ 5 / 3200
  have hsq : A ^ 2 ≤ Real.sin (u / 2) ^ 2 :=
    pow_le_pow_left₀ (by dsimp [A]; linarith) (by dsimp [A]; linarith) 2
  have hA2 : A ^ 2 = u ^ 2 / 4 - u ^ 4 / 48 - u ^ 6 / 3200 + (u ^ 3 / 48 + u ^ 5 / 3200) ^ 2 := by
    dsimp [A]; ring
  have hcos_id : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    calc Real.cos u = Real.cos (2 * (u / 2)) := congrArg Real.cos (by ring)
      _ = 1 - 2 * Real.sin (u / 2) ^ 2 := by rw [Real.cos_two_mul', Real.cos_sq']; ring
  have hcos : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 1600 := by
    linarith [sq_nonneg (u ^ 3 / 48 + u ^ 5 / 3200)]
  have hu7 : u ^ 7 ≤ (1 / 4 : ℝ) * u ^ 5 := (show u ^ 7 = u ^ 2 * u ^ 5 by ring) ▸
    mul_le_mul_of_nonneg_right hu2 (pow_nonneg hu0.le 5)
  have h3cos : 3 * u * Real.cos u ≤ 3 * u - 3 / 2 * u ^ 3 + 1 / 8 * u ^ 5 + 3 / 1600 * u ^ 7 :=
    (mul_le_mul_of_nonneg_left hcos (by positivity)).trans_eq (by ring)
  have hu2sin : u ^ 2 * Real.sin u ≤ u ^ 3 - 1 / 6 * u ^ 5 + 1 / 100 * u ^ 7 :=
    (mul_le_mul_of_nonneg_left (by linarith [hsu.2] : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 100)
      (sq_nonneg u)).trans_eq (by ring)
  have hnum : 3 * u * Real.cos u - 3 * Real.sin u + u ^ 2 * Real.sin u ≤ -(1 / 200 : ℝ) * u ^ 5 :=
    by linarith [hsu.1, pow_nonneg hu0.le 5]
  have hden_le : 3 * u ^ 2 * Real.sin u ≤ 3 * u ^ 3 :=
    (mul_le_mul_of_nonneg_left (Real.sin_le hu0.le) (by positivity)).trans_eq (by ring)
  rw [show (u * Real.cos u - Real.sin u) / (u ^ 2 * Real.sin u) + 1 / 3 =
    (3 * u * Real.cos u - 3 * Real.sin u + u ^ 2 * Real.sin u) / (3 * u ^ 2 * Real.sin u) by
      field_simp [hu0.ne', hsin_pos.ne'], div_le_iff₀ hden_pos]
  exact (hnum.trans_eq (by ring : -(1 / 200 : ℝ) * u ^ 5 =
    (-(1 / 600 : ℝ) * u ^ 2) * (3 * u ^ 3))).trans (mul_le_mul_of_nonpos_left hden_le
      (by nlinarith [sq_nonneg u]))
/-- Along $x_n = 1 / (n + 2)$ with $r = 2, p = 3$, the discrete normalized trapezoidal errors of
`rombergTestFun` do not satisfy $|e_n - e_{n+1}| / (x_n - x_{n+1})^3 \to 0$. -/
theorem not_tendsto_romberg_discrete_diffRatio_three :
    let x : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let e : ℕ → ℝ := fun n ↦
      (trapezoidalRule rombergTestFun (n + 2) - ∫ t in (0 : ℝ)..1, rombergTestFun t) / x n ^ 2
    ¬ Tendsto (fun n ↦ |e n - e (n + 1)| / (x n - x (n + 1)) ^ 3) atTop (𝓝 0) := by
  intro x e hlim; let c : ℝ := 5 * (1 - Real.cos 10) / 48
  have hc_pos : 0 < c := by dsimp [c]; linarith [cos_ten_lt_one]
  have hx_pos (m : ℕ) : 0 < x m := by dsimp [x]; positivity
  have hx_mem (m : ℕ) : x m ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨(hx_pos m).le, by
    dsimp [x]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)⟩
  have hx_lim : Tendsto x atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
    (tendsto_add_atTop_nat 1)).congr fun m ↦ by dsimp [x]; push_cast; ring
  have he_eq (m : ℕ) : e m = rombergNormalizedError (x m) := by
    dsimp only [e]; rw [rombergNormalizedError_of_ne_zero (hx_pos m).ne',
      ← rombergExtension_zero_eq_integral, ← rombergExtension_inv_nat (n := m + 2) (by omega),
      show 1 / ((m + 2 : ℕ) : ℝ) = x m by dsimp [x]; push_cast; ring]
  have he0 : Tendsto e atTop (𝓝 (rombergNormalizedError 0)) :=
    ((contDiffOn_rombergNormalizedError.continuousOn.continuousWithinAt (by norm_num : (0 : ℝ) ∈
      Set.Icc 0 (1 / 2))).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall
        hx_mem⟩)).congr fun m ↦ (he_eq m).symm
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hx_lim.eventually (gt_mem_nhds hc_pos))
  let n : ℕ := max (max N₁ N₂) 8; have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans (le_max_left _ 8)
  have hxn_lt_c : x n < c := hN₂ n ((le_max_right N₁ N₂).trans (le_max_left _ 8))
  have htel (d : ℕ) : |e n - e (d + n)| ≤ x n ^ 4 * (x n - x (d + n)) := by
    induction d with
    | zero => simp
    | succ k ih =>
      have hk2 : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 2 := by positivity
      have hk3 : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 3 := by positivity
      have hk_prod : x (k + n) - x (k + n + 1) = x (k + n) * x (k + n + 1) := by
        dsimp [x]; push_cast; field_simp [hk2.ne', hk3.ne']; ring
      have hk_anti : 0 < x (k + n) - x (k + n + 1) := by
        rw [hk_prod]; exact mul_pos (hx_pos _) (hx_pos _)
      have hk_le1 : x (k + n) ≤ x n := by
        dsimp [x]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      have hk_le2 : x (k + n + 1) ≤ x n := by
        dsimp [x]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      have hk_step : x (k + n) - x (k + n + 1) ≤ x n ^ 2 := by
        rw [hk_prod, sq]; exact mul_le_mul hk_le1 hk_le2 (hx_pos _).le (hx_pos n).le
      have hed : |e (k + n) - e (k + n + 1)| ≤ x n ^ 4 * (x (k + n) - x (k + n + 1)) :=
        (((div_lt_one (pow_pos hk_anti 3)).mp (hN₁ (k + n) (by omega))).le).trans
          ((show (x (k + n) - x (k + n + 1)) ^ 3 = (x (k + n) - x (k + n + 1)) ^ 2 *
            (x (k + n) - x (k + n + 1)) by ring) ▸ mul_le_mul_of_nonneg_right
              ((pow_le_pow_left₀ hk_anti.le hk_step 2).trans_eq (by ring)) hk_anti.le)
      rw [show k + 1 + n = k + n + 1 by omega, show e n - e (k + n + 1) =
        (e n - e (k + n)) + (e (k + n) - e (k + n + 1)) by ring]
      exact (abs_add_le _ _).trans (by linarith)
  have hlim_ub : |e n - rombergNormalizedError 0| ≤ x n ^ 5 := le_of_tendsto
    (((tendsto_const_nhds (x := e n)).sub (he0.comp (tendsto_add_atTop_nat n))).abs) <|
      Eventually.of_forall fun d ↦ (htel d).trans <| by
        nlinarith [hx_pos (d + n), pow_nonneg (hx_pos n).le 4]
  set u : ℝ := 5 * x n with hu_def
  have hu_half : u ≤ 1 / 2 := by
    rw [hu_def]; dsimp [x]; have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right _ 8
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsin_ne : Real.sin u ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])).ne'
  have hquad : e n - rombergNormalizedError 0 ≤ -c * x n ^ 2 := by
    have hid : e n - rombergNormalizedError 0 = (5 * (1 - Real.cos 10) / 2) *
        ((u * Real.cos u - Real.sin u) / (u ^ 2 * Real.sin u) + 1 / 3) := by
      rw [he_eq n, rombergNormalizedError_of_ne_zero (hx_pos n).ne', rombergNormalizedError_zero,
        rombergExtension_of_ne_zero (hx_pos n).ne', rombergExtension_zero, ← hu_def,
        show x n ^ 2 = u ^ 2 / 25 by rw [hu_def]; ring]
      field_simp [(by positivity : (0 : ℝ) < u).ne', hsin_ne]; ring
    rw [hid]; exact (mul_le_mul_of_nonneg_left (romberg_quad_upper (by positivity) hu_half)
      (by linarith [cos_ten_lt_one])).trans_eq (by dsimp [c]; rw [hu_def]; ring)
  have hxn3 : x n ^ 5 < c * x n ^ 2 := by
    have hx1 : x n ≤ 1 := (hx_mem n).2.trans (by norm_num)
    have hpow : x n ^ 3 ≤ x n := by nlinarith [sq_nonneg (x n), hx_pos n]
    nlinarith [sq_pos_of_pos (hx_pos n)]
  linarith [(abs_le.mp hlim_ub).1]
end GPRomberg
end Papers.arxiv_2401_07562
