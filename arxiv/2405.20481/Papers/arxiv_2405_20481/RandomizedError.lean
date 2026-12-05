module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Przybyłowicz, Michał Sobieraj, "On
   the randomized Euler scheme for SDEs with integral-form drift", arXiv:2405.20481,
   https://arxiv.org/abs/2405.20481. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20481.Scheme

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Finance.SimpleStrategy.Basic

/-!
# Uniform `L^p` Moment and Randomization Error Bounds for `arXiv:2405.20481`

Uniform `L^p` moment bounds for the continuous-time randomized Euler scheme (Lemma 1,
`lemma_finite_val`) and uniform `L^p` comparison bounds between the standard Euler–Maruyama
scheme and the randomized Euler scheme (Lemma 2, `lemma_error`), following Przybyłowicz and
Sobieraj (arXiv:2405.20481). Under the repaired origin-bounded diffusion class `InClassFBounded`
(adding `‖b 0‖ ≤ K`), both uniform constants are established explicitly, together with their
zero-diffusion specializations on `InClassF0`. All results in this module are proved under
standard Lean axioms.

## Main declarations

- `randomizedEulerMomentRate`, `randomizedEulerMomentRate_def`,
  `randomizedEulerMomentRate_nonneg`, `randomizedEulerMomentBound`,
  `randomizedEulerMomentBound_def`, `randomizedEulerMomentBound_nonneg`.
- `integral_rpow_norm_randomizedEulerCont_le`, `lemma_finite_val`,
  `lemma_finite_val_zero_diff`: uniform `L^p` moment bounds for the continuous-time randomized
  Euler interpolation (Lemma 1).
- `randomizedEulerErrorConst`, `randomizedEulerErrorConst_def`,
  `randomizedEulerErrorConst_nonneg`.
- `integral_rpow_norm_euler_sub_randomizedEulerCont_le`,
  `LpNorm_euler_sub_randomizedEulerGrid_le`, `lemma_error`, `lemma_error_zero_diff`: uniform
  `L^p` discretization-vs-randomization comparison bounds (Lemma 2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti.Probability TauCeti.Finance
open scoped NNReal ENNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2405_20481

/-! ### 1. Algebraic, Moment, and Mesh Grönwall Helpers -/

section Helpers

private lemma rpow_add_two_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  let f : Fin 2 → ℝ := ![a, b]
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) (f := f) hp
    (fun i _ ↦ by fin_cases i <;> simpa [f])
  simpa [f, Fin.sum_univ_two] using h

private lemma rpow_one_add_le {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    (1 + x) ^ p ≤ 2 ^ (p - 1) * (1 + x ^ p) := by
  simpa [Real.one_rpow] using rpow_add_two_le zero_le_one hx hp

private lemma rpow_add_three_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 1 ≤ p) :
    (a + b + c) ^ p ≤ 3 ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
  let f : Fin 3 → ℝ := ![a, b, c]
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) (f := f) hp
    (fun i _ ↦ by fin_cases i <;> simpa [f])
  simpa [f, Fin.sum_univ_three, add_assoc] using h

private lemma rpow_avg_le_avg_rpow {M : ℕ} (hM : 0 < M) {f : ℕ → ℝ}
    (hf : ∀ j ∈ range M, 0 ≤ f j) {p : ℝ} (hp : 1 ≤ p) :
    ((M : ℝ)⁻¹ * ∑ j ∈ range M, f j) ^ p ≤ (M : ℝ)⁻¹ * ∑ j ∈ range M, (f j) ^ p := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := convexOn_rpow hp
  have hw_nn : ∀ j ∈ range M, (0 : ℝ) ≤ (M : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hMpos.le
  have hw_sum : ∑ _j ∈ range M, (M : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hMpos.ne']
  simpa only [smul_eq_mul, ← mul_sum] using hconv.map_sum_le hw_nn hw_sum hf

private lemma weighted_sum_rpow_le {n : ℕ} {w v : ℕ → ℝ} {T p : ℝ}
    (hw : ∀ k < n, 0 ≤ w k) (hv : ∀ k < n, 0 ≤ v k)
    (hw_sum : ∑ k ∈ range n, w k ≤ T) (hp : 1 ≤ p) :
    (∑ k ∈ range n, w k * v k) ^ p ≤ T ^ (p - 1) * ∑ k ∈ range n, w k * (v k) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set W := ∑ k ∈ range n, w k
  have hW_nn : 0 ≤ W := sum_nonneg fun k hk ↦ hw k (Finset.mem_range.mp hk)
  rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
  · have hwk0 : ∀ k ∈ range n, w k = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k hk ↦ hw k (Finset.mem_range.mp hk)).mp hW0.symm
    have hlhs : ∑ k ∈ range n, w k * v k = 0 :=
      sum_eq_zero fun k hk ↦ by rw [hwk0 k hk, zero_mul]
    have hrhs : ∑ k ∈ range n, w k * (v k) ^ p = 0 :=
      sum_eq_zero fun k hk ↦ by rw [hwk0 k hk, zero_mul]
    rw [hlhs, hrhs, Real.zero_rpow hp0.ne', mul_zero]
  · have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := convexOn_rpow hp
    have hwt_nn : ∀ k ∈ range n, 0 ≤ w k / W :=
      fun k hk ↦ div_nonneg (hw k (Finset.mem_range.mp hk)) hW_pos.le
    have hwt_sum : ∑ k ∈ range n, w k / W = 1 := by rw [← sum_div, div_self hW_pos.ne']
    have hjensen := hconv.map_sum_le hwt_nn hwt_sum (fun k hk ↦ hv k (Finset.mem_range.mp hk))
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hjensen
    have hmul : W ^ p * ((∑ k ∈ range n, w k * v k) / W) ^ p ≤
        W ^ p * ((∑ k ∈ range n, w k * (v k) ^ p) / W) :=
      mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hW_pos.le p)
    have hnum_nn : 0 ≤ ∑ k ∈ range n, w k * v k :=
      sum_nonneg fun k hk ↦
        mul_nonneg (hw k (Finset.mem_range.mp hk)) (hv k (Finset.mem_range.mp hk))
    rw [Real.div_rpow hnum_nn hW_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hW_pos p).ne'] at hmul
    have hrhs_eq : W ^ p * ((∑ k ∈ range n, w k * (v k) ^ p) / W) =
        W ^ (p - 1) * ∑ k ∈ range n, w k * (v k) ^ p := by
      rw [Real.rpow_sub hW_pos, Real.rpow_one]; ring
    rw [hrhs_eq] at hmul
    refine hmul.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hW_pos.le hw_sum (by linarith)) ?_)
    exact sum_nonneg fun k hk ↦
      mul_nonneg (hw k (Finset.mem_range.mp hk))
        (Real.rpow_nonneg (hv k (Finset.mem_range.mp hk)) p)

private lemma rpow_sub_one_mul_self {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    x ^ (p - 1) * x = x ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [mul_zero, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  · calc x ^ (p - 1) * x = x ^ (p - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ p := by rw [← Real.rpow_add hpos, sub_add_cancel]

private lemma sum_delta_eq_sub {τ : ℕ → ℝ≥0} (n : ℕ) (s : ℝ≥0) :
    ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) =
      (min (τ n) s : ℝ) - (min (τ 0) s : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

private lemma sum_delta_uniformMesh_le {T : ℝ≥0} {n : ℕ} (hn : 0 < n) {s : ℝ≥0} (hs : s ≤ T) :
    ∑ k ∈ range n,
      ((min (multidimUniformMesh T n (k + 1)) s : ℝ) - (min (multidimUniformMesh T n k) s : ℝ)) ≤
      (T : ℝ) := by
  rw [sum_delta_eq_sub, multidimUniformMesh_last T hn.ne', multidimUniformMesh_zero,
    min_eq_right (NNReal.coe_le_coe.mpr hs), NNReal.coe_zero, min_eq_left s.coe_nonneg, sub_zero]
  exact NNReal.coe_le_coe.mpr hs

private lemma delta_eq_max_min {u v s : ℝ≥0} (huv : u ≤ v) :
    (min (v : ℝ) (s : ℝ)) - (min (u : ℝ) (s : ℝ)) = max 0 (min (s : ℝ) (v : ℝ) - (u : ℝ)) := by
  rcases le_total s u with hsu | hus
  · have hsv : s ≤ v := hsu.trans huv
    rw [min_eq_right (NNReal.coe_le_coe.mpr hsv), min_eq_right (NNReal.coe_le_coe.mpr hsu),
      sub_self, min_eq_left (NNReal.coe_le_coe.mpr hsv),
      max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hsu))]
  · rw [min_eq_left (NNReal.coe_le_coe.mpr hus), min_comm (v : ℝ) (s : ℝ),
      max_eq_right (sub_nonneg.mpr (le_min (NNReal.coe_le_coe.mpr hus)
        (NNReal.coe_le_coe.mpr huv)))]

private lemma vecSimpleGains_sub {Ω : Type*} {d m : ℕ}
    (τ : ℕ → ℝ≥0) (n : ℕ)
    (G₁ G₂ : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    vecSimpleGains τ n G₁ W t ω - vecSimpleGains τ n G₂ W t ω =
      vecSimpleGains τ n (fun k ω' ↦ G₁ k ω' - G₂ k ω') W t ω := by
  ext i
  simp only [PiLp.sub_apply, vecSimpleGains_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [simpleGains_def, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma stronglyMeasurable_comp_matrix' {Ω E : Type*} {m' : MeasurableSpace Ω}
    [MeasurableSpace E] {d m : ℕ} {b : E → Matrix (Fin d) (Fin m) ℝ} {X : Ω → E}
    (hb : Measurable b) (hX : Measurable[m'] X) :
    StronglyMeasurable[m'] (fun ω ↦ b (X ω)) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin m) ℝ) :=
    PseudoEMetricSpace.pseudoMetrizableSpace
  have : SecondCountableTopology (Matrix (Fin d) (Fin m) ℝ) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  exact (hb.comp hX).stronglyMeasurable

private lemma memLp_comp_linear_growth' {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {X : Ω → E} {q : ℝ≥0∞} {C : ℝ}
    (hfX : AEStronglyMeasurable (fun ω ↦ f (X ω)) P)
    (hgrowth : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖))
    (hX : MemLp X q P) :
    MemLp (fun ω ↦ f (X ω)) q P := by
  have hbound : MemLp (fun ω ↦ |C| * (1 + ‖X ω‖)) q P :=
    ((memLp_const (1 : ℝ)).add hX.norm).const_mul |C|
  refine hbound.mono' hfX (.of_forall fun ω ↦ ?_)
  exact (hgrowth (X ω)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

private lemma integrable_norm_rpow_of_memLp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ p) P :=
  (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (.of_forall fun ω ↦ by dsimp only; rw [ENNReal.toReal_ofReal hp.le])

private lemma integrable_norm_sub_rpow_of_memLp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f g : Ω → E} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ p) P :=
  integrable_norm_rpow_of_memLp hp (hf.sub hg)

private lemma integral_rpow_norm_add_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {X Y : Ω → E} {p : ℝ}
    (hp : 1 ≤ p) (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P) :
    ∫ ω, ‖X ω + Y ω‖ ^ p ∂P ≤ 2 ^ (p - 1) * ((∫ ω, ‖X ω‖ ^ p ∂P) + ∫ ω, ‖Y ω‖ ^ p ∂P) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hX_int := integrable_norm_rpow_of_memLp hp0 hX
  have hY_int := integrable_norm_rpow_of_memLp hp0 hY
  have hXY_int := integrable_norm_rpow_of_memLp hp0 (hX.add hY)
  have hpt (ω : Ω) : ‖X ω + Y ω‖ ^ p ≤ 2 ^ (p - 1) * (‖X ω‖ ^ p + ‖Y ω‖ ^ p) :=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le).trans
      (rpow_add_two_le (norm_nonneg _) (norm_nonneg _) hp)
  calc ∫ ω, ‖X ω + Y ω‖ ^ p ∂P
      ≤ ∫ ω, 2 ^ (p - 1) * (‖X ω‖ ^ p + ‖Y ω‖ ^ p) ∂P :=
        integral_mono hXY_int ((hX_int.add hY_int).const_mul _) hpt
    _ = 2 ^ (p - 1) * ((∫ ω, ‖X ω‖ ^ p ∂P) + ∫ ω, ‖Y ω‖ ^ p ∂P) := by
        rw [integral_const_mul, integral_add hX_int hY_int]

private lemma integral_rpow_norm_sub_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {X Y : Ω → E} {p : ℝ}
    (hp : 1 ≤ p) (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P) :
    ∫ ω, ‖X ω - Y ω‖ ^ p ∂P ≤ 2 ^ (p - 1) * ((∫ ω, ‖X ω‖ ^ p ∂P) + ∫ ω, ‖Y ω‖ ^ p ∂P) := by
  have hEq : (fun ω ↦ ‖X ω - Y ω‖ ^ p) = fun ω ↦ ‖X ω + (-Y ω)‖ ^ p := by
    funext ω; rw [sub_eq_add_neg]
  have hneg : (fun ω ↦ ‖-Y ω‖ ^ p) = fun ω ↦ ‖Y ω‖ ^ p := by funext ω; simp
  rw [hEq, ← hneg]
  exact integral_rpow_norm_add_le hp hX hY.neg

private lemma integral_rpow_norm_weighted_sum_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {n : ℕ} {w : ℕ → ℝ}
    {V : ℕ → Ω → E} {T p : ℝ} (hp : 1 ≤ p)
    (hw : ∀ k < n, 0 ≤ w k) (hw_sum : ∑ k ∈ range n, w k ≤ T)
    (hV : ∀ k < n, MemLp (V k) (ENNReal.ofReal p) P) :
    ∫ ω, ‖∑ k ∈ range n, w k • V k ω‖ ^ p ∂P ≤
      T ^ (p - 1) * ∑ k ∈ range n, w k * ∫ ω, ‖V k ω‖ ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum_lp : MemLp (fun ω ↦ ∑ k ∈ range n, w k • V k ω) (ENNReal.ofReal p) P :=
    memLp_finsetSum (range n) fun k hk ↦ (hV k (Finset.mem_range.mp hk)).const_smul (w k)
  have hV_int (k : ℕ) (hk : k < n) : Integrable (fun ω ↦ ‖V k ω‖ ^ p) P :=
    integrable_norm_rpow_of_memLp hp0 (hV k hk)
  have hpt (ω : Ω) : ‖∑ k ∈ range n, w k • V k ω‖ ^ p ≤
      T ^ (p - 1) * ∑ k ∈ range n, w k * ‖V k ω‖ ^ p := by
    have htri : ‖∑ k ∈ range n, w k • V k ω‖ ≤ ∑ k ∈ range n, w k * ‖V k ω‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hw k (Finset.mem_range.mp hk))]
    exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
      (weighted_sum_rpow_le hw (fun _ _ ↦ norm_nonneg _) hw_sum hp)
  calc ∫ ω, ‖∑ k ∈ range n, w k • V k ω‖ ^ p ∂P
      ≤ ∫ ω, T ^ (p - 1) * ∑ k ∈ range n, w k * ‖V k ω‖ ^ p ∂P :=
        integral_mono (integrable_norm_rpow_of_memLp hp0 hsum_lp)
          ((integrable_finsetSum _ fun k hk ↦
            (hV_int k (Finset.mem_range.mp hk)).const_mul _).const_mul _) hpt
    _ = T ^ (p - 1) * ∑ k ∈ range n, w k * ∫ ω, ‖V k ω‖ ^ p ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun k hk ↦
          (hV_int k (Finset.mem_range.mp hk)).const_mul _]
        congr 1; refine sum_congr rfl fun k _ ↦ integral_const_mul _ _

private lemma integral_rpow_norm_vecSimpleGains_uniformMesh_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {d m n : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {G : ℕ → Ω → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hG_sm : ∀ k < n, StronglyMeasurable[ℱ (multidimUniformMesh T n k)] (G k))
    {p : ℝ} (hp : 2 ≤ p)
    (hG_lp : ∀ k < n, MemLp (G k) (ENNReal.ofReal p) P)
    {s : ℝ≥0} (hs : s ≤ T) :
    ∫ ω, ‖vecSimpleGains (multidimUniformMesh T n) n G W s ω‖ ^ p ∂P ≤
      multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
        ∑ k ∈ range n,
          ((min (multidimUniformMesh T n (k + 1)) s : ℝ) -
            (min (multidimUniformMesh T n k) s : ℝ)) *
            ∫ ω, ‖G k ω‖ ^ p ∂P := by
  have hmesh_mono : Monotone (multidimUniformMesh T n) := monotone_multidimUniformMesh T n
  have hbdg := integral_rpow_norm_vecSimpleGains_le hW hW_cont (hmesh_mono.monotoneOn _)
    hG_sm hp hG_lp s
  have hbdg_nn : 0 ≤ multidimBdgConst d m p := (multidimBdgConst_pos d m (by linarith)).le
  have hs_pow : (s : ℝ) ^ (p / 2 - 1) ≤ (T : ℝ) ^ (p / 2 - 1) :=
    Real.rpow_le_rpow s.coe_nonneg (NNReal.coe_le_coe.mpr hs) (by linarith)
  have hsum_nn : 0 ≤ ∑ k ∈ range n,
      max 0 (min (s : ℝ) (multidimUniformMesh T n (k + 1) : ℝ) -
        (multidimUniformMesh T n k : ℝ)) * ∫ ω, ‖G k ω‖ ^ p ∂P :=
    sum_nonneg fun k _ ↦ mul_nonneg (le_max_left _ _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  calc ∫ ω, ‖vecSimpleGains (multidimUniformMesh T n) n G W s ω‖ ^ p ∂P
      ≤ multidimBdgConst d m p * (s : ℝ) ^ (p / 2 - 1) *
          ∑ k ∈ range n,
            max 0 (min (s : ℝ) (multidimUniformMesh T n (k + 1) : ℝ) -
              (multidimUniformMesh T n k : ℝ)) * ∫ ω, ‖G k ω‖ ^ p ∂P := hbdg
    _ ≤ multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
          ∑ k ∈ range n,
            max 0 (min (s : ℝ) (multidimUniformMesh T n (k + 1) : ℝ) -
              (multidimUniformMesh T n k : ℝ)) * ∫ ω, ‖G k ω‖ ^ p ∂P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_pow hbdg_nn) hsum_nn
    _ = multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
          ∑ k ∈ range n,
            ((min (multidimUniformMesh T n (k + 1)) s : ℝ) -
              (min (multidimUniformMesh T n k) s : ℝ)) * ∫ ω, ‖G k ω‖ ^ p ∂P := by
        congr 1; refine sum_congr rfl fun k _ ↦ ?_
        rw [← delta_eq_max_min (hmesh_mono (Nat.le_succ k))]

private lemma memLp_randomizedEulerDrift_step' {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {d m : ℕ} {L : α → ℝ} {K p : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α}
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hb_meas : Measurable b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    (τ : ℕ → ℝ≥0) {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW_ad : ∀ j : Fin m, Adapted ℱ (W j))
    (M : ℕ) (η : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hXk_meas : Measurable (randomizedEulerGrid H b ξArr M τ W η k))
    (hXk_lp : MemLp (randomizedEulerGrid H b ξArr M τ W η k) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ randomizedEulerDrift H ξArr M k
      (randomizedEulerGrid H b ξArr M τ W η k ω) ω) (ENNReal.ofReal p) P := by
  have hsum : MemLp (fun ω ↦ ∑ j ∈ Finset.range M,
      H (ξArr k j ω) (randomizedEulerGrid H b ξArr M τ W η k ω)) (ENNReal.ofReal p) P :=
    memLp_finsetSum (Finset.range M) fun j _ ↦
      memLp_H_comp_of_indep hp hH hL hXk_meas hXk_lp
        (hSetup.measurable k j) (hSetup.map_eq k j)
        (randomizedEulerGrid_indep_sample hSetup hH.measurable hb_meas τ hW_ad M η k j)
  have heq : (fun ω ↦ randomizedEulerDrift H ξArr M k
      (randomizedEulerGrid H b ξArr M τ W η k ω) ω) =
      fun ω ↦ ((M : ℝ)⁻¹) • ∑ j ∈ Finset.range M,
        H (ξArr k j ω) (randomizedEulerGrid H b ξArr M τ W η k ω) := by
    funext ω; rw [randomizedEulerDrift_apply]
  rw [heq]
  exact hsum.const_smul ((M : ℝ)⁻¹)

/-- Reusable continuous-time Grönwall step for a nonnegative bounded function `f : ℝ≥0 → ℝ`
satisfying a mesh-weighted discrete integral inequality along a monotone partition `τ`. -/
private lemma mesh_gronwall_le {n : ℕ} {τ : ℕ → ℝ≥0} {T : ℝ≥0} {f : ℝ≥0 → ℝ} {A B : ℝ}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hB : 0 ≤ B)
    (hf_nn : ∀ s ≤ T, 0 ≤ f s)
    (hf_bdd : BddAbove (f '' Set.Icc 0 T))
    (hf_le : ∀ s ≤ T,
      f s ≤ A + B * ∑ k ∈ Finset.range n,
        ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * f (τ k))
    {t : ℝ≥0} (ht : t ≤ T) :
    f t ≤ A * Real.exp (B * (t : ℝ)) := by
  obtain ⟨U, hU⟩ := hf_bdd
  have hf_le_U (s : ℝ≥0) (hs : s ≤ T) : f s ≤ U := hU ⟨s, ⟨zero_le, hs⟩, rfl⟩
  let φ : ℝ → ℝ := fun r ↦ sSup (f '' Set.Icc 0 r.toNNReal)
  have hImg_ne (r : ℝ) : (f '' Set.Icc 0 r.toNNReal).Nonempty :=
    ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hImg_bdd (r : ℝ) (hr : r ≤ (T : ℝ)) : BddAbove (f '' Set.Icc 0 r.toNNReal) := by
    refine ⟨U, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hf_le_U s (hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hr))
  have hle_φ (s : ℝ≥0) {r : ℝ} (hsr : s ≤ r.toNNReal) (hr : r ≤ (T : ℝ)) : f s ≤ φ r :=
    le_csSup (hImg_bdd r hr) ⟨s, ⟨zero_le, hsr⟩, rfl⟩
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) (T : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h12
    exact csSup_le_csSup (hImg_bdd r₂ hr₂.2) (hImg_ne r₁)
      (Set.image_mono (Set.Icc_subset_Icc_right (Real.toNNReal_le_toNNReal h12)))
  have hφ_nn : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), 0 ≤ φ r := fun r hr ↦
    (hf_nn 0 zero_le).trans (hle_φ 0 zero_le hr.2)
  have hφ_bdd : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ U := fun r hr ↦
    csSup_le (hImg_ne r) fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ hf_le_U s (hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hr.2))
  have hφ_le : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ A + B * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr
    refine csSup_le (hImg_ne r) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsT : s ≤ T := hs.2.trans (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    have hsr_coe : (s : ℝ) ≤ r := by
      have := NNReal.coe_le_coe.mpr hs.2
      rwa [Real.coe_toNNReal r hr.1] at this
    have hφ_int_on : IntegrableOn φ (Set.Ioc 0 r) volume := by
      have hsub : Set.Icc 0 r ⊆ Set.Icc 0 (T : ℝ) := fun u hu ↦ ⟨hu.1, hu.2.trans hr.2⟩
      exact ((Set.uIcc_of_le hr.1 ▸ hφ_mono.mono hsub).intervalIntegrable).1
    have hsum_le_int :
        ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * f (τ k) ≤
          ∫ u in Set.Ioc (0 : ℝ) r, φ u := by
      have hterm_le (k : ℕ) (hk : k < n) :
          ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * f (τ k) ≤
            ∫ u in Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ), φ u := by
        have hstep : τ k ≤ τ (k + 1) := hτ hk.le (Nat.succ_le_of_lt hk) (Nat.le_succ k)
        have hmin_le : (min (τ k) s : ℝ) ≤ (min (τ (k + 1)) s : ℝ) :=
          min_le_min_right (s : ℝ) (NNReal.coe_le_coe.mpr hstep)
        rcases eq_or_lt_of_le hmin_le with heq | hlt
        · rw [heq, sub_self, zero_mul, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
        · have hIoc_sub : Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ) ⊆ Set.Ioc 0 r := by
            intro u hu
            exact ⟨lt_of_le_of_lt (le_min (τ k).coe_nonneg s.coe_nonneg) hu.1,
              hu.2.trans ((min_le_right _ _).trans hsr_coe)⟩
          have hconst_le : ∀ u ∈ Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ),
              f (τ k) ≤ φ u := by
            intro u hu
            have hu_nn : 0 ≤ u := (le_min (τ k).coe_nonneg s.coe_nonneg).trans hu.1.le
            have hu_T : u ≤ (T : ℝ) := (hIoc_sub hu).2.trans hr.2
            have hτk_le_u : τ k ≤ u.toNNReal := by
              rw [Real.le_toNNReal_iff_coe_le hu_nn]
              have hτk_lt_s : (τ k : ℝ) < (s : ℝ) := by
                by_contra hnot
                push Not at hnot
                have hs_le_succ : (s : ℝ) ≤ (τ (k + 1) : ℝ) :=
                  hnot.trans (NNReal.coe_le_coe.mpr hstep)
                rw [min_eq_right hnot, min_eq_right hs_le_succ] at hlt
                exact lt_irrefl _ hlt
              rw [min_eq_left hτk_lt_s.le] at hu
              exact hu.1.le
            exact hle_φ (τ k) hτk_le_u hu_T
          have hint_const : IntegrableOn (fun _ : ℝ ↦ f (τ k))
              (Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ)) :=
            integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
          have hmono_int := setIntegral_mono_on hint_const (hφ_int_on.mono_set hIoc_sub)
            measurableSet_Ioc hconst_le
          rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hmin_le] at hmono_int
      have hdisj : Set.PairwiseDisjoint (↑(range n) : Set ℕ)
          (fun k ↦ Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ)) := by
        intro k₁ hk₁ k₂ hk₂ hne
        have hk₁' := Finset.mem_range.mp hk₁
        have hk₂' := Finset.mem_range.mp hk₂
        rw [Function.onFun, Set.disjoint_left]
        intro u hu₁ hu₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (min (τ (k₁ + 1)) s : ℝ) ≤ (min (τ k₂) s : ℝ) :=
            min_le_min_right (s : ℝ) (NNReal.coe_le_coe.mpr
              (hτ (Nat.succ_le_of_lt hk₁') hk₂'.le (Nat.succ_le_of_lt hlt)))
          linarith [hu₁.2, hu₂.1]
        · have hle : (min (τ (k₂ + 1)) s : ℝ) ≤ (min (τ k₁) s : ℝ) :=
            min_le_min_right (s : ℝ) (NNReal.coe_le_coe.mpr
              (hτ (Nat.succ_le_of_lt hk₂') hk₁'.le (Nat.succ_le_of_lt hgt)))
          linarith [hu₂.2, hu₁.1]
      have hunion_sub :
          (⋃ k ∈ range n, Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ)) ⊆ Set.Ioc 0 r := by
        intro u hu
        simp only [Set.mem_iUnion, Finset.mem_range] at hu
        obtain ⟨k, _, huk⟩ := hu
        exact ⟨lt_of_le_of_lt (le_min (τ k).coe_nonneg s.coe_nonneg) huk.1,
          huk.2.trans ((min_le_right _ _).trans hsr_coe)⟩
      calc ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * f (τ k)
          ≤ ∑ k ∈ range n, ∫ u in Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ), φ u :=
            sum_le_sum fun k hk ↦ hterm_le k (Finset.mem_range.mp hk)
        _ = ∫ u in ⋃ k ∈ Finset.range n,
              Set.Ioc (min (τ k) s : ℝ) (min (τ (k + 1)) s : ℝ), φ u := by
            rw [integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ioc) hdisj
              (fun k hk ↦ hφ_int_on.mono_set (fun u hu ↦ hunion_sub
                (Set.mem_biUnion (by simpa using hk) hu)))]
        _ ≤ ∫ u in Set.Ioc (0 : ℝ) r, φ u := by
            refine setIntegral_mono_set hφ_int_on ?_ (Eventually.of_forall hunion_sub)
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact hφ_nn u ⟨hu.1.le, hu.2.trans hr.2⟩
    calc f s
        ≤ A + B * ∑ k ∈ range n, ((min (τ (k + 1)) s : ℝ) - (min (τ k) s : ℝ)) * f (τ k) :=
          hf_le s hsT
      _ ≤ A + B * ∫ u in Set.Ioc (0 : ℝ) r, φ u :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le_int hB)
      _ = A + B * ∫ u in (0 : ℝ)..r, φ u := by rw [intervalIntegral.integral_of_le hr.1]
  have hgron := le_mul_exp_of_monotoneOn_le_add_mul_integral
    hB hφ_mono hφ_bdd hφ_le (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  exact (hle_φ t (by rw [Real.toNNReal_coe]) (NNReal.coe_le_coe.mpr ht)).trans hgron

end Helpers

/-! ### 2. Lemma 1: Uniform `L^p` Moment Bounds (`lemma_finite_val`) -/

section Lemma1

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure α} {d m : ℕ}

/-- Explicit exponential growth rate in the uniform `L^p` moment bound for the continuous-time
randomized Euler scheme. -/
def randomizedEulerMomentRate (d m : ℕ) (p T K L_p C_b : ℝ) : ℝ :=
  multidimEulerMomentRate d m p T (max (K ^ (1 / p)) L_p) C_b

/-- Definitional unfolding of `randomizedEulerMomentRate`. -/
theorem randomizedEulerMomentRate_def (d m : ℕ) (p T K L_p C_b : ℝ) :
    randomizedEulerMomentRate d m p T K L_p C_b =
      multidimEulerMomentRate d m p T (max (K ^ (1 / p)) L_p) C_b := by
  unfold randomizedEulerMomentRate
  rfl

/-- Nonnegativity of `randomizedEulerMomentRate` for `1 < p` and nonnegative parameters. -/
theorem randomizedEulerMomentRate_nonneg (d m : ℕ) {p T K L_p C_b : ℝ}
    (hp : 1 < p) (hT : 0 ≤ T) (hK : 0 ≤ K) (hCb : 0 ≤ C_b) :
    0 ≤ randomizedEulerMomentRate d m p T K L_p C_b := by
  rw [randomizedEulerMomentRate_def]
  exact multidimEulerMomentRate_nonneg d m hp hT
    ((Real.rpow_nonneg hK _).trans (le_max_left _ _)) hCb

/-- Explicit uniform upper bound on `∫ ω, ‖randomizedEulerCont ... t ω‖ ^ p ∂P` over `t ∈ [0, T]`,
depending only on `d, m, p, T, K, L_p, C_b, ηNorm`. -/
def randomizedEulerMomentBound (d m : ℕ) (p T K L_p C_b ηNorm : ℝ) : ℝ :=
  (3 ^ (p - 1) * ηNorm ^ p + randomizedEulerMomentRate d m p T K L_p C_b * T) *
    Real.exp (randomizedEulerMomentRate d m p T K L_p C_b * T)

/-- Definitional unfolding of `randomizedEulerMomentBound`. -/
theorem randomizedEulerMomentBound_def (d m : ℕ) (p T K L_p C_b ηNorm : ℝ) :
    randomizedEulerMomentBound d m p T K L_p C_b ηNorm =
      (3 ^ (p - 1) * ηNorm ^ p + randomizedEulerMomentRate d m p T K L_p C_b * T) *
        Real.exp (randomizedEulerMomentRate d m p T K L_p C_b * T) := by
  unfold randomizedEulerMomentBound
  rfl

/-- Nonnegativity of `randomizedEulerMomentBound` for `1 < p` and nonnegative parameters. -/
theorem randomizedEulerMomentBound_nonneg (d m : ℕ) {p T K L_p C_b ηNorm : ℝ}
    (hp : 1 < p) (hT : 0 ≤ T) (hK : 0 ≤ K) (hCb : 0 ≤ C_b) (hη : 0 ≤ ηNorm) :
    0 ≤ randomizedEulerMomentBound d m p T K L_p C_b ηNorm := by
  rw [randomizedEulerMomentBound_def]
  have hB : 0 ≤ randomizedEulerMomentRate d m p T K L_p C_b :=
    randomizedEulerMomentRate_nonneg d m hp hT hK hCb
  exact mul_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg hη _)) (mul_nonneg hB hT)) (Real.exp_pos _).le

/-- Explicit uniform `L^p` moment bound for the continuous-time randomized Euler scheme over
`t ∈ [0, T]` given an explicit linear-growth bound `‖b x‖ ≤ C_b * (1 + ‖x‖)`. -/
theorem integral_rpow_norm_randomizedEulerCont_le {n M : ℕ} {L : α → ℝ} {K p C_b : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hF : InClassF μ L K p H b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    (hCb : 0 ≤ C_b) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    {T : ℝ≥0} (hn : 0 < n) (hM : 0 < M) (η : EuclideanSpace ℝ (Fin d))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖randomizedEulerCont H b ξArr M (multidimUniformMesh T n) n W η t ω‖ ^ p ∂P ≤
      randomizedEulerMomentBound d m p (T : ℝ) K (LpNorm μ p L) C_b ‖η‖ := by
  rcases inClassF_iff.mp hF with ⟨hH, hb⟩
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_gt1 : (1 : ℝ) < p := by linarith
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  have hW_ad : ∀ j : Fin m, Adapted ℱ (W j) := fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted
  have hW_enl := hSetup.isFilteredIndepPreBrownian_enlarged hW
  have hb_meas : Measurable b := hb.measurable
  let mesh := multidimUniformMesh T n
  have hmesh_mono : Monotone mesh := monotone_multidimUniformMesh T n
  have hmesh : MonotoneOn mesh (Set.Iic n) := hmesh_mono.monotoneOn _
  let Y := randomizedEulerCont H b ξArr M mesh n W η
  let Yg := randomizedEulerGrid H b ξArr M mesh W η
  let Dr : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    randomizedEulerDrift H ξArr M k (Yg k ω) ω
  let C₀ : ℝ := max (K ^ (1 / p)) (LpNorm μ p L)
  let B : ℝ := randomizedEulerMomentRate d m p (T : ℝ) K (LpNorm μ p L) C_b
  have hB_nn : 0 ≤ B := randomizedEulerMomentRate_nonneg d m hp_gt1 T.coe_nonneg hK hCb
  have hYg_sm (k : ℕ) (hk : k < n) :
      StronglyMeasurable[enlargedFiltration ℱ ξArr hSetup.measurable (mesh k)] (Yg k) :=
    stronglyMeasurable_randomizedEulerGrid_enlarged hSetup.measurable
      hH.measurable hb_meas hmesh hW_ad M η hk.le
  have hYg_meas (k : ℕ) (hk : k < n) : Measurable (Yg k) :=
    (hYg_sm k hk).measurable.mono
      ((enlargedFiltration ℱ ξArr hSetup.measurable).le (mesh k)) le_rfl
  have hYg_lp (k : ℕ) (hk : k < n) : MemLp (Yg k) (ENNReal.ofReal p) P :=
    memLp_randomizedEulerGrid hW hSetup hp hF hL hmesh M η hk.le
  have hYg_pow_int (k : ℕ) (hk : k < n) : Integrable (fun ω ↦ ‖Yg k ω‖ ^ p) P :=
    integrable_norm_rpow_of_memLp hp0 (hYg_lp k hk)
  have hDr_lp (k : ℕ) (hk : k < n) : MemLp (Dr k) (ENNReal.ofReal p) P :=
    memLp_randomizedEulerDrift_step' hSetup hp1 hH hb_meas hL mesh hW_ad M η k
      (hYg_meas k hk) (hYg_lp k hk)
  have hbYg_sm (k : ℕ) (hk : k < n) :
      StronglyMeasurable[enlargedFiltration ℱ ξArr hSetup.measurable (mesh k)]
        (fun ω ↦ b (Yg k ω)) :=
    stronglyMeasurable_comp_matrix' hb_meas (hYg_sm k hk).measurable
  have hbYg_lp (k : ℕ) (hk : k < n) : MemLp (fun ω ↦ b (Yg k ω)) (ENNReal.ofReal p) P :=
    memLp_comp_linear_growth'
      (stronglyMeasurable_comp_matrix' hb_meas (hYg_meas k hk)).aestronglyMeasurable
      hb_growth (hYg_lp k hk)
  -- Step 1: Drift estimator `p`-th moment bound via Jensen and single-sample bound
  have hDr_int_le (k : ℕ) (hk : k < n) :
      ∫ ω, ‖Dr k ω‖ ^ p ∂P ≤ 2 ^ (p - 1) * C₀ ^ p * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hH_pow_int (j : ℕ) : Integrable (fun ω ↦ ‖H (ξArr k j ω) (Yg k ω)‖ ^ p) P :=
      integrable_norm_rpow_of_memLp hp0 <|
        memLp_H_comp_of_indep hp1 hH hL (hYg_meas k hk) (hYg_lp k hk)
          (hSetup.measurable k j) (hSetup.map_eq k j)
          (randomizedEulerGrid_indep_sample hSetup hH.measurable hb_meas mesh hW_ad M η k j)
    have hpt (ω : Ω) : ‖Dr k ω‖ ^ p ≤
        (M : ℝ)⁻¹ * ∑ j ∈ range M, ‖H (ξArr k j ω) (Yg k ω)‖ ^ p := by
      have htri : ‖Dr k ω‖ ≤ (M : ℝ)⁻¹ * ∑ j ∈ range M, ‖H (ξArr k j ω) (Yg k ω)‖ := by
        dsimp only [Dr]
        rw [randomizedEulerDrift_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hMpos.le)
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
        (rpow_avg_le_avg_rpow hM (fun _ _ ↦ norm_nonneg _) hp1)
    calc ∫ ω, ‖Dr k ω‖ ^ p ∂P
        ≤ ∫ ω, (M : ℝ)⁻¹ * ∑ j ∈ range M, ‖H (ξArr k j ω) (Yg k ω)‖ ^ p ∂P :=
          integral_mono (integrable_norm_rpow_of_memLp hp0 (hDr_lp k hk))
            ((integrable_finsetSum _ fun j _ ↦ hH_pow_int j).const_mul _) hpt
      _ = (M : ℝ)⁻¹ * ∑ j ∈ range M, ∫ ω, ‖H (ξArr k j ω) (Yg k ω)‖ ^ p ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hH_pow_int j]
      _ ≤ (M : ℝ)⁻¹ * ∑ _j ∈ range M,
            2 ^ (p - 1) * C₀ ^ p * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr hMpos.le)
          exact integral_rpow_norm_H_comp_of_indep hp1 hH hL (hYg_meas k hk) (hYg_lp k hk)
            (hSetup.measurable k j) (hSetup.map_eq k j)
            (randomizedEulerGrid_indep_sample hSetup hH.measurable hb_meas mesh hW_ad M η k j)
      _ = 2 ^ (p - 1) * C₀ ^ p * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
          rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
  -- Step 2: Diffusion `p`-th moment bound from linear growth
  have hb_int_le (k : ℕ) (hk : k < n) :
      ∫ ω, ‖b (Yg k ω)‖ ^ p ∂P ≤ C_b ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
    have hpt (ω : Ω) : ‖b (Yg k ω)‖ ^ p ≤ C_b ^ p * 2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p) := by
      calc ‖b (Yg k ω)‖ ^ p
          ≤ (C_b * (1 + ‖Yg k ω‖)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (hb_growth (Yg k ω)) hp0.le
        _ = C_b ^ p * (1 + ‖Yg k ω‖) ^ p := Real.mul_rpow hCb (by positivity)
        _ ≤ C_b ^ p * (2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p)) :=
            mul_le_mul_of_nonneg_left (rpow_one_add_le (norm_nonneg _) hp1)
              (Real.rpow_nonneg hCb p)
        _ = C_b ^ p * 2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p) := by ring
    calc ∫ ω, ‖b (Yg k ω)‖ ^ p ∂P
        ≤ ∫ ω, C_b ^ p * 2 ^ (p - 1) * (1 + ‖Yg k ω‖ ^ p) ∂P :=
          integral_mono (integrable_norm_rpow_of_memLp hp0 (hbYg_lp k hk))
            (((integrable_const (1 : ℝ)).add (hYg_pow_int k hk)).const_mul _) hpt
      _ = C_b ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hYg_pow_int k hk),
            integral_const, probReal_univ, one_smul]
  -- Step 3: Mesh-weighted moment inequality at every `s ≤ T`
  let f : ℝ≥0 → ℝ := fun s ↦ ∫ ω, ‖Y s ω‖ ^ p ∂P
  have hf_le (s : ℝ≥0) (hs : s ≤ T) :
      f s ≤ (3 ^ (p - 1) * ‖η‖ ^ p + B * (T : ℝ)) +
        B * ∑ k ∈ range n, ((min (mesh (k + 1)) s : ℝ) - (min (mesh k) s : ℝ)) * f (mesh k) := by
    let Δ : ℕ → ℝ := fun k ↦ (min (mesh (k + 1)) s : ℝ) - (min (mesh k) s : ℝ)
    let D : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ k ∈ range n, Δ k • Dr k ω
    let S : Ω → EuclideanSpace ℝ (Fin d) := vecSimpleGains mesh n (fun k ω' ↦ b (Yg k ω')) W s
    have hΔ_nn (k : ℕ) (_ : k < n) : 0 ≤ Δ k :=
      sub_nonneg.mpr (min_le_min_right (s : ℝ) (NNReal.coe_le_coe.mpr (hmesh_mono (Nat.le_succ k))))
    have hΔ_sum : ∑ k ∈ range n, Δ k ≤ (T : ℝ) := sum_delta_uniformMesh_le hn hs
    have hY_pow_int : Integrable (fun ω ↦ ‖Y s ω‖ ^ p) P :=
      integrable_norm_rpow_of_memLp hp0
        (memLp_randomizedEulerCont hW hW_cont hSetup hp hF hL hmesh M η s)
    have hD_pow_int : Integrable (fun ω ↦ ‖D ω‖ ^ p) P :=
      integrable_norm_rpow_of_memLp hp0
        (memLp_finsetSum (range n) fun k hk ↦ (hDr_lp k (Finset.mem_range.mp hk)).const_smul (Δ k))
    have hS_pow_int : Integrable (fun ω ↦ ‖S ω‖ ^ p) P :=
      integrable_norm_rpow_of_memLp hp0
        (memLp_vecSimpleGains hW_enl hW_cont hmesh hbYg_sm hp hbYg_lp s)
    have h3 : f s ≤ 3 ^ (p - 1) * (‖η‖ ^ p + (∫ ω, ‖D ω‖ ^ p ∂P) + ∫ ω, ‖S ω‖ ^ p ∂P) := by
      have hpt (ω : Ω) : ‖Y s ω‖ ^ p ≤ 3 ^ (p - 1) * (‖η‖ ^ p + ‖D ω‖ ^ p + ‖S ω‖ ^ p) := by
        have htri : ‖Y s ω‖ ≤ ‖η‖ + ‖D ω‖ + ‖S ω‖ := by
          have : Y s ω = η + D ω + S ω := randomizedEulerCont_apply H b ξArr M mesh n W η s ω
          rw [this]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        exact (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
          (rpow_add_three_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hp1)
      have hηD_int : Integrable (fun ω ↦ ‖η‖ ^ p + ‖D ω‖ ^ p) P :=
        (integrable_const _).add hD_pow_int
      calc f s
          ≤ ∫ ω, 3 ^ (p - 1) * (‖η‖ ^ p + ‖D ω‖ ^ p + ‖S ω‖ ^ p) ∂P :=
            integral_mono hY_pow_int ((hηD_int.add hS_pow_int).const_mul _) hpt
        _ = 3 ^ (p - 1) * (‖η‖ ^ p + (∫ ω, ‖D ω‖ ^ p ∂P) + ∫ ω, ‖S ω‖ ^ p ∂P) := by
            rw [integral_const_mul, integral_add hηD_int hS_pow_int,
              integral_add (integrable_const _) hD_pow_int, integral_const, probReal_univ, one_smul]
    have hD_bound : ∫ ω, ‖D ω‖ ^ p ∂P ≤
        (T : ℝ) ^ (p - 1) * 2 ^ (p - 1) * C₀ ^ p *
          ∑ k ∈ range n, Δ k * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
      calc ∫ ω, ‖D ω‖ ^ p ∂P
          ≤ (T : ℝ) ^ (p - 1) * ∑ k ∈ range n, Δ k * ∫ ω, ‖Dr k ω‖ ^ p ∂P :=
            integral_rpow_norm_weighted_sum_le hp1 hΔ_nn hΔ_sum hDr_lp
        _ ≤ (T : ℝ) ^ (p - 1) * ∑ k ∈ range n,
              Δ k * (2 ^ (p - 1) * C₀ ^ p * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P)) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (hDr_int_le k (Finset.mem_range.mp hk)) (hΔ_nn k (Finset.mem_range.mp hk)))
              (Real.rpow_nonneg T.coe_nonneg _)
        _ = (T : ℝ) ^ (p - 1) * 2 ^ (p - 1) * C₀ ^ p *
              ∑ k ∈ range n, Δ k * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
    have hS_bound : ∫ ω, ‖S ω‖ ^ p ∂P ≤
        multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * C_b ^ p * 2 ^ (p - 1) *
          ∑ k ∈ range n, Δ k * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
      calc ∫ ω, ‖S ω‖ ^ p ∂P
          ≤ multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
              ∑ k ∈ range n, Δ k * ∫ ω, ‖b (Yg k ω)‖ ^ p ∂P :=
            integral_rpow_norm_vecSimpleGains_uniformMesh_le hW_enl hW_cont hbYg_sm hp hbYg_lp hs
        _ ≤ multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
              ∑ k ∈ range n, Δ k * (C_b ^ p * 2 ^ (p - 1) * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P)) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (hb_int_le k (Finset.mem_range.mp hk)) (hΔ_nn k (Finset.mem_range.mp hk)))
              (mul_nonneg (multidimBdgConst_pos d m hp_gt1).le (Real.rpow_nonneg T.coe_nonneg _))
        _ = multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * C_b ^ p * 2 ^ (p - 1) *
              ∑ k ∈ range n, Δ k * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
    have h6 : (3 : ℝ) ^ (p - 1) * 2 ^ (p - 1) = 6 ^ (p - 1) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hmesh_f (k : ℕ) (hk : k ∈ range n) : ∫ ω, ‖Yg k ω‖ ^ p ∂P = f (mesh k) := by
      dsimp only [f]; congr 1; ext ω
      rw [show Y (mesh k) ω = Yg k ω from
        randomizedEulerCont_mesh H b ξArr M hmesh (Finset.mem_range.mp hk).le W η ω]
    have hsplit :
        ∑ k ∈ range n, Δ k * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) =
        (∑ k ∈ range n, Δ k) + ∑ k ∈ range n, Δ k * f (mesh k) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ by rw [hmesh_f k hk]; ring
    calc f s
        ≤ 3 ^ (p - 1) * (‖η‖ ^ p + (∫ ω, ‖D ω‖ ^ p ∂P) + ∫ ω, ‖S ω‖ ^ p ∂P) := h3
      _ ≤ 3 ^ (p - 1) * (‖η‖ ^ p +
            ((T : ℝ) ^ (p - 1) * 2 ^ (p - 1) * C₀ ^ p *
              ∑ k ∈ range n, Δ k * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P)) +
            (multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * C_b ^ p * 2 ^ (p - 1) *
              ∑ k ∈ range n, Δ k * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P))) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hD_bound) hS_bound)
            (Real.rpow_nonneg (by norm_num) _)
      _ = 3 ^ (p - 1) * ‖η‖ ^ p + B * ∑ k ∈ range n, Δ k * (1 + ∫ ω, ‖Yg k ω‖ ^ p ∂P) := by
          dsimp only [B, C₀]
          rw [randomizedEulerMomentRate_def, multidimEulerMomentRate_def, ← h6]; ring
      _ = 3 ^ (p - 1) * ‖η‖ ^ p + B * ((∑ k ∈ range n, Δ k) + ∑ k ∈ range n, Δ k * f (mesh k)) := by
          rw [hsplit]
      _ ≤ 3 ^ (p - 1) * ‖η‖ ^ p + B * ((T : ℝ) + ∑ k ∈ range n, Δ k * f (mesh k)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hΔ_sum le_rfl) hB_nn)
      _ = (3 ^ (p - 1) * ‖η‖ ^ p + B * (T : ℝ)) + B * ∑ k ∈ range n, Δ k * f (mesh k) := by ring
  -- Step 4: Grönwall inequality and monotonicity of `exp (B * ·)`
  have hf_nn : ∀ s ≤ T, 0 ≤ f s := fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hf_bdd : BddAbove (f '' Set.Icc 0 T) :=
    bddAbove_integral_rpow_norm_randomizedEulerCont hW hW_cont hSetup hp hF hL T n M η
  have hgron := mesh_gronwall_le hmesh hB_nn hf_nn hf_bdd hf_le ht
  have hA_nn : 0 ≤ 3 ^ (p - 1) * ‖η‖ ^ p + B * (T : ℝ) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg hB_nn T.coe_nonneg)
  have hexp_le : Real.exp (B * (t : ℝ)) ≤ Real.exp (B * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hB_nn)
  rw [randomizedEulerMomentBound_def]
  exact hgron.trans (mul_le_mul_of_nonneg_left hexp_le hA_nn)

/-- Repaired Lemma 1 (`lemma_finite_val`): uniform `L^p` moment bound on the continuous-time
randomized Euler scheme over `[0, T]`, all `n, M ≥ 1`, and all `(H, b) ∈ InClassFBounded μ L K p`
(incorporating `‖b 0‖ ≤ K`). -/
theorem lemma_finite_val {L : α → ℝ} {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ),
        InClassFBounded μ L K p H b →
        ∀ (n M : ℕ), 0 < n → 0 < M → ∀ t : ℝ≥0, t ≤ T →
          ∫ ω, ‖randomizedEulerCont H b ξArr M (multidimUniformMesh T n) n W η t ω‖ ^ p ∂P ≤ C := by
  refine ⟨randomizedEulerMomentBound d m p (T : ℝ) K (LpNorm μ p L) K ‖η‖,
    randomizedEulerMomentBound_nonneg d m (by linarith) T.coe_nonneg hK hK (norm_nonneg η), ?_⟩
  intro H b hFB n M hn hM t ht
  rcases inLipBounded_iff.mp (inClassFBounded_iff.mp hFB).2 with ⟨hLip, hb0⟩
  have hb_growth : ∀ x, ‖b x‖ ≤ K * (1 + ‖x‖) := fun x ↦ by
    have h1 := fact_basic_properties_iv hLip x
    rwa [max_eq_right hb0] at h1
  exact integral_rpow_norm_randomizedEulerCont_le hW hW_cont hSetup hp hFB.toInClassF hL
    hK hb_growth hn hM η ht

/-- Zero-diffusion specialization of Lemma 1 (`lemma_finite_val`) on `InClassF0 μ L K p`. -/
theorem lemma_finite_val_zero_diff {L : α → ℝ} {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ),
        InClassF0 μ L K p H b →
        ∀ (n M : ℕ), 0 < n → 0 < M → ∀ t : ℝ≥0, t ≤ T →
          ∫ ω, ‖randomizedEulerCont H b ξArr M (multidimUniformMesh T n) n W η t ω‖ ^ p ∂P ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := lemma_finite_val hW hW_cont hSetup hp hK hL T η
  exact ⟨C, hC_nn, fun H b hF0 ↦ hC H b (InClassF0_imp_InClassFBounded hK hF0)⟩

end Lemma1

/-! ### 3. Lemma 2: Standard vs. Randomized Euler Error Bounds (`lemma_error`) -/

section Lemma2

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure α} {d m : ℕ}

/-- Explicit constant in the uniform `L^p` comparison bound between the standard and randomized
Euler–Maruyama schemes, depending only on `d, m, p, T, K, L_1, L_p, C_b, ηNorm`. -/
def randomizedEulerErrorConst (d m : ℕ) (p T K L_1 L_p C_b ηNorm : ℝ) : ℝ :=
  (8 ^ (p - 1) * T ^ p * (driftApproxConst d K p L_p) ^ p *
    (1 + randomizedEulerMomentBound d m p T K L_p C_b ηNorm) *
    Real.exp ((4 ^ (p - 1) * T ^ (p - 1) * L_1 ^ p +
      2 ^ (p - 1) * multidimBdgConst d m p * T ^ (p / 2 - 1) * K ^ p) * T)) ^ (1 / p)

/-- Definitional unfolding of `randomizedEulerErrorConst`. -/
theorem randomizedEulerErrorConst_def (d m : ℕ) (p T K L_1 L_p C_b ηNorm : ℝ) :
    randomizedEulerErrorConst d m p T K L_1 L_p C_b ηNorm =
      (8 ^ (p - 1) * T ^ p * (driftApproxConst d K p L_p) ^ p *
        (1 + randomizedEulerMomentBound d m p T K L_p C_b ηNorm) *
        Real.exp ((4 ^ (p - 1) * T ^ (p - 1) * L_1 ^ p +
          2 ^ (p - 1) * multidimBdgConst d m p * T ^ (p / 2 - 1) * K ^ p) * T)) ^ (1 / p) := by
  unfold randomizedEulerErrorConst
  rfl

/-- Nonnegativity of `randomizedEulerErrorConst` for `1 < p` and nonnegative parameters. -/
theorem randomizedEulerErrorConst_nonneg (d m : ℕ) {p T K L_1 L_p C_b ηNorm : ℝ}
    (hp : 1 < p) (hT : 0 ≤ T) (hK : 0 ≤ K) (hCb : 0 ≤ C_b) (hη : 0 ≤ ηNorm) :
    0 ≤ randomizedEulerErrorConst d m p T K L_1 L_p C_b ηNorm := by
  rw [randomizedEulerErrorConst_def]
  have hM_nn : 0 ≤ randomizedEulerMomentBound d m p T K L_p C_b ηNorm :=
    randomizedEulerMomentBound_nonneg d m hp hT hK hCb hη
  refine Real.rpow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_) _
  · exact Real.rpow_nonneg (by norm_num) _
  · exact Real.rpow_nonneg hT _
  · exact Real.rpow_nonneg (driftApproxConst_nonneg d hK) _
  · linarith
  · exact (Real.exp_pos _).le

/-- Continuous-time `L^p` comparison bound between the standard Euler–Maruyama scheme and the
randomized Euler scheme over `t ∈ [0, T]` given an explicit linear-growth bound on `b`. -/
theorem integral_rpow_norm_euler_sub_randomizedEulerCont_le {n M : ℕ} {L : α → ℝ} {K p C_b : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hF : InClassF μ L K p H b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    (hCb : 0 ≤ C_b) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    {T : ℝ≥0} (hn : 0 < n) (hM : 0 < M) (η : EuclideanSpace ℝ (Fin d))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖matrixEulerCont (driftOf μ H) b (multidimUniformMesh T n) n W (fun _ ↦ η) t ω -
        randomizedEulerCont H b ξArr M (multidimUniformMesh T n) n W η t ω‖ ^ p ∂P ≤
      (randomizedEulerErrorConst d m p (T : ℝ) K (LpNorm μ 1 L) (LpNorm μ p L) C_b ‖η‖) ^ p *
        (M : ℝ) ^ (-(p / 2)) := by
  rcases inClassF_iff.mp hF with ⟨hH, hb⟩
  have hP : IsProbabilityMeasure P := (isFilteredIndepPreBrownian_iff.mp hW).1
  have hμ : IsProbabilityMeasure μ := by
    rw [← hSetup.map_eq 0 0]
    exact (Measure.isProbabilityMeasure_map_iff (hSetup.measurable 0 0).aemeasurable).mpr hP
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_gt1 : (1 : ℝ) < p := by linarith
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  have hW_ad : ∀ j : Fin m, Adapted ℱ (W j) := fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).adapted
  have hW_enl := hSetup.isFilteredIndepPreBrownian_enlarged hW
  let 𝒢 := enlargedFiltration ℱ ξArr hSetup.measurable
  let a := driftOf μ H
  have ha_meas : Measurable a := measurable_driftOf hp1 hH hL
  have hb_meas : Measurable b := hb.measurable
  let C_a : ℝ := max (K ^ (1 / p)) (LpNorm μ p L)
  have hCa_nn : 0 ≤ C_a := (Real.rpow_nonneg hK _).trans (le_max_left _ _)
  have ha_growth : ∀ x, ‖a x‖ ≤ C_a * (1 + ‖x‖) := fun x ↦ by
    have h0_le : LpNorm μ p (fun s ↦ H s 0) ≤ K ^ (1 / p) := by
      rw [LpNorm_def]
      exact Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hH.origin_moment_le (by positivity)
    exact (fact_basic_properties_iii hp1 hH hL x).trans
      (mul_le_mul_of_nonneg_right (max_le_max h0_le le_rfl) (by positivity))
  have ha_lip : ∀ x y, ‖a x - a y‖ ≤ LpNorm μ 1 L * ‖x - y‖ := fun x y ↦ by
    have hL_int : Integrable L μ :=
      hL.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
    have hint_le : ∫ s, L s ∂μ ≤ LpNorm μ 1 L := by
      have hLp1 : LpNorm μ 1 L = ∫ s, ‖L s‖ ∂μ := by
        rw [LpNorm_def, div_one, Real.rpow_one]
        congr 1; ext s; exact Real.rpow_one ‖L s‖
      rw [hLp1]
      exact integral_mono hL_int hL_int.norm fun s ↦ le_abs_self (L s)
    exact (fact_basic_properties_ii hp1 hH hL x y).trans
      (mul_le_mul_of_nonneg_right hint_le (norm_nonneg _))
  let mesh := multidimUniformMesh T n
  have hmesh_mono : Monotone mesh := monotone_multidimUniformMesh T n
  have hmesh : MonotoneOn mesh (Set.Iic n) := hmesh_mono.monotoneOn _
  let XE := matrixEulerCont a b mesh n W (fun _ ↦ η)
  let XEg := matrixEulerGrid a b mesh W (fun _ ↦ η)
  let XR := randomizedEulerCont H b ξArr M mesh n W η
  let XRg := randomizedEulerGrid H b ξArr M mesh W η
  let Dr : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    randomizedEulerDrift H ξArr M k (XRg k ω) ω
  have hXEg_sm (k : ℕ) (hk : k < n) : StronglyMeasurable[𝒢 (mesh k)] (XEg k) :=
    (stronglyMeasurable_matrixEulerGrid ha_meas hb_meas hmesh hW_ad
      stronglyMeasurable_const hk.le).mono (by simp [𝒢, enlargedFiltration_apply])
  have hXEg_meas (k : ℕ) (hk : k < n) : Measurable (XEg k) :=
    (hXEg_sm k hk).measurable.mono (𝒢.le (mesh k)) le_rfl
  have hXEg_lp (k : ℕ) (hk : k < n) : MemLp (XEg k) (ENNReal.ofReal p) P :=
    memLp_matrixEulerGrid ha_meas hb_meas ha_growth hb_growth hmesh hW
      stronglyMeasurable_const hp (memLp_const η) hk.le
  have hXRg_sm (k : ℕ) (hk : k < n) : StronglyMeasurable[𝒢 (mesh k)] (XRg k) :=
    stronglyMeasurable_randomizedEulerGrid_enlarged hSetup.measurable
      hH.measurable hb_meas hmesh hW_ad M η hk.le
  have hXRg_meas (k : ℕ) (hk : k < n) : Measurable (XRg k) :=
    (hXRg_sm k hk).measurable.mono (𝒢.le (mesh k)) le_rfl
  have hXRg_lp (k : ℕ) (hk : k < n) : MemLp (XRg k) (ENNReal.ofReal p) P :=
    memLp_randomizedEulerGrid hW hSetup hp hF hL hmesh M η hk.le
  have hDr_lp (k : ℕ) (hk : k < n) : MemLp (Dr k) (ENNReal.ofReal p) P :=
    memLp_randomizedEulerDrift_step' hSetup hp1 hH hb_meas hL mesh hW_ad M η k
      (hXRg_meas k hk) (hXRg_lp k hk)
  have haXEg_lp (k : ℕ) (hk : k < n) : MemLp (fun ω ↦ a (XEg k ω)) (ENNReal.ofReal p) P :=
    memLp_comp_linear_growth' (ha_meas.comp (hXEg_meas k hk)).aestronglyMeasurable
      ha_growth (hXEg_lp k hk)
  have haXRg_lp (k : ℕ) (hk : k < n) : MemLp (fun ω ↦ a (XRg k ω)) (ENNReal.ofReal p) P :=
    memLp_comp_linear_growth' (ha_meas.comp (hXRg_meas k hk)).aestronglyMeasurable
      ha_growth (hXRg_lp k hk)
  have hbDiff_sm (k : ℕ) (hk : k < n) :
      StronglyMeasurable[𝒢 (mesh k)] (fun ω ↦ b (XEg k ω) - b (XRg k ω)) :=
    (stronglyMeasurable_comp_matrix' hb_meas (hXEg_sm k hk).measurable).sub
      (stronglyMeasurable_comp_matrix' hb_meas (hXRg_sm k hk).measurable)
  have hbDiff_lp (k : ℕ) (hk : k < n) :
      MemLp (fun ω ↦ b (XEg k ω) - b (XRg k ω)) (ENNReal.ofReal p) P :=
    (memLp_comp_linear_growth'
      (stronglyMeasurable_comp_matrix' hb_meas (hXEg_meas k hk)).aestronglyMeasurable
      hb_growth (hXEg_lp k hk)).sub
      (memLp_comp_linear_growth'
        (stronglyMeasurable_comp_matrix' hb_meas (hXRg_meas k hk)).aestronglyMeasurable
        hb_growth (hXRg_lp k hk))
  -- Constants for Grönwall
  let M_bdd : ℝ := randomizedEulerMomentBound d m p (T : ℝ) K (LpNorm μ p L) C_b ‖η‖
  have hMbdd_nn : 0 ≤ M_bdd :=
    randomizedEulerMomentBound_nonneg d m hp_gt1 T.coe_nonneg hK hCb (norm_nonneg η)
  let A_coef : ℝ := 8 ^ (p - 1) * (T : ℝ) ^ p * (driftApproxConst d K p (LpNorm μ p L)) ^ p *
    (1 + M_bdd)
  let B_err : ℝ := 4 ^ (p - 1) * (T : ℝ) ^ (p - 1) * (LpNorm μ 1 L) ^ p +
    2 ^ (p - 1) * multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * K ^ p
  have hBerr_nn : 0 ≤ B_err := add_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg T.coe_nonneg _))
      (Real.rpow_nonneg (LpNorm_nonneg μ 1 L) _))
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (multidimBdgConst_pos d m hp_gt1).le) (Real.rpow_nonneg T.coe_nonneg _))
      (Real.rpow_nonneg hK _))
  -- Step 1: Per-step Monte Carlo drift approximation bound combining Lemma 3 and Lemma 1
  have hMC_int_le (k : ℕ) (hk : k < n) :
      ∫ ω, ‖a (XRg k ω) - Dr k ω‖ ^ p ∂P ≤
        2 ^ (p - 1) * (driftApproxConst d K p (LpNorm μ p L)) ^ p * (1 + M_bdd) *
          (M : ℝ) ^ (-(p / 2)) := by
    have hlem3 := lem_a_diff_pointwise hW hSetup hp hF hL hmesh hM η hk.le
    have hD_nn : 0 ≤ driftApproxConst d K p (LpNorm μ p L) := driftApproxConst_nonneg d hK
    have hmesh_k_le : mesh k ≤ T :=
      (hmesh_mono hk.le).trans_eq (multidimUniformMesh_last T hn.ne')
    have hXRg_mom : ∫ ω, ‖XRg k ω‖ ^ p ∂P ≤ M_bdd := by
      have hEq : ∫ ω, ‖XRg k ω‖ ^ p ∂P = ∫ ω, ‖XR (mesh k) ω‖ ^ p ∂P := by
        congr 1; ext ω
        rw [show XR (mesh k) ω = XRg k ω from
          randomizedEulerCont_mesh H b ξArr M hmesh hk.le W η ω]
      rw [hEq]
      exact integral_rpow_norm_randomizedEulerCont_le hW hW_cont hSetup hp hF hL
        hCb hb_growth hn hM η hmesh_k_le
    have hMpow : ((M : ℝ) ^ (-(1 / 2 : ℝ))) ^ p = (M : ℝ) ^ (-(p / 2)) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg M)]; congr 1; ring
    have h1X_nn : 0 ≤ 1 + LpNorm P p (XRg k) := by linarith [LpNorm_nonneg P p (XRg k)]
    rw [← LpNorm_rpow_eq hp0]
    calc (LpNorm P p (fun ω ↦ a (XRg k ω) - Dr k ω)) ^ p
        ≤ (driftApproxConst d K p (LpNorm μ p L) * (1 + LpNorm P p (XRg k)) *
            (M : ℝ) ^ (-(1 / 2 : ℝ))) ^ p :=
          Real.rpow_le_rpow (LpNorm_nonneg P p _) hlem3 hp0.le
      _ = (driftApproxConst d K p (LpNorm μ p L)) ^ p * (1 + LpNorm P p (XRg k)) ^ p *
            ((M : ℝ) ^ (-(1 / 2 : ℝ))) ^ p := by
          rw [Real.mul_rpow (mul_nonneg hD_nn h1X_nn) (Real.rpow_nonneg (Nat.cast_nonneg M) _),
            Real.mul_rpow hD_nn h1X_nn]
      _ ≤ (driftApproxConst d K p (LpNorm μ p L)) ^ p *
            (2 ^ (p - 1) * (1 + (LpNorm P p (XRg k)) ^ p)) * (M : ℝ) ^ (-(p / 2)) := by
          rw [hMpow]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_one_add_le (LpNorm_nonneg P p _) hp1) (Real.rpow_nonneg hD_nn p))
            (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      _ = 2 ^ (p - 1) * (driftApproxConst d K p (LpNorm μ p L)) ^ p *
            (1 + ∫ ω, ‖XRg k ω‖ ^ p ∂P) * (M : ℝ) ^ (-(p / 2)) := by
          rw [LpNorm_rpow_eq hp0]; ring
      _ ≤ 2 ^ (p - 1) * (driftApproxConst d K p (LpNorm μ p L)) ^ p *
            (1 + M_bdd) * (M : ℝ) ^ (-(p / 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add_right hXRg_mom 1)
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hD_nn p)))
            (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  -- Step 2: Mesh-weighted error inequality at every `s ≤ T`
  let f : ℝ≥0 → ℝ := fun s ↦ ∫ ω, ‖XE s ω - XR s ω‖ ^ p ∂P
  have hmesh_f (k : ℕ) (hk : k < n) : ∫ ω, ‖XEg k ω - XRg k ω‖ ^ p ∂P = f (mesh k) := by
    dsimp only [f]; congr 1; ext ω
    rw [show XE (mesh k) ω = XEg k ω from
        matrixEulerCont_mesh a b hmesh hk.le W (fun _ ↦ η) ω,
      show XR (mesh k) ω = XRg k ω from
        randomizedEulerCont_mesh H b ξArr M hmesh hk.le W η ω]
  have hf_le (s : ℝ≥0) (hs : s ≤ T) :
      f s ≤ A_coef * (M : ℝ) ^ (-(p / 2)) +
        B_err * ∑ k ∈ range n,
          ((min (mesh (k + 1)) s : ℝ) - (min (mesh k) s : ℝ)) * f (mesh k) := by
    let Δ : ℕ → ℝ := fun k ↦ (min (mesh (k + 1)) s : ℝ) - (min (mesh k) s : ℝ)
    let Adiff : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∑ k ∈ range n, Δ k • (a (XEg k ω) - Dr k ω)
    let Bdiff : Ω → EuclideanSpace ℝ (Fin d) :=
      vecSimpleGains mesh n (fun k ω' ↦ b (XEg k ω') - b (XRg k ω')) W s
    have hΔ_nn (k : ℕ) (_ : k < n) : 0 ≤ Δ k :=
      sub_nonneg.mpr (min_le_min_right (s : ℝ) (NNReal.coe_le_coe.mpr (hmesh_mono (Nat.le_succ k))))
    have hΔ_sum : ∑ k ∈ range n, Δ k ≤ (T : ℝ) := sum_delta_uniformMesh_le hn hs
    have hAdiff_lp : MemLp Adiff (ENNReal.ofReal p) P :=
      memLp_finsetSum (range n) fun k hk ↦
        ((haXEg_lp k (Finset.mem_range.mp hk)).sub (hDr_lp k (Finset.mem_range.mp hk))).const_smul
          (Δ k)
    have hBdiff_lp : MemLp Bdiff (ENNReal.ofReal p) P :=
      memLp_vecSimpleGains hW_enl hW_cont hmesh hbDiff_sm hp hbDiff_lp s
    have hdecomp (ω : Ω) : XE s ω - XR s ω = Adiff ω + Bdiff ω := by
      dsimp only [XE, XR, Adiff, Bdiff, Δ]
      rw [matrixEulerCont_apply, randomizedEulerCont_apply, ← vecSimpleGains_sub]
      have hsum_sub :
          (∑ k ∈ range n, ((min (mesh (k + 1)) s : ℝ) - (min (mesh k) s : ℝ)) • a (XEg k ω)) -
            (∑ k ∈ range n, ((min (mesh (k + 1)) s : ℝ) - (min (mesh k) s : ℝ)) • Dr k ω) =
          ∑ k ∈ range n,
            ((min (mesh (k + 1)) s : ℝ) - (min (mesh k) s : ℝ)) • (a (XEg k ω) - Dr k ω) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      rw [← hsum_sub]; abel
    have h2 : f s ≤ 2 ^ (p - 1) * ((∫ ω, ‖Adiff ω‖ ^ p ∂P) + ∫ ω, ‖Bdiff ω‖ ^ p ∂P) := by
      have hEq : f s = ∫ ω, ‖Adiff ω + Bdiff ω‖ ^ p ∂P := by
        dsimp only [f]; congr 1; ext ω; rw [hdecomp ω]
      rw [hEq]
      exact integral_rpow_norm_add_le hp1 hAdiff_lp hBdiff_lp
    have hA_term_le (k : ℕ) (hk : k < n) :
        ∫ ω, ‖a (XEg k ω) - Dr k ω‖ ^ p ∂P ≤
          2 ^ (p - 1) * ((LpNorm μ 1 L) ^ p * f (mesh k) +
            2 ^ (p - 1) * (driftApproxConst d K p (LpNorm μ p L)) ^ p * (1 + M_bdd) *
              (M : ℝ) ^ (-(p / 2))) := by
      have hsplit_eq : (fun ω ↦ ‖a (XEg k ω) - Dr k ω‖ ^ p) =
          fun ω ↦ ‖(a (XEg k ω) - a (XRg k ω)) + (a (XRg k ω) - Dr k ω)‖ ^ p := by
        funext ω; congr 2; abel
      have haLip_int : ∫ ω, ‖a (XEg k ω) - a (XRg k ω)‖ ^ p ∂P ≤
          (LpNorm μ 1 L) ^ p * f (mesh k) := by
        have hpt (ω : Ω) : ‖a (XEg k ω) - a (XRg k ω)‖ ^ p ≤
            (LpNorm μ 1 L) ^ p * ‖XEg k ω - XRg k ω‖ ^ p := by
          calc ‖a (XEg k ω) - a (XRg k ω)‖ ^ p
              ≤ (LpNorm μ 1 L * ‖XEg k ω - XRg k ω‖) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) (ha_lip _ _) hp0.le
            _ = (LpNorm μ 1 L) ^ p * ‖XEg k ω - XRg k ω‖ ^ p :=
                Real.mul_rpow (LpNorm_nonneg μ 1 L) (norm_nonneg _)
        calc ∫ ω, ‖a (XEg k ω) - a (XRg k ω)‖ ^ p ∂P
            ≤ ∫ ω, (LpNorm μ 1 L) ^ p * ‖XEg k ω - XRg k ω‖ ^ p ∂P :=
              integral_mono (integrable_norm_sub_rpow_of_memLp hp0 (haXEg_lp k hk) (haXRg_lp k hk))
                ((integrable_norm_sub_rpow_of_memLp hp0 (hXEg_lp k hk) (hXRg_lp k hk)).const_mul _)
                hpt
          _ = (LpNorm μ 1 L) ^ p * f (mesh k) := by rw [integral_const_mul, hmesh_f k hk]
      calc ∫ ω, ‖a (XEg k ω) - Dr k ω‖ ^ p ∂P
          = ∫ ω, ‖(a (XEg k ω) - a (XRg k ω)) + (a (XRg k ω) - Dr k ω)‖ ^ p ∂P := by rw [hsplit_eq]
        _ ≤ 2 ^ (p - 1) * ((∫ ω, ‖a (XEg k ω) - a (XRg k ω)‖ ^ p ∂P) +
              ∫ ω, ‖a (XRg k ω) - Dr k ω‖ ^ p ∂P) :=
            integral_rpow_norm_add_le hp1
              ((haXEg_lp k hk).sub (haXRg_lp k hk)) ((haXRg_lp k hk).sub (hDr_lp k hk))
        _ ≤ 2 ^ (p - 1) * ((LpNorm μ 1 L) ^ p * f (mesh k) +
              2 ^ (p - 1) * (driftApproxConst d K p (LpNorm μ p L)) ^ p * (1 + M_bdd) *
                (M : ℝ) ^ (-(p / 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add haLip_int (hMC_int_le k hk))
              (Real.rpow_nonneg (by norm_num) _)
    have h4 : (2 : ℝ) ^ (p - 1) * 2 ^ (p - 1) = 4 ^ (p - 1) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h8 : (2 : ℝ) ^ (p - 1) * 4 ^ (p - 1) = 8 ^ (p - 1) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    have hAdiff_bound : ∫ ω, ‖Adiff ω‖ ^ p ∂P ≤
        2 ^ (p - 1) * (T : ℝ) ^ (p - 1) * (LpNorm μ 1 L) ^ p * (∑ k ∈ range n, Δ k * f (mesh k)) +
        4 ^ (p - 1) * (T : ℝ) ^ p * (driftApproxConst d K p (LpNorm μ p L)) ^ p * (1 + M_bdd) *
          (M : ℝ) ^ (-(p / 2)) := by
      let cMC : ℝ := 2 ^ (p - 1) * (driftApproxConst d K p (LpNorm μ p L)) ^ p * (1 + M_bdd) *
        (M : ℝ) ^ (-(p / 2))
      have hcMC_nn : 0 ≤ cMC := mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (driftApproxConst_nonneg d hK) _))
        (by linarith)) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      have hTp : (T : ℝ) ^ (p - 1) * (T : ℝ) = (T : ℝ) ^ p :=
        rpow_sub_one_mul_self T.coe_nonneg hp1
      calc ∫ ω, ‖Adiff ω‖ ^ p ∂P
          ≤ (T : ℝ) ^ (p - 1) * ∑ k ∈ range n, Δ k * ∫ ω, ‖a (XEg k ω) - Dr k ω‖ ^ p ∂P :=
            integral_rpow_norm_weighted_sum_le hp1 hΔ_nn hΔ_sum
              (fun k hk ↦ (haXEg_lp k hk).sub (hDr_lp k hk))
        _ ≤ (T : ℝ) ^ (p - 1) * ∑ k ∈ range n,
              Δ k * (2 ^ (p - 1) * ((LpNorm μ 1 L) ^ p * f (mesh k) + cMC)) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (hA_term_le k (Finset.mem_range.mp hk)) (hΔ_nn k (Finset.mem_range.mp hk)))
              (Real.rpow_nonneg T.coe_nonneg _)
        _ = 2 ^ (p - 1) * (T : ℝ) ^ (p - 1) * (LpNorm μ 1 L) ^ p *
              (∑ k ∈ range n, Δ k * f (mesh k)) +
            2 ^ (p - 1) * (T : ℝ) ^ (p - 1) * cMC * (∑ k ∈ range n, Δ k) := by
            rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun k _ ↦ by ring
        _ ≤ 2 ^ (p - 1) * (T : ℝ) ^ (p - 1) * (LpNorm μ 1 L) ^ p *
              (∑ k ∈ range n, Δ k * f (mesh k)) +
            2 ^ (p - 1) * (T : ℝ) ^ (p - 1) * cMC * (T : ℝ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ_sum
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (Real.rpow_nonneg T.coe_nonneg _)) hcMC_nn))
        _ = 2 ^ (p - 1) * (T : ℝ) ^ (p - 1) * (LpNorm μ 1 L) ^ p *
              (∑ k ∈ range n, Δ k * f (mesh k)) +
            4 ^ (p - 1) * (T : ℝ) ^ p * (driftApproxConst d K p (LpNorm μ p L)) ^ p * (1 + M_bdd) *
              (M : ℝ) ^ (-(p / 2)) := by
            dsimp only [cMC]; rw [← h4, ← hTp]; ring
    have hBdiff_bound : ∫ ω, ‖Bdiff ω‖ ^ p ∂P ≤
        multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * K ^ p *
          ∑ k ∈ range n, Δ k * f (mesh k) := by
      have hbLip_int (k : ℕ) (hk : k < n) :
          ∫ ω, ‖b (XEg k ω) - b (XRg k ω)‖ ^ p ∂P ≤ K ^ p * f (mesh k) := by
        have hpt (ω : Ω) : ‖b (XEg k ω) - b (XRg k ω)‖ ^ p ≤ K ^ p * ‖XEg k ω - XRg k ω‖ ^ p := by
          calc ‖b (XEg k ω) - b (XRg k ω)‖ ^ p
              ≤ (K * ‖XEg k ω - XRg k ω‖) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) ((inLip_iff.mp hb) _ _) hp0.le
            _ = K ^ p * ‖XEg k ω - XRg k ω‖ ^ p := Real.mul_rpow hK (norm_nonneg _)
        calc ∫ ω, ‖b (XEg k ω) - b (XRg k ω)‖ ^ p ∂P
            ≤ ∫ ω, K ^ p * ‖XEg k ω - XRg k ω‖ ^ p ∂P :=
              integral_mono (integrable_norm_rpow_of_memLp hp0 (hbDiff_lp k hk))
                ((integrable_norm_sub_rpow_of_memLp hp0 (hXEg_lp k hk) (hXRg_lp k hk)).const_mul _)
                hpt
          _ = K ^ p * f (mesh k) := by rw [integral_const_mul, hmesh_f k hk]
      calc ∫ ω, ‖Bdiff ω‖ ^ p ∂P
          ≤ multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
              ∑ k ∈ range n, Δ k * ∫ ω, ‖b (XEg k ω) - b (XRg k ω)‖ ^ p ∂P :=
            integral_rpow_norm_vecSimpleGains_uniformMesh_le
              hW_enl hW_cont hbDiff_sm hp hbDiff_lp hs
        _ ≤ multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) *
              ∑ k ∈ range n, Δ k * (K ^ p * f (mesh k)) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (hbLip_int k (Finset.mem_range.mp hk)) (hΔ_nn k (Finset.mem_range.mp hk)))
              (mul_nonneg (multidimBdgConst_pos d m hp_gt1).le (Real.rpow_nonneg T.coe_nonneg _))
        _ = multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * K ^ p *
              ∑ k ∈ range n, Δ k * f (mesh k) := by
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
    calc f s
        ≤ 2 ^ (p - 1) * ((∫ ω, ‖Adiff ω‖ ^ p ∂P) + ∫ ω, ‖Bdiff ω‖ ^ p ∂P) := h2
      _ ≤ 2 ^ (p - 1) *
            ((2 ^ (p - 1) * (T : ℝ) ^ (p - 1) * (LpNorm μ 1 L) ^ p *
                (∑ k ∈ range n, Δ k * f (mesh k)) +
              4 ^ (p - 1) * (T : ℝ) ^ p * (driftApproxConst d K p (LpNorm μ p L)) ^ p *
                (1 + M_bdd) * (M : ℝ) ^ (-(p / 2))) +
            (multidimBdgConst d m p * (T : ℝ) ^ (p / 2 - 1) * K ^ p *
              ∑ k ∈ range n, Δ k * f (mesh k))) :=
          mul_le_mul_of_nonneg_left (add_le_add hAdiff_bound hBdiff_bound)
            (Real.rpow_nonneg (by norm_num) _)
      _ = A_coef * (M : ℝ) ^ (-(p / 2)) + B_err * ∑ k ∈ range n, Δ k * f (mesh k) := by
          dsimp only [A_coef, B_err]; rw [← h8, ← h4]; ring
  -- Step 3: Boundedness of `f` on `[0, T]` and Grönwall inequality
  have hf_nn : ∀ s ≤ T, 0 ≤ f s := fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hf_bdd : BddAbove (f '' Set.Icc 0 T) := by
    let B_E := multidimEulerMomentRate d m p (T : ℝ) C_a C_b
    have hBE_nn : 0 ≤ B_E := multidimEulerMomentRate_nonneg d m hp_gt1 T.coe_nonneg hCa_nn hCb
    let U_E := (3 ^ (p - 1) * ‖η‖ ^ p + B_E * (T : ℝ)) * Real.exp (B_E * (T : ℝ))
    refine ⟨2 ^ (p - 1) * (U_E + M_bdd), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hXE_lp := memLp_matrixEulerCont ha_meas hb_meas ha_growth hb_growth hmesh hW hW_cont
      stronglyMeasurable_const hp (memLp_const η) s
    have hXR_lp := memLp_randomizedEulerCont hW hW_cont hSetup hp hF hL hmesh M η s
    have hXE_le : ∫ ω, ‖XE s ω‖ ^ p ∂P ≤ U_E := by
      have h1 := integral_rpow_norm_matrixEulerCont_le ha_meas hb_meas hCa_nn hCb ha_growth
        hb_growth hmesh hW hW_cont stronglyMeasurable_const hp (memLp_const η) hs.2
      have hconst : ∫ _ω : Ω, ‖η‖ ^ p ∂P = ‖η‖ ^ p := by
        rw [integral_const, probReal_univ, one_smul]
      rw [hconst] at h1
      have hA_nn : 0 ≤ 3 ^ (p - 1) * ‖η‖ ^ p + B_E * (T : ℝ) :=
        add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (norm_nonneg _) _)) (mul_nonneg hBE_nn T.coe_nonneg)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hBE_nn)) hA_nn)
    have hXR_le : ∫ ω, ‖XR s ω‖ ^ p ∂P ≤ M_bdd :=
      integral_rpow_norm_randomizedEulerCont_le hW hW_cont hSetup hp hF hL
        hCb hb_growth hn hM η hs.2
    exact (integral_rpow_norm_sub_le hp1 hXE_lp hXR_lp).trans
      (mul_le_mul_of_nonneg_left (add_le_add hXE_le hXR_le) (Real.rpow_nonneg (by norm_num) _))
  have hgron := mesh_gronwall_le hmesh hBerr_nn hf_nn hf_bdd hf_le ht
  have hAcoef_nn : 0 ≤ A_coef := mul_nonneg (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg T.coe_nonneg _))
    (Real.rpow_nonneg (driftApproxConst_nonneg d hK) _)) (by linarith)
  have hexp_le : Real.exp (B_err * (t : ℝ)) ≤ Real.exp (B_err * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hBerr_nn)
  have hconst_rpow :
      (randomizedEulerErrorConst d m p (T : ℝ) K (LpNorm μ 1 L) (LpNorm μ p L) C_b ‖η‖) ^ p =
        A_coef * Real.exp (B_err * (T : ℝ)) := by
    rw [randomizedEulerErrorConst_def, one_div]
    exact Real.rpow_inv_rpow (mul_nonneg hAcoef_nn (Real.exp_pos _).le) hp0.ne'
  rw [hconst_rpow]
  calc f t
      ≤ A_coef * (M : ℝ) ^ (-(p / 2)) * Real.exp (B_err * (t : ℝ)) := hgron
    _ ≤ A_coef * (M : ℝ) ^ (-(p / 2)) * Real.exp (B_err * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le
          (mul_nonneg hAcoef_nn (Real.rpow_nonneg (Nat.cast_nonneg M) _))
    _ = A_coef * Real.exp (B_err * (T : ℝ)) * (M : ℝ) ^ (-(p / 2)) := by ring

/-- Discrete terminal `L^p` comparison bound between the standard and randomized Euler schemes at
step `n` (`t = T`), given an explicit linear-growth bound on `b`. -/
theorem LpNorm_euler_sub_randomizedEulerGrid_le {n M : ℕ} {L : α → ℝ} {K p C_b : ℝ}
    {H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hF : InClassF μ L K p H b)
    (hL : MemLp L (ENNReal.ofReal p) μ)
    (hCb : 0 ≤ C_b) (hb_growth : ∀ x, ‖b x‖ ≤ C_b * (1 + ‖x‖))
    {T : ℝ≥0} (hn : 0 < n) (hM : 0 < M) (η : EuclideanSpace ℝ (Fin d)) :
    LpNorm P p (fun ω ↦
        matrixEulerGrid (driftOf μ H) b (multidimUniformMesh T n) W (fun _ ↦ η) n ω -
          randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
      randomizedEulerErrorConst d m p (T : ℝ) K (LpNorm μ 1 L) (LpNorm μ p L) C_b ‖η‖ *
        (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (inClassF_iff.mp hF).1.origin_moment_le
  let mesh := multidimUniformMesh T n
  have hmesh : MonotoneOn mesh (Set.Iic n) := (monotone_multidimUniformMesh T n).monotoneOn _
  have hmesh_last : mesh n = T := multidimUniformMesh_last T hn.ne'
  have hgrid_eq : (fun ω ↦
      matrixEulerGrid (driftOf μ H) b mesh W (fun _ ↦ η) n ω -
        randomizedEulerGrid H b ξArr M mesh W η n ω) =
      fun ω ↦
        matrixEulerCont (driftOf μ H) b mesh n W (fun _ ↦ η) T ω -
          randomizedEulerCont H b ξArr M mesh n W η T ω := by
    funext ω
    rw [← hmesh_last, matrixEulerCont_mesh (driftOf μ H) b hmesh le_rfl W (fun _ ↦ η) ω,
      randomizedEulerCont_mesh H b ξArr M hmesh le_rfl W η ω]
  have hmom := integral_rpow_norm_euler_sub_randomizedEulerCont_le hW hW_cont hSetup hp hF hL
    hCb hb_growth hn hM η (le_refl T)
  set C := randomizedEulerErrorConst d m p (T : ℝ) K (LpNorm μ 1 L) (LpNorm μ p L) C_b ‖η‖
  have hC_nn : 0 ≤ C :=
    randomizedEulerErrorConst_nonneg d m (by linarith) T.coe_nonneg hK hCb (norm_nonneg η)
  change LpNorm P p (fun ω ↦
      matrixEulerGrid (driftOf μ H) b mesh W (fun _ ↦ η) n ω -
        randomizedEulerGrid H b ξArr M mesh W η n ω) ≤ _
  rw [hgrid_eq, LpNorm_def]
  calc (∫ ω, ‖matrixEulerCont (driftOf μ H) b mesh n W (fun _ ↦ η) T ω -
          randomizedEulerCont H b ξArr M mesh n W η T ω‖ ^ p ∂P) ^ (1 / p)
      ≤ (C ^ p * (M : ℝ) ^ (-(p / 2))) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hmom (by positivity)
    _ = C * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hC_nn p) (Real.rpow_nonneg (Nat.cast_nonneg M) _),
          one_div, Real.rpow_rpow_inv hC_nn hp0.ne', ← Real.rpow_mul (Nat.cast_nonneg M)]
        congr 2; field_simp [hp0.ne']

/-- Repaired Lemma 2 (`lemma_error`): uniform `L^p` discretization-vs-randomization comparison
bound `‖X_n^E(T) - X_{n,M}^{RE}(T)‖_p ≤ C * M ^ (-1 / 2)` over all `n, M ≥ 1` and all
`(H, b) ∈ InClassFBounded μ L K p` (incorporating `‖b 0‖ ≤ K`). -/
theorem lemma_error {L : α → ℝ} {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ),
        InClassFBounded μ L K p H b →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            matrixEulerGrid (driftOf μ H) b (multidimUniformMesh T n) W (fun _ ↦ η) n ω -
              randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨randomizedEulerErrorConst d m p (T : ℝ) K (LpNorm μ 1 L) (LpNorm μ p L) K ‖η‖,
    randomizedEulerErrorConst_nonneg d m (by linarith) T.coe_nonneg hK hK (norm_nonneg η), ?_⟩
  intro H b hFB n M hn hM
  rcases inLipBounded_iff.mp (inClassFBounded_iff.mp hFB).2 with ⟨hLip, hb0⟩
  have hb_growth : ∀ x, ‖b x‖ ≤ K * (1 + ‖x‖) := fun x ↦ by
    have h1 := fact_basic_properties_iv hLip x
    rwa [max_eq_right hb0] at h1
  exact LpNorm_euler_sub_randomizedEulerGrid_le hW hW_cont hSetup hp hFB.toInClassF hL
    hK hb_growth hn hM η

/-- Zero-diffusion specialization of Lemma 2 (`lemma_error`) on `InClassF0 μ L K p`. -/
theorem lemma_error_zero_diff {L : α → ℝ} {K p : ℝ}
    {ξArr : ℕ → ℕ → Ω → α} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    (hSetup : RandomizationSetup ℱ P μ ξArr)
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hL : MemLp L (ENNReal.ofReal p) μ)
    (T : ℝ≥0) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ),
        InClassF0 μ L K p H b →
        ∀ (n M : ℕ), 0 < n → 0 < M →
          LpNorm P p (fun ω ↦
            matrixEulerGrid (driftOf μ H) b (multidimUniformMesh T n) W (fun _ ↦ η) n ω -
              randomizedEulerGrid H b ξArr M (multidimUniformMesh T n) W η n ω) ≤
            C * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC_nn, hC⟩ := lemma_error hW hW_cont hSetup hp hK hL T η
  exact ⟨C, hC_nn, fun H b hF0 ↦ hC H b (InClassF0_imp_InClassFBounded hK hF0)⟩

end Lemma2

end Papers.arxiv_2405_20481

end
