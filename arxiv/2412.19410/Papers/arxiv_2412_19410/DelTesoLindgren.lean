module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, Julio D. Rossi, "Game
   theoretical asymptotic mean value properties for non-homogeneous p-Laplace problems",
   arXiv:2412.19410, https://arxiv.org/abs/2412.19410, DOI:
   https://doi.org/10.1007/s00526-025-03181-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import «Papers».arxiv_2412_19410.BaseExpansions
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.OddSymmetric
/-! # del Teso–Lindgren Expansion and Viscosity Characterization (`arXiv:2412.19410v1`)
Theorem 1.2 (`\label{thm:dTLi21}`, `main.tex` L326–336): $C^2$ asymptotic expansion of
$\mathcal{L}_r[\varphi](x)$ to $\Delta_p\varphi(x)$ with $o(1)$ remainder, viscosity equivalence
$\Delta_p u = f \iff \mathcal{L}_r[u] = f + o(1)$, and the explicit $d = 1, p = 4$ counterexample
refuting the printed $o(r^2)$ remainder in Theorem 1.2. -/
public section
noncomputable section
namespace Papers.arxiv_2412_19410
open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
  TauCeti.PDE Viscosity
open scoped ContDiff Gradient InnerProductSpace Pointwise Topology
local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "bvol(" x ", " r ")" => volume.restrict (ball x r)
/-- Normalization constant $\kappa_{d, p} = \frac{2(p + d)}{d\,\fint_{\partial B_1} |y_1|^p\,
\mathrm{d}\sigma(y)}$ (`\label{thm:dTLi21}`, `main.tex` L331). -/
def delTesoLindgrenConst (d : ℕ) (hd : 0 < d) (p : ℝ) : ℝ :=
  2 * (p + (d : ℝ)) / ((d : ℝ) *
    (⨍ y in sphere (0 : Euc d) 1, |y ⟨0, hd⟩| ^ p ∂(μHE[d - 1] : Measure (Euc d))))
/-- Integral operator $\mathcal{L}_r[\varphi](x)$ of del Teso–Lindgren (`\label{thm:dTLi21}`,
`main.tex` L329). -/
def delTesoLindgrenOp (d : ℕ) (hd : 0 < d) (p r : ℝ) (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  (delTesoLindgrenConst d hd p / r ^ p) *
    (⨍ y in ball (0 : Euc d) r, |φ (x + y) - φ x| ^ (p - 2) * (φ (x + y) - φ x))
theorem delTesoLindgrenConst_def (d : ℕ) (hd : 0 < d) (p : ℝ) :
    delTesoLindgrenConst d hd p = 2 * (p + (d : ℝ)) / ((d : ℝ) *
      (⨍ y in sphere (0 : Euc d) 1, |y ⟨0, hd⟩| ^ p ∂(μHE[d - 1] : Measure (Euc d)))) := by rfl
theorem delTesoLindgrenOp_def (d : ℕ) (hd : 0 < d) (p r : ℝ) (φ : Euc d → ℝ) (x : Euc d) :
    delTesoLindgrenOp d hd p r φ x = (delTesoLindgrenConst d hd p / r ^ p) *
      (⨍ y in ball (0 : Euc d) r, |φ (x + y) - φ x| ^ (p - 2) * (φ (x + y) - φ x)) := by rfl
private lemma ball_average_coord_rpow_pos {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 ≤ p) :
    0 < ⨍ y in ball (0 : Euc d) 1, |y ⟨0, hd⟩| ^ p := by
  set i₀ : Fin d := ⟨0, hd⟩; set g : Euc d → ℝ := fun y ↦ |y i₀| ^ p
  have hg : Continuous g :=
    (continuous_abs.comp (EuclideanSpace.proj i₀).continuous).rpow_const fun _ ↦ Or.inr hp
  set y₀ : Euc d := (1 / 2 : ℝ) • EuclideanSpace.single i₀ 1
  have hy₀_mem : y₀ ∈ ball (0 : Euc d) 1 := by
    rw [mem_ball_zero_iff, norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1,
      Real.norm_eq_abs]; norm_num
  have hgy₀ : 0 < g y₀ := by
    dsimp [g]; rw [show y₀ i₀ = 1 / 2 by simp [y₀], abs_of_pos (by norm_num)]
    exact Real.rpow_pos_of_pos (by norm_num) p
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball y₀ hy₀_mem
  obtain ⟨δ', hδ', hclose⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g y₀ / 2) (half_pos hgy₀)
  set η : ℝ := min δ δ'; have hη : 0 < η := lt_min hδ hδ'
  have hinc : ball y₀ η ⊆ ball (0 : Euc d) 1 := (ball_subset_ball (min_le_left _ _)).trans hsub
  have hint : IntegrableOn g (ball (0 : Euc d) 1) := integrableOn_ball_continuous hg
  have hlo : ∫ _y in ball y₀ η, (g y₀ / 2) ≤ ∫ y in ball (0 : Euc d) 1, g y := by
    refine (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hint.mono_set hinc)
      measurableSet_ball fun y hy ↦ ?_).trans (setIntegral_mono_set hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hinc.eventuallySubset)
    have hlt := hclose ((mem_ball.mp hy).trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
  rw [setIntegral_const, smul_eq_mul] at hlo; rw [setAverage_eq, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (ENNReal.toReal_pos (volume_ball_ne_zero (0 : Euc d) one_pos)
    measure_ball_lt_top.ne)) (lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos
      (volume_ball_ne_zero y₀ hη) measure_ball_lt_top.ne) (half_pos hgy₀)) hlo)
/-- Equivalence of the sphere-integral and ball-integral normalizations of $\kappa_{d, p}$:
$\kappa_{d, p} = 2 / \fint_{B_1(0)} |y_1|^p\,\mathrm{d}y$. -/
theorem delTesoLindgrenConst_eq_two_div_ball_average {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p) :
    delTesoLindgrenConst d hd p = 2 / (⨍ y in ball (0 : Euc d) 1, |y ⟨0, hd⟩| ^ p) := by
  have hp0 : 0 ≤ p := zero_le_two.trans hp; set i₀ : Fin d := ⟨0, hd⟩
  have hhom := setAverage_ball_zero_homogeneous hd hp0 one_pos (g := fun y : Euc d ↦ |y i₀| ^ p)
    ((continuous_abs.comp (EuclideanSpace.proj i₀).continuous).rpow_const fun _ ↦ Or.inr hp0)
    fun s hs u ↦ by simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs,
      Real.mul_rpow hs.le (abs_nonneg _)]
  rw [Real.one_rpow, mul_one] at hhom; have hb_pos := ball_average_coord_rpow_pos hd hp0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdp_pos : 0 < (d : ℝ) + p := by linarith
  set S := ⨍ y in sphere (0 : Euc d) 1, |y i₀| ^ p ∂(μHE[d - 1] : Measure (Euc d))
  have hS_ne : S ≠ 0 := fun h0 ↦ by rw [hhom, h0, mul_zero] at hb_pos; exact lt_irrefl 0 hb_pos
  rw [delTesoLindgrenConst_def, hhom]; change 2 * (p + (d : ℝ)) / ((d : ℝ) * S) = _
  field_simp; ring
theorem delTesoLindgrenConst_pos {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p) :
    0 < delTesoLindgrenConst d hd p := by
  rw [delTesoLindgrenConst_eq_two_div_ball_average hd hp]
  exact div_pos two_pos (ball_average_coord_rpow_pos hd (zero_le_two.trans hp))
private lemma hasDerivAt_abs_rpow_mul_self {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q * s) ((q + 1) * |t| ^ q) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht]
    refine (((hasDerivAt_neg t).rpow_const (p := q + 1) (Or.inl (by linarith))).neg.congr_deriv
      (by rw [add_sub_cancel_right]; ring)).congr_of_eventuallyEq (eventually_of_mem
        (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by
          simp only [Pi.neg_apply, abs_of_neg hs]; rw [Real.rpow_add_one (by linarith)]; ring)
  · rw [abs_zero, Real.zero_rpow hq.ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : ContinuousAt (fun s : ℝ ↦ |s| ^ q) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr hq.le)
    rw [ContinuousAt, abs_zero, Real.zero_rpow hq.ne'] at hc
    exact (hc.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      simp [slope_def_field, mul_div_cancel_right₀ _ hs])
  · rw [abs_of_pos ht]
    exact (((hasDerivAt_id' t).rpow_const (p := q + 1) (Or.inl ht.ne')).congr_deriv
      (by rw [add_sub_cancel_right]; ring)).congr_of_eventuallyEq (eventually_of_mem
        (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
          dsimp; rw [abs_of_pos hs, Real.rpow_add_one hs.ne'])
private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * (|t| ^ (p - 2) * t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (((hasDerivAt_neg t).rpow_const (p := p) (Or.inl (by linarith))).congr_deriv ?_)
      |>.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by simp [abs_of_neg hs])
    rw [abs_of_neg ht, show (-t) ^ (p - 1) = (-t) ^ (p - 2) * (-t) by
      rw [← Real.rpow_add_one (by linarith)]; congr 1; ring]; ring
  · rw [abs_zero, mul_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : ContinuousAt (fun s : ℝ ↦ |s| ^ (p - 2) * s) 0 :=
      (continuous_abs.continuousAt.rpow_const (Or.inr (by linarith))).mul continuousAt_id
    rw [ContinuousAt, mul_zero] at hc
    refine (hc.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hpow : |s| ^ p = |s| ^ (p - 2) * s ^ 2 := by
      rw [← sq_abs, ← Real.rpow_natCast |s| 2, ← Real.rpow_add (abs_pos.mpr hs)]; congr 1; ring
    simp only [slope_def_field, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, hpow]
    field_simp
  · refine (((hasDerivAt_id' t).rpow_const (p := p) (Or.inl ht.ne')).congr_deriv ?_)
      |>.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by simp [abs_of_pos hs])
    rw [abs_of_pos ht, show t ^ (p - 1) = t ^ (p - 2) * t by
      rw [← Real.rpow_add_one ht.ne']; congr 1; ring]; ring
private lemma symmSecondDiff_taylor_bound {g : ℝ → ℝ} {a x y : ℝ} {ε : ℝ}
    (h1 : |g x - taylorWithinEval g 2 univ a x| ≤ ε * (x - a) ^ 2)
    (h2 : |g y - taylorWithinEval g 2 univ a y| ≤ ε * (y - a) ^ 2) (hy : y - a = -(x - a)) :
    |g x + g y - 2 * g a - deriv (deriv g) a * (x - a) ^ 2| ≤ 2 * ε * (x - a) ^ 2 := by
  have ht : taylorWithinEval g 2 univ a x + taylorWithinEval g 2 univ a y - 2 * g a =
      deriv (deriv g) a * (x - a) ^ 2 := by
    rw [taylorWithinEval_univ_two, taylorWithinEval_univ_two, hy]; ring
  rw [← ht, show g x + g y - 2 * g a - (taylorWithinEval g 2 univ a x +
      taylorWithinEval g 2 univ a y - 2 * g a) = (g x - taylorWithinEval g 2 univ a x) +
      (g y - taylorWithinEval g 2 univ a y) by ring]
  exact (abs_add_le _ _).trans (by rw [hy, neg_sq] at h2; linarith)
private lemma tendsto_symmSecondDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Tendsto (fun θ : ℝ ↦ (g θ + g (-θ) - 2 * g 0) / θ ^ 2) (𝓝[>] 0) (𝓝 (deriv (deriv g) 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hT⟩ := exists_pos_forall_abs_sub_taylorWithinEval_two_le (f := g) (a := -1)
    (b := 1) (fun _ _ ↦ hg.contDiffAt) (by positivity : 0 < ε / 3)
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hδ)] with θ hθ
  have hθ1 : θ ≤ 1 := (hθ.2.trans_le (min_le_left _ _)).le
  have hθδ : θ < δ := hθ.2.trans_le (min_le_right _ _)
  have hbd := symmSecondDiff_taylor_bound
    (hT 0 ⟨by norm_num, by norm_num⟩ θ ⟨by linarith [hθ.1], hθ1⟩
      (by rwa [sub_zero, abs_of_pos hθ.1]))
    (hT 0 ⟨by norm_num, by norm_num⟩ (-θ) ⟨by linarith, by linarith [hθ.1]⟩
      (by rwa [sub_zero, abs_neg, abs_of_pos hθ.1])) (by ring)
  simp only [sub_zero] at hbd; have hθ0 : θ ≠ 0 := hθ.1.ne'
  rw [Real.dist_eq, show (g θ + g (-θ) - 2 * g 0) / θ ^ 2 - deriv (deriv g) 0 =
    (g θ + g (-θ) - 2 * g 0 - deriv (deriv g) 0 * θ ^ 2) / θ ^ 2 by field_simp,
    abs_div, abs_of_pos (sq_pos_of_pos hθ.1)]
  exact ((div_le_iff₀ (sq_pos_of_pos hθ.1)).mpr hbd).trans_lt (by linarith)
private lemma ball_average_abs_inner_rpow {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 < p) (ξ : Euc d) :
    ⨍ z in ball (0 : Euc d) 1, |⟪ξ, z⟫_ℝ| ^ p =
      (⨍ z in ball (0 : Euc d) 1, |z ⟨0, hd⟩| ^ p) * ‖ξ‖ ^ p := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [Real.zero_rpow hp.ne']
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set u : Euc d := ‖ξ‖⁻¹ • ξ; set e₀ : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : ‖u‖ = ‖e₀‖ := by
    simp [u, e₀, norm_smul, hn.ne', (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1]
  have hunit := setAverage_ball_zero_inner_eq_of_norm_eq hu 1 (fun t : ℝ ↦ |t| ^ p)
  simp_rw [show ∀ z : Euc d, ⟪e₀, z⟫_ℝ = z ⟨0, hd⟩ from fun z ↦ by
      simp [e₀, EuclideanSpace.inner_single_left],
    show ∀ z : Euc d, |⟪ξ, z⟫_ℝ| ^ p = ‖ξ‖ ^ p * |⟪u, z⟫_ℝ| ^ p from fun z ↦ by
      rw [show ⟪ξ, z⟫_ℝ = ‖ξ‖ * ⟪u, z⟫_ℝ by
          simp only [u, real_inner_smul_left]; field_simp [hn.ne'],
        abs_mul, abs_of_pos hn, Real.mul_rpow hn.le (abs_nonneg _)]] at hunit ⊢
  rw [average_const_mul, hunit, mul_comm]
private lemma ball_average_abs_inner_rpow_quad {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {e₁ : Euc d} (he₁ : ‖e₁‖ = 1) (v : Euc d) :
    (p - 1) * ⨍ z in ball (0 : Euc d) 1, |⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪v, z⟫_ℝ ^ 2 =
      (⨍ z in ball (0 : Euc d) 1, |z ⟨0, hd⟩| ^ p) * (‖v‖ ^ 2 + (p - 2) * ⟪e₁, v⟫_ℝ ^ 2) := by
  set Φ : ℝ → ℝ := fun t ↦ |t| ^ p
  have hΦ : ContDiff ℝ 2 Φ := by
    simpa [Φ, Real.norm_eq_abs] using
      contDiff_norm_rpow_of_lt (E := ℝ) (k := 2) (by exact_mod_cast hp)
  have hΦ'' : ∀ a : ℝ, deriv (deriv Φ) a = p * (p - 1) * |a| ^ (p - 2) := fun a ↦ by
    rw [show deriv Φ = fun t ↦ p * (|t| ^ (p - 2) * t) from
      funext fun t ↦ (hasDerivAt_abs_rpow hp t).deriv]
    exact (((hasDerivAt_abs_rpow_mul_self (by linarith) a).const_mul p).deriv).trans (by ring)
  set c := ⨍ z in ball (0 : Euc d) 1, |z ⟨0, hd⟩| ^ p
  set I := ⨍ z in ball (0 : Euc d) 1, |⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪v, z⟫_ℝ ^ 2
  set g : ℝ → ℝ := fun θ ↦ ⨍ z in ball (0 : Euc d) 1, Φ ⟪e₁ + θ • v, z⟫_ℝ
  have hlim1 : Tendsto (fun θ : ℝ ↦ (g θ + g (-θ) - 2 * g 0) / θ ^ 2) (𝓝[>] 0)
      (𝓝 (p * (p - 1) * I)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    set ε' : ℝ := ε / (3 * (‖v‖ ^ 2 + 1)); have hε' : 0 < ε' := by positivity
    obtain ⟨δ, hδ, hT⟩ := exists_pos_forall_abs_sub_taylorWithinEval_two_le (f := Φ)
      (a := -(1 + ‖v‖)) (b := 1 + ‖v‖) (fun _ _ ↦ hΦ.contDiffAt) hε'
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos hδ (by positivity : 0 < ‖v‖ + 1)))]
      with θ hθ
    have hθ1 : θ ≤ 1 := (hθ.2.trans_le (min_le_left _ _)).le
    have hθδ : θ * (‖v‖ + 1) < δ :=
      (lt_div_iff₀ (by positivity)).mp (hθ.2.trans_le (min_le_right _ _))
    set err : Euc d → ℝ := fun z ↦
      (Φ ⟪e₁ + θ • v, z⟫_ℝ + Φ ⟪e₁ + (-θ) • v, z⟫_ℝ - 2 * Φ ⟪e₁, z⟫_ℝ) / θ ^ 2 -
        p * (p - 1) * (|⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪v, z⟫_ℝ ^ 2)
    have havg_eq : (g θ + g (-θ) - 2 * g 0) / θ ^ 2 - p * (p - 1) * I =
        ⨍ z in ball (0 : Euc d) 1, err z := by
      have hi (w : Euc d) : IntegrableOn (fun z : Euc d ↦ Φ ⟪w, z⟫_ℝ) (ball 0 1) :=
        integrableOn_ball_continuous (hΦ.continuous.comp (innerSL ℝ w).continuous)
      have hiI : IntegrableOn (fun z : Euc d ↦ |⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪v, z⟫_ℝ ^ 2)
          (ball 0 1) := integrableOn_ball_continuous
        (((continuous_abs.comp (innerSL ℝ e₁).continuous).rpow_const
          fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2)).mul ((innerSL ℝ v).continuous.pow 2))
      have hi12 : IntegrableOn (fun z : Euc d ↦ Φ ⟪e₁ + θ • v, z⟫_ℝ + Φ ⟪e₁ + (-θ) • v, z⟫_ℝ)
          (ball 0 1) := (hi _).add (hi _)
      have hi12' : IntegrableOn
          (fun z : Euc d ↦ Φ ⟪e₁ + θ • v, z⟫_ℝ + Φ ⟪e₁ + (-θ) • v, z⟫_ℝ - 2 * Φ ⟪e₁, z⟫_ℝ)
          (ball 0 1) := hi12.sub ((hi _).const_mul 2)
      dsimp [g, I, err]; simp only [zero_smul, add_zero]
      rw [setAverage_fun_sub (hi12'.div_const (θ ^ 2)) (hiI.const_mul (p * (p - 1))),
        average_const_mul (μ := bvol((0 : Euc d), 1))]
      simp_rw [div_eq_inv_mul _ (θ ^ 2), average_const_mul (μ := bvol((0 : Euc d), 1)),
        ← div_eq_inv_mul]
      rw [setAverage_fun_sub hi12 ((hi _).const_mul 2), setAverage_fun_add (hi _) (hi _),
        average_const_mul (μ := bvol((0 : Euc d), 1)) 2 (fun z ↦ Φ ⟪e₁, z⟫_ℝ)]
    have hpt : ∀ z ∈ ball (0 : Euc d) 1, |err z| ≤ 2 * ε' * ‖v‖ ^ 2 := fun z hz ↦ by
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
      set a : ℝ := ⟪e₁, z⟫_ℝ; set b : ℝ := ⟪v, z⟫_ℝ
      have ha1 : |a| ≤ 1 := (abs_real_inner_le_norm e₁ z).trans (by rw [he₁, one_mul]; exact hz1)
      have hb1 : |b| ≤ ‖v‖ :=
        (abs_real_inner_le_norm v z).trans (mul_le_of_le_one_right (norm_nonneg v) hz1)
      have hθb_δ : |θ * b| < δ := by rw [abs_mul, abs_of_pos hθ.1]; nlinarith [hθ.1]
      have hθb_v : |θ * b| ≤ ‖v‖ := by
        rw [abs_mul, abs_of_pos hθ.1]; exact (mul_le_of_le_one_left (abs_nonneg b) hθ1).trans hb1
      have ha_mem : a ∈ Icc (-(1 + ‖v‖)) (1 + ‖v‖) :=
        ⟨by linarith [(abs_le.mp ha1).1, norm_nonneg v],
         by linarith [(abs_le.mp ha1).2, norm_nonneg v]⟩
      have hnum := symmSecondDiff_taylor_bound
        (hT a ha_mem (a + θ * b) ⟨by linarith [(abs_le.mp ha1).1, (abs_le.mp hθb_v).1],
          by linarith [(abs_le.mp ha1).2, (abs_le.mp hθb_v).2]⟩ (by simpa using hθb_δ))
        (hT a ha_mem (a - θ * b) ⟨by linarith [(abs_le.mp ha1).1, (abs_le.mp hθb_v).2],
          by linarith [(abs_le.mp ha1).2, (abs_le.mp hθb_v).1]⟩ (by simpa [abs_neg] using hθb_δ))
        (by ring)
      rw [add_sub_cancel_left, hΦ'' a] at hnum
      have hb_sq : (θ * b) ^ 2 ≤ ‖v‖ ^ 2 * θ ^ 2 := by
        rw [mul_pow, mul_comm (θ ^ 2)]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_norm])) (sq_nonneg θ)
      dsimp [err]
      rw [show ⟪e₁ + θ • v, z⟫_ℝ = a + θ * b by rw [inner_add_left, real_inner_smul_left],
        show ⟪e₁ + (-θ) • v, z⟫_ℝ = a - θ * b by rw [inner_add_left, real_inner_smul_left]; ring,
        show (Φ (a + θ * b) + Φ (a - θ * b) - 2 * Φ a) / θ ^ 2 -
            p * (p - 1) * (|a| ^ (p - 2) * b ^ 2) = (Φ (a + θ * b) + Φ (a - θ * b) - 2 * Φ a -
              p * (p - 1) * |a| ^ (p - 2) * (θ * b) ^ 2) / θ ^ 2 by field_simp [hθ.1.ne'],
        abs_div, abs_of_pos (sq_pos_of_pos hθ.1), div_le_iff₀ (sq_pos_of_pos hθ.1)]
      exact hnum.trans (by linarith [mul_le_mul_of_nonneg_left hb_sq hε'.le])
    rw [Real.dist_eq, havg_eq]; refine (abs_setAverage_ball_le one_pos hpt).trans_lt ?_
    rw [show 2 * ε' * ‖v‖ ^ 2 = (2 * ‖v‖ ^ 2 / (3 * (‖v‖ ^ 2 + 1))) * ε by dsimp [ε']; ring]
    exact (mul_lt_mul_of_pos_right
      ((div_lt_one (by positivity)).mpr (by nlinarith [sq_nonneg ‖v‖])) hε).trans_eq (one_mul ε)
  set F : Euc d → ℝ := fun y ↦ ‖y‖ ^ p
  have hF : ContDiff ℝ 2 F := contDiff_norm_rpow_of_lt (k := 2) (by exact_mod_cast hp)
  have hlim2 : Tendsto (fun θ : ℝ ↦ (g θ + g (-θ) - 2 * g 0) / θ ^ 2) (𝓝[>] 0)
      (𝓝 (c * (p * (‖v‖ ^ 2 + (p - 2) * ⟪e₁, v⟫_ℝ ^ 2)))) := by
    have h1 := ContDiffAt.deriv_deriv_comp_add_smul (𝕜 := ℝ) (f := F) (x := e₁) (y := v) (t := 0)
      (by simpa using hF.contDiffAt)
    have h2' : ((fderiv ℝ (fderiv ℝ F) e₁) v) v =
        p * (p - 2) * ‖e₁‖ ^ (p - 4) * ⟪e₁, v⟫_ℝ * ⟪e₁, v⟫_ℝ + p * ‖e₁‖ ^ (p - 2) * ⟪v, v⟫_ℝ := by
      simpa [F, iteratedFDeriv_two_apply] using TauCeti.iteratedFDeriv_two_norm_rpow_apply p
        (fun h0 ↦ by rw [h0, norm_zero] at he₁; norm_num at he₁) v v
    rw [zero_smul, add_zero] at h1
    have hd2 : deriv (deriv fun θ : ℝ ↦ F (e₁ + θ • v)) 0 =
        p * (‖v‖ ^ 2 + (p - 2) * ⟪e₁, v⟫_ℝ ^ 2) := by
      rw [h1, h2', he₁, real_inner_self_eq_norm_sq, Real.one_rpow, Real.one_rpow]; ring
    have hp0 : 0 < p := by linarith
    have hFcomp : ContDiff ℝ 2 fun θ : ℝ ↦ F (e₁ + θ • v) :=
      hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact (((tendsto_symmSecondDiff hFcomp).const_mul c).congr fun θ ↦ by
      simp only [g, Φ, ball_average_abs_inner_rpow hd hp0, F]; ring).trans_eq (by rw [hd2])
  exact mul_left_cancel₀ (by linarith : p ≠ 0)
    (by have heq := tendsto_nhds_unique hlim1 hlim2; dsimp [c, I] at heq; linarith)
private lemma classicalPLaplacian_eq_delTesoLindgren_integral {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {g : Euc d} (hg : g ≠ 0) (H : Euc d →L[ℝ] Euc d) :
    delTesoLindgrenConst d hd p * ⨍ z in ball (0 : Euc d) 1,
      (p - 1) * |⟪g, z⟫_ℝ| ^ (p - 2) * ((1 / 2 : ℝ) * ⟪H z, z⟫_ℝ) = pLaplaceJetEval p g H := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg; set e₁ : Euc d := ‖g‖⁻¹ • g
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, norm_smul, hgn.ne']
  set c := ⨍ z in ball (0 : Euc d) 1, |z ⟨0, hd⟩| ^ p
  have hc_pos : 0 < c := ball_average_coord_rpow_pos hd (by linarith)
  have hw : Continuous (fun z : Euc d ↦ |⟪e₁, z⟫_ℝ| ^ (p - 2)) :=
    (continuous_abs.comp (innerSL ℝ e₁).continuous).rpow_const fun _ ↦ Or.inr (by linarith)
  have hpol : ∀ u v : Euc d, (p - 1) * ⨍ z in ball (0 : Euc d) 1,
      |⟪e₁, z⟫_ℝ| ^ (p - 2) * (⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ) =
      c * (⟪u, v⟫_ℝ + (p - 2) * (⟪e₁, u⟫_ℝ * ⟪e₁, v⟫_ℝ)) := fun u v ↦ by
    have hi (w : Euc d) : IntegrableOn (fun z : Euc d ↦ |⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪w, z⟫_ℝ ^ 2)
        (ball 0 1) := integrableOn_ball_continuous (hw.mul ((innerSL ℝ w).continuous.pow 2))
    simp_rw [show ∀ z : Euc d, |⟪e₁, z⟫_ℝ| ^ (p - 2) * (⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ) = (1 / 4 : ℝ) *
      (|⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪u + v, z⟫_ℝ ^ 2 - |⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪u - v, z⟫_ℝ ^ 2) from
      fun z ↦ by rw [inner_add_left, inner_sub_left]; ring]
    rw [average_const_mul, setAverage_fun_sub (hi _) (hi _)]
    have hq1 := ball_average_abs_inner_rpow_quad hd hp he₁ (u + v)
    have hq2 := ball_average_abs_inner_rpow_quad hd hp he₁ (u - v)
    rw [norm_add_sq_real, inner_add_right] at hq1; rw [norm_sub_sq_real, inner_sub_right] at hq2
    linarith
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hquad : (p - 1) * ⨍ z in ball (0 : Euc d) 1, |⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪H z, z⟫_ℝ =
      c * (LinearMap.trace ℝ (Euc d) (H : Euc d →ₗ[ℝ] Euc d) + (p - 2) * ⟪H e₁, e₁⟫_ℝ) := by
    rw [show ⨍ z in ball (0 : Euc d) 1, |⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪H z, z⟫_ℝ = ∑ i : Fin d,
        ⨍ z in ball (0 : Euc d) 1, |⟪e₁, z⟫_ℝ| ^ (p - 2) * (⟪b i, z⟫_ℝ * ⟪H (b i), z⟫_ℝ) by
        simp_rw [inner_apply_eq_sum_basis H, Finset.mul_sum]
        exact setAverage_fun_finsetSum fun i _ ↦ integrableOn_ball_continuous
          (hw.mul (((innerSL ℝ (b i)).continuous).mul ((innerSL ℝ (H (b i))).continuous))),
      Finset.mul_sum]
    simp_rw [hpol, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe]; congr 3
    calc ∑ i : Fin d, ⟪e₁, b i⟫_ℝ * ⟪e₁, H (b i)⟫_ℝ
        = ⟪e₁, H (∑ i : Fin d, b.repr e₁ i • b i)⟫_ℝ := by
          rw [map_sum, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [b.repr_apply_apply, map_smul, real_inner_smul_right, real_inner_comm]
      _ = ⟪H e₁, e₁⟫_ℝ := by rw [b.sum_repr, real_inner_comm]
  have hscale : ⨍ z in ball (0 : Euc d) 1,
      (p - 1) * |⟪g, z⟫_ℝ| ^ (p - 2) * ((1 / 2 : ℝ) * ⟪H z, z⟫_ℝ) = (1 / 2 : ℝ) * ‖g‖ ^ (p - 2) *
        ((p - 1) * ⨍ z in ball (0 : Euc d) 1, |⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪H z, z⟫_ℝ) := by
    simp_rw [show ∀ z : Euc d, (p - 1) * |⟪g, z⟫_ℝ| ^ (p - 2) * ((1 / 2 : ℝ) * ⟪H z, z⟫_ℝ) =
      ((1 / 2 : ℝ) * ‖g‖ ^ (p - 2) * (p - 1)) * (|⟪e₁, z⟫_ℝ| ^ (p - 2) * ⟪H z, z⟫_ℝ) from
      fun z ↦ by rw [show ⟪g, z⟫_ℝ = ‖g‖ * ⟪e₁, z⟫_ℝ by
        simp only [e₁, real_inner_smul_left]; field_simp [hgn.ne'],
        abs_mul, abs_of_pos hgn, Real.mul_rpow hgn.le (abs_nonneg _)]; ring]
    rw [average_const_mul]; ring
  have h2 : ‖g‖ ^ (p - 4) = ‖g‖ ^ (p - 2) * (‖g‖⁻¹ * ‖g‖⁻¹) := by
    have h0 : ‖g‖ ^ (p - 4) * ‖g‖ ^ (2 : ℕ) = ‖g‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_add hgn]; congr 1; push_cast; ring
    field_simp [hgn.ne'] at h0 ⊢; linarith
  rw [hscale, hquad, delTesoLindgrenConst_eq_two_div_ball_average hd hp.le, pLaplaceJetEval_def,
    show ⟪H e₁, e₁⟫_ℝ = (‖g‖⁻¹ * ‖g‖⁻¹) * ⟪H g, g⟫_ℝ by
      dsimp [e₁]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring, h2]
  change (2 / c) * ((1 / 2 : ℝ) * ‖g‖ ^ (p - 2) * (c * (LinearMap.trace ℝ (Euc d)
    (H : Euc d →ₗ[ℝ] Euc d) + (p - 2) * ((‖g‖⁻¹ * ‖g‖⁻¹) * ⟪H g, g⟫_ℝ)))) = _
  field_simp [hc_pos.ne']
private lemma delTesoLindgrenOp_sub_isLittleO_two {d : ℕ} (hd : 0 < d) {x : Euc d}
    {φ : Euc d → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    (fun r : ℝ ↦ delTesoLindgrenOp d hd 2 r φ x - classicalPLaplacian 2 φ x)
      =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  have hκ : delTesoLindgrenConst d hd 2 = 2 * ((d : ℝ) + 2) := by
    have h := setAverage_ball_zero_inner_sq hd one_pos (EuclideanSpace.single ⟨0, hd⟩ 1)
    rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 _, one_pow, mul_one] at h
    rw [delTesoLindgrenConst_eq_two_div_ball_average hd le_rfl]; simp_rw [Real.rpow_two, sq_abs]
    rw [show (⨍ y in ball (0 : Euc d) 1, y ⟨0, hd⟩ ^ 2) = 1 / ((d : ℝ) + 2) by
      simpa [EuclideanSpace.inner_single_left] using h]; field_simp
  rw [isLittleO_iff]; intro ε hε
  set η : ℝ := ε / (2 * ((d : ℝ) + 2)); have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hφ.eventually (by simp)).and (contDiffAt_two_taylor_littleO hφ hη))
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with r hr
  have hrδ : r < δ₀ := hr.2.trans (half_lt_self hδ₀)
  have hcont_cl : ContinuousOn φ (closedBall x r) := fun y hy ↦
    (hball (mem_ball.mp (closedBall_subset_ball hrδ hy))).1.continuousAt.continuousWithinAt
  have havg_le := abs_ball_average_sub_laplacian_le hd hr.1
    ((hcont_cl.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) fun y hy ↦
      (hball ((mem_ball.mp hy).trans hrδ)).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.mp hy).le 2) hη.le)
  have hφ0_int : IntegrableOn (fun y : Euc d ↦ φ (x + y)) (ball (0 : Euc d) r) :=
    ((hcont_cl.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.mp hy)
      |>.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have htop : (volume : Measure (Euc d)) (ball (0 : Euc d) r) ≠ ⊤ := measure_ball_lt_top.ne
  have hop : delTesoLindgrenOp d hd 2 r φ x =
      (2 * ((d : ℝ) + 2) / r ^ 2) * ((⨍ y in ball x r, φ y) - φ x) := by
    rw [delTesoLindgrenOp_def, hκ, Real.rpow_two]; congr 1
    simp_rw [sub_self, Real.rpow_zero, one_mul]
    rw [setAverage_fun_sub hφ0_int (integrableOn_const (μ := volume) htop),
      setAverage_ball_add_left, setAverage_const (volume_ball_ne_zero 0 hr.1) htop]
  rw [Real.norm_eq_abs, norm_one, mul_one,
    show delTesoLindgrenOp d hd 2 r φ x - classicalPLaplacian 2 φ x =
      (2 * ((d : ℝ) + 2) / r ^ 2) * ((⨍ y in ball x r, φ y) - φ x - (r ^ 2 / (2 * ((d : ℝ) + 2))) *
        LinearMap.trace ℝ (Euc d) (hessianOperator φ x : Euc d →ₗ[ℝ] Euc d)) by
      rw [hop]; simp [classicalPLaplacian_eq_pLaplaceJetEval, pLaplaceJetEval_def]
      field_simp [hr.1.ne'],
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((d : ℝ) + 2) / r ^ 2)]
  exact (mul_le_mul_of_nonneg_left havg_le (by positivity)).trans_eq
    (by dsimp [η]; field_simp [hr.1.ne'])
private lemma delTesoLindgrenOp_sub_isLittleO_zero_grad {d : ℕ} (hd : 0 < d) {p : ℝ} (hp2 : 2 < p)
    {x : Euc d} {φ : Euc d → ℝ} (hφ : ContDiffAt ℝ 2 φ x) (hg0 : ∇ φ x = 0) :
    (fun r : ℝ ↦ delTesoLindgrenOp d hd p r φ x - classicalPLaplacian p φ x)
      =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  rw [isLittleO_iff]; intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ :=
    Metric.eventually_nhds_iff.mp (contDiffAt_two_taylor_littleO hφ one_pos)
  set C : ℝ := (1 / 2 : ℝ) * ‖hessianOperator φ x‖ + 1; have hC : 0 < C := by positivity
  set κ := delTesoLindgrenConst d hd p; have hκ := delTesoLindgrenConst_pos hd hp2.le
  have htend : Tendsto (fun r : ℝ ↦ κ * C ^ (p - 1) * r ^ (p - 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ r ^ (p - 2)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by linarith : 0 ≤ p - 2))
    rw [ContinuousAt, Real.zero_rpow (by linarith)] at hc
    simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul (κ * C ^ (p - 1))
  filter_upwards [Ioo_mem_nhdsGT hδ₀, htend.eventually (Iic_mem_nhds hε)] with r hr hr_le
  have hpt : ∀ y ∈ ball (0 : Euc d) r,
      |(|φ (x + y) - φ x| ^ (p - 2) * (φ (x + y) - φ x))| ≤ (C * r ^ 2) ^ (p - 1) := fun y hy ↦ by
    have ht := hball (by
      rw [dist_eq_norm, add_sub_cancel_left]; exact (mem_ball_zero_iff.mp hy).trans hr.2)
    rw [hg0, inner_zero_left, add_sub_cancel_left, add_zero, one_mul] at ht
    have hHy : |⟪hessianOperator φ x y, y⟫_ℝ| ≤ ‖hessianOperator φ x‖ * ‖y‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        ((hessianOperator φ x).le_opNorm y) (norm_nonneg y)).trans_eq (by ring))
    have h1 := (abs_add_le (φ (x + y) - (φ x + (1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ))
      ((1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ)).trans (add_le_add ht le_rfl)
    rw [show φ (x + y) - (φ x + (1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ) +
      (1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ = φ (x + y) - φ x by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    have hd_le : |φ (x + y) - φ x| ≤ C * r ^ 2 :=
      (show |φ (x + y) - φ x| ≤ C * ‖y‖ ^ 2 by dsimp [C]; linarith).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le 2) hC.le)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      show |φ (x + y) - φ x| ^ (p - 2) * |φ (x + y) - φ x| = |φ (x + y) - φ x| ^ (p - 1) by
        rcases eq_or_ne (φ (x + y) - φ x) 0 with h0 | h0
        · simp [h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · rw [← Real.rpow_add_one (abs_pos.mpr h0).ne']; congr 1; ring]
    exact Real.rpow_le_rpow (abs_nonneg _) hd_le (by linarith)
  rw [Real.norm_eq_abs, norm_one, mul_one, classicalPLaplacian_eq_pLaplaceJetEval, hg0,
    pLaplaceJetEval_zero_left hp2.ne', sub_zero, delTesoLindgrenOp_def,
    abs_mul, abs_div, abs_of_pos hκ, abs_of_pos (Real.rpow_pos_of_pos hr.1 p)]
  refine ((mul_le_mul_of_nonneg_left (abs_setAverage_ball_le hr.1 hpt)
    (div_nonneg hκ.le (Real.rpow_nonneg hr.1.le p))).trans_eq ?_).trans hr_le
  rw [Real.mul_rpow hC.le (sq_nonneg r), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le]
  have hrp : r ^ ((2 : ℕ) * (p - 1)) / r ^ p = r ^ (p - 2) := by
    rw [← Real.rpow_sub hr.1]; congr 1; push_cast; ring
  dsimp [κ]; linear_combination (delTesoLindgrenConst d hd p * C ^ (p - 1)) * hrp
private lemma delTesoLindgrenOp_pt_err {d : ℕ} {p κ M η₁ ε ε₁ ε₂ r : ℝ} (hp2 : 2 < p)
    (hκ : 0 < κ) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hr : 0 < r) {g : Euc d}
    {H : Euc d →L[ℝ] Euc d} (hM : M = ‖g‖ + 1) (hε₁_def : ε₁ = ε / (2 * κ * (‖H‖ + 2)))
    (hε₂_def : ε₂ = ε / (2 * κ * ((p - 1) * ‖g‖ ^ (p - 2) + 1))) (hr_H1 : r * (‖H‖ + 2) < 1)
    (hr_Hη : r * (‖H‖ + 2) < η₁) (huc : ∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M, |x - y| < η₁ →
      |(p - 1) * |x| ^ (p - 2) - (p - 1) * |y| ^ (p - 2)| < ε₁) {φ : Euc d → ℝ} {x z : Euc d}
    (hz1 : ‖z‖ ≤ 1) (ht : |φ (x + r • z) - (φ x + r * ⟪g, z⟫_ℝ +
      (1 / 2 : ℝ) * (r * (r * ⟪H z, z⟫_ℝ)))| ≤ min 1 ε₂ * (r * ‖z‖) ^ 2) :
    let ψ : ℝ → ℝ := fun t ↦ |t| ^ (p - 2) * t
    let ψ' : ℝ → ℝ := fun t ↦ (p - 1) * |t| ^ (p - 2)
    |(ψ ((φ (x + r • z) - φ x) / r) - ψ ⟪g, z⟫_ℝ) / r -
      ψ' ⟪g, z⟫_ℝ * ((1 / 2 : ℝ) * ⟪H z, z⟫_ℝ)| ≤ ε / κ := by
  intro ψ ψ'; set a : ℝ := ⟪g, z⟫_ℝ; set b : ℝ := (φ (x + r • z) - φ x) / r
  have ha_le : |a| ≤ ‖g‖ :=
    (abs_real_inner_le_norm g z).trans (mul_le_of_le_one_right (norm_nonneg g) hz1)
  have hrem' : |(b - a) / r - (1 / 2 : ℝ) * ⟪H z, z⟫_ℝ| ≤ min 1 ε₂ := by
    have ht' : |φ (x + r • z) - (φ x + r * a + 1 / 2 * (r * (r * ⟪H z, z⟫_ℝ)))| ≤
        min 1 ε₂ * r ^ 2 := ht.trans (by
      rw [mul_pow, ← mul_assoc]; exact mul_le_of_le_one_right
        (mul_nonneg (le_min zero_le_one hε₂.le) (sq_nonneg r)) (pow_le_one₀ (norm_nonneg z) hz1))
    have hdiv := (div_le_div_iff_of_pos_right (sq_pos_of_pos hr)).mpr ht'
    rwa [mul_div_cancel_right₀ _ (sq_pos_of_pos hr).ne', ← abs_of_pos (sq_pos_of_pos hr),
      ← abs_div, show (φ (x + r • z) - (φ x + r * a + 1 / 2 * (r * (r * ⟪H z, z⟫_ℝ)))) / r ^ 2 =
        (b - a) / r - 1 / 2 * ⟪H z, z⟫_ℝ by dsimp [b, a]; field_simp [hr.ne']; ring] at hdiv
  have hba_le : |b - a| ≤ r * (‖H‖ + 2) := by
    have hHz : |⟪H z, z⟫_ℝ| ≤ ‖H‖ := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ((H.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg H) hz1))
        hz1 (norm_nonneg z) (norm_nonneg H)).trans_eq (mul_one ‖H‖))
    have h1 : |(b - a) / r| ≤ 1 + (1 / 2 : ℝ) * ‖H‖ :=
      (sub_add_cancel ((b - a) / r) ((1 / 2 : ℝ) * ⟪H z, z⟫_ℝ)) ▸ (abs_add_le _ _).trans
        (add_le_add (hrem'.trans (min_le_left 1 ε₂))
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              exact mul_le_mul_of_nonneg_left hHz (by norm_num)))
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr] at h1; nlinarith [norm_nonneg H, hr.le]
  have ha_M : a ∈ Icc (-M) M :=
    ⟨by linarith [(abs_le.mp ha_le).1], by linarith [(abs_le.mp ha_le).2]⟩
  have hb_M : b ∈ Icc (-M) M :=
    ⟨by linarith [(abs_le.mp ha_le).1, (abs_le.mp (hba_le.trans hr_H1.le)).1],
     by linarith [(abs_le.mp ha_le).2, (abs_le.mp (hba_le.trans hr_H1.le)).2]⟩
  have hmvt : |ψ b - ψ a - ψ' a * (b - a)| ≤ ε₁ * |b - a| := by
    simpa only [Real.norm_eq_abs, show ψ b - ψ' a * b - (ψ a - ψ' a * a) =
        ψ b - ψ a - ψ' a * (b - a) by ring] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t ↦ ψ t - ψ' a * t)
        (f' := fun t ↦ ψ' t - ψ' a) (s := uIcc a b)
        (fun t _ ↦ (((hasDerivAt_abs_rpow_mul_self (by linarith) t).sub
          ((hasDerivAt_id' t).const_mul (ψ' a))).congr_deriv
          (by dsimp [ψ']; ring)).hasDerivWithinAt)
        (fun t ht ↦ (huc t (uIcc_subset_Icc ha_M hb_M ht) a ha_M
          ((by rw [mem_uIcc] at ht; rcases ht with h | h <;> rw [abs_le] <;>
            constructor <;> linarith [le_abs_self (b - a), neg_le_abs (b - a)] :
            |t - a| ≤ |b - a|).trans_lt (hba_le.trans_lt hr_Hη))).le)
        (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  have h1 : |(ψ b - ψ a - ψ' a * (b - a)) / r| ≤ ε / (2 * κ) := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hba_le hε₁.le).trans_eq
      (by rw [hε₁_def]; field_simp [hκ.ne', show (‖H‖ + 2 : ℝ) ≠ 0 by positivity]))
  have h2 : |ψ' a * ((b - a) / r - (1 / 2 : ℝ) * ⟪H z, z⟫_ℝ)| ≤ ε / (2 * κ) := by
    have hψ'a : |ψ' a| ≤ (p - 1) * ‖g‖ ^ (p - 2) := by
      dsimp [ψ']
      rw [abs_mul, abs_of_pos (by linarith), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg a) ha_le (by linarith)) (by linarith)
    have hgp : 0 ≤ (p - 1) * ‖g‖ ^ (p - 2) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg g) _)
    rw [abs_mul]
    refine (mul_le_mul hψ'a (hrem'.trans (min_le_right 1 ε₂)) (abs_nonneg _) hgp).trans ?_
    rw [show (p - 1) * ‖g‖ ^ (p - 2) * ε₂ = ((p - 1) * ‖g‖ ^ (p - 2) /
        ((p - 1) * ‖g‖ ^ (p - 2) + 1)) * (ε / (2 * κ)) by rw [hε₂_def]; field_simp [hκ.ne']]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
      (by positivity)).trans_eq (one_mul _)
  rw [show (ψ b - ψ a) / r - ψ' a * ((1 / 2 : ℝ) * ⟪H z, z⟫_ℝ) =
      (ψ b - ψ a - ψ' a * (b - a)) / r + ψ' a * ((b - a) / r - (1 / 2 : ℝ) * ⟪H z, z⟫_ℝ) by
    field_simp [hr.ne']; ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq
    (by rw [← add_div, ← two_mul, mul_div_mul_left _ _ two_ne_zero]))
/-- Pointwise $C^2$ del Teso–Lindgren expansion under `ContDiffAt ℝ 2 φ x`. -/
theorem delTesoLindgrenOp_sub_isLittleO_of_contDiffAt {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p)
    {x : Euc d} {φ : Euc d → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    (fun r : ℝ ↦ delTesoLindgrenOp d hd p r φ x - classicalPLaplacian p φ x)
      =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  rcases hp.eq_or_lt with rfl | hp2; · exact delTesoLindgrenOp_sub_isLittleO_two hd hφ
  rcases eq_or_ne (∇ φ x) 0 with hg0 | hg
  · exact delTesoLindgrenOp_sub_isLittleO_zero_grad hd hp2 hφ hg0
  rw [isLittleO_iff]; intro ε hε; set g := ∇ φ x; set H := hessianOperator φ x
  set κ := delTesoLindgrenConst d hd p; have hκ := delTesoLindgrenConst_pos hd hp2.le
  set ψ : ℝ → ℝ := fun t ↦ |t| ^ (p - 2) * t; set ψ' : ℝ → ℝ := fun t ↦ (p - 1) * |t| ^ (p - 2)
  have hψ' : Continuous ψ' :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
  set ε₁ : ℝ := ε / (2 * κ * (‖H‖ + 2)); have hε₁ : 0 < ε₁ := by positivity
  have hnn : 0 < (p - 1) * ‖g‖ ^ (p - 2) + 1 := by
    have := Real.rpow_nonneg (norm_nonneg g) (p - 2); nlinarith
  set ε₂ : ℝ := ε / (2 * κ * ((p - 1) * ‖g‖ ^ (p - 2) + 1)); have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨η₁, hη₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a := -(‖g‖ + 1)) (b := ‖g‖ + 1) |>.uniformContinuousOn_of_continuous
      hψ'.continuousOn) ε₁ hε₁
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hφ.eventually (by simp)).and (contDiffAt_two_taylor_littleO hφ (lt_min one_pos hε₂)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hδ₀)
    (lt_min (by positivity : 0 < 1 / (‖H‖ + 2)) (by positivity : 0 < η₁ / (‖H‖ + 2))))] with r hr
  have hrδ : r < δ₀ := (hr.2.trans_le (min_le_left _ _)).trans (half_lt_self hδ₀)
  set Δf : Euc d → ℝ := fun z ↦ (φ (x + r • z) - φ x) / r
  have hφ_cl : ContinuousOn φ (closedBall x r) := fun y hy ↦
    (hball (mem_ball.mp (closedBall_subset_ball hrδ hy))).1.continuousAt.continuousWithinAt
  have hΔ_cl : ContinuousOn Δf (closedBall (0 : Euc d) 1) :=
    ((hφ_cl.comp (continuousOn_const.add (continuousOn_id.const_smul r)) fun z hz ↦ by
      simpa [mem_closedBall, dist_eq_norm, norm_smul, Real.norm_of_nonneg hr.1.le] using
        mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp hz)).sub
      continuousOn_const).div_const r
  have hψ_cont : Continuous ψ :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id
  have hi1 : IntegrableOn (fun z : Euc d ↦ ψ (Δf z)) (ball (0 : Euc d) 1) :=
    ((hψ_cont.comp_continuousOn hΔ_cl).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hi2 : IntegrableOn (fun z : Euc d ↦ ψ ⟪g, z⟫_ℝ) (ball (0 : Euc d) 1) :=
    integrableOn_ball_continuous (hψ_cont.comp (innerSL ℝ g).continuous)
  have hsc : ∀ z : Euc d, |φ (x + r • z) - φ x| ^ (p - 2) * (φ (x + r • z) - φ x) =
      r ^ (p - 1) * ψ (Δf z) := fun z ↦ by
    rw [show φ (x + r • z) - φ x = r * Δf z by dsimp [Δf]; field_simp [hr.1.ne'],
      abs_mul, abs_of_pos hr.1, Real.mul_rpow hr.1.le (abs_nonneg _)]
    dsimp [ψ]; rw [show r ^ (p - 2) * |Δf z| ^ (p - 2) * (r * Δf z) =
      (r ^ (p - 2) * r) * (|Δf z| ^ (p - 2) * Δf z) by ring, ← Real.rpow_add_one hr.1.ne']
    congr 2; ring
  have hop_eq : delTesoLindgrenOp d hd p r φ x =
      κ * ⨍ z in ball (0 : Euc d) 1, (ψ (Δf z) - ψ ⟪g, z⟫_ℝ) / r := by
    have hodd0 : ⨍ z in ball (0 : Euc d) 1, ψ ⟪g, z⟫_ℝ = 0 :=
      setAverage_ball_odd_eq_zero fun z _ ↦ by dsimp [ψ]; rw [inner_neg_right, abs_neg, mul_neg]
    rw [delTesoLindgrenOp_def, ← setAverage_ball_zero_smul hr.1]; simp_rw [hsc, div_eq_inv_mul _ r]
    rw [average_const_mul, average_const_mul,
      setAverage_fun_sub (f := fun z ↦ ψ (Δf z)) (g := fun z ↦ ψ ⟪g, z⟫_ℝ) hi1 hi2, hodd0,
      sub_zero, show κ / r ^ p * (r ^ (p - 1) * ⨍ z in ball (0 : Euc d) 1, ψ (Δf z)) =
        κ * (r ^ (p - 1) / r ^ p * ⨍ z in ball (0 : Euc d) 1, ψ (Δf z)) by ring,
      ← Real.rpow_sub hr.1, show p - 1 - p = -1 by ring, Real.rpow_neg_one]
  set err : Euc d → ℝ := fun z ↦
    (ψ (Δf z) - ψ ⟪g, z⟫_ℝ) / r - ψ' ⟪g, z⟫_ℝ * ((1 / 2 : ℝ) * ⟪H z, z⟫_ℝ)
  have hdiff_eq : delTesoLindgrenOp d hd p r φ x - classicalPLaplacian p φ x =
      κ * ⨍ z in ball (0 : Euc d) 1, err z := by
    rw [hop_eq, classicalPLaplacian_eq_pLaplaceJetEval,
      ← classicalPLaplacian_eq_delTesoLindgren_integral hd hp2 hg H, ← mul_sub,
      ← setAverage_fun_sub (f := fun z ↦ (ψ (Δf z) - ψ ⟪g, z⟫_ℝ) / r)
        (g := fun z ↦ ψ' ⟪g, z⟫_ℝ * ((1 / 2 : ℝ) * ⟪H z, z⟫_ℝ)) ((hi1.sub hi2).div_const r)
        (integrableOn_ball_continuous ((hψ'.comp (innerSL ℝ g).continuous).mul
          (continuous_const.mul (H.continuous.inner continuous_id))))]
  have hpt : ∀ z ∈ ball (0 : Euc d) 1, |err z| ≤ ε / κ := fun z hz ↦ by
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have ht := (hball (by
      change dist (x + r • z) x < δ₀; rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.1.le]; exact (mul_le_of_le_one_right hr.1.le hz1).trans_lt hrδ)).2
    rw [add_sub_cancel_left, map_smul, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr.1.le] at ht
    exact delTesoLindgrenOp_pt_err hp2 hκ hε hε₁ hε₂ hr.1 rfl rfl rfl
      ((lt_div_iff₀ (by positivity)).mp
        (hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      ((lt_div_iff₀ (by positivity)).mp
        (hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      (fun u hu v hv huv ↦ by simpa [ψ', Real.dist_eq] using huc u hu v hv huv) hz1 ht
  rw [Real.norm_eq_abs, norm_one, mul_one, hdiff_eq, abs_mul, abs_of_pos hκ]
  exact (mul_le_mul_of_nonneg_left (abs_setAverage_ball_le one_pos hpt) hκ.le).trans_eq
    (mul_div_cancel₀ ε hκ.ne')
/-- **Theorem 1.2 part 1** (`\label{thm:dTLi21}`, `main.tex` L326–334): $C^2$ asymptotic
expansion $\mathcal{L}_r[\varphi](x) = \Delta_p \varphi(x) + o_r(1)$ as $r \to 0^+$. -/
theorem delTesoLindgrenOp_sub_isLittleO {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 ≤ p) (hR : 0 < R)
    (x : Euc d) {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x R)) :
    (fun r : ℝ ↦ delTesoLindgrenOp d hd p r φ x - classicalPLaplacian p φ x)
      =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
  delTesoLindgrenOp_sub_isLittleO_of_contDiffAt hd hp (hφ.contDiffAt (ball_mem_nhds x hR))
@[simp] private lemma delTesoLindgrenOp_neg {d : ℕ} (hd : 0 < d) (p r : ℝ) (φ : Euc d → ℝ)
    (x : Euc d) : delTesoLindgrenOp d hd p r (-φ) x = -delTesoLindgrenOp d hd p r φ x := by
  rw [delTesoLindgrenOp_def, delTesoLindgrenOp_def]
  simp_rw [Pi.neg_apply, show ∀ y : Euc d, -φ (x + y) - -φ x = -(φ (x + y) - φ x) from
    fun _ ↦ by ring, abs_neg, mul_neg]
  rw [setAverage_eq, integral_neg, smul_neg, mul_neg, ← setAverage_eq]
/-- Viscosity subsolution of $\mathcal{L}_r[u](x) = f(x) + o(1)$ (`\label{thm:dTLi21}`, L336). -/
def IsDelTesoLindgrenViscositySubsolOn (d : ℕ) (hd : 0 < d) (p : ℝ) (Ω : Set (Euc d))
    (f u : Euc d → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : Euc d → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
    (f x₀ = 0 → ∇ φ x₀ ≠ 0) → ∃ e : ℝ → ℝ, e =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ r in 𝓝[>] 0, f x₀ ≤ delTesoLindgrenOp d hd p r φ x₀ + e r
/-- Viscosity supersolution of $\mathcal{L}_r[u](x) = f(x) + o(1)$ (`\label{thm:dTLi21}`, L336). -/
def IsDelTesoLindgrenViscositySupersolOn (d : ℕ) (hd : 0 < d) (p : ℝ) (Ω : Set (Euc d))
    (f u : Euc d → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : Euc d → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
    (f x₀ = 0 → ∇ φ x₀ ≠ 0) → ∃ e : ℝ → ℝ, e =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ r in 𝓝[>] 0, delTesoLindgrenOp d hd p r φ x₀ + e r ≤ f x₀
/-- Viscosity solution of $\mathcal{L}_r[u](x) = f(x) + o(1)$ (`\label{thm:dTLi21}`, L336). -/
def IsDelTesoLindgrenViscositySolOn (d : ℕ) (hd : 0 < d) (p : ℝ) (Ω : Set (Euc d))
    (f u : Euc d → ℝ) : Prop :=
  IsDelTesoLindgrenViscositySubsolOn d hd p Ω f u ∧
    IsDelTesoLindgrenViscositySupersolOn d hd p Ω f u
/-- Subsolution half of **Theorem 1.2 part 2** (`\label{thm:dTLi21}`, `main.tex` L336) with
sharp $o(1)$ remainder. -/
theorem isPLaplaceSubsolOn_iff_delTesoLindgren {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Set (Euc d)} {f u : Euc d → ℝ} :
    IsPLaplaceSubsolOn p Ω f u ↔ IsDelTesoLindgrenViscositySubsolOn d hd p Ω f u := by
  rw [isPLaplaceSubsolOn_iff]; unfold IsDelTesoLindgrenViscositySubsolOn
  refine forall₂_congr fun x₀ _ ↦ forall_congr' fun φ ↦ imp_congr_right fun hφ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hlo : (fun r ↦ (delTesoLindgrenOp d hd p r φ x₀ - f x₀) -
      r ^ 0 * (classicalPLaplacian p φ x₀ - f x₀)) =o[𝓝[>] 0] (fun r ↦ r ^ 0) := by
    simpa [pow_zero] using delTesoLindgrenOp_sub_isLittleO_of_contDiffAt hd hp hφ
  rw [← sub_nonneg (b := f x₀), nonneg_iff_exists_isLittleO_pow 0 hlo]; simp only [pow_zero]
  exact exists_congr fun e ↦ and_congr_right fun _ ↦
    eventually_congr (.of_forall fun _ ↦ by constructor <;> intro h <;> linarith)
/-- Supersolution half of **Theorem 1.2 part 2** (`\label{thm:dTLi21}`, `main.tex` L336) with
sharp $o(1)$ remainder. -/
theorem isPLaplaceSupersolOn_iff_delTesoLindgren {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Set (Euc d)} {f u : Euc d → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔ IsDelTesoLindgrenViscositySupersolOn d hd p Ω f u := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg, isPLaplaceSubsolOn_iff_delTesoLindgren hd hp]
  unfold IsDelTesoLindgrenViscositySubsolOn IsDelTesoLindgrenViscositySupersolOn
  constructor <;> intro h x₀ hx₀ φ hφ ht hg
  · obtain ⟨e, he, hge⟩ := h x₀ hx₀ (-φ) hφ.neg (touchesFromBelowOn_iff_neg.mp ht) fun hf0 ↦ by
      simpa [TauCeti.gradient_neg] using hg (by simp only [Pi.neg_apply] at hf0; linarith)
    exact ⟨-e, he.neg_left, hge.mono fun r hr ↦ by
      rw [delTesoLindgrenOp_neg] at hr; simp only [Pi.neg_apply] at hr ⊢; linarith⟩
  · obtain ⟨e, he, hge⟩ := h x₀ hx₀ (-φ) hφ.neg (by rwa [touchesFromBelowOn_iff_neg, neg_neg])
      fun hf0 ↦ by simpa [TauCeti.gradient_neg] using hg (by simp only [Pi.neg_apply]; linarith)
    exact ⟨-e, he.neg_left, hge.mono fun r hr ↦ by
      rw [delTesoLindgrenOp_neg] at hr; simp only [Pi.neg_apply] at hr ⊢; linarith⟩
/-- **Theorem 1.2 part 2** (`\label{thm:dTLi21}`, `main.tex` L336) with sharp $o(1)$ remainder:
viscosity equivalence between $\Delta_p u = f$ and $\mathcal{L}_r[u] = f + o(1)$. -/
theorem delTesoLindgren_viscosity_iff {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Set (Euc d)} {f u : Euc d → ℝ} :
    IsPLaplaceSolOn p Ω f u ↔ IsDelTesoLindgrenViscositySolOn d hd p Ω f u := by
  rw [isPLaplaceSolOn_iff, IsDelTesoLindgrenViscositySolOn]
  exact and_congr (isPLaplaceSubsolOn_iff_delTesoLindgren hd hp)
    (isPLaplaceSupersolOn_iff_delTesoLindgren hd hp)
/-- **Counterexample to the printed $o(r^2)$ remainder in Theorem 1.2** (`\label{thm:dTLi21}`,
`main.tex` L336): on $d = 1$, $p = 4$, $\Omega = B_1(0) \subset \mathbb{R}^1$, the smooth classical
and viscosity solution $u(y) = y_0 + \frac{1}{2} y_0^2$ of $\Delta_4 u = 3(1 + y_0)^2$ satisfies
$\mathcal{L}_r[u](0) - f(0) = \frac{5}{28} r^2 \neq o(r^2)$ as $r \to 0^+$. -/
theorem counterexample_delTesoLindgren_littleO_sq :
    let Ω : Set (Euc 1) := ball 0 1
    let u : Euc 1 → ℝ := fun y ↦ y 0 + (1 / 2 : ℝ) * (y 0) ^ 2
    let f : Euc 1 → ℝ := fun y ↦ 3 * (1 + y 0) ^ 2
    ContinuousOn u Ω ∧ ContDiff ℝ ∞ u ∧ IsPLaplaceSolOn 4 Ω f u ∧
      TouchesFromAboveOn Ω u u 0 ∧ TouchesFromBelowOn Ω u u 0 ∧ (0 : Euc 1) ∈ Ω ∧ ∇ u 0 ≠ 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, delTesoLindgrenOp 1 Nat.one_pos 4 r u 0 - f 0 = (5 / 28 : ℝ) * r ^ 2) ∧
      ¬ ((fun r : ℝ ↦ delTesoLindgrenOp 1 Nat.one_pos 4 r u 0 - f 0)
        =o[𝓝[>] 0] (fun r ↦ r ^ 2)) := by
  intro Ω u f
  set π₀ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj 0; set e₀ : Euc 1 := EuclideanSpace.single 0 1
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) u :=
    (π₀.contDiff (n := ∞)).add (contDiff_const.mul ((π₀.contDiff (n := ∞)).pow 2))
  have hgrad : ∀ y : Euc 1, ∇ u y = e₀ + y := fun y ↦ ext_inner_right ℝ fun w ↦ by
    have hd : HasFDerivAt u ((1 + y 0) • π₀) y :=
      (((hasDerivAt_id' (π₀ y)).add (((hasDerivAt_id' (π₀ y)).pow 2).const_mul (1 / 2 : ℝ)))
        |>.congr_deriv (by dsimp [π₀]; ring)).comp_hasFDerivAt y π₀.hasFDerivAt
    rw [← toDual_apply_apply, toDual_gradient, hd.fderiv]; simp [π₀, e₀, PiLp.inner_apply]; ring
  have hhess : ∀ y : Euc 1, hessianOperator u y = ContinuousLinearMap.id ℝ (Euc 1) := fun y ↦ by
    rw [← fderiv_gradient, funext hgrad]
    exact ((hasFDerivAt_const e₀ y).add (hasFDerivAt_id y) |>.congr_fderiv (zero_add _)).fderiv
  have hsol : IsPLaplaceSolOn 4 Ω f u :=
    (isPLaplaceSolOn_iff_classical (by norm_num : (2 : ℝ) < 4) isOpen_ball
      (hcd.of_le (by decide : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn).mpr fun y _ ↦ by
      have hn : ‖e₀ + y‖ ^ 2 = (1 + y 0) ^ 2 := by
        simp [e₀, EuclideanSpace.norm_eq, PiLp.add_apply, PiLp.single_apply,
          Real.sq_sqrt (sq_nonneg _)]
      rw [classicalPLaplacian_eq_pLaplaceJetEval, pLaplaceJetEval_def, hgrad, hhess,
        show LinearMap.trace ℝ (Euc 1) (ContinuousLinearMap.id ℝ (Euc 1) : Euc 1 →ₗ[ℝ] Euc 1) = 1
          by simp [LinearMap.trace_id],
        show ‖e₀ + y‖ ^ (4 - 2 : ℝ) = (1 + y 0) ^ 2 by
          rw [show (4 - 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, hn],
        show (4 - 4 : ℝ) = 0 by norm_num, Real.rpow_zero, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq, hn]; dsimp [f]; ring
  have hval : ∀ r ∈ Ioo (0 : ℝ) 1,
      delTesoLindgrenOp 1 Nat.one_pos 4 r u 0 - f 0 = (5 / 28 : ℝ) * r ^ 2 := fun r hr ↦ by
    have hκ4 : delTesoLindgrenConst 1 Nat.one_pos 4 = 10 := by
      rw [delTesoLindgrenConst_eq_two_div_ball_average Nat.one_pos (by norm_num),
        show (fun y : Euc 1 ↦ |y ⟨0, Nat.one_pos⟩| ^ (4 : ℝ)) = fun y ↦ (y 0) ^ 4 from funext
          fun y ↦ by rw [show (⟨0, Nat.one_pos⟩ : Fin 1) = 0 from rfl,
            show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide)],
        setAverage_ball_euc1 1 (· ^ 4), setAverage_eq, Real.volume_real_Ioo,
        show (1 : ℝ) - -1 = 2 by ring, max_eq_left zero_le_two, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow, smul_eq_mul]
      norm_num
    have hii (k : ℕ) : IntervalIntegrable (fun t : ℝ ↦ t ^ k) volume (-r) r :=
      (continuous_pow k).intervalIntegrable _ _
    have hI : ∫ t in (-r)..r, (t + (1 / 2 : ℝ) * t ^ 2) ^ 3 =
        2 * r * ((3 / 10 : ℝ) * r ^ 4 + r ^ 6 / 56) := by
      rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦
          (t ^ 3 + (3 / 4 : ℝ) * t ^ 5) + ((3 / 2 : ℝ) * t ^ 4 + (1 / 8 : ℝ) * t ^ 6))
          fun _ _ ↦ by ring,
        intervalIntegral.integral_add ((hii 3).add ((hii 5).const_mul _))
          (((hii 4).const_mul _).add ((hii 6).const_mul _)),
        intervalIntegral.integral_eq_zero_of_odd (fun t ↦ by ring), zero_add,
        intervalIntegral.integral_add ((hii 4).const_mul _) ((hii 6).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow]; norm_num; ring
    rw [delTesoLindgrenOp_def, hκ4, show f 0 = 3 by simp [f], show r ^ (4 : ℝ) = r ^ 4 by norm_cast,
      show (fun y : Euc 1 ↦ |u (0 + y) - u 0| ^ (4 - 2 : ℝ) * (u (0 + y) - u 0)) =
        fun y ↦ (y 0 + (1 / 2 : ℝ) * (y 0) ^ 2) ^ 3 from funext fun y ↦ by
        rw [zero_add, show u 0 = 0 by simp [u], sub_zero,
          show (4 - 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]; dsimp [u]; ring,
      setAverage_ball_euc1 r (fun t ↦ (t + (1 / 2 : ℝ) * t ^ 2) ^ 3), setAverage_eq,
      Real.volume_real_Ioo, show r - -r = 2 * r by ring, max_eq_left (by linarith [hr.1]),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [hr.1] : -r ≤ r), hI, smul_eq_mul]
    field_simp [hr.1.ne']; ring
  refine ⟨hcd.continuous.continuousOn, hcd, hsol,
    touchesFromAboveOn_iff.mpr ⟨mem_ball_self one_pos, rfl, .of_forall fun _ ↦ le_rfl⟩,
    touchesFromBelowOn_iff.mpr ⟨mem_ball_self one_pos, rfl, .of_forall fun _ ↦ le_rfl⟩,
    mem_ball_self one_pos, fun h ↦ by
      have := congrArg (fun v : Euc 1 ↦ v 0) h; rw [hgrad, add_zero] at this; simp [e₀] at this,
    hval, fun hlo ↦ ?_⟩
  obtain ⟨r, hr_mem, hbd⟩ := Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
    (hlo.bound (by positivity : (0 : ℝ) < 1 / 28)) |>.exists
  rw [hval r hr_mem, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg r),
    abs_of_pos (mul_pos (by positivity) (sq_pos_of_pos hr_mem.1))] at hbd
  nlinarith [sq_pos_of_pos hr_mem.1]
end Papers.arxiv_2412_19410
