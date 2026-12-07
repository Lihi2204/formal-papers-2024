module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Casey, "Quantitative control on the
   Carleson $\varepsilon$-function determines regularity", arXiv:2410.18422 (v2),
   https://arxiv.org/abs/2410.18422v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2410_18422.Defs
public import Papers.arxiv_2410_18422.TrappedBoundary

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Open Unit Disk Witness for Carleson's $\varepsilon$-Function

Exact computation of `maxOpenArcMeasure` and `carlesonEpsilon` on the open Euclidean unit disk
$B(0, 1) \subseteq \mathbb{R}^2$, establishing under standard Lean axioms that the open unit disk
satisfies the planar Jordan domain and Carleson $\varepsilon$-decay hypotheses
$\varepsilon(x, r) = 2\arcsin(r / 2) \le (\pi / 2) r \le 2 r^\alpha$ for every
$x \in \partial B(0, 1)$, $0 < r \le 1$, and $\alpha \in (0, 1)$, together with existence of good
approximating lines at all scales $0 < r \le 1$.

## Main declarations
- `frontier_ball_zero_one`, `exteriorDomain_ball_zero_one`.
- `norm_circlePt_sq_of_unitSphere`, `sphere_inter_ball_zero_one`,
  `sphere_inter_exteriorDomain_ball_zero_one`.
- `maxOpenArcMeasure_ball_zero_one`, `maxOpenArcMeasure_exteriorDomain_ball_zero_one`.
- `carlesonEpsilon_ball_zero_one`, `carlesonEpsilon_ball_zero_one_le`,
  `unitBall_carlesonEpsilon_decay`, `unitBall_exists_goodApproxLine`.

## Source correspondence
- Intended-domain non-vacuity witness for the standing hypotheses of Emily Casey, *"Quantitative
  control on the Carleson $\varepsilon$-function determines regularity"*, `arXiv:2410.18422v2`,
  Section 1, Section 3, and
  Section 4.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2410_18422

open MeasureTheory Metric Set
open scoped ENNReal

variable {x : Plane} {r : ℝ}

/-! ### 1. Frontier, exterior domain, and law-of-cosines identity on the unit circle -/

/-- The frontier of the open unit disk $B(0, 1) \subseteq \mathbb{R}^2$ is the unit circle. -/
theorem frontier_ball_zero_one :
    frontier (Metric.ball (0 : Plane) 1) = Metric.sphere (0 : Plane) 1 :=
  frontier_ball (0 : Plane) one_ne_zero

/-- The exterior domain of the open unit disk $B(0, 1)$ is $\overline{B}(0, 1)^c$. -/
theorem exteriorDomain_ball_zero_one :
    exteriorDomain (Metric.ball (0 : Plane) 1) = (Metric.closedBall (0 : Plane) 1)ᶜ := by
  rw [exteriorDomain_def, closure_ball (0 : Plane) one_ne_zero]

/-- Law of cosines: $\|e^{i\theta_0} + r e^{i\theta}\|^2 = 1 + r^2 + 2r\cos(\theta-\theta_0)$. -/
theorem norm_circlePt_sq_of_unitSphere (θ₀ r θ : ℝ) :
    ‖circlePt (circlePt 0 1 θ₀) r θ‖ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos (θ - θ₀) := by
  have hpt : circlePt (circlePt 0 1 θ₀) r θ =
      complexPlaneEquiv ((Circle.exp θ₀ : ℂ) + r • (Circle.exp θ : ℂ)) := by
    rw [circlePt_def, circlePt_def, zero_add, one_smul, map_add, map_smul]
  rw [hpt, complexPlaneEquiv.norm_map, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((Circle.exp θ₀ : ℂ) + r • (Circle.exp θ : ℂ)).re =
      Real.cos θ₀ + r * Real.cos θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp θ₀ : ℂ) + r • (Circle.exp θ : ℂ)).im =
      Real.sin θ₀ + r * Real.sin θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [hre, him, Real.cos_sub]
  have hcs₀ := Real.cos_sq_add_sin_sq θ₀
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

/-! ### 2. Exact arc intersections of $\partial B(x, r)$ with $B(0, 1)$ and $B(0, 1)^-$ -/

private lemma half_angle_bounds (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    0 < Real.arcsin (r / 2) ∧ Real.arcsin (r / 2) < Real.pi / 2 ∧
      Real.cos (Real.pi / 2 + Real.arcsin (r / 2)) = -(r / 2) := by
  have hpos : 0 < Real.arcsin (r / 2) := Real.arcsin_pos.mpr (by linarith)
  have hlt : Real.arcsin (r / 2) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (by linarith)
  have hcos : Real.cos (Real.pi / 2 + Real.arcsin (r / 2)) = -(r / 2) := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
      Real.sin_arcsin (by linarith) (by linarith)]
  exact ⟨hpos, hlt, hcos⟩

private lemma cos_lt_cos_iff_Ioo {φ t : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi)
    (ht₀ : 0 ≤ t) (ht₂ : t ≤ 2 * Real.pi) :
    Real.cos t < Real.cos φ ↔ φ < t ∧ t < 2 * Real.pi - φ := by
  have hφIcc : φ ∈ Set.Icc 0 Real.pi := ⟨hφ₀.le, hφπ.le⟩
  rcases le_or_gt t Real.pi with htπ | htπ
  · have htIcc : t ∈ Set.Icc 0 Real.pi := ⟨ht₀, htπ⟩
    constructor
    · intro hlt
      have hφt : φ < t := lt_of_not_ge fun hle ↦
        hlt.not_ge (Real.strictAntiOn_cos.antitoneOn htIcc hφIcc hle)
      exact ⟨hφt, by linarith⟩
    · rintro ⟨hφt, _⟩
      exact Real.strictAntiOn_cos hφIcc htIcc hφt
  · have ht'Icc : 2 * Real.pi - t ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hcos_eq : Real.cos t = Real.cos (2 * Real.pi - t) := by
      rw [Real.cos_two_pi_sub]
    rw [hcos_eq]
    constructor
    · intro hlt
      have hφt' : φ < 2 * Real.pi - t := lt_of_not_ge fun hle ↦
        hlt.not_ge (Real.strictAntiOn_cos.antitoneOn ht'Icc hφIcc hle)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨_, ht_hi⟩
      exact Real.strictAntiOn_cos hφIcc ht'Icc (by linarith)

private lemma cos_lt_cos_iff_abs_lt {φ t : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi)
    (ht_lo : -Real.pi ≤ t) (ht_hi : t ≤ Real.pi) :
    Real.cos φ < Real.cos t ↔ -φ < t ∧ t < φ := by
  have hφIcc : φ ∈ Set.Icc 0 Real.pi := ⟨hφ₀.le, hφπ.le⟩
  have habsIcc : |t| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg t, abs_le.mpr ⟨ht_lo, ht_hi⟩⟩
  rw [← Real.cos_abs t, ← abs_lt]
  constructor
  · intro hlt
    exact lt_of_not_ge fun hle ↦
      hlt.not_ge (Real.strictAntiOn_cos.antitoneOn hφIcc habsIcc hle)
  · intro hlt
    exact Real.strictAntiOn_cos habsIcc hφIcc hlt

/-- Exact intersection $\partial B(e^{i\theta_0}, r) \cap B(0, 1)$ ($0 < r \le 1$). -/
theorem sphere_inter_ball_zero_one (θ₀ : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    Metric.sphere (circlePt 0 1 θ₀) r ∩ Metric.ball (0 : Plane) 1 =
      circlePt (circlePt 0 1 θ₀) r ''
        Set.Ioo (θ₀ + (Real.pi / 2 + Real.arcsin (r / 2)))
          (θ₀ + 2 * Real.pi - (Real.pi / 2 + Real.arcsin (r / 2))) := by
  set x₀ := circlePt 0 1 θ₀
  set φ := Real.pi / 2 + Real.arcsin (r / 2)
  obtain ⟨hpos, hlt, hcosφ⟩ := half_angle_bounds hr₀ hr₁
  have hφ₀ : 0 < φ := by dsimp [φ]; linarith [Real.pi_pos]
  have hφπ : φ < Real.pi := by dsimp [φ]; linarith
  have hmem (θ : ℝ) : circlePt x₀ r θ ∈ Metric.ball (0 : Plane) 1 ↔
      Real.cos (θ - θ₀) < Real.cos φ := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      norm_circlePt_sq_of_unitSphere, hcosφ]
    constructor <;> intro h <;> nlinarith
  ext p
  constructor
  · rintro ⟨hpS, hpB⟩
    obtain ⟨θ, hθIcc, rfl⟩ := circlePt_image_Icc_two_pi x₀ hr₀.le θ₀ ▸ hpS
    have hlt_cos := (hmem θ).mp hpB
    have ⟨h1, h2⟩ := (cos_lt_cos_iff_Ioo hφ₀ hφπ (by linarith [hθIcc.1])
      (by linarith [hθIcc.2])).mp hlt_cos
    exact ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    refine ⟨circlePt_mem_sphere x₀ hr₀.le θ, (hmem θ).mpr ?_⟩
    exact (cos_lt_cos_iff_Ioo hφ₀ hφπ (by linarith) (by linarith)).mpr
      ⟨by linarith, by linarith⟩

/-- Exact intersection $\partial B(e^{i\theta_0}, r) \cap B(0, 1)^-$ ($0 < r \le 1$). -/
theorem sphere_inter_exteriorDomain_ball_zero_one (θ₀ : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    Metric.sphere (circlePt 0 1 θ₀) r ∩ exteriorDomain (Metric.ball (0 : Plane) 1) =
      circlePt (circlePt 0 1 θ₀) r ''
        Set.Ioo (θ₀ - (Real.pi / 2 + Real.arcsin (r / 2)))
          (θ₀ + (Real.pi / 2 + Real.arcsin (r / 2))) := by
  set x₀ := circlePt 0 1 θ₀
  set φ := Real.pi / 2 + Real.arcsin (r / 2)
  obtain ⟨hpos, hlt, hcosφ⟩ := half_angle_bounds hr₀ hr₁
  have hφ₀ : 0 < φ := by dsimp [φ]; linarith [Real.pi_pos]
  have hφπ : φ < Real.pi := by dsimp [φ]; linarith
  have hmem (θ : ℝ) : circlePt x₀ r θ ∈ exteriorDomain (Metric.ball (0 : Plane) 1) ↔
      Real.cos φ < Real.cos (θ - θ₀) := by
    rw [exteriorDomain_ball_zero_one, mem_compl_iff, mem_closedBall_zero_iff, not_le,
      ← sq_lt_sq₀ zero_le_one (norm_nonneg _), one_pow, norm_circlePt_sq_of_unitSphere, hcosφ]
    constructor <;> intro h <;> nlinarith
  ext p
  constructor
  · rintro ⟨hpS, hpE⟩
    obtain ⟨θ, hθIcc, rfl⟩ := circlePt_image_Icc_two_pi x₀ hr₀.le (θ₀ - Real.pi) ▸ hpS
    have hgt_cos := (hmem θ).mp hpE
    have ⟨h1, h2⟩ := (cos_lt_cos_iff_abs_lt hφ₀ hφπ (by linarith [hθIcc.1])
      (by linarith [hθIcc.2])).mp hgt_cos
    exact ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    refine ⟨circlePt_mem_sphere x₀ hr₀.le θ, (hmem θ).mpr ?_⟩
    exact (cos_lt_cos_iff_abs_lt hφ₀ hφπ (by linarith) (by linarith)).mpr
      ⟨by linarith, by linarith⟩

/-! ### 3. Exact `maxOpenArcMeasure` and `carlesonEpsilon` on the open unit disk -/

private lemma maxOpenArcMeasure_eq_of_sphere_inter_eq {U : Set Plane} {a b : ℝ}
    (hr : 0 < r) (hab : a < b) (hlen : b - a ≤ 2 * Real.pi)
    (hinter : Metric.sphere x r ∩ U = circlePt x r '' Set.Ioo a b) :
    maxOpenArcMeasure U x r = (b - a) * r := by
  set I := circlePt x r '' Set.Ioo a b
  have hI_arc : IsOpenCircleArc x r I := by
    rw [isOpenCircleArc_def]
    exact ⟨hr, a, b, hab, hlen, rfl⟩
  have hI_sub : I ⊆ U := hinter ▸ inter_subset_right
  have hI_meas_enn : μH[1] I = ENNReal.ofReal ((b - a) * r) :=
    hausdorffMeasure_circlePt_image_Ioo x hr.le hab.le hlen
  have hI_meas : (μH[1] I).toReal = (b - a) * r := by
    rw [hI_meas_enn, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab.le) hr.le)]
  refine le_antisymm ?_ (hI_meas ▸ le_maxOpenArcMeasure hI_arc hI_sub)
  rw [maxOpenArcMeasure_def]
  refine csSup_le ⟨(μH[1] I).toReal, ⟨I, ⟨hI_arc, hI_sub⟩, rfl⟩⟩ ?_
  rintro _ ⟨J, ⟨hJ_arc, hJU⟩, rfl⟩
  rw [isOpenCircleArc_def] at hJ_arc
  obtain ⟨_, a', b', _, _, rfl⟩ := hJ_arc
  have hJ_sub_I : circlePt x r '' Set.Ioo a' b' ⊆ I := by
    rw [← hinter]
    exact subset_inter (image_subset_iff.mpr fun θ _ ↦ circlePt_mem_sphere x hr.le θ) hJU
  calc (μH[1] (circlePt x r '' Set.Ioo a' b')).toReal
      ≤ (μH[1] I).toReal :=
        ENNReal.toReal_mono (hI_meas_enn ▸ ENNReal.ofReal_ne_top) (measure_mono hJ_sub_I)
    _ = (b - a) * r := hI_meas

/-- Exact interior arc measure on $\partial B(x, r) \cap B(0, 1)$ for $x \in \partial B(0, 1)$. -/
theorem maxOpenArcMeasure_ball_zero_one (hx : x ∈ Metric.sphere (0 : Plane) 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    maxOpenArcMeasure (Metric.ball (0 : Plane) 1) x r =
      (Real.pi - 2 * Real.arcsin (r / 2)) * r := by
  obtain ⟨θ₀, _, rfl⟩ := circlePt_image_Icc_two_pi (0 : Plane) zero_le_one 0 ▸ hx
  obtain ⟨hpos, hlt, _⟩ := half_angle_bounds hr₀ hr₁
  rw [maxOpenArcMeasure_eq_of_sphere_inter_eq hr₀ (by linarith) (by linarith)
    (sphere_inter_ball_zero_one θ₀ hr₀ hr₁)]
  ring

/-- Exact exterior arc measure of $\partial B(x, r) \cap B(0, 1)^-$ on $\partial B(0, 1)$. -/
theorem maxOpenArcMeasure_exteriorDomain_ball_zero_one (hx : x ∈ Metric.sphere (0 : Plane) 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    maxOpenArcMeasure (exteriorDomain (Metric.ball (0 : Plane) 1)) x r =
      (Real.pi + 2 * Real.arcsin (r / 2)) * r := by
  obtain ⟨θ₀, _, rfl⟩ := circlePt_image_Icc_two_pi (0 : Plane) zero_le_one 0 ▸ hx
  obtain ⟨hpos, hlt, _⟩ := half_angle_bounds hr₀ hr₁
  rw [maxOpenArcMeasure_eq_of_sphere_inter_eq hr₀ (by linarith [Real.pi_pos]) (by linarith)
    (sphere_inter_exteriorDomain_ball_zero_one θ₀ hr₀ hr₁)]
  ring

/-- Exact value $\varepsilon(x, r) = 2\arcsin(r / 2)$ on the open unit disk ($0 < r \le 1$). -/
theorem carlesonEpsilon_ball_zero_one (hx : x ∈ Metric.sphere (0 : Plane) 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    carlesonEpsilon (Metric.ball (0 : Plane) 1) x r = 2 * Real.arcsin (r / 2) := by
  rw [carlesonEpsilon_def, maxOpenArcMeasure_ball_zero_one hx hr₀ hr₁,
    maxOpenArcMeasure_exteriorDomain_ball_zero_one hx hr₀ hr₁]
  have h1 : Real.pi * r - (Real.pi - 2 * Real.arcsin (r / 2)) * r =
      2 * Real.arcsin (r / 2) * r := by ring
  have h2 : Real.pi * r - (Real.pi + 2 * Real.arcsin (r / 2)) * r =
      -(2 * Real.arcsin (r / 2) * r) := by ring
  have hnn : 0 ≤ 2 * Real.arcsin (r / 2) * r :=
    mul_nonneg (mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr (by linarith))) hr₀.le
  rw [h1, h2, abs_neg, max_self, abs_of_nonneg hnn]
  field_simp [hr₀.ne']

/-- Linear bound $\varepsilon(x, r) \le (\pi / 2) r$ on the open unit disk ($0 < r \le 1$). -/
theorem carlesonEpsilon_ball_zero_one_le (hx : x ∈ Metric.sphere (0 : Plane) 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    carlesonEpsilon (Metric.ball (0 : Plane) 1) x r ≤ (Real.pi / 2) * r := by
  rw [carlesonEpsilon_ball_zero_one hx hr₀ hr₁]
  have hθ₀ : 0 ≤ Real.arcsin (r / 2) := Real.arcsin_nonneg.mpr (by linarith)
  have hθ₁ : Real.arcsin (r / 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin := Real.mul_le_sin hθ₀ hθ₁
  rw [Real.sin_arcsin (by linarith) (by linarith)] at hsin
  have hmul := mul_le_mul_of_nonneg_left hsin Real.pi_pos.le
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlhs : Real.pi * (2 / Real.pi * Real.arcsin (r / 2)) = 2 * Real.arcsin (r / 2) := by
    field_simp [hpi]
  linarith

/-! ### 4. Intended-domain witnesses for Hölder Carleson $\varepsilon$-decay and good lines -/

/-- The open unit disk is a planar Jordan domain satisfying $\varepsilon(x, r) \le 2 r^\alpha$
for every $\alpha \in (0, 1)$, $x \in \partial B(0, 1)$, and $0 < r \le 1$. -/
theorem unitBall_carlesonEpsilon_decay {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsPlanarJordanDomain (Metric.ball (0 : Plane) 1) ∧
      ∀ x ∈ frontier (Metric.ball (0 : Plane) 1), ∀ r, 0 < r → r ≤ 1 →
        carlesonEpsilon (Metric.ball (0 : Plane) 1) x r ≤ 2 * r ^ α := by
  refine ⟨isPlanarJordanDomain_ball 0 zero_lt_one, fun x hx r hr₀ hr₁ ↦ ?_⟩
  rw [frontier_ball_zero_one] at hx
  have hlin := carlesonEpsilon_ball_zero_one_le hx hr₀ hr₁
  have hrpow : r ≤ r ^ α := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ hα₁.le
  calc carlesonEpsilon (Metric.ball (0 : Plane) 1) x r
      ≤ (Real.pi / 2) * r := hlin
    _ ≤ 2 * r := by nlinarith [Real.pi_lt_four]
    _ ≤ 2 * r ^ α := by linarith

/-- Every boundary point of the open unit disk admits a good approximating line at every scale
$0 < r \le 1$. -/
theorem unitBall_exists_goodApproxLine (hx : x ∈ frontier (Metric.ball (0 : Plane) 1))
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    ∃ L, IsGoodApproxLine (frontier (Metric.ball (0 : Plane) 1)) x r L := by
  have hxS : x ∈ Metric.sphere (0 : Plane) 1 := frontier_ball_zero_one ▸ hx
  have hε : carlesonEpsilon (Metric.ball (0 : Plane) 1) x r ≤ Real.pi / 2 :=
    (carlesonEpsilon_ball_zero_one_le hxS hr₀ hr₁).trans (by nlinarith [Real.pi_pos])
  obtain ⟨y, hy⟩ := exists_sphere_inter_frontier_of_carlesonEpsilon_lt_pi
    (isPlanarJordanDomain_ball 0 zero_lt_one) hr₀ hε (by linarith [Real.pi_pos])
  exact ⟨lineThrough x y, isGoodApproxLine_iff.mpr ⟨hx, hr₀, y, hy, rfl⟩⟩

end Papers.arxiv_2410_18422
