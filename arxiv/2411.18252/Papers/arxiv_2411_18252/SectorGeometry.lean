module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Target Tracking: Statistics
   of Successive Successful Target Detection in Automotive Radar Networks", arXiv:2411.18252
   (v2), https://arxiv.org/abs/2411.18252. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Integral.DirectionalProjection
public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-!
# Street Geometry, Radar Sectors, and Mutual Interference Limits (`arXiv:2411.18252`)

Planar street geometry on `EuclideanSpace ℝ (Fin 2)`, directional radar sectors (Definition 1),
the double-conic region $\mathcal{DC}(r_0)$ (Equations (2)–(3)), Lemma 1 / Appendix A limits, and
the geometric bridge between Definition 1 and Lemma 1 from Gourab Ghatak (`arXiv:2411.18252v2`),
proved under standard Lean axioms.

## Main declarations

* `streetParamDomain`, `streetNormalVec`, `boresightVec`, `planarLineParam`, `streetLine`,
  `egoStreetLine`, `egoOrigin`: PLP domain, polar frame vectors, and street lines.
* `intersectingStreetDistSq`, `intersectingStreetDist`, `norm_planarLineParam_intersecting`:
  Law-of-Cosines distance $w(x, z, \theta) = \sqrt{x^2 + z^2 + 2 x z \cos\theta}$.
* `radarSectorPos`, `radarSectorNeg`, `doubleConicRegion`, `interferingSet`,
  `norm_sub_egoOrigin_le_of_mem_doubleConicRegion`, `measurableSet_doubleConicRegion`,
  `measurableSet_doubleConicRegion_prod`: sectors, $\mathcal{DC}(r_0)$ bounds, and measurability.
* `minInterferenceDist`, `maxInterferenceDist`, `interferenceApexAngle`,
  `active_interference_dist_chain`, `pos_and_minInterferenceDist_lt_maxInterferenceDist_iff`,
  `benchmark_counterexample_lemma1_order`, `benchmark_counterexample_lemma1_neg`,
  `mem_doubleConicRegion_zero_planarLineParam_iff`: Law-of-Sines limits and bridge to Definition 1.

## Formalization Notes

* Lemma 1 (`\label{le:lemma1}`, lines 242–249) states $a = d \sin(\theta - \Omega/2) /
  \sin(\Omega/2)$ and $b = d \sin(\Omega/2) / \sin(\theta - \Omega/2)$ over $0 < \theta \le \pi/2$.
  For $0 < \Omega < \pi/2$ and $d > 0$, $0 < a < b$ holds iff $\Omega/2 < \theta < \Omega$: for
  $\Omega < \theta \le \pi/2$ we have $b < d < a$, and for $0 < \theta < \Omega/2$ both $a, b < 0$.
* Appendix C (`\label{app:momentscsp}`, line 659) writes $w(x, z, \theta) = x^2 + z^2 +
  2 x z \cos\theta$, whereas Lemma 3 (`\label{lem:moments}`, line 343) writes
  $w^2(x, z, \theta) = x^2 + z^2 + 2 x z \cos\theta$; both are formalized.
-/

public section

namespace Papers.arxiv_2411_18252

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### 1. Street Line Representation and Boresight Unit Vectors -/

/-- The PLP representation domain $\mathcal{D} = [0, 2\pi) \times (0, \infty)$. -/
noncomputable def streetParamDomain : Set (ℝ × ℝ) := Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0
theorem streetParamDomain_def :
    streetParamDomain = Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioi 0 := by rfl
@[simp, grind =] theorem mem_streetParamDomain_iff {q : ℝ × ℝ} :
    q ∈ streetParamDomain ↔ 0 ≤ q.1 ∧ q.1 < 2 * Real.pi ∧ 0 < q.2 := by
  simp only [streetParamDomain_def, Set.mem_prod, Set.mem_Ico, Set.mem_Ioi, and_assoc]
@[measurability] theorem measurableSet_streetParamDomain : MeasurableSet streetParamDomain := by
  rw [streetParamDomain_def]; exact measurableSet_Ico.prod measurableSet_Ioi

/-- Unit normal vector $(\cos\theta, \sin\theta)$ in `EuclideanSpace ℝ (Fin 2)`. -/
public noncomputable abbrev streetNormalVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarUnitVec θ
theorem streetNormalVec_def (θ : ℝ) : streetNormalVec θ = !₂[Real.cos θ, Real.sin θ] :=
  polarUnitVec_def θ
@[grind =] theorem streetNormalVec_apply_zero (θ : ℝ) : streetNormalVec θ 0 = Real.cos θ :=
  polarUnitVec_apply_zero θ
@[grind =] theorem streetNormalVec_apply_one (θ : ℝ) : streetNormalVec θ 1 = Real.sin θ :=
  polarUnitVec_apply_one θ
@[grind =] theorem norm_streetNormalVec (θ : ℝ) : ‖streetNormalVec θ‖ = 1 :=
  norm_polarUnitVec θ
@[continuity, fun_prop] theorem continuous_streetNormalVec : Continuous streetNormalVec :=
  continuous_polarUnitVec
@[fun_prop] theorem measurable_streetNormalVec : Measurable streetNormalVec :=
  continuous_polarUnitVec.measurable

/-- Unit radar boresight vector $\mathbf{z}(\theta) = (-\sin\theta, \cos\theta)$. -/
public noncomputable abbrev boresightVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarOrthVec θ
theorem boresightVec_def (θ : ℝ) : boresightVec θ = !₂[-Real.sin θ, Real.cos θ] :=
  polarOrthVec_def θ
@[grind =] theorem boresightVec_apply_zero (θ : ℝ) : boresightVec θ 0 = -Real.sin θ :=
  polarOrthVec_apply_zero θ
@[grind =] theorem boresightVec_apply_one (θ : ℝ) : boresightVec θ 1 = Real.cos θ :=
  polarOrthVec_apply_one θ
@[simp, grind =] theorem boresightVec_zero : boresightVec 0 = !₂[0, 1] := by
  ext i; fin_cases i <;> simp
theorem boresightVec_add_pi (θ : ℝ) : boresightVec (θ + Real.pi) = -boresightVec θ := by
  ext i; fin_cases i <;> simp [Real.sin_add_pi, Real.cos_add_pi]
@[grind =] theorem norm_boresightVec (θ : ℝ) : ‖boresightVec θ‖ = 1 :=
  norm_polarOrthVec θ
@[simp, grind =] theorem inner_streetNormalVec_boresightVec (θ : ℝ) :
    ⟪streetNormalVec θ, boresightVec θ⟫ = 0 := by
  rw [real_inner_comm]; exact inner_polarOrthVec_polarUnitVec θ
@[continuity, fun_prop] theorem continuous_boresightVec : Continuous boresightVec :=
  continuous_polarOrthVec
@[fun_prop] theorem measurable_boresightVec : Measurable boresightVec :=
  continuous_polarOrthVec.measurable

/-- Normal-offset parameterization $v \mapsto r u(\theta) + v \mathbf{z}(\theta)$ of a street
line in `EuclideanSpace ℝ (Fin 2)`. -/
public noncomputable abbrev planarLineParam (θ r v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  PaperLib.Geometry.planarLineParam θ r v
theorem planarLineParam_def (θ r v : ℝ) :
    planarLineParam θ r v = r • streetNormalVec θ + v • boresightVec θ :=
  PaperLib.Geometry.planarLineParam_def θ r v

@[grind =] theorem planarLineParam_apply_zero (θ r v : ℝ) :
    planarLineParam θ r v 0 = r * Real.cos θ - v * Real.sin θ :=
  PaperLib.Geometry.planarLineParam_apply_zero θ r v

@[grind =] theorem planarLineParam_apply_one (θ r v : ℝ) :
    planarLineParam θ r v 1 = r * Real.sin θ + v * Real.cos θ :=
  PaperLib.Geometry.planarLineParam_apply_one θ r v

@[grind =] theorem norm_sq_planarLineParam (θ r v : ℝ) :
    ‖planarLineParam θ r v‖ ^ 2 = r ^ 2 + v ^ 2 :=
  PaperLib.Geometry.norm_sq_planarLineParam θ r v

@[grind =] theorem inner_streetNormalVec_planarLineParam (θ r v : ℝ) :
    ⟪streetNormalVec θ, planarLineParam θ r v⟫ = r :=
  PaperLib.Geometry.inner_polarUnitVec_planarLineParam θ r v

@[grind =] theorem inner_boresightVec_planarLineParam (θ r v : ℝ) :
    ⟪boresightVec θ, planarLineParam θ r v⟫ = v :=
  PaperLib.Geometry.inner_polarOrthVec_planarLineParam θ r v

@[continuity, fun_prop] theorem continuous_planarLineParam :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ planarLineParam p.1 p.2.1 p.2.2) :=
  PaperLib.Geometry.continuous_planarLineParam

@[fun_prop] theorem measurable_planarLineParam :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ planarLineParam p.1 p.2.1 p.2.2) :=
  PaperLib.Geometry.measurable_planarLineParam

/-- The street line $L_{(\theta, r)} = \{w \in \mathbb{R}^2 : \langle u(\theta), w \rangle = r\}$.
-/
public noncomputable abbrev streetLine (θ r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  PaperLib.Geometry.planarLineCarrier θ r
theorem streetLine_def (θ r : ℝ) :
    streetLine θ r = {w : EuclideanSpace ℝ (Fin 2) | ⟪streetNormalVec θ, w⟫ = r} :=
  PaperLib.Geometry.planarLineCarrier_def θ r
@[grind =] theorem mem_streetLine_iff {w : EuclideanSpace ℝ (Fin 2)} {θ r : ℝ} :
    w ∈ streetLine θ r ↔ ⟪streetNormalVec θ, w⟫ = r := by rw [streetLine_def]; rfl

theorem mem_streetLine_iff_coords {w : EuclideanSpace ℝ (Fin 2)} {θ r : ℝ} :
    w ∈ streetLine θ r ↔ w 0 * Real.cos θ + w 1 * Real.sin θ = r :=
  PaperLib.Geometry.mem_planarLineCarrier_iff

theorem planarLineParam_mem_streetLine (θ r v : ℝ) : planarLineParam θ r v ∈ streetLine θ r := by
  rw [mem_streetLine_iff, inner_streetNormalVec_planarLineParam]

theorem mem_streetLine_boresight_translate {w : EuclideanSpace ℝ (Fin 2)} {θ r : ℝ}
    (hw : w ∈ streetLine θ r) (t : ℝ) : w + t • boresightVec θ ∈ streetLine θ r := by
  rw [mem_streetLine_iff] at hw ⊢
  rw [inner_add_right, inner_smul_right, inner_streetNormalVec_boresightVec, mul_zero, add_zero, hw]

/-- The typical street line $L_0 = L_{(0, 0)}$ along the $y$-axis. -/
public noncomputable abbrev egoStreetLine : Set (EuclideanSpace ℝ (Fin 2)) := streetLine 0 0
theorem egoStreetLine_def : egoStreetLine = streetLine 0 0 := rfl
@[grind =] theorem mem_egoStreetLine_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ egoStreetLine ↔ w 0 = 0 := by rw [egoStreetLine_def, mem_streetLine_iff_coords]; simp

theorem yAxis_inter_mem_streetLine {θ r : ℝ} (hθ : Real.sin θ ≠ 0) :
    (!₂[0, r / Real.sin θ] : EuclideanSpace ℝ (Fin 2)) ∈ streetLine θ r := by
  rw [mem_streetLine_iff_coords]; simp [div_mul_cancel₀ _ hθ]

theorem mem_streetLine_inter_egoStreetLine_iff {w : EuclideanSpace ℝ (Fin 2)} {θ r : ℝ}
    (hθ : Real.sin θ ≠ 0) :
    w ∈ streetLine θ r ∩ egoStreetLine ↔ w = !₂[0, r / Real.sin θ] := by
  rw [Set.mem_inter_iff, mem_streetLine_iff_coords, mem_egoStreetLine_iff]
  constructor
  · rintro ⟨hw, hx⟩; ext i; fin_cases i
    · exact hx
    · rw [hx, zero_mul, zero_add] at hw; exact eq_div_of_mul_eq hθ hw
  · rintro rfl; exact ⟨by simp [div_mul_cancel₀ _ hθ], rfl⟩

/-- The ego radar origin $(0, r_0)$ on the vertical street $L_0$. -/
public abbrev egoOrigin (r₀ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[0, r₀]
theorem egoOrigin_def (r₀ : ℝ) : egoOrigin r₀ = !₂[0, r₀] := rfl
@[simp, grind =] theorem egoOrigin_apply_zero (r₀ : ℝ) : egoOrigin r₀ 0 = 0 := rfl
@[simp, grind =] theorem egoOrigin_apply_one (r₀ : ℝ) : egoOrigin r₀ 1 = r₀ := rfl
@[grind =] theorem egoOrigin_zero : egoOrigin 0 = 0 := by ext i; fin_cases i <;> simp

/-- The Law-of-Cosines squared distance $w^2(x, z, \theta) = x^2 + z^2 + 2 x z \cos\theta$. -/
noncomputable def intersectingStreetDistSq (x z θ : ℝ) : ℝ :=
  x ^ 2 + z ^ 2 + 2 * x * z * Real.cos θ
theorem intersectingStreetDistSq_def (x z θ : ℝ) :
    intersectingStreetDistSq x z θ = x ^ 2 + z ^ 2 + 2 * x * z * Real.cos θ := by rfl
@[simp, grind =] theorem intersectingStreetDistSq_apply (x z θ : ℝ) :
    intersectingStreetDistSq x z θ = x ^ 2 + z ^ 2 + 2 * x * z * Real.cos θ := by rfl

/-- The Law-of-Cosines distance $w(x, z, \theta) = \sqrt{x^2 + z^2 + 2 x z \cos\theta}$. -/
noncomputable def intersectingStreetDist (x z θ : ℝ) : ℝ :=
  Real.sqrt (intersectingStreetDistSq x z θ)
theorem intersectingStreetDist_def (x z θ : ℝ) :
    intersectingStreetDist x z θ = Real.sqrt (intersectingStreetDistSq x z θ) := by rfl
@[simp, grind =] theorem intersectingStreetDist_apply (x z θ : ℝ) :
    intersectingStreetDist x z θ = Real.sqrt (intersectingStreetDistSq x z θ) := by rfl

theorem intersectingStreetDistSq_eq_add_sq (x z θ : ℝ) :
    intersectingStreetDistSq x z θ = (x + z * Real.cos θ) ^ 2 + (z * Real.sin θ) ^ 2 := by
  rw [intersectingStreetDistSq_apply]; linear_combination -z ^ 2 * Real.cos_sq_add_sin_sq θ

theorem intersectingStreetDistSq_nonneg (x z θ : ℝ) : 0 ≤ intersectingStreetDistSq x z θ := by
  rw [intersectingStreetDistSq_eq_add_sq]; positivity

theorem intersectingStreetDist_nonneg (x z θ : ℝ) : 0 ≤ intersectingStreetDist x z θ :=
  Real.sqrt_nonneg _

theorem intersectingStreetDist_sq (x z θ : ℝ) :
    intersectingStreetDist x z θ ^ 2 = intersectingStreetDistSq x z θ :=
  Real.sq_sqrt (intersectingStreetDistSq_nonneg x z θ)

theorem intersectingStreetDistSq_pos_of_pos_of_sin_ne_zero {x : ℝ} (z : ℝ) {θ : ℝ}
    (hx : 0 < x) (hθ : Real.sin θ ≠ 0) : 0 < intersectingStreetDistSq x z θ := by
  rw [intersectingStreetDistSq_eq_add_sq]
  by_cases hz : z = 0
  · subst hz; simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; positivity
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hz hθ))

theorem intersectingStreetDist_pos_of_pos_of_sin_ne_zero {x : ℝ} (z : ℝ) {θ : ℝ}
    (hx : 0 < x) (hθ : Real.sin θ ≠ 0) : 0 < intersectingStreetDist x z θ :=
  Real.sqrt_pos.mpr (intersectingStreetDistSq_pos_of_pos_of_sin_ne_zero z hx hθ)

theorem planarLineParam_intersecting {θ : ℝ} (r z : ℝ) (hθ : Real.sin θ ≠ 0) :
    planarLineParam θ r (r * Real.cos θ / Real.sin θ + z) =
      !₂[-z * Real.sin θ, r / Real.sin θ + z * Real.cos θ] := by
  ext i; fin_cases i
  · change planarLineParam θ r (r * Real.cos θ / Real.sin θ + z) 0 = -z * Real.sin θ
    rw [planarLineParam_apply_zero]; field_simp; ring
  · change planarLineParam θ r (r * Real.cos θ / Real.sin θ + z) 1 =
      r / Real.sin θ + z * Real.cos θ
    rw [planarLineParam_apply_one]; field_simp; linear_combination r * Real.cos_sq_add_sin_sq θ

theorem norm_sq_planarLineParam_intersecting {θ : ℝ} (r z : ℝ) (hθ : Real.sin θ ≠ 0) :
    ‖planarLineParam θ r (r * Real.cos θ / Real.sin θ + z)‖ ^ 2 =
      intersectingStreetDistSq (r / Real.sin θ) z θ := by
  rw [norm_sq_planarLineParam, intersectingStreetDistSq_apply]
  field_simp; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

theorem norm_planarLineParam_intersecting {θ : ℝ} (r z : ℝ) (hθ : Real.sin θ ≠ 0) :
    ‖planarLineParam θ r (r * Real.cos θ / Real.sin θ + z)‖ =
      intersectingStreetDist (r / Real.sin θ) z θ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planarLineParam_intersecting r z hθ,
    intersectingStreetDist_def]

/-! ### 2. Radar Sectors and Double-Conic Mutual Interference Region -/

/-- Positive-direction radar sector $\mathcal{R}^+_w$ of a radar at $w$ with normal angle
$\theta$, half-angle $\Omega$, and range $R$. -/
noncomputable def radarSectorPos (w : EuclideanSpace ℝ (Fin 2)) (θ Ω R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | Real.cos Ω < ⟪p - w, boresightVec θ⟫ / ‖p - w‖ ∧ ‖p - w‖ ≤ R}
theorem radarSectorPos_def (w : EuclideanSpace ℝ (Fin 2)) (θ Ω R : ℝ) :
    radarSectorPos w θ Ω R =
      {p | Real.cos Ω < ⟪p - w, boresightVec θ⟫ / ‖p - w‖ ∧ ‖p - w‖ ≤ R} := by rfl
@[simp, grind =] theorem mem_radarSectorPos_iff {p w : EuclideanSpace ℝ (Fin 2)} {θ Ω R : ℝ} :
    p ∈ radarSectorPos w θ Ω R ↔
      Real.cos Ω < ⟪p - w, boresightVec θ⟫ / ‖p - w‖ ∧ ‖p - w‖ ≤ R := by rfl

/-- Negative-direction radar sector $\mathcal{R}^-_w$ of a radar at $w$ with normal angle
$\theta$, half-angle $\Omega$, and range $R$. -/
noncomputable def radarSectorNeg (w : EuclideanSpace ℝ (Fin 2)) (θ Ω R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | Real.cos Ω < -⟪p - w, boresightVec θ⟫ / ‖p - w‖ ∧ ‖p - w‖ ≤ R}
theorem radarSectorNeg_def (w : EuclideanSpace ℝ (Fin 2)) (θ Ω R : ℝ) :
    radarSectorNeg w θ Ω R =
      {p | Real.cos Ω < -⟪p - w, boresightVec θ⟫ / ‖p - w‖ ∧ ‖p - w‖ ≤ R} := by rfl
@[simp, grind =] theorem mem_radarSectorNeg_iff {p w : EuclideanSpace ℝ (Fin 2)} {θ Ω R : ℝ} :
    p ∈ radarSectorNeg w θ Ω R ↔
      Real.cos Ω < -⟪p - w, boresightVec θ⟫ / ‖p - w‖ ∧ ‖p - w‖ ≤ R := by rfl

theorem mem_radarSectorPos_add_pi_iff {p w : EuclideanSpace ℝ (Fin 2)} {θ Ω R : ℝ} :
    p ∈ radarSectorPos w (θ + Real.pi) Ω R ↔ p ∈ radarSectorNeg w θ Ω R := by
  rw [mem_radarSectorPos_iff, mem_radarSectorNeg_iff, boresightVec_add_pi, inner_neg_right]

theorem swap_mem_radarSectorNeg_iff {p w : EuclideanSpace ℝ (Fin 2)} {θ Ω R : ℝ} :
    w ∈ radarSectorNeg p θ Ω R ↔ p ∈ radarSectorPos w θ Ω R := by
  rw [mem_radarSectorNeg_iff, mem_radarSectorPos_iff]
  have hsub : w - p = -(p - w) := by abel
  rw [hsub, inner_neg_left, neg_neg, norm_neg]

theorem norm_sub_le_of_mem_radarSectorPos {p w : EuclideanSpace ℝ (Fin 2)} {θ Ω R : ℝ}
    (hp : p ∈ radarSectorPos w θ Ω R) : ‖p - w‖ ≤ R := (mem_radarSectorPos_iff.mp hp).2
theorem norm_sub_le_of_mem_radarSectorNeg {p w : EuclideanSpace ℝ (Fin 2)} {θ Ω R : ℝ}
    (hp : p ∈ radarSectorNeg w θ Ω R) : ‖p - w‖ ≤ R := (mem_radarSectorNeg_iff.mp hp).2

theorem disjoint_radarSectorPos_radarSectorNeg (w : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    {Ω : ℝ} (R : ℝ) (hΩ : 0 ≤ Real.cos Ω) :
    Disjoint (radarSectorPos w θ Ω R) (radarSectorNeg w θ Ω R) := by
  rw [Set.disjoint_left]; intro p hpos hneg
  rw [mem_radarSectorPos_iff] at hpos; rw [mem_radarSectorNeg_iff, neg_div] at hneg
  linarith [hpos.1, hneg.1]

theorem radarSector_indicator_sum_eq_zero_or_one {w : EuclideanSpace ℝ (Fin 2)} {θ Ω R : ℝ}
    (hΩ : 0 ≤ Real.cos Ω) (p : EuclideanSpace ℝ (Fin 2)) :
    (radarSectorPos w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) p +
        (radarSectorNeg w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) p = 0 ∨
      (radarSectorPos w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) p +
        (radarSectorNeg w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) p = 1 := by
  have hdisj := Set.disjoint_left.mp (disjoint_radarSectorPos_radarSectorNeg w θ R hΩ)
  by_cases hpos : p ∈ radarSectorPos w θ Ω R
  · simp [hpos, hdisj hpos]
  · by_cases hneg : p ∈ radarSectorNeg w θ Ω R <;> simp [hpos, hneg]

theorem radarSector_indicator_sum_eq_one_iff {w : EuclideanSpace ℝ (Fin 2)} {θ Ω R : ℝ}
    (hΩ : 0 ≤ Real.cos Ω) (p : EuclideanSpace ℝ (Fin 2)) :
    (radarSectorPos w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) p +
        (radarSectorNeg w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) p = 1 ↔
      p ∈ radarSectorPos w θ Ω R ∨ p ∈ radarSectorNeg w θ Ω R := by
  have hdisj := Set.disjoint_left.mp (disjoint_radarSectorPos_radarSectorNeg w θ R hΩ)
  by_cases hpos : p ∈ radarSectorPos w θ Ω R
  · simp [hpos, hdisj hpos]
  · by_cases hneg : p ∈ radarSectorNeg w θ Ω R <;> simp [hpos, hneg]

/-- The double-conic mutual interference region $\mathcal{DC}(r_0)$ (Equation (3)). -/
noncomputable def doubleConicRegion (r₀ θ Ω R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | ((radarSectorPos w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) (egoOrigin r₀) +
      (radarSectorNeg w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) (egoOrigin r₀)) *
    ((radarSectorPos (egoOrigin r₀) 0 Ω R).indicator (fun _ ↦ (1 : ℝ)) w +
      (radarSectorNeg (egoOrigin r₀) 0 Ω R).indicator (fun _ ↦ (1 : ℝ)) w) = 1}
theorem doubleConicRegion_def (r₀ θ Ω R : ℝ) :
    doubleConicRegion r₀ θ Ω R =
      {w | ((radarSectorPos w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) (egoOrigin r₀) +
          (radarSectorNeg w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) (egoOrigin r₀)) *
        ((radarSectorPos (egoOrigin r₀) 0 Ω R).indicator (fun _ ↦ (1 : ℝ)) w +
          (radarSectorNeg (egoOrigin r₀) 0 Ω R).indicator (fun _ ↦ (1 : ℝ)) w) = 1} := by
  rfl
@[simp, grind =] theorem mem_doubleConicRegion_iff {w : EuclideanSpace ℝ (Fin 2)} {r₀ θ Ω R : ℝ} :
    w ∈ doubleConicRegion r₀ θ Ω R ↔
      ((radarSectorPos w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) (egoOrigin r₀) +
        (radarSectorNeg w θ Ω R).indicator (fun _ ↦ (1 : ℝ)) (egoOrigin r₀)) *
      ((radarSectorPos (egoOrigin r₀) 0 Ω R).indicator (fun _ ↦ (1 : ℝ)) w +
        (radarSectorNeg (egoOrigin r₀) 0 Ω R).indicator (fun _ ↦ (1 : ℝ)) w) = 1 := by rfl

theorem mem_doubleConicRegion_iff_or {w : EuclideanSpace ℝ (Fin 2)} {r₀ θ Ω R : ℝ}
    (hΩ : 0 ≤ Real.cos Ω) :
    w ∈ doubleConicRegion r₀ θ Ω R ↔
      (egoOrigin r₀ ∈ radarSectorPos w θ Ω R ∨ egoOrigin r₀ ∈ radarSectorNeg w θ Ω R) ∧
      (w ∈ radarSectorPos (egoOrigin r₀) 0 Ω R ∨ w ∈ radarSectorNeg (egoOrigin r₀) 0 Ω R) := by
  rw [mem_doubleConicRegion_iff, ← radarSector_indicator_sum_eq_one_iff hΩ (egoOrigin r₀),
    ← radarSector_indicator_sum_eq_one_iff hΩ w]
  rcases radarSector_indicator_sum_eq_zero_or_one (w := w) (θ := θ) (R := R) hΩ (egoOrigin r₀)
    with h1 | h1
  · rw [h1]; norm_num
  · rcases radarSector_indicator_sum_eq_zero_or_one (w := egoOrigin r₀) (θ := 0) (R := R) hΩ w
      with h2 | h2 <;> · rw [h1, h2]; norm_num

/-- Every point in `doubleConicRegion r₀ θ Ω R` lies within distance $R$ of `egoOrigin r₀`. -/
theorem norm_sub_egoOrigin_le_of_mem_doubleConicRegion {w : EuclideanSpace ℝ (Fin 2)}
    {r₀ θ Ω R : ℝ} (hw : w ∈ doubleConicRegion r₀ θ Ω R) : ‖w - egoOrigin r₀‖ ≤ R := by
  by_cases hpos : w ∈ radarSectorPos (egoOrigin r₀) 0 Ω R
  · exact norm_sub_le_of_mem_radarSectorPos hpos
  · by_cases hneg : w ∈ radarSectorNeg (egoOrigin r₀) 0 Ω R
    · exact norm_sub_le_of_mem_radarSectorNeg hneg
    · rw [mem_doubleConicRegion_iff] at hw; simp [hpos, hneg] at hw

/-- Every point in `doubleConicRegion 0 θ Ω R` satisfies `‖w‖ ≤ R`. -/
theorem norm_le_of_mem_doubleConicRegion_zero {w : EuclideanSpace ℝ (Fin 2)} {θ Ω R : ℝ}
    (hw : w ∈ doubleConicRegion 0 θ Ω R) : ‖w‖ ≤ R := by
  simpa [egoOrigin_zero] using norm_sub_egoOrigin_le_of_mem_doubleConicRegion hw

private theorem measurableSet_sector_prod
    {f g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : Continuous f) (hg : Continuous g) (Ω R s : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ |
      Real.cos Ω < s * ⟪f p, g p⟫ / ‖f p‖ ∧ ‖f p‖ ≤ R} :=
  (measurableSet_lt measurable_const
    ((measurable_const.mul (hf.inner hg).measurable).div hf.norm.measurable)).inter
    (measurableSet_le hf.norm.measurable measurable_const)

private lemma indicator_one_mem_eq {α β : Type*} {S : Set α} {T : Set β} {x : α} {y : β}
    (h : x ∈ S ↔ y ∈ T) :
    S.indicator (fun _ ↦ (1 : ℝ)) x = T.indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.mp hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.mpr hx)]

/-- Joint Borel measurability of `(w, θ) ↦ w ∈ doubleConicRegion r₀ θ Ω R`. -/
theorem measurableSet_doubleConicRegion_prod (r₀ Ω R : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ∈ doubleConicRegion r₀ p.2 Ω R} := by
  let A₁ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | egoOrigin r₀ ∈ radarSectorPos p.1 p.2 Ω R}
  let A₂ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | egoOrigin r₀ ∈ radarSectorNeg p.1 p.2 Ω R}
  let B₁ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | p.1 ∈ radarSectorPos (egoOrigin r₀) 0 Ω R}
  let B₂ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | p.1 ∈ radarSectorNeg (egoOrigin r₀) 0 Ω R}
  have hfL : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ egoOrigin r₀ - p.1 :=
    continuous_const.sub continuous_fst
  have hgL : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ boresightVec p.2 :=
    continuous_boresightVec.comp continuous_snd
  have hfR : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 - egoOrigin r₀ :=
    continuous_fst.sub continuous_const
  have hA₁ : MeasurableSet A₁ := by
    convert measurableSet_sector_prod hfL hgL Ω R 1 using 2; simp [mem_radarSectorPos_iff]
  have hA₂ : MeasurableSet A₂ := by
    convert measurableSet_sector_prod hfL hgL Ω R (-1) using 2
    simp [mem_radarSectorNeg_iff, neg_div]
  have hB₁ : MeasurableSet B₁ := by
    convert measurableSet_sector_prod hfR (continuous_const (y := boresightVec 0)) Ω R 1 using 2
    simp [mem_radarSectorPos_iff]
  have hB₂ : MeasurableSet B₂ := by
    convert measurableSet_sector_prod hfR (continuous_const (y := boresightVec 0)) Ω R (-1)
      using 2
    simp [mem_radarSectorNeg_iff, neg_div]
  let F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦
    (A₁.indicator (fun _ ↦ (1 : ℝ)) p + A₂.indicator (fun _ ↦ (1 : ℝ)) p) *
      (B₁.indicator (fun _ ↦ (1 : ℝ)) p + B₂.indicator (fun _ ↦ (1 : ℝ)) p)
  have hF : Measurable F :=
    ((measurable_const.indicator hA₁).add (measurable_const.indicator hA₂)).mul
      ((measurable_const.indicator hB₁).add (measurable_const.indicator hB₂))
  have h1 (p : EuclideanSpace ℝ (Fin 2) × ℝ) :=
    indicator_one_mem_eq (by simp only [A₁, Set.mem_ofPred_eq] :
      egoOrigin r₀ ∈ radarSectorPos p.1 p.2 Ω R ↔ p ∈ A₁)
  have h2 (p : EuclideanSpace ℝ (Fin 2) × ℝ) :=
    indicator_one_mem_eq (by simp only [A₂, Set.mem_ofPred_eq] :
      egoOrigin r₀ ∈ radarSectorNeg p.1 p.2 Ω R ↔ p ∈ A₂)
  have h3 (p : EuclideanSpace ℝ (Fin 2) × ℝ) :=
    indicator_one_mem_eq (by simp only [B₁, Set.mem_ofPred_eq] :
      p.1 ∈ radarSectorPos (egoOrigin r₀) 0 Ω R ↔ p ∈ B₁)
  have h4 (p : EuclideanSpace ℝ (Fin 2) × ℝ) :=
    indicator_one_mem_eq (by simp only [B₂, Set.mem_ofPred_eq] :
      p.1 ∈ radarSectorNeg (egoOrigin r₀) 0 Ω R ↔ p ∈ B₂)
  have hset : {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ∈ doubleConicRegion r₀ p.2 Ω R} =
      F ⁻¹' {1} := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_doubleConicRegion_iff, Set.mem_preimage,
      Set.mem_singleton_iff, F, h1 p, h2 p, h3 p, h4 p]
  rw [hset]
  exact hF (measurableSet_singleton 1)

@[measurability] theorem measurableSet_doubleConicRegion (r₀ θ Ω R : ℝ) :
    MeasurableSet (doubleConicRegion r₀ θ Ω R) := by
  have hpre : doubleConicRegion r₀ θ Ω R = (fun w ↦ (w, θ)) ⁻¹'
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ∈ doubleConicRegion r₀ p.2 Ω R} := by
    ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hpre]
  exact (measurableSet_doubleConicRegion_prod r₀ Ω R).preimage
    (measurable_id.prodMk measurable_const)

/-- The thinned interfering radar set $\Phi_{\mathrm{I}} = \Phi_{\mathrm{P}_0} \cap
\mathcal{DC}(r_0)$ (Equation (2)). -/
noncomputable def interferingSet (Φ_P0 : Set (EuclideanSpace ℝ (Fin 2))) (r₀ θ Ω R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) := Φ_P0 ∩ doubleConicRegion r₀ θ Ω R
theorem interferingSet_def (Φ_P0 : Set (EuclideanSpace ℝ (Fin 2))) (r₀ θ Ω R : ℝ) :
    interferingSet Φ_P0 r₀ θ Ω R = Φ_P0 ∩ doubleConicRegion r₀ θ Ω R := by rfl
@[simp, grind =] theorem mem_interferingSet_iff {w : EuclideanSpace ℝ (Fin 2)}
    {Φ_P0 : Set (EuclideanSpace ℝ (Fin 2))} {r₀ θ Ω R : ℝ} :
    w ∈ interferingSet Φ_P0 r₀ θ Ω R ↔ w ∈ Φ_P0 ∧ w ∈ doubleConicRegion r₀ θ Ω R := by rfl
theorem interferingSet_subset (Φ_P0 : Set (EuclideanSpace ℝ (Fin 2))) (r₀ θ Ω R : ℝ) :
    interferingSet Φ_P0 r₀ θ Ω R ⊆ Φ_P0 := Set.inter_subset_left

/-! ### 3. Intersecting-Street Interference Distance Limits (Lemma 1 & Appendix A) -/

/-- Minimum distance $a = \frac{d \sin(\theta - \Omega/2)}{\sin(\Omega/2)}$ from intersection
$G$ to an interfering radar along an intersecting street at distance $d$. -/
noncomputable def minInterferenceDist (d θ Ω : ℝ) : ℝ :=
  d * Real.sin (θ - Ω / 2) / Real.sin (Ω / 2)
theorem minInterferenceDist_def (d θ Ω : ℝ) :
    minInterferenceDist d θ Ω = d * Real.sin (θ - Ω / 2) / Real.sin (Ω / 2) := by rfl
@[simp, grind =] theorem minInterferenceDist_apply (d θ Ω : ℝ) :
    minInterferenceDist d θ Ω = d * Real.sin (θ - Ω / 2) / Real.sin (Ω / 2) := by rfl

/-- Maximum distance $b = \frac{d \sin(\Omega/2)}{\sin(\theta - \Omega/2)}$ from intersection
$G$ to an interfering radar along an intersecting street at distance $d$. -/
noncomputable def maxInterferenceDist (d θ Ω : ℝ) : ℝ :=
  d * Real.sin (Ω / 2) / Real.sin (θ - Ω / 2)
theorem maxInterferenceDist_def (d θ Ω : ℝ) :
    maxInterferenceDist d θ Ω = d * Real.sin (Ω / 2) / Real.sin (θ - Ω / 2) := by rfl
@[simp, grind =] theorem maxInterferenceDist_apply (d θ Ω : ℝ) :
    maxInterferenceDist d θ Ω = d * Real.sin (Ω / 2) / Real.sin (θ - Ω / 2) := by rfl

/-- The apex angle $\psi_1 = \angle AOG = \theta - \Omega/2$ in $\triangle OAG$. -/
noncomputable def interferenceApexAngle (θ Ω : ℝ) : ℝ := θ - Ω / 2
theorem interferenceApexAngle_def (θ Ω : ℝ) : interferenceApexAngle θ Ω = θ - Ω / 2 := by rfl
@[simp, grind =] theorem interferenceApexAngle_apply (θ Ω : ℝ) :
    interferenceApexAngle θ Ω = θ - Ω / 2 := by rfl

theorem triangle_OAG_apexAngle_eq (θ Ω : ℝ) :
    Real.pi - Ω / 2 - (Real.pi - θ) = interferenceApexAngle θ Ω := by
  rw [interferenceApexAngle_apply]; ring

theorem mul_sin_eq_iff_eq_minInterferenceDist {a d θ Ω : ℝ} (hΩ : Real.sin (Ω / 2) ≠ 0) :
    a * Real.sin (Ω / 2) = d * Real.sin (θ - Ω / 2) ↔ a = minInterferenceDist d θ Ω := by
  rw [minInterferenceDist_apply]; exact ⟨eq_div_of_mul_eq hΩ, fun h ↦ by rw [h,
    div_mul_cancel₀ _ hΩ]⟩

theorem lawOfSines_minInterferenceDist_iff {a d θ Ω : ℝ}
    (hΩ : Real.sin (Ω / 2) ≠ 0) (hψ : Real.sin (θ - Ω / 2) ≠ 0) :
    a / Real.sin (θ - Ω / 2) = d / Real.sin (Ω / 2) ↔ a = minInterferenceDist d θ Ω := by
  rw [div_eq_div_iff hψ hΩ, mul_sin_eq_iff_eq_minInterferenceDist hΩ]

theorem mul_sin_eq_iff_eq_maxInterferenceDist {b d θ Ω : ℝ} (hψ : Real.sin (θ - Ω / 2) ≠ 0) :
    b * Real.sin (θ - Ω / 2) = d * Real.sin (Ω / 2) ↔ b = maxInterferenceDist d θ Ω := by
  rw [maxInterferenceDist_apply]; exact ⟨eq_div_of_mul_eq hψ, fun h ↦ by rw [h,
    div_mul_cancel₀ _ hψ]⟩

theorem lawOfSines_maxInterferenceDist_iff {b d θ Ω : ℝ}
    (hψ : Real.sin (θ - Ω / 2) ≠ 0) (hΩ : Real.sin (Ω / 2) ≠ 0) :
    b / Real.sin (Ω / 2) = d / Real.sin (θ - Ω / 2) ↔ b = maxInterferenceDist d θ Ω := by
  rw [div_eq_div_iff hΩ hψ, mul_sin_eq_iff_eq_maxInterferenceDist hψ]

theorem minInterferenceDist_mul_maxInterferenceDist {d θ Ω : ℝ}
    (hΩ : Real.sin (Ω / 2) ≠ 0) (hψ : Real.sin (θ - Ω / 2) ≠ 0) :
    minInterferenceDist d θ Ω * maxInterferenceDist d θ Ω = d ^ 2 := by
  rw [minInterferenceDist_apply, maxInterferenceDist_apply]
  calc
    d * Real.sin (θ - Ω / 2) / Real.sin (Ω / 2) * (d * Real.sin (Ω / 2) / Real.sin (θ - Ω / 2))
      = d ^ 2 * (Real.sin (θ - Ω / 2) / Real.sin (θ - Ω / 2)) *
          (Real.sin (Ω / 2) / Real.sin (Ω / 2)) := by ring
    _ = d ^ 2 := by rw [div_self hψ, div_self hΩ, mul_one, mul_one]

theorem sin_apexAngle_pos_and_lt_sin_half_beamwidth {θ Ω : ℝ}
    (hΩ_pi : Ω ≤ Real.pi / 2) (hθ_low : Ω / 2 < θ) (hθ_high : θ < Ω) :
    0 < Real.sin (θ - Ω / 2) ∧ Real.sin (θ - Ω / 2) < Real.sin (Ω / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)⟩

theorem active_interference_dist_chain {d θ Ω : ℝ}
    (hd : 0 < d) (hΩ_pi : Ω ≤ Real.pi / 2) (hθ_low : Ω / 2 < θ) (hθ_high : θ < Ω) :
    0 < minInterferenceDist d θ Ω ∧ minInterferenceDist d θ Ω < d ∧
      d < maxInterferenceDist d θ Ω ∧ minInterferenceDist d θ Ω < maxInterferenceDist d θ Ω := by
  obtain ⟨hsin_ψ, hlt⟩ := sin_apexAngle_pos_and_lt_sin_half_beamwidth hΩ_pi hθ_low hθ_high
  have hsin_Ω : 0 < Real.sin (Ω / 2) := lt_trans hsin_ψ hlt
  have hpos : 0 < minInterferenceDist d θ Ω := by rw [minInterferenceDist_apply]; positivity
  have hmin_lt_d : minInterferenceDist d θ Ω < d := by
    rw [minInterferenceDist_apply, div_lt_iff₀ hsin_Ω]; exact mul_lt_mul_of_pos_left hlt hd
  have hd_lt_max : d < maxInterferenceDist d θ Ω := by
    rw [maxInterferenceDist_apply, lt_div_iff₀ hsin_ψ]; exact mul_lt_mul_of_pos_left hlt hd
  exact ⟨hpos, hmin_lt_d, hd_lt_max, lt_trans hmin_lt_d hd_lt_max⟩

/-! ### 4. Angular Domain Characterization and Discrepancy Analysis on $0 < \theta \le \pi/2$ -/

theorem sin_half_beamwidth_lt_sin_apexAngle_of_beamwidth_lt {θ Ω : ℝ}
    (hΩ₀ : 0 < Ω) (hθ_low : Ω < θ) (hθ_high : θ ≤ Real.pi / 2) :
    0 < Real.sin (Ω / 2) ∧ Real.sin (Ω / 2) < Real.sin (θ - Ω / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)⟩

theorem maxInterferenceDist_lt_minInterferenceDist_of_beamwidth_lt {d θ Ω : ℝ}
    (hd : 0 < d) (hΩ₀ : 0 < Ω) (hθ_low : Ω < θ) (hθ_high : θ ≤ Real.pi / 2) :
    0 < maxInterferenceDist d θ Ω ∧ maxInterferenceDist d θ Ω < d ∧
      d < minInterferenceDist d θ Ω ∧ maxInterferenceDist d θ Ω < minInterferenceDist d θ Ω := by
  obtain ⟨hsin_Ω, hlt⟩ := sin_half_beamwidth_lt_sin_apexAngle_of_beamwidth_lt hΩ₀ hθ_low hθ_high
  have hsin_ψ : 0 < Real.sin (θ - Ω / 2) := lt_trans hsin_Ω hlt
  have hpos : 0 < maxInterferenceDist d θ Ω := by rw [maxInterferenceDist_apply]; positivity
  have hmax_lt_d : maxInterferenceDist d θ Ω < d := by
    rw [maxInterferenceDist_apply, div_lt_iff₀ hsin_ψ]; exact mul_lt_mul_of_pos_left hlt hd
  have hd_lt_min : d < minInterferenceDist d θ Ω := by
    rw [minInterferenceDist_apply, lt_div_iff₀ hsin_Ω]; exact mul_lt_mul_of_pos_left hlt hd
  exact ⟨hpos, hmax_lt_d, hd_lt_min, lt_trans hmax_lt_d hd_lt_min⟩

theorem minInterferenceDist_neg_and_maxInterferenceDist_neg_of_lt_half_beamwidth {d θ Ω : ℝ}
    (hd : 0 < d) (hΩ_pi : Ω ≤ Real.pi) (hθ₀ : 0 < θ) (hθ_half : θ < Ω / 2) :
    minInterferenceDist d θ Ω < 0 ∧ maxInterferenceDist d θ Ω < 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_Ω : 0 < Real.sin (Ω / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_ψ : Real.sin (θ - Ω / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  exact ⟨div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd hsin_ψ) hsin_Ω,
    div_neg_of_pos_of_neg (mul_pos hd hsin_Ω) hsin_ψ⟩

theorem pos_and_minInterferenceDist_lt_maxInterferenceDist_iff {d θ Ω : ℝ}
    (hd : 0 < d) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2)
    (hθ₀ : 0 < θ) (hθ_pi : θ ≤ Real.pi / 2) :
    (0 < minInterferenceDist d θ Ω ∧ minInterferenceDist d θ Ω < maxInterferenceDist d θ Ω) ↔
      (Ω / 2 < θ ∧ θ < Ω) := by
  constructor
  · rintro ⟨hpos, hlt⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsin_Ω : 0 < Real.sin (Ω / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hlow : Ω / 2 < θ := by
      by_contra! hle
      have hsin_nonpos : Real.sin (θ - Ω / 2) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      have hmin_nonpos : minInterferenceDist d θ Ω ≤ 0 := by
        rw [minInterferenceDist_apply]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hd.le hsin_nonpos) hsin_Ω.le
      linarith
    have hhigh : θ < Ω := by
      by_contra! hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · have heq : minInterferenceDist d Ω Ω = maxInterferenceDist d Ω Ω := by
          rw [minInterferenceDist_apply, maxInterferenceDist_apply]; ring_nf
        linarith
      · exact absurd hlt (not_lt_of_gt
          (maxInterferenceDist_lt_minInterferenceDist_of_beamwidth_lt hd hΩ₀ hgt hθ_pi).2.2.2)
    exact ⟨hlow, hhigh⟩
  · rintro ⟨hlow, hhigh⟩
    have hchain := active_interference_dist_chain hd hΩ_pi.le hlow hhigh
    exact ⟨hchain.1, hchain.2.2.2⟩

theorem benchmark_counterexample_lemma1_order :
    0 < (15 : ℝ) ∧ 0 < Real.pi / 18 ∧ Real.pi / 18 < Real.pi / 2 ∧
      0 < Real.pi / 4 ∧ Real.pi / 4 ≤ Real.pi / 2 ∧
      maxInterferenceDist 15 (Real.pi / 4) (Real.pi / 18) <
        minInterferenceDist 15 (Real.pi / 4) (Real.pi / 18) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by norm_num, by linarith, by linarith, by linarith, by linarith,
    (maxInterferenceDist_lt_minInterferenceDist_of_beamwidth_lt
      (by norm_num) (by linarith) (by linarith) (by linarith)).2.2.2⟩

theorem benchmark_counterexample_lemma1_neg :
    0 < (15 : ℝ) ∧ 0 < Real.pi / 3 ∧ Real.pi / 3 < Real.pi / 2 ∧
      0 < Real.pi / 12 ∧ Real.pi / 12 ≤ Real.pi / 2 ∧
      minInterferenceDist 15 (Real.pi / 12) (Real.pi / 3) < 0 ∧
      maxInterferenceDist 15 (Real.pi / 12) (Real.pi / 3) < 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by norm_num, by linarith, by linarith, by linarith, by linarith,
    minInterferenceDist_neg_and_maxInterferenceDist_neg_of_lt_half_beamwidth
      (by norm_num) (by linarith) (by linarith) (by linarith)⟩

/-- Explicit refutation of the unrestricted `0 < θ ≤ π / 2` ordering in Lemma 1
(`\label{le:lemma1}`, `main.tex:243`, `arXiv:2411.18252v2`): for `d = 15`, `Ω = π / 18`, and
`θ = π / 4 ∈ (0, π / 2]`, the claimed lower bound `a = minInterferenceDist d θ Ω` exceeds the
claimed upper bound `b = maxInterferenceDist d θ Ω`. -/
theorem lemma1_unrestricted_counterexample :
    ¬ (∀ d θ Ω : ℝ, 0 < d → 0 < Ω → Ω < Real.pi / 2 → 0 < θ → θ ≤ Real.pi / 2 →
      0 < minInterferenceDist d θ Ω ∧
        minInterferenceDist d θ Ω < maxInterferenceDist d θ Ω) := by
  intro h
  have hbm := benchmark_counterexample_lemma1_order
  have hord := (h 15 (Real.pi / 4) (Real.pi / 18)
    hbm.1 hbm.2.1 hbm.2.2.1 hbm.2.2.2.1 hbm.2.2.2.2.1).2
  linarith [hbm.2.2.2.2.2]

/-! ### 5. Geometric Bridge Between Definition 1 and Lemma 1 -/

private lemma sector_cosine_quad_factor (u v θ Ω_half : ℝ) :
    (u + v * Real.cos θ) ^ 2 - (u ^ 2 + v ^ 2 + 2 * u * v * Real.cos θ) * Real.cos Ω_half ^ 2 =
      (u * Real.sin Ω_half - v * Real.sin (θ - Ω_half)) *
        (u * Real.sin Ω_half + v * Real.sin (θ + Ω_half)) := by
  rw [Real.sin_sub, Real.sin_add]
  have h1 := Real.cos_sq_add_sin_sq θ
  have h2 := Real.cos_sq_add_sin_sq Ω_half
  linear_combination -(u + v * Real.cos θ) ^ 2 * h2 + v ^ 2 * Real.cos Ω_half ^ 2 * h1

private lemma sector_cos_gt_div_iff {u v θ Ω_half : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hΩ₀ : 0 < Ω_half) (hθ_low : Ω_half < θ) (hθ_high : θ < 2 * Ω_half)
    (hΩ_pi : 2 * Ω_half ≤ Real.pi / 2) :
    Real.cos Ω_half < (u + v * Real.cos θ) / intersectingStreetDist u v θ ↔
      v * Real.sin (θ - Ω_half) < u * Real.sin Ω_half := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsinΩ : 0 < Real.sin Ω_half := Real.sin_pos_of_pos_of_lt_pi hΩ₀ (by linarith)
  have hcosΩ : 0 < Real.cos Ω_half := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_sum : 0 < Real.sin (θ + Ω_half) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hdist : 0 < intersectingStreetDist u v θ :=
    intersectingStreetDist_pos_of_pos_of_sin_ne_zero v hu hsinθ.ne'
  have hdot_pos : 0 < u + v * Real.cos θ := by positivity
  have hprod_pos : 0 < u * Real.sin Ω_half + v * Real.sin (θ + Ω_half) := by positivity
  rw [lt_div_iff₀ hdist, ← sq_lt_sq₀ (mul_nonneg hcosΩ.le hdist.le) hdot_pos.le,
    mul_pow, intersectingStreetDist_sq, intersectingStreetDistSq_apply, ← sub_pos]
  have heq : (u + v * Real.cos θ) ^ 2 -
      Real.cos Ω_half ^ 2 * (u ^ 2 + v ^ 2 + 2 * u * v * Real.cos θ) =
      (u * Real.sin Ω_half - v * Real.sin (θ - Ω_half)) *
        (u * Real.sin Ω_half + v * Real.sin (θ + Ω_half)) := by
    have hfac := sector_cosine_quad_factor u v θ Ω_half; linarith [hfac]
  rw [heq, mul_pos_iff_of_pos_right hprod_pos, sub_pos]

private lemma inner_planarLineParam_boresightVec_zero (r z θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    ⟪planarLineParam θ r (r * Real.cos θ / Real.sin θ + z), boresightVec 0⟫ =
      r / Real.sin θ + z * Real.cos θ := by
  rw [planarLineParam_intersecting r z hθ, boresightVec_zero,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp

/-- Exact equivalence between `0 ∈ radarSectorNeg w θ Ω_half R` along `planarLineParam` and
`minInterferenceDist (r / sin θ) θ (2 * Ω_half) < z ∧ intersectingStreetDist (r / sin θ) z θ ≤ R`.
-/
theorem mem_radarSectorNeg_zero_planarLineParam_iff {r θ Ω_half R z : ℝ}
    (hΩ₀ : 0 < Ω_half) (hθ_low : Ω_half < θ) (hθ_high : θ < 2 * Ω_half)
    (hΩ_pi : 2 * Ω_half ≤ Real.pi / 2) (hr : 0 < r) (hz : 0 < z) :
    0 ∈ radarSectorNeg (planarLineParam θ r (r * Real.cos θ / Real.sin θ + z)) θ Ω_half R ↔
      minInterferenceDist (r / Real.sin θ) θ (2 * Ω_half) < z ∧
        intersectingStreetDist (r / Real.sin θ) z θ ≤ R := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsinΩ : 0 < Real.sin Ω_half := Real.sin_pos_of_pos_of_lt_pi hΩ₀ (by linarith)
  set d : ℝ := r / Real.sin θ
  set w := planarLineParam θ r (r * Real.cos θ / Real.sin θ + z)
  have hd : 0 < d := div_pos hr hsinθ
  have hnorm : ‖0 - w‖ = intersectingStreetDist d z θ := by
    rw [zero_sub, norm_neg]; exact norm_planarLineParam_intersecting r z hsinθ.ne'
  have hsymm : intersectingStreetDist d z θ = intersectingStreetDist z d θ := by
    rw [intersectingStreetDist_apply, intersectingStreetDist_apply]
    congr 1; simp only [intersectingStreetDistSq_apply]; ring
  have hdot : -⟪0 - w, boresightVec θ⟫ = z + d * Real.cos θ := by
    rw [zero_sub, inner_neg_left, neg_neg, real_inner_comm, inner_boresightVec_planarLineParam]
    simp only [d]; ring
  rw [mem_radarSectorNeg_iff, hdot, hnorm]
  refine and_congr ?_ Iff.rfl
  rw [hsymm, sector_cos_gt_div_iff hz hd hΩ₀ hθ_low hθ_high hΩ_pi, minInterferenceDist_apply]
  have hhalf : 2 * Ω_half / 2 = Ω_half := by ring
  rw [hhalf, div_lt_iff₀ hsinΩ, mul_comm]

/-- Exact equivalence between `w ∈ radarSectorPos 0 0 Ω_half R` along `planarLineParam` and
`z < maxInterferenceDist (r / sin θ) θ (2 * Ω_half) ∧ intersectingStreetDist (r / sin θ) z θ ≤ R`.
-/
theorem mem_ego_radarSectorPos_planarLineParam_iff {r θ Ω_half R z : ℝ}
    (hΩ₀ : 0 < Ω_half) (hθ_low : Ω_half < θ) (hθ_high : θ < 2 * Ω_half)
    (hΩ_pi : 2 * Ω_half ≤ Real.pi / 2) (hr : 0 < r) (hz : 0 < z) :
    planarLineParam θ r (r * Real.cos θ / Real.sin θ + z) ∈ radarSectorPos 0 0 Ω_half R ↔
      z < maxInterferenceDist (r / Real.sin θ) θ (2 * Ω_half) ∧
        intersectingStreetDist (r / Real.sin θ) z θ ≤ R := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_diff : 0 < Real.sin (θ - Ω_half) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set d : ℝ := r / Real.sin θ
  set w := planarLineParam θ r (r * Real.cos θ / Real.sin θ + z)
  have hd : 0 < d := div_pos hr hsinθ
  have hnorm : ‖w - 0‖ = intersectingStreetDist d z θ := by
    rw [sub_zero]; exact norm_planarLineParam_intersecting r z hsinθ.ne'
  have hdot : ⟪w - 0, boresightVec 0⟫ = d + z * Real.cos θ := by
    rw [sub_zero]; exact inner_planarLineParam_boresightVec_zero r z θ hsinθ.ne'
  rw [mem_radarSectorPos_iff, hdot, hnorm]
  refine and_congr ?_ Iff.rfl
  rw [sector_cos_gt_div_iff hd hz hΩ₀ hθ_low hθ_high hΩ_pi, maxInterferenceDist_apply]
  have hhalf : 2 * Ω_half / 2 = Ω_half := by ring
  rw [hhalf, lt_div_iff₀ hsin_diff]

/-- Exact bridge between `doubleConicRegion 0 θ Ω_half R` along `planarLineParam` and the
Lemma 1 interval `(minInterferenceDist, maxInterferenceDist)` with range bound `w ≤ R`. -/
theorem mem_doubleConicRegion_zero_planarLineParam_iff {r θ Ω_half R z : ℝ}
    (hΩ₀ : 0 < Ω_half) (hθ_low : Ω_half < θ) (hθ_high : θ < 2 * Ω_half)
    (hΩ_pi : 2 * Ω_half ≤ Real.pi / 2) (hr : 0 < r) (hz : 0 < z) :
    planarLineParam θ r (r * Real.cos θ / Real.sin θ + z) ∈ doubleConicRegion 0 θ Ω_half R ↔
      minInterferenceDist (r / Real.sin θ) θ (2 * Ω_half) < z ∧
        z < maxInterferenceDist (r / Real.sin θ) θ (2 * Ω_half) ∧
        intersectingStreetDist (r / Real.sin θ) z θ ≤ R := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosΩ : 0 < Real.cos Ω_half := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set w := planarLineParam θ r (r * Real.cos θ / Real.sin θ + z)
  have hnot_pos : 0 ∉ radarSectorPos w θ Ω_half R := by
    intro hmem; rw [mem_radarSectorPos_iff] at hmem
    have hdot : ⟪0 - w, boresightVec θ⟫ = -(r * Real.cos θ / Real.sin θ + z) := by
      rw [zero_sub, inner_neg_left, real_inner_comm, inner_boresightVec_planarLineParam]
    have hpos_val : 0 < r * Real.cos θ / Real.sin θ + z := by positivity
    have hdiv : ⟪0 - w, boresightVec θ⟫ / ‖0 - w‖ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hdot]) (norm_nonneg _)
    linarith [hmem.1]
  have hnot_neg : w ∉ radarSectorNeg 0 0 Ω_half R := by
    intro hmem; rw [mem_radarSectorNeg_iff] at hmem
    have hdot : -⟪w - 0, boresightVec 0⟫ = -(r / Real.sin θ + z * Real.cos θ) := by
      rw [sub_zero, inner_planarLineParam_boresightVec_zero r z θ hsinθ.ne']
    have hpos_val : 0 < r / Real.sin θ + z * Real.cos θ := by positivity
    have hdiv : -⟪w - 0, boresightVec 0⟫ / ‖w - 0‖ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hdot]) (norm_nonneg _)
    linarith [hmem.1]
  rw [mem_doubleConicRegion_iff_or hcosΩ.le, egoOrigin_zero]
  simp only [hnot_pos, false_or, hnot_neg, or_false]
  rw [mem_radarSectorNeg_zero_planarLineParam_iff hΩ₀ hθ_low hθ_high hΩ_pi hr hz,
    mem_ego_radarSectorPos_planarLineParam_iff hΩ₀ hθ_low hθ_high hΩ_pi hr hz]
  tauto

end Papers.arxiv_2411_18252

end
