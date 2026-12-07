module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum J. R. Murphy-Barltrop, Reetam
   Majumder, Jordan Richards, "Deep Learning of Multivariate Extremes via a Geometric
   Representation", arXiv:2406.19936, https://arxiv.org/abs/2406.19936. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.AngularDependence
public import Papers.arxiv_2406_19936.AngularRadial
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace


/-!
# Extended Angular Dependence Function and Boundary Link

Formalization of Section 2.4 (Propositions 2.5, repaired 2.6, 2.7, 2.8, Corollary 2.3, Remarks 3
and 4) and Appendices B.5–B.8 of Murphy-Barltrop, Majumder, and Richards (2024), *Deep Learning of
Multivariate Extremes via a Geometric Representation* (`arXiv:2406.19936v2`).

## Main declarations

* `Papers.«arxiv-2406.19936».signCoord`,
  `Papers.«arxiv-2406.19936».IsSignVector`,
  `Papers.«arxiv-2406.19936».signVec`,
  `Papers.«arxiv-2406.19936».signScale`,
  `Papers.«arxiv-2406.19936».prop_trans_gauge`,
  `Papers.«arxiv-2406.19936».orthantSphere`,
  `Papers.«arxiv-2406.19936».remark_trans_gauge_orthants`:
  orthant sign reflections, gauge invariance under sign scaling (Proposition 2.5), and the
  sphere orthant partition identity for unit-level sets (Remark 3).
* `Papers.«arxiv-2406.19936».axisSet`,
  `Papers.«arxiv-2406.19936».nonAxisSphere`,
  `Papers.«arxiv-2406.19936».HasExtendedADF`:
  axis exclusion set $\mathcal{A}$ and extended angular dependence model on
  $\mathcal{S}^{d-1} \setminus \mathcal{A}$.
* `Papers.«arxiv-2406.19936».prop_wads_tawn_exp_laplace_sandwich`,
  `Papers.«arxiv-2406.19936».prop_wads_tawn_exp_laplace_log_tendsto`,
  `Papers.«arxiv-2406.19936».prop_wads_tawn_exp_laplace_diagonal`,
  `Papers.«arxiv-2406.19936».prop_wads_tawn_exp_laplace_iff_rayShift`:
  sharp repaired forms of Proposition 2.6 relating exponential-margin and Laplace-margin angular
  dependence representations.
* `Papers.«arxiv-2406.19936».prop_extended_ADF`,
  `Papers.«arxiv-2406.19936».prop_extended_ADF_at_diagonal`,
  `Papers.«arxiv-2406.19936».prop_extended_ADF_of_exp_diagonal`,
  `Papers.«arxiv-2406.19936».prop_extended_ADF_of_exp_rayShift`,
  `Papers.«arxiv-2406.19936».remark_extended_ADF_axis_discont`:
  existence of the extended ADF from orthant-reflected models (Proposition 2.7) and axis
  collapse / jump discontinuity example (Remark 4).
* `Papers.«arxiv-2406.19936».extOrthantCone`,
  `Papers.«arxiv-2406.19936».extRayScaleCoeff`,
  `Papers.«arxiv-2406.19936».prop_extended_ADF_boundary_link`,
  `Papers.«arxiv-2406.19936».prop_extended_ADF_boundary_link_of_exp_gauge`,
  `Papers.«arxiv-2406.19936».corol_gauge_adf_bound`:
  extended Nolde–Wadsworth boundary link (Proposition 2.8) and gauge–ADF inequalities
  $\|w\|_\infty \le \Lambda(w) \le g(w)$ on $\mathcal{S}^{d-1} \setminus \mathcal{A}$
  (Corollary 2.3).

## Source correspondence

`main_JASA.tex` (`arXiv:2406.19936v2`, Section 2.4
`\label{sec:extended_ADF}`):
- Proposition 2.5 (`\label{prop:trans_gauge}`), Remark 3: `signCoord`, `IsSignVector`, `signVec`,
  `signScale`, `prop_trans_gauge`, `orthantSphere`, `remark_trans_gauge_orthants`.
- Proposition 2.6 (`\label{prop:wads_tawn_exp_laplace}`, Appendix B.5
  `\label{proof:prop:wads_tawn_exp_laplace}`):
  `prop_wads_tawn_exp_laplace_sandwich`, `prop_wads_tawn_exp_laplace_log_tendsto`,
  `prop_wads_tawn_exp_laplace_diagonal`, `prop_wads_tawn_exp_laplace_iff_rayShift`.
- Equation `\label{eqn:wads_tawn_laplace}`, Proposition 2.7 (`\label{prop:extended_ADF}`,
  Appendix B.6 `\label{proof:prop:extended_ADF}`), Remark 4 (`\label{remark:discont}`): `axisSet`,
  `nonAxisSphere`, `HasExtendedADF`, `prop_extended_ADF`, `prop_extended_ADF_at_diagonal`,
  `prop_extended_ADF_of_exp_diagonal`, `prop_extended_ADF_of_exp_rayShift`,
  `remark_extended_ADF_axis_discont`.
- Proposition 2.8 (`\label{prop:extended_ADF_boundary_link}`, Appendix B.7
  `\label{proof:prop:extended_ADF_boundary_link}`), Corollary 2.3 (`\label{corol:gauge_adf_bound}`,
  Appendix B.8 `\label{proof:corol:gauge_adf_bound}`): `extOrthantCone`, `extRayScaleCoeff`,
  `prop_extended_ADF_boundary_link`, `prop_extended_ADF_boundary_link_of_exp_gauge`,
  `corol_gauge_adf_bound`.

## Formalization notes

Proposition 2.6 (`\label{prop:wads_tawn_exp_laplace}`) omits the factor $2^{-\sum_i 1}$ / ray-shift
ratio induced by the translation $X_{E,i} > w_i u \iff X_i > w_i u - \log 2$ (unless $w$ is on the
main diagonal with constant $2^{-d}$ absorbed into $L$, or $X_E$ satisfies asymptotic ray-shift
invariance). Counterexamples on genuine probability spaces are proved in
`Papers/arxiv-2406.19936/ErrataCounterexamples.lean`, and sharp repaired forms are proved here; see
`README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2406_19936

/-! ### Orthant Sign Reflections and Proposition 2.5 -/

section SignReflections

/-- Coordinate sign function `ε(x) = 1` for `x ≥ 0` and `-1` for `x < 0`. -/
def signCoord (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
theorem signCoord_def (x : ℝ) : signCoord x = if 0 ≤ x then 1 else -1 := rfl
@[simp] theorem signCoord_of_nonneg {x : ℝ} (hx : 0 ≤ x) : signCoord x = 1 := by
  simp [signCoord, hx]
@[simp] theorem signCoord_of_neg {x : ℝ} (hx : x < 0) : signCoord x = -1 := by
  simp [signCoord, hx.not_ge]
@[simp] theorem signCoord_sq (x : ℝ) : signCoord x ^ 2 = 1 := by
  by_cases hx : 0 ≤ x <;> simp [signCoord, hx]
@[simp] theorem abs_signCoord (x : ℝ) : |signCoord x| = 1 := by
  by_cases hx : 0 ≤ x <;> simp [signCoord, hx]
theorem signCoord_ne_zero (x : ℝ) : signCoord x ≠ 0 := by
  by_cases hx : 0 ≤ x <;> simp [signCoord, hx]
@[simp] theorem signCoord_mul_self (x : ℝ) : signCoord x * signCoord x = 1 := by
  by_cases hx : 0 ≤ x <;> simp [signCoord, hx]
@[simp] theorem signCoord_mul_eq_abs (x : ℝ) : signCoord x * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [signCoord_of_nonneg hx, abs_of_nonneg hx]
  · simp [signCoord_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge hx)]
theorem signCoord_mul_nonneg (x : ℝ) : 0 ≤ signCoord x * x := by
  rw [signCoord_mul_eq_abs]; exact abs_nonneg x

/-- Predicate characterizing sign vectors `c ∈ {-1, 1}^d`. -/
def IsSignVector {d : ℕ} (c : Fin d → ℝ) : Prop := ∀ i : Fin d, c i = 1 ∨ c i = -1
theorem isSignVector_iff {d : ℕ} {c : Fin d → ℝ} :
    IsSignVector c ↔ ∀ i : Fin d, c i = 1 ∨ c i = -1 := Iff.rfl
theorem IsSignVector.sq {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c) (i : Fin d) :
    c i ^ 2 = 1 := by rcases hc i with h | h <;> simp [h]
theorem IsSignVector.abs {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c) (i : Fin d) :
    |c i| = 1 := by rcases hc i with h | h <;> simp [h]
theorem IsSignVector.ne_zero {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c) (i : Fin d) :
    c i ≠ 0 := by rcases hc i with h | h <;> simp [h]
theorem IsSignVector.mul_self {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c) (i : Fin d) :
    c i * c i = 1 := by rcases hc i with h | h <;> simp [h]

/-- Orthant sign vector associated to `w : EuclideanSpace ℝ (Fin d)`. -/
def signVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ := fun i ↦ signCoord (w i)
@[simp] theorem signVec_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    signVec w i = signCoord (w i) := rfl
theorem isSignVector_signVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    IsSignVector (signVec w) := fun i ↦ by
  by_cases hi : 0 ≤ w i
  · exact Or.inl (signCoord_of_nonneg hi)
  · exact Or.inr (signCoord_of_neg (lt_of_not_ge hi))

/-- Diagonal reflection `x ↦ (c₁ x₁, ..., c_d x_d)` as an involutive linear isometry
equivalence on `EuclideanSpace ℝ (Fin d)`. -/
def signScale {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i ↦ c i * x i)
  invFun x := WithLp.toLp 2 (fun i ↦ c i * x i)
  left_inv x := by ext i; simp [← mul_assoc, hc.mul_self i]
  right_inv x := by ext i; simp [← mul_assoc, hc.mul_self i]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ c i * x i)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hc.abs i, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `signScale`. -/
@[simp] theorem signScale_apply {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : signScale hc x i = c i * x i := rfl

/-- `signScale` is self-inverse. -/
@[simp] theorem signScale_symm {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c) :
    (signScale hc).symm = signScale hc := rfl

/-- `signScale` is an involution. -/
@[simp] theorem signScale_involutive {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c)
    (x : EuclideanSpace ℝ (Fin d)) : signScale hc (signScale hc x) = x :=
  (signScale hc).left_inv x

/-- `signScale` preserves membership in the unit sphere. -/
theorem signScale_mem_sphere_iff {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c)
    {w : EuclideanSpace ℝ (Fin d)} :
    signScale hc w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↔
      w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [Metric.mem_sphere, Metric.mem_sphere, dist_zero_right, dist_zero_right,
    LinearIsometryEquiv.norm_map]

/-- `signScale` preserves the $\ell^\infty$ sup-norm. -/
@[simp] theorem linftyNorm_signScale {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c)
    (x : EuclideanSpace ℝ (Fin d)) : linftyNorm (signScale hc x) = linftyNorm x := by
  refine le_antisymm ?_ ?_
  · rw [linftyNorm_le_iff (linftyNorm_nonneg x)]; intro i
    rw [signScale_apply, abs_mul, hc.abs i, one_mul]; exact abs_apply_le_linftyNorm x i
  · rw [linftyNorm_le_iff (linftyNorm_nonneg (signScale hc x))]; intro i
    have h := abs_apply_le_linftyNorm (signScale hc x) i
    rwa [signScale_apply, abs_mul, hc.abs i, one_mul] at h

/-- Reflecting `w` by `signVec w` makes every coordinate nonnegative. -/
theorem signScale_signVec_nonneg {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ signScale (isSignVector_signVec w) w i := by
  rw [signScale_apply, signVec_apply, signCoord_mul_eq_abs]; exact abs_nonneg (w i)

/-- Reflecting a unit-sphere vector with all nonzero coordinates by `signVec w` lands in
`positiveUnitSphere d`. -/
theorem signScale_signVec_mem_positiveUnitSphere {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hw_nz : ∀ i : Fin d, w i ≠ 0) :
    signScale (isSignVector_signVec w) w ∈ positiveUnitSphere d := by
  refine ⟨(signScale_mem_sphere_iff (isSignVector_signVec w)).mpr hw, fun i ↦ ?_⟩
  rw [signScale_apply, signVec_apply, signCoord_mul_eq_abs]; exact abs_pos.mpr (hw_nz i)

/-- Measure pushforward under `signScale`: if `X` has density `f` with respect to `volume`, then
`signScale hc ∘ X` has density `f ∘ signScale hc` with respect to `volume`. -/
theorem map_signScale_withDensity {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hX : AEMeasurable X P)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {c : Fin d → ℝ} (hc : IsSignVector c) :
    P.map (fun ω ↦ signScale hc (X ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((f ∘ signScale hc) x)) := by
  let T := signScale hc
  have hT_meas : Measurable (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    T.continuous.measurable
  rw [show (fun ω ↦ T (X ω)) = T ∘ X by rfl,
    ← AEMeasurable.map_map_of_aemeasurable hT_meas.aemeasurable hX, hmap]
  ext s hs
  rw [Measure.map_apply hT_meas hs, withDensity_apply _ (hT_meas hs), withDensity_apply _ hs]
  refine Eq.trans ?_ (T.measurePreserving.setLIntegral_comp_preimage_emb
    T.toMeasurableEquiv.measurableEmbedding (fun y ↦ ENNReal.ofReal ((f ∘ T) y)) s)
  congr 1; ext x; simp [T]

/-- Gauge convergence is preserved under composition with `signScale`. -/
theorem hasGaugeConvergence_comp_signScale {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasGaugeConvergence f g) {c : Fin d → ℝ} (hc : IsSignVector c) :
    HasGaugeConvergence (f ∘ signScale hc) (g ∘ signScale hc) where
  continuous_gauge := hg.continuous_gauge.comp (signScale hc).continuous
  nonneg_gauge x := hg.nonneg_gauge (signScale hc x)
  smul_pos_gauge _ hr x := by
    simp only [Function.comp_apply, map_smul]; exact hg.smul_pos_gauge hr (signScale hc x)
  eventually_pos := hg.eventually_pos.mono fun t ht w hw ↦ by
    simp only [Function.comp_apply, map_smul]
    exact ht (signScale hc w) ((signScale_mem_sphere_iff hc).mpr hw)
  tendstoUniformlyOn_sphere := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine (Metric.tendstoUniformlyOn_iff.mp hg.tendstoUniformlyOn_sphere ε hε).mono
      fun t ht w hw ↦ ?_
    simp only [Function.comp_apply, map_smul]
    exact ht (signScale hc w) ((signScale_mem_sphere_iff hc).mpr hw)

/-- For any sign vector `c ∈ {-1, 1}^d`, gauge convergence of `f` to `g` implies gauge convergence
of `f ∘ signScale hc` to `g ∘ signScale hc`, `g w = (g ∘ signScale hc) (signScale hc w)`, and
reflecting any unit-sphere vector `w` with nonzero coordinates by `signVec w` lands in
`positiveUnitSphere d`. -/
theorem prop_trans_gauge {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasGaugeConvergence f g) {c : Fin d → ℝ} (hc : IsSignVector c) :
    HasGaugeConvergence (f ∘ signScale hc) (g ∘ signScale hc) ∧
      (∀ w : EuclideanSpace ℝ (Fin d), g w = (g ∘ signScale hc) (signScale hc w)) ∧
      (∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (∀ i : Fin d, w i ≠ 0) →
        signScale (isSignVector_signVec w) w ∈ positiveUnitSphere d) :=
  ⟨hasGaugeConvergence_comp_signScale hg hc, fun w ↦ by simp,
    fun _ hw hnz ↦ signScale_signVec_mem_positiveUnitSphere hw hnz⟩

/-- Orthant piece $\mathcal{S}_{\boldsymbol{c}} = \{w \in \mathcal{S}^{d-1} \mid
\mathrm{sgn}(w) = \boldsymbol{c}\}$ of the unit sphere. -/
def orthantSphere {d : ℕ} (c : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | signVec w = c}

/-- Characterization of membership in `orthantSphere`. -/
@[simp, grind =] theorem mem_orthantSphere_iff {d : ℕ} {c : Fin d → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ orthantSphere c ↔
      w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ signVec w = c := Iff.rfl

/-- For every sign vector `c ∈ {-1, 1}^d`, the unit-level boundary image over `orthantSphere c`
equals its sign-reflected evaluation via `g ∘ signScale hc`, the orthant sphere pieces partition
and cover `Metric.sphere 0 1`, and `signScale hc` maps `orthantSphere c` into the nonnegative
orthant of `Metric.sphere 0 1`. -/
theorem remark_trans_gauge_orthants {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ (c : Fin d → ℝ) (hc : IsSignVector c),
      (fun w : EuclideanSpace ℝ (Fin d) ↦ (g w)⁻¹ • w) '' orthantSphere c =
        (fun w : EuclideanSpace ℝ (Fin d) ↦
          ((g ∘ signScale hc) (signScale hc w))⁻¹ • w) '' orthantSphere c) ∧
      ((⋃ (c : Fin d → ℝ) (_ : IsSignVector c), orthantSphere c) =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      (∀ (c : Fin d → ℝ) (hc : IsSignVector c) (w : EuclideanSpace ℝ (Fin d)),
        w ∈ orthantSphere c →
          signScale hc w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
            ∀ i : Fin d, 0 ≤ signScale hc w i) := by
  refine ⟨fun c hc ↦ Set.image_congr fun w _ ↦ by simp, ?_, fun c hc w hw ↦ ?_⟩
  · ext w; simp only [mem_iUnion, mem_orthantSphere_iff, exists_prop]
    exact ⟨fun ⟨_, _, hw, _⟩ ↦ hw, fun hw ↦ ⟨signVec w, isSignVector_signVec w, hw, rfl⟩⟩
  · refine ⟨(signScale_mem_sphere_iff hc).mpr hw.1, fun i ↦ ?_⟩
    have hci : c i = signVec w i := congr_fun hw.2.symm i
    rw [signScale_apply, hci, signVec_apply]; exact signCoord_mul_nonneg (w i)

end SignReflections

/-! ### Axis Exclusion, Extended ADF, and Exponential–Laplace Tail Transfer -/

section ExtendedADFDefs

/-- Intersection of the Euclidean unit sphere with the coordinate hyperplanes:
$\mathcal{A} = \bigcup_{i=1}^d \{w \in \mathcal{S}^{d-1} \mid w_i = 0\}$. -/
def axisSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ∃ i : Fin d, w i = 0}

/-- Characterization of membership in `axisSet`. -/
@[simp, grind =] theorem mem_axisSet_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ axisSet d ↔ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ ∃ i : Fin d, w i = 0 :=
  Iff.rfl

/-- Non-axis unit sphere $\mathcal{S}^{d-1} \setminus \mathcal{A}$. -/
def nonAxisSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 \ axisSet d

/-- Characterization of membership in `nonAxisSphere`. -/
@[simp, grind =] theorem mem_nonAxisSphere_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ nonAxisSphere d ↔
      w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ ∀ i : Fin d, w i ≠ 0 := by
  simp only [nonAxisSphere, Set.mem_sdiff, mem_axisSet_iff, not_and, not_exists]
  exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, h hw⟩, fun ⟨hw, h⟩ ↦ ⟨hw, fun _ ↦ h⟩⟩

/-- Every strictly positive unit vector lies in `nonAxisSphere d`. -/
theorem positiveUnitSphere_subset_nonAxisSphere (d : ℕ) :
    positiveUnitSphere d ⊆ nonAxisSphere d := fun _ hw ↦
  mem_nonAxisSphere_iff.mpr ⟨hw.1, fun i ↦ (hw.2 i).ne'⟩

/-- `signScale hc` preserves `nonAxisSphere d`. -/
theorem signScale_mem_nonAxisSphere_iff {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c)
    {w : EuclideanSpace ℝ (Fin d)} :
    signScale hc w ∈ nonAxisSphere d ↔ w ∈ nonAxisSphere d := by
  simp only [mem_nonAxisSphere_iff, signScale_mem_sphere_iff, signScale_apply, mul_ne_zero_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hc.ne_zero i, h⟩⟩

/-- Any `w ∈ nonAxisSphere d` reflects under `signVec w` into `positiveUnitSphere d`. -/
theorem signScale_signVec_mem_positiveUnitSphere_of_nonAxis {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ nonAxisSphere d) :
    signScale (isSignVector_signVec w) w ∈ positiveUnitSphere d :=
  signScale_signVec_mem_positiveUnitSphere (mem_nonAxisSphere_iff.mp hw).1
    (mem_nonAxisSphere_iff.mp hw).2

/-- Helper: any unit-sphere vector forces `[NeZero d]`. -/
private lemma neZero_of_mem_sphere_one {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : NeZero d := by
  refine ⟨fun hd ↦ ?_⟩; subst hd
  simp only [Metric.mem_sphere, dist_zero_right] at hw
  have hnorm0 : (‖w‖ : ℝ) = 0 := by rw [norm_eq_zero]; ext i; exact Fin.elim0 i
  linarith

/-- Extended angular dependence representation on $\mathcal{S}^{d-1} \setminus \mathcal{A}$: for
every $w \in \mathcal{S}^{d-1} \setminus \mathcal{A}$, $\mathcal{L}(\cdot; w)$ is slowly varying at
$+\infty$ and
$\Pr(\min_i X_i / w_i > u) \sim \mathcal{L}(\mathrm{e}^u; w)\mathrm{e}^{-\Lambda(w) u}$. -/
def HasExtendedADF {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (Lam : EuclideanSpace ℝ (Fin d) → ℝ) (calL : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ w ∈ nonAxisSphere d,
    Asymptotics.IsSlowlyVarying (calL w) ∧
    Tendsto
      (fun u : ℝ ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
        (calL w (Real.exp u) * Real.exp (-Lam w * u)))
      atTop (𝓝 1)

/-- Definitional unfolding of `HasExtendedADF`. -/
theorem hasExtendedADF_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (Lam : EuclideanSpace ℝ (Fin d) → ℝ) (calL : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    HasExtendedADF P X Lam calL =
      ∀ w ∈ nonAxisSphere d,
        Asymptotics.IsSlowlyVarying (calL w) ∧
        Tendsto
          (fun u : ℝ ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
            (calL w (Real.exp u) * Real.exp (-Lam w * u)))
          atTop (𝓝 1) := rfl

/-- Pointwise equivalence between `u < min_i (x i / w i)` and `∀ i, u < x i / w i`. -/
theorem lt_inf'_iff_forall_lt {d : ℕ} [NeZero d] (x w : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    u < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ x i / w i) ↔
      ∀ i : Fin d, u < x i / w i := by
  rw [Finset.lt_inf'_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Set equality between `{ω | u < min_i (X ω i / w i)}` and `{ω | ∀ i, u < X ω i / w i}`. -/
theorem set_lt_inf'_eq_forall_lt {Ω : Type*} {d : ℕ} [NeZero d]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    {ω | u < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ X ω i / w i)} =
      {ω | ∀ i : Fin d, u < X ω i / w i} := by
  ext ω; exact lt_inf'_iff_forall_lt (X ω) w u

/-- Helper: under sign reflection `signScale hc`, the minimum-ratio exceedance events match. -/
private lemma forall_lt_signScale_eq {Ω : Type*} {d : ℕ} {c : Fin d → ℝ} (hc : IsSignVector c)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    {ω | ∀ i : Fin d, t < signScale hc (X ω) i / u i} =
      {ω | ∀ i : Fin d, t < X ω i / signScale hc u i} := by
  ext ω
  refine forall_congr' fun i ↦ ?_
  simp only [signScale_apply]
  have h1 : c i * X ω i / u i = X ω i / (c i * u i) := by
    field_simp [hc.ne_zero i]
    rw [hc.sq i, one_mul]
  rw [h1]

/-- Under `HasExtendedADF`, the logarithmic tail decay rate `-log P{∀ i, u < X_i / w_i} / u`
converges to `Lam w` for every `w ∈ nonAxisSphere d`. -/
theorem HasExtendedADF.tendsto_neg_log_div {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {Lam : EuclideanSpace ℝ (Fin d) → ℝ} {calL : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hext : HasExtendedADF P X Lam calL) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ nonAxisSphere d) :
    Tendsto (fun u : ℝ ↦ -Real.log (P.real {ω | ∀ i : Fin d, u < X ω i / w i}) / u)
      atTop (𝓝 (Lam w)) := by
  let hc := isSignVector_signVec w
  let X_c : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ signScale hc (X ω)
  let lam_c : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ Lam (signScale hc u)
  let L_c : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun u ↦ calL (signScale hc u)
  have hadf_c : HasAngularDependence P X_c lam_c L_c := fun u hu ↦ by
    obtain ⟨hL, htend⟩ := hext (signScale hc u)
      ((signScale_mem_nonAxisSphere_iff hc).mpr (positiveUnitSphere_subset_nonAxisSphere d hu))
    refine ⟨hL, htend.congr fun t ↦ ?_⟩
    simp only [X_c, lam_c, L_c, forall_lt_signScale_eq hc X u t]
  have hlog := hadf_c.tendsto_neg_log_div (signScale_signVec_mem_positiveUnitSphere_of_nonAxis hw)
  simp only [lam_c, signScale_involutive] at hlog
  refine hlog.congr fun t ↦ ?_
  simp only [X_c, forall_lt_signScale_eq hc X (signScale hc w) t, signScale_involutive]

end ExtendedADFDefs

section RepairedProp26

/-- Helper: event equivalence for `u > 0` between Laplace-margin exceedances and shifted
exponential-margin exceedances when `X = expToLaplaceVec (X_E)`. -/
private lemma exp_laplace_exceedance_ae_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) {u : ℝ} (hu : 0 < u) :
    ({ω | ∀ i : Fin d, u < X ω i / w i} : Set Ω) =ᵐ[P]
      {ω | ∀ i : Fin d, u + Real.log 2 / w i < X_E ω i / w i} := by
  filter_upwards [hae] with ω ⟨hpos, hX⟩
  refine forall_congr' fun i ↦ ?_
  have hwi : 0 < w i := hw.2 i
  have hXi : X ω i = expToLaplace (X_E ω i) := by rw [hX]; rfl
  rw [hXi, lt_div_iff₀ hwi, lt_div_iff₀ hwi, add_mul, div_mul_cancel₀ _ hwi.ne']
  constructor
  · intro hlt
    have hexp_pos : 0 < expToLaplace (X_E ω i) := lt_trans (mul_pos hu hwi) hlt
    have hgt_log2 : Real.log 2 < X_E ω i := by
      by_contra hle; push Not at hle
      exact hexp_pos.not_ge ((expToLaplace_nonpos_iff (hpos i)).mpr hle)
    rw [expToLaplace_of_gt hgt_log2] at hlt; linarith
  · intro hlt
    have hgt_log2 : Real.log 2 < X_E ω i := by linarith [mul_pos hu hwi]
    rw [expToLaplace_of_gt hgt_log2]; linarith

/-- Helper: sandwich probability inequalities for `u > 0` between `X` and `X_E`. -/
private lemma laplace_exceedance_sandwiched_bounds {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} [IsFiniteMeasure P] {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) {u : ℝ} (hu : 0 < u) :
    let m_w := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ w i)
    P.real {ω | ∀ i : Fin d, u + Real.log 2 / m_w < X_E ω i / w i} ≤
      P.real {ω | ∀ i : Fin d, u < X ω i / w i} ∧
    P.real {ω | ∀ i : Fin d, u < X ω i / w i} ≤
      P.real {ω | ∀ i : Fin d, u + Real.log 2 / linftyNorm w < X_E ω i / w i} := by
  intro m_w
  have hm_pos : 0 < m_w := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw.2 i
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprob_eq : P.real {ω | ∀ i : Fin d, u < X ω i / w i} =
      P.real {ω | ∀ i : Fin d, u + Real.log 2 / w i < X_E ω i / w i} :=
    measureReal_congr (exp_laplace_exceedance_ae_eq hae hw hu)
  rw [hprob_eq]
  refine ⟨measureReal_mono (fun ω hω i ↦ ?_) (measure_ne_top P _),
    measureReal_mono (fun ω hω i ↦ ?_) (measure_ne_top P _)⟩
  · have hle : Real.log 2 / w i ≤ Real.log 2 / m_w :=
      div_le_div_of_nonneg_left hlog2_pos.le hm_pos
        (Finset.inf'_le (fun j : Fin d ↦ w j) (Finset.mem_univ i))
    linarith [hω i]
  · have hle : Real.log 2 / linftyNorm w ≤ Real.log 2 / w i :=
      div_le_div_of_nonneg_left hlog2_pos.le (hw.2 i)
        ((le_abs_self (w i)).trans (abs_apply_le_linftyNorm w i))
    linarith [hω i]

/-- Helper: shifted slowly varying asymptotics for `F_E (u + c) / (L (exp u) * exp (-lam * u))`. -/
private lemma tendsto_shifted_ratio_of_hadf {F_E L : ℝ → ℝ} {lam c : ℝ}
    (hL : Asymptotics.IsSlowlyVarying L)
    (htend : Tendsto (fun u : ℝ ↦ F_E u / (L (Real.exp u) * Real.exp (-lam * u))) atTop (𝓝 1)) :
    Tendsto (fun u : ℝ ↦ F_E (u + c) / (L (Real.exp u) * Real.exp (-lam * u)))
      atTop (𝓝 (Real.exp (-lam * c))) := by
  have ht_shift := htend.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))
  have hL_shift := (hL.tendsto_div (Real.exp_pos c)).comp Real.tendsto_exp_atTop
  have hprod := (ht_shift.mul hL_shift).mul (tendsto_const_nhds (x := Real.exp (-lam * c)))
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  have hL_u := Real.tendsto_exp_atTop.eventually hL.eventually_pos
  have hL_uc := (Real.tendsto_exp_atTop.comp
    (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))).eventually hL.eventually_pos
  filter_upwards [hL_u, hL_uc] with u hLu hLuc
  dsimp only [Function.comp_apply, id_eq] at hLuc
  have hexp_uc : Real.exp (u + c) = Real.exp c * Real.exp u := by rw [add_comm, Real.exp_add]
  have hexp_lam : Real.exp (-lam * (u + c)) = Real.exp (-lam * u) * Real.exp (-lam * c) := by
    rw [mul_add, Real.exp_add]
  change (F_E (u + c) / (L (Real.exp (u + c)) * Real.exp (-lam * (u + c)))) *
      (L (Real.exp c * Real.exp u) / L (Real.exp u)) * Real.exp (-lam * c) =
    F_E (u + c) / (L (Real.exp u) * Real.exp (-lam * u))
  rw [← hexp_uc, hexp_lam]
  field_simp [hLu.ne', hLuc.ne', (Real.exp_pos (-lam * u)).ne', (Real.exp_pos (-lam * c)).ne']

/-- Under `X = expToLaplaceVec (X_E)` a.e. and `HasAngularDependence P X_E lam L`, for every
`w ∈ positiveUnitSphere d` the Laplace exceedance ratio
`P.real {∀ i, u < X_i / w_i} / (L w (exp u) * exp (-lam w * u))` is asymptotically sandwiched
between `exp (-lam w * log 2 / min_i w_i)` and `exp (-lam w * log 2 / ‖w‖_∞)`. -/
theorem prop_wads_tawn_exp_laplace_sandwich {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} [IsFiniteMeasure P] {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    (hadfE : HasAngularDependence P X_E lam L)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d)
    {ε : ℝ} (hε : 0 < ε) :
    let m_w := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ w i)
    ∀ᶠ u : ℝ in atTop,
      Real.exp (-lam w * Real.log 2 / m_w) - ε ≤
        P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
          (L w (Real.exp u) * Real.exp (-lam w * u)) ∧
      P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
        (L w (Real.exp u) * Real.exp (-lam w * u)) ≤
          Real.exp (-lam w * Real.log 2 / linftyNorm w) + ε := by
  intro m_w
  let c_hi : ℝ := Real.log 2 / m_w
  let c_lo : ℝ := Real.log 2 / linftyNorm w
  obtain ⟨hLw, htendE⟩ := hadfE w hw
  have hev_hi := ((tendsto_shifted_ratio_of_hadf (c := c_hi) hLw htendE).eventually
    (Ioi_mem_nhds (sub_lt_self _ hε))).mono fun _ hu ↦ le_of_lt hu
  have hev_lo := ((tendsto_shifted_ratio_of_hadf (c := c_lo) hLw htendE).eventually
    (Iio_mem_nhds (lt_add_of_pos_right _ hε))).mono fun _ hu ↦ le_of_lt hu
  have hL_pos := Real.tendsto_exp_atTop.eventually hLw.eventually_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL_pos, hev_hi, hev_lo] with u hu hLu hhi hlo
  have hden_pos : 0 < L w (Real.exp u) * Real.exp (-lam w * u) := mul_pos hLu (Real.exp_pos _)
  obtain ⟨hprob_hi, hprob_lo⟩ := laplace_exceedance_sandwiched_bounds hae hw hu
  have harg_hi : -lam w * Real.log 2 / m_w = -lam w * c_hi := by dsimp only [c_hi]; ring
  have harg_lo : -lam w * Real.log 2 / linftyNorm w = -lam w * c_lo := by dsimp only [c_lo]; ring
  rw [harg_hi, harg_lo]
  exact ⟨hhi.trans (div_le_div_of_nonneg_right hprob_hi hden_pos.le),
    (div_le_div_of_nonneg_right hprob_lo hden_pos.le).trans hlo⟩

/-- For every `w ∈ positiveUnitSphere d`, the exponential–Laplace transformation preserves the
logarithmic radial tail decay rate: `-log P.real {∀ i, u < X_i / w_i} / u → lam w` as `u → ∞`. -/
theorem prop_wads_tawn_exp_laplace_log_tendsto {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    (hadfE : HasAngularDependence P X_E lam L)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    Tendsto (fun u : ℝ ↦ -Real.log (P.real {ω | ∀ i : Fin d, u < X ω i / w i}) / u)
      atTop (𝓝 (lam w)) := by
  have : NeZero d := neZero_of_mem_sphere_one hw.1
  let c_hi : ℝ := Real.log 2 / Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ w i)
  let c_lo : ℝ := Real.log 2 / linftyNorm w
  let F_E : ℝ → ℝ := fun v ↦ P.real {ω | ∀ i : Fin d, v < X_E ω i / w i}
  let F_X : ℝ → ℝ := fun u ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i}
  have hFE_log := hadfE.tendsto_neg_log_div hw
  have hFE_pos : ∀ᶠ v : ℝ in atTop, 0 < F_E v := by
    obtain ⟨hLw, htendE⟩ := hadfE w hw
    filter_upwards [Real.tendsto_exp_atTop.eventually hLw.eventually_pos,
      htendE.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with v hLv hrat
    exact (div_pos_iff_of_pos_right (mul_pos hLv (Real.exp_pos _))).mp hrat
  have h_shift_tend (c : ℝ) :
      Tendsto (fun u : ℝ ↦ -Real.log (F_E (u + c)) / u) atTop (𝓝 (lam w)) := by
    have h1 := hFE_log.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))
    have h2 : Tendsto (fun u : ℝ ↦ (u + c) / u) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun u : ℝ ↦ 1 + c / u) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at hdiv
      refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by field_simp [hu.ne'])
    have hmul := h1.mul h2
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-c)] with u hu huc
    have huc_pos : 0 < u + c := by linarith
    dsimp only [Function.comp_apply, id_eq, F_E]
    field_simp [hu.ne', huc_pos.ne']
  have hFE_hi_pos := (tendsto_id.atTop_add (tendsto_const_nhds (x := c_hi))).eventually hFE_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h_shift_tend c_lo) (h_shift_tend c_hi) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hFE_hi_pos] with u hu hhi_pos
    obtain ⟨hle_hi, hle_lo⟩ := laplace_exceedance_sandwiched_bounds hae hw hu
    have hFX_pos : 0 < F_X u := lt_of_lt_of_le hhi_pos hle_hi
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hFX_pos hle_lo)) hu.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hFE_hi_pos] with u hu hhi_pos
    obtain ⟨hle_hi, _⟩ := laplace_exceedance_sandwiched_bounds hae hw hu
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hhi_pos hle_hi)) hu.le

/-- Along an equal-coordinate ray `w ∈ positiveUnitSphere d` (`∀ i j, w i = w j`), the Laplace
exceedance representation holds exactly with slowly varying prefactor
`L' x = 2 ^ (-√d * lam w) * L w x = exp (-lam w * log 2 / ‖w‖_∞) * L w x`. -/
theorem prop_wads_tawn_exp_laplace_diagonal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    (hadfE : HasAngularDependence P X_E lam L)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d)
    (hw_diag : ∀ i j : Fin d, w i = w j) :
    Real.exp (-lam w * Real.log 2 / linftyNorm w) = (2 : ℝ) ^ (-(Real.sqrt d) * lam w) ∧
      Asymptotics.IsSlowlyVarying
        (fun x : ℝ ↦ Real.exp (-lam w * Real.log 2 / linftyNorm w) * L w x) ∧
      Tendsto
        (fun u : ℝ ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
          ((Real.exp (-lam w * Real.log 2 / linftyNorm w) * L w (Real.exp u)) *
            Real.exp (-lam w * u)))
        atTop (𝓝 1) := by
  have : NeZero d := neZero_of_mem_sphere_one hw.1
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let m_w := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ w i)
  have hm_eq : m_w = w i₀ := le_antisymm (Finset.inf'_le _ (Finset.mem_univ i₀))
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ le_of_eq (hw_diag i₀ i))
  have hlinfty_eq : linftyNorm w = w i₀ :=
    le_antisymm ((linftyNorm_le_iff (hw.2 i₀).le).mpr fun i ↦ by
      rw [hw_diag i i₀, abs_of_pos (hw.2 i₀)])
      ((le_abs_self (w i₀)).trans (abs_apply_le_linftyNorm w i₀))
  have hwi_pos : 0 < linftyNorm w := by rw [hlinfty_eq]; exact hw.2 i₀
  have hsqrt : (linftyNorm w)⁻¹ = Real.sqrt d := by
    have hnorm : ‖w‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hw.1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    have hsum : (∑ i : Fin d, ‖w i‖ ^ 2) = (d : ℝ) * linftyNorm w ^ 2 := by
      have hconst : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖w i‖ ^ 2 = linftyNorm w ^ 2 :=
        fun i _ ↦ by rw [Real.norm_eq_abs, hw_diag i i₀, abs_of_pos (hw.2 i₀), hlinfty_eq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum] at hnorm
    have hinv_sq : (linftyNorm w)⁻¹ ^ 2 = (d : ℝ) := by
      rw [inv_pow]; field_simp [hwi_pos.ne']; linarith
    exact ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg d) (inv_nonneg.mpr hwi_pos.le)).mpr
      hinv_sq.symm).symm
  have hpow_eq :
      Real.exp (-lam w * Real.log 2 / linftyNorm w) = (2 : ℝ) ^ (-(Real.sqrt d) * lam w) := by
    rw [Real.rpow_def_of_pos two_pos, div_eq_mul_inv, hsqrt]; congr 1; ring
  have hc_pos : 0 < Real.exp (-lam w * Real.log 2 / linftyNorm w) := Real.exp_pos _
  have h_tend_c :
      Tendsto (fun u : ℝ ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
        (L w (Real.exp u) * Real.exp (-lam w * u)))
        atTop (𝓝 (Real.exp (-lam w * Real.log 2 / linftyNorm w))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨U, hU⟩ := eventually_atTop.mp
      (prop_wads_tawn_exp_laplace_sandwich hae hadfE hw (half_pos hε))
    refine ⟨U, fun u hu ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hU u hu
    change Real.exp (-lam w * Real.log 2 / m_w) - ε / 2 ≤ _ at hlo
    rw [hm_eq, ← hlinfty_eq] at hlo
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hpow_eq, (hadfE w hw).1.const_mul hc_pos, ?_⟩
  have hdiv := h_tend_c.div_const (Real.exp (-lam w * Real.log 2 / linftyNorm w))
  rw [div_self hc_pos.ne'] at hdiv
  exact hdiv.congr fun u ↦ by dsimp only; ring

/-- For `w ∈ positiveUnitSphere d`, the Laplace vector `X = expToLaplaceVec ∘ X_E` a.e. has an
angular dependence representation at `w` with exponent `lam w` if and only if the shifted
exponential exceedance function
`x ↦ x ^ lam w * P.real {ω | ∀ i, w i * log x + log 2 < X_E ω i}` is slowly varying at `+∞`. -/
theorem prop_wads_tawn_exp_laplace_iff_rayShift {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    (∃ L_X : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      Asymptotics.IsSlowlyVarying (L_X w) ∧
      Tendsto (fun u : ℝ ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
        (L_X w (Real.exp u) * Real.exp (-lam w * u))) atTop (𝓝 1)) ↔
      Asymptotics.IsSlowlyVarying
        (fun x : ℝ ↦ x ^ lam w *
          P.real {ω | ∀ i : Fin d, w i * Real.log x + Real.log 2 < X_E ω i}) := by
  let g : ℝ → ℝ :=
    fun x ↦ x ^ lam w * P.real {ω | ∀ i : Fin d, w i * Real.log x + Real.log 2 < X_E ω i}
  have hev_g_eq : ∀ᶠ x : ℝ in atTop,
      g x = x ^ lam w * P.real {ω | ∀ i : Fin d, Real.log x < X ω i / w i} := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hae_eq := exp_laplace_exceedance_ae_eq hae hw (Real.log_pos hx1)
    have hset_eq : {ω | ∀ i : Fin d, Real.log x + Real.log 2 / w i < X_E ω i / w i} =
        {ω | ∀ i : Fin d, w i * Real.log x + Real.log 2 < X_E ω i} := by
      ext ω; refine forall_congr' fun i ↦ ?_; have hwi := hw.2 i
      rw [lt_div_iff₀ hwi, add_mul, div_mul_cancel₀ _ hwi.ne', mul_comm (Real.log x)]
    dsimp only [g]; rw [measureReal_congr hae_eq, hset_eq]
  constructor
  · rintro ⟨L_X, hLX_sv, htend⟩
    have hg_tilde_sv : Asymptotics.IsSlowlyVarying
        (fun x : ℝ ↦ x ^ lam w * P.real {ω | ∀ i : Fin d, Real.log x < X ω i / w i}) := by
      refine hLX_sv.of_isEquivalent ?_
      rw [Asymptotics.isEquivalent_iff_tendsto_one hLX_sv.eventually_ne_zero]
      refine (htend.comp tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hLX_sv.eventually_ne_zero] with x hx hLne
      dsimp only [Function.comp_apply, Pi.div_apply]
      have hexp_rpow : Real.exp (-lam w * Real.log x) = (x ^ lam w)⁻¹ := by
        rw [neg_mul, Real.exp_neg, Real.rpow_def_of_pos hx, mul_comm]
      rw [Real.exp_log hx, hexp_rpow]
      field_simp [hLne, (Real.rpow_pos_of_pos hx _).ne']
    exact hg_tilde_sv.congr (hev_g_eq.mono fun _ h ↦ h.symm)
  · intro hg_sv
    refine ⟨fun _ ↦ g, hg_sv, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Real.tendsto_exp_atTop.eventually hg_sv.eventually_pos,
      eventually_gt_atTop (0 : ℝ), Real.tendsto_exp_atTop.eventually hev_g_eq]
      with u hu_pos _ hgeq
    rw [Real.log_exp] at hgeq
    have hrpow : Real.exp u ^ lam w * Real.exp (-lam w * u) = 1 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← Real.exp_add,
        show u * lam w + -lam w * u = 0 by ring, Real.exp_zero]
    have hden_eq : g (Real.exp u) * Real.exp (-lam w * u) =
        P.real {ω | ∀ i : Fin d, u < X ω i / w i} := by
      rw [hgeq, mul_right_comm, hrpow, one_mul]
    have hden_pos : 0 < P.real {ω | ∀ i : Fin d, u < X ω i / w i} := by
      rw [← hden_eq]; exact mul_pos hu_pos (Real.exp_pos _)
    rw [hden_eq, div_self hden_pos.ne']

end RepairedProp26

/-! ### Extended ADF Existence, Axis Discontinuity, and Boundary Link -/

section ExtendedADFTheory

/-- If every orthant-reflected vector `signScale hc ∘ X` (`IsSignVector c`) satisfies the
positive-orthant angular dependence model `HasAngularDependence`, then `X` satisfies
`HasExtendedADF` on `nonAxisSphere d` with `Lam w = lam (signVec w) (signScale hc w)` and
`calL w = L (signVec w) (signScale hc w)`. -/
theorem prop_extended_ADF {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {lam : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (h_orth : ∀ (c : Fin d → ℝ) (hc : IsSignVector c),
      HasAngularDependence P (fun ω ↦ signScale hc (X ω)) (lam c) (L c)) :
    HasExtendedADF P X
      (fun w ↦ lam (signVec w) (signScale (isSignVector_signVec w) w))
      (fun w ↦ L (signVec w) (signScale (isSignVector_signVec w) w)) := by
  intro w hw
  obtain ⟨hLw, htend⟩ := h_orth (signVec w) (isSignVector_signVec w)
    (signScale (isSignVector_signVec w) w) (signScale_signVec_mem_positiveUnitSphere_of_nonAxis hw)
  refine ⟨hLw, htend.congr fun u ↦ ?_⟩
  have h_ev := forall_lt_signScale_eq (isSignVector_signVec w) X
    (signScale (isSignVector_signVec w) w) u
  simp only [signScale_involutive] at h_ev
  rw [h_ev]

/-- Pointwise diagonal-ray extended ADF convergence from exponential-margin models:
at any `w ∈ nonAxisSphere d` with equal coordinate magnitudes `∀ i j, |w i| = |w j|`,
exponential-margin `HasAngularDependence` for the reflected vector transfers directly to the
Laplace-margin min-projection tail limit. -/
theorem prop_extended_ADF_at_diagonal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P]
    {X_E : (Fin d → ℝ) → Ω → EuclideanSpace ℝ (Fin d)}
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    {lam : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ nonAxisSphere d)
    (hw_diag : ∀ i j : Fin d, |w i| = |w j|)
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E (signVec w) ω i) ∧
      signScale (isSignVector_signVec w) (X ω) = expToLaplaceVec (X_E (signVec w) ω))
    (hadfE : HasAngularDependence P (X_E (signVec w)) (lam (signVec w)) (L (signVec w))) :
    let hc := isSignVector_signVec w
    let w' := signScale hc w
    Asymptotics.IsSlowlyVarying
      (fun x : ℝ ↦ Real.exp (-lam (signVec w) w' * Real.log 2 / linftyNorm w) *
        L (signVec w) w' x) ∧
    Tendsto
      (fun u : ℝ ↦ P.real {ω | ∀ i : Fin d, u < X ω i / w i} /
        ((Real.exp (-lam (signVec w) w' * Real.log 2 / linftyNorm w) *
          L (signVec w) w' (Real.exp u)) * Real.exp (-lam (signVec w) w' * u)))
      atTop (𝓝 1) := by
  intro hc w'
  have hw' : w' ∈ positiveUnitSphere d := signScale_signVec_mem_positiveUnitSphere_of_nonAxis hw
  have hw'_diag : ∀ i j : Fin d, w' i = w' j := fun i j ↦ by
    simpa [w', signScale_apply, signVec_apply, signCoord_mul_eq_abs] using hw_diag i j
  have hdiag := prop_wads_tawn_exp_laplace_diagonal hae hadfE hw' hw'_diag
  rw [linftyNorm_signScale] at hdiag
  refine ⟨hdiag.2.1, hdiag.2.2.congr fun u ↦ ?_⟩
  have h_ev := forall_lt_signScale_eq hc X w' u
  simp only [w', signScale_involutive] at h_ev
  rw [h_ev]

/-- Global `HasExtendedADF` from exponential-margin models in dimension `d = 1`, where every
non-axis angle is diagonal. -/
theorem prop_extended_ADF_of_exp_diagonal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X_E : (Fin 1 → ℝ) → Ω → EuclideanSpace ℝ (Fin 1)}
    {X : Ω → EuclideanSpace ℝ (Fin 1)}
    {lam : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ}
    {L : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hae : ∀ (c : Fin 1 → ℝ) (hc : IsSignVector c),
      ∀ᵐ ω ∂P, (∀ i : Fin 1, 0 < X_E c ω i) ∧ signScale hc (X ω) = expToLaplaceVec (X_E c ω))
    (hadfE : ∀ (c : Fin 1 → ℝ), IsSignVector c →
      HasAngularDependence P (X_E c) (lam c) (L c)) :
    HasExtendedADF P X
      (fun w ↦ lam (signVec w) (signScale (isSignVector_signVec w) w))
      (fun w x ↦ Real.exp (-lam (signVec w) (signScale (isSignVector_signVec w) w) *
        Real.log 2 / linftyNorm w) * L (signVec w) (signScale (isSignVector_signVec w) w) x) :=
  fun w hw ↦ prop_extended_ADF_at_diagonal hw (fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j])
    (hae _ (isSignVector_signVec w)) (hadfE _ (isSignVector_signVec w))

/-- Global `HasExtendedADF` for arbitrary dimension `d` from the ray-shift slow-variation
criterion in every orthant `c ∈ {-1, 1}^d`. -/
theorem prop_extended_ADF_of_exp_rayShift {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω}
    {X_E : (Fin d → ℝ) → Ω → EuclideanSpace ℝ (Fin d)}
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    {lam : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hae : ∀ (c : Fin d → ℝ) (hc : IsSignVector c),
      ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E c ω i) ∧ signScale hc (X ω) = expToLaplaceVec (X_E c ω))
    (hshift : ∀ (c : Fin d → ℝ), IsSignVector c → ∀ w ∈ positiveUnitSphere d,
      Asymptotics.IsSlowlyVarying
        (fun x : ℝ ↦ x ^ lam c w *
          P.real {ω | ∀ i : Fin d, w i * Real.log x + Real.log 2 < X_E c ω i})) :
    HasExtendedADF P X
      (fun w ↦ lam (signVec w) (signScale (isSignVector_signVec w) w))
      (fun w x ↦ x ^ lam (signVec w) (signScale (isSignVector_signVec w) w) *
        P.real {ω | ∀ i : Fin d,
          (signScale (isSignVector_signVec w) w) i * Real.log x + Real.log 2 <
            X_E (signVec w) ω i}) := by
  intro w hw
  let c := signVec w
  let hc := isSignVector_signVec w
  let w' := signScale hc w
  have hw' : w' ∈ positiveUnitSphere d := signScale_signVec_mem_positiveUnitSphere_of_nonAxis hw
  have hsv := hshift c hc w' hw'
  refine ⟨hsv, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hsv.eventually_pos,
    eventually_gt_atTop (0 : ℝ)] with u hu_pos hu0
  have hae_eq := exp_laplace_exceedance_ae_eq (hae c hc) hw' hu0
  have hset_eq : {ω | ∀ i : Fin d, u + Real.log 2 / w' i < X_E c ω i / w' i} =
      {ω | ∀ i : Fin d, w' i * u + Real.log 2 < X_E c ω i} := by
    ext ω; refine forall_congr' fun i ↦ ?_; have hwi := hw'.2 i
    rw [lt_div_iff₀ hwi, add_mul, div_mul_cancel₀ _ hwi.ne', mul_comm u]
  have h_ev := forall_lt_signScale_eq hc X w' u
  simp only [w', signScale_involutive] at h_ev
  have hprob_eq : P.real {ω | ∀ i : Fin d, u < X ω i / w i} =
      P.real {ω | ∀ i : Fin d, w' i * Real.log (Real.exp u) + Real.log 2 < X_E c ω i} := by
    rw [← h_ev, measureReal_congr hae_eq, hset_eq, Real.log_exp]
  have hexp_rpow : (Real.exp u) ^ lam c w' * Real.exp (-lam c w' * u) = 1 := by
    rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← Real.exp_add,
      show u * lam c w' + -lam c w' * u = 0 by ring, Real.exp_zero]
  have hden_pos : 0 < P.real {ω | ∀ i : Fin d,
      w' i * Real.log (Real.exp u) + Real.log 2 < X_E c ω i} := by
    have h := mul_pos hu_pos (Real.exp_pos (-lam c w' * u))
    rwa [mul_right_comm, hexp_rpow, one_mul] at h
  rw [hprob_eq, mul_right_comm, hexp_rpow, one_mul]
  exact (div_self hden_pos.ne').symm

/-- Axis basis vector `e₀ = EuclideanSpace.single 0 1` lies in `axisSet d` for `d ≥ 2`, and its
second coordinate collapses `X ω 1 / e₀ 1 = 0`. -/
theorem axis_collapse_single_zero {Ω : Type*} {d : ℕ} (hd : 2 ≤ d)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let i₁ : Fin d := ⟨1, by omega⟩
    e₀ ∈ axisSet d ∧ e₀ ∉ nonAxisSphere d ∧ ∀ ω : Ω, X ω i₁ / e₀ i₁ = 0 := by
  intro e₀ i₁
  have hne : i₁ ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff, i₁]
  have he₀_sph : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]
  have he₀_1 : e₀ i₁ = 0 := PiLp.single_eq_of_ne 2 hne 1
  refine ⟨⟨he₀_sph, i₁, he₀_1⟩, fun h ↦ (mem_nonAxisSphere_iff.mp h).2 i₁ he₀_1, fun ω ↦ ?_⟩
  rw [he₀_1, div_zero]

/-! ##### Remark 4 Explicit 2D Axis-Discontinuity Example -/

/-- One-sided exponential density kernel `exp(-c * x)` on `(0, ∞)`. -/
def exExpPos (c x : ℝ) : ℝ :=
  Set.indicator (Ioi 0) (fun t ↦ Real.exp (-c * t)) x

/-- Reflected one-sided exponential density kernel `exp(c * x)` on `(-∞, 0)`. -/
def exExpNeg (c x : ℝ) : ℝ :=
  exExpPos c (-x)

@[simp]
private lemma exExpPos_of_pos {c x : ℝ} (hx : 0 < x) : exExpPos c x = Real.exp (-c * x) := by
  simp [exExpPos, hx]

@[simp]
private lemma exExpPos_of_nonpos {c x : ℝ} (hx : x ≤ 0) : exExpPos c x = 0 := by
  simp [exExpPos, hx]

@[simp] private lemma exExpNeg_of_neg {c x : ℝ} (hx : x < 0) : exExpNeg c x = Real.exp (c * x) := by
  simp [exExpNeg, exExpPos_of_pos (neg_pos.mpr hx)]

@[simp] private lemma exExpNeg_of_nonneg {c x : ℝ} (hx : 0 ≤ x) : exExpNeg c x = 0 := by
  simp [exExpNeg, exExpPos_of_nonpos (neg_nonpos.mpr hx)]

private lemma integrable_exExpPos {c : ℝ} (hc : 0 < c) : Integrable (exExpPos c) := by
  rw [show exExpPos c = Set.indicator (Ioi 0) (fun t ↦ Real.exp (-c * t)) from rfl,
    integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0

private lemma integrable_exExpNeg {c : ℝ} (hc : 0 < c) : Integrable (exExpNeg c) :=
  (integrable_exExpPos hc).comp_neg

private lemma integral_exExpPos_Ioi {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫ x in Ioi a, exExpPos c x = Real.exp (-c * a) / c := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ exExpPos_of_pos (lt_of_le_of_lt ha hx),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hc) a]
  field_simp [hc.ne']

private lemma integral_exExpPos_univ {c : ℝ} (hc : 0 < c) : ∫ x, exExpPos c x = c⁻¹ := by
  rw [← setIntegral_univ, show exExpPos c = Set.indicator (Ioi 0) (fun t ↦ Real.exp (-c * t)) from
    rfl, setIntegral_univ, integral_indicator measurableSet_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]
  field_simp [hc.ne']; simp

private lemma integral_exExpNeg_univ {c : ℝ} (hc : 0 < c) : ∫ x, exExpNeg c x = c⁻¹ := by
  rw [show exExpNeg c = fun x ↦ exExpPos c (-x) from rfl, integral_neg_eq_self _ volume,
    integral_exExpPos_univ hc]

private lemma integral_exExpNeg_Iic {c b : ℝ} (hc : 0 < c) (hb : b ≤ 0) :
    ∫ x in Iic b, exExpNeg c x = Real.exp (c * b) / c := by
  rw [integral_Iic_eq_integral_Iio,
    setIntegral_congr_fun measurableSet_Iio fun x hx ↦ exExpNeg_of_neg (lt_of_lt_of_le hx hb),
    ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic hc b]

private lemma integral_exExpPos_Iic_nonpos {c b : ℝ} (hb : b ≤ 0) :
    ∫ x in Iic b, exExpPos c x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ exExpPos_of_nonpos (le_trans hx hb)

private lemma integral_exExpNeg_Ioi_nonneg {c a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi a, exExpNeg c x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ exExpNeg_of_nonneg (le_trans ha (le_of_lt hx))

/-- Explicit asymmetric bivariate density on `ℝ × ℝ` with standard Laplace marginals and
discontinuous extended ADF across the horizontal axis `(1, 0)`. -/
def exAsymmetricDensity (p : ℝ × ℝ) : ℝ :=
  (1 / 4 : ℝ) * (exExpPos 2 p.1 * exExpPos 2 p.2) +
  (1 / 4 : ℝ) * (exExpNeg 2 p.1 * exExpNeg 2 p.2) +
  ((1 / 2 : ℝ) * (exExpPos 1 p.1 * exExpNeg 1 p.2) -
    (1 / 4 : ℝ) * (exExpPos 2 p.1 * exExpNeg 2 p.2)) +
  ((1 / 2 : ℝ) * (exExpNeg 1 p.1 * exExpPos 1 p.2) -
    (1 / 4 : ℝ) * (exExpNeg 2 p.1 * exExpPos 2 p.2))

private lemma exAsymmetricDensity_nonneg (p : ℝ × ℝ) : 0 ≤ exAsymmetricDensity p := by
  dsimp only [exAsymmetricDensity]
  rcases lt_trichotomy p.1 0 with h1n | h1z | h1p <;>
    rcases lt_trichotomy p.2 0 with h2n | h2z | h2p
  · simp only [h1n, h2n, h1n.le, h2n.le, exExpPos_of_nonpos, exExpNeg_of_neg,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_div]
    positivity
  · simp [h1n.le, h2z]
  · have hexp : Real.exp (2 * p.1 - 2 * p.2) ≤ Real.exp (p.1 - p.2) :=
      Real.exp_le_exp.mpr (by linarith)
    simp only [h1n, h1n.le, h2p, h2p.le, exExpPos_of_nonpos, exExpPos_of_pos,
      exExpNeg_of_neg, exExpNeg_of_nonneg, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      one_mul]
    have hA : Real.exp p.1 * Real.exp (-1 * p.2) = Real.exp (p.1 - p.2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hB : Real.exp (2 * p.1) * Real.exp (-2 * p.2) = Real.exp (2 * p.1 - 2 * p.2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hA, hB]; linarith [Real.exp_pos (2 * p.1 - 2 * p.2)]
  · simp [h1z, h2n.le]
  · simp [h1z, h2z]
  · simp [h1z, h2p.le]
  · have hexp : Real.exp (-2 * p.1 + 2 * p.2) ≤ Real.exp (-p.1 + p.2) :=
      Real.exp_le_exp.mpr (by linarith)
    simp only [h1p, h1p.le, h2n, h2n.le, exExpPos_of_nonpos, exExpPos_of_pos,
      exExpNeg_of_neg, exExpNeg_of_nonneg, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      one_mul]
    have hA : Real.exp (-1 * p.1) * Real.exp p.2 = Real.exp (-p.1 + p.2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hB : Real.exp (-2 * p.1) * Real.exp (2 * p.2) = Real.exp (-2 * p.1 + 2 * p.2) := by
      rw [← Real.exp_add]
    rw [hA, hB]; linarith [Real.exp_pos (-2 * p.1 + 2 * p.2)]
  · simp [h1p.le, h2z]
  · simp only [h1p, h2p, h1p.le, h2p.le, exExpPos_of_pos, exExpNeg_of_nonneg,
      mul_zero, zero_mul, add_zero, sub_zero, one_div]
    positivity

private lemma integrable_exAsymmetricDensity : Integrable exAsymmetricDensity := by
  rw [Measure.volume_eq_prod]
  have hp2 := integrable_exExpPos two_pos; have hn2 := integrable_exExpNeg two_pos
  have hp1 := integrable_exExpPos one_pos; have hn1 := integrable_exExpNeg one_pos
  exact (((hp2.mul_prod hp2).const_mul (1 / 4 : ℝ) |>.add
      ((hn2.mul_prod hn2).const_mul (1 / 4 : ℝ))).add
    (((hp1.mul_prod hn1).const_mul (1 / 2 : ℝ)).sub
      ((hp2.mul_prod hn2).const_mul (1 / 4 : ℝ)))).add
    (((hn1.mul_prod hp1).const_mul (1 / 2 : ℝ)).sub
      ((hn2.mul_prod hp2).const_mul (1 / 4 : ℝ)))

private lemma setIntegral_exAsymmetricDensity (A B : Set ℝ) :
    ∫ p in A ×ˢ B, exAsymmetricDensity p =
      (1 / 4 : ℝ) * ((∫ x in A, exExpPos 2 x) * (∫ y in B, exExpPos 2 y)) +
      (1 / 4 : ℝ) * ((∫ x in A, exExpNeg 2 x) * (∫ y in B, exExpNeg 2 y)) +
      ((1 / 2 : ℝ) * ((∫ x in A, exExpPos 1 x) * (∫ y in B, exExpNeg 1 y)) -
        (1 / 4 : ℝ) * ((∫ x in A, exExpPos 2 x) * (∫ y in B, exExpNeg 2 y))) +
      ((1 / 2 : ℝ) * ((∫ x in A, exExpNeg 1 x) * (∫ y in B, exExpPos 1 y)) -
        (1 / 4 : ℝ) * ((∫ x in A, exExpNeg 2 x) * (∫ y in B, exExpPos 2 y))) := by
  let f1 : ℝ × ℝ → ℝ := fun p ↦ (1 / 4 : ℝ) * (exExpPos 2 p.1 * exExpPos 2 p.2)
  let f2 : ℝ × ℝ → ℝ := fun p ↦ (1 / 4 : ℝ) * (exExpNeg 2 p.1 * exExpNeg 2 p.2)
  let f3 : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * (exExpPos 1 p.1 * exExpNeg 1 p.2)
  let f4 : ℝ × ℝ → ℝ := fun p ↦ (1 / 4 : ℝ) * (exExpPos 2 p.1 * exExpNeg 2 p.2)
  let f5 : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * (exExpNeg 1 p.1 * exExpPos 1 p.2)
  let f6 : ℝ × ℝ → ℝ := fun p ↦ (1 / 4 : ℝ) * (exExpNeg 2 p.1 * exExpPos 2 p.2)
  have hi1 : IntegrableOn f1 (A ×ˢ B) :=
    (((integrable_exExpPos two_pos).mul_prod (integrable_exExpPos two_pos)).const_mul
      _).integrableOn
  have hi2 : IntegrableOn f2 (A ×ˢ B) :=
    (((integrable_exExpNeg two_pos).mul_prod (integrable_exExpNeg two_pos)).const_mul
      _).integrableOn
  have hi3 : IntegrableOn f3 (A ×ˢ B) :=
    (((integrable_exExpPos one_pos).mul_prod (integrable_exExpNeg one_pos)).const_mul
      _).integrableOn
  have hi4 : IntegrableOn f4 (A ×ˢ B) :=
    (((integrable_exExpPos two_pos).mul_prod (integrable_exExpNeg two_pos)).const_mul
      _).integrableOn
  have hi5 : IntegrableOn f5 (A ×ˢ B) :=
    (((integrable_exExpNeg one_pos).mul_prod (integrable_exExpPos one_pos)).const_mul
      _).integrableOn
  have hi6 : IntegrableOn f6 (A ×ˢ B) :=
    (((integrable_exExpNeg two_pos).mul_prod (integrable_exExpPos two_pos)).const_mul
      _).integrableOn
  have h12 : IntegrableOn (fun p ↦ f1 p + f2 p) (A ×ˢ B) := hi1.add hi2
  have h34 : IntegrableOn (fun p ↦ f3 p - f4 p) (A ×ˢ B) := hi3.sub hi4
  have h56 : IntegrableOn (fun p ↦ f5 p - f6 p) (A ×ˢ B) := hi5.sub hi6
  have h1234 : IntegrableOn (fun p ↦ (f1 p + f2 p) + (f3 p - f4 p)) (A ×ˢ B) := h12.add h34
  change ∫ p in A ×ˢ B, ((f1 p + f2 p) + (f3 p - f4 p)) + (f5 p - f6 p) = _
  rw [MeasureTheory.integral_add h1234 h56, MeasureTheory.integral_add h12 h34,
    MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_sub hi3 hi4,
    MeasureTheory.integral_sub hi5 hi6]
  simp only [f1, f2, f3, f4, f5, f6, MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul]

/-- Probability measure on `ℝ × ℝ` induced by `exAsymmetricDensity`. -/
def exAsymmetricMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (exAsymmetricDensity p))

instance isProbabilityMeasure_exAsymmetricMeasure : IsProbabilityMeasure exAsymmetricMeasure := by
  refine ⟨?_⟩
  have h_one : ∫ p : ℝ × ℝ, exAsymmetricDensity p = 1 := by
    rw [← setIntegral_univ, ← univ_prod_univ, setIntegral_exAsymmetricDensity]
    simp only [setIntegral_univ, integral_exExpPos_univ two_pos, integral_exExpNeg_univ two_pos,
      integral_exExpPos_univ one_pos, integral_exExpNeg_univ one_pos]
    norm_num
  rw [exAsymmetricMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_exAsymmetricDensity
      (ae_of_all _ exAsymmetricDensity_nonneg), h_one, ENNReal.ofReal_one]

/-- Coordinate projection of `ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
def exAsymmetricVec (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

private lemma exAsymmetricMeasure_real_rect {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    exAsymmetricMeasure.real (A ×ˢ B) = ∫ p in A ×ˢ B, exAsymmetricDensity p := by
  rw [exAsymmetricMeasure, measureReal_def, withDensity_apply _ (hA.prod hB),
    ← ofReal_integral_eq_lintegral_ofReal integrable_exAsymmetricDensity.integrableOn
      (ae_of_all _ exAsymmetricDensity_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg (hA.prod hB) fun _ _ ↦
      exAsymmetricDensity_nonneg _)]

/-- Both coordinate marginals of `exAsymmetricVec` under `exAsymmetricMeasure` follow the
standard Laplace law `TauCeti.Probability.laplaceMeasure 0 1`. -/
theorem hasLaw_exAsymmetricVec_marginal (i : Fin 2) :
    HasLaw (fun p : ℝ × ℝ ↦ exAsymmetricVec p i)
      (TauCeti.Probability.laplaceMeasure 0 1) exAsymmetricMeasure := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ exAsymmetricVec p i) := by
    fin_cases i <;> [exact measurable_fst; exact measurable_snd]
  have hprob_lap : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hprob_map : IsProbabilityMeasure
      (Measure.map (fun p : ℝ × ℝ ↦ exAsymmetricVec p i) exAsymmetricMeasure) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm.aemeasurable, Measure.ext_of_Iic _ _ fun (y : ℝ) ↦ ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (Measure.map (fun p ↦ exAsymmetricVec p i) exAsymmetricMeasure).real (Iic y) =
    (TauCeti.Probability.laplaceMeasure 0 1).real (Iic y)
  rw [measureReal_def, Measure.map_apply hm measurableSet_Iic, ← measureReal_def,
    ← cdf_eq_real, TauCeti.Probability.cdf_laplaceMeasure_eq one_pos 0 y]
  have hrect : exAsymmetricMeasure.real ((fun p ↦ exAsymmetricVec p i) ⁻¹' Iic y) =
      ∫ p in Iic y ×ˢ univ, exAsymmetricDensity p := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [show (fun p : ℝ × ℝ ↦ exAsymmetricVec p 0) ⁻¹' Iic y = Iic y ×ˢ univ by
        ext p; simp [exAsymmetricVec],
        exAsymmetricMeasure_real_rect measurableSet_Iic MeasurableSet.univ]
    · rw [show (fun p : ℝ × ℝ ↦ exAsymmetricVec p 1) ⁻¹' Iic y = univ ×ˢ Iic y by
        ext p; simp [exAsymmetricVec],
        exAsymmetricMeasure_real_rect MeasurableSet.univ measurableSet_Iic,
        setIntegral_exAsymmetricDensity, setIntegral_exAsymmetricDensity]
      simp only [setIntegral_univ]; ring
  rw [hrect, setIntegral_exAsymmetricDensity]
  simp only [setIntegral_univ, integral_exExpPos_univ two_pos, integral_exExpNeg_univ two_pos,
    integral_exExpPos_univ one_pos, integral_exExpNeg_univ one_pos]
  by_cases hy : y < 0
  · simp only [hy, ↓reduceIte, integral_exExpPos_Iic_nonpos hy.le,
      integral_exExpNeg_Iic two_pos hy.le, integral_exExpNeg_Iic one_pos hy.le,
      sub_zero, div_one, one_mul]
    ring
  · have hy0 : 0 ≤ y := not_lt.mp hy
    have hsplit {g : ℝ → ℝ} (hg : Integrable g) :
        ∫ x in Iic y, g x = (∫ x, g x) - ∫ x in Ioi y, g x := by
      have hadd := integral_add_compl (s := Iic y) measurableSet_Iic hg
      rw [compl_Iic] at hadd; linarith
    simp only [hy, ↓reduceIte, hsplit (integrable_exExpPos two_pos),
      hsplit (integrable_exExpNeg two_pos), hsplit (integrable_exExpPos one_pos),
      hsplit (integrable_exExpNeg one_pos),
      integral_exExpPos_univ two_pos, integral_exExpNeg_univ two_pos,
      integral_exExpPos_univ one_pos, integral_exExpNeg_univ one_pos,
      integral_exExpPos_Ioi two_pos hy0, integral_exExpPos_Ioi one_pos hy0,
      integral_exExpNeg_Ioi_nonneg hy0, sub_zero, div_one, neg_one_mul]
    ring

/-- Explicit extended ADF $\Lambda(w)$ for `exAsymmetricVec` under `exAsymmetricMeasure`. -/
def exAsymmetricLam (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < w 0 * w 1 then 2 * (|w 0| + |w 1|) else |w 0| + |w 1|

/-- Explicit slowly varying prefactor $\mathcal{L}(x; w)$ for `exAsymmetricVec`. -/
def exAsymmetricCalL (w : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  if 0 < w 0 * w 1 then (1 / 16 : ℝ)
  else (1 / 2 : ℝ) - (1 / 16 : ℝ) * x ^ (-(|w 0| + |w 1|))

private lemma exp_two_mul_eq (t : ℝ) : Real.exp (2 * t) = Real.exp t * Real.exp t := by
  rw [two_mul, Real.exp_add]

private lemma exp_neg_two_mul_eq (t : ℝ) :
    Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
  rw [show -(2 * t) = -t + -t by ring, Real.exp_add]

/-- `exAsymmetricVec` under `exAsymmetricMeasure` satisfies `HasExtendedADF` on
`nonAxisSphere 2`. -/
theorem hasExtendedADF_exAsymmetricVec :
    HasExtendedADF exAsymmetricMeasure exAsymmetricVec exAsymmetricLam exAsymmetricCalL := by
  intro w hw
  obtain ⟨_, hwnz⟩ := mem_nonAxisSphere_iff.mp hw
  have hw0 : w 0 ≠ 0 := hwnz 0; have hw1 : w 1 ≠ 0 := hwnz 1
  have habs_pos : 0 < |w 0| + |w 1| := add_pos (abs_pos.mpr hw0) (abs_pos.mpr hw1)
  have hSV : Asymptotics.IsSlowlyVarying (exAsymmetricCalL w) := by
    by_cases hprod : 0 < w 0 * w 1
    · rw [show exAsymmetricCalL w = fun _ ↦ (1 / 16 : ℝ) by ext x; simp [exAsymmetricCalL, hprod]]
      exact Asymptotics.isSlowlyVarying_const (by norm_num)
    · rw [show exAsymmetricCalL w =
        fun x : ℝ ↦ (1 / 2 : ℝ) - (1 / 16 : ℝ) * x ^ (-(|w 0| + |w 1|)) by
          ext x; simp [exAsymmetricCalL, hprod]]
      exact Asymptotics.IsSlowlyVarying.of_tendsto_nhds (by norm_num : (0 : ℝ) < 1 / 2) <| by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop habs_pos))
  refine ⟨hSV, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hrpow_exp (a : ℝ) : (Real.exp u) ^ a = Real.exp (a * u) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]
  have hIio_p (c : ℝ) {b : ℝ} (hb : b ≤ 0) : ∫ x in Iio b, exExpPos c x = 0 := by
    rw [← integral_Iic_eq_integral_Iio]; exact integral_exExpPos_Iic_nonpos hb
  have hIio_n (c : ℝ) {b : ℝ} (hc : 0 < c) (hb : b ≤ 0) :
      ∫ x in Iio b, exExpNeg c x = Real.exp (c * b) / c := by
    rw [← integral_Iic_eq_integral_Iio]; exact integral_exExpNeg_Iic hc hb
  have hexact : exAsymmetricMeasure.real {p : ℝ × ℝ | ∀ i : Fin 2, u < exAsymmetricVec p i / w i} =
      exAsymmetricCalL w (Real.exp u) * Real.exp (-exAsymmetricLam w * u) := by
    rcases lt_or_gt_of_ne hw0 with h0n | h0p <;> rcases lt_or_gt_of_ne hw1 with h1n | h1p
    · have hprod : 0 < w 0 * w 1 := mul_pos_of_neg_of_neg h0n h1n
      have hs : {p : ℝ × ℝ | ∀ i : Fin 2, u < exAsymmetricVec p i / w i} =
          Iio (w 0 * u) ×ˢ Iio (w 1 * u) := by
        ext p; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, exAsymmetricVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, mem_prod, mem_Iio,
          lt_div_iff_of_neg h0n, lt_div_iff_of_neg h1n, mul_comm u]
      have h0u := mul_nonpos_of_nonpos_of_nonneg h0n.le hu.le
      have h1u := mul_nonpos_of_nonpos_of_nonneg h1n.le hu.le
      rw [hs, exAsymmetricMeasure_real_rect measurableSet_Iio measurableSet_Iio,
        setIntegral_exAsymmetricDensity, hIio_p 2 h0u, hIio_p 2 h1u, hIio_p 1 h0u, hIio_p 1 h1u,
        hIio_n 2 two_pos h0u, hIio_n 2 two_pos h1u, hIio_n 1 one_pos h0u, hIio_n 1 one_pos h1u]
      simp only [exAsymmetricCalL, exAsymmetricLam, hprod, ↓reduceIte, abs_of_neg h0n,
        abs_of_neg h1n, one_div, mul_zero, Fin.isValue, zero_add, one_mul, div_one, zero_mul,
        sub_self, add_zero, neg_mul]
      rw [show -(2 * (-w 0 + -w 1) * u) = 2 * (w 0 * u) + 2 * (w 1 * u) by ring, Real.exp_add]
      ring
    · have hprod : ¬ (0 < w 0 * w 1) := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h0n.le h1p.le)
      have hs : {p : ℝ × ℝ | ∀ i : Fin 2, u < exAsymmetricVec p i / w i} =
          Iio (w 0 * u) ×ˢ Ioi (w 1 * u) := by
        ext p; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, exAsymmetricVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, mem_prod, mem_Iio, mem_Ioi,
          lt_div_iff_of_neg h0n, lt_div_iff₀ h1p, mul_comm u]
      have h0u := mul_nonpos_of_nonpos_of_nonneg h0n.le hu.le
      have h1u := mul_nonneg h1p.le hu.le
      rw [hs, exAsymmetricMeasure_real_rect measurableSet_Iio measurableSet_Ioi,
        setIntegral_exAsymmetricDensity, hIio_p 2 h0u, hIio_p 1 h0u,
        integral_exExpNeg_Ioi_nonneg (c := 2) h1u, integral_exExpNeg_Ioi_nonneg (c := 1) h1u,
        hIio_n 2 two_pos h0u, hIio_n 1 one_pos h0u,
        integral_exExpPos_Ioi two_pos h1u, integral_exExpPos_Ioi one_pos h1u]
      simp only [exAsymmetricCalL, exAsymmetricLam, hprod, ↓reduceIte, abs_of_neg h0n,
        abs_of_pos h1p, hrpow_exp, one_div, Fin.isValue, neg_mul, zero_mul, mul_zero, add_zero,
        sub_self, one_mul, div_one, zero_add]
      rw [show -((-w 0 + w 1) * u) = w 0 * u + -(w 1 * u) by ring, Real.exp_add,
        exp_two_mul_eq (w 0 * u), exp_neg_two_mul_eq (w 1 * u)]
      ring
    · have hprod : ¬ (0 < w 0 * w 1) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h0p.le h1n.le)
      have hs : {p : ℝ × ℝ | ∀ i : Fin 2, u < exAsymmetricVec p i / w i} =
          Ioi (w 0 * u) ×ˢ Iio (w 1 * u) := by
        ext p; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, exAsymmetricVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, mem_prod, mem_Ioi, mem_Iio,
          lt_div_iff₀ h0p, lt_div_iff_of_neg h1n, mul_comm u]
      have h0u := mul_nonneg h0p.le hu.le
      have h1u := mul_nonpos_of_nonpos_of_nonneg h1n.le hu.le
      rw [hs, exAsymmetricMeasure_real_rect measurableSet_Ioi measurableSet_Iio,
        setIntegral_exAsymmetricDensity, integral_exExpNeg_Ioi_nonneg (c := 2) h0u,
        integral_exExpNeg_Ioi_nonneg (c := 1) h0u, hIio_p 2 h1u, hIio_p 1 h1u,
        integral_exExpPos_Ioi two_pos h0u, integral_exExpPos_Ioi one_pos h0u,
        hIio_n 2 two_pos h1u, hIio_n 1 one_pos h1u]
      simp only [exAsymmetricCalL, exAsymmetricLam, hprod, ↓reduceIte, abs_of_pos h0p,
        abs_of_neg h1n, hrpow_exp, one_div, Fin.isValue, neg_mul, mul_zero, zero_mul, add_zero,
        one_mul, div_one, zero_add, sub_self]
      rw [show -((w 0 + -w 1) * u) = -(w 0 * u) + w 1 * u by ring, Real.exp_add,
        exp_neg_two_mul_eq (w 0 * u), exp_two_mul_eq (w 1 * u)]
      ring
    · have hprod : 0 < w 0 * w 1 := mul_pos h0p h1p
      have hs : {p : ℝ × ℝ | ∀ i : Fin 2, u < exAsymmetricVec p i / w i} =
          Ioi (w 0 * u) ×ˢ Ioi (w 1 * u) := by
        ext p; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, exAsymmetricVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, mem_prod, mem_Ioi,
          lt_div_iff₀ h0p, lt_div_iff₀ h1p, mul_comm u]
      have h0u := mul_nonneg h0p.le hu.le
      have h1u := mul_nonneg h1p.le hu.le
      rw [hs, exAsymmetricMeasure_real_rect measurableSet_Ioi measurableSet_Ioi,
        setIntegral_exAsymmetricDensity, integral_exExpNeg_Ioi_nonneg (c := 2) h0u,
        integral_exExpNeg_Ioi_nonneg (c := 1) h0u, integral_exExpNeg_Ioi_nonneg (c := 2) h1u,
        integral_exExpNeg_Ioi_nonneg (c := 1) h1u, integral_exExpPos_Ioi two_pos h0u,
        integral_exExpPos_Ioi one_pos h0u, integral_exExpPos_Ioi two_pos h1u,
        integral_exExpPos_Ioi one_pos h1u]
      simp only [exAsymmetricCalL, exAsymmetricLam, hprod, ↓reduceIte, abs_of_pos h0p,
        abs_of_pos h1p, one_div, Fin.isValue, neg_mul, mul_zero, add_zero, one_mul, div_one,
        sub_self, zero_mul]
      rw [show -(2 * (w 0 + w 1) * u) = -(2 * (w 0 * u)) + -(2 * (w 1 * u)) by ring, Real.exp_add]
      ring
  have hden_pos : 0 < exAsymmetricCalL w (Real.exp u) * Real.exp (-exAsymmetricLam w * u) := by
    refine mul_pos ?_ (Real.exp_pos _)
    by_cases hprod : 0 < w 0 * w 1
    · simp [exAsymmetricCalL, hprod]
    · simp only [exAsymmetricCalL, hprod, ↓reduceIte, hrpow_exp]
      have hlt : Real.exp (-(|w 0| + |w 1|) * u) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
  rw [hexact, div_self hden_pos.ne']

/-- Along an axis angle such as `e₀ = EuclideanSpace.single 0 1 ∈ axisSet d` (`d ≥ 2`), the
coordinate `e₀ 1 = 0` collapses `X ω 1 / e₀ 1 = 0`; moreover, for the bivariate standard-Laplace
law `exAsymmetricMeasure` satisfying `HasExtendedADF` on `nonAxisSphere 2`, `exAsymmetricLam` has
a jump discontinuity across `(1, 0)` (`2` from `t → 0⁺` versus `1` from `t → 0⁻`). -/
theorem remark_extended_ADF_axis_discont {Ω : Type*} {d : ℕ} (hd : 2 ≤ d)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    (let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
     let i₁ : Fin d := ⟨1, by omega⟩
     e₀ ∈ axisSet d ∧ e₀ ∉ nonAxisSphere d ∧ ∀ ω : Ω, X ω i₁ / e₀ i₁ = 0) ∧
    (HasExtendedADF exAsymmetricMeasure exAsymmetricVec exAsymmetricLam exAsymmetricCalL ∧
      (∀ i : Fin 2, HasLaw (fun p : ℝ × ℝ ↦ exAsymmetricVec p i)
        (TauCeti.Probability.laplaceMeasure 0 1) exAsymmetricMeasure) ∧
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.sqrt (1 - t ^ 2), t]
      (∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → γ t ∈ nonAxisSphere 2) ∧
      Tendsto (fun t : ℝ ↦ exAsymmetricLam (γ t)) (𝓝[>] 0) (𝓝 2) ∧
      Tendsto (fun t : ℝ ↦ exAsymmetricLam (γ t)) (𝓝[<] 0) (𝓝 1) ∧
      (2 : ℝ) ≠ 1) := by
  refine ⟨axis_collapse_single_zero hd X, hasExtendedADF_exAsymmetricVec,
    hasLaw_exAsymmetricVec_marginal, ?_⟩
  intro γ
  have hmem : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → γ t ∈ nonAxisSphere 2 := fun t ht htz ↦ by
    have h1t : 0 < 1 - t ^ 2 := sub_pos.mpr (by nlinarith [ht.1, ht.2])
    refine mem_nonAxisSphere_iff.mpr ⟨?_, fun i ↦ ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      have hnsq : ‖γ t‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [γ, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Real.sq_sqrt h1t.le]; ring
      exact (sq_eq_one_iff.mp hnsq).resolve_right (by linarith [norm_nonneg (γ t)])
    · fin_cases i
      · exact (Real.sqrt_pos.mpr h1t).ne'
      · exact htz
  have hcont_sqrt : ContinuousAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) 0 :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)).continuousAt
  have hpos_lim : Tendsto (fun t : ℝ ↦ exAsymmetricLam (γ t)) (𝓝[>] 0) (𝓝 2) := by
    have hlim : Tendsto (fun t : ℝ ↦ 2 * (Real.sqrt (1 - t ^ 2) + t)) (𝓝[>] 0)
        (𝓝 (2 * (Real.sqrt (1 - (0 : ℝ) ^ 2) + 0))) :=
      (tendsto_const_nhds.mul (hcont_sqrt.tendsto.add tendsto_id)).mono_left nhdsWithin_le_nhds
    norm_num at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [ht.1, ht.2]))
    have hprod : 0 < Real.sqrt (1 - t ^ 2) * t := mul_pos hsqrt_pos ht.1
    simp [exAsymmetricLam, γ, hprod, abs_of_pos hsqrt_pos, abs_of_pos ht.1]
  have hneg_lim : Tendsto (fun t : ℝ ↦ exAsymmetricLam (γ t)) (𝓝[<] 0) (𝓝 1) := by
    have hlim : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2) - t) (𝓝[<] 0)
        (𝓝 (Real.sqrt (1 - (0 : ℝ) ^ 2) - 0)) :=
      (hcont_sqrt.tendsto.sub tendsto_id).mono_left nhdsWithin_le_nhds
    norm_num at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
    have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [ht.1, ht.2]))
    have hprod : ¬ (0 < γ t 0 * γ t 1) := by
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hsqrt_pos.le ht.2.le)
    rw [exAsymmetricLam, ite_eq_right_iff.mpr fun h ↦ absurd h hprod]
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_pos hsqrt_pos, abs_of_neg ht.2, sub_eq_add_neg]
  exact ⟨hmem, hpos_lim, hneg_lim, by norm_num⟩

/-- Extended orthant tail region $\widetilde{\mathcal{R}}_w = \prod_{i=1}^d \mathcal{U}_{w_i}$,
where $\mathcal{U}_{w_i} = [w_i / \|w\|_\infty, \infty)$ for $w_i \ge 0$ and
$(-\infty, w_i / \|w\|_\infty]$ for $w_i < 0$. -/
def extOrthantCone {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, if 0 ≤ w i then w i / linftyNorm w ≤ y i else y i ≤ w i / linftyNorm w}

/-- Characterization of membership in `extOrthantCone`. -/
@[simp, grind =]
theorem mem_extOrthantCone_iff {d : ℕ} {w y : EuclideanSpace ℝ (Fin d)} :
    y ∈ extOrthantCone w ↔
      ∀ i : Fin d, if 0 ≤ w i then w i / linftyNorm w ≤ y i else y i ≤ w i / linftyNorm w :=
  Iff.rfl

/-- Extended ray-scaling coefficient
$\tilde{\mathfrak{r}}_w = \sup\{\mathfrak{r} \in [0, 1] \mid
(\mathfrak{r}\widetilde{\mathcal{R}}_w \cap \partial\mathcal{G}) \ne \emptyset\}$. -/
def extRayScaleCoeff {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | r ∈ Set.Icc 0 1 ∧ ((r • extOrthantCone w) ∩ unitLevelSet g).Nonempty}

/-- Definitional unfolding of `extRayScaleCoeff`. -/
theorem extRayScaleCoeff_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    extRayScaleCoeff g w =
      sSup {r : ℝ | r ∈ Set.Icc 0 1 ∧ ((r • extOrthantCone w) ∩ unitLevelSet g).Nonempty} := rfl

/-- Pointwise equivalence between membership in `extOrthantCone w` and membership in the
positive-orthant cone `orthantCone (signScale hc w)` after sign reflection. -/
theorem mem_orthantCone_signScale_iff {d : ℕ} (w y : EuclideanSpace ℝ (Fin d)) :
    signScale (isSignVector_signVec w) y ∈ orthantCone (signScale (isSignVector_signVec w) w) ↔
      y ∈ extOrthantCone w := by
  simp only [mem_orthantCone_iff, mem_extOrthantCone_iff, linftyNorm_signScale, signScale_apply,
    signVec_apply]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : 0 ≤ w i
  · simp [hi]
  · have hlt : w i < 0 := lt_of_not_ge hi
    simp [hi, hlt, neg_div]

/-- `signScale` maps `extOrthantCone w` bijectively onto `orthantCone (signScale hc w)`. -/
theorem signScale_extOrthantCone_eq {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    signScale (isSignVector_signVec w) '' extOrthantCone w =
      orthantCone (signScale (isSignVector_signVec w) w) := by
  let hc := isSignVector_signVec w
  ext z
  exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ (mem_orthantCone_signScale_iff w y).mpr hy,
    fun hz ↦ ⟨signScale hc z, (mem_orthantCone_signScale_iff w (signScale hc z)).mp
      (by simpa [hc] using hz), signScale_involutive hc z⟩⟩

/-- The extended ray-scaling coefficient `extRayScaleCoeff g w` equals the positive-orthant
ray-scaling coefficient `rayScaleCoeff (g ∘ signScale hc) (signScale hc w)`. -/
theorem extRayScaleCoeff_eq_rayScaleCoeff {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    extRayScaleCoeff g w =
      rayScaleCoeff (g ∘ signScale (isSignVector_signVec w))
        (signScale (isSignVector_signVec w) w) := by
  let hc := isSignVector_signVec w
  simp only [extRayScaleCoeff_def, rayScaleCoeff_def]
  congr 1; ext r
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, ⟨y, hy, rfl⟩, hx⟩
    exact ⟨signScale hc (r • y), mem_smul_set.mpr ⟨signScale hc y,
      (mem_orthantCone_signScale_iff w y).mpr hy, (map_smul (signScale hc) r y).symm⟩,
      by simpa [mem_unitLevelSet_iff] using hx⟩
  · rintro ⟨x, ⟨y, hy, rfl⟩, hx⟩
    exact ⟨signScale hc (r • y), mem_smul_set.mpr ⟨signScale hc y,
      (mem_orthantCone_signScale_iff w (signScale hc y)).mp (by simpa [hc] using hy),
      (map_smul (signScale hc) r y).symm⟩, by simpa [mem_unitLevelSet_iff] using hx⟩

/-- Extended ray-scaling boundary link: if `X` has density `f` satisfying `HasGaugeConvergence f g`
with `limitSet g ⊆ [-1, 1]^d` and satisfies `HasExtendedADF P X Lam calL`, then for every
`w ∈ nonAxisSphere d`, $\Lambda(w) = \|w\|_\infty \cdot \tilde{\mathfrak{r}}_w^{-1}$. -/
theorem prop_extended_ADF_boundary_link {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {Lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {calL : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hX : Measurable X) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hg : HasGaugeConvergence f g) (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1})
    (hext : HasExtendedADF P X Lam calL)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ nonAxisSphere d) :
    Lam w = linftyNorm w * (extRayScaleCoeff g w)⁻¹ := by
  let hc := isSignVector_signVec w
  let T := signScale hc
  have hsub_c : limitSet (g ∘ T) ⊆ {x | linftyNorm x ≤ 1} := fun x hx ↦ by
    have hTx : linftyNorm (T x) ≤ 1 := hsub (by simpa [mem_limitSet_iff] using hx)
    simpa [T, linftyNorm_signScale] using hTx
  have hadf_c : HasAngularDependence P (fun ω ↦ T (X ω)) (fun u ↦ Lam (T u))
      (fun u ↦ calL (T u)) := fun u hu ↦ by
    obtain ⟨hL, htend⟩ := hext (T u)
      ((signScale_mem_nonAxisSphere_iff hc).mpr (positiveUnitSphere_subset_nonAxisSphere d hu))
    refine ⟨hL, htend.congr fun t ↦ ?_⟩
    simp only [T, forall_lt_signScale_eq hc X u t]
  have h_nw := angularDependence_eq_linftyNorm_mul_inv_rayScale
    (T.continuous.measurable.comp hX) (fun x ↦ hf_nonneg (T x))
    (hf_meas.comp T.continuous.measurable) (map_signScale_withDensity hX.aemeasurable hmap hc)
    (hasGaugeConvergence_comp_signScale hg hc) hsub_c hadf_c
    (signScale_signVec_mem_positiveUnitSphere_of_nonAxis hw)
  simpa [T, linftyNorm_signScale, extRayScaleCoeff_eq_rayScaleCoeff] using h_nw

/-- Extended ray-scaling boundary link expressed in terms of the positive-orthant exponential
gauge `gE` (`HasPosGaugeConvergence fE gE`) of the orthant-reflected vector `c X`. -/
theorem prop_extended_ADF_boundary_link_of_exp_gauge {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    {fE f gE g : EuclideanSpace ℝ (Fin d) → ℝ} {Lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {calL : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ nonAxisSphere d)
    (hX : Measurable X) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hg : HasGaugeConvergence f g) (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1})
    (hext : HasExtendedADF P X Lam calL)
    (hXE : AEMeasurable X_E P)
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧
      signScale (isSignVector_signVec w) (X ω) = expToLaplaceVec (X_E ω))
    (hmapE : P.map X_E = volume.withDensity (fun x ↦ ENNReal.ofReal (fE x)))
    (hfE_nonneg : ∀ x, 0 ≤ fE x)
    (hfE_cont : ContinuousOn fE {x | ∀ i : Fin d, Real.log 2 < x i})
    (hf_cont : ContinuousOn (f ∘ signScale (isSignVector_signVec w)) {x | ∀ i : Fin d, 0 < x i})
    (hgE : HasPosGaugeConvergence fE gE) :
    Lam w = linftyNorm w * (rayScaleCoeff gE (signScale (isSignVector_signVec w) w))⁻¹ ∧
      rayScaleCoeff gE (signScale (isSignVector_signVec w) w) = extRayScaleCoeff g w := by
  let hc := isSignVector_signVec w
  have hg_c := hasGaugeConvergence_comp_signScale hg hc
  have h_eq : ∀ u ∈ positiveUnitSphere d, (g ∘ signScale hc) u = gE u := fun u hu ↦
    prop_gauge_exp_laplace hXE hae hmapE (map_signScale_withDensity hX.aemeasurable hmap hc)
      hfE_nonneg (fun x ↦ hf_nonneg (signScale hc x)) hfE_cont hf_cont hg_c hgE hu
  have hg0 : (g ∘ signScale hc) 0 ≠ 1 := by rw [hg_c.map_zero]; exact zero_ne_one
  have hgE0 : gE 0 ≠ 1 := by rw [hgE.map_zero]; exact zero_ne_one
  have hray_eq : rayScaleCoeff gE (signScale hc w) = extRayScaleCoeff g w := by
    rw [rayScaleCoeff_eq_of_eqOn_positiveUnitSphere hg0 hgE0
        hg_c.smul_pos_gauge hgE.smul_pos_gauge h_eq
        (signScale_signVec_mem_positiveUnitSphere_of_nonAxis hw),
      extRayScaleCoeff_eq_rayScaleCoeff]
  have hlink := prop_extended_ADF_boundary_link hX hf_nonneg hf_meas hmap hg hsub hext hw
  rw [← hray_eq] at hlink
  exact ⟨hlink, hray_eq⟩

/-- Under `HasGaugeConvergence f g` with `limitSet g ⊆ [-1, 1]^d` and `HasExtendedADF P X Lam calL`,
every `w ∈ nonAxisSphere d` satisfies $\|w\|_\infty \le \Lambda(w) \le g(w)$. -/
theorem corol_gauge_adf_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {Lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {calL : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hX : Measurable X) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hg : HasGaugeConvergence f g) (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1})
    (hext : HasExtendedADF P X Lam calL)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ nonAxisSphere d) :
    linftyNorm w ≤ Lam w ∧ Lam w ≤ g w := by
  have hlink := prop_extended_ADF_boundary_link hX hf_nonneg hf_meas hmap hg hsub hext hw
  have hw0 : w ≠ 0 := fun h0 ↦
    zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp (mem_nonAxisSphere_iff.mp hw).1 :
      (0 : ℝ) = 1)
  have hwi : 0 < linftyNorm w := linftyNorm_pos_of_ne_zero hw0
  have hwg : linftyNorm w ≤ g w := hg.linftyNorm_le_of_limitSet_subset hsub w
  have hgw_pos : 0 < g w := lt_of_lt_of_le hwi hwg
  let r₀ : ℝ := linftyNorm w / g w; have hr₀_pos : 0 < r₀ := div_pos hwi hgw_pos
  have hy₀_mem : (linftyNorm w)⁻¹ • w ∈ extOrthantCone w := fun i ↦ by
    by_cases hi : 0 ≤ w i <;> simp [hi, div_eq_inv_mul]
  have hr₀_mem :
      r₀ ∈ {r : ℝ | r ∈ Set.Icc 0 1 ∧ ((r • extOrthantCone w) ∩ unitLevelSet g).Nonempty} := by
    refine ⟨⟨hr₀_pos.le, (div_le_one hgw_pos).mpr hwg⟩, ⟨(g w)⁻¹ • w, ?_, ?_⟩⟩
    · refine mem_smul_set.mpr ⟨(linftyNorm w)⁻¹ • w, hy₀_mem, ?_⟩
      rw [smul_smul]; congr 1; dsimp only [r₀]; field_simp [hwi.ne', hgw_pos.ne']
    · rw [mem_unitLevelSet_iff, hg.smul_pos_gauge (inv_pos.mpr hgw_pos) w,
        inv_mul_cancel₀ hgw_pos.ne']
  have hr₀_le : r₀ ≤ extRayScaleCoeff g w := le_csSup ⟨1, fun _ hr ↦ hr.1.2⟩ hr₀_mem
  have hr_le1 : extRayScaleCoeff g w ≤ 1 := csSup_le ⟨r₀, hr₀_mem⟩ fun _ hr ↦ hr.1.2
  have hr_pos : 0 < extRayScaleCoeff g w := lt_of_lt_of_le hr₀_pos hr₀_le
  rw [hlink]
  refine ⟨?_, ?_⟩
  · calc linftyNorm w = linftyNorm w * 1 := (mul_one _).symm
      _ ≤ linftyNorm w * (extRayScaleCoeff g w)⁻¹ :=
          mul_le_mul_of_nonneg_left ((one_le_inv₀ hr_pos).mpr hr_le1) hwi.le
  · calc linftyNorm w * (extRayScaleCoeff g w)⁻¹ ≤ linftyNorm w * r₀⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hr₀_pos hr₀_le) hwi.le
      _ = g w := by dsimp only [r₀]; field_simp [hwi.ne', hgw_pos.ne']

end ExtendedADFTheory

end Papers.arxiv_2406_19936
