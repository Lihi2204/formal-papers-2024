module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaus Vertovec, Kostas Margellos, Maria
   Prandini, "Finite sample learning of moving targets", arXiv:2408.04406v2,
   https://arxiv.org/abs/2408.04406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_04406.MovingTargetCertificate
public import Papers.arxiv_2408_04406.PolytopeMILP

/-!
# Autonomous Emergency Braking Case Study and Redundant Sample Discarding

Formalization of the Autonomous Emergency Braking (AEB) problem setup, polytope facet reduction,
redundant-sample discarding, and continuous intended-domain non-vacuity witness in Section 5.1 of
`arXiv:2408.04406v2` (`5-NumericalExample.tex`):

- **AEB kinematic safety region and labeling mechanism** (`aebSafeSet`, `aebLabel`, Eqs. (37)–(38)):
  for measurement vector $x = (l, v^2) \in \mathbb{R}^2$, vehicle mass $\mathfrak{m} > 0$, and
  braking force $F > 0$, $x$ is safe iff $\frac{1}{2} v^2 \frac{\mathfrak{m}}{F} \le l$.
- **Rotated polytope parameterization and single-facet reduction** (`aebRotationMatrix`,
  `aebHalfPlane_eq_aebSafeSet_of_tan`, `convexPolytope_one_eq_halfPlane`, Eq. (39)):
  for $\theta = \arctan(\mathfrak{m} / (2F))$, the third facet $a_3 = (-\cos\theta, -\sin\theta)$
  carves out the exact AEB safety half-plane.
- **VC dimension $d = 1$ for parallel half-planes** (`parallelHalfPlanes`,
  `hasVCDimLe_parallelHalfPlanes_one`): fixing the facet normal $a \in \mathbb{R}^n$ reduces the
  hypothesis class to translated half-planes of VC dimension at most $1$.
- **Exact redundant-sample discarding** (`aeb_disagreement_clamped_le`,
  `aeb_discard_redundant_samples_eq`): clamping the half-plane threshold to
  $[\min_{i \in I_0} \langle a, x_i \rangle, \max_{i \in I_1} \langle a, x_i \rangle]$ never
  increases empirical disagreement, and samples outside this overlap strip have invariant
  agreement across all active thresholds and can be discarded prior to solving the MILP.
- **Joint intended-domain non-vacuity** (`exists_intended_domain_movingTarget_witness`):
  explicit continuous probability measure on $\mathbb{R}^2$, countable measurable VC-1 half-plane
  class, and time-varying AEB targets with $0 < \underline{\mu} \le \mu \le \overline{\mu} < 1 / 4$.

## Main declarations

- `Papers.arxiv_2408_04406.aebSafeSet`, `Papers.arxiv_2408_04406.aebLabel`
- `Papers.arxiv_2408_04406.aebRotationMatrix`,
  `Papers.arxiv_2408_04406.aebHalfPlane_eq_aebSafeSet_of_tan`
- `Papers.arxiv_2408_04406.parallelHalfPlanes`,
  `Papers.arxiv_2408_04406.hasVCDimLe_parallelHalfPlanes_one`
- `Papers.arxiv_2408_04406.aeb_disagreement_clamped_le`,
  `Papers.arxiv_2408_04406.aeb_discard_redundant_samples_eq`
- `Papers.arxiv_2408_04406.exists_intended_domain_movingTarget_witness`

## Source correspondence

Corresponds to `5-NumericalExample.tex` (`arXiv:2408.04406v2`):
- Eqs. (37)–(38): `aebSafeSet`, `aebLabel`.
- Eq. (39) (matrix $A$ and facet $a_3$): `aebRotationMatrix`,
  `aebHalfPlane_eq_aebSafeSet_of_tan`, `hasVCDimLe_parallelHalfPlanes_one`.
- Section 5.1 redundant sample discarding: `aeb_disagreement_clamped_le`,
  `aeb_discard_redundant_samples_eq`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace symmDiff

namespace Papers.arxiv_2408_04406

/-! ### 1. AEB Safety Set and Rotated Polytope Facet Equivalence -/

section AEBSafetySet

/-- Kinematic safety region
$\{x = (l, v^2) \in \mathbb{R}^2 : \frac{1}{2} v^2 \frac{\mathfrak{m}}{F} \le l\}$
in the Autonomous Emergency Braking example (`arXiv:2408.04406v2`, Eq. (37)). -/
def aebSafeSet (mass force : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) * x 1 * (mass / force) ≤ x 0}

/-- Definitional expansion of `aebSafeSet`. -/
lemma aebSafeSet_def (mass force : ℝ) :
    aebSafeSet mass force =
      {x : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) * x 1 * (mass / force) ≤ x 0} := rfl

/-- Membership characterization for `aebSafeSet`. -/
@[simp, grind =]
lemma mem_aebSafeSet_iff {mass force : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ aebSafeSet mass force ↔ (1 / 2 : ℝ) * x 1 * (mass / force) ≤ x 0 := Iff.rfl

/-- Time-varying AEB binary labeling function $f_i(x) \in \{0, 1\}$
(`arXiv:2408.04406v2`, Eq. (38)). -/
def aebLabel (mass force : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  indicatorOfSupport (aebSafeSet mass force)

/-- Explicit piecewise evaluation of `aebLabel` (`arXiv:2408.04406v2`, Eq. (38)). -/
theorem aebLabel_eq_ite (mass force : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    aebLabel mass force x =
      if (1 / 2 : ℝ) * x 1 * (mass / force) ≤ x 0 then 1 else 0 := by
  by_cases hx : x ∈ aebSafeSet mass force
  · rw [aebLabel, indicatorOfSupport_of_mem hx, ite_eq_left]
    exact hx
  · rw [aebLabel, indicatorOfSupport_of_notMem hx, ite_eq_right]
    intro h; exact absurd h hx

/-- The 4-facet rotation matrix $A(\theta)$ parameterizing the 2D convex polytope in Section 5.1
(`arXiv:2408.04406v2`, Eq. (39)); index `2 : Fin 4` is the active facet $a_3 = [-\cos\theta,
-\sin\theta]$. -/
def aebRotationMatrix (θ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => !₂[Real.cos θ, Real.sin θ]
  | ⟨1, _⟩ => !₂[-Real.sin θ, Real.cos θ]
  | ⟨2, _⟩ => !₂[-Real.cos θ, -Real.sin θ]
  | ⟨3, _⟩ => !₂[Real.sin θ, -Real.cos θ]

/-- A single-facet `convexPolytope` equals the closed half-space `{x | ⟪a, x⟫ + b ≤ 0}`. -/
theorem convexPolytope_one_eq_halfPlane {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    convexPolytope (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) =
      {x : EuclideanSpace ℝ (Fin n) | inner ℝ a x + b ≤ 0} := by
  ext x
  simp only [mem_convexPolytope_iff, Fin.forall_fin_one, Set.mem_ofPred_eq]

/-- When $\cos\theta > 0$ and $\tan\theta = -\mathfrak{m} / (2F)$, the active facet half-plane
$\{x \in \mathbb{R}^2 : \langle a_3(\theta), x \rangle \le 0\}$ coincides with
`aebSafeSet mass force` (`arXiv:2408.04406v2`, Section 5.1). -/
theorem aebHalfPlane_eq_aebSafeSet_of_tan {mass force θ : ℝ}
    (hcos : 0 < Real.cos θ) (htan : Real.tan θ = -(mass / (2 * force))) :
    {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (aebRotationMatrix θ 2) x ≤ 0} =
      aebSafeSet mass force := by
  ext x
  rw [Set.mem_ofPred_eq, mem_aebSafeSet_iff]
  have hinner : inner ℝ (aebRotationMatrix θ 2) x =
      -Real.cos θ * x 0 - Real.sin θ * x 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [aebRotationMatrix, mul_comm, sub_eq_add_neg]
  have hsin : Real.sin θ = -(Real.cos θ * (mass / (2 * force))) := by
    rw [← mul_neg, ← htan, Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne']
  rw [hinner, hsin]
  have hfact : -Real.cos θ * x 0 - -(Real.cos θ * (mass / (2 * force))) * x 1 =
      Real.cos θ * ((1 / 2 : ℝ) * x 1 * (mass / force) - x 0) := by ring_nf
  rw [hfact, mul_nonpos_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro hle
    exact Or.inl ⟨hcos.le, by linarith⟩

/-- Borel measurability of `aebSafeSet mass force`. -/
theorem measurableSet_aebSafeSet (mass force : ℝ) :
    MeasurableSet (aebSafeSet mass force) := by
  have h0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  exact measurableSet_le ((measurable_const.mul h1).mul measurable_const) h0

end AEBSafetySet

/-! ### 2. VC Dimension $d = 1$ for Parallel Half-Planes -/

section ParallelHalfPlanesVC

/-- Family of all parallel closed half-planes `{x : EuclideanSpace ℝ (Fin n) | ⟪a, x⟫ + b ≤ 0}`
for a fixed facet normal `a` and varying offset `b : ℝ`. -/
def parallelHalfPlanes {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {H | ∃ b : ℝ, H = {x : EuclideanSpace ℝ (Fin n) | inner ℝ a x + b ≤ 0}}

/-- Every half-plane `{x | ⟪a, x⟫ + b ≤ 0}` is Borel measurable. -/
theorem measurableSet_halfPlane {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | inner ℝ a x + b ≤ 0} := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ a x + b :=
    (continuous_const.inner continuous_id).add continuous_const
  exact isClosed_le hcont continuous_const |>.measurableSet

/-- **Single-facet VC dimension bound (`d = 1`)** (`arXiv:2408.04406v2`, Section 5.1):
fixing the facet normal `a` reduces the hypothesis class `parallelHalfPlanes a` to VC dimension at
most `1`. -/
theorem hasVCDimLe_parallelHalfPlanes_one {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.HasVCDimLe (parallelHalfPlanes a) 1 := by
  intro S hS hshat
  let proj : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ inner ℝ a x
  let S' : Finset ℝ := S.image proj
  have hS'_card : S'.card = S.card := by
    by_contra hne
    have hlt : S'.card < S.card := lt_of_le_of_ne Finset.card_image_le hne
    obtain ⟨x₁, hx₁, x₂, hx₂, hneq, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      hlt (fun x hx ↦ Finset.mem_image_of_mem proj hx)
    obtain ⟨H, hH_mem, hH⟩ := hshat (T := {x₁}) (Set.singleton_subset_iff.mpr hx₁)
    rcases hH_mem with ⟨b, rfl⟩
    have hx1_mem : x₁ ∈ (S : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | inner ℝ a x + b ≤ 0} := by
      rw [hH]; exact mem_singleton x₁
    have hx2_nmem : x₂ ∉ (S : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | inner ℝ a x + b ≤ 0} := by
      rw [hH]; simp [hneq.symm]
    have hle1 : proj x₁ + b ≤ 0 := hx1_mem.2
    have hgt2 : ¬ (proj x₂ + b ≤ 0) := fun h ↦ hx2_nmem ⟨hx₂, h⟩
    dsimp [proj] at heq hle1 hgt2
    linarith
  have hshat' : ProbabilityTheory.ShattersSet (Set.range Set.Iic) (S' : Set ℝ) := by
    intro T' hT'
    let T : Set (EuclideanSpace ℝ (Fin n)) := (S : Set (EuclideanSpace ℝ (Fin n))) ∩ (proj ⁻¹' T')
    obtain ⟨_, hH_mem, hEq⟩ := hshat (T := T) inter_subset_left
    rcases hH_mem with ⟨b, rfl⟩
    refine ⟨Set.Iic (-b), ⟨-b, rfl⟩, ?_⟩
    ext r
    simp only [S', Finset.coe_image, mem_inter_iff, mem_image, Finset.mem_coe, Set.mem_Iic]
    constructor
    · rintro ⟨⟨x, hxS, rfl⟩, hr⟩
      dsimp [proj] at hr
      have hx_mem : x ∈ (S : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | inner ℝ a x + b ≤ 0} :=
        ⟨hxS, by rw [Set.mem_ofPred_eq]; linarith⟩
      rw [hEq] at hx_mem
      exact hx_mem.2
    · intro hrT'
      have hrS' : r ∈ (S' : Set ℝ) := hT' hrT'
      rw [Finset.mem_coe, Finset.mem_image] at hrS'
      obtain ⟨x, hxS, rfl⟩ := hrS'
      have hxT : x ∈ T := ⟨hxS, hrT'⟩
      rw [← hEq] at hxT
      refine ⟨⟨x, hxS, rfl⟩, ?_⟩
      have hle : inner ℝ a x + b ≤ 0 := hxT.2
      dsimp [proj]; linarith
  exact ProbabilityTheory.hasVCDimLe_closedLeftHalfRays_one S' (hS'_card.trans hS) hshat'

end ParallelHalfPlanesVC

/-! ### 3. Exact Redundant-Sample Discarding for Fixed-Normal Half-Planes -/

section RedundantSampleDiscarding

variable {n m : ℕ}

/-- Half-plane `{x : EuclideanSpace ℝ (Fin n) | ⟪a, x⟫ ≤ t}` parameterized by threshold `t : ℝ`. -/
def halfPlaneThreshold (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | inner ℝ a x ≤ t}

/-- Clamping the half-plane threshold `t` to `[tMin, tMax]` (where `tMin` lies strictly below
all negative-label scores $I_0$ and `tMax` bounds all positive-label scores $I_1$) never increases
empirical disagreement (`arXiv:2408.04406v2`, Section 5.1, Figure 4). -/
theorem aeb_disagreement_clamped_le (a : EuclideanSpace ℝ (Fin n))
    (fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n))) (x : Fin m → EuclideanSpace ℝ (Fin n))
    {tMin tMax : ℝ}
    (htMin : ∀ i : Fin m, x i ∉ fSeq i → tMin < inner ℝ a (x i))
    (htMax : ∀ i : Fin m, x i ∈ fSeq i → inner ℝ a (x i) ≤ tMax)
    (t : ℝ) :
    sampleDisagreement fSeq (halfPlaneThreshold a (max tMin (min t tMax))) x ≤
      sampleDisagreement fSeq (halfPlaneThreshold a t) x := by
  rw [sampleDisagreement_def, sampleDisagreement_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  let s : ℝ := inner ℝ a (x i)
  let t' : ℝ := max tMin (min t tMax)
  by_cases hf : x i ∈ fSeq i
  · by_cases hst : s ≤ t
    · have hs_le_t' : s ≤ t' :=
        le_max_of_le_right (le_min hst (htMax i hf))
      have hmem' : x i ∈ halfPlaneThreshold a t' := hs_le_t'
      rw [indicatorOfSupport_of_mem hf, indicatorOfSupport_of_mem hmem', sub_self, abs_zero]
      exact abs_nonneg _
    · push Not at hst
      have hnmem : x i ∉ halfPlaneThreshold a t := not_le.mpr hst
      rw [indicatorOfSupport_of_mem hf, indicatorOfSupport_of_notMem hnmem, sub_zero, abs_one]
      rcases indicatorOfSupport_zero_or_one (halfPlaneThreshold a t') (x i) with h | h <;>
        rw [h] <;> norm_num
  · by_cases hst : s ≤ t
    · have hmem : x i ∈ halfPlaneThreshold a t := hst
      rw [indicatorOfSupport_of_notMem hf, indicatorOfSupport_of_mem hmem]
      rcases indicatorOfSupport_zero_or_one (halfPlaneThreshold a t') (x i) with h | h <;>
        rw [h]; norm_num
    · push Not at hst
      have ht'_lt : t' < s :=
        max_lt (htMin i hf) (min_lt_of_left_lt hst)
      have hnmem' : x i ∉ halfPlaneThreshold a t' := not_le.mpr ht'_lt
      have hnmem : x i ∉ halfPlaneThreshold a t := not_le.mpr hst
      rw [indicatorOfSupport_of_notMem hf, indicatorOfSupport_of_notMem hnmem',
        indicatorOfSupport_of_notMem hnmem]

/-- **Redundant sample discarding invariance** (`arXiv:2408.04406v2`, Section 5.1, Figure 4):
for any active threshold $t \in [t_{\min}, t_{\max}]$ between the minimum score of negative-label
samples $I_0$ and the maximum score of positive-label samples $I_1$, every positive-label sample in
the cyan region ($\langle a, x_i \rangle < t_{\min}$) and every negative-label sample in the magenta
region ($t_{\max} < \langle a, x_i \rangle$) contributes zero disagreement, so total sample
disagreement equals the disagreement over the kept boundary strip $\{i : t_{\min} \le \langle a, x_i
\rangle \le t_{\max}\}$. -/
theorem aeb_discard_redundant_samples_eq (a : EuclideanSpace ℝ (Fin n))
    (fSeq : Fin m → Set (EuclideanSpace ℝ (Fin n))) (x : Fin m → EuclideanSpace ℝ (Fin n))
    {tMin tMax t : ℝ}
    (htMin : ∀ i : Fin m, x i ∉ fSeq i → tMin ≤ inner ℝ a (x i))
    (htMax : ∀ i : Fin m, x i ∈ fSeq i → inner ℝ a (x i) ≤ tMax)
    (ht_lo : tMin ≤ t) (ht_hi : t ≤ tMax) :
    (m : ℝ) * sampleDisagreement fSeq (halfPlaneThreshold a t) x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ tMin ≤ inner ℝ a (x i) ∧ inner ℝ a (x i) ≤ tMax),
        |indicatorOfSupport (fSeq i) (x i) -
          indicatorOfSupport (halfPlaneThreshold a t) (x i)| := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sampleDisagreement_def]
  · rw [sampleDisagreement_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
      one_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hstrip
    · rfl
    · rw [not_and_or] at hstrip
      rcases hstrip with hlt | hgt
      · push Not at hlt
        have hf : x i ∈ fSeq i := by
          by_contra hnf
          linarith [htMin i hnf]
        have hmem : x i ∈ halfPlaneThreshold a t := by
          change inner ℝ a (x i) ≤ t; linarith
        simp [hf, hmem]
      · push Not at hgt
        have hnf : x i ∉ fSeq i := fun hf ↦ by linarith [htMax i hf]
        have hnmem : x i ∉ halfPlaneThreshold a t := by
          change ¬ (inner ℝ a (x i) ≤ t); linarith
        simp [hnf, hnmem]

end RedundantSampleDiscarding

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint intended-domain non-vacuity of Theorem 3.1 (`movingTarget_pac_certificate`)**:
on the continuous 2D Euclidean state space `EuclideanSpace ℝ (Fin 2)` equipped with the normalized
Lebesgue product probability measure on $[0, 1]^2$, there exist a countable Borel-measurable
VC-dimension-`1` concept class `ℋ ⊆ parallelHalfPlanes a`, a sequence of distinct AEB-type
half-plane targets $f_1, \dots, f_m, f_{m+1} \in \mathcal{H}$ with strictly positive target drift
$0 < \underline{\mu} \le \mu \le \overline{\mu} < 1 / 4$, sample size
$m \ge \mathrm{movingTargetSampleBound}(1, \varepsilon, \delta, \underline{\mu}, \overline{\mu})$,
and a measurable minimal-disagreement selector $h_m(x) \in M_m(x)$ satisfying all hypotheses and
conclusions of `movingTarget_pac_certificate`. -/
theorem exists_intended_domain_movingTarget_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
      (m d : ℕ) (ℋ : Set (Set (EuclideanSpace ℝ (Fin 2))))
      (fSeq : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
      (fNext : Set (EuclideanSpace ℝ (Fin 2)))
      (μUnder μBar ε δ : ℝ)
      (hSeq : (Fin m → EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2))),
      ℋ.Countable ∧
      (∀ H ∈ ℋ, MeasurableSet H) ∧
      ProbabilityTheory.HasVCDimLe ℋ d ∧
      (∀ i, fSeq i ∈ ℋ) ∧
      fNext ∈ ℋ ∧
      TargetDriftBounds P fSeq fNext μUnder μBar ∧
      μBar < 1 / 4 ∧
      0 < ε ∧ ε < 1 ∧
      0 < δ ∧ δ < 1 ∧
      movingTargetSampleBound d ε δ μUnder μBar ≤ (m : ℝ) ∧
      (∀ x, hSeq x ∈ minDisagreementSet ℋ fSeq x) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
        {x : Fin m → EuclideanSpace ℝ (Fin 2) |
          probDisagreement P fNext (hSeq x) ≤ 4 * μBar + ε} := by
  let a : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[p.1, p.2]
  have hφ_meas : Measurable φ := by
    have hvec : Measurable fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ) := by
      refine Measurable.of_eval fun i ↦ ?_
      fin_cases i
      · exact measurable_fst
      · exact measurable_snd
    exact (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp hvec
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))).map φ
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    have h1 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    exact ⟨by
      dsimp [P₀]
      rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩
  let H₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | inner ℝ a x + (-1 / 2) ≤ 0}
  let H₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | inner ℝ a x + (-3 / 5) ≤ 0}
  let ℋ : Set (Set (EuclideanSpace ℝ (Fin 2))) := {H₀, H₁}
  have hℋ_count : ℋ.Countable := (Set.toFinite ℋ).countable
  have hℋ_meas : ∀ H ∈ ℋ, MeasurableSet H := by
    intro H hH
    rcases hH with rfl | rfl
    · exact measurableSet_halfPlane a (-1 / 2)
    · exact measurableSet_halfPlane a (-3 / 5)
  have hℋ_sub : ℋ ⊆ parallelHalfPlanes a := by
    intro H hH
    rcases hH with rfl | rfl
    · exact ⟨-1 / 2, rfl⟩
    · exact ⟨-3 / 5, rfl⟩
  have hℋ_vc : ProbabilityTheory.HasVCDimLe ℋ 1 :=
    fun S hS hshat ↦ hasVCDimLe_parallelHalfPlanes_one a S hS fun {T} hT ↦
      let ⟨C, hC, hEq⟩ := hshat hT
      ⟨C, hℋ_sub hC, hEq⟩
  have hsymm_eq : H₀ ∆ H₁ = {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 < x 0 ∧ x 0 ≤ 3 / 5} := by
    ext x
    have ha_inner : inner ℝ a x = x 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [a]
    simp only [H₀, H₁, mem_symmDiff, Set.mem_ofPred_eq, ha_inner]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact Or.inr ⟨by linarith, by linarith⟩
  have hprob_symm : probDisagreement P₀ H₀ H₁ = 1 / 10 := by
    rw [probDisagreement_def, hsymm_eq]
    have hpre : φ ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 < x 0 ∧ x 0 ≤ 3 / 5} =
        Ioc (1 / 2 : ℝ) (3 / 5) ×ˢ univ := by
      ext p
      simp [φ]
    have hmeas_strip :
        MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 < x 0 ∧ x 0 ≤ 3 / 5} :=
      measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
    have hinter : Ioc (1 / 2 : ℝ) (3 / 5) ∩ Icc 0 1 = Ioc (1 / 2) (3 / 5) := by
      ext y; simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨by linarith, by linarith⟩⟩⟩
    dsimp [P₀]
    rw [measureReal_def, Measure.map_apply hφ_meas hmeas_strip,
      hpre, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc,
      Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc]
    norm_num [ENNReal.toReal_ofReal]
  let ε : ℝ := 1 / 2
  let δ : ℝ := 1 / 2
  let μUnder : ℝ := 1 / 20
  let μBar : ℝ := 3 / 20
  let m : ℕ := ⌈movingTargetSampleBound 1 ε δ μUnder μBar⌉₊ + 1
  have hm_ge : movingTargetSampleBound 1 ε δ μUnder μBar ≤ (m : ℝ) := by
    have h1 : movingTargetSampleBound 1 ε δ μUnder μBar ≤
        (⌈movingTargetSampleBound 1 ε δ μUnder μBar⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈movingTargetSampleBound 1 ε δ μUnder μBar⌉₊ : ℝ) ≤ (m : ℝ) := by
      dsimp [m]; push_cast; linarith
    exact h1.trans h2
  let fSeq : Fin m → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ H₀
  let fNext : Set (EuclideanSpace ℝ (Fin 2)) := H₁
  have hdrift : TargetDriftBounds P₀ fSeq fNext μUnder μBar := by
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have havg : avgTargetDrift P₀ fSeq fNext = 1 / 10 := by
      rw [avgTargetDrift_def]
      simp_rw [fSeq, fNext, hprob_symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    exact
      { μUnder_pos := by dsimp [μUnder]; norm_num
        μUnder_le := by rw [havg]; dsimp [μUnder]; norm_num
        le_μBar := by rw [havg]; dsimp [μBar]; norm_num
        μBar_lt_one := by dsimp [μBar]; norm_num }
  let hSeq : (Fin m → EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ if sampleDisagreement fSeq H₀ x ≤ sampleDisagreement fSeq H₁ x then H₀ else H₁
  have hh_mem : ∀ x, hSeq x ∈ minDisagreementSet ℋ fSeq x := by
    intro x
    dsimp [hSeq]
    split_ifs with hle
    · refine ⟨Or.inl rfl, fun h' hh' ↦ ?_⟩
      rcases hh' with rfl | rfl
      · exact le_rfl
      · exact hle
    · push Not at hle
      refine ⟨Or.inr rfl, fun h' hh' ↦ ?_⟩
      rcases hh' with rfl | rfl
      · exact hle.le
      · exact le_rfl
  have hmeas_err : Measurable fun x : Fin m → EuclideanSpace ℝ (Fin 2) ↦
      probDisagreement P₀ fNext (hSeq x) := by
    have heq : (fun x : Fin m → EuclideanSpace ℝ (Fin 2) ↦ probDisagreement P₀ fNext (hSeq x)) =
        fun x ↦ if sampleDisagreement fSeq H₀ x ≤ sampleDisagreement fSeq H₁ x then
          probDisagreement P₀ fNext H₀ else probDisagreement P₀ fNext H₁ := by
      ext x; dsimp [hSeq]; split_ifs <;> rfl
    rw [heq]
    have hm0 : Measurable fun x : Fin m → EuclideanSpace ℝ (Fin 2) ↦
        sampleDisagreement fSeq H₀ x := by
      simp only [fSeq, sampleDisagreement_const]
      exact measurable_empDisagreement (hℋ_meas H₀ (Or.inl rfl)) (hℋ_meas H₀ (Or.inl rfl))
    have hm1 : Measurable fun x : Fin m → EuclideanSpace ℝ (Fin 2) ↦
        sampleDisagreement fSeq H₁ x := by
      simp only [fSeq, sampleDisagreement_const]
      exact measurable_empDisagreement (hℋ_meas H₀ (Or.inl rfl)) (hℋ_meas H₁ (Or.inr rfl))
    exact Measurable.ite (measurableSet_le hm0 hm1) measurable_const measurable_const
  exact ⟨P₀, hP₀_prob, m, 1, ℋ, fSeq, fNext, μUnder, μBar, ε, δ, hSeq,
    hℋ_count, hℋ_meas, hℋ_vc, fun _ ↦ Or.inl rfl, Or.inr rfl, hdrift,
    by dsimp [μBar]; norm_num, by dsimp [ε]; norm_num, by dsimp [ε]; norm_num,
    by dsimp [δ]; norm_num, by dsimp [δ]; norm_num, hm_ge, hh_mem,
    movingTarget_pac_certificate P₀ hℋ_count hℋ_meas hℋ_vc (fun _ ↦ Or.inl rfl)
      (Or.inr rfl) hdrift (by dsimp [ε]; norm_num)
      (by dsimp [δ]; norm_num) (by dsimp [δ]; norm_num)
      hm_ge hSeq hh_mem hmeas_err⟩

end NonVacuity

end Papers.arxiv_2408_04406
