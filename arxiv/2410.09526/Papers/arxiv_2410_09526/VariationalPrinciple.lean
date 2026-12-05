module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hristina Topalova and Nadia Zlateva, "Generic continuity of the perturbed minima of certain
parametric optimization problems", arXiv:2410.09526 (v1), https://arxiv.org/abs/2410.09526v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2410_09526.Foundations

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Fixed-Parameter Variational Principle (`arXiv:2410.09526`)

Perturbation stability of `ε`-argmin sublevel sets and the fixed-parameter Baire-category
variational principle following Section 2 of Hristina Topalova and Nadia Zlateva,
*Generic continuity of the perturbed minima of certain parametric optimization problems*
(`arXiv:2410.09526v1`):

- Inclusion `Ω_{f + g}(ε / 3) ⊆ Ω_f(ε)` for any proper bounded-below extended-real objective `f`
  and any real perturbation `g` uniformly bounded in absolute value below `ε / 3`
  (`Papers.arxiv_2410_09526.epsArgmin_add_subset_of_abs_le`,
  `Papers.arxiv_2410_09526.epsArgmin_add_subset_of_ciSup_lt`, and
  `Papers.arxiv_2410_09526.epsArgmin_add_bcf_subset`).
- Slice-diameter perturbation sets `M_n` at a fixed parameter `p : P` with positive diameter
  thresholds `1 / (n + 1)` (`Papers.arxiv_2410_09526.perturbationSliceDiamSet`),
  together with their density (`Papers.arxiv_2410_09526.dense_perturbationSliceDiamSet`)
  and openness (`Papers.arxiv_2410_09526.isOpen_perturbationSliceDiamSet`).
- Existence of a dense `G_δ` subset `U ⊆ G` of perturbations for which `f p + eval g p` attains its
  strong minimum and global infimum on a complete metric state space `X`
  (`Papers.arxiv_2410_09526.exists_dense_isGδ_isStrongMin_at`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_isStrongMin`), along with the
  additive-group corollaries for `IsWeakPerturbationSpace`
  (`Papers.arxiv_2410_09526.exists_dense_isGδ_isStrongMin_at_of_weak`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_isStrongMin_of_weak`).

## Main declarations

- `Papers.arxiv_2410_09526.epsArgmin_add_subset_of_abs_le`,
  `Papers.arxiv_2410_09526.epsArgmin_add_subset_of_ciSup_lt`,
  `Papers.arxiv_2410_09526.epsArgmin_add_bcf_subset`
- `Papers.arxiv_2410_09526.perturbationSliceDiamSet`,
  `Papers.arxiv_2410_09526.perturbationSliceDiamSet_def`,
  `Papers.arxiv_2410_09526.mem_perturbationSliceDiamSet_iff`,
  `Papers.arxiv_2410_09526.dense_perturbationSliceDiamSet`,
  `Papers.arxiv_2410_09526.isOpen_perturbationSliceDiamSet`
- `Papers.arxiv_2410_09526.exists_dense_isGδ_isStrongMin_at`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_isStrongMin`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_isStrongMin_at_of_weak`,
  `Papers.arxiv_2410_09526.exists_dense_isGδ_isStrongMin_of_weak`

## Source correspondence

- `var.tex`: Section 2, stability of
  `ε`-argmin sublevel sets under uniformly small perturbations,
  slice-diameter perturbation sets `M_n`, and the fixed-parameter variational
  principle.

## Formalization Notes

- In `arXiv:2410.09526v1`, `intro-a.tex` states condition (iii) on a convex
  cone `G` only at the origin (`‖g_p‖_∞ ≤ c(p) ρ(g, 0)`), whereas the openness step in `var.tex`
  (lines 64–70) applies this bound to differences `g'_p - g_p` for `g, g' ∈ G`. On additive groups
  the two conditions coincide (`exists_dense_isGδ_isStrongMin_of_weak` via
  `IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup`), while for general convex cones
  `IsPerturbationSpace` records the two-point Lipschitz bound
  `|eval g₁ p x - eval g₂ p x| ≤ c * dist g₁ g₂` needed for openness of `perturbationSliceDiamSet`;
  see `Papers/arxiv_2410_09526/Counterexample.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_09526

/-! ### 1. Perturbation Stability of `ε`-Argmin Sublevel Sets -/

section EpsArgminStability

/-- Adding a real-valued function `g : X → ℝ` uniformly bounded in absolute value by `C < ε / 3` to
a proper bounded-below objective `f : X → EReal` maps `(ε / 3)`-approximate minimizers of `f + g`
into `ε`-approximate minimizers of `f`. -/
theorem epsArgmin_add_subset_of_abs_le {X : Type*} {f : X → EReal} (hf : IsProperBddBelow f)
    {g : X → ℝ} {ε C : ℝ} (hC : C < ε / 3) (hg : ∀ x, |g x| ≤ C) :
    epsArgmin (fun x ↦ f x + (g x : EReal)) (ε / 3) ⊆ epsArgmin f ε := by
  intro x hx
  rw [mem_epsArgmin_iff] at hx ⊢
  obtain ⟨y₀, hy₀⟩ := hf.exists_lt_iInf_add (sub_pos.mpr hC)
  have h_inf_le : (⨅ y, (f y + (g y : EReal))) ≤ (⨅ y, f y) + ((ε / 3 : ℝ) : EReal) :=
    calc
      (⨅ y, (f y + (g y : EReal))) ≤ f y₀ + (g y₀ : EReal) :=
        iInf_le (fun y ↦ f y + (g y : EReal)) y₀
      _ ≤ ((⨅ y, f y) + ((ε / 3 - C : ℝ) : EReal)) + (C : EReal) :=
        add_le_add hy₀.le (EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans (hg y₀)))
      _ = (⨅ y, f y) + ((ε / 3 : ℝ) : EReal) := by
        rw [← hf.coe_toReal_iInf]
        simp only [← EReal.coe_add]
        congr 1
        ring
  calc
    f x = f x + (g x : EReal) + ((-g x : ℝ) : EReal) := by
      cases f x with
      | bot => simp
      | coe r =>
        simp only [← EReal.coe_add]
        congr 1
        ring
      | top => simp
    _ ≤ ((⨅ y, (f y + (g y : EReal))) + ((ε / 3 : ℝ) : EReal)) + ((ε / 3 : ℝ) : EReal) :=
      add_le_add hx (EReal.coe_le_coe_iff.mpr ((neg_le_abs _).trans ((hg x).trans hC.le)))
    _ ≤ (((⨅ y, f y) + ((ε / 3 : ℝ) : EReal)) + ((ε / 3 : ℝ) : EReal)) +
        ((ε / 3 : ℝ) : EReal) :=
      add_le_add (add_le_add h_inf_le le_rfl) le_rfl
    _ = (⨅ y, f y) + (ε : EReal) := by
      rw [← hf.coe_toReal_iInf]
      simp only [← EReal.coe_add]
      congr 1
      ring

/-- Supremum-form stability of `epsArgmin`: if `f : X → EReal` is proper and bounded below and
`g : X → ℝ` has bounded-above absolute values satisfying `(⨆ x, |g x|) < ε / 3`, then
`epsArgmin (fun x ↦ f x + (g x : EReal)) (ε / 3) ⊆ epsArgmin f ε`. -/
theorem epsArgmin_add_subset_of_ciSup_lt {X : Type*} {f : X → EReal} (hf : IsProperBddBelow f)
    {g : X → ℝ} (hbdd : BddAbove (Set.range fun x ↦ |g x|)) {ε : ℝ}
    (hnorm : (⨆ x, |g x|) < ε / 3) :
    epsArgmin (fun x ↦ f x + (g x : EReal)) (ε / 3) ⊆ epsArgmin f ε :=
  epsArgmin_add_subset_of_abs_le hf hnorm fun x ↦ le_ciSup hbdd x

/-- Bounded-continuous-function stability of `epsArgmin`: if `f : X → EReal` is proper and bounded
below and `g : X →ᵇ ℝ` satisfies `‖g‖ < ε / 3`, then
`epsArgmin (fun x ↦ f x + (g x : EReal)) (ε / 3) ⊆ epsArgmin f ε`. -/
theorem epsArgmin_add_bcf_subset {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : IsProperBddBelow f) (g : X →ᵇ ℝ) {ε : ℝ} (hnorm : ‖g‖ < ε / 3) :
    epsArgmin (fun x ↦ f x + (g x : EReal)) (ε / 3) ⊆ epsArgmin f ε :=
  epsArgmin_add_subset_of_abs_le hf hnorm fun x ↦
    (Real.norm_eq_abs (g x)).symm.trans_le (g.norm_coe_le_norm x)

end EpsArgminStability

/-! ### 2. Slice-Diameter Perturbation Sets and Fixed-Parameter Variational Principle -/

section SliceDiamSet

/-- For fixed parameter `p : P` and index `n : ℕ`, the slice-diameter set of perturbations `g : G`
admitting some tolerance `t > 0` whose `t`-argmin set for `x ↦ f p x + (eval g p x : EReal)` has
extended diameter strictly less than `1 / (n + 1)`. -/
def perturbationSliceDiamSet {P X G : Type*} [PseudoMetricSpace X]
    (f : P → X → EReal) (eval : G → P → X → ℝ) (p : P) (n : ℕ) : Set G :=
  {g : G | ∃ t > 0,
    Metric.ediam (epsArgmin (fun x ↦ f p x + (eval g p x : EReal)) t) <
      ENNReal.ofReal (1 / ((n : ℝ) + 1))}

/-- Unfolding characterization of `perturbationSliceDiamSet`. -/
theorem perturbationSliceDiamSet_def {P X G : Type*} [PseudoMetricSpace X]
    (f : P → X → EReal) (eval : G → P → X → ℝ) (p : P) (n : ℕ) :
    perturbationSliceDiamSet f eval p n =
      {g : G | ∃ t > 0,
        Metric.ediam (epsArgmin (fun x ↦ f p x + (eval g p x : EReal)) t) <
          ENNReal.ofReal (1 / ((n : ℝ) + 1))} := by
  rfl

@[simp, grind =]
theorem mem_perturbationSliceDiamSet_iff {P X G : Type*} [PseudoMetricSpace X]
    {f : P → X → EReal} {eval : G → P → X → ℝ} {p : P} {n : ℕ} {g : G} :
    g ∈ perturbationSliceDiamSet f eval p n ↔
      ∃ t > 0,
        Metric.ediam (epsArgmin (fun x ↦ f p x + (eval g p x : EReal)) t) <
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  rfl

/-- In any perturbation space `(G, dist)` for `f`, every slice-diameter set
`perturbationSliceDiamSet f eval p n` is dense in `G`. -/
theorem dense_perturbationSliceDiamSet {P X G : Type*} [MetricSpace P] [MetricSpace X]
    [MetricSpace G] [AddCommMonoid G] [Module ℝ≥0 G] {f : P → X → EReal}
    {eval : G → P → X → ℝ} (hG : IsPerturbationSpace f eval) (p : P) (n : ℕ) :
    Dense (perturbationSliceDiamSet f eval p n) := by
  rw [Metric.dense_iff]
  intro h r hr
  have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let ε : ℝ := min r (1 / ((n : ℝ) + 1))
  have hε_pos : 0 < ε := lt_min hr hn_pos
  obtain ⟨δ, hδ, g', hdist, hdiam⟩ := hG.perturbs p ε hε_pos h
  refine ⟨g', Metric.mem_ball.mpr ?_, mem_perturbationSliceDiamSet_iff.mpr ⟨δ, hδ, ?_⟩⟩
  · exact (dist_comm g' h).trans_lt (hdist.trans_le (min_le_left _ _))
  · exact hdiam.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))

/-- In any perturbation space `(G, dist)` for `f` at a parameter `p` where `f p` is proper and
bounded below, every slice-diameter set `perturbationSliceDiamSet f eval p n` is open in `G`. -/
theorem isOpen_perturbationSliceDiamSet {P X G : Type*} [MetricSpace P] [MetricSpace X]
    [MetricSpace G] [AddCommMonoid G] [Module ℝ≥0 G] {f : P → X → EReal}
    {eval : G → P → X → ℝ} (hG : IsPerturbationSpace f eval) {p : P}
    (hf_proper : IsProperBddBelow (f p)) (n : ℕ) :
    IsOpen (perturbationSliceDiamSet f eval p n) := by
  rw [Metric.isOpen_iff]
  intro g hg
  obtain ⟨ε, hε, hdiam⟩ := mem_perturbationSliceDiamSet_iff.mp hg
  obtain ⟨c, hc, hlip⟩ := hG.lipschitz_eval p
  let δ : ℝ := ε / (6 * c)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun g' hg' ↦ ?_⟩
  have hg'_dist : dist g' g < δ := Metric.mem_ball.mp hg'
  have hC : c * δ < ε / 3 := by
    have heq : c * δ = ε / 6 := by
      dsimp [δ]
      have hc_ne : c ≠ 0 := hc.ne'
      field_simp
    linarith
  have hdiff_le : ∀ x : X, |eval g' p x - eval g p x| ≤ c * δ := fun x ↦
    (hlip g' g x).trans (mul_le_mul_of_nonneg_left hg'_dist.le hc.le)
  have hsub_raw := epsArgmin_add_subset_of_abs_le
    (hf_proper.add_bounded (hG.bounded g p)) hC hdiff_le
  have hfun_eq :
      (fun x ↦ (f p x + (eval g p x : EReal)) + ((eval g' p x - eval g p x : ℝ) : EReal)) =
        fun x ↦ f p x + (eval g' p x : EReal) := by
    ext x
    cases f p x with
    | bot => simp
    | coe r =>
      simp only [← EReal.coe_add]
      congr 1
      ring
    | top => rw [EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
  rw [hfun_eq] at hsub_raw
  refine mem_perturbationSliceDiamSet_iff.mpr ⟨ε / 3, by positivity, ?_⟩
  exact (Metric.ediam_mono hsub_raw).trans_lt hdiam

end SliceDiamSet

section VariationalPrinciple

/-- Fixed-parameter Baire-category variational principle under localized hypotheses at `p : P`:
if `(G, dist)` is a complete perturbation space for `f : P → X → EReal`, `X` is a complete metric
space, and `f p` is proper, bounded below, and lower semicontinuous, then there exists a dense
`G_δ` subset `U ⊆ G` such that for every `g ∈ U`, `x ↦ f p x + (eval g p x : EReal)` attains its
strong minimum and global infimum on `X`. -/
theorem exists_dense_isGδ_isStrongMin_at {P X G : Type*} [MetricSpace P] [MetricSpace X]
    [CompleteSpace X] [MetricSpace G] [CompleteSpace G] [AddCommMonoid G] [Module ℝ≥0 G]
    {f : P → X → EReal} {eval : G → P → X → ℝ} (hG : IsPerturbationSpace f eval) {p : P}
    (hf_proper : IsProperBddBelow (f p)) (hf_lsc : LowerSemicontinuous (f p)) :
    ∃ U : Set G, IsGδ U ∧ Dense U ∧ ∀ g ∈ U, ∃ x₀ : X,
      IsStrongMin (fun x ↦ f p x + (eval g p x : EReal)) x₀ ∧
      f p x₀ + (eval g p x₀ : EReal) = ⨅ x, (f p x + (eval g p x : EReal)) := by
  let U : Set G := ⋂ n : ℕ, perturbationSliceDiamSet f eval p n
  have hopen : ∀ n : ℕ, IsOpen (perturbationSliceDiamSet f eval p n) :=
    fun n ↦ isOpen_perturbationSliceDiamSet hG hf_proper n
  have hdense : ∀ n : ℕ, Dense (perturbationSliceDiamSet f eval p n) :=
    fun n ↦ dense_perturbationSliceDiamSet hG p n
  refine ⟨U, .iInter_of_isOpen hopen, dense_iInter_of_isOpen hopen hdense, fun g hg ↦ ?_⟩
  have hfg_proper : IsProperBddBelow (fun x ↦ f p x + (eval g p x : EReal)) :=
    hf_proper.add_bounded (hG.bounded g p)
  have hfg_lsc : LowerSemicontinuous (fun x ↦ f p x + (eval g p x : EReal)) :=
    lowerSemicontinuous_add_coe hf_lsc (hG.uniformContinuous g p).continuous
  have hex_strong : ∃ x₀ : X, IsStrongMin (fun x ↦ f p x + (eval g p x : EReal)) x₀ := by
    rw [exists_isStrongMin_iff_forall_ediam_lt hfg_proper]
    intro r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    have hmem : g ∈ perturbationSliceDiamSet f eval p n := mem_iInter.mp hg n
    obtain ⟨t, ht, hdiam⟩ := mem_perturbationSliceDiamSet_iff.mp hmem
    exact ⟨t, ht, hdiam.trans_le (ENNReal.ofReal_le_ofReal hn.le)⟩
  obtain ⟨x₀, hx₀⟩ := hex_strong
  exact ⟨x₀, hx₀, hx₀.eq_iInf hfg_lsc⟩

/-- Fixed-parameter Baire-category variational principle for a parametric family `f : P → X → EReal`
of proper, bounded-below, lower semicontinuous functions on a complete metric space `X` perturbed by
a complete perturbation space `G`. -/
theorem exists_dense_isGδ_isStrongMin {P X G : Type*} [MetricSpace P] [MetricSpace X]
    [CompleteSpace X] [MetricSpace G] [CompleteSpace G] [AddCommMonoid G] [Module ℝ≥0 G]
    {f : P → X → EReal} {eval : G → P → X → ℝ} (hf_proper : ∀ q, IsProperBddBelow (f q))
    (hf_lsc : ∀ q, LowerSemicontinuous (f q)) (hG : IsPerturbationSpace f eval) (p : P) :
    ∃ U : Set G, IsGδ U ∧ Dense U ∧ ∀ g ∈ U, ∃ x₀ : X,
      IsStrongMin (fun x ↦ f p x + (eval g p x : EReal)) x₀ ∧
      f p x₀ + (eval g p x₀ : EReal) = ⨅ x, (f p x + (eval g p x : EReal)) :=
  exists_dense_isGδ_isStrongMin_at hG (hf_proper p) (hf_lsc p)

/-- Localized fixed-parameter variational principle for a complete additive-group perturbation
space satisfying `IsWeakPerturbationSpace`. -/
theorem exists_dense_isGδ_isStrongMin_at_of_weak {P X G : Type*} [MetricSpace P] [MetricSpace X]
    [CompleteSpace X] [MetricSpace G] [CompleteSpace G] [AddCommGroup G] [Module ℝ≥0 G]
    {f : P → X → EReal} {eval : G → P → X → ℝ} (hG : IsWeakPerturbationSpace f eval) {p : P}
    (hf_proper : IsProperBddBelow (f p)) (hf_lsc : LowerSemicontinuous (f p)) :
    ∃ U : Set G, IsGδ U ∧ Dense U ∧ ∀ g ∈ U, ∃ x₀ : X,
      IsStrongMin (fun x ↦ f p x + (eval g p x : EReal)) x₀ ∧
      f p x₀ + (eval g p x₀ : EReal) = ⨅ x, (f p x + (eval g p x : EReal)) :=
  exists_dense_isGδ_isStrongMin_at hG.toPerturbationSpace_of_addCommGroup hf_proper hf_lsc

/-- Fixed-parameter variational principle for a parametric family of proper, bounded-below, lower
semicontinuous objectives perturbed by a complete additive-group perturbation space satisfying
`IsWeakPerturbationSpace`. -/
theorem exists_dense_isGδ_isStrongMin_of_weak {P X G : Type*} [MetricSpace P] [MetricSpace X]
    [CompleteSpace X] [MetricSpace G] [CompleteSpace G] [AddCommGroup G] [Module ℝ≥0 G]
    {f : P → X → EReal} {eval : G → P → X → ℝ} (hf_proper : ∀ q, IsProperBddBelow (f q))
    (hf_lsc : ∀ q, LowerSemicontinuous (f q)) (hG : IsWeakPerturbationSpace f eval) (p : P) :
    ∃ U : Set G, IsGδ U ∧ Dense U ∧ ∀ g ∈ U, ∃ x₀ : X,
      IsStrongMin (fun x ↦ f p x + (eval g p x : EReal)) x₀ ∧
      f p x₀ + (eval g p x₀ : EReal) = ⨅ x, (f p x + (eval g p x : EReal)) :=
  exists_dense_isGδ_isStrongMin hf_proper hf_lsc hG.toPerturbationSpace_of_addCommGroup p

end VariationalPrinciple

end Papers.arxiv_2410_09526
