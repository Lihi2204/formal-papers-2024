module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoxi Liu, Mattia Magnabosco, Yicheng Xia,
   "On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$",
   arXiv:2410.22576 (v1), https://arxiv.org/abs/2410.22576v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Duality.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Monge

/-!
# Foundational Definitions for $L^p$-Optimal Transport for Norms on $\mathbb{R}^N$

This module formalizes the foundational objects from Guoxi Liu, Mattia Magnabosco, and
Yicheng Xia, *On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$*
(`arXiv:2410.22576v1`).

## Main declarations

- **Transport plans and cyclical monotonicity**: `Euclid`, `admissiblePlans`, `optimalPlans`,
  `IsInducedByMap`, `exists_isKantorovichOptimalTransportMap_of_isInducedByMap`, and
  `exists_isCyclicallyMonotone_of_mem_optimalPlans`.
- **Set of strict convexity**: `strictConvexitySet`, `compl_strictConvexitySet_eq`,
  `isClosed_compl_strictConvexitySet`, and `isOpen_strictConvexitySet`.
- **Cylinder-like functions and norm carriers**: `IsCylinderLike`, `cylinderLike_ineq_mono`,
  `isCylinderLike_of_compl_strictConvexitySet`, `IsNormSeminorm`, `IsStrictlyConvexNorm`, and
  `IsCylinderLikeNorm`.
- **Secondary variational problem and partition condition**: `euclideanSqCost`,
  `secondaryOptimalPlans`, `IsSecondOrderCyclicallyMonotone`, and `IsPartitionCylinderLike`.

## Source correspondence

- **Section 1 (`main.tex` lines 175–205)**: `admissiblePlans`, `optimalPlans`, `IsInducedByMap`,
  and Proposition 1.1 (`\label{prop:cmonotonicity}`,
  `exists_isCyclicallyMonotone_of_mem_optimalPlans`).
- **Section 2 (`main.tex` lines 216–229)**: Definition 2.1 (`strictConvexitySet`) and
  Remark 2.2 (`compl_strictConvexitySet_eq`, `isClosed_compl_strictConvexitySet`,
  `isOpen_strictConvexitySet`).
- **Section 3 (`main.tex` lines 321–351)**: Definition 3.1 (`\label{CylinderLike}`,
  `IsCylinderLike`), Remark 3.2 (`\label{CylinderLikeSmallerEpsilonRemark}`,
  `cylinderLike_ineq_mono`), and Remark 3.3 (`\label{CylinderLikeSufficientCondition}`,
  `isCylinderLike_of_compl_strictConvexitySet`).
- **Sections 4–5 (`main.tex` lines 557–576, 678–688)**: secondary variational problem
  (`secondaryOptimalPlans`, `(eq:2ndvarproblem)`), `IsSecondOrderCyclicallyMonotone`
  (`(eq:monot1)`–`(eq:monot2)`), and Remark 5.3's `IsPartitionCylinderLike`.

## Formalization Notes

- None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22576

/-- The canonical Euclidean space $\mathbb{R}^N$ equipped with the Euclidean inner product,
Euclidean distance $d_{eu}$, and Borel $\sigma$-algebra. -/
abbrev Euclid (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Optimal Transport Plans, Map-Induced Plans, and Proposition 1.1 -/

/-- The set of admissible transport plans $\mathsf{Adm}(\mu, \nu)$ between measures $\mu$ and
$\nu$ on $\mathbb{R}^N$. -/
def admissiblePlans {N : ℕ} (μ ν : Measure (Euclid N)) :
    Set (Measure (Euclid N × Euclid N)) :=
  {π | TauCeti.IsCoupling π μ ν}

lemma admissiblePlans_def {N : ℕ} (μ ν : Measure (Euclid N)) :
    admissiblePlans μ ν = {π | TauCeti.IsCoupling π μ ν} := Eq.refl _

@[simp]
lemma mem_admissiblePlans_iff {N : ℕ} {μ ν : Measure (Euclid N)}
    {π : Measure (Euclid N × Euclid N)} :
    π ∈ admissiblePlans μ ν ↔ TauCeti.IsCoupling π μ ν := Iff.rfl

/-- The set of optimal transport plans $\mathrm{OptPlans}_c(\mu, \nu) = \Pi_1(\mu, \nu)$ for the
Kantorovich problem with cost $c : \mathbb{R}^N \times \mathbb{R}^N \to [0, \infty]$. -/
def optimalPlans {N : ℕ} (c : Euclid N × Euclid N → ℝ≥0∞)
    (μ ν : Measure (Euclid N)) : Set (Measure (Euclid N × Euclid N)) :=
  {π | TauCeti.IsOptimalCoupling c π μ ν}

lemma optimalPlans_def {N : ℕ} (c : Euclid N × Euclid N → ℝ≥0∞)
    (μ ν : Measure (Euclid N)) :
    optimalPlans c μ ν = {π | TauCeti.IsOptimalCoupling c π μ ν} := Eq.refl _

@[simp]
lemma mem_optimalPlans_iff {N : ℕ} {c : Euclid N × Euclid N → ℝ≥0∞}
    {μ ν : Measure (Euclid N)} {π : Measure (Euclid N × Euclid N)} :
    π ∈ optimalPlans c μ ν ↔ TauCeti.IsOptimalCoupling c π μ ν := Iff.rfl

/-- Every optimal transport plan is an admissible transport plan. -/
theorem optimalPlans_subset_admissiblePlans {N : ℕ} (c : Euclid N × Euclid N → ℝ≥0∞)
    (μ ν : Measure (Euclid N)) :
    optimalPlans c μ ν ⊆ admissiblePlans μ ν :=
  fun _ hπ ↦ hπ.toIsCoupling

/-- A transport plan $\pi$ on $\mathbb{R}^N \times \mathbb{R}^N$ is induced by a map from $\mu$
if there exists a $\mu$-measurable map $T : \mathbb{R}^N \to \mathbb{R}^N$ such that
$\pi = (\mathrm{id}, T)_\# \mu$. -/
def IsInducedByMap {N : ℕ} (μ : Measure (Euclid N))
    (π : Measure (Euclid N × Euclid N)) : Prop :=
  ∃ T : Euclid N → Euclid N, AEMeasurable T μ ∧ π = TauCeti.graphPlan T μ

lemma isInducedByMap_def {N : ℕ} (μ : Measure (Euclid N))
    (π : Measure (Euclid N × Euclid N)) :
    IsInducedByMap μ π =
      (∃ T : Euclid N → Euclid N, AEMeasurable T μ ∧ π = TauCeti.graphPlan T μ) := Eq.refl _

@[simp]
lemma isInducedByMap_iff {N : ℕ} {μ : Measure (Euclid N)}
    {π : Measure (Euclid N × Euclid N)} :
    IsInducedByMap μ π ↔
      ∃ T : Euclid N → Euclid N, AEMeasurable T μ ∧ π = TauCeti.graphPlan T μ := Iff.rfl

/-- If an optimal transport plan $\pi \in \mathrm{OptPlans}_c(\mu, \nu)$ is induced by a map,
then there exists a Borel measurable optimal transport map $T : \mathbb{R}^N \to \mathbb{R}^N$
solving the Monge problem. -/
theorem exists_isKantorovichOptimalTransportMap_of_isInducedByMap {N : ℕ}
    {c : Euclid N × Euclid N → ℝ≥0∞} {μ ν : Measure (Euclid N)}
    {π : Measure (Euclid N × Euclid N)} (hc : Measurable c)
    (hπ : π ∈ optimalPlans c μ ν) (hind : IsInducedByMap μ π) :
    ∃ T : Euclid N → Euclid N, Measurable T ∧
      π = TauCeti.graphPlan T μ ∧ TauCeti.IsKantorovichOptimalTransportMap c μ ν T := by
  rcases hind with ⟨T₀, hT₀, hπeq⟩
  let T := hT₀.mk T₀
  have hTm : Measurable T := hT₀.measurable_mk
  have hπT : π = TauCeti.graphPlan T μ :=
    hπeq.trans (TauCeti.graphPlan_congr hT₀.ae_eq_mk)
  have houp : TauCeti.IsOptimalCoupling c (TauCeti.graphPlan T μ) μ ν := hπT ▸ hπ
  have hlaw : ProbabilityTheory.HasLaw T ν μ :=
    (TauCeti.isCoupling_graphPlan_iff hTm.aemeasurable).mp houp.toIsCoupling
  exact ⟨T, hTm, hπT,
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hlaw hc.aemeasurable).mpr houp⟩

/-- Let $c : \mathbb{R}^N \times \mathbb{R}^N \to [0, \infty]$ be a lower semicontinuous cost
function. Then every optimal transport plan $\pi \in \mathrm{OptPlans}_c(\mu, \nu)$ between
probability measures $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ such that
$\int c \, \mathrm{d}\pi < \infty$ is concentrated in a Borel $c$-cyclically monotone set
$\Gamma \subseteq \mathbb{R}^N \times \mathbb{R}^N$. -/
theorem exists_isCyclicallyMonotone_of_mem_optimalPlans {N : ℕ}
    {c : Euclid N × Euclid N → ℝ≥0∞} {μ ν : Measure (Euclid N)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (Euclid N × Euclid N)} (hc : LowerSemicontinuous c)
    (hπ : π ∈ optimalPlans c μ ν) (hfin : ∫⁻ z, c z ∂π ≠ ∞) :
    ∃ Γ : Set (Euclid N × Euclid N), MeasurableSet Γ ∧
      TauCeti.IsCyclicallyMonotone c Γ ∧ π Γᶜ = 0 :=
  hπ.exists_isCyclicallyMonotone_of_lowerSemicontinuous hc (hπ.lintegral_eq ▸ hfin)

/-! ### Section 2: The Set of Strict Convexity (Definition 2.1 & Remark 2.2) -/

/-- Given a function $h : \mathbb{R}^N \to \mathbb{R}$, its set of strict convexity $H_h$ is
$$H_h = \{(x, y) \in \mathbb{R}^N \times \mathbb{R}^N \colon
  h(t x + (1 - t) y) < t h(x) + (1 - t) h(y), \; \forall t \in (0, 1)\}.$$ -/
def strictConvexitySet {N : ℕ} (h : Euclid N → ℝ) : Set (Euclid N × Euclid N) :=
  {p | ∀ t ∈ Ioo (0 : ℝ) 1, h (t • p.1 + (1 - t) • p.2) < t * h p.1 + (1 - t) * h p.2}

lemma strictConvexitySet_def {N : ℕ} (h : Euclid N → ℝ) :
    strictConvexitySet h =
      {p | ∀ t ∈ Ioo (0 : ℝ) 1,
        h (t • p.1 + (1 - t) • p.2) < t * h p.1 + (1 - t) * h p.2} := Eq.refl _

@[simp]
lemma mem_strictConvexitySet_iff {N : ℕ} {h : Euclid N → ℝ} {p : Euclid N × Euclid N} :
    p ∈ strictConvexitySet h ↔
      ∀ t ∈ Ioo (0 : ℝ) 1, h (t • p.1 + (1 - t) • p.2) < t * h p.1 + (1 - t) * h p.2 :=
  Iff.rfl

lemma mk_mem_strictConvexitySet_iff {N : ℕ} {h : Euclid N → ℝ} {x y : Euclid N} :
    (x, y) ∈ strictConvexitySet h ↔
      ∀ t ∈ Ioo (0 : ℝ) 1, h (t • x + (1 - t) • y) < t * h x + (1 - t) * h y :=
  Iff.rfl

/-- Symmetry of the set of strict convexity $H_h$. -/
theorem strictConvexitySet_swap {N : ℕ} {h : Euclid N → ℝ} {x y : Euclid N}
    (hxy : (x, y) ∈ strictConvexitySet h) :
    (y, x) ∈ strictConvexitySet h := by
  intro t ht
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := hxy (1 - t) ht'
  have hcomb : (1 - t) • x + (1 - (1 - t)) • y = t • y + (1 - t) • x := by
    rw [sub_sub_cancel, add_comm]
  rw [hcomb] at h1
  linarith

/-- Points in $H_h$ are distinct. -/
theorem ne_of_mem_strictConvexitySet {N : ℕ} {h : Euclid N → ℝ} {x y : Euclid N}
    (hxy : (x, y) ∈ strictConvexitySet h) : x ≠ y := by
  rintro rfl
  have hhalf := hxy (1 / 2) ⟨by norm_num, by norm_num⟩
  have hsmul : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • x = x := by
    rw [← add_smul]
    norm_num
  rw [hsmul] at hhalf
  linarith

/-- Every real-valued convex function on $\mathbb{R}^N$ is continuous. -/
theorem continuous_of_convexOn_univ {N : ℕ} {h : Euclid N → ℝ}
    (hh : ConvexOn ℝ univ h) : Continuous h :=
  continuousOn_univ.mp (hh.continuousOn isOpen_univ)

/-- If $h$ is convex on $\mathbb{R}^N$ and equality holds in the convexity inequality at a single
interior parameter $t_0 \in (0, 1)$, then equality holds for all $t \in (0, 1)$. -/
theorem eq_combo_forall_Ioo_of_exists_Ioo {N : ℕ} {h : Euclid N → ℝ}
    (hh : ConvexOn ℝ univ h) {x y : Euclid N} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (heq : h (t₀ • x + (1 - t₀) • y) = t₀ * h x + (1 - t₀) * h y) :
    ∀ t ∈ Ioo (0 : ℝ) 1, h (t • x + (1 - t) • y) = t * h x + (1 - t) * h y := by
  intro t ht
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hle : h (t • x + (1 - t) • y) ≤ t * h x + (1 - t) * h y := by
    simpa only [smul_eq_mul] using hh.2 trivial trivial ht.1.le ht1 (add_sub_cancel t 1)
  by_contra hne
  have hlt : h (t • x + (1 - t) • y) < t * h x + (1 - t) * h y := lt_of_le_of_ne hle hne
  rcases lt_trichotomy t t₀ with htt₀ | rfl | ht₀t
  · -- `0 < t < t₀ < 1`: write `z_{t₀}` as a convex combination of `x` and `z_t`.
    let s : ℝ := (1 - t₀) / (1 - t)
    have hs0 : 0 < s := div_pos (by linarith [ht₀.2]) (by linarith [ht.2])
    have hs1 : s < 1 := (div_lt_one (by linarith [ht.2])).mpr (by linarith)
    have hs1_le : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hs_mul : s * (1 - t) = 1 - t₀ := div_mul_cancel₀ (1 - t₀) h1
    have h2 : (1 - s) + s * t = t₀ := by
      calc (1 - s) + s * t = 1 - s * (1 - t) := by ring
        _ = 1 - (1 - t₀) := by rw [hs_mul]
        _ = t₀ := by ring
    have hcomb : (1 - s) • x + s • (t • x + (1 - t) • y) = t₀ • x + (1 - t₀) • y := by
      rw [smul_add, ← add_assoc, ← smul_assoc, smul_eq_mul, ← add_smul, ← smul_assoc,
        smul_eq_mul, h2, hs_mul]
    have hcvx : h ((1 - s) • x + s • (t • x + (1 - t) • y)) ≤
        (1 - s) * h x + s * h (t • x + (1 - t) • y) := by
      simpa only [smul_eq_mul] using
        hh.2 (x := x) (y := t • x + (1 - t) • y) trivial trivial hs1_le hs0.le (sub_add_cancel 1 s)
    rw [hcomb, heq] at hcvx
    have hmul : s * h (t • x + (1 - t) • y) < s * (t * h x + (1 - t) * h y) :=
      mul_lt_mul_of_pos_left hlt hs0
    have hring : t₀ * h x + (1 - t₀) * h y =
        (1 - s) * h x + s * (t * h x + (1 - t) * h y) := by
      rw [← h2]
      ring
    linarith
  · exact hne heq
  · -- `0 < t₀ < t < 1`: write `z_{t₀}` as a convex combination of `z_t` and `y`.
    let s : ℝ := t₀ / t
    have hs0 : 0 < s := div_pos ht₀.1 ht.1
    have hs1 : s < 1 := (div_lt_one ht.1).mpr ht₀t
    have hs1_le : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
    have h1 : t ≠ 0 := ht.1.ne'
    have hs_mul : s * t = t₀ := div_mul_cancel₀ t₀ h1
    have h2 : s * (1 - t) + (1 - s) = 1 - t₀ := by
      calc s * (1 - t) + (1 - s) = 1 - s * t := by ring
        _ = 1 - t₀ := by rw [hs_mul]
    have hcomb : s • (t • x + (1 - t) • y) + (1 - s) • y = t₀ • x + (1 - t₀) • y := by
      rw [smul_add, add_assoc, ← smul_assoc, smul_eq_mul, ← smul_assoc, smul_eq_mul,
        ← add_smul, hs_mul, h2]
    have hcvx : h (s • (t • x + (1 - t) • y) + (1 - s) • y) ≤
        s * h (t • x + (1 - t) • y) + (1 - s) * h y := by
      simpa only [smul_eq_mul] using
        hh.2 (x := t • x + (1 - t) • y) (y := y) trivial trivial hs0.le hs1_le (add_sub_cancel s 1)
    rw [hcomb, heq] at hcvx
    have hmul : s * h (t • x + (1 - t) • y) < s * (t * h x + (1 - t) * h y) :=
      mul_lt_mul_of_pos_left hlt hs0
    have hring : t₀ * h x + (1 - t₀) * h y =
        s * (t * h x + (1 - t) * h y) + (1 - s) * h y := by
      rw [← hs_mul]
      ring
    linarith

/-- For a convex function $h : \mathbb{R}^N \to \mathbb{R}$, the complement of $H_h$ is given by
$$H_h^c = \{(x, y) \in \mathbb{R}^N \times \mathbb{R}^N \colon
  h(t x + (1 - t) y) = t h(x) + (1 - t) h(y), \; \forall t \in (0, 1)\}.$$ -/
theorem compl_strictConvexitySet_eq {N : ℕ} {h : Euclid N → ℝ}
    (hh : ConvexOn ℝ univ h) :
    (strictConvexitySet h)ᶜ =
      {p | ∀ t ∈ Ioo (0 : ℝ) 1, h (t • p.1 + (1 - t) • p.2) = t * h p.1 + (1 - t) * h p.2} := by
  ext ⟨x, y⟩
  simp only [mem_compl_iff, mk_mem_strictConvexitySet_iff, mem_ofPred]
  constructor
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨t₀, ht₀, hge⟩
    have ht₀1 : 0 ≤ 1 - t₀ := sub_nonneg.mpr ht₀.2.le
    have hle : h (t₀ • x + (1 - t₀) • y) ≤ t₀ * h x + (1 - t₀) * h y := by
      simpa only [smul_eq_mul] using hh.2 (x := x) (y := y) trivial trivial ht₀.1.le ht₀1
        (add_sub_cancel t₀ 1)
    exact eq_combo_forall_Ioo_of_exists_Ioo hh ht₀ (le_antisymm hle hge)
  · intro hall hstrict
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact (hstrict (1 / 2) hhalf).ne (hall (1 / 2) hhalf)

/-- Pointwise characterization of membership in $H_h^c$ for a convex function
$h : \mathbb{R}^N \to \mathbb{R}$: $(x, y) \in H_h^c$ if and only if $h$ is affine on the
segment between $x$ and $y$. -/
theorem mem_compl_strictConvexitySet_iff {N : ℕ} {h : Euclid N → ℝ}
    (hh : ConvexOn ℝ univ h) {x y : Euclid N} :
    (x, y) ∈ (strictConvexitySet h)ᶜ ↔
      ∀ t ∈ Ioo (0 : ℝ) 1, h (t • x + (1 - t) • y) = t * h x + (1 - t) * h y := by
  rw [compl_strictConvexitySet_eq hh, mem_ofPred]

/-- For a convex function $h : \mathbb{R}^N \to \mathbb{R}$, the complement $H_h^c$ is closed. -/
theorem isClosed_compl_strictConvexitySet {N : ℕ} {h : Euclid N → ℝ}
    (hh : ConvexOn ℝ univ h) : IsClosed (strictConvexitySet h)ᶜ := by
  have hcont : Continuous h := continuous_of_convexOn_univ hh
  rw [compl_strictConvexitySet_eq hh]
  have heq : {p : Euclid N × Euclid N |
      ∀ t ∈ Ioo (0 : ℝ) 1, h (t • p.1 + (1 - t) • p.2) = t * h p.1 + (1 - t) * h p.2} =
      ⋂ t ∈ Ioo (0 : ℝ) 1,
        {p : Euclid N × Euclid N |
          h (t • p.1 + (1 - t) • p.2) = t * h p.1 + (1 - t) * h p.2} := by
    ext p
    simp
  rw [heq]
  refine isClosed_biInter fun t _ ↦ isClosed_eq ?_ ?_
  · exact hcont.comp ((continuous_fst.const_smul t).add (continuous_snd.const_smul (1 - t)))
  · exact (continuous_const.mul (hcont.comp continuous_fst)).add
      (continuous_const.mul (hcont.comp continuous_snd))

/-- For a convex function $h : \mathbb{R}^N \to \mathbb{R}$, the set of strict convexity $H_h$ is
open. -/
theorem isOpen_strictConvexitySet {N : ℕ} {h : Euclid N → ℝ}
    (hh : ConvexOn ℝ univ h) : IsOpen (strictConvexitySet h) :=
  isClosed_compl_iff.mp (isClosed_compl_strictConvexitySet hh)

/-- For a strictly convex function $h : \mathbb{R}^N \to \mathbb{R}$,
$H_h = \{(x, y) \in \mathbb{R}^N \times \mathbb{R}^N \colon x \neq y\}$. -/
theorem strictConvexitySet_eq_offDiag_of_strictConvexOn {N : ℕ} {h : Euclid N → ℝ}
    (hh : StrictConvexOn ℝ univ h) :
    strictConvexitySet h = {p : Euclid N × Euclid N | p.1 ≠ p.2} := by
  ext ⟨x, y⟩
  simp only [mk_mem_strictConvexitySet_iff, mem_ofPred]
  constructor
  · exact ne_of_mem_strictConvexitySet
  · intro hne t ht
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    simpa only [smul_eq_mul] using hh.2 trivial trivial hne ht.1 ht1 (add_sub_cancel t 1)

/-! ### Section 3: Cylinder-Like Convex Functions and Norms on $\mathbb{R}^N$ -/

/-- A function $g : \mathbb{R}^N \to [0, \infty)$ is *cylinder-like* if it is convex,
non-negative, and for every $\bar{x}, \bar{y} \in \mathbb{R}^N$ with $\bar{x} \neq \bar{y}$ and
$g(\bar{x}) = g(\bar{y})$, there exist $\epsilon > 0$ and $\delta > 0$ such that
$$g(x - \epsilon(\bar{x} - \bar{y})) \le g(x) \quad \forall x \in B_\delta(\bar{x})$$
and
$$g(y + \epsilon(\bar{x} - \bar{y})) \le g(y) \quad \forall y \in B_\delta(\bar{y}).$$ -/
structure IsCylinderLike {N : ℕ} (g : Euclid N → ℝ) : Prop where
  /-- $g$ is convex on $\mathbb{R}^N$. -/
  convexOn : ConvexOn ℝ univ g
  /-- $g$ takes values in $[0, \infty)$. -/
  nonneg : ∀ x, 0 ≤ g x
  /-- Directional decrease near $\bar{x}$ and $\bar{y}$ whenever $\bar{x} \neq \bar{y}$ and
  $g(\bar{x}) = g(\bar{y})$. -/
  exists_eps_delta :
    ∀ xbar ybar : Euclid N, xbar ≠ ybar → g xbar = g ybar →
      ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ x ∈ Metric.ball xbar δ, g (x - ε • (xbar - ybar)) ≤ g x) ∧
        (∀ y ∈ Metric.ball ybar δ, g (y + ε • (xbar - ybar)) ≤ g y)

/-- If the cylinder-like inequalities hold for a convex function $g$ with parameters
$\epsilon > 0$ and $\delta > 0$, then they also hold for every $\epsilon' \in (0, \epsilon]$ and
$\delta' \in (0, \delta]$. -/
theorem cylinderLike_ineq_mono {N : ℕ} {g : Euclid N → ℝ} (hg : ConvexOn ℝ univ g)
    {xbar ybar : Euclid N} {ε δ ε' δ' : ℝ}
    (hε'0 : 0 < ε') (hε' : ε' ≤ ε) (hδ' : δ' ≤ δ)
    (hx : ∀ x ∈ Metric.ball xbar δ, g (x - ε • (xbar - ybar)) ≤ g x)
    (hy : ∀ y ∈ Metric.ball ybar δ, g (y + ε • (xbar - ybar)) ≤ g y) :
    (∀ x ∈ Metric.ball xbar δ', g (x - ε' • (xbar - ybar)) ≤ g x) ∧
    (∀ y ∈ Metric.ball ybar δ', g (y + ε' • (xbar - ybar)) ≤ g y) := by
  have hε0 : 0 < ε := hε'0.trans_le hε'
  let t : ℝ := ε' / ε
  have ht0 : 0 ≤ t := div_nonneg hε'0.le hε0.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hε0).mpr hε')
  have ht_mul : t * ε = ε' := div_mul_cancel₀ ε' hε0.ne'
  constructor
  · intro x hx'
    have hxδ : x ∈ Metric.ball xbar δ := Metric.ball_subset_ball hδ' hx'
    have hcomb : (1 - t) • x + t • (x - ε • (xbar - ybar)) = x - ε' • (xbar - ybar) := by
      rw [smul_sub, sub_smul, one_smul, ← smul_assoc, smul_eq_mul, ht_mul]
      abel
    have hcvx : g ((1 - t) • x + t • (x - ε • (xbar - ybar))) ≤
        (1 - t) * g x + t * g (x - ε • (xbar - ybar)) := by
      simpa only [smul_eq_mul] using
        hg.2 (x := x) (y := x - ε • (xbar - ybar)) trivial trivial ht1 ht0 (sub_add_cancel 1 t)
    rw [hcomb] at hcvx
    have hstep := hx x hxδ
    nlinarith
  · intro y hy'
    have hyδ : y ∈ Metric.ball ybar δ := Metric.ball_subset_ball hδ' hy'
    have hcomb : (1 - t) • y + t • (y + ε • (xbar - ybar)) = y + ε' • (xbar - ybar) := by
      rw [smul_add, sub_smul, one_smul, ← smul_assoc, smul_eq_mul, ht_mul]
      abel
    have hcvx : g ((1 - t) • y + t • (y + ε • (xbar - ybar))) ≤
        (1 - t) * g y + t * g (y + ε • (xbar - ybar)) := by
      simpa only [smul_eq_mul] using
        hg.2 (x := y) (y := y + ε • (xbar - ybar)) trivial trivial ht1 ht0 (sub_add_cancel 1 t)
    rw [hcomb] at hcvx
    have hstep := hy y hyδ
    nlinarith

/-- To verify that a non-negative convex function $g : \mathbb{R}^N \to [0, \infty)$ is
cylinder-like, it suffices to check the directional decrease condition for points
$\bar{x}, \bar{y} \in \mathbb{R}^N$ with $\bar{x} \neq \bar{y}$, $g(\bar{x}) = g(\bar{y})$, and
$(\bar{x}, \bar{y}) \in H_g^c$. -/
theorem isCylinderLike_of_compl_strictConvexitySet {N : ℕ} {g : Euclid N → ℝ}
    (hcvx : ConvexOn ℝ univ g) (hnn : ∀ x, 0 ≤ g x)
    (hcompl : ∀ xbar ybar : Euclid N, xbar ≠ ybar → g xbar = g ybar →
      (xbar, ybar) ∈ (strictConvexitySet g)ᶜ →
      ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ x ∈ Metric.ball xbar δ, g (x - ε • (xbar - ybar)) ≤ g x) ∧
        (∀ y ∈ Metric.ball ybar δ, g (y + ε • (xbar - ybar)) ≤ g y)) :
    IsCylinderLike g := by
  refine ⟨hcvx, hnn, fun xbar ybar hne heq ↦ ?_⟩
  by_cases hH : (xbar, ybar) ∈ strictConvexitySet g
  · -- When `(xbar, ybar) ∈ H_g`, take `ε = 1 / 2 ∈ (0, 1)` and use continuity of `g`.
    have hcont : Continuous g := continuous_of_convexOn_univ hcvx
    let ε : ℝ := 1 / 2
    have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hx_lt : g (xbar - ε • (xbar - ybar)) < g xbar := by
      have h1 := hH (1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hcomb : (1 - ε) • xbar + (1 - (1 - ε)) • ybar = xbar - ε • (xbar - ybar) := by
        rw [sub_sub_cancel, sub_smul, smul_sub, one_smul]
        abel
      rw [hcomb, heq] at h1
      linarith
    have hy_lt : g (ybar + ε • (xbar - ybar)) < g ybar := by
      have h2 := hH ε hε
      have hcomb : ε • xbar + (1 - ε) • ybar = ybar + ε • (xbar - ybar) := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      rw [hcomb, heq] at h2
      linarith
    have hopen_x : IsOpen {z : Euclid N | g (z - ε • (xbar - ybar)) < g z} :=
      isOpen_lt (hcont.comp (continuous_id.sub continuous_const)) hcont
    have hopen_y : IsOpen {z : Euclid N | g (z + ε • (xbar - ybar)) < g z} :=
      isOpen_lt (hcont.comp (continuous_id.add continuous_const)) hcont
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.isOpen_iff.mp hopen_x xbar hx_lt
    obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.isOpen_iff.mp hopen_y ybar hy_lt
    refine ⟨ε, hε.1, min δ₁ δ₂, lt_min hδ₁0 hδ₂0, ?_, ?_⟩
    · intro x hx
      exact (hδ₁ (Metric.ball_subset_ball (min_le_left _ _) hx)).le
    · intro y hy
      exact (hδ₂ (Metric.ball_subset_ball (min_le_right _ _) hy)).le
  · exact hcompl xbar ybar hne heq hH

/-- A seminorm $p : \mathrm{Seminorm}\;\mathbb{R}\;(\mathrm{Euclid}\;N)$ is a *norm* on
$\mathbb{R}^N$ if $p(x) = 0 \implies x = 0$. -/
def IsNormSeminorm {N : ℕ} (p : Seminorm ℝ (Euclid N)) : Prop :=
  ∀ x : Euclid N, p x = 0 → x = 0

lemma isNormSeminorm_def {N : ℕ} (p : Seminorm ℝ (Euclid N)) :
    IsNormSeminorm p = (∀ x : Euclid N, p x = 0 → x = 0) := Eq.refl _

@[simp]
lemma isNormSeminorm_iff {N : ℕ} {p : Seminorm ℝ (Euclid N)} :
    IsNormSeminorm p ↔ ∀ x : Euclid N, p x = 0 → x = 0 := Iff.rfl

/-- Every seminorm on $\mathbb{R}^N$ is convex on $\mathbb{R}^N$. -/
theorem convexOn_univ_seminorm {N : ℕ} (p : Seminorm ℝ (Euclid N)) :
    ConvexOn ℝ univ (fun x : Euclid N ↦ p x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (map_add_le_add p (a • x) (b • y)).trans_eq (by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        smul_eq_mul, smul_eq_mul])⟩

/-- A norm $p$ on $\mathbb{R}^N$ is a *strictly convex norm* if no $\bar{x} \neq \bar{y}$ with
$p(\bar{x}) = p(\bar{y})$ can satisfy $(\bar{x}, \bar{y}) \in H_p^c$, i.e., for all
$\bar{x} \neq \bar{y}$ with $p(\bar{x}) = p(\bar{y})$ and all $t \in (0, 1)$,
$p(t \bar{x} + (1 - t)\bar{y}) < p(\bar{x})$. -/
structure IsStrictlyConvexNorm {N : ℕ} (p : Seminorm ℝ (Euclid N)) : Prop where
  /-- $p$ is a norm ($p(x) = 0 \implies x = 0$). -/
  isNorm : IsNormSeminorm p
  /-- Strict convexity on spheres ($p(\bar{x}) = p(\bar{y})$ with $\bar{x} \neq \bar{y}$ implies
  $(\bar{x}, \bar{y}) \in H_p$). -/
  strict_combo :
    ∀ x y : Euclid N, x ≠ y → p x = p y →
      ∀ t ∈ Ioo (0 : ℝ) 1, p (t • x + (1 - t) • y) < p x

/-- A norm $p$ on $\mathbb{R}^N$ is a *cylinder-like norm* if it is a norm and is cylinder-like
as a convex function $\mathbb{R}^N \to [0, \infty)$. -/
structure IsCylinderLikeNorm {N : ℕ} (p : Seminorm ℝ (Euclid N)) : Prop where
  /-- $p$ is a norm ($p(x) = 0 \implies x = 0$). -/
  isNorm : IsNormSeminorm p
  /-- $p$ is cylinder-like. -/
  isCylinderLike : IsCylinderLike (fun x : Euclid N ↦ p x)

/-! ### Section 4 & 5: Secondary Variational Problem and Partition Cylinder-Like Functions -/

/-- The Euclidean squared-distance secondary cost function
$c_{eu, 2}(x, y) = d_{eu}^2(x, y)$ on $\mathbb{R}^N \times \mathbb{R}^N$. -/
def euclideanSqCost {N : ℕ} (z : Euclid N × Euclid N) : ℝ≥0∞ :=
  ENNReal.ofReal (dist z.1 z.2 ^ 2)

lemma euclideanSqCost_def {N : ℕ} (z : Euclid N × Euclid N) :
    euclideanSqCost z = ENNReal.ofReal (dist z.1 z.2 ^ 2) := Eq.refl _

@[simp]
lemma euclideanSqCost_apply {N : ℕ} (x y : Euclid N) :
    euclideanSqCost (x, y) = ENNReal.ofReal (dist x y ^ 2) := Eq.refl _

/-- The set of minimizers $\Pi_2(\mu, \nu) \subseteq \Pi_1(\mu, \nu)$ of the secondary variational
problem:
$$\Pi_2(\mu, \nu) = \left\{\pi \in \Pi_1(\mu, \nu) \colon \forall \sigma \in \Pi_1(\mu, \nu), \;
  \int_{\mathbb{R}^N \times \mathbb{R}^N} d_{eu}^2(x, y) \, \mathrm{d}\pi(x, y) \le
  \int_{\mathbb{R}^N \times \mathbb{R}^N} d_{eu}^2(x, y) \, \mathrm{d}\sigma(x, y)\right\}.$$ -/
def secondaryOptimalPlans {N : ℕ} (c : Euclid N × Euclid N → ℝ≥0∞)
    (μ ν : Measure (Euclid N)) : Set (Measure (Euclid N × Euclid N)) :=
  {π ∈ optimalPlans c μ ν |
    ∀ σ ∈ optimalPlans c μ ν,
      ∫⁻ z, euclideanSqCost z ∂π ≤ ∫⁻ z, euclideanSqCost z ∂σ}

lemma secondaryOptimalPlans_def {N : ℕ} (c : Euclid N × Euclid N → ℝ≥0∞)
    (μ ν : Measure (Euclid N)) :
    secondaryOptimalPlans c μ ν =
      {π ∈ optimalPlans c μ ν |
        ∀ σ ∈ optimalPlans c μ ν,
          ∫⁻ z, euclideanSqCost z ∂π ≤ ∫⁻ z, euclideanSqCost z ∂σ} := Eq.refl _

@[simp]
lemma mem_secondaryOptimalPlans_iff {N : ℕ} {c : Euclid N × Euclid N → ℝ≥0∞}
    {μ ν : Measure (Euclid N)} {π : Measure (Euclid N × Euclid N)} :
    π ∈ secondaryOptimalPlans c μ ν ↔
      π ∈ optimalPlans c μ ν ∧
        ∀ σ ∈ optimalPlans c μ ν,
          ∫⁻ z, euclideanSqCost z ∂π ≤ ∫⁻ z, euclideanSqCost z ∂σ := Iff.rfl

/-- Every secondary optimal plan is a primary optimal plan:
$\Pi_2(\mu, \nu) \subseteq \Pi_1(\mu, \nu)$. -/
theorem secondaryOptimalPlans_subset_optimalPlans {N : ℕ}
    (c : Euclid N × Euclid N → ℝ≥0∞) (μ ν : Measure (Euclid N)) :
    secondaryOptimalPlans c μ ν ⊆ optimalPlans c μ ν :=
  fun _ hπ ↦ hπ.1

/-- Second-order 2-point cyclical monotonicity on a set $\Gamma \subseteq \mathbb{R}^N \times
\mathbb{R}^N$: for all $(x, y), (x', y') \in \Gamma$,
1. $c(x, y) + c(x', y') \le c(x, y') + c(x', y)$, and
2. if $c(x, y) + c(x', y') = c(x, y') + c(x', y)$, then
   $d_{eu}^2(x, y) + d_{eu}^2(x', y') \le d_{eu}^2(x, y') + d_{eu}^2(x', y)$. -/
structure IsSecondOrderCyclicallyMonotone {N : ℕ} (c : Euclid N × Euclid N → ℝ)
    (Γ : Set (Euclid N × Euclid N)) : Prop where
  /-- Primary 2-point monotonicity inequality. -/
  primary_le :
    ∀ ⦃x y x' y' : Euclid N⦄, (x, y) ∈ Γ → (x', y') ∈ Γ →
      c (x, y) + c (x', y') ≤ c (x, y') + c (x', y)
  /-- Secondary 2-point Euclidean monotonicity inequality upon primary equality. -/
  secondary_le :
    ∀ ⦃x y x' y' : Euclid N⦄, (x, y) ∈ Γ → (x', y') ∈ Γ →
      c (x, y) + c (x', y') = c (x, y') + c (x', y) →
      dist x y ^ 2 + dist x' y' ^ 2 ≤ dist x y' ^ 2 + dist x' y ^ 2

/-- Weakened cylinder-like condition relative to a countable Borel partition
$\mathbb{R}^N = \bigcup_{i \in \mathbb{N}} A_i$: whenever $\bar{x} \in A_i$ and $\bar{y} \in A_j$
with $\bar{x} \neq \bar{y}$ and $g(\bar{x}) = g(\bar{y})$, there exist $\epsilon > 0$ and
$\delta > 0$ such that
$$g(x - \epsilon(\bar{x} - \bar{y})) \le g(x) \quad \forall x \in B_\delta(\bar{x}) \cap A_i$$
and
$$g(y + \epsilon(\bar{x} - \bar{y})) \le g(y) \quad \forall y \in B_\delta(\bar{y}) \cap A_j.$$ -/
structure IsPartitionCylinderLike {N : ℕ} (A : ℕ → Set (Euclid N))
    (g : Euclid N → ℝ) : Prop where
  /-- $g$ is convex on $\mathbb{R}^N$. -/
  convexOn : ConvexOn ℝ univ g
  /-- $g$ takes values in $[0, \infty)$. -/
  nonneg : ∀ x, 0 ≤ g x
  /-- Each piece $A_i$ is Borel measurable. -/
  measurableSet_piece : ∀ i, MeasurableSet (A i)
  /-- The pieces $A_i$ are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint A)
  /-- The pieces $A_i$ cover $\mathbb{R}^N$. -/
  iUnion_eq_univ : (⋃ i, A i) = univ
  /-- Partition-relative directional decrease property. -/
  exists_eps_delta :
    ∀ (i j : ℕ) (xbar : Euclid N) (_ : xbar ∈ A i) (ybar : Euclid N) (_ : ybar ∈ A j),
      xbar ≠ ybar → g xbar = g ybar →
      ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ x ∈ Metric.ball xbar δ ∩ A i, g (x - ε • (xbar - ybar)) ≤ g x) ∧
        (∀ y ∈ Metric.ball ybar δ ∩ A j, g (y + ε • (xbar - ybar)) ≤ g y)

/-- Every cylinder-like convex function satisfies the partition cylinder-like condition for the
trivial 1-piece partition $A_0 = \mathbb{R}^N, A_{i+1} = \emptyset$. -/
theorem IsCylinderLike.isPartitionCylinderLike {N : ℕ} {g : Euclid N → ℝ}
    (hg : IsCylinderLike g) :
    IsPartitionCylinderLike (fun i : ℕ ↦ if i = 0 then univ else ∅) g where
  convexOn := hg.convexOn
  nonneg := hg.nonneg
  measurableSet_piece i := by split_ifs <;> simp
  pairwise_disjoint i j hij := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact absurd (hi.trans hj.symm) hij
    · simp [Function.onFun, hi, hj]
    · simp [Function.onFun, hi]
    · simp [Function.onFun, hi]
  iUnion_eq_univ := subset_antisymm (subset_univ _)
    (subset_iUnion_of_subset 0 (by simp))
  exists_eps_delta i j xbar _ ybar _ hne heq := by
    obtain ⟨ε, hε, δ, hδ, hx, hy⟩ := hg.exists_eps_delta xbar ybar hne heq
    exact ⟨ε, hε, δ, hδ, fun x hx' ↦ hx x hx'.1, fun y hy' ↦ hy y hy'.1⟩

end Papers.arxiv_2410_22576
