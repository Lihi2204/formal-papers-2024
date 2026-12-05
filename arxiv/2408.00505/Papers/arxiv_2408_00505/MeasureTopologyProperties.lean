module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumajit Dey, Sudip Kumar Acharyya,
   Dhananjoy Mandal, "Structure spaces and allied problems on a class of rings of measurable
   functions", arXiv:2408.00505 (v1), https://arxiv.org/abs/2408.00505v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_00505/README.md.
-/

public import Papers.arxiv_2408_00505.MeasureTopologies

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness, Pseudometrizability, and Coincidence of $u_\mu$ and $m_\mu$ Topologies

This module continues the formalization of Section 5 of Soumajit Dey, Sudip Kumar Acharyya, and
Dhananjoy Mandal, *Structure spaces and allied problems on a class of rings of measurable
functions* (`arXiv:2408.00505v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_00505.isClopen_essBounded_withUTopology`,
  `Papers.arxiv_2408_00505.scalarRay`, `Papers.arxiv_2408_00505.continuous_scalarRay_iff`,
  `Papers.arxiv_2408_00505.connectedComponent_zero_withUTopology`,
  `Papers.arxiv_2408_00505.connectedSpace_withUTopology_iff`: clopenness of
  $S \cap L^\infty(X, \mathcal{A}, \mu)$, continuity of scalar rays, the connected component of
  $0$, and characterization of connectedness in the $u_\mu$-topology.
- `Papers.arxiv_2408_00505.essSupDist`,
  `Papers.arxiv_2408_00505.instPseudoMetricSpaceWithUTopology`,
  `Papers.arxiv_2408_00505.instPseudoMetrizableSpaceWithUTopology`,
  `Papers.arxiv_2408_00505.uTopology_eq_pseudoMetric_topology`: bounded $\mu$-essential supremum
  pseudometric generating the $u_\mu$-topology.
- `Papers.arxiv_2408_00505.uTopology_eq_mTopology_tfae`: five-way equivalence between
  $u_\mu = m_\mu$, pseudometrizability of $S_m$, first countability of $S_m$, finiteness of
  pairwise disjoint positive-measure measurable families, and
  $\mathcal{M}(X, \mathcal{A}) = L^\infty(X, \mathcal{A}, \mu)$.
- `Papers.arxiv_2408_00505.uLiteralTopology_ne_uTopology_real_volume`,
  `Papers.arxiv_2408_00505.not_connectedSpace_essBounded_uLiteralTopology_real_volume`,
  `Papers.arxiv_2408_00505.top_eq_essBoundedSubring_dirac_zero`,
  `Papers.arxiv_2408_00505.uLiteralTopology_ne_mLiteralTopology_nat_dirac`: explicit
  counterexamples on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \lambda)$ and
  $(\mathbb{N}, \mathcal{P}(\mathbb{N}), \delta_0)$ separating the literal-basis topologies from
  the $\mu$-essential topologies.

## Source correspondence

- Theorem 5.3 (`\label{component of 0 }`, lines 319–325) & Corollary 5.4 (`\label{Contains}`,
  lines 326–331): `isClopen_essBounded_withUTopology`, `scalarRay`, `continuous_scalarRay_iff`,
  `connectedComponent_zero_withUTopology`, `connectedSpace_withUTopology_iff`.
- Theorem 5.5 (`\label{pseudometrizable}`, lines 333–335): `essSupDist`,
  `instPseudoMetricSpaceWithUTopology`, `instPseudoMetrizableSpaceWithUTopology`,
  `uTopology_eq_pseudoMetric_topology`.
- Theorem 5.6 (lines 337–356): `uTopology_eq_mTopology_tfae`.

## Formalization Notes

See `Papers/arxiv_2408_00505/MeasureTopologies.lean` and `README.md#formalization-notes` for
the distinction between the $\mu$-essential bases (`uTopology`, `mTopology`) under which
Theorems 5.3–5.6 hold and the literal externally indexed bases (`uLiteralTopology`,
`mLiteralTopology`), whose collapse to the $\mu$-independent uniform and $m$-topologies is
witnessed here by `uLiteralTopology_ne_uTopology_real_volume`,
`not_connectedSpace_essBounded_uLiteralTopology_real_volume`,
`top_eq_essBoundedSubring_dirac_zero`, and `uLiteralTopology_ne_mLiteralTopology_nat_dirac`.
-/

public section

namespace Papers.arxiv_2408_00505

open Function

/-! ### 1. Connected Component of $0$ and Connectedness in $u_\mu$-Topology (5.3 & 5.4) -/

section Connectedness

variable {X : Type*} [MeasurableSpace X]

private lemma mem_essBounded_of_mem_uBasic {S : Subring (MeasurableFun X)}
    {μ : MeasureTheory.Measure X} {f g : S} {ε : ℝ}
    (hf : f.1 ∈ essBoundedSubring μ) (hg : g ∈ uBasic S μ f ε) :
    g.1 ∈ essBoundedSubring μ := by
  obtain ⟨C, hC, E₁, hE₁, hfC⟩ := mem_essBoundedSubring_iff.mp hf
  obtain ⟨E₂, hE₂, hg₂⟩ := mem_uBasic_iff.mp hg
  have hε : 0 < ε := by
    by_contra hle
    have h0 : ENNReal.ofReal ε = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)
    rw [mem_uBasicLiteral_iff, h0] at hg₂
    exact not_lt_zero hg₂
  refine mem_essBoundedSubring_iff.mpr
    ⟨C + ε, add_pos hC hε, E₁ ∪ E₂, union_mem_nullMeasurableSets hE₁ hE₂, fun x hx ↦ ?_⟩
  have hx₁ := hfC x (fun h ↦ hx (Or.inl h))
  have hx₂ := abs_lt_of_supOffSet_lt hg₂ (fun h ↦ hx (Or.inr h))
  have htri : |g.1 x| ≤ |f.1 x| + |f.1 x - g.1 x| := by
    have hsub := abs_sub (f.1 x) (f.1 x - g.1 x)
    have heq : f.1 x - (f.1 x - g.1 x) = g.1 x := by ring
    rwa [heq] at hsub
  linarith

/-- The subset $S \cap L^\infty(X, \mathcal{A}, \mu)$ is clopen in `WithUTopology S μ` (without
requiring `ContainsRealConsts S` or `IsChiRing S`). -/
theorem isClopen_essBounded_withUTopology (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    IsClopen {f : WithUTopology S μ | f.toSubring.1 ∈ essBoundedSubring μ} := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, WithUTopology.isOpen_iff_basicBall]
    intro f hf
    refine ⟨1, zero_lt_one, fun g hg hgb ↦ hf ?_⟩
    exact mem_essBounded_of_mem_uBasic hgb (mem_uBasic_comm.mp hg)
  · rw [WithUTopology.isOpen_iff_basicBall]
    intro f hf
    exact ⟨1, zero_lt_one, fun g hg ↦ mem_essBounded_of_mem_uBasic hf hg⟩

/-- Scalar ray $\phi_f : \mathbb{R} \to S_u(X, \mathcal{A}, \mu)$ sending `r` to `r • f`. -/
@[expose]
def scalarRay {S : Subring (MeasurableFun X)} [ContainsRealConsts S]
    {μ : MeasureTheory.Measure X} (f : WithUTopology S μ) (r : ℝ) : WithUTopology S μ :=
  ⟨⟨r • f.toSubring.1, smul_mem_of_containsRealConsts r f.toSubring.2⟩⟩

/-- Definitional unfolding of `scalarRay`. -/
theorem scalarRay_def {S : Subring (MeasurableFun X)} [ContainsRealConsts S]
    {μ : MeasureTheory.Measure X} (f : WithUTopology S μ) (r : ℝ) :
    scalarRay f r =
      ⟨⟨r • f.toSubring.1, smul_mem_of_containsRealConsts r f.toSubring.2⟩⟩ := rfl

@[simp, grind =]
theorem scalarRay_apply {S : Subring (MeasurableFun X)} [ContainsRealConsts S]
    {μ : MeasureTheory.Measure X} (f : WithUTopology S μ) (r : ℝ) (x : X) :
    (scalarRay f r).toSubring.1 x = r * f.toSubring.1 x := rfl

@[simp]
theorem scalarRay_zero {S : Subring (MeasurableFun X)} [ContainsRealConsts S]
    {μ : MeasureTheory.Measure X} (f : WithUTopology S μ) :
    scalarRay f 0 = 0 := by
  ext x; simp

@[simp]
theorem scalarRay_one {S : Subring (MeasurableFun X)} [ContainsRealConsts S]
    {μ : MeasureTheory.Measure X} (f : WithUTopology S μ) :
    scalarRay f 1 = f := by
  ext x; simp

/-- The scalar ray `scalarRay f : ℝ → WithUTopology S μ` is continuous if and only if
`f.toSubring.1 ∈ essBoundedSubring μ`. -/
theorem continuous_scalarRay_iff {S : Subring (MeasurableFun X)} [ContainsRealConsts S]
    {μ : MeasureTheory.Measure X} (f : WithUTopology S μ) :
    Continuous (scalarRay f) ↔ f.toSubring.1 ∈ essBoundedSubring μ := by
  refine ⟨fun hcont ↦ ?_, fun hf ↦ ?_⟩
  · have hopen : IsOpen (scalarRay f ⁻¹' WithUTopology.basicBall 0 1) :=
      (WithUTopology.isOpen_basicBall 0 zero_lt_one).preimage hcont
    have h0 : (0 : ℝ) ∈ scalarRay f ⁻¹' WithUTopology.basicBall 0 1 := by
      simp [self_mem_uBasic _ zero_lt_one]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    obtain ⟨E₀, hE₀, hlit⟩ := mem_uBasic_iff.mp (hball hmem)
    refine mem_essBoundedSubring_iff.mpr ⟨2 / δ, div_pos two_pos hδ, E₀, hE₀, fun x hx ↦ ?_⟩
    have hlt := abs_lt_of_supOffSet_lt hlit hx
    simp only [WithUTopology.toSubring_zero, subring_zero_apply, scalarRay_apply, zero_sub,
      abs_neg, abs_mul, abs_of_pos (half_pos hδ)] at hlt
    exact (le_div_iff₀' (half_pos hδ)).mpr hlt.le |>.trans_eq (by ring)
  · obtain ⟨C, hC, E₀, hE₀, hfC⟩ := mem_essBoundedSubring_iff.mp hf
    rw [continuous_def]
    intro W hW
    rw [Metric.isOpen_iff]
    intro r₀ hr₀
    obtain ⟨ε, hε, hsub⟩ := (WithUTopology.isOpen_iff_basicBall.mp hW) (scalarRay f r₀) hr₀
    refine ⟨ε / (2 * C), div_pos hε (mul_pos two_pos hC), fun r hr ↦ hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hr
    refine mem_uBasic_iff.mpr ⟨E₀, hE₀, ?_⟩
    rw [mem_uBasicLiteral_iff]
    refine (supOffSet_le_of_forall_le fun x hx ↦ ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
    simp only [scalarRay_apply]
    have hsub_eq : r₀ * f.toSubring.1 x - r * f.toSubring.1 x = (r₀ - r) * f.toSubring.1 x := by
      ring
    rw [hsub_eq, abs_mul, abs_sub_comm]
    calc |r - r₀| * |f.toSubring.1 x|
        ≤ (ε / (2 * C)) * C :=
          mul_le_mul hr.le (hfC x hx) (abs_nonneg _) (div_pos hε (mul_pos two_pos hC)).le
      _ = ε / 2 := by
          have hCne : C ≠ 0 := hC.ne'
          field_simp [hCne]

/-- Connected component of `0` in `WithUTopology S μ` when `S` contains all real constant
functions: `connectedComponent 0 = S ∩ L^∞(X, A, μ)`. -/
theorem connectedComponent_zero_withUTopology (S : Subring (MeasurableFun X))
    [ContainsRealConsts S] (μ : MeasureTheory.Measure X) :
    connectedComponent (0 : WithUTopology S μ) =
      {f : WithUTopology S μ | f.toSubring.1 ∈ essBoundedSubring μ} := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (isClopen_essBounded_withUTopology S μ).connectedComponent_subset
      (essBoundedSubring μ).zero_mem
  · intro f hf
    have hcont : Continuous (scalarRay f) := (continuous_scalarRay_iff f).mpr hf
    have hpre : IsPreconnected (Set.range (scalarRay f)) :=
      (isConnected_range hcont).isPreconnected
    exact hpre.subset_connectedComponent ⟨0, scalarRay_zero f⟩ ⟨1, scalarRay_one f⟩

/-- `WithUTopology S μ` is connected if and only if `S ≤ essBoundedSubring μ`. -/
theorem connectedSpace_withUTopology_iff (S : Subring (MeasurableFun X))
    [ContainsRealConsts S] (μ : MeasureTheory.Measure X) :
    ConnectedSpace (WithUTopology S μ) ↔ S ≤ essBoundedSubring μ := by
  refine ⟨fun hconn f hf ↦ ?_, fun hle ↦ ?_⟩
  · have huniv : connectedComponent (0 : WithUTopology S μ) = Set.univ :=
      PreconnectedSpace.connectedComponent_eq_univ 0
    have hmem : (⟨⟨f, hf⟩⟩ : WithUTopology S μ) ∈ connectedComponent (0 : WithUTopology S μ) := by
      rw [huniv]; exact Set.mem_univ _
    rwa [connectedComponent_zero_withUTopology] at hmem
  · refine connectedSpace_iff_connectedComponent.mpr ⟨0, Set.eq_univ_iff_forall.mpr fun f ↦ ?_⟩
    rw [connectedComponent_zero_withUTopology]
    exact hle f.toSubring.2

end Connectedness

/-! ### 2. Essential-Supremum Pseudometric on $S_u(X, \mathcal{A}, \mu)$ (Theorem 5.5) -/

section Pseudometric

variable {X : Type*} [MeasurableSpace X]

private lemma exists_nullSet_supOffSet_lt {μ : MeasureTheory.Measure X}
    {h : X → ℝ} {c : ENNReal} (hlt : (⨅ A ∈ nullMeasurableSets μ, supOffSet h A) < c) :
    ∃ A ∈ nullMeasurableSets μ, supOffSet h A < c := by
  by_contra hno
  push Not at hno
  exact not_lt_of_ge (le_iInf₂ fun A hA ↦ hno A hA) hlt

private noncomputable def essSupEDist (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) (f g : S) : ENNReal :=
  ⨅ A ∈ nullMeasurableSets μ, supOffSet (fun x ↦ f.1 x - g.1 x) A

private lemma essSupEDist_self (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X)
    (f : S) : essSupEDist S μ f f = 0 := by
  refine le_antisymm ?_ zero_le
  exact iInf₂_le_of_le ∅ (empty_mem_nullMeasurableSets μ) (by simp [sub_self])

private lemma essSupEDist_comm (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X)
    (f g : S) : essSupEDist S μ f g = essSupEDist S μ g f := by
  simp only [essSupEDist, supOffSet_comm_sub]

private lemma essSupEDist_triangle (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X)
    (f g h : S) :
    essSupEDist S μ f h ≤ essSupEDist S μ f g + essSupEDist S μ g h := by
  by_cases htop : essSupEDist S μ f g + essSupEDist S μ g h = ⊤
  · rw [htop]; exact le_top
  have hfg_ne : essSupEDist S μ f g ≠ ⊤ := fun h1 ↦ htop (by simp [h1])
  have hgh_ne : essSupEDist S μ g h ≠ ⊤ := fun h2 ↦ htop (by simp [h2])
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hhalf : (0 : ENNReal) < (ε : ENNReal) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
  have hlt₁ : essSupEDist S μ f g < essSupEDist S μ f g + (ε : ENNReal) / 2 :=
    ENNReal.lt_add_right hfg_ne hhalf.ne'
  have hlt₂ : essSupEDist S μ g h < essSupEDist S μ g h + (ε : ENNReal) / 2 :=
    ENNReal.lt_add_right hgh_ne hhalf.ne'
  obtain ⟨A, hA, hA_lt⟩ := exists_nullSet_supOffSet_lt hlt₁
  obtain ⟨B, hB, hB_lt⟩ := exists_nullSet_supOffSet_lt hlt₂
  calc essSupEDist S μ f h
      ≤ supOffSet (fun x ↦ f.1 x - h.1 x) (A ∪ B) :=
        biInf_le _ (union_mem_nullMeasurableSets hA hB)
    _ ≤ supOffSet (fun x ↦ f.1 x - g.1 x) A + supOffSet (fun x ↦ g.1 x - h.1 x) B :=
        supOffSet_sub_triangle _ _ _ A B
    _ ≤ (essSupEDist S μ f g + (ε : ENNReal) / 2) +
          (essSupEDist S μ g h + (ε : ENNReal) / 2) := add_le_add hA_lt.le hB_lt.le
    _ = essSupEDist S μ f g + essSupEDist S μ g h + ε := by
        rw [add_add_add_comm, ENNReal.add_halves]

/-- Bounded $\mu$-essential supremum pseudometric
$d(f, g) = \min\{1, \inf_{A \in \mathcal{A}_0} \sup_{x \in X \setminus A} |f(x) - g(x)|\}$ on `S`.
-/
@[expose]
noncomputable def essSupDist (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X)
    (f g : S) : ℝ :=
  (min 1 (⨅ A ∈ nullMeasurableSets μ, supOffSet (fun x ↦ f.1 x - g.1 x) A)).toReal

/-- Definitional unfolding of `essSupDist`. -/
theorem essSupDist_def (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) (f g : S) :
    essSupDist S μ f g =
      (min 1 (⨅ A ∈ nullMeasurableSets μ, supOffSet (fun x ↦ f.1 x - g.1 x) A)).toReal := rfl

@[simp]
theorem essSupDist_self (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) (f : S) :
    essSupDist S μ f f = 0 := by
  change (min 1 (essSupEDist S μ f f)).toReal = 0
  rw [essSupEDist_self, min_eq_right zero_le_one, ENNReal.toReal_zero]

theorem essSupDist_comm (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) (f g : S) :
    essSupDist S μ f g = essSupDist S μ g f := by
  change (min 1 (essSupEDist S μ f g)).toReal = (min 1 (essSupEDist S μ g f)).toReal
  rw [essSupEDist_comm]

theorem essSupDist_triangle (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X)
    (f g h : S) :
    essSupDist S μ f h ≤ essSupDist S μ f g + essSupDist S μ g h := by
  change (min 1 (essSupEDist S μ f h)).toReal ≤
    (min 1 (essSupEDist S μ f g)).toReal + (min 1 (essSupEDist S μ g h)).toReal
  have h1 : min 1 (essSupEDist S μ f g) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have h2 : min 1 (essSupEDist S μ g h) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  rw [← ENNReal.toReal_add h1 h2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) ?_
  by_cases ha : 1 ≤ essSupEDist S μ f g
  · rw [min_eq_left ha]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right zero_le)
  · by_cases hb : 1 ≤ essSupEDist S μ g h
    · rw [min_eq_left hb]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left zero_le)
    · rw [min_eq_right (le_of_not_ge ha), min_eq_right (le_of_not_ge hb)]
      exact (min_le_right _ _).trans (essSupEDist_triangle S μ f g h)

private lemma mem_uBasic_of_essSupDist_lt {S : Subring (MeasurableFun X)}
    {μ : MeasureTheory.Measure X} {f g : S} {ε : ℝ}
    (hd : essSupDist S μ f g < min ε 1) : g ∈ uBasic S μ f ε := by
  have hne : min 1 (essSupEDist S μ f g) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hlt : min 1 (essSupEDist S μ f g) < ENNReal.ofReal (min ε 1) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr hd
  have hle1 : ENNReal.ofReal (min ε 1) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (min_le_right ε 1)
  have hed : essSupEDist S μ f g < ENNReal.ofReal (min ε 1) := by
    rcases min_lt_iff.mp hlt with h1 | hed
    · exact absurd h1 (not_lt.mpr hle1)
    · exact hed
  obtain ⟨A, hA, hAlt⟩ := exists_nullSet_supOffSet_lt hed
  exact mem_uBasic_iff.mpr
    ⟨A, hA, hAlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_left ε 1))⟩

private lemma essSupDist_lt_of_mem_uBasic {S : Subring (MeasurableFun X)}
    {μ : MeasureTheory.Measure X} {f g : S} {δ : ℝ}
    (hg : g ∈ uBasic S μ f (min δ 1)) : essSupDist S μ f g < δ := by
  obtain ⟨A, hA, hAlt⟩ := mem_uBasic_iff.mp hg
  have hed : min 1 (essSupEDist S μ f g) < ENNReal.ofReal (min δ 1) :=
    ((min_le_right _ _).trans (biInf_le _ hA)).trans_lt hAlt
  have htr : essSupDist S μ f g < min δ 1 := by
    have hne : min 1 (essSupEDist S μ f g) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    exact (ENNReal.lt_ofReal_iff_toReal_lt hne).mp hed
  exact htr.trans_le (min_le_left δ 1)

/-- Open sets of `uTopology S μ` coincide with $\epsilon$-ball open sets of `essSupDist S μ`. -/
theorem isOpen_uTopology_iff_essSupDist {S : Subring (MeasurableFun X)}
    {μ : MeasureTheory.Measure X} {U : Set S} :
    (uTopology S μ).IsOpen U ↔ ∀ f ∈ U, ∃ ε > 0, ∀ g : S, essSupDist S μ f g < ε → g ∈ U := by
  rw [isOpen_uTopology_iff]
  refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := h f hf
    exact ⟨min ε 1, lt_min hε zero_lt_one, fun g hg ↦ hsub (mem_uBasic_of_essSupDist_lt hg)⟩
  · obtain ⟨δ, hδ, hsub⟩ := h f hf
    exact ⟨min δ 1, lt_min hδ zero_lt_one, fun g hg ↦ hsub g (essSupDist_lt_of_mem_uBasic hg)⟩

/-- `uTopology S μ` equals the topology induced directly by the pseudometric `essSupDist S μ`. -/
theorem uTopology_eq_pseudoMetric_topology (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    uTopology S μ =
      (UniformSpace.ofDist (essSupDist S μ) (essSupDist_self S μ) (essSupDist_comm S μ)
        (essSupDist_triangle S μ)).toTopologicalSpace :=
  TopologicalSpace.ext (funext fun _ ↦ propext ((isOpen_uTopology_iff_essSupDist).trans
    (forall₂_congr fun f _ ↦
      ((UniformSpace.hasBasis_ofFun (exists_gt (0 : ℝ)) (essSupDist S μ) (essSupDist_self S μ)
        (essSupDist_comm S μ) (essSupDist_triangle S μ)
        UniformSpace.ofDist_aux).comap (Prod.mk f)).mem_iff.symm)))

/-- Canonical `PseudoMetricSpace` structure on `WithUTopology S μ` whose `dist` is `essSupDist`
and whose topology is definitionally `WithUTopology`'s `uTopology`. -/
noncomputable instance instPseudoMetricSpaceWithUTopology (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) : PseudoMetricSpace (WithUTopology S μ) :=
  PseudoMetricSpace.ofDistTopology
    (fun f g ↦ essSupDist S μ f.toSubring g.toSubring)
    (fun f ↦ essSupDist_self S μ f.toSubring)
    (fun f g ↦ essSupDist_comm S μ f.toSubring g.toSubring)
    (fun f g h ↦ essSupDist_triangle S μ f.toSubring g.toSubring h.toSubring)
    (fun W ↦ by
      rw [WithUTopology.isOpen_iff, isOpen_uTopology_iff_essSupDist]
      exact ⟨fun h f hf ↦ let ⟨ε, hε, hsub⟩ := h f.toSubring hf
          ⟨ε, hε, fun g hg ↦ hsub g.toSubring hg⟩,
        fun h f hf ↦ let ⟨ε, hε, hsub⟩ := h ⟨f⟩ hf
          ⟨ε, hε, fun g hg ↦ hsub ⟨g⟩ hg⟩⟩)

@[simp, grind =]
theorem dist_withUTopology {S : Subring (MeasurableFun X)} {μ : MeasureTheory.Measure X}
    (f g : WithUTopology S μ) :
    dist f g = essSupDist S μ f.toSubring g.toSubring := rfl

/-- `WithUTopology S μ` is pseudometrizable for every subring `S` and measure `μ`. -/
instance instPseudoMetrizableSpaceWithUTopology (S : Subring (MeasurableFun X))
    (μ : MeasureTheory.Measure X) :
    TopologicalSpace.PseudoMetrizableSpace (WithUTopology S μ) :=
  inferInstance

end Pseudometric

/-! ### 3. Five-Way Coincidence of $u_\mu$- and $m_\mu$-Topologies (Theorem 5.6) -/

section CoincidenceTFAE

variable {X : Type*} [MeasurableSpace X]

private noncomputable def diagonalMajorant {A : ℕ → Set X} (hAm : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) (u_seq : ℕ → MeasurableFun X) : MeasurableFun X :=
  ⟨fun x ↦ ((⋃ k, A k)ᶜ).indicator (fun _ ↦ (1 : ℝ)) x +
      ∑' k : ℕ, (A k).indicator (fun y ↦ (1 / 2 : ℝ) * u_seq k y) x, by
    refine (measurable_const.indicator (MeasurableSet.iUnion hAm).compl).add ?_
    refine measurable_of_tendsto_metrizable
      (f := fun N x ↦ ∑ k ∈ Finset.range N, (A k).indicator (fun y ↦ (1 / 2 : ℝ) * u_seq k y) x)
      (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦
        (measurable_const.mul (u_seq k).measurable).indicator (hAm k))
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    refine (Summable.hasSum ?_).tendsto_sum_nat
    by_cases hx : ∃ n : ℕ, x ∈ A n
    · obtain ⟨n, hxn⟩ := hx
      refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
      have hkn : k ≠ n := Finset.notMem_singleton.mp hk
      exact Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj hkn) hxn) _
    · push Not at hx
      exact summable_of_ne_finset_zero (s := ∅) fun k _ ↦ Set.indicator_of_notMem (hx k) _⟩

private lemma diagonalMajorant_apply_of_mem {A : ℕ → Set X} (hAm : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) (u_seq : ℕ → MeasurableFun X) {n : ℕ} {x : X}
    (hx : x ∈ A n) :
    diagonalMajorant hAm hdisj u_seq x = (1 / 2 : ℝ) * u_seq n x := by
  change ((⋃ k, A k)ᶜ).indicator (fun _ ↦ (1 : ℝ)) x +
      ∑' k : ℕ, (A k).indicator (fun y ↦ (1 / 2 : ℝ) * u_seq k y) x = (1 / 2 : ℝ) * u_seq n x
  have hmemU : x ∈ ⋃ k, A k := Set.mem_iUnion.mpr ⟨n, hx⟩
  rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmemU), zero_add, tsum_eq_single n]
  · exact Set.indicator_of_mem hx _
  · intro k hkn
    exact Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj hkn) hx) _

private lemma diagonalMajorant_pos {A : ℕ → Set X} (hAm : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Disjoint on A)) {u_seq : ℕ → MeasurableFun X}
    (hupos : ∀ n x, 0 < u_seq n x) (x : X) :
    0 < diagonalMajorant hAm hdisj u_seq x := by
  by_cases hx : ∃ n : ℕ, x ∈ A n
  · obtain ⟨n, hxn⟩ := hx
    rw [diagonalMajorant_apply_of_mem hAm hdisj u_seq hxn]
    exact mul_pos (by norm_num) (hupos n x)
  · push Not at hx
    change 0 < ((⋃ k, A k)ᶜ).indicator (fun _ ↦ (1 : ℝ)) x +
      ∑' k : ℕ, (A k).indicator (fun y ↦ (1 / 2 : ℝ) * u_seq k y) x
    have hnotU : x ∈ (⋃ k, A k)ᶜ := fun hU ↦ let ⟨n, hxn⟩ := Set.mem_iUnion.mp hU; hx n hxn
    have hfn0 : (fun k : ℕ ↦ (A k).indicator (fun y ↦ (1 / 2 : ℝ) * u_seq k y) x) = fun _ ↦ 0 :=
      funext fun k ↦ Set.indicator_of_notMem (hx k) _
    rw [Set.indicator_of_mem hnotU, hfn0, tsum_zero, add_zero]
    exact zero_lt_one

private lemma finite_disjoint_pos_of_firstCountable {μ : MeasureTheory.Measure X}
    {S : Subring (MeasurableFun X)} [IsChiRing S] [ContainsRealConsts S]
    (hfc : FirstCountableTopology (WithMTopology S μ))
    {D : Set (Set X)} (hD : ∀ A ∈ D, MeasurableSet A ∧ 0 < μ A)
    (hDdisj : D.PairwiseDisjoint id) : D.Finite := by
  by_contra hinf
  have : Infinite D := Set.infinite_coe_iff.mpr hinf
  let emb : ℕ ↪ D := Infinite.natEmbedding D
  let A : ℕ → Set X := fun n ↦ (emb n).1
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ (hD _ (emb n).2).1
  have hApos : ∀ n, 0 < μ (A n) := fun n ↦ (hD _ (emb n).2).2
  have hAdisj : Pairwise (Disjoint on A) := fun m n hmn ↦
    hDdisj (emb m).2 (emb n).2 (fun heq ↦ hmn (emb.injective (Subtype.ext heq)))
  have : (nhds (0 : WithMTopology S μ)).IsCountablyGenerated :=
    FirstCountableTopology.nhds_generated_countable 0
  obtain ⟨V, hV⟩ := (nhds (0 : WithMTopology S μ)).exists_antitone_basis
  have hex_u : ∀ n : ℕ, ∃ u : MeasurableFun X,
      (∀ x, 0 < u x) ∧ WithMTopology.basicNbhd 0 u ⊆ V n := fun n ↦ by
    obtain ⟨W, hWV, hWopen, h0W⟩ := mem_nhds_iff.mp (hV.toHasBasis.mem_of_mem trivial)
    obtain ⟨u, hu, hsub⟩ := (WithMTopology.isOpen_iff_basicNbhd.mp hWopen) 0 h0W
    exact ⟨u, hu, hsub.trans hWV⟩
  choose u_seq hu_pos hu_sub using hex_u
  let u := diagonalMajorant hAm hAdisj u_seq
  have hupos : ∀ x, 0 < u x := diagonalMajorant_pos hAm hAdisj hu_pos
  have hnbhd : WithMTopology.basicNbhd 0 u ∈ nhds (0 : WithMTopology S μ) :=
    (WithMTopology.isOpen_basicNbhd 0 hupos).mem_nhds (self_mem_mBasic _ hupos)
  obtain ⟨n, -, hn_sub⟩ := hV.toHasBasis.mem_iff.mp hnbhd
  have hbasic_sub : WithMTopology.basicNbhd (S := S) (μ := μ) 0 (u_seq n) ⊆
      WithMTopology.basicNbhd 0 u := (hu_sub n).trans hn_sub
  let shell : {q : ℚ // 0 < q} → Set X := fun q ↦
    {x ∈ A n | (q.1 : ℝ) < u_seq n x ∧ u_seq n x ≤ 2 * (q.1 : ℝ)}
  have hshell_meas : ∀ q, MeasurableSet (shell q) := fun q ↦
    (hAm n).inter ((measurableSet_lt measurable_const (u_seq n).measurable).inter
      (measurableSet_le (u_seq n).measurable measurable_const))
  have hAn_eq : A n = ⋃ q : {q : ℚ // 0 < q}, shell q := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion_subset fun _ y hy ↦ hy.1)
    have hy : 0 < u_seq n x := hu_pos n x
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (half_lt_self hy)
    have hq_pos : 0 < q := Rat.cast_pos (K := ℝ).mp (lt_trans (half_pos hy) hq1)
    exact Set.mem_iUnion.mpr ⟨⟨q, hq_pos⟩, hx, hq2, by linarith⟩
  have hex_shell : ∃ q : {q : ℚ // 0 < q}, 0 < μ (shell q) := by
    by_contra hzero
    push Not at hzero
    have hnull : ∀ q, μ (shell q) = 0 := fun q ↦ le_antisymm (hzero q) zero_le
    have hAn0 : μ (A n) = 0 := by rw [hAn_eq]; exact MeasureTheory.measure_iUnion_null hnull
    exact (hApos n).ne' hAn0
  obtain ⟨q, hq_meas_pos⟩ := hex_shell
  let B := shell q
  have hBm : MeasurableSet B := hshell_meas q
  let c : ℝ := (q.1 : ℝ)
  have hc_pos : 0 < c := Rat.cast_pos.mpr q.2
  let g : WithMTopology S μ :=
    ⟨⟨c • chi B hBm, smul_mem_of_containsRealConsts c (IsChiRing.chi_mem B hBm)⟩⟩
  have hg_in : g ∈ WithMTopology.basicNbhd 0 (u_seq n) := by
    refine mem_mBasic_iff.mpr ⟨∅, empty_mem_nullMeasurableSets μ, fun x _ ↦ ?_⟩
    change |(0 : ℝ) - (c • chi B hBm) x| < u_seq n x
    rw [zero_sub, abs_neg, MeasurableFun.smul_apply]
    by_cases hxB : x ∈ B
    · rw [chi_apply_of_mem hBm hxB, mul_one, abs_of_pos hc_pos]
      exact hxB.2.1
    · rw [chi_apply_of_notMem hBm hxB, mul_zero, abs_zero]
      exact hu_pos n x
  obtain ⟨E, hE, hgE⟩ := mem_mBasic_iff.mp (hbasic_sub hg_in)
  have hBE_ne : (B \ E).Nonempty := by
    by_contra hempty
    have hsub : B ⊆ E := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hempty)
    exact hq_meas_pos.ne' (MeasureTheory.measure_mono_null hsub hE.2)
  obtain ⟨x₀, hx₀B, hx₀E⟩ := hBE_ne
  have hlt := hgE x₀ hx₀E
  change |(0 : ℝ) - (c • chi B hBm) x₀| < u x₀ at hlt
  rw [zero_sub, abs_neg, MeasurableFun.smul_apply, chi_apply_of_mem hBm hx₀B, mul_one,
    abs_of_pos hc_pos, diagonalMajorant_apply_of_mem hAm hAdisj u_seq hx₀B.1] at hlt
  linarith [hx₀B.2.2]

private lemma top_eq_essBounded_of_finite_disjoint_pos {μ : MeasureTheory.Measure X}
    (hfin : ∀ D : Set (Set X), (∀ A ∈ D, MeasurableSet A ∧ 0 < μ A) →
      D.PairwiseDisjoint id → D.Finite) :
    (⊤ : Subring (MeasurableFun X)) = essBoundedSubring μ := by
  refine le_antisymm (fun f _ ↦ ?_) le_top
  let F : ℕ → Set X := fun n ↦ {x : X | (n : ℝ) < |f x| ∧ |f x| ≤ (n : ℝ) + 1}
  have hFm : ∀ n, MeasurableSet (F n) := fun n ↦
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp f.measurable)).inter
      (measurableSet_le (continuous_abs.measurable.comp f.measurable) measurable_const)
  have hFdisj : Pairwise (Disjoint on F) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith [hxm.2, hxn.1]
    · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith [hxn.2, hxm.1]
  let D : Set (Set X) := {A : Set X | ∃ n : ℕ, A = F n ∧ 0 < μ (F n)}
  have hDfin : D.Finite := hfin D
    (by rintro _ ⟨n, rfl, hn⟩; exact ⟨hFm n, hn⟩)
    (by
      rintro _ ⟨m, rfl, _⟩ _ ⟨n, rfl, _⟩ hne
      exact hFdisj (fun hmn ↦ hne (congrArg F hmn)))
  let posIdx : Set ℕ := {n : ℕ | 0 < μ (F n)}
  have hIdx_fin : posIdx.Finite := by
    refine Set.Finite.of_finite_image (f := F) (hDfin.subset ?_) ?_
    · rintro _ ⟨n, hn, rfl⟩; exact ⟨n, rfl, hn⟩
    · intro m hm n _ hEq
      by_contra hmn
      have hdisj_mn : Disjoint (F m) (F n) := hFdisj hmn
      rw [← hEq] at hdisj_mn
      have hempty : F m = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ Set.disjoint_left.mp hdisj_mn hx hx
      have h0 : μ (F m) = 0 := by rw [hempty, MeasureTheory.measure_empty]
      exact hm.ne' h0
  let N : ℕ := hIdx_fin.toFinset.sup id + 1
  have hnull : ∀ k : {n : ℕ // N ≤ n}, F k.1 ∈ nullMeasurableSets μ := fun k ↦ by
    refine ⟨hFm k.1, ?_⟩
    by_contra hne0
    have hpos : k.1 ∈ posIdx := pos_iff_ne_zero.mpr hne0
    have hle : k.1 ≤ hIdx_fin.toFinset.sup id :=
      Finset.le_sup (f := id) (hIdx_fin.mem_toFinset.mpr hpos)
    omega
  let E : Set X := ⋃ k : {n : ℕ // N ≤ n}, F k.1
  refine mem_essBoundedSubring_iff.mpr
    ⟨(N : ℝ) + 1, by positivity, E, iUnion_mem_nullMeasurableSets hnull, fun x hxE ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hceil_ge : N + 2 ≤ ⌈|f x|⌉₊ := by
    by_contra hlt
    have hle : ⌈|f x|⌉₊ ≤ N + 1 := by omega
    have hreal : |f x| ≤ ((N + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil |f x|).trans (by exact_mod_cast hle)
    push_cast at hreal
    linarith
  let k : ℕ := ⌈|f x|⌉₊ - 1
  have hkN : N ≤ k := by omega
  have hk1 : k + 1 = ⌈|f x|⌉₊ := by omega
  have hupper : |f x| ≤ (k : ℝ) + 1 := by
    have hle := Nat.le_ceil |f x|
    rw [← hk1] at hle
    exact_mod_cast hle
  have hlower : (k : ℝ) < |f x| := by
    by_contra hle
    have hceil_le : ⌈|f x|⌉₊ ≤ k := Nat.ceil_le.mpr (not_lt.mp hle)
    omega
  exact hxE (Set.mem_iUnion.mpr ⟨⟨k, hkN⟩, hlower, hupper⟩)

/-- Five-way coincidence characterization for `uTopology S μ` and `mTopology S μ` on any
$\chi$-ring `S` containing all real constant functions. -/
theorem uTopology_eq_mTopology_tfae (μ : MeasureTheory.Measure X)
    (S : Subring (MeasurableFun X)) [IsChiRing S] [ContainsRealConsts S] :
    List.TFAE
      [ uTopology S μ = mTopology S μ,
        TopologicalSpace.PseudoMetrizableSpace (WithMTopology S μ),
        FirstCountableTopology (WithMTopology S μ),
        ∀ D : Set (Set X), (∀ A ∈ D, MeasurableSet A ∧ 0 < μ A) →
          D.PairwiseDisjoint id → D.Finite,
        (⊤ : Subring (MeasurableFun X)) = essBoundedSubring μ ] := by
  tfae_have 1 → 2 := fun heq ↦ by
    have hind : Topology.IsInducing
        (fun f : WithMTopology S μ ↦ (⟨f.toSubring⟩ : WithUTopology S μ)) := by
      refine ⟨?_⟩
      change WithMTopology.instTopologicalSpace =
        ((uTopology S μ).induced WithUTopology.toSubring).induced
          (fun f : WithMTopology S μ ↦ (⟨f.toSubring⟩ : WithUTopology S μ))
      rw [induced_compose, heq]
      rfl
    exact hind.pseudoMetrizableSpace
  tfae_have 2 → 3 := fun hpm ↦
    @TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology _ _ hpm
  tfae_have 3 → 4 := fun hfc D hD hdisj ↦ finite_disjoint_pos_of_firstCountable hfc hD hdisj
  tfae_have 4 → 5 := fun hfin ↦ top_eq_essBounded_of_finite_disjoint_pos hfin
  tfae_have 5 → 1 := fun htop ↦ by
    refine le_antisymm ?_ (mTopology_le_uTopology S μ)
    intro U hU
    refine isOpen_uTopology_iff.mpr fun h hh ↦ ?_
    obtain ⟨u, hupos, hsub⟩ := (isOpen_mTopology_iff.mp hU) h hh
    have hinv : pointwiseInv u ∈ essBoundedSubring μ := by
      rw [← htop]; exact Subring.mem_top _
    obtain ⟨M, hM, F₀, hF₀, hMbound⟩ := mem_essBoundedSubring_iff.mp hinv
    refine ⟨1 / M, one_div_pos.mpr hM, fun g hg ↦ hsub ?_⟩
    obtain ⟨E₁, hE₁, hg₁⟩ := mem_uBasic_iff.mp hg
    refine mem_mBasic_iff.mpr ⟨E₁ ∪ F₀, union_mem_nullMeasurableSets hE₁ hF₀, fun x hx ↦ ?_⟩
    have hx₁ := abs_lt_of_supOffSet_lt hg₁ (fun h0 ↦ hx (Or.inl h0))
    have hx₂ := hMbound x (fun h0 ↦ hx (Or.inr h0))
    rw [pointwiseInv_apply, abs_of_pos (inv_pos.mpr (hupos x))] at hx₂
    have hux_ge : 1 / M ≤ u x := by
      rw [div_le_iff₀ hM]
      have hmul := mul_le_mul_of_nonneg_right hx₂ (hupos x).le
      rwa [inv_mul_cancel₀ (hupos x).ne', mul_comm M (u x)] at hmul
    exact hx₁.trans_le hux_ge
  tfae_finish

end CoincidenceTFAE

/-! ### 4. Literal-Basis Collapse and Explicit Intended-Domain Counterexamples -/

section Counterexamples

/-- Whenever `μ` admits a nonempty measurable null set `E₁`, `uLiteralTopology S μ` is strictly
finer than (hence unequal to) `uTopology S μ` on every $\chi$-ring `S`. -/
theorem uLiteralTopology_ne_uTopology_of_nonempty_null {X : Type*} [MeasurableSpace X]
    {S : Subring (MeasurableFun X)} [IsChiRing S] {μ : MeasureTheory.Measure X}
    {E₁ : Set X} (hE₁ : E₁ ∈ nullMeasurableSets μ) (hne : E₁.Nonempty) :
    uLiteralTopology S μ ≠ uTopology S μ := by
  intro heq
  let U : Set S := uBasicLiteral S 0 1 ∅
  have hU_lit : (uLiteralTopology S μ).IsOpen U :=
    TopologicalSpace.GenerateOpen.basic _
      ⟨0, 1, ∅, zero_lt_one, empty_mem_nullMeasurableSets μ, rfl⟩
  have hU_u : (uTopology S μ).IsOpen U := heq ▸ hU_lit
  obtain ⟨ε, hε, hsub⟩ := (isOpen_uTopology_iff.mp hU_u) 0 (self_mem_uBasicLiteral 0 zero_lt_one ∅)
  let g : S := (1 + 1) * chiSubring S E₁ hE₁.1
  have hg_in : g ∈ uBasic S μ 0 ε := by
    refine mem_uBasic_iff.mpr ⟨E₁, hE₁, ?_⟩
    rw [mem_uBasicLiteral_iff]
    have hzero : supOffSet (fun x ↦ (0 : S).1 x - g.1 x) E₁ = 0 := by
      refine le_antisymm (iSup₂_le fun x hx ↦ ?_) zero_le
      simp [g, chi_apply_of_notMem hE₁.1 hx]
    rw [hzero]
    exact ENNReal.ofReal_pos.mpr hε
  have hg_U : g ∈ U := hsub hg_in
  obtain ⟨x₀, hx₀⟩ := hne
  have hlt := abs_lt_of_supOffSet_lt hg_U (Set.notMem_empty x₀)
  simp only [g, subring_zero_apply, subring_mul_apply, subring_add_apply, subring_one_apply,
    chiSubring_coe, chi_apply_of_mem hE₁.1 hx₀] at hlt
  norm_num at hlt

/-- On `(ℝ, Borel, MeasureTheory.volume)` and `S = ⊤`, the literal topology `uLiteralTopology`
differs from the $\mu$-essential topology `uTopology`. -/
theorem uLiteralTopology_ne_uTopology_real_volume :
    uLiteralTopology (⊤ : Subring (MeasurableFun ℝ)) MeasureTheory.volume ≠
      uTopology (⊤ : Subring (MeasurableFun ℝ)) MeasureTheory.volume :=
  uLiteralTopology_ne_uTopology_of_nonempty_null (E₁ := {0})
    ⟨measurableSet_singleton 0, MeasureTheory.measure_singleton (0 : ℝ)⟩ ⟨0, rfl⟩

/-- Under `uLiteralTopology S μ`, the bounded-function subset `{f : S | f.1 ∈ boundedSubring X}` is
always clopen. -/
theorem isClopen_bounded_uLiteralTopology {X : Type*} [MeasurableSpace X]
    (S : Subring (MeasurableFun X)) (μ : MeasureTheory.Measure X) :
    @IsClopen S (uLiteralTopology S μ) {f : S | f.1 ∈ boundedSubring X} := by
  let _ : TopologicalSpace S := uLiteralTopology S μ
  have hstep : ∀ {f g : S}, f.1 ∈ boundedSubring X → g ∈ uBasicLiteral S f 1 ∅ →
      g.1 ∈ boundedSubring X := by
    intro f g hf hg
    obtain ⟨C, hC⟩ := mem_boundedSubring_iff.mp hf
    refine mem_boundedSubring_iff.mpr ⟨C + 1, fun x ↦ ?_⟩
    have hx := abs_lt_of_supOffSet_lt hg (Set.notMem_empty x)
    have hfx := hC x
    have htri : |g.1 x| ≤ |f.1 x| + |f.1 x - g.1 x| := by
      have hsub := abs_sub (f.1 x) (f.1 x - g.1 x)
      have heq : f.1 x - (f.1 x - g.1 x) = g.1 x := by ring
      rwa [heq] at hsub
    linarith
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff]
    refine isOpen_uLiteralTopology_iff.mpr fun f hf ↦
      ⟨1, zero_lt_one, fun g hg hgb ↦ hf (hstep hgb ?_)⟩
    rw [mem_uBasicLiteral_iff, supOffSet_comm_sub]
    exact hg
  · exact isOpen_uLiteralTopology_iff.mpr fun f hf ↦ ⟨1, zero_lt_one, fun g hg ↦ hstep hf hg⟩

/-- On `(ℝ, Borel, MeasureTheory.volume)`, the intermediate $\chi$-ring
`S = essBoundedSubring MeasureTheory.volume` satisfies `ContainsRealConsts S` and
`S ≤ essBoundedSubring MeasureTheory.volume`, yet is disconnected under `uLiteralTopology`. -/
theorem not_connectedSpace_essBounded_uLiteralTopology_real_volume :
    ¬ @ConnectedSpace (essBoundedSubring (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (uLiteralTopology (essBoundedSubring MeasureTheory.volume) MeasureTheory.volume) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume
  let S : Subring (MeasurableFun ℝ) := essBoundedSubring μ
  let _ : TopologicalSpace S := uLiteralTopology S μ
  intro hconn
  let E : Set ℝ := Set.range (Nat.cast : ℕ → ℝ)
  have hE_cnt : E.Countable := Set.countable_range (Nat.cast : ℕ → ℝ)
  have hEm : MeasurableSet E := hE_cnt.measurableSet
  have hE0 : μ E = 0 := Set.Countable.measure_zero hE_cnt μ
  let f₀ : MeasurableFun ℝ := ⟨E.indicator id, measurable_id.indicator hEm⟩
  have hf₀_ess : f₀ ∈ S := mem_essBoundedSubring_iff.mpr
    ⟨1, zero_lt_one, E, ⟨hEm, hE0⟩, fun x hx ↦ by
      change |E.indicator id x| ≤ 1
      rw [Set.indicator_of_notMem hx, abs_zero]
      exact zero_le_one⟩
  have hf₀_unb : f₀ ∉ boundedSubring ℝ := by
    intro hbdd
    obtain ⟨C, hC⟩ := mem_boundedSubring_iff.mp hbdd
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hle := hC (n : ℝ)
    change |E.indicator id (n : ℝ)| ≤ C at hle
    have hnE : (n : ℝ) ∈ E := ⟨n, rfl⟩
    rw [Set.indicator_of_mem hnE, id_eq, abs_of_nonneg (Nat.cast_nonneg n)] at hle
    linarith
  have hclopen := isClopen_bounded_uLiteralTopology S μ
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · have h0 : (0 : S) ∈ {f : S | f.1 ∈ boundedSubring ℝ} := (boundedSubring ℝ).zero_mem
    rw [hempty] at h0
    exact h0
  · have hmem : (⟨f₀, hf₀_ess⟩ : S) ∈ {f : S | f.1 ∈ boundedSubring ℝ} := by
      rw [huniv]; exact Set.mem_univ _
    exact hf₀_unb hmem

/-- On `(ℕ, ⊤, MeasureTheory.Measure.dirac 0)`, every measurable function is essentially bounded
(`⊤ = essBoundedSubring (Measure.dirac 0)`). -/
theorem top_eq_essBoundedSubring_dirac_zero :
    (⊤ : Subring (MeasurableFun ℕ)) = essBoundedSubring (MeasureTheory.Measure.dirac 0) := by
  refine le_antisymm (fun f _ ↦ ?_) le_top
  let E : Set ℕ := ({0} : Set ℕ)ᶜ
  have hE : E ∈ nullMeasurableSets (MeasureTheory.Measure.dirac 0) := by
    refine ⟨(measurableSet_singleton 0).compl, ?_⟩
    rw [MeasureTheory.Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton 0)) _
  refine mem_essBoundedSubring_iff.mpr
    ⟨|f 0| + 1, by positivity, E, hE, fun n hn ↦ ?_⟩
  have hn0 : n = 0 := by simpa [E] using hn
  rw [hn0]; linarith

/-- On `(ℕ, ⊤, MeasureTheory.Measure.dirac 0)` with `S = ⊤`, even though
`⊤ = essBoundedSubring (Measure.dirac 0)` holds, the literal topologies `uLiteralTopology` and
`mLiteralTopology` do not coincide. -/
theorem uLiteralTopology_ne_mLiteralTopology_nat_dirac :
    uLiteralTopology (⊤ : Subring (MeasurableFun ℕ)) (MeasureTheory.Measure.dirac 0) ≠
      mLiteralTopology (⊤ : Subring (MeasurableFun ℕ)) (MeasureTheory.Measure.dirac 0) := by
  let μ₀ := MeasureTheory.Measure.dirac (0 : ℕ)
  let S : Subring (MeasurableFun ℕ) := ⊤
  intro heq
  let u : MeasurableFun ℕ := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, Measurable.of_discrete⟩
  have hupos : ∀ n : ℕ, 0 < u n := fun n ↦ by change 0 < (1 / 2 : ℝ) ^ n; positivity
  let U : Set S := mBasicLiteral S 0 u ∅
  have hU_m : (mLiteralTopology S μ₀).IsOpen U :=
    TopologicalSpace.GenerateOpen.basic _
      ⟨0, u, ∅, hupos, empty_mem_nullMeasurableSets μ₀, rfl⟩
  have hU_u : (uLiteralTopology S μ₀).IsOpen U := heq.symm ▸ hU_m
  obtain ⟨ε, hε, hsub⟩ :=
    (isOpen_uLiteralTopology_iff.mp hU_u) 0 (self_mem_mBasicLiteral 0 hupos ∅)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hpow_ge : (n : ℝ) < (2 : ℝ) ^ n := by
    clear hn
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast
      have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      calc (k : ℝ) + 1 < (2 : ℝ) ^ k + (2 : ℝ) ^ k := by linarith
        _ = (2 : ℝ) ^ (k + 1) := by ring
  have hun_lt : u n < ε / 2 := by
    change (1 / 2 : ℝ) ^ n < ε / 2
    rw [one_div_pow]
    have hgt : 2 / ε < (2 : ℝ) ^ n := hn.trans hpow_ge
    have hpos : 0 < 2 / ε := div_pos two_pos hε
    have hinv := inv_strictAnti₀ hpos hgt
    simpa [inv_div] using hinv
  let g : S := ⟨MeasurableFun.const ℕ (ε / 2), Subring.mem_top _⟩
  have hg_in : g ∈ uBasicLiteral S 0 ε ∅ := by
    rw [mem_uBasicLiteral_iff]
    refine (supOffSet_le_of_forall_le (c := ε / 2) fun k _ ↦ ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
    change |(0 : ℝ) - MeasurableFun.const ℕ (ε / 2) k| ≤ ε / 2
    rw [MeasurableFun.const_apply, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
  have hg_U : g ∈ U := hsub hg_in
  have hlt := hg_U n (Set.notMem_empty n)
  change |(0 : ℝ) - MeasurableFun.const ℕ (ε / 2) n| < u n at hlt
  rw [MeasurableFun.const_apply, zero_sub, abs_neg, abs_of_pos (half_pos hε)] at hlt
  linarith

end Counterexamples

end Papers.arxiv_2408_00505
