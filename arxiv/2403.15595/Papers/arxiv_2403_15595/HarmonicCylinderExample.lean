module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.ComponentsAndNBO
public import Papers.arxiv_2403_15595.SolenoidAndCantorSpaces
public import PaperLib.Topology.Dimension.CantorManifold
public import PaperLib.Topology.Dimension.ZeroDimensional

/-!
# Harmonic Cylinder Example (`main.tex` L955–957)

Formalizes the Section 5 harmonic-cylinder counterexample from `arXiv:2403.15595v1` under standard
Lean axioms: `HarmonicCylinder` (realizing `(HarmonicFan × [0, 1]) / ({v} × [0, 1])` in
`(ℝ × ℝ) × ℝ`) fails aposyndesis and semi-local connectedness at `{harmonicCylinderBase}`, yet
satisfies `NC₁(X) ∩ D₀(X) = {A ∈ D₀(X) | base ∉ A} = CC₁(X) ∩ D₀(X)` via 2D Cantor-manifold
non-separation on closed zero-dimensional subsets.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace Topology

/-! ### Part 2: Harmonic Cylinder and $D_0(X)$ (`HarmonicCylinder`) -/

section HarmonicCylinderExample

private lemma harmonicFan_bounds (q : HarmonicFan) :
    0 ≤ q.1.1 ∧ q.1.1 ≤ 1 ∧ 0 ≤ q.1.2 ∧ q.1.2 ≤ q.1.1 := by
  rcases mem_harmonicFanSet_iff.mp q.2 with ⟨hx, hy⟩ | ⟨n, hn1, hx, hny⟩
  · exact ⟨hx.1, hx.2, hy ▸ le_rfl, hy ▸ hx.1⟩
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact ⟨hx.1, hx.2, by nlinarith [hx.1], by nlinarith [hx.1]⟩

private lemma harmonicFan_fst_eq_zero_iff {q : HarmonicFan} :
    q.1.1 = 0 ↔ q = harmonicFanVertex := by
  refine ⟨fun h0 ↦ Subtype.ext (Prod.ext ?_ ?_), fun h ↦ by simp [h]⟩
  · simpa using h0
  · have hb := harmonicFan_bounds q
    simp only [harmonicFanVertex_coe]; linarith [hb.2.2.1, hb.2.2.2]

/-- Continuous map `((x, y), t) ↦ ((x, y), x * t)` realizing
`(HarmonicFan × [0, 1]) / ({v} × [0, 1])` inside `(ℝ × ℝ) × ℝ`. -/
def harmonicCylinderMap (p : HarmonicFan × unitInterval) : (ℝ × ℝ) × ℝ :=
  (p.1.1, p.1.1.1 * (p.2 : ℝ))

lemma harmonicCylinderMap_def : harmonicCylinderMap =
    fun p : HarmonicFan × unitInterval ↦ (p.1.1, p.1.1.1 * (p.2 : ℝ)) := by rfl

@[simp, grind =] lemma harmonicCylinderMap_apply (p : HarmonicFan × unitInterval) :
    harmonicCylinderMap p = (p.1.1, p.1.1.1 * (p.2 : ℝ)) := by rfl

theorem continuous_harmonicCylinderMap : Continuous harmonicCylinderMap :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))

/-- The embedded harmonic cylinder subset of `(ℝ × ℝ) × ℝ`. -/
def harmonicCylinderSet : Set ((ℝ × ℝ) × ℝ) := range harmonicCylinderMap

lemma harmonicCylinderSet_def : harmonicCylinderSet = range harmonicCylinderMap := by rfl

@[simp, grind =] lemma mem_harmonicCylinderSet_iff {z : (ℝ × ℝ) × ℝ} :
    z ∈ harmonicCylinderSet ↔ ∃ p : HarmonicFan × unitInterval, harmonicCylinderMap p = z := by
  rw [harmonicCylinderSet_def, mem_range]

/-- The harmonic cylinder continuum `(HarmonicFan × [0, 1]) / ({v} × [0, 1])` as a metric
subspace of `(ℝ × ℝ) × ℝ`. -/
abbrev HarmonicCylinder : Type := ↥harmonicCylinderSet

/-- Canonical quotient map `HarmonicFan × unitInterval → HarmonicCylinder`. -/
def harmonicCylinderMk (p : HarmonicFan × unitInterval) : HarmonicCylinder :=
  ⟨harmonicCylinderMap p, mem_range_self p⟩

lemma harmonicCylinderMk_def : harmonicCylinderMk =
    fun p : HarmonicFan × unitInterval ↦
      ⟨harmonicCylinderMap p, mem_harmonicCylinderSet_iff.mpr ⟨p, rfl⟩⟩ := by rfl

@[simp, grind =] lemma harmonicCylinderMk_coe (p : HarmonicFan × unitInterval) :
    (harmonicCylinderMk p : (ℝ × ℝ) × ℝ) = (p.1.1, p.1.1.1 * (p.2 : ℝ)) := by rfl

theorem continuous_harmonicCylinderMk : Continuous harmonicCylinderMk :=
  continuous_harmonicCylinderMap.subtype_mk _

theorem surjective_harmonicCylinderMk : Function.Surjective harmonicCylinderMk :=
  fun z ↦ let ⟨p, hp⟩ := mem_harmonicCylinderSet_iff.mp z.2; ⟨p, Subtype.ext hp⟩

/-- Distinguished collapsed basepoint `((0, 0), 0)` of `HarmonicCylinder`. -/
def harmonicCylinderBase : HarmonicCylinder := harmonicCylinderMk (harmonicFanVertex, 0)

@[simp, grind =] lemma harmonicCylinderBase_coe :
    (harmonicCylinderBase : (ℝ × ℝ) × ℝ) = ((0, 0), 0) := by simp [harmonicCylinderBase]

@[simp] lemma harmonicCylinderMk_vertex (t : unitInterval) :
    harmonicCylinderMk (harmonicFanVertex, t) = harmonicCylinderBase := Subtype.ext (by simp)

@[simp] lemma harmonicCylinderMk_eq_base_iff {p : HarmonicFan × unitInterval} :
    harmonicCylinderMk p = harmonicCylinderBase ↔ p.1 = harmonicFanVertex :=
  ⟨fun h ↦ harmonicFan_fst_eq_zero_iff.mp
      (by simpa using congrArg (fun z : HarmonicCylinder ↦ z.1.1.1) h),
    fun h ↦ Subtype.ext (by simp [h])⟩

private lemma harmonicCylinder_bounds (z : HarmonicCylinder) :
    z.1.1 ∈ harmonicFanSet ∧ 0 ≤ z.1.1.1 ∧ z.1.1.1 ≤ 1 ∧ 0 ≤ z.1.1.2 ∧ z.1.1.2 ≤ z.1.1.1 ∧
      0 ≤ z.1.2 ∧ z.1.2 ≤ z.1.1.1 := by
  obtain ⟨⟨q, t⟩, rfl⟩ := surjective_harmonicCylinderMk z
  have hb := harmonicFan_bounds q
  exact ⟨q.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, mul_nonneg hb.1 t.2.1,
    mul_le_of_le_one_right hb.1 t.2.2⟩

private lemma harmonicCylinder_fst_eq_zero_iff {z : HarmonicCylinder} :
    z.1.1.1 = 0 ↔ z = harmonicCylinderBase := by
  obtain ⟨p, rfl⟩ := surjective_harmonicCylinderMk z
  rw [harmonicCylinderMk_coe, harmonicCylinderMk_eq_base_iff, harmonicFan_fst_eq_zero_iff]

theorem isCompact_harmonicCylinderSet : IsCompact harmonicCylinderSet :=
  isCompact_range continuous_harmonicCylinderMap
theorem isClosed_harmonicCylinderSet : IsClosed harmonicCylinderSet :=
  isCompact_harmonicCylinderSet.isClosed
theorem isConnected_harmonicCylinderSet : IsConnected harmonicCylinderSet :=
  isConnected_range continuous_harmonicCylinderMap

instance instCompactSpaceHarmonicCylinder : CompactSpace HarmonicCylinder :=
  isCompact_iff_compactSpace.mp isCompact_harmonicCylinderSet
instance instConnectedSpaceHarmonicCylinder : ConnectedSpace HarmonicCylinder :=
  isConnected_iff_connectedSpace.mp isConnected_harmonicCylinderSet
instance instNontrivialHarmonicCylinder : Nontrivial HarmonicCylinder :=
  ⟨⟨harmonicCylinderBase, harmonicCylinderMk (harmonicFanEndLimit, 0), fun h ↦ by
    have := congrArg (fun z : HarmonicCylinder ↦ z.1.1.1) h; norm_num at this⟩⟩

private def bladeOpen (n : ℕ) : Set HarmonicCylinder :=
  {z | 0 < z.1.1.2 ∧ |(n : ℝ) * z.1.1.2 - z.1.1.1| < z.1.1.2}

private lemma isOpen_bladeOpen (n : ℕ) : IsOpen (bladeOpen n) := by
  have hc : Continuous fun z : HarmonicCylinder ↦ z.1.1.2 := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt (by fun_prop) hc)

private lemma mem_bladeOpen_iff {n : ℕ} (hn : 1 ≤ n) {z : HarmonicCylinder} :
    z ∈ bladeOpen n ↔ 0 < z.1.1.2 ∧ (n : ℝ) * z.1.1.2 = z.1.1.1 := by
  refine ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hEq⟩ ↦ ⟨hy, by simp [hEq, hy]⟩⟩
  rcases mem_harmonicFanSet_iff.mp (harmonicCylinder_bounds z).1 with ⟨-, hy0⟩ | ⟨r, -, -, hry⟩
  · linarith
  · rw [← hry] at hlt; obtain ⟨h1, h2⟩ := abs_lt.mp hlt
    have hr1 : r < n + 1 := Nat.cast_lt (α := ℝ).mp (lt_of_mul_lt_mul_right
      (show (r : ℝ) * z.1.1.2 < ((n + 1 : ℕ) : ℝ) * z.1.1.2 by push_cast; linarith) hy.le)
    have hr2 : n < r + 1 := Nat.cast_lt (α := ℝ).mp (lt_of_mul_lt_mul_right
      (show (n : ℝ) * z.1.1.2 < ((r + 1 : ℕ) : ℝ) * z.1.1.2 by push_cast; linarith) hy.le)
    obtain rfl : r = n := by omega
    exact hry

private lemma union_bladeOpen_compl (n : ℕ) (hn : 1 ≤ n) :
    bladeOpen n ∪ {z : HarmonicCylinder | z ≠ harmonicCylinderBase ∧
      (n : ℝ) * z.1.1.2 ≠ z.1.1.1} = ({harmonicCylinderBase}ᶜ : Set HarmonicCylinder) := by
  ext z; refine ⟨fun h hz ↦ ?_, fun hz ↦ ?_⟩
  · subst hz; rcases h with h1 | h2
    · exact lt_irrefl (0 : ℝ) (by simpa using h1.1)
    · exact h2.1 rfl
  · by_cases hEq : (n : ℝ) * z.1.1.2 = z.1.1.1
    · refine Or.inl ((mem_bladeOpen_iff hn).mpr ⟨?_, hEq⟩)
      have hx_pos : 0 < z.1.1.1 := lt_of_le_of_ne (harmonicCylinder_bounds z).2.1
        (Ne.symm (harmonicCylinder_fst_eq_zero_iff.not.mpr hz))
      have : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    · exact Or.inr ⟨hz, hEq⟩

private lemma harmonicCylinder_blade_pt_mem (n : ℕ) (hn : 1 ≤ n) (x t : unitInterval) :
    (((x : ℝ), (x : ℝ) / (n : ℝ)), (x : ℝ) * (t : ℝ)) ∈ harmonicCylinderSet :=
  mem_harmonicCylinderSet_iff.mpr ⟨(⟨((x : ℝ), (x : ℝ) / (n : ℝ)),
    mem_harmonicFanSet_iff.mpr (Or.inr ⟨n, hn, x.2, mul_div_cancel₀ _ (by positivity)⟩)⟩, t), rfl⟩

private lemma not_isAposyndeticAtWith_midLimit_harmonicCylinderBase :
    ¬ IsAposyndeticAtWith HarmonicCylinder
      (harmonicCylinderMk (harmonicFanMidLimit, 0)) {harmonicCylinderBase} := by
  rw [isAposyndeticAtWith_iff]; rintro ⟨B, hB, hB_sub, hp_int⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hp_int
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * ε)); let m : ℕ := n + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 n; have hm_pos : (0 : ℝ) < m := by positivity
  let q : HarmonicCylinder := ⟨((1 / 2, 1 / (2 * (m : ℝ))), 0),
    mem_harmonicCylinderSet_iff.mpr ⟨(⟨(1 / 2, 1 / (2 * (m : ℝ))),
      mem_harmonicFanSet_iff.mpr (Or.inr ⟨m, hm1, ⟨by norm_num, by norm_num⟩,
        by field_simp⟩)⟩, 0), by simp⟩⟩
  have hqp : dist q (harmonicCylinderMk (harmonicFanMidLimit, 0)) < ε := by
    rw [Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      harmonicCylinderMk_coe, harmonicFanMidLimit_coe]
    change max (max |(1 / 2 : ℝ) - 1 / 2| |1 / (2 * (m : ℝ)) - 0|) |0 - 1 / 2 * (0 : ℝ)| < ε
    rw [sub_self, abs_zero, sub_zero, mul_zero, sub_zero, abs_zero,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * m))]
    have hm_gt : 1 / (2 * ε) < m := hn.trans (by dsimp [m]; push_cast; linarith)
    refine max_lt (max_lt hε ?_) hε
    exact (div_lt_iff₀ (by positivity)).mpr
      (by have := (div_lt_iff₀ (by positivity)).mp hm_gt; linarith)
  have hB_left := hB.isPreconnected.subset_left_of_subset_union (isOpen_bladeOpen m)
    (isClosed_singleton.isOpen_compl.inter (isClosed_eq (by fun_prop) (by fun_prop)).isOpen_compl)
    (disjoint_left.mpr fun z hz1 hz2 ↦ hz2.2 ((mem_bladeOpen_iff hm1).mp hz1).2)
    (fun z hz ↦ (union_bladeOpen_compl m hm1) ▸ hB_sub hz)
    ⟨q, interior_subset (hball hqp), (mem_bladeOpen_iff hm1).mpr
      ⟨by dsimp [q]; positivity, by dsimp [q]; field_simp⟩⟩
  have hp_eq := ((mem_bladeOpen_iff hm1).mp (hB_left (interior_subset hp_int))).2
  simp only [harmonicCylinderMk_coe, harmonicFanMidLimit_coe] at hp_eq; norm_num at hp_eq

/-- `HarmonicCylinder` is not aposyndetic with respect to `{harmonicCylinderBase}`. -/
theorem not_isAposyndeticWith_harmonicCylinderBase :
    ¬ IsAposyndeticWith HarmonicCylinder {harmonicCylinderBase} := fun hapos ↦
  not_isAposyndeticAtWith_midLimit_harmonicCylinderBase <|
    (isAposyndeticWith_iff.mp hapos) (harmonicCylinderMk (harmonicFanMidLimit, 0)) fun h ↦ by
      have := congrArg (fun z : HarmonicCylinder ↦ z.1.1.1) (mem_singleton_iff.mp h)
      norm_num at this

/-- `HarmonicCylinder` is not semi-locally connected at `{harmonicCylinderBase}`. -/
theorem not_isSemiLocallyConnectedAt_harmonicCylinderBase :
    ¬ IsSemiLocallyConnectedAt HarmonicCylinder {harmonicCylinderBase} := by
  intro hslc
  let p := harmonicCylinderMk (harmonicFanMidLimit, 0)
  obtain ⟨V, hVo, hbaseV, hVU, hfin⟩ := isSemiLocallyConnectedAt_iff.mp hslc
    {z : HarmonicCylinder | z.1.1.1 < 1 / 4} (isOpen_lt (by fun_prop) continuous_const)
    (singleton_subset_iff.mpr (by simp))
  have hsubVc : {z : HarmonicCylinder | 1 / 4 < z.1.1.1} ⊆ Vᶜ := fun z hz hV ↦ by
    have hlt : z.1.1.1 < 1 / 4 := hVU hV
    linarith [show (1 / 4 : ℝ) < z.1.1.1 from hz]
  have hp_int : p ∈ interior (Vᶜ : Set HarmonicCylinder) := interior_maximal hsubVc
    (isOpen_lt continuous_const (by fun_prop)) (by dsimp [p]; norm_num)
  have hVc_comp : IsCompact (Vᶜ : Set HarmonicCylinder) := hVo.isClosed_compl.isCompact
  exact not_isAposyndeticAtWith_midLimit_harmonicCylinderBase <|
    isAposyndeticAtWith_iff.mpr ⟨connectedComponentIn (Vᶜ : Set HarmonicCylinder) p,
      ⟨⟨p, mem_connectedComponentIn (interior_subset hp_int)⟩,
        hVc_comp.of_isClosed_subset (connectedComponentIn_eq_image (interior_subset hp_int) ▸
          hVo.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _
            isClosed_connectedComponent)
          (connectedComponentIn_subset _ _),
        isConnected_connectedComponentIn_iff.mpr (interior_subset hp_int)⟩,
      fun z hz hzb ↦ (connectedComponentIn_subset _ p hz)
        (mem_singleton_iff.mp hzb ▸ hbaseV rfl),
      mem_interior_connectedComponentIn_of_mem_interior_of_finite hp_int⟩

/-- `HarmonicCylinder` is not aposyndetic. -/
theorem not_isAposyndetic_harmonicCylinder : ¬ IsAposyndetic HarmonicCylinder := fun hapos ↦
  not_isAposyndeticWith_harmonicCylinderBase <| isAposyndeticWith_iff.mpr fun p hp ↦
    isAposyndeticAt_iff.mp (isAposyndetic_iff.mp hapos p) harmonicCylinderBase (Ne.symm hp)

/-- Closed zero-dimensional subsets do not separate the compact rectangle `[a₀, 1] × [0, 1]`:
every `w₁ ∉ Z` has a subcontinuum `K ⊆ Zᶜ` containing `w₁` in its interior and reaching a given
interior anchor `w₀ ∈ (a₀, 1) × (0, 1) \ Z`. -/
theorem isContinuum_compl_of_isClosed_zeroDimensionalSpace_Icc {a₀ : ℝ} (ha₁ : a₀ < 1)
    {Z : Set (Icc a₀ 1 × unitInterval)} (hZ_cl : IsClosed Z) (hZ_dim : ZeroDimensionalSpace Z)
    {w₀ w₁ : Icc a₀ 1 × unitInterval} (hw₀ : w₀ ∈ Zᶜ) (hw₁ : w₁ ∈ Zᶜ)
    (hw₀_1 : w₀.1.1 ∈ Ioo a₀ 1) (hw₀_2 : w₀.2.1 ∈ Ioo 0 1) :
    ∃ K : Set (Icc a₀ 1 × unitInterval), IsContinuum K ∧ K ⊆ Zᶜ ∧ w₀ ∈ K ∧ w₁ ∈ interior K := by
  let e : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).trans Homeomorph.finTwoArrow).symm
  let ι : Icc a₀ 1 × unitInterval → ℝ × ℝ := fun p ↦ (p.1.1, p.2.1)
  have hι_emb : IsClosedEmbedding ι := (by fun_prop : Continuous ι).isClosedEmbedding
    fun p₁ p₂ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  let f : Icc a₀ 1 × unitInterval → EuclideanSpace ℝ (Fin 2) := e ∘ ι
  have hf_emb : IsClosedEmbedding f := e.isClosedEmbedding.comp hι_emb
  let C : Set (EuclideanSpace ℝ (Fin 2)) := f '' Z
  have hC_cl : IsClosed C := hf_emb.isClosedMap _ hZ_cl
  let eZ : Z ≃ₜ C := (hf_emb.isEmbedding.comp .subtypeVal).toHomeomorph.trans
    (.setCongr (by dsimp [C]; simp [Set.range_comp]))
  have hC_dim : HasCoveringDimLT C (2 - 1) :=
    (eZ.hasCoveringDimLE 0).mp (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace Z)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := e '' (Ioo a₀ 1 ×ˢ Ioo 0 1)
  have hU_op : IsOpen U := e.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  have hU_conn : IsConnected U :=
    ((isConnected_Ioo ha₁).prod (isConnected_Ioo zero_lt_one)).image e e.continuous.continuousOn
  have hpc : IsPathConnected (U \ C) :=
    ChartedSpace.isPathConnected_open_diff_of_isClosed_hasCoveringDimLT hU_op hU_conn hC_cl hC_dim
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hZ_cl.isOpen_compl w₁ hw₁
  let δ' : ℝ := min (δ / 2) (min (1 - a₀) 1 / 4)
  have hδ'_pos : 0 < δ' :=
    lt_min (by positivity) (div_pos (lt_min (by linarith) zero_lt_one) (by norm_num))
  let a₁ := max a₀ (w₁.1.1 - δ'); let b₁ := min 1 (w₁.1.1 + δ')
  let c₁ := max 0 (w₁.2.1 - δ'); let d₁ := min 1 (w₁.2.1 + δ')
  have hab₁ : a₁ < b₁ := by
    have hw := w₁.1.2; dsimp [a₁, b₁]
    exact lt_min (max_lt ha₁ (by linarith [hw.2])) (max_lt (by linarith [hw.1]) (by linarith))
  have hcd₁ : c₁ < d₁ := by
    have hw := w₁.2.2; dsimp [c₁, d₁]
    exact lt_min (max_lt zero_lt_one (by linarith [hw.2]))
      (max_lt (by linarith [hw.1]) (by linarith))
  let R : Set (Icc a₀ 1 × unitInterval) := {w | w.1.1 ∈ Icc a₁ b₁ ∧ w.2.1 ∈ Icc c₁ d₁}
  have hR_sub : R ⊆ Zᶜ := fun w hw ↦ hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
      Real.dist_eq, Real.dist_eq]
    have h1 : |w.1.1 - w₁.1.1| ≤ δ' := abs_le.mpr
      ⟨by linarith [hw.1.1, le_max_right a₀ (w₁.1.1 - δ')],
        by linarith [hw.1.2, min_le_right 1 (w₁.1.1 + δ')]⟩
    have h2 : |w.2.1 - w₁.2.1| ≤ δ' := abs_le.mpr
      ⟨by linarith [hw.2.1, le_max_right 0 (w₁.2.1 - δ')],
        by linarith [hw.2.2, min_le_right 1 (w₁.2.1 + δ')]⟩
    exact (max_le h1 h2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  let R₀ : Set (Icc a₀ 1 × unitInterval) :=
    ((fun w : Icc a₀ 1 × unitInterval ↦ w.1.1) ⁻¹' Ioo (w₁.1.1 - δ') (w₁.1.1 + δ')) ∩
      ((fun w : Icc a₀ 1 × unitInterval ↦ w.2.1) ⁻¹' Ioo (w₁.2.1 - δ') (w₁.2.1 + δ'))
  have hR_int : w₁ ∈ interior R := mem_interior.mpr ⟨R₀,
    fun w hw ↦ ⟨⟨max_le w.1.2.1 hw.1.1.le, le_min w.1.2.2 hw.1.2.le⟩,
      ⟨max_le w.2.2.1 hw.2.1.le, le_min w.2.2.2 hw.2.2.le⟩⟩,
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)),
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hR_cont : IsContinuum R := by
    let g : ℝ × ℝ → Icc a₀ 1 × unitInterval :=
      fun p ↦ (projIcc a₀ 1 ha₁.le p.1, projIcc 0 1 zero_le_one p.2)
    have himg : R = g '' (Icc a₁ b₁ ×ˢ Icc c₁ d₁) := Set.ext fun w ↦
      ⟨fun hw ↦ ⟨(w.1.1, w.2.1), ⟨hw.1, hw.2⟩,
        Prod.ext (projIcc_of_mem ha₁.le w.1.2) (projIcc_of_mem zero_le_one w.2.2)⟩,
      fun ⟨p, ⟨hp1, hp2⟩, hp⟩ ↦ by
        subst hp
        exact ⟨(congrArg Subtype.val (projIcc_of_mem ha₁.le
            ⟨(le_max_left a₀ _).trans hp1.1, hp1.2.trans (min_le_left 1 _)⟩)).symm ▸ hp1,
          (congrArg Subtype.val (projIcc_of_mem zero_le_one
            ⟨(le_max_left 0 _).trans hp2.1, hp2.2.trans (min_le_left 1 _)⟩)).symm ▸ hp2⟩⟩
    have hbox : IsContinuum (Icc a₁ b₁ ×ˢ Icc c₁ d₁) :=
      ⟨⟨(a₁, c₁), left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hcd₁.le⟩,
        isCompact_Icc.prod isCompact_Icc,
        ⟨(a₁, c₁), left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hcd₁.le⟩,
        (isConnected_Icc hab₁.le).isPreconnected.prod (isConnected_Icc hcd₁.le).isPreconnected⟩
    rw [himg]; exact hbox.image (continuous_projIcc.prodMap continuous_projIcc).continuousOn
  have hm_a : a₁ < (a₁ + b₁) / 2 := by linarith [hab₁]
  have hm_b : (a₁ + b₁) / 2 < b₁ := by linarith [hab₁]
  have hm_c : c₁ < (c₁ + d₁) / 2 := by linarith [hcd₁]
  have hm_d : (c₁ + d₁) / 2 < d₁ := by linarith [hcd₁]
  let w₂ : Icc a₀ 1 × unitInterval :=
    (⟨(a₁ + b₁) / 2, (le_max_left a₀ (w₁.1.1 - δ')).trans hm_a.le,
        hm_b.le.trans (min_le_left 1 (w₁.1.1 + δ'))⟩,
      ⟨(c₁ + d₁) / 2, (le_max_left 0 (w₁.2.1 - δ')).trans hm_c.le,
        hm_d.le.trans (min_le_left 1 (w₁.2.1 + δ'))⟩)
  have hw₂_R : w₂ ∈ R := ⟨⟨hm_a.le, hm_b.le⟩, ⟨hm_c.le, hm_d.le⟩⟩
  have hw₂_oo1 : w₂.1.1 ∈ Ioo a₀ 1 :=
    ⟨(le_max_left a₀ (w₁.1.1 - δ')).trans_lt hm_a, hm_b.trans_le (min_le_left 1 (w₁.1.1 + δ'))⟩
  have hw₂_oo2 : w₂.2.1 ∈ Ioo 0 1 :=
    ⟨(le_max_left 0 (w₁.2.1 - δ')).trans_lt hm_c, hm_d.trans_le (min_le_left 1 (w₁.2.1 + δ'))⟩
  have hUC_mem : ∀ {w : Icc a₀ 1 × unitInterval}, w ∈ Zᶜ → w.1.1 ∈ Ioo a₀ 1 → w.2.1 ∈ Ioo 0 1 →
      f w ∈ U \ C := fun {w} hw hw1 hw2 ↦ ⟨⟨ι w, ⟨hw1, hw2⟩, rfl⟩, fun ⟨z, hzZ, hzEq⟩ ↦
    hw (hf_emb.injective hzEq.symm ▸ hzZ)⟩
  let hJ := hpc.joinedIn (f w₀) (hUC_mem hw₀ hw₀_1 hw₀_2)
    (f w₂) (hUC_mem (hR_sub hw₂_R) hw₂_oo1 hw₂_oo2)
  let γ := hJ.somePath
  have hγ_oo : ∀ t : unitInterval, (e.symm (γ t)).1 ∈ Ioo a₀ 1 ∧ (e.symm (γ t)).2 ∈ Ioo 0 1 :=
    fun t ↦ by
      obtain ⟨p, hp, hpEq⟩ := (hJ.somePath_mem t).1; rw [← hpEq, e.symm_apply_apply]; exact hp
  let γ' : unitInterval → Icc a₀ 1 × unitInterval := fun t ↦
    (⟨(e.symm (γ t)).1, Ioo_subset_Icc_self (hγ_oo t).1⟩,
      ⟨(e.symm (γ t)).2, Ioo_subset_Icc_self (hγ_oo t).2⟩)
  have hγ'_cont : Continuous γ' := Continuous.prodMk
    (Continuous.subtype_mk (continuous_fst.comp (e.symm.continuous.comp γ.continuous)) _)
    (Continuous.subtype_mk (continuous_snd.comp (e.symm.continuous.comp γ.continuous)) _)
  have hγ'_0 : γ' 0 = w₀ := hf_emb.injective <| by
    change e (ι (γ' 0)) = f w₀
    rw [show ι (γ' 0) = e.symm (γ 0) from rfl, e.apply_symm_apply, γ.source]
  have hγ'_1 : γ' 1 = w₂ := hf_emb.injective <| by
    change e (ι (γ' 1)) = f w₂
    rw [show ι (γ' 1) = e.symm (γ 1) from rfl, e.apply_symm_apply, γ.target]
  have hγ'_sub : range γ' ⊆ Zᶜ := by
    rintro _ ⟨t, rfl⟩ hzZ
    exact (hJ.somePath_mem t).2 ⟨γ' t, hzZ, by
      change e (ι (γ' t)) = γ t; rw [show ι (γ' t) = e.symm (γ t) from rfl, e.apply_symm_apply]⟩
  have hγ'_contm : IsContinuum (range γ') :=
    ⟨⟨w₀, 0, hγ'_0⟩, isCompact_range hγ'_cont, isConnected_range hγ'_cont⟩
  exact ⟨R ∪ range γ', ⟨⟨w₀, Or.inr ⟨0, hγ'_0⟩⟩, hR_cont.isCompact.union hγ'_contm.isCompact,
      ⟨w₀, Or.inr ⟨0, hγ'_0⟩⟩, hR_cont.isPreconnected.union' ⟨w₂, hw₂_R, 1, hγ'_1⟩
        hγ'_contm.isPreconnected⟩,
    union_subset hR_sub hγ'_sub, Or.inr ⟨0, hγ'_0⟩, interior_mono subset_union_left hR_int⟩

private lemma mem_ccHyperspace_one_of_mem_zeroDimCompacts_notMem_base
    {A : NonemptyCompacts HarmonicCylinder} (hA_zdim : A ∈ zeroDimCompacts HarmonicCylinder)
    (hbase : harmonicCylinderBase ∉ (A : Set HarmonicCylinder)) :
    A ∈ ccHyperspace HarmonicCylinder 1 := by
  obtain ⟨a_min, ha_minA, ha_min⟩ := A.isCompact.exists_isMinOn A.nonempty
    (by fun_prop : Continuous fun z : HarmonicCylinder ↦ z.1.1.1).continuousOn
  have ha_pos : 0 < a_min.1.1.1 := lt_of_le_of_ne (harmonicCylinder_bounds a_min).2.1
    (Ne.symm (harmonicCylinder_fst_eq_zero_iff.not.mpr fun h ↦ hbase (h ▸ ha_minA)))
  let x₀ : ℝ := min a_min.1.1.1 (1 / 2)
  have hx₀_pos : 0 < x₀ := lt_min ha_pos (by norm_num)
  have hx₀_le : x₀ ≤ 1 / 2 := min_le_right _ _
  have hx₀_A : ∀ z ∈ (A : Set HarmonicCylinder), x₀ ≤ z.1.1.1 :=
    fun z hz ↦ (min_le_left _ _).trans (ha_min hz)
  let a₀ : ℝ := x₀ / 4
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
  have ha₀_lt : a₀ < 1 := by dsimp [a₀]; linarith
  let N₀ : Set HarmonicCylinder := {z | z.1.1.1 ≤ x₀ / 2}
  have hN₀_base : harmonicCylinderBase ∈ N₀ := by
    simp only [mem_ofPred_eq, N₀, harmonicCylinderBase_coe]; linarith
  have hN₀_sub : N₀ ⊆ (A : Set HarmonicCylinder)ᶜ := fun z hz hzA ↦
    by linarith [hx₀_A z hzA, show z.1.1.1 ≤ x₀ / 2 from hz]
  have hN₀_cont : IsContinuum N₀ := by
    have hcl : IsClosed N₀ := isClosed_le (by fun_prop) continuous_const
    let seg : N₀ → unitInterval → HarmonicCylinder := fun z s ↦
      ⟨((s.1 * z.1.1.1.1, s.1 * z.1.1.1.2), s.1 * z.1.1.2), by
        obtain ⟨⟨q, t⟩, hEq⟩ := surjective_harmonicCylinderMk z.1
        refine mem_harmonicCylinderSet_iff.mpr ⟨(⟨(s.1 * z.1.1.1.1, s.1 * z.1.1.1.2), ?_⟩, t), ?_⟩
        · rcases mem_harmonicFanSet_iff.mp (harmonicCylinder_bounds z.1).1 with
              ⟨hx, hy⟩ | ⟨n, hn1, hx, hny⟩
          · exact mem_harmonicFanSet_iff.mpr (Or.inl ⟨⟨mul_nonneg s.2.1 hx.1,
              by nlinarith [s.2.1, s.2.2, hx.1, hx.2]⟩, by simp [hy]⟩)
          · exact mem_harmonicFanSet_iff.mpr (Or.inr ⟨n, hn1, ⟨mul_nonneg s.2.1 hx.1,
              by nlinarith [s.2.1, s.2.2, hx.1, hx.2]⟩,
              by dsimp at hny ⊢; linear_combination s.1 * hny⟩)
        · have hzt : z.1.1.2 = z.1.1.1.1 * (t : ℝ) := by rw [← hEq, harmonicCylinderMk_coe]
          exact Prod.ext rfl (by simp only [harmonicCylinderMap_apply, hzt]; ring)⟩
    have heq : N₀ = ⋃ z : N₀, range (seg z) := Subset.antisymm
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, 1, Subtype.ext (by simp [seg])⟩)
      (iUnion_subset fun z _ ⟨s, hs⟩ ↦ hs ▸
        (mul_le_of_le_one_left (harmonicCylinder_bounds z.1).2.1 s.2.2).trans z.2)
    have hpre : IsPreconnected N₀ := heq ▸ isPreconnected_iUnion ⟨harmonicCylinderBase,
        mem_iInter.mpr fun z ↦ ⟨0, Subtype.ext (by simp [seg])⟩⟩ fun z ↦
      (isConnected_range
        (Continuous.subtype_mk (by fun_prop) _ : Continuous (seg z))).isPreconnected
    exact ⟨⟨harmonicCylinderBase, hN₀_base⟩, hcl.isCompact,
      ⟨harmonicCylinderBase, hN₀_base⟩, hpre⟩
  refine mem_ccHyperspace_iff.mpr (Or.inr ((isDegQ1_subtype_iff_of_isOpen
    A.isCompact.isClosed.isOpen_compl).mpr ⟨{harmonicCylinderBase}, singleton_nonempty _,
      finite_singleton _, singleton_subset_iff.mpr hbase, (ncard_singleton _).le, fun p hp ↦ ?_⟩))
  by_cases hplow : p.1.1.1 < x₀ / 2
  · exact ⟨N₀, hN₀_cont, hN₀_sub, mem_interior.mpr ⟨{z | z.1.1.1 < x₀ / 2},
      fun z hz ↦ le_of_lt (show z.1.1.1 < x₀ / 2 from hz),
      isOpen_lt (by fun_prop) continuous_const, hplow⟩, ⟨harmonicCylinderBase, rfl, hN₀_base⟩⟩
  · push Not at hplow
    have hp_a₀ : a₀ < p.1.1.1 := by dsimp [a₀]; linarith
    let psi : HarmonicCylinder → Icc a₀ 1 × unitInterval := fun z ↦
      (projIcc a₀ 1 ha₀_lt.le z.1.1.1,
        projIcc 0 1 zero_le_one (z.1.2 / max a₀ z.1.1.1))
    have hpsi_c : Continuous psi :=
      (continuous_projIcc.comp
          (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_projIcc.comp (Continuous.div (continuous_snd.comp continuous_subtype_val)
          (continuous_const.max
            (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
          fun z ↦ ne_of_gt (lt_of_lt_of_le ha₀_pos (le_max_left _ _))))
    let w₀ : Icc a₀ 1 × unitInterval := (⟨x₀ / 3, by dsimp [a₀]; linarith,
      by linarith⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
    have hw₀_1 : w₀.1.1 ∈ Ioo a₀ 1 := ⟨by dsimp [w₀, a₀]; linarith, by dsimp [w₀]; linarith⟩
    have hw₀_2 : w₀.2.1 ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hpsi_eq : ∀ {z : HarmonicCylinder}, a₀ ≤ z.1.1.1 →
        (psi z).1.1 = z.1.1.1 ∧ (psi z).2.1 = z.1.2 / z.1.1.1 := fun {z} hz ↦ by
      have hz_le : z.1.1.1 ≤ 1 := (harmonicCylinder_bounds z).2.2.1
      have hz_pos : 0 < z.1.1.1 := lt_of_lt_of_le ha₀_pos hz
      have hdiv : z.1.2 / z.1.1.1 ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (harmonicCylinder_bounds z).2.2.2.2.2.1 hz_pos.le,
          div_le_one_of_le₀ (harmonicCylinder_bounds z).2.2.2.2.2.2 hz_pos.le⟩
      exact ⟨congrArg Subtype.val (projIcc_of_mem ha₀_lt.le ⟨hz, hz_le⟩),
        by simp [psi, max_eq_right hz, projIcc_of_mem zero_le_one hdiv]⟩
    have hφ_emb_gen : ∀ {φ : Icc a₀ 1 × unitInterval → HarmonicCylinder}, Continuous φ →
        (∀ w : Icc a₀ 1 × unitInterval,
          (φ w).1.1.1 = w.1.1 ∧ (φ w).1.2 = w.1.1 * w.2.1) →
        IsClosedEmbedding φ := fun hφc hφeq ↦
      hφc.isClosedEmbedding fun w₁ w₂ hEq ↦ by
        have h1 : w₁.1.1 = w₂.1.1 := by
          simpa [(hφeq w₁).1, (hφeq w₂).1] using
            congrArg (fun z : HarmonicCylinder ↦ z.1.1.1) hEq
        have h2 : w₁.1.1 * w₁.2.1 = w₂.1.1 * w₂.2.1 := by
          simpa [(hφeq w₁).2, (hφeq w₂).2] using
            congrArg (fun z : HarmonicCylinder ↦ z.1.2) hEq
        exact Prod.ext (Subtype.ext h1) (Subtype.ext
          (mul_left_cancel₀ (lt_of_lt_of_le ha₀_pos w₁.1.2.1).ne' (h1 ▸ h2)))
    let φ_n (n : ℕ) (hn : 1 ≤ n) : Icc a₀ 1 × unitInterval → HarmonicCylinder := fun w ↦
      ⟨((w.1.1, w.1.1 / (n : ℝ)), w.1.1 * w.2.1),
        harmonicCylinder_blade_pt_mem n hn ⟨w.1.1, (ha₀_pos.le.trans w.1.2.1), w.1.2.2⟩ w.2⟩
    have hφ_emb : ∀ (n : ℕ) (hn : 1 ≤ n), IsClosedEmbedding (φ_n n hn) := fun n hn ↦
      hφ_emb_gen (Continuous.subtype_mk (by fun_prop) _) fun _ ↦ ⟨rfl, rfl⟩
    have hφ_psi : ∀ (n : ℕ) (hn : 1 ≤ n) {z : HarmonicCylinder}, a₀ ≤ z.1.1.1 →
        (n : ℝ) * z.1.1.2 = z.1.1.1 → φ_n n hn (psi z) = z := fun n hn {z} hz hny ↦ by
      have ⟨h1, h2⟩ := hpsi_eq hz; have hz_pos : 0 < z.1.1.1 := lt_of_lt_of_le ha₀_pos hz
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact Subtype.ext (Prod.ext (Prod.ext h1
        (by dsimp [φ_n]; rw [h1, ← hny, mul_div_cancel_left₀ _ hn_pos.ne']))
        (by dsimp [φ_n]; rw [h1, h2, mul_div_cancel₀ _ hz_pos.ne']))
    have hZ_zdim : ∀ {φ : Icc a₀ 1 × unitInterval → HarmonicCylinder}, IsClosedEmbedding φ →
        ZeroDimensionalSpace (φ ⁻¹' (A : Set HarmonicCylinder)) := fun {φ} hφ ↦ by
      have : TotallyDisconnectedSpace (A : Set HarmonicCylinder) :=
        mem_zeroDimCompacts_iff_totallyDisconnectedSpace.mp hA_zdim
      have hinj : IsEmbedding (fun w : (φ ⁻¹' (A : Set HarmonicCylinder)) ↦
          (⟨φ w.1, w.2⟩ : (A : Set HarmonicCylinder))) :=
        (hφ.isEmbedding.comp .subtypeVal).codRestrict (A : Set HarmonicCylinder) fun w ↦ w.2
      let _ : TotallyDisconnectedSpace (φ ⁻¹' (A : Set HarmonicCylinder)) :=
        ⟨fun s _ hs x hx y hy ↦ hinj.injective <|
          (TotallyDisconnectedSpace.isTotallyDisconnected_univ
            (α := (A : Set HarmonicCylinder))) _ (subset_univ _)
            (hs.image _ hinj.continuous.continuousOn) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩⟩
      let _ : CompactSpace (φ ⁻¹' (A : Set HarmonicCylinder)) :=
        isCompact_iff_compactSpace.mp (A.isCompact.isClosed.preimage hφ.continuous).isCompact
      exact inferInstance
    by_cases hp_y : 0 < p.1.1.2
    · rcases mem_harmonicFanSet_iff.mp (harmonicCylinder_bounds p).1 with ⟨-, hy0⟩ |
          ⟨n, hn1, -, hny⟩
      · linarith
      · let φ := φ_n n hn1
        have hw₀Z : w₀ ∈ (φ ⁻¹' (A : Set HarmonicCylinder))ᶜ := fun hwA ↦ by
          have := hx₀_A _ hwA; dsimp [φ, φ_n, w₀] at this; linarith
        have hw₁Z : psi p ∈ (φ ⁻¹' (A : Set HarmonicCylinder))ᶜ := fun hwA ↦
          hp ((hφ_psi n hn1 hp_a₀.le hny).symm ▸ hwA)
        obtain ⟨K, hK, hK_sub, hw₀K, hpK_int⟩ :=
          isContinuum_compl_of_isClosed_zeroDimensionalSpace_Icc ha₀_lt
            (A.isCompact.isClosed.preimage (hφ_emb n hn1).continuous)
            (hZ_zdim (hφ_emb n hn1)) hw₀Z hw₁Z hw₀_1 hw₀_2
        refine ⟨N₀ ∪ φ '' K, ⟨⟨harmonicCylinderBase, Or.inl hN₀_base⟩,
            hN₀_cont.isCompact.union (hK.isCompact.image (hφ_emb n hn1).continuous),
            ⟨harmonicCylinderBase, Or.inl hN₀_base⟩,
            hN₀_cont.isPreconnected.union' ⟨φ w₀, show (φ w₀).1.1.1 ≤ x₀ / 2 by
                dsimp [φ, φ_n, w₀]; linarith, w₀, hw₀K, rfl⟩
              (hK.isPreconnected.image φ (hφ_emb n hn1).continuous.continuousOn)⟩,
          union_subset hN₀_sub (image_subset_iff.mpr hK_sub), ?_,
          ⟨harmonicCylinderBase, rfl, Or.inl hN₀_base⟩⟩
        refine mem_interior.mpr ⟨bladeOpen n ∩ {z | a₀ < z.1.1.1} ∩ psi ⁻¹' (interior K),
          fun z ⟨⟨hzb, hza⟩, hzk⟩ ↦ Or.inr ⟨psi z, interior_subset hzk,
            hφ_psi n hn1 hza.le ((mem_bladeOpen_iff hn1).mp hzb).2⟩,
          ((isOpen_bladeOpen n).inter (isOpen_lt continuous_const (by fun_prop))).inter
            (isOpen_interior.preimage hpsi_c),
          ⟨⟨(mem_bladeOpen_iff hn1).mpr ⟨hp_y, hny⟩, hp_a₀⟩, hpK_int⟩⟩
    · have hp_y0 : p.1.1.2 = 0 := le_antisymm (not_lt.mp hp_y) (harmonicCylinder_bounds p).2.2.2.1
      let φ_inf : Icc a₀ 1 × unitInterval → HarmonicCylinder := fun w ↦
        ⟨((w.1.1, 0), w.1.1 * w.2.1), mem_harmonicCylinderSet_iff.mpr
          ⟨(⟨(w.1.1, 0), mem_harmonicFanSet_iff.mpr (Or.inl ⟨⟨ha₀_pos.le.trans w.1.2.1,
            w.1.2.2⟩, rfl⟩)⟩, w.2), rfl⟩⟩
      have hφ_inf_emb : IsClosedEmbedding φ_inf :=
        hφ_emb_gen (Continuous.subtype_mk (by fun_prop) _) fun _ ↦ ⟨rfl, rfl⟩
      have hφ_inf_psi : ∀ {z : HarmonicCylinder}, a₀ ≤ z.1.1.1 → z.1.1.2 = 0 →
          φ_inf (psi z) = z := fun {z} hz hy0 ↦ by
        have ⟨h1, h2⟩ := hpsi_eq hz; have hz_pos : 0 < z.1.1.1 := lt_of_lt_of_le ha₀_pos hz
        exact Subtype.ext (Prod.ext (Prod.ext h1 hy0.symm)
          (by dsimp [φ_inf]; rw [h1, h2, mul_div_cancel₀ _ hz_pos.ne']))
      have hw₀Z : w₀ ∈ (φ_inf ⁻¹' (A : Set HarmonicCylinder))ᶜ := fun hwA ↦ by
        have := hx₀_A _ hwA; dsimp [φ_inf, w₀] at this; linarith
      have hw₁Z : psi p ∈ (φ_inf ⁻¹' (A : Set HarmonicCylinder))ᶜ := fun hwA ↦
        hp ((hφ_inf_psi hp_a₀.le hp_y0).symm ▸ hwA)
      obtain ⟨K, hK, hK_sub, hw₀K, hpK_int⟩ :=
        isContinuum_compl_of_isClosed_zeroDimensionalSpace_Icc ha₀_lt
          (A.isCompact.isClosed.preimage hφ_inf_emb.continuous)
          (hZ_zdim hφ_inf_emb) hw₀Z hw₁Z hw₀_1 hw₀_2
      let L_inf := φ_inf '' K
      have hL_inf_comp : IsCompact L_inf := hK.isCompact.image hφ_inf_emb.continuous
      obtain ⟨⟨u₀, a₀'⟩, ⟨hu₀, ha₀'⟩, hmin⟩ :=
        (hL_inf_comp.prod A.isCompact).exists_isMinOn
          (Set.Nonempty.prod ⟨φ_inf w₀, w₀, hw₀K, rfl⟩ A.nonempty) continuous_dist.continuousOn
      have hδ_pos : 0 < dist u₀ a₀' := dist_pos.mpr fun hEq ↦ by
        obtain ⟨w, hwK, hwEq⟩ := hu₀
        dsimp only at hwEq ha₀'; rw [← hEq, ← hwEq] at ha₀'; exact hK_sub hwK ha₀'
      obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / dist u₀ a₀')
      let N : ℕ := N0 + 1; have hN1 : 1 ≤ N := Nat.le_add_left 1 N0
      have h1N_lt : 1 / (N : ℝ) < dist u₀ a₀' := (div_lt_iff₀ (by positivity)).mpr <| by
        have := (div_lt_iff₀ hδ_pos).mp hN0
        have : (N0 : ℝ) < N := by dsimp [N]; push_cast; linarith
        nlinarith
      let S : Set HarmonicCylinder := {z | a₀ ≤ z.1.1.1} ∩ psi ⁻¹' K ∩
        (⋃ m ∈ Finset.Ico 1 N, bladeOpen m)ᶜ
      have hS_cl : IsClosed S :=
        ((isClosed_le continuous_const (by fun_prop)).inter (hK.isClosed.preimage hpsi_c)).inter
          (isOpen_biUnion fun m _ ↦ isOpen_bladeOpen m).isClosed_compl
      have hS_cov : S = L_inf ∪ ⋃ (m : {m : ℕ // N ≤ m}), φ_n m.1 (hN1.trans m.2) '' K := by
        ext z; refine ⟨fun ⟨⟨hza, hzk⟩, hzb⟩ ↦ ?_, ?_⟩
        · by_cases hzy : z.1.1.2 = 0
          · exact Or.inl ⟨psi z, hzk, hφ_inf_psi hza hzy⟩
          · rcases mem_harmonicFanSet_iff.mp (harmonicCylinder_bounds z).1 with
                ⟨-, hy0⟩ | ⟨m, hm1, -, hmy⟩
            · exact (hzy hy0).elim
            · have hmN : N ≤ m := by
                by_contra hlt; push Not at hlt
                exact hzb (mem_biUnion (Finset.mem_Ico.mpr ⟨hm1, hlt⟩)
                  ((mem_bladeOpen_iff hm1).mpr ⟨lt_of_le_of_ne
                    (harmonicCylinder_bounds z).2.2.2.1 (Ne.symm hzy), hmy⟩))
              exact Or.inr (mem_iUnion.mpr ⟨⟨m, hmN⟩, psi z, hzk, hφ_psi m hm1 hza hmy⟩)
        · rintro (⟨w, hwK, rfl⟩ | hzU)
          · have hψ : psi (φ_inf w) = w := hφ_inf_emb.injective (hφ_inf_psi w.1.2.1 rfl)
            refine ⟨⟨w.1.2.1, show psi (φ_inf w) ∈ K from hψ.symm ▸ hwK⟩, ?_⟩
            rw [mem_compl_iff, mem_iUnion₂]; rintro ⟨m, -, hm⟩; exact lt_irrefl 0 hm.1
          · obtain ⟨⟨m, hmN⟩, w, hwK, rfl⟩ := mem_iUnion.mp hzU
            have hm1 : 1 ≤ m := hN1.trans hmN
            have hψ : psi (φ_n m hm1 w) = w := (hφ_emb m hm1).injective
              (hφ_psi m hm1 w.1.2.1 (by dsimp [φ_n]; exact mul_div_cancel₀ _ (by positivity)))
            refine ⟨⟨w.1.2.1, show psi (φ_n m hm1 w) ∈ K from hψ.symm ▸ hwK⟩, ?_⟩
            rw [mem_compl_iff, mem_iUnion₂]; rintro ⟨k, hk, hzk⟩
            have hk_lt : k < N := (Finset.mem_Ico.mp hk).2
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hkeq := ((mem_bladeOpen_iff hk1).mp hzk).2; dsimp [φ_n] at hkeq
            have hpos : 0 < w.1.1 := lt_of_lt_of_le ha₀_pos w.1.2.1
            have hkm : (k : ℝ) = m := mul_right_cancel₀ (div_ne_zero hpos.ne' (by positivity))
              (by have := congrArg (· / w.1.1) hkeq; field_simp [hpos.ne'] at this ⊢; linarith)
            exact absurd (Nat.cast_injective hkm) (by omega)
      have hS_sub : S ⊆ (A : Set HarmonicCylinder)ᶜ := fun z hzS hzA ↦ by
        rw [hS_cov] at hzS
        rcases hzS with ⟨w, hwK, rfl⟩ | hzU
        · exact hK_sub hwK hzA
        · obtain ⟨⟨m, hmN⟩, w, hwK, rfl⟩ := mem_iUnion.mp hzU
          have hm1 : 1 ≤ m := hN1.trans hmN
          have hdm : dist (φ_n m hm1 w) (φ_inf w) < dist u₀ a₀' := by
            rw [Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq,
              Real.dist_eq, Real.dist_eq, Real.dist_eq]
            dsimp [φ_n, φ_inf]
            simp only [sub_self, abs_zero, sub_zero,
              max_eq_right (abs_nonneg (w.1.1 / (m : ℝ))),
              max_eq_left (abs_nonneg (w.1.1 / (m : ℝ)))]
            rw [abs_of_nonneg (div_nonneg (ha₀_pos.le.trans w.1.2.1) (by positivity))]
            exact (div_le_div_of_nonneg_right w.1.2.2 (by positivity)).trans_lt
              ((one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hmN)).trans_lt h1N_lt)
          exact hdm.not_ge (dist_comm (φ_inf w) (φ_n m hm1 w) ▸
            hmin (show (φ_inf w, φ_n m hm1 w) ∈ L_inf ×ˢ (A : Set HarmonicCylinder) from
              ⟨⟨w, hwK, rfl⟩, hzA⟩))
      have hD_pre : IsPreconnected (N₀ ∪ S) := by
        rw [show N₀ ∪ S = (N₀ ∪ L_inf) ∪ ⋃ m : {m : ℕ // N ≤ m},
            (N₀ ∪ φ_n m.1 (hN1.trans m.2) '' K) from by
          rw [hS_cov]; ext z; simp only [mem_union, mem_iUnion]
          exact ⟨by rintro (hz | hz | ⟨m, hm⟩); exacts [Or.inl (Or.inl hz),
              Or.inl (Or.inr hz), Or.inr ⟨m, Or.inr hm⟩],
            by rintro ((hz | hz) | ⟨m, hz | hm⟩); exacts [Or.inl hz, Or.inr (Or.inl hz),
              Or.inl hz, Or.inr (Or.inr ⟨m, hm⟩)]⟩]
        have hN₀L : IsPreconnected (N₀ ∪ L_inf) := hN₀_cont.isPreconnected.union'
          ⟨φ_inf w₀, by dsimp [N₀, φ_inf, w₀]; linarith, w₀, hw₀K, rfl⟩
          (hK.isPreconnected.image φ_inf hφ_inf_emb.continuous.continuousOn)
        exact hN₀L.union' ⟨harmonicCylinderBase, Or.inl hN₀_base,
            mem_iUnion.mpr ⟨⟨N, le_rfl⟩, Or.inl hN₀_base⟩⟩
          (isPreconnected_iUnion ⟨harmonicCylinderBase, mem_iInter.mpr fun _ ↦ Or.inl hN₀_base⟩
            fun m ↦ hN₀_cont.isPreconnected.union' ⟨φ_n m.1 (hN1.trans m.2) w₀,
              by dsimp [N₀, φ_n, w₀]; linarith, w₀, hw₀K, rfl⟩
              (hK.isPreconnected.image _ (hφ_emb m.1 (hN1.trans m.2)).continuous.continuousOn))
      have hp_int : p ∈ interior (N₀ ∪ S) := mem_interior.mpr
        ⟨{z | a₀ < z.1.1.1} ∩ psi ⁻¹' (interior K) ∩ {z | z.1.1.2 < a₀ / (N : ℝ)},
          fun z ⟨⟨hza, hzk⟩, hzy⟩ ↦ Or.inr ⟨⟨show a₀ ≤ z.1.1.1 from le_of_lt hza,
            show psi z ∈ K from interior_subset hzk⟩, fun hzU ↦ by
            obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.mp hzU
            have ⟨hm1, hmN⟩ := Finset.mem_Ico.mp hm
            have hmy := ((mem_bladeOpen_iff hm1).mp hzm).2
            have hzy_nn : 0 ≤ z.1.1.2 := (harmonicCylinder_bounds z).2.2.2.1
            have hlt1 : (m : ℝ) * z.1.1.2 < (N : ℝ) * (a₀ / (N : ℝ)) := by
              nlinarith [show (m : ℝ) < N by exact_mod_cast hmN, show z.1.1.2 < a₀ / N from hzy]
            rw [mul_div_cancel₀ _ (by positivity)] at hlt1
            linarith [show a₀ < z.1.1.1 from hza]⟩,
          ((isOpen_lt continuous_const (by fun_prop)).inter
            (isOpen_interior.preimage hpsi_c)).inter (isOpen_lt (by fun_prop) continuous_const),
          ⟨⟨hp_a₀, hpK_int⟩, show p.1.1.2 < a₀ / (N : ℝ) from by rw [hp_y0]; positivity⟩⟩
      exact ⟨N₀ ∪ S, ⟨⟨harmonicCylinderBase, Or.inl hN₀_base⟩,
          hN₀_cont.isCompact.union hS_cl.isCompact, ⟨harmonicCylinderBase, Or.inl hN₀_base⟩,
          hD_pre⟩,
        union_subset hN₀_sub hS_sub, hp_int, ⟨harmonicCylinderBase, rfl, Or.inl hN₀_base⟩⟩

/-- In `HarmonicCylinder`, `NC₁(X) ∩ D₀(X) = {A ∈ D₀(X) | harmonicCylinderBase ∉ A}`. -/
theorem ncHyperspace_one_inter_zeroDimCompacts_harmonicCylinder :
    ncHyperspace HarmonicCylinder 1 ∩ zeroDimCompacts HarmonicCylinder =
      {A ∈ zeroDimCompacts HarmonicCylinder |
        harmonicCylinderBase ∉ (A : Set HarmonicCylinder)} := by
  refine Subset.antisymm ?_ fun A ⟨hAz, hbase⟩ ↦
    ⟨nonCutHyperspace_nc (X := HarmonicCylinder) (n := 1) ▸
      ccHyperspace_subset_nonCutHyperspace .nc 1
        (mem_ccHyperspace_one_of_mem_zeroDimCompacts_notMem_base hAz hbase), hAz⟩
  rintro A ⟨hAnc, hAz⟩; refine ⟨hAz, fun hbase ↦ ?_⟩
  rw [mem_ncHyperspace_iff, Nat.cast_one] at hAnc
  rw [enatCard_connectedComponents_le_one_iff_isPreconnected] at hAnc
  have : TotallyDisconnectedSpace (A : Set HarmonicCylinder) :=
    mem_zeroDimCompacts_iff_totallyDisconnectedSpace.mp hAz
  let γ₁ : Icc (1 / 2 : ℝ) 1 → HarmonicCylinder := fun t ↦ ⟨((t.1, t.1), 0), by
    simpa [div_one, mul_zero] using
      harmonicCylinder_blade_pt_mem 1 le_rfl ⟨t.1, by linarith [t.2.1], t.2.2⟩ 0⟩
  let γ₂ : Icc (1 / 2 : ℝ) 1 → HarmonicCylinder := fun t ↦ ⟨((t.1, t.1 / 2), 0), by
    simpa [mul_zero] using
      harmonicCylinder_blade_pt_mem 2 (by norm_num) ⟨t.1, by linarith [t.2.1], t.2.2⟩ 0⟩
  have hIcc_pre : IsPreconnected (univ : Set (Icc (1 / 2 : ℝ) 1)) :=
    (Subtype.connectedSpace (isConnected_Icc (by norm_num))).isPreconnected_univ
  have hγ_ne : ∀ (γ : Icc (1 / 2 : ℝ) 1 → HarmonicCylinder), Continuous γ →
      (γ ⟨1 / 2, le_rfl, by norm_num⟩).1.1.1 ≠ (γ ⟨1, by norm_num, le_rfl⟩).1.1.1 →
      ∃ x ∈ range γ, x ∉ (A : Set HarmonicCylinder) := fun γ hγc hne ↦ by
    by_contra! hsub
    let e : Icc (1 / 2 : ℝ) 1 → (A : Set HarmonicCylinder) := fun t ↦ ⟨γ t, hsub _ ⟨t, rfl⟩⟩
    have hsub_s := (TotallyDisconnectedSpace.isTotallyDisconnected_univ (α :=
      (A : Set HarmonicCylinder))) _ (subset_univ _)
      (image_univ ▸ hIcc_pre.image e (hγc.subtype_mk _).continuousOn)
    exact hne (congrArg (fun z : (A : Set HarmonicCylinder) ↦ z.1.1.1.1)
      (hsub_s ⟨⟨1 / 2, le_rfl, by norm_num⟩, rfl⟩ ⟨⟨1, by norm_num, le_rfl⟩, rfl⟩))
  obtain ⟨x, ⟨t₁, rfl⟩, hxA⟩ :=
    hγ_ne γ₁ (Continuous.subtype_mk (by fun_prop) _) (by norm_num [γ₁])
  obtain ⟨y, ⟨t₂, rfl⟩, hyA⟩ :=
    hγ_ne γ₂ (Continuous.subtype_mk (by fun_prop) _) (by norm_num [γ₂])
  let U₂ : Set HarmonicCylinder := {z | z ≠ harmonicCylinderBase ∧ (1 : ℝ) * z.1.1.2 ≠ z.1.1.1}
  have hcov : (A : Set HarmonicCylinder)ᶜ ⊆ bladeOpen 1 ∪ U₂ := fun z hzA ↦ by
    have hz : z ∈ ({harmonicCylinderBase}ᶜ : Set HarmonicCylinder) := fun h ↦ hzA (h ▸ hbase)
    rw [← union_bladeOpen_compl 1 le_rfl] at hz; simpa [U₂] using hz
  have hsub := hAnc (bladeOpen 1) U₂ (isOpen_bladeOpen 1)
    (isClosed_singleton.isOpen_compl.inter (isClosed_eq (by fun_prop) (by fun_prop)).isOpen_compl)
    hcov ⟨γ₁ t₁, hxA, (mem_bladeOpen_iff le_rfl).mpr ⟨by dsimp [γ₁]; linarith [t₁.2.1],
      by dsimp [γ₁]; ring⟩⟩
    ⟨γ₂ t₂, hyA, fun h ↦ by
        have := congrArg (fun z : HarmonicCylinder ↦ z.1.1.1) h
        simp only [γ₂, harmonicCylinderBase_coe] at this
        linarith [show (1 / 2 : ℝ) ≤ t₂.1 from t₂.2.1],
      by dsimp [γ₂]; linarith [t₂.2.1]⟩
  obtain ⟨z, -, hz1, hz2⟩ := hsub
  exact hz2.2 (by simpa using ((mem_bladeOpen_iff le_rfl).mp hz1).2)

/-- In `HarmonicCylinder`, `CC₁(X) ∩ D₀(X) = {A ∈ D₀(X) | harmonicCylinderBase ∉ A}`. -/
theorem ccHyperspace_one_inter_zeroDimCompacts_harmonicCylinder :
    ccHyperspace HarmonicCylinder 1 ∩ zeroDimCompacts HarmonicCylinder =
      {A ∈ zeroDimCompacts HarmonicCylinder |
        harmonicCylinderBase ∉ (A : Set HarmonicCylinder)} :=
  Subset.antisymm (fun _ ⟨hAcc, hAz⟩ ↦
      ncHyperspace_one_inter_zeroDimCompacts_harmonicCylinder ▸
        ⟨nonCutHyperspace_nc (X := HarmonicCylinder) (n := 1) ▸
          ccHyperspace_subset_nonCutHyperspace .nc 1 hAcc, hAz⟩)
    fun _ ⟨hAz, hbase⟩ ↦ ⟨mem_ccHyperspace_one_of_mem_zeroDimCompacts_notMem_base hAz hbase, hAz⟩

/-- Combined summary of the `HarmonicCylinder` example (`¬ IsAposyndeticWith`,
`¬ IsSemiLocallyConnectedAt`, `¬ IsAposyndetic`, and $D_0(X)$ coincidence). -/
theorem harmonicCylinder_zeroDimCompacts_eq :
    ¬ IsAposyndeticWith HarmonicCylinder {harmonicCylinderBase} ∧
      ¬ IsSemiLocallyConnectedAt HarmonicCylinder {harmonicCylinderBase} ∧
      ¬ IsAposyndetic HarmonicCylinder ∧
      ncHyperspace HarmonicCylinder 1 ∩ zeroDimCompacts HarmonicCylinder =
        {A ∈ zeroDimCompacts HarmonicCylinder |
          harmonicCylinderBase ∉ (A : Set HarmonicCylinder)} ∧
      ccHyperspace HarmonicCylinder 1 ∩ zeroDimCompacts HarmonicCylinder =
        {A ∈ zeroDimCompacts HarmonicCylinder |
          harmonicCylinderBase ∉ (A : Set HarmonicCylinder)} :=
  ⟨not_isAposyndeticWith_harmonicCylinderBase,
    not_isSemiLocallyConnectedAt_harmonicCylinderBase,
    not_isAposyndetic_harmonicCylinder,
    ncHyperspace_one_inter_zeroDimCompacts_harmonicCylinder,
    ccHyperspace_one_inter_zeroDimCompacts_harmonicCylinder⟩

end HarmonicCylinderExample

end Papers.arxiv_2403_15595
