module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Papers.arxiv_2410_23868.IntervalUnionBound

/-!
# Compact Configuration Space of Circle Interval Unions

Parametrizes unions of at most $n$ circle intervals on circles of perimeter $L \in [1, 12n + 1]$
by the compact polytope
$$\Delta_n = \{(a_0, \dots, a_{2n-1}, L) \in \mathbb{R}^{2n+1} :
  0 \le a_0 \le \dots \le a_{2n-1} \le L,\ 1 \le L \le 12n + 1\},$$
and proves compactness of $\Delta_n$ and continuity of the excess functional $p \mapsto \eta(A^p)$
on $\Delta_n$.

## Main declarations

* `ConfigDomain`, `configRealSet`, `configCircleSet`: configuration polytope $\Delta_n$ and the
  associated real and circular interval unions $B^p \subseteq [0, L)$ and $A^p \subseteq S$.
* `isCompact_configDomain`: compactness of `ConfigDomain n`.
* `volume_real_configCircleSet`: exact Haar measure of `configCircleSet`.
* `continuousOn_smallDiffMeasure_configCircleSet`, `continuousOn_smallDiffExcess_configCircleSet`:
  continuity of $p \mapsto \Phi(A^p)$ and $p \mapsto \eta(A^p)$ on `ConfigDomain n`.

## Source correspondence

Formalizes the configuration polytope $\Delta$, its compactness, and the continuity of
$p \mapsto \eta(A^p)$ in the proof of Proposition 3.2 (`\label{prop:32}`,
`main.tex`, lines 1021–1040).
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle Function
open scoped ENNReal NNReal Pointwise symmDiff

/-! ### Configuration polytope $\Delta_n$ and induced interval unions -/

/-- The compact configuration space $\Delta_n \subseteq \mathbb{R}^{2n} \times \mathbb{R}$ of
tuples $(a_0, \dots, a_{2n-1}, L)$ satisfying $0 \le a_0 \le \dots \le a_{2n-1} \le L$ and
$1 \le L \le 12n + 1$. -/
def ConfigDomain (n : ℕ) : Set ((Fin (2 * n) → ℝ) × ℝ) :=
  {p | Monotone p.1 ∧ (∀ j, 0 ≤ p.1 j) ∧ (∀ j, p.1 j ≤ p.2) ∧
    1 ≤ p.2 ∧ p.2 ≤ 12 * (n : ℝ) + 1}

/-- The union of half-open intervals $\bigcup_{i < n} [a_{2i}, a_{2i+1}) \subseteq \mathbb{R}$
associated with an endpoint tuple $a : \mathrm{Fin}(2n) \to \mathbb{R}$. -/
def configRealSet {n : ℕ} (a : Fin (2 * n) → ℝ) : Set ℝ :=
  ⋃ i : Fin n, Set.Ico (a ⟨2 * i.val, by omega⟩) (a ⟨2 * i.val + 1, by omega⟩)

/-- Definitional expansion of `configRealSet`. -/
theorem configRealSet_def {n : ℕ} (a : Fin (2 * n) → ℝ) :
    configRealSet a =
      ⋃ i : Fin n, Set.Ico (a ⟨2 * i.val, by omega⟩) (a ⟨2 * i.val + 1, by omega⟩) :=
  rfl

/-- The image $A^p = \pi_L(B^p) \subseteq \mathrm{AddCircle}\ L$ of `configRealSet a` under the
canonical projection $\pi_L : \mathbb{R} \to \mathrm{AddCircle}\ L$. -/
def configCircleSet {n : ℕ} (L : ℝ) (a : Fin (2 * n) → ℝ) : Set (AddCircle L) :=
  ((↑) : ℝ → AddCircle L) '' configRealSet a

/-- Definitional expansion of `configCircleSet`. -/
theorem configCircleSet_def {n : ℕ} (L : ℝ) (a : Fin (2 * n) → ℝ) :
    configCircleSet L a = ((↑) : ℝ → AddCircle L) '' configRealSet a :=
  rfl

/-- `ConfigDomain n` is closed in `(Fin (2 * n) → ℝ) × ℝ`. -/
theorem isClosed_configDomain (n : ℕ) : IsClosed (ConfigDomain n) := by
  have h1 : IsClosed {p : (Fin (2 * n) → ℝ) × ℝ | Monotone p.1} := by
    have heq : {p : (Fin (2 * n) → ℝ) × ℝ | Monotone p.1} =
        ⋂ (i : Fin (2 * n)) (j : Fin (2 * n)) (_ : i ≤ j),
          {p : (Fin (2 * n) → ℝ) × ℝ | p.1 i ≤ p.1 j} := by
      ext p; simp [Monotone]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply i).comp continuous_fst)
        ((continuous_apply j).comp continuous_fst)
  have h2 : IsClosed {p : (Fin (2 * n) → ℝ) × ℝ | ∀ j, 0 ≤ p.1 j} := by
    have heq : {p : (Fin (2 * n) → ℝ) × ℝ | ∀ j, 0 ≤ p.1 j} =
        ⋂ j : Fin (2 * n), {p : (Fin (2 * n) → ℝ) × ℝ | 0 ≤ p.1 j} := by
      ext p; simp
    rw [heq]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp continuous_fst)
  have h3 : IsClosed {p : (Fin (2 * n) → ℝ) × ℝ | ∀ j, p.1 j ≤ p.2} := by
    have heq : {p : (Fin (2 * n) → ℝ) × ℝ | ∀ j, p.1 j ≤ p.2} =
        ⋂ j : Fin (2 * n), {p : (Fin (2 * n) → ℝ) × ℝ | p.1 j ≤ p.2} := by
      ext p; simp
    rw [heq]
    exact isClosed_iInter fun j ↦
      isClosed_le ((continuous_apply j).comp continuous_fst) continuous_snd
  have h4 : IsClosed {p : (Fin (2 * n) → ℝ) × ℝ | 1 ≤ p.2} :=
    isClosed_le continuous_const continuous_snd
  have h5 : IsClosed {p : (Fin (2 * n) → ℝ) × ℝ | p.2 ≤ 12 * (n : ℝ) + 1} :=
    isClosed_le continuous_snd continuous_const
  have hcap : ConfigDomain n =
      {p | Monotone p.1} ∩ ({p | ∀ j, 0 ≤ p.1 j} ∩
        ({p | ∀ j, p.1 j ≤ p.2} ∩ ({p | 1 ≤ p.2} ∩ {p | p.2 ≤ 12 * (n : ℝ) + 1}))) := by
    ext p; simp [ConfigDomain]
  rw [hcap]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- `ConfigDomain n` is compact. -/
theorem isCompact_configDomain (n : ℕ) : IsCompact (ConfigDomain n) := by
  let M : ℝ := 12 * (n : ℝ) + 1
  let box : Set ((Fin (2 * n) → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin (2 * n) ↦ Set.Icc (0 : ℝ) M) ×ˢ Set.Icc (1 : ℝ) M
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_configDomain n) fun p hp ↦ ?_
  refine ⟨fun j _ ↦ ⟨hp.2.1 j, (hp.2.2.1 j).trans hp.2.2.2.2⟩,
    ⟨hp.2.2.2.1, hp.2.2.2.2⟩⟩

/-! ### Measure and continuity on `ConfigDomain n` -/

/-- `configRealSet a` is measurable in $\mathbb{R}$. -/
theorem measurableSet_configRealSet {n : ℕ} (a : Fin (2 * n) → ℝ) :
    MeasurableSet (configRealSet a) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

/-- When $0 \le a_j \le L$ for all $j$, `configRealSet a` is contained in $[0, L)$. -/
theorem configRealSet_subset_Ico {n : ℕ} {a : Fin (2 * n) → ℝ} {L : ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (haL : ∀ j, a j ≤ L) :
    configRealSet a ⊆ Set.Ico 0 L := by
  rintro x hx
  rcases mem_iUnion.mp hx with ⟨i, hxi⟩
  exact ⟨(ha0 _).trans hxi.1, lt_of_lt_of_le hxi.2 (haL _)⟩

/-- For a monotone tuple $a : \mathrm{Fin}(2n) \to \mathbb{R}$, the real Lebesgue measure of
`configRealSet a` equals $\sum_{i < n} (a_{2i+1} - a_{2i})$. -/
theorem volume_real_configRealSet {n : ℕ} {a : Fin (2 * n) → ℝ} (hmono : Monotone a) :
    volume.real (configRealSet a) =
      ∑ i : Fin n, (a ⟨2 * i.val + 1, by omega⟩ - a ⟨2 * i.val, by omega⟩) := by
  let J : Fin n → Set ℝ :=
    fun i ↦ Set.Ico (a ⟨2 * i.val, by omega⟩) (a ⟨2 * i.val + 1, by omega⟩)
  have hdisj : Pairwise (Disjoint on J) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hle : a ⟨2 * i.val + 1, by omega⟩ ≤ a ⟨2 * j.val, by omega⟩ :=
        hmono (Fin.mk_le_mk.mpr (by omega))
      linarith [hxi.2, hxj.1]
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hle : a ⟨2 * j.val + 1, by omega⟩ ≤ a ⟨2 * i.val, by omega⟩ :=
        hmono (Fin.mk_le_mk.mpr (by omega))
      linarith [hxj.2, hxi.1]
  have hbu : configRealSet a = ⋃ i ∈ (Finset.univ : Finset (Fin n)), J i := by
    ext x; simp [configRealSet, J]
  rw [hbu, measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
    (fun _ _ ↦ measurableSet_Ico) (fun _ _ ↦ measure_Ico_lt_top.ne)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : a ⟨2 * i.val, by omega⟩ ≤ a ⟨2 * i.val + 1, by omega⟩ :=
    hmono (Fin.mk_le_mk.mpr (by omega))
  exact Real.volume_real_Ico_of_le hle

/-- For $0 < L$ and any measurable $B \subseteq [0, L)$, the circular Haar measure of $\pi_L(B)$
equals the real Lebesgue measure of $B$. -/
theorem volume_real_coe_image_Ico {L : ℝ} [Fact (0 < L)] {B : Set ℝ}
    (hB_meas : MeasurableSet B) (hB_sub : B ⊆ Set.Ico 0 L) :
    volume.real (((↑) : ℝ → AddCircle L) '' B) = volume.real B := by
  let π : ℝ → AddCircle L := (↑)
  let e := (AddCircle.measurableEquivIco L 0).symm
  have hB_sub' : B ⊆ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hB_sub
  have hA_meas : MeasurableSet (π '' B) := by
    have hB_eq : π '' B = e '' ((Subtype.val : Set.Ico 0 (0 + L) → ℝ) ⁻¹' B) := by
      ext y
      simp only [π, e, measurableEquivIco, equivIco, QuotientAddGroup.equivIcoMod,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, mem_image,
        mem_preimage, Subtype.exists]
      exact ⟨fun ⟨x, hxB, hy⟩ ↦ ⟨x, hB_sub' hxB, hxB, hy⟩, fun ⟨x, _, hxB, hy⟩ ↦ ⟨x, hxB, hy⟩⟩
    rw [hB_eq]
    exact e.measurableEmbedding.measurableSet_image' (measurable_subtype_coe hB_meas)
  have hmp : MeasurePreserving π (volume.restrict (Set.Ico 0 L)) volume := by
    have h := AddCircle.measurePreserving_mk L 0
    rwa [zero_add, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm] at h
  have hpre : π ⁻¹' (π '' B) ∩ Set.Ico 0 L = B := by
    ext x
    simp only [π, mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, fun hxB ↦ ⟨⟨x, hxB, rfl⟩, hB_sub hxB⟩⟩
    rintro ⟨⟨y, hyB, hyx⟩, hxQ⟩
    have hy' : y ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hB_sub hyB
    have hx' : x ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using hxQ
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' hx').mp hyx ▸ hyB
  rw [measureReal_def, ← hmp.measure_preimage hA_meas.nullMeasurableSet,
    Measure.restrict_apply' measurableSet_Ico, hpre, ← measureReal_def]

/-- For $p = (a, L) \in \mathrm{ConfigDomain}\ n$, the circular Haar measure of $A^p$ equals
$\sum_{i < n} (a_{2i+1} - a_{2i})$. -/
theorem volume_real_configCircleSet {n : ℕ} {a : Fin (2 * n) → ℝ} {L : ℝ} [Fact (0 < L)]
    (hmono : Monotone a) (ha0 : ∀ j, 0 ≤ a j) (haL : ∀ j, a j ≤ L) :
    volume.real (configCircleSet L a) =
      ∑ i : Fin n, (a ⟨2 * i.val + 1, by omega⟩ - a ⟨2 * i.val, by omega⟩) := by
  rw [configCircleSet, volume_real_coe_image_Ico (measurableSet_configRealSet a)
    (configRealSet_subset_Ico ha0 haL), volume_real_configRealSet hmono]

private lemma volume_real_symmDiff_sub_of_subset_box {E₁ E₂ B : Set (ℝ × ℝ)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (h1B : E₁ ⊆ B) (h2B : E₂ ⊆ B) (hB_fin : (volume.prod volume) B ≠ ⊤) :
    |volume.real E₁ - volume.real E₂| ≤ volume.real (symmDiff E₁ E₂) := by
  have h1_fin : volume E₁ ≠ ⊤ := measure_ne_top_of_subset h1B hB_fin
  have h2_fin : volume E₂ ≠ ⊤ := measure_ne_top_of_subset h2B hB_fin
  have h1 := measureReal_inter_add_sdiff hE₂ h1_fin
  have h2 := measureReal_inter_add_sdiff hE₁ h2_fin
  rw [inter_comm E₂] at h2
  have hdiff : volume.real E₁ - volume.real E₂ =
      volume.real (E₁ \ E₂) - volume.real (E₂ \ E₁) := by linarith
  rw [hdiff, measureReal_symmDiff_eq hE₁ hE₂, abs_le]
  have hnn1 : 0 ≤ volume.real (E₁ \ E₂) := measureReal_nonneg
  have hnn2 : 0 ≤ volume.real (E₂ \ E₁) := measureReal_nonneg
  exact ⟨by linarith, by linarith⟩

private lemma volume_real_diag_band_le {M L δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    volume.real {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 M ∧ |p.2 - (p.1 + 1 - L)| ≤ δ} ≤
      M * (2 * δ) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 M ∧ |p.2 - (p.1 + 1 - L)| ≤ δ}
  have hS_meas : MeasurableSet S :=
    (measurable_fst measurableSet_Icc).inter
      (isClosed_le (continuous_abs.comp (continuous_snd.sub
        ((continuous_fst.add continuous_const).sub continuous_const)))
        continuous_const).measurableSet
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal (2 * δ) := by
    intro x
    by_cases hx : x ∈ Set.Icc 0 M
    · have hsub : Prod.mk x ⁻¹' S ⊆ Set.Icc (x + 1 - L - δ) (x + 1 - L + δ) := by
        intro y hy
        have hy2 := abs_le.mp hy.2
        exact ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
      calc
        volume (Prod.mk x ⁻¹' S) ≤ volume (Set.Icc (x + 1 - L - δ) (x + 1 - L + δ)) :=
          measure_mono hsub
        _ = ENNReal.ofReal ((x + 1 - L + δ) - (x + 1 - L - δ)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * δ) := by ring_nf
    · have hemp : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hyx
        exact (hx hyx).elim
      simp [hemp]
  have hprod : (volume.prod volume) S ≤ ENNReal.ofReal (M * (2 * δ)) := by
    rw [Measure.prod_apply hS_meas]
    have hsub_lint : (∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' S)) ≤
        ∫⁻ x in Set.Icc 0 M, ENNReal.ofReal (2 * δ) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ Set.Icc 0 M
      · rw [indicator_of_mem hx]; exact hslice x
      · rw [indicator_of_notMem hx]
        have hemp : Prod.mk x ⁻¹' S = ∅ := by
          ext y
          simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hyx
          exact (hx hyx).elim
        simp [hemp]
    calc
      (∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' S))
          ≤ ∫⁻ x in Set.Icc 0 M, ENNReal.ofReal (2 * δ) := hsub_lint
      _ = ENNReal.ofReal (2 * δ) * volume (Set.Icc (0 : ℝ) M) := setLIntegral_const _ _
      _ = ENNReal.ofReal (2 * δ) * ENNReal.ofReal (M - 0) := by rw [Real.volume_Icc]
      _ = ENNReal.ofReal (M * (2 * δ)) := by
          rw [sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The small-difference measure $p \mapsto \Phi(A^p)$ is continuous on `ConfigDomain n`. -/
theorem continuousOn_smallDiffMeasure_configCircleSet (n : ℕ) :
    ContinuousOn
      (fun p : (Fin (2 * n) → ℝ) × ℝ ↦
        if h : 0 < p.2 then
          have : Fact (0 < p.2) := ⟨h⟩
          smallDiffMeasure (configCircleSet p.2 p.1)
        else 0)
      (ConfigDomain n) := by
  let M : ℝ := 12 * (n : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let C : ℝ := 8 * (n : ℝ) * M + 6 * M + 4
  have hC_pos : 0 < C := by dsimp [C]; positivity
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  refine ⟨ε / C, div_pos hε hC_pos, fun p' hp' hdist ↦ ?_⟩
  let δ := dist p p'
  have hδ0 : 0 ≤ δ := dist_nonneg
  have hL_dist : |p'.2 - p.2| ≤ δ := (le_max_right _ _).trans_eq (dist_comm p' p)
  have ha_dist : ∀ j : Fin (2 * n), |p'.1 j - p.1 j| ≤ δ := fun j ↦
    (dist_le_pi_dist p'.1 p.1 j).trans ((le_max_left _ _).trans_eq (dist_comm p' p))
  have hp0 : 0 < p.2 := by linarith [hp.2.2.2.1]
  have hp'0 : 0 < p'.2 := by linarith [hp'.2.2.2.1]
  simp only [hp0, hp'0, ↓reduceDIte]
  have : Fact (0 < p.2) := ⟨hp0⟩
  have : Fact (0 < p'.2) := ⟨hp'0⟩
  rw [Real.dist_eq]
  dsimp only [configCircleSet]
  rw [smallDiffMeasure_coe_image_Ico_eq hp.2.2.2.1 (measurableSet_configRealSet p.1)
      (configRealSet_subset_Ico hp.2.1 hp.2.2.1),
    smallDiffMeasure_coe_image_Ico_eq hp'.2.2.2.1 (measurableSet_configRealSet p'.1)
      (configRealSet_subset_Ico hp'.2.1 hp'.2.2.1)]
  let B := Set.Icc (0 : ℝ) M ×ˢ Set.Icc (0 : ℝ) M
  have hB_fin : (volume.prod volume) B ≠ ⊤ := by
    rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  let A₁ := configRealSet p'.1 ×ˢ configRealSet p'.1
  let A₂ := configRealSet p.1 ×ˢ configRealSet p.1
  let D₁ := planarMainStrip p'.2 ∪ planarWrapStrip p'.2
  let D₂ := planarMainStrip p.2 ∪ planarWrapStrip p.2
  have hE₁_meas : MeasurableSet (A₁ ∩ D₁) :=
    ((measurableSet_configRealSet p'.1).prod (measurableSet_configRealSet p'.1)).inter
      ((measurableSet_planarMainStrip p'.2).union (measurableSet_planarWrapStrip p'.2))
  have hE₂_meas : MeasurableSet (A₂ ∩ D₂) :=
    ((measurableSet_configRealSet p.1).prod (measurableSet_configRealSet p.1)).inter
      ((measurableSet_planarMainStrip p.2).union (measurableSet_planarWrapStrip p.2))
  have h1B : A₁ ∩ D₁ ⊆ B := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, _⟩
    have hx' := configRealSet_subset_Ico hp'.2.1 hp'.2.2.1 hx
    have hy' := configRealSet_subset_Ico hp'.2.1 hp'.2.2.1 hy
    exact ⟨⟨hx'.1, hx'.2.le.trans hp'.2.2.2.2⟩, ⟨hy'.1, hy'.2.le.trans hp'.2.2.2.2⟩⟩
  have h2B : A₂ ∩ D₂ ⊆ B := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, _⟩
    have hx' := configRealSet_subset_Ico hp.2.1 hp.2.2.1 hx
    have hy' := configRealSet_subset_Ico hp.2.1 hp.2.2.1 hy
    exact ⟨⟨hx'.1, hx'.2.le.trans hp.2.2.2.2⟩, ⟨hy'.1, hy'.2.le.trans hp.2.2.2.2⟩⟩
  have hsd_1d :
      volume.real (symmDiff (configRealSet p'.1) (configRealSet p.1)) ≤ 4 * (n : ℝ) * δ := by
    have hsub : symmDiff (configRealSet p'.1) (configRealSet p.1) ⊆
        ⋃ j : Fin (2 * n), Set.Icc (p.1 j - δ) (p.1 j + δ) := by
      intro x hx
      rcases hx with ⟨hx', hnx⟩ | ⟨hx, hnx'⟩
      · rcases mem_iUnion.mp hx' with ⟨i, hxi⟩
        by_cases hlow : x < p.1 ⟨2 * i.val, by omega⟩
        · refine mem_iUnion.mpr ⟨⟨2 * i.val, by omega⟩, ?_⟩
          have hd := (abs_le.mp (ha_dist ⟨2 * i.val, by omega⟩)).1
          exact ⟨by linarith [hxi.1], by linarith⟩
        · refine mem_iUnion.mpr ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
          have hge : p.1 ⟨2 * i.val + 1, by omega⟩ ≤ x := by
            by_contra hlt
            exact hnx (mem_iUnion.mpr ⟨i, ⟨not_lt.mp hlow, not_le.mp hlt⟩⟩)
          have hd := (abs_le.mp (ha_dist ⟨2 * i.val + 1, by omega⟩)).2
          exact ⟨by linarith, by linarith [hxi.2]⟩
      · rcases mem_iUnion.mp hx with ⟨i, hxi⟩
        by_cases hlow : x < p'.1 ⟨2 * i.val, by omega⟩
        · refine mem_iUnion.mpr ⟨⟨2 * i.val, by omega⟩, ?_⟩
          have hd := (abs_le.mp (ha_dist ⟨2 * i.val, by omega⟩)).2
          exact ⟨by linarith [hxi.1], by linarith⟩
        · refine mem_iUnion.mpr ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
          have hge : p'.1 ⟨2 * i.val + 1, by omega⟩ ≤ x := by
            by_contra hlt
            exact hnx' (mem_iUnion.mpr ⟨i, ⟨not_lt.mp hlow, not_le.mp hlt⟩⟩)
          have hd := (abs_le.mp (ha_dist ⟨2 * i.val + 1, by omega⟩)).1
          exact ⟨by linarith, by linarith [hxi.2]⟩
    have hfin_u : volume (⋃ j ∈ (Finset.univ : Finset (Fin (2 * n))),
        Set.Icc (p.1 j - δ) (p.1 j + δ)) ≠ ⊤ :=
      ne_of_lt (measure_biUnion_lt_top (Finset.finite_toSet _) fun _ _ ↦ measure_Icc_lt_top)
    calc
      volume.real (symmDiff (configRealSet p'.1) (configRealSet p.1))
          ≤ volume.real (⋃ j ∈ (Finset.univ : Finset (Fin (2 * n))),
              Set.Icc (p.1 j - δ) (p.1 j + δ)) := by
            refine measureReal_mono (h₂ := hfin_u) (hsub.trans fun x hx ↦ ?_)
            rcases mem_iUnion.mp hx with ⟨j, hxj⟩
            exact mem_biUnion (Finset.mem_univ j) hxj
      _ ≤ ∑ j : Fin (2 * n), volume.real (Set.Icc (p.1 j - δ) (p.1 j + δ)) :=
            measureReal_biUnion_finset_le _ _
      _ = ∑ _j : Fin (2 * n), (2 * δ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Real.volume_real_Icc_of_le (by linarith)]
            ring
      _ = 4 * (n : ℝ) * δ := by
            simp [Nat.cast_mul]
            ring
  have hsd_A : volume.real (symmDiff A₁ A₂) ≤ 8 * (n : ℝ) * M * δ := by
    let S := symmDiff (configRealSet p'.1) (configRealSet p.1)
    have hIccM_fin : volume (Set.Icc (0 : ℝ) M) ≠ ⊤ := measure_Icc_lt_top.ne
    have hS_fin : volume S ≠ ⊤ := by
      refine measure_ne_top_of_subset ?_ hIccM_fin
      rintro x (⟨hx', _⟩ | ⟨hx, _⟩)
      · exact ⟨(configRealSet_subset_Ico hp'.2.1 hp'.2.2.1 hx').1,
          (configRealSet_subset_Ico hp'.2.1 hp'.2.2.1 hx').2.le.trans hp'.2.2.2.2⟩
      · exact ⟨(configRealSet_subset_Ico hp.2.1 hp.2.2.1 hx).1,
          (configRealSet_subset_Ico hp.2.1 hp.2.2.1 hx).2.le.trans hp.2.2.2.2⟩
    have hSI_fin : volume (S ×ˢ Set.Icc (0 : ℝ) M) ≠ ⊤ := by
      change (volume.prod volume) _ ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top hS_fin measure_Icc_lt_top.ne
    have hIS_fin : volume (Set.Icc (0 : ℝ) M ×ˢ S) ≠ ⊤ := by
      change (volume.prod volume) _ ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne hS_fin
    have hsub : symmDiff A₁ A₂ ⊆ S ×ˢ Set.Icc (0 : ℝ) M ∪ Set.Icc (0 : ℝ) M ×ˢ S := by
      rintro ⟨x, y⟩ hp_xy
      have hx_sub : configRealSet p'.1 ⊆ Set.Icc 0 M := fun t ht ↦
        ⟨(configRealSet_subset_Ico hp'.2.1 hp'.2.2.1 ht).1,
         (configRealSet_subset_Ico hp'.2.1 hp'.2.2.1 ht).2.le.trans hp'.2.2.2.2⟩
      have hx_sub2 : configRealSet p.1 ⊆ Set.Icc 0 M := fun t ht ↦
        ⟨(configRealSet_subset_Ico hp.2.1 hp.2.2.1 ht).1,
         (configRealSet_subset_Ico hp.2.1 hp.2.2.1 ht).2.le.trans hp.2.2.2.2⟩
      rcases hp_xy with ⟨⟨hx1, hy1⟩, hnot2⟩ | ⟨⟨hx2, hy2⟩, hnot1⟩
      · by_cases hxS : x ∈ S
        · exact Or.inl ⟨hxS, hx_sub hy1⟩
        · exact Or.inr ⟨hx_sub hx1, Or.inl ⟨hy1, fun hy2 ↦
            hnot2 ⟨by by_contra hnx2; exact hxS (Or.inl ⟨hx1, hnx2⟩), hy2⟩⟩⟩
      · by_cases hxS : x ∈ S
        · exact Or.inl ⟨hxS, hx_sub2 hy2⟩
        · exact Or.inr ⟨hx_sub2 hx2, Or.inr ⟨hy2, fun hy1 ↦
            hnot1 ⟨by by_contra hnx1; exact hxS (Or.inr ⟨hx2, hnx1⟩), hy1⟩⟩⟩
    calc
      volume.real (symmDiff A₁ A₂)
          ≤ volume.real (S ×ˢ Set.Icc (0 : ℝ) M ∪ Set.Icc (0 : ℝ) M ×ˢ S) :=
            measureReal_mono (h₂ := measure_union_ne_top hSI_fin hIS_fin) hsub
      _ ≤ volume.real (S ×ˢ Set.Icc (0 : ℝ) M) + volume.real (Set.Icc (0 : ℝ) M ×ˢ S) :=
            measureReal_union_le _ _
      _ = volume.real S * M + M * volume.real S := by
            change (volume.prod volume).real _ + (volume.prod volume).real _ = _
            rw [measureReal_prod_prod, measureReal_prod_prod,
              Real.volume_real_Icc_of_le hM_pos.le, sub_zero]
      _ ≤ (4 * (n : ℝ) * δ) * M + M * (4 * (n : ℝ) * δ) := by gcongr
      _ = 8 * (n : ℝ) * M * δ := by ring
  have hsd_D1 :
      volume.real (symmDiff (planarMainStrip p'.2) (planarMainStrip p.2)) ≤ 4 * M * δ := by
    let I_L := Set.Icc (p.2 - δ) (p.2 + δ)
    have hIM_fin : volume (I_L ×ˢ Set.Icc (0 : ℝ) M) ≠ ⊤ := by
      change (volume.prod volume) _ ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hMI_fin : volume (Set.Icc (0 : ℝ) M ×ˢ I_L) ≠ ⊤ := by
      change (volume.prod volume) _ ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hsub : symmDiff (planarMainStrip p'.2) (planarMainStrip p.2) ⊆
        I_L ×ˢ Set.Icc (0 : ℝ) M ∪ Set.Icc (0 : ℝ) M ×ˢ I_L := by
      have hdL := abs_le.mp hL_dist
      rintro ⟨x, y⟩ hp_xy
      rcases hp_xy with ⟨⟨⟨⟨hx0, hxL'⟩, hy0, hyL'⟩, hxy1, hxy2⟩, hnot2⟩ |
          ⟨⟨⟨⟨hx0, hxL⟩, hy0, hyL⟩, hxy1, hxy2⟩, hnot1⟩
      · by_cases hxL : x < p.2
        · refine Or.inr ⟨⟨hx0, hxL'.le.trans hp'.2.2.2.2⟩, ?_⟩
          have hy_ge : p.2 ≤ y := by
            by_contra hlt; exact hnot2 ⟨⟨⟨hx0, hxL⟩, ⟨hy0, not_le.mp hlt⟩⟩, hxy1, hxy2⟩
          exact ⟨by linarith, by linarith⟩
        · refine Or.inl ⟨⟨by linarith [not_lt.mp hxL], by linarith⟩,
            ⟨hy0, hyL'.le.trans hp'.2.2.2.2⟩⟩
      · by_cases hxL' : x < p'.2
        · refine Or.inr ⟨⟨hx0, hxL.le.trans hp.2.2.2.2⟩, ?_⟩
          have hy_ge : p'.2 ≤ y := by
            by_contra hlt; exact hnot1 ⟨⟨⟨hx0, hxL'⟩, ⟨hy0, not_le.mp hlt⟩⟩, hxy1, hxy2⟩
          exact ⟨by linarith, by linarith⟩
        · refine Or.inl ⟨⟨by linarith [not_lt.mp hxL'], by linarith⟩,
            ⟨hy0, hyL.le.trans hp.2.2.2.2⟩⟩
    calc
      volume.real (symmDiff (planarMainStrip p'.2) (planarMainStrip p.2))
          ≤ volume.real (I_L ×ˢ Set.Icc (0 : ℝ) M ∪ Set.Icc (0 : ℝ) M ×ˢ I_L) :=
            measureReal_mono (h₂ := measure_union_ne_top hIM_fin hMI_fin) hsub
      _ ≤ volume.real (I_L ×ˢ Set.Icc (0 : ℝ) M) + volume.real (Set.Icc (0 : ℝ) M ×ˢ I_L) :=
            measureReal_union_le _ _
      _ = 4 * M * δ := by
            change (volume.prod volume).real _ + (volume.prod volume).real _ = _
            rw [measureReal_prod_prod, measureReal_prod_prod,
              Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le hM_pos.le]
            ring
  have hsd_D2 : volume.real (symmDiff (planarWrapStrip p'.2) (planarWrapStrip p.2)) ≤
      (2 * M + 4) * δ := by
    let S₁ := Set.Icc (p.2 - 1 - δ) (p.2 - 1 + δ) ×ˢ Set.Icc (0 : ℝ) 1
    let S₂ := Set.Icc (p.2 - δ) (p.2 + δ) ×ˢ Set.Icc (0 : ℝ) 1
    let S₃ := {q : ℝ × ℝ | q.1 ∈ Set.Icc 0 M ∧ |q.2 - (q.1 + 1 - p.2)| ≤ δ}
    have hsub : symmDiff (planarWrapStrip p'.2) (planarWrapStrip p.2) ⊆ S₁ ∪ (S₂ ∪ S₃) := by
      have hdL := abs_le.mp hL_dist
      rintro ⟨x, y⟩ hp_xy
      rcases hp_xy with ⟨⟨⟨⟨hx1, hx2⟩, hy⟩, hyx⟩, hnot2⟩ |
          ⟨⟨⟨⟨hx1, hx2⟩, hy⟩, hyx⟩, hnot1⟩
      · by_cases h1 : x < p.2 - 1
        · exact Or.inl ⟨⟨by linarith, by linarith⟩, hy⟩
        · by_cases h2 : p.2 ≤ x
          · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, hy⟩)
          · refine Or.inr (Or.inr ⟨⟨by linarith [hp.2.2.2.1], hx2.le.trans hp'.2.2.2.2⟩, ?_⟩)
            have hy_gt : x + 1 - p.2 < y := by
              by_contra hle
              exact hnot2 ⟨⟨⟨not_lt.mp h1, not_le.mp h2⟩, hy⟩, not_lt.mp hle⟩
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
      · by_cases h1 : x < p'.2 - 1
        · exact Or.inl ⟨⟨by linarith, by linarith⟩, hy⟩
        · by_cases h2 : p'.2 ≤ x
          · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, hy⟩)
          · refine Or.inr (Or.inr ⟨⟨by linarith [hp'.2.2.2.1], hx2.le.trans hp.2.2.2.2⟩, ?_⟩)
            have hy_gt : x + 1 - p'.2 < y := by
              by_contra hle
              exact hnot1 ⟨⟨⟨not_lt.mp h1, not_le.mp h2⟩, hy⟩, not_lt.mp hle⟩
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
    have hS₁_fin : volume S₁ ≠ ⊤ := by
      change (volume.prod volume) S₁ ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hS₂_fin : volume S₂ ≠ ⊤ := by
      change (volume.prod volume) S₂ ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hS₃_box_fin : volume (Set.Icc (0 : ℝ) M ×ˢ Set.Icc (1 - M - δ) (M + 1 + δ)) ≠ ⊤ := by
      change (volume.prod volume) _ ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hS₃_fin : volume S₃ ≠ ⊤ := by
      refine measure_ne_top_of_subset ?_ hS₃_box_fin
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hy' := abs_le.mp hy
      simp only [Set.mem_prod, Set.mem_Icc] at hx hy' ⊢
      have hpM : p.2 ≤ M := hp.2.2.2.2
      exact ⟨hx, ⟨by linarith [hx.1, hpM, hy'.1], by linarith [hx.2, hp.2.2.2.1, hy'.2]⟩⟩
    have hS₁_vol : volume.real S₁ = 2 * δ := by
      change (volume.prod volume).real S₁ = 2 * δ
      rw [measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith),
        Real.volume_real_Icc_of_le zero_le_one]
      ring
    have hS₂_vol : volume.real S₂ = 2 * δ := by
      change (volume.prod volume).real S₂ = 2 * δ
      rw [measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith),
        Real.volume_real_Icc_of_le zero_le_one]
      ring
    have hS₃_vol : volume.real S₃ ≤ M * (2 * δ) :=
      volume_real_diag_band_le hM_pos.le hδ0
    have hS₂₃_fin : volume (S₂ ∪ S₃) ≠ ⊤ := measure_union_ne_top hS₂_fin hS₃_fin
    have hS₁₂₃_fin : volume (S₁ ∪ (S₂ ∪ S₃)) ≠ ⊤ := measure_union_ne_top hS₁_fin hS₂₃_fin
    have hu23 : volume.real (S₂ ∪ S₃) ≤ volume.real S₂ + volume.real S₃ :=
      measureReal_union_le S₂ S₃
    calc
      volume.real (symmDiff (planarWrapStrip p'.2) (planarWrapStrip p.2))
          ≤ volume.real (S₁ ∪ (S₂ ∪ S₃)) := measureReal_mono (h₂ := hS₁₂₃_fin) hsub
      _ ≤ volume.real S₁ + volume.real (S₂ ∪ S₃) := measureReal_union_le S₁ (S₂ ∪ S₃)
      _ ≤ (2 * M + 4) * δ := by linarith
  have hB_fin' : volume B ≠ ⊤ := hB_fin
  have hsd_D1_fin : volume (symmDiff (planarMainStrip p'.2) (planarMainStrip p.2)) ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ hB_fin'
    rintro q (⟨⟨⟨hx0, hxL'⟩, hy0, hyL'⟩, _⟩ | ⟨⟨⟨hx0, hxL⟩, hy0, hyL⟩, _⟩)
    · exact ⟨⟨hx0.1, hx0.2.le.trans hp'.2.2.2.2⟩, ⟨hxL'.1, hxL'.2.le.trans hp'.2.2.2.2⟩⟩
    · exact ⟨⟨hx0.1, hx0.2.le.trans hp.2.2.2.2⟩, ⟨hxL.1, hxL.2.le.trans hp.2.2.2.2⟩⟩
  have hsd_D2_fin : volume (symmDiff (planarWrapStrip p'.2) (planarWrapStrip p.2)) ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ hB_fin'
    rintro q (⟨⟨⟨hx1, hx2⟩, hy⟩, _⟩ | ⟨⟨⟨hx1, hx2⟩, hy⟩, _⟩)
    · exact ⟨⟨by linarith [hp'.2.2.2.1, hx1.1], hx1.2.le.trans hp'.2.2.2.2⟩,
        ⟨hx2.1, hx2.2.trans (by linarith [hp'.2.2.2.2])⟩⟩
    · exact ⟨⟨by linarith [hp.2.2.2.1, hx1.1], hx1.2.le.trans hp.2.2.2.2⟩,
        ⟨hx2.1, hx2.2.trans (by linarith [hp.2.2.2.2])⟩⟩
  have hsd_D12_fin : volume (symmDiff (planarMainStrip p'.2) (planarMainStrip p.2) ∪
      symmDiff (planarWrapStrip p'.2) (planarWrapStrip p.2)) ≠ ⊤ :=
    measure_union_ne_top hsd_D1_fin hsd_D2_fin
  have hsub_D : symmDiff D₁ D₂ ⊆
      symmDiff (planarMainStrip p'.2) (planarMainStrip p.2) ∪
        symmDiff (planarWrapStrip p'.2) (planarWrapStrip p.2) := by
    intro q hq
    rcases hq with ⟨h1, hnot2⟩ | ⟨h2, hnot1⟩
    · rcases h1 with h1 | h1
      · exact Or.inl (Or.inl ⟨h1, fun h ↦ hnot2 (Or.inl h)⟩)
      · exact Or.inr (Or.inl ⟨h1, fun h ↦ hnot2 (Or.inr h)⟩)
    · rcases h2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h2, fun h ↦ hnot1 (Or.inl h)⟩)
      · exact Or.inr (Or.inr ⟨h2, fun h ↦ hnot1 (Or.inr h)⟩)
  have hsd_D : volume.real (symmDiff D₁ D₂) ≤ (6 * M + 4) * δ := by
    calc
      volume.real (symmDiff D₁ D₂)
          ≤ volume.real (symmDiff (planarMainStrip p'.2) (planarMainStrip p.2) ∪
              symmDiff (planarWrapStrip p'.2) (planarWrapStrip p.2)) :=
            measureReal_mono (h₂ := hsd_D12_fin) hsub_D
      _ ≤ volume.real (symmDiff (planarMainStrip p'.2) (planarMainStrip p.2)) +
            volume.real (symmDiff (planarWrapStrip p'.2) (planarWrapStrip p.2)) :=
            measureReal_union_le _ _
      _ ≤ (6 * M + 4) * δ := by linarith
  have hsd_A_fin : volume (symmDiff A₁ A₂) ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ hB_fin'
    rintro q (⟨⟨hx, hy⟩, _⟩ | ⟨⟨hx, hy⟩, _⟩)
    · have hx' := configRealSet_subset_Ico hp'.2.1 hp'.2.2.1 hx
      have hy' := configRealSet_subset_Ico hp'.2.1 hp'.2.2.1 hy
      exact ⟨⟨hx'.1, hx'.2.le.trans hp'.2.2.2.2⟩, ⟨hy'.1, hy'.2.le.trans hp'.2.2.2.2⟩⟩
    · have hx' := configRealSet_subset_Ico hp.2.1 hp.2.2.1 hx
      have hy' := configRealSet_subset_Ico hp.2.1 hp.2.2.1 hy
      exact ⟨⟨hx'.1, hx'.2.le.trans hp.2.2.2.2⟩, ⟨hy'.1, hy'.2.le.trans hp.2.2.2.2⟩⟩
  have hsd_D_fin : volume (symmDiff D₁ D₂) ≠ ⊤ :=
    measure_ne_top_of_subset hsub_D hsd_D12_fin
  have hsd_AD_fin : volume (symmDiff A₁ A₂ ∪ symmDiff D₁ D₂) ≠ ⊤ :=
    measure_union_ne_top hsd_A_fin hsd_D_fin
  have hsd_all : volume.real (symmDiff (A₁ ∩ D₁) (A₂ ∩ D₂)) ≤ C * δ := by
    have hsub : symmDiff (A₁ ∩ D₁) (A₂ ∩ D₂) ⊆ symmDiff A₁ A₂ ∪ symmDiff D₁ D₂ := by
      intro q hq
      rcases hq with ⟨⟨hA1, hD1⟩, hnot2⟩ | ⟨⟨hA2, hD2⟩, hnot1⟩
      · by_cases hA2 : q ∈ A₂
        · exact Or.inr (Or.inl ⟨hD1, fun hD2 ↦ hnot2 ⟨hA2, hD2⟩⟩)
        · exact Or.inl (Or.inl ⟨hA1, hA2⟩)
      · by_cases hA1 : q ∈ A₁
        · exact Or.inr (Or.inr ⟨hD2, fun hD1 ↦ hnot1 ⟨hA1, hD1⟩⟩)
        · exact Or.inl (Or.inr ⟨hA2, hA1⟩)
    calc
      volume.real (symmDiff (A₁ ∩ D₁) (A₂ ∩ D₂))
          ≤ volume.real (symmDiff A₁ A₂ ∪ symmDiff D₁ D₂) :=
            measureReal_mono (h₂ := hsd_AD_fin) hsub
      _ ≤ volume.real (symmDiff A₁ A₂) + volume.real (symmDiff D₁ D₂) :=
            measureReal_union_le _ _
      _ ≤ 8 * (n : ℝ) * M * δ + (6 * M + 4) * δ := add_le_add hsd_A hsd_D
      _ = C * δ := by dsimp [C]; ring
  have hdiff_le := volume_real_symmDiff_sub_of_subset_box hE₁_meas hE₂_meas h1B h2B hB_fin
  have hCδ : C * δ < ε := (lt_div_iff₀' hC_pos).mp (by dsimp [δ]; rw [dist_comm]; exact hdist)
  linarith

/-- The excess functional $p \mapsto \eta(A^p)$ is continuous on `ConfigDomain n`. -/
theorem continuousOn_smallDiffExcess_configCircleSet (n : ℕ) :
    ContinuousOn
      (fun p : (Fin (2 * n) → ℝ) × ℝ ↦
        if h : 0 < p.2 then
          have : Fact (0 < p.2) := ⟨h⟩
          smallDiffExcess p.2 (configCircleSet p.2 p.1)
        else 0)
      (ConfigDomain n) := by
  have hsum : Continuous (fun p : (Fin (2 * n) → ℝ) × ℝ ↦
      ∑ i : Fin n, (p.1 ⟨2 * i.val + 1, by omega⟩ - p.1 ⟨2 * i.val, by omega⟩)) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) continuous_const fun i s hi ih ↦ ?_
    simp only [Finset.sum_insert hi]
    exact (((continuous_apply ⟨2 * i.val + 1, by omega⟩).comp continuous_fst).sub
      ((continuous_apply ⟨2 * i.val, by omega⟩).comp continuous_fst)).add ih
  let volFn : (Fin (2 * n) → ℝ) × ℝ → ℝ := fun p ↦
    if h : 0 < p.2 then
      have : Fact (0 < p.2) := ⟨h⟩
      volume.real (configCircleSet p.2 p.1)
    else 0
  have hvol : ContinuousOn volFn (ConfigDomain n) := by
    refine hsum.continuousOn.congr fun p hp ↦ ?_
    have hp0 : 0 < p.2 := by linarith [hp.2.2.2.1]
    simp only [volFn, hp0, ↓reduceDIte]
    have : Fact (0 < p.2) := ⟨hp0⟩
    exact volume_real_configCircleSet hp.1 hp.2.1 hp.2.2.1
  have hΦ := continuousOn_smallDiffMeasure_configCircleSet n
  have hL_ne : ∀ p ∈ ConfigDomain n, p.2 ≠ 0 := fun _ hp ↦ by linarith [hp.2.2.2.1]
  have hξ : ContinuousOn (fun p ↦ volFn p / p.2) (ConfigDomain n) :=
    hvol.div continuous_snd.continuousOn hL_ne
  have hW : ContinuousOn (fun p ↦ smallDiffWeight (volFn p / p.2)) (ConfigDomain n) :=
    continuous_smallDiffWeight.comp_continuousOn hξ
  refine (hΦ.sub (((hξ.add hW).sub (continuousOn_const (c := (1 : ℝ)))).mul
    continuousOn_snd)).congr fun p hp ↦ ?_
  have hp0 : 0 < p.2 := by linarith [hp.2.2.2.1]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, volFn, hp0, ↓reduceDIte]
  rfl

end Papers.arxiv_2410_23868
