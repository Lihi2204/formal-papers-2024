module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Sigma-Finite Sets, Measure Germs, and the Space $L_{\infty\infty}$

This module develops the foundational infrastructure of $\sigma$-finite measurable sets, measure
germs, the quotient normed space $L_{\infty\infty}(\mu)$, slice contractions to $L^\infty$,
assembly of germs from consistent uniformly norm-bounded $L^\infty$ families, and representability
of germs by a single global measurable function on an arbitrary measure space $(\Omega, \mu)$.

Given an arbitrary measure space $(\Omega, \mu)$:
1. A subset $A \subseteq \Omega$ is a $\sigma$-finite measurable set
   (`MeasureTheory.IsSigmaFiniteSet`) if it is measurable and can be written as a countable union
   of measurable sets of finite $\mu$-measure. The bundled lattice `MeasureTheory.SigmaFiniteSets`
   carries the subspace measure `MeasureTheory.SigmaFiniteSets.subMeasure`
   (`Measure.comap Subtype.val μ`), which is canonically `SigmaFinite`. Every strongly measurable
   (or measurable singleton-class) integrable function has $\sigma$-finite support `{ω | f ω ≠ 0}`.
2. A measure germ (`MeasureTheory.MeasureGerm`) assigns to each $A \in \mathcal{S}$ a measurable
   extended-real-valued function $g_A : A \to [-\infty, +\infty]$ such that
   $\sup_{A \in \mathcal{S}} \|g_A\|_\infty < \infty$ and $g_A = g_B$ a.e. on $A \cap B$.
   Its norm $\|G\| = \sup\{\|g_A\|_\infty : A \in \mathcal{S}\}$ agrees with the `toReal` of its
   extended supremum norm, and each slice is almost everywhere finite with `toReal` belonging to
   $L^\infty(A)$.
3. Identifying germs that agree almost everywhere on every $A \in \mathcal{S}$
   (`MeasureTheory.MeasureGerm.Equiv`) yields the normed real vector space
   `MeasureTheory.LInftyInfty`, equipped with continuous linear slice contractions
   `MeasureTheory.LInftyInfty.toLpSlice` and the inverse assembly constructor
   `MeasureTheory.MeasureGerm.ofConsistentLp`.
4. A germ is representable (`MeasureTheory.MeasureGerm.IsRepresentable`,
   `MeasureTheory.LInftyInfty.IsRepresentable`) if there exists a single measurable function
   $g$ on $\Omega$ agreeing almost everywhere with $g_A$ on every $A \in \mathcal{S}$; every element
   of $L^\infty(\mu)$ induces a representable germ via `MeasureTheory.LInftyInfty.ofLpTop`.

## Main declarations

- `MeasureTheory.IsSigmaFiniteSet`, `MeasureTheory.SigmaFiniteSets`,
  `MeasureTheory.SigmaFiniteSets.subMeasure`: $\sigma$-finite measurable sets, their lattice and
  countable-union structure, support of $L^1$ functions, and $\sigma$-finite subspace measures.
- `MeasureTheory.MeasureGerm`: measure germs on $(\Omega, \mu)$ together with `eSliceNorm`,
  `eNorm`, `sliceNorm`, `Norm`, almost-everywhere finiteness, and `memLp_toReal`.
- `MeasureTheory.MeasureGerm.Equiv`, `MeasureTheory.MeasureGerm.realify`,
  `MeasureTheory.LInftyInfty`: almost-everywhere equivalence of germs and the quotient normed real
  vector space $L_{\infty\infty}(\mu)$.
- `MeasureTheory.LInftyInfty.toLpSlice`, `MeasureTheory.MeasureGerm.ofConsistentLp`: continuous
  linear $L^\infty$-slice contractions and germ construction from consistent bounded $L^\infty$
  families.
- `MeasureTheory.MeasureGerm.IsRepresentedBy`, `MeasureTheory.MeasureGerm.IsRepresentable`,
  `MeasureTheory.LInftyInfty.IsRepresentedBy`, `MeasureTheory.LInftyInfty.IsRepresentable`,
  `MeasureTheory.MeasureGerm.ofLpTop`, `MeasureTheory.LInftyInfty.ofLpTop`: representability by a
  single measurable function and the contractive map $L^\infty(\mu) \to L_{\infty\infty}(\mu)$.

## Source correspondence

Formalizes lines 24–25, 31–51, and 65–67 of Alok Goswami and B. V. Rao,
*"A Note on the Dual of $L_1$ for general measure spaces"*, `arXiv:2405.20360v1`
(`main.tex`):

- Lines 24–25 ($\sigma$-finite measurable sets and $\sigma$-finiteness of $\{f \neq 0\}$ for
  $f \in L_1$): `IsSigmaFiniteSet`, `SigmaFiniteSets`,
  `isSigmaFiniteSet_support_of_integrable`,
  `lp_isSigmaFiniteSet_support`, `SigmaFiniteSets.supportLp`.
- Lines 31–45 (definition of germs, consistency, norm
  $\|G\| = \sup\{\|g_A\|_\infty : A \in \mathcal{S}\}$, and equivalence $G \sim H$):
  `MeasureGerm`, `MeasureGerm.instNorm`,
  `MeasureGerm.Equiv`, `MeasureGerm.instSetoid`.
- Lines 46–51 (items (i)–(iv), well-definedness of addition and scalar multiplication, linear space
  structure, and norm on $L_{\infty\infty}$): `MeasureGerm.add_equiv_add`,
  `MeasureGerm.smul_equiv_smul`, `LInftyInfty`,
  `LInftyInfty.instNormedAddCommGroup`, `LInftyInfty.instNormedSpace`.
- Lines 65–67 (representability of a germ by a single measurable function):
  `MeasureGerm.IsRepresentedBy`, `MeasureGerm.IsRepresentable`,
  `LInftyInfty.IsRepresentedBy`, `LInftyInfty.IsRepresentable`,
  `MeasureGerm.isRepresentable_iff_exists_real`.
-/

@[expose] public noncomputable section

open Filter Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_20360

open MeasureTheory

/-! ### 1. Sigma-Finite Measurable Sets (`IsSigmaFiniteSet` and `SigmaFiniteSets`) -/

section IsSigmaFiniteSet

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A set `A ⊆ Ω` is a σ-finite measurable set with respect to `μ` if `A` is measurable and can
be written as a countable union of measurable sets of finite `μ`-measure. -/
def IsSigmaFiniteSet (μ : Measure Ω) (A : Set Ω) : Prop :=
  MeasurableSet A ∧
    ∃ B : ℕ → Set Ω, (∀ n, MeasurableSet (B n)) ∧ (∀ n, μ (B n) < ∞) ∧ A = ⋃ n, B n

/-- Unfolding characterization of `MeasureTheory.IsSigmaFiniteSet`. -/
theorem isSigmaFiniteSet_def (μ : Measure Ω) (A : Set Ω) :
    IsSigmaFiniteSet μ A ↔
      MeasurableSet A ∧
        ∃ B : ℕ → Set Ω, (∀ n, MeasurableSet (B n)) ∧ (∀ n, μ (B n) < ∞) ∧ A = ⋃ n, B n :=
  Iff.rfl

/-- Every σ-finite set in `IsSigmaFiniteSet μ A` is measurable. -/
theorem IsSigmaFiniteSet.measurableSet {μ : Measure Ω} {A : Set Ω} (hA : IsSigmaFiniteSet μ A) :
    MeasurableSet A :=
  hA.1

/-- A measurable set `A` is σ-finite if and only if it is a countable union of (not necessarily
measurable) sets of finite outer `μ`-measure. -/
theorem isSigmaFiniteSet_iff_exists_iUnion_lt_top {μ : Measure Ω} {A : Set Ω} :
    IsSigmaFiniteSet μ A ↔
      MeasurableSet A ∧ ∃ B : ℕ → Set Ω, (∀ n, μ (B n) < ∞) ∧ A = ⋃ n, B n := by
  refine ⟨fun ⟨hA, B, _, hfin, hEq⟩ ↦ ⟨hA, B, hfin, hEq⟩, fun ⟨hA, B, hfin, hEq⟩ ↦ ⟨hA, ?_⟩⟩
  refine ⟨fun n ↦ A ∩ toMeasurable μ (B n),
    fun n ↦ hA.inter (measurableSet_toMeasurable μ (B n)),
    fun n ↦ (measure_mono inter_subset_right).trans_lt
      (by rw [measure_toMeasurable]; exact hfin n), ?_⟩
  refine Subset.antisymm (fun ω hω ↦ ?_) (iUnion_subset fun _ ↦ inter_subset_left)
  rcases mem_iUnion.mp (hEq ▸ hω) with ⟨n, hn⟩
  exact mem_iUnion.mpr ⟨n, hω, subset_toMeasurable μ (B n) hn⟩

/-- A set `A` is a σ-finite measurable set if and only if `A` is measurable and `μ.restrict A` is
a `SigmaFinite` measure. -/
theorem isSigmaFiniteSet_iff_sigmaFinite_restrict {μ : Measure Ω} {A : Set Ω} :
    IsSigmaFiniteSet μ A ↔ MeasurableSet A ∧ SigmaFinite (μ.restrict A) := by
  constructor
  · rintro ⟨hA, B, _, hfin, hEq⟩
    refine ⟨hA, ⟨⟨fun n ↦ B n ∪ Aᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
    · have hcompl : (μ.restrict A) Aᶜ = 0 := by
        rw [Measure.restrict_apply hA.compl, compl_inter_self, measure_empty]
      calc (μ.restrict A) (B n ∪ Aᶜ)
          ≤ (μ.restrict A) (B n) + (μ.restrict A) Aᶜ := measure_union_le _ _
        _ ≤ μ (B n) + 0 := add_le_add (Measure.restrict_apply_le A (B n)) hcompl.le
        _ < ∞ := by simpa using hfin n
    · ext ω
      simp only [mem_iUnion, mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hω : ω ∈ A
      · rcases mem_iUnion.mp (hEq ▸ hω) with ⟨n, hn⟩
        exact ⟨n, Or.inl hn⟩
      · exact ⟨0, Or.inr hω⟩
  · rintro ⟨hA, hsf⟩
    refine ⟨hA, fun n ↦ spanningSets (μ.restrict A) n ∩ A,
      fun n ↦ (measurableSet_spanningSets (μ.restrict A) n).inter hA, fun n ↦ ?_, ?_⟩
    · rw [← Measure.restrict_apply (measurableSet_spanningSets (μ.restrict A) n)]
      exact measure_spanningSets_lt_top (μ.restrict A) n
    · rw [← iUnion_inter, iUnion_spanningSets, univ_inter]

/-- A set `A` is a σ-finite measurable set if and only if `A` is measurable and the subspace
measure `Measure.comap Subtype.val μ` on `A` is `SigmaFinite`. -/
theorem isSigmaFiniteSet_iff_sigmaFinite_comap {μ : Measure Ω} {A : Set Ω} :
    IsSigmaFiniteSet μ A ↔
      MeasurableSet A ∧ SigmaFinite (Measure.comap (Subtype.val : A → Ω) μ) := by
  constructor
  · rintro ⟨hA, B, _, hfin, hEq⟩
    refine ⟨hA, ⟨⟨fun n ↦ Subtype.val ⁻¹' B n, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
    · rw [comap_subtype_coe_apply hA]
      exact (measure_mono (image_preimage_subset Subtype.val (B n))).trans_lt (hfin n)
    · ext x
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact mem_iUnion.mp (hEq ▸ x.2)
  · rintro ⟨hA, hsf⟩
    let ν := Measure.comap (Subtype.val : A → Ω) μ
    refine ⟨hA, fun n ↦ Subtype.val '' spanningSets ν n,
      fun n ↦ (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr
        (measurableSet_spanningSets ν n),
      fun n ↦ ?_, ?_⟩
    · rw [← comap_subtype_coe_apply hA]
      exact measure_spanningSets_lt_top ν n
    · rw [← image_iUnion, iUnion_spanningSets, image_univ, Subtype.range_coe]

/-- The empty set is σ-finite for every measure `μ`. -/
@[simp]
theorem isSigmaFiniteSet_empty (μ : Measure Ω) : IsSigmaFiniteSet μ ∅ :=
  ⟨MeasurableSet.empty, fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, by simp, by simp⟩

/-- Every measurable set of finite measure is σ-finite. -/
theorem IsSigmaFiniteSet.of_measure_lt_top {μ : Measure Ω} {A : Set Ω}
    (hA : MeasurableSet A) (hfin : μ A < ∞) : IsSigmaFiniteSet μ A :=
  ⟨hA, fun _ ↦ A, fun _ ↦ hA, fun _ ↦ hfin, (iUnion_const A).symm⟩

/-- Every measurable subset of a σ-finite measurable set is σ-finite. -/
theorem IsSigmaFiniteSet.mono {μ : Measure Ω} {A B : Set Ω}
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hA : IsSigmaFiniteSet μ A) : IsSigmaFiniteSet μ B := by
  rcases hA with ⟨_, C, hCm, hCfin, hEq⟩
  refine ⟨hB, fun n ↦ B ∩ C n, fun n ↦ hB.inter (hCm n),
    fun n ↦ (measure_mono inter_subset_right).trans_lt (hCfin n), ?_⟩
  rw [← inter_iUnion, ← hEq, inter_eq_self_of_subset_left hBA]

/-- Binary union of σ-finite measurable sets is σ-finite. -/
theorem IsSigmaFiniteSet.union {μ : Measure Ω} {A B : Set Ω}
    (hA : IsSigmaFiniteSet μ A) (hB : IsSigmaFiniteSet μ B) : IsSigmaFiniteSet μ (A ∪ B) := by
  rw [isSigmaFiniteSet_iff_sigmaFinite_restrict] at hA hB ⊢
  obtain ⟨hAm, hAsf⟩ := hA
  obtain ⟨hBm, hBsf⟩ := hB
  exact ⟨hAm.union hBm, inferInstance⟩

/-- Intersection of a σ-finite measurable set with any measurable set on the right is σ-finite. -/
theorem IsSigmaFiniteSet.inter_left {μ : Measure Ω} {A B : Set Ω}
    (hA : IsSigmaFiniteSet μ A) (hB : MeasurableSet B) : IsSigmaFiniteSet μ (A ∩ B) :=
  hA.mono (hA.measurableSet.inter hB) inter_subset_left

/-- Intersection of any measurable set on the left with a σ-finite measurable set is σ-finite. -/
theorem IsSigmaFiniteSet.inter_right {μ : Measure Ω} {A B : Set Ω}
    (hA : MeasurableSet A) (hB : IsSigmaFiniteSet μ B) : IsSigmaFiniteSet μ (A ∩ B) :=
  hB.mono (hA.inter hB.measurableSet) inter_subset_right

/-- Any countable union of σ-finite measurable sets is σ-finite. -/
theorem IsSigmaFiniteSet.iUnion {ι : Type*} [Countable ι] {μ : Measure Ω} {A : ι → Set Ω}
    (hA : ∀ i, IsSigmaFiniteSet μ (A i)) : IsSigmaFiniteSet μ (⋃ i, A i) := by
  choose B hBm hBfin hEq using fun i ↦ (hA i).2
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ι × ℕ)
  let D (k : ℕ) : Set Ω := ⋃ (p : ι × ℕ) (_ : e p = k), B p.1 p.2
  have hD_eq (p : ι × ℕ) : D (e p) = B p.1 p.2 := by ext ω; simp [D, he.eq_iff]
  have hD_empty {k : ℕ} (hk : ∀ p, e p ≠ k) : D k = ∅ := by ext ω; simp [D, hk]
  refine ⟨MeasurableSet.iUnion fun i ↦ (hA i).1, D, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · by_cases hk : ∃ p, e p = k
    · rcases hk with ⟨p, rfl⟩; rw [hD_eq]; exact hBm p.1 p.2
    · push Not at hk; rw [hD_empty hk]; exact MeasurableSet.empty
  · by_cases hk : ∃ p, e p = k
    · rcases hk with ⟨p, rfl⟩; rw [hD_eq]; exact hBfin p.1 p.2
    · push Not at hk; simp [hD_empty hk]
  · ext ω
    simp only [D, mem_iUnion, Prod.exists]
    refine ⟨fun ⟨i, hω⟩ ↦ ?_, fun ⟨_, i, n, _, hn⟩ ↦ ⟨i, hEq i ▸ mem_iUnion.mpr ⟨n, hn⟩⟩⟩
    rcases mem_iUnion.mp (hEq i ▸ hω) with ⟨n, hn⟩
    exact ⟨e (i, n), i, n, rfl, hn⟩

/-- On a σ-finite measure space, `Set.univ` is a σ-finite measurable set. -/
@[simp]
theorem isSigmaFiniteSet_univ {μ : Measure Ω} [SigmaFinite μ] :
    IsSigmaFiniteSet μ (Set.univ : Set Ω) :=
  isSigmaFiniteSet_iff_sigmaFinite_restrict.mpr
    ⟨MeasurableSet.univ, by rw [Measure.restrict_univ]; infer_instance⟩

private lemma isSigmaFiniteSet_support_of_measurableSet_of_integrable
    {E : Type*} [NormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E}
    (hsupp : MeasurableSet {ω | f ω ≠ 0}) (hfi : Integrable f μ) :
    IsSigmaFiniteSet μ {ω | f ω ≠ 0} := by
  rw [isSigmaFiniteSet_iff_exists_iUnion_lt_top]
  refine ⟨hsupp, fun n ↦ {ω | ((n : ℝ) + 1)⁻¹ ≤ ‖f ω‖}, fun n ↦ ?_, ?_⟩
  · have hmem : MemLp f 1 μ := memLp_one_iff_integrable.mpr hfi
    let ε : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
    have hε : ε ≠ 0 := inv_ne_zero (by positivity)
    have hlt := hmem.meas_ge_lt_top one_ne_zero ENNReal.one_ne_top hε
    have hset : {ω | ((n : ℝ) + 1)⁻¹ ≤ ‖f ω‖} = {ω | ε ≤ ‖f ω‖₊} := by
      ext ω
      simp only [mem_ofPred_eq, ← NNReal.coe_le_coe, ε]
      push_cast
      rfl
    dsimp only
    rwa [hset]
  · ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hne
      have hpos : 0 < ‖f ω‖ := norm_pos_iff.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt ‖f ω‖⁻¹
      exact ⟨n, inv_le_of_inv_le₀ hpos (hn.le.trans (by linarith))⟩
    · rintro ⟨n, hn⟩
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      exact norm_ne_zero_iff.mp (hpos.trans_le hn).ne'

/-- For any strongly measurable and `μ`-integrable function `f` into a normed additive commutative
group, its support `{ω | f ω ≠ 0}` is a σ-finite measurable set. -/
theorem isSigmaFiniteSet_support_of_integrable
    {E : Type*} [NormedAddCommGroup E] {μ : Measure Ω} {f : Ω → E}
    (hfm : StronglyMeasurable f) (hfi : Integrable f μ) :
    IsSigmaFiniteSet μ {ω | f ω ≠ 0} :=
  isSigmaFiniteSet_support_of_measurableSet_of_integrable
    (hfm.measurableSet_eq_fun stronglyMeasurable_const).compl hfi

/-- For any measurable and `μ`-integrable function `f` into a normed additive commutative group with
measurable singletons (such as `ℝ` or `ℂ`), its support `{ω | f ω ≠ 0}` is a σ-finite measurable
set. -/
theorem isSigmaFiniteSet_support_of_measurable_of_integrable
    {𝕜 : Type*} [NormedAddCommGroup 𝕜] [MeasurableSpace 𝕜] [MeasurableSingletonClass 𝕜]
    {μ : Measure Ω} {f : Ω → 𝕜} (hfm : Measurable f) (hfi : Integrable f μ) :
    IsSigmaFiniteSet μ {ω | f ω ≠ 0} :=
  isSigmaFiniteSet_support_of_measurableSet_of_integrable
    (hfm (measurableSet_singleton 0)).compl hfi

/-- The support `{ω | f ω ≠ 0}` of the canonical representative of any `f : Lp E 1 μ` is a
σ-finite measurable set. -/
theorem lp_isSigmaFiniteSet_support
    {E : Type*} [NormedAddCommGroup E] {μ : Measure Ω} (f : Lp E 1 μ) :
    IsSigmaFiniteSet μ {ω | f ω ≠ 0} :=
  isSigmaFiniteSet_support_of_integrable (Lp.stronglyMeasurable f)
    (memLp_one_iff_integrable.mp (Lp.memLp f))

end IsSigmaFiniteSet

section SigmaFiniteSets

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The bundled lattice `𝒮(μ)` of all σ-finite measurable subsets of `(Ω, μ)`. -/
@[ext]
structure SigmaFiniteSets (μ : Measure Ω) where
  /-- The underlying subset of `Ω`. -/
  carrier : Set Ω
  /-- Proof that `carrier` is a σ-finite measurable set with respect to `μ`. -/
  isSigmaFiniteSet' : IsSigmaFiniteSet μ carrier

namespace SigmaFiniteSets

variable {μ : Measure Ω}

/-- Coercion of `SigmaFiniteSets μ` to `Set Ω` via `SetLike`. -/
instance instSetLike : SetLike (SigmaFiniteSets μ) Ω where
  coe := SigmaFiniteSets.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Partial order on `SigmaFiniteSets μ` given by set inclusion. -/
instance instPartialOrder : PartialOrder (SigmaFiniteSets μ) :=
  .ofSetLike (SigmaFiniteSets μ)

@[simp, grind =]
theorem coe_mk (s : Set Ω) (hs : IsSigmaFiniteSet μ s) :
    ((⟨s, hs⟩ : SigmaFiniteSets μ) : Set Ω) = s := rfl

@[simp, grind =]
theorem mem_mk {s : Set Ω} {hs : IsSigmaFiniteSet μ s} {ω : Ω} :
    ω ∈ (⟨s, hs⟩ : SigmaFiniteSets μ) ↔ ω ∈ s := Iff.rfl

/-- Every `A : SigmaFiniteSets μ` satisfies `IsSigmaFiniteSet μ (A : Set Ω)`. -/
theorem isSigmaFiniteSet (A : SigmaFiniteSets μ) : IsSigmaFiniteSet μ (A : Set Ω) :=
  A.isSigmaFiniteSet'

/-- Every `A : SigmaFiniteSets μ` is measurable as a subset of `Ω`. -/
@[simp, measurability]
theorem measurableSet_coe (A : SigmaFiniteSets μ) : MeasurableSet (A : Set Ω) :=
  A.isSigmaFiniteSet.measurableSet

/-- Empty set as the bottom element of `SigmaFiniteSets μ`. -/
instance instBot : Bot (SigmaFiniteSets μ) := ⟨⟨∅, isSigmaFiniteSet_empty μ⟩⟩

@[simp, norm_cast, grind =]
theorem coe_bot : ((⊥ : SigmaFiniteSets μ) : Set Ω) = ∅ := rfl

@[simp]
theorem notMem_bot (ω : Ω) : ω ∉ (⊥ : SigmaFiniteSets μ) := notMem_empty ω

/-- Lattice structure on `SigmaFiniteSets μ` given by set union and intersection. -/
instance instLattice : Lattice (SigmaFiniteSets μ) where
  sup A B := ⟨(A : Set Ω) ∪ B, A.isSigmaFiniteSet.union B.isSigmaFiniteSet⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ hAC hBC := union_subset hAC hBC
  inf A B := ⟨(A : Set Ω) ∩ B, A.isSigmaFiniteSet.inter_left B.measurableSet_coe⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ hCA hCB := subset_inter hCA hCB

/-- `SigmaFiniteSets μ` has `⊥ = ∅` as its least element. -/
instance instOrderBot : OrderBot (SigmaFiniteSets μ) where
  bot_le A := empty_subset (A : Set Ω)

/-- `SigmaFiniteSets μ` is inhabited by `⊥ = ∅`. -/
instance instInhabited : Inhabited (SigmaFiniteSets μ) := ⟨⊥⟩

@[simp, norm_cast, grind =]
theorem coe_sup (A B : SigmaFiniteSets μ) :
    ((A ⊔ B : SigmaFiniteSets μ) : Set Ω) = (A : Set Ω) ∪ B := rfl

@[simp, grind =]
theorem mem_sup {A B : SigmaFiniteSets μ} {ω : Ω} : ω ∈ A ⊔ B ↔ ω ∈ A ∨ ω ∈ B := Iff.rfl

@[simp, norm_cast, grind =]
theorem coe_inf (A B : SigmaFiniteSets μ) :
    ((A ⊓ B : SigmaFiniteSets μ) : Set Ω) = (A : Set Ω) ∩ B := rfl

@[simp, grind =]
theorem mem_inf {A B : SigmaFiniteSets μ} {ω : Ω} : ω ∈ A ⊓ B ↔ ω ∈ A ∧ ω ∈ B := Iff.rfl

/-- Countable union in `SigmaFiniteSets μ`. -/
def iUnion {ι : Type*} [Countable ι] (A : ι → SigmaFiniteSets μ) : SigmaFiniteSets μ :=
  ⟨⋃ i, (A i : Set Ω), IsSigmaFiniteSet.iUnion fun i ↦ (A i).isSigmaFiniteSet⟩

@[simp, norm_cast, grind =]
theorem coe_iUnion {ι : Type*} [Countable ι] (A : ι → SigmaFiniteSets μ) :
    ((SigmaFiniteSets.iUnion A : SigmaFiniteSets μ) : Set Ω) = ⋃ i, (A i : Set Ω) := rfl

@[simp, grind =]
theorem mem_iUnion {ι : Type*} [Countable ι] {A : ι → SigmaFiniteSets μ} {ω : Ω} :
    ω ∈ SigmaFiniteSets.iUnion A ↔ ∃ i, ω ∈ A i := Set.mem_iUnion

/-- Bundled σ-finite set attached to a measurable set of finite measure. -/
def ofMeasureLtTop (A : Set Ω) (hA : MeasurableSet A) (hfin : μ A < ∞) : SigmaFiniteSets μ :=
  ⟨A, IsSigmaFiniteSet.of_measure_lt_top hA hfin⟩

@[simp, norm_cast, grind =]
theorem coe_ofMeasureLtTop (A : Set Ω) (hA : MeasurableSet A) (hfin : μ A < ∞) :
    ((ofMeasureLtTop A hA hfin : SigmaFiniteSets μ) : Set Ω) = A := rfl

@[simp, grind =]
theorem mem_ofMeasureLtTop {A : Set Ω} {hA : MeasurableSet A} {hfin : μ A < ∞} {ω : Ω} :
    ω ∈ ofMeasureLtTop A hA hfin ↔ ω ∈ A := Iff.rfl

/-- `Set.univ` bundled as an element of `SigmaFiniteSets μ` when `μ` is `SigmaFinite`. -/
def univ [SigmaFinite μ] : SigmaFiniteSets μ := ⟨Set.univ, isSigmaFiniteSet_univ⟩

@[simp, norm_cast, grind =]
theorem coe_univ [SigmaFinite μ] : ((univ : SigmaFiniteSets μ) : Set Ω) = Set.univ := rfl

@[simp]
theorem mem_univ [SigmaFinite μ] (ω : Ω) : ω ∈ (univ : SigmaFiniteSets μ) := trivial

/-- Support `{ω | f ω ≠ 0}` of an `L¹` element `f : Lp E 1 μ` bundled as a `SigmaFiniteSets μ`. -/
def supportLp {E : Type*} [NormedAddCommGroup E] (f : Lp E 1 μ) : SigmaFiniteSets μ :=
  ⟨{ω | f ω ≠ 0}, lp_isSigmaFiniteSet_support f⟩

@[simp, norm_cast, grind =]
theorem coe_supportLp {E : Type*} [NormedAddCommGroup E] (f : Lp E 1 μ) :
    ((supportLp f : SigmaFiniteSets μ) : Set Ω) = {ω | f ω ≠ 0} := rfl

@[simp, grind =]
theorem mem_supportLp {E : Type*} [NormedAddCommGroup E] {f : Lp E 1 μ} {ω : Ω} :
    ω ∈ supportLp f ↔ f ω ≠ 0 := Iff.rfl

/-- The subspace measure on `↥A` induced by pulling back `μ` along `Subtype.val : ↥A → Ω`. -/
def subMeasure (A : SigmaFiniteSets μ) : Measure ↥A := Measure.comap Subtype.val μ

/-- Unfolding equation for `SigmaFiniteSets.subMeasure`. -/
theorem subMeasure_def (A : SigmaFiniteSets μ) : A.subMeasure = Measure.comap Subtype.val μ := rfl

/-- Restriction of `μ` to any `A : SigmaFiniteSets μ` is `SigmaFinite`. -/
instance instSigmaFiniteRestrict (A : SigmaFiniteSets μ) : SigmaFinite (μ.restrict (A : Set Ω)) :=
  (isSigmaFiniteSet_iff_sigmaFinite_restrict.mp A.isSigmaFiniteSet).2

/-- The subspace measure `A.subMeasure` on `↥A` is `SigmaFinite` for every
`A : SigmaFiniteSets μ`. -/
instance instSigmaFiniteSubMeasure (A : SigmaFiniteSets μ) : SigmaFinite A.subMeasure :=
  (isSigmaFiniteSet_iff_sigmaFinite_comap.mp A.isSigmaFiniteSet).2

@[simp, grind =]
theorem subMeasure_apply (A : SigmaFiniteSets μ) (t : Set ↥A) :
    A.subMeasure t = μ (Subtype.val '' t) :=
  comap_subtype_coe_apply A.measurableSet_coe μ t

@[simp]
theorem subMeasure_bot : (⊥ : SigmaFiniteSets μ).subMeasure = 0 := by
  ext t _
  have hemp : (Subtype.val : ↥(⊥ : SigmaFiniteSets μ) → Ω) '' t = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨x, _, _⟩ ↦ x.2
  rw [subMeasure_apply, hemp, measure_empty, FunLike.coe_zero, Pi.zero_apply]

/-- Pushing forward `A.subMeasure` along `Subtype.val : ↥A → Ω` recovers `μ.restrict A`. -/
@[simp, grind =]
theorem map_subMeasure_subtype_val (A : SigmaFiniteSets μ) :
    A.subMeasure.map Subtype.val = μ.restrict (A : Set Ω) :=
  map_comap_subtype_coe A.measurableSet_coe μ

/-- Pullback of an ambient predicate `p : Ω → Prop` between `A.subMeasure` and `μ.restrict A`. -/
theorem ae_subMeasure_iff_coe {A : SigmaFiniteSets μ} {p : Ω → Prop} :
    (∀ᵐ x ∂A.subMeasure, p x.1) ↔ ∀ᵐ ω ∂μ.restrict (A : Set Ω), p ω :=
  (ae_restrict_iff_subtype A.measurableSet_coe).symm

/-- Equivalence between `A.subMeasure`-almost-everywhere properties on `↥A` and
`μ.restrict A`-almost-everywhere properties on `Ω`. -/
theorem ae_subMeasure_iff {A : SigmaFiniteSets μ} {p : ↥A → Prop} :
    (∀ᵐ x ∂A.subMeasure, p x) ↔ ∀ᵐ ω ∂μ.restrict (A : Set Ω), ∀ hA : ω ∈ A, p ⟨ω, hA⟩ := by
  have heq : ∀ x : ↥A, p x ↔ ∀ hA : x.1 ∈ A, p ⟨x.1, hA⟩ :=
    fun x ↦ ⟨fun hx _ ↦ hx, fun hx ↦ hx x.2⟩
  exact (eventually_congr (ae_of_all A.subMeasure heq)).trans
    (ae_subMeasure_iff_coe (A := A) (p := fun ω ↦ ∀ hA : ω ∈ A, p ⟨ω, hA⟩))

/-- Any property holding `μ`-almost everywhere on `Ω` holds `A.subMeasure`-almost everywhere on
every `A : SigmaFiniteSets μ`. -/
theorem ae_subMeasure_of_ae {p : Ω → Prop} (A : SigmaFiniteSets μ) (hp : ∀ᵐ ω ∂μ, p ω) :
    ∀ᵐ x ∂A.subMeasure, p x.1 :=
  ae_subMeasure_iff_coe.mpr (ae_restrict_of_ae hp)

/-- Restriction of an almost-everywhere property from `B.subMeasure` to `A.subMeasure` when
`A ≤ B`. -/
theorem ae_subMeasure_of_le {A B : SigmaFiniteSets μ} (hAB : A ≤ B) {p : ↥B → Prop}
    (hp : ∀ᵐ y ∂B.subMeasure, p y) :
    ∀ᵐ x ∂A.subMeasure, p ⟨x.1, hAB x.2⟩ := by
  rw [ae_iff, subMeasure_apply] at hp ⊢
  refine measure_mono_null (fun ω hω ↦ ?_) hp
  rcases hω with ⟨x, hx, rfl⟩
  exact ⟨⟨x.1, hAB x.2⟩, hx, rfl⟩

/-- Bochner integration against `A.subMeasure` agrees with set integration over `A` against `μ`. -/
theorem integral_subMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SigmaFiniteSets μ) (f : Ω → E) :
    ∫ x : ↥A, f x.1 ∂A.subMeasure = ∫ ω in (A : Set Ω), f ω ∂μ :=
  integral_subtype_comap A.measurableSet_coe f

end SigmaFiniteSets

end SigmaFiniteSets

/-! ### 2. Measure Germs (`MeasureGerm`) and Slice/Supremum Norms -/

section MeasureGerm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measure germ on `(Ω, μ)` is a family `G = (g_A : A ∈ 𝒮(μ))` of subspace-measurable
extended-real-valued functions `g_A : ↥A → EReal` whose `L∞` essential suprema are uniformly
bounded and which agree almost everywhere on pairwise intersections `A ∩ B`. -/
@[ext]
structure MeasureGerm (μ : Measure Ω) where
  /-- The extended-real-valued function `g_A` on each σ-finite set `A`. -/
  fn : (A : SigmaFiniteSets μ) → ↥A → EReal
  /-- Subspace measurability of `g_A` for every `A : SigmaFiniteSets μ`. -/
  measurable_fn : ∀ A : SigmaFiniteSets μ, Measurable (fn A)
  /-- Uniform finiteness of the essential suprema of `|g_A|` over all `A : SigmaFiniteSets μ`. -/
  iSup_essSup_lt_top :
    (⨆ A : SigmaFiniteSets μ, essSup (fun x : ↥A ↦ (fn A x).abs) A.subMeasure) < ∞
  /-- Pairwise almost-everywhere consistency of `g_A` and `g_B` on `A ⊓ B`. -/
  consistent : ∀ A B : SigmaFiniteSets μ,
    (fun x : ↥(A ⊓ B) ↦ fn A ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).1⟩) =ᵐ[(A ⊓ B).subMeasure]
      (fun x : ↥(A ⊓ B) ↦ fn B ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).2⟩)

namespace MeasureGerm

variable {μ : Measure Ω}

/-- Ambient `μ.restrict (A ∩ B)` formulation of germ consistency. -/
theorem consistent_ae_restrict (G : MeasureGerm μ) (A B : SigmaFiniteSets μ) :
    ∀ᵐ ω ∂μ.restrict ((A : Set Ω) ∩ B),
      ∀ (hA : ω ∈ A) (hB : ω ∈ B), G.fn A ⟨ω, hA⟩ = G.fn B ⟨ω, hB⟩ := by
  have h := SigmaFiniteSets.ae_subMeasure_iff.mp (G.consistent A B)
  rw [SigmaFiniteSets.coe_inf] at h
  exact h.mono fun ω hω hA hB ↦ hω (SigmaFiniteSets.mem_inf.mpr ⟨hA, hB⟩)

/-- If `A ≤ B` in `SigmaFiniteSets μ`, then `G.fn A` agrees `A.subMeasure`-almost everywhere with
the restriction of `G.fn B` to `A`. -/
theorem consistent_of_le (G : MeasureGerm μ) {A B : SigmaFiniteSets μ} (hAB : A ≤ B) :
    G.fn A =ᵐ[A.subMeasure] fun x : ↥A ↦ G.fn B ⟨x.1, hAB x.2⟩ := by
  have h := G.consistent_ae_restrict A B
  rw [inter_eq_self_of_subset_left (SetLike.coe_subset_coe.mpr hAB)] at h
  exact SigmaFiniteSets.ae_subMeasure_iff.mpr (h.mono fun ω hω hA ↦ hω hA (hAB hA))

/-- Extended `ℝ≥0∞`-valued essential supremum norm `‖g_A‖_∞` of slice `A` of a germ `G`. -/
def eSliceNorm (G : MeasureGerm μ) (A : SigmaFiniteSets μ) : ℝ≥0∞ :=
  essSup (fun x : ↥A ↦ (G.fn A x).abs) A.subMeasure

/-- Unfolding equation for `MeasureGerm.eSliceNorm`. -/
theorem eSliceNorm_def (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    G.eSliceNorm A = essSup (fun x : ↥A ↦ (G.fn A x).abs) A.subMeasure :=
  rfl

/-- Extended `ℝ≥0∞`-valued supremum norm `⨆ A, ‖g_A‖_∞` of a germ `G`. -/
def eNorm (G : MeasureGerm μ) : ℝ≥0∞ := ⨆ A : SigmaFiniteSets μ, G.eSliceNorm A

/-- Unfolding equation for `MeasureGerm.eNorm`. -/
theorem eNorm_def (G : MeasureGerm μ) : G.eNorm = ⨆ A : SigmaFiniteSets μ, G.eSliceNorm A := rfl

/-- Real-valued `L∞` norm `(G.eSliceNorm A).toReal` of slice `A` of a germ `G`. -/
def sliceNorm (G : MeasureGerm μ) (A : SigmaFiniteSets μ) : ℝ := (G.eSliceNorm A).toReal

/-- Unfolding equation for `MeasureGerm.sliceNorm`. -/
theorem sliceNorm_def (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    G.sliceNorm A = (G.eSliceNorm A).toReal := rfl

/-- Each extended slice norm `G.eSliceNorm A` is bounded by `G.eNorm`. -/
theorem eSliceNorm_le_eNorm (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    G.eSliceNorm A ≤ G.eNorm := le_iSup G.eSliceNorm A

/-- The extended supremum norm `G.eNorm` of any germ is strictly less than `∞`. -/
theorem eNorm_lt_top (G : MeasureGerm μ) : G.eNorm < ∞ := G.iSup_essSup_lt_top

/-- The extended supremum norm `G.eNorm` of any germ is finite (`≠ ∞`). -/
theorem eNorm_ne_top (G : MeasureGerm μ) : G.eNorm ≠ ∞ := G.eNorm_lt_top.ne

/-- Every extended slice norm `G.eSliceNorm A` of a germ is strictly less than `∞`. -/
theorem eSliceNorm_lt_top (G : MeasureGerm μ) (A : SigmaFiniteSets μ) : G.eSliceNorm A < ∞ :=
  (G.eSliceNorm_le_eNorm A).trans_lt G.eNorm_lt_top

/-- Every extended slice norm `G.eSliceNorm A` of a germ is finite (`≠ ∞`). -/
theorem eSliceNorm_ne_top (G : MeasureGerm μ) (A : SigmaFiniteSets μ) : G.eSliceNorm A ≠ ∞ :=
  (G.eSliceNorm_lt_top A).ne

/-- Every real slice norm `G.sliceNorm A` is nonnegative. -/
theorem sliceNorm_nonneg (G : MeasureGerm μ) (A : SigmaFiniteSets μ) : 0 ≤ G.sliceNorm A :=
  ENNReal.toReal_nonneg

@[simp]
theorem ofReal_sliceNorm (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    ENNReal.ofReal (G.sliceNorm A) = G.eSliceNorm A :=
  ENNReal.ofReal_toReal (G.eSliceNorm_ne_top A)

@[simp]
theorem eSliceNorm_bot (G : MeasureGerm μ) : G.eSliceNorm ⊥ = 0 := by simp [eSliceNorm]

@[simp]
theorem sliceNorm_bot (G : MeasureGerm μ) : G.sliceNorm ⊥ = 0 := by simp [sliceNorm]

/-- Norm `‖G‖ = sup {‖g_A‖_∞ : A ∈ 𝒮(μ)}` on `MeasureGerm μ`. -/
instance instNorm : Norm (MeasureGerm μ) := ⟨fun G ↦ sSup (Set.range G.sliceNorm)⟩

/-- Unfolding equation `‖G‖ = sSup (Set.range G.sliceNorm)` for the norm of a germ. -/
theorem norm_def (G : MeasureGerm μ) : ‖G‖ = sSup (Set.range G.sliceNorm) := rfl

/-- The range of slice norms `{‖g_A‖_∞ : A ∈ 𝒮(μ)}` of any germ `G` is bounded above in `ℝ`. -/
theorem bddAbove_range_sliceNorm (G : MeasureGerm μ) : BddAbove (Set.range G.sliceNorm) :=
  ⟨G.eNorm.toReal, by
    rintro _ ⟨A, rfl⟩
    exact ENNReal.toReal_mono G.eNorm_ne_top (G.eSliceNorm_le_eNorm A)⟩

/-- Every slice norm `G.sliceNorm A` is bounded by `‖G‖`. -/
theorem sliceNorm_le_norm (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    G.sliceNorm A ≤ ‖G‖ :=
  le_csSup G.bddAbove_range_sliceNorm (mem_range_self A)

/-- The real supremum norm `‖G‖` agrees with `G.eNorm.toReal`. -/
theorem norm_eq_eNorm_toReal (G : MeasureGerm μ) : ‖G‖ = G.eNorm.toReal := by
  apply le_antisymm
  · refine csSup_le (range_nonempty G.sliceNorm) ?_
    rintro _ ⟨A, rfl⟩
    exact ENNReal.toReal_mono G.eNorm_ne_top (G.eSliceNorm_le_eNorm A)
  · have h0 : 0 ≤ ‖G‖ := (G.sliceNorm_nonneg ⊥).trans (G.sliceNorm_le_norm ⊥)
    refine ENNReal.toReal_le_of_le_ofReal h0 (iSup_le fun A ↦ ?_)
    rw [← G.ofReal_sliceNorm A]
    exact ENNReal.ofReal_le_ofReal (G.sliceNorm_le_norm A)

/-- The norm of any germ is nonnegative. -/
theorem norm_nonneg (G : MeasureGerm μ) : 0 ≤ ‖G‖ := by
  rw [G.norm_eq_eNorm_toReal]
  exact ENNReal.toReal_nonneg

@[simp]
theorem ofReal_norm (G : MeasureGerm μ) : ENNReal.ofReal ‖G‖ = G.eNorm := by
  rw [G.norm_eq_eNorm_toReal, ENNReal.ofReal_toReal G.eNorm_ne_top]

/-- `‖G‖ ≤ C` if and only if every slice norm `G.sliceNorm A` is bounded by `C` (note `⊥ ∈ 𝒮(μ)`
already forces `0 ≤ C` on both sides). -/
theorem norm_le_iff {G : MeasureGerm μ} {C : ℝ} :
    ‖G‖ ≤ C ↔ ∀ A : SigmaFiniteSets μ, G.sliceNorm A ≤ C := by
  rw [norm_def, csSup_le_iff G.bddAbove_range_sliceNorm (range_nonempty G.sliceNorm),
    forall_mem_range]

/-- For `0 ≤ C`, `‖G‖ ≤ C` if and only if `G.eSliceNorm A ≤ ENNReal.ofReal C` for every `A`. -/
theorem norm_le_iff_eSliceNorm_le {G : MeasureGerm μ} {C : ℝ} (hC : 0 ≤ C) :
    ‖G‖ ≤ C ↔ ∀ A : SigmaFiniteSets μ, G.eSliceNorm A ≤ ENNReal.ofReal C := by
  rw [norm_le_iff]
  refine forall_congr' fun A ↦ ?_
  rw [sliceNorm_def, ← ENNReal.le_ofReal_iff_toReal_le (G.eSliceNorm_ne_top A) hC]

/-- Almost everywhere on `A`, `|G.fn A x|` is bounded by `G.eSliceNorm A`. -/
theorem ae_abs_le_eSliceNorm (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    ∀ᵐ x ∂A.subMeasure, (G.fn A x).abs ≤ G.eSliceNorm A :=
  ENNReal.ae_le_essSup (fun x : ↥A ↦ (G.fn A x).abs)

/-- Almost everywhere on `A`, `|G.fn A x|` is bounded by `G.eNorm`. -/
theorem ae_abs_le_eNorm (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    ∀ᵐ x ∂A.subMeasure, (G.fn A x).abs ≤ G.eNorm :=
  (G.ae_abs_le_eSliceNorm A).mono fun _ hx ↦ hx.trans (G.eSliceNorm_le_eNorm A)

/-- Each slice `G.fn A` is almost everywhere not equal to `⊤`. -/
theorem ae_ne_top (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    ∀ᵐ x ∂A.subMeasure, G.fn A x ≠ ⊤ :=
  (G.ae_abs_le_eSliceNorm A).mono fun _ hx htop ↦
    (G.eSliceNorm_lt_top A).not_ge (by simpa [htop] using hx)

/-- Each slice `G.fn A` is almost everywhere not equal to `⊥`. -/
theorem ae_ne_bot (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    ∀ᵐ x ∂A.subMeasure, G.fn A x ≠ ⊥ :=
  (G.ae_abs_le_eSliceNorm A).mono fun _ hx hbot ↦
    (G.eSliceNorm_lt_top A).not_ge (by simpa [hbot] using hx)

/-- Coercing `(G.fn A x).toReal` back to `EReal` recovers `G.fn A` almost everywhere on `A`. -/
theorem ae_coe_toReal (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    (fun x : ↥A ↦ ((G.fn A x).toReal : EReal)) =ᵐ[A.subMeasure] G.fn A :=
  ((G.ae_ne_top A).and (G.ae_ne_bot A)).mono fun _ ⟨htop, hbot⟩ ↦ EReal.coe_toReal htop hbot

/-- The `eLpNorm · ∞` of the real-valued slice `x ↦ (G.fn A x).toReal` equals `G.eSliceNorm A`. -/
theorem eLpNorm_toReal_eq_eSliceNorm (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    eLpNorm (fun x : ↥A ↦ (G.fn A x).toReal) ∞ A.subMeasure = G.eSliceNorm A := by
  have hm : AEStronglyMeasurable (fun x : ↥A ↦ (G.fn A x).toReal) A.subMeasure :=
    (G.measurable_fn A).ereal_toReal.aestronglyMeasurable
  rw [eLpNorm_exponent_top hm, eLpNormEssSup_eq_essSup_eNorm, eSliceNorm_def]
  refine essSup_congr_ae (((G.ae_ne_top A).and (G.ae_ne_bot A)).mono fun x ⟨htop, hbot⟩ ↦ ?_)
  lift G.fn A x to ℝ using ⟨htop, hbot⟩ with r
  simp [EReal.abs_def, Real.eNorm_eq_ofReal_abs]

/-- For every `A : SigmaFiniteSets μ`, `x ↦ (G.fn A x).toReal` belongs to
`MemLp · ∞ A.subMeasure`. -/
theorem memLp_toReal (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    MemLp (fun x : ↥A ↦ (G.fn A x).toReal) ∞ A.subMeasure := by
  rw [memLp_iff, G.eLpNorm_toReal_eq_eSliceNorm A]
  exact G.eSliceNorm_lt_top A

/-- The `Lp` norm of the `toLp` projection of `(G.fn A ·).toReal` equals `G.sliceNorm A`. -/
theorem norm_toLp_toReal (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    ‖(G.memLp_toReal A).toLp (fun x : ↥A ↦ (G.fn A x).toReal)‖ = G.sliceNorm A := by
  rw [Lp.norm_toLp, G.eLpNorm_toReal_eq_eSliceNorm A, sliceNorm_def]

end MeasureGerm

end MeasureGerm

/-! ### 3. Equivalence `~`, Operations (i)–(iv), and the Quotient Space `LInftyInfty μ` -/

section OperationsAndQuotient

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ereal_abs_add_le (x y : EReal) : (x + y).abs ≤ x.abs + y.abs := by
  cases x with
  | bot => simp
  | top => simp
  | coe a =>
    cases y with
    | bot => simp
    | top => simp
    | coe b =>
      rw [← EReal.coe_add, EReal.abs_def, EReal.abs_def, EReal.abs_def,
        ← ENNReal.ofReal_add (abs_nonneg a) (abs_nonneg b)]
      exact ENNReal.ofReal_le_ofReal (abs_add_le a b)

namespace MeasureGerm

variable {μ : Measure Ω}

/-- Two germs `G` and `H` are equivalent (`G ~ H`) if `G.fn A =ᵐ[A.subMeasure] H.fn A` for every
σ-finite measurable set `A`. -/
def Equiv (G H : MeasureGerm μ) : Prop :=
  ∀ A : SigmaFiniteSets μ, G.fn A =ᵐ[A.subMeasure] H.fn A

/-- Unfolding characterization of `MeasureGerm.Equiv`. -/
theorem equiv_def {G H : MeasureGerm μ} :
    G.Equiv H ↔ ∀ A : SigmaFiniteSets μ, G.fn A =ᵐ[A.subMeasure] H.fn A := Iff.rfl

/-- Reflexivity of `MeasureGerm.Equiv`. -/
theorem Equiv.refl (G : MeasureGerm μ) : G.Equiv G := fun _ ↦ EventuallyEq.rfl

/-- Symmetry of `MeasureGerm.Equiv`. -/
theorem Equiv.symm {G H : MeasureGerm μ} (h : G.Equiv H) : H.Equiv G := fun A ↦ (h A).symm

/-- Transitivity of `MeasureGerm.Equiv`. -/
theorem Equiv.trans {G H K : MeasureGerm μ} (hGH : G.Equiv H) (hHK : H.Equiv K) : G.Equiv K :=
  fun A ↦ (hGH A).trans (hHK A)

/-- Setoid on `MeasureGerm μ` identifying germs that agree almost everywhere on each slice. -/
instance instSetoid : Setoid (MeasureGerm μ) where
  r := MeasureGerm.Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Equivalence `G ≈ H` in `MeasureGerm.instSetoid` coincides with `G.Equiv H`. -/
theorem setoid_equiv_iff {G H : MeasureGerm μ} : (G ≈ H) ↔ G.Equiv H := Iff.rfl

/-- Zero germ `0` with `fn A x = 0` identically. -/
instance instZero : Zero (MeasureGerm μ) where
  zero :=
    { fn := fun _ _ ↦ 0
      measurable_fn := fun _ ↦ measurable_const
      iSup_essSup_lt_top := by
        have h0 : ∀ A : SigmaFiniteSets μ,
            essSup (fun _ : ↥A ↦ (0 : EReal).abs) A.subMeasure = 0 := fun A ↦ by
          rw [show (fun _ : ↥A ↦ (0 : EReal).abs) = fun _ ↦ (⊥ : ℝ≥0∞) from
            funext fun _ ↦ EReal.abs_zero]
          exact essSup_const_bot
        simp_rw [h0, ciSup_const]
        exact ENNReal.zero_lt_top
      consistent := fun _ _ ↦ EventuallyEq.rfl }

@[simp, grind =]
theorem zero_fn (A : SigmaFiniteSets μ) (x : ↥A) : (0 : MeasureGerm μ).fn A x = 0 := rfl

/-- `MeasureGerm μ` is inhabited by `0`. -/
instance instInhabited : Inhabited (MeasureGerm μ) := ⟨0⟩

/-- Pointwise addition of germs: `(G + H).fn A x = G.fn A x + H.fn A x`. -/
instance instAdd : Add (MeasureGerm μ) where
  add G H :=
    { fn := fun A x ↦ G.fn A x + H.fn A x
      measurable_fn := fun A ↦ (G.measurable_fn A).add (H.measurable_fn A)
      iSup_essSup_lt_top := by
        refine lt_of_le_of_lt (iSup_le fun A ↦ ?_)
          (ENNReal.add_lt_top.mpr ⟨G.eNorm_lt_top, H.eNorm_lt_top⟩)
        calc essSup (fun x : ↥A ↦ (G.fn A x + H.fn A x).abs) A.subMeasure
            ≤ essSup (fun x : ↥A ↦ (G.fn A x).abs + (H.fn A x).abs) A.subMeasure :=
              essSup_mono_ae (ae_of_all _ fun x ↦ ereal_abs_add_le _ _)
          _ ≤ G.eSliceNorm A + H.eSliceNorm A := ENNReal.essSup_add_le _ _
          _ ≤ G.eNorm + H.eNorm := add_le_add (G.eSliceNorm_le_eNorm A) (H.eSliceNorm_le_eNorm A)
      consistent := fun A B ↦ (G.consistent A B).add (H.consistent A B) }

@[simp, grind =]
theorem add_fn (G H : MeasureGerm μ) (A : SigmaFiniteSets μ) (x : ↥A) :
    (G + H).fn A x = G.fn A x + H.fn A x := rfl

/-- Pointwise negation of a germ: `(-G).fn A x = -G.fn A x`. -/
instance instNeg : Neg (MeasureGerm μ) where
  neg G :=
    { fn := fun A x ↦ -G.fn A x
      measurable_fn := fun A ↦ continuous_neg.measurable.comp (G.measurable_fn A)
      iSup_essSup_lt_top := by simpa only [EReal.abs_neg] using G.iSup_essSup_lt_top
      consistent := fun A B ↦ (G.consistent A B).fun_comp Neg.neg }

@[simp, grind =]
theorem neg_fn (G : MeasureGerm μ) (A : SigmaFiniteSets μ) (x : ↥A) : (-G).fn A x = -G.fn A x := rfl

/-- Pointwise subtraction of germs: `(G - H).fn A x = G.fn A x - H.fn A x`. -/
instance instSub : Sub (MeasureGerm μ) := ⟨fun G H ↦ G + -H⟩

@[simp, grind =]
theorem sub_fn (G H : MeasureGerm μ) (A : SigmaFiniteSets μ) (x : ↥A) :
    (G - H).fn A x = G.fn A x - H.fn A x := rfl

/-- Real scalar multiplication of a germ: `(c • G).fn A x = (c : EReal) * G.fn A x`. -/
instance instSMulReal : SMul ℝ (MeasureGerm μ) where
  smul c G :=
    { fn := fun A x ↦ (c : EReal) * G.fn A x
      measurable_fn := fun A ↦ measurable_const.mul (G.measurable_fn A)
      iSup_essSup_lt_top := by
        refine lt_of_le_of_lt (iSup_le fun A ↦ ?_)
          (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := |c|)) G.eNorm_lt_top)
        calc essSup (fun x : ↥A ↦ ((c : EReal) * G.fn A x).abs) A.subMeasure
            = essSup (fun x : ↥A ↦ ENNReal.ofReal |c| * (G.fn A x).abs) A.subMeasure := by
              simp only [EReal.abs_mul, EReal.abs_def]
          _ = ENNReal.ofReal |c| * G.eSliceNorm A := ENNReal.essSup_const_mul
          _ ≤ ENNReal.ofReal |c| * G.eNorm := by gcongr; exact G.eSliceNorm_le_eNorm A
      consistent := fun A B ↦ (G.consistent A B).fun_comp ((c : EReal) * ·) }

@[simp, grind =]
theorem smul_fn (c : ℝ) (G : MeasureGerm μ) (A : SigmaFiniteSets μ) (x : ↥A) :
    (c • G).fn A x = (c : EReal) * G.fn A x := rfl

/-- Finite-valued truncation of a germ replacing `G.fn A x` by `((G.fn A x).toReal : EReal)`. -/
def realify (G : MeasureGerm μ) : MeasureGerm μ where
  fn A x := ((G.fn A x).toReal : EReal)
  measurable_fn A := measurable_coe_real_ereal.comp (G.measurable_fn A).ereal_toReal
  iSup_essSup_lt_top := by
    have hcongr : ∀ A : SigmaFiniteSets μ,
        essSup (fun x : ↥A ↦ (((G.fn A x).toReal : EReal)).abs) A.subMeasure = G.eSliceNorm A :=
      fun A ↦ essSup_congr_ae ((G.ae_coe_toReal A).fun_comp EReal.abs)
    simp_rw [hcongr]
    exact G.iSup_essSup_lt_top
  consistent A B := (G.consistent A B).fun_comp fun y ↦ ((y.toReal : ℝ) : EReal)

@[simp, grind =]
theorem realify_fn (G : MeasureGerm μ) (A : SigmaFiniteSets μ) (x : ↥A) :
    G.realify.fn A x = ((G.fn A x).toReal : EReal) := rfl

/-- Every germ `G` is equivalent (`≈`) to its finite-valued truncation `G.realify`. -/
theorem realify_equiv (G : MeasureGerm μ) : G.realify ≈ G := fun A ↦ G.ae_coe_toReal A

/-- Well-definedness of germ addition under `≈`: if `G ≈ G'` and `H ≈ H'`, then
`G + H ≈ G' + H'`. -/
theorem add_equiv_add {G G' H H' : MeasureGerm μ} (hG : G ≈ G') (hH : H ≈ H') :
    G + H ≈ G' + H' := fun A ↦ (hG A).add (hH A)

/-- Well-definedness of scalar multiplication under `≈`: if `G ≈ G'`, then `c • G ≈ c • G'`. -/
theorem smul_equiv_smul (c : ℝ) {G G' : MeasureGerm μ} (hG : G ≈ G') :
    c • G ≈ c • G' := fun A ↦ (hG A).fun_comp ((c : EReal) * ·)

/-- Well-definedness of germ negation under `≈`: if `G ≈ G'`, then `-G ≈ -G'`. -/
theorem neg_equiv_neg {G G' : MeasureGerm μ} (hG : G ≈ G') : -G ≈ -G' :=
  fun A ↦ (hG A).fun_comp Neg.neg

/-- Well-definedness of germ subtraction under `≈`. -/
theorem sub_equiv_sub {G G' H H' : MeasureGerm μ} (hG : G ≈ G') (hH : H ≈ H') :
    G - H ≈ G' - H' := add_equiv_add hG (neg_equiv_neg hH)

@[simp]
theorem eSliceNorm_zero (A : SigmaFiniteSets μ) : (0 : MeasureGerm μ).eSliceNorm A = 0 := by
  rw [eSliceNorm_def, show (fun x : ↥A ↦ ((0 : MeasureGerm μ).fn A x).abs) =
    fun _ ↦ (⊥ : ℝ≥0∞) from funext fun _ ↦ EReal.abs_zero]
  exact essSup_const_bot

@[simp]
theorem eNorm_zero : (0 : MeasureGerm μ).eNorm = 0 := by simp [eNorm]

@[simp]
theorem sliceNorm_zero (A : SigmaFiniteSets μ) : (0 : MeasureGerm μ).sliceNorm A = 0 := by
  simp [sliceNorm]

@[simp]
theorem norm_zero : ‖(0 : MeasureGerm μ)‖ = 0 := by
  rw [norm_eq_eNorm_toReal, eNorm_zero, ENNReal.toReal_zero]

@[simp]
theorem eSliceNorm_neg (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    (-G).eSliceNorm A = G.eSliceNorm A := by simp [eSliceNorm]

@[simp]
theorem eNorm_neg (G : MeasureGerm μ) : (-G).eNorm = G.eNorm := by simp [eNorm]

@[simp]
theorem sliceNorm_neg (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    (-G).sliceNorm A = G.sliceNorm A := by simp [sliceNorm]

@[simp]
theorem norm_neg (G : MeasureGerm μ) : ‖-G‖ = ‖G‖ := by
  rw [norm_eq_eNorm_toReal, norm_eq_eNorm_toReal, eNorm_neg]

/-- Equivalent germs have equal extended slice norms on every `A : SigmaFiniteSets μ`. -/
theorem eSliceNorm_congr_equiv {G H : MeasureGerm μ} (h : G ≈ H) (A : SigmaFiniteSets μ) :
    G.eSliceNorm A = H.eSliceNorm A :=
  essSup_congr_ae ((h A).fun_comp EReal.abs)

/-- Equivalent germs have equal norm: `G ≈ H → ‖G‖ = ‖H‖`. -/
theorem norm_congr_equiv {G H : MeasureGerm μ} (h : G ≈ H) : ‖G‖ = ‖H‖ := by
  simp only [norm_eq_eNorm_toReal, eNorm_def, eSliceNorm_congr_equiv h]

/-- A germ `G` has norm zero if and only if `G ≈ 0`. -/
theorem norm_eq_zero_iff_equiv_zero {G : MeasureGerm μ} : ‖G‖ = 0 ↔ G ≈ 0 := by
  constructor
  · intro h0 A
    have hsl : G.sliceNorm A = 0 :=
      le_antisymm ((G.sliceNorm_le_norm A).trans h0.le) (G.sliceNorm_nonneg A)
    have hesl : G.eSliceNorm A = 0 := by
      rcases ENNReal.toReal_eq_zero_iff (G.eSliceNorm A) |>.mp hsl with he | htop
      · exact he
      · exact absurd htop (G.eSliceNorm_ne_top A)
    have hae : (fun x : ↥A ↦ (G.fn A x).abs) =ᵐ[A.subMeasure] 0 :=
      ENNReal.essSup_eq_zero_iff.mp hesl
    exact hae.mono fun _ hx ↦ EReal.abs_eq_zero_iff.mp hx
  · intro h
    rw [norm_congr_equiv h, norm_zero]

/-- Triangle inequality `‖G + H‖ ≤ ‖G‖ + ‖H‖` on `MeasureGerm μ`. -/
theorem norm_add_le (G H : MeasureGerm μ) : ‖G + H‖ ≤ ‖G‖ + ‖H‖ := by
  have hle : (G + H).eNorm ≤ G.eNorm + H.eNorm := by
    refine iSup_le fun A ↦ ?_
    calc (G + H).eSliceNorm A
        ≤ essSup (fun x : ↥A ↦ (G.fn A x).abs + (H.fn A x).abs) A.subMeasure :=
          essSup_mono_ae (ae_of_all _ fun x ↦ ereal_abs_add_le _ _)
      _ ≤ G.eSliceNorm A + H.eSliceNorm A := ENNReal.essSup_add_le _ _
      _ ≤ G.eNorm + H.eNorm := add_le_add (G.eSliceNorm_le_eNorm A) (H.eSliceNorm_le_eNorm A)
  rw [norm_eq_eNorm_toReal, G.norm_eq_eNorm_toReal, H.norm_eq_eNorm_toReal,
    ← ENNReal.toReal_add G.eNorm_ne_top H.eNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨G.eNorm_ne_top, H.eNorm_ne_top⟩) hle

/-- Scaling a germ by `c : ℝ` multiplies each extended slice norm by `ENNReal.ofReal |c|`. -/
theorem eSliceNorm_smul (c : ℝ) (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    (c • G).eSliceNorm A = ENNReal.ofReal |c| * G.eSliceNorm A := by
  simp only [eSliceNorm_def, smul_fn, EReal.abs_mul, EReal.abs_def, ENNReal.essSup_const_mul]

/-- Scaling a germ by `c : ℝ` multiplies its extended supremum norm by `ENNReal.ofReal |c|`. -/
theorem eNorm_smul (c : ℝ) (G : MeasureGerm μ) :
    (c • G).eNorm = ENNReal.ofReal |c| * G.eNorm := by
  simp only [eNorm_def, eSliceNorm_smul, ENNReal.mul_iSup]

/-- Absolute homogeneity `‖c • G‖ = |c| * ‖G‖` of the germ norm. -/
theorem norm_smul (c : ℝ) (G : MeasureGerm μ) : ‖c • G‖ = |c| * ‖G‖ := by
  rw [norm_eq_eNorm_toReal, eNorm_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), ← G.norm_eq_eNorm_toReal]

/-- Almost-everywhere additive-inverse law `-G + G ≈ 0` for germs (using almost-everywhere
finiteness of `G.fn A`). -/
theorem neg_add_equiv_zero (G : MeasureGerm μ) : -G + G ≈ 0 := fun A ↦
  ((G.ae_ne_top A).and (G.ae_ne_bot A)).mono fun x ⟨htop, hbot⟩ ↦ by
    simp only [add_fn, neg_fn, zero_fn]
    lift G.fn A x to ℝ using ⟨htop, hbot⟩ with r
    rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]

/-- Almost-everywhere distributivity `c • (G + H) ≈ c • G + c • H` for germs. -/
theorem smul_add_equiv (c : ℝ) (G H : MeasureGerm μ) :
    c • (G + H) ≈ c • G + c • H := fun A ↦
  (((G.ae_ne_top A).and (G.ae_ne_bot A)).and
    ((H.ae_ne_top A).and (H.ae_ne_bot A))).mono fun x ⟨⟨hGt, hGb⟩, ⟨hHt, hHb⟩⟩ ↦ by
    simp only [smul_fn, add_fn]
    lift G.fn A x to ℝ using ⟨hGt, hGb⟩ with r
    lift H.fn A x to ℝ using ⟨hHt, hHb⟩ with s
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      mul_add]

/-- Almost-everywhere scalar-addition distributivity `(a + b) • G ≈ a • G + b • G` for germs. -/
theorem add_smul_equiv (a b : ℝ) (G : MeasureGerm μ) :
    (a + b) • G ≈ a • G + b • G := fun A ↦
  ((G.ae_ne_top A).and (G.ae_ne_bot A)).mono fun x ⟨htop, hbot⟩ ↦ by
    simp only [smul_fn, add_fn]
    lift G.fn A x to ℝ using ⟨htop, hbot⟩ with r
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, add_mul]

end MeasureGerm

/-- The quotient space `L_{∞,∞}(μ)` of almost-everywhere equivalence classes of measure germs on
`(Ω, μ)`. -/
def LInftyInfty (μ : Measure Ω) : Type _ :=
  Quotient (MeasureGerm.instSetoid (μ := μ))

namespace LInftyInfty

variable {μ : Measure Ω}

/-- Quotient projection sending a `MeasureGerm μ` to its equivalence class in `LInftyInfty μ`. -/
def mk (G : MeasureGerm μ) : LInftyInfty μ := Quotient.mk'' G

/-- Surjective induction principle for `LInftyInfty μ`. -/
@[elab_as_elim]
theorem ind {motive : LInftyInfty μ → Prop} (h : ∀ G : MeasureGerm μ, motive (mk G))
    (x : LInftyInfty μ) : motive x := Quotient.inductionOn' x h

/-- Binary surjective induction principle for `LInftyInfty μ`. -/
@[elab_as_elim]
theorem ind₂ {motive : LInftyInfty μ → LInftyInfty μ → Prop}
    (h : ∀ G H : MeasureGerm μ, motive (mk G) (mk H))
    (x y : LInftyInfty μ) : motive x y := Quotient.inductionOn₂' x y h

/-- Ternary surjective induction principle for `LInftyInfty μ`. -/
@[elab_as_elim]
theorem ind₃ {motive : LInftyInfty μ → LInftyInfty μ → LInftyInfty μ → Prop}
    (h : ∀ G H K : MeasureGerm μ, motive (mk G) (mk H) (mk K))
    (x y z : LInftyInfty μ) : motive x y z := Quotient.inductionOn₃' x y z h

/-- Soundness of quotient projection `LInftyInfty.mk` with respect to `≈`. -/
theorem sound {G H : MeasureGerm μ} (h : G ≈ H) : mk G = mk H := Quotient.sound' h

@[simp, grind =]
theorem mk_eq_mk_iff {G H : MeasureGerm μ} : mk G = mk H ↔ G ≈ H := Quotient.eq''

/-- Zero element of `LInftyInfty μ`. -/
instance instZero : Zero (LInftyInfty μ) := ⟨mk 0⟩

@[simp, grind =]
theorem mk_zero : (mk 0 : LInftyInfty μ) = 0 := rfl

@[simp, grind =]
theorem mk_eq_zero_iff {G : MeasureGerm μ} : mk G = 0 ↔ G ≈ 0 := by rw [← mk_zero, mk_eq_mk_iff]

/-- Addition on `LInftyInfty μ` induced by germ addition. -/
instance instAdd : Add (LInftyInfty μ) where
  add := Quotient.map₂' (· + ·) fun _ _ hG _ _ hH ↦ MeasureGerm.add_equiv_add hG hH

@[simp, grind =]
theorem mk_add (G H : MeasureGerm μ) : mk (G + H) = mk G + mk H := rfl

/-- Negation on `LInftyInfty μ` induced by germ negation. -/
instance instNeg : Neg (LInftyInfty μ) where
  neg := Quotient.map' (- ·) fun _ _ hG ↦ MeasureGerm.neg_equiv_neg hG

@[simp, grind =]
theorem mk_neg (G : MeasureGerm μ) : mk (-G) = -mk G := rfl

/-- Subtraction on `LInftyInfty μ` induced by germ subtraction. -/
instance instSub : Sub (LInftyInfty μ) where
  sub := Quotient.map₂' (· - ·) fun _ _ hG _ _ hH ↦ MeasureGerm.sub_equiv_sub hG hH

@[simp, grind =]
theorem mk_sub (G H : MeasureGerm μ) : mk (G - H) = mk G - mk H := rfl

/-- Additive commutative group structure on `LInftyInfty μ`. -/
instance instAddCommGroup : AddCommGroup (LInftyInfty μ) where
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg := ind₂ fun _ _ ↦ rfl
  add_assoc := ind₃ fun _ _ _ ↦ by
    rw [← mk_add, ← mk_add, ← mk_add, ← mk_add]
    exact sound fun _ ↦ ae_of_all _ fun _ ↦ add_assoc ..
  zero_add := ind fun _ ↦ by
    rw [← mk_zero, ← mk_add]; exact sound fun _ ↦ ae_of_all _ fun _ ↦ zero_add _
  add_zero := ind fun _ ↦ by
    rw [← mk_zero, ← mk_add]; exact sound fun _ ↦ ae_of_all _ fun _ ↦ add_zero _
  neg_add_cancel := ind fun G ↦ by
    rw [← mk_neg, ← mk_add, ← mk_zero]; exact sound (MeasureGerm.neg_add_equiv_zero G)
  add_comm := ind₂ fun _ _ ↦ by
    rw [← mk_add, ← mk_add]; exact sound fun _ ↦ ae_of_all _ fun _ ↦ add_comm ..

/-- Norm on `LInftyInfty μ` lifted from `MeasureGerm μ`. -/
instance instNorm : Norm (LInftyInfty μ) where
  norm x := Quotient.liftOn' x norm fun _ _ h ↦ MeasureGerm.norm_congr_equiv h

@[simp, grind =]
theorem norm_mk (G : MeasureGerm μ) : ‖mk G‖ = ‖G‖ := rfl

/-- Normed additive commutative group structure on `LInftyInfty μ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (LInftyInfty μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by rw [← mk_zero, norm_mk, MeasureGerm.norm_zero]
      add_le' := ind₂ fun G H ↦ by
        rw [← mk_add, norm_mk, norm_mk, norm_mk]; exact MeasureGerm.norm_add_le G H
      neg' := ind fun G ↦ by rw [← mk_neg, norm_mk, norm_mk, MeasureGerm.norm_neg]
      eq_zero_of_map_eq_zero' := ind fun _ h0 ↦
        mk_eq_zero_iff.mpr (MeasureGerm.norm_eq_zero_iff_equiv_zero.mp h0) }

/-- Real scalar multiplication on `LInftyInfty μ`. -/
instance instSMulReal : SMul ℝ (LInftyInfty μ) where
  smul c := Quotient.map' (c • ·) fun _ _ hG ↦ MeasureGerm.smul_equiv_smul c hG

@[simp, grind =]
theorem mk_smul (c : ℝ) (G : MeasureGerm μ) : mk (c • G) = c • mk G := rfl

/-- Real normed vector space structure on `LInftyInfty μ`. -/
instance instNormedSpace : NormedSpace ℝ (LInftyInfty μ) where
  one_smul := ind fun G ↦ by
    rw [← mk_smul]
    exact sound fun A ↦ ae_of_all _ fun w ↦ by simp
  mul_smul a b := ind fun G ↦ by
    rw [← mk_smul, ← mk_smul, ← mk_smul]
    exact sound fun A ↦ ae_of_all _ fun w ↦ by
      simp only [MeasureGerm.smul_fn, EReal.coe_mul, mul_assoc]
  smul_zero a := by
    rw [← mk_zero, ← mk_smul]
    exact sound fun A ↦ ae_of_all _ fun _ ↦ mul_zero (a : EReal)
  smul_add a := ind₂ fun G H ↦ by
    rw [← mk_add, ← mk_smul, ← mk_smul, ← mk_smul, ← mk_add]
    exact sound (MeasureGerm.smul_add_equiv a G H)
  add_smul a b := ind fun G ↦ by
    rw [← mk_smul, ← mk_smul, ← mk_smul, ← mk_add]
    exact sound (MeasureGerm.add_smul_equiv a b G)
  zero_smul := ind fun G ↦ by
    rw [← mk_smul, ← mk_zero]
    exact sound fun A ↦ ae_of_all _ fun w ↦ by simp
  norm_smul_le a := ind fun G ↦ by
    rw [← mk_smul, norm_mk, norm_mk, MeasureGerm.norm_smul, Real.norm_eq_abs]

/-! ### Continuous Linear Slice Contraction `toLpSlice` and Assembly `ofConsistentLp` -/

/-- Continuous linear contraction projecting `x : LInftyInfty μ` to its `L∞` slice on
`A : SigmaFiniteSets μ`. -/
def toLpSlice (A : SigmaFiniteSets μ) : LInftyInfty μ →L[ℝ] Lp ℝ ∞ A.subMeasure :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ Quotient.liftOn' x
        (fun G ↦ (G.memLp_toReal A).toLp (fun z : ↥A ↦ (G.fn A z).toReal))
        fun G H hGH ↦ MemLp.toLp_congr (G.memLp_toReal A) (H.memLp_toReal A)
          ((hGH A).fun_comp EReal.toReal)
      map_add' := ind₂ fun G H ↦ by
        rw [← mk_add]
        change (((G + H).memLp_toReal A).toLp _) =
          (G.memLp_toReal A).toLp _ + (H.memLp_toReal A).toLp _
        rw [← MemLp.toLp_add (G.memLp_toReal A) (H.memLp_toReal A)]
        refine MemLp.toLp_congr _ _ ?_
        exact (((G.ae_ne_top A).and (G.ae_ne_bot A)).and
          ((H.ae_ne_top A).and (H.ae_ne_bot A))).mono fun z ⟨⟨hGt, hGb⟩, ⟨hHt, hHb⟩⟩ ↦
          EReal.toReal_add hGt hGb hHt hHb
      map_smul' := fun c ↦ ind fun G ↦ by
        rw [← mk_smul]
        change (((c • G).memLp_toReal A).toLp _) = c • (G.memLp_toReal A).toLp _
        rw [← MemLp.toLp_const_smul c (G.memLp_toReal A)]
        refine MemLp.toLp_congr _ _ ?_
        exact ((G.ae_ne_top A).and (G.ae_ne_bot A)).mono fun z ⟨htop, hbot⟩ ↦ by
          dsimp only [Pi.smul_apply, MeasureGerm.smul_fn, smul_eq_mul]
          lift G.fn A z to ℝ using ⟨htop, hbot⟩ with r
          rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe] }
    1
    (ind fun G ↦ by
      change ‖(G.memLp_toReal A).toLp (fun z : ↥A ↦ (G.fn A z).toReal)‖ ≤ 1 * ‖mk G‖
      rw [one_mul, norm_mk, G.norm_toLp_toReal A]
      exact G.sliceNorm_le_norm A)

@[simp, grind =]
theorem toLpSlice_mk (A : SigmaFiniteSets μ) (G : MeasureGerm μ) :
    toLpSlice A (mk G) = (G.memLp_toReal A).toLp (fun x : ↥A ↦ (G.fn A x).toReal) := rfl

/-- Each slice projection `toLpSlice A` is norm-nonincreasing (`‖toLpSlice A x‖ ≤ ‖x‖`). -/
theorem norm_toLpSlice_apply_le (A : SigmaFiniteSets μ) (x : LInftyInfty μ) :
    ‖toLpSlice A x‖ ≤ ‖x‖ :=
  ind (fun G ↦ by rw [toLpSlice_mk, norm_mk, G.norm_toLp_toReal A]; exact G.sliceNorm_le_norm A) x

/-- Elements of `LInftyInfty μ` are uniquely determined by their `L∞` slices across all
`A : SigmaFiniteSets μ`. -/
theorem ext_toLpSlice {x y : LInftyInfty μ}
    (h : ∀ A : SigmaFiniteSets μ, toLpSlice A x = toLpSlice A y) : x = y := by
  induction x using ind with | h G =>
  induction y using ind with | h H =>
  rw [mk_eq_mk_iff]
  intro A
  have hreal : (fun z : ↥A ↦ (G.fn A z).toReal) =ᵐ[A.subMeasure]
      (fun z : ↥A ↦ (H.fn A z).toReal) :=
    (MemLp.toLp_eq_toLp_iff (G.memLp_toReal A) (H.memLp_toReal A)).mp (h A)
  exact (G.ae_coe_toReal A).symm.trans
    ((hreal.fun_comp ((↑) : ℝ → EReal)).trans (H.ae_coe_toReal A))

/-- The norm on `LInftyInfty μ` is the supremum of `‖toLpSlice A x‖` over all
`A : SigmaFiniteSets μ`. -/
theorem norm_eq_sSup_toLpSlice (x : LInftyInfty μ) :
    ‖x‖ = sSup (Set.range fun A : SigmaFiniteSets μ ↦ ‖toLpSlice A x‖) :=
  ind (fun _ ↦ by
    simp only [norm_mk, toLpSlice_mk, MeasureGerm.norm_toLp_toReal, MeasureGerm.norm_def]) x

end LInftyInfty

namespace MeasureGerm

variable {μ : Measure Ω}

/-- Construct a `MeasureGerm μ` from any consistent, uniformly norm-bounded family of `L∞` slices
`u : (A : SigmaFiniteSets μ) → Lp ℝ ∞ A.subMeasure`. -/
def ofConsistentLp (u : (A : SigmaFiniteSets μ) → Lp ℝ ∞ A.subMeasure)
    (hbound : ∃ C : ℝ, ∀ A : SigmaFiniteSets μ, ‖u A‖ ≤ C)
    (hcons : ∀ A B : SigmaFiniteSets μ,
      (fun x : ↥(A ⊓ B) ↦ u A ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).1⟩) =ᵐ[(A ⊓ B).subMeasure]
        (fun x : ↥(A ⊓ B) ↦ u B ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).2⟩)) :
    MeasureGerm μ where
  fn A x := ((u A x : ℝ) : EReal)
  measurable_fn A := measurable_coe_real_ereal.comp (Lp.stronglyMeasurable (u A)).measurable
  iSup_essSup_lt_top := by
    obtain ⟨C, hC⟩ := hbound
    refine lt_of_le_of_lt (iSup_le fun A ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    have heq : essSup (fun x : ↥A ↦ ((u A x : ℝ) : EReal).abs) A.subMeasure =
        eLpNorm (u A) ∞ A.subMeasure := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (u A)), eLpNormEssSup_eq_essSup_eNorm]
      congr 1 with x
      simp [EReal.abs_def, Real.eNorm_eq_ofReal_abs]
    rw [heq, ← Lp.eNorm_def, ← _root_.ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC A)
  consistent A B := (hcons A B).fun_comp ((↑) : ℝ → EReal)

@[simp, grind =]
theorem ofConsistentLp_fn (u : (A : SigmaFiniteSets μ) → Lp ℝ ∞ A.subMeasure)
    (hbound : ∃ C : ℝ, ∀ A : SigmaFiniteSets μ, ‖u A‖ ≤ C)
    (hcons : ∀ A B : SigmaFiniteSets μ,
      (fun x : ↥(A ⊓ B) ↦ u A ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).1⟩) =ᵐ[(A ⊓ B).subMeasure]
        (fun x : ↥(A ⊓ B) ↦ u B ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).2⟩))
    (A : SigmaFiniteSets μ) (x : ↥A) :
    (ofConsistentLp u hbound hcons).fn A x = ((u A x : ℝ) : EReal) := rfl

/-- Applying `LInftyInfty.toLpSlice A` to the quotient class of `ofConsistentLp u hbound hcons`
recovers `u A`. -/
@[grind =]
theorem toLpSlice_mk_ofConsistentLp (u : (A : SigmaFiniteSets μ) → Lp ℝ ∞ A.subMeasure)
    (hbound : ∃ C : ℝ, ∀ A : SigmaFiniteSets μ, ‖u A‖ ≤ C)
    (hcons : ∀ A B : SigmaFiniteSets μ,
      (fun x : ↥(A ⊓ B) ↦ u A ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).1⟩) =ᵐ[(A ⊓ B).subMeasure]
        (fun x : ↥(A ⊓ B) ↦ u B ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).2⟩))
    (A : SigmaFiniteSets μ) :
    LInftyInfty.toLpSlice A (LInftyInfty.mk (ofConsistentLp u hbound hcons)) = u A := by
  rw [LInftyInfty.toLpSlice_mk]
  exact (MemLp.toLp_congr _ (Lp.memLp (u A))
    (ae_of_all _ fun x ↦ EReal.toReal_coe (u A x))).trans (Lp.toLp_coeFn (u A) (Lp.memLp (u A)))

@[simp]
theorem sliceNorm_ofConsistentLp (u : (A : SigmaFiniteSets μ) → Lp ℝ ∞ A.subMeasure)
    (hbound : ∃ C : ℝ, ∀ A : SigmaFiniteSets μ, ‖u A‖ ≤ C)
    (hcons : ∀ A B : SigmaFiniteSets μ,
      (fun x : ↥(A ⊓ B) ↦ u A ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).1⟩) =ᵐ[(A ⊓ B).subMeasure]
        (fun x : ↥(A ⊓ B) ↦ u B ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).2⟩))
    (A : SigmaFiniteSets μ) :
    (ofConsistentLp u hbound hcons).sliceNorm A = ‖u A‖ := by
  rw [← norm_toLp_toReal, ← LInftyInfty.toLpSlice_mk, toLpSlice_mk_ofConsistentLp u hbound hcons A]

end MeasureGerm

end OperationsAndQuotient

/-! ### 4. Representability by a Single Measurable Function and `ofLpTop` -/

section Representability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace MeasureGerm

/-- A germ `G` is represented by a global extended-real-valued function `g : Ω → EReal` if `g` is
measurable and agrees `A.subMeasure`-almost everywhere with `G.fn A` on every `A ∈ 𝒮(μ)`. -/
def IsRepresentedBy (G : MeasureGerm μ) (g : Ω → EReal) : Prop :=
  Measurable g ∧ ∀ A : SigmaFiniteSets μ, (fun x : ↥A ↦ g x.1) =ᵐ[A.subMeasure] G.fn A

/-- Unfolding characterization of `MeasureGerm.IsRepresentedBy`. -/
theorem isRepresentedBy_def {G : MeasureGerm μ} {g : Ω → EReal} :
    G.IsRepresentedBy g ↔
      Measurable g ∧ ∀ A : SigmaFiniteSets μ, (fun x : ↥A ↦ g x.1) =ᵐ[A.subMeasure] G.fn A :=
  Iff.rfl

/-- A germ `G` is representable if there exists a single measurable function `g : Ω → EReal`
representing `G` on every σ-finite set `A`. -/
def IsRepresentable (G : MeasureGerm μ) : Prop :=
  ∃ g : Ω → EReal, G.IsRepresentedBy g

/-- Unfolding characterization of `MeasureGerm.IsRepresentable`. -/
theorem isRepresentable_def {G : MeasureGerm μ} :
    G.IsRepresentable ↔ ∃ g : Ω → EReal, G.IsRepresentedBy g :=
  Iff.rfl

/-- `IsRepresentedBy` is invariant under germ equivalence `≈`. -/
theorem isRepresentedBy_congr_equiv {G H : MeasureGerm μ} {g : Ω → EReal} (hGH : G ≈ H) :
    G.IsRepresentedBy g ↔ H.IsRepresentedBy g :=
  and_congr_right' <| forall_congr' fun A ↦
    ⟨fun h ↦ h.trans (hGH A), fun h ↦ h.trans (hGH A).symm⟩

/-- `IsRepresentable` is invariant under germ equivalence `≈`. -/
theorem isRepresentable_congr_equiv {G H : MeasureGerm μ} (hGH : G ≈ H) :
    G.IsRepresentable ↔ H.IsRepresentable :=
  exists_congr fun _ ↦ isRepresentedBy_congr_equiv hGH

/-- A germ `G` is representable by a measurable extended-real-valued function if and only if it is
representable by a measurable real-valued function `g : Ω → ℝ`. -/
theorem isRepresentable_iff_exists_real {G : MeasureGerm μ} :
    G.IsRepresentable ↔
      ∃ g : Ω → ℝ, Measurable g ∧
        ∀ A : SigmaFiniteSets μ, (fun x : ↥A ↦ (g x.1 : EReal)) =ᵐ[A.subMeasure] G.fn A := by
  constructor
  · rintro ⟨g, hgm, hgae⟩
    refine ⟨fun ω ↦ (g ω).toReal, hgm.ereal_toReal, fun A ↦ ?_⟩
    exact ((hgae A).fun_comp fun y : EReal ↦ ((y.toReal : ℝ) : EReal)).trans (G.ae_coe_toReal A)
  · rintro ⟨g, hgm, hgae⟩
    exact ⟨fun ω ↦ (g ω : EReal), measurable_coe_real_ereal.comp hgm, hgae⟩

/-- On a `SigmaFinite` measure space, every `MeasureGerm μ` is representable by a single
measurable function on `Ω`. -/
theorem isRepresentable_of_sigmaFinite [SigmaFinite μ] (G : MeasureGerm μ) :
    G.IsRepresentable := by
  let U : SigmaFiniteSets μ := SigmaFiniteSets.univ
  have hle : ∀ A : SigmaFiniteSets μ, A ≤ U := fun _ _ _ ↦ SigmaFiniteSets.mem_univ _
  refine ⟨fun ω ↦ G.fn U ⟨ω, SigmaFiniteSets.mem_univ ω⟩,
    (G.measurable_fn U).comp (measurable_id.subtype_mk), fun A ↦ ?_⟩
  exact (G.consistent_of_le (hle A)).symm

/-- Canonical `MeasureGerm μ` induced by a global `L∞` function `g : Lp ℝ ∞ μ`. -/
def ofLpTop (g : Lp ℝ ∞ μ) : MeasureGerm μ where
  fn _ x := ((g x.1 : ℝ) : EReal)
  measurable_fn _ :=
    measurable_coe_real_ereal.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_subtype_coe)
  iSup_essSup_lt_top := by
    refine lt_of_le_of_lt (iSup_le fun A ↦ ?_) (Lp.memLp g).eLpNorm_lt_top
    have hae_ambient : ∀ᵐ ω ∂μ, ‖g ω‖ₑ ≤ eLpNorm g ∞ μ := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g), eLpNormEssSup_eq_essSup_eNorm]
      exact ENNReal.ae_le_essSup _
    have hae : ∀ᵐ x ∂A.subMeasure, ((g x.1 : ℝ) : EReal).abs ≤ eLpNorm g ∞ μ :=
      (A.ae_subMeasure_of_ae hae_ambient).mono fun x hx ↦ by
        simpa [EReal.abs_def, Real.eNorm_eq_ofReal_abs] using hx
    exact essSup_le_of_ae_le _ hae
  consistent _ _ := EventuallyEq.rfl

@[simp, grind =]
theorem ofLpTop_fn (g : Lp ℝ ∞ μ) (A : SigmaFiniteSets μ) (x : ↥A) :
    (ofLpTop g).fn A x = ((g x.1 : ℝ) : EReal) :=
  rfl

/-- The germ norm of `ofLpTop g` is at most `‖g‖`. -/
theorem norm_ofLpTop_le (g : Lp ℝ ∞ μ) : ‖ofLpTop g‖ ≤ ‖g‖ := by
  rw [norm_le_iff_eSliceNorm_le (_root_.norm_nonneg g)]
  intro A
  have hae_ambient : ∀ᵐ ω ∂μ, ‖g ω‖ₑ ≤ ENNReal.ofReal ‖g‖ := by
    have h1 : ∀ᵐ ω ∂μ, ‖g ω‖ₑ ≤ eLpNorm g ∞ μ := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g), eLpNormEssSup_eq_essSup_eNorm]
      exact ENNReal.ae_le_essSup _
    refine h1.mono fun ω hω ↦ hω.trans ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp g).eLpNorm_ne_top]
  exact essSup_le_of_ae_le _ ((A.ae_subMeasure_of_ae hae_ambient).mono fun x hx ↦ by
    simpa [EReal.abs_def, Real.eNorm_eq_ofReal_abs] using hx)

/-- Every germ of the form `MeasureGerm.ofLpTop g` is representable. -/
theorem isRepresentable_ofLpTop (g : Lp ℝ ∞ μ) : (ofLpTop g).IsRepresentable :=
  ⟨fun ω ↦ ((g ω : ℝ) : EReal),
    measurable_coe_real_ereal.comp (Lp.stronglyMeasurable g).measurable,
    fun _ ↦ EventuallyEq.rfl⟩

end MeasureGerm

namespace LInftyInfty

/-- A germ class `x : LInftyInfty μ` is represented by `g : Ω → EReal` if any (equivalently, every)
representative germ of `x` is represented by `g`. -/
def IsRepresentedBy (x : LInftyInfty μ) (g : Ω → EReal) : Prop :=
  Quotient.liftOn' x (fun G ↦ G.IsRepresentedBy g) fun _ _ h ↦
    propext (MeasureGerm.isRepresentedBy_congr_equiv h)

@[simp, grind =]
theorem isRepresentedBy_mk {G : MeasureGerm μ} {g : Ω → EReal} :
    (mk G).IsRepresentedBy g ↔ G.IsRepresentedBy g :=
  Iff.rfl

/-- A germ class `x : LInftyInfty μ` is representable if it admits a global measurable
representing function `g : Ω → EReal`. -/
def IsRepresentable (x : LInftyInfty μ) : Prop :=
  Quotient.liftOn' x MeasureGerm.IsRepresentable fun _ _ h ↦
    propext (MeasureGerm.isRepresentable_congr_equiv h)

@[simp, grind =]
theorem isRepresentable_mk {G : MeasureGerm μ} :
    (mk G).IsRepresentable ↔ G.IsRepresentable :=
  Iff.rfl

/-- `x.IsRepresentable` holds if and only if there exists `g : Ω → EReal` with
`x.IsRepresentedBy g`. -/
theorem isRepresentable_iff_exists {x : LInftyInfty μ} :
    x.IsRepresentable ↔ ∃ g : Ω → EReal, x.IsRepresentedBy g :=
  ind (fun _ ↦ Iff.rfl) x

/-- Real-function characterization of representability for `x : LInftyInfty μ`. -/
theorem isRepresentable_iff_exists_real {x : LInftyInfty μ} :
    x.IsRepresentable ↔
      ∃ g : Ω → ℝ, Measurable g ∧ x.IsRepresentedBy fun ω ↦ (g ω : EReal) := by
  induction x using ind with | h G =>
  rw [isRepresentable_mk, MeasureGerm.isRepresentable_iff_exists_real]
  exact ⟨fun ⟨g, hgm, hgae⟩ ↦ ⟨g, hgm, measurable_coe_real_ereal.comp hgm, hgae⟩,
    fun ⟨g, hgm, _, hgae⟩ ↦ ⟨g, hgm, hgae⟩⟩

/-- On a `SigmaFinite` measure space, every `x : LInftyInfty μ` is representable. -/
theorem isRepresentable_of_sigmaFinite [SigmaFinite μ] (x : LInftyInfty μ) :
    x.IsRepresentable :=
  ind MeasureGerm.isRepresentable_of_sigmaFinite x

/-- Continuous linear contractive map `Lp ℝ ∞ μ →L[ℝ] LInftyInfty μ` sending a global `L∞`
function to its induced measure-germ class. -/
def ofLpTop : Lp ℝ ∞ μ →L[ℝ] LInftyInfty μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ mk (MeasureGerm.ofLpTop g)
      map_add' := fun g₁ g₂ ↦ by
        rw [← mk_add, mk_eq_mk_iff]
        intro A
        exact (A.ae_subMeasure_of_ae (Lp.coeFn_add g₁ g₂)).mono fun x hx ↦ by
          simp only [MeasureGerm.ofLpTop_fn, MeasureGerm.add_fn]
          rw [hx, Pi.add_apply, EReal.coe_add]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← mk_smul, mk_eq_mk_iff]
        intro A
        exact (A.ae_subMeasure_of_ae (Lp.coeFn_smul c g)).mono fun x hx ↦ by
          simp only [MeasureGerm.ofLpTop_fn, MeasureGerm.smul_fn]
          rw [hx, Pi.smul_apply, smul_eq_mul, EReal.coe_mul] }
    1
    fun g ↦ by
      change ‖mk (MeasureGerm.ofLpTop g)‖ ≤ 1 * ‖g‖
      rw [one_mul, norm_mk]
      exact MeasureGerm.norm_ofLpTop_le g

/-- Unfolding equation for `LInftyInfty.ofLpTop`. -/
theorem ofLpTop_eq_mk (g : Lp ℝ ∞ μ) : ofLpTop g = mk (MeasureGerm.ofLpTop g) := rfl

/-- `LInftyInfty.ofLpTop` is norm-nonincreasing: `‖ofLpTop g‖ ≤ ‖g‖`. -/
theorem norm_ofLpTop_le (g : Lp ℝ ∞ μ) : ‖ofLpTop g‖ ≤ ‖g‖ :=
  MeasureGerm.norm_ofLpTop_le g

/-- Every element in the image of `LInftyInfty.ofLpTop` is representable by a single measurable
function on `Ω`. -/
theorem isRepresentable_ofLpTop (g : Lp ℝ ∞ μ) : (ofLpTop g).IsRepresentable :=
  MeasureGerm.isRepresentable_ofLpTop g

end LInftyInfty

end Representability

end Papers.arxiv_2405_20360
