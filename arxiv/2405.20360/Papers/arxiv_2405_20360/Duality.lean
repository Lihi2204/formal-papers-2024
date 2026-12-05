module

public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Papers.arxiv_2405_20360.Germ

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Completeness of $L_{\infty\infty}$ and the Isometric Dual of $L_1$

This module establishes the completeness of the measure-germ space $L_{\infty\infty}(\mu)$ and
constructs the canonical linear isometric isomorphism between $L_{\infty\infty}(\mu)$ and the
continuous dual $(L_1(\mu))^*$ for an arbitrary measure space $(\Omega, \mu)$, together with its
$\sigma$-finite specialization $L^\infty(\mu) \simeq L_{\infty\infty}(\mu)$ and its extension to
general `RCLike` scalar fields ($\mathbb{R}$ and $\mathbb{C}$).

Given an arbitrary measure space $(\Omega, \mu)$:
1. When $\mu$ is $\sigma$-finite, every continuous linear functional $T \in (L_1(\mu))^*$ is
   represented uniquely by an element $g \in L^\infty(\mu)$ satisfying $T f = \int g f \, d\mu$ for
   all $f \in L_1(\mu)$ and $\|T\| = \|g\|_\infty$
   (`MeasureTheory.existsUnique_lp_top_representing_dual_of_sigmaFinite`).
2. Restriction of $L^p$ slices along inclusions $A \le B$ in `SigmaFiniteSets μ`
   (`MeasureTheory.SigmaFiniteSets.restrictLp`) and isometric zero-extension of $L^1(A)$ functions
   to $L^1(\mu)$ (`MeasureTheory.SigmaFiniteSets.extZeroLp`) connect ambient $L^1(\mu)$ pairings
   with $\sigma$-finite slice pairings on $A$.
3. The quotient germ space `MeasureTheory.LInftyInfty` is a Banach space
   (`MeasureTheory.LInftyInfty.instCompleteSpace`).
4. Every germ $G$ induces a bounded linear functional $T f = \int_F f g_F$ on $L_1(\mu)$, where
   $F = \{\omega \mid f(\omega) \neq 0\} \in \mathcal{S}(\mu)$, independent of the choice of
   representative of $f$, the choice of $\sigma$-finite carrier containing the support of $f$, and
   the equivalence class of $G$, with operator norm $\|T\| = \|G\|$
   (`MeasureTheory.MeasureGerm.evalLp`, `MeasureTheory.MeasureGerm.toDual`,
   `MeasureTheory.MeasureGerm.norm_toDual`, `MeasureTheory.LInftyInfty.toDual`).
5. Conversely, pulling any $T \in (L_1(\mu))^*$ back along zero-extension from $L_1(A)$ and
   applying the $\sigma$-finite $L_1$ duality theorem produces a consistent, uniformly bounded
   family of slices assembling into a germ `MeasureTheory.MeasureGerm.ofDual` of norm $\|T\|$
   representing $T$, yielding the linear isometric isomorphism
   `MeasureTheory.LInftyInfty.dualOneEquiv` between $L_{\infty\infty}(\mu)$ and $(L_1(\mu))^*$,
   together with its $\sigma$-finite identification `MeasureTheory.LInftyInfty.sigmaFiniteEquiv`.
6. For any scalar field $\mathbb{K}$ satisfying `[RCLike 𝕜]` (including $\mathbb{K} = \mathbb{C}$
   and $\mathbb{K} = \mathbb{R}$), the Banach space `MeasureTheory.ScalarLInftyInfty` of consistent
   uniformly bounded $L^\infty(A; \mathbb{K})$ families is isometrically isomorphic to
   $(L_1(\mu; \mathbb{K}))^*$ via `MeasureTheory.ScalarLInftyInfty.dualOneEquiv` and agrees
   isometrically with `MeasureTheory.LInftyInfty` when $\mathbb{K} = \mathbb{R}$
   (`MeasureTheory.ScalarLInftyInfty.realEquiv`).

## Main declarations

- `MeasureTheory.existsUnique_lp_top_representing_dual_of_sigmaFinite`: existence and uniqueness of
  the norm-preserving $L^\infty(\mu)$ representative of $T \in (L_1(\mu))^*$ when $\mu$ is
  $\sigma$-finite.
- `MeasureTheory.SigmaFiniteSets.restrictLp`, `MeasureTheory.SigmaFiniteSets.extZeroLp`,
  `MeasureTheory.SigmaFiniteSets.restrictL1`: $L^p$ slice restriction, isometric zero-extension
  $L^1(A) \hookrightarrow L^1(\mu)$, and $L^1$ slice restriction.
- `MeasureTheory.LInftyInfty.instCompleteSpace`: completeness of $L_{\infty\infty}(\mu)$.
- `MeasureTheory.MeasureGerm.evalLp`, `MeasureTheory.MeasureGerm.toDual`,
  `MeasureTheory.MeasureGerm.norm_toDual`, `MeasureTheory.LInftyInfty.toDual`: evaluation functional
  $f \mapsto \int_F f g_F$ on $L_1(\mu)$ and isometric embedding into $(L_1(\mu))^*$.
- `MeasureTheory.MeasureGerm.ofDual`, `MeasureTheory.MeasureGerm.toDual_ofDual`,
  `MeasureTheory.MeasureGerm.norm_ofDual`, `MeasureTheory.MeasureGerm.ofDual_toDual_equiv`:
  inverse germ construction from $T \in (L_1(\mu))^*$.
- `MeasureTheory.LInftyInfty.dualOneEquiv`, `MeasureTheory.LInftyInfty.sigmaFiniteEquiv`:
  linear isometric equivalence $L_{\infty\infty}(\mu) \simeq (L_1(\mu))^*$ and its $\sigma$-finite
  specialization $L^\infty(\mu) \simeq L_{\infty\infty}(\mu)$.
- `MeasureTheory.ScalarLInftyInfty`, `MeasureTheory.ScalarLInftyInfty.dualOneEquiv`,
  `MeasureTheory.ScalarLInftyInfty.realEquiv`: general `RCLike` ($\mathbb{R}$/$\mathbb{C}$)
  counterpart of $L_{\infty\infty}(\mu)$ and its isometric $L_1$ duality.

## Source correspondence

Formalizes lines 13–16, 28–29, and 52–62 of Alok Goswami and B. V. Rao,
*"A Note on the Dual of $L_1$ for general measure spaces"*, `arXiv:2405.20360v1`
(`main.tex`):

- Lines 13–16 ($\sigma$-finite representation of $(L_1)^*$ by $L_\infty$ with
  $\|T\| = \|g\|_\infty$): `MeasureTheory.existsUnique_lp_top_representing_dual_of_sigmaFinite`.
- Lines 28–29 (applicability of the description of $(L_1)^*$ to complex function spaces):
  `MeasureTheory.ScalarLInftyInfty`, `MeasureTheory.ScalarLInftyInfty.dualOneEquiv`,
  `MeasureTheory.ScalarLInftyInfty.realEquiv`.
- Line 52 (item (v), completeness of $L_{\infty\infty}$):
  `MeasureTheory.LInftyInfty.instCompleteSpace`.
- Lines 53–55 (item (vi), bounded linear functional $T f = \int_F f g_F$ induced by a germ $G$ with
  $\|T\| = \|G\|$): `MeasureTheory.MeasureGerm.evalLp`,
  `MeasureTheory.MeasureGerm.evalLp_eq_integral_of_ae_zero_compl`,
  `MeasureTheory.MeasureGerm.evalLp_eq_of_measurable_ae_eq`,
  `MeasureTheory.MeasureGerm.toDual`, `MeasureTheory.MeasureGerm.norm_toDual`,
  `MeasureTheory.LInftyInfty.toDual`.
- Lines 56–61 (item (vii), germ $G = (g_A)$ constructed from $T \in (L_1)^*$ via the
  $\sigma$-finite case on each $A \in \mathcal{S}$, satisfying $T f = \int_A f g_A$ for
  $\mathrm{supp}(f) \subseteq A$ and $\|G\| = \|T\|$): `MeasureTheory.MeasureGerm.ofDual`,
  `MeasureTheory.MeasureGerm.integral_ofDual_eq_of_ae_zero_compl`,
  `MeasureTheory.MeasureGerm.integral_ofDual_eq_of_support_subset`,
  `MeasureTheory.MeasureGerm.toDual_ofDual`, `MeasureTheory.MeasureGerm.norm_ofDual`,
  `MeasureTheory.MeasureGerm.ofDual_toDual_equiv`.
- Line 62 (item (viii), isometric identification of $(L_1)^*$ with $L_{\infty\infty}$):
  `MeasureTheory.LInftyInfty.dualOneEquiv`, `MeasureTheory.LInftyInfty.sigmaFiniteEquiv`.

-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_20360

open MeasureTheory

/-! ### 1. Sigma-Finite $L^1$ Duality Recall -/

section SigmaFiniteRecall

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a σ-finite measure space `(Ω, μ)`, every continuous linear functional `T` on `Lp ℝ 1 μ` is
represented by a unique `g : Lp ℝ ∞ μ` satisfying `T f = ∫ ω, g ω * f ω ∂μ` for all
`f : Lp ℝ 1 μ`, and this representative has `‖T‖ = ‖g‖`. -/
theorem existsUnique_lp_top_representing_dual_of_sigmaFinite [SigmaFinite μ]
    (T : StrongDual ℝ (Lp ℝ 1 μ)) :
    ∃! g : Lp ℝ ∞ μ, (∀ f : Lp ℝ 1 μ, T f = ∫ ω, g ω * f ω ∂μ) ∧ ‖T‖ = ‖g‖ := by
  let e := Lp.dualOneEquivSigmaFinite ℝ μ
  refine ⟨e.symm T, ⟨fun f ↦ (Lp.integral_dualOneEquivSigmaFinite_symm_mul T f).symm,
    (e.symm.norm_map T).symm⟩, ?_⟩
  rintro g ⟨hg, -⟩
  apply e.injective
  ext f
  rw [Lp.dualOneEquivSigmaFinite_apply, ← hg f, e.apply_symm_apply]

end SigmaFiniteRecall

/-! ### 2. Subspace $L^p$ Restriction and Zero-Extension Isometry -/

namespace SigmaFiniteSets

section RestrictAndExtend

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma map_subMeasure_inclusion_le {A B : SigmaFiniteSets μ} (hAB : A ≤ B) :
    A.subMeasure.map (Set.inclusion hAB) ≤ B.subMeasure := by
  have hm : Measurable (Set.inclusion hAB) := measurable_subtype_coe.subtype_mk
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply hm hs, A.subMeasure_apply, B.subMeasure_apply]
  refine measure_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Set.inclusion hAB x, hx, rfl⟩

/-- Pulling an `Lᵖ(B)` function back along an inclusion `A ≤ B` in `SigmaFiniteSets μ` preserves
`MemLp` and does not increase `eLpNorm`. -/
theorem memLp_comp_inclusion {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {A B : SigmaFiniteSets μ} (hAB : A ≤ B) {u : ↥B → E} (hu : MemLp u p B.subMeasure) :
    MemLp (u ∘ Set.inclusion hAB) p A.subMeasure ∧
      eLpNorm (u ∘ Set.inclusion hAB) p A.subMeasure ≤ eLpNorm u p B.subMeasure := by
  have hm : Measurable (Set.inclusion hAB) := measurable_subtype_coe.subtype_mk
  have hle := map_subMeasure_inclusion_le hAB
  have haesm_map : AEStronglyMeasurable u (A.subMeasure.map (Set.inclusion hAB)) :=
    hu.aestronglyMeasurable.mono_measure hle
  have heq : eLpNorm (u ∘ Set.inclusion hAB) p A.subMeasure =
      eLpNorm u p (A.subMeasure.map (Set.inclusion hAB)) :=
    (eLpNorm_map_measure haesm_map hm.aemeasurable).symm
  have hbound : eLpNorm (u ∘ Set.inclusion hAB) p A.subMeasure ≤ eLpNorm u p B.subMeasure :=
    heq.le.trans (eLpNorm_mono_measure u hle)
  exact ⟨memLp_iff.mpr (hbound.trans_lt hu.eLpNorm_lt_top), hbound⟩

/-- Continuous linear contraction restricting an `Lᵖ(B)` slice to `Lᵖ(A)` whenever `A ≤ B` in
`SigmaFiniteSets μ`. -/
def restrictLp {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B : SigmaFiniteSets μ} (hAB : A ≤ B) :
    Lp E p B.subMeasure →L[𝕜] Lp E p A.subMeasure :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_comp_inclusion hAB (Lp.memLp u)).1.toLp (u ∘ Set.inclusion hAB)
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact (A.ae_subMeasure_of_le hAB (Lp.coeFn_add u v)).mono fun _ hx ↦ hx
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact (A.ae_subMeasure_of_le hAB (Lp.coeFn_smul c u)).mono fun _ hx ↦ hx }
    1
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (memLp_comp_inclusion hAB (Lp.memLp u)).2

/-- Almost-everywhere evaluation of `SigmaFiniteSets.restrictLp` along `A ≤ B`. -/
theorem coeFn_restrictLp {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B : SigmaFiniteSets μ} (hAB : A ≤ B)
    (u : Lp E p B.subMeasure) :
    (restrictLp (𝕜 := 𝕜) hAB u : ↥A → E) =ᵐ[A.subMeasure]
      fun x : ↥A ↦ u ⟨x.1, hAB x.2⟩ :=
  (memLp_comp_inclusion hAB (Lp.memLp u)).1.coeFn_toLp

/-- `SigmaFiniteSets.restrictLp` is norm-nonincreasing. -/
theorem norm_restrictLp_apply_le {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B : SigmaFiniteSets μ} (hAB : A ≤ B)
    (u : Lp E p B.subMeasure) :
    ‖restrictLp (𝕜 := 𝕜) hAB u‖ ≤ ‖u‖ := by
  change ‖(memLp_comp_inclusion hAB (Lp.memLp u)).1.toLp (u ∘ Set.inclusion hAB)‖ ≤ ‖u‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (memLp_comp_inclusion hAB (Lp.memLp u)).2

private lemma eLpNorm_one_extend_zero {E : Type*} [NormedAddCommGroup E]
    (A : SigmaFiniteSets μ) {g : ↥A → E} (hgm : StronglyMeasurable g) :
    StronglyMeasurable (Function.extend Subtype.val g 0) ∧
      eLpNorm (Function.extend Subtype.val g 0) 1 μ = eLpNorm g 1 A.subMeasure := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥A → Ω) :=
    MeasurableEmbedding.subtype_coe A.measurableSet_coe
  have hFm : StronglyMeasurable (Function.extend Subtype.val g 0) :=
    hemb.stronglyMeasurable_extend hgm stronglyMeasurable_const
  refine ⟨hFm, ?_⟩
  have hind : (A : Set Ω).indicator (Function.extend Subtype.val g 0) =
      Function.extend Subtype.val g 0 := by
    ext ω
    by_cases hω : ω ∈ (A : Set Ω)
    · exact indicator_of_mem hω _
    · rw [indicator_of_notMem hω, Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ ↦ hω (hx ▸ x.2)),
        Pi.zero_apply]
  have hcomap : ∫⁻ ω in (A : Set Ω), ‖Function.extend Subtype.val g 0 ω‖ₑ ∂μ =
      ∫⁻ x : ↥A, ‖Function.extend Subtype.val g 0 x.1‖ₑ ∂A.subMeasure :=
    (lintegral_subtype_comap A.measurableSet_coe
      (fun ω ↦ ‖Function.extend Subtype.val g 0 ω‖ₑ)).symm
  rw [← hind, eLpNorm_indicator_eq_eLpNorm_restrict A.measurableSet_coe.nullMeasurableSet,
    eLpNorm_one_eq_lintegral_eNorm hFm.aestronglyMeasurable.restrict, hcomap,
    eLpNorm_one_eq_lintegral_eNorm hgm.aestronglyMeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Subtype.coe_injective.extend_apply g 0 x]

/-- Extending `h : Lp E 1 A.subMeasure` by `0` outside `A` yields an element of `MemLp · 1 μ`. -/
theorem memLp_one_extend_zero {E : Type*} [NormedAddCommGroup E]
    (A : SigmaFiniteSets μ) (h : Lp E 1 A.subMeasure) :
    MemLp (Function.extend Subtype.val (h : ↥A → E) 0) 1 μ := by
  obtain ⟨_, heq⟩ := eLpNorm_one_extend_zero A (Lp.stronglyMeasurable h)
  exact memLp_iff.mpr (heq.trans_lt (Lp.eLpNorm_lt_top h))

/-- Linear isometry extending `h : Lp 𝕜 1 A.subMeasure` by `0` outside `A` to `Lp 𝕜 1 μ`. -/
def extZeroLp {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ) :
    Lp 𝕜 1 A.subMeasure →ₗᵢ[𝕜] Lp 𝕜 1 μ where
  toFun h := (memLp_one_extend_zero A h).toLp (Function.extend Subtype.val (h : ↥A → 𝕜) 0)
  map_add' h₁ h₂ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    have hae := (ae_restrict_iff' A.measurableSet_coe).mp
      (A.ae_subMeasure_iff.mp (Lp.coeFn_add h₁ h₂))
    filter_upwards [hae] with ω hω
    by_cases hA : ω ∈ A
    · let x : ↥A := ⟨ω, hA⟩
      change Function.extend Subtype.val (⇑(h₁ + h₂)) 0 x.1 =
        Function.extend Subtype.val (⇑h₁) 0 x.1 + Function.extend Subtype.val (⇑h₂) 0 x.1
      rw [Subtype.coe_injective.extend_apply, Subtype.coe_injective.extend_apply,
        Subtype.coe_injective.extend_apply]
      exact hω hA hA
    · have hne : ¬ ∃ x : ↥A, x.1 = ω := fun ⟨x, hx⟩ ↦ hA (hx ▸ x.2)
      simp [Pi.add_apply, Function.extend_apply' _ _ _ hne]
  map_smul' c h := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    have hae := (ae_restrict_iff' A.measurableSet_coe).mp
      (A.ae_subMeasure_iff.mp (Lp.coeFn_smul c h))
    filter_upwards [hae] with ω hω
    by_cases hA : ω ∈ A
    · let x : ↥A := ⟨ω, hA⟩
      change Function.extend Subtype.val (⇑(c • h)) 0 x.1 =
        c • Function.extend Subtype.val (⇑h) 0 x.1
      rw [Subtype.coe_injective.extend_apply, Subtype.coe_injective.extend_apply]
      exact hω hA hA
    · have hne : ¬ ∃ x : ↥A, x.1 = ω := fun ⟨x, hx⟩ ↦ hA (hx ▸ x.2)
      simp [Pi.smul_apply, Function.extend_apply' _ _ _ hne]
  norm_map' h := by
    change ‖(memLp_one_extend_zero A h).toLp (Function.extend Subtype.val (h : ↥A → 𝕜) 0)‖ = ‖h‖
    rw [Lp.norm_toLp, (eLpNorm_one_extend_zero A (Lp.stronglyMeasurable h)).2, ← Lp.norm_def]

/-- `SigmaFiniteSets.extZeroLp A h` agrees `μ`-almost everywhere with the zero-extension
`Function.extend Subtype.val h 0`. -/
theorem coeFn_extZeroLp {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ)
    (h : Lp 𝕜 1 A.subMeasure) :
    (A.extZeroLp h : Ω → 𝕜) =ᵐ[μ] Function.extend Subtype.val (h : ↥A → 𝕜) 0 :=
  (memLp_one_extend_zero A h).coeFn_toLp

/-- `SigmaFiniteSets.extZeroLp A h` vanishes `μ`-almost everywhere outside `A`. -/
theorem extZeroLp_ae_zero_compl {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ)
    (h : Lp 𝕜 1 A.subMeasure) :
    ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (A.extZeroLp h : Ω → 𝕜) ω = 0 := by
  filter_upwards [ae_restrict_of_ae (A.coeFn_extZeroLp h),
    ae_restrict_mem A.measurableSet_coe.compl] with ω hω hnotA
  have hne : ¬ ∃ x : ↥A, x.1 = ω := fun ⟨x, hx⟩ ↦ hnotA (hx ▸ x.2)
  rw [hω, Function.extend_apply' _ _ _ hne, Pi.zero_apply]

/-- Pulling `SigmaFiniteSets.extZeroLp A h` back to `↥A` recovers `h` `A.subMeasure`-almost
everywhere. -/
theorem coeFn_extZeroLp_subMeasure {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ)
    (h : Lp 𝕜 1 A.subMeasure) :
    (fun x : ↥A ↦ (A.extZeroLp h : Ω → 𝕜) x.1) =ᵐ[A.subMeasure] (h : ↥A → 𝕜) :=
  (A.ae_subMeasure_of_ae (A.coeFn_extZeroLp h)).mono fun x hx ↦
    hx.trans (Subtype.coe_injective.extend_apply h 0 x)

/-- Restricting an ambient `f : Lp 𝕜 1 μ` to `A : SigmaFiniteSets μ` belongs to
`MemLp · 1 A.subMeasure` with `eLpNorm` at most `eLpNorm f 1 μ`. -/
theorem memLp_one_subMeasure_of_lp {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ)
    (f : Lp 𝕜 1 μ) :
    MemLp (fun x : ↥A ↦ (f : Ω → 𝕜) x.1) 1 A.subMeasure ∧
      eLpNorm (fun x : ↥A ↦ (f : Ω → 𝕜) x.1) 1 A.subMeasure ≤ eLpNorm f 1 μ := by
  have hmp : MeasurePreserving (Subtype.val : ↥A → Ω) A.subMeasure (μ.restrict (A : Set Ω)) :=
    ⟨measurable_subtype_coe, A.map_subMeasure_subtype_val⟩
  have hmem := ((Lp.memLp f).restrict (A : Set Ω)).comp_measurePreserving hmp
  have heq : eLpNorm ((f : Ω → 𝕜) ∘ Subtype.val) 1 A.subMeasure =
      eLpNorm f 1 (μ.restrict (A : Set Ω)) := by
    have haesm : AEStronglyMeasurable (f : Ω → 𝕜) (A.subMeasure.map Subtype.val) := by
      rw [A.map_subMeasure_subtype_val]
      exact (Lp.aestronglyMeasurable f).restrict
    rw [← eLpNorm_map_measure haesm measurable_subtype_coe.aemeasurable,
      A.map_subMeasure_subtype_val]
  exact ⟨hmem, heq.le.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)⟩

/-- Continuous linear contraction restricting an ambient `f : Lp 𝕜 1 μ` to `Lp 𝕜 1 A.subMeasure`. -/
def restrictL1 {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ) :
    Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 A.subMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_one_subMeasure_of_lp A f).1.toLp (fun x : ↥A ↦ (f : Ω → 𝕜) x.1)
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact A.ae_subMeasure_of_ae (Lp.coeFn_add f₁ f₂)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact A.ae_subMeasure_of_ae (Lp.coeFn_smul c f) }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (memLp_one_subMeasure_of_lp A f).2

/-- `SigmaFiniteSets.restrictL1 A f` agrees `A.subMeasure`-almost everywhere with `x ↦ f x.1`. -/
theorem coeFn_restrictL1 {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ) (f : Lp 𝕜 1 μ) :
    (A.restrictL1 f : ↥A → 𝕜) =ᵐ[A.subMeasure] fun x : ↥A ↦ (f : Ω → 𝕜) x.1 :=
  (memLp_one_subMeasure_of_lp A f).1.coeFn_toLp

/-- `SigmaFiniteSets.restrictL1` is norm-nonincreasing. -/
theorem norm_restrictL1_apply_le {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ) (f : Lp 𝕜 1 μ) :
    ‖A.restrictL1 f‖ ≤ ‖f‖ := by
  change ‖(memLp_one_subMeasure_of_lp A f).1.toLp (fun x : ↥A ↦ (f : Ω → 𝕜) x.1)‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (memLp_one_subMeasure_of_lp A f).2

/-- Restricting a zero-extended `h : Lp 𝕜 1 A.subMeasure` back to `A` recovers `h`. -/
@[simp, grind =]
theorem restrictL1_extZeroLp {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ)
    (h : Lp 𝕜 1 A.subMeasure) :
    A.restrictL1 (A.extZeroLp h) = h :=
  Lp.ext ((A.coeFn_restrictL1 (A.extZeroLp h)).trans (A.coeFn_extZeroLp_subMeasure h))

/-- Any `f : Lp 𝕜 1 μ` vanishing `μ`-almost everywhere outside `A` equals the zero-extension of
`A.restrictL1 f`. -/
theorem extZeroLp_restrictL1_of_ae_zero_compl {𝕜 : Type*} [RCLike 𝕜] {A : SigmaFiniteSets μ}
    {f : Lp 𝕜 1 μ} (hf : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f : Ω → 𝕜) ω = 0) :
    A.extZeroLp (A.restrictL1 f) = f := by
  refine Lp.ext ?_
  have hsub : ∀ᵐ x ∂A.subMeasure,
      (A.extZeroLp (A.restrictL1 f) : Ω → 𝕜) x.1 = (f : Ω → 𝕜) x.1 :=
    (A.coeFn_extZeroLp_subMeasure (A.restrictL1 f)).trans (A.coeFn_restrictL1 f)
  have h_in := (ae_restrict_iff' A.measurableSet_coe).mp
    (A.ae_subMeasure_iff_coe (p := fun ω ↦
      (A.extZeroLp (A.restrictL1 f) : Ω → 𝕜) ω = (f : Ω → 𝕜) ω) |>.mp hsub)
  have h_out := (ae_restrict_iff' A.measurableSet_coe.compl).mp
    ((A.extZeroLp_ae_zero_compl (A.restrictL1 f)).and hf)
  filter_upwards [h_in, h_out] with ω h₁ h₂
  by_cases hA : ω ∈ (A : Set Ω)
  · exact h₁ hA
  · exact (h₂ hA).1.trans (h₂ hA).2.symm

end RestrictAndExtend

end SigmaFiniteSets

/-! ### 3. Completeness of $L_{\infty\infty}$ -/

namespace LInftyInfty

section Completeness

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Restricting `LInftyInfty.toLpSlice B x` along `A ≤ B` yields `LInftyInfty.toLpSlice A x`. -/
theorem restrictLp_toLpSlice {A B : SigmaFiniteSets μ} (hAB : A ≤ B) (x : LInftyInfty μ) :
    SigmaFiniteSets.restrictLp (𝕜 := ℝ) hAB (toLpSlice B x) = toLpSlice A x := by
  induction x using ind with | h G =>
  refine Lp.ext ?_
  have hB : (toLpSlice B (mk G) : ↥B → ℝ) =ᵐ[B.subMeasure] fun y : ↥B ↦ (G.fn B y).toReal :=
    (G.memLp_toReal B).coeFn_toLp
  have hA : (toLpSlice A (mk G) : ↥A → ℝ) =ᵐ[A.subMeasure] fun z : ↥A ↦ (G.fn A z).toReal :=
    (G.memLp_toReal A).coeFn_toLp
  filter_upwards [SigmaFiniteSets.coeFn_restrictLp (𝕜 := ℝ) hAB (toLpSlice B (mk G)),
    A.ae_subMeasure_of_le hAB hB, (G.consistent_of_le hAB).fun_comp EReal.toReal, hA]
    with z hz₁ hz₂ hz₃ hz₄
  exact hz₁.trans (hz₂.trans (hz₃.symm.trans hz₄.symm))

/-- The measure-germ space `LInftyInfty μ` is complete (`CompleteSpace`). -/
instance instCompleteSpace : CompleteSpace (LInftyInfty μ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have h_cauchy (A : SigmaFiniteSets μ) : CauchySeq (fun n ↦ toLpSlice A (x n)) :=
    (toLpSlice A).lipschitzWith.cauchySeq_comp hx
  choose u hu using fun A ↦ cauchySeq_tendsto_of_complete (h_cauchy A)
  obtain ⟨C, hC⟩ := hx.isBounded_range.exists_norm_le
  have hbound : ∃ C : ℝ, ∀ A : SigmaFiniteSets μ, ‖u A‖ ≤ C :=
    ⟨C, fun A ↦ le_of_tendsto' (hu A).norm fun n ↦
      (norm_toLpSlice_apply_le A (x n)).trans (hC (x n) (mem_range_self n))⟩
  have hres : ∀ ⦃A B : SigmaFiniteSets μ⦄ (hAB : A ≤ B),
      SigmaFiniteSets.restrictLp (𝕜 := ℝ) hAB (u B) = u A := fun A B hAB ↦ by
    have h1 : Tendsto (fun n ↦ SigmaFiniteSets.restrictLp (𝕜 := ℝ) hAB (toLpSlice B (x n)))
        atTop (𝓝 (SigmaFiniteSets.restrictLp (𝕜 := ℝ) hAB (u B))) :=
      ((SigmaFiniteSets.restrictLp (𝕜 := ℝ) hAB).continuous.tendsto (u B)).comp (hu B)
    simp_rw [restrictLp_toLpSlice hAB] at h1
    exact tendsto_nhds_unique h1 (hu A)
  have hcons : ∀ A B : SigmaFiniteSets μ,
      (fun y : ↥(A ⊓ B) ↦ u A ⟨y.1, (SigmaFiniteSets.mem_inf.mp y.2).1⟩) =ᵐ[(A ⊓ B).subMeasure]
        (fun y : ↥(A ⊓ B) ↦ u B ⟨y.1, (SigmaFiniteSets.mem_inf.mp y.2).2⟩) := fun A B ↦ by
    have hAB_eq : SigmaFiniteSets.restrictLp (𝕜 := ℝ) (inf_le_left : A ⊓ B ≤ A) (u A) =
        SigmaFiniteSets.restrictLp (𝕜 := ℝ) (inf_le_right : A ⊓ B ≤ B) (u B) :=
      (hres inf_le_left).trans (hres inf_le_right).symm
    exact (SigmaFiniteSets.coeFn_restrictLp (𝕜 := ℝ) inf_le_left (u A)).symm.trans
      ((Lp.ext_iff.mp hAB_eq).trans (SigmaFiniteSets.coeFn_restrictLp (𝕜 := ℝ) inf_le_right (u B)))
  let z : LInftyInfty μ := mk (MeasureGerm.ofConsistentLp u hbound hcons)
  have hz_slice (A : SigmaFiniteSets μ) : toLpSlice A z = u A :=
    MeasureGerm.toLpSlice_mk_ofConsistentLp u hbound hcons A
  refine ⟨z, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_eq_sSup_toLpSlice]
  have hle : sSup (Set.range fun A : SigmaFiniteSets μ ↦ ‖toLpSlice A (x n - z)‖) ≤ ε / 2 := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨A, rfl⟩
    dsimp only
    have hlim : Tendsto (fun m ↦ ‖toLpSlice A (x n) - toLpSlice A (x m)‖) atTop
        (𝓝 ‖toLpSlice A (x n) - u A‖) :=
      (tendsto_const_nhds.sub (hu A)).norm
    rw [map_sub, hz_slice A]
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [← map_sub]
    refine (norm_toLpSlice_apply_le A (x n - x m)).trans ?_
    rw [← dist_eq_norm]
    exact (hN n hn m hm).le
  exact hle.trans_lt (half_lt_self hε)

end Completeness

end LInftyInfty

/-! ### 4. Bounded Linear Functional on $L_1$ Induced by a Germ -/

section GermToDual

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integral_subMeasure_mul_eq_of_le {𝕜 : Type*} [RCLike 𝕜]
    {A C : SigmaFiniteSets μ} (hAC : A ≤ C) {f : Ω → 𝕜}
    (hfA : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, f ω = 0)
    {gA : ↥A → 𝕜} {gC : ↥C → 𝕜}
    (hgAC : gA =ᵐ[A.subMeasure] fun x : ↥A ↦ gC ⟨x.1, hAC x.2⟩) :
    ∫ x : ↥A, f x.1 * gA x ∂A.subMeasure = ∫ y : ↥C, f y.1 * gC y ∂C.subMeasure := by
  let gExt : Ω → 𝕜 := Function.extend Subtype.val gC 0
  have hgA_ext : (fun x : ↥A ↦ f x.1 * gA x) =ᵐ[A.subMeasure] fun x : ↥A ↦ f x.1 * gExt x.1 :=
    hgAC.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx]
      congr 1
      exact (Subtype.coe_injective.extend_apply gC 0 ⟨x.1, hAC x.2⟩).symm
  have hgC_ext : ∀ y : ↥C, f y.1 * gC y = f y.1 * gExt y.1 := fun y ↦ by
    congr 1
    exact (Subtype.coe_injective.extend_apply gC 0 y).symm
  rw [integral_congr_ae hgA_ext, A.integral_subMeasure (fun ω ↦ f ω * gExt ω),
    integral_congr_ae (ae_of_all _ hgC_ext), C.integral_subMeasure (fun ω ↦ f ω * gExt ω),
    ← integral_indicator A.measurableSet_coe, ← integral_indicator C.measurableSet_coe]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' A.measurableSet_coe.compl).mp hfA] with ω hω
  by_cases hA : ω ∈ (A : Set Ω)
  · rw [indicator_of_mem hA, indicator_of_mem (hAC hA)]
  · rw [indicator_of_notMem hA]
    by_cases hC : ω ∈ (C : Set Ω)
    · rw [indicator_of_mem hC, hω hA, zero_mul]
    · rw [indicator_of_notMem hC]

namespace MeasureGerm

/-- Evaluation of a measure germ `G` on `f : Lp ℝ 1 μ`, defined on the σ-finite support
`F = SigmaFiniteSets.supportLp f` by `∫_F f · g_F`. -/
def evalLp (G : MeasureGerm μ) (f : Lp ℝ 1 μ) : ℝ :=
  ∫ x : ↥(SigmaFiniteSets.supportLp f),
    (f : Ω → ℝ) x.1 * (G.fn (SigmaFiniteSets.supportLp f) x).toReal
    ∂(SigmaFiniteSets.supportLp f).subMeasure

/-- Unfolding equation for `MeasureGerm.evalLp`. -/
theorem evalLp_def (G : MeasureGerm μ) (f : Lp ℝ 1 μ) :
    G.evalLp f =
      ∫ x : ↥(SigmaFiniteSets.supportLp f),
        (f : Ω → ℝ) x.1 * (G.fn (SigmaFiniteSets.supportLp f) x).toReal
        ∂(SigmaFiniteSets.supportLp f).subMeasure :=
  rfl

/-- Support flexibility of `MeasureGerm.evalLp`: for any `A : SigmaFiniteSets μ` outside which `f`
vanishes `μ`-almost everywhere, `G.evalLp f` agrees with the integral of `f · g_A` over `A`. -/
theorem evalLp_eq_integral_of_ae_zero_compl (G : MeasureGerm μ) {f : Lp ℝ 1 μ}
    (A : SigmaFiniteSets μ) (hfA : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0) :
    G.evalLp f = ∫ x : ↥A, (f : Ω → ℝ) x.1 * (G.fn A x).toReal ∂A.subMeasure := by
  let F := SigmaFiniteSets.supportLp f
  let C := F ⊔ A
  have hfF : ∀ᵐ ω ∂μ.restrict (F : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0 :=
    (ae_restrict_mem F.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω
  have hFC := integral_subMeasure_mul_eq_of_le (le_sup_left : F ≤ C) hfF
    (gA := fun x : ↥F ↦ (G.fn F x).toReal) (gC := fun y : ↥C ↦ (G.fn C y).toReal)
    ((G.consistent_of_le (le_sup_left : F ≤ C)).mono fun _ h ↦ congrArg EReal.toReal h)
  have hAC := integral_subMeasure_mul_eq_of_le (le_sup_right : A ≤ C) hfA
    (gA := fun x : ↥A ↦ (G.fn A x).toReal) (gC := fun y : ↥C ↦ (G.fn C y).toReal)
    ((G.consistent_of_le (le_sup_right : A ≤ C)).mono fun _ h ↦ congrArg EReal.toReal h)
  exact hFC.trans hAC.symm

/-- Support flexibility of `MeasureGerm.evalLp` when `Function.support (f : Ω → ℝ) ⊆ A`. -/
theorem evalLp_eq_integral_of_support_subset (G : MeasureGerm μ) {f : Lp ℝ 1 μ}
    (A : SigmaFiniteSets μ) (hsupp : Function.support (f : Ω → ℝ) ⊆ (A : Set Ω)) :
    G.evalLp f = ∫ x : ↥A, (f : Ω → ℝ) x.1 * (G.fn A x).toReal ∂A.subMeasure :=
  G.evalLp_eq_integral_of_ae_zero_compl A <|
    (ae_restrict_mem A.measurableSet_coe.compl).mono fun _ hω ↦
      Function.notMem_support.mp fun hmem ↦ hω (hsupp hmem)

/-- Representative and carrier invariance of `MeasureGerm.evalLp`: if `f₀ =ᵐ[μ] f` vanishes
`μ`-almost everywhere outside `A : SigmaFiniteSets μ`, then `G.evalLp f = ∫_A f₀ · g_A`. -/
theorem evalLp_eq_of_ae_eq_of_ae_zero_compl (G : MeasureGerm μ) {f : Lp ℝ 1 μ} {f₀ : Ω → ℝ}
    (hf₀ : f₀ =ᵐ[μ] f) (A : SigmaFiniteSets μ)
    (hA : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, f₀ ω = 0) :
    G.evalLp f = ∫ x : ↥A, f₀ x.1 * (G.fn A x).toReal ∂A.subMeasure := by
  have hfA : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0 :=
    ((ae_restrict_of_ae hf₀.symm).and hA).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂
  rw [G.evalLp_eq_integral_of_ae_zero_compl A hfA]
  refine integral_congr_ae ((A.ae_subMeasure_of_ae hf₀.symm).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]

/-- Representative invariance of `MeasureGerm.evalLp` when `F₀ : SigmaFiniteSets μ` satisfies
`(F₀ : Set Ω) = {ω | f₀ ω ≠ 0}` for `f₀ =ᵐ[μ] f`. -/
theorem evalLp_eq_of_ae_eq_of_support_eq (G : MeasureGerm μ) {f : Lp ℝ 1 μ} {f₀ : Ω → ℝ}
    (hf₀ : f₀ =ᵐ[μ] f) (F₀ : SigmaFiniteSets μ) (hF₀ : (F₀ : Set Ω) = {ω | f₀ ω ≠ 0}) :
    G.evalLp f = ∫ x : ↥F₀, f₀ x.1 * (G.fn F₀ x).toReal ∂F₀.subMeasure :=
  G.evalLp_eq_of_ae_eq_of_ae_zero_compl hf₀ F₀ <|
    (ae_restrict_mem F₀.measurableSet_coe.compl).mono fun ω hω ↦ by
      rw [mem_compl_iff, hF₀] at hω
      exact not_not.mp hω

/-- Representative invariance of `MeasureGerm.evalLp`: for any measurable `μ`-integrable function
`f₀` with `f₀ =ᵐ[μ] f`, integrating `f₀ · g_{F₀}` over `F₀ = {ω | f₀ ω ≠ 0}` yields `G.evalLp f`. -/
theorem evalLp_eq_of_measurable_ae_eq (G : MeasureGerm μ) {f : Lp ℝ 1 μ} {f₀ : Ω → ℝ}
    (hf₀m : Measurable f₀) (hf₀i : Integrable f₀ μ) (hf₀ : f₀ =ᵐ[μ] f) :
    let F₀ : SigmaFiniteSets μ :=
      ⟨{ω | f₀ ω ≠ 0}, isSigmaFiniteSet_support_of_measurable_of_integrable hf₀m hf₀i⟩
    G.evalLp f = ∫ x : ↥F₀, f₀ x.1 * (G.fn F₀ x).toReal ∂F₀.subMeasure := by
  intro F₀
  refine G.evalLp_eq_of_ae_eq_of_ae_zero_compl hf₀ F₀ ?_
  exact (ae_restrict_mem F₀.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω

private lemma evalLp_eq_lpToDual (G : MeasureGerm μ) {f : Lp ℝ 1 μ} (A : SigmaFiniteSets μ)
    (hfA : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0) :
    G.evalLp f =
      Lp.toDual ℝ A.subMeasure ∞ 1
        (LInftyInfty.toLpSlice A (LInftyInfty.mk G)) (A.restrictL1 f) := by
  rw [G.evalLp_eq_integral_of_ae_zero_compl A hfA, Lp.toDual_apply, LInftyInfty.toLpSlice_mk]
  refine integral_congr_ae ?_
  filter_upwards [(G.memLp_toReal A).coeFn_toLp, A.coeFn_restrictL1 f] with x hg hf
  rw [hg, hf, mul_comm]

/-- Additivity of `MeasureGerm.evalLp` in the `L¹` argument. -/
theorem evalLp_add (G : MeasureGerm μ) (f₁ f₂ : Lp ℝ 1 μ) :
    G.evalLp (f₁ + f₂) = G.evalLp f₁ + G.evalLp f₂ := by
  let A := SigmaFiniteSets.supportLp f₁ ⊔ SigmaFiniteSets.supportLp f₂
  have hf₁ : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f₁ : Ω → ℝ) ω = 0 :=
    (ae_restrict_mem A.measurableSet_coe.compl).mono fun _ hω ↦
      not_not.mp fun h ↦ hω (Or.inl h)
  have hf₂ : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f₂ : Ω → ℝ) ω = 0 :=
    (ae_restrict_mem A.measurableSet_coe.compl).mono fun _ hω ↦
      not_not.mp fun h ↦ hω (Or.inr h)
  have hf₁₂ : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, ((f₁ + f₂ : Lp ℝ 1 μ) : Ω → ℝ) ω = 0 := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f₁ f₂), hf₁, hf₂] with ω hadd h₁ h₂
    rw [hadd, Pi.add_apply, h₁, h₂, add_zero]
  rw [G.evalLp_eq_lpToDual A hf₁₂, G.evalLp_eq_lpToDual A hf₁, G.evalLp_eq_lpToDual A hf₂,
    map_add, map_add]

/-- Homogeneity of `MeasureGerm.evalLp` in the `L¹` argument. -/
theorem evalLp_smul (G : MeasureGerm μ) (c : ℝ) (f : Lp ℝ 1 μ) :
    G.evalLp (c • f) = c * G.evalLp f := by
  let A := SigmaFiniteSets.supportLp f
  have hf : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0 :=
    (ae_restrict_mem A.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω
  have hcf : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, ((c • f : Lp ℝ 1 μ) : Ω → ℝ) ω = 0 := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f), hf] with ω hsmul h₀
    rw [hsmul, Pi.smul_apply, h₀, smul_zero]
  rw [G.evalLp_eq_lpToDual A hcf, G.evalLp_eq_lpToDual A hf, map_smul, map_smul, smul_eq_mul]

/-- `MeasureGerm.evalLp` respects germ equivalence `≈`. -/
theorem evalLp_congr_equiv {G H : MeasureGerm μ} (hGH : G ≈ H) (f : Lp ℝ 1 μ) :
    G.evalLp f = H.evalLp f := by
  refine integral_congr_ae ((hGH (SigmaFiniteSets.supportLp f)).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]

/-- Boundedness `|G.evalLp f| ≤ ‖G‖ * ‖f‖` of `MeasureGerm.evalLp`. -/
theorem abs_evalLp_le (G : MeasureGerm μ) (f : Lp ℝ 1 μ) :
    |G.evalLp f| ≤ ‖G‖ * ‖f‖ := by
  let F := SigmaFiniteSets.supportLp f
  have hfF : ∀ᵐ ω ∂μ.restrict (F : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0 :=
    (ae_restrict_mem F.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω
  rw [G.evalLp_eq_lpToDual F hfF, ← Real.norm_eq_abs]
  calc ‖Lp.toDual ℝ F.subMeasure ∞ 1 (LInftyInfty.toLpSlice F (LInftyInfty.mk G))
          (F.restrictL1 f)‖
      ≤ ‖Lp.toDual ℝ F.subMeasure ∞ 1 (LInftyInfty.toLpSlice F (LInftyInfty.mk G))‖ *
          ‖F.restrictL1 f‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖LInftyInfty.toLpSlice F (LInftyInfty.mk G)‖ * ‖F.restrictL1 f‖ := by
        rw [(Lp.toDual ℝ F.subMeasure ∞ 1).norm_map]
    _ ≤ ‖G‖ * ‖f‖ := by
        refine mul_le_mul ?_ (F.norm_restrictL1_apply_le f)
          (_root_.norm_nonneg (F.restrictL1 f)) G.norm_nonneg
        simpa only [LInftyInfty.norm_mk] using
          LInftyInfty.norm_toLpSlice_apply_le F (LInftyInfty.mk G)

/-- Continuous linear functional on `Lp ℝ 1 μ` induced by a measure germ `G`. -/
def toDual (G : MeasureGerm μ) : StrongDual ℝ (Lp ℝ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := G.evalLp
      map_add' := G.evalLp_add
      map_smul' := fun c f ↦ by simp [G.evalLp_smul c f] }
    ‖G‖
    fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using G.abs_evalLp_le f

@[simp, grind =]
theorem toDual_apply (G : MeasureGerm μ) (f : Lp ℝ 1 μ) : G.toDual f = G.evalLp f := rfl

private lemma toDual_comp_extZeroLp (G : MeasureGerm μ) (A : SigmaFiniteSets μ) :
    G.toDual.comp A.extZeroLp.toContinuousLinearMap =
      Lp.toDual ℝ A.subMeasure ∞ 1 (LInftyInfty.toLpSlice A (LInftyInfty.mk G)) := by
  ext h
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, toDual_apply,
    G.evalLp_eq_lpToDual A (A.extZeroLp_ae_zero_compl h), A.restrictL1_extZeroLp]

/-- The operator norm of `G.toDual` equals the germ norm `‖G‖`. -/
@[simp]
theorem norm_toDual (G : MeasureGerm μ) : ‖G.toDual‖ = ‖G‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound G.toDual G.norm_nonneg fun f ↦ by
      simpa only [toDual_apply, Real.norm_eq_abs] using G.abs_evalLp_le f
  · rw [G.norm_le_iff]
    intro A
    have hcomp := G.toDual_comp_extZeroLp A
    rw [← G.norm_toLp_toReal A, ← LInftyInfty.toLpSlice_mk,
      ← (Lp.toDual ℝ A.subMeasure ∞ 1).norm_map, ← hcomp]
    refine ContinuousLinearMap.opNorm_le_bound _ (_root_.norm_nonneg G.toDual) fun h ↦ ?_
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      ← A.extZeroLp.norm_map h]
    exact G.toDual.le_opNorm (A.extZeroLp h)

/-- Equivalent germs induce the same continuous linear functional on `Lp ℝ 1 μ`. -/
theorem toDual_congr_equiv {G H : MeasureGerm μ} (hGH : G ≈ H) : G.toDual = H.toDual :=
  ContinuousLinearMap.ext fun f ↦ evalLp_congr_equiv hGH f

end MeasureGerm

namespace LInftyInfty

/-- Linear isometric embedding `LInftyInfty μ →ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ)` sending a germ class
to its integration functional on `L¹(μ)`. -/
def toDual : LInftyInfty μ →ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ) where
  toFun x := Quotient.liftOn' x MeasureGerm.toDual fun _ _ h ↦ MeasureGerm.toDual_congr_equiv h
  map_add' := ind₂ fun G H ↦ by
    rw [← mk_add]
    ext f
    let F := SigmaFiniteSets.supportLp f
    have hfF : ∀ᵐ ω ∂μ.restrict (F : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0 :=
      (ae_restrict_mem F.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω
    change (G + H).toDual f = G.toDual f + H.toDual f
    rw [MeasureGerm.toDual_apply, MeasureGerm.toDual_apply, MeasureGerm.toDual_apply,
      MeasureGerm.evalLp_eq_lpToDual (G + H) F hfF, MeasureGerm.evalLp_eq_lpToDual G F hfF,
      MeasureGerm.evalLp_eq_lpToDual H F hfF, mk_add, map_add, map_add, add_apply]
  map_smul' c := ind fun G ↦ by
    rw [RingHom.id_apply, ← mk_smul]
    ext f
    let F := SigmaFiniteSets.supportLp f
    have hfF : ∀ᵐ ω ∂μ.restrict (F : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0 :=
      (ae_restrict_mem F.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω
    change (c • G).toDual f = c • G.toDual f
    rw [MeasureGerm.toDual_apply, MeasureGerm.toDual_apply,
      MeasureGerm.evalLp_eq_lpToDual (c • G) F hfF, MeasureGerm.evalLp_eq_lpToDual G F hfF,
      mk_smul, map_smul, map_smul, smul_apply]
  norm_map' := ind fun G ↦ by
    change ‖G.toDual‖ = ‖mk G‖
    rw [norm_mk, G.norm_toDual]

@[simp, grind =]
theorem toDual_mk (G : MeasureGerm μ) : toDual (mk G) = G.toDual := rfl

end LInftyInfty

end GermToDual

/-! ### 5. Germ Induced by a Continuous Linear Functional on $L_1$ -/

section DualToGerm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The `L∞(A)` slice induced by pulling `T : StrongDual 𝕜 (Lp 𝕜 1 μ)` back along
`SigmaFiniteSets.extZeroLp A` and applying σ-finite `L¹` duality on `A.subMeasure`. -/
def SigmaFiniteSets.dualSlice {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ)
    (T : StrongDual 𝕜 (Lp 𝕜 1 μ)) : Lp 𝕜 ∞ A.subMeasure :=
  (Lp.dualOneEquivSigmaFinite 𝕜 A.subMeasure).symm (T.comp A.extZeroLp.toContinuousLinearMap)

/-- Unfolding equation for `SigmaFiniteSets.dualSlice`. -/
theorem SigmaFiniteSets.dualSlice_def {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ)
    (T : StrongDual 𝕜 (Lp 𝕜 1 μ)) :
    A.dualSlice T =
      (Lp.dualOneEquivSigmaFinite 𝕜 A.subMeasure).symm
        (T.comp A.extZeroLp.toContinuousLinearMap) :=
  rfl

/-- Every `SigmaFiniteSets.dualSlice A T` has `L∞` norm at most `‖T‖`. -/
theorem SigmaFiniteSets.norm_dualSlice_le {𝕜 : Type*} [RCLike 𝕜] (A : SigmaFiniteSets μ)
    (T : StrongDual 𝕜 (Lp 𝕜 1 μ)) :
    ‖A.dualSlice T‖ ≤ ‖T‖ := by
  rw [A.dualSlice_def, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun h ↦ ?_
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← A.extZeroLp.norm_map h]
  exact T.le_opNorm (A.extZeroLp h)

/-- Restricting `B.dualSlice T` along `A ≤ B` yields `A.dualSlice T`. -/
theorem SigmaFiniteSets.restrictLp_dualSlice {𝕜 : Type*} [RCLike 𝕜]
    {A B : SigmaFiniteSets μ} (hAB : A ≤ B) (T : StrongDual 𝕜 (Lp 𝕜 1 μ)) :
    SigmaFiniteSets.restrictLp (𝕜 := 𝕜) hAB (B.dualSlice T) = A.dualSlice T := by
  apply (Lp.toDual 𝕜 A.subMeasure ∞ 1).injective
  ext h
  have hA : Lp.toDual 𝕜 A.subMeasure ∞ 1 (A.dualSlice T) h = T (A.extZeroLp h) := by
    rw [A.dualSlice_def, Lp.toDual_dualOneEquivSigmaFinite_symm, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap]
  rw [hA]
  let f : Lp 𝕜 1 μ := A.extZeroLp h
  have hfB : ∀ᵐ ω ∂μ.restrict (B : Set Ω)ᶜ, (f : Ω → 𝕜) ω = 0 := by
    have hsub : (B : Set Ω)ᶜ ⊆ (A : Set Ω)ᶜ := compl_subset_compl.mpr hAB
    exact ae_mono (Measure.restrict_mono hsub le_rfl) (A.extZeroLp_ae_zero_compl h)
  have hf_eq : f = B.extZeroLp (B.restrictL1 f) :=
    (B.extZeroLp_restrictL1_of_ae_zero_compl hfB).symm
  have hTB : T f = ∫ y : ↥B, (f : Ω → 𝕜) y.1 * B.dualSlice T y ∂B.subMeasure := by
    conv_lhs => rw [hf_eq]
    rw [← LinearIsometry.coe_toContinuousLinearMap, ← ContinuousLinearMap.comp_apply,
      ← Lp.integral_dualOneEquivSigmaFinite_symm_mul, ← B.dualSlice_def]
    refine integral_congr_ae ((B.coeFn_restrictL1 f).mono fun y hy ↦ ?_)
    dsimp only at hy ⊢
    rw [hy, mul_comm]
  rw [hTB, Lp.toDual_apply]
  have hInt := (integral_subMeasure_mul_eq_of_le hAB (A.extZeroLp_ae_zero_compl h)
    (SigmaFiniteSets.coeFn_restrictLp (𝕜 := 𝕜) hAB (B.dualSlice T))).symm
  rw [hInt]
  refine integral_congr_ae ((A.coeFn_extZeroLp_subMeasure h).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, mul_comm]

namespace MeasureGerm

/-- Measure germ constructed from a continuous linear functional `T : StrongDual ℝ (Lp ℝ 1 μ)` by
applying the σ-finite `L¹` duality theorem to each subspace `A : SigmaFiniteSets μ`. -/
def ofDual (T : StrongDual ℝ (Lp ℝ 1 μ)) : MeasureGerm μ :=
  ofConsistentLp (fun A ↦ A.dualSlice T) ⟨‖T‖, fun A ↦ A.norm_dualSlice_le T⟩ fun A B ↦
    (SigmaFiniteSets.coeFn_restrictLp (𝕜 := ℝ) (inf_le_left : A ⊓ B ≤ A) (A.dualSlice T)).symm.trans
      ((Lp.ext_iff.mp ((SigmaFiniteSets.restrictLp_dualSlice inf_le_left T).trans
        (SigmaFiniteSets.restrictLp_dualSlice inf_le_right T).symm)).trans
        (SigmaFiniteSets.coeFn_restrictLp (𝕜 := ℝ) (inf_le_right : A ⊓ B ≤ B) (B.dualSlice T)))

/-- Unfolding equation for `(MeasureGerm.ofDual T).fn`. -/
theorem ofDual_fn (T : StrongDual ℝ (Lp ℝ 1 μ)) (A : SigmaFiniteSets μ) (x : ↥A) :
    (ofDual T).fn A x = ((A.dualSlice T x : ℝ) : EReal) :=
  rfl

/-- For any `A : SigmaFiniteSets μ` and `f : Lp ℝ 1 μ` vanishing `μ`-almost everywhere outside `A`,
`T f` is given by integrating `f` against the slice `(MeasureGerm.ofDual T).fn A` on `A`. -/
theorem integral_ofDual_eq_of_ae_zero_compl (T : StrongDual ℝ (Lp ℝ 1 μ))
    (A : SigmaFiniteSets μ) {f : Lp ℝ 1 μ}
    (hf : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0) :
    T f = ∫ x : ↥A, (f : Ω → ℝ) x.1 * ((ofDual T).fn A x).toReal ∂A.subMeasure := by
  conv_lhs => rw [← A.extZeroLp_restrictL1_of_ae_zero_compl hf]
  rw [← LinearIsometry.coe_toContinuousLinearMap, ← ContinuousLinearMap.comp_apply,
    ← Lp.integral_dualOneEquivSigmaFinite_symm_mul, ← A.dualSlice_def]
  refine integral_congr_ae ((A.coeFn_restrictL1 f).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [ofDual_fn, EReal.toReal_coe, hx, mul_comm]

/-- For any `A : SigmaFiniteSets μ` and `f : Lp ℝ 1 μ` with `Function.support (f : Ω → ℝ) ⊆ A`,
`T f` is given by integrating `f` against the slice `(MeasureGerm.ofDual T).fn A` on `A`. -/
theorem integral_ofDual_eq_of_support_subset (T : StrongDual ℝ (Lp ℝ 1 μ))
    (A : SigmaFiniteSets μ) {f : Lp ℝ 1 μ}
    (hsupp : Function.support (f : Ω → ℝ) ⊆ (A : Set Ω)) :
    T f = ∫ x : ↥A, (f : Ω → ℝ) x.1 * ((ofDual T).fn A x).toReal ∂A.subMeasure :=
  integral_ofDual_eq_of_ae_zero_compl T A <|
    (ae_restrict_mem A.measurableSet_coe.compl).mono fun _ hω ↦
      Function.notMem_support.mp fun hmem ↦ hω (hsupp hmem)

/-- For any measurable subset `t ⊆ ↥A` of finite subspace measure, the set integral of
`((MeasureGerm.ofDual T).fn A ·).toReal` over `t` equals `T` applied to the zero-extended indicator
function of `t`. -/
theorem setIntegral_ofDual_eq (T : StrongDual ℝ (Lp ℝ 1 μ)) (A : SigmaFiniteSets μ)
    {t : Set ↥A} (ht : MeasurableSet t) (hμt : A.subMeasure t ≠ ∞) :
    ∫ x in t, ((ofDual T).fn A x).toReal ∂A.subMeasure =
      T (A.extZeroLp (indicatorConstLp 1 ht hμt (1 : ℝ))) := by
  have hpair := Lp.toDual_indicatorConstLp (q' := 1) (A.dualSlice T) ht hμt (1 : ℝ)
  rw [mul_one, A.dualSlice_def, Lp.toDual_dualOneEquivSigmaFinite_symm,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← A.dualSlice_def] at hpair
  rw [hpair]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ofDual_fn, EReal.toReal_coe]

/-- The functional induced by `MeasureGerm.ofDual T` equals `T`. -/
@[simp, grind =]
theorem toDual_ofDual (T : StrongDual ℝ (Lp ℝ 1 μ)) : (ofDual T).toDual = T := by
  ext f
  rw [toDual_apply, evalLp_def]
  exact (integral_ofDual_eq_of_support_subset T (SigmaFiniteSets.supportLp f) fun _ h ↦ h).symm

/-- The germ norm of `MeasureGerm.ofDual T` equals the operator norm `‖T‖`. -/
@[simp]
theorem norm_ofDual (T : StrongDual ℝ (Lp ℝ 1 μ)) : ‖ofDual T‖ = ‖T‖ := by
  rw [← (ofDual T).norm_toDual, toDual_ofDual]

/-- Reconstructing a germ via `MeasureGerm.ofDual` from `G.toDual` yields a germ equivalent (`≈`)
to `G`. -/
theorem ofDual_toDual_equiv (G : MeasureGerm μ) : ofDual G.toDual ≈ G := by
  rw [← LInftyInfty.mk_eq_mk_iff]
  refine LInftyInfty.ext_toLpSlice fun A ↦ ?_
  rw [ofDual, toLpSlice_mk_ofConsistentLp, A.dualSlice_def, G.toDual_comp_extZeroLp A,
    Lp.dualOneEquivSigmaFinite_symm_toDual]

end MeasureGerm

end DualToGerm

/-! ### 6. Isometric Isomorphism $(L_1)^* \simeq L_{\infty\infty}$ and $\sigma$-Finite Case -/

namespace LInftyInfty

section DualIsomorphism

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Linear isometric isomorphism between the measure-germ Banach space `LInftyInfty μ` and the
continuous dual `StrongDual ℝ (Lp ℝ 1 μ)` for any measure space `(Ω, μ)`. -/
def dualOneEquiv (μ : Measure Ω) : LInftyInfty μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ) where
  toLinearEquiv :=
    { toLinearMap := toDual.toLinearMap
      invFun := fun T ↦ mk (MeasureGerm.ofDual T)
      left_inv := ind fun G ↦ sound (MeasureGerm.ofDual_toDual_equiv G)
      right_inv := fun T ↦ MeasureGerm.toDual_ofDual T }
  norm_map' := toDual.norm_map

@[simp]
theorem coe_dualOneEquiv (μ : Measure Ω) :
    ⇑(dualOneEquiv μ) = ⇑(toDual (μ := μ)) :=
  rfl

/-- Evaluation of `LInftyInfty.dualOneEquiv` on an element of `LInftyInfty μ`. -/
theorem dualOneEquiv_apply {μ : Measure Ω} (x : LInftyInfty μ) :
    dualOneEquiv μ x = toDual x :=
  rfl

/-- Evaluation of `LInftyInfty.dualOneEquiv` on a quotient class `LInftyInfty.mk G`. -/
theorem dualOneEquiv_mk {μ : Measure Ω} (G : MeasureGerm μ) :
    dualOneEquiv μ (mk G) = G.toDual :=
  rfl

@[simp, grind =]
theorem dualOneEquiv_symm_apply {μ : Measure Ω} (T : StrongDual ℝ (Lp ℝ 1 μ)) :
    (dualOneEquiv μ).symm T = mk (MeasureGerm.ofDual T) :=
  rfl

/-- Reconstructing the equivalence class of `x : LInftyInfty μ` from `x.toDual` recovers `x`. -/
@[simp, grind =]
theorem mk_ofDual_toDual {μ : Measure Ω} (x : LInftyInfty μ) :
    mk (MeasureGerm.ofDual (toDual x)) = x :=
  ind (fun G ↦ sound (MeasureGerm.ofDual_toDual_equiv G)) x

/-- Left-inverse law `(dualOneEquiv μ).symm (toDual x) = x`. -/
theorem dualOneEquiv_symm_toDual {μ : Measure Ω} (x : LInftyInfty μ) :
    (dualOneEquiv μ).symm (toDual x) = x :=
  mk_ofDual_toDual x

/-- Right-inverse law `toDual ((dualOneEquiv μ).symm T) = T`. -/
theorem toDual_dualOneEquiv_symm {μ : Measure Ω} (T : StrongDual ℝ (Lp ℝ 1 μ)) :
    toDual ((dualOneEquiv μ).symm T) = T :=
  MeasureGerm.toDual_ofDual T

/-- Evaluating `LInftyInfty.toDual (LInftyInfty.ofLpTop g)` on `f : Lp ℝ 1 μ` integrates `g * f`
against `μ` (valid on an arbitrary measure space). -/
@[simp]
theorem toDual_ofLpTop_apply {μ : Measure Ω} (g : Lp ℝ ∞ μ) (f : Lp ℝ 1 μ) :
    toDual (ofLpTop g) f = ∫ ω, (g : Ω → ℝ) ω * (f : Ω → ℝ) ω ∂μ := by
  let F := SigmaFiniteSets.supportLp f
  rw [ofLpTop_eq_mk, toDual_mk, MeasureGerm.toDual_apply, MeasureGerm.evalLp_def]
  have hreal : ∀ x : ↥F,
      (f : Ω → ℝ) x.1 * ((MeasureGerm.ofLpTop g).fn F x).toReal =
        (g : Ω → ℝ) x.1 * (f : Ω → ℝ) x.1 := fun x ↦ by
    rw [MeasureGerm.ofLpTop_fn, EReal.toReal_coe, mul_comm]
  rw [integral_congr_ae (ae_of_all _ hreal),
    F.integral_subMeasure (fun ω ↦ (g : Ω → ℝ) ω * (f : Ω → ℝ) ω),
    ← integral_indicator F.measurableSet_coe]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hF : ω ∈ (F : Set Ω)
  · exact indicator_of_mem hF _
  · have hf0 : (f : Ω → ℝ) ω = 0 := not_not.mp hF
    rw [indicator_of_notMem hF]
    dsimp only
    rw [hf0, mul_zero]

/-- On a σ-finite measure space, `LInftyInfty.toDual ∘ LInftyInfty.ofLpTop` coincides with
`Lp.dualOneEquivSigmaFinite ℝ μ`. -/
theorem toDual_ofLpTop {μ : Measure Ω} [SigmaFinite μ] (g : Lp ℝ ∞ μ) :
    toDual (ofLpTop g) = Lp.dualOneEquivSigmaFinite ℝ μ g := by
  ext f
  rw [toDual_ofLpTop_apply, Lp.dualOneEquivSigmaFinite_apply]

/-- On a σ-finite measure space, `LInftyInfty.ofLpTop : Lp ℝ ∞ μ →L[ℝ] LInftyInfty μ` is an
isometry. -/
theorem norm_ofLpTop_eq {μ : Measure Ω} [SigmaFinite μ] (g : Lp ℝ ∞ μ) :
    ‖ofLpTop g‖ = ‖g‖ := by
  rw [← toDual.norm_map (ofLpTop g), toDual_ofLpTop, LinearIsometryEquiv.norm_map]

/-- Left-inverse property for `LInftyInfty.sigmaFiniteEquiv` on a σ-finite measure space. -/
theorem sigmaFiniteEquiv_left_inv {μ : Measure Ω} [SigmaFinite μ] (g : Lp ℝ ∞ μ) :
    (Lp.dualOneEquivSigmaFinite ℝ μ).symm (dualOneEquiv μ (ofLpTop g)) = g := by
  rw [dualOneEquiv_apply, toDual_ofLpTop, LinearIsometryEquiv.symm_apply_apply]

/-- Right-inverse property for `LInftyInfty.sigmaFiniteEquiv` on a σ-finite measure space. -/
theorem sigmaFiniteEquiv_right_inv {μ : Measure Ω} [SigmaFinite μ] (x : LInftyInfty μ) :
    ofLpTop ((Lp.dualOneEquivSigmaFinite ℝ μ).symm (dualOneEquiv μ x)) = x := by
  apply toDual.injective
  rw [toDual_ofLpTop, LinearIsometryEquiv.apply_symm_apply, dualOneEquiv_apply]

/-- On a σ-finite measure space `(Ω, μ)`, `LInftyInfty.ofLpTop` promotes to a linear isometric
isomorphism `Lp ℝ ∞ μ ≃ₗᵢ[ℝ] LInftyInfty μ`. -/
def sigmaFiniteEquiv (μ : Measure Ω) [SigmaFinite μ] : Lp ℝ ∞ μ ≃ₗᵢ[ℝ] LInftyInfty μ where
  toLinearEquiv :=
    { toLinearMap := ofLpTop.toLinearMap
      invFun := fun x ↦ (Lp.dualOneEquivSigmaFinite ℝ μ).symm (dualOneEquiv μ x)
      left_inv := sigmaFiniteEquiv_left_inv
      right_inv := sigmaFiniteEquiv_right_inv }
  norm_map' := norm_ofLpTop_eq

@[simp]
theorem coe_sigmaFiniteEquiv (μ : Measure Ω) [SigmaFinite μ] :
    ⇑(sigmaFiniteEquiv μ) = ⇑(ofLpTop (μ := μ)) :=
  rfl

/-- Evaluation of `LInftyInfty.sigmaFiniteEquiv` agrees with `LInftyInfty.ofLpTop`. -/
theorem sigmaFiniteEquiv_apply {μ : Measure Ω} [SigmaFinite μ] (g : Lp ℝ ∞ μ) :
    sigmaFiniteEquiv μ g = ofLpTop g :=
  rfl

/-- Compatibility of `LInftyInfty.sigmaFiniteEquiv` with `LInftyInfty.dualOneEquiv` and
`Lp.dualOneEquivSigmaFinite`. -/
theorem sigmaFiniteEquiv_trans_dualOneEquiv (μ : Measure Ω) [SigmaFinite μ] :
    (sigmaFiniteEquiv μ).trans (dualOneEquiv μ) = Lp.dualOneEquivSigmaFinite ℝ μ :=
  LinearIsometryEquiv.ext fun g ↦ toDual_ofLpTop g

end DualIsomorphism

end LInftyInfty

/-! ### 7. Extension to General `RCLike` ($\mathbb{R}$ and $\mathbb{C}$) Scalar Fields -/

section ScalarFieldExtension

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Banach space `L_{∞,∞}(μ; 𝕜)` of consistent, uniformly norm-bounded families of
`𝕜`-valued `L∞` slices `u : (A : SigmaFiniteSets μ) → Lp 𝕜 ∞ A.subMeasure` for `[RCLike 𝕜]`
(covering both `𝕜 = ℝ` and `𝕜 = ℂ`). -/
@[ext]
structure ScalarLInftyInfty (𝕜 : Type*) [RCLike 𝕜] (μ : Measure Ω) where
  /-- The `L∞(A; 𝕜)` slice on each σ-finite measurable set `A : SigmaFiniteSets μ`. -/
  slice : (A : SigmaFiniteSets μ) → Lp 𝕜 ∞ A.subMeasure
  /-- Uniform boundedness of slice norms `{‖slice A‖ : A ∈ 𝒮(μ)}` in `ℝ`. -/
  bddAbove_range_norm : BddAbove (Set.range fun A : SigmaFiniteSets μ ↦ ‖slice A‖)
  /-- Consistency of slices under inclusion: whenever `A ≤ B`, restricting `slice B` to `A`
  yields `slice A`. -/
  consistent : ∀ ⦃A B : SigmaFiniteSets μ⦄ (hAB : A ≤ B),
    SigmaFiniteSets.restrictLp (𝕜 := 𝕜) hAB (slice B) = slice A

namespace ScalarLInftyInfty

variable {𝕜 : Type*} [RCLike 𝕜] {μ : Measure Ω}

/-- Pairwise intersection consistency of `ScalarLInftyInfty` slices on `A ⊓ B`. -/
theorem consistent_inf (u : ScalarLInftyInfty 𝕜 μ) (A B : SigmaFiniteSets μ) :
    (fun x : ↥(A ⊓ B) ↦ u.slice A ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).1⟩) =ᵐ[(A ⊓ B).subMeasure]
      (fun x : ↥(A ⊓ B) ↦ u.slice B ⟨x.1, (SigmaFiniteSets.mem_inf.mp x.2).2⟩) := by
  have heq : SigmaFiniteSets.restrictLp (𝕜 := 𝕜) (inf_le_left : A ⊓ B ≤ A) (u.slice A) =
      SigmaFiniteSets.restrictLp (𝕜 := 𝕜) (inf_le_right : A ⊓ B ≤ B) (u.slice B) :=
    (u.consistent inf_le_left).trans (u.consistent inf_le_right).symm
  exact (SigmaFiniteSets.coeFn_restrictLp (𝕜 := 𝕜) inf_le_left (u.slice A)).symm.trans
    ((Lp.ext_iff.mp heq).trans
      (SigmaFiniteSets.coeFn_restrictLp (𝕜 := 𝕜) inf_le_right (u.slice B)))

/-- Zero element of `ScalarLInftyInfty 𝕜 μ`. -/
instance instZero : Zero (ScalarLInftyInfty 𝕜 μ) where
  zero :=
    { slice := fun _ ↦ 0
      bddAbove_range_norm := ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩
      consistent := fun _ _ hAB ↦ map_zero (SigmaFiniteSets.restrictLp (𝕜 := 𝕜) hAB) }

@[simp, grind =]
theorem zero_slice (A : SigmaFiniteSets μ) : (0 : ScalarLInftyInfty 𝕜 μ).slice A = 0 := rfl

/-- `ScalarLInftyInfty 𝕜 μ` is inhabited by `0`. -/
instance instInhabited : Inhabited (ScalarLInftyInfty 𝕜 μ) := ⟨0⟩

/-- Addition of consistent bounded slice families in `ScalarLInftyInfty 𝕜 μ`. -/
instance instAdd : Add (ScalarLInftyInfty 𝕜 μ) where
  add u v :=
    { slice := fun A ↦ u.slice A + v.slice A
      bddAbove_range_norm := by
        obtain ⟨Cu, hCu⟩ := u.bddAbove_range_norm
        obtain ⟨Cv, hCv⟩ := v.bddAbove_range_norm
        refine ⟨Cu + Cv, ?_⟩
        rintro _ ⟨A, rfl⟩
        exact (norm_add_le _ _).trans
          (add_le_add (hCu (mem_range_self A)) (hCv (mem_range_self A)))
      consistent := fun _ _ hAB ↦ by
        rw [map_add, u.consistent hAB, v.consistent hAB] }

@[simp, grind =]
theorem add_slice (u v : ScalarLInftyInfty 𝕜 μ) (A : SigmaFiniteSets μ) :
    (u + v).slice A = u.slice A + v.slice A := rfl

/-- Negation in `ScalarLInftyInfty 𝕜 μ`. -/
instance instNeg : Neg (ScalarLInftyInfty 𝕜 μ) where
  neg u :=
    { slice := fun A ↦ -u.slice A
      bddAbove_range_norm := by
        obtain ⟨C, hC⟩ := u.bddAbove_range_norm
        refine ⟨C, ?_⟩
        rintro _ ⟨A, rfl⟩
        simpa only [norm_neg] using hC (mem_range_self A)
      consistent := fun _ _ hAB ↦ by rw [map_neg, u.consistent hAB] }

@[simp, grind =]
theorem neg_slice (u : ScalarLInftyInfty 𝕜 μ) (A : SigmaFiniteSets μ) :
    (-u).slice A = -u.slice A := rfl

/-- Subtraction in `ScalarLInftyInfty 𝕜 μ`. -/
instance instSub : Sub (ScalarLInftyInfty 𝕜 μ) where
  sub u v := u + -v

@[simp, grind =]
theorem sub_slice (u v : ScalarLInftyInfty 𝕜 μ) (A : SigmaFiniteSets μ) :
    (u - v).slice A = u.slice A - v.slice A :=
  (sub_eq_add_neg (u.slice A) (v.slice A)).symm

/-- Scalar multiplication by `c : 𝕜` on `ScalarLInftyInfty 𝕜 μ`. -/
instance instSMul : SMul 𝕜 (ScalarLInftyInfty 𝕜 μ) where
  smul c u :=
    { slice := fun A ↦ c • u.slice A
      bddAbove_range_norm := by
        obtain ⟨C, hC⟩ := u.bddAbove_range_norm
        refine ⟨‖c‖ * C, ?_⟩
        rintro _ ⟨A, rfl⟩
        dsimp only
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hC (mem_range_self A)) (_root_.norm_nonneg c)
      consistent := fun _ _ hAB ↦ by rw [map_smul, u.consistent hAB] }

@[simp, grind =]
theorem smul_slice (c : 𝕜) (u : ScalarLInftyInfty 𝕜 μ) (A : SigmaFiniteSets μ) :
    (c • u).slice A = c • u.slice A := rfl

/-- Additive commutative group structure on `ScalarLInftyInfty 𝕜 μ`. -/
instance instAddCommGroup : AddCommGroup (ScalarLInftyInfty 𝕜 μ) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc u v w :=
    ScalarLInftyInfty.ext (funext fun A ↦ add_assoc (u.slice A) (v.slice A) (w.slice A))
  zero_add u := ScalarLInftyInfty.ext (funext fun A ↦ zero_add (u.slice A))
  add_zero u := ScalarLInftyInfty.ext (funext fun A ↦ add_zero (u.slice A))
  neg_add_cancel u := ScalarLInftyInfty.ext (funext fun A ↦ neg_add_cancel (u.slice A))
  add_comm u v := ScalarLInftyInfty.ext (funext fun A ↦ add_comm (u.slice A) (v.slice A))
  sub_eq_add_neg _ _ := rfl

/-- Supremum norm `‖u‖ = sSup (Set.range fun A ↦ ‖u.slice A‖)` on `ScalarLInftyInfty 𝕜 μ`. -/
instance instNorm : Norm (ScalarLInftyInfty 𝕜 μ) where
  norm u := sSup (Set.range fun A : SigmaFiniteSets μ ↦ ‖u.slice A‖)

/-- Unfolding equation for the norm on `ScalarLInftyInfty 𝕜 μ`. -/
theorem norm_def (u : ScalarLInftyInfty 𝕜 μ) :
    ‖u‖ = sSup (Set.range fun A : SigmaFiniteSets μ ↦ ‖u.slice A‖) := rfl

/-- Each slice norm `‖u.slice A‖` is bounded by `‖u‖`. -/
theorem norm_slice_le (u : ScalarLInftyInfty 𝕜 μ) (A : SigmaFiniteSets μ) :
    ‖u.slice A‖ ≤ ‖u‖ :=
  le_csSup u.bddAbove_range_norm (mem_range_self A)

/-- Nonnegativity of the norm on `ScalarLInftyInfty 𝕜 μ`. -/
theorem norm_nonneg (u : ScalarLInftyInfty 𝕜 μ) : 0 ≤ ‖u‖ :=
  (_root_.norm_nonneg (u.slice ⊥)).trans (u.norm_slice_le ⊥)

/-- `‖u‖ ≤ C` if and only if `‖u.slice A‖ ≤ C` for every `A : SigmaFiniteSets μ`. -/
theorem norm_le_iff {u : ScalarLInftyInfty 𝕜 μ} {C : ℝ} :
    ‖u‖ ≤ C ↔ ∀ A : SigmaFiniteSets μ, ‖u.slice A‖ ≤ C := by
  rw [norm_def, csSup_le_iff u.bddAbove_range_norm (range_nonempty _), forall_mem_range]

/-- The slice norm of any `u : ScalarLInftyInfty 𝕜 μ` over `⊥ = ∅` is zero. -/
@[simp]
theorem norm_bot_slice (u : ScalarLInftyInfty 𝕜 μ) : ‖u.slice ⊥‖ = 0 := by
  let g : ↥(⊥ : SigmaFiniteSets μ) → 𝕜 := u.slice ⊥
  change (eLpNorm g ∞ (⊥ : SigmaFiniteSets μ).subMeasure).toReal = 0
  rw [SigmaFiniteSets.subMeasure_bot, eLpNorm_measure_zero, ENNReal.toReal_zero]

/-- Normed additive commutative group structure on `ScalarLInftyInfty 𝕜 μ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ScalarLInftyInfty 𝕜 μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := le_antisymm (norm_le_iff.mpr fun _ ↦ by simp) (norm_nonneg 0)
      add_le' := fun u v ↦ norm_le_iff.mpr fun A ↦
        (norm_add_le (u.slice A) (v.slice A)).trans
          (add_le_add (u.norm_slice_le A) (v.norm_slice_le A))
      neg' := fun u ↦ by
        simp only [norm_def, neg_slice, _root_.norm_neg]
      eq_zero_of_map_eq_zero' := fun u hu ↦ ScalarLInftyInfty.ext <| funext fun A ↦
        norm_eq_zero.mp <| le_antisymm ((u.norm_slice_le A).trans hu.le) (_root_.norm_nonneg _) }

/-- Normed vector space structure over `𝕜` on `ScalarLInftyInfty 𝕜 μ`. -/
instance instNormedSpace : NormedSpace 𝕜 (ScalarLInftyInfty 𝕜 μ) where
  one_smul u := ScalarLInftyInfty.ext (funext fun A ↦ one_smul 𝕜 (u.slice A))
  mul_smul a b u := ScalarLInftyInfty.ext (funext fun A ↦ mul_smul a b (u.slice A))
  smul_zero a := ScalarLInftyInfty.ext (funext fun _ ↦ smul_zero a)
  smul_add a u v := ScalarLInftyInfty.ext (funext fun A ↦ smul_add a (u.slice A) (v.slice A))
  add_smul a b u := ScalarLInftyInfty.ext (funext fun A ↦ add_smul a b (u.slice A))
  zero_smul u := ScalarLInftyInfty.ext (funext fun A ↦ zero_smul 𝕜 (u.slice A))
  norm_smul_le c u := norm_le_iff.mpr fun A ↦ by
    rw [smul_slice, norm_smul]
    exact mul_le_mul_of_nonneg_left (u.norm_slice_le A) (_root_.norm_nonneg c)

/-- Continuous linear slice projection `(u : ScalarLInftyInfty 𝕜 μ) ↦ u.slice A`. -/
def sliceCLM (A : SigmaFiniteSets μ) : ScalarLInftyInfty 𝕜 μ →L[𝕜] Lp 𝕜 ∞ A.subMeasure :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.slice A
      map_add' := fun u v ↦ add_slice u v A
      map_smul' := fun c u ↦ smul_slice c u A }
    1
    fun u ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using u.norm_slice_le A

@[simp, grind =]
theorem sliceCLM_apply (A : SigmaFiniteSets μ) (u : ScalarLInftyInfty 𝕜 μ) :
    sliceCLM A u = u.slice A := rfl

/-- Completeness (`CompleteSpace`) of `ScalarLInftyInfty 𝕜 μ`. -/
instance instCompleteSpace : CompleteSpace (ScalarLInftyInfty 𝕜 μ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have h_cauchy (A : SigmaFiniteSets μ) : CauchySeq (fun n ↦ (x n).slice A) :=
    (sliceCLM (𝕜 := 𝕜) A).lipschitzWith.cauchySeq_comp hx
  choose w hw using fun A ↦ cauchySeq_tendsto_of_complete (h_cauchy A)
  obtain ⟨C, hC⟩ := hx.isBounded_range.exists_norm_le
  have hbdd : BddAbove (Set.range fun A : SigmaFiniteSets μ ↦ ‖w A‖) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨A, rfl⟩
    exact le_of_tendsto' (hw A).norm fun n ↦
      ((x n).norm_slice_le A).trans (hC (x n) (mem_range_self n))
  have hcons : ∀ ⦃A B : SigmaFiniteSets μ⦄ (hAB : A ≤ B),
      SigmaFiniteSets.restrictLp (𝕜 := 𝕜) hAB (w B) = w A := fun A B hAB ↦ by
    have h1 : Tendsto (fun n ↦ SigmaFiniteSets.restrictLp (𝕜 := 𝕜) hAB ((x n).slice B))
        atTop (𝓝 (SigmaFiniteSets.restrictLp (𝕜 := 𝕜) hAB (w B))) :=
      ((SigmaFiniteSets.restrictLp (𝕜 := 𝕜) hAB).continuous.tendsto (w B)).comp (hw B)
    have h2 : (fun n ↦ SigmaFiniteSets.restrictLp (𝕜 := 𝕜) hAB ((x n).slice B)) =
        fun n ↦ (x n).slice A := funext fun n ↦ (x n).consistent hAB
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hw A)
  let z : ScalarLInftyInfty 𝕜 μ := ⟨w, hbdd, hcons⟩
  refine ⟨z, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_iff.mpr fun A ↦ ?_).trans_lt (half_lt_self hε)
  have hlim : Tendsto (fun m ↦ ‖(x n).slice A - (x m).slice A‖) atTop
      (𝓝 ‖(x n).slice A - w A‖) :=
    (tendsto_const_nhds.sub (hw A)).norm
  rw [sub_slice]
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [← sub_slice]
  refine ((x n - x m).norm_slice_le A).trans ?_
  rw [← dist_eq_norm]
  exact (hN n hn m hm).le

/-- Evaluation of `u : ScalarLInftyInfty 𝕜 μ` on `f : Lp 𝕜 1 μ` on `F = supportLp f`. -/
def evalLp (u : ScalarLInftyInfty 𝕜 μ) (f : Lp 𝕜 1 μ) : 𝕜 :=
  Lp.toDual 𝕜 (SigmaFiniteSets.supportLp f).subMeasure ∞ 1
    (u.slice (SigmaFiniteSets.supportLp f)) ((SigmaFiniteSets.supportLp f).restrictL1 f)

/-- Unfolding equation for `ScalarLInftyInfty.evalLp`. -/
theorem evalLp_def (u : ScalarLInftyInfty 𝕜 μ) (f : Lp 𝕜 1 μ) :
    u.evalLp f =
      Lp.toDual 𝕜 (SigmaFiniteSets.supportLp f).subMeasure ∞ 1
        (u.slice (SigmaFiniteSets.supportLp f)) ((SigmaFiniteSets.supportLp f).restrictL1 f) :=
  rfl

/-- Support flexibility of `ScalarLInftyInfty.evalLp`: for any `A : SigmaFiniteSets μ` outside
which `f` vanishes `μ`-almost everywhere, `u.evalLp f` agrees with the `L∞`–`L¹` pairing on `A`. -/
theorem evalLp_eq_of_ae_zero_compl (u : ScalarLInftyInfty 𝕜 μ) {f : Lp 𝕜 1 μ}
    (A : SigmaFiniteSets μ) (hfA : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f : Ω → 𝕜) ω = 0) :
    u.evalLp f = Lp.toDual 𝕜 A.subMeasure ∞ 1 (u.slice A) (A.restrictL1 f) := by
  let F := SigmaFiniteSets.supportLp f
  let C := F ⊔ A
  have hfF : ∀ᵐ ω ∂μ.restrict (F : Set Ω)ᶜ, (f : Ω → 𝕜) ω = 0 :=
    (ae_restrict_mem F.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω
  have h_le : ∀ {D : SigmaFiniteSets μ} (hDC : D ≤ C),
      (∀ᵐ ω ∂μ.restrict (D : Set Ω)ᶜ, (f : Ω → 𝕜) ω = 0) →
      Lp.toDual 𝕜 D.subMeasure ∞ 1 (u.slice D) (D.restrictL1 f) =
        ∫ y : ↥C, (f : Ω → 𝕜) y.1 * u.slice C y ∂C.subMeasure := fun {D} hDC hfD ↦ by
    rw [Lp.toDual_apply]
    have hcongr : (fun x : ↥D ↦ u.slice D x * (D.restrictL1 f) x) =ᵐ[D.subMeasure]
        fun x : ↥D ↦ (f : Ω → 𝕜) x.1 * u.slice D x :=
      (D.coeFn_restrictL1 f).mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [hx, mul_comm]
    rw [integral_congr_ae hcongr]
    have hconsD : (u.slice D : ↥D → 𝕜) =ᵐ[D.subMeasure] fun x : ↥D ↦ u.slice C ⟨x.1, hDC x.2⟩ :=
      (Lp.ext_iff.mp (u.consistent hDC)).symm.trans
        (SigmaFiniteSets.coeFn_restrictLp (𝕜 := 𝕜) hDC (u.slice C))
    exact integral_subMeasure_mul_eq_of_le hDC hfD hconsD
  exact (h_le le_sup_left hfF).trans (h_le le_sup_right hfA).symm

/-- Continuous linear functional on `Lp 𝕜 1 μ` induced by `u : ScalarLInftyInfty 𝕜 μ`. -/
def evalLpCLM (u : ScalarLInftyInfty 𝕜 μ) : StrongDual 𝕜 (Lp 𝕜 1 μ) :=
  LinearMap.mkContinuous
    { toFun := u.evalLp
      map_add' := fun f₁ f₂ ↦ by
        let A := SigmaFiniteSets.supportLp f₁ ⊔ SigmaFiniteSets.supportLp f₂
        have hf₁ : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f₁ : Ω → 𝕜) ω = 0 :=
          (ae_restrict_mem A.measurableSet_coe.compl).mono fun _ hω ↦
            not_not.mp fun h ↦ hω (Or.inl h)
        have hf₂ : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f₂ : Ω → 𝕜) ω = 0 :=
          (ae_restrict_mem A.measurableSet_coe.compl).mono fun _ hω ↦
            not_not.mp fun h ↦ hω (Or.inr h)
        have hf₁₂ : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, ((f₁ + f₂ : Lp 𝕜 1 μ) : Ω → 𝕜) ω = 0 := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f₁ f₂), hf₁, hf₂] with ω hadd h₁ h₂
          rw [hadd, Pi.add_apply, h₁, h₂, add_zero]
        rw [u.evalLp_eq_of_ae_zero_compl A hf₁₂, u.evalLp_eq_of_ae_zero_compl A hf₁,
          u.evalLp_eq_of_ae_zero_compl A hf₂, map_add, map_add]
      map_smul' := fun c f ↦ by
        let A := SigmaFiniteSets.supportLp f
        have hf : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, (f : Ω → 𝕜) ω = 0 :=
          (ae_restrict_mem A.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω
        have hcf : ∀ᵐ ω ∂μ.restrict (A : Set Ω)ᶜ, ((c • f : Lp 𝕜 1 μ) : Ω → 𝕜) ω = 0 := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f), hf] with ω hsmul h₀
          rw [hsmul, Pi.smul_apply, h₀, smul_zero]
        rw [RingHom.id_apply, u.evalLp_eq_of_ae_zero_compl A hcf,
          u.evalLp_eq_of_ae_zero_compl A hf, map_smul, map_smul] }
    ‖u‖
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, evalLp]
      let F := SigmaFiniteSets.supportLp f
      calc ‖Lp.toDual 𝕜 F.subMeasure ∞ 1 (u.slice F) (F.restrictL1 f)‖
          ≤ ‖Lp.toDual 𝕜 F.subMeasure ∞ 1 (u.slice F)‖ * ‖F.restrictL1 f‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖u.slice F‖ * ‖F.restrictL1 f‖ := by rw [(Lp.toDual 𝕜 F.subMeasure ∞ 1).norm_map]
        _ ≤ ‖u‖ * ‖f‖ := mul_le_mul (u.norm_slice_le F) (F.norm_restrictL1_apply_le f)
            (_root_.norm_nonneg _) u.norm_nonneg

@[simp, grind =]
theorem evalLpCLM_apply (u : ScalarLInftyInfty 𝕜 μ) (f : Lp 𝕜 1 μ) :
    u.evalLpCLM f = u.evalLp f := rfl

/-- Operator norm of `ScalarLInftyInfty.evalLpCLM u` equals `‖u‖`. -/
@[simp]
theorem norm_evalLpCLM (u : ScalarLInftyInfty 𝕜 μ) : ‖u.evalLpCLM‖ = ‖u‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound u.evalLpCLM u.norm_nonneg fun f ↦ ?_
    rw [evalLpCLM_apply, evalLp_def]
    let F := SigmaFiniteSets.supportLp f
    calc ‖Lp.toDual 𝕜 F.subMeasure ∞ 1 (u.slice F) (F.restrictL1 f)‖
        ≤ ‖Lp.toDual 𝕜 F.subMeasure ∞ 1 (u.slice F)‖ * ‖F.restrictL1 f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖u.slice F‖ * ‖F.restrictL1 f‖ := by rw [(Lp.toDual 𝕜 F.subMeasure ∞ 1).norm_map]
      _ ≤ ‖u‖ * ‖f‖ := mul_le_mul (u.norm_slice_le F) (F.norm_restrictL1_apply_le f)
          (_root_.norm_nonneg _) u.norm_nonneg
  · rw [norm_le_iff]
    intro A
    have hcomp : ∀ h : Lp 𝕜 1 A.subMeasure,
        u.evalLpCLM (A.extZeroLp h) = Lp.toDual 𝕜 A.subMeasure ∞ 1 (u.slice A) h := fun h ↦ by
      rw [evalLpCLM_apply, u.evalLp_eq_of_ae_zero_compl A (A.extZeroLp_ae_zero_compl h),
        A.restrictL1_extZeroLp]
    rw [← (Lp.toDual 𝕜 A.subMeasure ∞ 1).norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (_root_.norm_nonneg u.evalLpCLM) fun h ↦ ?_
    rw [← hcomp h, ← A.extZeroLp.norm_map h]
    exact u.evalLpCLM.le_opNorm (A.extZeroLp h)

/-- Linear isometric embedding `ScalarLInftyInfty 𝕜 μ →ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ)`. -/
def toDual : ScalarLInftyInfty 𝕜 μ →ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ) where
  toFun := evalLpCLM
  map_add' u v := by
    ext f
    simp only [evalLpCLM_apply, evalLp_def, add_slice, map_add, add_apply]
  map_smul' c u := by
    ext f
    simp only [RingHom.id_apply, evalLpCLM_apply, evalLp_def, smul_slice, map_smul, smul_apply]
  norm_map' := norm_evalLpCLM

@[simp, grind =]
theorem toDual_apply (u : ScalarLInftyInfty 𝕜 μ) (f : Lp 𝕜 1 μ) :
    toDual u f = u.evalLp f := rfl

/-- Element of `ScalarLInftyInfty 𝕜 μ` induced by `T : StrongDual 𝕜 (Lp 𝕜 1 μ)`. -/
def ofDual (T : StrongDual 𝕜 (Lp 𝕜 1 μ)) : ScalarLInftyInfty 𝕜 μ where
  slice A := A.dualSlice T
  bddAbove_range_norm := ⟨‖T‖, by rintro _ ⟨A, rfl⟩; exact A.norm_dualSlice_le T⟩
  consistent := fun _ _ hAB ↦ SigmaFiniteSets.restrictLp_dualSlice hAB T

@[simp, grind =]
theorem ofDual_slice (T : StrongDual 𝕜 (Lp 𝕜 1 μ)) (A : SigmaFiniteSets μ) :
    (ofDual T).slice A = A.dualSlice T :=
  rfl

/-- Right-inverse law `toDual (ofDual T) = T` on `ScalarLInftyInfty 𝕜 μ`. -/
@[simp, grind =]
theorem toDual_ofDual (T : StrongDual 𝕜 (Lp 𝕜 1 μ)) : toDual (ofDual T) = T := by
  ext f
  let F := SigmaFiniteSets.supportLp f
  have hfF : ∀ᵐ ω ∂μ.restrict (F : Set Ω)ᶜ, (f : Ω → 𝕜) ω = 0 :=
    (ae_restrict_mem F.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω
  rw [toDual_apply, evalLp_def, ofDual_slice, F.dualSlice_def,
    Lp.toDual_dualOneEquivSigmaFinite_symm, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, F.extZeroLp_restrictL1_of_ae_zero_compl hfF]

/-- Left-inverse law `ofDual (toDual u) = u` on `ScalarLInftyInfty 𝕜 μ`. -/
@[simp, grind =]
theorem ofDual_toDual (u : ScalarLInftyInfty 𝕜 μ) : ofDual (toDual u) = u := by
  ext1
  funext A
  have hcomp : (toDual u).comp A.extZeroLp.toContinuousLinearMap =
      Lp.toDual 𝕜 A.subMeasure ∞ 1 (u.slice A) := by
    ext h
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, toDual_apply,
      u.evalLp_eq_of_ae_zero_compl A (A.extZeroLp_ae_zero_compl h), A.restrictL1_extZeroLp]
  rw [ofDual_slice, A.dualSlice_def, hcomp, Lp.dualOneEquivSigmaFinite_symm_toDual]

variable (𝕜 μ) in
/-- Linear isometric isomorphism between `ScalarLInftyInfty 𝕜 μ` and `StrongDual 𝕜 (Lp 𝕜 1 μ)` for
any `[RCLike 𝕜]` (in particular `𝕜 = ℂ` and `𝕜 = ℝ`) and any measure space `(Ω, μ)`. -/
def dualOneEquiv : ScalarLInftyInfty 𝕜 μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ) where
  toLinearEquiv :=
    { toLinearMap := toDual.toLinearMap
      invFun := ofDual
      left_inv := ofDual_toDual
      right_inv := toDual_ofDual }
  norm_map' := toDual.norm_map

@[simp]
theorem coe_dualOneEquiv :
    ⇑(dualOneEquiv 𝕜 μ) = ⇑(toDual : ScalarLInftyInfty 𝕜 μ →ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 1 μ)) :=
  rfl

@[simp, grind =]
theorem dualOneEquiv_symm_apply (T : StrongDual 𝕜 (Lp 𝕜 1 μ)) :
    (dualOneEquiv 𝕜 μ).symm T = ofDual T := rfl

/-- Map sending `u : ScalarLInftyInfty ℝ μ` to its quotient class in `LInftyInfty μ`. -/
def toLInftyInfty (u : ScalarLInftyInfty ℝ μ) : LInftyInfty μ :=
  LInftyInfty.mk (MeasureGerm.ofConsistentLp u.slice ⟨‖u‖, u.norm_slice_le⟩ u.consistent_inf)

/-- Map sending `x : LInftyInfty μ` to its slice family in `ScalarLInftyInfty ℝ μ`. -/
def ofLInftyInfty (x : LInftyInfty μ) : ScalarLInftyInfty ℝ μ where
  slice A := LInftyInfty.toLpSlice A x
  bddAbove_range_norm := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨A, rfl⟩
    exact LInftyInfty.norm_toLpSlice_apply_le A x
  consistent := fun _ _ hAB ↦ LInftyInfty.restrictLp_toLpSlice hAB x

/-- Additivity of `ScalarLInftyInfty.toLInftyInfty`. -/
theorem toLInftyInfty_add (u v : ScalarLInftyInfty ℝ μ) :
    (u + v).toLInftyInfty = u.toLInftyInfty + v.toLInftyInfty :=
  LInftyInfty.ext_toLpSlice fun A ↦ by
    rw [toLInftyInfty, toLInftyInfty, toLInftyInfty, map_add,
      MeasureGerm.toLpSlice_mk_ofConsistentLp, MeasureGerm.toLpSlice_mk_ofConsistentLp,
      MeasureGerm.toLpSlice_mk_ofConsistentLp, add_slice]

/-- Real scalar homogeneity of `ScalarLInftyInfty.toLInftyInfty`. -/
theorem toLInftyInfty_smul (c : ℝ) (u : ScalarLInftyInfty ℝ μ) :
    (c • u).toLInftyInfty = c • u.toLInftyInfty :=
  LInftyInfty.ext_toLpSlice fun A ↦ by
    rw [toLInftyInfty, toLInftyInfty, map_smul, MeasureGerm.toLpSlice_mk_ofConsistentLp,
      MeasureGerm.toLpSlice_mk_ofConsistentLp, smul_slice]

/-- Left-inverse law `ofLInftyInfty (toLInftyInfty u) = u`. -/
@[simp]
theorem ofLInftyInfty_toLInftyInfty (u : ScalarLInftyInfty ℝ μ) :
    ofLInftyInfty u.toLInftyInfty = u :=
  ScalarLInftyInfty.ext <| funext fun A ↦
    MeasureGerm.toLpSlice_mk_ofConsistentLp u.slice ⟨‖u‖, u.norm_slice_le⟩ u.consistent_inf A

/-- Right-inverse law `toLInftyInfty (ofLInftyInfty x) = x`. -/
@[simp]
theorem toLInftyInfty_ofLInftyInfty (x : LInftyInfty μ) :
    (ofLInftyInfty x).toLInftyInfty = x :=
  LInftyInfty.ext_toLpSlice fun A ↦
    MeasureGerm.toLpSlice_mk_ofConsistentLp _ _ _ A

/-- `ScalarLInftyInfty.toLInftyInfty` preserves norms. -/
@[simp]
theorem norm_toLInftyInfty (u : ScalarLInftyInfty ℝ μ) :
    ‖u.toLInftyInfty‖ = ‖u‖ := by
  rw [toLInftyInfty, LInftyInfty.norm_eq_sSup_toLpSlice, norm_def]
  congr 1; ext r; simp only [mem_range]
  refine exists_congr fun A ↦ ?_
  rw [MeasureGerm.toLpSlice_mk_ofConsistentLp]

/-- Linear isometric equivalence identifying the real specialization `ScalarLInftyInfty ℝ μ` with
the measure-germ quotient space `LInftyInfty μ`. -/
def realEquiv (μ : Measure Ω) : ScalarLInftyInfty ℝ μ ≃ₗᵢ[ℝ] LInftyInfty μ where
  toLinearEquiv :=
    { toFun := toLInftyInfty
      map_add' := toLInftyInfty_add
      map_smul' := fun c u ↦ by rw [RingHom.id_apply]; exact toLInftyInfty_smul c u
      invFun := ofLInftyInfty
      left_inv := ofLInftyInfty_toLInftyInfty
      right_inv := toLInftyInfty_ofLInftyInfty }
  norm_map' := norm_toLInftyInfty

@[simp, grind =]
theorem toLpSlice_realEquiv (u : ScalarLInftyInfty ℝ μ) (A : SigmaFiniteSets μ) :
    LInftyInfty.toLpSlice A (realEquiv μ u) = u.slice A :=
  MeasureGerm.toLpSlice_mk_ofConsistentLp u.slice ⟨‖u‖, u.norm_slice_le⟩ u.consistent_inf A

@[simp, grind =]
theorem realEquiv_symm_slice (x : LInftyInfty μ) (A : SigmaFiniteSets μ) :
    ((realEquiv μ).symm x).slice A = LInftyInfty.toLpSlice A x :=
  rfl

/-- Compatibility of `ScalarLInftyInfty.realEquiv` with `LInftyInfty.dualOneEquiv` and
`ScalarLInftyInfty.dualOneEquiv ℝ μ`. -/
theorem realEquiv_trans_dualOneEquiv (μ : Measure Ω) :
    (realEquiv μ).trans (LInftyInfty.dualOneEquiv μ) = dualOneEquiv ℝ μ := by
  refine LinearIsometryEquiv.ext fun u ↦ ContinuousLinearMap.ext fun f ↦ ?_
  let F := SigmaFiniteSets.supportLp f
  have hfF : ∀ᵐ ω ∂μ.restrict (F : Set Ω)ᶜ, (f : Ω → ℝ) ω = 0 :=
    (ae_restrict_mem F.measurableSet_coe.compl).mono fun ω hω ↦ not_not.mp hω
  change (MeasureGerm.ofConsistentLp u.slice ⟨‖u‖, u.norm_slice_le⟩ u.consistent_inf).evalLp f =
    u.evalLp f
  rw [MeasureGerm.evalLp_eq_lpToDual _ F hfF, MeasureGerm.toLpSlice_mk_ofConsistentLp, evalLp_def]

end ScalarLInftyInfty

end ScalarFieldExtension

end Papers.arxiv_2405_20360
