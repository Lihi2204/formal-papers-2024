module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. V. Tikhonov, "On mixing actions of locally compact groups", arXiv:2412.12352,
https://arxiv.org/abs/2412.12352. Original paper copyright (c) 2024 S. V. Tikhonov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2412_12352.GroupActions

/-!
# $\Gamma$-Mixing Actions, the Leash Metric $\mathrm{m}_{\mathcal{G},\Gamma}$, and Equivalent Bases

This module formalizes the space $\mathcal{M}_{\mathcal{G},\Gamma}$ of $\Gamma$-mixing
measure-preserving actions of a locally compact topological group $\mathcal{G}$, the leash metric
$\mathrm{m}_{\mathcal{G},\Gamma}$ and its completeness, separability, and Polishness, the compact
$H$-net criterion for strong mixing (including the $\mathbb{Z}$-mixing $\mathbb{R}$-action
specialization), and the alternative leash metric $\mathrm{w}_{\mathcal{G},\Gamma}$ together with
its partial pseudometrics $\mathrm{w}_{\mathcal{G},\Gamma}^{(n)}$,
$\mathrm{w}_{\mathcal{G},\Gamma}^{(n,k)}$, and $\mathrm{s}^{(n,k)}$ from S. V. Tikhonov, *On
mixing actions of locally compact groups* (`main.tex`,
`arXiv:2412.12352v1`).

## Main declarations

- `Papers.«arxiv-2412.12352».IsGammaMixing`,
  `Papers.«arxiv-2412.12352».isGammaMixing_iff_forall_exists_compact`,
  `Papers.«arxiv-2412.12352».isGammaMixing_iff_tendsto_wotDistTheta`,
  `Papers.«arxiv-2412.12352».isGammaMixing_iff_forall_exists_compact_wotDistTheta`,
  `Papers.«arxiv-2412.12352».IsStronglyMixingAction`,
  `Papers.«arxiv-2412.12352».MixingAction`:
  $\Gamma$-mixing actions, strong mixing, weak-operator characterization via `wotDistTheta`, and
  the space $\mathcal{M}_{\mathcal{G},\Gamma}$.
- `Papers.«arxiv-2412.12352».leashDist`, `Papers.«arxiv-2412.12352».leashMetricSpace`,
  `Papers.«arxiv-2412.12352».separableSpace_leashMetricSpace`,
  `Papers.«arxiv-2412.12352».completeSpace_leashMetricSpace`,
  `Papers.«arxiv-2412.12352».polishSpace_leashMetricSpace`:
  the leash metric $\mathrm{m}_{\mathcal{G},\Gamma}$ on $\mathcal{M}_{\mathcal{G},\Gamma}$ and its
  separability, completeness, and Polishness.
- `Papers.«arxiv-2412.12352».IsCompactNet`,
  `Papers.«arxiv-2412.12352».isStronglyMixingAction_of_isGammaMixing_of_isCompactNet`,
  `Papers.«arxiv-2412.12352».isStronglyMixingAction_real_of_int_mixing`:
  compact $H$-nets force $\Gamma$-mixing actions to be strongly mixing, with the $\mathbb{Z} \subset
  \mathbb{R}$ specialization.
- `Papers.«arxiv-2412.12352».wLeashDist`, `Papers.«arxiv-2412.12352».wLeashMetricSpace`,
  `Papers.«arxiv-2412.12352».wLeashDist_topology_eq_leashDist`,
  `Papers.«arxiv-2412.12352».wLeashDistPartial`, `Papers.«arxiv-2412.12352».wLeashDistPartial₂`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_wLeashDistPartial₂`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_wLeashDistPartial₂`,
  `Papers.«arxiv-2412.12352».sLeashDist`,
  `Papers.«arxiv-2412.12352».wLeashDistPartial₂_le_two_mul_sLeashDist`,
  `Papers.«arxiv-2412.12352».sLeashDist_le_pow_mul_wLeashDistPartial₂`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_sLeashDist`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_sLeashDist`:
  the weak-operator leash metric $\mathrm{w}_{\mathcal{G},\Gamma}$, its topological equivalence
  with $\mathrm{m}_{\mathcal{G},\Gamma}$, its double-indexed truncations, and the equivalent
  supremum basis $\mathrm{s}^{(n,k)}$.

## Source correspondence

`main.tex` (`arXiv:2412.12352v1`):
- Introduction (`lines 125–137`): `IsGammaMixing`, `MixingAction`, `leashDist`, `leashMetricSpace`.
- Introduction, Remark 2 (`lines 155–165`): `IsStronglyMixingAction`,
  `isStronglyMixingAction_real_of_int_mixing`.
- Section 1, Lemma 1 (`lines 546–614`): `separableSpace_leashMetricSpace`.
- Section 1, Theorem 3 (`lines 615–658`): `completeSpace_leashMetricSpace`,
  `polishSpace_leashMetricSpace`.
- Section 1, Claim 3 (`lines 659–685`): `IsCompactNet`,
  `isStronglyMixingAction_of_isGammaMixing_of_isCompactNet`.
- Section 2, Corollary 1 (`lines 742–763`): `wLeashDist`, `wLeashMetricSpace`,
  `exists_wLeashDist_subset_leashDist`, `wLeashDist_topology_eq_leashDist`.
- Section 2, partial pseudometrics and Theorem 4 (`lines 764–803`): `wLeashDistPartial`,
  `wLeashDistPartial₂`, `hasBasis_nhds_wLeashDistPartial₂`, `isTopologicalBasis_wLeashDistPartial₂`,
  `sLeashDist`, `wLeashDistPartial₂_le_two_mul_sLeashDist`,
  `sLeashDist_le_pow_mul_wLeashDistPartial₂`, `hasBasis_nhds_sLeashDist`,
  `isTopologicalBasis_sLeashDist`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2412_12352

/-! ### Private Elementary Helpers -/

section PrivateHelpers

private lemma summable_half_pow_succ : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
  simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
  have h : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
    simp only [pow_succ']; exact summable_geometric_two.tsum_mul_left (1 / 2 : ℝ)
  rw [h, tsum_geometric_two]; norm_num

private lemma sum_half_pow_range_le_one (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) ≤ 1 :=
  (summable_half_pow_succ.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ by positivity).trans_eq
    tsum_half_pow_succ

private lemma sSup_image_nonneg {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (s : Set α) :
    0 ≤ sSup (f '' s) := Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ hf x

private lemma sSup_image_le {α : Type*} {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) {s : Set α}
    (hf : ∀ x ∈ s, f x ≤ C) : sSup (f '' s) ≤ C :=
  Real.sSup_le (fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hf x hx) hC

private lemma le_sSup_image_of_mem {α : Type*} {f : α → ℝ} {C : ℝ} (hf : ∀ x, f x ≤ C)
    {s : Set α} {x : α} (hx : x ∈ s) : f x ≤ sSup (f '' s) :=
  le_csSup ⟨C, fun _ ⟨y, _, hfy⟩ ↦ hfy ▸ hf y⟩ (Set.mem_image_of_mem f hx)

private lemma sSup_image_zero {α : Type*} (s : Set α) :
    sSup ((fun _ : α ↦ (0 : ℝ)) '' s) = 0 :=
  le_antisymm (sSup_image_le le_rfl fun _ _ ↦ le_rfl) (sSup_image_nonneg (fun _ ↦ le_rfl) s)

private lemma sSup_image_mono {α : Type*} {f g : α → ℝ} {C : ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hgC : ∀ x, g x ≤ C) (hfg : ∀ x, f x ≤ g x) (s : Set α) :
    sSup (f '' s) ≤ sSup (g '' s) :=
  sSup_image_le (sSup_image_nonneg hg0 s) fun x hx ↦ (hfg x).trans (le_sSup_image_of_mem hgC hx)

private lemma sSup_image_subset_le {α : Type*} {f : α → ℝ} {C : ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfC : ∀ x, f x ≤ C) {s t : Set α} (hst : s ⊆ t) :
    sSup (f '' s) ≤ sSup (f '' t) :=
  sSup_image_le (sSup_image_nonneg hf0 t) fun _ hx ↦ le_sSup_image_of_mem hfC (hst hx)

private lemma sSup_image_triangle {α : Type*} {f g h : α → ℝ} {C : ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x) (hgC : ∀ x, g x ≤ C) (hhC : ∀ x, h x ≤ C)
    (htri : ∀ x, f x ≤ g x + h x) (s : Set α) :
    sSup (f '' s) ≤ sSup (g '' s) + sSup (h '' s) :=
  sSup_image_le (add_nonneg (sSup_image_nonneg hg0 s) (sSup_image_nonneg hh0 s)) fun x hx ↦
    (htri x).trans (add_le_add (le_sSup_image_of_mem hgC hx) (le_sSup_image_of_mem hhC hx))

private lemma sSup_image_le_add_const {α : Type*} {f g : α → ℝ} {C r : ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgC : ∀ x, g x ≤ C) (hr : 0 ≤ r) (hfg : ∀ x, f x ≤ g x + r)
    (s : Set α) : sSup (f '' s) ≤ sSup (g '' s) + r :=
  sSup_image_le (add_nonneg (sSup_image_nonneg hg0 s) hr) fun x hx ↦
    (hfg x).trans (add_le_add (le_sSup_image_of_mem hgC hx) le_rfl)

private lemma wotDistPartial_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ) (k : ℕ) (Φ Ψ : MeasureAlgebraAut μ) :
    wotDistPartial A k Φ Ψ ≤ 1 :=
  (wotDistPartial_le_wotDist A k Φ Ψ).trans (wotDist_le_one A Φ Ψ)

private lemma measure_inf_toReal_sub_le_dist {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (a b c : MeasureAlgebra μ) :
    |(a ⊓ c).measure.toReal - (b ⊓ c).measure.toReal| ≤ dist a b := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  induction c using MeasureAlgebra.ind with | _ C hC =>
  rw [← MeasureAlgebra.mk_inter, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
    MeasureAlgebra.measure_mk, MeasureAlgebra.dist_mk_mk]
  refine abs_sub_le_iff.mpr ⟨(le_measureReal_sdiff (measure_ne_top μ _)).trans (measureReal_mono
    (fun _ ⟨⟨hA', _⟩, hBC⟩ ↦ Or.inl ⟨hA', fun hB' ↦ hBC ⟨hB', ‹_›⟩⟩) (measure_ne_top μ _)),
    (le_measureReal_sdiff (measure_ne_top μ _)).trans (measureReal_mono
    (fun _ ⟨⟨hB', _⟩, hAC⟩ ↦ Or.inr ⟨hB', fun hA' ↦ hAC ⟨hA', ‹_›⟩⟩) (measure_ne_top μ _))⟩

private lemma tendsto_cocompact_inf_principal_iff {G : Type*} [TopologicalSpace G] {Γ : Set G}
    {f : G → ℝ} {L : ℝ} :
    Tendsto f (cocompact G ⊓ 𝓟 Γ) (𝓝 L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set G, IsCompact K ∧ ∀ g ∈ Γ \ K, |f g - L| < ε := by
  rw [(hasBasis_cocompact.inf_principal Γ).tendsto_iff Metric.nhds_basis_ball]
  refine forall₂_congr fun ε _ ↦ exists_congr fun K ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h g ⟨hgΓ, hgK⟩
    simpa only [Metric.mem_ball, Real.dist_eq] using h g ⟨hgK, hgΓ⟩
  · intro h g ⟨hgK, hgΓ⟩
    simpa only [Metric.mem_ball, Real.dist_eq] using h g ⟨hgΓ, hgK⟩

end PrivateHelpers

/-! ### 1. $\Gamma$-Mixing Actions and the Space `MixingAction G Γ μ` (`ℳ_{G,Γ}`) -/

section GammaMixing

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A continuous measure-preserving `G`-action `T` is `Γ`-mixing if
`(T g a ⊓ b).measure.toReal → a.measure.toReal * b.measure.toReal` along `cocompact G ⊓ 𝓟 Γ`
for all events `a, b : MeasureAlgebra μ`. -/
def IsGammaMixing (Γ : Set G) (T : MeasureAction G μ) : Prop :=
  ∀ a b : MeasureAlgebra μ,
    Tendsto (fun g : G ↦ (T g a ⊓ b).measure.toReal) (cocompact G ⊓ 𝓟 Γ)
      (𝓝 (a.measure.toReal * b.measure.toReal))

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».IsGammaMixing`. -/
theorem isGammaMixing_def (Γ : Set G) (T : MeasureAction G μ) :
    IsGammaMixing Γ T =
      (∀ a b : MeasureAlgebra μ,
        Tendsto (fun g : G ↦ (T g a ⊓ b).measure.toReal) (cocompact G ⊓ 𝓟 Γ)
          (𝓝 (a.measure.toReal * b.measure.toReal))) := rfl

@[simp, grind =]
theorem isGammaMixing_iff {Γ : Set G} {T : MeasureAction G μ} :
    IsGammaMixing Γ T ↔
      ∀ a b : MeasureAlgebra μ,
        Tendsto (fun g : G ↦ (T g a ⊓ b).measure.toReal) (cocompact G ⊓ 𝓟 Γ)
          (𝓝 (a.measure.toReal * b.measure.toReal)) := Iff.rfl

/-- Explicit compact-complement characterization of `IsGammaMixing`. -/
theorem isGammaMixing_iff_forall_exists_compact {Γ : Set G} {T : MeasureAction G μ} :
    IsGammaMixing Γ T ↔
      ∀ (a b : MeasureAlgebra μ) (ε : ℝ), 0 < ε →
        ∃ K : Set G, IsCompact K ∧
          ∀ g ∈ Γ \ K, |(T g a ⊓ b).measure.toReal - a.measure.toReal * b.measure.toReal| < ε := by
  rw [isGammaMixing_iff]
  exact forall₂_congr fun _ _ ↦ tendsto_cocompact_inf_principal_iff

/-- Monotonicity of `IsGammaMixing` under shrinking the mixing subset `Γ`. -/
theorem IsGammaMixing.mono {Γ₁ Γ₂ : Set G} (h : Γ₁ ⊆ Γ₂) {T : MeasureAction G μ}
    (hT : IsGammaMixing Γ₂ T) : IsGammaMixing Γ₁ T :=
  fun a b ↦ (hT a b).mono_left (inf_le_inf_left _ (principal_mono.mpr h))

/-- Weak-operator characterization of `IsGammaMixing` via `wotDistTheta`: `T` is `Γ`-mixing iff
`a(T g, Θ) → 0` along `cocompact G ⊓ 𝓟 Γ`. -/
theorem isGammaMixing_iff_tendsto_wotDistTheta [IsProbabilityMeasure μ]
    {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) {Γ : Set G} {T : MeasureAction G μ} :
    IsGammaMixing Γ T ↔
      Tendsto (fun g : G ↦ wotDistTheta A (T g)) (cocompact G ⊓ 𝓟 Γ) (𝓝 0) :=
  (tendsto_wotDistTheta_iff hA (f := T) (l := cocompact G ⊓ 𝓟 Γ)).symm

/-- Compact-complement characterization of `IsGammaMixing` via `wotDistTheta`. -/
theorem isGammaMixing_iff_forall_exists_compact_wotDistTheta [IsProbabilityMeasure μ]
    {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) {Γ : Set G} {T : MeasureAction G μ} :
    IsGammaMixing Γ T ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ K : Set G, IsCompact K ∧ ∀ g ∈ Γ \ K, wotDistTheta A (T g) < ε := by
  rw [isGammaMixing_iff_tendsto_wotDistTheta hA, tendsto_cocompact_inf_principal_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun K ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun g _ ↦ ?_
  rw [sub_zero, abs_of_nonneg (wotDistTheta_nonneg A (T g))]

/-- A continuous measure-preserving `G`-action `T` is strongly mixing if it is `Set.univ`-mixing
on `G`. -/
def IsStronglyMixingAction (T : MeasureAction G μ) : Prop :=
  IsGammaMixing Set.univ T

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».IsStronglyMixingAction`. -/
theorem isStronglyMixingAction_def (T : MeasureAction G μ) :
    IsStronglyMixingAction T = IsGammaMixing Set.univ T := rfl

@[simp, grind =]
theorem isStronglyMixingAction_iff {T : MeasureAction G μ} :
    IsStronglyMixingAction T ↔ IsGammaMixing Set.univ T := Iff.rfl

/-- Strong mixing of a `G`-action is equivalent to decorrelation along `cocompact G`. -/
theorem isStronglyMixingAction_iff_tendsto_cocompact {T : MeasureAction G μ} :
    IsStronglyMixingAction T ↔
      ∀ a b : MeasureAlgebra μ,
        Tendsto (fun g : G ↦ (T g a ⊓ b).measure.toReal) (cocompact G)
          (𝓝 (a.measure.toReal * b.measure.toReal)) := by
  simp only [isStronglyMixingAction_iff, isGammaMixing_iff, principal_univ, inf_top_eq]

end GammaMixing

/-- The space `ℳ_{G, Γ}` of all `Γ`-mixing continuous measure-preserving `G`-actions on `(X, μ)`. -/
abbrev MixingAction (G : Type*) [Group G] [TopologicalSpace G] (Γ : Set G)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) : Type _ :=
  {T : MeasureAction G μ // IsGammaMixing Γ T}

/-- Pointwise extensionality for `MixingAction G Γ μ`. -/
theorem MixingAction.ext {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Γ : Set G} {T S : MixingAction G Γ μ} (h : ∀ g : G, T.1 g = S.1 g) :
    T = S :=
  Subtype.ext (MeasureAction.ext h)

/-! ### 2. The Leash Metric `leashDist` (`m_{G,Γ}`) and `leashMetricSpace` -/

section LeashDist

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The leash metric
`m_{G, Γ}(T, S) = d_G(T, S) + sup_{g ∈ Γ} a(T g, S g)` on `MixingAction G Γ μ`. -/
noncomputable def leashDist [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (Γ : Set G) (T S : MixingAction G Γ μ) : ℝ :=
  groupWeakDist A K T.1 S.1 + sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».leashDist`. -/
theorem leashDist_def [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)
    (T S : MixingAction G Γ μ) :
    leashDist A K Γ T S =
      groupWeakDist A K T.1 S.1 + sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) := rfl

private lemma sSup_wotDist_gamma_nonneg (A : ℕ → MeasureAlgebra μ) (Γ : Set G)
    (T S : MixingAction G Γ μ) :
    0 ≤ sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) :=
  sSup_image_nonneg (fun g ↦ wotDist_nonneg A (T.1 g) (S.1 g)) Γ

section LeashDistFinite

variable [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)

theorem leashDist_nonneg (T S : MixingAction G Γ μ) : 0 ≤ leashDist A K Γ T S :=
  add_nonneg (groupWeakDist_nonneg A K T.1 S.1) (sSup_wotDist_gamma_nonneg A Γ T S)

@[simp, grind =]
theorem leashDist_self (T : MixingAction G Γ μ) : leashDist A K Γ T T = 0 := by
  rw [leashDist_def, groupWeakDist_self]; simp_rw [wotDist_self, sSup_image_zero]; ring

theorem leashDist_comm (T S : MixingAction G Γ μ) :
    leashDist A K Γ T S = leashDist A K Γ S T := by
  rw [leashDist_def, leashDist_def, groupWeakDist_comm]
  simp_rw [wotDist_comm A (T.1 _) (S.1 _)]

/-- Comparison `d_G(T, S) ≤ m_{G, Γ}(T, S)`. -/
theorem groupWeakDist_le_leashDist (T S : MixingAction G Γ μ) :
    groupWeakDist A K T.1 S.1 ≤ leashDist A K Γ T S :=
  le_add_of_nonneg_right (sSup_wotDist_gamma_nonneg A Γ T S)

/-- Supremum bound `sup_{g ∈ Γ} a(T g, S g) ≤ m_{G, Γ}(T, S)`. -/
theorem sSup_wotDist_le_leashDist (T S : MixingAction G Γ μ) :
    sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) ≤ leashDist A K Γ T S :=
  le_add_of_nonneg_left (groupWeakDist_nonneg A K T.1 S.1)

end LeashDistFinite

section LeashDistProb

variable [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)

private lemma sSup_wotDist_gamma_le_one (T S : MixingAction G Γ μ) :
    sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) ≤ 1 :=
  sSup_image_le zero_le_one fun g _ ↦ wotDist_le_one A (T.1 g) (S.1 g)

private lemma sSup_wotDist_gamma_triangle (T U S : MixingAction G Γ μ) :
    sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) ≤
      sSup ((fun g ↦ wotDist A (T.1 g) (U.1 g)) '' Γ) +
        sSup ((fun g ↦ wotDist A (U.1 g) (S.1 g)) '' Γ) :=
  sSup_image_triangle (fun g ↦ wotDist_nonneg A (T.1 g) (U.1 g))
    (fun g ↦ wotDist_nonneg A (U.1 g) (S.1 g)) (fun g ↦ wotDist_le_one A (T.1 g) (U.1 g))
    (fun g ↦ wotDist_le_one A (U.1 g) (S.1 g))
    (fun g ↦ wotDist_triangle A (T.1 g) (U.1 g) (S.1 g)) Γ

theorem leashDist_triangle (T U S : MixingAction G Γ μ) :
    leashDist A K Γ T S ≤ leashDist A K Γ T U + leashDist A K Γ U S := by
  rw [leashDist_def, leashDist_def, leashDist_def]
  linarith [groupWeakDist_triangle A K T.1 U.1 S.1, sSup_wotDist_gamma_triangle A Γ T U S]

/-- Uniform upper bound `m_{G, Γ}(T, S) ≤ 3` on a probability space. -/
theorem leashDist_le_three (T S : MixingAction G Γ μ) : leashDist A K Γ T S ≤ 3 := by
  rw [leashDist_def]
  linarith [groupWeakDist_le_two A K T.1 S.1, sSup_wotDist_gamma_le_one A Γ T S]

/-- Pointwise bound on `Γ` from `leashDist`: `g ∈ Γ → a(T g, S g) ≤ m_{G, Γ}(T, S)`. -/
theorem wotDist_le_leashDist (T S : MixingAction G Γ μ) {g : G} (hg : g ∈ Γ) :
    wotDist A (T.1 g) (S.1 g) ≤ leashDist A K Γ T S :=
  (le_sSup_image_of_mem (fun h ↦ wotDist_le_one A (T.1 h) (S.1 h)) hg).trans
    (sSup_wotDist_le_leashDist A K Γ T S)

theorem isPseudometricFun_leashDist : IsPseudometricFun (leashDist A K Γ) :=
  ⟨leashDist_self A K Γ, leashDist_comm A K Γ, leashDist_triangle A K Γ⟩

/-- Point separation for `leashDist`: when `A` has dense range and `⋃ i, K i` generates `G`,
`leashDist A K Γ T S = 0 ↔ T = S`. -/
theorem leashDist_eq_zero_iff (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) {T S : MixingAction G Γ μ} :
    leashDist A K Γ T S = 0 ↔ T = S := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ leashDist_self A K Γ T⟩
  have hd0 : groupWeakDist A K T.1 S.1 = 0 :=
    le_antisymm ((groupWeakDist_le_leashDist A K Γ T S).trans_eq h0)
      (groupWeakDist_nonneg A K T.1 S.1)
  exact Subtype.ext ((groupWeakDist_eq_zero_iff A K hA hK_gen).mp hd0)

/-- Metric space structure on `MixingAction G Γ μ` induced by `leashDist A K Γ`
(non-instance). -/
@[instance_reducible]
noncomputable def leashMetricSpace (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) : MetricSpace (MixingAction G Γ μ) :=
  (isPseudometricFun_leashDist A K Γ).toMetricSpace
    fun _ _ h ↦ (leashDist_eq_zero_iff A K Γ hA hK_gen).mp h

end LeashDistProb

end LeashDist

/-! ### 3. Separability, Completeness, and Polishness of `(MixingAction G Γ μ, m_{G,Γ})` -/

section PolishLeashSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Separability of `(MixingAction G Γ μ, leashDist A K Γ)` for any locally compact
second-countable Hausdorff group `G`, dense sequence `A` in `MeasureAlgebra μ`, and compact
generating family `K`. -/
theorem separableSpace_leashMetricSpace [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)
    (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @SeparableSpace (MixingAction G Γ μ)
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace := by
  classical
  let _ : MetricSpace (MixingAction G Γ μ) := leashMetricSpace A K Γ hA hK_gen
  refine separableSpace_of_forall_pos_exists_countable_cover fun ε hε ↦ ?_
  have _ : Nonempty G := ⟨1⟩
  obtain ⟨Gseq, hG_open, hG_cc, hG_mono, hG_univ, _⟩ := exists_open_compactClosure_exhaustion G
  let Q : ℕ → Set (MixingAction G Γ μ) := fun i ↦
    {T | ∀ g ∈ Γ \ Gseq i, wotDistTheta A (T.1 g) < ε / 6}
  have hQ_cov : ∀ T : MixingAction G Γ μ, ∃ i : ℕ, T ∈ Q i := fun T ↦ by
    obtain ⟨C, hC, hC_lt⟩ := (isGammaMixing_iff_forall_exists_compact_wotDistTheta hA).mp T.2
      (ε / 6) (by positivity)
    obtain ⟨t, ht⟩ := hC.elim_finite_subcover Gseq hG_open (by rw [hG_univ]; exact subset_univ C)
    refine ⟨t.sup id, fun g ⟨hgΓ, hgG⟩ ↦ hC_lt g ⟨hgΓ, fun hgC ↦ hgG ?_⟩⟩
    obtain ⟨j, hjt, hgj⟩ := mem_iUnion₂.mp (ht hgC)
    exact hG_mono (Finset.le_sup (f := id) hjt) hgj
  let K' : ℕ → ℕ → Set G := fun i j ↦ closure (Gseq i) ∪ K j
  have hK'_compact : ∀ i j, IsCompact (K' i j) := fun i j ↦ (hG_cc i).union (hK_compact j)
  have hK'_gen : ∀ i, Subgroup.closure (⋃ j, K' i j) = ⊤ := fun i ↦
    eq_top_iff.mpr <| hK_gen ▸ Subgroup.closure_mono
      (iUnion_mono fun j ↦ subset_union_right)
  have hdense : ∀ i : ℕ, ∃ Φ : ℕ → MeasureAction G μ,
      ∀ T : MeasureAction G μ, ∃ p : ℕ, groupWeakDist A (K' i) T (Φ p) < ε / 6 := fun i ↦ by
    let _ : MetricSpace (MeasureAction G μ) :=
      groupWeakDistMetricSpace A (K' i) hA (hK'_gen i)
    have _ : SeparableSpace (MeasureAction G μ) :=
      separableSpace_groupWeakDistMetricSpace A (K' i) hA (hK'_compact i) (hK'_gen i)
    have _ : Nonempty (MeasureAction G μ) := ⟨MeasureAction.trivial⟩
    refine ⟨TopologicalSpace.denseSeq (MeasureAction G μ), fun T ↦ ?_⟩
    exact Metric.mem_closure_range_iff.mp
      ((TopologicalSpace.denseRange_denseSeq (MeasureAction G μ)).closure_eq ▸ mem_univ T)
      (ε / 6) (by positivity)
  choose Φ hΦ using hdense
  let V : ℕ × ℕ → Set (MixingAction G Γ μ) := fun ⟨i, p⟩ ↦
    {T | T ∈ Q i ∧ groupWeakDist A (K' i) T.1 (Φ i p) < ε / 6}
  refine ⟨ℕ × ℕ, inferInstance, V, ?_, ?_⟩
  · refine eq_univ_of_forall fun T ↦ mem_iUnion.mpr ?_
    obtain ⟨i, hTi⟩ := hQ_cov T
    obtain ⟨p, hTp⟩ := hΦ i T.1
    exact ⟨(i, p), hTi, hTp⟩
  · rintro ⟨i, p⟩ T ⟨hTQ, hTΦ⟩ S ⟨hSQ, hSΦ⟩
    have hK'_lt : groupWeakDist A (K' i) T.1 S.1 < ε / 3 := by
      have hSΦ' : groupWeakDist A (K' i) (Φ i p) S.1 < ε / 6 := by
        rw [groupWeakDist_comm]; exact hSΦ
      linarith [groupWeakDist_triangle A (K' i) T.1 (Φ i p) S.1]
    have hK_le_K' : groupWeakDist A K T.1 S.1 ≤ groupWeakDist A (K' i) T.1 S.1 :=
      (summable_groupWeakDist A K T.1 S.1).tsum_le_tsum
        (fun j ↦ mul_le_mul_of_nonneg_left
          (sSup_image_subset_le (fun g ↦ weakDist_nonneg A (T.1 g) (S.1 g))
            (fun g ↦ weakDist_le_two A (T.1 g) (S.1 g)) subset_union_right)
          (by positivity))
        (summable_groupWeakDist A (K' i) T.1 S.1)
    have hsup_le : sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) ≤ ε / 3 := by
      refine sSup_image_le (by positivity) fun g hgΓ ↦ ?_
      by_cases hgG : g ∈ Gseq i
      · have hg_le : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * wotDist A (T.1 g) (S.1 g) ≤
            (1 / 2 : ℝ) ^ (j + 1) *
              sSup ((fun h ↦ weakDist A (T.1 h) (S.1 h)) '' K' i j) := fun j ↦
          mul_le_mul_of_nonneg_left
            ((wotDist_le_weakDist A (T.1 g) (S.1 g)).trans
              (le_sSup_image_of_mem (fun h ↦ weakDist_le_two A (T.1 h) (S.1 h))
                (Or.inl (subset_closure hgG))))
            (by positivity)
        have htsum_le : wotDist A (T.1 g) (S.1 g) ≤ groupWeakDist A (K' i) T.1 S.1 := by
          have hlhs : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * wotDist A (T.1 g) (S.1 g)) =
              wotDist A (T.1 g) (S.1 g) := by
            rw [summable_half_pow_succ.tsum_mul_right, tsum_half_pow_succ, one_mul]
          rw [← hlhs, groupWeakDist_def]
          exact (summable_half_pow_succ.mul_right _).tsum_le_tsum hg_le
            (summable_groupWeakDist A (K' i) T.1 S.1)
        exact htsum_le.trans hK'_lt.le
      · have h1 : wotDistTheta A (T.1 g) < ε / 6 := hTQ g ⟨hgΓ, hgG⟩
        have h2 : wotDistTheta A (S.1 g) < ε / 6 := hSQ g ⟨hgΓ, hgG⟩
        linarith [wotDist_le_wotDistTheta_add A (T.1 g) (S.1 g)]
    change leashDist A K Γ T S < ε
    rw [leashDist_def]
    linarith

/-- Convergence in `groupWeakDist A K` implies pointwise weak convergence `T n g → Tlim g` for
every `g : G` whenever `A` has dense range and `⋃ i, K i` generates `G`. -/
theorem tendsto_eval_of_tendsto_groupWeakDist (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (hA : DenseRange A) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤)
    {T : ℕ → MeasureAction G μ} {Tlim : MeasureAction G μ}
    (hconv : Tendsto (fun n ↦ groupWeakDist A K (T n) Tlim) atTop (𝓝 0)) (g : G) :
    Tendsto (fun n ↦ T n g) atTop (𝓝 (Tlim g)) := by
  let H : Subgroup G :=
    { carrier := {x : G | Tendsto (fun n ↦ T n x) atTop (𝓝 (Tlim x))}
      one_mem' := by simp only [Set.mem_ofPred_eq, MeasureAction.map_one]; exact tendsto_const_nhds
      mul_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, MeasureAction.map_mul] at hx hy ⊢
        exact hx.mul hy
      inv_mem' := fun {x} hx ↦ by
        simp only [Set.mem_ofPred_eq, MeasureAction.map_inv] at hx ⊢
        exact hx.inv }
  have hK_le : Subgroup.closure (⋃ i, K i) ≤ H := by
    rw [Subgroup.closure_le]
    rintro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    rw [SetLike.mem_coe]
    change Tendsto (fun n ↦ T n x) atTop (𝓝 (Tlim x))
    rw [tendsto_weak_iff_tendsto_weakDist hA]
    refine squeeze_zero (fun n ↦ weakDist_nonneg A (T n x) (Tlim x)) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hconv.const_mul ((2 : ℝ) ^ (i + 1)))
    have hle := weakDist_le_of_groupWeakDist A K (T n) Tlim hxi
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i + 1))
    have hcancel : (2 : ℝ) ^ (i + 1) * ((1 / 2 : ℝ) ^ (i + 1) * weakDist A (T n x) (Tlim x)) =
        weakDist A (T n x) (Tlim x) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  exact hK_le (hK_gen ▸ Subgroup.mem_top g)

/-- Completeness of `(MixingAction G Γ μ, leashDist A K Γ)` for any topological group `G`, dense
sequence `A` in `MeasureAlgebra μ`, and generating family `K` having at least one set with
nonempty interior. -/
theorem completeSpace_leashMetricSpace [IsTopologicalGroup G]
    (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G) (hA : DenseRange A)
    (hK_int : ∃ i, (interior (K i)).Nonempty) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @CompleteSpace (MixingAction G Γ μ) (leashMetricSpace A K Γ hA hK_gen).toUniformSpace := by
  let _ : MetricSpace (MixingAction G Γ μ) := leashMetricSpace A K Γ hA hK_gen
  refine Metric.complete_of_cauchySeq_tendsto fun T hT_cauchy ↦ ?_
  have hT_eps : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, leashDist A K Γ (T m) (T n) < ε :=
    Metric.cauchySeq_iff.mp hT_cauchy
  have hTlim_exists : ∃ Tlim : MeasureAction G μ,
      Tendsto (fun n ↦ groupWeakDist A K (T n).1 Tlim) atTop (𝓝 0) := by
    let _ : MetricSpace (MeasureAction G μ) := groupWeakDistMetricSpace A K hA hK_gen
    have _ : CompleteSpace (MeasureAction G μ) :=
      completeSpace_groupWeakDistMetricSpace A K hA hK_int hK_gen
    have hcauchy_weak : CauchySeq (fun n ↦ (T n).1) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hT_eps ε hε
      exact ⟨N, fun m hm n hn ↦
        (groupWeakDist_le_leashDist A K Γ (T m) (T n)).trans_lt (hN m hm n hn)⟩
    obtain ⟨Tlim, hTlim⟩ := cauchySeq_tendsto_of_complete hcauchy_weak
    exact ⟨Tlim, tendsto_iff_dist_tendsto_zero.mp hTlim⟩
  obtain ⟨Tlim, hTlim_weak⟩ := hTlim_exists
  have hwot_pt : ∀ g : G, Tendsto (fun n ↦ wotDist A ((T n).1 g) (Tlim g)) atTop (𝓝 0) := fun g ↦
    (tendsto_weak_iff_tendsto_wotDist hA).mp
      (tendsto_eval_of_tendsto_groupWeakDist A K hA hK_gen hTlim_weak g)
  have hsup_conv : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
      sSup ((fun g ↦ wotDist A ((T m).1 g) (Tlim g)) '' Γ) ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hT_eps (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ sSup_image_le hε.le fun g hgΓ ↦ ?_⟩
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hwot_pt g) (ε / 2) (half_pos hε)
    let n := max N M
    have h1 : wotDist A ((T m).1 g) ((T n).1 g) < ε / 2 :=
      (wotDist_le_leashDist A K Γ (T m) (T n) hgΓ).trans_lt (hN m hm n (le_max_left N M))
    have h2 : wotDist A ((T n).1 g) (Tlim g) < ε / 2 := by
      simpa only [Real.dist_0_eq_abs, abs_of_nonneg (wotDist_nonneg A _ _)] using
        hM n (le_max_right N M)
    linarith [wotDist_triangle A ((T m).1 g) ((T n).1 g) (Tlim g)]
  have hTlim_mix : IsGammaMixing Γ Tlim := by
    rw [isGammaMixing_iff_forall_exists_compact_wotDistTheta hA]
    intro ε hε
    obtain ⟨N, hN⟩ := hsup_conv (ε / 3) (by positivity)
    obtain ⟨C, hC, hC_lt⟩ := (isGammaMixing_iff_forall_exists_compact_wotDistTheta hA).mp (T N).2
      (ε / 2) (half_pos hε)
    refine ⟨C, hC, fun g ⟨hgΓ, hgC⟩ ↦ ?_⟩
    have h1 : wotDist A (Tlim g) ((T N).1 g) ≤ ε / 3 := by
      rw [wotDist_comm]
      exact (le_sSup_image_of_mem (fun h ↦ wotDist_le_one A ((T N).1 h) (Tlim h)) hgΓ).trans
        (hN N le_rfl)
    have h2 : wotDistTheta A ((T N).1 g) < ε / 2 := hC_lt g ⟨hgΓ, hgC⟩
    linarith [wotDistTheta_le_add A (Tlim g) ((T N).1 g)]
  refine ⟨⟨Tlim, hTlim_mix⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hTlim_weak (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hsup_conv (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have h1 : groupWeakDist A K (T m).1 Tlim < ε / 2 := by
    simpa only [Real.dist_0_eq_abs, abs_of_nonneg (groupWeakDist_nonneg A K _ _)] using
      hN₁ m ((le_max_left N₁ N₂).trans hm)
  have h2 : sSup ((fun g ↦ wotDist A ((T m).1 g) (Tlim g)) '' Γ) ≤ ε / 3 :=
    hN₂ m ((le_max_right N₁ N₂).trans hm)
  change leashDist A K Γ (T m) ⟨Tlim, hTlim_mix⟩ < ε
  rw [leashDist_def]
  linarith

/-- Polishness of `(MixingAction G Γ μ, leashDist A K Γ)` for any locally compact second-countable
Hausdorff topological group `G`, dense sequence `A` in `MeasureAlgebra μ`, and compact generating
family `K` having at least one set with nonempty interior. -/
theorem polishSpace_leashMetricSpace [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)
    (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_int : ∃ i, (interior (K i)).Nonempty) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @PolishSpace (MixingAction G Γ μ)
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (MixingAction G Γ μ) := leashMetricSpace A K Γ hA hK_gen
  have _ : CompleteSpace (MixingAction G Γ μ) :=
    completeSpace_leashMetricSpace A K Γ hA hK_int hK_gen
  have _ : SeparableSpace (MixingAction G Γ μ) :=
    separableSpace_leashMetricSpace A K Γ hA hK_compact hK_gen
  exact inferInstance

end PolishLeashSpace

/-! ### 4. Compact $H$-Nets and $\mathbb{Z}$-Mixing $\mathbb{R}$-Actions -/

section CompactNets

/-- A subset `Γ ⊆ G` is an `H`-net in `G` if every `g : G` factors as `g = h * γ` with `h ∈ H`
and `γ ∈ Γ`. -/
def IsCompactNet {G : Type*} [Mul G] (H Γ : Set G) : Prop :=
  ∀ g : G, ∃ h ∈ H, ∃ γ ∈ Γ, g = h * γ

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».IsCompactNet`. -/
theorem isCompactNet_def {G : Type*} [Mul G] (H Γ : Set G) :
    IsCompactNet H Γ = (∀ g : G, ∃ h ∈ H, ∃ γ ∈ Γ, g = h * γ) := rfl

@[simp, grind =]
theorem isCompactNet_iff {G : Type*} [Mul G] {H Γ : Set G} :
    IsCompactNet H Γ ↔ ∀ g : G, ∃ h ∈ H, ∃ γ ∈ Γ, g = h * γ := Iff.rfl

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If `H ⊆ G` is compact and `Γ` is an `H`-net in `G`, then every `Γ`-mixing continuous
measure-preserving `G`-action is strongly mixing on all of `G`. -/
theorem isStronglyMixingAction_of_isGammaMixing_of_isCompactNet [ContinuousMul G]
    [IsFiniteMeasure μ] {H Γ : Set G} (hH : IsCompact H) (hnet : IsCompactNet H Γ)
    {T : MeasureAction G μ} (hT : IsGammaMixing Γ T) :
    IsStronglyMixingAction T := by
  classical
  rw [isStronglyMixingAction_iff, isGammaMixing_iff_forall_exists_compact]
  intro a b ε hε
  have hf_cont : Continuous (fun h : G ↦ T h a) :=
    (MeasureAlgebraAut.continuous_eval a).comp T.continuous
  have htb : TotallyBounded ((fun h : G ↦ T h a) '' H) := (hH.image hf_cont).totallyBounded
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ :=
    Metric.finite_approx_of_totallyBounded htb (ε / 2) (half_pos hε)
  choose rep hrep_mem hrep_eq using fun y : S ↦ hS_sub y.2
  let F : Finset G := hS_fin.toFinset.attach.image (fun y ↦ rep ⟨y.1, hS_fin.mem_toFinset.mp y.2⟩)
  have hF_approx : ∀ h ∈ H, ∃ h' ∈ F, dist (T h a) (T h' a) < ε / 2 := fun h hh ↦ by
    obtain ⟨y, hyS, hy_ball⟩ := mem_iUnion₂.mp (hS_cov (mem_image_of_mem _ hh))
    have hyF : rep ⟨y, hyS⟩ ∈ F :=
      Finset.mem_image.mpr ⟨⟨y, hS_fin.mem_toFinset.mpr hyS⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨rep ⟨y, hyS⟩, hyF, ?_⟩
    simpa only [Metric.mem_ball, hrep_eq ⟨y, hyS⟩] using hy_ball
  choose C hC_comp hC_lt using fun h' : G ↦
    isGammaMixing_iff_forall_exists_compact.mp hT (T h' a) b (ε / 2) (half_pos hε)
  let C_all : Set G := ⋃ h' ∈ F, C h'
  have hC_all : IsCompact C_all := F.finite_toSet.isCompact_biUnion fun h' _ ↦ hC_comp h'
  let K : Set G := (fun p : G × G ↦ p.1 * p.2) '' (H ×ˢ C_all)
  refine ⟨K, (hH.prod hC_all).image continuous_mul, fun g ⟨_, hgK⟩ ↦ ?_⟩
  obtain ⟨h, hhH, γ, hγΓ, rfl⟩ := hnet g
  have hγ_not : γ ∉ C_all := fun hγC ↦ hgK ⟨(h, γ), ⟨hhH, hγC⟩, rfl⟩
  obtain ⟨h', hh'F, hdist⟩ := hF_approx h hhH
  have hγ_sdiff : γ ∈ Γ \ C h' := ⟨hγΓ, fun hγCh' ↦ hγ_not (mem_biUnion hh'F hγCh')⟩
  have h1 : |(T γ (T h' a) ⊓ b).measure.toReal - a.measure.toReal * b.measure.toReal| < ε / 2 := by
    simpa only [MeasureAlgebraAut.measure_apply] using hC_lt h' γ hγ_sdiff
  have h2 : |(T γ (T h a) ⊓ b).measure.toReal - (T γ (T h' a) ⊓ b).measure.toReal| < ε / 2 :=
    (measure_inf_toReal_sub_le_dist (T γ (T h a)) (T γ (T h' a)) b).trans_lt
      (by rwa [MeasureAlgebraAut.dist_apply])
  have hact : T (h * γ) a = T γ (T h a) := by
    rw [MeasureAction.map_mul, MeasureAlgebraAut.mul_apply]
  rw [hact]
  linarith [abs_sub_le (T γ (T h a) ⊓ b).measure.toReal (T γ (T h' a) ⊓ b).measure.toReal
    (a.measure.toReal * b.measure.toReal)]

/-- Every `ℤ`-mixing continuous measure-preserving action of `Multiplicative ℝ` is strongly mixing
on all of `Multiplicative ℝ`. -/
theorem isStronglyMixingAction_real_of_int_mixing [IsFiniteMeasure μ]
    {T : MeasureAction (Multiplicative ℝ) μ}
    (hT : IsGammaMixing (Set.range (fun n : ℤ ↦ Multiplicative.ofAdd (n : ℝ))) T) :
    IsStronglyMixingAction T := by
  let H : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
  have hH : IsCompact H := isCompact_Icc.image continuous_ofAdd
  have hnet : IsCompactNet H (Set.range (fun n : ℤ ↦ Multiplicative.ofAdd (n : ℝ))) := fun g ↦ by
    let r : ℝ := Multiplicative.toAdd g
    refine ⟨Multiplicative.ofAdd (Int.fract r),
      ⟨Int.fract r, ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, rfl⟩,
      Multiplicative.ofAdd (⌊r⌋ : ℝ), ⟨⌊r⌋, rfl⟩, ?_⟩
    rw [← ofAdd_add, add_comm, Int.floor_add_fract]
    rfl
  exact isStronglyMixingAction_of_isGammaMixing_of_isCompactNet hH hnet hT

end CompactNets

/-! ### 5. Alternative Leash Metric `wLeashDist`, Truncations, and `sLeashDist` Basis -/

section AlternativeLeashAndBasis

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The weak-operator leash metric
`w_{G, Γ}(T, S) = a_G(T, S) + sup_{g ∈ Γ} a(T g, S g)` on `MixingAction G Γ μ`. -/
noncomputable def wLeashDist (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)
    (T S : MixingAction G Γ μ) : ℝ :=
  groupWotDist A K T.1 S.1 + sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».wLeashDist`. -/
theorem wLeashDist_def (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)
    (T S : MixingAction G Γ μ) :
    wLeashDist A K Γ T S =
      groupWotDist A K T.1 S.1 + sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) := rfl

/-- The `n`-th partial pseudometric
`w_{G, Γ}^{(n)}(T, S) = a_G^{(n)}(T, S) + sup_{g ∈ Γ} a(T g, S g)` on `MixingAction G Γ μ`. -/
noncomputable def wLeashDistPartial (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)
    (n : ℕ) (T S : MixingAction G Γ μ) : ℝ :=
  groupWotDistPartial A K n T.1 S.1 + sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».wLeashDistPartial`. -/
theorem wLeashDistPartial_def (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G) (n : ℕ)
    (T S : MixingAction G Γ μ) :
    wLeashDistPartial A K Γ n T S =
      groupWotDistPartial A K n T.1 S.1 + sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) := rfl

/-- The doubly truncated partial pseudometric
`w_{G, Γ}^{(n, k)}(T, S) = a_G^{(n, k)}(T, S) + sup_{g ∈ Γ} a_k(T g, S g)` on
`MixingAction G Γ μ`. -/
noncomputable def wLeashDistPartial₂ (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)
    (n k : ℕ) (T S : MixingAction G Γ μ) : ℝ :=
  groupWotDistPartial₂ A K n k T.1 S.1 + sSup ((fun g ↦ wotDistPartial A k (T.1 g) (S.1 g)) '' Γ)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».wLeashDistPartial₂`. -/
theorem wLeashDistPartial₂_def (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G) (n k : ℕ)
    (T S : MixingAction G Γ μ) :
    wLeashDistPartial₂ A K Γ n k T S =
      groupWotDistPartial₂ A K n k T.1 S.1 +
        sSup ((fun g ↦ wotDistPartial A k (T.1 g) (S.1 g)) '' Γ) := rfl

/-- The supremum partial pseudometric
`s^{(n, k)}(T, S) = sup_{g ∈ Γ ∪ ⋃_{i ≤ n} K_i} a_k(T g, S g)` on `MixingAction G Γ μ`. -/
noncomputable def sLeashDist (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G) (n k : ℕ)
    (T S : MixingAction G Γ μ) : ℝ :=
  sSup ((fun g ↦ wotDistPartial A k (T.1 g) (S.1 g)) '' (Γ ∪ ⋃ i ∈ Finset.range (n + 1), K i))

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».sLeashDist`. -/
theorem sLeashDist_def (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G) (n k : ℕ)
    (T S : MixingAction G Γ μ) :
    sLeashDist A K Γ n k T S =
      sSup ((fun g ↦ wotDistPartial A k (T.1 g) (S.1 g)) ''
        (Γ ∪ ⋃ i ∈ Finset.range (n + 1), K i)) := rfl

section AlternativeBasic

variable (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)

theorem wLeashDist_nonneg (T S : MixingAction G Γ μ) : 0 ≤ wLeashDist A K Γ T S :=
  add_nonneg (groupWotDist_nonneg A K T.1 S.1)
    (sSup_image_nonneg (fun g ↦ wotDist_nonneg A (T.1 g) (S.1 g)) Γ)

@[simp, grind =]
theorem wLeashDist_self (T : MixingAction G Γ μ) : wLeashDist A K Γ T T = 0 := by
  rw [wLeashDist_def, groupWotDist_self]; simp_rw [wotDist_self, sSup_image_zero]; ring

theorem wLeashDist_comm (T S : MixingAction G Γ μ) :
    wLeashDist A K Γ T S = wLeashDist A K Γ S T := by
  rw [wLeashDist_def, wLeashDist_def, groupWotDist_comm]
  simp_rw [wotDist_comm A (T.1 _) (S.1 _)]

theorem groupWotDist_le_wLeashDist (T S : MixingAction G Γ μ) :
    groupWotDist A K T.1 S.1 ≤ wLeashDist A K Γ T S :=
  le_add_of_nonneg_right (sSup_image_nonneg (fun g ↦ wotDist_nonneg A (T.1 g) (S.1 g)) Γ)

theorem sSup_wotDist_le_wLeashDist (T S : MixingAction G Γ μ) :
    sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) ≤ wLeashDist A K Γ T S :=
  le_add_of_nonneg_left (groupWotDist_nonneg A K T.1 S.1)

theorem wLeashDistPartial_nonneg (n : ℕ) (T S : MixingAction G Γ μ) :
    0 ≤ wLeashDistPartial A K Γ n T S :=
  add_nonneg (groupWotDistPartial_nonneg A K n T.1 S.1)
    (sSup_image_nonneg (fun g ↦ wotDist_nonneg A (T.1 g) (S.1 g)) Γ)

@[simp, grind =]
theorem wLeashDistPartial_self (n : ℕ) (T : MixingAction G Γ μ) :
    wLeashDistPartial A K Γ n T T = 0 := by
  rw [wLeashDistPartial_def, groupWotDistPartial_self]
  simp_rw [wotDist_self, sSup_image_zero]; ring

theorem wLeashDistPartial_comm (n : ℕ) (T S : MixingAction G Γ μ) :
    wLeashDistPartial A K Γ n T S = wLeashDistPartial A K Γ n S T := by
  rw [wLeashDistPartial_def, wLeashDistPartial_def, groupWotDistPartial_comm]
  simp_rw [wotDist_comm A (T.1 _) (S.1 _)]

theorem wLeashDistPartial_mono {n m : ℕ} (hnm : n ≤ m) (T S : MixingAction G Γ μ) :
    wLeashDistPartial A K Γ n T S ≤ wLeashDistPartial A K Γ m T S :=
  add_le_add (groupWotDistPartial_mono A K hnm T.1 S.1) le_rfl

theorem isIncreasingSeq_wLeashDistPartial : IsIncreasingSeq (wLeashDistPartial A K Γ) :=
  fun _ _ hnm T S ↦ wLeashDistPartial_mono A K Γ hnm T S

theorem wLeashDistPartial₂_nonneg (n k : ℕ) (T S : MixingAction G Γ μ) :
    0 ≤ wLeashDistPartial₂ A K Γ n k T S :=
  add_nonneg (groupWotDistPartial₂_nonneg A K n k T.1 S.1)
    (sSup_image_nonneg (fun g ↦ wotDistPartial_nonneg A k (T.1 g) (S.1 g)) Γ)

@[simp, grind =]
theorem wLeashDistPartial₂_self (n k : ℕ) (T : MixingAction G Γ μ) :
    wLeashDistPartial₂ A K Γ n k T T = 0 := by
  rw [wLeashDistPartial₂_def, groupWotDistPartial₂_self]
  simp_rw [wotDistPartial_self, sSup_image_zero]; ring

theorem wLeashDistPartial₂_comm (n k : ℕ) (T S : MixingAction G Γ μ) :
    wLeashDistPartial₂ A K Γ n k T S = wLeashDistPartial₂ A K Γ n k S T := by
  rw [wLeashDistPartial₂_def, wLeashDistPartial₂_def, groupWotDistPartial₂_comm]
  simp_rw [wotDistPartial_comm A k (T.1 _) (S.1 _)]

theorem wLeashDistPartial₂_mono_left {n m : ℕ} (hnm : n ≤ m) (k : ℕ) (T S : MixingAction G Γ μ) :
    wLeashDistPartial₂ A K Γ n k T S ≤ wLeashDistPartial₂ A K Γ m k T S :=
  add_le_add (groupWotDistPartial₂_mono_left A K hnm k T.1 S.1) le_rfl

theorem sLeashDist_nonneg (n k : ℕ) (T S : MixingAction G Γ μ) :
    0 ≤ sLeashDist A K Γ n k T S :=
  sSup_image_nonneg (fun g ↦ wotDistPartial_nonneg A k (T.1 g) (S.1 g)) _

@[simp, grind =]
theorem sLeashDist_self (n k : ℕ) (T : MixingAction G Γ μ) :
    sLeashDist A K Γ n k T T = 0 := by
  rw [sLeashDist_def]; simp_rw [wotDistPartial_self, sSup_image_zero]

theorem sLeashDist_comm (n k : ℕ) (T S : MixingAction G Γ μ) :
    sLeashDist A K Γ n k T S = sLeashDist A K Γ n k S T := by
  rw [sLeashDist_def, sLeashDist_def]; simp_rw [wotDistPartial_comm A k (T.1 _) (S.1 _)]

end AlternativeBasic

section AlternativeProb

variable [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (Γ : Set G)

theorem wLeashDist_triangle (T U S : MixingAction G Γ μ) :
    wLeashDist A K Γ T S ≤ wLeashDist A K Γ T U + wLeashDist A K Γ U S := by
  rw [wLeashDist_def, wLeashDist_def, wLeashDist_def]
  linarith [groupWotDist_triangle A K T.1 U.1 S.1, sSup_wotDist_gamma_triangle A Γ T U S]

/-- Uniform upper bound `w_{G, Γ}(T, S) ≤ 2` on a probability space. -/
theorem wLeashDist_le_two (T S : MixingAction G Γ μ) : wLeashDist A K Γ T S ≤ 2 := by
  rw [wLeashDist_def]
  linarith [groupWotDist_le_one A K T.1 S.1, sSup_wotDist_gamma_le_one A Γ T S]

/-- Comparison inequality `w_{G, Γ}(T, S) ≤ m_{G, Γ}(T, S)`. -/
theorem wLeashDist_le_leashDist (T S : MixingAction G Γ μ) :
    wLeashDist A K Γ T S ≤ leashDist A K Γ T S :=
  add_le_add (groupWotDist_le_groupWeakDist A K T.1 S.1) le_rfl

theorem isPseudometricFun_wLeashDist : IsPseudometricFun (wLeashDist A K Γ) :=
  ⟨wLeashDist_self A K Γ, wLeashDist_comm A K Γ, wLeashDist_triangle A K Γ⟩

/-- Point separation for `wLeashDist`: when `A` has dense range and `⋃ i, K i` generates `G`,
`wLeashDist A K Γ T S = 0 ↔ T = S`. -/
theorem wLeashDist_eq_zero_iff (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) {T S : MixingAction G Γ μ} :
    wLeashDist A K Γ T S = 0 ↔ T = S := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ wLeashDist_self A K Γ T⟩
  have ha0 : groupWotDist A K T.1 S.1 = 0 :=
    le_antisymm ((groupWotDist_le_wLeashDist A K Γ T S).trans_eq h0)
      (groupWotDist_nonneg A K T.1 S.1)
  exact Subtype.ext ((groupWotDist_eq_zero_iff A K hA hK_gen).mp ha0)

/-- Metric space structure on `MixingAction G Γ μ` induced by `wLeashDist A K Γ`
(non-instance). -/
@[instance_reducible]
noncomputable def wLeashMetricSpace (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) : MetricSpace (MixingAction G Γ μ) :=
  (isPseudometricFun_wLeashDist A K Γ).toMetricSpace
    fun _ _ h ↦ (wLeashDist_eq_zero_iff A K Γ hA hK_gen).mp h

/-- Around every `Γ`-mixing action `T`, every `m_{G, Γ}`-ball contains a `w_{G, Γ}`-ball whenever
each `K i` is compact. -/
theorem exists_wLeashDist_subset_leashDist (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (T : MixingAction G Γ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, pball (wLeashDist A K Γ) T δ ⊆ pball (leashDist A K Γ) T ε := by
  obtain ⟨δ₀, hδ₀, hsub⟩ :=
    exists_groupWotDist_subset_groupWeakDist A K hA hK_compact T.1 (half_pos hε)
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀ (half_pos hε), fun S hS ↦ ?_⟩
  rw [mem_pball] at hS ⊢
  have h1 : groupWotDist A K T.1 S.1 < δ₀ :=
    (groupWotDist_le_wLeashDist A K Γ T S).trans_lt (hS.trans_le (min_le_left _ _))
  have h2 : groupWeakDist A K T.1 S.1 < ε / 2 := hsub h1
  have h3 : sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) < ε / 2 :=
    (sSup_wotDist_le_wLeashDist A K Γ T S).trans_lt (hS.trans_le (min_le_right _ _))
  rw [leashDist_def]
  linarith

/-- The metrics `w_{G, Γ}` (`wLeashDist`) and `m_{G, Γ}` (`leashDist`) induce the same topology
on `MixingAction G Γ μ` whenever `A` has dense range and `K` is a compact generating family. -/
theorem wLeashDist_topology_eq_leashDist (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    (wLeashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace =
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace := by
  refine (topologicalSpace_eq_of_pball_subset
    (wLeashMetricSpace A K Γ hA hK_gen).toPseudoMetricSpace
    (leashMetricSpace A K Γ hA hK_gen).toPseudoMetricSpace).mpr fun T ε hε ↦ ?_
  exact ⟨exists_wLeashDist_subset_leashDist A K Γ hA hK_compact T hε,
    ⟨ε, hε, pball_antitone_fun (wLeashDist_le_leashDist A K Γ) T ε⟩⟩

theorem wLeashDistPartial_triangle (n : ℕ) (T U S : MixingAction G Γ μ) :
    wLeashDistPartial A K Γ n T S ≤
      wLeashDistPartial A K Γ n T U + wLeashDistPartial A K Γ n U S := by
  rw [wLeashDistPartial_def, wLeashDistPartial_def, wLeashDistPartial_def]
  linarith [groupWotDistPartial_triangle A K n T.1 U.1 S.1, sSup_wotDist_gamma_triangle A Γ T U S]

theorem isPseudometricFun_wLeashDistPartial (n : ℕ) :
    IsPseudometricFun (wLeashDistPartial A K Γ n) :=
  ⟨wLeashDistPartial_self A K Γ n, wLeashDistPartial_comm A K Γ n,
   wLeashDistPartial_triangle A K Γ n⟩

theorem wLeashDistPartial_le_wLeashDist (n : ℕ) (T S : MixingAction G Γ μ) :
    wLeashDistPartial A K Γ n T S ≤ wLeashDist A K Γ T S :=
  add_le_add (groupWotDistPartial_le_groupWotDist A K n T.1 S.1) le_rfl

/-- Uniform tail estimate for `w_{G, Γ}^{(n)}`:
`w_{G, Γ}(T, S) - w_{G, Γ}^{(n)}(T, S) ≤ (1 / 2) ^ (n + 1)`. -/
theorem wLeashDist_sub_partial_le (n : ℕ) (T S : MixingAction G Γ μ) :
    wLeashDist A K Γ T S - wLeashDistPartial A K Γ n T S ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [wLeashDist_def, wLeashDistPartial_def, add_sub_add_right_eq_sub]
  exact groupWotDist_sub_partial_le A K n T.1 S.1

/-- The partial pseudometrics `w_{G, Γ}^{(n)}` converge uniformly to `w_{G, Γ}`. -/
theorem tendstoUniformlyTo_wLeashDistPartial :
    TendstoUniformlyTo (wLeashDistPartial A K Γ) (wLeashDist A K Γ) :=
  tendstoUniformlyTo_of_bound (wLeashDistPartial_le_wLeashDist A K Γ)
    ⟨fun n ↦ (1 / 2 : ℝ) ^ (n + 1),
     (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
       (tendsto_add_atTop_nat 1),
     wLeashDist_sub_partial_le A K Γ⟩

theorem wLeashDistPartial₂_triangle (n k : ℕ) (T U S : MixingAction G Γ μ) :
    wLeashDistPartial₂ A K Γ n k T S ≤
      wLeashDistPartial₂ A K Γ n k T U + wLeashDistPartial₂ A K Γ n k U S := by
  rw [wLeashDistPartial₂_def, wLeashDistPartial₂_def, wLeashDistPartial₂_def]
  have hsup : sSup ((fun g ↦ wotDistPartial A k (T.1 g) (S.1 g)) '' Γ) ≤
      sSup ((fun g ↦ wotDistPartial A k (T.1 g) (U.1 g)) '' Γ) +
        sSup ((fun g ↦ wotDistPartial A k (U.1 g) (S.1 g)) '' Γ) :=
    sSup_image_triangle (fun g ↦ wotDistPartial_nonneg A k (T.1 g) (U.1 g))
      (fun g ↦ wotDistPartial_nonneg A k (U.1 g) (S.1 g))
      (fun g ↦ wotDistPartial_le_one A k (T.1 g) (U.1 g))
      (fun g ↦ wotDistPartial_le_one A k (U.1 g) (S.1 g))
      (fun g ↦ wotDistPartial_triangle A k (T.1 g) (U.1 g) (S.1 g)) Γ
  linarith [groupWotDistPartial₂_triangle A K n k T.1 U.1 S.1]

theorem isPseudometricFun_wLeashDistPartial₂ (n k : ℕ) :
    IsPseudometricFun (wLeashDistPartial₂ A K Γ n k) :=
  ⟨wLeashDistPartial₂_self A K Γ n k, wLeashDistPartial₂_comm A K Γ n k,
   wLeashDistPartial₂_triangle A K Γ n k⟩

theorem wLeashDistPartial₂_mono_right (n : ℕ) {k l : ℕ} (hkl : k ≤ l)
    (T S : MixingAction G Γ μ) :
    wLeashDistPartial₂ A K Γ n k T S ≤ wLeashDistPartial₂ A K Γ n l T S :=
  add_le_add (groupWotDistPartial₂_mono_right A K n hkl T.1 S.1)
    (sSup_image_mono (fun g ↦ wotDistPartial_nonneg A l (T.1 g) (S.1 g))
      (fun g ↦ wotDistPartial_le_one A l (T.1 g) (S.1 g))
      (fun g ↦ wotDistPartial_mono A hkl (T.1 g) (S.1 g)) Γ)

theorem isIncreasingSeq_wLeashDistPartial₂ (n : ℕ) :
    IsIncreasingSeq (wLeashDistPartial₂ A K Γ n) :=
  fun _ _ hkl T S ↦ wLeashDistPartial₂_mono_right A K Γ n hkl T S

theorem wLeashDistPartial₂_le_wLeashDistPartial (n k : ℕ) (T S : MixingAction G Γ μ) :
    wLeashDistPartial₂ A K Γ n k T S ≤ wLeashDistPartial A K Γ n T S :=
  add_le_add (groupWotDistPartial₂_le_groupWotDistPartial A K n k T.1 S.1)
    (sSup_image_mono (fun g ↦ wotDist_nonneg A (T.1 g) (S.1 g))
      (fun g ↦ wotDist_le_one A (T.1 g) (S.1 g))
      (fun g ↦ wotDistPartial_le_wotDist A k (T.1 g) (S.1 g)) Γ)

/-- Uniform tail estimate for `w_{G, Γ}^{(n, k)}`:
`w_{G, Γ}^{(n)}(T, S) - w_{G, Γ}^{(n, k)}(T, S) ≤ 2 * (1 / 2) ^ k`. -/
theorem wLeashDistPartial_sub_partial₂_le (n k : ℕ) (T S : MixingAction G Γ μ) :
    wLeashDistPartial A K Γ n T S - wLeashDistPartial₂ A K Γ n k T S ≤ 2 * (1 / 2 : ℝ) ^ k := by
  have h1 := groupWotDistPartial_sub_partial₂_le A K n k T.1 S.1
  have h2 : sSup ((fun g ↦ wotDist A (T.1 g) (S.1 g)) '' Γ) ≤
      sSup ((fun g ↦ wotDistPartial A k (T.1 g) (S.1 g)) '' Γ) + (1 / 2 : ℝ) ^ k :=
    sSup_image_le_add_const (fun g ↦ wotDistPartial_nonneg A k (T.1 g) (S.1 g))
      (fun g ↦ wotDistPartial_le_one A k (T.1 g) (S.1 g)) (by positivity)
      (fun g ↦ by linarith [wotDist_sub_wotDistPartial_le A k (T.1 g) (S.1 g)]) Γ
  rw [wLeashDistPartial_def, wLeashDistPartial₂_def]
  linarith

/-- For each `n`, the doubly truncated pseudometrics `w_{G, Γ}^{(n, k)}` converge uniformly as
`k → ∞` to `w_{G, Γ}^{(n)}`. -/
theorem tendstoUniformlyTo_wLeashDistPartial₂ (n : ℕ) :
    TendstoUniformlyTo (wLeashDistPartial₂ A K Γ n) (wLeashDistPartial A K Γ n) :=
  tendstoUniformlyTo_of_bound (wLeashDistPartial₂_le_wLeashDistPartial A K Γ n)
    ⟨fun k ↦ 2 * (1 / 2 : ℝ) ^ k,
     by simpa only [mul_zero] using
       (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
         (by norm_num)).const_mul (2 : ℝ),
     wLeashDistPartial_sub_partial₂_le A K Γ n⟩

/-- Double-indexed neighborhood basis at `T` for the leash topology formed by balls of
`wLeashDistPartial₂ A K Γ n k`. -/
theorem hasBasis_nhds_wLeashDistPartial₂ (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤)
    (T : MixingAction G Γ μ) :
    (@nhds (MixingAction G Γ μ)
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace T).HasBasis
      (fun p : (ℕ × ℕ) × ℝ ↦ 0 < p.2)
      (fun p ↦ pball (wLeashDistPartial₂ A K Γ p.1.1 p.1.2) T p.2) := by
  rw [← wLeashDist_topology_eq_leashDist A K Γ hA hK_compact hK_gen]
  let _ : MetricSpace (MixingAction G Γ μ) := wLeashMetricSpace A K Γ hA hK_gen
  exact hasBasis_nhds_of_double_tendstoUniformlyTo (isPseudometricFun_wLeashDistPartial A K Γ)
    (isIncreasingSeq_wLeashDistPartial A K Γ) (tendstoUniformlyTo_wLeashDistPartial A K Γ)
    (isPseudometricFun_wLeashDistPartial₂ A K Γ) (isIncreasingSeq_wLeashDistPartial₂ A K Γ)
    (tendstoUniformlyTo_wLeashDistPartial₂ A K Γ) T

/-- Double-indexed topological basis for the leash topology formed by balls of
`wLeashDistPartial₂ A K Γ n k`. -/
theorem isTopologicalBasis_wLeashDistPartial₂ (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @IsTopologicalBasis (MixingAction G Γ μ)
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
      {U : Set (MixingAction G Γ μ) | ∃ (n k : ℕ) (T : MixingAction G Γ μ) (ε : ℝ),
        0 < ε ∧ U = pball (wLeashDistPartial₂ A K Γ n k) T ε} := by
  rw [← wLeashDist_topology_eq_leashDist A K Γ hA hK_compact hK_gen]
  let _ : MetricSpace (MixingAction G Γ μ) := wLeashMetricSpace A K Γ hA hK_gen
  exact isTopologicalBasis_of_double_tendstoUniformlyTo (isPseudometricFun_wLeashDistPartial A K Γ)
    (isIncreasingSeq_wLeashDistPartial A K Γ) (tendstoUniformlyTo_wLeashDistPartial A K Γ)
    (isPseudometricFun_wLeashDistPartial₂ A K Γ) (isIncreasingSeq_wLeashDistPartial₂ A K Γ)
    (tendstoUniformlyTo_wLeashDistPartial₂ A K Γ)

theorem sLeashDist_triangle (n k : ℕ) (T U S : MixingAction G Γ μ) :
    sLeashDist A K Γ n k T S ≤ sLeashDist A K Γ n k T U + sLeashDist A K Γ n k U S :=
  sSup_image_triangle (fun g ↦ wotDistPartial_nonneg A k (T.1 g) (U.1 g))
    (fun g ↦ wotDistPartial_nonneg A k (U.1 g) (S.1 g))
    (fun g ↦ wotDistPartial_le_one A k (T.1 g) (U.1 g))
    (fun g ↦ wotDistPartial_le_one A k (U.1 g) (S.1 g))
    (fun g ↦ wotDistPartial_triangle A k (T.1 g) (U.1 g) (S.1 g)) _

theorem isPseudometricFun_sLeashDist (n k : ℕ) : IsPseudometricFun (sLeashDist A K Γ n k) :=
  ⟨sLeashDist_self A K Γ n k, sLeashDist_comm A K Γ n k, sLeashDist_triangle A K Γ n k⟩

theorem sLeashDist_mono_left {n m : ℕ} (hnm : n ≤ m) (k : ℕ) (T S : MixingAction G Γ μ) :
    sLeashDist A K Γ n k T S ≤ sLeashDist A K Γ m k T S :=
  sSup_image_subset_le (fun g ↦ wotDistPartial_nonneg A k (T.1 g) (S.1 g))
    (fun g ↦ wotDistPartial_le_one A k (T.1 g) (S.1 g))
    (union_subset_union_right Γ
      (biUnion_subset_biUnion_left (Finset.range_mono (Nat.succ_le_succ hnm))))

theorem sLeashDist_mono_right (n : ℕ) {k l : ℕ} (hkl : k ≤ l) (T S : MixingAction G Γ μ) :
    sLeashDist A K Γ n k T S ≤ sLeashDist A K Γ n l T S :=
  sSup_image_mono (fun g ↦ wotDistPartial_nonneg A l (T.1 g) (S.1 g))
    (fun g ↦ wotDistPartial_le_one A l (T.1 g) (S.1 g))
    (fun g ↦ wotDistPartial_mono A hkl (T.1 g) (S.1 g)) _

/-- Sharp upper bound for `w_{G, Γ}^{(n, k)}` in terms of `s^{(n, k)}`:
`w_{G, Γ}^{(n, k)}(T, S) ≤ 2 * s^{(n, k)}(T, S)`. -/
theorem wLeashDistPartial₂_le_two_mul_sLeashDist (n k : ℕ) (T S : MixingAction G Γ μ) :
    wLeashDistPartial₂ A K Γ n k T S ≤ 2 * sLeashDist A K Γ n k T S := by
  have h1 : groupWotDistPartial₂ A K n k T.1 S.1 ≤ sLeashDist A K Γ n k T S := by
    rw [groupWotDistPartial₂_def]
    have hsum :
        ∑ i ∈ Finset.range (n + 1),
            (1 / 2 : ℝ) ^ (i + 1) *
              sSup ((fun g ↦ wotDistPartial A k (T.1 g) (S.1 g)) '' K i) ≤
          ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * sLeashDist A K Γ n k T S :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (sSup_image_subset_le (fun g ↦ wotDistPartial_nonneg A k (T.1 g) (S.1 g))
          (fun g ↦ wotDistPartial_le_one A k (T.1 g) (S.1 g))
          ((subset_biUnion_of_mem hi).trans subset_union_right))
        (by positivity)
    exact (hsum.trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (sum_half_pow_range_le_one n)
        (sLeashDist_nonneg A K Γ n k T S)).trans_eq (one_mul _))
  have h2 : sSup ((fun g ↦ wotDistPartial A k (T.1 g) (S.1 g)) '' Γ) ≤
      sLeashDist A K Γ n k T S :=
    sSup_image_subset_le (fun g ↦ wotDistPartial_nonneg A k (T.1 g) (S.1 g))
      (fun g ↦ wotDistPartial_le_one A k (T.1 g) (S.1 g)) subset_union_left
  rw [wLeashDistPartial₂_def]
  linarith

/-- Upper bound for `s^{(n, k)}` in terms of `w_{G, Γ}^{(n, k)}`:
`s^{(n, k)}(T, S) ≤ 2 ^ (n + 1) * w_{G, Γ}^{(n, k)}(T, S)`. -/
theorem sLeashDist_le_pow_mul_wLeashDistPartial₂ (n k : ℕ) (T S : MixingAction G Γ μ) :
    sLeashDist A K Γ n k T S ≤ (2 : ℝ) ^ (n + 1) * wLeashDistPartial₂ A K Γ n k T S := by
  rw [sLeashDist_def]
  refine sSup_image_le (mul_nonneg (by positivity) (wLeashDistPartial₂_nonneg A K Γ n k T S))
    fun g hg ↦ ?_
  rcases hg with hgΓ | hgK
  · have hle : wotDistPartial A k (T.1 g) (S.1 g) ≤ wLeashDistPartial₂ A K Γ n k T S :=
      (le_sSup_image_of_mem (fun h ↦ wotDistPartial_le_one A k (T.1 h) (S.1 h)) hgΓ).trans
        (le_add_of_nonneg_left (groupWotDistPartial₂_nonneg A K n k T.1 S.1))
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    exact hle.trans ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right hpow (wLeashDistPartial₂_nonneg A K Γ n k T S)))
  · obtain ⟨i, hi, hgi⟩ := mem_iUnion₂.mp hgK
    have hi_le : i + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hi_le
    have h1 : (1 / 2 : ℝ) ^ (n + 1) * wotDistPartial A k (T.1 g) (S.1 g) ≤
        wLeashDistPartial₂ A K Γ n k T S :=
      ((mul_le_mul_of_nonneg_right hpow (wotDistPartial_nonneg A k _ _)).trans
        (wotDistPartial_le_of_groupWotDistPartial₂ A K n k T.1 S.1 hi hgi)).trans
        (le_add_of_nonneg_right
          (sSup_image_nonneg (fun h ↦ wotDistPartial_nonneg A k (T.1 h) (S.1 h)) Γ))
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
    have hcancel : (2 : ℝ) ^ (n + 1) *
        ((1 / 2 : ℝ) ^ (n + 1) * wotDistPartial A k (T.1 g) (S.1 g)) =
        wotDistPartial A k (T.1 g) (S.1 g) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith

private lemma biLipschitz_wLeashDistPartial₂_sLeashDist :
    ∀ p : ℕ × ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ T S : MixingAction G Γ μ,
      c₁ * wLeashDistPartial₂ A K Γ p.1 p.2 T S ≤ sLeashDist A K Γ p.1 p.2 T S ∧
      sLeashDist A K Γ p.1 p.2 T S ≤ c₂ * wLeashDistPartial₂ A K Γ p.1 p.2 T S := fun ⟨n, k⟩ ↦
  ⟨1 / 2, by norm_num, (2 : ℝ) ^ (n + 1), by positivity, fun T S ↦
    ⟨by linarith [wLeashDistPartial₂_le_two_mul_sLeashDist A K Γ n k T S],
     sLeashDist_le_pow_mul_wLeashDistPartial₂ A K Γ n k T S⟩⟩

private lemma isOpen_pball_wLeashDistPartial₂ (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤)
    (p : ℕ × ℕ) (T : MixingAction G Γ μ) (ε : ℝ) :
    @IsOpen (MixingAction G Γ μ)
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
      (pball (wLeashDistPartial₂ A K Γ p.1 p.2) T ε) := by
  rw [← wLeashDist_topology_eq_leashDist A K Γ hA hK_compact hK_gen]
  let _ : MetricSpace (MixingAction G Γ μ) := wLeashMetricSpace A K Γ hA hK_gen
  exact isOpen_pball_of_le_dist (isPseudometricFun_wLeashDistPartial₂ A K Γ p.1 p.2)
    (fun U V ↦ (wLeashDistPartial₂_le_wLeashDistPartial A K Γ p.1 p.2 U V).trans
      (wLeashDistPartial_le_wLeashDist A K Γ p.1 U V)) T ε

/-- Neighborhood basis at `T` for the leash topology formed by the supremum pseudometric balls
`pball (sLeashDist A K Γ n k) T ε`. -/
theorem hasBasis_nhds_sLeashDist (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) (T : MixingAction G Γ μ) :
    (@nhds (MixingAction G Γ μ)
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace T).HasBasis
      (fun p : (ℕ × ℕ) × ℝ ↦ 0 < p.2)
      (fun p ↦ pball (sLeashDist A K Γ p.1.1 p.1.2) T p.2) := by
  let _ : TopologicalSpace (MixingAction G Γ μ) :=
    (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
  have hbasis₁ : IsTopologicalBasis
      {U : Set (MixingAction G Γ μ) | ∃ (p : ℕ × ℕ) (S : MixingAction G Γ μ) (ε : ℝ),
        0 < ε ∧ U = pball (wLeashDistPartial₂ A K Γ p.1 p.2) S ε} := by
    convert isTopologicalBasis_wLeashDistPartial₂ A K Γ hA hK_compact hK_gen using 1
    ext U; simp only [mem_ofPred_eq, Prod.exists]
  exact hasBasis_nhds_pball_of_equiv
    (fun p : ℕ × ℕ ↦ isPseudometricFun_wLeashDistPartial₂ A K Γ p.1 p.2)
    (fun p : ℕ × ℕ ↦ isPseudometricFun_sLeashDist A K Γ p.1 p.2)
    (biLipschitz_wLeashDistPartial₂_sLeashDist A K Γ)
    (fun p S ε _ ↦ isOpen_pball_wLeashDistPartial₂ A K Γ hA hK_compact hK_gen p S ε)
    hbasis₁ T

/-- Topological basis for the leash topology formed by the supremum pseudometric balls
`pball (sLeashDist A K Γ n k) T ε`. -/
theorem isTopologicalBasis_sLeashDist (hA : DenseRange A) (hK_compact : ∀ i, IsCompact (K i))
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @IsTopologicalBasis (MixingAction G Γ μ)
      (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
      {U : Set (MixingAction G Γ μ) | ∃ (n k : ℕ) (T : MixingAction G Γ μ) (ε : ℝ),
        0 < ε ∧ U = pball (sLeashDist A K Γ n k) T ε} := by
  let _ : TopologicalSpace (MixingAction G Γ μ) :=
    (leashMetricSpace A K Γ hA hK_gen).toUniformSpace.toTopologicalSpace
  have hbasis₁ : IsTopologicalBasis
      {U : Set (MixingAction G Γ μ) | ∃ (p : ℕ × ℕ) (S : MixingAction G Γ μ) (ε : ℝ),
        0 < ε ∧ U = pball (wLeashDistPartial₂ A K Γ p.1 p.2) S ε} := by
    convert isTopologicalBasis_wLeashDistPartial₂ A K Γ hA hK_compact hK_gen using 1
    ext U; simp only [mem_ofPred_eq, Prod.exists]
  convert isTopologicalBasis_pball_of_equiv
      (fun p : ℕ × ℕ ↦ isPseudometricFun_wLeashDistPartial₂ A K Γ p.1 p.2)
      (fun p : ℕ × ℕ ↦ isPseudometricFun_sLeashDist A K Γ p.1 p.2)
      (biLipschitz_wLeashDistPartial₂_sLeashDist A K Γ)
      (fun p S ε _ ↦ isOpen_pball_wLeashDistPartial₂ A K Γ hA hK_compact hK_gen p S ε)
      hbasis₁ using 1
  ext U; simp only [mem_ofPred_eq, Prod.exists]

end AlternativeProb

end AlternativeLeashAndBasis

end Papers.arxiv_2412_12352
