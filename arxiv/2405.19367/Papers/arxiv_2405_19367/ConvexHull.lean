module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Sanabria, Adolfo Pimienta, Semiramis
   Zambrano, "Soft convex structures", arXiv:2405.19367 (v1), https://arxiv.org/abs/2405.19367v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2405_19367.ParameterSlices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Soft Convex Hull Operator and Soft Convex Morphisms

This module formalizes Section 3 of José Sanabria, Adolfo Pimienta, and Semiramis Zambrano,
*Soft convex structures* (`main.tex`, `arXiv:2405.19367v1`).

## Main declarations

- `Papers.arxiv_2405_19367.crispConvexHull`, `Papers.arxiv_2405_19367.softConvexHull`:
  crisp convex hull and soft convex hull $co(\Omega_E)$ (Definition 3.1 `\label{Def4.1}`).
- `Papers.arxiv_2405_19367.prop_3_1`: the six fundamental properties of the soft convex hull
  operator (normalization, extensivity, monotonicity, idempotence, upward-directed additivity,
  and fixed-point characterization).
- `Papers.arxiv_2405_19367.IsSoftHullOperator`, `Papers.arxiv_2405_19367.thm_3_1`:
  axiomatic characterization of soft hull operators inducing soft convex structures
  (Theorem 3.1 `\label{Theo4.1}`).
- `Papers.arxiv_2405_19367.slicewiseConvexHull`,
  `Papers.arxiv_2405_19367.prop_3_2_slicewiseConvexHull_le_softConvexHull`,
  `Papers.arxiv_2405_19367.cor_3_1_slicewiseConvexHull_eq_iff`: slicewise hull $(co\Omega, E)$
  and strict inclusion witness (`\label{Prop4.2}`, Corollary 3.1, Example 3.1).
- `Papers.arxiv_2405_19367.IsSoftConvexPreserving`,
  `Papers.arxiv_2405_19367.IsSoftConvexToConvex`: SCP and SCC soft functions, their hull
  characterizations, and closure under composition.

## Source correspondence

- `main.tex` (Section 3, lines 311–496): Definition 3.1, Proposition 3.1, Theorem 3.1,
  Definition 3.2,
  Proposition 3.2, Corollary 3.1, Example 3.1, Definition 3.3, Theorem 3.2, Proposition 3.3,
  Theorem 3.3, and Proposition 3.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_19367

/-! ### Crisp and Soft Convex Hull Operators (Definition 3.1, Proposition 3.1) -/

/-- The crisp convex hull of $A \subseteq X$ with respect to a family $\Upsilon \subseteq
\mathcal{P}(X)$, defined as the intersection of all $B \in \Upsilon$ containing $A$
(`main.tex`, Section 3, line 376). -/
@[expose] def crispConvexHull {X : Type*} (ϒ : Set (Set X)) (A : Set X) : Set X :=
  ⋂₀ {B ∈ ϒ | A ⊆ B}

theorem crispConvexHull_def {X : Type*} (ϒ : Set (Set X)) (A : Set X) :
    crispConvexHull ϒ A = ⋂₀ {B ∈ ϒ | A ⊆ B} :=
  rfl

theorem subset_crispConvexHull {X : Type*} (ϒ : Set (Set X)) (A : Set X) :
    A ⊆ crispConvexHull ϒ A := by
  intro x hx
  simp only [crispConvexHull_def, Set.mem_sInter, Set.mem_ofPred_eq]
  exact fun _ ⟨_, hAB⟩ ↦ hAB hx

theorem crispConvexHull_subset {X : Type*} {ϒ : Set (Set X)} {A B : Set X}
    (hB : B ∈ ϒ) (hAB : A ⊆ B) :
    crispConvexHull ϒ A ⊆ B :=
  Set.sInter_subset_of_mem ⟨hB, hAB⟩

theorem crispConvexHull_mem {X : Type*} {ϒ : Set (Set X)} (hϒ : IsCrispConvexStructure ϒ)
    (A : Set X) :
    crispConvexHull ϒ A ∈ ϒ :=
  hϒ.sInter_mem _ (fun _ hB ↦ hB.1)

/-- The *soft convex hull* $co(\Omega_E)$ of a soft set $\Omega_E \in \mathcal{S}_E(X)$ in a
soft convex space $(X, \zeta, E)$, defined as $\widetilde{\bigcap}\{O_E \in \zeta : \Omega_E
\widetilde{\subseteq} O_E\}$ (`main.tex`, Definition 3.1 `\label{Def4.1}`, lines 313–318). -/
@[expose] def softConvexHull {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) :
    SoftSet X E :=
  sInf {O ∈ ζ | Ω ≤ O}

theorem softConvexHull_def {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) :
    softConvexHull ζ Ω = sInf {O ∈ ζ | Ω ≤ O} :=
  rfl

theorem softConvexHull_mem {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) (Ω : SoftSet X E) :
    softConvexHull ζ Ω ∈ ζ :=
  hζ.sInf_mem _ (fun _ hO ↦ hO.1)

theorem softConvexHull_le {X E : Type*} {ζ : Set (SoftSet X E)} {Ω O : SoftSet X E}
    (hO : O ∈ ζ) (hΩO : Ω ≤ O) :
    softConvexHull ζ Ω ≤ O :=
  sInf_le ⟨hO, hΩO⟩

/-- Proposition 3.1(1) (`main.tex:326`, Soft normalization law): $co(\Phi_E) = \Phi_E$. -/
theorem softConvexHull_bot {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) :
    softConvexHull ζ ⊥ = ⊥ :=
  le_antisymm (softConvexHull_le hζ.bot_mem le_rfl) bot_le

/-- Proposition 3.1(2) (`main.tex:327`, Soft extensive law): $\Omega_E \widetilde{\subseteq}
co(\Omega_E)$. -/
theorem le_softConvexHull {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) :
    Ω ≤ softConvexHull ζ Ω :=
  le_sInf fun _ hO ↦ hO.2

/-- Proposition 3.1(3) (`main.tex:328`, Soft monotone law): $\Omega_E \widetilde{\subseteq} O_E
\implies co(\Omega_E) \widetilde{\subseteq} co(O_E)$. -/
theorem softConvexHull_mono {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) {Ω O : SoftSet X E} (h : Ω ≤ O) :
    softConvexHull ζ Ω ≤ softConvexHull ζ O :=
  softConvexHull_le (softConvexHull_mem hζ O) (h.trans (le_softConvexHull ζ O))

/-- Proposition 3.1(4) (`main.tex:329`, Soft idempotent law): $co(co(\Omega_E)) = co(\Omega_E)$. -/
theorem softConvexHull_idem {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) (Ω : SoftSet X E) :
    softConvexHull ζ (softConvexHull ζ Ω) = softConvexHull ζ Ω :=
  le_antisymm (softConvexHull_le (softConvexHull_mem hζ Ω) le_rfl)
    (le_softConvexHull ζ (softConvexHull ζ Ω))

/-- Proposition 3.1(5) (`main.tex:330-331`, Soft upward directed additive law): for every soft
upward directed family $\{(\Omega_i, E) : i \in I\}$,
$co(\widetilde{\bigcup}_{i \in I} \Omega_i) = \widetilde{\bigcup}_{i \in I} co(\Omega_i)$. -/
theorem softConvexHull_iSup_of_directed {X E I : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) {Ω : I → SoftSet X E} (hdir : IsSoftUpwardDirected Ω) :
    softConvexHull ζ (⨆ i, Ω i) = ⨆ i, softConvexHull ζ (Ω i) := by
  apply le_antisymm
  · have hdir' : IsSoftUpwardDirected (fun i ↦ softConvexHull ζ (Ω i)) := by
      intro i₁ i₂
      obtain ⟨i₃, h₁, h₂⟩ := hdir i₁ i₂
      exact ⟨i₃, softConvexHull_mono hζ h₁, softConvexHull_mono hζ h₂⟩
    have hmem : (⨆ i, softConvexHull ζ (Ω i)) ∈ ζ :=
      hζ.iSup_directed_mem _ (fun i ↦ softConvexHull_mem hζ (Ω i)) hdir'
    refine softConvexHull_le hmem (iSup_le fun i ↦ ?_)
    exact (le_softConvexHull ζ (Ω i)).trans (le_iSup (fun j ↦ softConvexHull ζ (Ω j)) i)
  · exact iSup_le fun i ↦ softConvexHull_mono hζ (le_iSup Ω i)

/-- Proposition 3.1(6) (`main.tex:332`): $\Omega_E \in \zeta \iff \Omega_E = co(\Omega_E)$. -/
theorem mem_iff_softConvexHull_eq_self {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) (Ω : SoftSet X E) :
    Ω ∈ ζ ↔ Ω = softConvexHull ζ Ω := by
  refine ⟨fun hΩ ↦ le_antisymm (le_softConvexHull ζ Ω) (softConvexHull_le hΩ le_rfl),
    fun heq ↦ ?_⟩
  rw [heq]
  exact softConvexHull_mem hζ Ω

/-- Combined statement of Proposition 3.1 (`main.tex:323-334`). -/
theorem prop_3_1 {X E : Type*} {ζ : Set (SoftSet X E)} (hζ : IsSoftConvexStructure ζ) :
    softConvexHull ζ ⊥ = ⊥ ∧
    (∀ Ω : SoftSet X E, Ω ≤ softConvexHull ζ Ω) ∧
    (∀ {Ω O : SoftSet X E}, Ω ≤ O → softConvexHull ζ Ω ≤ softConvexHull ζ O) ∧
    (∀ Ω : SoftSet X E, softConvexHull ζ (softConvexHull ζ Ω) = softConvexHull ζ Ω) ∧
    (∀ {I : Type*} (Ω : I → SoftSet X E), IsSoftUpwardDirected Ω →
      softConvexHull ζ (⨆ i, Ω i) = ⨆ i, softConvexHull ζ (Ω i)) ∧
    (∀ Ω : SoftSet X E, Ω ∈ ζ ↔ Ω = softConvexHull ζ Ω) :=
  ⟨softConvexHull_bot hζ, le_softConvexHull ζ, fun h ↦ softConvexHull_mono hζ h,
    softConvexHull_idem hζ, fun _ hdir ↦ softConvexHull_iSup_of_directed hζ hdir,
    mem_iff_softConvexHull_eq_self hζ⟩

/-! ### Axiomatic Soft Hull Operators (Theorem 3.1 `\label{Theo4.1}`) -/

/-- A *soft hull operator* on $X$ over $E$ (`main.tex`, Theorem 3.1 `\label{Theo4.1}`,
lines 345–360 and line 373): an operator $\eta : \mathcal{S}_E(X) \to \mathcal{S}_E(X)$ satisfying
normalization, extensivity, monotonicity, idempotence, and upward-directed additivity. -/
structure IsSoftHullOperator {X E : Type*} (η : SoftSet X E → SoftSet X E) : Prop where
  map_bot : η ⊥ = ⊥
  le_map : ∀ Ω : SoftSet X E, Ω ≤ η Ω
  mono : ∀ {Ω O : SoftSet X E}, Ω ≤ O → η Ω ≤ η O
  idem : ∀ Ω : SoftSet X E, η (η Ω) = η Ω
  map_sSup_directed : ∀ ℱ : Set (SoftSet X E),
    IsSoftUpwardDirectedSet ℱ → η (sSup ℱ) = sSup (η '' ℱ)

theorem IsSoftHullOperator.map_iSup_directed {X E I : Type*}
    {η : SoftSet X E → SoftSet X E} (hη : IsSoftHullOperator η)
    {Ω : I → SoftSet X E} (hdir : IsSoftUpwardDirected Ω) :
    η (⨆ i, Ω i) = ⨆ i, η (Ω i) := by
  rw [← sSup_range, hη.map_sSup_directed (Set.range Ω), ← Set.range_comp, sSup_range]
  · rfl
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
    obtain ⟨i₃, h₁, h₂⟩ := hdir i₁ i₂
    exact ⟨Ω i₃, ⟨i₃, rfl⟩, h₁, h₂⟩

theorem IsSoftConvexStructure.softConvexHull_isSoftHullOperator {X E : Type*}
    {ζ : Set (SoftSet X E)} (hζ : IsSoftConvexStructure ζ) :
    IsSoftHullOperator (softConvexHull ζ) where
  map_bot := softConvexHull_bot hζ
  le_map := le_softConvexHull ζ
  mono h := softConvexHull_mono hζ h
  idem := softConvexHull_idem hζ
  map_sSup_directed ℱ hdir := by
    apply le_antisymm
    · rw [sSup_eq_iSup', softConvexHull_iSup_of_directed hζ]
      · refine iSup_le fun Ω ↦ ?_
        exact le_sSup ⟨Ω.1, Ω.2, rfl⟩
      · intro a b
        obtain ⟨c, hc, ha, hb⟩ := hdir a.1 a.2 b.1 b.2
        exact ⟨⟨c, hc⟩, ha, hb⟩
    · refine sSup_le ?_
      rintro _ ⟨Ω, hΩℱ, rfl⟩
      exact softConvexHull_mono hζ (le_sSup hΩℱ)

/-- The family $\zeta_\eta = \{\Omega_E \in \mathcal{S}_E(X) : \eta(\Omega_E) = \Omega_E\}$
associated with a soft hull operator $\eta$ (`main.tex`, Theorem 3.1 `\label{Theo4.1}`,
line 357). -/
@[expose] def hullFixedSoftConvexStructure {X E : Type*} (η : SoftSet X E → SoftSet X E) :
    Set (SoftSet X E) :=
  {Ω : SoftSet X E | η Ω = Ω}

@[simp]
theorem mem_hullFixedSoftConvexStructure_iff {X E : Type*} (η : SoftSet X E → SoftSet X E)
    (Ω : SoftSet X E) :
    Ω ∈ hullFixedSoftConvexStructure η ↔ η Ω = Ω :=
  Iff.rfl

/-- Theorem 3.1 (`\label{Theo4.1}`, `main.tex:345-360`): if $\eta$ is a soft hull operator on $X$,
then $\zeta_\eta = \{\Omega_E : \eta(\Omega_E) = \Omega_E\}$ is a soft convex structure on $X$
whose soft convex hull operator coincides with $\eta$. -/
theorem thm_3_1 {X E : Type*} {η : SoftSet X E → SoftSet X E} (hη : IsSoftHullOperator η) :
    IsSoftConvexStructure (hullFixedSoftConvexStructure η) ∧
      ∀ Ω : SoftSet X E, η Ω = softConvexHull (hullFixedSoftConvexStructure η) Ω := by
  have hζ : IsSoftConvexStructure (hullFixedSoftConvexStructure η) :=
    { bot_mem := hη.map_bot
      top_mem := le_antisymm le_top (hη.le_map ⊤)
      sInf_mem := fun ℱ hℱ ↦ by
        apply le_antisymm _ (hη.le_map (sInf ℱ))
        refine le_sInf fun Ω hΩℱ ↦ ?_
        calc η (sInf ℱ) ≤ η Ω := hη.mono (sInf_le hΩℱ)
          _ = Ω := hℱ hΩℱ
      sSup_directed_mem := fun ℱ hℱ hdir ↦ by
        rw [mem_hullFixedSoftConvexStructure_iff, hη.map_sSup_directed ℱ hdir]
        have himg : η '' ℱ = ℱ := by
          ext Ω
          simp only [Set.mem_image]
          refine ⟨?_, fun hΩℱ ↦ ⟨Ω, hΩℱ, hℱ hΩℱ⟩⟩
          rintro ⟨O, hOℱ, rfl⟩
          rwa [hℱ hOℱ]
        rw [himg] }
  refine ⟨hζ, fun Ω ↦ le_antisymm ?_ ?_⟩
  · calc η Ω
        ≤ η (softConvexHull (hullFixedSoftConvexStructure η) Ω) :=
          hη.mono (le_softConvexHull (hullFixedSoftConvexStructure η) Ω)
      _ = softConvexHull (hullFixedSoftConvexStructure η) Ω :=
          softConvexHull_mem hζ Ω
  · exact softConvexHull_le (ζ := hullFixedSoftConvexStructure η) (hη.idem Ω) (hη.le_map Ω)

/-! ### Slicewise Convex Hull and Comparison (`\label{Prop4.2}`, Corollary 3.1, Example 3.1) -/

/-- The soft set $(co\Omega, E)$ obtained by taking the crisp convex hull of $\Omega(e)$ inside
$\zeta(e)$ independently for each parameter $e \in E$ (`main.tex`, Definition 3.2,
lines 375–377). -/
@[expose] def slicewiseConvexHull {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) :
    SoftSet X E :=
  fun e ↦ crispConvexHull (sliceConvexStructure ζ e) (Ω e)

theorem slicewiseConvexHull_def {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) :
    slicewiseConvexHull ζ Ω = fun e ↦ crispConvexHull (sliceConvexStructure ζ e) (Ω e) :=
  rfl

@[simp]
theorem slicewiseConvexHull_apply {X E : Type*} (ζ : Set (SoftSet X E)) (Ω : SoftSet X E) (e : E) :
    slicewiseConvexHull ζ Ω e = crispConvexHull (sliceConvexStructure ζ e) (Ω e) :=
  rfl

/-- Proposition 3.2 (`\label{Prop4.2}`, `main.tex:379-381`): in any soft convex space
$(X, \zeta, E)$, $(co\Omega, E) \widetilde{\subseteq} co(\Omega, E)$ for every
$\Omega_E \in \mathcal{S}_E(X)$. -/
theorem prop_3_2_slicewiseConvexHull_le_softConvexHull {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) (Ω : SoftSet X E) :
    slicewiseConvexHull ζ Ω ≤ softConvexHull ζ Ω := by
  intro e
  exact crispConvexHull_subset ⟨softConvexHull ζ Ω, softConvexHull_mem hζ Ω, rfl⟩
    (le_softConvexHull ζ Ω e)

/-- Corollary 3.1 (`main.tex:387-389`): in a soft convex space $(X, \zeta, E)$,
$(co\Omega, E) = co(\Omega, E)$ if and only if $(co\Omega, E)^c$ is a soft $\zeta$-concave set. -/
theorem cor_3_1_slicewiseConvexHull_eq_iff {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) (Ω : SoftSet X E) :
    slicewiseConvexHull ζ Ω = softConvexHull ζ Ω ↔
      IsSoftConcaveSet ζ (slicewiseConvexHull ζ Ω)ᶜ := by
  rw [isSoftConcaveSet_iff, compl_compl, mem_iff_softConvexHull_eq_self hζ]
  exact ⟨fun h ↦ by
    rw [h]
    exact (softConvexHull_idem hζ Ω).symm,
    fun h ↦ by
      apply le_antisymm (prop_3_2_slicewiseConvexHull_le_softConvexHull hζ Ω)
      rw [h]
      exact softConvexHull_mono hζ
        (fun e ↦ subset_crispConvexHull (sliceConvexStructure ζ e) (Ω e))⟩

/-- The smallest soft convex structure containing a given family $\mathcal{F} \subseteq
\mathcal{S}_E(X)$, used to construct the soft convex structure in Example 3.1
(`main.tex:395-398`). -/
def generatedSoftConvexStructure {X E : Type*} (ℱ : Set (SoftSet X E)) : Set (SoftSet X E) :=
  sInf {ζ : Set (SoftSet X E) | ℱ ⊆ ζ ∧ IsSoftConvexStructure ζ}

theorem subset_generatedSoftConvexStructure {X E : Type*} (ℱ : Set (SoftSet X E)) :
    ℱ ⊆ generatedSoftConvexStructure ℱ := by
  intro Ω hΩ
  rw [generatedSoftConvexStructure, Set.sInf_eq_sInter, Set.mem_sInter]
  exact fun _ ⟨hsub, _⟩ ↦ hsub hΩ

theorem generatedSoftConvexStructure_subset {X E : Type*} {ℱ ζ : Set (SoftSet X E)}
    (hsub : ℱ ⊆ ζ) (hζ : IsSoftConvexStructure ζ) :
    generatedSoftConvexStructure ℱ ⊆ ζ :=
  Set.sInter_subset_of_mem ⟨hsub, hζ⟩

theorem isSoftConvexStructure_generatedSoftConvexStructure {X E : Type*}
    (ℱ : Set (SoftSet X E)) :
    IsSoftConvexStructure (generatedSoftConvexStructure ℱ) where
  bot_mem := by
    rw [generatedSoftConvexStructure, Set.sInf_eq_sInter, Set.mem_sInter]
    exact fun _ ⟨_, hζ⟩ ↦ hζ.bot_mem
  top_mem := by
    rw [generatedSoftConvexStructure, Set.sInf_eq_sInter, Set.mem_sInter]
    exact fun _ ⟨_, hζ⟩ ↦ hζ.top_mem
  sInf_mem 𝒢 h𝒢 := by
    rw [generatedSoftConvexStructure, Set.sInf_eq_sInter, Set.mem_sInter]
    exact fun ζ hζ ↦ hζ.2.sInf_mem 𝒢 fun Ω hΩ𝒢 ↦ h𝒢 hΩ𝒢 ζ hζ
  sSup_directed_mem 𝒢 h𝒢 hdir := by
    rw [generatedSoftConvexStructure, Set.sInf_eq_sInter, Set.mem_sInter]
    exact fun ζ hζ ↦ hζ.2.sSup_directed_mem 𝒢 (fun Ω hΩ𝒢 ↦ h𝒢 hΩ𝒢 ζ hζ) hdir

/-- Literal test soft set $\Omega = \{(e_1, \{x_3\}), (e_2, \{x_1, x_3\})\}$ written in
Example 3.1 (`main.tex:396`). -/
def examplePaperLiteralSoftSet : SoftSet (Fin 3) (Fin 2)
  | 0 => {2}
  | 1 => {0, 2}

/-- In the soft convex structure generated by Example 2.1, the literal soft set
$\{(e_1, \{x_3\}), (e_2, \{x_1, x_3\})\}$ from `main.tex:396` satisfies
$(co\Omega, E) = \Omega_3 = co(\Omega, E)$. -/
theorem example_3_1_paper_literal_eq :
    let ζ := generatedSoftConvexStructure exampleSoftFamily
    slicewiseConvexHull ζ examplePaperLiteralSoftSet = exampleSoftSet₃ ∧
    softConvexHull ζ examplePaperLiteralSoftSet = exampleSoftSet₃ := by
  intro ζ
  have hζ : IsSoftConvexStructure ζ := isSoftConvexStructure_generatedSoftConvexStructure _
  have hΩ₃_mem : exampleSoftSet₃ ∈ ζ := by
    refine subset_generatedSoftConvexStructure exampleSoftFamily ?_
    rw [exampleSoftFamily_def]
    simp
  have hle_Ω₃ : examplePaperLiteralSoftSet ≤ exampleSoftSet₃ := by
    intro e
    fin_cases e <;> simp [examplePaperLiteralSoftSet, exampleSoftSet₃_apply]
  let 𝒲₀ : Set (SoftSet (Fin 3) (Fin 2)) :=
    {O | (2 : Fin 3) ∈ O 0 → O 0 = Set.univ}
  have h𝒲₀ : IsSoftConvexStructure 𝒲₀ :=
    { bot_mem := by simp [𝒲₀]
      top_mem := by simp [𝒲₀]
      sInf_mem := fun ℱ hℱ h2 ↦ by
        rw [sInf_apply, Set.iInf_eq_iInter, Set.mem_iInter] at h2
        rw [sInf_apply, Set.iInf_eq_iInter]
        ext x
        simp only [Set.mem_iInter, Set.mem_univ, iff_true]
        rintro ⟨O, hOℱ⟩
        have hOeq : O 0 = Set.univ := hℱ hOℱ (h2 ⟨O, hOℱ⟩)
        change x ∈ O 0
        rw [hOeq]
        trivial
      sSup_directed_mem := fun ℱ hℱ _ h2 ↦ by
        rw [sSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at h2
        obtain ⟨⟨O, hOℱ⟩, h2O⟩ := h2
        have hOeq : O 0 = Set.univ := hℱ hOℱ h2O
        exact Set.eq_univ_of_univ_subset (hOeq ▸ le_sSup hOℱ 0) }
  have hsub𝒲₀ : exampleSoftFamily ⊆ 𝒲₀ := by
    intro O hO
    rw [exampleSoftFamily_def] at hO
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hO
    rcases hO with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [𝒲₀, exampleSoftSet₁_apply, exampleSoftSet₂_apply, exampleSoftSet₃_apply,
        exampleSoftSet₄_apply, exampleSoftSet₅_apply]
  have hζ_sub_𝒲₀ : ζ ⊆ 𝒲₀ := generatedSoftConvexStructure_subset hsub𝒲₀ h𝒲₀
  have hslice_eq : slicewiseConvexHull ζ examplePaperLiteralSoftSet = exampleSoftSet₃ := by
    funext e
    fin_cases e
    · apply Set.Subset.antisymm
      · exact (prop_3_2_slicewiseConvexHull_le_softConvexHull hζ _ 0).trans
          (softConvexHull_le hΩ₃_mem hle_Ω₃ 0)
      · intro x _
        rw [slicewiseConvexHull_apply, crispConvexHull_def, Set.mem_sInter]
        intro B hB
        obtain ⟨⟨O, hOζ, rfl⟩, hsub⟩ := hB
        have h2O : (2 : Fin 3) ∈ O 0 := hsub (by simp [examplePaperLiteralSoftSet])
        change x ∈ O 0
        rw [hζ_sub_𝒲₀ hOζ h2O]
        trivial
    · apply Set.Subset.antisymm
      · exact (prop_3_2_slicewiseConvexHull_le_softConvexHull hζ _ 1).trans
          (softConvexHull_le hΩ₃_mem hle_Ω₃ 1)
      · have h1 : ({0, 2} : Set (Fin 3)) ⊆ slicewiseConvexHull ζ examplePaperLiteralSoftSet 1 :=
          subset_crispConvexHull _ _
        simpa [examplePaperLiteralSoftSet, exampleSoftSet₃_apply] using h1
  refine ⟨hslice_eq, le_antisymm (softConvexHull_le hΩ₃_mem hle_Ω₃) ?_⟩
  rw [← hslice_eq]
  exact prop_3_2_slicewiseConvexHull_le_softConvexHull hζ examplePaperLiteralSoftSet

/-- Test soft set $\Omega = \{(e_1, \{x_2\}), (e_2, \{x_2, x_3\})\}$ witnessing strict inequality
$(co\Omega, E) \subsetneq co(\Omega, E)$ in Example 3.1 (`main.tex:395-398`). -/
def exampleStrictHullSoftSet : SoftSet (Fin 3) (Fin 2)
  | 0 => {1}
  | 1 => {1, 2}

/-- Repaired witness for Example 3.1 (`main.tex:395-398`): in the soft convex structure generated
by Example 2.1, $(co\Omega, E) \widetilde{\subseteq} co(\Omega, E)$ holds while
$(co\Omega, E) \neq co(\Omega, E)$. -/
theorem example_3_1_strict_inclusion :
    let ζ := generatedSoftConvexStructure exampleSoftFamily
    slicewiseConvexHull ζ exampleStrictHullSoftSet ≤ softConvexHull ζ exampleStrictHullSoftSet ∧
    slicewiseConvexHull ζ exampleStrictHullSoftSet ≠
      softConvexHull ζ exampleStrictHullSoftSet := by
  intro ζ
  have hζ : IsSoftConvexStructure ζ := isSoftConvexStructure_generatedSoftConvexStructure _
  refine ⟨prop_3_2_slicewiseConvexHull_le_softConvexHull hζ exampleStrictHullSoftSet, fun heq ↦ ?_⟩
  let 𝒲 : Set (SoftSet (Fin 3) (Fin 2)) :=
    {O | (1 : Fin 3) ∈ O 0 ∧ (1 : Fin 3) ∈ O 1 ∧ (2 : Fin 3) ∈ O 1 → (0 : Fin 3) ∈ O 0}
  have h𝒲 : IsSoftConvexStructure 𝒲 :=
    { bot_mem := by simp [𝒲]
      top_mem := by simp [𝒲]
      sInf_mem := fun ℱ hℱ ⟨h0, h1, h2⟩ ↦ by
        rw [sInf_apply, Set.iInf_eq_iInter, Set.mem_iInter] at h0 h1 h2 ⊢
        rintro ⟨O, hOℱ⟩
        exact hℱ hOℱ ⟨h0 ⟨O, hOℱ⟩, h1 ⟨O, hOℱ⟩, h2 ⟨O, hOℱ⟩⟩
      sSup_directed_mem := fun ℱ hℱ hdir ⟨h0, h1, h2⟩ ↦ by
        rw [sSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at h0 h1 h2 ⊢
        obtain ⟨⟨O₁, hO₁ℱ⟩, h0O₁⟩ := h0
        obtain ⟨⟨O₂, hO₂ℱ⟩, h1O₂⟩ := h1
        obtain ⟨⟨O₃, hO₃ℱ⟩, h2O₃⟩ := h2
        obtain ⟨O₁₂, hO₁₂ℱ, hle₁, hle₂⟩ := hdir O₁ hO₁ℱ O₂ hO₂ℱ
        obtain ⟨O₄, hO₄ℱ, hle₁₂, hle₃⟩ := hdir O₁₂ hO₁₂ℱ O₃ hO₃ℱ
        refine ⟨⟨O₄, hO₄ℱ⟩, hℱ hO₄ℱ ⟨?_, ?_, ?_⟩⟩
        · exact hle₁₂ 0 (hle₁ 0 h0O₁)
        · exact hle₁₂ 1 (hle₂ 1 h1O₂)
        · exact hle₃ 1 h2O₃ }
  have hsub𝒲 : exampleSoftFamily ⊆ 𝒲 := by
    intro O hO
    rw [exampleSoftFamily_def] at hO
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hO
    rcases hO with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [𝒲, exampleSoftSet₁_apply, exampleSoftSet₂_apply, exampleSoftSet₃_apply,
        exampleSoftSet₄_apply, exampleSoftSet₅_apply]
  have hhull_mem_𝒲 : softConvexHull ζ exampleStrictHullSoftSet ∈ 𝒲 :=
    generatedSoftConvexStructure_subset hsub𝒲 h𝒲 (softConvexHull_mem hζ exampleStrictHullSoftSet)
  have hle : exampleStrictHullSoftSet ≤ softConvexHull ζ exampleStrictHullSoftSet :=
    le_softConvexHull ζ exampleStrictHullSoftSet
  have h0_in_hull : (0 : Fin 3) ∈ softConvexHull ζ exampleStrictHullSoftSet 0 :=
    hhull_mem_𝒲 ⟨hle 0 (by simp [exampleStrictHullSoftSet]),
      hle 1 (by simp [exampleStrictHullSoftSet]),
      hle 1 (by simp [exampleStrictHullSoftSet])⟩
  have hΩ₄_mem : exampleSoftSet₄ ∈ ζ :=
    subset_generatedSoftConvexStructure exampleSoftFamily exampleSoftSet₄_mem_exampleSoftFamily
  have hslice_sub : slicewiseConvexHull ζ exampleStrictHullSoftSet 0 ⊆ ({1} : Set (Fin 3)) :=
    crispConvexHull_subset ⟨exampleSoftSet₄, hΩ₄_mem, rfl⟩
      (by simp [exampleStrictHullSoftSet])
  have h0_in_slice : (0 : Fin 3) ∈ slicewiseConvexHull ζ exampleStrictHullSoftSet 0 := by
    rw [congrFun heq 0]
    exact h0_in_hull
  have : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hslice_sub h0_in_slice
  simp at this

/-! ### SCP and SCC Soft Functions -/

/-- A soft function $f : (X, \zeta_X, E) \to (Y, \zeta_Y, E)$ is *soft convex preserving*
(**SCP**) if $O_E \in \zeta_Y \implies f^{-1}(O_E) \in \zeta_X$ (`main.tex`, Definition 3.3(1),
line 404). -/
@[expose] def IsSoftConvexPreserving {X Y E : Type*} (ζX : Set (SoftSet X E))
    (ζY : Set (SoftSet Y E)) (f : X → Y) : Prop :=
  ∀ O ∈ ζY, softPreimage f O ∈ ζX

/-- A soft function $f : (X, \zeta_X, E) \to (Y, \zeta_Y, E)$ is *soft convex to convex*
(**SCC**) if $\Omega_E \in \zeta_X \implies f(\Omega_E) \in \zeta_Y$ (`main.tex`,
Definition 3.3(2), line 405). -/
@[expose] def IsSoftConvexToConvex {X Y E : Type*} (ζX : Set (SoftSet X E))
    (ζY : Set (SoftSet Y E)) (f : X → Y) : Prop :=
  ∀ Ω ∈ ζX, softImage f Ω ∈ ζY

/-- Theorem 3.2 (`\label{teorema 4.2}`, `main.tex:412-420`): characterization of soft convex
preserving (**SCP**) soft functions via soft convex hulls. -/
theorem thm_3_2_scp_tfae {X Y E : Type*} {ζX : Set (SoftSet X E)} {ζY : Set (SoftSet Y E)}
    (hζX : IsSoftConvexStructure ζX) (hζY : IsSoftConvexStructure ζY) (f : X → Y) :
    List.TFAE
      [ IsSoftConvexPreserving ζX ζY f,
        ∀ ℱ : Set (SoftSet X E), IsSoftUpwardDirectedSet ℱ →
          softImage f (softConvexHull ζX (sSup ℱ)) ≤ ⨆ Ω : ℱ, softConvexHull ζY (softImage f Ω.1),
        ∀ Ω : SoftSet X E,
          softImage f (softConvexHull ζX Ω) ≤ softConvexHull ζY (softImage f Ω) ] := by
  tfae_have 1 → 3 := by
    intro hscp Ω
    rw [softImage_le_iff_le_softPreimage]
    refine softConvexHull_le (hscp _ (softConvexHull_mem hζY (softImage f Ω))) ?_
    exact (le_softPreimage_softImage f Ω).trans
      (softPreimage_mono f (le_softConvexHull ζY (softImage f Ω)))
  tfae_have 3 → 1 := by
    intro h3 O hO
    rw [mem_iff_softConvexHull_eq_self hζX]
    refine le_antisymm (le_softConvexHull ζX (softPreimage f O)) ?_
    rw [← softImage_le_iff_le_softPreimage]
    calc softImage f (softConvexHull ζX (softPreimage f O))
        ≤ softConvexHull ζY (softImage f (softPreimage f O)) := h3 (softPreimage f O)
      _ ≤ softConvexHull ζY O := softConvexHull_mono hζY (softImage_softPreimage_le f O)
      _ = O := ((mem_iff_softConvexHull_eq_self hζY O).mp hO).symm
  tfae_have 2 → 3 := by
    intro h2 Ω
    let downSet : Set (SoftSet X E) := {O : SoftSet X E | O ≤ Ω}
    have hdir : IsSoftUpwardDirectedSet downSet :=
      fun O₁ _ O₂ _ ↦ ⟨Ω, (le_rfl : Ω ≤ Ω), ‹O₁ ≤ Ω›, ‹O₂ ≤ Ω›⟩
    have hsSup : sSup downSet = Ω := le_antisymm (sSup_le fun _ hO ↦ hO) (le_sSup (le_rfl : Ω ≤ Ω))
    calc softImage f (softConvexHull ζX Ω)
        = softImage f (softConvexHull ζX (sSup downSet)) := by rw [hsSup]
      _ ≤ ⨆ O : downSet, softConvexHull ζY (softImage f O.1) := h2 downSet hdir
      _ ≤ softConvexHull ζY (softImage f Ω) :=
        iSup_le fun O ↦ softConvexHull_mono hζY (softImage_mono f O.2)
  tfae_have 3 → 2 := by
    intro h3 ℱ hdir
    rw [sSup_eq_iSup', softConvexHull_iSup_of_directed hζX, softImage_iSup]
    · exact iSup_mono fun Ω ↦ h3 Ω.1
    · intro a b
      obtain ⟨c, hc, ha, hb⟩ := hdir a.1 a.2 b.1 b.2
      exact ⟨⟨c, hc⟩, ha, hb⟩
  tfae_finish

/-- Indexed-family form of Theorem 3.2(2) for any index universe. -/
theorem IsSoftConvexPreserving.softImage_softConvexHull_iSup_le {X Y E I : Type*}
    {ζX : Set (SoftSet X E)} {ζY : Set (SoftSet Y E)}
    (hζX : IsSoftConvexStructure ζX) (hζY : IsSoftConvexStructure ζY)
    {f : X → Y} (hscp : IsSoftConvexPreserving ζX ζY f)
    {Ω : I → SoftSet X E} (hdir : IsSoftUpwardDirected Ω) :
    softImage f (softConvexHull ζX (⨆ i, Ω i)) ≤ ⨆ i, softConvexHull ζY (softImage f (Ω i)) := by
  have h3 := ((thm_3_2_scp_tfae hζX hζY f).out 1 3).mp hscp
  rw [softConvexHull_iSup_of_directed hζX hdir, softImage_iSup]
  exact iSup_mono fun i ↦ h3 (Ω i)

/-- Proposition 3.3 (`main.tex:448-450`): the composition of two SCP soft functions is SCP. -/
theorem prop_3_3_scp_comp {X Y Z E : Type*} {ζX : Set (SoftSet X E)}
    {ζY : Set (SoftSet Y E)} {ζZ : Set (SoftSet Z E)}
    {f : X → Y} {g : Y → Z}
    (hf : IsSoftConvexPreserving ζX ζY f) (hg : IsSoftConvexPreserving ζY ζZ g) :
    IsSoftConvexPreserving ζX ζZ (g ∘ f) := by
  intro Ξ hΞ
  rw [softPreimage_comp]
  exact hf _ (hg Ξ hΞ)

/-- Theorem 3.3 (`\label{Theo4.3}`, `main.tex:455-463`): characterization of soft convex to convex
(**SCC**) soft functions via soft convex hulls. -/
theorem thm_3_3_scc_tfae {X Y E : Type*} {ζX : Set (SoftSet X E)} {ζY : Set (SoftSet Y E)}
    (hζX : IsSoftConvexStructure ζX) (hζY : IsSoftConvexStructure ζY) (f : X → Y) :
    List.TFAE
      [ IsSoftConvexToConvex ζX ζY f,
        ∀ ℱ : Set (SoftSet X E), IsSoftUpwardDirectedSet ℱ →
          (⨆ Ω : ℱ, softConvexHull ζY (softImage f Ω.1)) ≤
            softImage f (softConvexHull ζX (sSup ℱ)),
        ∀ Ω : SoftSet X E,
          softConvexHull ζY (softImage f Ω) ≤ softImage f (softConvexHull ζX Ω) ] := by
  tfae_have 1 → 3 := by
    intro hscc Ω
    calc softConvexHull ζY (softImage f Ω)
        ≤ softConvexHull ζY (softImage f (softConvexHull ζX Ω)) :=
          softConvexHull_mono hζY (softImage_mono f (le_softConvexHull ζX Ω))
      _ = softImage f (softConvexHull ζX Ω) :=
          ((mem_iff_softConvexHull_eq_self hζY _).mp
            (hscc _ (softConvexHull_mem hζX Ω))).symm
  tfae_have 3 → 1 := by
    intro h3 Ω hΩ
    rw [mem_iff_softConvexHull_eq_self hζY]
    refine le_antisymm (le_softConvexHull ζY (softImage f Ω)) ?_
    calc softConvexHull ζY (softImage f Ω)
        ≤ softImage f (softConvexHull ζX Ω) := h3 Ω
      _ = softImage f Ω := by rw [← (mem_iff_softConvexHull_eq_self hζX Ω).mp hΩ]
  tfae_have 2 → 3 := by
    intro h2 Ω
    let downSet : Set (SoftSet X E) := {O : SoftSet X E | O ≤ Ω}
    have hdir : IsSoftUpwardDirectedSet downSet :=
      fun O₁ _ O₂ _ ↦ ⟨Ω, (le_rfl : Ω ≤ Ω), ‹O₁ ≤ Ω›, ‹O₂ ≤ Ω›⟩
    have hsSup : sSup downSet = Ω := le_antisymm (sSup_le fun _ hO ↦ hO) (le_sSup (le_rfl : Ω ≤ Ω))
    calc softConvexHull ζY (softImage f Ω)
        ≤ ⨆ O : downSet, softConvexHull ζY (softImage f O.1) :=
          le_iSup (fun O : downSet ↦ softConvexHull ζY (softImage f O.1)) ⟨Ω, (le_rfl : Ω ≤ Ω)⟩
      _ ≤ softImage f (softConvexHull ζX (sSup downSet)) := h2 downSet hdir
      _ = softImage f (softConvexHull ζX Ω) := by rw [hsSup]
  tfae_have 3 → 2 := by
    intro h3 ℱ hdir
    rw [sSup_eq_iSup', softConvexHull_iSup_of_directed hζX, softImage_iSup]
    · exact iSup_mono fun Ω ↦ h3 Ω.1
    · intro a b
      obtain ⟨c, hc, ha, hb⟩ := hdir a.1 a.2 b.1 b.2
      exact ⟨⟨c, hc⟩, ha, hb⟩
  tfae_finish

/-- Indexed-family form of Theorem 3.3(2) for any index universe. -/
theorem IsSoftConvexToConvex.iSup_softConvexHull_softImage_le {X Y E I : Type*}
    {ζX : Set (SoftSet X E)} {ζY : Set (SoftSet Y E)}
    (hζX : IsSoftConvexStructure ζX) (hζY : IsSoftConvexStructure ζY)
    {f : X → Y} (hscc : IsSoftConvexToConvex ζX ζY f)
    {Ω : I → SoftSet X E} (hdir : IsSoftUpwardDirected Ω) :
    (⨆ i, softConvexHull ζY (softImage f (Ω i))) ≤ softImage f (softConvexHull ζX (⨆ i, Ω i)) := by
  have h3 := ((thm_3_3_scc_tfae hζX hζY f).out 1 3).mp hscc
  rw [softConvexHull_iSup_of_directed hζX hdir, softImage_iSup]
  exact iSup_mono fun i ↦ h3 (Ω i)

/-- Proposition 3.4 (`main.tex:494-496`): the composition of two SCC soft functions is SCC. -/
theorem prop_3_4_scc_comp {X Y Z E : Type*} {ζX : Set (SoftSet X E)}
    {ζY : Set (SoftSet Y E)} {ζZ : Set (SoftSet Z E)}
    {f : X → Y} {g : Y → Z}
    (hf : IsSoftConvexToConvex ζX ζY f) (hg : IsSoftConvexToConvex ζY ζZ g) :
    IsSoftConvexToConvex ζX ζZ (g ∘ f) := by
  intro Ω hΩ
  rw [softImage_comp]
  exact hg _ (hf Ω hΩ)

end Papers.arxiv_2405_19367
