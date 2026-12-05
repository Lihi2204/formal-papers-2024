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

public import Papers.arxiv_2405_19367.ConvexHull

/-!
# Soft c-Derived Operators and Soft Convex Base Spaces

This module formalizes Sections 4 and 5 of José Sanabria, Adolfo Pimienta, and Semiramis Zambrano,
*Soft convex structures* (`main.tex`, `arXiv:2405.19367v1`).

## Main declarations

- `Papers.arxiv_2405_19367.IsSoftDerivedOperator`,
  `Papers.arxiv_2405_19367.derivedSoftConvexStructure`: soft convexly derived operators $d$ and
  the induced soft convex structure $\zeta_d$ (Definition 4.1 `\label{Def4.1}`, Proposition 4.1
  `\label{prop 4.3.6}`, Proposition 4.2 `\label{Prop5.2}`).
- `Papers.arxiv_2405_19367.IsSoftDerivedPreserving`,
  `Papers.arxiv_2405_19367.prop_4_3_sdp_comp`,
  `Papers.arxiv_2405_19367.prop_4_4_sdp_imp_scp`: soft c-derived preserving (**SDP**) soft
  functions, composition, and implication to **SCP**.
- `Papers.arxiv_2405_19367.IsSoftConvexBase`,
  `Papers.arxiv_2405_19367.baseGeneratedSoftConvexStructure`,
  `Papers.arxiv_2405_19367.thm_5_1`: soft convex bases $\beta$ and the generated soft convex
  structure $\zeta_\beta$ (Definition 5.1, Theorem 5.1).
- `Papers.arxiv_2405_19367.IsSoftBasePreserving`,
  `Papers.arxiv_2405_19367.prop_5_1_sbp_comp`,
  `Papers.arxiv_2405_19367.prop_5_2_sbp_imp_scp`: soft c-base preserving (**SBP**) soft
  functions, composition, and implication to **SCP**.

## Source correspondence

- `main.tex` (Section 4, lines 500–592): Definition 4.1, Proposition 4.1, Proposition 4.2,
  Definition 4.2, Proposition 4.3, and Proposition 4.4.
- `main.tex` (Section 5, lines 595–659): Definition 5.1
  (`SCB1`–`SCB3`), Theorem 5.1, Definition 5.2, Proposition 5.1, and Proposition 5.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_19367

/-! ### Section 4: Soft c-Derived Operators and Soft c-Derived Spaces -/

/-- A mapping $d : \mathcal{S}_E(X) \to \mathcal{S}_E(X)$ is a *soft convexly derived operator*
(*soft c-derived operator*) on $X$ if it satisfies normalization, monotonicity, idempotence of
$d(\Omega) \widetilde{\cup} \Omega$, and upward-directed additivity (`main.tex`, Definition 4.1
`\label{Def4.1}`, lines 503–512). -/
structure IsSoftDerivedOperator {X E : Type*} (d : SoftSet X E → SoftSet X E) : Prop where
  map_bot : d ⊥ = ⊥
  mono : ∀ {Ω O : SoftSet X E}, Ω ≤ O → d Ω ≤ d O
  idem_sup : ∀ Ω : SoftSet X E, d (d Ω ⊔ Ω) ≤ d Ω ⊔ Ω
  map_sSup_directed : ∀ ℱ : Set (SoftSet X E),
    IsSoftUpwardDirectedSet ℱ → d (sSup ℱ) = sSup (d '' ℱ)

theorem IsSoftDerivedOperator.map_iSup_directed {X E I : Type*}
    {d : SoftSet X E → SoftSet X E} (hd : IsSoftDerivedOperator d)
    {Ω : I → SoftSet X E} (hdir : IsSoftUpwardDirected Ω) :
    d (⨆ i, Ω i) = ⨆ i, d (Ω i) := by
  rw [← sSup_range, hd.map_sSup_directed (Set.range Ω), ← Set.range_comp, sSup_range]
  · rfl
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
    obtain ⟨i₃, h₁, h₂⟩ := hdir i₁ i₂
    exact ⟨Ω i₃, ⟨i₃, rfl⟩, h₁, h₂⟩

/-- The family $\zeta_d = \{\Omega_E \in \mathcal{S}_E(X) : d(\Omega_E) \widetilde{\subseteq}
\Omega_E\}$ associated with a soft c-derived operator $d$ (`main.tex`, Proposition 4.1
`\label{prop 4.3.6}`, line 519). -/
@[expose] def derivedSoftConvexStructure {X E : Type*} (d : SoftSet X E → SoftSet X E) :
    Set (SoftSet X E) :=
  {Ω : SoftSet X E | d Ω ≤ Ω}

@[simp]
theorem mem_derivedSoftConvexStructure_iff {X E : Type*} (d : SoftSet X E → SoftSet X E)
    (Ω : SoftSet X E) :
    Ω ∈ derivedSoftConvexStructure d ↔ d Ω ≤ Ω :=
  Iff.rfl

/-- Proposition 4.1 (`\label{prop 4.3.6}`, `main.tex:516-522`): if $d$ is a soft c-derived
operator on $X$, then $\zeta_d = \{\Omega_E : d(\Omega_E) \widetilde{\subseteq} \Omega_E\}$ is a
soft convex structure on $X$, and $\zeta_d = \{d(\Omega_E) \widetilde{\cup} \Omega_E :
\Omega_E \in \mathcal{S}_E(X)\}$. -/
theorem prop_4_1 {X E : Type*} {d : SoftSet X E → SoftSet X E} (hd : IsSoftDerivedOperator d) :
    IsSoftConvexStructure (derivedSoftConvexStructure d) ∧
      derivedSoftConvexStructure d = Set.range (fun Ω : SoftSet X E ↦ d Ω ⊔ Ω) := by
  have hζ : IsSoftConvexStructure (derivedSoftConvexStructure d) :=
    { bot_mem := hd.map_bot.le
      top_mem := (le_top : d ⊤ ≤ ⊤)
      sInf_mem := fun ℱ hℱ ↦ by
        rw [mem_derivedSoftConvexStructure_iff]
        refine le_sInf fun Ω hΩℱ ↦ ?_
        exact (hd.mono (sInf_le hΩℱ)).trans (hℱ hΩℱ)
      sSup_directed_mem := fun ℱ hℱ hdir ↦ by
        rw [mem_derivedSoftConvexStructure_iff, hd.map_sSup_directed ℱ hdir]
        refine sSup_le ?_
        rintro _ ⟨Ω, hΩℱ, rfl⟩
        exact (hℱ hΩℱ).trans (le_sSup hΩℱ) }
  refine ⟨hζ, ?_⟩
  ext Ω
  simp only [mem_derivedSoftConvexStructure_iff, Set.mem_range]
  refine ⟨fun hΩ ↦ ⟨Ω, sup_of_le_right hΩ⟩, ?_⟩
  rintro ⟨O, rfl⟩
  exact hd.idem_sup O

/-- Proposition 4.2 (`\label{Prop5.2}`, `main.tex:539-541`): for a soft c-derived operator $d$,
the soft convex hull in $\zeta_d$ is given by $co_d(\Omega_E) = d(\Omega_E) \widetilde{\cup}
\Omega_E$ for all $\Omega_E \in \mathcal{S}_E(X)$. -/
theorem prop_4_2 {X E : Type*} {d : SoftSet X E → SoftSet X E} (hd : IsSoftDerivedOperator d)
    (Ω : SoftSet X E) :
    softConvexHull (derivedSoftConvexStructure d) Ω = d Ω ⊔ Ω := by
  have hζ : IsSoftConvexStructure (derivedSoftConvexStructure d) := (prop_4_1 hd).1
  apply le_antisymm
  · exact softConvexHull_le (hd.idem_sup Ω) le_sup_right
  · refine sup_le ?_ (le_softConvexHull _ Ω)
    exact (hd.mono (le_softConvexHull _ Ω)).trans (softConvexHull_mem hζ Ω)

/-- A soft function $f : (X, d_X, E) \to (Y, d_Y, E)$ is *soft c-derived preserving* (**SDP**)
if $f(d_X(\Omega_E)) \widetilde{\subseteq} f(\Omega_E) \widetilde{\cup} d_Y(f(\Omega_E))$ for
all $\Omega_E \in \mathcal{S}_E(X)$ (`main.tex`, Definition 4.2, lines 547–552). -/
@[expose] def IsSoftDerivedPreserving {X Y E : Type*} (dX : SoftSet X E → SoftSet X E)
    (dY : SoftSet Y E → SoftSet Y E) (f : X → Y) : Prop :=
  ∀ Ω : SoftSet X E, softImage f (dX Ω) ≤ softImage f Ω ⊔ dY (softImage f Ω)

/-- Proposition 4.3 (`main.tex:556-558`): the composition of two SDP soft functions is SDP. -/
theorem prop_4_3_sdp_comp {X Y Z E : Type*} {dX : SoftSet X E → SoftSet X E}
    {dY : SoftSet Y E → SoftSet Y E} {dZ : SoftSet Z E → SoftSet Z E}
    {f : X → Y} {g : Y → Z}
    (hf : IsSoftDerivedPreserving dX dY f) (hg : IsSoftDerivedPreserving dY dZ g) :
    IsSoftDerivedPreserving dX dZ (g ∘ f) := by
  intro Ω
  rw [softImage_comp, softImage_comp]
  calc softImage g (softImage f (dX Ω))
      ≤ softImage g (softImage f Ω ⊔ dY (softImage f Ω)) := softImage_mono g (hf Ω)
    _ = softImage g (softImage f Ω) ⊔ softImage g (dY (softImage f Ω)) := softImage_sup g _ _
    _ ≤ softImage g (softImage f Ω) ⊔
          (softImage g (softImage f Ω) ⊔ dZ (softImage g (softImage f Ω))) :=
        sup_le_sup_left (hg (softImage f Ω)) _
    _ = softImage g (softImage f Ω) ⊔ dZ (softImage g (softImage f Ω)) :=
        (sup_assoc _ _ _).symm.trans (by rw [sup_idem])

/-- Proposition 4.4 (`\label{prop 4.3.8}`, `main.tex:584-586`): if $f : (X, d_X, E) \to
(Y, d_Y, E)$ is SDP, then $f : (X, \zeta_{d_X}, E) \to (Y, \zeta_{d_Y}, E)$ is SCP. -/
theorem prop_4_4_sdp_imp_scp {X Y E : Type*} {dX : SoftSet X E → SoftSet X E}
    {dY : SoftSet Y E → SoftSet Y E} (hdX : IsSoftDerivedOperator dX)
    (hdY : IsSoftDerivedOperator dY) {f : X → Y} (hsdp : IsSoftDerivedPreserving dX dY f) :
    IsSoftConvexPreserving (derivedSoftConvexStructure dX) (derivedSoftConvexStructure dY) f := by
  have hζX : IsSoftConvexStructure (derivedSoftConvexStructure dX) := (prop_4_1 hdX).1
  have hζY : IsSoftConvexStructure (derivedSoftConvexStructure dY) := (prop_4_1 hdY).1
  refine ((thm_3_2_scp_tfae hζX hζY f).out 3 1).mp fun Ω ↦ ?_
  rw [prop_4_2 hdX Ω, prop_4_2 hdY (softImage f Ω), softImage_sup, sup_comm (dY _)]
  exact sup_le (hsdp Ω) le_sup_left

/-- Equivalence strengthening Proposition 4.4: for soft c-derived operators $d_X, d_Y$, a soft
function $f$ is SDP if and only if $f : (X, \zeta_{d_X}, E) \to (Y, \zeta_{d_Y}, E)$ is SCP. -/
theorem isSoftDerivedPreserving_iff_scp {X Y E : Type*} {dX : SoftSet X E → SoftSet X E}
    {dY : SoftSet Y E → SoftSet Y E} (hdX : IsSoftDerivedOperator dX)
    (hdY : IsSoftDerivedOperator dY) (f : X → Y) :
    IsSoftDerivedPreserving dX dY f ↔
      IsSoftConvexPreserving (derivedSoftConvexStructure dX) (derivedSoftConvexStructure dY) f := by
  refine ⟨prop_4_4_sdp_imp_scp hdX hdY, fun hscp Ω ↦ ?_⟩
  have hζX : IsSoftConvexStructure (derivedSoftConvexStructure dX) := (prop_4_1 hdX).1
  have hζY : IsSoftConvexStructure (derivedSoftConvexStructure dY) := (prop_4_1 hdY).1
  have h3 := ((thm_3_2_scp_tfae hζX hζY f).out 1 3).mp hscp
  specialize h3 Ω
  rw [prop_4_2 hdX Ω, prop_4_2 hdY (softImage f Ω), softImage_sup, sup_comm (dY _)] at h3
  exact le_sup_left.trans h3

/-! ### Section 5: Soft Convex Base Spaces -/

/-- A family $\beta \subseteq \mathcal{S}_E(X)$ is a *soft convex base* (*soft c-base*) on $X$
if it satisfies `(SCB1)`, `(SCB2)`, and `(SCB3)` (`main.tex`, Definition 5.1, lines 597–604). -/
structure IsSoftConvexBase {X E : Type*} (β : Set (SoftSet X E)) : Prop where
  scb1 : ∃ ℱ : Set (SoftSet X E), ℱ ⊆ β ∧ IsSoftUpwardDirectedSet ℱ ∧ sSup ℱ = ⊤
  scb2 : ∀ 𝒢 : Set (SoftSet X E), 𝒢 ⊆ β →
    ∃ ℱ : Set (SoftSet X E), ℱ ⊆ β ∧ IsSoftUpwardDirectedSet ℱ ∧ sInf 𝒢 = sSup ℱ
  scb3 : ∀ 𝒰 : Set (SoftSet X E), IsSoftUpwardDirectedSet 𝒰 →
    (∀ Ω ∈ 𝒰, ∃ ℱ : Set (SoftSet X E), ℱ ⊆ β ∧ IsSoftUpwardDirectedSet ℱ ∧ Ω = sSup ℱ) →
    ∃ ℱ : Set (SoftSet X E), ℱ ⊆ β ∧ IsSoftUpwardDirectedSet ℱ ∧ sSup 𝒰 = sSup ℱ

/-- The family $\zeta_\beta$ of soft sets expressible as unions of soft upward directed
subfamilies of a soft c-base $\beta$ (`main.tex`, Theorem 5.1, line 613). -/
@[expose] def baseGeneratedSoftConvexStructure {X E : Type*} (β : Set (SoftSet X E)) :
    Set (SoftSet X E) :=
  {Ω : SoftSet X E | ∃ ℱ : Set (SoftSet X E),
    ℱ ⊆ β ∧ IsSoftUpwardDirectedSet ℱ ∧ Ω = sSup ℱ}

@[simp]
theorem mem_baseGeneratedSoftConvexStructure_iff {X E : Type*} (β : Set (SoftSet X E))
    (Ω : SoftSet X E) :
    Ω ∈ baseGeneratedSoftConvexStructure β ↔
      ∃ ℱ : Set (SoftSet X E), ℱ ⊆ β ∧ IsSoftUpwardDirectedSet ℱ ∧ Ω = sSup ℱ :=
  Iff.rfl

/-- Theorem 5.1 (`main.tex:610-616`): if $\beta$ is a soft convex base on $X$, then the family
$\zeta_\beta$ generated by $\beta$ is a soft convex structure on $X$. -/
theorem thm_5_1 {X E : Type*} {β : Set (SoftSet X E)} (hβ : IsSoftConvexBase β) :
    IsSoftConvexStructure (baseGeneratedSoftConvexStructure β) where
  bot_mem := ⟨∅, Set.empty_subset β, fun _ h ↦ False.elim h, sSup_empty.symm⟩
  top_mem := by
    obtain ⟨ℱ, hℱβ, hdir, htop⟩ := hβ.scb1
    exact ⟨ℱ, hℱβ, hdir, htop.symm⟩
  sInf_mem 𝒢 h𝒢 := by
    by_cases hemp : 𝒢 = ∅
    · subst hemp
      rw [sInf_empty]
      obtain ⟨ℱ, hℱβ, hdir, htop⟩ := hβ.scb1
      exact ⟨ℱ, hℱβ, hdir, htop.symm⟩
    · choose ℱ hℱβ hℱdir hℱeq using fun O (hO : O ∈ 𝒢) ↦ h𝒢 hO
      by_cases hnonempty : ∀ O : 𝒢, (ℱ O.1 O.2).Nonempty
      · let choiceF : (∀ O : 𝒢, ℱ O.1 O.2) → SoftSet X E := fun f ↦ ⨅ O : 𝒢, (f O).1
        have hsInf_eq : sInf 𝒢 = sSup (Set.range choiceF) := by
          ext e x
          simp only [sInf_apply, sSup_apply, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
            Set.mem_iInter, Set.mem_iUnion]
          refine ⟨fun hx ↦ ?_, ?_⟩
          · have hchoice : ∀ O : 𝒢, ∃ B : ℱ O.1 O.2, x ∈ B.1 e := by
              intro O
              have hxO : x ∈ O.1 e := hx O
              rw [hℱeq O.1 O.2, sSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hxO
              exact hxO
            obtain ⟨f, hf⟩ := Classical.axiomOfChoice hchoice
            refine ⟨⟨_, ⟨f, rfl⟩⟩, ?_⟩
            simp only [choiceF, iInf_apply, Set.iInf_eq_iInter, Set.mem_iInter]
            exact hf
          · rintro ⟨⟨_, ⟨f, rfl⟩⟩, hxf⟩ O
            simp only [choiceF, iInf_apply, Set.iInf_eq_iInter, Set.mem_iInter] at hxf
            rw [hℱeq O.1 O.2, sSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
            exact ⟨f O, hxf O⟩
        have hdir_range : IsSoftUpwardDirectedSet (Set.range choiceF) := by
          rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩
          have hub : ∀ O : 𝒢, ∃ B : ℱ O.1 O.2, (f₁ O).1 ≤ B.1 ∧ (f₂ O).1 ≤ B.1 := by
            intro O
            obtain ⟨B, hBmem, h₁, h₂⟩ := hℱdir O.1 O.2 (f₁ O).1 (f₁ O).2 (f₂ O).1 (f₂ O).2
            exact ⟨⟨B, hBmem⟩, h₁, h₂⟩
          obtain ⟨h, hh⟩ := Classical.axiomOfChoice hub
          refine ⟨choiceF h, ⟨h, rfl⟩, ?_, ?_⟩
          · exact le_iInf fun O ↦ (iInf_le _ O).trans (hh O).1
          · exact le_iInf fun O ↦ (iInf_le _ O).trans (hh O).2
        have hrepr : ∀ U ∈ Set.range choiceF,
            ∃ ℱ' : Set (SoftSet X E), ℱ' ⊆ β ∧ IsSoftUpwardDirectedSet ℱ' ∧ U = sSup ℱ' := by
          rintro _ ⟨f, rfl⟩
          refine hβ.scb2 (Set.range (fun O : 𝒢 ↦ (f O).1)) ?_
          rintro _ ⟨O, rfl⟩
          exact hℱβ O.1 O.2 (f O).2
        obtain ⟨ℱ', hℱ'β, hℱ'dir, hℱ'eq⟩ := hβ.scb3 (Set.range choiceF) hdir_range hrepr
        exact ⟨ℱ', hℱ'β, hℱ'dir, hsInf_eq.trans hℱ'eq⟩
      · push Not at hnonempty
        obtain ⟨O₀, hO₀empty⟩ := hnonempty
        have hO₀bot : O₀.1 = ⊥ := by
          rw [hℱeq O₀.1 O₀.2, hO₀empty, sSup_empty]
        have hsInf_bot : sInf 𝒢 = ⊥ :=
          le_antisymm (hO₀bot ▸ sInf_le O₀.2) bot_le
        exact ⟨∅, Set.empty_subset β, fun _ h ↦ False.elim h, hsInf_bot.trans sSup_empty.symm⟩
  sSup_directed_mem 𝒰 h𝒰 hdir := by
    obtain ⟨ℱ, hℱβ, hℱdir, hℱeq⟩ := hβ.scb3 𝒰 hdir h𝒰
    exact ⟨ℱ, hℱβ, hℱdir, hℱeq⟩

/-- A soft function $f : (X, \beta_X, E) \to (Y, \beta_Y, E)$ is *soft c-base preserving*
(**SBP**) if $\Omega_E \in \beta_Y \implies f^{-1}(\Omega_E) \in \beta_X$ (`main.tex`,
Definition 5.2, lines 640–642). -/
@[expose] def IsSoftBasePreserving {X Y E : Type*} (βX : Set (SoftSet X E))
    (βY : Set (SoftSet Y E)) (f : X → Y) : Prop :=
  ∀ Ω ∈ βY, softPreimage f Ω ∈ βX

/-- Proposition 5.1 (`main.tex:646-648`): the composition of two SBP soft functions is SBP. -/
theorem prop_5_1_sbp_comp {X Y Z E : Type*} {βX : Set (SoftSet X E)}
    {βY : Set (SoftSet Y E)} {βZ : Set (SoftSet Z E)}
    {f : X → Y} {g : Y → Z}
    (hf : IsSoftBasePreserving βX βY f) (hg : IsSoftBasePreserving βY βZ g) :
    IsSoftBasePreserving βX βZ (g ∘ f) := by
  intro Ξ hΞ
  rw [softPreimage_comp]
  exact hf _ (hg Ξ hΞ)

/-- Proposition 5.2 (`\label{prop 4.3.8}`, `main.tex:651-653`): if $f : (X, \beta_X, E) \to
(Y, \beta_Y, E)$ is SBP, then $f : (X, \zeta_{\beta_X}, E) \to (Y, \zeta_{\beta_Y}, E)$ is
SCP. -/
theorem prop_5_2_sbp_imp_scp {X Y E : Type*} {βX : Set (SoftSet X E)}
    {βY : Set (SoftSet Y E)} {f : X → Y} (hsbp : IsSoftBasePreserving βX βY f) :
    IsSoftConvexPreserving (baseGeneratedSoftConvexStructure βX)
      (baseGeneratedSoftConvexStructure βY) f := by
  rintro Ω ⟨ℱ, hℱβ, hℱdir, rfl⟩
  refine ⟨softPreimage f '' ℱ, ?_, ?_, ?_⟩
  · rintro _ ⟨O, hOℱ, rfl⟩
    exact hsbp O (hℱβ hOℱ)
  · rintro _ ⟨O₁, hO₁ℱ, rfl⟩ _ ⟨O₂, hO₂ℱ, rfl⟩
    obtain ⟨O₃, hO₃ℱ, h₁, h₂⟩ := hℱdir O₁ hO₁ℱ O₂ hO₂ℱ
    exact ⟨softPreimage f O₃, ⟨O₃, hO₃ℱ, rfl⟩, softPreimage_mono f h₁, softPreimage_mono f h₂⟩
  · rw [sSup_eq_iSup', softPreimage_iSup, sSup_image']

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Every soft convex structure $\zeta$ is itself a soft convex base generating $\zeta$. -/
theorem IsSoftConvexStructure.isSoftConvexBase {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) :
    IsSoftConvexBase ζ where
  scb1 := ⟨{⊤}, Set.singleton_subset_iff.mpr hζ.top_mem,
    fun _ hx _ hy ↦ ⟨⊤, rfl, hx ▸ le_rfl, hy ▸ le_rfl⟩, sSup_singleton⟩
  scb2 𝒢 h𝒢 := ⟨{sInf 𝒢}, Set.singleton_subset_iff.mpr (hζ.sInf_mem 𝒢 h𝒢),
    fun _ hx _ hy ↦ ⟨sInf 𝒢, rfl, hx ▸ le_rfl, hy ▸ le_rfl⟩, sSup_singleton.symm⟩
  scb3 𝒰 hdir h𝒰 := by
    have h𝒰ζ : 𝒰 ⊆ ζ := by
      intro Ω hΩ𝒰
      obtain ⟨ℱ, hℱζ, hℱdir, rfl⟩ := h𝒰 Ω hΩ𝒰
      exact hζ.sSup_directed_mem ℱ hℱζ hℱdir
    exact ⟨{sSup 𝒰}, Set.singleton_subset_iff.mpr (hζ.sSup_directed_mem 𝒰 h𝒰ζ hdir),
      fun _ hx _ hy ↦ ⟨sSup 𝒰, rfl, hx ▸ le_rfl, hy ▸ le_rfl⟩, sSup_singleton.symm⟩

/-- Non-trivial inhabitation check on `Fin 3` over `Fin 2`: the soft convex structure generated by
`exampleSoftFamily` simultaneously witnesses `IsSoftConvexStructure`, `IsSoftHullOperator`
(`softConvexHull`), `IsSoftDerivedOperator` (`fun _ ↦ ⊥`), and `IsSoftConvexBase`. -/
theorem nonTrivial_softConvex_structures_inhabited :
    let ζ := generatedSoftConvexStructure exampleSoftFamily
    IsSoftConvexStructure ζ ∧
    IsSoftHullOperator (softConvexHull ζ) ∧
    IsSoftDerivedOperator (fun _ : SoftSet (Fin 3) (Fin 2) ↦ (⊥ : SoftSet (Fin 3) (Fin 2))) ∧
    IsSoftConvexBase ζ := by
  intro ζ
  have hζ : IsSoftConvexStructure ζ := isSoftConvexStructure_generatedSoftConvexStructure _
  have hd : IsSoftDerivedOperator
      (fun _ : SoftSet (Fin 3) (Fin 2) ↦ (⊥ : SoftSet (Fin 3) (Fin 2))) :=
    { map_bot := rfl
      mono := fun _ ↦ le_rfl
      idem_sup := fun _ ↦ bot_le
      map_sSup_directed := fun ℱ _ ↦ by
        apply le_antisymm bot_le (sSup_le ?_)
        rintro _ ⟨_, _, rfl⟩
        exact le_rfl }
  exact ⟨hζ, hζ.softConvexHull_isSoftHullOperator, hd, hζ.isSoftConvexBase⟩

end Papers.arxiv_2405_19367
