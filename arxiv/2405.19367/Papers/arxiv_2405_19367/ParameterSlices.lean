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

public import Papers.arxiv_2405_19367.SoftSets

import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases

/-!
# Parameter Slices and Induced Soft Convex Structures

This module formalizes Propositions 2.3–2.5 and Example 2.1 of José Sanabria, Adolfo Pimienta,
and Semiramis Zambrano, *Soft convex structures*
(`main.tex`, `arXiv:2405.19367v1`).

## Main declarations

- `Papers.arxiv_2405_19367.sliceConvexStructure`: the $e$-parameter crisp slice
  $\zeta(e) = \{\Omega(e) : (\Omega, E) \in \zeta\}$.
- `IsSoftConvexStructure.sliceConvexStructure`: Proposition 2.3, proving $\zeta(e)$ is a crisp
  convex structure on $X$.
- `Papers.arxiv_2405_19367.exampleSoftFamily`: Example 2.1 (`\ref{Exa3.4}`), showing slicewise
  crisp convex structures do not imply a soft convex structure.
- `isSoftConvexStructure_iff_slice_of_unique`: Proposition 2.4, equivalence when $E$ is a singleton.
- `Papers.arxiv_2405_19367.inducedSoftConvexStructure`,
  `Papers.arxiv_2405_19367.singleSetSoftConvexStructure`: soft convex structures $\zeta(\Upsilon)$
  and $\widetilde{\zeta}(\Upsilon)$ induced by a crisp convex structure $\Upsilon$ (Proposition 2.5
  `\label{P3.5}`).

## Source correspondence

- `main.tex` (Section 2, lines 229–310): Proposition 2.3, Example 2.1 (`\ref{Exa3.4}`),
  Proposition 2.4, and
  Proposition 2.5.

## Formalization Notes

In `main.tex:239`, the proof of Proposition 2.3 appeals to the invalid converse
of Proposition 2.1 to claim that any family $\{(\Omega_i, E)\}_{i \in I}$ with
upward directed $e$-slices is soft upward directed. The statement of Proposition 2.3 remains true
and is proved here by lifting each $A \in \mathcal{F} \subseteq \zeta(e)$ to the minimal soft
convex superset $\mathrm{sInf}\{\Theta \in \zeta \mid A \subseteq \Theta(e)\} \in \zeta$.
-/

public section

namespace Papers.arxiv_2405_19367

/-- The $e$-parameter slice $\zeta(e) = \{\Omega(e) : (\Omega, E) \in \zeta\}$ (`main.tex`,
Proposition 2.3 `\label{P3.2}`, lines 230–231). -/
@[expose] def sliceConvexStructure {X E : Type*} (ζ : Set (SoftSet X E)) (e : E) : Set (Set X) :=
  {A : Set X | ∃ Ω ∈ ζ, Ω e = A}

@[simp]
theorem mem_sliceConvexStructure_iff {X E : Type*} (ζ : Set (SoftSet X E)) (e : E) (A : Set X) :
    A ∈ sliceConvexStructure ζ e ↔ ∃ Ω ∈ ζ, Ω e = A :=
  Iff.rfl

/-- Proposition 2.3 (`\label{P3.2}`, `main.tex:229-242`): for every $e \in E$, the $e$-parameter
slice $\zeta(e)$ of a soft convex structure $\zeta$ is a crisp convex structure on $X$. -/
theorem IsSoftConvexStructure.sliceConvexStructure {X E : Type*} {ζ : Set (SoftSet X E)}
    (hζ : IsSoftConvexStructure ζ) (e : E) :
    IsCrispConvexStructure (sliceConvexStructure ζ e) where
  empty_mem := ⟨⊥, hζ.bot_mem, rfl⟩
  univ_mem := ⟨⊤, hζ.top_mem, rfl⟩
  sInter_mem ℱ hℱ := by
    choose Ω hΩmem hΩeq using fun A (hA : A ∈ ℱ) ↦ hℱ hA
    refine ⟨⨅ A : ℱ, Ω A.1 A.2, hζ.iInf_mem _ (fun A ↦ hΩmem A.1 A.2), ?_⟩
    ext x
    rw [iInf_apply, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_sInter]
    refine ⟨fun hx A hA ↦ ?_, fun hx ⟨A, hA⟩ ↦ ?_⟩
    · rw [← hΩeq A hA]; exact hx ⟨A, hA⟩
    · rw [hΩeq A hA]; exact hx A hA
  sUnion_directed_mem ℱ hℱ hdir := by
    let lift : ℱ → SoftSet X E := fun A ↦ sInf {Θ ∈ ζ | A.1 ⊆ Θ e}
    have hlift_mem : ∀ A : ℱ, lift A ∈ ζ := fun A ↦ hζ.sInf_mem _ (fun Θ hΘ ↦ hΘ.1)
    have hlift_eval : ∀ A : ℱ, lift A e = A.1 := by
      intro A
      apply Set.Subset.antisymm
      · obtain ⟨Ω₀, hΩ₀ζ, hΩ₀eq⟩ := hℱ A.2
        have hle : lift A ≤ Ω₀ := sInf_le ⟨hΩ₀ζ, hΩ₀eq.symm.subset⟩
        exact (hle e).trans hΩ₀eq.subset
      · intro x hx
        simp only [lift, sInf_apply, Set.iInf_eq_iInter, Set.mem_iInter]
        rintro ⟨Θ, hΘζ, hAΘ⟩
        exact hAΘ hx
    have hlift_dir : IsSoftUpwardDirected lift := by
      intro A₁ A₂
      obtain ⟨A₃, hA₃ℱ, h₁, h₂⟩ := hdir A₁.1 A₁.2 A₂.1 A₂.2
      refine ⟨⟨A₃, hA₃ℱ⟩, ?_, ?_⟩
      · exact sInf_le_sInf fun Θ hΘ ↦ ⟨hΘ.1, h₁.trans hΘ.2⟩
      · exact sInf_le_sInf fun Θ hΘ ↦ ⟨hΘ.1, h₂.trans hΘ.2⟩
    refine ⟨⨆ A : ℱ, lift A, hζ.iSup_directed_mem lift hlift_mem hlift_dir, ?_⟩
    ext x
    simp [hlift_eval]

/-! ### Example 2.1 (`\ref{Exa3.4}`, `main.tex:251-285`) -/

/-- First soft set $(\Omega_1, E)$ in Example 2.1 (`\ref{Exa3.4}`, `main.tex:254`). -/
@[expose] def exampleSoftSet₁ : SoftSet (Fin 3) (Fin 2)
  | 0 => {0}
  | 1 => {0}

/-- Second soft set $(\Omega_2, E)$ in Example 2.1 (`\ref{Exa3.4}`, `main.tex:255`). -/
@[expose] def exampleSoftSet₂ : SoftSet (Fin 3) (Fin 2)
  | 0 => {0}
  | 1 => {0, 1}

/-- Third soft set $(\Omega_3, E)$ in Example 2.1 (`\ref{Exa3.4}`, `main.tex:256`). -/
@[expose] def exampleSoftSet₃ : SoftSet (Fin 3) (Fin 2)
  | 0 => Set.univ
  | 1 => {0, 2}

/-- Fourth soft set $(\Omega_4, E)$ in Example 2.1 (`\ref{Exa3.4}`, `main.tex:257`). -/
@[expose] def exampleSoftSet₄ : SoftSet (Fin 3) (Fin 2)
  | 0 => {1}
  | 1 => {1}

/-- Fifth soft set $(\Omega_5, E)$ in Example 2.1 (`\ref{Exa3.4}`, `main.tex:258`). -/
@[expose] def exampleSoftSet₅ : SoftSet (Fin 3) (Fin 2)
  | 0 => {0, 1}
  | 1 => {0, 1}

/-- The family $\zeta$ in Example 2.1 (`\ref{Exa3.4}`, `main.tex:264`). -/
@[expose] def exampleSoftFamily : Set (SoftSet (Fin 3) (Fin 2)) :=
  {⊥, exampleSoftSet₁, exampleSoftSet₂, exampleSoftSet₃, exampleSoftSet₄, exampleSoftSet₅, ⊤}

theorem exampleSoftSet₁_apply (e : Fin 2) :
    exampleSoftSet₁ e = match e with | 0 => {0} | 1 => {0} := by
  fin_cases e <;> rfl

theorem exampleSoftSet₂_apply (e : Fin 2) :
    exampleSoftSet₂ e = match e with | 0 => {0} | 1 => {0, 1} := by
  fin_cases e <;> rfl

theorem exampleSoftSet₃_apply (e : Fin 2) :
    exampleSoftSet₃ e = match e with | 0 => Set.univ | 1 => {0, 2} := by
  fin_cases e <;> rfl

theorem exampleSoftSet₄_apply (e : Fin 2) :
    exampleSoftSet₄ e = match e with | 0 => {1} | 1 => {1} := by
  fin_cases e <;> rfl

theorem exampleSoftSet₅_apply (e : Fin 2) :
    exampleSoftSet₅ e = match e with | 0 => {0, 1} | 1 => {0, 1} := by
  fin_cases e <;> rfl

theorem exampleSoftFamily_def :
    exampleSoftFamily =
      {⊥, exampleSoftSet₁, exampleSoftSet₂, exampleSoftSet₃, exampleSoftSet₄, exampleSoftSet₅, ⊤} :=
  rfl

theorem exampleSoftSet₄_mem_exampleSoftFamily : exampleSoftSet₄ ∈ exampleSoftFamily := by
  simp [exampleSoftFamily]

theorem example_2_1_slice_zero_eq :
    sliceConvexStructure exampleSoftFamily 0 =
      {∅, ({0} : Set (Fin 3)), {1}, {0, 1}, Set.univ} := by
  ext A
  simp only [mem_sliceConvexStructure_iff, exampleSoftFamily, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨Ω, rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⊥, Or.inl rfl, rfl⟩
    · exact ⟨exampleSoftSet₁, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨exampleSoftSet₄, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    · exact ⟨exampleSoftSet₅, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩
    · exact ⟨⊤, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), rfl⟩

theorem example_2_1_slice_one_eq :
    sliceConvexStructure exampleSoftFamily 1 =
      {∅, ({0} : Set (Fin 3)), {1}, {0, 1}, {0, 2}, Set.univ} := by
  ext A
  simp only [mem_sliceConvexStructure_iff, exampleSoftFamily, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨Ω, rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⊥, Or.inl rfl, rfl⟩
    · exact ⟨exampleSoftSet₁, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨exampleSoftSet₄, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    · exact ⟨exampleSoftSet₂, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨exampleSoftSet₃, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨⊤, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), rfl⟩

private lemma fin3_set_cases_zero {S : Set (Fin 3)} (h2 : (2 : Fin 3) ∉ S) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S
  · right; right; right; ext x; fin_cases x <;> simp_all
  · right; left; ext x; fin_cases x <;> simp_all
  · right; right; left; ext x; fin_cases x <;> simp_all
  · left; ext x; fin_cases x <;> simp_all

theorem example_2_1_slice_zero_isCrispConvexStructure :
    IsCrispConvexStructure (sliceConvexStructure exampleSoftFamily 0) := by
  rw [example_2_1_slice_zero_eq]
  refine
    { empty_mem := by simp
      univ_mem := by simp
      sInter_mem := fun ℱ hℱ ↦ ?_
      sUnion_directed_mem := fun ℱ hℱ _hdir ↦ ?_ }
  · by_cases huniv : ∀ A ∈ ℱ, A = Set.univ
    · simp [Set.sInter_eq_univ.mpr huniv]
    · push Not at huniv
      obtain ⟨B, hB, hBne⟩ := huniv
      have hsubB : ⋂₀ ℱ ⊆ B := Set.sInter_subset_of_mem hB
      rcases hℱ hB with rfl | rfl | rfl | rfl | rfl
      · have heq : ⋂₀ ℱ = ∅ := Set.subset_empty_iff.mp hsubB
        simp [heq]
      · have hnot2 : (2 : Fin 3) ∉ ⋂₀ ℱ := fun h ↦ by simpa using hsubB h
        rcases fin3_set_cases_zero hnot2 with h | h | h | h <;> simp [h]
      · have hnot2 : (2 : Fin 3) ∉ ⋂₀ ℱ := fun h ↦ by simpa using hsubB h
        rcases fin3_set_cases_zero hnot2 with h | h | h | h <;> simp [h]
      · have hnot2 : (2 : Fin 3) ∉ ⋂₀ ℱ := fun h ↦ by simpa using hsubB h
        rcases fin3_set_cases_zero hnot2 with h | h | h | h <;> simp [h]
      · exact False.elim (hBne rfl)
  · by_cases h2 : (2 : Fin 3) ∈ ⋃₀ ℱ
    · obtain ⟨A₀, hA₀ℱ, h2A₀⟩ := h2
      have hA₀ : A₀ = Set.univ := by
        rcases hℱ hA₀ℱ with rfl | rfl | rfl | rfl | rfl <;> simp at h2A₀ ⊢
      have huniv : ⋃₀ ℱ = Set.univ :=
        Set.eq_univ_of_univ_subset (hA₀ ▸ Set.subset_sUnion_of_mem hA₀ℱ)
      simp [huniv]
    · have hnot2 : (2 : Fin 3) ∉ ⋃₀ ℱ := h2
      rcases fin3_set_cases_zero hnot2 with h | h | h | h <;> simp [h]

theorem example_2_1_slice_one_isCrispConvexStructure :
    IsCrispConvexStructure (sliceConvexStructure exampleSoftFamily 1) := by
  rw [example_2_1_slice_one_eq]
  refine
    { empty_mem := by simp
      univ_mem := by simp
      sInter_mem := fun ℱ hℱ ↦ ?_
      sUnion_directed_mem := fun ℱ hℱ hdir ↦ ?_ }
  · by_cases huniv : ∀ A ∈ ℱ, A = Set.univ
    · simp [Set.sInter_eq_univ.mpr huniv]
    · push Not at huniv
      obtain ⟨B, hB, hBne⟩ := huniv
      have hsubB : ⋂₀ ℱ ⊆ B := Set.sInter_subset_of_mem hB
      rcases hℱ hB with rfl | rfl | rfl | rfl | rfl | rfl
      · have heq : ⋂₀ ℱ = ∅ := Set.subset_empty_iff.mp hsubB
        simp [heq]
      · have hnot2 : (2 : Fin 3) ∉ ⋂₀ ℱ := fun h ↦ by simpa using hsubB h
        rcases fin3_set_cases_zero hnot2 with h | h | h | h <;> simp [h]
      · have hnot2 : (2 : Fin 3) ∉ ⋂₀ ℱ := fun h ↦ by simpa using hsubB h
        rcases fin3_set_cases_zero hnot2 with h | h | h | h <;> simp [h]
      · have hnot2 : (2 : Fin 3) ∉ ⋂₀ ℱ := fun h ↦ by simpa using hsubB h
        rcases fin3_set_cases_zero hnot2 with h | h | h | h <;> simp [h]
      · have hnot1 : (1 : Fin 3) ∉ ⋂₀ ℱ := fun h ↦ by simpa using hsubB h
        by_cases h0 : (0 : Fin 3) ∈ ⋂₀ ℱ <;> by_cases h2 : (2 : Fin 3) ∈ ⋂₀ ℱ
        · have heq : ⋂₀ ℱ = ({0, 2} : Set (Fin 3)) := by ext x; fin_cases x <;> simp_all
          simp [heq]
        · have heq : ⋂₀ ℱ = ({0} : Set (Fin 3)) := by ext x; fin_cases x <;> simp_all
          simp [heq]
        · exfalso
          have h0B : (0 : Fin 3) ∈ ⋂₀ ℱ := by
            refine Set.mem_sInter.mpr fun C hC ↦ ?_
            have h2C : (2 : Fin 3) ∈ C := h2 C hC
            rcases hℱ hC with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2C ⊢
          exact h0 h0B
        · have heq : ⋂₀ ℱ = ∅ := by ext x; fin_cases x <;> simp_all
          simp [heq]
      · exact False.elim (hBne rfl)
  · by_cases h12 : (1 : Fin 3) ∈ ⋃₀ ℱ ∧ (2 : Fin 3) ∈ ⋃₀ ℱ
    · obtain ⟨⟨A₁, hA₁ℱ, h1A₁⟩, ⟨A₂, hA₂ℱ, h2A₂⟩⟩ := h12
      obtain ⟨A₃, hA₃ℱ, hsub₁, hsub₂⟩ := hdir A₁ hA₁ℱ A₂ hA₂ℱ
      have h1A₃ : (1 : Fin 3) ∈ A₃ := hsub₁ h1A₁
      have h2A₃ : (2 : Fin 3) ∈ A₃ := hsub₂ h2A₂
      have hA₃ : A₃ = Set.univ := by
        rcases hℱ hA₃ℱ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h1A₃ h2A₃ ⊢
      have huniv : ⋃₀ ℱ = Set.univ :=
        Set.eq_univ_of_univ_subset (hA₃ ▸ Set.subset_sUnion_of_mem hA₃ℱ)
      simp [huniv]
    · by_cases h2 : (2 : Fin 3) ∈ ⋃₀ ℱ
      · have hnot1 : (1 : Fin 3) ∉ ⋃₀ ℱ := fun h1 ↦ h12 ⟨h1, h2⟩
        obtain ⟨A₀, hA₀ℱ, h2A₀⟩ := h2
        have h0A₀ : (0 : Fin 3) ∈ A₀ := by
          rcases hℱ hA₀ℱ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2A₀ ⊢
        have h0 : (0 : Fin 3) ∈ ⋃₀ ℱ := ⟨A₀, hA₀ℱ, h0A₀⟩
        have h2' : (2 : Fin 3) ∈ ⋃₀ ℱ := ⟨A₀, hA₀ℱ, h2A₀⟩
        have heq : ⋃₀ ℱ = ({0, 2} : Set (Fin 3)) := by ext x; fin_cases x <;> simp_all
        simp [heq]
      · rcases fin3_set_cases_zero h2 with h | h | h | h <;> simp [h]

theorem example_2_1_not_isSoftConvexStructure :
    ¬ IsSoftConvexStructure exampleSoftFamily := by
  intro hζ
  have hmem : exampleSoftSet₂ ⊓ exampleSoftSet₄ ∈ exampleSoftFamily := by
    have := hζ.sInf_mem {exampleSoftSet₂, exampleSoftSet₄} (by
      intro Ω hΩ
      rcases hΩ with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    simpa [sInf_pair] using this
  simp only [exampleSoftFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · have h1 := congrFun h 1
    have hmem1 : (1 : Fin 3) ∈ (exampleSoftSet₂ ⊓ exampleSoftSet₄) 1 := by
      simp [exampleSoftSet₂, exampleSoftSet₄]
    rw [h1] at hmem1
    simp at hmem1
  · have h0 := congrFun h 0
    have hmem0 : (0 : Fin 3) ∈ exampleSoftSet₁ 0 := by simp [exampleSoftSet₁]
    rw [← h0] at hmem0
    simp [exampleSoftSet₂, exampleSoftSet₄] at hmem0
  · have h0 := congrFun h 0
    have hmem0 : (0 : Fin 3) ∈ exampleSoftSet₂ 0 := by simp [exampleSoftSet₂]
    rw [← h0] at hmem0
    simp [exampleSoftSet₂, exampleSoftSet₄] at hmem0
  · have h0 := congrFun h 0
    have hmem0 : (0 : Fin 3) ∈ exampleSoftSet₃ 0 := by simp [exampleSoftSet₃]
    rw [← h0] at hmem0
    simp [exampleSoftSet₂, exampleSoftSet₄] at hmem0
  · have h0 := congrFun h 0
    have hmem1 : (1 : Fin 3) ∈ exampleSoftSet₄ 0 := by simp [exampleSoftSet₄]
    rw [← h0] at hmem1
    simp [exampleSoftSet₂, exampleSoftSet₄] at hmem1
  · have h0 := congrFun h 0
    have hmem0 : (0 : Fin 3) ∈ exampleSoftSet₅ 0 := by simp [exampleSoftSet₅]
    rw [← h0] at hmem0
    simp [exampleSoftSet₂, exampleSoftSet₄] at hmem0
  · have h0 := congrFun h 0
    have hmem0 : (0 : Fin 3) ∈ (⊤ : SoftSet (Fin 3) (Fin 2)) 0 := by simp
    rw [← h0] at hmem0
    simp [exampleSoftSet₂, exampleSoftSet₄] at hmem0

/-! ### Proposition 2.4 and Proposition 2.5 -/

/-- Proposition 2.4 (`\label{P3.3}`, `main.tex:288-295`): when the parameter type $E$ is a
singleton (`[Unique E]`), a family $\zeta \subseteq \mathcal{S}_E(X)$ is a soft convex structure
if and only if its slice $\zeta(\mathrm{default})$ is a crisp convex structure on $X$. -/
theorem isSoftConvexStructure_iff_slice_of_unique {X E : Type*} [Unique E]
    (ζ : Set (SoftSet X E)) :
    IsSoftConvexStructure ζ ↔ IsCrispConvexStructure (sliceConvexStructure ζ default) := by
  refine ⟨fun hζ ↦ hζ.sliceConvexStructure default, fun hslice ↦ ?_⟩
  have heq_of_eval : ∀ {Ω₁ Ω₂ : SoftSet X E}, Ω₁ default = Ω₂ default → Ω₁ = Ω₂ := by
    intro Ω₁ Ω₂ h
    ext e x
    rw [Unique.eq_default e]
    exact Set.ext_iff.mp h x
  refine
    { bot_mem := ?_
      top_mem := ?_
      sInf_mem := fun ℱ hℱ ↦ ?_
      sSup_directed_mem := fun ℱ hℱ hdir ↦ ?_ }
  · obtain ⟨Ω₀, hΩ₀ζ, hΩ₀eq⟩ := hslice.empty_mem
    have hbot : (⊥ : SoftSet X E) = Ω₀ := heq_of_eval hΩ₀eq.symm
    rwa [hbot]
  · obtain ⟨Ω₀, hΩ₀ζ, hΩ₀eq⟩ := hslice.univ_mem
    have htop : (⊤ : SoftSet X E) = Ω₀ := heq_of_eval hΩ₀eq.symm
    rwa [htop]
  · obtain ⟨Ω₀, hΩ₀ζ, hΩ₀eq⟩ := hslice.sInter_mem {A : Set X | ∃ Ω ∈ ℱ, Ω default = A} (by
      rintro _ ⟨Ω, hΩℱ, rfl⟩
      exact ⟨Ω, hℱ hΩℱ, rfl⟩)
    have heval : (sInf ℱ) default = Ω₀ default := by
      rw [hΩ₀eq]
      ext x
      simp only [sInf_apply, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_sInter, Set.mem_ofPred_eq]
      exact ⟨fun hx A ⟨Ω, hΩℱ, hΩeq⟩ ↦ hΩeq ▸ hx ⟨Ω, hΩℱ⟩,
        fun hx ⟨Ω, hΩℱ⟩ ↦ hx (Ω default) ⟨Ω, hΩℱ, rfl⟩⟩
    rwa [heq_of_eval heval]
  · obtain ⟨Ω₀, hΩ₀ζ, hΩ₀eq⟩ := hslice.sUnion_directed_mem {A : Set X | ∃ Ω ∈ ℱ, Ω default = A}
      (by
        rintro _ ⟨Ω, hΩℱ, rfl⟩
        exact ⟨Ω, hℱ hΩℱ, rfl⟩)
      (by
        rintro _ ⟨Ω₁, hΩ₁ℱ, rfl⟩ _ ⟨Ω₂, hΩ₂ℱ, rfl⟩
        obtain ⟨Ω₃, hΩ₃ℱ, h₁, h₂⟩ := hdir Ω₁ hΩ₁ℱ Ω₂ hΩ₂ℱ
        exact ⟨Ω₃ default, ⟨Ω₃, hΩ₃ℱ, rfl⟩, h₁ default, h₂ default⟩)
    have heval : (sSup ℱ) default = Ω₀ default := by
      rw [hΩ₀eq]
      ext x
      simp only [sSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion, Set.mem_sUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨Ω, hΩℱ⟩, hx⟩ ↦ ⟨Ω default, ⟨Ω, hΩℱ, rfl⟩, hx⟩,
        fun ⟨A, ⟨Ω, hΩℱ, hΩeq⟩, hx⟩ ↦ ⟨⟨Ω, hΩℱ⟩, by change x ∈ Ω default; rwa [hΩeq]⟩⟩
    rwa [heq_of_eval heval]

/-- The soft convex structure $\zeta(\Upsilon)$ on $X$ induced by a crisp convex structure
$\Upsilon$ (`main.tex`, Proposition 2.5 `\label{P3.5}`, lines 298–304). -/
@[expose] def inducedSoftConvexStructure {X E : Type*} (ϒ : Set (Set X)) : Set (SoftSet X E) :=
  {Ω : SoftSet X E | ∀ e : E, Ω e ∈ ϒ}

@[simp]
theorem mem_inducedSoftConvexStructure_iff {X E : Type*} (ϒ : Set (Set X)) (Ω : SoftSet X E) :
    Ω ∈ inducedSoftConvexStructure ϒ ↔ ∀ e : E, Ω e ∈ ϒ :=
  Iff.rfl

/-- Proposition 2.5 (`\label{P3.5}`, `main.tex:298-304`): if $\Upsilon$ is a crisp convex structure
on $X$, then $\zeta(\Upsilon)$ is a soft convex structure on $X$. -/
theorem IsCrispConvexStructure.inducedSoftConvexStructure {X E : Type*} {ϒ : Set (Set X)}
    (hϒ : IsCrispConvexStructure ϒ) :
    IsSoftConvexStructure (inducedSoftConvexStructure (E := E) ϒ) where
  bot_mem _ := hϒ.empty_mem
  top_mem _ := hϒ.univ_mem
  sInf_mem ℱ hℱ e := by
    rw [sInf_apply, Set.iInf_eq_iInter]
    exact hϒ.iInter_mem (fun Ω : ℱ ↦ Ω.1 e) (fun Ω ↦ hℱ Ω.2 e)
  sSup_directed_mem ℱ hℱ hdir e := by
    rw [sSup_apply, Set.iSup_eq_iUnion]
    exact hϒ.iUnion_directed_mem (fun Ω : ℱ ↦ Ω.1 e) (fun Ω ↦ hℱ Ω.2 e)
      (fun Ω₁ Ω₂ ↦ by
        obtain ⟨Ω₃, hΩ₃ℱ, h₁, h₂⟩ := hdir Ω₁.1 Ω₁.2 Ω₂.1 Ω₂.2
        exact ⟨⟨Ω₃, hΩ₃ℱ⟩, h₁ e, h₂ e⟩)

/-- The single-set soft convex structure $\widetilde{\zeta}(\Upsilon)$ on $X$ induced by a crisp
convex structure $\Upsilon$ (`main.tex`, Section 2, line 309). -/
@[expose] def singleSetSoftConvexStructure {X E : Type*} (ϒ : Set (Set X)) : Set (SoftSet X E) :=
  {Ω : SoftSet X E | ∃ A ∈ ϒ, ∀ e : E, Ω e = A}

@[simp]
theorem mem_singleSetSoftConvexStructure_iff {X E : Type*} (ϒ : Set (Set X)) (Ω : SoftSet X E) :
    Ω ∈ singleSetSoftConvexStructure ϒ ↔ ∃ A ∈ ϒ, ∀ e : E, Ω e = A :=
  Iff.rfl

/-- If $\Upsilon$ is a crisp convex structure on $X$, then the single-set family
$\widetilde{\zeta}(\Upsilon)$ is a soft convex structure on $X$ (`main.tex`, line 309). -/
theorem IsCrispConvexStructure.singleSetSoftConvexStructure {X E : Type*} {ϒ : Set (Set X)}
    (hϒ : IsCrispConvexStructure ϒ) :
    IsSoftConvexStructure (singleSetSoftConvexStructure (E := E) ϒ) where
  bot_mem := ⟨∅, hϒ.empty_mem, fun _ ↦ rfl⟩
  top_mem := ⟨Set.univ, hϒ.univ_mem, fun _ ↦ rfl⟩
  sInf_mem ℱ hℱ := by
    choose A hAϒ hAeq using fun Ω (hΩ : Ω ∈ ℱ) ↦ hℱ hΩ
    refine ⟨⋂ Ω : ℱ, A Ω.1 Ω.2, hϒ.iInter_mem _ (fun Ω ↦ hAϒ Ω.1 Ω.2), fun e ↦ ?_⟩
    rw [sInf_apply, Set.iInf_eq_iInter]
    ext x
    simp only [Set.mem_iInter]
    refine ⟨fun hx Ω ↦ ?_, fun hx Ω ↦ ?_⟩
    · rw [← hAeq Ω.1 Ω.2 e]; exact hx Ω
    · rw [hAeq Ω.1 Ω.2 e]; exact hx Ω
  sSup_directed_mem ℱ hℱ hdir := by
    by_cases hE : Nonempty E
    · obtain ⟨e₀⟩ := hE
      refine ⟨⋃ Ω : ℱ, Ω.1 e₀, hϒ.iUnion_directed_mem (fun Ω : ℱ ↦ Ω.1 e₀)
        (fun Ω ↦ ?_) ?_, fun e ↦ ?_⟩
      · obtain ⟨A, hAϒ, hAeq⟩ := hℱ Ω.2
        rwa [hAeq e₀]
      · intro Ω₁ Ω₂
        obtain ⟨Ω₃, hΩ₃ℱ, h₁, h₂⟩ := hdir Ω₁.1 Ω₁.2 Ω₂.1 Ω₂.2
        exact ⟨⟨Ω₃, hΩ₃ℱ⟩, h₁ e₀, h₂ e₀⟩
      · ext x
        simp only [sSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
        refine ⟨fun ⟨Ω, hx⟩ ↦ ⟨Ω, ?_⟩, fun ⟨Ω, hx⟩ ↦ ⟨Ω, ?_⟩⟩
        · obtain ⟨A, _, hAeq⟩ := hℱ Ω.2
          rwa [hAeq e₀, ← hAeq e]
        · obtain ⟨A, _, hAeq⟩ := hℱ Ω.2
          rwa [hAeq e, ← hAeq e₀]
    · exact ⟨∅, hϒ.empty_mem, fun e ↦ False.elim (hE ⟨e⟩)⟩

/-- For every parameter $e \in E$, the $e$-slice of $\zeta(\Upsilon)$ recovers $\Upsilon$
(`main.tex`, Section 2, line 309). -/
theorem sliceConvexStructure_inducedSoftConvexStructure {X E : Type*}
    (ϒ : Set (Set X)) (e : E) :
    sliceConvexStructure (inducedSoftConvexStructure (E := E) ϒ) e = ϒ := by
  ext A
  simp only [mem_sliceConvexStructure_iff, mem_inducedSoftConvexStructure_iff]
  exact ⟨fun ⟨Ω, hΩ, heq⟩ ↦ heq ▸ hΩ e, fun hA ↦ ⟨fun _ ↦ A, fun _ ↦ hA, rfl⟩⟩

/-- For every parameter $e \in E$, the $e$-slice of $\widetilde{\zeta}(\Upsilon)$ recovers
$\Upsilon$ (`main.tex`, Section 2, line 309). -/
theorem sliceConvexStructure_singleSetSoftConvexStructure {X E : Type*}
    (ϒ : Set (Set X)) (e : E) :
    sliceConvexStructure (singleSetSoftConvexStructure (E := E) ϒ) e = ϒ := by
  ext A
  simp only [mem_sliceConvexStructure_iff, mem_singleSetSoftConvexStructure_iff]
  exact ⟨fun ⟨Ω, ⟨B, hB, heqB⟩, heq⟩ ↦ (heq ▸ heqB e) ▸ hB,
    fun hA ↦ ⟨fun _ ↦ A, ⟨A, hA, fun _ ↦ rfl⟩, rfl⟩⟩

end Papers.arxiv_2405_19367
