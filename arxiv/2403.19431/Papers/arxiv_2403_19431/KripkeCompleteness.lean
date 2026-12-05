module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt and David Pym,
   "Base-extension Semantics for S5 Modal Logic", arXiv:2403.19431 (v1),
   https://arxiv.org/abs/2403.19431v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19431.Kripke

/-!
# Hilbert Proof Systems, Canonical-Model Completeness, and Filtration Finite Model Property

This module formalizes Definition 2.5 and Theorem 2.6 of Timo Eckhardt and David Pym,
*Base-extension Semantics for S5 Modal
Logic* (`arXiv:2403.19431v1`), proving the Deduction Theorem, Lindenbaum extension, soundness,
canonical-model completeness, and the filtration-based finite model property for multi-agent $S5$
over arbitrary agent types `A` and atomic proposition types `P`, together with a concrete $2$-world,
$2$-agent witness.

## Main declarations

- `Papers.arxiv_2403_19431.EpistemicModal.ModalSystemProof`,
  `Papers.arxiv_2403_19431.EpistemicModal.ModalSystemProof.sound`,
  `Papers.arxiv_2403_19431.EpistemicModal.S5Proof`,
  `Papers.arxiv_2403_19431.EpistemicModal.s5Proof_iff_modalSystemProof_s5`,
  `Papers.arxiv_2403_19431.EpistemicModal.S5Derives`,
  `Papers.arxiv_2403_19431.EpistemicModal.s5Derives_insert_iff`,
  `Papers.arxiv_2403_19431.EpistemicModal.IsConsistent`,
  `Papers.arxiv_2403_19431.EpistemicModal.IsMCS`,
  `Papers.arxiv_2403_19431.EpistemicModal.exists_mcs_superset`: axiomatic Hilbert proof systems
  for `K`/`KT`/`K4`/`S4`/`S5`, finitary consequence, the Deduction Theorem, compactness, and
  Lindenbaum extension via Zorn's Lemma.
- `Papers.arxiv_2403_19431.EpistemicModal.S5Proof.sound`,
  `Papers.arxiv_2403_19431.EpistemicModal.canonicalModel`,
  `Papers.arxiv_2403_19431.EpistemicModal.isS5Frame_canonicalModel`,
  `Papers.arxiv_2403_19431.EpistemicModal.satisfies_canonicalModel_iff`,
  `Papers.arxiv_2403_19431.EpistemicModal.S5Proof.complete`,
  `Papers.arxiv_2403_19431.EpistemicModal.s5Proof_iff_validS5`: soundness, canonical $S5$ model,
  Truth Lemma, and completeness of multi-agent $S5$.
- `Papers.arxiv_2403_19431.EpistemicModal.exists_finite_s5_countermodel`,
  `Papers.arxiv_2403_19431.EpistemicModal.s5Proof_iff_validS5_fin`,
  `Papers.arxiv_2403_19431.EpistemicModal.s5Proof_iff_validS5_univ`: $S5$ filtration on
  `subformulas`, finite countermodels on `Fin n`, finite-frame completeness, and
  universe-independent Kripke soundness–completeness.
- `Papers.arxiv_2403_19431.EpistemicModal.twoAgentFrame`,
  `Papers.arxiv_2403_19431.EpistemicModal.twoAgentModel`,
  `Papers.arxiv_2403_19431.EpistemicModal.twoAgentModel_know_asymmetry`: concrete $2$-world,
  $2$-agent $S5$ non-vacuity witness.

## Source correspondence

- Section 2 (`\label{sec:kripke}`, `lines 185–207`) of
  `S5-igpl_1_.tex`:
  - Definition 2.5 (`\label{HilbertSystem}`, `lines 185–199`): `ModalSystemProof`,
    `ModalSystemProof.sound`, `S5Proof`, `s5Proof_iff_modalSystemProof_s5`, `S5Derives`,
    `s5Derives_insert_iff`, `IsConsistent`, `IsMCS`, `exists_mcs_superset`.
  - Theorem 2.6 (`\label{KripkeComp}`, `lines 204–207`): `S5Proof.sound`, `canonicalModel`,
    `isS5Frame_canonicalModel`, `satisfies_canonicalModel_iff`, `S5Proof.complete`,
    `s5Proof_iff_validS5`, `exists_finite_s5_countermodel`, `s5Proof_iff_validS5_fin`,
    `s5Proof_iff_validS5_univ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_19431

namespace EpistemicModal

section HilbertSystem

universe u v w

/-- Parameterized Hilbert proof system for multi-agent modal logic `γ : ModalSystem` (`K`, `KT`,
`K4`, `S4`, or `S5`). -/
inductive ModalSystemProof {A : Type v} {P : Type u} (γ : ModalSystem) :
    EpistemicFormula A P → Prop
  /-- Classical axiom `(1)`: `φ → (ψ → φ)`. -/
  | ax1 (φ ψ : EpistemicFormula A P) : ModalSystemProof γ (φ.imp (ψ.imp φ))
  /-- Classical distribution axiom `(2)`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | ax2 (φ ψ χ : EpistemicFormula A P) :
      ModalSystemProof γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Classical contraposition axiom `(3)`: `(¬φ → ¬ψ) → (ψ → φ)`. -/
  | ax3 (φ ψ : EpistemicFormula A P) : ModalSystemProof γ ((φ.neg.imp ψ.neg).imp (ψ.imp φ))
  /-- Modal distribution axiom `(K)`: `K_a (φ → ψ) → (K_a φ → K_a ψ)`. -/
  | axK (a : A) (φ ψ : EpistemicFormula A P) :
      ModalSystemProof γ ((EpistemicFormula.know a (φ.imp ψ)).imp
        ((EpistemicFormula.know a φ).imp (.know a ψ)))
  /-- Reflexivity axiom `(T)` when `γ.HasT`: `K_a φ → φ`. -/
  | axT (hT : γ.HasT) (a : A) (φ : EpistemicFormula A P) :
      ModalSystemProof γ ((EpistemicFormula.know a φ).imp φ)
  /-- Positive introspection axiom `(4)` when `γ.HasFour`: `K_a φ → K_a K_a φ`. -/
  | ax4 (h4 : γ.HasFour) (a : A) (φ : EpistemicFormula A P) :
      ModalSystemProof γ ((EpistemicFormula.know a φ).imp (.know a (.know a φ)))
  /-- Negative introspection axiom `(5)` when `γ.HasFive`: `¬K_a φ → K_a ¬K_a φ`. -/
  | ax5 (h5 : γ.HasFive) (a : A) (φ : EpistemicFormula A P) :
      ModalSystemProof γ
        ((EpistemicFormula.know a φ).neg.imp (.know a (EpistemicFormula.know a φ).neg))
  /-- Modus ponens `(MP)`: from `φ → ψ` and `φ`, infer `ψ`. -/
  | mp {φ ψ : EpistemicFormula A P} :
      ModalSystemProof γ (φ.imp ψ) → ModalSystemProof γ φ → ModalSystemProof γ ψ
  /-- Necessitation `(NEC)`: from `φ`, infer `K_a φ`. -/
  | nec (a : A) {φ : EpistemicFormula A P} :
      ModalSystemProof γ φ → ModalSystemProof γ (.know a φ)

/-- Soundness of `ModalSystemProof γ` with respect to `γ`-models in any world universe `Type w`. -/
theorem ModalSystemProof.sound {A : Type v} {P : Type u} {γ : ModalSystem}
    {φ : EpistemicFormula A P} (h : ModalSystemProof γ φ) :
    EpistemicFormula.ValidInSystem.{w, u, v} γ φ := by
  intro W M hM
  induction h with
  | ax1 _ _ => intro _ h₁ _; exact h₁
  | ax2 _ _ _ => intro _ h₁ h₂ h₃; exact h₁ h₃ (h₂ h₃)
  | ax3 _ _ => intro _ hcontra hχ; by_contra hψ; exact hcontra hψ hχ
  | axK a _ _ => intro _ h₁ h₂ v hwv; exact h₁ v hwv (h₂ v hwv)
  | axT hT a _ => intro u hk; exact hk u ((hM a).isRefl hT |>.refl u)
  | ax4 h4 a _ => intro _ hk v hwv z hvz; exact hk z ((hM a).isTrans h4 |>.trans _ _ _ hwv hvz)
  | ax5 h5 a _ =>
    intro _ hnk v hwv hkv
    exact hnk fun z hwz ↦ hkv z (SetRel.isEuclidean_iff.mp ((hM a).isEuclidean h5) hwv hwz)
  | mp _ _ ih₁ ih₂ => intro u; exact ih₁ u (ih₂ u)
  | nec _ _ ih => intro _ v _; exact ih v

/-- Axiomatic Hilbert proof system for multi-agent modal logic `S5`. -/
inductive S5Proof {A : Type v} {P : Type u} : EpistemicFormula A P → Prop
  /-- Classical axiom `(1)`: `φ → (ψ → φ)`. -/
  | ax1 (φ ψ : EpistemicFormula A P) : S5Proof (φ.imp (ψ.imp φ))
  /-- Classical distribution axiom `(2)`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | ax2 (φ ψ χ : EpistemicFormula A P) :
      S5Proof ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Classical contraposition axiom `(3)`: `(¬φ → ¬ψ) → (ψ → φ)`. -/
  | ax3 (φ ψ : EpistemicFormula A P) : S5Proof ((φ.neg.imp ψ.neg).imp (ψ.imp φ))
  /-- Modal distribution axiom `(K)`: `K_a (φ → ψ) → (K_a φ → K_a ψ)`. -/
  | axK (a : A) (φ ψ : EpistemicFormula A P) :
      S5Proof ((EpistemicFormula.know a (φ.imp ψ)).imp
        ((EpistemicFormula.know a φ).imp (.know a ψ)))
  /-- Reflexivity / truth axiom `(T)`: `K_a φ → φ`. -/
  | axT (a : A) (φ : EpistemicFormula A P) : S5Proof ((EpistemicFormula.know a φ).imp φ)
  /-- Positive introspection / transitivity axiom `(4)`: `K_a φ → K_a K_a φ`. -/
  | ax4 (a : A) (φ : EpistemicFormula A P) :
      S5Proof ((EpistemicFormula.know a φ).imp (.know a (.know a φ)))
  /-- Negative introspection / Euclidean axiom `(5)`: `¬ K_a φ → K_a ¬ K_a φ`. -/
  | ax5 (a : A) (φ : EpistemicFormula A P) :
      S5Proof ((EpistemicFormula.know a φ).neg.imp (.know a (EpistemicFormula.know a φ).neg))
  /-- Modus ponens `(MP)`: from `φ → ψ` and `φ`, infer `ψ`. -/
  | mp {φ ψ : EpistemicFormula A P} : S5Proof (φ.imp ψ) → S5Proof φ → S5Proof ψ
  /-- Necessitation `(NEC)`: from `φ`, infer `K_a φ`. -/
  | nec (a : A) {φ : EpistemicFormula A P} : S5Proof φ → S5Proof (.know a φ)

/-- `S5Proof` coincides with `ModalSystemProof .S5`. -/
@[simp] theorem s5Proof_iff_modalSystemProof_s5 {A : Type v} {P : Type u}
    {φ : EpistemicFormula A P} :
    S5Proof φ ↔ ModalSystemProof .S5 φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | ax1 φ ψ => exact .ax1 φ ψ
    | ax2 φ ψ χ => exact .ax2 φ ψ χ
    | ax3 φ ψ => exact .ax3 φ ψ
    | axK a φ ψ => exact .axK a φ ψ
    | axT a φ => exact ModalSystemProof.axT ModalSystem.hasT_s5 a φ
    | ax4 a φ => exact ModalSystemProof.ax4 ModalSystem.hasFour_s5 a φ
    | ax5 a φ => exact ModalSystemProof.ax5 ModalSystem.hasFive_s5 a φ
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | nec a _ ih => exact .nec a ih
  · induction h with
    | ax1 φ ψ => exact .ax1 φ ψ
    | ax2 φ ψ χ => exact .ax2 φ ψ χ
    | ax3 φ ψ => exact .ax3 φ ψ
    | axK a φ ψ => exact .axK a φ ψ
    | axT _ a φ => exact .axT a φ
    | ax4 _ a φ => exact .ax4 a φ
    | ax5 _ a φ => exact .ax5 a φ
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | nec a _ ih => exact .nec a ih

section Derivations

variable {A : Type v} {P : Type u}

/-- Identity theorem `⊢ φ → φ` in the Hilbert system for `S5`. -/
theorem S5Proof.imp_self (φ : EpistemicFormula A P) : S5Proof (φ.imp φ) :=
  .mp (.mp (.ax2 φ (φ.imp φ) φ) (.ax1 φ (φ.imp φ))) (.ax1 φ φ)

/-- Hypothetical syllogism in `S5Proof`: from `⊢ φ → ψ` and `⊢ ψ → χ`, infer `⊢ φ → χ`. -/
theorem S5Proof.imp_trans {φ ψ χ : EpistemicFormula A P} (h₁ : S5Proof (φ.imp ψ))
    (h₂ : S5Proof (ψ.imp χ)) : S5Proof (φ.imp χ) :=
  .mp (.mp (.ax2 φ ψ χ) (.mp (.ax1 (ψ.imp χ) φ) h₂)) h₁

/-- Ex falso quodlibet `⊢ ⊥ → φ` in `S5Proof`. -/
theorem S5Proof.efq (φ : EpistemicFormula A P) : S5Proof (EpistemicFormula.bot.imp φ) :=
  .mp (.ax3 φ .bot) (.mp (.ax1 EpistemicFormula.bot.neg φ.neg) (.imp_self .bot))

private lemma s5Proof_foldr_of_s5Proof :
    ∀ (l : List (EpistemicFormula A P)) {φ : EpistemicFormula A P},
      S5Proof φ → S5Proof (l.foldr .imp φ)
  | [], _, h => h
  | ψ :: tl, _, h => .mp (.ax1 _ ψ) (s5Proof_foldr_of_s5Proof tl h)

private lemma s5Proof_intro_foldr :
    ∀ (l : List (EpistemicFormula A P)) (φ : EpistemicFormula A P),
      S5Proof (φ.imp (l.foldr .imp φ))
  | [], φ => .imp_self φ
  | ψ :: tl, φ => (s5Proof_intro_foldr tl φ).imp_trans (.ax1 (tl.foldr .imp φ) ψ)

private lemma s5Proof_foldr_map :
    ∀ (l : List (EpistemicFormula A P)) {φ ψ : EpistemicFormula A P},
      S5Proof (φ.imp ψ) → S5Proof ((l.foldr .imp φ).imp (l.foldr .imp ψ))
  | [], _, _, h => h
  | χ :: tl, _, _, h => .mp (.ax2 χ _ _) (.mp (.ax1 _ χ) (s5Proof_foldr_map tl h))

private lemma s5Proof_foldr_dist :
    ∀ (l : List (EpistemicFormula A P)) (φ ψ : EpistemicFormula A P),
      S5Proof ((l.foldr .imp (φ.imp ψ)).imp ((l.foldr .imp φ).imp (l.foldr .imp ψ)))
  | [], φ, ψ => .imp_self (φ.imp ψ)
  | χ :: tl, φ, ψ =>
      (S5Proof.mp (.ax2 χ _ _) (.mp (.ax1 _ χ) (s5Proof_foldr_dist tl φ ψ))).imp_trans (.ax2 χ _ _)

private lemma s5Proof_know_foldr_imp (a : A) :
    ∀ (l : List (EpistemicFormula A P)) (φ : EpistemicFormula A P),
      S5Proof ((EpistemicFormula.know a (l.foldr .imp φ)).imp
        ((l.map (EpistemicFormula.know a)).foldr .imp (.know a φ)))
  | [], φ => .imp_self (.know a φ)
  | ψ :: tl, φ =>
      (S5Proof.axK a ψ (tl.foldr .imp φ)).imp_trans
        (.mp (.ax2 (.know a ψ) _ _) (.mp (.ax1 _ (.know a ψ)) (s5Proof_know_foldr_imp a tl φ)))

/-- Finitary Hilbert consequence `Γ ⊢_{S5} φ` from a set of local assumptions `Γ` (without applying
necessitation to hypotheses in `Γ`). -/
def S5Derives (Γ : Set (EpistemicFormula A P)) (φ : EpistemicFormula A P) : Prop :=
  ∃ l : List (EpistemicFormula A P), (∀ ψ ∈ l, ψ ∈ Γ) ∧ S5Proof (l.foldr EpistemicFormula.imp φ)

lemma s5Derives_def (Γ : Set (EpistemicFormula A P)) (φ : EpistemicFormula A P) :
    S5Derives Γ φ = ∃ l : List (EpistemicFormula A P),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ S5Proof (l.foldr EpistemicFormula.imp φ) := rfl

theorem s5Derives_iff {Γ : Set (EpistemicFormula A P)} {φ : EpistemicFormula A P} :
    S5Derives Γ φ ↔ ∃ l : List (EpistemicFormula A P),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ S5Proof (l.foldr EpistemicFormula.imp φ) := Iff.rfl

/-- Every theorem `S5Proof φ` is derivable from any set of assumptions `Γ`. -/
theorem S5Derives.of_s5Proof {Γ : Set (EpistemicFormula A P)} {φ : EpistemicFormula A P}
    (h : S5Proof φ) : S5Derives Γ φ := ⟨[], by simp, h⟩

/-- Every assumption `φ ∈ Γ` is derivable from `Γ`. -/
theorem S5Derives.mem {Γ : Set (EpistemicFormula A P)} {φ : EpistemicFormula A P}
    (h : φ ∈ Γ) : S5Derives Γ φ := ⟨[φ], by simp [h], .imp_self φ⟩

/-- Monotonicity (weakening) of `S5Derives` with respect to assumption sets. -/
theorem S5Derives.mono {Γ Δ : Set (EpistemicFormula A P)} {φ : EpistemicFormula A P}
    (h : Γ ⊆ Δ) (hd : S5Derives Γ φ) : S5Derives Δ φ :=
  let ⟨l, hl, hp⟩ := hd; ⟨l, fun ψ hψ ↦ h (hl ψ hψ), hp⟩

/-- Derivability from the empty set coincides with `S5Proof`. -/
@[simp, grind =] theorem s5Derives_empty_iff {φ : EpistemicFormula A P} :
    S5Derives ∅ φ ↔ S5Proof φ := by
  refine ⟨fun ⟨l, hl, hp⟩ ↦ ?_, .of_s5Proof⟩
  cases l with
  | nil => exact hp
  | cons ψ _ => exact False.elim (hl ψ List.mem_cons_self)

/-- Modus ponens under `S5Derives`. -/
theorem S5Derives.mp {Γ : Set (EpistemicFormula A P)} {φ ψ : EpistemicFormula A P}
    (h₁ : S5Derives Γ (φ.imp ψ)) (h₂ : S5Derives Γ φ) : S5Derives Γ ψ := by
  obtain ⟨l₁, hl₁, hp₁⟩ := h₁
  obtain ⟨l₂, hl₂, hp₂⟩ := h₂
  refine ⟨l₁ ++ l₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hl₁ χ) (hl₂ χ), ?_⟩
  rw [List.foldr_append]
  have hlift₁ : S5Proof (l₁.foldr .imp (l₂.foldr .imp (φ.imp ψ))) :=
    .mp (s5Proof_foldr_map l₁ (s5Proof_intro_foldr l₂ (φ.imp ψ))) hp₁
  have hdist : S5Proof (l₁.foldr .imp ((l₂.foldr .imp φ).imp (l₂.foldr .imp ψ))) :=
    .mp (s5Proof_foldr_map l₁ (s5Proof_foldr_dist l₂ φ ψ)) hlift₁
  exact .mp (.mp (s5Proof_foldr_dist l₁ _ _) hdist) (s5Proof_foldr_of_s5Proof l₁ hp₂)

/-- Deduction Theorem for `S5Derives`: `insert φ Γ ⊢ ψ` iff `Γ ⊢ φ → ψ`. -/
theorem s5Derives_insert_iff {Γ : Set (EpistemicFormula A P)} {φ ψ : EpistemicFormula A P} :
    S5Derives (insert φ Γ) ψ ↔ S5Derives Γ (φ.imp ψ) := by
  refine ⟨fun ⟨l, hl, hp⟩ ↦ ?_,
    fun h ↦ (h.mono (Set.subset_insert φ Γ)).mp (.mem (Set.mem_insert φ Γ))⟩
  suffices ∀ l' : List (EpistemicFormula A P), (∀ χ ∈ l', χ ∈ insert φ Γ) →
      S5Derives Γ (φ.imp (l'.foldr .imp ψ)) → S5Derives Γ (φ.imp ψ) from
    this l hl (.of_s5Proof (.mp (.ax1 _ φ) hp))
  intro l' hl' hstart
  induction l' with
  | nil => exact hstart
  | cons χ tl ih =>
    have hχ : S5Derives Γ (φ.imp χ) := by
      rcases Set.mem_insert_iff.mp (hl' χ List.mem_cons_self) with hEq | hmem
      · rw [hEq]; exact .of_s5Proof (.imp_self φ)
      · exact (S5Derives.of_s5Proof (.ax1 χ φ)).mp (.mem hmem)
    exact ih (fun θ hθ ↦ hl' θ (List.mem_cons_of_mem χ hθ))
      (((S5Derives.of_s5Proof (.ax2 φ χ (tl.foldr .imp ψ))).mp hstart).mp hχ)

/-- Syntactic compactness of `S5Derives`: `Γ ⊢ φ` iff `Δ ⊢ φ` for some finite `Δ ⊆ Γ`. -/
theorem s5Derives_iff_exists_finite {Γ : Set (EpistemicFormula A P)}
    {φ : EpistemicFormula A P} :
    S5Derives Γ φ ↔ ∃ Δ ⊆ Γ, Δ.Finite ∧ S5Derives Δ φ :=
  ⟨fun ⟨l, hl, hp⟩ ↦ ⟨{ψ | ψ ∈ l}, fun _ hψ ↦ hl _ hψ, List.finite_toSet l,
    ⟨l, fun _ hψ ↦ hψ, hp⟩⟩, fun ⟨_, hsub, _, hd⟩ ↦ hd.mono hsub⟩

/-- Double-negation elimination `⊢ ¬¬φ → φ` in `S5Proof`. -/
theorem S5Proof.dne (φ : EpistemicFormula A P) : S5Proof (φ.neg.neg.imp φ) := by
  have htriple : S5Proof (φ.neg.imp φ.neg.neg.neg) := by
    rw [← s5Derives_empty_iff, ← s5Derives_insert_iff, EpistemicFormula.neg_def φ.neg.neg,
      ← s5Derives_insert_iff]
    let Γ₀ : Set (EpistemicFormula A P) := insert φ.neg.neg (insert φ.neg ∅)
    exact (S5Derives.mem (Γ := Γ₀) (Set.mem_insert _ _)).mp
      (.mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact .mp (.ax3 φ φ.neg.neg) htriple

/-- Negation-implication theorem `⊢ ¬φ → (φ → ψ)` in `S5Proof`. -/
theorem S5Proof.neg_imp (φ ψ : EpistemicFormula A P) : S5Proof (φ.neg.imp (φ.imp ψ)) := by
  rw [← s5Derives_empty_iff, ← s5Derives_insert_iff, ← s5Derives_insert_iff]
  let Γ₀ : Set (EpistemicFormula A P) := insert φ (insert φ.neg ∅)
  have hbot : S5Derives Γ₀ .bot :=
    (S5Derives.mem (Γ := Γ₀) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).mp
      (.mem (Set.mem_insert _ _))
  exact (S5Derives.of_s5Proof (.efq ψ)).mp hbot

/-- Classical proof by contradiction under `S5Derives`. -/
theorem S5Derives.by_contra {Γ : Set (EpistemicFormula A P)} {φ : EpistemicFormula A P}
    (h : S5Derives (insert φ.neg Γ) .bot) : S5Derives Γ φ :=
  (S5Derives.of_s5Proof (.dne φ)).mp (s5Derives_insert_iff.mp h)

/-- `S5`-consistency of a set of epistemic formulas: `Γ` does not derive `⊥`. -/
def IsConsistent (Γ : Set (EpistemicFormula A P)) : Prop := ¬ S5Derives Γ .bot

lemma isConsistent_def (Γ : Set (EpistemicFormula A P)) :
    IsConsistent Γ = ¬ S5Derives Γ .bot := rfl

@[simp, grind =] theorem isConsistent_iff {Γ : Set (EpistemicFormula A P)} :
    IsConsistent Γ ↔ ¬ S5Derives Γ .bot := Iff.rfl

/-- Maximal `S5`-consistency (`MCS`): `Γ` is consistent and has no proper consistent superset. -/
def IsMCS (Γ : Set (EpistemicFormula A P)) : Prop :=
  IsConsistent Γ ∧ ∀ ⦃Δ : Set (EpistemicFormula A P)⦄, IsConsistent Δ → Γ ⊆ Δ → Δ ⊆ Γ

lemma isMCS_def (Γ : Set (EpistemicFormula A P)) :
    IsMCS Γ =
      (IsConsistent Γ ∧ ∀ ⦃Δ : Set (EpistemicFormula A P)⦄, IsConsistent Δ → Γ ⊆ Δ → Δ ⊆ Γ) :=
  rfl

@[simp, grind =] theorem isMCS_iff {Γ : Set (EpistemicFormula A P)} :
    IsMCS Γ ↔
      IsConsistent Γ ∧ ∀ ⦃Δ : Set (EpistemicFormula A P)⦄, IsConsistent Δ → Γ ⊆ Δ → Δ ⊆ Γ :=
  Iff.rfl

private lemma exists_mem_chain_of_list_subset_sUnion {c : Set (Set (EpistemicFormula A P))}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ l : List (EpistemicFormula A P), (∀ ψ ∈ l, ψ ∈ ⋃₀ c) → ∃ s ∈ c, ∀ ψ ∈ l, ψ ∈ s
  | [], _ => let ⟨s₀, hs₀⟩ := hne; ⟨s₀, hs₀, by simp⟩
  | ψ :: tl, hl => by
    obtain ⟨s₁, hs₁, hψ⟩ := hl ψ List.mem_cons_self
    obtain ⟨s₂, hs₂, htl⟩ :=
      exists_mem_chain_of_list_subset_sUnion hc hne tl fun θ hθ ↦ hl θ (List.mem_cons_of_mem ψ hθ)
    rcases hc.total hs₁ hs₂ with h₁₂ | h₂₁
    · exact ⟨s₂, hs₂, fun θ hθ ↦ (List.mem_cons.mp hθ).elim (fun e ↦ e ▸ h₁₂ hψ) (htl θ)⟩
    · exact ⟨s₁, hs₁, fun θ hθ ↦ (List.mem_cons.mp hθ).elim (fun e ↦ e ▸ hψ) fun h ↦ h₂₁ (htl θ h)⟩

/-- Lindenbaum's Lemma for multi-agent `S5`: every consistent set of formulas extends to a
maximally consistent set. -/
theorem exists_mcs_superset {Γ : Set (EpistemicFormula A P)} (hΓ : IsConsistent Γ) :
    ∃ Δ : Set (EpistemicFormula A P), Γ ⊆ Δ ∧ IsMCS Δ := by
  have hchain : ∀ c ⊆ {Δ : Set (EpistemicFormula A P) | IsConsistent Δ},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {Δ : Set (EpistemicFormula A P) | IsConsistent Δ}, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, fun ⟨l, hl, hp⟩ ↦ ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    obtain ⟨s, hs, hls⟩ := exists_mem_chain_of_list_subset_sUnion hc hne l hl
    exact hcS hs ⟨l, hls, hp⟩
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty {Δ | IsConsistent Δ} hchain Γ hΓ
  exact ⟨Δ, hΓΔ, hmax.1, hmax.2⟩

namespace IsMCS
variable {Γ : Set (EpistemicFormula A P)}

/-- Deductive closure of maximally consistent sets: `φ ∈ Γ` iff `Γ ⊢ φ`. -/
theorem mem_iff_s5Derives (hΓ : IsMCS Γ) {φ : EpistemicFormula A P} : φ ∈ Γ ↔ S5Derives Γ φ :=
  ⟨.mem, fun hd ↦ hΓ.2 (fun hbot ↦ hΓ.1 ((s5Derives_insert_iff.mp hbot).mp hd))
    (Set.subset_insert φ Γ) (Set.mem_insert φ Γ)⟩

/-- Every `S5` theorem belongs to every maximally consistent set. -/
theorem of_s5Proof (hΓ : IsMCS Γ) {φ : EpistemicFormula A P} (h : S5Proof φ) : φ ∈ Γ :=
  hΓ.mem_iff_s5Derives.mpr (.of_s5Proof h)

/-- Closure of maximally consistent sets under modus ponens. -/
theorem mp (hΓ : IsMCS Γ) {φ ψ : EpistemicFormula A P} (h₁ : φ.imp ψ ∈ Γ) (h₂ : φ ∈ Γ) : ψ ∈ Γ :=
  hΓ.mem_iff_s5Derives.mpr ((S5Derives.mem h₁).mp (.mem h₂))

/-- Falsum `⊥` never belongs to a maximally consistent set. -/
theorem bot_notMem (hΓ : IsMCS Γ) : EpistemicFormula.bot ∉ Γ := fun h ↦ hΓ.1 (.mem h)

/-- Negation completeness of maximally consistent sets: `¬φ ∈ Γ ↔ φ ∉ Γ`. -/
theorem neg_mem_iff (hΓ : IsMCS Γ) {φ : EpistemicFormula A P} : φ.neg ∈ Γ ↔ φ ∉ Γ := by
  refine ⟨fun hneg hφ ↦ hΓ.bot_notMem (hΓ.mp hneg hφ), fun hnot ↦ ?_⟩
  have hincons : ¬ IsConsistent (insert φ Γ) := fun hcons ↦
    hnot (hΓ.2 hcons (Set.subset_insert φ Γ) (Set.mem_insert φ Γ))
  rw [IsConsistent, not_not, s5Derives_insert_iff] at hincons
  exact hΓ.mem_iff_s5Derives.mpr hincons

/-- Implication truth-table property of maximally consistent sets:
`φ → ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ)`. -/
theorem imp_mem_iff (hΓ : IsMCS Γ) {φ ψ : EpistemicFormula A P} :
    φ.imp ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  refine ⟨fun himp hφ ↦ hΓ.mp himp hφ, fun h ↦ ?_⟩
  by_cases hφ : φ ∈ Γ
  · exact hΓ.mp (hΓ.of_s5Proof (.ax1 ψ φ)) (h hφ)
  · exact hΓ.mp (hΓ.of_s5Proof (.neg_imp φ ψ)) (hΓ.neg_mem_iff.mpr hφ)

end IsMCS
end Derivations
end HilbertSystem

section SoundnessCompletenessAndFMP

universe u v w

/-- Soundness of the multi-agent `S5` Hilbert calculus with respect to `S5` Kripke models in any
world universe `Type w`. -/
theorem S5Proof.sound {A : Type v} {P : Type u} {φ : EpistemicFormula A P}
    (h : S5Proof φ) : EpistemicFormula.ValidS5.{w, u, v} φ :=
  (s5Proof_iff_modalSystemProof_s5.mp h).sound

/-- World carrier `{Γ // IsMCS Γ}` of the canonical Kripke model for multi-agent `S5`. -/
abbrev CanonicalWorld (A : Type v) (P : Type u) : Type (max u v) :=
  {Γ : Set (EpistemicFormula A P) // IsMCS Γ}

/-- Canonical multi-agent Kripke model on maximally consistent sets of formulas. -/
def canonicalModel (A : Type v) (P : Type u) : MultiModel A P (CanonicalWorld A P) where
  frame.rel a := {p | ∀ φ : EpistemicFormula A P, .know a φ ∈ p.1.1 → φ ∈ p.2.1}
  val p := {w | .var p ∈ w.1}

lemma canonicalModel_def (A : Type v) (P : Type u) : canonicalModel A P =
    ⟨⟨fun a ↦ {p | ∀ φ : EpistemicFormula A P, .know a φ ∈ p.1.1 → φ ∈ p.2.1}⟩,
      fun p ↦ {w | .var p ∈ w.1}⟩ := rfl

@[simp, grind =] theorem mem_canonicalModel_rel_iff {A : Type v} {P : Type u} {a : A}
    {w v : CanonicalWorld A P} :
    (w, v) ∈ (canonicalModel A P).frame.rel a ↔
      ∀ φ : EpistemicFormula A P, .know a φ ∈ w.1 → φ ∈ v.1 := Iff.rfl
@[simp, grind =] theorem mem_canonicalModel_val_iff {A : Type v} {P : Type u} {p : P}
    {w : CanonicalWorld A P} :
    w ∈ (canonicalModel A P).val p ↔ .var p ∈ w.1 := Iff.rfl

/-- The canonical frame of multi-agent `S5` is an `S5`-frame. -/
theorem isS5Frame_canonicalModel {A : Type v} {P : Type u} :
    (canonicalModel A P).frame.IsS5Frame := by
  intro a
  refine ⟨⟨fun w φ hφ ↦ w.2.mp (w.2.of_s5Proof (.axT a φ)) hφ⟩,
    ⟨fun w v u hwv hvu φ hφ ↦ hvu φ (hwv (.know a φ) (w.2.mp (w.2.of_s5Proof (.ax4 a φ)) hφ))⟩,
    SetRel.isEuclidean_iff.mpr fun w v u hwv hwu φ hφ ↦ ?_⟩
  have hkw : .know a φ ∈ w.1 := by
    by_contra hnkw
    exact v.2.neg_mem_iff.mp (hwv (EpistemicFormula.know a φ).neg
      (w.2.mp (w.2.of_s5Proof (.ax5 a φ)) (w.2.neg_mem_iff.mpr hnkw))) hφ
  exact hwu φ hkw

/-- Modal Existence Lemma for the canonical model: if `K_a φ ∉ w`, some `a`-accessible maximally
consistent set `v` omits `φ`. -/
theorem exists_canonical_succ {A : Type v} {P : Type u} (w : CanonicalWorld A P) (a : A)
    {φ : EpistemicFormula A P} (hnot : .know a φ ∉ w.1) :
    ∃ v : CanonicalWorld A P, (w, v) ∈ (canonicalModel A P).frame.rel a ∧ φ ∉ v.1 := by
  let Δ₀ : Set (EpistemicFormula A P) := insert φ.neg {ψ | .know a ψ ∈ w.1}
  have hcons : IsConsistent Δ₀ := fun hbot ↦ by
    obtain ⟨l, hl, hp⟩ := S5Derives.by_contra hbot
    have hnec : S5Proof ((l.map (EpistemicFormula.know a)).foldr .imp (.know a φ)) :=
      .mp (s5Proof_know_foldr_imp a l φ) (.nec a hp)
    exact hnot (w.2.mem_iff_s5Derives.mpr ⟨l.map (EpistemicFormula.know a),
      fun _ hχ ↦ let ⟨ψ, hψ, hEq⟩ := List.mem_map.mp hχ; hEq ▸ hl ψ hψ, hnec⟩)
  obtain ⟨Δ, hsub, hΔ⟩ := exists_mcs_superset hcons
  exact ⟨⟨Δ, hΔ⟩, fun ψ hψ ↦ hsub (Set.mem_insert_of_mem _ hψ),
    hΔ.neg_mem_iff.mp (hsub (Set.mem_insert _ _))⟩

/-- Truth Lemma for the canonical `S5` model: satisfaction at `w` coincides with membership in `w`.
-/
theorem satisfies_canonicalModel_iff {A : Type v} {P : Type u} (w : CanonicalWorld A P)
    (φ : EpistemicFormula A P) : φ.Satisfies (canonicalModel A P) w ↔ φ ∈ w.1 := by
  induction φ generalizing w with
  | var p => rfl
  | bot => exact ⟨False.elim, fun h ↦ w.2.bot_notMem h⟩
  | imp _ _ ih₁ ih₂ => rw [EpistemicFormula.satisfies_imp, ih₁, ih₂, w.2.imp_mem_iff]
  | know a ψ ih =>
    simp only [EpistemicFormula.satisfies_know, mem_canonicalModel_rel_iff]
    refine ⟨fun h ↦ ?_, fun h v hwv ↦ (ih v).mpr (hwv ψ h)⟩
    by_contra hnot
    obtain ⟨v, hwv, hnv⟩ := exists_canonical_succ w a hnot
    exact hnv ((ih v).mp (h v hwv))

/-- Completeness of the multi-agent `S5` Hilbert proof system with respect to `S5`-models in
`Type (max u v)`. -/
theorem S5Proof.complete {A : Type v} {P : Type u} {φ : EpistemicFormula A P}
    (h : EpistemicFormula.ValidS5.{max u v, u, v} φ) : S5Proof φ := by
  by_contra hnp
  have hcons : IsConsistent (insert φ.neg ∅) := fun hbot ↦
    hnp (s5Derives_empty_iff.mp (S5Derives.by_contra hbot))
  obtain ⟨Γ, hsub, hΓ⟩ := exists_mcs_superset hcons
  have hsat : φ.Satisfies (canonicalModel A P) ⟨Γ, hΓ⟩ :=
    h (CanonicalWorld A P) (canonicalModel A P) isS5Frame_canonicalModel ⟨Γ, hΓ⟩
  exact hΓ.neg_mem_iff.mp (hsub (Set.mem_insert φ.neg ∅))
    ((satisfies_canonicalModel_iff ⟨Γ, hΓ⟩ φ).mp hsat)

/-- Soundness and completeness equivalence for multi-agent `S5` in `Type (max u v)`. -/
theorem s5Proof_iff_validS5 {A : Type v} {P : Type u} {φ : EpistemicFormula A P} :
    S5Proof φ ↔ EpistemicFormula.ValidS5.{max u v, u, v} φ := ⟨S5Proof.sound, S5Proof.complete⟩

/-! ### Finite Model Property via Multi-Agent $S5$ Filtration -/

section S5Filtration

variable {A : Type v} {P : Type u} {W : Type w}

private def s5FiltrationSetoid (M : MultiModel A P W) (S : Set (EpistemicFormula A P)) :
    Setoid W where
  r w₁ w₂ := ∀ ψ ∈ S, ψ.Satisfies M w₁ ↔ ψ.Satisfies M w₂
  iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h ψ hψ ↦ (h ψ hψ).symm,
    fun h₁ h₂ ψ hψ ↦ (h₁ ψ hψ).trans (h₂ ψ hψ)⟩

private abbrev S5FiltrationQuot (M : MultiModel A P W) (S : Set (EpistemicFormula A P)) : Type w :=
  Quotient (s5FiltrationSetoid M S)

private def s5FiltrationRelPred (M : MultiModel A P W) (S : Set (EpistemicFormula A P))
    (a : A) : S5FiltrationQuot M S → S5FiltrationQuot M S → Prop :=
  Quotient.lift₂
    (fun w₁ w₂ ↦ ∀ ψ : EpistemicFormula A P, .know a ψ ∈ S →
      ((EpistemicFormula.know a ψ).Satisfies M w₁ ↔ (EpistemicFormula.know a ψ).Satisfies M w₂))
    fun _ _ _ _ hw hv ↦ propext
      ⟨fun h ψ hψ ↦ (hw _ hψ).symm.trans ((h ψ hψ).trans (hv _ hψ)),
        fun h ψ hψ ↦ (hw _ hψ).trans ((h ψ hψ).trans (hv _ hψ).symm)⟩

private def s5FiltrationModel (M : MultiModel A P W) (S : Set (EpistemicFormula A P)) :
    MultiModel A P (S5FiltrationQuot M S) where
  frame.rel a := {p | s5FiltrationRelPred M S a p.1 p.2}
  val p := {q | ∃ w ∈ M.val p, Quotient.mk (s5FiltrationSetoid M S) w = q}

private lemma isS5Frame_s5FiltrationModel (M : MultiModel A P W)
    (S : Set (EpistemicFormula A P)) : (s5FiltrationModel M S).frame.IsS5Frame := fun _ ↦
  ⟨⟨Quotient.ind fun _ _ _ ↦ Iff.rfl⟩,
    ⟨Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ψ hψ ↦
      (h₁ ψ hψ).trans (h₂ ψ hψ)⟩,
    SetRel.isEuclidean_iff.mpr (Quotient.ind fun _ ↦ Quotient.ind fun _ ↦
      Quotient.ind fun _ h₁ h₂ ψ hψ ↦ (h₁ ψ hψ).symm.trans (h₂ ψ hψ))⟩

private lemma satisfies_s5FiltrationModel_iff {M : MultiModel A P W} (hM : M.frame.IsS5Frame)
    {S : Set (EpistemicFormula A P)} (hS : EpistemicFormula.IsSubformulaClosed S)
    {ψ : EpistemicFormula A P} (hψ : ψ ∈ S) (w : W) :
    ψ.Satisfies (s5FiltrationModel M S) (Quotient.mk (s5FiltrationSetoid M S) w) ↔
      ψ.Satisfies M w := by
  induction ψ generalizing w with
  | var p => exact ⟨fun ⟨_, hw', heq⟩ ↦ ((Quotient.exact heq) (.var p) hψ).mp hw',
      fun hw ↦ ⟨w, hw, rfl⟩⟩
  | bot => simp
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ (hS.imp_left hψ) w) (ih₂ (hS.imp_right hψ) w)
  | know a χ ih =>
    simp only [EpistemicFormula.satisfies_know]
    refine ⟨fun hfilt v hwv ↦ ?_, fun hw q hq ↦ ?_⟩
    · have hrel : (Quotient.mk (s5FiltrationSetoid M S) w,
          Quotient.mk (s5FiltrationSetoid M S) v) ∈ (s5FiltrationModel M S).frame.rel a :=
        fun _ _ ↦ ⟨fun hkw z hvz ↦ hkw z (hM.trans hwv hvz),
          fun hkv z hwz ↦ hkv z (hM.euclidean hwv hwz)⟩
      exact (ih (hS.of_know hψ) v).mp (hfilt _ hrel)
    · obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      exact (ih (hS.of_know hψ) v).mpr (((hq χ hψ).mp hw) v (hM.refl a v))

private lemma finite_s5FiltrationQuot (M : MultiModel A P W) {S : Set (EpistemicFormula A P)}
    (hS : S.Finite) : Finite (S5FiltrationQuot M S) := by
  have hsub : Finite S := hS.to_subtype
  let assign : S5FiltrationQuot M S → Set S :=
    Quotient.lift (fun w ↦ {ψ : S | ψ.1.Satisfies M w}) fun _ _ h ↦ by ext ψ; exact h ψ.1 ψ.2
  refine Finite.of_injective assign fun q₁ q₂ heq ↦ ?_
  obtain ⟨w₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨w₂, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound fun ψ hψ ↦ by
    simpa only [assign, Quotient.lift_mk, Set.mem_ofPred_eq] using Set.ext_iff.mp heq ⟨ψ, hψ⟩

/-- Finite Model Property for multi-agent `S5`: every unprovable formula `φ` is refuted at a world
of a finite multi-agent `S5`-model on `Fin n`. -/
theorem exists_finite_s5_countermodel {A : Type v} {P : Type u} {φ : EpistemicFormula A P}
    (hnp : ¬ S5Proof φ) :
    ∃ (n : ℕ) (M : MultiModel A P (Fin n)) (w : Fin n),
      M.frame.IsS5Frame ∧ ¬ φ.Satisfies M w := by
  classical
  have hcons : IsConsistent (insert φ.neg ∅) := fun hbot ↦
    hnp (s5Derives_empty_iff.mp (S5Derives.by_contra hbot))
  obtain ⟨Γ, hsub, hΓ⟩ := exists_mcs_superset hcons
  let w₀ : CanonicalWorld A P := ⟨Γ, hΓ⟩
  have hnot₀ : ¬ φ.Satisfies (canonicalModel A P) w₀ := fun hsat ↦
    hΓ.neg_mem_iff.mp (hsub (Set.mem_insert φ.neg ∅))
      ((satisfies_canonicalModel_iff w₀ φ).mp hsat)
  let Q := S5FiltrationQuot (canonicalModel A P) φ.subformulas
  have hfinQ : Finite Q := finite_s5FiltrationQuot (canonicalModel A P) φ.finite_subformulas
  let instFinQ : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let Mf := (s5FiltrationModel (canonicalModel A P) φ.subformulas).mapEquiv e
  let q₀ : Q := Quotient.mk (s5FiltrationSetoid (canonicalModel A P) φ.subformulas) w₀
  refine ⟨Fintype.card Q, Mf, e q₀,
    (isS5Frame_s5FiltrationModel (canonicalModel A P) φ.subformulas).mapEquiv e, ?_⟩
  rw [EpistemicFormula.satisfies_mapEquiv_iff,
    satisfies_s5FiltrationModel_iff isS5Frame_canonicalModel
      φ.isSubformulaClosed_subformulas φ.self_mem_subformulas w₀]
  exact hnot₀

/-- Finite-frame completeness for multi-agent `S5`: `φ` is provable in `S5` iff `φ` is valid in all
finite `S5`-models on `Fin n`. -/
theorem s5Proof_iff_validS5_fin {A : Type v} {P : Type u} {φ : EpistemicFormula A P} :
    S5Proof φ ↔
      ∀ (n : ℕ) (M : MultiModel A P (Fin n)), M.frame.IsS5Frame → φ.ValidInModel M := by
  refine ⟨fun hp n M hM ↦ hp.sound (Fin n) M hM, fun hfin ↦ ?_⟩
  by_contra hnp
  obtain ⟨n, M, w, hM, hnot⟩ := exists_finite_s5_countermodel hnp
  exact hnot (hfin n M hM w)

/-- Universe-independent soundness and completeness for multi-agent `S5` in any world universe
`Type w`. -/
theorem s5Proof_iff_validS5_univ {A : Type v} {P : Type u} {φ : EpistemicFormula A P} :
    S5Proof φ ↔ EpistemicFormula.ValidS5.{w, u, v} φ := by
  refine ⟨S5Proof.sound, fun h ↦ s5Proof_iff_validS5_fin.mpr fun n M hM x ↦ ?_⟩
  let e : Fin n ≃ ULift.{w} (Fin n) := Equiv.ulift.symm
  exact EpistemicFormula.satisfies_mapEquiv_iff (e := e).mp
    (h (ULift.{w} (Fin n)) (M.mapEquiv e) (hM.mapEquiv e) (e x))

end S5Filtration

/-! ### Concrete $2$-World, $2$-Agent $S5$ Non-Vacuity Witness -/

/-- Concrete $2$-world (`Bool`), $2$-agent (`Bool`) frame where agent `false` has the discrete
equivalence relation `SetRel.id` and agent `true` has the indiscrete relation `Set.univ`. -/
def twoAgentFrame : MultiFrame Bool Bool where
  rel b := if b then Set.univ else SetRel.id

lemma twoAgentFrame_def :
    twoAgentFrame = ⟨fun b ↦ if b then Set.univ else SetRel.id⟩ := rfl

/-- `twoAgentFrame` is a genuine multi-agent `S5`-frame with distinct agent relations. -/
theorem isS5Frame_twoAgentFrame : twoAgentFrame.IsS5Frame := by
  intro b
  cases b
  · exact ⟨⟨fun _ ↦ rfl⟩, ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩,
      SetRel.isEuclidean_iff.mpr fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂⟩
  · exact ⟨SetRel.isRefl_univ, SetRel.isTrans_univ,
      @SetRel.isEuclidean_of_isSymm_of_isTrans Bool Set.univ SetRel.isSymm_univ SetRel.isTrans_univ⟩

/-- Concrete $2$-world, $2$-agent `S5`-model in which the single atom `()` holds exclusively at
world `true`. -/
def twoAgentModel : MultiModel Bool Unit Bool where
  frame := twoAgentFrame
  val _ := {true}

lemma twoAgentModel_def : twoAgentModel = ⟨twoAgentFrame, fun _ ↦ {true}⟩ := rfl

/-- Non-vacuity benchmark on `twoAgentModel`: at world `true`, agent `false` knows atom `()` and
knows that agent `true` does not know `()`, witnessing unprovability of
`K_false p → K_true p` in multi-agent `S5`. -/
theorem twoAgentModel_know_asymmetry :
    twoAgentModel.frame.IsS5Frame ∧
      (EpistemicFormula.know false (.var ())).Satisfies twoAgentModel true ∧
      ¬ (EpistemicFormula.know true (.var ())).Satisfies twoAgentModel true ∧
      (EpistemicFormula.know false (EpistemicFormula.know true (.var ())).neg).Satisfies
        twoAgentModel true ∧
      ¬ S5Proof ((EpistemicFormula.know false (.var ())).imp
        (EpistemicFormula.know true (.var ()))) := by
  have hk₀ : (EpistemicFormula.know false (.var ())).Satisfies twoAgentModel true := by
    intro v hv; change (true, v) ∈ SetRel.id at hv; exact hv.symm
  refine ⟨isS5Frame_twoAgentFrame, hk₀, fun hk ↦ Bool.false_ne_true (hk false trivial),
    fun v hv hk ↦ ?_, fun hp ↦ ?_⟩
  · change (true, v) ∈ SetRel.id at hv; subst hv; exact Bool.false_ne_true (hk false trivial)
  · exact Bool.false_ne_true (hp.sound Bool twoAgentModel isS5Frame_twoAgentFrame true hk₀
      false trivial)

end SoundnessCompletenessAndFMP

end EpistemicModal

end Papers.arxiv_2403_19431
