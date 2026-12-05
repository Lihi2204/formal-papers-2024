module

/- Source paper attribution (adapted work):
Title: Field Knowledge as a Dual to Distributed Knowledge: A Characterization by Weighted Modal
Logic
Authors: Xiaolong Liang, Yì N. Wáng
Source: arXiv:2407.00687 (v1), https://arxiv.org/abs/2407.00687v1
Published in: Liao et al. (eds.) Fourth International Workshop on Logics for New-Generation
Artificial Intelligence (LNGAI 2024), pp. 9--31, College Publications, 2024.
Copyright: Copyright (c) 2024 Xiaolong Liang, Yì N. Wáng
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2407_00687.ExamplesValidities
import Mathlib.Order.Zorn

/-!
# Hilbert Axiomatizations, Soundness, Translation $\rho$, and $\mathbf{EL}$ Completeness

Hilbert-style deductive systems for the eight epistemic logics ($\mathbf{EL}$ through
$\mathbf{ELCDF}$), set-level deducibility, consistency and Lindenbaum extension relative to
arbitrary formula sets, soundness with respect to weighted similarity models, the Kripke
translation $\rho$, and strong completeness of $\mathbf{EL}$ via both translation and the
canonical model method.

## Main declarations

* `Papers.arxiv_2407_00687.Provable`, `Papers.arxiv_2407_00687.SetProvable`: Hilbert
  derivability from empty and arbitrary premise sets for each `L : Language`.
* `Papers.arxiv_2407_00687.IsConsistent`, `Papers.arxiv_2407_00687.IsMaxConsistentIn`,
  `Papers.arxiv_2407_00687.exists_maxConsistentIn`: consistency and Lindenbaum's extension lemma
  relative to an arbitrary ambient formula set `S`.
* `Papers.arxiv_2407_00687.soundness`, `Papers.arxiv_2407_00687.set_soundness`: soundness of
  all eight systems with respect to weighted similarity models (Theorem 3.1).
* `Papers.arxiv_2407_00687.SymmetricKripkeModel`,
  `Papers.arxiv_2407_00687.SymmetricKripkeModel.toSimilarityModel`,
  `Papers.arxiv_2407_00687.kripkeSatisfies_iff_toSimilarityModel`,
  `Papers.arxiv_2407_00687.strong_completeness_EL_via_translation`: translation $\rho$ and
  strong completeness of $\mathbf{EL}$ via symmetric Kripke models (Definition 3.2, Lemma 3.3,
  Theorem 3.4).
* `Papers.arxiv_2407_00687.canonicalModelEL`, `Papers.arxiv_2407_00687.truth_lemma_EL`,
  `Papers.arxiv_2407_00687.strong_completeness_EL_direct`: canonical model construction, Truth
  Lemma, and direct strong completeness of $\mathbf{EL}$ (Definition 3.5, Lemma C.2, Theorem C.3).

## Source correspondence

* Section 3.1 (`main.tex` lines 430--472): `Provable`, `SetProvable`, `soundness`, `set_soundness`.
* Section 3.2.1 & Appendix B (lines 485--509, 814--852): `SymmetricKripkeModel`,
  `SymmetricKripkeModel.toSimilarityModel`, `kripkeSatisfies_iff_toSimilarityModel`,
  `strong_completeness_EL_via_translation`.
* Section 3.2.2 & Appendix C (lines 518--537, 857--893): `canonicalModelEL`, `truth_lemma_EL`,
  `strong_completeness_EL_direct`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00687

/-! ### Hilbert Proof Systems and Set Deducibility -/

/-- Hilbert-style derivability `⊢_{EL Ξ} φ` parameterized by language flags `L : Language`. -/
inductive Provable {PropVar Ag : Type*} (L : Language) : Formula PropVar Ag → Prop
  | ax1 (φ ψ : Formula PropVar Ag) : Provable L (φ.imp (ψ.imp φ))
  | ax2 (φ ψ χ : Formula PropVar Ag) :
      Provable L ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | ax3 (φ ψ : Formula PropVar Ag) : Provable L ((φ.neg.imp ψ.neg).imp (ψ.imp φ))
  | mp {φ ψ : Formula PropVar Ag} : Provable L (φ.imp ψ) → Provable L φ → Provable L ψ
  | axK (a : Ag) (φ ψ : Formula PropVar Ag) :
      Provable L ((Formula.know a (φ.imp ψ)).imp ((Formula.know a φ).imp (Formula.know a ψ)))
  | axB (a : Ag) (φ : Formula PropVar Ag) :
      Provable L (φ.imp (Formula.know a (Formula.know a φ.neg).neg))
  | necK (a : Ag) {φ : Formula PropVar Ag} : Provable L φ → Provable L (Formula.know a φ)
  | axC1 (hC : L.hasC = true) (G : Group Ag) (φ : Formula PropVar Ag) :
      Provable L ((Formula.common G φ).imp (Formula.everyone G (φ.and (Formula.common G φ))))
  | ruleC2 (hC : L.hasC = true) (G : Group Ag) {φ ψ : Formula PropVar Ag} :
      Provable L (φ.imp (Formula.everyone G (φ.and ψ))) → Provable L (φ.imp (Formula.common G ψ))
  | axKD (hD : L.hasD = true) (G : Group Ag) (φ ψ : Formula PropVar Ag) :
      Provable L ((Formula.dist G (φ.imp ψ)).imp ((Formula.dist G φ).imp (Formula.dist G ψ)))
  | axD1_mp (hD : L.hasD = true) (a : Ag) (φ : Formula PropVar Ag) :
      Provable L ((Formula.dist (Group.singleton a) φ).imp (Formula.know a φ))
  | axD1_mpr (hD : L.hasD = true) (a : Ag) (φ : Formula PropVar Ag) :
      Provable L ((Formula.know a φ).imp (Formula.dist (Group.singleton a) φ))
  | axD2 (hD : L.hasD = true) {G H : Group Ag} (hGH : G ⊆ H) (φ : Formula PropVar Ag) :
      Provable L ((Formula.dist G φ).imp (Formula.dist H φ))
  | axBD (hD : L.hasD = true) (G : Group Ag) (φ : Formula PropVar Ag) :
      Provable L (φ.imp (Formula.dist G (Formula.dist G φ.neg).neg))
  | axKF (hF : L.hasF = true) (G : Group Ag) (φ ψ : Formula PropVar Ag) :
      Provable L ((Formula.field G (φ.imp ψ)).imp ((Formula.field G φ).imp (Formula.field G ψ)))
  | axF1_mp (hF : L.hasF = true) (a : Ag) (φ : Formula PropVar Ag) :
      Provable L ((Formula.field (Group.singleton a) φ).imp (Formula.know a φ))
  | axF1_mpr (hF : L.hasF = true) (a : Ag) (φ : Formula PropVar Ag) :
      Provable L ((Formula.know a φ).imp (Formula.field (Group.singleton a) φ))
  | axF2 (hF : L.hasF = true) {G H : Group Ag} (hHG : H ⊆ G) (φ : Formula PropVar Ag) :
      Provable L ((Formula.field G φ).imp (Formula.field H φ))
  | axBF (hF : L.hasF = true) (G : Group Ag) (φ : Formula PropVar Ag) :
      Provable L (φ.imp (Formula.field G (Formula.field G φ.neg).neg))
  | necF (hF : L.hasF = true) (G : Group Ag) {φ : Formula PropVar Ag} :
      Provable L φ → Provable L (Formula.field G φ)

/-- Deducibility `Φ ⊢_{EL Ξ} φ` from a premise set `Φ` via a finite list of premises. -/
def SetProvable {PropVar Ag : Type*} (L : Language) (Φ : Set (Formula PropVar Ag))
    (φ : Formula PropVar Ag) : Prop :=
  ∃ Γ : List (Formula PropVar Ag), (∀ χ ∈ Γ, χ ∈ Φ) ∧ Provable L (Γ.foldr Formula.imp φ)

section ProofTheory

variable {PropVar Ag : Type*} {L L₁ L₂ : Language}

/-- Derivability is monotone with respect to language inclusion `L₁ ≤ L₂`. -/
theorem Provable.mono (h : L₁ ≤ L₂) {φ : Formula PropVar Ag} (hp : Provable L₁ φ) :
    Provable L₂ φ := by
  induction hp with
  | ax1 φ ψ => exact .ax1 φ ψ | ax2 φ ψ χ => exact .ax2 φ ψ χ | ax3 φ ψ => exact .ax3 φ ψ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | axK a φ ψ => exact .axK a φ ψ | axB a φ => exact .axB a φ | necK a _ ih => exact .necK a ih
  | axC1 hC G φ => exact .axC1 (h.1 hC) G φ | ruleC2 hC G _ ih => exact .ruleC2 (h.1 hC) G ih
  | axKD hD G φ ψ => exact .axKD (h.2.1 hD) G φ ψ
  | axD1_mp hD a φ => exact .axD1_mp (h.2.1 hD) a φ
  | axD1_mpr hD a φ => exact .axD1_mpr (h.2.1 hD) a φ
  | axD2 hD hGH φ => exact .axD2 (h.2.1 hD) hGH φ
  | axBD hD G φ => exact .axBD (h.2.1 hD) G φ
  | axKF hF G φ ψ => exact .axKF (h.2.2 hF) G φ ψ
  | axF1_mp hF a φ => exact .axF1_mp (h.2.2 hF) a φ
  | axF1_mpr hF a φ => exact .axF1_mpr (h.2.2 hF) a φ
  | axF2 hF hHG φ => exact .axF2 (h.2.2 hF) hHG φ
  | axBF hF G φ => exact .axBF (h.2.2 hF) G φ | necF hF G _ ih => exact .necF (h.2.2 hF) G ih

/-- Set-level derivability is monotone with respect to language inclusion `L₁ ≤ L₂`. -/
theorem SetProvable.mono (h : L₁ ≤ L₂) {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hp : SetProvable L₁ Φ φ) : SetProvable L₂ Φ φ :=
  let ⟨Γ, hΓ, hprov⟩ := hp; ⟨Γ, hΓ, hprov.mono h⟩

theorem provable_id (L : Language) (φ : Formula PropVar Ag) : Provable L (φ.imp φ) :=
  .mp (.mp (.ax2 φ (φ.imp φ) φ) (.ax1 φ (φ.imp φ))) (.ax1 φ φ)

theorem provable_imp_mp {φ ψ χ : Formula PropVar Ag}
    (h1 : Provable L (φ.imp (ψ.imp χ))) (h2 : Provable L (φ.imp ψ)) :
    Provable L (φ.imp χ) :=
  .mp (.mp (.ax2 φ ψ χ) h1) h2

theorem provable_imp_trans {φ ψ χ : Formula PropVar Ag}
    (h1 : Provable L (φ.imp ψ)) (h2 : Provable L (ψ.imp χ)) :
    Provable L (φ.imp χ) :=
  provable_imp_mp (.mp (.ax1 (ψ.imp χ) φ) h2) h1

theorem provable_imp_swap {φ ψ χ : Formula PropVar Ag}
    (h : Provable L (φ.imp (ψ.imp χ))) : Provable L (ψ.imp (φ.imp χ)) :=
  .mp (.mp (.ax2 ψ (φ.imp ψ) (φ.imp χ))
    (provable_imp_trans (.mp (.ax1 (φ.imp (ψ.imp χ)) ψ) h) (.ax2 φ ψ χ))) (.ax1 ψ φ)

theorem provable_exFalso (L : Language) (φ ψ : Formula PropVar Ag) :
    Provable L (φ.neg.imp (φ.imp ψ)) :=
  provable_imp_trans (.ax1 φ.neg ψ.neg) (.ax3 ψ φ)

theorem provable_dne (L : Language) (φ : Formula PropVar Ag) :
    Provable L (φ.neg.neg.imp φ) :=
  provable_imp_mp
    (provable_imp_trans (provable_exFalso L φ.neg φ.neg.neg.neg) (.ax3 φ φ.neg.neg))
    (provable_id L φ.neg.neg)

theorem provable_dni (L : Language) (φ : Formula PropVar Ag) :
    Provable L (φ.imp φ.neg.neg) :=
  .mp (.ax3 φ.neg.neg φ) (provable_dne L φ.neg)

theorem provable_contrapose_inv {φ ψ : Formula PropVar Ag}
    (h : Provable L (ψ.neg.imp φ.neg)) : Provable L (φ.imp ψ) :=
  .mp (.ax3 ψ φ) h

theorem provable_contrapose {φ ψ : Formula PropVar Ag}
    (h : Provable L (φ.imp ψ)) : Provable L (ψ.neg.imp φ.neg) :=
  provable_contrapose_inv
    (provable_imp_trans (provable_dne L φ) (provable_imp_trans h (provable_dni L ψ)))

theorem provable_imp_right {γ α β : Formula PropVar Ag}
    (h : Provable L (α.imp β)) : Provable L ((γ.imp α).imp (γ.imp β)) :=
  .mp (.ax2 γ α β) (.mp (.ax1 (α.imp β) γ) h)

theorem provable_peirce_neg (L : Language) (φ : Formula PropVar Ag) :
    Provable L ((φ.neg.imp φ).imp φ) :=
  .mp (provable_imp_swap (provable_imp_trans
    (.mp (.ax2 φ.neg φ (φ.neg.imp φ.neg).neg) (provable_exFalso L φ (φ.neg.imp φ.neg).neg))
    (.ax3 φ (φ.neg.imp φ.neg)))) (provable_id L φ.neg)

theorem provable_contrapose_imp (L : Language) (α β : Formula PropVar Ag) :
    Provable L ((α.imp β).imp (β.neg.imp α.neg)) := by
  have h1 : Provable L ((α.imp β).imp (α.imp β.neg.neg)) :=
    provable_imp_right (provable_dni L β)
  have h2 : Provable L ((α.imp β.neg.neg).imp (α.neg.neg.imp β.neg.neg)) :=
    provable_imp_swap (provable_imp_trans (provable_dne L α)
      (provable_imp_swap (provable_id L (α.imp β.neg.neg))))
  exact provable_imp_trans h1 (provable_imp_trans h2 (.ax3 α.neg β.neg))

theorem provable_imp_swap_imp (L : Language) (α β γ : Formula PropVar Ag) :
    Provable L ((α.imp (β.imp γ)).imp (β.imp (α.imp γ))) :=
  provable_imp_swap (provable_imp_trans (.ax1 β α) (provable_imp_swap (.ax2 α β γ)))

theorem provable_and_intro (L : Language) (φ ψ : Formula PropVar Ag) :
    Provable L (φ.imp (ψ.imp (φ.and ψ))) := by
  rw [Formula.and_def]
  have h1 : Provable L (φ.imp ((φ.imp ψ.neg).imp ψ.neg)) :=
    provable_imp_swap (provable_id L (φ.imp ψ.neg))
  have h2 : Provable L (((φ.imp ψ.neg).imp ψ.neg).imp (ψ.neg.neg.imp (φ.imp ψ.neg).neg)) :=
    provable_contrapose_imp L (φ.imp ψ.neg) ψ.neg
  have h3 : Provable L ((ψ.neg.neg.imp (φ.imp ψ.neg).neg).imp (ψ.imp (φ.imp ψ.neg).neg)) :=
    provable_imp_swap (provable_imp_trans (provable_dni L ψ)
      (provable_imp_swap (provable_id L (ψ.neg.neg.imp (φ.imp ψ.neg).neg))))
  exact provable_imp_trans h1 (provable_imp_trans h2 h3)

theorem provable_and_left (L : Language) (φ ψ : Formula PropVar Ag) :
    Provable L ((φ.and ψ).imp φ) := by
  rw [Formula.and_def]
  exact provable_contrapose_inv
    (provable_imp_trans (provable_exFalso L φ ψ.neg) (provable_dni L (φ.imp ψ.neg)))

theorem provable_and_right (L : Language) (φ ψ : Formula PropVar Ag) :
    Provable L ((φ.and ψ).imp ψ) := by
  rw [Formula.and_def]
  exact provable_contrapose_inv
    (provable_imp_trans (.ax1 ψ.neg φ) (provable_dni L (φ.imp ψ.neg)))

theorem provable_and_pair {φ ψ χ : Formula PropVar Ag}
    (h1 : Provable L (φ.imp ψ)) (h2 : Provable L (φ.imp χ)) :
    Provable L (φ.imp (ψ.and χ)) :=
  provable_imp_mp (provable_imp_trans h1 (provable_and_intro L ψ χ)) h2

theorem provable_imp_and_pair (L : Language) (γ α β : Formula PropVar Ag) :
    Provable L ((γ.imp α).imp ((γ.imp β).imp (γ.imp (α.and β)))) :=
  provable_imp_trans (provable_imp_right (provable_and_intro L α β)) (.ax2 γ β (α.and β))

theorem provable_iff_intro {φ ψ : Formula PropVar Ag}
    (h1 : Provable L (φ.imp ψ)) (h2 : Provable L (ψ.imp φ)) :
    Provable L (φ.iff ψ) :=
  .mp (.mp (provable_and_intro L (φ.imp ψ) (ψ.imp φ)) h1) h2

theorem provable_iff_mp {φ ψ : Formula PropVar Ag} (h : Provable L (φ.iff ψ)) :
    Provable L (φ.imp ψ) :=
  .mp (provable_and_left L (φ.imp ψ) (ψ.imp φ)) h

theorem provable_iff_mpr {φ ψ : Formula PropVar Ag} (h : Provable L (φ.iff ψ)) :
    Provable L (ψ.imp φ) :=
  .mp (provable_and_right L (φ.imp ψ) (ψ.imp φ)) h

theorem provable_topOf (L : Language) (p : PropVar) :
    Provable L (Formula.topOf (Ag := Ag) p) := by
  rw [Formula.topOf_def]; exact provable_id L (.var p)

theorem provable_conjList_intro {p₀ : PropVar} {Γ : List (Formula PropVar Ag)}
    {ψ : Formula PropVar Ag} (h : ∀ χ ∈ Γ, Provable L (ψ.imp χ)) :
    Provable L (ψ.imp (Formula.conjList p₀ Γ)) := by
  induction Γ with
  | nil => exact .mp (.ax1 _ ψ) (provable_topOf L p₀)
  | cons χ Γ ih =>
    exact provable_and_pair (h χ List.mem_cons_self)
      (ih fun θ hθ ↦ h θ (List.mem_cons_of_mem χ hθ))

theorem provable_conjList_mem {p₀ : PropVar} {Γ : List (Formula PropVar Ag)}
    {χ : Formula PropVar Ag} (hχ : χ ∈ Γ) :
    Provable L ((Formula.conjList p₀ Γ).imp χ) := by
  induction Γ with
  | nil => cases hχ
  | cons θ Γ ih =>
    rcases List.mem_cons.mp hχ with rfl | htail
    · exact provable_and_left L χ (Formula.conjList p₀ Γ)
    · exact provable_imp_trans (provable_and_right L θ (Formula.conjList p₀ Γ)) (ih htail)

private lemma foldr_imp_map {α β : Formula PropVar Ag} (hab : Provable L (α.imp β)) :
    ∀ Δ : List (Formula PropVar Ag),
      Provable L ((Δ.foldr Formula.imp α).imp (Δ.foldr Formula.imp β))
  | [] => hab
  | θ :: Δ => by
    change Provable L ((θ.imp (Δ.foldr Formula.imp α)).imp (θ.imp (Δ.foldr Formula.imp β)))
    exact provable_imp_right (foldr_imp_map hab Δ)

private lemma foldr_imp_pull (α β γ : Formula PropVar Ag) :
    ∀ Δ : List (Formula PropVar Ag),
      Provable L ((Δ.foldr Formula.imp (α.imp (β.imp γ))).imp
        (α.imp (Δ.foldr Formula.imp (β.imp γ))))
  | [] => provable_id L (α.imp (β.imp γ))
  | θ :: Δ => by
    change Provable L ((θ.imp (Δ.foldr Formula.imp (α.imp (β.imp γ)))).imp
      (α.imp (θ.imp (Δ.foldr Formula.imp (β.imp γ)))))
    exact provable_imp_trans (provable_imp_right (foldr_imp_pull α β γ Δ))
      (provable_imp_swap_imp L θ α (Δ.foldr Formula.imp (β.imp γ)))

private lemma foldr_imp_push (α β : Formula PropVar Ag) :
    ∀ Δ : List (Formula PropVar Ag),
      Provable L ((α.imp (Δ.foldr Formula.imp β)).imp (Δ.foldr Formula.imp (α.imp β)))
  | [] => provable_id L (α.imp β)
  | θ :: Δ => by
    change Provable L ((α.imp (θ.imp (Δ.foldr Formula.imp β))).imp
      (θ.imp (Δ.foldr Formula.imp (α.imp β))))
    exact provable_imp_trans (provable_imp_swap_imp L α θ (Δ.foldr Formula.imp β))
      (provable_imp_right (foldr_imp_push α β Δ))

theorem provable_conjList_imp_iff_foldr (L : Language) (p₀ : PropVar)
    (Γ : List (Formula PropVar Ag)) (φ : Formula PropVar Ag) :
    Provable L ((Formula.conjList p₀ Γ).imp φ) ↔ Provable L (Γ.foldr Formula.imp φ) := by
  have hboth :
      Provable L (((Formula.conjList p₀ Γ).imp φ).imp (Γ.foldr Formula.imp φ)) ∧
      Provable L ((Γ.foldr Formula.imp φ).imp ((Formula.conjList p₀ Γ).imp φ)) := by
    induction Γ with
    | nil =>
      refine ⟨.mp (provable_imp_swap (provable_id L ((Formula.topOf p₀).imp φ)))
        (provable_topOf L p₀), .ax1 φ (Formula.topOf p₀)⟩
    | cons χ Γ ih =>
      let C := Formula.conjList p₀ Γ
      change Provable L (((χ.and C).imp φ).imp (χ.imp (Γ.foldr Formula.imp φ))) ∧
        Provable L ((χ.imp (Γ.foldr Formula.imp φ)).imp ((χ.and C).imp φ))
      constructor
      · have h0 : Provable L ((χ.and C).imp (((χ.and C).imp φ).imp φ)) :=
          provable_imp_swap (provable_id L ((χ.and C).imp φ))
        have h2 : Provable L (χ.imp (C.imp (((χ.and C).imp φ).imp φ))) :=
          provable_imp_trans (provable_and_intro L χ C) (provable_imp_right (γ := C) h0)
        have h1 : Provable L (((χ.and C).imp φ).imp (χ.imp (C.imp φ))) :=
          provable_imp_swap
            (.mp (provable_imp_right (γ := χ) (provable_imp_swap_imp L C ((χ.and C).imp φ) φ)) h2)
        exact provable_imp_trans h1 (provable_imp_right (γ := χ) ih.1)
      · have h1 : Provable L ((χ.imp (Γ.foldr Formula.imp φ)).imp (χ.imp (C.imp φ))) :=
          provable_imp_right (γ := χ) ih.2
        have hA : Provable L ((χ.and C).imp ((χ.imp (C.imp φ)).imp (C.imp φ))) :=
          provable_imp_trans (provable_and_left L χ C)
            (provable_imp_swap (provable_id L (χ.imp (C.imp φ))))
        have hA' : Provable L
            ((χ.and C).imp (((χ.imp (C.imp φ)).imp C).imp ((χ.imp (C.imp φ)).imp φ))) :=
          .mp (provable_imp_right (γ := χ.and C) (.ax2 (χ.imp (C.imp φ)) C φ)) hA
        have hB : Provable L ((χ.and C).imp ((χ.imp (C.imp φ)).imp C)) :=
          provable_imp_trans (provable_and_right L χ C) (.ax1 C (χ.imp (C.imp φ)))
        have h2 : Provable L ((χ.imp (C.imp φ)).imp ((χ.and C).imp φ)) :=
          provable_imp_swap (provable_imp_mp hA' hB)
        exact provable_imp_trans h1 h2
  exact ⟨fun h ↦ .mp hboth.1 h, fun h ↦ .mp hboth.2 h⟩

/-! ### Set Deducibility, Modal Normality, and Lindenbaum Extension -/

theorem setProvable_of_provable {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hp : Provable L φ) : SetProvable L Φ φ := ⟨[], by simp, hp⟩

theorem setProvable_empty_iff {φ : Formula PropVar Ag} :
    SetProvable L ∅ φ ↔ Provable L φ := by
  refine ⟨fun ⟨Γ, hΓ, hp⟩ ↦ ?_, setProvable_of_provable⟩
  cases Γ with | nil => exact hp | cons χ _ => exact False.elim (hΓ χ List.mem_cons_self)

theorem setProvable_mem {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag} (h : φ ∈ Φ) :
    SetProvable L Φ φ := ⟨[φ], by simp [h], provable_id L φ⟩

theorem setProvable_weaken {Φ Ψ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hsub : Φ ⊆ Ψ) (hp : SetProvable L Φ φ) : SetProvable L Ψ φ :=
  let ⟨Γ, hΓ, hp⟩ := hp; ⟨Γ, fun χ hχ ↦ hsub (hΓ χ hχ), hp⟩

private lemma foldr_imp_weaken_nil_imp (φ : Formula PropVar Ag) :
    ∀ Γ₂ : List (Formula PropVar Ag), Provable L (φ.imp (Γ₂.foldr Formula.imp φ))
  | [] => provable_id L φ
  | θ :: Γ₂ => provable_imp_trans (foldr_imp_weaken_nil_imp φ Γ₂) (.ax1 _ θ)

private lemma foldr_imp_append_right_imp (φ : Formula PropVar Ag) (Γ₂ : List (Formula PropVar Ag)) :
    ∀ Γ₁ : List (Formula PropVar Ag),
      Provable L ((Γ₁.foldr Formula.imp φ).imp ((Γ₁ ++ Γ₂).foldr Formula.imp φ))
  | [] => foldr_imp_weaken_nil_imp φ Γ₂
  | α :: Γ₁ => provable_imp_right (γ := α) (foldr_imp_append_right_imp φ Γ₂ Γ₁)

private lemma foldr_imp_append_left (φ : Formula PropVar Ag) (Γ₂ : List (Formula PropVar Ag)) :
    ∀ Γ₁ : List (Formula PropVar Ag),
      Provable L (Γ₂.foldr Formula.imp φ) → Provable L ((Γ₁ ++ Γ₂).foldr Formula.imp φ)
  | [], hp => hp
  | θ :: Γ₁, hp => .mp (.ax1 _ θ) (foldr_imp_append_left φ Γ₂ Γ₁ hp)

private lemma foldr_imp_mp_thm (φ ψ : Formula PropVar Ag) :
    ∀ Γ : List (Formula PropVar Ag),
      Provable L ((Γ.foldr Formula.imp (φ.imp ψ)).imp
        ((Γ.foldr Formula.imp φ).imp (Γ.foldr Formula.imp ψ)))
  | [] => provable_id L (φ.imp ψ)
  | θ :: Γ =>
    provable_imp_trans (provable_imp_right (foldr_imp_mp_thm φ ψ Γ))
      (.ax2 θ (Γ.foldr Formula.imp φ) (Γ.foldr Formula.imp ψ))

theorem setProvable_mp {Φ : Set (Formula PropVar Ag)} {φ ψ : Formula PropVar Ag}
    (h1 : SetProvable L Φ (φ.imp ψ)) (h2 : SetProvable L Φ φ) : SetProvable L Φ ψ := by
  rcases h1 with ⟨Γ₁, hΓ₁, hp₁⟩; rcases h2 with ⟨Γ₂, hΓ₂, hp₂⟩
  refine ⟨Γ₁ ++ Γ₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hΓ₁ χ) (hΓ₂ χ), ?_⟩
  exact .mp (.mp (foldr_imp_mp_thm φ ψ (Γ₁ ++ Γ₂))
    (.mp (foldr_imp_append_right_imp (φ.imp ψ) Γ₂ Γ₁) hp₁))
    (foldr_imp_append_left φ Γ₂ Γ₁ hp₂)

/-- Deduction theorem for `SetProvable`. -/
theorem setProvable_insert_iff {Φ : Set (Formula PropVar Ag)} {φ ψ : Formula PropVar Ag} :
    SetProvable L (insert φ Φ) ψ ↔ SetProvable L Φ (φ.imp ψ) := by
  refine ⟨?_, fun hp ↦ setProvable_mp
    (setProvable_weaken (Set.subset_insert φ Φ) hp) (setProvable_mem (Set.mem_insert φ Φ))⟩
  rintro ⟨Γ, hΓ, hp⟩
  revert hp hΓ
  induction Γ generalizing ψ with
  | nil => exact fun _ hp ↦ ⟨[], by simp, .mp (.ax1 ψ φ) hp⟩
  | cons χ Γ ih =>
    intro hΓ hp
    have hΓ' : ∀ θ ∈ Γ, θ ∈ insert φ Φ := fun θ hθ ↦ hΓ θ (List.mem_cons_of_mem χ hθ)
    have hp₁ : Provable L (Γ.foldr Formula.imp (χ.imp ψ)) :=
      .mp (foldr_imp_push χ ψ Γ) hp
    rcases Set.mem_insert_iff.mp (hΓ χ List.mem_cons_self) with hEq | hχΦ
    · subst hEq
      rcases @ih (χ.imp ψ) hΓ' hp₁ with ⟨Γ', hΓ'Φ, hp'⟩
      have hAB : Provable L
          (χ.imp (((χ.imp (χ.imp ψ)).imp χ).imp ((χ.imp (χ.imp ψ)).imp ψ))) :=
        .mp (provable_imp_right (γ := χ) (.ax2 (χ.imp (χ.imp ψ)) χ ψ))
          (provable_imp_swap (provable_id L (χ.imp (χ.imp ψ))))
      have hdup : Provable L ((χ.imp (χ.imp ψ)).imp (χ.imp ψ)) :=
        provable_imp_swap (provable_imp_mp hAB (.ax1 χ (χ.imp (χ.imp ψ))))
      exact ⟨Γ', hΓ'Φ, .mp (foldr_imp_map hdup Γ') hp'⟩
    · rcases @ih (χ.imp ψ) hΓ' hp₁ with ⟨Γ', hΓ'Φ, hp'⟩
      have hp'' : Provable L (Γ'.foldr Formula.imp (χ.imp (φ.imp ψ))) :=
        .mp (foldr_imp_map (provable_imp_swap_imp L φ χ ψ) Γ') hp'
      exact ⟨χ :: Γ', fun θ hθ ↦ (List.mem_cons.mp hθ).elim (· ▸ hχΦ) (hΓ'Φ θ),
        .mp (foldr_imp_pull χ φ ψ Γ') hp''⟩

theorem setProvable_iff_exists_conjList (p₀ : PropVar) {Φ : Set (Formula PropVar Ag)}
    {φ : Formula PropVar Ag} :
    SetProvable L Φ φ ↔
      ∃ Γ : List (Formula PropVar Ag), (∀ χ ∈ Γ, χ ∈ Φ) ∧
        Provable L ((Formula.conjList p₀ Γ).imp φ) := by
  refine ⟨fun ⟨Γ, hΓ, hp⟩ ↦ ⟨Γ, hΓ, (provable_conjList_imp_iff_foldr L p₀ Γ φ).mpr hp⟩,
    fun ⟨Γ, hΓ, hp⟩ ↦ ⟨Γ, hΓ, (provable_conjList_imp_iff_foldr L p₀ Γ φ).mp hp⟩⟩

theorem know_map (a : Ag) {φ ψ : Formula PropVar Ag} (h : Provable L (φ.imp ψ)) :
    Provable L ((Formula.know a φ).imp (Formula.know a ψ)) := .mp (.axK a φ ψ) (.necK a h)

theorem know_congr (a : Ag) {φ ψ : Formula PropVar Ag} (h : Provable L (φ.iff ψ)) :
    Provable L ((Formula.know a φ).iff (Formula.know a ψ)) :=
  provable_iff_intro (know_map a (provable_iff_mp h)) (know_map a (provable_iff_mpr h))

theorem know_dual_neg_mp (a : Ag) (φ : Formula PropVar Ag) :
    Provable L ((Formula.know a (Formula.know a φ).neg).neg.imp φ) :=
  provable_contrapose_inv
    (provable_imp_trans (.axB a φ.neg)
      (provable_imp_trans
        (know_map a (provable_contrapose (know_map a (provable_dni L φ))))
        (provable_dni L (Formula.know a (Formula.know a φ).neg))))

theorem know_conjList (a : Ag) (p₀ : PropVar) (Γ : List (Formula PropVar Ag)) :
    Provable L ((Formula.conjList p₀ (Γ.map (Formula.know a))).imp
      (Formula.know a (Formula.conjList p₀ Γ))) := by
  induction Γ with
  | nil => exact .mp (.ax1 _ _) (.necK a (provable_topOf L p₀))
  | cons χ Γ ih =>
    have hstep : Provable L ((Formula.know a χ).imp ((Formula.know a (Formula.conjList p₀ Γ)).imp
        (Formula.know a (χ.and (Formula.conjList p₀ Γ))))) :=
      provable_imp_trans (know_map a (provable_and_intro L χ (Formula.conjList p₀ Γ)))
        (.axK a (Formula.conjList p₀ Γ) (χ.and (Formula.conjList p₀ Γ)))
    exact provable_imp_mp
      (provable_imp_trans (provable_and_left L _ _) hstep)
      (provable_imp_trans (provable_and_right L _ _) ih)

/-- Necessitation for `D_G`, derived from `necK`, `(D1)`, and `(D2)`. -/
theorem necDist (hD : L.hasD = true) (G : Group Ag) {φ : Formula PropVar Ag}
    (h : Provable L φ) : Provable L (Formula.dist G φ) := by
  obtain ⟨a, ha⟩ := G.exists_mem
  exact .mp (.axD2 hD (Group.singleton_subset_iff.mpr ha) φ)
    (.mp (.axD1_mpr hD a φ) (.necK a h))

theorem dist_map (hD : L.hasD = true) (G : Group Ag) {φ ψ : Formula PropVar Ag}
    (h : Provable L (φ.imp ψ)) : Provable L ((Formula.dist G φ).imp (Formula.dist G ψ)) :=
  .mp (.axKD hD G φ ψ) (necDist hD G h)

theorem dist_dual_neg_mp (hD : L.hasD = true) (G : Group Ag) (φ : Formula PropVar Ag) :
    Provable L ((Formula.dist G (Formula.dist G φ).neg).neg.imp φ) :=
  provable_contrapose_inv
    (provable_imp_trans (.axBD hD G φ.neg)
      (provable_imp_trans
        (dist_map hD G (provable_contrapose (dist_map hD G (provable_dni L φ))))
        (provable_dni L (Formula.dist G (Formula.dist G φ).neg))))

theorem dist_conjList (hD : L.hasD = true) (G : Group Ag) (p₀ : PropVar)
    (Γ : List (Formula PropVar Ag)) :
    Provable L ((Formula.conjList p₀ (Γ.map (Formula.dist G))).imp
      (Formula.dist G (Formula.conjList p₀ Γ))) := by
  induction Γ with
  | nil => exact .mp (.ax1 _ _) (necDist hD G (provable_topOf L p₀))
  | cons χ Γ ih =>
    have hstep : Provable L ((Formula.dist G χ).imp ((Formula.dist G (Formula.conjList p₀ Γ)).imp
        (Formula.dist G (χ.and (Formula.conjList p₀ Γ))))) :=
      provable_imp_trans (dist_map hD G (provable_and_intro L χ (Formula.conjList p₀ Γ)))
        (.axKD hD G (Formula.conjList p₀ Γ) (χ.and (Formula.conjList p₀ Γ)))
    exact provable_imp_mp
      (provable_imp_trans (provable_and_left L _ _) hstep)
      (provable_imp_trans (provable_and_right L _ _) ih)

theorem field_map (hF : L.hasF = true) (G : Group Ag) {φ ψ : Formula PropVar Ag}
    (h : Provable L (φ.imp ψ)) : Provable L ((Formula.field G φ).imp (Formula.field G ψ)) :=
  .mp (.axKF hF G φ ψ) (.necF hF G h)

theorem field_dual_neg_mp (hF : L.hasF = true) (G : Group Ag) (φ : Formula PropVar Ag) :
    Provable L ((Formula.field G (Formula.field G φ).neg).neg.imp φ) :=
  provable_contrapose_inv
    (provable_imp_trans (.axBF hF G φ.neg)
      (provable_imp_trans
        (field_map hF G (provable_contrapose (field_map hF G (provable_dni L φ))))
        (provable_dni L (Formula.field G (Formula.field G φ).neg))))

theorem field_conjList (hF : L.hasF = true) (G : Group Ag) (p₀ : PropVar)
    (Γ : List (Formula PropVar Ag)) :
    Provable L ((Formula.conjList p₀ (Γ.map (Formula.field G))).imp
      (Formula.field G (Formula.conjList p₀ Γ))) := by
  induction Γ with
  | nil => exact .mp (.ax1 _ _) (.necF hF G (provable_topOf L p₀))
  | cons χ Γ ih =>
    have hstep : Provable L ((Formula.field G χ).imp ((Formula.field G (Formula.conjList p₀ Γ)).imp
        (Formula.field G (χ.and (Formula.conjList p₀ Γ))))) :=
      provable_imp_trans (field_map hF G (provable_and_intro L χ (Formula.conjList p₀ Γ)))
        (.axKF hF G (Formula.conjList p₀ Γ) (χ.and (Formula.conjList p₀ Γ)))
    exact provable_imp_mp
      (provable_imp_trans (provable_and_left L _ _) hstep)
      (provable_imp_trans (provable_and_right L _ _) ih)

/-- Consistency of a formula set `Φ` in `L`. -/
def IsConsistent (L : Language) (Φ : Set (Formula PropVar Ag)) : Prop :=
  ¬ ∃ φ : Formula PropVar Ag, SetProvable L Φ φ ∧ SetProvable L Φ φ.neg

/-- Maximal consistency of `Φ` relative to an ambient set `S` of formulas. -/
def IsMaxConsistentIn (L : Language) (S Φ : Set (Formula PropVar Ag)) : Prop :=
  Φ ⊆ S ∧ IsConsistent L Φ ∧
    ∀ Ψ : Set (Formula PropVar Ag), Φ ⊆ Ψ → Ψ ⊆ S → IsConsistent L Ψ → Ψ = Φ

theorem isConsistent_insert_or_neg {Φ : Set (Formula PropVar Ag)} (hcon : IsConsistent L Φ)
    (φ : Formula PropVar Ag) :
    IsConsistent L (insert φ Φ) ∨ IsConsistent L (insert φ.neg Φ) := by
  by_cases h1 : IsConsistent L (insert φ Φ)
  · exact Or.inl h1
  · right; intro ⟨ψ, hψ1, hψ2⟩; apply hcon
    have hbot1 : SetProvable L Φ (φ.imp φ.neg) := by
      rcases Classical.not_not.mp h1 with ⟨χ, hχ1, hχ2⟩
      exact setProvable_insert_iff.mp
        (setProvable_mp (setProvable_mp
          (setProvable_of_provable (provable_exFalso L χ φ.neg)) hχ2) hχ1)
    have hbot2 : SetProvable L Φ (φ.neg.imp φ) :=
      setProvable_insert_iff.mp
        (setProvable_mp (setProvable_mp
          (setProvable_of_provable (provable_exFalso L ψ φ)) hψ2) hψ1)
    have hφ : SetProvable L Φ φ :=
      setProvable_mp (setProvable_of_provable (provable_peirce_neg L φ)) hbot2
    exact ⟨φ, hφ, setProvable_mp hbot1 hφ⟩

theorem IsMaxConsistentIn.mem_of_setProvable {S Φ : Set (Formula PropVar Ag)}
    {φ : Formula PropVar Ag} (hmcs : IsMaxConsistentIn L S Φ) (hφS : φ ∈ S)
    (hp : SetProvable L Φ φ) : φ ∈ Φ := by
  have hcon : IsConsistent L (insert φ Φ) := fun ⟨ψ, hψ1, hψ2⟩ ↦
    hmcs.2.1 ⟨ψ, setProvable_mp (setProvable_insert_iff.mp hψ1) hp,
      setProvable_mp (setProvable_insert_iff.mp hψ2) hp⟩
  exact (hmcs.2.2 (insert φ Φ) (Set.subset_insert φ Φ)
    (Set.insert_subset_iff.mpr ⟨hφS, hmcs.1⟩) hcon) ▸ Set.mem_insert φ Φ

theorem IsMaxConsistentIn.neg_mem_iff {S Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hmcs : IsMaxConsistentIn L S Φ) (hφS : φ ∈ S) (hnegS : φ.neg ∈ S) :
    φ.neg ∈ Φ ↔ φ ∉ Φ := by
  refine ⟨fun hneg hφ ↦ hmcs.2.1 ⟨φ, setProvable_mem hφ, setProvable_mem hneg⟩, fun hnot ↦ ?_⟩
  rcases isConsistent_insert_or_neg hmcs.2.1 φ with h1 | h2
  · exact False.elim (hnot ((hmcs.2.2 (insert φ Φ) (Set.subset_insert φ Φ)
      (Set.insert_subset_iff.mpr ⟨hφS, hmcs.1⟩) h1) ▸ Set.mem_insert φ Φ))
  · exact (hmcs.2.2 (insert φ.neg Φ) (Set.subset_insert φ.neg Φ)
      (Set.insert_subset_iff.mpr ⟨hnegS, hmcs.1⟩) h2) ▸ Set.mem_insert φ.neg Φ

private lemma list_mem_chain_union {α : Type*} {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) : ∀ l : List α, (∀ x ∈ l, x ∈ ⋃₀ c) → ∃ s ∈ c, ∀ x ∈ l, x ∈ s
  | [], _ => let ⟨s, hs⟩ := hne; ⟨s, hs, by simp⟩
  | x :: l, hl => by
    rcases Set.mem_sUnion.mp (hl x List.mem_cons_self) with ⟨s₁, hs₁c, hxs₁⟩
    rcases list_mem_chain_union hc hne l (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) with
      ⟨s₂, hs₂c, hls₂⟩
    by_cases h12 : s₁ ⊆ s₂
    · exact ⟨s₂, hs₂c, fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ h12 hxs₁) (hls₂ y)⟩
    · have h21 : s₂ ⊆ s₁ := (hc.total hs₁c hs₂c).resolve_left h12
      exact ⟨s₁, hs₁c,
        fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ hxs₁) (fun h ↦ h21 (hls₂ y h))⟩

/-- Lindenbaum's Extension Lemma relative to an arbitrary ambient formula set `S`. -/
theorem exists_maxConsistentIn {S Φ : Set (Formula PropVar Ag)} (hsub : Φ ⊆ S)
    (hcon : IsConsistent L Φ) :
    ∃ Ψ : Set (Formula PropVar Ag), Φ ⊆ Ψ ∧ IsMaxConsistentIn L S Ψ := by
  let ℱ : Set (Set (Formula PropVar Ag)) := {Ψ | Φ ⊆ Ψ ∧ Ψ ⊆ S ∧ IsConsistent L Ψ}
  obtain ⟨Ψ, hΦΨ, hmax⟩ := zorn_subset_nonempty ℱ (fun c hcℱ hc hne ↦ by
    refine ⟨⋃₀ c, ⟨?_, Set.sUnion_subset fun s hs ↦ (hcℱ hs).2.1, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s₀, hs₀⟩ := hne; exact Set.Subset.trans (hcℱ hs₀).1 (Set.subset_sUnion_of_mem hs₀)
    · intro ⟨φ, ⟨Γ₁, hΓ₁, hp₁⟩, ⟨Γ₂, hΓ₂, hp₂⟩⟩
      obtain ⟨s, hsc, hsΓ⟩ := list_mem_chain_union hc hne (Γ₁ ++ Γ₂)
        (fun x hx ↦ (List.mem_append.mp hx).elim (hΓ₁ x) (hΓ₂ x))
      exact (hcℱ hsc).2.2 ⟨φ, ⟨Γ₁, fun x hx ↦ hsΓ x (List.mem_append_left Γ₂ hx), hp₁⟩,
        ⟨Γ₂, fun x hx ↦ hsΓ x (List.mem_append_right Γ₁ hx), hp₂⟩⟩) Φ ⟨Set.Subset.rfl, hsub, hcon⟩
  exact ⟨Ψ, hΦΨ, hmax.prop.2.1, hmax.prop.2.2, fun Θ hΨΘ hΘS hΘcon ↦
    (hmax.eq_of_subset ⟨Set.Subset.trans hΦΨ hΨΘ, hΘS, hΘcon⟩ hΨΘ).symm⟩

end ProofTheory

/-! ### Soundness of the Eight Axiomatic Systems (Theorem 3.1) -/

section Soundness

universe u v w w'

variable {PropVar : Type u} {Ag : Type v} {L : Language}

private lemma ruleC2_iter_and {M : SimilarityModel.{u, v, w, w'} PropVar Ag}
    {G : Group Ag} {φ ψ : Formula PropVar Ag}
    (hstep : ∀ s : M.World, M.Satisfies s (φ.imp (Formula.everyone G (φ.and ψ)))) :
    ∀ (n : ℕ) (s : M.World), 0 < n → M.Satisfies s φ →
      M.Satisfies s (Formula.iterEveryone G n (φ.and ψ))
  | 0, _, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, s, _, hs => (M.satisfies_imp s _ _).mp (hstep s) hs
  | n + 2, s, _, hs => by
    rw [Formula.iterEveryone_succ, M.satisfies_everyone_iff_groupStep]
    intro t hst
    have h1 : M.Satisfies s (Formula.everyone G (φ.and ψ)) :=
      (M.satisfies_imp s _ _).mp (hstep s) hs
    have ht : M.Satisfies t φ :=
      ((M.satisfies_and t φ ψ).mp
        ((M.satisfies_everyone_iff_groupStep s G (φ.and ψ)).mp h1 t hst)).1
    exact ruleC2_iter_and hstep (n + 1) t (Nat.succ_pos n) ht

private lemma iterEveryone_and_right {M : SimilarityModel.{u, v, w, w'} PropVar Ag}
    {G : Group Ag} {φ ψ : Formula PropVar Ag} :
    ∀ (n : ℕ) (s : M.World),
      M.Satisfies s (Formula.iterEveryone G n (φ.and ψ)) →
      M.Satisfies s (Formula.iterEveryone G n ψ)
  | 0, s, h => ((M.satisfies_and s φ ψ).mp h).2
  | n + 1, s, h => by
    rw [Formula.iterEveryone_succ, M.satisfies_everyone_iff_groupStep] at h ⊢
    exact fun t hst ↦ iterEveryone_and_right n t (h t hst)

/-- Theorem 3.1 (Soundness): every theorem of `EL Ξ` is valid on weighted similarity models. -/
theorem soundness {φ : Formula PropVar Ag} (hp : Provable L φ) :
    IsValid.{u, v, w, w'} φ := by
  induction hp with
  | ax1 φ ψ => intro M s; simp only [SimilarityModel.satisfies_imp]; exact fun h _ ↦ h
  | ax2 φ ψ χ =>
    intro M s; simp only [SimilarityModel.satisfies_imp]; exact fun h1 h2 h3 ↦ h1 h3 (h2 h3)
  | ax3 φ ψ =>
    intro M s; simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_neg]; tauto
  | mp _ _ ih1 ih2 => intro M s; exact (M.satisfies_imp s _ _).mp (ih1 M s) (ih2 M s)
  | axK a φ ψ => exact valid_know_imp a φ ψ
  | axB a φ => exact valid_know_symm a φ
  | necK a _ ih => intro M s; simp only [SimilarityModel.satisfies_know]; exact fun t _ ↦ ih M t
  | axC1 _ G φ => exact valid_common_unfold G φ
  | ruleC2 _ G _ ih =>
    intro M s; simp only [SimilarityModel.satisfies_imp, SimilarityModel.satisfies_common]
    exact fun hs n hn ↦
      iterEveryone_and_right n s (ruleC2_iter_and (fun x ↦ ih M x) n s hn hs)
  | axKD _ G φ ψ => exact valid_dist_imp G φ ψ
  | axD1_mp _ a φ =>
    intro M s; exact ((M.satisfies_and s _ _).mp (valid_dist_singleton a φ M s)).1
  | axD1_mpr _ a φ =>
    intro M s; exact ((M.satisfies_and s _ _).mp (valid_dist_singleton a φ M s)).2
  | axD2 _ hGH φ => exact valid_dist_mono hGH φ
  | axBD _ G φ => exact valid_dist_symm G φ
  | axKF _ G φ ψ => exact valid_field_imp G φ ψ
  | axF1_mp _ a φ =>
    intro M s; exact ((M.satisfies_and s _ _).mp (valid_field_singleton a φ M s)).1
  | axF1_mpr _ a φ =>
    intro M s; exact ((M.satisfies_and s _ _).mp (valid_field_singleton a φ M s)).2
  | axF2 _ hHG φ => exact valid_field_anti hHG φ
  | axBF _ G φ => exact valid_field_symm G φ
  | necF _ G _ ih =>
    intro M s; simp only [SimilarityModel.satisfies_field]; exact fun t _ ↦ ih M t

/-- Set-level soundness: `Φ ⊢_{EL Ξ} φ` implies `Φ ⊨ φ`. -/
theorem set_soundness {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hp : SetProvable L Φ φ) : SemanticallyEntails.{u, v, w, w'} Φ φ := by
  rcases hp with ⟨Γ, hΓ, hprov⟩; intro M s hs
  have hfold : M.Satisfies s (Γ.foldr Formula.imp φ) := soundness.{u, v, w, w'} hprov M s
  clear hprov
  revert hfold
  induction Γ with
  | nil => exact id
  | cons χ Γ ih =>
    intro hfold
    have hstep : M.Satisfies s (Γ.foldr Formula.imp φ) :=
      (M.satisfies_imp s χ (Γ.foldr Formula.imp φ)).mp hfold (hs χ (hΓ χ List.mem_cons_self))
    exact ih (fun θ hθ ↦ hΓ θ (List.mem_cons_of_mem χ hθ)) hstep

end Soundness

/-! ### Translation $\rho$ from Symmetric Kripke Models to Similarity Models (Section 3.2.1) -/

/-- A multi-agent Kripke model `(W, R, V)` whose accessibility relations `R(a)` are symmetric. -/
structure SymmetricKripkeModel.{u, v, w} (PropVar : Type u) (Ag : Type v) :
    Type (max u v (w + 1)) where
  /-- Carrier set of states/worlds. -/
  World : Type w
  /-- Nonemptiness witness for the set of worlds. -/
  world_nonempty : Nonempty World
  /-- Agent-indexed accessibility relation `R_a`. -/
  rel : Ag → World → World → Prop
  /-- Propositional valuation `V(p) ⊆ World`. -/
  val : PropVar → Set World
  /-- Symmetry of each agent's accessibility relation. -/
  symm : ∀ a : Ag, ∀ s t : World, rel a s t → rel a t s

namespace SymmetricKripkeModel

universe u v w

variable {PropVar : Type u} {Ag : Type v} (N : SymmetricKripkeModel.{u, v, w} PropVar Ag)

/-- Classical Kripke satisfaction `N, s ⊩ φ` for `ELCD`-formulas. -/
def KripkeSatisfies (s : N.World) : Formula PropVar Ag → Prop
  | .var p => s ∈ N.val p
  | .neg ψ => ¬ KripkeSatisfies s ψ
  | .imp ψ χ => KripkeSatisfies s ψ → KripkeSatisfies s χ
  | .know a ψ => ∀ t : N.World, N.rel a s t → KripkeSatisfies t ψ
  | .common G ψ => ∀ n : ℕ, 0 < n → KripkeSatisfies s (Formula.iterEveryone G n ψ)
  | .dist G ψ => ∀ t : N.World, (∀ a ∈ G, N.rel a s t) → KripkeSatisfies t ψ
  | .field _ _ => False
termination_by φ => (φ.commonDepth, φ.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · cases Nat.lt_or_eq_of_le (Nat.le_max_left ψ.commonDepth χ.commonDepth) with
    | inl h => exact Prod.Lex.left _ _ h
    | inr h => rw [h]; exact Prod.Lex.right _ (by simp; omega)
  · cases Nat.lt_or_eq_of_le (Nat.le_max_right ψ.commonDepth χ.commonDepth) with
    | inl h => exact Prod.Lex.left _ _ h
    | inr h => rw [h]; exact Prod.Lex.right _ (by simp; omega)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left; simp
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

@[simp, grind =] theorem kripkeSatisfies_var (s : N.World) (p : PropVar) :
    N.KripkeSatisfies s (.var p) ↔ s ∈ N.val p := by rw [KripkeSatisfies.eq_1]
@[simp, grind =] theorem kripkeSatisfies_neg (s : N.World) (ψ : Formula PropVar Ag) :
    N.KripkeSatisfies s (.neg ψ) ↔ ¬ N.KripkeSatisfies s ψ := by rw [KripkeSatisfies.eq_2]
@[simp, grind =] theorem kripkeSatisfies_imp (s : N.World) (ψ χ : Formula PropVar Ag) :
    N.KripkeSatisfies s (.imp ψ χ) ↔ (N.KripkeSatisfies s ψ → N.KripkeSatisfies s χ) := by
  rw [KripkeSatisfies.eq_3]
@[simp, grind =] theorem kripkeSatisfies_know (s : N.World) (a : Ag) (ψ : Formula PropVar Ag) :
    N.KripkeSatisfies s (.know a ψ) ↔ ∀ t : N.World, N.rel a s t → N.KripkeSatisfies t ψ := by
  rw [KripkeSatisfies.eq_4]
@[simp, grind =] theorem kripkeSatisfies_common (s : N.World) (G : Group Ag)
    (ψ : Formula PropVar Ag) :
    N.KripkeSatisfies s (.common G ψ) ↔
      ∀ n : ℕ, 0 < n → N.KripkeSatisfies s (Formula.iterEveryone G n ψ) := by
  rw [KripkeSatisfies.eq_5]
@[simp, grind =] theorem kripkeSatisfies_dist (s : N.World) (G : Group Ag)
    (ψ : Formula PropVar Ag) :
    N.KripkeSatisfies s (.dist G ψ) ↔
      ∀ t : N.World, (∀ a ∈ G, N.rel a s t) → N.KripkeSatisfies t ψ := by
  rw [KripkeSatisfies.eq_6]

/-- Definition 3.2: translation `N^ρ` of a symmetric Kripke model `N`
with ability set `Option Ag` (`Ag ∪ {b}` with `none` as the fresh ability `b`). -/
def toSimilarityModel : SimilarityModel.{u, v, w, v} PropVar Ag where
  World := N.World
  world_nonempty := N.world_nonempty
  Ability := Option Ag
  edge s t := {x : Option Ag | ∃ a : Ag, x = some a ∧ N.rel a s t}
  cap a := {some a}
  val s := {p : PropVar | s ∈ N.val p}
  positivity s t h := by
    have hnone : (none : Option Ag) ∈ {x : Option Ag | ∃ a : Ag, x = some a ∧ N.rel a s t} :=
      h.symm ▸ trivial
    rcases hnone with ⟨a, ha, _⟩; cases ha
  symm s t := by
    ext x; exact exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨N.symm a s t, N.symm a t s⟩

private lemma kripkeSatisfies_iff_aux :
    ∀ (m : ℕ) (φ : Formula PropVar Ag), φ.commonDepth ≤ m → φ.inLanguage langELCD = true →
      ∀ s : N.World, N.KripkeSatisfies s φ ↔ N.toSimilarityModel.Satisfies s φ := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro φ hm hlang; induction φ with
    | var p =>
      intro s
      rw [kripkeSatisfies_var, SimilarityModel.satisfies_var N.toSimilarityModel s p]
      rfl
    | neg ψ ih =>
      intro s
      rw [kripkeSatisfies_neg, SimilarityModel.satisfies_neg N.toSimilarityModel s ψ,
        ih hm hlang s]
    | imp ψ χ ihψ ihχ =>
      intro s; simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hlang
      rw [kripkeSatisfies_imp, SimilarityModel.satisfies_imp N.toSimilarityModel s ψ χ,
        ihψ (le_trans (Nat.le_max_left _ _) hm) hlang.1 s,
        ihχ (le_trans (Nat.le_max_right _ _) hm) hlang.2 s]
    | know a ψ ih =>
      intro s
      rw [kripkeSatisfies_know, SimilarityModel.satisfies_know N.toSimilarityModel s a ψ]
      refine forall_congr' fun t ↦ imp_congr ?_ (ih hm hlang t)
      simp only [toSimilarityModel]
      exact ⟨fun h _ hx ↦ by rcases hx with rfl; exact ⟨a, rfl, h⟩,
        fun h ↦ by rcases h (Set.mem_singleton (some a)) with ⟨b, hb, hrel⟩; cases hb; exact hrel⟩
    | common G ψ _ =>
      intro s
      rw [kripkeSatisfies_common, SimilarityModel.satisfies_common N.toSimilarityModel s G ψ]
      simp only [Formula.inLanguage_common, Bool.and_eq_true] at hlang
      refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
      exact ihm ψ.commonDepth (by simp at hm; omega) (Formula.iterEveryone G n ψ) (by simp)
        (by simp [hlang.2]) s
    | dist G ψ ih =>
      intro s
      rw [kripkeSatisfies_dist, SimilarityModel.satisfies_dist N.toSimilarityModel s G ψ]
      simp only [Formula.inLanguage_dist, Bool.and_eq_true] at hlang
      refine forall_congr' fun t ↦ imp_congr ?_ (ih hm hlang.2 t)
      simp only [SimilarityModel.distCap_def, toSimilarityModel]
      refine ⟨fun h x hx ↦ ?_, fun h b hbG ↦ ?_⟩
      · rcases Set.mem_iUnion₂.mp hx with ⟨b, hbG, hxb⟩
        cases hxb; exact ⟨b, rfl, h b hbG⟩
      · rcases h (Set.mem_iUnion₂.mpr ⟨b, hbG, Set.mem_singleton (some b)⟩) with ⟨c, hc, hrel⟩
        cases hc; exact hrel
    | field _ _ => simp at hlang

/-- Lemma 3.3(2): truth preservation of `·^ρ` on `ELCD`-formulas. -/
theorem kripkeSatisfies_iff_toSimilarityModel (s : N.World) {φ : Formula PropVar Ag}
    (hlang : φ.inLanguage langELCD = true) :
    N.KripkeSatisfies s φ ↔ N.toSimilarityModel.Satisfies s φ :=
  kripkeSatisfies_iff_aux N φ.commonDepth φ le_rfl hlang s

end SymmetricKripkeModel

private lemma formula_nonempty_propVar {PropVar Ag : Type*} :
    Formula PropVar Ag → Nonempty PropVar
  | .var p => ⟨p⟩
  | .neg ψ | .know _ ψ | .common _ ψ | .dist _ ψ | .field _ ψ => formula_nonempty_propVar ψ
  | .imp ψ _ => formula_nonempty_propVar ψ

section CompletenessViaTranslation

universe u v w w'

variable {PropVar : Type u} {Ag : Type v}

private abbrev CanonicalWorldEL (PropVar : Type u) (Ag : Type v) : Type (max u v) :=
  {Γ : Set (Formula PropVar Ag) // IsMaxConsistentIn langEL {φ | φ.inLanguage langEL = true} Γ}

private def canonicalKripkeKB (w₀ : CanonicalWorldEL PropVar Ag) :
    SymmetricKripkeModel.{u, v, max u v} PropVar Ag where
  World := CanonicalWorldEL PropVar Ag
  world_nonempty := ⟨w₀⟩
  rel a Γ₁ Γ₂ := ∀ χ : Formula PropVar Ag, Formula.know a χ ∈ Γ₁.1 → χ ∈ Γ₂.1
  val p := {Γ | Formula.var p ∈ Γ.1}
  symm a Γ₁ Γ₂ hrel χ hχ := by
    have hlang : (Formula.know a χ).inLanguage langEL = true := Γ₂.2.1 hχ
    by_contra hnot
    have hneg1 : χ.neg ∈ Γ₁.1 := (Γ₁.2.neg_mem_iff (φ := χ) hlang hlang).mpr hnot
    have hb : Provable langEL (χ.neg.imp (Formula.know a (Formula.know a χ.neg.neg).neg)) :=
      .axB a χ.neg
    have hstep : Provable langEL ((Formula.know a (Formula.know a χ.neg.neg).neg).imp
        (Formula.know a (Formula.know a χ).neg)) :=
      know_map a (provable_contrapose (know_map a (provable_dni langEL χ)))
    have hkn : (Formula.know a (Formula.know a χ).neg) ∈ Γ₁.1 :=
      Γ₁.2.mem_of_setProvable hlang
        (setProvable_mp (setProvable_of_provable (provable_imp_trans hb hstep))
          (setProvable_mem hneg1))
    exact Γ₂.2.2.1 ⟨Formula.know a χ, setProvable_mem hχ, setProvable_mem (hrel _ hkn)⟩

private lemma kripke_truth_lemma_KB (w₀ : CanonicalWorldEL PropVar Ag)
    (Γ : (canonicalKripkeKB w₀).World) {φ : Formula PropVar Ag}
    (hlang : φ.inLanguage langEL = true) :
    (canonicalKripkeKB w₀).KripkeSatisfies Γ φ ↔ φ ∈ Γ.1 := by
  induction φ generalizing Γ with
  | var p => rw [SymmetricKripkeModel.kripkeSatisfies_var]; rfl
  | neg ψ ih =>
    rw [SymmetricKripkeModel.kripkeSatisfies_neg, ih Γ hlang]
    exact (Γ.2.neg_mem_iff (φ := ψ) (by simpa using hlang) hlang).symm
  | imp ψ χ ihψ ihχ =>
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hlang
    rw [SymmetricKripkeModel.kripkeSatisfies_imp, ihψ Γ hlang.1, ihχ Γ hlang.2]
    refine ⟨fun himp ↦ ?_, fun himp hψ ↦ ?_⟩
    · by_cases hψ : ψ ∈ Γ.1
      · exact Γ.2.mem_of_setProvable (by simp [hlang])
          (setProvable_insert_iff.mp (setProvable_weaken (Set.subset_insert _ _)
            (setProvable_mem (himp hψ))))
      · exact Γ.2.mem_of_setProvable (by simp [hlang])
          (setProvable_mp (setProvable_of_provable (provable_exFalso langEL ψ χ))
            (setProvable_mem ((Γ.2.neg_mem_iff (φ := ψ) hlang.1 hlang.1).mpr hψ)))
    · exact Γ.2.mem_of_setProvable hlang.2
        (setProvable_mp (setProvable_mem himp) (setProvable_mem hψ))
  | know a ψ ih =>
    rw [SymmetricKripkeModel.kripkeSatisfies_know]
    refine ⟨fun hall ↦ ?_, fun hk Δ hrel ↦ (ih Δ hlang).mpr (hrel ψ hk)⟩
    by_contra hnot
    obtain ⟨p₀⟩ := formula_nonempty_propVar ψ
    let S₀ : Set (Formula PropVar Ag) := insert ψ.neg {χ | Formula.know a χ ∈ Γ.1}
    have hS₀sub : S₀ ⊆ {θ | θ.inLanguage langEL = true} := by
      intro θ hθ; rcases Set.mem_insert_iff.mp hθ with rfl | hχ
      · exact hlang
      · have hχ' : Formula.know a θ ∈ Γ.1 := hχ; exact by simpa using Γ.2.1 hχ'
    have hS₀con : IsConsistent langEL S₀ := by
      intro ⟨α, hα1, hα2⟩
      have hbot : SetProvable langEL S₀ ψ :=
        setProvable_mp (setProvable_mp
          (setProvable_of_provable (provable_exFalso langEL α ψ)) hα2) hα1
      rcases (setProvable_iff_exists_conjList p₀).mp hbot with ⟨L₀, hL₀, hpL₀⟩
      have hconj : ∃ M₀ : List (Formula PropVar Ag),
          (∀ χ ∈ M₀, Formula.know a χ ∈ Γ.1) ∧
          Provable langEL ((Formula.conjList p₀ (M₀.map (Formula.know a))).imp
            (Formula.know a ψ)) := by
        have hM₀ : ∀ L : List (Formula PropVar Ag), (∀ θ ∈ L, θ ∈ S₀) →
            ∃ M₀ : List (Formula PropVar Ag),
              (∀ χ ∈ M₀, Formula.know a χ ∈ Γ.1) ∧
              Provable langEL
                ((Formula.conjList p₀ M₀).imp (ψ.neg.imp (Formula.conjList p₀ L))) := by
          intro L; induction L with
          | nil => exact fun _ ↦ ⟨[], by simp, .ax1 (Formula.topOf p₀) ψ.neg⟩
          | cons θ L ihL =>
            intro hL
            rcases ihL (fun η hη ↦ hL η (List.mem_cons_of_mem θ hη)) with ⟨M₀, hM₀, hpM₀⟩
            rcases Set.mem_insert_iff.mp (hL θ List.mem_cons_self) with rfl | hθk
            · refine ⟨M₀, hM₀, ?_⟩
              have hid : Provable langEL
                  ((Formula.conjList p₀ M₀).imp (ψ.neg.imp ψ.neg)) :=
                .mp (.ax1 _ _) (provable_id langEL ψ.neg)
              exact provable_imp_mp
                (provable_imp_trans hid (provable_imp_and_pair langEL ψ.neg ψ.neg _)) hpM₀
            · refine ⟨θ :: M₀, fun η hη ↦ (List.mem_cons.mp hη).elim (· ▸ hθk) (hM₀ η), ?_⟩
              have hleft : Provable langEL
                  ((Formula.conjList p₀ (θ :: M₀)).imp (ψ.neg.imp θ)) :=
                provable_imp_trans (provable_and_left langEL θ (Formula.conjList p₀ M₀))
                  (.ax1 θ ψ.neg)
              have hright : Provable langEL
                  ((Formula.conjList p₀ (θ :: M₀)).imp (ψ.neg.imp (Formula.conjList p₀ L))) :=
                provable_imp_trans (provable_and_right langEL θ (Formula.conjList p₀ M₀)) hpM₀
              exact provable_imp_mp
                (provable_imp_trans hleft (provable_imp_and_pair langEL ψ.neg θ _)) hright
        rcases hM₀ L₀ hL₀ with ⟨M₀, hM₀, hpM₀⟩
        have hlift : Provable langEL (((Formula.conjList p₀ L₀).imp ψ).imp
            (ψ.neg.imp ((Formula.conjList p₀ L₀).imp ψ))) :=
          .ax1 ((Formula.conjList p₀ L₀).imp ψ) ψ.neg
        have hpMψ : Provable langEL ((Formula.conjList p₀ M₀).imp ψ) :=
          provable_imp_trans
            (.mp
              (provable_imp_right (γ := Formula.conjList p₀ M₀)
                (.mp (.ax2 ψ.neg (Formula.conjList p₀ L₀) ψ) (.mp hlift hpL₀))) hpM₀)
            (provable_peirce_neg langEL ψ)
        exact ⟨M₀, hM₀, provable_imp_trans (know_conjList a p₀ M₀) (know_map a hpMψ)⟩
      rcases hconj with ⟨M₀, hM₀, hkM₀⟩
      exact hnot (Γ.2.mem_of_setProvable hlang ⟨M₀.map (Formula.know a), fun η hη ↦ by
        rcases List.mem_map.mp hη with ⟨χ, hχ, rfl⟩; exact hM₀ χ hχ,
        (provable_conjList_imp_iff_foldr langEL p₀ _ _).mp hkM₀⟩)
    obtain ⟨Δ, hS₀Δ, hΔmcs⟩ := exists_maxConsistentIn hS₀sub hS₀con
    let Ψ : (canonicalKripkeKB w₀).World := ⟨Δ, hΔmcs⟩
    have hrel : (canonicalKripkeKB w₀).rel a Γ Ψ := fun χ hχ ↦ hS₀Δ (Or.inr hχ)
    exact hΔmcs.2.1 ⟨ψ, setProvable_mem ((ih ⟨Δ, hΔmcs⟩ hlang).mp (hall ⟨Δ, hΔmcs⟩ hrel)),
      setProvable_mem (hS₀Δ (Or.inl rfl))⟩
  | common _ _ => simp at hlang
  | dist _ _ => simp at hlang
  | field _ _ => simp at hlang

private lemma consistent_insert_neg_of_not_setProvable {Φ : Set (Formula PropVar Ag)}
    {φ : Formula PropVar Ag} (hnot : ¬ SetProvable langEL Φ φ) :
    IsConsistent langEL (insert φ.neg Φ) := by
  intro ⟨ψ, hψ1, hψ2⟩
  have hneg_imp : SetProvable langEL Φ (φ.neg.imp φ) :=
    setProvable_insert_iff.mp
      (setProvable_mp (setProvable_mp
        (setProvable_of_provable (provable_exFalso langEL ψ φ)) hψ2) hψ1)
  exact hnot (setProvable_mp (setProvable_of_provable (provable_peirce_neg langEL φ)) hneg_imp)

/-- Strong completeness of **KB** for symmetric Kripke models. -/
theorem kripke_strong_completeness_KB {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hΦ : ∀ ψ ∈ Φ, ψ.inLanguage langEL = true) (hφ : φ.inLanguage langEL = true)
    (hent : ∀ (N : SymmetricKripkeModel.{u, v, max u v} PropVar Ag) (s : N.World),
      (∀ ψ ∈ Φ, N.KripkeSatisfies s ψ) → N.KripkeSatisfies s φ) :
    SetProvable langEL Φ φ := by
  by_contra hnot
  have hsub : insert φ.neg Φ ⊆ {θ | θ.inLanguage langEL = true} := by
    intro θ hθ; rcases Set.mem_insert_iff.mp hθ with rfl | hψ
    · simpa using hφ
    · exact hΦ θ hψ
  obtain ⟨Δ, hΔsub, hΔmcs⟩ := exists_maxConsistentIn hsub
    (consistent_insert_neg_of_not_setProvable hnot)
  let w₀ : CanonicalWorldEL PropVar Ag := ⟨Δ, hΔmcs⟩
  have hsatΦ : ∀ ψ ∈ Φ, (canonicalKripkeKB w₀).KripkeSatisfies w₀ ψ := fun ψ hψ ↦
    (kripke_truth_lemma_KB w₀ w₀ (hΦ ψ hψ)).mpr (hΔsub (Set.mem_insert_of_mem φ.neg hψ))
  exact hΔmcs.2.1 ⟨φ, setProvable_mem ((kripke_truth_lemma_KB w₀ w₀ hφ).mp
    (hent (canonicalKripkeKB w₀) w₀ hsatΦ)), setProvable_mem (hΔsub (Set.mem_insert φ.neg Φ))⟩

/-- Theorem 3.4: strong completeness of `EL` via translation `ρ`. -/
theorem strong_completeness_EL_via_translation {Φ : Set (Formula PropVar Ag)}
    {φ : Formula PropVar Ag}
    (hΦ : ∀ ψ ∈ Φ, ψ.inLanguage langEL = true) (hφ : φ.inLanguage langEL = true)
    (hent : SemanticallyEntails.{u, v, max u v, v} Φ φ) :
    SetProvable langEL Φ φ := by
  refine kripke_strong_completeness_KB hΦ hφ fun N s hsat ↦ ?_
  have hsim : N.toSimilarityModel.SatisfiesSet s Φ := fun ψ hψ ↦
    (N.kripkeSatisfies_iff_toSimilarityModel s
      (Formula.inLanguage_mono (langEL_le langELCD) (hΦ ψ hψ))).mp (hsat ψ hψ)
  exact (N.kripkeSatisfies_iff_toSimilarityModel s
    (Formula.inLanguage_mono (langEL_le langELCD) hφ)).mpr
      (hent N.toSimilarityModel s hsim)

end CompletenessViaTranslation

/-! ### Canonical Model Method for $\mathbf{EL}$ (Section 3.2.2 & Appendix C) -/

section CanonicalModelEL

universe u v

variable {PropVar : Type u} {Ag : Type v}

/-- Definition 3.5: canonical weighted similarity model for `EL`. -/
noncomputable def canonicalModelEL
    (w₀ : {Γ : Set (Formula PropVar Ag) //
      IsMaxConsistentIn langEL {φ | φ.inLanguage langEL = true} Γ}) :
    SimilarityModel.{u, v, max u v, v} PropVar Ag where
  World := {Γ : Set (Formula PropVar Ag) //
    IsMaxConsistentIn langEL {φ | φ.inLanguage langEL = true} Γ}
  world_nonempty := ⟨w₀⟩
  Ability := Set Ag
  cap a := {G : Set Ag | a ∈ G}
  edge Φ Ψ := by
    classical
    exact ⋃ a : Ag,
      if (∀ χ, Formula.know a χ ∈ Φ.1 → χ ∈ Ψ.1) ∧
          (∀ χ, Formula.know a χ ∈ Ψ.1 → χ ∈ Φ.1) then
        {G : Set Ag | a ∈ G}
      else ∅
  val Φ := {p : PropVar | Formula.var p ∈ Φ.1}
  positivity Φ Ψ h := by
    classical
    have hemp : (∅ : Set Ag) ∈ (⋃ a : Ag,
        if (∀ χ, Formula.know a χ ∈ Φ.1 → χ ∈ Ψ.1) ∧
            (∀ χ, Formula.know a χ ∈ Ψ.1 → χ ∈ Φ.1) then
      {G : Set Ag | a ∈ G}
    else ∅) := h.symm ▸ trivial
    rcases Set.mem_iUnion.mp hemp with ⟨a, ha⟩
    split_ifs at ha
    · exact False.elim ha
    · exact False.elim ha
  symm Φ Ψ := by
    ext G; simp only [Set.mem_iUnion]
    exact exists_congr fun a ↦ by simp [and_comm]

/-- Lemma C.2: Truth Lemma for the canonical model of `EL`. -/
theorem truth_lemma_EL
    (w₀ : {Γ : Set (Formula PropVar Ag) //
      IsMaxConsistentIn langEL {φ | φ.inLanguage langEL = true} Γ})
    (Γ : (canonicalModelEL w₀).World) {φ : Formula PropVar Ag}
    (hlang : φ.inLanguage langEL = true) :
    (canonicalModelEL w₀).Satisfies Γ φ ↔ φ ∈ Γ.1 := by
  classical
  induction φ generalizing Γ with
  | var p => rw [SimilarityModel.satisfies_var]; rfl
  | neg ψ ih =>
    rw [SimilarityModel.satisfies_neg, ih Γ hlang]
    exact (Γ.2.neg_mem_iff (φ := ψ) (by simpa using hlang) hlang).symm
  | imp ψ χ ihψ ihχ =>
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hlang
    rw [SimilarityModel.satisfies_imp, ihψ Γ hlang.1, ihχ Γ hlang.2]
    refine ⟨fun himp ↦ ?_, fun himp hψ ↦ ?_⟩
    · by_cases hψ : ψ ∈ Γ.1
      · exact Γ.2.mem_of_setProvable (by simp [hlang])
          (setProvable_insert_iff.mp (setProvable_weaken (Set.subset_insert _ _)
            (setProvable_mem (himp hψ))))
      · exact Γ.2.mem_of_setProvable (by simp [hlang])
          (setProvable_mp (setProvable_of_provable (provable_exFalso langEL ψ χ))
            (setProvable_mem ((Γ.2.neg_mem_iff (φ := ψ) hlang.1 hlang.1).mpr hψ)))
    · exact Γ.2.mem_of_setProvable hlang.2
        (setProvable_mp (setProvable_mem himp) (setProvable_mem hψ))
  | know a ψ ih =>
    rw [SimilarityModel.satisfies_know]
    refine ⟨fun hall ↦ ?_, fun hk Δ hcap ↦ ?_⟩
    · by_contra hnot
      obtain ⟨p₀⟩ := formula_nonempty_propVar ψ
      let S₀ : Set (Formula PropVar Ag) :=
        insert ψ.neg ({χ | Formula.know a χ ∈ Γ.1} ∪
          {(Formula.know a χ.neg).neg | χ ∈ Γ.1})
      have hS₀sub : S₀ ⊆ {θ | θ.inLanguage langEL = true} := by
        intro θ hθ; rcases Set.mem_insert_iff.mp hθ with rfl | hrest
        · exact hlang
        · rcases hrest with hχ | ⟨χ, hχ, rfl⟩
          · have hχ' : Formula.know a θ ∈ Γ.1 := hχ; exact by simpa using Γ.2.1 hχ'
          · exact by simpa using Γ.2.1 hχ
      have hS₀con : IsConsistent langEL S₀ := by
        intro ⟨α, hα1, hα2⟩
        have hbot : SetProvable langEL S₀ ψ :=
          setProvable_mp (setProvable_mp
            (setProvable_of_provable (provable_exFalso langEL α ψ)) hα2) hα1
        rcases (setProvable_iff_exists_conjList p₀).mp hbot with ⟨L₀, hL₀, hpL₀⟩
        have hex : ∀ θ ∈ L₀, θ = ψ.neg ∨
            ∃ η ∈ Γ.1, Provable langEL ((Formula.know a η.neg).neg.imp θ) := by
          intro θ hθ; rcases Set.mem_insert_iff.mp (hL₀ θ hθ) with rfl | hrest
          · exact Or.inl rfl
          · rcases hrest with hχ | ⟨χ, hχ, rfl⟩
            · have hχ' : Formula.know a θ ∈ Γ.1 := hχ
              exact Or.inr ⟨Formula.know a θ, hχ', know_dual_neg_mp a θ⟩
            · exact Or.inr ⟨χ, hχ, provable_id langEL _⟩
        have hM₀ : ∀ L : List (Formula PropVar Ag),
            (∀ θ ∈ L, θ = ψ.neg ∨
              ∃ η ∈ Γ.1, Provable langEL ((Formula.know a η.neg).neg.imp θ)) →
            ∃ M₀ : List (Formula PropVar Ag), (∀ η ∈ M₀, η ∈ Γ.1) ∧
              Provable langEL
                ((Formula.conjList p₀ (M₀.map fun η ↦ (Formula.know a η.neg).neg)).imp
                  (ψ.neg.imp (Formula.conjList p₀ L))) := by
          intro L; induction L with
          | nil => exact fun _ ↦ ⟨[], by simp, .ax1 (Formula.topOf p₀) ψ.neg⟩
          | cons θ L ihL =>
            intro hexL
            rcases ihL (fun η hη ↦ hexL η (List.mem_cons_of_mem θ hη)) with ⟨M₀, hM₀, hpM₀⟩
            rcases hexL θ List.mem_cons_self with rfl | ⟨η, hηΓ, hηθ⟩
            · refine ⟨M₀, hM₀, ?_⟩
              have hid : Provable langEL
                  ((Formula.conjList p₀ (M₀.map fun ξ ↦ (Formula.know a ξ.neg).neg)).imp
                    (ψ.neg.imp ψ.neg)) :=
                .mp (.ax1 _ _) (provable_id langEL ψ.neg)
              exact provable_imp_mp
                (provable_imp_trans hid (provable_imp_and_pair langEL ψ.neg ψ.neg _)) hpM₀
            · refine ⟨η :: M₀, fun ξ hξ ↦ (List.mem_cons.mp hξ).elim (· ▸ hηΓ) (hM₀ ξ), ?_⟩
              have hleft : Provable langEL
                  ((Formula.conjList p₀ ((η :: M₀).map fun ξ ↦ (Formula.know a ξ.neg).neg)).imp
                    (ψ.neg.imp θ)) :=
                provable_imp_trans
                  (provable_imp_trans (provable_and_left langEL _ _) hηθ) (.ax1 θ ψ.neg)
              have hright : Provable langEL
                  ((Formula.conjList p₀ ((η :: M₀).map fun ξ ↦ (Formula.know a ξ.neg).neg)).imp
                    (ψ.neg.imp (Formula.conjList p₀ L))) :=
                provable_imp_trans (provable_and_right langEL _ _) hpM₀
              exact provable_imp_mp
                (provable_imp_trans hleft (provable_imp_and_pair langEL ψ.neg θ _)) hright
        rcases hM₀ L₀ hex with ⟨M₀, hM₀, hpM₀⟩
        have hlift : Provable langEL (((Formula.conjList p₀ L₀).imp ψ).imp
            (ψ.neg.imp ((Formula.conjList p₀ L₀).imp ψ))) :=
          .ax1 ((Formula.conjList p₀ L₀).imp ψ) ψ.neg
        have hpMψ : Provable langEL
            ((Formula.conjList p₀ (M₀.map fun η ↦ (Formula.know a η.neg).neg)).imp ψ) :=
          provable_imp_trans
            (.mp
              (provable_imp_right
                (γ := Formula.conjList p₀ (M₀.map fun η ↦ (Formula.know a η.neg).neg))
                (.mp (.ax2 ψ.neg (Formula.conjList p₀ L₀) ψ) (.mp hlift hpL₀))) hpM₀)
            (provable_peirce_neg langEL ψ)
        have hk1 : Provable langEL
            ((Formula.conjList p₀ (M₀.map fun η ↦ Formula.know a (Formula.know a η.neg).neg)).imp
              (Formula.know a ψ)) := by
          have hm : M₀.map (fun η ↦ Formula.know a (Formula.know a η.neg).neg) =
              (M₀.map fun η ↦ (Formula.know a η.neg).neg).map (Formula.know a) := by
            simp [Function.comp_def]
          rw [hm]
          exact provable_imp_trans (know_conjList a p₀ _) (know_map a hpMψ)
        have hk0 : Provable langEL
            ((Formula.conjList p₀ M₀).imp
              (Formula.conjList p₀
                (M₀.map fun η ↦ Formula.know a (Formula.know a η.neg).neg))) := by
          refine provable_conjList_intro fun ξ hξ ↦ ?_
          rcases List.mem_map.mp hξ with ⟨η, hη, rfl⟩
          exact provable_imp_trans (provable_conjList_mem hη) (.axB a η)
        exact hnot (Γ.2.mem_of_setProvable hlang
          ((setProvable_iff_exists_conjList p₀).mpr ⟨M₀, hM₀, provable_imp_trans hk0 hk1⟩))
      obtain ⟨Δ, hS₀Δ, hΔmcs⟩ := exists_maxConsistentIn hS₀sub hS₀con
      let Ψ : (canonicalModelEL w₀).World := ⟨Δ, hΔmcs⟩
      have hcap : (canonicalModelEL w₀).cap a ⊆ (canonicalModelEL w₀).edge Γ Ψ := by
        intro G hG; dsimp only [canonicalModelEL] at hG ⊢
        refine Set.mem_iUnion.mpr ⟨a, ?_⟩
        split_ifs with hcond
        · exact hG
        · refine False.elim (hcond ⟨fun χ hχ ↦ hS₀Δ (Or.inr (Or.inl hχ)), fun χ hχ ↦ ?_⟩)
          have hχlang : χ.inLanguage langEL = true := by simpa using hΔmcs.1 hχ
          by_contra hχΓ
          have hnegΔ : (Formula.know a χ.neg.neg).neg ∈ Δ :=
            hS₀Δ (Or.inr (Or.inr ⟨χ.neg, (Γ.2.neg_mem_iff (φ := χ) hχlang hχlang).mpr hχΓ, rfl⟩))
          have hposΔ : SetProvable langEL Δ (Formula.know a χ.neg.neg) :=
            setProvable_mp
              (setProvable_of_provable (know_map a (provable_dni langEL χ)))
              (setProvable_mem hχ)
          exact hΔmcs.2.1 ⟨Formula.know a χ.neg.neg, hposΔ, setProvable_mem hnegΔ⟩
      have hψΔ : ψ ∉ Δ := fun hψ ↦
        hΔmcs.2.1 ⟨ψ, setProvable_mem hψ, setProvable_mem (hS₀Δ (Or.inl rfl))⟩
      exact hψΔ ((ih Ψ hlang).mp (hall Ψ hcap))
    · have ha : ({a} : Set Ag) ∈ (canonicalModelEL w₀).edge Γ Δ :=
        hcap (show ({a} : Set Ag) ∈ {G : Set Ag | a ∈ G} from Set.mem_singleton a)
      dsimp only [canonicalModelEL] at ha
      rcases Set.mem_iUnion.mp ha with ⟨b, hb⟩
      split_ifs at hb with hcond
      · have hba : b = a := hb
        subst hba
        exact (ih Δ hlang).mpr (hcond.1 ψ hk)
      · exact False.elim hb
  | common _ _ => simp at hlang
  | dist _ _ => simp at hlang
  | field _ _ => simp at hlang

/-- Theorem C.3: direct strong completeness of `EL` via the canonical model method. -/
theorem strong_completeness_EL_direct {Φ : Set (Formula PropVar Ag)}
    {φ : Formula PropVar Ag}
    (hΦ : ∀ ψ ∈ Φ, ψ.inLanguage langEL = true) (hφ : φ.inLanguage langEL = true)
    (hent : SemanticallyEntails.{u, v, max u v, v} Φ φ) :
    SetProvable langEL Φ φ := by
  by_contra hnot
  have hsub : insert φ.neg Φ ⊆ {θ | θ.inLanguage langEL = true} := by
    intro θ hθ; rcases Set.mem_insert_iff.mp hθ with rfl | hψ
    · simpa using hφ
    · exact hΦ θ hψ
  obtain ⟨Δ, hΔsub, hΔmcs⟩ := exists_maxConsistentIn hsub
    (consistent_insert_neg_of_not_setProvable hnot)
  let w₀ : (canonicalModelEL (PropVar := PropVar) (Ag := Ag) ⟨Δ, hΔmcs⟩).World := ⟨Δ, hΔmcs⟩
  have hsatΦ : (canonicalModelEL w₀).SatisfiesSet w₀ Φ := fun ψ hψ ↦
    (truth_lemma_EL w₀ w₀ (hΦ ψ hψ)).mpr (hΔsub (Set.mem_insert_of_mem φ.neg hψ))
  have hsatφ : (canonicalModelEL w₀).Satisfies w₀ φ := hent (canonicalModelEL w₀) w₀ hsatΦ
  exact hΔmcs.2.1 ⟨φ, setProvable_mem ((truth_lemma_EL w₀ w₀ hφ).mp hsatφ),
    setProvable_mem (hΔsub (Set.mem_insert φ.neg Φ))⟩

end CanonicalModelEL

end Papers.arxiv_2407_00687
