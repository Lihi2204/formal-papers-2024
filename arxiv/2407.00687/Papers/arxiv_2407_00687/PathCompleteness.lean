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

public import Papers.arxiv_2407_00687.Axiomatization

/-!
# Path-Based Standard Models and Completeness for $\mathbf{ELD}$, $\mathbf{ELF}$, $\mathbf{ELDF}$

Tree-like path-based standard models, Truth Lemmas, and strong completeness theorems for
multi-agent epistemic logics with distributed knowledge ($\mathbf{ELD}$), field knowledge
($\mathbf{ELF}$), and both distributed and field knowledge ($\mathbf{ELDF}$).

## Main declarations

* `Papers.arxiv_2407_00687.CanonicalPathELD`, `Papers.arxiv_2407_00687.CanonicalPathELD.tail`,
  `Papers.arxiv_2407_00687.CanonicalPathELD.extend`, `Papers.arxiv_2407_00687.standardModelELD`,
  `Papers.arxiv_2407_00687.truth_lemma_ELD`,
  `Papers.arxiv_2407_00687.strong_completeness_ELD`: canonical paths, standard weighted
  similarity model, Truth Lemma, and strong completeness for $\mathbf{ELD}$ (Definitions 3.6--3.7,
  Lemmas 3.8--3.9, Theorem 3.10).
* `Papers.arxiv_2407_00687.CanonicalPathELF`, `Papers.arxiv_2407_00687.CanonicalPathELF.tail`,
  `Papers.arxiv_2407_00687.CanonicalPathELF.extend`, `Papers.arxiv_2407_00687.standardModelELF`,
  `Papers.arxiv_2407_00687.truth_lemma_ELF`,
  `Papers.arxiv_2407_00687.strong_completeness_ELF`: canonical paths, standard weighted
  similarity model, Truth Lemma, and strong completeness for $\mathbf{ELF}$ (Section 3.2.3,
  Theorem 3.11).
* `Papers.arxiv_2407_00687.ELDFStep`, `Papers.arxiv_2407_00687.CanonicalPathELDF`,
  `Papers.arxiv_2407_00687.CanonicalPathELDF.tail`,
  `Papers.arxiv_2407_00687.CanonicalPathELDF.extend`,
  `Papers.arxiv_2407_00687.standardModelELDF`, `Papers.arxiv_2407_00687.truth_lemma_ELDF`,
  `Papers.arxiv_2407_00687.strong_completeness_ELDF`: canonical paths with `(G, d)` / `(G, m)`
  steps, standard model, Truth Lemma, and strong completeness for $\mathbf{ELDF}$
  (Definitions 3.12--3.13, Lemma D.1, Theorem 3.14).

## Source correspondence

* Section 3.2.3 (`main.tex` lines 546--602): `CanonicalPathELD`, `CanonicalPathELD.tail`,
  `CanonicalPathELD.extend`, `standardModelELD`, `truth_lemma_ELD`, `strong_completeness_ELD`.
* Section 3.2.3 (`main.tex` lines 603--625): `CanonicalPathELF`, `CanonicalPathELF.tail`,
  `CanonicalPathELF.extend`, `standardModelELF`, `truth_lemma_ELF`, `strong_completeness_ELF`.
* Section 3.2.4 & Appendix D (`main.tex` lines 627--664, 896--923): `ELDFStep`,
  `CanonicalPathELDF`, `CanonicalPathELDF.tail`, `CanonicalPathELDF.extend`, `standardModelELDF`,
  `truth_lemma_ELDF`, `strong_completeness_ELDF`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00687

/-! ### Shared Modal Lindenbaum Extension, MCS Closure, and Group Set Lemmas -/

section SharedHelpers

universe u v

variable {PropVar : Type u} {Ag : Type v}

private lemma formula_nonempty_propVar : Formula PropVar Ag → Nonempty PropVar
  | .var p => ⟨p⟩
  | .neg φ | .know _ φ | .common _ φ | .dist _ φ | .field _ φ => formula_nonempty_propVar φ
  | .imp φ _ => formula_nonempty_propVar φ

private lemma consistent_insert_neg_of_not_setProvable {L : Language}
    {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag} (hnot : ¬ SetProvable L Φ φ) :
    IsConsistent L (insert φ.neg Φ) := by
  intro ⟨ψ, hψ1, hψ2⟩
  have hneg_imp : SetProvable L Φ (φ.neg.imp φ) := setProvable_insert_iff.mp
    (setProvable_mp (setProvable_mp (setProvable_of_provable (provable_exFalso L ψ φ)) hψ2) hψ1)
  exact hnot (setProvable_mp (setProvable_of_provable (provable_peirce_neg L φ)) hneg_imp)

private lemma modal_not_mem_contradiction {L : Language} {M : SimilarityModel PropVar Ag}
    (box : Formula PropVar Ag → Formula PropVar Ag)
    (hbox_lang : ∀ α : Formula PropVar Ag, (box α).inLanguage L = α.inLanguage L)
    (hbox_map : ∀ {α β : Formula PropVar Ag},
      Provable L (α.imp β) → Provable L ((box α).imp (box β)))
    (hbox_dual_neg_mp : ∀ α : Formula PropVar Ag, Provable L ((box (box α).neg).neg.imp α))
    (hbox_conjList : ∀ (p₀ : PropVar) (Γ : List (Formula PropVar Ag)),
      Provable L ((Formula.conjList p₀ (Γ.map box)).imp (box (Formula.conjList p₀ Γ))))
    (hbox_axB : ∀ α : Formula PropVar Ag, Provable L (α.imp (box (box α.neg).neg)))
    {Γ : {S : Set (Formula PropVar Ag) // IsMaxConsistentIn L {θ | θ.inLanguage L = true} S}}
    {ψ : Formula PropVar Ag} (hψL : ψ.inLanguage L = true) (hnot : box ψ ∉ Γ.1)
    (hwit : ∀ Δ : {S : Set (Formula PropVar Ag) //
      IsMaxConsistentIn L {θ | θ.inLanguage L = true} S},
      (∀ χ, box χ ∈ Γ.1 → χ ∈ Δ.1) → (∀ χ, box χ ∈ Δ.1 → χ ∈ Γ.1) →
      ∃ t : M.World, M.Satisfies t ψ ∧ (M.Satisfies t ψ → ψ ∈ Δ.1)) : False := by
  classical
  obtain ⟨p₀⟩ := formula_nonempty_propVar ψ
  let S₀ : Set (Formula PropVar Ag) :=
    insert ψ.neg ({χ | box χ ∈ Γ.1} ∪ {(box χ.neg).neg | χ ∈ Γ.1})
  have hS₀sub : S₀ ⊆ {θ | θ.inLanguage L = true} := by
    intro θ hθ; rcases Set.mem_insert_iff.mp hθ with rfl | hχ | ⟨χ, hχ, rfl⟩
    · exact hψL
    · have hχ' : box θ ∈ Γ.1 := hχ; exact by simpa [hbox_lang] using Γ.2.1 hχ'
    · exact by simpa [hbox_lang] using Γ.2.1 hχ
  have hS₀con : IsConsistent L S₀ := by
    intro ⟨α, hα1, hα2⟩
    have hbot : SetProvable L S₀ ψ := setProvable_mp (setProvable_mp
      (setProvable_of_provable (provable_exFalso L α ψ)) hα2) hα1
    rcases (setProvable_iff_exists_conjList p₀).mp hbot with ⟨L₀, hL₀, hpL₀⟩
    have hex : ∀ θ ∈ L₀, θ = ψ.neg ∨ ∃ η ∈ Γ.1, Provable L ((box η.neg).neg.imp θ) := by
      intro θ hθ; rcases Set.mem_insert_iff.mp (hL₀ θ hθ) with rfl | hχ | ⟨χ, hχ, rfl⟩
      · exact Or.inl rfl
      · have hχ' : box θ ∈ Γ.1 := hχ; exact Or.inr ⟨box θ, hχ', hbox_dual_neg_mp θ⟩
      · exact Or.inr ⟨χ, hχ, provable_id L _⟩
    have hM₀ : ∀ L₁ : List (Formula PropVar Ag),
        (∀ θ ∈ L₁, θ = ψ.neg ∨ ∃ η ∈ Γ.1, Provable L ((box η.neg).neg.imp θ)) →
        ∃ M₀ : List (Formula PropVar Ag), (∀ η ∈ M₀, η ∈ Γ.1) ∧
          Provable L ((Formula.conjList p₀ (M₀.map fun η ↦ (box η.neg).neg)).imp
            (ψ.neg.imp (Formula.conjList p₀ L₁))) := by
      intro L₁; induction L₁ with
      | nil => exact fun _ ↦ ⟨[], by simp, .ax1 (Formula.topOf p₀) ψ.neg⟩
      | cons θ L₁ ihL =>
        intro hexL
        rcases ihL (fun η hη ↦ hexL η (List.mem_cons_of_mem θ hη)) with ⟨M₀, hM₀, hpM₀⟩
        rcases hexL θ List.mem_cons_self with rfl | ⟨η, hηΓ, hηθ⟩
        · refine ⟨M₀, hM₀, provable_imp_mp (provable_imp_trans
            (.mp (.ax1 _ _) (provable_id L ψ.neg)) (provable_imp_and_pair L ψ.neg ψ.neg _)) hpM₀⟩
        · refine ⟨η :: M₀, fun ξ hξ ↦ (List.mem_cons.mp hξ).elim (· ▸ hηΓ) (hM₀ ξ), ?_⟩
          have hleft : Provable L
              ((Formula.conjList p₀ ((η :: M₀).map fun ξ ↦ (box ξ.neg).neg)).imp (ψ.neg.imp θ)) :=
            provable_imp_trans (provable_imp_trans (provable_and_left L _ _) hηθ) (.ax1 θ ψ.neg)
          have hright : Provable L
              ((Formula.conjList p₀ ((η :: M₀).map fun ξ ↦ (box ξ.neg).neg)).imp
                (ψ.neg.imp (Formula.conjList p₀ L₁))) :=
            provable_imp_trans (provable_and_right L _ _) hpM₀
          exact provable_imp_mp
            (provable_imp_trans hleft (provable_imp_and_pair L ψ.neg θ _)) hright
    rcases hM₀ L₀ hex with ⟨M₀, hM₀, hpM₀⟩
    have hpMψ : Provable L ((Formula.conjList p₀ (M₀.map fun η ↦ (box η.neg).neg)).imp ψ) :=
      provable_imp_trans (.mp (provable_imp_right
        (γ := Formula.conjList p₀ (M₀.map fun η ↦ (box η.neg).neg))
        (.mp (.ax2 ψ.neg (Formula.conjList p₀ L₀) ψ) (.mp (.ax1 _ _) hpL₀))) hpM₀)
        (provable_peirce_neg L ψ)
    have hk1 : Provable L
        ((Formula.conjList p₀ (M₀.map fun η ↦ box (box η.neg).neg)).imp (box ψ)) := by
      have hm : M₀.map (fun η ↦ box (box η.neg).neg) =
          (M₀.map fun η ↦ (box η.neg).neg).map box := by simp [Function.comp_def]
      rw [hm]; exact provable_imp_trans (hbox_conjList p₀ _) (hbox_map hpMψ)
    have hk0 : Provable L ((Formula.conjList p₀ M₀).imp
        (Formula.conjList p₀ (M₀.map fun η ↦ box (box η.neg).neg))) :=
      provable_conjList_intro fun ξ hξ ↦ by
        rcases List.mem_map.mp hξ with ⟨η, hη, rfl⟩
        exact provable_imp_trans (provable_conjList_mem hη) (hbox_axB η)
    exact hnot (Γ.2.mem_of_setProvable (by simpa [hbox_lang] using hψL)
      ((setProvable_iff_exists_conjList p₀).mpr ⟨M₀, hM₀, provable_imp_trans hk0 hk1⟩))
  obtain ⟨Δ, hS₀Δ, hΔmcs⟩ := exists_maxConsistentIn hS₀sub hS₀con
  have hfrom : ∀ χ, box χ ∈ Δ → χ ∈ Γ.1 := fun χ hχ ↦ by
    have hχL : χ.inLanguage L = true := by simpa [hbox_lang] using hΔmcs.1 hχ
    by_contra hχΓ
    have hnegΔ : (box χ.neg.neg).neg ∈ Δ :=
      hS₀Δ (Or.inr (Or.inr ⟨χ.neg, (Γ.2.neg_mem_iff (φ := χ) hχL hχL).mpr hχΓ, rfl⟩))
    exact hΔmcs.2.1 ⟨box χ.neg.neg, setProvable_mp
      (setProvable_of_provable (hbox_map (provable_dni L χ))) (setProvable_mem hχ),
      setProvable_mem hnegΔ⟩
  obtain ⟨t, hsat, hih⟩ := hwit ⟨Δ, hΔmcs⟩ (fun χ hχ ↦ hS₀Δ (Or.inr (Or.inl hχ))) hfrom
  exact hΔmcs.2.1 ⟨ψ, setProvable_mem (hih hsat), setProvable_mem (hS₀Δ (Or.inl rfl))⟩

private lemma truth_neg_step {L : Language} {M : SimilarityModel PropVar Ag} {s : M.World}
    {Γ : {S : Set (Formula PropVar Ag) // IsMaxConsistentIn L {θ | θ.inLanguage L = true} S}}
    {ψ : Formula PropVar Ag} (hlang : ψ.neg.inLanguage L = true)
    (ih : M.Satisfies s ψ ↔ ψ ∈ Γ.1) : M.Satisfies s ψ.neg ↔ ψ.neg ∈ Γ.1 := by
  rw [SimilarityModel.satisfies_neg, ih]
  exact (Γ.2.neg_mem_iff (φ := ψ) (by simpa using hlang) hlang).symm

private lemma truth_imp_step {L : Language} {M : SimilarityModel PropVar Ag} {s : M.World}
    {Γ : {S : Set (Formula PropVar Ag) // IsMaxConsistentIn L {θ | θ.inLanguage L = true} S}}
    {ψ χ : Formula PropVar Ag} (hlang : (ψ.imp χ).inLanguage L = true)
    (ihψ : M.Satisfies s ψ ↔ ψ ∈ Γ.1) (ihχ : M.Satisfies s χ ↔ χ ∈ Γ.1) :
    M.Satisfies s (ψ.imp χ) ↔ (ψ.imp χ) ∈ Γ.1 := by
  classical
  simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hlang
  rw [SimilarityModel.satisfies_imp, ihψ, ihχ]
  refine ⟨fun himp ↦ ?_, fun himp hψ ↦ ?_⟩
  · by_cases hψ : ψ ∈ Γ.1
    · exact Γ.2.mem_of_setProvable (by simp [hlang]) (setProvable_insert_iff.mp
        (setProvable_weaken (Set.subset_insert _ _) (setProvable_mem (himp hψ))))
    · exact Γ.2.mem_of_setProvable (by simp [hlang])
        (setProvable_mp (setProvable_of_provable (provable_exFalso L ψ χ))
          (setProvable_mem ((Γ.2.neg_mem_iff (φ := ψ) hlang.1 hlang.1).mpr hψ)))
  · exact Γ.2.mem_of_setProvable hlang.2
      (setProvable_mp (setProvable_mem himp) (setProvable_mem hψ))

private lemma strong_completeness_of_canonical_root {L : Language}
    (mkModel : {Γ : Set (Formula PropVar Ag) // IsMaxConsistentIn L {θ | θ.inLanguage L = true} Γ} →
      SimilarityModel.{u, v, max u v, v} PropVar Ag)
    (root : ∀ w₀, (mkModel w₀).World)
    (htruth : ∀ w₀ {θ : Formula PropVar Ag}, θ.inLanguage L = true →
      ((mkModel w₀).Satisfies (root w₀) θ ↔ θ ∈ w₀.1))
    {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hΦ : ∀ ψ ∈ Φ, ψ.inLanguage L = true) (hφ : φ.inLanguage L = true)
    (hent : SemanticallyEntails.{u, v, max u v, v} Φ φ) : SetProvable L Φ φ := by
  by_contra hnot
  have hsub : insert φ.neg Φ ⊆ {θ | θ.inLanguage L = true} := fun θ hθ ↦
    (Set.mem_insert_iff.mp hθ).elim (fun e ↦ e ▸ by simpa using hφ) (hΦ θ)
  obtain ⟨Δ, hΔsub, hΔmcs⟩ :=
    exists_maxConsistentIn hsub (consistent_insert_neg_of_not_setProvable hnot)
  let w₀ : {Γ : Set (Formula PropVar Ag) // IsMaxConsistentIn L {θ | θ.inLanguage L = true} Γ} :=
    ⟨Δ, hΔmcs⟩
  exact hΔmcs.2.1 ⟨φ, setProvable_mem ((htruth w₀ hφ).mp (hent (mkModel w₀) (root w₀) fun ψ hψ ↦
    (htruth w₀ (hΦ ψ hψ)).mpr (hΔsub (Set.mem_insert_of_mem φ.neg hψ)))),
    setProvable_mem (hΔsub (Set.mem_insert φ.neg Φ))⟩

private lemma mcs_mp_provable {L : Language} {Φ : Set (Formula PropVar Ag)}
    (hmcs : IsMaxConsistentIn L {θ | θ.inLanguage L = true} Φ)
    {α β : Formula PropVar Ag} (hβL : β.inLanguage L = true)
    (hp : Provable L (α.imp β)) (hα : α ∈ Φ) : β ∈ Φ :=
  hmcs.mem_of_setProvable hβL (setProvable_mp (setProvable_of_provable hp) (setProvable_mem hα))

private lemma mcs_axD1_mp {L : Language} (hD : L.hasD = true) {Φ : Set (Formula PropVar Ag)}
    (hmcs : IsMaxConsistentIn L {θ | θ.inLanguage L = true} Φ) {a : Ag} {χ : Formula PropVar Ag}
    (h : Formula.dist (Group.singleton a) χ ∈ Φ) : Formula.know a χ ∈ Φ :=
  mcs_mp_provable hmcs (by have := hmcs.1 h; simp_all) (.axD1_mp hD a χ) h

private lemma mcs_axD1_mpr_axD2 {L : Language} (hD : L.hasD = true) {Φ : Set (Formula PropVar Ag)}
    (hmcs : IsMaxConsistentIn L {θ | θ.inLanguage L = true} Φ) {a : Ag} {H : Group Ag}
    (haH : Group.singleton a ⊆ H) {χ : Formula PropVar Ag}
    (h : Formula.know a χ ∈ Φ) : Formula.dist H χ ∈ Φ :=
  mcs_mp_provable hmcs (by have := hmcs.1 h; simp_all)
    (provable_imp_trans (.axD1_mpr hD a χ) (.axD2 hD haH χ)) h

private lemma mcs_axD2 {L : Language} (hD : L.hasD = true) {Φ : Set (Formula PropVar Ag)}
    (hmcs : IsMaxConsistentIn L {θ | θ.inLanguage L = true} Φ) {G H : Group Ag} (hGH : G ⊆ H)
    {χ : Formula PropVar Ag} (h : Formula.dist G χ ∈ Φ) : Formula.dist H χ ∈ Φ :=
  mcs_mp_provable hmcs (by have := hmcs.1 h; simp_all) (.axD2 hD hGH χ) h

private lemma mcs_axF1_mp {L : Language} (hF : L.hasF = true) {Φ : Set (Formula PropVar Ag)}
    (hmcs : IsMaxConsistentIn L {θ | θ.inLanguage L = true} Φ) {a : Ag} {χ : Formula PropVar Ag}
    (h : Formula.field (Group.singleton a) χ ∈ Φ) : Formula.know a χ ∈ Φ :=
  mcs_mp_provable hmcs (by have := hmcs.1 h; simp_all) (.axF1_mp hF a χ) h

private lemma mcs_axF1_mpr_axF2 {L : Language} (hF : L.hasF = true) {Φ : Set (Formula PropVar Ag)}
    (hmcs : IsMaxConsistentIn L {θ | θ.inLanguage L = true} Φ) {a : Ag} {H : Group Ag}
    (hHa : H ⊆ Group.singleton a) {χ : Formula PropVar Ag}
    (h : Formula.know a χ ∈ Φ) : Formula.field H χ ∈ Φ :=
  mcs_mp_provable hmcs (by have := hmcs.1 h; simp_all)
    (provable_imp_trans (.axF1_mpr hF a χ) (.axF2 hF hHa χ)) h

private lemma mcs_axF2 {L : Language} (hF : L.hasF = true) {Φ : Set (Formula PropVar Ag)}
    (hmcs : IsMaxConsistentIn L {θ | θ.inLanguage L = true} Φ) {G H : Group Ag} (hHG : H ⊆ G)
    {χ : Formula PropVar Ag} (h : Formula.field G χ ∈ Φ) : Formula.field H χ ∈ Φ :=
  mcs_mp_provable hmcs (by have := hmcs.1 h; simp_all) (.axF2 hF hHG χ) h

private lemma group_subset_of_distCap_subset {G H : Group Ag}
    (h : (⋃ a ∈ G.carrier, {K : Set Ag | a ∈ K}) ⊆ ⋃ b ∈ H.carrier, {K : Set Ag | b ∈ K}) :
    G ⊆ H := fun a ha ↦ by
  have ha' : ({a} : Set Ag) ∈ ⋃ b ∈ H.carrier, {K : Set Ag | b ∈ K} :=
    h (Set.mem_iUnion₂.mpr ⟨a, ha, show ({a} : Set Ag) ∈ {K : Set Ag | a ∈ K} from rfl⟩)
  rcases Set.mem_iUnion₂.mp ha' with ⟨b, hb, hba⟩
  cases (hba : b ∈ ({a} : Set Ag)); exact hb

private lemma group_subset_singleton_of_distCap_subset_fieldCap {G H : Group Ag}
    (h : (⋃ a ∈ G.carrier, {K : Set Ag | a ∈ K}) ⊆ ⋂ b ∈ H.carrier, {K : Set Ag | b ∈ K}) :
    ∃ b₀ : Ag, G ⊆ Group.singleton b₀ ∧ H ⊆ Group.singleton b₀ := by
  obtain ⟨b₀, hb₀⟩ := H.exists_mem
  have hG : G ⊆ Group.singleton b₀ := fun a ha ↦ by
    have ha' : ({a} : Set Ag) ∈ ⋂ b ∈ H.carrier, {K : Set Ag | b ∈ K} :=
      h (Set.mem_iUnion₂.mpr ⟨a, ha, show ({a} : Set Ag) ∈ {K : Set Ag | a ∈ K} from rfl⟩)
    cases (Set.mem_iInter₂.mp ha' b₀ hb₀ : b₀ ∈ ({a} : Set Ag))
    exact Finset.mem_singleton_self b₀
  obtain ⟨a₁, ha₁⟩ := G.exists_mem
  refine ⟨b₀, hG, fun b hb ↦ ?_⟩
  have hb' : ({b₀} : Set Ag) ∈ ⋂ b ∈ H.carrier, {K : Set Ag | b ∈ K} :=
    h (Set.mem_iUnion₂.mpr ⟨b₀, Finset.mem_singleton.mp (hG ha₁) ▸ ha₁,
      show ({b₀} : Set Ag) ∈ {K : Set Ag | b₀ ∈ K} from rfl⟩)
  cases (Set.mem_iInter₂.mp hb' b hb : b ∈ ({b₀} : Set Ag))
  exact Finset.mem_singleton_self b₀

private lemma list_step_eq_of_append {α β : Type*} {s₁ s₂ : List (α × β)}
    {I₁ I₂ : α} {Ψ₁ Ψ₂ : β}
    (h : s₂ = s₁ ++ [(I₁, Ψ₁)] ∨ s₁ = s₂ ++ [(I₁, Ψ₁)])
    (h' : s₂ = s₁ ++ [(I₂, Ψ₂)] ∨ s₁ = s₂ ++ [(I₂, Ψ₂)]) : I₁ = I₂ := by
  rcases h with rfl | rfl <;> rcases h' with h' | h'
  · exact (Prod.mk.inj (List.singleton_inj.mp (List.append_cancel_left h'))).1
  · have hlen := congrArg List.length h'; simp at hlen
  · have hlen := congrArg List.length h'; simp at hlen
  · exact (Prod.mk.inj (List.singleton_inj.mp (List.append_cancel_left h'))).1

end SharedHelpers

/-! ### Path-Based Standard Model and Strong Completeness for $\mathbf{ELD}$ (Section 3.2.3) -/

section StandardModelELD

universe u v

variable {PropVar : Type u} {Ag : Type v}

/-- Maximal `KBD`-consistent set of `ELD`-formulas. -/
abbrev MCS_ELD (PropVar : Type u) (Ag : Type v) :=
  {Γ : Set (Formula PropVar Ag) // IsMaxConsistentIn langELD {φ | φ.inLanguage langELD = true} Γ}

/-- Definition 3.6: canonical path `⟨Φ₀, G₁, Φ₁, …, Gₙ, Φₙ⟩` for `ELD`. -/
structure CanonicalPathELD (PropVar : Type u) (Ag : Type v) where
  /-- Initial maximal `KBD`-consistent set `Φ₀`. -/
  head : MCS_ELD PropVar Ag
  /-- Finite sequence of group-labeled transitions `(Gᵢ, Φᵢ)`. -/
  steps : List (Group Ag × MCS_ELD PropVar Ag)

/-- Terminal maximal consistent set `tail(s)` of a canonical `ELD`-path `s`. -/
def CanonicalPathELD.tail (s : CanonicalPathELD PropVar Ag) : MCS_ELD PropVar Ag :=
  (s.steps.getLast?.map Prod.snd).getD s.head

/-- One-step extension of a canonical `ELD`-path `s` by `(G, Ψ)`. -/
def CanonicalPathELD.extend (s : CanonicalPathELD PropVar Ag) (G : Group Ag)
    (Ψ : MCS_ELD PropVar Ag) : CanonicalPathELD PropVar Ag :=
  ⟨s.head, s.steps ++ [(G, Ψ)]⟩

@[simp] theorem CanonicalPathELD.tail_mk_nil (w₀ : MCS_ELD PropVar Ag) :
    (CanonicalPathELD.mk w₀ []).tail = w₀ := rfl

@[simp] theorem CanonicalPathELD.tail_extend (s : CanonicalPathELD PropVar Ag)
    (G : Group Ag) (Ψ : MCS_ELD PropVar Ag) : (s.extend G Ψ).tail = Ψ := by
  simp [CanonicalPathELD.tail, CanonicalPathELD.extend]

/-- Forward `G`-transition predicate between canonical `ELD`-paths `s` and `t`. -/
def IsELDForwardEdge (G : Group Ag) (s t : CanonicalPathELD PropVar Ag) : Prop :=
  ∃ Ψ : MCS_ELD PropVar Ag, t = s.extend G Ψ ∧
    (∀ χ, Formula.dist G χ ∈ s.tail.1 → χ ∈ Ψ.1) ∧
    (∀ χ, Formula.dist G χ ∈ Ψ.1 → χ ∈ s.tail.1)

/-- Definition 3.7 & Lemma 3.8: standard weighted similarity model for
`ELD`, verifying positivity (`E(s, t) ≠ ℘(Ag)`) and symmetry (`E(s, t) = E(t, s)`). -/
noncomputable def standardModelELD (w₀ : MCS_ELD PropVar Ag) :
    SimilarityModel.{u, v, max u v, v} PropVar Ag where
  World := CanonicalPathELD PropVar Ag
  world_nonempty := ⟨⟨w₀, []⟩⟩
  Ability := Set Ag
  cap a := {H : Set Ag | a ∈ H}
  edge s t := by
    classical
    exact ⋃ G : Group Ag,
      if IsELDForwardEdge G s t ∨ IsELDForwardEdge G t s then
        ⋃ a ∈ G.carrier, {H : Set Ag | a ∈ H}
      else ∅
  val s := {p : PropVar | Formula.var p ∈ s.tail.1}
  positivity s t h := by
    classical
    have hemp : (∅ : Set Ag) ∈ (⋃ G : Group Ag,
        if IsELDForwardEdge G s t ∨ IsELDForwardEdge G t s then
          ⋃ a ∈ G.carrier, {H : Set Ag | a ∈ H}
        else ∅) := h.symm ▸ Set.mem_univ (∅ : Set Ag)
    rcases Set.mem_iUnion.mp hemp with ⟨G, hG⟩
    split_ifs at hG
    · rcases Set.mem_iUnion₂.mp hG with ⟨a, _, ha⟩; exact False.elim ha
    · exact False.elim hG
  symm s t := by
    ext H; simp only [Set.mem_iUnion]; exact exists_congr fun G ↦ by simp [or_comm]

private lemma eld_edge_group_unique {s t : CanonicalPathELD PropVar Ag} {H₁ H₂ : Group Ag}
    (h1 : IsELDForwardEdge H₁ s t ∨ IsELDForwardEdge H₁ t s)
    (h2 : IsELDForwardEdge H₂ s t ∨ IsELDForwardEdge H₂ t s) : H₁ = H₂ := by
  rcases h1 with ⟨Ψ₁, h1, _⟩ | ⟨Ψ₁, h1, _⟩ <;> rcases h2 with ⟨Ψ₂, h2, _⟩ | ⟨Ψ₂, h2, _⟩
  · exact list_step_eq_of_append (Or.inl (congrArg CanonicalPathELD.steps h1))
      (Or.inl (congrArg CanonicalPathELD.steps h2))
  · exact list_step_eq_of_append (Or.inl (congrArg CanonicalPathELD.steps h1))
      (Or.inr (congrArg CanonicalPathELD.steps h2))
  · exact list_step_eq_of_append (Or.inr (congrArg CanonicalPathELD.steps h1))
      (Or.inl (congrArg CanonicalPathELD.steps h2))
  · exact list_step_eq_of_append (Or.inr (congrArg CanonicalPathELD.steps h1))
      (Or.inr (congrArg CanonicalPathELD.steps h2))

private lemma eld_edge_mem_tail {s t : CanonicalPathELD PropVar Ag} {H : Group Ag}
    {ψ : Formula PropVar Ag} (hor : IsELDForwardEdge H s t ∨ IsELDForwardEdge H t s)
    (hdist : Formula.dist H ψ ∈ s.tail.1) : ψ ∈ t.tail.1 := by
  rcases hor with ⟨Ψ, rfl, hto, _⟩ | ⟨Ψ, hs, _, hfrom⟩
  · simpa using hto ψ hdist
  · subst hs; exact hfrom ψ (by simpa using hdist)

/-- Lemma 3.9: Truth Lemma for the standard model of `ELD`. -/
theorem truth_lemma_ELD (w₀ : MCS_ELD PropVar Ag)
    (s : CanonicalPathELD PropVar Ag) {φ : Formula PropVar Ag}
    (hlang : φ.inLanguage langELD = true) :
    (standardModelELD w₀).Satisfies s φ ↔ φ ∈ s.tail.1 := by
  classical
  induction φ generalizing s with
  | var p => rw [SimilarityModel.satisfies_var (standardModelELD w₀) s p]; rfl
  | neg ψ ih => exact truth_neg_step hlang (ih s hlang)
  | imp ψ χ ihψ ihχ =>
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hlang
    exact truth_imp_step (by simp [hlang]) (ihψ s hlang.1) (ihχ s hlang.2)
  | know a ψ ih =>
    rw [SimilarityModel.satisfies_know (standardModelELD w₀) s a ψ]
    refine ⟨fun hall ↦ ?_, fun hk t hcap ↦ ?_⟩
    · by_contra hnot
      refine modal_not_mem_contradiction (M := standardModelELD w₀) (Formula.know a)
        (fun _ ↦ rfl) (know_map a) (know_dual_neg_mp a) (know_conjList a)
        (fun α ↦ .axB a α) (Γ := s.tail) (ψ := ψ) hlang hnot fun Δ hto hfrom ↦ ?_
      let t := s.extend (Group.singleton a) Δ
      have hedge : IsELDForwardEdge (Group.singleton a) s t :=
        ⟨Δ, rfl, fun χ hχ ↦ hto χ (mcs_axD1_mp rfl s.tail.2 hχ),
          fun χ hχ ↦ hfrom χ (mcs_axD1_mp rfl Δ.2 hχ)⟩
      have hcap' : (standardModelELD w₀).cap a ⊆ (standardModelELD w₀).edge s t := by
        intro H hH; dsimp only [standardModelELD] at hH ⊢
        refine Set.mem_iUnion.mpr ⟨Group.singleton a, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hedge) h]
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_singleton_self a, hH⟩
      exact ⟨t, hall t hcap', by simpa [t] using (ih t hlang).mp⟩
    · have ha : ({a} : Set Ag) ∈ (standardModelELD w₀).edge s t := hcap (Set.mem_singleton a)
      dsimp only [standardModelELD] at ha
      rcases Set.mem_iUnion.mp ha with ⟨H, hH⟩
      split_ifs at hH with hor
      · rcases Set.mem_iUnion₂.mp hH with ⟨b, hbH, hba⟩; cases hba
        exact (ih t hlang).mpr (eld_edge_mem_tail hor
          (mcs_axD1_mpr_axD2 rfl s.tail.2 (Group.singleton_subset_iff.mpr hbH) hk))
      · exact False.elim hH
  | dist G ψ ih =>
    simp only [Formula.inLanguage_dist, langELD_hasD, Bool.true_and] at hlang
    rw [SimilarityModel.satisfies_dist (standardModelELD w₀) s G ψ]
    refine ⟨fun hall ↦ ?_, fun hd t hcap ↦ ?_⟩
    · by_contra hnot
      refine modal_not_mem_contradiction (M := standardModelELD w₀) (Formula.dist G)
        (fun _ ↦ by simp) (dist_map rfl G) (dist_dual_neg_mp rfl G) (dist_conjList rfl G)
        (fun α ↦ .axBD rfl G α) hlang hnot fun Δ hto hfrom ↦ ?_
      let t := s.extend G Δ
      have hedge : IsELDForwardEdge G s t := ⟨Δ, rfl, hto, hfrom⟩
      have hcap' : (standardModelELD w₀).distCap G ⊆ (standardModelELD w₀).edge s t := by
        intro H hH; rw [SimilarityModel.distCap_def] at hH; dsimp only [standardModelELD] at hH ⊢
        refine Set.mem_iUnion.mpr ⟨G, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hedge) h]; exact hH
      exact ⟨t, hall t hcap', by simpa [t] using (ih t hlang).mp⟩
    · obtain ⟨a₀, ha₀⟩ := G.exists_mem
      have huniv : (Set.univ : Set Ag) ∈ (standardModelELD w₀).edge s t :=
        hcap (Set.mem_iUnion₂.mpr ⟨a₀, ha₀, trivial⟩)
      dsimp only [standardModelELD] at huniv
      rcases Set.mem_iUnion.mp huniv with ⟨H, hH⟩
      split_ifs at hH with hor
      · have hGH : G ⊆ H := group_subset_of_distCap_subset fun K hK ↦ by
          have hKt := hcap hK; dsimp only [standardModelELD] at hKt
          rcases Set.mem_iUnion.mp hKt with ⟨H', hH'⟩
          split_ifs at hH' with hor'
          · exact eld_edge_group_unique hor hor' ▸ hH'
          · exact False.elim hH'
        exact (ih t hlang).mpr (eld_edge_mem_tail hor (mcs_axD2 rfl s.tail.2 hGH hd))
      · exact False.elim hH
  | common _ _ => simp at hlang
  | field _ _ => simp at hlang

/-- Theorem 3.10: strong completeness of `KBD` for `ELD`. -/
theorem strong_completeness_ELD {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hΦ : ∀ ψ ∈ Φ, ψ.inLanguage langELD = true) (hφ : φ.inLanguage langELD = true)
    (hent : SemanticallyEntails.{u, v, max u v, v} Φ φ) : SetProvable langELD Φ φ :=
  strong_completeness_of_canonical_root standardModelELD (fun w₀ ↦ ⟨w₀, []⟩)
    (fun w₀ {_} hθ ↦ truth_lemma_ELD w₀ ⟨w₀, []⟩ hθ) hΦ hφ hent

end StandardModelELD

/-! ### Path-Based Standard Model and Strong Completeness for $\mathbf{ELF}$ (Section 3.2.3) -/

section StandardModelELF

universe u v

variable {PropVar : Type u} {Ag : Type v}

/-- Maximal `KBM`-consistent set of `ELF`-formulas. -/
abbrev MCS_ELF (PropVar : Type u) (Ag : Type v) :=
  {Γ : Set (Formula PropVar Ag) // IsMaxConsistentIn langELF {φ | φ.inLanguage langELF = true} Γ}

/-- Canonical path `⟨Φ₀, G₁, Φ₁, …, Gₙ, Φₙ⟩` for `ELF` (Section 3.2.3). -/
structure CanonicalPathELF (PropVar : Type u) (Ag : Type v) where
  /-- Initial maximal `KBM`-consistent set `Φ₀`. -/
  head : MCS_ELF PropVar Ag
  /-- Finite sequence of group-labeled transitions `(Gᵢ, Φᵢ)`. -/
  steps : List (Group Ag × MCS_ELF PropVar Ag)

/-- Terminal maximal consistent set `tail(s)` of a canonical `ELF`-path `s`. -/
def CanonicalPathELF.tail (s : CanonicalPathELF PropVar Ag) : MCS_ELF PropVar Ag :=
  (s.steps.getLast?.map Prod.snd).getD s.head

/-- One-step extension of a canonical `ELF`-path `s` by `(G, Ψ)`. -/
def CanonicalPathELF.extend (s : CanonicalPathELF PropVar Ag) (G : Group Ag)
    (Ψ : MCS_ELF PropVar Ag) : CanonicalPathELF PropVar Ag :=
  ⟨s.head, s.steps ++ [(G, Ψ)]⟩

@[simp] theorem CanonicalPathELF.tail_mk_nil (w₀ : MCS_ELF PropVar Ag) :
    (CanonicalPathELF.mk w₀ []).tail = w₀ := rfl

@[simp] theorem CanonicalPathELF.tail_extend (s : CanonicalPathELF PropVar Ag)
    (G : Group Ag) (Ψ : MCS_ELF PropVar Ag) : (s.extend G Ψ).tail = Ψ := by
  simp [CanonicalPathELF.tail, CanonicalPathELF.extend]

/-- Forward `G`-transition predicate between canonical `ELF`-paths `s` and `t`. -/
def IsELFForwardEdge (G : Group Ag) (s t : CanonicalPathELF PropVar Ag) : Prop :=
  ∃ Ψ : MCS_ELF PropVar Ag, t = s.extend G Ψ ∧
    (∀ χ, Formula.field G χ ∈ s.tail.1 → χ ∈ Ψ.1) ∧
    (∀ χ, Formula.field G χ ∈ Ψ.1 → χ ∈ s.tail.1)

/-- Standard weighted similarity model for `ELF` (Section 3.2.3), using
`⋂ a ∈ G, cap a = {H | ∀ a ∈ G, a ∈ H}` where `∅ ∉ {H | ∀ a ∈ G, a ∈ H}` by `G.nonempty`. -/
noncomputable def standardModelELF (w₀ : MCS_ELF PropVar Ag) :
    SimilarityModel.{u, v, max u v, v} PropVar Ag where
  World := CanonicalPathELF PropVar Ag
  world_nonempty := ⟨⟨w₀, []⟩⟩
  Ability := Set Ag
  cap a := {H : Set Ag | a ∈ H}
  edge s t := by
    classical
    exact ⋃ G : Group Ag,
      if IsELFForwardEdge G s t ∨ IsELFForwardEdge G t s then
        ⋂ a ∈ G.carrier, {H : Set Ag | a ∈ H}
      else ∅
  val s := {p : PropVar | Formula.var p ∈ s.tail.1}
  positivity s t h := by
    classical
    have hemp : (∅ : Set Ag) ∈ (⋃ G : Group Ag,
        if IsELFForwardEdge G s t ∨ IsELFForwardEdge G t s then
          ⋂ a ∈ G.carrier, {H : Set Ag | a ∈ H}
        else ∅) := h.symm ▸ Set.mem_univ (∅ : Set Ag)
    rcases Set.mem_iUnion.mp hemp with ⟨G, hG⟩
    split_ifs at hG
    · obtain ⟨a, ha⟩ := G.exists_mem; exact False.elim (Set.mem_iInter₂.mp hG a ha)
    · exact False.elim hG
  symm s t := by
    ext H; simp only [Set.mem_iUnion]; exact exists_congr fun G ↦ by simp [or_comm]

private lemma elf_edge_mem_tail {s t : CanonicalPathELF PropVar Ag} {H : Group Ag}
    {ψ : Formula PropVar Ag} (hor : IsELFForwardEdge H s t ∨ IsELFForwardEdge H t s)
    (hfield : Formula.field H ψ ∈ s.tail.1) : ψ ∈ t.tail.1 := by
  rcases hor with ⟨Ψ, rfl, hto, _⟩ | ⟨Ψ, hs, _, hfrom⟩
  · simpa using hto ψ hfield
  · subst hs; exact hfrom ψ (by simpa using hfield)

/-- Truth Lemma for the standard model of `ELF` (Section 3.2.3). -/
theorem truth_lemma_ELF (w₀ : MCS_ELF PropVar Ag)
    (s : CanonicalPathELF PropVar Ag) {φ : Formula PropVar Ag}
    (hlang : φ.inLanguage langELF = true) :
    (standardModelELF w₀).Satisfies s φ ↔ φ ∈ s.tail.1 := by
  classical
  induction φ generalizing s with
  | var p => rw [SimilarityModel.satisfies_var (standardModelELF w₀) s p]; rfl
  | neg ψ ih => exact truth_neg_step hlang (ih s hlang)
  | imp ψ χ ihψ ihχ =>
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hlang
    exact truth_imp_step (by simp [hlang]) (ihψ s hlang.1) (ihχ s hlang.2)
  | know a ψ ih =>
    rw [SimilarityModel.satisfies_know (standardModelELF w₀) s a ψ]
    refine ⟨fun hall ↦ ?_, fun hk t hcap ↦ ?_⟩
    · by_contra hnot
      refine modal_not_mem_contradiction (M := standardModelELF w₀) (Formula.know a)
        (fun _ ↦ rfl) (know_map a) (know_dual_neg_mp a) (know_conjList a)
        (fun α ↦ .axB a α) (Γ := s.tail) (ψ := ψ) hlang hnot fun Δ hto hfrom ↦ ?_
      let t := s.extend (Group.singleton a) Δ
      have hedge : IsELFForwardEdge (Group.singleton a) s t :=
        ⟨Δ, rfl, fun χ hχ ↦ hto χ (mcs_axF1_mp rfl s.tail.2 hχ),
          fun χ hχ ↦ hfrom χ (mcs_axF1_mp rfl Δ.2 hχ)⟩
      have hcap' : (standardModelELF w₀).cap a ⊆ (standardModelELF w₀).edge s t := by
        intro H hH; dsimp only [standardModelELF] at hH ⊢
        refine Set.mem_iUnion.mpr ⟨Group.singleton a, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hedge) h]
        exact Set.mem_iInter₂.mpr fun b hb ↦ by cases Finset.mem_singleton.mp hb; exact hH
      exact ⟨t, hall t hcap', by simpa [t] using (ih t hlang).mp⟩
    · have ha : ({a} : Set Ag) ∈ (standardModelELF w₀).edge s t := hcap (Set.mem_singleton a)
      dsimp only [standardModelELF] at ha
      rcases Set.mem_iUnion.mp ha with ⟨H, hH⟩
      split_ifs at hH with hor
      · have hHa : H ⊆ Group.singleton a := fun b hb ↦ by
          cases (Set.mem_iInter₂.mp hH b hb : b ∈ ({a} : Set Ag)); exact Finset.mem_singleton_self a
        exact (ih t hlang).mpr (elf_edge_mem_tail hor (mcs_axF1_mpr_axF2 rfl s.tail.2 hHa hk))
      · exact False.elim hH
  | field G ψ ih =>
    simp only [Formula.inLanguage_field, langELF_hasF, Bool.true_and] at hlang
    rw [SimilarityModel.satisfies_field (standardModelELF w₀) s G ψ]
    refine ⟨fun hall ↦ ?_, fun hf t hcap ↦ ?_⟩
    · by_contra hnot
      refine modal_not_mem_contradiction (M := standardModelELF w₀) (Formula.field G)
        (fun _ ↦ by simp) (field_map rfl G) (field_dual_neg_mp rfl G) (field_conjList rfl G)
        (fun α ↦ .axBF rfl G α) hlang hnot fun Δ hto hfrom ↦ ?_
      let t := s.extend G Δ
      have hedge : IsELFForwardEdge G s t := ⟨Δ, rfl, hto, hfrom⟩
      have hcap' : (standardModelELF w₀).fieldCap G ⊆ (standardModelELF w₀).edge s t := by
        intro H hH; rw [SimilarityModel.fieldCap_def] at hH; dsimp only [standardModelELF] at hH ⊢
        refine Set.mem_iUnion.mpr ⟨G, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hedge) h]; exact hH
      exact ⟨t, hall t hcap', by simpa [t] using (ih t hlang).mp⟩
    · have hGmem : (G.carrier : Set Ag) ∈ (standardModelELF w₀).edge s t :=
        hcap (Set.mem_iInter₂.mpr fun a ha ↦ ha)
      dsimp only [standardModelELF] at hGmem
      rcases Set.mem_iUnion.mp hGmem with ⟨H, hH⟩
      split_ifs at hH with hor
      · have hHG : H ⊆ G := fun b hb ↦ Set.mem_iInter₂.mp hH b hb
        exact (ih t hlang).mpr (elf_edge_mem_tail hor (mcs_axF2 rfl s.tail.2 hHG hf))
      · exact False.elim hH
  | common _ _ => simp at hlang
  | dist _ _ => simp at hlang

/-- Theorem 3.11: strong completeness of `KBM` for `ELF`. -/
theorem strong_completeness_ELF {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hΦ : ∀ ψ ∈ Φ, ψ.inLanguage langELF = true) (hφ : φ.inLanguage langELF = true)
    (hent : SemanticallyEntails.{u, v, max u v, v} Φ φ) : SetProvable langELF Φ φ :=
  strong_completeness_of_canonical_root standardModelELF (fun w₀ ↦ ⟨w₀, []⟩)
    (fun w₀ {_} hθ ↦ truth_lemma_ELF w₀ ⟨w₀, []⟩ hθ) hΦ hφ hent

end StandardModelELF

/-! ### Standard Model and Strong Completeness for $\mathbf{ELDF}$ (Section 3.2.4 & Appendix D) -/

section StandardModelELDF

universe u v

variable {PropVar : Type u} {Ag : Type v}

/-- Maximal `KBDM`-consistent set of `ELDF`-formulas. -/
abbrev MCS_ELDF (PropVar : Type u) (Ag : Type v) :=
  {Γ : Set (Formula PropVar Ag) // IsMaxConsistentIn langELDF {φ | φ.inLanguage langELDF = true} Γ}

/-- Step label `(G, d)` (`true`) or `(G, m)` (`false`) on canonical paths for `ELDF`. -/
abbrev ELDFStep (Ag : Type v) := Group Ag × Bool

/-- Definition 3.12: canonical path `⟨Φ₀, I₁, Φ₁, …, Iₙ, Φₙ⟩` for
`ELDF`, where each step label `Iᵢ` is `(G, true)` (`(G, d)`) or `(G, false)` (`(G, m)`). -/
structure CanonicalPathELDF (PropVar : Type u) (Ag : Type v) where
  /-- Initial maximal `KBDM`-consistent set `Φ₀`. -/
  head : MCS_ELDF PropVar Ag
  /-- Finite sequence of tagged group transitions `(Iᵢ, Φᵢ)`. -/
  steps : List (ELDFStep Ag × MCS_ELDF PropVar Ag)

/-- Terminal maximal consistent set `tail(s)` of a canonical `ELDF`-path `s`. -/
def CanonicalPathELDF.tail (s : CanonicalPathELDF PropVar Ag) : MCS_ELDF PropVar Ag :=
  (s.steps.getLast?.map Prod.snd).getD s.head

/-- One-step extension of a canonical `ELDF`-path `s` by `(step, Ψ)`. -/
def CanonicalPathELDF.extend (s : CanonicalPathELDF PropVar Ag) (step : ELDFStep Ag)
    (Ψ : MCS_ELDF PropVar Ag) : CanonicalPathELDF PropVar Ag :=
  ⟨s.head, s.steps ++ [(step, Ψ)]⟩

@[simp] theorem CanonicalPathELDF.tail_mk_nil (w₀ : MCS_ELDF PropVar Ag) :
    (CanonicalPathELDF.mk w₀ []).tail = w₀ := rfl

@[simp] theorem CanonicalPathELDF.tail_extend (s : CanonicalPathELDF PropVar Ag)
    (step : ELDFStep Ag) (Ψ : MCS_ELDF PropVar Ag) : (s.extend step Ψ).tail = Ψ := by
  simp [CanonicalPathELDF.tail, CanonicalPathELDF.extend]

/-- Forward `(G, d)`-transition predicate between canonical `ELDF`-paths `s` and `t`. -/
def IsELDFDistForwardEdge (G : Group Ag) (s t : CanonicalPathELDF PropVar Ag) : Prop :=
  ∃ Ψ : MCS_ELDF PropVar Ag, t = s.extend (G, true) Ψ ∧
    (∀ χ, Formula.dist G χ ∈ s.tail.1 → χ ∈ Ψ.1) ∧
    (∀ χ, Formula.dist G χ ∈ Ψ.1 → χ ∈ s.tail.1)

/-- Forward `(G, m)`-transition predicate between canonical `ELDF`-paths `s` and `t`. -/
def IsELDFFieldForwardEdge (G : Group Ag) (s t : CanonicalPathELDF PropVar Ag) : Prop :=
  ∃ Ψ : MCS_ELDF PropVar Ag, t = s.extend (G, false) Ψ ∧
    (∀ χ, Formula.field G χ ∈ s.tail.1 → χ ∈ Ψ.1) ∧
    (∀ χ, Formula.field G χ ∈ Ψ.1 → χ ∈ s.tail.1)

/-- Definition 3.13: standard weighted similarity model for `ELDF`. -/
noncomputable def standardModelELDF (w₀ : MCS_ELDF PropVar Ag) :
    SimilarityModel.{u, v, max u v, v} PropVar Ag where
  World := CanonicalPathELDF PropVar Ag
  world_nonempty := ⟨⟨w₀, []⟩⟩
  Ability := Set Ag
  cap a := {H : Set Ag | a ∈ H}
  edge s t := by
    classical
    exact (⋃ G : Group Ag,
      if IsELDFDistForwardEdge G s t ∨ IsELDFDistForwardEdge G t s then
        ⋃ a ∈ G.carrier, {H : Set Ag | a ∈ H}
      else ∅) ∪
      (⋃ G : Group Ag,
        if IsELDFFieldForwardEdge G s t ∨ IsELDFFieldForwardEdge G t s then
          ⋂ a ∈ G.carrier, {H : Set Ag | a ∈ H}
        else ∅)
  val s := {p : PropVar | Formula.var p ∈ s.tail.1}
  positivity s t h := by
    classical
    have hemp : (∅ : Set Ag) ∈
        ((⋃ G : Group Ag,
          if IsELDFDistForwardEdge G s t ∨ IsELDFDistForwardEdge G t s then
            ⋃ a ∈ G.carrier, {H : Set Ag | a ∈ H}
          else ∅) ∪
        (⋃ G : Group Ag,
          if IsELDFFieldForwardEdge G s t ∨ IsELDFFieldForwardEdge G t s then
            ⋂ a ∈ G.carrier, {H : Set Ag | a ∈ H}
          else ∅)) := h.symm ▸ Set.mem_univ (∅ : Set Ag)
    rcases Set.mem_union _ _ _ |>.mp hemp with hd | hf
    · rcases Set.mem_iUnion.mp hd with ⟨G, hG⟩
      split_ifs at hG
      · rcases Set.mem_iUnion₂.mp hG with ⟨a, _, ha⟩; exact False.elim ha
      · exact False.elim hG
    · rcases Set.mem_iUnion.mp hf with ⟨G, hG⟩
      split_ifs at hG
      · obtain ⟨a, ha⟩ := G.exists_mem; exact False.elim (Set.mem_iInter₂.mp hG a ha)
      · exact False.elim hG
  symm s t := by
    ext H; simp only [Set.mem_union, Set.mem_iUnion]
    exact or_congr (exists_congr fun G ↦ by simp [or_comm])
      (exists_congr fun G ↦ by simp [or_comm])

private lemma eldf_step_eq_of_extend {s t : CanonicalPathELDF PropVar Ag}
    {I₁ I₂ : ELDFStep Ag} {Ψ₁ Ψ₂ : MCS_ELDF PropVar Ag}
    (h1 : t = s.extend I₁ Ψ₁ ∨ s = t.extend I₁ Ψ₁)
    (h2 : t = s.extend I₂ Ψ₂ ∨ s = t.extend I₂ Ψ₂) : I₁ = I₂ :=
  list_step_eq_of_append
    (h1.imp (congrArg CanonicalPathELDF.steps) (congrArg CanonicalPathELDF.steps))
    (h2.imp (congrArg CanonicalPathELDF.steps) (congrArg CanonicalPathELDF.steps))

private lemma eldf_dist_edge_group_unique {s t : CanonicalPathELDF PropVar Ag} {H₁ H₂ : Group Ag}
    (h1 : IsELDFDistForwardEdge H₁ s t ∨ IsELDFDistForwardEdge H₁ t s)
    (h2 : IsELDFDistForwardEdge H₂ s t ∨ IsELDFDistForwardEdge H₂ t s) : H₁ = H₂ := by
  rcases h1 with ⟨Ψ₁, h1, _⟩ | ⟨Ψ₁, h1, _⟩ <;> rcases h2 with ⟨Ψ₂, h2, _⟩ | ⟨Ψ₂, h2, _⟩
  · exact (Prod.mk.inj (eldf_step_eq_of_extend (Or.inl h1) (Or.inl h2))).1
  · exact (Prod.mk.inj (eldf_step_eq_of_extend (Or.inl h1) (Or.inr h2))).1
  · exact (Prod.mk.inj (eldf_step_eq_of_extend (Or.inr h1) (Or.inl h2))).1
  · exact (Prod.mk.inj (eldf_step_eq_of_extend (Or.inr h1) (Or.inr h2))).1

private lemma eldf_field_edge_group_unique {s t : CanonicalPathELDF PropVar Ag} {H₁ H₂ : Group Ag}
    (h1 : IsELDFFieldForwardEdge H₁ s t ∨ IsELDFFieldForwardEdge H₁ t s)
    (h2 : IsELDFFieldForwardEdge H₂ s t ∨ IsELDFFieldForwardEdge H₂ t s) : H₁ = H₂ := by
  rcases h1 with ⟨Ψ₁, h1, _⟩ | ⟨Ψ₁, h1, _⟩ <;> rcases h2 with ⟨Ψ₂, h2, _⟩ | ⟨Ψ₂, h2, _⟩
  · exact (Prod.mk.inj (eldf_step_eq_of_extend (Or.inl h1) (Or.inl h2))).1
  · exact (Prod.mk.inj (eldf_step_eq_of_extend (Or.inl h1) (Or.inr h2))).1
  · exact (Prod.mk.inj (eldf_step_eq_of_extend (Or.inr h1) (Or.inl h2))).1
  · exact (Prod.mk.inj (eldf_step_eq_of_extend (Or.inr h1) (Or.inr h2))).1

private lemma eldf_not_dist_and_field_edge {s t : CanonicalPathELDF PropVar Ag} {H₁ H₂ : Group Ag}
    (hd : IsELDFDistForwardEdge H₁ s t ∨ IsELDFDistForwardEdge H₁ t s)
    (hf : IsELDFFieldForwardEdge H₂ s t ∨ IsELDFFieldForwardEdge H₂ t s) : False := by
  rcases hd with ⟨Ψ₁, h1, _⟩ | ⟨Ψ₁, h1, _⟩ <;> rcases hf with ⟨Ψ₂, h2, _⟩ | ⟨Ψ₂, h2, _⟩
  · exact Bool.noConfusion (Prod.mk.inj (eldf_step_eq_of_extend (Or.inl h1) (Or.inl h2))).2
  · exact Bool.noConfusion (Prod.mk.inj (eldf_step_eq_of_extend (Or.inl h1) (Or.inr h2))).2
  · exact Bool.noConfusion (Prod.mk.inj (eldf_step_eq_of_extend (Or.inr h1) (Or.inl h2))).2
  · exact Bool.noConfusion (Prod.mk.inj (eldf_step_eq_of_extend (Or.inr h1) (Or.inr h2))).2

private lemma eldf_edge_eq_dist (w₀ : MCS_ELDF PropVar Ag) {s t : CanonicalPathELDF PropVar Ag}
    {H : Group Ag} (hor : IsELDFDistForwardEdge H s t ∨ IsELDFDistForwardEdge H t s) :
    (standardModelELDF w₀).edge s t = ⋃ a ∈ H.carrier, {K : Set Ag | a ∈ K} := by
  classical
  change ((⋃ G : Group Ag, if IsELDFDistForwardEdge G s t ∨ IsELDFDistForwardEdge G t s then
      ⋃ a ∈ G.carrier, {K : Set Ag | a ∈ K} else ∅) ∪
    (⋃ G : Group Ag, if IsELDFFieldForwardEdge G s t ∨ IsELDFFieldForwardEdge G t s then
      ⋂ a ∈ G.carrier, {K : Set Ag | a ∈ K} else ∅)) = ⋃ a ∈ H.carrier, {K : Set Ag | a ∈ K}
  ext K; simp only [Set.mem_union]; rw [Set.mem_iUnion, Set.mem_iUnion]
  refine ⟨fun hK ↦ ?_, fun hK ↦ Or.inl ⟨H, by rwa [ite_eq_left_iff.mpr fun h ↦ absurd hor h]⟩⟩
  rcases hK with ⟨H', hH'⟩ | ⟨H', hH'⟩ <;> split_ifs at hH' with hor'
  · exact eldf_dist_edge_group_unique hor hor' ▸ hH'
  · exact False.elim hH'
  · exact False.elim (eldf_not_dist_and_field_edge hor hor')
  · exact False.elim hH'

private lemma eldf_edge_eq_field (w₀ : MCS_ELDF PropVar Ag) {s t : CanonicalPathELDF PropVar Ag}
    {H : Group Ag} (hor : IsELDFFieldForwardEdge H s t ∨ IsELDFFieldForwardEdge H t s) :
    (standardModelELDF w₀).edge s t = ⋂ a ∈ H.carrier, {K : Set Ag | a ∈ K} := by
  classical
  change ((⋃ G : Group Ag, if IsELDFDistForwardEdge G s t ∨ IsELDFDistForwardEdge G t s then
      ⋃ a ∈ G.carrier, {K : Set Ag | a ∈ K} else ∅) ∪
    (⋃ G : Group Ag, if IsELDFFieldForwardEdge G s t ∨ IsELDFFieldForwardEdge G t s then
      ⋂ a ∈ G.carrier, {K : Set Ag | a ∈ K} else ∅)) = ⋂ a ∈ H.carrier, {K : Set Ag | a ∈ K}
  ext K; simp only [Set.mem_union]; rw [Set.mem_iUnion, Set.mem_iUnion]
  refine ⟨fun hK ↦ ?_, fun hK ↦ Or.inr ⟨H, by rwa [ite_eq_left_iff.mpr fun h ↦ absurd hor h]⟩⟩
  rcases hK with ⟨H', hH'⟩ | ⟨H', hH'⟩ <;> split_ifs at hH' with hor'
  · exact False.elim (eldf_not_dist_and_field_edge hor' hor)
  · exact False.elim hH'
  · exact eldf_field_edge_group_unique hor hor' ▸ hH'
  · exact False.elim hH'

private lemma eldf_dist_edge_mem_tail {s t : CanonicalPathELDF PropVar Ag} {H : Group Ag}
    {ψ : Formula PropVar Ag} (hor : IsELDFDistForwardEdge H s t ∨ IsELDFDistForwardEdge H t s)
    (hdist : Formula.dist H ψ ∈ s.tail.1) : ψ ∈ t.tail.1 := by
  rcases hor with ⟨Ψ, rfl, hto, _⟩ | ⟨Ψ, hs, _, hfrom⟩
  · simpa using hto ψ hdist
  · subst hs; exact hfrom ψ (by simpa using hdist)

private lemma eldf_field_edge_mem_tail {s t : CanonicalPathELDF PropVar Ag} {H : Group Ag}
    {ψ : Formula PropVar Ag} (hor : IsELDFFieldForwardEdge H s t ∨ IsELDFFieldForwardEdge H t s)
    (hfield : Formula.field H ψ ∈ s.tail.1) : ψ ∈ t.tail.1 := by
  rcases hor with ⟨Ψ, rfl, hto, _⟩ | ⟨Ψ, hs, _, hfrom⟩
  · simpa using hto ψ hfield
  · subst hs; exact hfrom ψ (by simpa using hfield)

/-- Lemma D.1: Truth Lemma for the standard model of `ELDF`. -/
theorem truth_lemma_ELDF (w₀ : MCS_ELDF PropVar Ag)
    (s : CanonicalPathELDF PropVar Ag) {φ : Formula PropVar Ag}
    (hlang : φ.inLanguage langELDF = true) :
    (standardModelELDF w₀).Satisfies s φ ↔ φ ∈ s.tail.1 := by
  classical
  induction φ generalizing s with
  | var p => rw [SimilarityModel.satisfies_var (standardModelELDF w₀) s p]; rfl
  | neg ψ ih => exact truth_neg_step hlang (ih s hlang)
  | imp ψ χ ihψ ihχ =>
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hlang
    exact truth_imp_step (by simp [hlang]) (ihψ s hlang.1) (ihχ s hlang.2)
  | know a ψ ih =>
    rw [SimilarityModel.satisfies_know (standardModelELDF w₀) s a ψ]
    refine ⟨fun hall ↦ ?_, fun hk t hcap ↦ ?_⟩
    · by_contra hnot
      refine modal_not_mem_contradiction (M := standardModelELDF w₀) (Formula.know a)
        (fun _ ↦ rfl) (know_map a) (know_dual_neg_mp a) (know_conjList a)
        (fun α ↦ .axB a α) (Γ := s.tail) (ψ := ψ) hlang hnot fun Δ hto hfrom ↦ ?_
      let t := s.extend (Group.singleton a, true) Δ
      have hedge : IsELDFDistForwardEdge (Group.singleton a) s t :=
        ⟨Δ, rfl, fun χ hχ ↦ hto χ (mcs_axD1_mp rfl s.tail.2 hχ),
          fun χ hχ ↦ hfrom χ (mcs_axD1_mp rfl Δ.2 hχ)⟩
      have hcap' : (standardModelELDF w₀).cap a ⊆ (standardModelELDF w₀).edge s t := by
        intro H hH; dsimp only [standardModelELDF] at hH ⊢
        refine Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨Group.singleton a, ?_⟩)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hedge) h]
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_singleton_self a, hH⟩
      exact ⟨t, hall t hcap', by simpa [t] using (ih t hlang).mp⟩
    · have ha : ({a} : Set Ag) ∈ (standardModelELDF w₀).edge s t := hcap (Set.mem_singleton a)
      dsimp only [standardModelELDF] at ha
      rcases Set.mem_union _ _ _ |>.mp ha with hd | hf
      · rcases Set.mem_iUnion.mp hd with ⟨G, hG⟩
        split_ifs at hG with hor
        · rcases Set.mem_iUnion₂.mp hG with ⟨b, hbG, hba⟩; cases hba
          exact (ih t hlang).mpr (eldf_dist_edge_mem_tail hor
            (mcs_axD1_mpr_axD2 rfl s.tail.2 (Group.singleton_subset_iff.mpr hbG) hk))
        · exact False.elim hG
      · rcases Set.mem_iUnion.mp hf with ⟨G, hG⟩
        split_ifs at hG with hor
        · have hGa : G ⊆ Group.singleton a := fun b hb ↦ by
            cases (Set.mem_iInter₂.mp hG b hb : b ∈ ({a} : Set Ag))
            exact Finset.mem_singleton_self a
          exact (ih t hlang).mpr (eldf_field_edge_mem_tail hor
            (mcs_axF1_mpr_axF2 rfl s.tail.2 hGa hk))
        · exact False.elim hG
  | dist G ψ ih =>
    simp only [Formula.inLanguage_dist, langELDF_hasD, Bool.true_and] at hlang
    rw [SimilarityModel.satisfies_dist (standardModelELDF w₀) s G ψ]
    refine ⟨fun hall ↦ ?_, fun hd t hcap ↦ ?_⟩
    · by_contra hnot
      refine modal_not_mem_contradiction (M := standardModelELDF w₀) (Formula.dist G)
        (fun _ ↦ by simp) (dist_map langELDF_hasD G) (dist_dual_neg_mp langELDF_hasD G)
        (dist_conjList langELDF_hasD G) (fun α ↦ .axBD langELDF_hasD G α) hlang hnot
        fun Δ hto hfrom ↦ ?_
      let t := s.extend (G, true) Δ
      have hedge : IsELDFDistForwardEdge G s t := ⟨Δ, rfl, hto, hfrom⟩
      have hcap' : (standardModelELDF w₀).distCap G ⊆ (standardModelELDF w₀).edge s t := by
        intro H hH; rw [SimilarityModel.distCap_def] at hH; dsimp only [standardModelELDF] at hH ⊢
        refine Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨G, ?_⟩)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hedge) h]; exact hH
      exact ⟨t, hall t hcap', by simpa [t] using (ih t hlang).mp⟩
    · obtain ⟨a₀, ha₀⟩ := G.exists_mem
      have huniv : (Set.univ : Set Ag) ∈ (standardModelELDF w₀).edge s t :=
        hcap (Set.mem_iUnion₂.mpr ⟨a₀, ha₀, trivial⟩)
      dsimp only [standardModelELDF] at huniv
      rcases Set.mem_union _ _ _ |>.mp huniv with hdu | hfu
      · rcases Set.mem_iUnion.mp hdu with ⟨H, hH⟩
        split_ifs at hH with hor
        · have hsub : (⋃ a ∈ G.carrier, {K : Set Ag | a ∈ K}) ⊆
              ⋃ b ∈ H.carrier, {K : Set Ag | b ∈ K} := eldf_edge_eq_dist w₀ hor ▸ hcap
          exact (ih t hlang).mpr (eldf_dist_edge_mem_tail hor
            (mcs_axD2 rfl s.tail.2 (group_subset_of_distCap_subset hsub) hd))
        · exact False.elim hH
      · rcases Set.mem_iUnion.mp hfu with ⟨H, hH⟩
        split_ifs at hH with hor
        · have hsub : (⋃ a ∈ G.carrier, {K : Set Ag | a ∈ K}) ⊆
              ⋂ b ∈ H.carrier, {K : Set Ag | b ∈ K} := eldf_edge_eq_field w₀ hor ▸ hcap
          obtain ⟨b₀, hGb₀, hHb₀⟩ := group_subset_singleton_of_distCap_subset_fieldCap hsub
          exact (ih t hlang).mpr (eldf_field_edge_mem_tail hor (mcs_axF1_mpr_axF2 rfl s.tail.2 hHb₀
            (mcs_axD1_mp rfl s.tail.2 (mcs_axD2 rfl s.tail.2 hGb₀ hd))))
        · exact False.elim hH
  | field G ψ ih =>
    simp only [Formula.inLanguage_field, langELDF_hasF, Bool.true_and] at hlang
    rw [SimilarityModel.satisfies_field (standardModelELDF w₀) s G ψ]
    refine ⟨fun hall ↦ ?_, fun hf t hcap ↦ ?_⟩
    · by_contra hnot
      refine modal_not_mem_contradiction (M := standardModelELDF w₀) (Formula.field G)
        (fun _ ↦ by simp) (field_map langELDF_hasF G) (field_dual_neg_mp langELDF_hasF G)
        (field_conjList langELDF_hasF G) (fun α ↦ .axBF langELDF_hasF G α) hlang hnot
        fun Δ hto hfrom ↦ ?_
      let t := s.extend (G, false) Δ
      have hedge : IsELDFFieldForwardEdge G s t := ⟨Δ, rfl, hto, hfrom⟩
      have hcap' : (standardModelELDF w₀).fieldCap G ⊆ (standardModelELDF w₀).edge s t := by
        intro H hH; rw [SimilarityModel.fieldCap_def] at hH; dsimp only [standardModelELDF] at hH ⊢
        refine Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨G, ?_⟩)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hedge) h]; exact hH
      exact ⟨t, hall t hcap', by simpa [t] using (ih t hlang).mp⟩
    · have hGmem : (G.carrier : Set Ag) ∈ (standardModelELDF w₀).edge s t :=
        hcap (Set.mem_iInter₂.mpr fun a ha ↦ ha)
      dsimp only [standardModelELDF] at hGmem
      rcases Set.mem_union _ _ _ |>.mp hGmem with hdu | hfu
      · rcases Set.mem_iUnion.mp hdu with ⟨J, hJ⟩
        split_ifs at hJ with hor
        · rcases Set.mem_iUnion₂.mp hJ with ⟨a, haJ, haG⟩
          exact (ih t hlang).mpr (eldf_dist_edge_mem_tail hor (mcs_axD1_mpr_axD2 rfl s.tail.2
            (Group.singleton_subset_iff.mpr haJ) (mcs_axF1_mp rfl s.tail.2
              (mcs_axF2 rfl s.tail.2 (Group.singleton_subset_iff.mpr haG) hf))))
        · exact False.elim hJ
      · rcases Set.mem_iUnion.mp hfu with ⟨H, hH⟩
        split_ifs at hH with hor
        · have hHG : H ⊆ G := fun b hb ↦ Set.mem_iInter₂.mp hH b hb
          exact (ih t hlang).mpr (eldf_field_edge_mem_tail hor (mcs_axF2 rfl s.tail.2 hHG hf))
        · exact False.elim hH
  | common _ _ => simp at hlang

/-- Theorem 3.14: strong completeness of `KBDM` for `ELDF`. -/
theorem strong_completeness_ELDF {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (hΦ : ∀ ψ ∈ Φ, ψ.inLanguage langELDF = true) (hφ : φ.inLanguage langELDF = true)
    (hent : SemanticallyEntails.{u, v, max u v, v} Φ φ) : SetProvable langELDF Φ φ :=
  strong_completeness_of_canonical_root standardModelELDF (fun w₀ ↦ ⟨w₀, []⟩)
    (fun w₀ {_} hθ ↦ truth_lemma_ELDF w₀ ⟨w₀, []⟩ hθ) hΦ hφ hent

end StandardModelELDF

end Papers.arxiv_2407_00687
