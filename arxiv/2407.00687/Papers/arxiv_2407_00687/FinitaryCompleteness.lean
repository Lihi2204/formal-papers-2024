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

public import Papers.arxiv_2407_00687.FinitaryClosure

/-!
# Finitary Standard-Model Completeness and Non-Compactness of Common Knowledge

Repaired Truth Lemma (Lemma 3.16 and Appendix E) over the group-closed finitary closure
`closedClosure`, weak completeness of $\mathbf{ELCDF}$ (Theorem 3.17) and its sublogics with
common knowledge ($\mathbf{ELC}$, $\mathbf{ELCD}$, $\mathbf{ELCF}$), and non-compactness of
common knowledge (Section 1 and Section 3.2.5).

## Main declarations

* `Papers.arxiv_2407_00687.truth_lemma_finitary`: repaired Truth Lemma (Lemma 3.16 and
  Appendix E) for any logic `L` with `L.hasC = true` over finite nonempty agent types.
* `Papers.arxiv_2407_00687.weak_completeness_finitary`,
  `Papers.arxiv_2407_00687.weak_completeness_ELCDF`,
  `Papers.arxiv_2407_00687.weak_completeness_ELC`,
  `Papers.arxiv_2407_00687.weak_completeness_ELCD`,
  `Papers.arxiv_2407_00687.weak_completeness_ELCF`: weak completeness (Theorem 3.17 and
  sublogics with common knowledge).
* `Papers.arxiv_2407_00687.not_compact_common_knowledge`: non-compactness of common knowledge
  (Section 1 and Section 3.2.5).

## Source correspondence

* Section 3.2.5 & Appendix E, Lemma 3.16 (`\label{lem:truthcdm}`, `main.tex` lines 694--709,
  926--934): `truth_lemma_finitary`.
* Section 3.2.5, Theorem 3.17 (lines 711--716): `weak_completeness_finitary`,
  `weak_completeness_ELCDF`, `weak_completeness_ELC`, `weak_completeness_ELCD`,
  `weak_completeness_ELCF`.
* Section 1 & Section 3.2.5 (lines 175, 669): `not_compact_common_knowledge`.
-/

public section

namespace Papers.arxiv_2407_00687

universe u v

/-! ### Modal Successors and Disjunctive Exhaustiveness -/

private def propVarOf {PropVar Ag : Type*} : Formula PropVar Ag → PropVar
  | .var p => p
  | .neg ψ | .know _ ψ | .common _ ψ | .dist _ ψ | .field _ ψ => propVarOf ψ
  | .imp ψ _ => propVarOf ψ

private structure ModalOp {PropVar Ag : Type*} (L : Language) where
  box : Formula PropVar Ag → Formula PropVar Ag
  map : ∀ {α β : Formula PropVar Ag}, Provable L (α.imp β) → Provable L ((box α).imp (box β))
  conjList : ∀ (p₀ : PropVar) (Γ : List (Formula PropVar Ag)),
    Provable L ((Formula.conjList p₀ (Γ.map box)).imp (box (Formula.conjList p₀ Γ)))
  axB : ∀ (α : Formula PropVar Ag), Provable L (α.imp (box (box α.neg).neg))

private def knowOp {PropVar Ag : Type*} (L : Language) (a : Ag) :
    ModalOp (PropVar := PropVar) (Ag := Ag) L where
  box := Formula.know a; map := know_map a; conjList := know_conjList a; axB := .axB a

private def distOp {PropVar Ag : Type*} (L : Language) (hD : L.hasD = true) (G : Group Ag) :
    ModalOp (PropVar := PropVar) (Ag := Ag) L where
  box := Formula.dist G; map := dist_map hD G; conjList := dist_conjList hD G; axB := .axBD hD G

private def fieldOp {PropVar Ag : Type*} (L : Language) (hF : L.hasF = true) (G : Group Ag) :
    ModalOp (PropVar := PropVar) (Ag := Ag) L where
  box := Formula.field G; map := field_map hF G; conjList := field_conjList hF G; axB := .axBF hF G

private lemma conjList_pull {PropVar Ag : Type*} {L : Language} (p₀ : PropVar)
    (P Q : Formula PropVar Ag → Prop) (R : Formula PropVar Ag → Formula PropVar Ag → Prop)
    (ψ : Formula PropVar Ag) :
    ∀ L' : List (Formula PropVar Ag),
      (∀ θ ∈ L', θ = ψ ∨ ∃ η β, P η ∧ Q β ∧ R η β ∧ Provable L (β.imp θ)) →
      ∃ M : List (Formula PropVar Ag × Formula PropVar Ag),
        (∀ x ∈ M, P x.1 ∧ Q x.2 ∧ R x.1 x.2) ∧
        Provable L ((Formula.conjList p₀ (M.map Prod.snd)).imp (ψ.imp (Formula.conjList p₀ L')))
  | [], _ => ⟨[], by simp, .ax1 (Formula.topOf p₀) ψ⟩
  | θ :: L', hexL => by
    rcases conjList_pull p₀ P Q R ψ L'
      (fun η hη ↦ hexL η (List.mem_cons_of_mem θ hη)) with ⟨M, hM, hpM⟩
    rcases hexL θ List.mem_cons_self with hEq | ⟨η, β, hηP, hβQ, hR, hβθ⟩
    · subst hEq
      refine ⟨M, hM, ?_⟩
      have hid : Provable L ((Formula.conjList p₀ (M.map Prod.snd)).imp (θ.imp θ)) :=
        .mp (.ax1 _ _) (provable_id L θ)
      exact provable_imp_mp (provable_imp_trans hid (provable_imp_and_pair L θ θ _)) hpM
    · refine ⟨(η, β) :: M, fun ξ hξ ↦ (List.mem_cons.mp hξ).elim (· ▸ ⟨hηP, hβQ, hR⟩) (hM ξ), ?_⟩
      have hleft : Provable L
          ((Formula.conjList p₀ (((η, β) :: M).map Prod.snd)).imp (ψ.imp θ)) :=
        provable_imp_trans (provable_imp_trans (provable_and_left L _ _) hβθ) (.ax1 θ ψ)
      have hright : Provable L
          ((Formula.conjList p₀ (((η, β) :: M).map Prod.snd)).imp
            (ψ.imp (Formula.conjList p₀ L'))) :=
        provable_imp_trans (provable_and_right L _ _) hpM
      exact provable_imp_mp (provable_imp_trans hleft (provable_imp_and_pair L ψ θ _)) hright

private lemma exists_modal_successor_in {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} (hS_neg : ∀ {χ}, χ ∈ S → χ.singleNeg ∈ S)
    (op : ModalOp (PropVar := PropVar) (Ag := Ag) L) (hS_box : ∀ {χ}, op.box χ ∈ S → χ ∈ S)
    (Γ : MaxConsistentWorldIn L S) {ψ : Formula PropVar Ag}
    (hboxψS : op.box ψ ∈ S) (hnot : op.box ψ ∉ Γ.1) :
    ∃ Δ : MaxConsistentWorldIn L S,
      ψ.singleNeg ∈ Δ.1 ∧
      (∀ χ : Formula PropVar Ag, op.box χ ∈ Γ.1 → χ ∈ Δ.1) ∧
      (∀ χ : Formula PropVar Ag, op.box χ ∈ Δ.1 → χ ∈ Γ.1) := by
  let p₀ := propVarOf ψ
  let S₀ : Set (Formula PropVar Ag) :=
    insert ψ.singleNeg ({χ | op.box χ ∈ Γ.1} ∪
      {(op.box χ).singleNeg | (χ : Formula PropVar Ag) (_ : op.box χ ∈ S)
        (_ : ∃ α ∈ Γ.1, Provable L (α.imp χ.neg))})
  have hS₀sub : S₀ ⊆ S := by
    intro θ hθ; rcases Set.mem_insert_iff.mp hθ with rfl | hrest
    · exact hS_neg (hS_box hboxψS)
    · rcases hrest with hχ | ⟨_, hboxS, _, rfl⟩
      · exact hS_box (Γ.2.1 hχ)
      · exact hS_neg hboxS
  have hS₀con : IsConsistent L S₀ := by
    intro ⟨α, hα1, hα2⟩
    have hbot : SetProvable L S₀ ψ :=
      setProvable_mp (setProvable_mp
        (setProvable_of_provable (provable_exFalso L α ψ)) hα2) hα1
    rcases (setProvable_iff_exists_conjList p₀).mp hbot with ⟨L₀, hL₀, hpL₀⟩
    have hex : ∀ θ ∈ L₀, θ = ψ.singleNeg ∨
        ∃ η β, η ∈ Γ.1 ∧ True ∧ Provable L (η.imp (op.box β)) ∧ Provable L (β.imp θ) := by
      intro θ hθ; rcases Set.mem_insert_iff.mp (hL₀ θ hθ) with hEq | hrest
      · exact Or.inl hEq
      · rcases hrest with hχ | ⟨χ, _, ⟨η, hηΓ, hηχ⟩, hEq⟩
        · exact Or.inr ⟨op.box θ, θ, hχ, trivial, provable_id L _, provable_id L _⟩
        · refine Or.inr ⟨η, (op.box η.neg).neg, hηΓ, trivial, op.axB η, hEq ▸ ?_⟩
          have h1 : Provable L ((op.box χ).imp (op.box η.neg)) :=
            op.map (provable_imp_trans (provable_dni L χ) (provable_contrapose hηχ))
          exact provable_imp_trans (provable_contrapose h1)
            (provable_neg_imp_singleNeg L (op.box χ))
    rcases conjList_pull p₀ (· ∈ Γ.1) (fun _ ↦ True)
      (fun η β ↦ Provable L (η.imp (op.box β))) ψ.singleNeg L₀ hex with ⟨M, hM, hpM⟩
    have hlift : Provable L (((Formula.conjList p₀ L₀).imp ψ).imp
        (ψ.singleNeg.imp ((Formula.conjList p₀ L₀).imp ψ))) :=
      .ax1 ((Formula.conjList p₀ L₀).imp ψ) ψ.singleNeg
    have hsnψ : Provable L
        ((Formula.conjList p₀ (M.map Prod.snd)).imp (ψ.singleNeg.imp ψ)) :=
      .mp (provable_imp_right (γ := Formula.conjList p₀ (M.map Prod.snd))
        (.mp (.ax2 ψ.singleNeg (Formula.conjList p₀ L₀) ψ) (.mp hlift hpL₀))) hpM
    have hpMψ : Provable L ((Formula.conjList p₀ (M.map Prod.snd)).imp ψ) :=
      provable_imp_trans
        (provable_imp_swap (provable_imp_trans (provable_neg_imp_singleNeg L ψ)
          (provable_imp_swap hsnψ)))
        (provable_peirce_neg L ψ)
    have hk1 : Provable L ((Formula.conjList p₀ ((M.map Prod.snd).map op.box)).imp (op.box ψ)) :=
      provable_imp_trans (op.conjList p₀ _) (op.map hpMψ)
    have hk0 : Provable L
        ((Formula.conjList p₀ (M.map Prod.fst)).imp
          (Formula.conjList p₀ ((M.map Prod.snd).map op.box))) := by
      clear hpM hsnψ hpMψ hk1
      induction M with
      | nil => exact provable_id L _
      | cons x M ih =>
        exact provable_and_pair
          (provable_imp_trans (provable_and_left L _ _) (hM x List.mem_cons_self).2.2)
          (provable_imp_trans (provable_and_right L _ _)
            (ih fun y hy ↦ hM y (List.mem_cons_of_mem x hy)))
    exact hnot (Γ.2.mem_of_setProvable hboxψS
      ((setProvable_iff_exists_conjList p₀).mpr ⟨M.map Prod.fst, fun ξ hξ ↦ by
        rcases List.mem_map.mp hξ with ⟨x, hx, rfl⟩; exact (hM x hx).1,
        provable_imp_trans hk0 hk1⟩))
  obtain ⟨Δ, hS₀Δ, hΔmcs⟩ := exists_maxConsistentIn hS₀sub hS₀con
  refine ⟨⟨Δ, hΔmcs⟩, hS₀Δ (Or.inl rfl), fun χ hχ ↦ hS₀Δ (Or.inr (Or.inl hχ)), fun χ hχ ↦ ?_⟩
  have hboxS : op.box χ ∈ S := hΔmcs.1 hχ
  have hχS : χ ∈ S := hS_box hboxS
  by_contra hχΓ
  have hsnΔ : (op.box χ).singleNeg ∈ Δ :=
    hS₀Δ (Or.inr (Or.inr ⟨χ, hboxS,
      ⟨χ.singleNeg, (Γ.2.singleNeg_mem_iff hχS (hS_neg hχS)).mpr hχΓ,
        provable_singleNeg_imp_neg L χ⟩, rfl⟩))
  exact hΔmcs.2.1 ⟨op.box χ, setProvable_mem hχ,
    setProvable_mp (setProvable_of_provable (provable_singleNeg_imp_neg L (op.box χ)))
      (setProvable_mem hsnΔ)⟩

private lemma provable_or_inl {PropVar Ag : Type*} (L : Language) (φ ψ : Formula PropVar Ag) :
    Provable L (φ.imp (φ.or ψ)) := provable_imp_swap (provable_exFalso L φ ψ)

private lemma provable_or_inr {PropVar Ag : Type*} (L : Language) (φ ψ : Formula PropVar Ag) :
    Provable L (ψ.imp (φ.or ψ)) := .ax1 ψ φ.neg

private lemma provable_or_elim {PropVar Ag : Type*} {L : Language} {φ ψ χ : Formula PropVar Ag}
    (h1 : Provable L (φ.imp χ)) (h2 : Provable L (ψ.imp χ)) :
    Provable L ((φ.or ψ).imp χ) := by
  have hneg1 : Provable L ((φ.or ψ).imp (χ.neg.imp φ.neg)) :=
    .mp (.ax1 (χ.neg.imp φ.neg) (φ.or ψ)) (provable_contrapose h1)
  have hneg2 : Provable L ((φ.or ψ).imp (χ.neg.imp φ.neg.neg)) :=
    provable_imp_trans (provable_imp_right (γ := φ.neg) h2) (provable_contrapose_imp L φ.neg χ)
  have hstep1 : Provable L ((χ.neg.imp φ.neg.neg).imp (χ.neg.imp (φ.neg.imp χ))) :=
    provable_imp_right (γ := χ.neg) (provable_exFalso L φ.neg χ)
  have hbot1 : Provable L ((φ.or ψ).imp (χ.neg.imp (φ.neg.imp χ))) :=
    .mp (provable_imp_right (γ := φ.or ψ) hstep1) hneg2
  have hstep2 : Provable L ((χ.neg.imp (φ.neg.imp χ)).imp ((χ.neg.imp φ.neg).imp (χ.neg.imp χ))) :=
    .ax2 χ.neg φ.neg χ
  have hbot : Provable L ((φ.or ψ).imp (χ.neg.imp χ)) :=
    provable_imp_mp (.mp (provable_imp_right (γ := φ.or ψ) hstep2) hbot1) hneg1
  exact provable_imp_trans hbot (provable_peirce_neg L χ)

private lemma provable_disjList_mem {PropVar Ag : Type*} {L : Language} {p₀ : PropVar}
    {l : List (Formula PropVar Ag)} {χ : Formula PropVar Ag} (hχ : χ ∈ l) :
    Provable L (χ.imp (Formula.disjList p₀ l)) := by
  induction l with
  | nil => cases hχ
  | cons θ l ih =>
    rcases List.mem_cons.mp hχ with rfl | htail
    · exact provable_or_inl L χ (Formula.disjList p₀ l)
    · exact provable_imp_trans (ih htail) (provable_or_inr L θ (Formula.disjList p₀ l))

private lemma provable_disjList_elim {PropVar Ag : Type*} {L : Language} {p₀ : PropVar}
    {l : List (Formula PropVar Ag)} {ψ : Formula PropVar Ag}
    (h : ∀ χ ∈ l, Provable L (χ.imp ψ)) :
    Provable L ((Formula.disjList p₀ l).imp ψ) := by
  induction l with
  | nil =>
    rw [Formula.disjList_nil, Formula.botOf_def]
    exact .mp (provable_imp_swap (provable_exFalso L (Formula.topOf p₀) ψ)) (provable_topOf L p₀)
  | cons χ l ih =>
    exact provable_or_elim (h χ List.mem_cons_self)
      (ih fun θ hθ ↦ h θ (List.mem_cons_of_mem χ hθ))

private lemma consistent_insert_neg_of_not_provable {PropVar Ag : Type*} {L : Language}
    {φ : Formula PropVar Ag} (hnot : ¬ Provable L φ) :
    IsConsistent L ({φ.neg} : Set (Formula PropVar Ag)) := by
  intro ⟨ψ, hψ1, hψ2⟩
  have h1 : SetProvable L (insert φ.neg ∅) ψ := by simpa using hψ1
  have h2 : SetProvable L (insert φ.neg ∅) ψ.neg := by simpa using hψ2
  have hneg_imp : SetProvable L ∅ (φ.neg.imp φ) :=
    setProvable_insert_iff.mp
      (setProvable_mp (setProvable_mp
        (setProvable_of_provable (provable_exFalso L ψ φ)) h2) h1)
  exact hnot (setProvable_empty_iff.mp
    (setProvable_mp (setProvable_of_provable (provable_peirce_neg L φ)) hneg_imp))

private lemma exists_mcs_extending_consistent {PropVar Ag : Type*}
    {L : Language} {S : Set (Formula PropVar Ag)} (hS_neg : ∀ {χ}, χ ∈ S → χ.singleNeg ∈ S)
    {Φ : Set (Formula PropVar Ag)} (hcon : IsConsistent L Φ) :
    ∀ l : List (Formula PropVar Ag), (∀ ξ ∈ l, ξ ∈ S) →
      ∃ Ψ : Set (Formula PropVar Ag),
        Ψ ⊆ S ∧ IsConsistent L (Φ ∪ Ψ) ∧ ∀ χ ∈ l, χ ∈ Ψ ∨ χ.singleNeg ∈ Ψ
  | [], _ => ⟨∅, Set.empty_subset S, by simpa using hcon, by simp⟩
  | χ :: l, hl => by
    have hχS : χ ∈ S := hl χ List.mem_cons_self
    rcases exists_mcs_extending_consistent hS_neg hcon l
      (fun ξ hξ ↦ hl ξ (List.mem_cons_of_mem χ hξ)) with ⟨Ψ, hΨsub, hΨcon, hΨtot⟩
    have hunion : ∀ ζ : Formula PropVar Ag, Φ ∪ insert ζ Ψ = insert ζ (Φ ∪ Ψ) := fun ζ ↦ by
      ext; simp
    rcases isConsistent_insert_or_neg hΨcon χ with h1 | h2
    · refine ⟨insert χ Ψ, Set.insert_subset hχS hΨsub, hunion χ ▸ h1, fun θ hθ ↦ ?_⟩
      rcases List.mem_cons.mp hθ with hEq | hθl
      · exact Or.inl (hEq ▸ Set.mem_insert χ Ψ)
      · exact (hΨtot θ hθl).imp (Set.mem_insert_of_mem χ) (Set.mem_insert_of_mem χ)
    · have h2' : IsConsistent L (insert χ.singleNeg (Φ ∪ Ψ)) := by
        intro ⟨α, hα1, hα2⟩
        have hsn_of_neg : SetProvable L (insert χ.neg (Φ ∪ Ψ)) χ.singleNeg :=
          setProvable_mp (setProvable_of_provable (provable_neg_imp_singleNeg L χ))
            (setProvable_mem (Set.mem_insert χ.neg (Φ ∪ Ψ)))
        have hlift : ∀ {β : Formula PropVar Ag},
            SetProvable L (insert χ.singleNeg (Φ ∪ Ψ)) β →
            SetProvable L (insert χ.neg (Φ ∪ Ψ)) β := fun hβ ↦
          setProvable_mp (setProvable_weaken (Set.subset_insert _ _)
            (setProvable_insert_iff.mp hβ)) hsn_of_neg
        exact h2 ⟨α, hlift hα1, hlift hα2⟩
      refine ⟨insert χ.singleNeg Ψ, Set.insert_subset (hS_neg hχS) hΨsub,
        hunion χ.singleNeg ▸ h2', fun θ hθ ↦ ?_⟩
      rcases List.mem_cons.mp hθ with hEq | hθl
      · exact Or.inr (hEq ▸ Set.mem_insert χ.singleNeg Ψ)
      · exact (hΨtot θ hθl).imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)

private lemma provable_conjList_neg_imp_of_disjList {PropVar Ag : Type*} (L : Language)
    (p₀ : PropVar) (δ : Formula PropVar Ag) :
    ∀ l : List (Formula PropVar Ag),
      Provable L ((δ.or (Formula.disjList p₀ l)).imp
        ((Formula.conjList p₀ (l.map Formula.neg)).imp δ))
  | [] => by
    rw [Formula.disjList_nil, List.map_nil, Formula.conjList_nil, Formula.botOf_def]
    exact provable_or_elim (.ax1 δ (Formula.topOf p₀)) (provable_exFalso L (Formula.topOf p₀) δ)
  | χ :: l => by
    rw [Formula.disjList_cons, List.map_cons, Formula.conjList_cons]
    have ih := provable_conjList_neg_imp_of_disjList L p₀ δ l
    let D := δ.or (χ.or (Formula.disjList p₀ l))
    let C := Formula.conjList p₀ (l.map Formula.neg)
    have hstep1 : Provable L (D.imp (χ.neg.imp (δ.or (Formula.disjList p₀ l)))) :=
      provable_or_elim
        (provable_imp_trans (provable_or_inl L δ (Formula.disjList p₀ l)) (.ax1 _ χ.neg))
        (provable_imp_right (γ := χ.neg) (provable_or_inr L δ (Formula.disjList p₀ l)))
    have hcomb : Provable L (D.imp (χ.neg.imp (C.imp δ))) :=
      provable_imp_trans hstep1 (provable_imp_right (γ := χ.neg) ih)
    have hswap1 : Provable L (χ.neg.imp (D.imp (C.imp δ))) := provable_imp_swap hcomb
    have hswap2 : Provable L (χ.neg.imp (C.imp (D.imp δ))) :=
      .mp (provable_imp_right (γ := χ.neg) (provable_imp_swap_imp L D C δ)) hswap1
    have hswap : Provable L ((χ.neg.and C).imp (D.imp δ)) :=
      provable_imp_mp (provable_imp_trans (provable_and_left L χ.neg C) hswap2)
        (provable_and_right L χ.neg C)
    exact provable_imp_swap hswap

/-! ### Edge-Compatibility Lemmas and Finitary Truth Lemma -/

private lemma cap_edge_mem_closedClosure {PropVar Ag : Type*} {L : Language}
    {θ : Formula PropVar Ag} (w₀ : MaxConsistentWorldIn L {χ | closedClosure L θ χ})
    {s t : CanonicalPathELCDFIn L {χ | closedClosure L θ χ}} {a : Ag}
    (hcap : (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).cap a ⊆
      (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).edge s t)
    {ψ : Formula PropVar Ag} (hk : Formula.know a ψ ∈ s.tail.1) : ψ ∈ t.tail.1 := by
  have ha : ({a} : Set Ag) ∈ directedPathEdge s t ∪ directedPathEdge t s :=
    hcap (show ({a} : Set Ag) ∈ (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).cap a from
      Set.mem_singleton a)
  have hbranch : ∀ {u v : CanonicalPathELCDFIn L {χ | closedClosure L θ χ}},
      ({a} : Set Ag) ∈ directedPathEdge u v →
      (∀ χ, Formula.know a χ ∈ u.tail.1 → χ ∈ v.tail.1) ∧
      (∀ χ, Formula.know a χ ∈ v.tail.1 → χ ∈ u.tail.1) := by
    intro u v huv
    have hdir : ∀ {w₁ w₂ : CanonicalPathELCDFIn L {χ | closedClosure L θ χ}},
        (∃ G : Group Ag, L.hasD = true ∧
          (∀ χ, Formula.dist G χ ∈ w₁.tail.1 → χ ∈ w₂.tail.1) ∧
          (∀ χ, Formula.dist G χ ∈ w₂.tail.1 → χ ∈ w₁.tail.1) ∧
          ({a} : Set Ag) ∈ (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).distCap G) ∨
        (∃ b : Ag, L.hasD = false ∧
          (∀ χ, Formula.know b χ ∈ w₁.tail.1 → χ ∈ w₂.tail.1) ∧
          (∀ χ, Formula.know b χ ∈ w₂.tail.1 → χ ∈ w₁.tail.1) ∧
          ({a} : Set Ag) ∈ (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).cap b) ∨
        (∃ G : Group Ag, L.hasF = true ∧
          (∀ χ, Formula.field G χ ∈ w₁.tail.1 → χ ∈ w₂.tail.1) ∧
          (∀ χ, Formula.field G χ ∈ w₂.tail.1 → χ ∈ w₁.tail.1) ∧
          ({a} : Set Ag) ∈ (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).fieldCap G) →
        ∀ χ, Formula.know a χ ∈ w₁.tail.1 → χ ∈ w₂.tail.1 := by
      intro w₁ w₂ hcases χ hχ
      have hχS : closedClosure L θ (Formula.know a χ) := w₁.tail.2.1 hχ
      rcases hcases with ⟨G, hD, h1d, _, hG⟩ | ⟨b, _, h1k, _, hb⟩ | ⟨G, hF, h1f, _, hG⟩
      · rcases ((standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).mem_distCap_iff
            G ({a} : Set Ag)).mp hG with ⟨c, hcG, hca⟩
        rw [standardModelELCDFIn_cap] at hca
        have hca' : c = a := Set.mem_singleton_iff.mp hca
        subst hca'
        have hdistS : closedClosure L θ (Formula.dist G χ) :=
          closedClosure.dist_group hD (closedClosure.know_dist hD hχS)
        exact h1d χ (w₁.tail.2.mem_of_setProvable hdistS
          (setProvable_mp (setProvable_of_provable
            (provable_imp_trans (.axD1_mpr hD c χ)
              (.axD2 hD (Group.singleton_subset_iff.mpr hcG) χ)))
            (setProvable_mem hχ)))
      · rw [standardModelELCDFIn_cap] at hb
        have hba : b = a := Set.mem_singleton_iff.mp hb
        subst hba; exact h1k χ hχ
      · have hGa : G = Group.singleton a := by
          ext c; simp only [Group.mem_carrier, Group.mem_singleton_iff]
          have hmem := ((standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).mem_fieldCap_iff
            G ({a} : Set Ag)).mp hG
          simp only [standardModelELCDFIn_cap] at hmem
          exact ⟨fun hcG ↦ Set.mem_singleton_iff.mp (hmem c hcG), fun hca ↦ by
            obtain ⟨d, hdG⟩ := G.exists_mem
            have hda : d = a := Set.mem_singleton_iff.mp (hmem d hdG)
            rw [hca, ← hda]; exact hdG⟩
        subst hGa
        exact h1f χ (w₁.tail.2.mem_of_setProvable (closedClosure.know_field hF hχS)
          (setProvable_mp (setProvable_of_provable (.axF1_mpr hF a χ)) (setProvable_mem hχ)))
    have hc := directedEdge_cases w₀ huv
    refine ⟨hdir hc, hdir ?_⟩
    rcases hc with ⟨G, hD, h1d, h2d, hG⟩ | ⟨b, hD, h1k, h2k, hb⟩ | ⟨G, hF, h1f, h2f, hG⟩
    · exact Or.inl ⟨G, hD, h2d, h1d, hG⟩
    · exact Or.inr (Or.inl ⟨b, hD, h2k, h1k, hb⟩)
    · exact Or.inr (Or.inr ⟨G, hF, h2f, h1f, hG⟩)
  exact ha.elim (fun hst ↦ (hbranch hst).1 ψ hk) (fun hts ↦ (hbranch hts).2 ψ hk)

private lemma exists_cap_successor_closedClosure {PropVar Ag : Type*} {L : Language}
    {θ : Formula PropVar Ag} (w₀ : MaxConsistentWorldIn L {χ | closedClosure L θ χ})
    (u : CanonicalPathELCDFIn L {χ | closedClosure L θ χ}) (a : Ag)
    {ψ : Formula PropVar Ag} (hkS : closedClosure L θ (Formula.know a ψ))
    (hknot : Formula.know a ψ ∉ u.tail.1) :
    ∃ t : CanonicalPathELCDFIn L {χ | closedClosure L θ χ},
      (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).cap a ⊆
        (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).edge u t ∧
      ψ.singleNeg ∈ t.tail.1 := by
  have hS_neg : ∀ {χ}, χ ∈ ({ξ | closedClosure L θ ξ} : Set (Formula PropVar Ag)) →
      χ.singleNeg ∈ ({ξ | closedClosure L θ ξ} : Set (Formula PropVar Ag)) :=
    fun h ↦ closedClosure.singleNeg h
  cases hD : L.hasD
  · obtain ⟨Δ, hψsn, h1, h2⟩ :=
      exists_modal_successor_in hS_neg (knowOp L a) closedClosure.sub_know u.tail hkS hknot
    exact ⟨u.extend (Group.singleton a, true) Δ,
      know_cap_subset_edge_of_extend w₀ hD u a Δ h1 h2, by simpa using hψsn⟩
  · have hdS : closedClosure L θ (Formula.dist (Group.singleton a) ψ) :=
      closedClosure.know_dist hD hkS
    have hdnot : Formula.dist (Group.singleton a) ψ ∉ u.tail.1 := fun hd ↦
      hknot (u.tail.2.mem_of_setProvable hkS
        (setProvable_mp (setProvable_of_provable (.axD1_mp hD a ψ)) (setProvable_mem hd)))
    obtain ⟨Δ, hψsn, h1, h2⟩ :=
      exists_modal_successor_in hS_neg (distOp L hD (Group.singleton a))
        closedClosure.sub_dist u.tail hdS hdnot
    refine ⟨u.extend (Group.singleton a, true) Δ, fun X hX ↦ ?_, by simpa using hψsn⟩
    exact distCap_subset_edge_of_extend w₀ hD u (Group.singleton a) Δ h1 h2
      (((standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).mem_distCap_iff
        (Group.singleton a) X).mpr ⟨a, Group.mem_singleton_iff.mpr rfl, hX⟩)

private noncomputable def hatOfWorld {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} [Fintype S] (p₀ : PropVar)
    (Γ : MaxConsistentWorldIn L S) : Formula PropVar Ag := by
  classical
  exact Formula.conjList p₀ ((Finset.univ.filter fun x : S ↦ x.1 ∈ Γ.1).toList.map Subtype.val)

private lemma hatOfWorld_eq {PropVar Ag : Type*} {L : Language}
    {S : Set (Formula PropVar Ag)} [Fintype S] (p₀ : PropVar)
    (Γ : MaxConsistentWorldIn L S) [DecidablePred fun x : S ↦ x.1 ∈ Γ.1] :
    hatOfWorld p₀ Γ =
      Formula.conjList p₀ ((Finset.univ.filter fun x : S ↦ x.1 ∈ Γ.1).toList.map Subtype.val) := by
  classical
  unfold hatOfWorld; congr 4

private lemma hat_disj_univ_provable {PropVar Ag : Type*}
    {L : Language} {S : Set (Formula PropVar Ag)} [Fintype S]
    (hS_neg : ∀ {χ}, χ ∈ S → χ.singleNeg ∈ S) (p₀ : PropVar)
    [Fintype (MaxConsistentWorldIn L S)] :
    Provable L
      (Formula.disjList p₀ (Finset.univ.toList.map (hatOfWorld (L := L) (S := S) p₀))) := by
  classical
  by_contra hno_univ
  obtain ⟨Ψ, hΨS, hΨcon, hΨtot⟩ :=
    exists_mcs_extending_consistent hS_neg (consistent_insert_neg_of_not_provable hno_univ)
      (Finset.univ.toList.map Subtype.val) (fun ξ hξ ↦ by
        rcases List.mem_map.mp hξ with ⟨x, _, rfl⟩; exact x.2)
  have hΨmcs : IsMaxConsistentIn L S Ψ := by
    refine ⟨hΨS, fun ⟨α, h1, h2⟩ ↦ hΨcon ⟨α,
      setProvable_weaken Set.subset_union_right h1,
      setProvable_weaken Set.subset_union_right h2⟩, fun Θ hΨΘ hΘS hΘcon ↦ ?_⟩
    ext χ; refine ⟨fun hχΘ ↦ ?_, fun hχΨ ↦ hΨΘ hχΨ⟩
    have hmemL : χ ∈ Finset.univ.toList.map (Subtype.val : S → Formula PropVar Ag) :=
      List.mem_map.mpr ⟨⟨χ, hΘS hχΘ⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    rcases hΨtot χ hmemL with h1 | h2
    · exact h1
    · exact False.elim (hΘcon ⟨χ, setProvable_mem hχΘ,
        setProvable_mp (setProvable_of_provable (provable_singleNeg_imp_neg L χ))
          (setProvable_mem (hΨΘ h2))⟩)
  let Γ₀ : MaxConsistentWorldIn L S := ⟨Ψ, hΨmcs⟩
  have hhat_prov : SetProvable L Ψ (hatOfWorld p₀ Γ₀) := by
    rw [hatOfWorld_eq]
    exact (setProvable_iff_exists_conjList p₀).mpr
      ⟨(Finset.univ.filter fun x : S ↦ x.1 ∈ Ψ).toList.map Subtype.val,
        fun η hη ↦ by
          rcases List.mem_map.mp hη with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2,
        provable_id L _⟩
  exact hΨcon ⟨_, setProvable_mp
    (setProvable_of_provable (provable_disjList_mem
      (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ Γ₀)))))
    (setProvable_weaken Set.subset_union_right hhat_prov),
    setProvable_mem (Set.mem_union_left Ψ rfl)⟩

/-- Repaired Truth Lemma (Lemma 3.16 / `lem:truthcdm` and Appendix E): for any logic `L` with
common knowledge (`L.hasC = true`) over a finite set of agents, membership in `s.tail`
coincides with truth at `s` in `standardModelELCDFIn L {χ | closedClosure L θ χ} w₀` for all
`φ` in `closedClosure L θ`. -/
theorem truth_lemma_finitary {PropVar : Type u} {Ag : Type v} [Finite Ag]
    {L : Language} (hC : L.hasC = true) {θ : Formula PropVar Ag}
    (hθ : θ.inLanguage L = true)
    (w₀ : MaxConsistentWorldIn L {χ | closedClosure L θ χ})
    (s : (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).World)
    {φ : Formula PropVar Ag} (hφ : closedClosure L θ φ) :
    (standardModelELCDFIn L {χ | closedClosure L θ χ} w₀).Satisfies s φ ↔ φ ∈ s.tail.1 := by
  classical
  let _ : Fintype Ag := Fintype.ofFinite Ag
  let S : Set (Formula PropVar Ag) := {χ | closedClosure L θ χ}
  let _ : Finite S := finite_closedClosure L θ
  let _ : Fintype S := Fintype.ofFinite S
  have hS_neg : ∀ {χ}, χ ∈ S → χ.singleNeg ∈ S := fun h ↦ closedClosure.singleNeg h
  induction φ generalizing s with
  | var p => rw [SimilarityModel.satisfies_var]; rfl
  | neg ψ ih =>
    have hψ : ψ ∈ S := closedClosure.sub_neg hφ
    rw [SimilarityModel.satisfies_neg]
    exact (ih s hψ).not.trans (s.tail.2.neg_mem_iff hψ hφ).symm
  | imp ψ χ ihψ ihχ =>
    have hψ : ψ ∈ S := closedClosure.sub_imp_left hφ
    have hχ : χ ∈ S := closedClosure.sub_imp_right hφ
    rw [SimilarityModel.satisfies_imp]
    refine ⟨fun himp ↦ ?_, fun himp hψm ↦ (ihχ s hχ).mpr ?_⟩
    · by_cases hψm : ψ ∈ s.tail.1
      · exact s.tail.2.mem_of_setProvable hφ
          (setProvable_insert_iff.mp (setProvable_weaken (Set.subset_insert _ _)
            (setProvable_mem ((ihχ s hχ).mp (himp ((ihψ s hψ).mpr hψm))))))
      · exact s.tail.2.mem_of_setProvable hφ
          (setProvable_mp (setProvable_of_provable (provable_singleNeg_imp_imp L ψ χ))
            (setProvable_mem ((s.tail.2.singleNeg_mem_iff hψ (hS_neg hψ)).mpr hψm)))
    · exact s.tail.2.mem_of_setProvable hχ
        (setProvable_mp (setProvable_mem himp) (setProvable_mem ((ihψ s hψ).mp hψm)))
  | know a ψ ih =>
    have hψ : ψ ∈ S := closedClosure.sub_know hφ
    rw [SimilarityModel.satisfies_know]
    refine ⟨fun hall ↦ ?_, fun hk t hcap ↦ (ih t hψ).mpr (cap_edge_mem_closedClosure w₀ hcap hk)⟩
    by_contra hnot
    obtain ⟨t, hcap, hψsn⟩ := exists_cap_successor_closedClosure w₀ s a hφ hnot
    exact t.tail.2.2.1 ⟨ψ, setProvable_mem ((ih t hψ).mp (hall t hcap)),
      setProvable_mp (setProvable_of_provable (provable_singleNeg_imp_neg L ψ))
        (setProvable_mem hψsn)⟩
  | dist G ψ ih =>
    have hψ : ψ ∈ S := closedClosure.sub_dist hφ
    have hD : L.hasD = true := by
      have hlang := closedClosure_inLanguage hθ hφ
      simp only [Formula.inLanguage_dist, Bool.and_eq_true] at hlang; exact hlang.1
    rw [SimilarityModel.satisfies_dist]
    refine ⟨fun hall ↦ ?_, fun hd t hdist ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Δ, hψsn, h1, h2⟩ :=
        exists_modal_successor_in hS_neg (distOp L hD G) closedClosure.sub_dist s.tail hφ hnot
      have hψt : ψ ∈ ((s : CanonicalPathELCDFIn L S).extend (G, true) Δ).tail.1 :=
        (ih (s.extend (G, true) Δ) hψ).mp
          (hall (s.extend (G, true) Δ) (distCap_subset_edge_of_extend w₀ hD s G Δ h1 h2))
      have htail := CanonicalPathELCDFIn.tail_extend (s : CanonicalPathELCDFIn L S) (G, true) Δ
      rw [htail] at hψt
      exact Δ.2.2.1 ⟨ψ, setProvable_mem hψt,
        setProvable_mp (setProvable_of_provable (provable_singleNeg_imp_neg L ψ))
          (setProvable_mem hψsn)⟩
    · have hdist' : (standardModelELCDFIn L S w₀).distCap G ⊆
          (standardModelELCDFIn L S w₀).edge s t := hdist
      have hdist_ts : (standardModelELCDFIn L S w₀).distCap G ⊆
          (standardModelELCDFIn L S w₀).edge t s := by
        have hsym : (standardModelELCDFIn L S w₀).edge t s =
            (standardModelELCDFIn L S w₀).edge s t := (standardModelELCDFIn L S w₀).symm _ _
        exact hsym ▸ hdist'
      obtain ⟨a, haG⟩ := G.exists_mem
      have ha : ({a} : Set Ag) ∈ (standardModelELCDFIn L S w₀).edge s t :=
        hdist' (((standardModelELCDFIn L S w₀).mem_distCap_iff G ({a} : Set Ag)).mpr
          ⟨a, haG, show ({a} : Set Ag) ∈ (standardModelELCDFIn L S w₀).cap a from
            Set.mem_singleton a⟩)
      have hstep : ∀ {u v : CanonicalPathELCDFIn L S},
          (standardModelELCDFIn L S w₀).distCap G ⊆ (standardModelELCDFIn L S w₀).edge u v →
          ({a} : Set Ag) ∈ directedPathEdge u v →
          (∀ χ, Formula.dist G χ ∈ u.tail.1 → χ ∈ v.tail.1) ∧
          (∀ χ, Formula.dist G χ ∈ v.tail.1 → χ ∈ u.tail.1) := by
        intro u v hdist_uv huv
        have hext_inj : ∀ {H₁ H₂ : Group Ag} {b₁ b₂ : Bool} {Ψ₁ Ψ₂ : MaxConsistentWorldIn L S},
            u.extend (H₁, b₁) Ψ₁ = u.extend (H₂, b₂) Ψ₂ → H₁ = H₂ ∧ b₁ = b₂ := by
          intro H₁ H₂ b₁ b₂ Ψ₁ Ψ₂ hEq
          have h1 := congrArg CanonicalPathELCDFIn.steps hEq
          simp only [CanonicalPathELCDFIn.steps_extend, List.append_cancel_left_eq,
            List.cons.injEq, and_true, Prod.mk.injEq] at h1
          exact h1.1
        have h_in_dir : ∀ {c : Ag}, c ∈ G → ({c} : Set Ag) ∈ directedPathEdge u v := by
          intro c hcG
          have hc_edge : ({c} : Set Ag) ∈ (standardModelELCDFIn L S w₀).edge u v :=
            hdist_uv (((standardModelELCDFIn L S w₀).mem_distCap_iff G ({c} : Set Ag)).mpr
              ⟨c, hcG, show ({c} : Set Ag) ∈ (standardModelELCDFIn L S w₀).cap c from
                Set.mem_singleton c⟩)
          rcases hc_edge with h1 | h2
          · exact h1
          · have h1len : v.steps.length = u.steps.length + 1 := by
              rcases directedPathEdge_witness w₀ huv with
                ⟨_, _, _, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _⟩ <;>
                simp only [CanonicalPathELCDFIn.steps_extend, List.length_append, List.length_cons,
                  List.length_nil]
            have h2len : u.steps.length = v.steps.length + 1 := by
              rcases directedPathEdge_witness w₀ h2 with
                ⟨_, _, _, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _⟩ <;>
                simp only [CanonicalPathELCDFIn.steps_extend, List.length_append, List.length_cons,
                  List.length_nil]
            omega
        rcases directedPathEdge_witness w₀ huv with
          ⟨H, Ψ, _, hv, h1d, h2d, _⟩ |
          ⟨_, _, hDf, _, _, _, _⟩ |
          ⟨H, Ψ, hF, hv, h1f, h2f, haH⟩
        · have hGH : G ⊆ H := fun c hcG ↦ by
            rcases directedPathEdge_witness w₀ (h_in_dir hcG) with
              ⟨H', _, _, hv', _, _, hcH'⟩ | ⟨_, _, hDf, _, _, _, _⟩ | ⟨_, _, _, hv', _, _, _⟩
            · have hHeq : H = H' := (hext_inj (hv.symm.trans hv')).1
              subst hHeq
              rcases (((standardModelELCDFIn L S w₀).mem_distCap_iff H ({c} : Set Ag)).mp hcH')
                with ⟨d, hdH, hdc⟩
              rw [standardModelELCDFIn_cap] at hdc
              exact (Set.mem_singleton_iff.mp hdc) ▸ hdH
            · rw [hD] at hDf; cases hDf
            · cases (hext_inj (hv.symm.trans hv')).2
          have lift_dist : ∀ {w : CanonicalPathELCDFIn L S} {χ : Formula PropVar Ag},
              Formula.dist G χ ∈ w.tail.1 → Formula.dist H χ ∈ w.tail.1 := fun {w χ} hχ ↦
            w.tail.2.mem_of_setProvable (closedClosure.dist_group hD (w.tail.2.1 hχ))
              (setProvable_mp (setProvable_of_provable (.axD2 hD hGH χ)) (setProvable_mem hχ))
          exact ⟨fun χ hχ ↦ h1d χ (lift_dist hχ), fun χ hχ ↦ h2d χ (lift_dist hχ)⟩
        · rw [hD] at hDf; cases hDf
        · have hHa : H = Group.singleton a := by
            ext c; simp only [Group.mem_carrier, Group.mem_singleton_iff]
            have hmem := ((standardModelELCDFIn L S w₀).mem_fieldCap_iff H ({a} : Set Ag)).mp haH
            simp only [standardModelELCDFIn_cap] at hmem
            exact ⟨fun hcH ↦ Set.mem_singleton_iff.mp (hmem c hcH), fun hca ↦ by
              obtain ⟨d, hdH⟩ := H.exists_mem
              have hda : d = a := Set.mem_singleton_iff.mp (hmem d hdH)
              rw [hca, ← hda]; exact hdH⟩
          have hGa : G = Group.singleton a := by
            ext c; simp only [Group.mem_carrier, Group.mem_singleton_iff]
            refine ⟨fun hcG ↦ ?_, fun hca ↦ hca ▸ haG⟩
            rcases directedPathEdge_witness w₀ (h_in_dir hcG) with
              ⟨_, _, _, hv', _, _, _⟩ | ⟨_, _, hDf, _, _, _, _⟩ | ⟨H', _, _, hv', _, _, hcH'⟩
            · cases (hext_inj (hv.symm.trans hv')).2
            · rw [hD] at hDf; cases hDf
            · have hHeq : H = H' := (hext_inj (hv.symm.trans hv')).1
              subst hHeq
              have hmemc :=
                ((standardModelELCDFIn L S w₀).mem_fieldCap_iff H ({c} : Set Ag)).mp hcH'
              simp only [standardModelELCDFIn_cap] at hmemc
              exact (Set.mem_singleton_iff.mp
                (hmemc a (hHa ▸ Group.mem_singleton_iff.mpr rfl))).symm
          subst hHa; subst hGa
          have lift_field : ∀ {w : CanonicalPathELCDFIn L S} {χ : Formula PropVar Ag},
              Formula.dist (Group.singleton a) χ ∈ w.tail.1 →
              Formula.field (Group.singleton a) χ ∈ w.tail.1 := fun {w χ} hχ ↦
            w.tail.2.mem_of_setProvable
              (closedClosure.know_field hF (closedClosure.dist_singleton (w.tail.2.1 hχ)))
              (setProvable_mp (setProvable_of_provable
                (provable_imp_trans (.axD1_mp hD a χ) (.axF1_mpr hF a χ)))
                (setProvable_mem hχ))
          exact ⟨fun χ hχ ↦ h1f χ (lift_field hχ), fun χ hχ ↦ h2f χ (lift_field hχ)⟩
      exact (ih t hψ).mpr
        (ha.elim (fun hst ↦ (hstep hdist' hst).1 ψ hd) (fun hts ↦ (hstep hdist_ts hts).2 ψ hd))
  | field G ψ ih =>
    have hψ : ψ ∈ S := closedClosure.sub_field hφ
    have hF : L.hasF = true := by
      have hlang := closedClosure_inLanguage hθ hφ
      simp only [Formula.inLanguage_field, Bool.and_eq_true] at hlang; exact hlang.1
    rw [SimilarityModel.satisfies_field]
    refine ⟨fun hall ↦ ?_, fun hf t hfield ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Δ, hψsn, h1, h2⟩ :=
        exists_modal_successor_in hS_neg (fieldOp L hF G) closedClosure.sub_field s.tail hφ hnot
      have hψt : ψ ∈ ((s : CanonicalPathELCDFIn L S).extend (G, false) Δ).tail.1 :=
        (ih (s.extend (G, false) Δ) hψ).mp
          (hall (s.extend (G, false) Δ) (fieldCap_subset_edge_of_extend w₀ hF s G Δ h1 h2))
      have htail := CanonicalPathELCDFIn.tail_extend (s : CanonicalPathELCDFIn L S) (G, false) Δ
      rw [htail] at hψt
      exact Δ.2.2.1 ⟨ψ, setProvable_mem hψt,
        setProvable_mp (setProvable_of_provable (provable_singleNeg_imp_neg L ψ))
          (setProvable_mem hψsn)⟩
    · have hfield' : (standardModelELCDFIn L S w₀).fieldCap G ⊆
          (standardModelELCDFIn L S w₀).edge s t := hfield
      have hGmem : (G.carrier : Set Ag) ∈ (standardModelELCDFIn L S w₀).edge s t :=
        hfield' (((standardModelELCDFIn L S w₀).mem_fieldCap_iff G (G.carrier : Set Ag)).mpr
          fun a ha ↦ show (G.carrier : Set Ag) ∈ (standardModelELCDFIn L S w₀).cap a from ha)
      have hstep : ∀ {u v : CanonicalPathELCDFIn L S},
          (G.carrier : Set Ag) ∈ directedPathEdge u v →
          (∀ χ, Formula.field G χ ∈ u.tail.1 → χ ∈ v.tail.1) ∧
          (∀ χ, Formula.field G χ ∈ v.tail.1 → χ ∈ u.tail.1) := by
        intro u v huv
        have hdir : ∀ {w₁ w₂ : CanonicalPathELCDFIn L S},
            (∃ H : Group Ag, L.hasD = true ∧
              (∀ χ, Formula.dist H χ ∈ w₁.tail.1 → χ ∈ w₂.tail.1) ∧
              (∀ χ, Formula.dist H χ ∈ w₂.tail.1 → χ ∈ w₁.tail.1) ∧
              (G.carrier : Set Ag) ∈ (standardModelELCDFIn L S w₀).distCap H) ∨
            (∃ a : Ag, L.hasD = false ∧
              (∀ χ, Formula.know a χ ∈ w₁.tail.1 → χ ∈ w₂.tail.1) ∧
              (∀ χ, Formula.know a χ ∈ w₂.tail.1 → χ ∈ w₁.tail.1) ∧
              (G.carrier : Set Ag) ∈ (standardModelELCDFIn L S w₀).cap a) ∨
            (∃ H : Group Ag, L.hasF = true ∧
              (∀ χ, Formula.field H χ ∈ w₁.tail.1 → χ ∈ w₂.tail.1) ∧
              (∀ χ, Formula.field H χ ∈ w₂.tail.1 → χ ∈ w₁.tail.1) ∧
              (G.carrier : Set Ag) ∈ (standardModelELCDFIn L S w₀).fieldCap H) →
            ∀ χ, Formula.field G χ ∈ w₁.tail.1 → χ ∈ w₂.tail.1 := by
          intro w₁ w₂ hcases χ hχ
          have hχS : Formula.field G χ ∈ S := w₁.tail.2.1 hχ
          rcases hcases with ⟨H, hD, h1d, _, hH⟩ | ⟨a, _, h1k, _, haG⟩ | ⟨H, _, h1f, _, hH⟩
          · rcases (((standardModelELCDFIn L S w₀).mem_distCap_iff H (G.carrier : Set Ag)).mp hH)
              with ⟨a, haH, haG⟩
            have haG' : a ∈ G := haG
            have hdS : Formula.dist H χ ∈ S :=
              closedClosure.dist_group hD
                (closedClosure.know_dist hD (closedClosure.field_know haG' hχS))
            exact h1d χ (w₁.tail.2.mem_of_setProvable hdS
              (setProvable_mp (setProvable_of_provable
                (provable_imp_trans (.axF2 hF (Group.singleton_subset_iff.mpr haG') χ)
                  (provable_imp_trans (.axF1_mp hF a χ)
                    (provable_imp_trans (.axD1_mpr hD a χ)
                      (.axD2 hD (Group.singleton_subset_iff.mpr haH) χ)))))
                (setProvable_mem hχ)))
          · have haG' : a ∈ G := haG
            exact h1k χ (w₁.tail.2.mem_of_setProvable (closedClosure.field_know haG' hχS)
              (setProvable_mp (setProvable_of_provable
                (provable_imp_trans (.axF2 hF (Group.singleton_subset_iff.mpr haG') χ)
                  (.axF1_mp hF a χ)))
                (setProvable_mem hχ)))
          · have hHG : H ⊆ G := fun b hbH ↦
              ((standardModelELCDFIn L S w₀).mem_fieldCap_iff H (G.carrier : Set Ag)).mp hH b hbH
            exact h1f χ (w₁.tail.2.mem_of_setProvable (closedClosure.field_group hF hχS)
              (setProvable_mp (setProvable_of_provable (.axF2 hF hHG χ))
                (setProvable_mem hχ)))
        have hc := directedEdge_cases w₀ huv
        refine ⟨hdir hc, hdir ?_⟩
        rcases hc with ⟨H, hD, h1d, h2d, hH⟩ | ⟨a, hD, h1k, h2k, haG⟩ | ⟨H, hF', h1f, h2f, hH⟩
        · exact Or.inl ⟨H, hD, h2d, h1d, hH⟩
        · exact Or.inr (Or.inl ⟨a, hD, h2k, h1k, haG⟩)
        · exact Or.inr (Or.inr ⟨H, hF', h2f, h1f, hH⟩)
      exact (ih t hψ).mpr
        (hGmem.elim (fun hst ↦ (hstep hst).1 ψ hf) (fun hts ↦ (hstep hts).2 ψ hf))
  | common G ψ ih =>
    have hψ : ψ ∈ S := closedClosure.sub_common hφ
    refine ⟨fun hsat ↦ ?_, fun hc ↦ ?_⟩
    · by_contra hnot
      let p₀ := propVarOf θ
      have hFinMCS : Finite (MaxConsistentWorldIn L S) :=
        Finite.of_injective
          (fun Γ : MaxConsistentWorldIn L S ↦ Finset.univ.filter fun x : S ↦ x.1 ∈ Γ.1)
          (fun Γ₁ Γ₂ hEq ↦ by
            have hmem : ∀ x : S, x.1 ∈ Γ₁.1 ↔ x.1 ∈ Γ₂.1 := fun x ↦ by
              have hx := Finset.ext_iff.mp hEq x
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
            exact Subtype.ext (Set.ext fun ξ ↦
              ⟨fun hξ ↦ (hmem ⟨ξ, Γ₁.2.1 hξ⟩).mp hξ,
               fun hξ ↦ (hmem ⟨ξ, Γ₂.2.1 hξ⟩).mpr hξ⟩))
      let _ : Fintype (MaxConsistentWorldIn L S) := Fintype.ofFinite _
      let hat (Γ : MaxConsistentWorldIn L S) : Formula PropVar Ag := hatOfWorld p₀ Γ
      have hat_imp_mem : ∀ (Γ : MaxConsistentWorldIn L S) {χ},
          χ ∈ Γ.1 → Provable L ((hat Γ).imp χ) := fun Γ χ hχ ↦ by
        dsimp only [hat]; rw [hatOfWorld_eq]
        exact provable_conjList_mem (List.mem_map.mpr
          ⟨⟨χ, Γ.2.1 hχ⟩, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩),
            rfl⟩)
      have hdisj_univ : Provable L (Formula.disjList p₀ (Finset.univ.toList.map hat)) :=
        hat_disj_univ_provable hS_neg p₀
      let Θ : Finset (MaxConsistentWorldIn L S) := Finset.univ.filter fun Γ ↦
        ∃ t : CanonicalPathELCDFIn L S,
          Relation.ReflTransGen ((standardModelELCDFIn L S w₀).groupStep G) s t ∧ t.tail = Γ
      let δ : Formula PropVar Ag := Formula.disjList p₀ (Θ.toList.map hat)
      have hsplit : Provable L
          ((Formula.conjList p₀ (((Finset.univ \ Θ).toList.map hat).map Formula.neg)).imp δ) := by
        have hor : Provable L ((Formula.disjList p₀ (Finset.univ.toList.map hat)).imp
            (δ.or (Formula.disjList p₀ ((Finset.univ \ Θ).toList.map hat)))) := by
          refine provable_disjList_elim fun χ hχ ↦ ?_
          rcases List.mem_map.mp hχ with ⟨Γ, _, rfl⟩
          by_cases hΓΘ : Γ ∈ Θ
          · exact provable_imp_trans
              (provable_disjList_mem (List.mem_map_of_mem (Finset.mem_toList.mpr hΓΘ)))
              (provable_or_inl L δ _)
          · exact provable_imp_trans
              (provable_disjList_mem (List.mem_map_of_mem (Finset.mem_toList.mpr
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ Γ, hΓΘ⟩))))
              (provable_or_inr L δ _)
        exact .mp (provable_conjList_neg_imp_of_disjList L p₀ δ _) (.mp hor hdisj_univ)
      have hclaim1 : ∀ a ∈ G, Provable L (δ.imp (Formula.know a δ)) := by
        intro a haG
        refine provable_disjList_elim fun χ hχ ↦ ?_
        rcases List.mem_map.mp hχ with ⟨Γ₀, hΓ₀Θ, rfl⟩
        rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hΓ₀Θ)).2 with ⟨t₀, hreach₀, rfl⟩
        by_contra hno_kδ
        have hexΓ₁ : ∃ Γ₁ ∈ Finset.univ \ Θ,
            ¬ Provable L ((hat t₀.tail).imp (Formula.know a (hat Γ₁).neg)) := by
          by_contra hall_neg; push Not at hall_neg
          have h1 := provable_conjList_intro (L := L) (p₀ := p₀)
            (Γ := (((Finset.univ \ Θ).toList.map hat).map Formula.neg).map (Formula.know a))
            (ψ := hat t₀.tail) fun ξ hξ ↦ by
              rcases List.mem_map.mp hξ with ⟨ζ, hζ, rfl⟩
              rcases List.mem_map.mp hζ with ⟨η, hη, rfl⟩
              rcases List.mem_map.mp hη with ⟨Γ₁, hΓ₁, rfl⟩
              exact hall_neg Γ₁ (Finset.mem_toList.mp hΓ₁)
          exact hno_kδ (provable_imp_trans (provable_imp_trans h1 (know_conjList a p₀ _))
            (know_map a hsplit))
        rcases hexΓ₁ with ⟨Γ₁, hΓ₁diff, hno_kΓ₁⟩
        have hk_fwd : ∀ χ, Formula.know a χ ∈ t₀.tail.1 → χ ∈ Γ₁.1 := by
          intro χ hχ; by_contra hχΓ₁
          have hχS : χ ∈ S := closedClosure.sub_know (t₀.tail.2.1 hχ)
          have hsn : χ.singleNeg ∈ Γ₁.1 :=
            (Γ₁.2.singleNeg_mem_iff hχS (hS_neg hχS)).mpr hχΓ₁
          have hχ_negΓ₁ : Provable L (χ.imp (hat Γ₁).neg) :=
            provable_contrapose_inv (provable_imp_trans (provable_dne L (hat Γ₁))
              (provable_imp_trans (hat_imp_mem Γ₁ hsn) (provable_singleNeg_imp_neg L χ)))
          exact hno_kΓ₁ (provable_imp_trans (hat_imp_mem t₀.tail hχ) (know_map a hχ_negΓ₁))
        have hk_bwd : ∀ χ, Formula.know a χ ∈ Γ₁.1 → χ ∈ t₀.tail.1 := by
          intro χ hχ; by_contra hχt₀
          have hχS : χ ∈ S := closedClosure.sub_know (Γ₁.2.1 hχ)
          have hsn : χ.singleNeg ∈ t₀.tail.1 :=
            (t₀.tail.2.singleNeg_mem_iff hχS (hS_neg hχS)).mpr hχt₀
          exact hno_kΓ₁ (provable_imp_trans
            (provable_imp_trans (hat_imp_mem t₀.tail hsn)
              (provable_imp_trans (provable_singleNeg_imp_neg L χ)
                (provable_imp_trans (.axB a χ.neg)
                  (know_map a (provable_contrapose (know_map a (provable_dni L χ)))))))
            (know_map a (provable_contrapose (hat_imp_mem Γ₁ hχ))))
        have hstep_t₂ : (standardModelELCDFIn L S w₀).groupStep G t₀
            (t₀.extend (Group.singleton a, true) Γ₁) := by
          refine ⟨a, haG, ?_⟩
          cases hD : L.hasD
          · exact know_cap_subset_edge_of_extend w₀ hD t₀ a Γ₁ hk_fwd hk_bwd
          · have hdist_sub := distCap_subset_edge_of_extend w₀ hD t₀ (Group.singleton a) Γ₁
              (fun χ hd ↦ hk_fwd χ (t₀.tail.2.mem_of_setProvable
                (closedClosure.dist_singleton (t₀.tail.2.1 hd))
                (setProvable_mp (setProvable_of_provable (.axD1_mp hD a χ)) (setProvable_mem hd))))
              (fun χ hd ↦ hk_bwd χ (Γ₁.2.mem_of_setProvable
                (closedClosure.dist_singleton (Γ₁.2.1 hd))
                (setProvable_mp (setProvable_of_provable (.axD1_mp hD a χ)) (setProvable_mem hd))))
            exact fun X hX ↦ hdist_sub
              (((standardModelELCDFIn L S w₀).mem_distCap_iff (Group.singleton a) X).mpr
                ⟨a, Group.mem_singleton_iff.mpr rfl, hX⟩)
        exact (Finset.mem_sdiff.mp hΓ₁diff).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ Γ₁, t₀.extend (Group.singleton a, true) Γ₁,
            hreach₀.tail hstep_t₂, CanonicalPathELCDFIn.tail_extend t₀ _ Γ₁⟩)
      have hclaim2 : ∀ a ∈ G, Provable L (δ.imp (Formula.know a ψ)) := by
        intro a haG
        refine provable_disjList_elim fun χ hχ ↦ ?_
        rcases List.mem_map.mp hχ with ⟨Γ₀, hΓ₀Θ, rfl⟩
        rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hΓ₀Θ)).2 with ⟨t₀, hreach₀, rfl⟩
        by_contra hno_kψ
        obtain ⟨t₁, hcap₁, hψsn⟩ := exists_cap_successor_closedClosure w₀ t₀ a
          (closedClosure.common_know haG hφ) (fun hk ↦ hno_kψ (hat_imp_mem t₀.tail hk))
        have hψt₁ : ψ ∈ t₁.tail.1 := (ih t₁ hψ).mp
          (((standardModelELCDFIn L S w₀).satisfies_common_iff_transGen s G ψ).mp hsat t₁
            (Relation.TransGen.tail' hreach₀ ⟨a, haG, hcap₁⟩))
        exact t₁.tail.2.2.1 ⟨ψ, setProvable_mem hψt₁,
          setProvable_mp (setProvable_of_provable (provable_singleNeg_imp_neg L ψ))
            (setProvable_mem hψsn)⟩
      have hev : Provable L (δ.imp (Formula.everyone G (δ.and ψ))) :=
        Formula.everyone_induction (P := fun α ↦ Provable L (δ.imp α)) G (δ.and ψ)
          (fun a haG ↦ provable_imp_mp
            (provable_imp_trans (hclaim1 a haG)
              (provable_imp_trans (know_map a (provable_and_intro L δ ψ)) (.axK a ψ (δ.and ψ))))
            (hclaim2 a haG))
          (fun _ _ h1 h2 ↦ provable_and_pair h1 h2)
      have hsΘ : s.tail ∈ Θ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ s.tail, s, Relation.ReflTransGen.refl, rfl⟩
      have hs_com : Provable L ((hat s.tail).imp (Formula.common G ψ)) :=
        provable_imp_trans
          (provable_disjList_mem (List.mem_map_of_mem (Finset.mem_toList.mpr hsΘ)))
          (.ruleC2 hC G hev)
      have hs_hat : SetProvable L s.tail.1 (hat s.tail) := by
        dsimp only [hat]; rw [hatOfWorld_eq]
        exact (setProvable_iff_exists_conjList p₀).mpr
          ⟨(Finset.univ.filter fun x : S ↦ x.1 ∈ s.tail.1).toList.map Subtype.val,
            fun η hη ↦ by
              rcases List.mem_map.mp hη with ⟨x, hx, rfl⟩
              exact (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2,
            provable_id L _⟩
      exact hnot (s.tail.2.mem_of_setProvable hφ
        (setProvable_mp (setProvable_of_provable hs_com) hs_hat))
    · change (standardModelELCDFIn L S w₀).Satisfies s (Formula.common G ψ)
      rw [(standardModelELCDFIn L S w₀).satisfies_common_iff_transGen]
      have hstep : ∀ {u v : CanonicalPathELCDFIn L S},
          (standardModelELCDFIn L S w₀).groupStep G u v →
          Formula.common G ψ ∈ u.tail.1 → Formula.common G ψ ∈ v.tail.1 ∧ ψ ∈ v.tail.1 := by
        rintro u v ⟨a, haG, hcap⟩ hcu
        have hboth : Provable L ((Formula.common G ψ).imp
            ((Formula.know a ψ).and (Formula.know a (.common G ψ)))) :=
          provable_imp_trans (.axC1 hC G ψ)
            (Formula.everyone_elim G (ψ.and (Formula.common G ψ)) haG
              (provable_and_pair
                (know_map a (provable_and_left L ψ _)) (know_map a (provable_and_right L ψ _)))
              (fun α β h ↦ provable_imp_trans (provable_and_left L α β) h)
              (fun α β h ↦ provable_imp_trans (provable_and_right L α β) h))
        have hkψ : Formula.know a ψ ∈ u.tail.1 := u.tail.2.mem_of_setProvable
          (closedClosure.common_know haG hφ)
          (setProvable_mp
            (setProvable_of_provable (provable_imp_trans hboth (provable_and_left L _ _)))
            (setProvable_mem hcu))
        have hkc : Formula.know a (.common G ψ) ∈ u.tail.1 := u.tail.2.mem_of_setProvable
          (closedClosure.common_know_common haG hφ)
          (setProvable_mp
            (setProvable_of_provable (provable_imp_trans hboth (provable_and_right L _ _)))
            (setProvable_mem hcu))
        exact ⟨cap_edge_mem_closedClosure w₀ hcap hkc, cap_edge_mem_closedClosure w₀ hcap hkψ⟩
      have hreach : ∀ {t : CanonicalPathELCDFIn L S},
          Relation.TransGen ((standardModelELCDFIn L S w₀).groupStep G) s t →
          Formula.common G ψ ∈ t.tail.1 ∧ ψ ∈ t.tail.1 := by
        intro t ht; induction ht with
        | single hsu => exact hstep hsu hc
        | tail _ huv ihu => exact hstep huv ihu.1
      exact fun t ht ↦ (ih t hψ).mpr (hreach ht).2

/-! ### Weak Completeness of Systems with Common Knowledge (Theorem 3.17) -/

/-- Weak completeness for any epistemic logic `L` with common knowledge (`L.hasC = true`) over a
finite agent set. -/
theorem weak_completeness_finitary {PropVar : Type u} {Ag : Type v} [Finite Ag]
    {L : Language} (hC : L.hasC = true) {φ : Formula PropVar Ag}
    (hφ : φ.inLanguage L = true) (hval : IsValid.{u, v, max u v, v} φ) :
    Provable L φ := by
  classical
  let _ : Fintype Ag := Fintype.ofFinite Ag
  by_contra hnot
  let θ := φ.singleNeg
  have hθ : θ.inLanguage L = true := by
    cases φ <;>
      simp only [θ, Formula.singleNeg_var, Formula.singleNeg_neg, Formula.singleNeg_imp,
        Formula.singleNeg_know, Formula.singleNeg_common, Formula.singleNeg_dist,
        Formula.singleNeg_field, Formula.inLanguage_neg] at hφ ⊢ <;>
      exact hφ
  have hcon : IsConsistent L ({θ} : Set (Formula PropVar Ag)) := by
    intro ⟨α, hα1, hα2⟩
    have h1 : SetProvable L (insert θ ∅) α := by simpa using hα1
    have h2 : SetProvable L (insert θ ∅) α.neg := by simpa using hα2
    have hneg_imp : SetProvable L ∅ (θ.imp φ) :=
      setProvable_insert_iff.mp
        (setProvable_mp (setProvable_mp
          (setProvable_of_provable (provable_exFalso L α φ)) h2) h1)
    exact hnot (.mp (provable_peirce_neg L φ)
      (provable_imp_trans (provable_neg_imp_singleNeg L φ) (setProvable_empty_iff.mp hneg_imp)))
  obtain ⟨Γ₀, hΓ₀sub, hΓ₀mcs⟩ :=
    exists_maxConsistentIn
      (Set.singleton_subset_iff.mpr
        (show θ ∈ {χ | closedClosure L θ χ} from closedClosure.self)) hcon
  let w₀ : MaxConsistentWorldIn L {χ | closedClosure L θ χ} := ⟨Γ₀, hΓ₀mcs⟩
  let M := standardModelELCDFIn L {χ | closedClosure L θ χ} w₀
  let s₀ : M.World := ⟨w₀, []⟩
  have hsatθ : M.Satisfies s₀ θ :=
    (truth_lemma_finitary hC hθ w₀ s₀ closedClosure.self).mpr (hΓ₀sub rfl)
  have hsatφ : M.Satisfies s₀ φ := hval M s₀
  cases φ with
  | neg ψ =>
    rw [SimilarityModel.satisfies_neg] at hsatφ
    exact hsatφ hsatθ
  | _ =>
    simp only [θ, Formula.singleNeg_var, Formula.singleNeg_imp, Formula.singleNeg_know,
      Formula.singleNeg_common, Formula.singleNeg_dist, Formula.singleNeg_field] at hsatθ
    rw [SimilarityModel.satisfies_neg] at hsatθ
    exact hsatθ hsatφ

/-- Theorem 3.17: `ELCDF` is weakly complete for `ℒ_ELCDF` over finite agent sets. -/
theorem weak_completeness_ELCDF {PropVar : Type u} {Ag : Type v} [Finite Ag]
    (φ : Formula PropVar Ag) (hval : IsValid.{u, v, max u v, v} φ) :
    Provable langELCDF φ :=
  weak_completeness_finitary langELCDF_hasC (Formula.inLanguage_langELCDF φ) hval

/-- `ELC` is weakly complete for `ℒ_ELC` over finite agent sets (Section 3.2.5). -/
theorem weak_completeness_ELC {PropVar : Type u} {Ag : Type v} [Finite Ag]
    {φ : Formula PropVar Ag} (hφ : φ.inLanguage langELC = true)
    (hval : IsValid.{u, v, max u v, v} φ) : Provable langELC φ :=
  weak_completeness_finitary langELC_hasC hφ hval

/-- `ELCD` is weakly complete for `ℒ_ELCD` over finite agent sets (Section 3.2.5). -/
theorem weak_completeness_ELCD {PropVar : Type u} {Ag : Type v} [Finite Ag]
    {φ : Formula PropVar Ag} (hφ : φ.inLanguage langELCD = true)
    (hval : IsValid.{u, v, max u v, v} φ) : Provable langELCD φ :=
  weak_completeness_finitary langELCD_hasC hφ hval

/-- `ELCF` is weakly complete for `ℒ_ELCF` over finite agent sets (Section 3.2.5). -/
theorem weak_completeness_ELCF {PropVar : Type u} {Ag : Type v} [Finite Ag]
    {φ : Formula PropVar Ag} (hφ : φ.inLanguage langELCF = true)
    (hval : IsValid.{u, v, max u v, v} φ) : Provable langELCF φ :=
  weak_completeness_finitary langELCF_hasC hφ hval

/-! ### Non-Compactness of Common Knowledge (Section 1 & Section 3.2.5) -/

private abbrev finChainModel {PropVar : Type u} {Ag : Type v} (p : PropVar) (N : ℕ) :
    SimilarityModel.{u, v, 0, 0} PropVar Ag where
  World := Fin (N + 1)
  world_nonempty := ⟨0⟩
  Ability := Bool
  edge i j := by
    classical
    exact if i = j then Set.univ else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then {true} else ∅
  cap _ := {true}
  val i := {q : PropVar | q = p ∧ i.1 < N}
  positivity i j h := by
    classical
    by_contra hne
    have hfalse : false ∈ (if i = j then Set.univ
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then ({true} : Set Bool) else ∅) := h.symm ▸ trivial
    rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hne)] at hfalse
    split_ifs at hfalse <;> simp at hfalse
  symm i j := by classical simp only [eq_comm, or_comm]

/-- Non-compactness of common knowledge (Section 1 and Section 3.2.5): for any group `G` and
propositional variable `p`, every finite subset of `{E_G^n p | 1 ≤ n} ∪ {¬C_G p}` is satisfiable,
whereas the full infinite set is unsatisfiable. -/
theorem not_compact_common_knowledge {PropVar : Type u} {Ag : Type v}
    (G : Group Ag) (p : PropVar) :
    let Γ : Set (Formula PropVar Ag) :=
      {φ | ∃ n : ℕ, 1 ≤ n ∧ φ = Formula.iterEveryone G n (.var p)} ∪
        {(Formula.common G (.var p)).neg}
    (∀ F : Finset (Formula PropVar Ag), (F : Set (Formula PropVar Ag)) ⊆ Γ →
      IsSetSatisfiable.{u, v, 0, 0} (F : Set (Formula PropVar Ag))) ∧
    ¬ IsSetSatisfiable.{u, v, 0, 0} Γ := by
  intro Γ
  refine ⟨fun F hF ↦ ?_, fun ⟨M, s, hsat⟩ ↦ ?_⟩
  · let N := F.sup Formula.modalDepth + 1
    have hiter : ∀ (k : ℕ) (i : Fin (N + 1)), i.1 + k < N →
        (finChainModel (Ag := Ag) p N).Satisfies i (Formula.iterEveryone G k (.var p)) := by
      intro k; induction k with
      | zero =>
        intro i hi; rw [Formula.iterEveryone_zero, SimilarityModel.satisfies_var]
        exact ⟨rfl, by omega⟩
      | succ k ih =>
        intro i hi
        rw [Formula.iterEveryone_succ, SimilarityModel.satisfies_everyone]
        intro a _
        rw [SimilarityModel.satisfies_know]
        intro j hcap
        have hadj : i = j ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
          have htrue : true ∈ (finChainModel (Ag := Ag) p N).edge i j :=
            hcap (Set.mem_singleton true)
          dsimp only [finChainModel] at htrue
          split_ifs at htrue with h1 h2
          · exact Or.inl h1
          · exact Or.inr h2
          · exact False.elim htrue
        exact ih j (by omega)
    have hnot_com : ¬ (finChainModel (Ag := Ag) p N).Satisfies (0 : Fin (N + 1))
        (Formula.common G (.var p)) := by
      intro hcom
      have hN : (finChainModel (Ag := Ag) p N).Satisfies (0 : Fin (N + 1))
          (Formula.iterEveryone G N (.var p)) :=
        (SimilarityModel.satisfies_common (finChainModel (Ag := Ag) p N) (0 : Fin (N + 1))
          G (.var p)).mp hcom N (Nat.succ_pos _)
      have hreach : ∀ (m : ℕ) (hm : m ≤ N),
          (finChainModel (Ag := Ag) p N).Satisfies ⟨m, Nat.lt_succ_of_le hm⟩
            (Formula.iterEveryone G (N - m) (.var p)) := by
        intro m; induction m with
        | zero => intro _; simpa using hN
        | succ m ih =>
          intro hm
          obtain ⟨a, haG⟩ := G.exists_mem
          have hprev := ih (Nat.le_of_succ_le hm)
          have heq : N - m = (N - (m + 1)) + 1 := by omega
          rw [heq, Formula.iterEveryone_succ, SimilarityModel.satisfies_everyone] at hprev
          have hkprev := hprev a haG
          rw [SimilarityModel.satisfies_know] at hkprev
          refine hkprev ⟨m + 1, Nat.lt_succ_of_le hm⟩ fun x hx ↦ ?_
          rw [Set.mem_singleton_iff] at hx; subst hx
          dsimp only [finChainModel]
          split_ifs with h1 h2
          · trivial
          · exact Set.mem_singleton true
          · exact False.elim (h2 (Or.inl rfl))
      have hlast := hreach N le_rfl
      rw [Nat.sub_self, Formula.iterEveryone_zero, SimilarityModel.satisfies_var] at hlast
      exact Nat.lt_irrefl N hlast.2
    refine ⟨finChainModel (Ag := Ag) p N, (0 : Fin (N + 1)), fun φ hφF ↦ ?_⟩
    rcases hF hφF with ⟨n, _, rfl⟩ | rfl
    · have hnle : n ≤ F.sup Formula.modalDepth := by
        simpa using Finset.le_sup (f := Formula.modalDepth) hφF
      exact hiter n (0 : Fin (N + 1)) (by simp [N]; omega)
    · rw [SimilarityModel.satisfies_neg]; exact hnot_com
  · have hneg : ¬ M.Satisfies s (.common G (.var p)) :=
      (SimilarityModel.satisfies_neg M s _).mp (hsat _ (Or.inr rfl))
    rw [SimilarityModel.satisfies_common] at hneg
    push Not at hneg
    rcases hneg with ⟨n, hn, hnotn⟩
    exact hnotn (hsat _ (Or.inl ⟨n, hn, rfl⟩))

end Papers.arxiv_2407_00687
