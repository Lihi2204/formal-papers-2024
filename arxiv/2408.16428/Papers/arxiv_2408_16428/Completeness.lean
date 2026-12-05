module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Collapsing Constructive
   and Intuitionistic Modal Logics", arXiv:2408.16428 (v1), https://arxiv.org/abs/2408.16428v1.
   Original paper copyright (c) 2024 Leonardo Pacheco, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensors is implied. See
   Papers/arxiv_2408_16428/README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2408_16428.KnownCompleteness
public import Papers.arxiv_2408_16428.Preliminaries

import Mathlib.Tactic.TFAE

/-!
# Canonical Model and Collapse of Constructive and Intuitionistic $\mathsf{KB}$

Bidirectional soundness-completeness equivalences for `CK`, `IK`, and `IKB`, canonical model
completeness for `CKB`, proof of the coincidence `CKB = IKB`, collapse of logic extensions
(`CDB = IDB`, `CTB = ITB`, `CKB5 = IKB5`, `CS5 = IS5`), strict inclusions, and `Fin 2` frame
validation witnesses from Leonardo Pacheco, *Collapsing Constructive and Intuitionistic Modal
Logics* (`arXiv:2408.16428v1`, `collapsing-c-and-i.tex`),
universe-polymorphically over `P : Type u`.

## Main declarations

- `Arxiv240816428.BimodalFormula.mem_ckLogic_iff_ckValid`,
  `Arxiv240816428.BimodalFormula.mem_ikLogic_iff_ikValid`,
  `Arxiv240816428.BimodalFormula.mem_ikbLogic_iff_ikbValid`: bidirectional soundness and
  completeness for `CK`, `IK`, and `IKB`.
- `Arxiv240816428.ModalLogic.isCKBTheory_iff`,
  `Arxiv240816428.ModalLogic.ckb_conjList_dia_imp_dia_box`,
  `Arxiv240816428.ckb_boxPreimage_mpClosure_union_dia_sub`,
  `Arxiv240816428.ckbCanonicalModel_rel_symm`,
  `Arxiv240816428.isBackwardConfluent_ckbCanonicalModel`,
  `Arxiv240816428.isCKBModel_ckbCanonicalModel`, `Arxiv240816428.isIKBModel_ckbCanonicalModel`,
  `Arxiv240816428.ckbCanonicalModel_box_witness`,
  `Arxiv240816428.ckbCanonicalModel_satisfies_iff`: `CKB`-theories, symmetry and backward
  confluence of the canonical `CKB`-model `ikCanonicalModel (ModalLogic.ckbLogic P)`,
  box-refutation witness, and truth lemma.
- `Arxiv240816428.BimodalFormula.IKBValid.mem_ckbLogic`,
  `Arxiv240816428.BimodalFormula.completeness_ckb_ikb_tfae`,
  `Arxiv240816428.BimodalFormula.mem_ckbLogic_iff_mem_ikbLogic`,
  `Arxiv240816428.BimodalFormula.mem_ckbLogic_iff_ckbValid`,
  `Arxiv240816428.BimodalFormula.mem_ckbLogic_iff_ikbValid`,
  `Arxiv240816428.BimodalFormula.mem_ikbLogic_iff_ckbValid`,
  `Arxiv240816428.BimodalFormula.ckbValid_iff_ikbValid`,
  `Arxiv240816428.ModalLogic.ckbLogic_eq_ikbLogic`: completeness of `CKB` with respect to
  `IKB`-models, four-way `TFAE` equivalence, and syntactic equality `ckbLogic P = ikbLogic P`.
- `Arxiv240816428.ModalLogic.addAxioms_ckbLogic_eq_ikbLogic`,
  `Arxiv240816428.ModalLogic.cdbLogic_eq_idbLogic`,
  `Arxiv240816428.ModalLogic.ctbLogic_eq_itbLogic`,
  `Arxiv240816428.ModalLogic.ckb5Logic_eq_ikb5Logic`,
  `Arxiv240816428.ModalLogic.cs5Logic_eq_is5Logic`,
  `Arxiv240816428.ModalLogic.fourTransBoxAx_mem_ckb5Logic`,
  `Arxiv240816428.ModalLogic.fourDiaAx_mem_ckb5Logic`,
  `Arxiv240816428.ModalLogic.fourBoxAx_mem_ctbLogic`,
  `Arxiv240816428.ModalLogic.cs5Logic_eq_standard`,
  `Arxiv240816428.ModalLogic.is5Logic_eq_standard`,
  `Arxiv240816428.ModalLogic.bot_notMem_ckbLogic`, `Arxiv240816428.ModalLogic.ckbLogic_ne_top`,
  `Arxiv240816428.ModalLogic.bot_lt_ckbLogic`, `Arxiv240816428.ModalLogic.ckLogic_lt_ckbLogic`,
  `Arxiv240816428.ModalLogic.ikLogic_lt_ckbLogic`: collapse of axiom extensions (`CDB = IDB`,
  `CTB = ITB`, `CKB5 = IKB5`, `CS5 = IS5`), standard `□φ → □□φ` `S5` equivalence, consistency,
  non-degeneracy, and strict hierarchy `⊥ < CK < IK < CKB`.
- `Arxiv240816428.CKFrame.s5Fin2Frame`, `Arxiv240816428.CKFrame.isIKBFrame_s5Fin2Frame`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_bBoxAx`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_bDiaAx`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_fourBoxAx`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_fourTransBoxAx`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_fourDiaAx`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_fiveBoxAx`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_fiveDiaAx`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_tBoxAx`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_tDiaAx`,
  `Arxiv240816428.CKFrame.s5Fin2Frame_validates_dAx`,
  `Arxiv240816428.CKFrame.not_validates_bBoxAx_counterexampleSymmNotConfluent`: concrete `Fin 2`
  frame witness validating the Section 4 axioms (both `□□φ → □φ` and `□φ → □□φ`) and frame
  refutation of `B_□`.
- `Arxiv240816428.ModalLogic.bot_notMem_cdbLogic`, `Arxiv240816428.ModalLogic.bot_notMem_ctbLogic`,
  `Arxiv240816428.ModalLogic.bot_notMem_ckb5Logic`, `Arxiv240816428.ModalLogic.bot_notMem_cs5Logic`,
  `Arxiv240816428.ModalLogic.cs5Logic_ne_top`: syntactic consistency and non-degeneracy of the
  Section 4 extensions.

## Source correspondence

- Section 2 (Theorem 8, lines 263–271): `BimodalFormula.mem_ckLogic_iff_ckValid`,
  `BimodalFormula.mem_ikLogic_iff_ikValid`, `BimodalFormula.mem_ikbLogic_iff_ikbValid`.
- Section 3.2 (lines 408–423): `ModalLogic.isCKBTheory_iff` (canonical model
  `ikCanonicalModel (ModalLogic.ckbLogic P)` on `IKCanonicalWorld (ModalLogic.ckbLogic P)`).
- Section 3.2, Lemma 15 (`\label{lem::sim_is_equiv}`, lines 432–446):
  `ckbCanonicalModel_rel_symm`.
- Section 3.2, Lemma 16 (`\label{lem::sim_is_confluent}`, lines 448–486):
  `ModalLogic.ckb_conjList_dia_imp_dia_box`, `ckb_boxPreimage_mpClosure_union_dia_sub`,
  `isBackwardConfluent_ckbCanonicalModel`.
- Section 3.2, Lemma 17 (`\label{lem::mc-is-canonical}`, lines 488–495):
  `isCKBModel_ckbCanonicalModel`, `isIKBModel_ckbCanonicalModel`.
- Section 3.2, Lemma 18 (`\label{lem::verbose-proof-for-box}`, lines 498–527):
  `ckbCanonicalModel_box_witness`.
- Section 3.2, Lemma 19 (`\label{lem::truth-lemma-CKB}`, lines 529–611):
  `ckbCanonicalModel_satisfies_iff`.
- Section 3.2, Lemma 20 (`\label{lem::completeness-CKB}`, lines 613–622):
  `BimodalFormula.IKBValid.mem_ckbLogic`.
- Section 3, Theorem 13 (`\label{thm::completeness-CKB-IKB}`, lines 347–362) and Figure 3
  (`\label{fig::outline-completeness}`, lines 365–381):
  `BimodalFormula.completeness_ckb_ikb_tfae`, `BimodalFormula.mem_ckbLogic_iff_mem_ikbLogic`,
  `BimodalFormula.mem_ckbLogic_iff_ckbValid`, `BimodalFormula.mem_ckbLogic_iff_ikbValid`,
  `BimodalFormula.mem_ikbLogic_iff_ckbValid`, `BimodalFormula.ckbValid_iff_ikbValid`,
  `ModalLogic.ckbLogic_eq_ikbLogic`.
- Section 4 (`\label{sec::conclusion}`, lines 628–649): `ModalLogic.addAxioms_ckbLogic_eq_ikbLogic`,
  `ModalLogic.cdbLogic_eq_idbLogic`, `ModalLogic.ctbLogic_eq_itbLogic`,
  `ModalLogic.ckb5Logic_eq_ikb5Logic`, `ModalLogic.cs5Logic_eq_is5Logic`,
  `ModalLogic.cs5Logic_eq_standard`, `ModalLogic.is5Logic_eq_standard`,
  `ModalLogic.bot_notMem_ckbLogic`, `ModalLogic.ckbLogic_ne_top`, `ModalLogic.bot_lt_ckbLogic`,
  `ModalLogic.ckLogic_lt_ckbLogic`, `ModalLogic.ikLogic_lt_ckbLogic`, `CKFrame.s5Fin2Frame`,
  `CKFrame.isIKBFrame_s5Fin2Frame`, `CKFrame.s5Fin2Frame_validates_*`, and
  `CKFrame.not_validates_bBoxAx_counterexampleSymmNotConfluent`.

## Formalization Notes

1. **Theorem 13 proof (`\label{thm::completeness-CKB-IKB}`, line 358)**: The printed text writes
   `(3 \Rightarrow 3)` instead of `(3 \Rightarrow 4)` (`CKBValid φ → IKBValid φ`, matching
   Figure `\ref{fig::outline-completeness}`).
2. **Lemma 15 (`\label{lem::sim_is_equiv}`, line 442) and Lemma 16 (`\label{lem::sim_is_confluent}`,
   lines 459–483)**: Line 442 cites $B_\Diamond$ where $B_\Box$ is used. In Lemma 16, line 480
   writes $\Upsilon$ in place of $\Theta$ when specifying the maximal extension, and lines
   481–483 argue for the disjunction property via $\neg\varphi, \neg\psi \in \Theta$ (classical
   maximal consistent set reasoning) rather than the intuitionistic modus-ponens closure argument
   (`exists_isConsistentPrimeTheory_boxPreimage_sub`).
3. **Lemma 17 (`\label{lem::mc-is-canonical}`, line 494)**: The printed proof swaps the two
   confluence directions, attributing forward confluence to Lemma 16
   (`\label{lem::sim_is_confluent}`, which proves backward confluence) and backward confluence to
   Proposition 10; `isCKBModel_ckbCanonicalModel`
   uses `isCKBModel_iff_symm_and_isBackwardConfluent` directly.
4. **Lemma 18 (`\label{lem::verbose-proof-for-box}`, lines 505, 520–525)**: Line 505 writes
   `\{\Diamond\varphi \mid \psi \in \Upsilon\}` instead of
   `\{\Diamond\psi \mid \psi \in \Upsilon\}`.
   The pair condition $\varphi \notin X \cup Y$ at line 520 can fail on the initial pair when
   $\varphi \in \Gamma$ (since $\Box\varphi \notin \Gamma$ does not preclude $\varphi \in \Gamma$
   in `CKB`), and line 524 repeats the classical negation argument. `ckbCanonicalModel_box_witness`
   instead extends `Γ^□` first to a consistent prime `CKB`-theory `Σ` avoiding `φ`, and then
   extends `Γ ∪ ◇''Σ` to `Δ` via `ckb_boxPreimage_mpClosure_union_dia_sub` and
   `exists_isConsistentPrimeTheory_boxPreimage_sub`.
5. **Lemma 19 (`\label{lem::truth-lemma-CKB}`, lines 585–587, 598)**: Lines 585–587 switch the
   subformula variable from $\psi$ to $\varphi$, and the Zorn step at line 598 in the `◇`-case
   depends intuitionistically on `DP` and `N` (`dpAx_mem_ckbLogic`, `nAx_mem_ckbLogic`) to obtain
   primeness and consistency (`exists_isConsistentPrimeTheory_sub_diaPreimage`).
-/

@[expose] public section

universe u

namespace Arxiv240816428

/-! ### Bidirectional Soundness and Completeness for `CK`, `IK`, and `IKB` -/

namespace BimodalFormula
section KnownEquivalences
variable {P : Type u}

/-- Bidirectional soundness and completeness for constructive modal logic `CK`: a formula is a
theorem of `ckLogic P` if and only if it is valid in all `CK`-models. -/
theorem mem_ckLogic_iff_ckValid {φ : BimodalFormula P} :
    φ ∈ ModalLogic.ckLogic P ↔ CKValid φ :=
  ⟨ckValid_of_mem_ckLogic, CKValid.mem_ckLogic⟩

/-- Bidirectional soundness and completeness for intuitionistic modal logic `IK`: a formula is a
theorem of `ikLogic P` if and only if it is valid in all `IK`-models. -/
theorem mem_ikLogic_iff_ikValid {φ : BimodalFormula P} :
    φ ∈ ModalLogic.ikLogic P ↔ IKValid φ :=
  ⟨ikValid_of_mem_ikLogic, IKValid.mem_ikLogic⟩

/-- Bidirectional soundness and completeness for intuitionistic symmetric modal logic `IKB`: a
formula is a theorem of `ikbLogic P` if and only if it is valid in all `IKB`-models. -/
theorem mem_ikbLogic_iff_ikbValid {φ : BimodalFormula P} :
    φ ∈ ModalLogic.ikbLogic P ↔ IKBValid φ :=
  ⟨ikbValid_of_mem_ikbLogic, IKBValid.mem_ikbLogic⟩

end KnownEquivalences
end BimodalFormula

/-! ### `CKB`-Theories and Canonical Model Completeness -/

namespace ModalLogic
section CKBHelpers
variable {P : Type u}

/-- Characterization of consistent prime `CKB`-theories as formula sets containing all theorems of
`ckbLogic P`, closed under modus ponens, satisfying the disjunction property, and omitting `⊥`. -/
theorem isCKBTheory_iff {Γ : Set (BimodalFormula P)} :
    (ckbLogic P).IsConsistentPrimeTheory Γ ↔
      (ckbLogic P : Set (BimodalFormula P)) ⊆ Γ ∧
        (∀ ⦃φ ψ : BimodalFormula P⦄, φ ∈ Γ → φ.imp ψ ∈ Γ → ψ ∈ Γ) ∧
          (∀ ⦃φ ψ : BimodalFormula P⦄, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ) ∧
            BimodalFormula.bot ∉ Γ := by
  rw [isConsistentPrimeTheory_iff, isPrimeTheory_iff, and_assoc, and_assoc]

/-- Shift lemma in `ckbLogic P`: from `(conjList (l.map dia) ∧ γ) → θ ∈ ckbLogic P`, deduce
`conjList (l.map (fun ψ ↦ □◇ψ)) → (◇γ → ◇θ) ∈ ckbLogic P`. -/
theorem ckb_conjList_dia_imp_dia_box {l : List (BimodalFormula P)} {γ θ : BimodalFormula P}
    (h : ((BimodalFormula.conjList (l.map BimodalFormula.dia)).and γ).imp θ ∈ ckbLogic P) :
    (BimodalFormula.conjList (l.map (fun ψ ↦ ψ.dia.box))).imp (γ.dia.imp θ.dia) ∈
      ckbLogic P := by
  have hcurry : (BimodalFormula.conjList (l.map BimodalFormula.dia)).imp (γ.imp θ) ∈ ckbLogic P :=
    (and_imp_mem_iff ckLogic_le_ckbLogic).mp h
  have hbox : (BimodalFormula.conjList (l.map (fun ψ ↦ ψ.dia.box))).imp
      (γ.imp θ).box ∈ ckbLogic P := by
    simpa [List.map_map, Function.comp_def] using box_conjList_imp ckLogic_le_ckbLogic hcurry
  have hkdia : (γ.imp θ).box.imp (γ.dia.imp θ.dia) ∈ ckbLogic P := by
    simpa only [BimodalFormula.kDiaAx_def] using kDia_mem ckLogic_le_ckbLogic γ θ
  exact imp_trans_mem ckLogic_le_ckbLogic hbox hkdia

end CKBHelpers
end ModalLogic

section CKBCompleteness
variable {P : Type u}

/-- If `Γ` and `Ψ` are consistent prime `CKB`-theories with `Γ^□ ⊆ Ψ`, then the necessity preimage
of the modus-ponens closure of `Γ ∪ ◇''Ψ` is contained in `Ψ`. -/
theorem ckb_boxPreimage_mpClosure_union_dia_sub
    {Γ Ψ : IKCanonicalWorld (ModalLogic.ckbLogic P)}
    (hsub : BimodalFormula.boxPreimage Γ.1 ⊆ Ψ.1) :
    BimodalFormula.boxPreimage
      ((ModalLogic.ckbLogic P).mpClosure (Γ.1 ∪ BimodalFormula.dia '' Ψ.1)) ⊆ Ψ.1 := by
  intro θ hθ
  obtain ⟨l, hl, himp⟩ :=
    (ModalLogic.mem_mpClosure_iff_exists_conjList ModalLogic.ckLogic_le_ckbLogic).mp hθ
  have hsplit : ∀ xs : List (BimodalFormula P),
      (∀ χ ∈ xs, χ ∈ Γ.1 ∪ BimodalFormula.dia '' Ψ.1) →
        ∃ (γ : BimodalFormula P) (m : List (BimodalFormula P)),
          γ ∈ Γ.1 ∧ (∀ ψ ∈ m, ψ ∈ Ψ.1) ∧
            ((BimodalFormula.conjList (m.map BimodalFormula.dia)).and γ).imp
              (BimodalFormula.conjList xs) ∈ ModalLogic.ckbLogic P := by
    intro xs hxs
    induction xs with
    | nil =>
      refine ⟨BimodalFormula.top, [],
        Γ.2.toIsPrimeTheory.mem_of_mem_logic (ModalLogic.top_mem ModalLogic.ckLogic_le_ckbLogic),
        fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
      simpa only [List.map_nil, BimodalFormula.conjList_nil] using
        ModalLogic.mem_of_intTautologies ModalLogic.ckLogic_le_ckbLogic
          (BimodalFormula.axC2_mem_intTautologies BimodalFormula.top BimodalFormula.top)
    | cons a rest ih =>
      obtain ⟨γ, m, hγ, hm, himp_rest⟩ :=
        ih fun χ hχ ↦ hxs χ (List.mem_cons_of_mem a hχ)
      have hc1 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp φ ∈ ModalLogic.ckbLogic P :=
        fun φ ψ ↦ ModalLogic.mem_of_intTautologies ModalLogic.ckLogic_le_ckbLogic
          (BimodalFormula.axC1_mem_intTautologies φ ψ)
      have hc2 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp ψ ∈ ModalLogic.ckbLogic P :=
        fun φ ψ ↦ ModalLogic.mem_of_intTautologies ModalLogic.ckLogic_le_ckbLogic
          (BimodalFormula.axC2_mem_intTautologies φ ψ)
      rcases hxs a List.mem_cons_self with ha_Γ | ⟨ψ, hψ_Ψ, rfl⟩
      · refine ⟨a.and γ, m,
          (Γ.2.toIsPrimeTheory.and_mem_iff ModalLogic.ckLogic_le_ckbLogic).mpr ⟨ha_Γ, hγ⟩, hm, ?_⟩
        refine (ModalLogic.imp_and_mem_iff ModalLogic.ckLogic_le_ckbLogic).mpr
          ⟨ModalLogic.imp_trans_mem ModalLogic.ckLogic_le_ckbLogic (hc2 _ _) (hc1 _ _),
            ModalLogic.imp_trans_mem ModalLogic.ckLogic_le_ckbLogic ?_ himp_rest⟩
        exact (ModalLogic.imp_and_mem_iff ModalLogic.ckLogic_le_ckbLogic).mpr
          ⟨hc1 _ _, ModalLogic.imp_trans_mem ModalLogic.ckLogic_le_ckbLogic (hc2 _ _) (hc2 _ _)⟩
      · refine ⟨γ, ψ :: m, hγ, fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hψ_Ψ) (hm x), ?_⟩
        simp only [List.map_cons, BimodalFormula.conjList_cons]
        refine (ModalLogic.imp_and_mem_iff ModalLogic.ckLogic_le_ckbLogic).mpr
          ⟨ModalLogic.imp_trans_mem ModalLogic.ckLogic_le_ckbLogic (hc1 _ _) (hc1 _ _),
            ModalLogic.imp_trans_mem ModalLogic.ckLogic_le_ckbLogic ?_ himp_rest⟩
        exact (ModalLogic.imp_and_mem_iff ModalLogic.ckLogic_le_ckbLogic).mpr
          ⟨ModalLogic.imp_trans_mem ModalLogic.ckLogic_le_ckbLogic (hc1 _ _) (hc2 _ _), hc2 _ _⟩
  obtain ⟨γ, m, hγ, hm, himp_l⟩ := hsplit l hl
  have hshift := ModalLogic.ckb_conjList_dia_imp_dia_box
    (ModalLogic.imp_trans_mem ModalLogic.ckLogic_le_ckbLogic himp_l himp)
  have hm_box : BimodalFormula.conjList (m.map (fun ψ ↦ ψ.dia.box)) ∈ Ψ.1 := by
    refine Ψ.2.toIsPrimeTheory.conjList_mem ModalLogic.ckLogic_le_ckbLogic fun χ hχ ↦ ?_
    rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
    have hbbox := Ψ.2.toIsPrimeTheory.mem_of_mem_logic (ModalLogic.bBoxAx_mem_ckbLogic ψ)
    rw [BimodalFormula.bBoxAx_def] at hbbox
    exact Ψ.2.toIsPrimeTheory.mp (hm ψ hψ) hbbox
  have hγ_dia_box : γ.dia.box ∈ Γ.1 := by
    have hbbox := Γ.2.toIsPrimeTheory.mem_of_mem_logic (ModalLogic.bBoxAx_mem_ckbLogic γ)
    rw [BimodalFormula.bBoxAx_def] at hbbox
    exact Γ.2.toIsPrimeTheory.mp hγ hbbox
  have hγ_dia : γ.dia ∈ Ψ.1 := hsub ((BimodalFormula.mem_boxPreimage_iff).mpr hγ_dia_box)
  have hθ_box_dia : θ.box.dia ∈ Ψ.1 :=
    Ψ.2.toIsPrimeTheory.mp hγ_dia
      (Ψ.2.toIsPrimeTheory.mp hm_box (Ψ.2.toIsPrimeTheory.mem_of_mem_logic hshift))
  have hbdia := Ψ.2.toIsPrimeTheory.mem_of_mem_logic (ModalLogic.bDiaAx_mem_ckbLogic θ)
  rw [BimodalFormula.bDiaAx_def] at hbdia
  exact Ψ.2.toIsPrimeTheory.mp hθ_box_dia hbdia

/-- The canonical modal accessibility relation on consistent prime `CKB`-theories is symmetric. -/
theorem ckbCanonicalModel_rel_symm :
    Std.Symm (ikCanonicalModel (ModalLogic.ckbLogic P)).rel :=
  symm_ikCanonicalModel_rel le_rfl

/-- The canonical `CKB`-model is backward confluent. -/
theorem isBackwardConfluent_ckbCanonicalModel :
    (ikCanonicalModel (ModalLogic.ckbLogic P)).toCKFrame.IsBackwardConfluent := by
  rw [CKFrame.isBackwardConfluent_iff]
  intro Γ Δ Ψ hrel hle
  have hbox : BimodalFormula.boxPreimage Γ.1 ⊆ Ψ.1 :=
    (((ikCanonicalModel_rel Γ Δ).mp hrel).1).trans ((ikCanonicalModel_le Δ Ψ).mp hle)
  have hsub_cl := ckb_boxPreimage_mpClosure_union_dia_sub hbox
  obtain ⟨Θ, hSΘ, hΘ, hΘbox⟩ :=
    ModalLogic.exists_isConsistentPrimeTheory_boxPreimage_sub
      ModalLogic.ckLogic_le_ckbLogic Ψ.2 hsub_cl
  refine ⟨⟨Θ, hΘ⟩, (ikCanonicalModel_le Γ ⟨Θ, hΘ⟩).mpr (Set.subset_union_left.trans hSΘ),
    (ikCanonicalModel_rel ⟨Θ, hΘ⟩ Ψ).mpr ⟨hΘbox, fun ψ hψ ↦ ?_⟩⟩
  exact hSΘ (Set.mem_union_right _ ⟨ψ, hψ, rfl⟩)

/-- The canonical `CKB`-model is a `CKB`-model. -/
theorem isCKBModel_ckbCanonicalModel :
    (ikCanonicalModel (ModalLogic.ckbLogic P)).IsCKBModel :=
  CKModel.isCKBModel_iff_symm_and_isBackwardConfluent.mpr
    ⟨ckbCanonicalModel_rel_symm, isBackwardConfluent_ckbCanonicalModel⟩

/-- The canonical `CKB`-model is an `IKB`-model. -/
theorem isIKBModel_ckbCanonicalModel :
    (ikCanonicalModel (ModalLogic.ckbLogic P)).IsIKBModel :=
  CKModel.isIKBModel_iff_isCKBModel_and_fallible_eq_empty.mpr
    ⟨isCKBModel_ckbCanonicalModel, ikCanonicalModel_fallible (ModalLogic.ckbLogic P)⟩

/-- Box-refutation witness in the canonical `CKB`-model: whenever `□φ ∉ Γ`, there exist
consistent prime `CKB`-theories `Δ` and `Ψ` such that `Γ ⊆ Δ`, `Δ` accesses `Ψ`, and
`φ ∉ Ψ`. -/
theorem ckbCanonicalModel_box_witness {Γ : IKCanonicalWorld (ModalLogic.ckbLogic P)}
    {φ : BimodalFormula P} (hnot : φ.box ∉ Γ.1) :
    ∃ Δ Ψ : IKCanonicalWorld (ModalLogic.ckbLogic P),
      (ikCanonicalModel (ModalLogic.ckbLogic P)).le Γ Δ ∧
        (ikCanonicalModel (ModalLogic.ckbLogic P)).rel Δ Ψ ∧ φ ∉ Ψ.1 := by
  have hnot_cl : φ ∉ (ModalLogic.ckbLogic P).mpClosure (BimodalFormula.boxPreimage Γ.1) :=
    Γ.2.toIsPrimeTheory.notMem_mpClosure_boxPreimage ModalLogic.ckLogic_le_ckbLogic hnot
  obtain ⟨Ψ₀, hbox_sub, hΨ₀, hφΨ₀⟩ :=
    ModalLogic.exists_isConsistentPrimeTheory_of_notMem ModalLogic.ckLogic_le_ckbLogic hnot_cl
  let Ψ : IKCanonicalWorld (ModalLogic.ckbLogic P) := ⟨Ψ₀, hΨ₀⟩
  have hsub_cl := ckb_boxPreimage_mpClosure_union_dia_sub (Γ := Γ) (Ψ := Ψ) hbox_sub
  obtain ⟨Δ₀, hSΔ₀, hΔ₀, hΔ₀box⟩ :=
    ModalLogic.exists_isConsistentPrimeTheory_boxPreimage_sub
      ModalLogic.ckLogic_le_ckbLogic hΨ₀ hsub_cl
  let Δ : IKCanonicalWorld (ModalLogic.ckbLogic P) := ⟨Δ₀, hΔ₀⟩
  refine ⟨Δ, Ψ, (ikCanonicalModel_le Γ Δ).mpr (Set.subset_union_left.trans hSΔ₀),
    (ikCanonicalModel_rel Δ Ψ).mpr ⟨hΔ₀box, fun χ hχ ↦ ?_⟩, hφΨ₀⟩
  exact hSΔ₀ (Set.mem_union_right _ ⟨χ, hχ, rfl⟩)

/-- Truth lemma for the canonical `CKB`-model: a formula holds at a world `Γ` if and only if it
belongs to `Γ`. -/
theorem ckbCanonicalModel_satisfies_iff (φ : BimodalFormula P)
    (Γ : IKCanonicalWorld (ModalLogic.ckbLogic P)) :
    (ikCanonicalModel (ModalLogic.ckbLogic P)).Satisfies Γ φ ↔ φ ∈ Γ.1 := by
  induction φ generalizing Γ with
  | var p => simp
  | bot =>
    simp only [CKModel.satisfies_bot, ikCanonicalModel_fallible, Set.mem_empty_iff_false,
      false_iff]
    exact Γ.2.notMem_bot
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [CKModel.satisfies_and, ih₁, ih₂]
    exact (Γ.2.toIsPrimeTheory.and_mem_iff ModalLogic.ckLogic_le_ckbLogic).symm
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [CKModel.satisfies_or, ih₁, ih₂]
    exact (Γ.2.toIsPrimeTheory.or_mem_iff ModalLogic.ckLogic_le_ckbLogic).symm
  | imp φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun hsat ↦ ?_, fun himp Δ hΓΔ hφ₁ ↦ ?_⟩
    · by_contra hnot
      have hnot_cl : φ₂ ∉ (ModalLogic.ckbLogic P).mpClosure (insert φ₁ Γ.1) := by
        intro hmem
        have himp' := (ModalLogic.mem_mpClosure_insert_iff ModalLogic.ckLogic_le_ckbLogic).mp hmem
        rw [Γ.2.toIsPrimeTheory.mpClosure_eq] at himp'
        exact hnot himp'
      obtain ⟨Δ₀, hsub, hΔ₀, hφ₂Δ₀⟩ :=
        ModalLogic.exists_isConsistentPrimeTheory_of_notMem ModalLogic.ckLogic_le_ckbLogic hnot_cl
      let Δ : IKCanonicalWorld (ModalLogic.ckbLogic P) := ⟨Δ₀, hΔ₀⟩
      have hΔ_sat : (ikCanonicalModel (ModalLogic.ckbLogic P)).Satisfies Δ φ₁ :=
        (ih₁ Δ).mpr (hsub (Set.mem_insert φ₁ Γ.1))
      have hΔ_le : (ikCanonicalModel (ModalLogic.ckbLogic P)).le Γ Δ :=
        (ikCanonicalModel_le Γ Δ).mpr ((Set.subset_insert φ₁ Γ.1).trans hsub)
      exact hφ₂Δ₀ ((ih₂ Δ).mp ((CKModel.satisfies_imp _ _ _ _).mp hsat Δ hΔ_le hΔ_sat))
    · exact (ih₂ Δ).mpr
        (Δ.2.toIsPrimeTheory.mp ((ih₁ Δ).mp hφ₁) ((ikCanonicalModel_le Γ Δ).mp hΓΔ himp))
  | box ψ ih =>
    refine ⟨fun hsat ↦ ?_, fun hbox Δ Ψ hΓΔ hΔΨ ↦ ?_⟩
    · by_contra hnot
      obtain ⟨Δ, Ψ, hle, hrel, hψΨ⟩ := ckbCanonicalModel_box_witness hnot
      exact hψΨ ((ih Ψ).mp ((CKModel.satisfies_box _ _ _).mp hsat Δ Ψ hle hrel))
    · exact (ih Ψ).mpr (((ikCanonicalModel_rel Δ Ψ).mp hΔΨ).1
        ((BimodalFormula.mem_boxPreimage_iff).mpr ((ikCanonicalModel_le Γ Δ).mp hΓΔ hbox)))
  | dia ψ ih =>
    refine ⟨fun hsat ↦ ?_, fun hdia Δ hΓΔ ↦ ?_⟩
    · rcases (CKModel.satisfies_dia _ _ _).mp hsat Γ
        ((ikCanonicalModel (ModalLogic.ckbLogic P)).le_refl Γ) with hfall | ⟨Δ, hrel, hΔ⟩
      · exact False.elim hfall
      · exact ((ikCanonicalModel_rel Γ Δ).mp hrel).2 ((ih Δ).mp hΔ)
    · have hdia_Δ : ψ.dia ∈ Δ.1 := (ikCanonicalModel_le Γ Δ).mp hΓΔ hdia
      have hsub_cl := Δ.2.toIsPrimeTheory.mpClosure_insert_boxPreimage_sub_diaPreimage
        ModalLogic.ckLogic_le_ckbLogic hdia_Δ
      have hdp : BimodalFormula.dpSchema P ⊆
          (ModalLogic.ckbLogic P : Set (BimodalFormula P)) := by
        rintro _ ⟨a, b, rfl⟩
        exact ModalLogic.dpAx_mem_ckbLogic a b
      obtain ⟨Ψ₀, hSΨ₀, hΨ₀, hΨ₀dia⟩ := ModalLogic.exists_isConsistentPrimeTheory_sub_diaPreimage
        ModalLogic.ckLogic_le_ckbLogic hdp ModalLogic.nAx_mem_ckbLogic Δ.2 hsub_cl
      let Ψ : IKCanonicalWorld (ModalLogic.ckbLogic P) := ⟨Ψ₀, hΨ₀⟩
      refine Or.inr ⟨Ψ, (ikCanonicalModel_rel Δ Ψ).mpr
        ⟨(Set.subset_insert ψ _).trans hSΨ₀, hΨ₀dia⟩, (ih Ψ).mpr (hSΨ₀ (Set.mem_insert ψ _))⟩

end CKBCompleteness

namespace BimodalFormula
section CKBCollapse
variable {P : Type u}

/-- Completeness of `CKB` with respect to `IKB`-models: every `IKB`-valid formula is a theorem of
`ckbLogic P`. -/
theorem IKBValid.mem_ckbLogic {φ : BimodalFormula P} (h : IKBValid φ) :
    φ ∈ ModalLogic.ckbLogic P := by
  by_contra hnot
  obtain ⟨Γ, hΓ, hφΓ⟩ :=
    ModalLogic.exists_isConsistentPrimeTheory_notMem ModalLogic.ckLogic_le_ckbLogic hnot
  let w : IKCanonicalWorld (ModalLogic.ckbLogic P) := ⟨Γ, hΓ⟩
  exact hφΓ ((ckbCanonicalModel_satisfies_iff φ w).mp
    (h (IKCanonicalWorld (ModalLogic.ckbLogic P))
      (ikCanonicalModel (ModalLogic.ckbLogic P)) isIKBModel_ckbCanonicalModel w))

/-- Four-way equivalence between provability in `CKB`, provability in `IKB`, validity in all
`CKB`-models, and validity in all `IKB`-models. -/
theorem completeness_ckb_ikb_tfae (φ : BimodalFormula P) :
    List.TFAE
      [φ ∈ ModalLogic.ckbLogic P, φ ∈ ModalLogic.ikbLogic P, CKBValid φ, IKBValid φ] := by
  tfae_have 1 → 2 := fun h ↦ ModalLogic.ckbLogic_le_ikbLogic h
  tfae_have 2 → 4 := ikbValid_of_mem_ikbLogic
  tfae_have 1 → 3 := ckbValid_of_mem_ckbLogic
  tfae_have 3 → 4 := CKBValid.toIKBValid
  tfae_have 4 → 1 := IKBValid.mem_ckbLogic
  tfae_finish

/-- Equivalence of theoremhood between constructive and intuitionistic symmetric modal logics:
`φ ∈ ckbLogic P ↔ φ ∈ ikbLogic P`. -/
theorem mem_ckbLogic_iff_mem_ikbLogic {φ : BimodalFormula P} :
    φ ∈ ModalLogic.ckbLogic P ↔ φ ∈ ModalLogic.ikbLogic P :=
  (completeness_ckb_ikb_tfae φ).out 1 2

/-- Bidirectional soundness and completeness for `CKB` with respect to `CKB`-models. -/
theorem mem_ckbLogic_iff_ckbValid {φ : BimodalFormula P} :
    φ ∈ ModalLogic.ckbLogic P ↔ CKBValid φ :=
  (completeness_ckb_ikb_tfae φ).out 1 3

/-- Bidirectional soundness and completeness for `CKB` with respect to `IKB`-models. -/
theorem mem_ckbLogic_iff_ikbValid {φ : BimodalFormula P} :
    φ ∈ ModalLogic.ckbLogic P ↔ IKBValid φ :=
  (completeness_ckb_ikb_tfae φ).out 1 4

/-- Bidirectional soundness and completeness for `IKB` with respect to `CKB`-models. -/
theorem mem_ikbLogic_iff_ckbValid {φ : BimodalFormula P} :
    φ ∈ ModalLogic.ikbLogic P ↔ CKBValid φ :=
  (completeness_ckb_ikb_tfae φ).out 2 3

/-- Equivalence of semantic validity across `CKB`-models and `IKB`-models. -/
theorem ckbValid_iff_ikbValid {φ : BimodalFormula P} : CKBValid φ ↔ IKBValid φ :=
  (completeness_ckb_ikb_tfae φ).out 3 4

end CKBCollapse
end BimodalFormula

namespace ModalLogic
section LogicCollapse

/-- Collapse of constructive and intuitionistic symmetric modal logics: `ckbLogic P` and
`ikbLogic P` coincide as sets of theorems. -/
theorem ckbLogic_eq_ikbLogic (P : Type u) : ckbLogic P = ikbLogic P :=
  ext fun _ ↦ BimodalFormula.mem_ckbLogic_iff_mem_ikbLogic

/-! ### Logic Extension Collapses, Strict Hierarchy, and Frame Validations -/

/-- Every axiom extension of `ckbLogic P` coincides with the corresponding axiom extension of
`ikbLogic P`. -/
theorem addAxioms_ckbLogic_eq_ikbLogic {P : Type u} (X : Set (BimodalFormula P)) :
    (ckbLogic P).addAxioms X = (ikbLogic P).addAxioms X := by
  rw [ckbLogic_eq_ikbLogic P]

/-- Collapse of constructive and intuitionistic serial-symmetric modal logics (`CDB = IDB`). -/
theorem cdbLogic_eq_idbLogic (P : Type u) : cdbLogic P = idbLogic P := by
  rw [cdbLogic_def, idbLogic_def, addAxioms_ckbLogic_eq_ikbLogic]

/-- Collapse of constructive and intuitionistic reflexive-symmetric modal logics (`CTB = ITB`). -/
theorem ctbLogic_eq_itbLogic (P : Type u) : ctbLogic P = itbLogic P := by
  rw [ctbLogic_def, itbLogic_def, addAxioms_ckbLogic_eq_ikbLogic]

/-- Collapse of constructive and intuitionistic symmetric-Euclidean modal logics
(`CKB5 = IKB5`). -/
theorem ckb5Logic_eq_ikb5Logic (P : Type u) : ckb5Logic P = ikb5Logic P := by
  rw [ckb5Logic_def, ikb5Logic_def, addAxioms_ckbLogic_eq_ikbLogic]

/-- Collapse of constructive and intuitionistic `S5` modal logics (`CS5 = IS5`). -/
theorem cs5Logic_eq_is5Logic (P : Type u) : cs5Logic P = is5Logic P := by
  rw [cs5Logic_def, is5Logic_def, addAxioms_ckbLogic_eq_ikbLogic]

/-- Standard box transitivity `□φ → □□φ` is derivable in `CKB5` from `B_□` and `5_◇`. -/
theorem fourTransBoxAx_mem_ckb5Logic {P : Type u} (φ : BimodalFormula P) :
    BimodalFormula.fourTransBoxAx φ ∈ ckb5Logic P := by
  have hckb5 : ckLogic P ≤ ckb5Logic P := ckLogic_le_ckbLogic.trans ckbLogic_le_ckb5Logic
  have hbbox : φ.box.imp φ.box.dia.box ∈ ckb5Logic P := by
    rw [← BimodalFormula.bBoxAx_def]
    exact ckbLogic_le_ckb5Logic (bBoxAx_mem_ckbLogic φ.box)
  have hfive : φ.box.dia.imp φ.box ∈ ckb5Logic P := by
    rw [← BimodalFormula.fiveDiaAx_def, ckb5Logic_def]
    exact subset_addAxioms_right _ _
      (Set.mem_union_right _ (BimodalFormula.fiveDiaAx_mem_fiveDiaSchema φ))
  rw [BimodalFormula.fourTransBoxAx_def]
  exact imp_trans_mem hckb5 hbbox (box_imp_of_imp hckb5 hfive)

/-- Diamond transitivity `4_◇ := ◇◇φ → ◇φ` is derivable in `CKB5` from `5_□` and `B_◇`. -/
theorem fourDiaAx_mem_ckb5Logic {P : Type u} (φ : BimodalFormula P) :
    BimodalFormula.fourDiaAx φ ∈ ckb5Logic P := by
  have hckb5 : ckLogic P ≤ ckb5Logic P := ckLogic_le_ckbLogic.trans ckbLogic_le_ckb5Logic
  have hfive : φ.dia.imp φ.dia.box ∈ ckb5Logic P := by
    rw [← BimodalFormula.fiveBoxAx_def, ckb5Logic_def]
    exact subset_addAxioms_right _ _
      (Set.mem_union_left _ (BimodalFormula.fiveBoxAx_mem_fiveBoxSchema φ))
  have hbdia : φ.dia.box.dia.imp φ.dia ∈ ckb5Logic P := by
    rw [← BimodalFormula.bDiaAx_def]
    exact ckbLogic_le_ckb5Logic (bDiaAx_mem_ckbLogic φ.dia)
  rw [BimodalFormula.fourDiaAx_def]
  exact imp_trans_mem hckb5 (dia_imp_of_imp hckb5 hfive) hbdia

/-- Axiom `4_□ := □□φ → □φ` is an immediate instance of `T_□` in `CTB`. -/
theorem fourBoxAx_mem_ctbLogic {P : Type u} (φ : BimodalFormula P) :
    BimodalFormula.fourBoxAx φ ∈ ctbLogic P := by
  rw [BimodalFormula.fourBoxAx_def, ← BimodalFormula.tBoxAx_def, ctbLogic_def]
  exact subset_addAxioms_right _ _
    (Set.mem_union_left _ (BimodalFormula.tBoxAx_mem_tBoxSchema φ.box))

/-- Equivalence between `cs5Logic P` (with literal `4_□ := □□φ → □φ`) and the standard
Simpson/Arisaka presentation adjoining `□φ → □□φ` (`fourTransBoxSchema P`). -/
theorem cs5Logic_eq_standard (P : Type u) :
    cs5Logic P = (ckbLogic P).addAxioms
      (BimodalFormula.tBoxSchema P ∪ BimodalFormula.tDiaSchema P ∪
        BimodalFormula.fourTransBoxSchema P ∪ BimodalFormula.fourDiaSchema P ∪
        BimodalFormula.fiveBoxSchema P ∪ BimodalFormula.fiveDiaSchema P) := by
  refine le_antisymm ?_ ?_
  · rw [cs5Logic_def, addAxioms_le_iff]
    refine ⟨le_addAxioms_left _ _, ?_⟩
    rintro θ (((((htb | htd) | hfb) | hfd) | h5b) | h5d)
    · exact subset_addAxioms_right _ _ (by simp [htb])
    · exact subset_addAxioms_right _ _ (by simp [htd])
    · rcases (BimodalFormula.mem_fourBoxSchema_iff).mp hfb with ⟨φ, rfl⟩
      rw [BimodalFormula.fourBoxAx_def, ← BimodalFormula.tBoxAx_def]
      exact subset_addAxioms_right _ _
        (by simp [BimodalFormula.tBoxAx_mem_tBoxSchema φ.box])
    · exact subset_addAxioms_right _ _ (by simp [hfd])
    · exact subset_addAxioms_right _ _ (by simp [h5b])
    · exact subset_addAxioms_right _ _ (by simp [h5d])
  · rw [addAxioms_le_iff]
    refine ⟨ckbLogic_le_cs5Logic, ?_⟩
    have hckb5 : ckb5Logic P ≤ cs5Logic P := by
      rw [ckb5Logic_def, addAxioms_le_iff]
      refine ⟨ckbLogic_le_cs5Logic, ?_⟩
      rintro θ (h5b | h5d)
      · rw [cs5Logic_def]
        exact subset_addAxioms_right _ _ (by simp [h5b])
      · rw [cs5Logic_def]
        exact subset_addAxioms_right _ _ (by simp [h5d])
    rintro θ (((((htb | htd) | hfb) | hfd) | h5b) | h5d)
    · rw [cs5Logic_def]
      exact subset_addAxioms_right _ _ (by simp [htb])
    · rw [cs5Logic_def]
      exact subset_addAxioms_right _ _ (by simp [htd])
    · rcases (BimodalFormula.mem_fourTransBoxSchema_iff).mp hfb with ⟨φ, rfl⟩
      exact hckb5 (fourTransBoxAx_mem_ckb5Logic φ)
    · rw [cs5Logic_def]
      exact subset_addAxioms_right _ _ (by simp [hfd])
    · rw [cs5Logic_def]
      exact subset_addAxioms_right _ _ (by simp [h5b])
    · rw [cs5Logic_def]
      exact subset_addAxioms_right _ _ (by simp [h5d])

/-- Equivalence between `is5Logic P` and the standard Simpson/Arisaka presentation adjoining
`□φ → □□φ` (`fourTransBoxSchema P`) to `ikbLogic P`. -/
theorem is5Logic_eq_standard (P : Type u) :
    is5Logic P = (ikbLogic P).addAxioms
      (BimodalFormula.tBoxSchema P ∪ BimodalFormula.tDiaSchema P ∪
        BimodalFormula.fourTransBoxSchema P ∪ BimodalFormula.fourDiaSchema P ∪
        BimodalFormula.fiveBoxSchema P ∪ BimodalFormula.fiveDiaSchema P) := by
  rw [← cs5Logic_eq_is5Logic P, cs5Logic_eq_standard P, ckbLogic_eq_ikbLogic P]

variable {P : Type u}

/-- Syntactic consistency of `CKB`: falsum `⊥` is not provable in `ckbLogic P`. -/
theorem bot_notMem_ckbLogic : (BimodalFormula.bot : BimodalFormula P) ∉ ckbLogic P :=
  fun hmem ↦ BimodalFormula.not_ikbValid_bot (BimodalFormula.mem_ckbLogic_iff_ikbValid.mp hmem)

/-- Non-degeneracy of `CKB`: `ckbLogic P` is strictly smaller than the inconsistent logic `⊤`. -/
theorem ckbLogic_ne_top : ckbLogic P ≠ ⊤ :=
  fun h ↦ bot_notMem_ckbLogic (h ▸ mem_top (BimodalFormula.bot : BimodalFormula P))

/-- Non-triviality of `CKB`: `ckbLogic P` strictly contains the empty modal logic `⊥`. -/
theorem bot_lt_ckbLogic : (⊥ : ModalLogic P) < ckbLogic P :=
  lt_of_le_not_ge bot_le fun hle ↦
    notMem_bot (BimodalFormula.top : BimodalFormula P) (hle (top_mem ckLogic_le_ckbLogic))

/-- Strict inclusion of constructive modal logic `CK` in `CKB`. -/
theorem ckLogic_lt_ckbLogic : ckLogic P < ckbLogic P := by
  rw [ckbLogic_eq_ikbLogic P]
  exact (ckLogic_lt_ikLogic P).trans (ikLogic_lt_ikbLogic P)

/-- Strict inclusion of intuitionistic modal logic `IK` in `CKB`. -/
theorem ikLogic_lt_ckbLogic : ikLogic P < ckbLogic P := by
  rw [ckbLogic_eq_ikbLogic P]
  exact ikLogic_lt_ikbLogic P

end LogicCollapse
end ModalLogic

namespace CKFrame
section FrameWitnesses

/-- Non-degenerate two-world equivalence-relation `CK`-frame with empty fallible set, equality as
the intuitionistic order, and total modal relation. -/
def s5Fin2Frame : CKFrame (Fin 2) where
  fallible := ∅
  le := Eq
  rel _ _ := True
  le_refl _ := rfl
  le_trans h₁ h₂ := h₁.trans h₂
  fallible_le hw _ := hw
  fallible_rel hw _ := hw

lemma s5Fin2Frame_def : s5Fin2Frame =
    ({ fallible := ∅,
       le := Eq,
       rel := fun _ _ ↦ True,
       le_refl := fun _ ↦ rfl,
       le_trans := fun h₁ h₂ ↦ h₁.trans h₂,
       fallible_le := fun hw _ ↦ hw,
       fallible_rel := fun hw _ ↦ hw } : CKFrame (Fin 2)) := rfl

@[simp, grind =] lemma s5Fin2Frame_fallible : s5Fin2Frame.fallible = ∅ := rfl

@[simp, grind =] lemma s5Fin2Frame_le_iff {w v : Fin 2} : s5Fin2Frame.le w v ↔ w = v := Iff.rfl

@[simp] lemma s5Fin2Frame_rel (w v : Fin 2) : s5Fin2Frame.rel w v := trivial

/-- The two-world equivalence-relation frame `s5Fin2Frame` is an `IKB`-frame. -/
theorem isIKBFrame_s5Fin2Frame : s5Fin2Frame.IsIKBFrame := by
  rw [isIKBFrame_iff, isIKFrame_iff, isForwardConfluent_iff, isBackwardConfluent_iff]
  exact ⟨⟨rfl, fun _ v _ _ _ ↦ ⟨v, rfl, trivial⟩, fun w _ _ _ _ ↦ ⟨w, rfl, trivial⟩⟩,
    ⟨fun _ _ _ ↦ trivial⟩⟩

section Validations
variable {P : Type u}

private lemma s5Fin2Frame_satisfies_imp {M : CKModel P (Fin 2)} (hM : M.toCKFrame = s5Fin2Frame)
    {w : Fin 2} {φ ψ : BimodalFormula P} :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := by
  rw [CKModel.satisfies_imp]
  refine ⟨fun h hφ ↦ h w (M.le_refl w) hφ, fun h v hwv hφ ↦ ?_⟩
  have heq : w = v := by simpa [hM] using hwv
  subst heq
  exact h hφ

private lemma s5Fin2Frame_satisfies_box {M : CKModel P (Fin 2)} (hM : M.toCKFrame = s5Fin2Frame)
    {w : Fin 2} {φ : BimodalFormula P} :
    M.Satisfies w φ.box ↔ ∀ u : Fin 2, M.Satisfies u φ := by
  rw [CKModel.satisfies_box]
  refine ⟨fun h u ↦ h w u (M.le_refl w) (by simp [hM]), fun h _ u _ _ ↦ h u⟩

private lemma s5Fin2Frame_satisfies_dia {M : CKModel P (Fin 2)} (hM : M.toCKFrame = s5Fin2Frame)
    {w : Fin 2} {φ : BimodalFormula P} :
    M.Satisfies w φ.dia ↔ ∃ u : Fin 2, M.Satisfies u φ := by
  rw [CKModel.satisfies_dia]
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ v _ ↦ Or.inr ⟨u, by simp [hM], hu⟩⟩
  rcases h w (M.le_refl w) with hfall | ⟨u, _, hu⟩
  · have hbot : w ∈ s5Fin2Frame.fallible := hM ▸ hfall
    simp at hbot
  · exact ⟨u, hu⟩

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `B_□ := φ → □◇φ`. -/
theorem s5Fin2Frame_validates_bBoxAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.bBoxAx φ) := by
  intro M hM w
  rw [BimodalFormula.bBoxAx_def, s5Fin2Frame_satisfies_imp hM, s5Fin2Frame_satisfies_box hM]
  intro hφ u
  exact (s5Fin2Frame_satisfies_dia hM).mpr ⟨w, hφ⟩

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `B_◇ := ◇□φ → φ`. -/
theorem s5Fin2Frame_validates_bDiaAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.bDiaAx φ) := by
  intro M hM w
  rw [BimodalFormula.bDiaAx_def, s5Fin2Frame_satisfies_imp hM, s5Fin2Frame_satisfies_dia hM]
  rintro ⟨u, hu⟩
  exact (s5Fin2Frame_satisfies_box hM).mp hu w

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `4_□ := □□φ → □φ`. -/
theorem s5Fin2Frame_validates_fourBoxAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.fourBoxAx φ) := by
  intro M hM w
  rw [BimodalFormula.fourBoxAx_def, s5Fin2Frame_satisfies_imp hM, s5Fin2Frame_satisfies_box hM]
  intro h
  exact (s5Fin2Frame_satisfies_box hM).mpr ((s5Fin2Frame_satisfies_box hM).mp (h 0))

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `□φ → □□φ`. -/
theorem s5Fin2Frame_validates_fourTransBoxAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.fourTransBoxAx φ) := by
  intro M hM w
  rw [BimodalFormula.fourTransBoxAx_def, s5Fin2Frame_satisfies_imp hM,
    s5Fin2Frame_satisfies_box hM, s5Fin2Frame_satisfies_box hM]
  intro h u
  exact (s5Fin2Frame_satisfies_box hM).mpr h

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `4_◇ := ◇◇φ → ◇φ`. -/
theorem s5Fin2Frame_validates_fourDiaAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.fourDiaAx φ) := by
  intro M hM w
  rw [BimodalFormula.fourDiaAx_def, s5Fin2Frame_satisfies_imp hM, s5Fin2Frame_satisfies_dia hM]
  rintro ⟨u, hu⟩
  exact (s5Fin2Frame_satisfies_dia hM).mpr ((s5Fin2Frame_satisfies_dia hM).mp hu)

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `5_□ := ◇φ → □◇φ`. -/
theorem s5Fin2Frame_validates_fiveBoxAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.fiveBoxAx φ) := by
  intro M hM w
  rw [BimodalFormula.fiveBoxAx_def, s5Fin2Frame_satisfies_imp hM, s5Fin2Frame_satisfies_dia hM,
    s5Fin2Frame_satisfies_box hM]
  intro h u
  exact (s5Fin2Frame_satisfies_dia hM).mpr h

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `5_◇ := ◇□φ → □φ`. -/
theorem s5Fin2Frame_validates_fiveDiaAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.fiveDiaAx φ) := by
  intro M hM w
  rw [BimodalFormula.fiveDiaAx_def, s5Fin2Frame_satisfies_imp hM, s5Fin2Frame_satisfies_dia hM,
    s5Fin2Frame_satisfies_box hM]
  rintro ⟨u, hu⟩
  exact (s5Fin2Frame_satisfies_box hM).mp hu

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `T_□ := □φ → φ`. -/
theorem s5Fin2Frame_validates_tBoxAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.tBoxAx φ) := by
  intro M hM w
  rw [BimodalFormula.tBoxAx_def, s5Fin2Frame_satisfies_imp hM, s5Fin2Frame_satisfies_box hM]
  intro h
  exact h w

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `T_◇ := φ → ◇φ`. -/
theorem s5Fin2Frame_validates_tDiaAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.tDiaAx φ) := by
  intro M hM w
  rw [BimodalFormula.tDiaAx_def, s5Fin2Frame_satisfies_imp hM, s5Fin2Frame_satisfies_dia hM]
  exact fun h ↦ ⟨w, h⟩

/-- The two-world equivalence-relation frame `s5Fin2Frame` validates `D := □φ → ◇φ`. -/
theorem s5Fin2Frame_validates_dAx (φ : BimodalFormula P) :
    s5Fin2Frame.Validates (BimodalFormula.dAx φ) := by
  intro M hM w
  rw [BimodalFormula.dAx_def, s5Fin2Frame_satisfies_imp hM, s5Fin2Frame_satisfies_box hM,
    s5Fin2Frame_satisfies_dia hM]
  exact fun h ↦ ⟨0, h 0⟩

/-- The three-world symmetric non-confluent counterexample frame does not validate the box
symmetry axiom `B_□` at an atomic variable. -/
theorem not_validates_bBoxAx_counterexampleSymmNotConfluent (p : P) :
    ¬ (CKModel.counterexampleSymmNotConfluent P).toCKFrame.Validates
      (BimodalFormula.bBoxAx (.var p)) := by
  intro hval
  exact CKModel.not_satisfies_bBoxAx_counterexampleSymmNotConfluent p
    (hval (CKModel.counterexampleSymmNotConfluent P) rfl 0)

/-- Existence of a consistent prime `CKB`-theory `Γ` containing an atomic formula `var p` while
omitting `(var p).box`, demonstrating that the initial pair `⟨Υ, Φ⟩` with `Γ ⊆ Φ` need not
satisfy `φ ∉ Υ ∪ Φ`. -/
theorem exists_isCKBTheory_mem_notMem_box (p : P) :
    ∃ Γ : IKCanonicalWorld (ModalLogic.ckbLogic P),
      BimodalFormula.var p ∈ Γ.1 ∧ (BimodalFormula.var p).box ∉ Γ.1 := by
  have hnot_mem : (BimodalFormula.var p).box ∉
      (ModalLogic.ckbLogic P).mpClosure (insert (BimodalFormula.var p) ∅) := by
    intro hmem
    have himp : (BimodalFormula.var p).imp (BimodalFormula.var p).box ∈ ModalLogic.ckbLogic P := by
      have h := (ModalLogic.mem_mpClosure_insert_iff ModalLogic.ckLogic_le_ckbLogic).mp hmem
      rwa [ModalLogic.mpClosure_empty] at h
    rcases CKModel.exists_nontrivial_ikbModel P with ⟨W, M, x, y, hIKB, _, _, hrel, hval⟩
    have hsat := CKModel.satisfies_of_mem_ikbLogic hIKB (ModalLogic.ckbLogic_le_ikbLogic himp) y
    have hy_sat : M.Satisfies y (BimodalFormula.var p) := (hval p).1
    have hbox : M.Satisfies y (BimodalFormula.var p).box :=
      (CKModel.satisfies_imp _ _ _ _).mp hsat y (M.le_refl y) hy_sat
    exact (hval p).2 (hbox y x (M.le_refl y) (hIKB.rel_symm hrel))
  obtain ⟨Γ, hsub, hΓ, hnotbox⟩ :=
    ModalLogic.exists_isConsistentPrimeTheory_of_notMem ModalLogic.ckLogic_le_ckbLogic hnot_mem
  exact ⟨⟨Γ, hΓ⟩, hsub (Set.mem_insert _ _), hnotbox⟩

end Validations
end FrameWitnesses
end CKFrame

namespace ModalLogic
section ExtensionConsistency
variable {P : Type u}

private lemma bot_notMem_ckbLogic_addAxioms_of_s5Fin2Frame {X : Set (BimodalFormula P)}
    (hX : ∀ θ ∈ X, CKFrame.s5Fin2Frame.Validates θ) :
    (BimodalFormula.bot : BimodalFormula P) ∉ (ckbLogic P).addAxioms X := by
  intro hmem
  let M : CKModel P (Fin 2) := CKFrame.s5Fin2Frame.botModel P
  have hM : M.IsCKBModel :=
    (CKFrame.isIKBFrame_iff_isCKBFrame_and_fallible_eq_empty.mp
      CKFrame.isIKBFrame_s5Fin2Frame).1
  have hsat := CKModel.satisfies_of_mem_addAxioms
    (fun _ hθ ↦ CKModel.satisfies_of_mem_ckbLogic hM hθ)
    (fun θ hθ u ↦ hX θ hθ M rfl u) hmem 0
  exact (CKModel.satisfies_bot M 0).mp hsat

/-- Syntactic consistency of `CDB`: falsum `⊥` is not provable in `cdbLogic P`. -/
theorem bot_notMem_cdbLogic : (BimodalFormula.bot : BimodalFormula P) ∉ cdbLogic P := by
  rw [cdbLogic_def]
  refine bot_notMem_ckbLogic_addAxioms_of_s5Fin2Frame fun θ hθ ↦ ?_
  rcases (BimodalFormula.mem_dSchema_iff).mp hθ with ⟨φ, rfl⟩
  exact CKFrame.s5Fin2Frame_validates_dAx φ

/-- Syntactic consistency of `CTB`: falsum `⊥` is not provable in `ctbLogic P`. -/
theorem bot_notMem_ctbLogic : (BimodalFormula.bot : BimodalFormula P) ∉ ctbLogic P := by
  rw [ctbLogic_def]
  refine bot_notMem_ckbLogic_addAxioms_of_s5Fin2Frame fun θ hθ ↦ ?_
  rcases hθ with htb | htd
  · rcases (BimodalFormula.mem_tBoxSchema_iff).mp htb with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_tBoxAx φ
  · rcases (BimodalFormula.mem_tDiaSchema_iff).mp htd with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_tDiaAx φ

/-- Syntactic consistency of `CKB5`: falsum `⊥` is not provable in `ckb5Logic P`. -/
theorem bot_notMem_ckb5Logic : (BimodalFormula.bot : BimodalFormula P) ∉ ckb5Logic P := by
  rw [ckb5Logic_def]
  refine bot_notMem_ckbLogic_addAxioms_of_s5Fin2Frame fun θ hθ ↦ ?_
  rcases hθ with h5b | h5d
  · rcases (BimodalFormula.mem_fiveBoxSchema_iff).mp h5b with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_fiveBoxAx φ
  · rcases (BimodalFormula.mem_fiveDiaSchema_iff).mp h5d with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_fiveDiaAx φ

/-- Syntactic consistency of `CS5`: falsum `⊥` is not provable in `cs5Logic P`. -/
theorem bot_notMem_cs5Logic : (BimodalFormula.bot : BimodalFormula P) ∉ cs5Logic P := by
  rw [cs5Logic_def]
  refine bot_notMem_ckbLogic_addAxioms_of_s5Fin2Frame fun θ hθ ↦ ?_
  rcases hθ with ((((htb | htd) | h4b) | h4d) | h5b) | h5d
  · rcases (BimodalFormula.mem_tBoxSchema_iff).mp htb with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_tBoxAx φ
  · rcases (BimodalFormula.mem_tDiaSchema_iff).mp htd with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_tDiaAx φ
  · rcases (BimodalFormula.mem_fourBoxSchema_iff).mp h4b with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_fourBoxAx φ
  · rcases (BimodalFormula.mem_fourDiaSchema_iff).mp h4d with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_fourDiaAx φ
  · rcases (BimodalFormula.mem_fiveBoxSchema_iff).mp h5b with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_fiveBoxAx φ
  · rcases (BimodalFormula.mem_fiveDiaSchema_iff).mp h5d with ⟨φ, rfl⟩
    exact CKFrame.s5Fin2Frame_validates_fiveDiaAx φ

/-- Non-degeneracy of `CS5`: `cs5Logic P` is strictly smaller than the inconsistent logic `⊤`. -/
theorem cs5Logic_ne_top : cs5Logic P ≠ ⊤ :=
  fun h ↦ bot_notMem_cs5Logic (h ▸ mem_top (BimodalFormula.bot : BimodalFormula P))

end ExtensionConsistency
end ModalLogic

end Arxiv240816428

end
