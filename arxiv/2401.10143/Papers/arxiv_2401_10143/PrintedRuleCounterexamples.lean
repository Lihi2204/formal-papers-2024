module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.RoughSoundness

/-!
# Counterexamples for Printed Rule, Table, and Side-Condition Discrepancies

Explicit finite counterexamples on enriched formal contexts and compatible rough formal contexts
refuting the unrepaired printed forms of rules, axiom orientations, and side conditions in
`arXiv:2401.10143v1`.

## Main declarations

- `Papers.arxiv_2401_10143.eqRoughContext`: diagonal compatible rough formal context
  `(W, W, =, =)` on any type `W`.
- `Papers.arxiv_2401_10143.exists_counterexample_printed_switchBox2`: concrete two-element
  `EnrichedContext` refuting the printed second $S_{a\Box x}$ rule (`main.tex` line 549).
- `Papers.arxiv_2401_10143.exists_counterexample_printed_switchDia1_same_label`: concrete
  two-element `EnrichedContext` refuting $S_{a\Diamond x}$ (`main.tex` line 524) when `b = a` and
  `Γ = Δ = 0` (matching the literal footnote condition `b ∉ Γ, Δ` on `main.tex` line 590).
- `Papers.arxiv_2401_10143.exists_counterexample_printed_psCompI_shared_label`: concrete
  two-element `EnrichedContext` refuting $S(I; S)$ (`main.tex` line 620) when `x` occurs in the
  parametric label `v` while `x ∉ Γ, Δ` (matching the literal footnote on `main.tex` line 660).
- `Papers.arxiv_2401_10143.exists_counterexample_table1_diaTrans_reversed`: concrete two-element
  `EnrichedContext` satisfying `SatisfiesExtAxiom .diaTrans` while refuting Table 1's reversed
  axiom $\Diamond p \vdash \Diamond\Diamond p$ (`main.tex` line 833).
- `Papers.arxiv_2401_10143.exists_counterexample_printed_swES`,
  `Papers.arxiv_2401_10143.counterexample_witnessRoughContext_printed_swES`: counterexamples
  refuting the printed `swES` conclusion with $y S_\Diamondblack a$ (`main.tex` line 875).
- `Papers.arxiv_2401_10143.exists_counterexample_printed_transE`,
  `Papers.arxiv_2401_10143.counterexample_witnessRoughContext_printed_transE`: counterexamples
  refuting the printed right-hand `trans` rule (`main.tex` line 909).

## Source correspondence

- `main.tex`, `arXiv:2401.10143v1`:
  - `\label{sec:calculus}`: `exists_counterexample_printed_switchBox2`,
    `exists_counterexample_printed_switchDia1_same_label`,
    `exists_counterexample_printed_psCompI_shared_label`.
  - `\label{axiom table}`: `exists_counterexample_table1_diaTrans_reversed`.
  - `\label{ssec: relational Kent calculus}`: `exists_counterexample_printed_swES`,
    `counterexample_witnessRoughContext_printed_swES`,
    `exists_counterexample_printed_transE`, `counterexample_witnessRoughContext_printed_transE`.

## Formalization Notes

Every declaration in this module witnesses a discrepancy in the compiled source text of
`arXiv:2401.10143v1` (details documented in `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u w

section EqRoughContext

/-- Diagonal compatible rough formal context on any type `W`, with `I = Eq` and `E = Eq`. -/
def eqRoughContext (W : Type u) : CompatibleRoughContext W W where
  I := Eq
  E := Eq
  equivE := eq_equivalence
  eCompat := by
    refine isICompatAA_iff.mpr ⟨fun _ ↦ Order.isExtent_lowerPolar, fun a ↦ ?_⟩
    have hEq : upperPolar (Eq : W → W → Prop) {a} = lowerPolar Eq {a} := by
      ext b
      simp [mem_upperPolar_iff, mem_lowerPolar_iff, eq_comm]
    rw [hEq]
    exact Order.isExtent_lowerPolar
  strictBoxCompat := by
    have hStrict : strictApprox (Eq : W → W → Prop) Eq = Eq := by
      funext a x
      exact propext ⟨fun h ↦ h a rfl, fun h _ hab ↦ hab ▸ h⟩
    rw [hStrict]
    exact isICompatAX_self Eq

/-- Definitional expansion of `eqRoughContext`. -/
lemma eqRoughContext_def (W : Type u) :
    eqRoughContext W =
      { I := Eq
        E := Eq
        equivE := eq_equivalence
        eCompat := (eqRoughContext W).eCompat
        strictBoxCompat := (eqRoughContext W).strictBoxCompat } := rfl

@[simp, grind =]
theorem eqRoughContext_I (W : Type u) : (eqRoughContext W).I = Eq := rfl

@[simp, grind =]
theorem eqRoughContext_E (W : Type u) : (eqRoughContext W).E = Eq := rfl

end EqRoughContext

section RelationalCounterexamples

private lemma lowerPolar_neRel_fin2 (a : Fin 2) :
    lowerPolar (neRel (Fin 2)) {a} = upperPolar Eq {if a = 0 then (1 : Fin 2) else 0} := by
  ext z
  simp only [mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff, forall_eq, neRel_iff]
  revert a z
  decide

private lemma upperPolar_neRel_fin2 (x : Fin 2) :
    upperPolar (neRel (Fin 2)) {x} = lowerPolar Eq {if x = 0 then (1 : Fin 2) else 0} := by
  ext z
  simp only [mem_upperPolar_iff, mem_lowerPolar_iff, Set.mem_singleton_iff, forall_eq, neRel_iff]
  revert x z
  decide

private def neDiaContext : EnrichedContext (Fin 2) (Fin 2) where
  I := Eq
  RBox := fun _ _ ↦ True
  RDia := neRel (Fin 2)
  RRhd := Eq
  rBox_compat := by
    refine ⟨fun x ↦ ⟨∅, ?_⟩, fun a ↦ ⟨∅, ?_⟩⟩ <;> ext z <;>
      simp [mem_lowerPolar_iff, mem_upperPolar_iff]
  rDia_compat := by
    refine ⟨fun a ↦ ?_, fun x ↦ ?_⟩
    · rw [lowerPolar_neRel_fin2]
      exact Order.isIntent_upperPolar
    · rw [upperPolar_neRel_fin2]
      exact Order.isExtent_lowerPolar
  rRhd_compat := by
    refine ⟨fun _ ↦ Order.isExtent_lowerPolar, fun a ↦ ?_⟩
    have hEq : upperPolar (Eq : Fin 2 → Fin 2 → Prop) {a} = lowerPolar Eq {a} := by
      ext b
      simp [mem_upperPolar_iff, mem_lowerPolar_iff, eq_comm]
    rw [hEq]
    exact Order.isExtent_lowerPolar

/-- Concrete enriched formal context on `Fin 2` refuting the unrepaired orientation of the second
$S_{a\Box x}$ rule as printed in `main.tex`: `{0 : p₀} ⊢ {0 R_□ 0}` is valid on `F` and `0` is
object-fresh in `0, 0`, yet `{1 :: p₀} ⊢ {b R_□ 0 ⇒ b I 1}` is not valid on `F`. -/
theorem exists_counterexample_printed_switchBox2 :
    ∃ F : EnrichedContext (Fin 2) (Fin 2),
      Sequent.ValidOn (ObjLbl := Fin 2) (FeatLbl := Fin 2) (PropVar := Fin 1) F
        {.objForm 0 (.var 0)} {.rel .rBox 0 0} ∧
      Sequent.ObjFresh (0 : Fin 2)
        (0 : Multiset (SeqItem (Fin 2) (Fin 2) (Fin 1))) 0 ∧
      ¬ Sequent.ValidOn (ObjLbl := Fin 2) (FeatLbl := Fin 2) (PropVar := Fin 1) F
        {.featForm 1 (.var 0)} {SeqItem.impBox 1 0} := by
  let F : EnrichedContext (Fin 2) (Fin 2) :=
    { I := (· = ·)
      RBox := fun _ _ ↦ True
      RDia := fun _ _ ↦ True
      RRhd := fun _ _ ↦ True
      rBox_compat := by
        refine ⟨fun x ↦ ⟨∅, ?_⟩, fun a ↦ ⟨∅, ?_⟩⟩ <;> ext z <;>
          simp [mem_lowerPolar_iff, mem_upperPolar_iff]
      rDia_compat := by
        refine ⟨fun a ↦ ⟨∅, ?_⟩, fun x ↦ ⟨∅, ?_⟩⟩ <;> ext z <;>
          simp [mem_lowerPolar_iff, mem_upperPolar_iff]
      rRhd_compat := by
        refine ⟨fun b ↦ ⟨∅, ?_⟩, fun a ↦ ⟨∅, ?_⟩⟩ <;> ext z <;>
          simp [mem_lowerPolar_iff, mem_upperPolar_iff] }
  refine ⟨F, ?_, Sequent.objFresh_zero_zero 0, ?_⟩
  · intro V α χ _
    exact ⟨.rel .rBox 0 0, Multiset.mem_singleton_self _, trivial⟩
  · intro hValid
    let V : Fin 1 → Concept (Fin 2) (Fin 2) F.I := fun _ ↦ Concept.ofAttribute F.I 1
    obtain ⟨δ, hδ, hSat⟩ := hValid V id id (by
      intro γ hγ
      rw [Multiset.mem_singleton.mp hγ]
      exact subset_upperPolar_lowerPolar F.I {1} (Set.mem_singleton 1))
    rw [Multiset.mem_singleton.mp hδ, SeqItem.sat_impRelAX_iff] at hSat
    have h01 : (0 : Fin 2) = 1 := hSat 0 trivial
    exact absurd h01 (by decide)

/-- Concrete enriched formal context on `Fin 2` (`I = Eq`, `RDia = neRel (Fin 2)`) refuting the
switch rule $S_{a\Diamond x}$ at `b = a = 0` with `Γ = Δ = 0`: `0` does not occur in `Γ, Δ`
(satisfying the literal footnote side condition on `main.tex` line 590), and the premise
`{y R_◇ 0 ⇒ 0 I y} ⊢ {0 : p₀}` is vacuously valid, yet the conclusion `{0 :: p₀} ⊢ {0 R_◇ 0}`
fails. -/
theorem exists_counterexample_printed_switchDia1_same_label :
    ∃ F : EnrichedContext (Fin 2) (Fin 2),
      Sequent.ObjFresh (0 : Fin 2)
        (0 : Multiset (SeqItem (Fin 2) (Fin 2) (Fin 1))) 0 ∧
      Sequent.ValidOn (ObjLbl := Fin 2) (FeatLbl := Fin 2) (PropVar := Fin 1) F
        {SeqItem.impRelXA .rDia 0 0} {.objForm 0 (.var 0)} ∧
      ¬ Sequent.ValidOn (ObjLbl := Fin 2) (FeatLbl := Fin 2) (PropVar := Fin 1) F
        {.featForm 0 (.var 0)} {.rel .rDia 0 0} := by
  refine ⟨neDiaContext, Sequent.objFresh_zero_zero 0, ?_, ?_⟩
  · intro V α χ hΓ
    have hImp := hΓ (SeqItem.impRelXA .rDia 0 0) (Multiset.mem_singleton_self _)
    rw [SeqItem.sat_impRelXA_iff] at hImp
    let y : Fin 2 := if α 0 = 0 then 1 else 0
    have hyne : y ≠ α 0 := by
      have hfin : ∀ w : Fin 2, (if w = 0 then (1 : Fin 2) else 0) ≠ w := by decide
      exact hfin (α 0)
    have hEq : α 0 = y := hImp y hyne
    exact False.elim (hyne hEq.symm)
  · intro hValid
    let V : Fin 1 → Concept (Fin 2) (Fin 2) neDiaContext.I :=
      fun _ ↦ Concept.ofAttribute neDiaContext.I 0
    obtain ⟨δ, hδ, hSat⟩ := hValid V (fun _ ↦ 0) (fun _ ↦ 0) (by
      intro γ hγ
      rw [Multiset.mem_singleton.mp hγ]
      exact subset_upperPolar_lowerPolar neDiaContext.I {0} (Set.mem_singleton 0))
    rw [Multiset.mem_singleton.mp hδ] at hSat
    exact hSat rfl

/-- Concrete enriched formal context on `Fin 2` refuting the pure-structure switch rule
$S(I; S)$ when the premise eigenvariable `x` occurs in the parametric label `v` while
`Sequent.FeatFresh x Γ Δ` holds (matching the literal side condition on `main.tex` line 660). -/
theorem exists_counterexample_printed_psCompI_shared_label :
    ∃ F : EnrichedContext (Fin 2) (Fin 2),
      RelExpr.rDia.IsPureT ∧
      (RelExpr.comp .jRel .iRel).IsPureT ∧
      Sequent.FeatFresh (0 : Fin 2)
        (0 : Multiset (SeqItem (Fin 2) (Fin 2) (Fin 1))) 0 ∧
      Sequent.ValidOn (ObjLbl := Fin 2) (FeatLbl := Fin 2) (PropVar := Fin 1) F
        {.rel .rDia 0 0} {.rel (.comp .jRel .iRel) 0 0} ∧
      ¬ Sequent.ValidOn (ObjLbl := Fin 2) (FeatLbl := Fin 2) (PropVar := Fin 1) F
        {.rel (.comp .iRel (.comp .jRel .iRel)) 0 0} {.rel (.comp .iRel .rDia) 0 0} := by
  refine ⟨neDiaContext, RelExpr.isPureT_rDia, RelExpr.isPureT_comp_jRel_iRel,
    Sequent.featFresh_zero_zero 0, ?_, fun hValid ↦ ?_⟩
  · intro V α χ _
    refine ⟨.rel (.comp .jRel .iRel) 0 0, Multiset.mem_singleton_self _, fun b hb ↦ ?_⟩
    exact hb
  · obtain ⟨δ, hδ, hSat⟩ := hValid (fun _ ↦ ⊥) (fun _ ↦ 0) (fun _ ↦ 0) (by
      intro γ hγ
      rw [Multiset.mem_singleton.mp hγ]
      intro y hy
      exact hy 0 rfl)
    rw [Multiset.mem_singleton.mp hδ] at hSat
    have h01 : (0 : Fin 2) = 1 := hSat 1 (show (1 : Fin 2) ≠ 0 by decide)
    exact absurd h01 (by decide)

/-- Concrete two-element enriched formal context (`I = neRel (Fin 2)`,
`RDia = complRel arrowFrame2`) satisfying the transitive correspondence condition
`SatisfiesExtAxiom .diaTrans` (and validating $\Diamond\Diamond p \vdash \Diamond p$) while
refuting the Table 1 formula $\Diamond p \vdash \Diamond\Diamond p$ (`main.tex` line 833). -/
theorem exists_counterexample_table1_diaTrans_reversed :
    ∃ F : EnrichedContext (Fin 2) (Fin 2),
      F.SatisfiesExtAxiom .diaTrans ∧
      F.ValidOnFrame ((Formula.var (0 : Fin 1)).dia.dia) (Formula.var 0).dia ∧
      ¬ F.ValidOnFrame (Formula.var (0 : Fin 1)).dia (Formula.var 0).dia.dia := by
  let F : EnrichedContext (Fin 2) (Fin 2) :=
    { I := neRel (Fin 2)
      RBox := neRel (Fin 2)
      RDia := complRel arrowFrame2
      RRhd := neRel (Fin 2)
      rBox_compat := isICompatAX_self (neRel (Fin 2))
      rDia_compat := isICompatXA_iff.mpr ⟨fun _ ↦ isIntent_neRel _, fun _ ↦ isExtent_neRel _⟩
      rRhd_compat := isICompatAA_iff.mpr ⟨fun _ ↦ isExtent_neRel _, fun _ ↦ isExtent_neRel _⟩ }
  have hDiaTrans : F.SatisfiesExtAxiom .diaTrans := by
    rw [EnrichedContext.satisfiesExtAxiom_diaTrans]
    intro x a hxa y hy
    change complRel arrowFrame2 x y
    rw [complRel_iff, mem_arrowFrame2_iff]
    rintro ⟨rfl, rfl⟩
    have h1a : complRel arrowFrame2 (1 : Fin 2) a := by
      rw [complRel_iff, mem_arrowFrame2_iff]
      rintro ⟨h10, _⟩
      exact absurd h10 (by decide)
    have h11 : neRel (Fin 2) 1 1 := hy ((mem_lowerPolar_singleton (complRel arrowFrame2)).mpr h1a)
    exact neRel_iff.mp h11 rfl
  refine ⟨F, hDiaTrans, hDiaTrans.validOnFrame (.var 0), fun hValid ↦ ?_⟩
  let V : Fin 1 → Concept (Fin 2) (Fin 2) F.I :=
    fun _ ↦ (conceptNeRelOrderIso (Fin 2)).symm {1}
  have hMod : (F.eval V (Formula.var 0).dia.dia).intent ⊆
      (F.eval V (Formula.var 0).dia).intent :=
    EnrichedContext.validInModel_iff_intent_subset.mp (hValid V)
  have h0in : (0 : Fin 2) ∈ (F.eval V (Formula.var 0).dia.dia).intent := by
    intro a ha
    change complRel arrowFrame2 0 a
    rw [complRel_iff, mem_arrowFrame2_iff]
    rintro ⟨_, rfl⟩
    have h1_int : (1 : Fin 2) ∈ (F.eval V (Formula.var 0).dia).intent := by
      intro b _
      change complRel arrowFrame2 1 b
      rw [complRel_iff, mem_arrowFrame2_iff]
      rintro ⟨h10, _⟩
      exact absurd h10 (by decide)
    exact neRel_iff.mp (Concept.rel_extent_intent ha h1_int) rfl
  have h0in1 : (0 : Fin 2) ∈ (F.eval V (Formula.var 0).dia).intent := hMod h0in
  exact h0in1 (show (1 : Fin 2) ∈ (V 0).extent from rfl) (mem_arrowFrame2_iff.mpr ⟨rfl, rfl⟩)

end RelationalCounterexamples

section RoughCounterexamples

/-- Counterexample on `CompatibleRoughContext (Fin 2) (Fin 2)` refuting the printed `swES`
conclusion `Γ, b S_□ x ⇒ b I y ⊢ y S_⧫ a, Δ` (with `a = 0` in place of `c = 2`): both side
conditions `ObjFresh 0 Γ 0` and `FeatFresh 1 Γ 0` hold (with `0 ≠ 2` and `1 ≠ 0`) and the premise
`eAtom 0 2 ::ₘ Γ ⊢ {sBoxAtom 0 0}` is valid, yet the printed conclusion fails. -/
theorem exists_counterexample_printed_swES {PropVar : Type w} :
    ∃ (G : CompatibleRoughContext (Fin 2) (Fin 2)),
      let Γ : Multiset (SeqItem ℕ ℕ PropVar) := {.rel .iRel 2 0}
      Sequent.ObjFresh 0 Γ 0 ∧
        Sequent.FeatFresh 1 Γ 0 ∧
        (0 : ℕ) ≠ 2 ∧
        (1 : ℕ) ≠ 0 ∧
        Sequent.ValidOn G.toEnrichedContext (SeqItem.eAtom 0 2 ::ₘ Γ) {SeqItem.sBoxAtom 0 0} ∧
        ¬ Sequent.ValidOn G.toEnrichedContext
          (SeqItem.impSBox 1 0 ::ₘ Γ) {SeqItem.sBlackDiaAtom 1 0} := by
  refine ⟨eqRoughContext (Fin 2), ?_⟩
  dsimp only
  have hObj : Sequent.ObjFresh 0 ({.rel .iRel 2 0} : Multiset (SeqItem ℕ ℕ PropVar)) 0 := by
    simp [Sequent.objFresh_iff]
  have hFeat : Sequent.FeatFresh 1 ({.rel .iRel 2 0} : Multiset (SeqItem ℕ ℕ PropVar)) 0 := by
    simp [Sequent.featFresh_iff]
  refine ⟨hObj, hFeat, by decide, by decide, ?_, ?_⟩
  · intro V α χ hΓ
    rw [Multiset.forall_mem_cons] at hΓ
    refine ⟨SeqItem.sBoxAtom 0 0, Multiset.mem_singleton_self _, ?_⟩
    rw [SeqItem.sat_sBoxAtom_iff, RoughContext.strictBox_iff]
    intro b hb
    exact hb.symm.trans (hΓ.1.trans (hΓ.2 _ (Multiset.mem_singleton_self _)))
  · intro hValid
    let α : ℕ → Fin 2 := fun n ↦ if n = 2 then 0 else 1
    let χ : ℕ → Fin 2 := fun _ ↦ 0
    obtain ⟨δ, hδ, hSat⟩ := hValid (fun _ ↦ ⊥) α χ (by
      intro γ hγ
      rcases Multiset.mem_cons.mp hγ with rfl | hγ'
      · rw [SeqItem.sat_impSBox_iff]
        exact fun b hb ↦ hb b rfl
      · rw [Multiset.mem_singleton.mp hγ']
        rfl)
    rw [Multiset.mem_singleton.mp hδ, SeqItem.sat_sBlackDiaAtom_iff,
      RoughContext.strictBlackDia_iff, RoughContext.strictBox_iff] at hSat
    have h10 : (1 : Fin 2) = 0 := hSat 1 rfl
    exact absurd h10 (by decide)

/-- Non-degenerate counterexample on `witnessRoughContext` (`Fin 3`, where `E` is non-identity and
`strictBox ⊂ I ⊂ laxBox`) refuting the printed `swES` conclusion. -/
theorem counterexample_witnessRoughContext_printed_swES {PropVar : Type w} :
    let Γ : Multiset (SeqItem ℕ ℕ PropVar) := {SeqItem.sBoxAtom 2 0}
    Sequent.ObjFresh 0 Γ 0 ∧
      Sequent.FeatFresh 1 Γ 0 ∧
      Sequent.ValidOn witnessRoughContext.toEnrichedContext
        (SeqItem.eAtom 0 2 ::ₘ Γ) {SeqItem.sBoxAtom 0 0} ∧
      ¬ Sequent.ValidOn witnessRoughContext.toEnrichedContext
        (SeqItem.impSBox 1 0 ::ₘ Γ) {SeqItem.sBlackDiaAtom 1 0} := by
  dsimp only
  have hObj :
      Sequent.ObjFresh 0 ({SeqItem.sBoxAtom 2 0} : Multiset (SeqItem ℕ ℕ PropVar)) 0 := by
    simp [Sequent.objFresh_iff]
  have hFeat :
      Sequent.FeatFresh 1 ({SeqItem.sBoxAtom 2 0} : Multiset (SeqItem ℕ ℕ PropVar)) 0 := by
    simp [Sequent.featFresh_iff]
  refine ⟨hObj, hFeat, ?_, ?_⟩
  · intro V α χ hΓ
    rw [Multiset.forall_mem_cons] at hΓ
    refine ⟨SeqItem.sBoxAtom 0 0, Multiset.mem_singleton_self _, ?_⟩
    rw [SeqItem.sat_sBoxAtom_iff, RoughContext.strictBox_iff]
    intro b hb
    exact hΓ.2 _ (Multiset.mem_singleton_self _) b
      (witnessRoughContext.equivE.trans (witnessRoughContext.equivE.symm hΓ.1) hb)
  · intro hValid
    let α : ℕ → Fin 3 := fun n ↦ if n = 2 then 2 else 0
    let χ : ℕ → Fin 3 := fun _ ↦ 0
    obtain ⟨δ, hδ, hSat⟩ := hValid (fun _ ↦ ⊥) α χ (by
      intro γ hγ
      rcases Multiset.mem_cons.mp hγ with rfl | hγ'
      · rw [SeqItem.sat_impSBox_iff]
        exact fun b hb ↦ witnessRoughContext.strictBox_le_I b 0 hb
      · rw [Multiset.mem_singleton.mp hγ', SeqItem.sat_sBoxAtom_iff, RoughContext.strictBox_iff]
        intro b hb
        change b ≠ 0
        rcases hb with ⟨h2, _⟩ | hEq
        · exact absurd h2 (by decide)
        · rw [← hEq]
          decide)
    rw [Multiset.mem_singleton.mp hδ, SeqItem.sat_sBlackDiaAtom_iff,
      RoughContext.strictBlackDia_iff, RoughContext.strictBox_iff] at hSat
    exact neRel_iff.mp (hSat 0 (witnessRoughContext.equivE.refl 0)) rfl

/-- Counterexample on `CompatibleRoughContext (Fin 2) (Fin 2)` refuting the printed right-hand
`trans` rule (`main.tex` line 909): with distinct labels `0, 1, 2`, the premise
`{1 E 2} ⊢ {0 E 1, 1 E 2}` is trivially valid, while `{1 E 2} ⊢ {0 E 2}` fails. -/
theorem exists_counterexample_printed_transE {PropVar : Type w} :
    ∃ (G : CompatibleRoughContext (Fin 2) (Fin 2)),
      Sequent.ValidOn G.toEnrichedContext
        ({SeqItem.eAtom 1 2} : Multiset (SeqItem ℕ ℕ PropVar))
        (SeqItem.eAtom 0 1 ::ₘ {SeqItem.eAtom 1 2}) ∧
      ¬ Sequent.ValidOn G.toEnrichedContext
        ({SeqItem.eAtom 1 2} : Multiset (SeqItem ℕ ℕ PropVar))
        {SeqItem.eAtom 0 2} := by
  refine ⟨eqRoughContext (Fin 2), ?_, fun hValid ↦ ?_⟩
  · intro V α χ hΓ
    exact ⟨SeqItem.eAtom 1 2, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _),
      hΓ _ (Multiset.mem_singleton_self _)⟩
  · let α : ℕ → Fin 2 := fun n ↦ if n = 0 then 1 else 0
    obtain ⟨δ, hδ, hSat⟩ := hValid (fun _ ↦ ⊥) α (fun _ ↦ 0) (by
      intro γ hγ
      rw [Multiset.mem_singleton.mp hγ]
      exact rfl)
    rw [Multiset.mem_singleton.mp hδ] at hSat
    have h10 : (1 : Fin 2) = 0 := hSat
    exact absurd h10 (by decide)

/-- Non-degenerate counterexample on `witnessRoughContext` (`Fin 3`, where `E` is non-identity and
`strictBox ⊂ I ⊂ laxBox`) refuting the printed right-hand `trans` rule (`main.tex` line 909). -/
theorem counterexample_witnessRoughContext_printed_transE {PropVar : Type w} :
    Sequent.ValidOn witnessRoughContext.toEnrichedContext
      ({SeqItem.eAtom 1 2} : Multiset (SeqItem ℕ ℕ PropVar))
      (SeqItem.eAtom 0 1 ::ₘ {SeqItem.eAtom 1 2}) ∧
    ¬ Sequent.ValidOn witnessRoughContext.toEnrichedContext
      ({SeqItem.eAtom 1 2} : Multiset (SeqItem ℕ ℕ PropVar))
      {SeqItem.eAtom 0 2} := by
  refine ⟨?_, fun hValid ↦ ?_⟩
  · intro V α χ hΓ
    exact ⟨SeqItem.eAtom 1 2, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _),
      hΓ _ (Multiset.mem_singleton_self _)⟩
  · let α : ℕ → Fin 3 := fun n ↦ if n = 0 then 2 else 0
    obtain ⟨δ, hδ, hSat⟩ := hValid (fun _ ↦ ⊥) α (fun _ ↦ 0) (by
      intro γ hγ
      rw [Multiset.mem_singleton.mp hγ]
      exact witnessRoughContext.equivE.refl 0)
    rw [Multiset.mem_singleton.mp hδ] at hSat
    rcases hSat with ⟨h2, _⟩ | hEq
    · exact absurd h2 (by decide)
    · exact absurd hEq (by decide)

end RoughCounterexamples

end Papers.arxiv_2401_10143
