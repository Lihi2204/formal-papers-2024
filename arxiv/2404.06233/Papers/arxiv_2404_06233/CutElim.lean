module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Atkey, Wen Kokke, "A Semantic Proof
   of Generalised Cut Elimination for Deep Inference", arXiv:2404.06233,
   https://arxiv.org/abs/2404.06233, DOI: https://doi.org/10.46298/entics.14870. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06233.Algebra

/-!
# Semantic Cut Elimination, Completeness, and Source Discrepancy Counterexamples

This file formalizes Sections 4 and 5 of Robert Atkey and Wen Kokke, *A Semantic Proof of
Generalised Cut Elimination for Deep Inference* (`arXiv:2404.06233`), together with explicit
formal counterexamples to the two verified source discrepancies in `mav-semantics.tex`.

## Main declarations

- `nmavAlg`, `nmavVal`: the normal-proof MAV-algebra `(nmavFrame α).toMavAlgebra` and canonical
  atomic valuation `a ↦ (nmavFrame α).embed (NMav.mk (.neg a))`.
- `closed_switch_tens_right`, `closed_switch_tens_left`: $+$-closed lower-set `switch`
  inclusion inequalities mediating interaction under tensor.
- `eta_le_interp_neg`, `interp_pos_le_himp`, `embedding_sem`: main semantic embedding
  inequality `interp (nmavAlg α) (nmavVal α) P ≤ (nmavAlg α).neg ((nmavFrame α).embed (NMav.mk P))`.
- `cut_elim`, `derives_unit_iff_normalDerives_unit`: generalised cut elimination for MAV
  (`Derives P .unit → NormalDerives P .unit`).
- `mavFrame_completeness_normal`, `mavFrame_completeness`, `derives_unit_iff_mavFrame_valid`,
  `normalDerives_unit_iff_mavFrame_valid`, `mavAlgebra_completeness`,
  `derives_unit_iff_mavAlgebra_valid`: completeness of MAV for MAV-frame and MAV-algebra
  semantics.
- `mechanisation_example_cut_elim`, `switch_interact_example_cut_elim`,
  `not_derives_pos_unit`, `not_normalDerives_pos_unit`,
  `derives_unit_tens_pos_neg_not_normal`: motivating normalization witness, consistency of MAV,
  and strict separation of general vs. normal derivations away from `.unit`.
- `NonCommStarAutonomousPoset`, `NonCommMavAlgebra`, `ChuNonComm4`, `chuNonComm4MavAlg`,
  `erratum_starAutonomous_not_comm_mul`, `erratum_starAutonomous_not_comm_parr`,
  `erratum_starAutonomous_not_linear_distrib`, `erratum_starAutonomous_unsound`: explicit
  16-element counterexample showing that omitting commutativity from the definition of
  $*$-autonomous partial orders invalidates `parr` commutativity, linear distributivity,
  structural equivalence congruence, and soundness.
- `erratum_printed_plus_seq_interchange_false`: explicit counterexample in
  `chuBoolMixMavAlgebra` to the printed typo `(w ◁ x) ⊕ (y ◁ z) ≤ (x ⊕ y) ◁ (x ⊕ z)`.

## Source correspondence

- Canonical valuation, switch inequalities, and main embedding proposition (`nmavVal`,
  `closed_switch_tens_right`, `closed_switch_tens_left`, `embedding_sem`):
  `mav-cut-elimination.tex` (Section 4).
- Generalised cut elimination (`cut_elim`): `mav-cut-elimination.tex` (Section 4).
- Completeness for MAV-frame semantics (`mavFrame_completeness`,
  `mavFrame_completeness_normal`): `mav-cut-elimination.tex` (Section 4).
- Motivating normalization example (`mechanisation_example_cut_elim`):
  `mav-mechanisation.tex` (Section 5).

## Formalization Notes

- In `mav-semantics.tex` (lines 52-59), `defn:star-autonomous` defines a $*$-autonomous partial
  order using only a pomonoid `(⊗, I)` rather than a commutative pomonoid, whereas the
  preceding prose, `defn:residual`, `prop:mav-algebra-consequences`(1)-(2), and `thm:soundness`
  require commutativity of `⊗`. `ChuNonComm4` and `chuNonComm4MavAlg` witness a genuine
  16-element non-commutative model satisfying every printed axiom of `defn:star-autonomous` and
  `defn:mav-algebra` (without commutativity) in which `parr` commutativity, linear
  distributivity, structural equivalence congruence, and soundness of MAV fail.
- In `mav-semantics.tex` (line 137), item (8) of `prop:mav-algebra-consequences` prints
  `(w ◁ x) ⊕ (y ◁ z) ≤ (x ⊕ y) ◁ (x ⊕ z)` with `x` in place of `w` in the first factor on the
  right-hand side; `erratum_printed_plus_seq_interchange_false` refutes this printed inequality
  in `chuBoolMixMavAlgebra`.
-/

namespace Papers.arxiv_2404_06233

open PaperLib (Pomonoid ResiduatedCommPomonoid IsDuoidal ClosedLowerSet ChuPoset)

@[expose] public section

/-! ## Canonical Valuation and Main Embedding Proposition -/

section CanonicalEmbedding

/-- MAV-algebra induced by the normal proof MAV-frame `nmavFrame α`. -/
abbrev nmavAlg (α : Type*) : MavAlgebra (nmavFrame α).ModelCarrier :=
  (nmavFrame α).toMavAlgebra

/-- Canonical valuation of atoms `V(a) = η^c(η^+(a̅))` in `(nmavFrame α).ModelCarrier`. -/
def nmavVal (α : Type*) (a : α) : (nmavFrame α).ModelCarrier :=
  (nmavFrame α).embed (NMav.mk (.neg a))

/-- Definitional presentation of `nmavVal`. -/
lemma nmavVal_def (α : Type*) (a : α) :
    nmavVal α a = (nmavFrame α).embed (NMav.mk (.neg a)) := rfl

/-- Positive coordinate of `nmavVal α a`. -/
@[simp, grind =] lemma nmavVal_pos (α : Type*) (a : α) :
    (nmavVal α a).pos = ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk (.neg a)) := rfl

/-- Negative coordinate of `nmavVal α a`. -/
@[simp, grind =] lemma nmavVal_neg (α : Type*) (a : α) :
    (nmavVal α a).neg =
      (nmavFrame α).closedDay.himp
        (ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk (.neg a)))
        (nmavFrame α).closedOne := rfl

private lemma closedDay_mul_eta_himp_le {α : Type*} (P A B : MavStructure α)
    (hswitch : ∀ Y : MavStructure α,
      NormalDerives (.parr A Y) .unit → NormalDerives (.parr P Y) B) :
    (nmavFrame α).closedDay.mul
        (ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk P))
        ((nmavFrame α).closedDay.himp
          (ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk A))
          (nmavFrame α).closedOne) ≤
      ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk B) := by
  let F := nmavFrame α
  rw [F.closedDay_mul, ClosedLowerSet.eta_def,
    ClosedLowerSet.dayMul_alpha_left F.add_le_add F.parr F.add_parr_distrib,
    ClosedLowerSet.alpha_le_iff, ClosedLowerSet.forget_apply]
  refine le_trans ?_ (ClosedLowerSet.iic_le_forget_eta F.add_le_add (NMav.mk B))
  rintro z hz
  rw [SetLike.mem_coe, Pomonoid.mem_dayMul] at hz
  obtain ⟨x, hx, y, hy, hzx⟩ := hz
  rw [LowerSet.mem_Iic_iff] at hx
  rw [ClosedLowerSet.mem_toLowerSet, F.closedDay_himp, ClosedLowerSet.mem_dayHimp] at hy
  have hmem : F.parr.mul (NMav.mk A) y ∈ F.closedOne :=
    hy (NMav.mk A) (ClosedLowerSet.self_mem_eta F.add_le_add (NMav.mk A))
  rw [MavFrame.mem_closedOne, NMav.one_eq] at hmem
  induction y using NMav.ind with | h Y =>
  induction z using NMav.ind with | h Z =>
  rw [NMav.parr_mk] at hmem
  have hder : NormalDerives (.parr A Y) .unit := (NMav.mk_le_mk _ _).mp hmem
  have hle1 : NMav.mk Z ≤ NMav.mk (.parr P Y) :=
    hzx.trans ((F.parr.mul_le_mul_left hx (NMav.mk Y)).trans_eq (NMav.parr_mk P Y))
  have hle2 : NMav.mk (.parr P Y) ≤ NMav.mk B := (NMav.mk_le_mk _ _).mpr (hswitch Y hder)
  exact LowerSet.mem_Iic_iff.mpr (hle1.trans hle2)

/-- Right-factor $+$-closed switch inclusion mediating interaction under tensor:
`η^+(Q ⊗ R) • (η^+(Q) ⊸ I) ≤ η^+(R)`. -/
theorem closed_switch_tens_right {α : Type*} (Q R : MavStructure α) :
    (nmavFrame α).closedDay.mul
        (ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk (.tens Q R)))
        ((nmavFrame α).closedDay.himp
          (ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk Q))
          (nmavFrame α).closedOne) ≤
      ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk R) :=
  closedDay_mul_eta_himp_le (.tens Q R) Q R fun _ ↦ NormalDerives.switch_tens_unit_left

/-- Left-factor symmetric $+$-closed switch inclusion:
`η^+(Q ⊗ R) • (η^+(R) ⊸ I) ≤ η^+(Q)`. -/
theorem closed_switch_tens_left {α : Type*} (Q R : MavStructure α) :
    (nmavFrame α).closedDay.mul
        (ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk (.tens Q R)))
        ((nmavFrame α).closedDay.himp
          (ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk R))
          (nmavFrame α).closedOne) ≤
      ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk Q) :=
  closedDay_mul_eta_himp_le (.tens Q R) R Q fun _ ↦ NormalDerives.switch_tens_unit_right

private lemma chuPoset_pos_le_himp_of_le_neg {α : Type*} [PartialOrder α]
    {R : ResiduatedCommPomonoid α} {k : α} (c : ChuPoset R k) {x : α} (hx : x ≤ c.neg) :
    c.pos ≤ R.himp x k := by
  rw [R.le_himp_iff]
  exact (R.mul_le_mul_right c.pos hx).trans c.le_dual

/-- Negative-coordinate embedding invariant: `η^+(P) ≤ ⟦P⟧⁻` in `(nmavFrame α).ModelCarrier`
under the canonical valuation `nmavVal α`. -/
theorem eta_le_interp_neg {α : Type*} (P : MavStructure α) :
    ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk P) ≤
      (interp (nmavAlg α) (nmavVal α) P).neg := by
  let F := nmavFrame α
  let M := nmavAlg α
  let V := nmavVal α
  induction P with
  | pos a =>
    change ClosedLowerSet.eta F.add_le_add (NMav.mk (.pos a)) ≤
      F.closedDay.himp (ClosedLowerSet.eta F.add_le_add (NMav.mk (.neg a))) F.closedOne
    rw [F.closedDay.le_himp_iff_right, F.closedDay_mul,
      ← ClosedLowerSet.distribDayResiduated_mul F.add_le_add F.parr F.add_parr_distrib,
      ← ClosedLowerSet.eta_distribDay_mul F.add_le_add F.parr F.add_parr_distrib]
    change ClosedLowerSet.eta F.add_le_add (F.parr.mul (NMav.mk (.neg a)) (NMav.mk (.pos a))) ≤
      F.closedDay.one
    rw [F.closedDay_one,
      ← ClosedLowerSet.distribDayResiduated_one F.add_le_add F.parr F.add_parr_distrib,
      ← ClosedLowerSet.eta_distribDay_one F.add_le_add F.parr F.add_parr_distrib]
    refine ClosedLowerSet.eta_mono F.add_le_add ?_
    rw [NMav.parr_mk, NMav.one_eq]
    exact (NMav.mk_le_mk _ _).mpr (NormalDerives.atomInteract a)
  | neg a =>
    rw [interp_neg, F.toMavAlgebra_neg_neg, nmavVal_pos]
  | unit =>
    rw [interp_unit, F.toMavAlgebra_one_neg]
    change ClosedLowerSet.eta F.add_le_add (NMav.mk .unit) ≤ F.closedDay.one
    rw [F.closedDay_one,
      ← ClosedLowerSet.distribDayResiduated_one F.add_le_add F.parr F.add_parr_distrib,
      ← ClosedLowerSet.eta_distribDay_one F.add_le_add F.parr F.add_parr_distrib, NMav.one_eq]
  | seq Q R ihQ ihR =>
    rw [interp_seq, F.toMavAlgebra_seq_neg]
    refine (ClosedLowerSet.eta_duoidalDay_mul_le F.add_le_add F.seq F.add_seq_interchange
      (NMav.mk Q) (NMav.mk R)).trans ?_
    exact F.closedSeq.mul_le_mul ihQ ihR
  | parr Q R ihQ ihR =>
    rw [interp_parr, F.toMavAlgebra_parr_neg, ← NMav.parr_mk, F.closedDay_mul,
      ← ClosedLowerSet.distribDayResiduated_mul F.add_le_add F.parr F.add_parr_distrib,
      ClosedLowerSet.eta_distribDay_mul F.add_le_add F.parr F.add_parr_distrib]
    exact F.closedDay.mul_le_mul ihQ ihR
  | wth Q R ihQ ihR =>
    rw [interp_wth, F.modelSemilatticeInf_inf_neg]
    refine (ClosedLowerSet.eta_op_le_sup F.add_le_add (NMav.mk Q) (NMav.mk R)).trans ?_
    exact ClosedLowerSet.sup_le F.add_le_add
      (ihQ.trans (ClosedLowerSet.le_sup_left F.add_le_add _ _))
      (ihR.trans (ClosedLowerSet.le_sup_right F.add_le_add _ _))
  | plus Q R ihQ ihR =>
    rw [interp_plus, F.toMavAlgebra_plus_neg]
    refine le_inf ?_ ?_
    · exact (ClosedLowerSet.eta_mono F.add_le_add
        ((NMav.mk_le_mk (.plus Q R) Q).mpr (NormalDerives.left Q R))).trans ihQ
    · exact (ClosedLowerSet.eta_mono F.add_le_add
        ((NMav.mk_le_mk (.plus Q R) R).mpr (NormalDerives.right Q R))).trans ihR
  | tens Q R ihQ ihR =>
    rw [interp_tens, F.toMavAlgebra_mul_neg]
    refine le_inf ?_ ?_
    · rw [F.closedDay.le_himp_iff]
      have hposR :
          (interp M V R).pos ≤
            F.closedDay.himp (ClosedLowerSet.eta F.add_le_add (NMav.mk R)) F.closedOne :=
        chuPoset_pos_le_himp_of_le_neg (interp M V R) ihR
      exact (F.closedDay.mul_le_mul_right _ hposR).trans
        ((closed_switch_tens_left Q R).trans ihQ)
    · rw [F.closedDay.le_himp_iff]
      have hposQ :
          (interp M V Q).pos ≤
            F.closedDay.himp (ClosedLowerSet.eta F.add_le_add (NMav.mk Q)) F.closedOne :=
        chuPoset_pos_le_himp_of_le_neg (interp M V Q) ihQ
      exact (F.closedDay.mul_le_mul_right _ hposQ).trans
        ((closed_switch_tens_right Q R).trans ihR)

/-- Positive-coordinate embedding invariant: `⟦P⟧⁺ ≤ η^+(P) ⊸ I` in
`(nmavFrame α).ModelCarrier` under `nmavVal α`. -/
theorem interp_pos_le_himp {α : Type*} (P : MavStructure α) :
    (interp (nmavAlg α) (nmavVal α) P).pos ≤
      (nmavFrame α).closedDay.himp
        (ClosedLowerSet.eta (nmavFrame α).add_le_add (NMav.mk P))
        (nmavFrame α).closedOne :=
  chuPoset_pos_le_himp_of_le_neg (interp (nmavAlg α) (nmavVal α) P) (eta_le_interp_neg P)

/-- Main semantic embedding proposition: for every structure `P`,
`⟦P⟧ ≤ ¬ η^c(η^+(P))` in `(nmavFrame α).ModelCarrier` under `nmavVal α`. -/
theorem embedding_sem {α : Type*} (P : MavStructure α) :
    interp (nmavAlg α) (nmavVal α) P ≤
      (nmavAlg α).neg ((nmavFrame α).embed (NMav.mk P)) := by
  rw [ChuPoset.le_def, (nmavFrame α).toMavAlgebra_neg_pos, (nmavFrame α).toMavAlgebra_neg_neg,
    (nmavFrame α).embed_pos, (nmavFrame α).embed_neg]
  exact ⟨interp_pos_le_himp P, eta_le_interp_neg P⟩

end CanonicalEmbedding

/-! ## Generalised Cut Elimination and Completeness -/

section CutEliminationAndCompleteness

universe u

/-- Semantic validity of `P` in the normal-proof MAV-algebra `(nmavAlg α, nmavVal α)` directly
yields a normal derivation `NormalDerives P .unit`. -/
theorem normalDerives_unit_of_nmav_valid {α : Type*} {P : MavStructure α}
    (h : (nmavAlg α).one ≤ interp (nmavAlg α) (nmavVal α) P) :
    NormalDerives P .unit := by
  have hle : (nmavAlg α).one ≤ (nmavAlg α).neg ((nmavFrame α).embed (NMav.mk P)) :=
    h.trans (embedding_sem P)
  rw [ChuPoset.le_def, (nmavFrame α).toMavAlgebra_one_neg, (nmavFrame α).toMavAlgebra_neg_neg,
    (nmavFrame α).embed_pos] at hle
  have hmem : NMav.mk P ∈ (nmavFrame α).closedOne :=
    hle.2 (ClosedLowerSet.self_mem_eta (nmavFrame α).add_le_add (NMav.mk P))
  rw [MavFrame.mem_closedOne, NMav.one_eq] at hmem
  exact (NMav.mk_le_mk P .unit).mp hmem

/-- Generalised cut elimination for MAV: every symmetric MAV proof `Derives P .unit` admits a
normal MAV proof `NormalDerives P .unit`. -/
theorem cut_elim {α : Type*} {P : MavStructure α} (h : Derives P .unit) :
    NormalDerives P .unit :=
  normalDerives_unit_of_nmav_valid (mavFrame_soundness h (nmavFrame α) (nmavVal α))

/-- Equivalence between symmetric derivability of `.unit` and normal derivability of `.unit`. -/
theorem derives_unit_iff_normalDerives_unit {α : Type*} (P : MavStructure α) :
    Derives P .unit ↔ NormalDerives P .unit :=
  ⟨cut_elim, NormalDerives.toDerives⟩

/-- Completeness of normal MAV for MAV-frame semantics: if `one ≤ ⟦P⟧` in every MAV-frame-induced
MAV-algebra over `Type u`, then `NormalDerives P .unit`. -/
theorem mavFrame_completeness_normal {α : Type u} {P : MavStructure α}
    (hvalid : ∀ {β : Type u} [PartialOrder β] (F : MavFrame β) (V : α → F.ModelCarrier),
      F.toMavAlgebra.one ≤ interp F.toMavAlgebra V P) :
    NormalDerives P .unit :=
  normalDerives_unit_of_nmav_valid (hvalid (nmavFrame α) (nmavVal α))

/-- Completeness of MAV for MAV-frame semantics: if `one ≤ ⟦P⟧` in every MAV-frame-induced
MAV-algebra over `Type u`, then `Derives P .unit`. -/
theorem mavFrame_completeness {α : Type u} {P : MavStructure α}
    (hvalid : ∀ {β : Type u} [PartialOrder β] (F : MavFrame β) (V : α → F.ModelCarrier),
      F.toMavAlgebra.one ≤ interp F.toMavAlgebra V P) :
    Derives P .unit :=
  (mavFrame_completeness_normal hvalid).toDerives

/-- Soundness and completeness characterization of `Derives P .unit` via MAV-frame semantics. -/
theorem derives_unit_iff_mavFrame_valid {α : Type u} (P : MavStructure α) :
    Derives P .unit ↔
      ∀ {β : Type u} [PartialOrder β] (F : MavFrame β) (V : α → F.ModelCarrier),
        F.toMavAlgebra.one ≤ interp F.toMavAlgebra V P :=
  ⟨fun h {_} _ F V ↦ mavFrame_soundness h F V, mavFrame_completeness⟩

/-- Soundness and completeness characterization of `NormalDerives P .unit` via MAV-frame
semantics. -/
theorem normalDerives_unit_iff_mavFrame_valid {α : Type u} (P : MavStructure α) :
    NormalDerives P .unit ↔
      ∀ {β : Type u} [PartialOrder β] (F : MavFrame β) (V : α → F.ModelCarrier),
        F.toMavAlgebra.one ≤ interp F.toMavAlgebra V P :=
  ⟨fun h {_} _ F V ↦ mavFrame_soundness h.toDerives F V, mavFrame_completeness_normal⟩

/-- Completeness of MAV for general MAV-algebra semantics over `Type u`. -/
theorem mavAlgebra_completeness {α : Type u} {P : MavStructure α}
    (hvalid : ∀ {A : Type u} [SemilatticeInf A] (M : MavAlgebra A) (V : α → A),
      M.one ≤ interp M V P) :
    Derives P .unit :=
  (normalDerives_unit_of_nmav_valid (hvalid (nmavAlg α) (nmavVal α))).toDerives

/-- Soundness and completeness characterization of `Derives P .unit` via MAV-algebra semantics. -/
theorem derives_unit_iff_mavAlgebra_valid {α : Type u} (P : MavStructure α) :
    Derives P .unit ↔
      ∀ {A : Type u} [SemilatticeInf A] (M : MavAlgebra A) (V : α → A),
        M.one ≤ interp M V P :=
  ⟨fun h {_} _ M V ↦ soundness M V h, mavAlgebra_completeness⟩

end CutEliminationAndCompleteness

/-! ## Motivating Normalization Witness and Consistency Checks -/

section ExamplesAndSanity

/-- Application of `cut_elim` to the motivating single-step interaction example
`((I ⊕ I) ▷ (I & I)) ⅋ ((I & I) ▷ (I ⊕ I)) ⟶ I`. Because `NormalDerives` is `Prop`-valued,
`cut_elim` establishes propositional existence of a normal proof, while
`mechanisation_example_normal` exhibits an explicit five-inference-step (plus three
structural-equivalence steps) witness (the source paper's Agda normalizer yields 9 inference steps
among 38 total steps). -/
theorem mechanisation_example_cut_elim (α : Type*) :
    NormalDerives
      (.parr
        (.seq (.plus (.unit : MavStructure α) .unit) (.wth .unit .unit))
        (.seq (.wth .unit .unit) (.plus .unit .unit)))
      .unit :=
  cut_elim (mechanisation_example_derives α)

/-- Normalization of a composite multiplicative interaction `(a ⊗ b) ⅋ (a̅ ⅋ b̅) ⟶ I` via
`cut_elim`. -/
theorem switch_interact_example_cut_elim {α : Type*} (a b : α) :
    NormalDerives (.parr (.tens (.pos a) (.pos b)) (.parr (.neg a) (.neg b))) .unit :=
  cut_elim (Derives.interact (.tens (.pos a) (.pos b)))

/-- Consistency of MAV: no positive atom `.pos a` is provable in symmetric MAV, falsified in
`chuBoolMixMavAlgebra`. -/
theorem not_derives_pos_unit {α : Type*} (a : α) : ¬ Derives (.pos a) .unit := by
  intro h
  have hval := soundness chuBoolMixMavAlgebra
    (fun _ ↦ (⟨false, true, by decide⟩ : ChuPoset.ChuBoolMix)) h
  rw [interp_pos] at hval
  have hp : true ≤ false := hval.1
  exact absurd hp (by decide)

/-- Consistency of normal MAV: no positive atom `.pos a` admits a normal derivation to `.unit`.
-/
theorem not_normalDerives_pos_unit {α : Type*} (a : α) : ¬ NormalDerives (.pos a) .unit :=
  fun h ↦ not_derives_pos_unit a h.toDerives

private def isAtomFree {α : Type*} : MavStructure α → Prop
  | .pos _ | .neg _ => False
  | .unit => True
  | .seq P Q | .tens P Q | .parr P Q | .wth P Q | .plus P Q => isAtomFree P ∧ isAtomFree Q

private lemma isAtomFree_equiv {α : Type*} {P Q : MavStructure α} (h : Equiv P Q) :
    isAtomFree P ↔ isAtomFree Q := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_congr _ _ ih₁ ih₂ | tens_congr _ _ ih₁ ih₂ | parr_congr _ _ ih₁ ih₂
  | wth_congr _ _ ih₁ ih₂ | plus_congr _ _ ih₁ ih₂ =>
    exact and_congr ih₁ ih₂
  | seq_runit _ | seq_lunit _ | tens_unit _ | parr_unit _ =>
    simp [isAtomFree]
  | seq_assoc _ _ _ | tens_assoc _ _ _ | parr_assoc _ _ _ =>
    simp [isAtomFree, and_assoc]
  | tens_comm _ _ | parr_comm _ _ =>
    simp [isAtomFree, and_comm]

private lemma isAtomFree_of_normalStep {α : Type*} {P Q : MavStructure α}
    (h : NormalStep P Q) (hp : isAtomFree P) : isAtomFree Q := by
  induction h with
  | atomInteract _ => exact False.elim hp.1
  | switch _ _ _ => exact ⟨hp.1.1, hp.1.2, hp.2⟩
  | tidy => exact trivial
  | sequence _ _ _ _ => exact ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩
  | left _ _ => exact hp.1
  | right _ _ => exact hp.2
  | external _ _ _ => exact ⟨⟨hp.1.1, hp.2⟩, ⟨hp.1.2, hp.2⟩⟩
  | medial _ _ _ _ => exact ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2, hp.2.2⟩⟩
  | mono C _ ih =>
    induction C with
    | hole => exact ih hp
    | seqL _ _ ihC | tensL _ _ ihC | parrL _ _ ihC | wthL _ _ ihC | plusL _ _ ihC =>
      exact ⟨ihC hp.1, hp.2⟩
    | seqR _ _ ihC | tensR _ _ ihC | parrR _ _ ihC | wthR _ _ ihC | plusR _ _ ihC =>
      exact ⟨hp.1, ihC hp.2⟩

private lemma isAtomFree_of_normalDerives {α : Type*} {P Q : MavStructure α}
    (h : NormalDerives P Q) (hp : isAtomFree P) : isAtomFree Q := by
  induction h with
  | refl _ => exact hp
  | of_step s => exact isAtomFree_of_normalStep s hp
  | of_equiv e => exact (isAtomFree_equiv e).mp hp
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hp)

/-- Generalised cut elimination holds specifically for derivations ending at `.unit`: `.unit`
derives `a ⊗ a̅` via `coInteract` in symmetric MAV, yet admits no normal derivation to `a ⊗ a̅`.
-/
theorem derives_unit_tens_pos_neg_not_normal {α : Type*} (a : α) :
    Derives .unit (.tens (.pos a) (.neg a)) ∧ ¬ NormalDerives .unit (.tens (.pos a) (.neg a)) := by
  refine ⟨Derives.coInteract (.pos a), fun h ↦ ?_⟩
  have hfree : isAtomFree (.tens (.pos a) (.neg a)) := isAtomFree_of_normalDerives h trivial
  exact hfree.1

end ExamplesAndSanity

/-! ## Formal Counterexamples to Source Discrepancies -/

section ErrataCounterexamples

/-! ### Erratum 1: Omitted Commutativity in $*$-Autonomous Partial Orders (`mav-semantics.tex`) -/

/-- Literal rendering of the definition of a $*$-autonomous partial order without requiring
commutativity of `mul` (extending `Pomonoid A` rather than `CommPomonoid A`). -/
@[ext]
structure NonCommStarAutonomousPoset (A : Type*) [PartialOrder A] extends Pomonoid A where
  /-- Linear negation / dualizing involution on `A`. -/
  neg : A → A
  /-- Antitonicity of negation. -/
  neg_anti' : ∀ {x y : A}, x ≤ y → neg y ≤ neg x
  /-- Involutivity of negation. -/
  neg_neg' : ∀ x : A, neg (neg x) = x
  /-- Dualizing residuation law `mul x y ≤ neg z ↔ x ≤ neg (mul y z)`. -/
  mul_le_neg_iff' : ∀ x y z : A, mul x y ≤ neg z ↔ x ≤ neg (mul y z)

namespace NonCommStarAutonomousPoset

variable {A : Type*} [PartialOrder A] (S : NonCommStarAutonomousPoset A)

/-- Mix predicate `S.neg S.one = S.one`. -/
def IsMix : Prop := S.neg S.one = S.one

/-- Definitional presentation of `NonCommStarAutonomousPoset.IsMix`. -/
lemma isMix_def : S.IsMix = (S.neg S.one = S.one) := rfl

/-- Characterization of `NonCommStarAutonomousPoset.IsMix`. -/
@[simp, grind =] lemma isMix_iff : S.IsMix ↔ S.neg S.one = S.one := Iff.rfl

/-- Multiplicative disjunction `S.parr x y = S.neg (S.mul (S.neg x) (S.neg y))`. -/
def parr (x y : A) : A := S.neg (S.mul (S.neg x) (S.neg y))

/-- Definitional presentation of `NonCommStarAutonomousPoset.parr`. -/
lemma parr_def (x y : A) : S.parr x y = S.neg (S.mul (S.neg x) (S.neg y)) := rfl

/-- Double negation identity in `NonCommStarAutonomousPoset`. -/
@[simp, grind =] lemma neg_neg (x : A) : S.neg (S.neg x) = x := S.neg_neg' x

/-- Antitonicity of `S.neg`. -/
lemma neg_anti {x y : A} (h : x ≤ y) : S.neg y ≤ S.neg x := S.neg_anti' h

end NonCommStarAutonomousPoset

/-- Non-commutative analogue of `MavAlgebra` built over `NonCommStarAutonomousPoset`,
satisfying every MAV-algebra axiom except commutativity of `⊗`. -/
@[ext]
structure NonCommMavAlgebra (A : Type*) [SemilatticeInf A]
    extends NonCommStarAutonomousPoset A where
  /-- Mix condition `neg one = one`. -/
  mix' : toNonCommStarAutonomousPoset.IsMix
  /-- Sequential composition pomonoid on `A`. -/
  seq : Pomonoid A
  /-- Sequential unit coincides with `one`. -/
  seq_one' : seq.one = one
  /-- Self-duality of `seq.mul` under `neg`. -/
  seq_selfDual' : ∀ x y : A, neg (seq.mul x y) = seq.mul (neg x) (neg y)
  /-- Duoidal law `(w ◁ x) ⊗ (y ◁ z) ≤ (w ⊗ y) ◁ (x ⊗ z)`. -/
  mul_duoidal_seq' : IsDuoidal toPomonoid seq

namespace NonCommMavAlgebra

/-- Binary join `plus` via De Morgan duality. -/
def plus {A : Type*} [SemilatticeInf A] (M : NonCommMavAlgebra A) (x y : A) : A :=
  M.neg (M.neg x ⊓ M.neg y)

/-- Definitional presentation of `NonCommMavAlgebra.plus`. -/
lemma plus_def {A : Type*} [SemilatticeInf A] (M : NonCommMavAlgebra A) (x y : A) :
    M.plus x y = M.neg (M.neg x ⊓ M.neg y) := rfl

/-- Interpretation of MAV structures in a `NonCommMavAlgebra`. -/
def interpNC {α A : Type*} [SemilatticeInf A] (M : NonCommMavAlgebra A) (V : α → A) :
    MavStructure α → A
  | .pos a => V a
  | .neg a => M.neg (V a)
  | .unit => M.one
  | .seq P Q => M.seq.mul (interpNC M V P) (interpNC M V Q)
  | .tens P Q => M.mul (interpNC M V P) (interpNC M V Q)
  | .parr P Q => M.parr (interpNC M V P) (interpNC M V Q)
  | .wth P Q => interpNC M V P ⊓ interpNC M V Q
  | .plus P Q => M.plus (interpNC M V P) (interpNC M V Q)

end NonCommMavAlgebra

/-- Non-commutative 4-element integral multiplication on `Fin 4` (`0 < 1 < 2 < 3 = one`) with
`mul4 1 2 = 0 ≠ 1 = mul4 2 1`. -/
def mul4 (a b : Fin 4) : Fin 4 :=
  match a, b with
  | 0, _ => 0
  | _, 0 => 0
  | 3, x => x
  | x, 3 => x
  | 1, 1 => 0
  | 1, 2 => 0
  | 2, 1 => 1
  | _, _ => 2

/-- Left residual `ldiv4 a c` satisfying `mul4 a b ≤ c ↔ b ≤ ldiv4 a c`. -/
def ldiv4 (a c : Fin 4) : Fin 4 :=
  match a with
  | 0 => 3
  | 3 => c
  | 1 => if c = 0 then 2 else 3
  | 2 => if c = 0 then 0 else if c = 1 then 1 else 3

/-- Right residual `rdiv4 b c` satisfying `mul4 a b ≤ c ↔ a ≤ rdiv4 b c`. -/
def rdiv4 (b c : Fin 4) : Fin 4 :=
  match b with
  | 0 => 3
  | 3 => c
  | 1 => if c = 0 then 1 else 3
  | 2 => if c ≤ 1 then 1 else 3

/-- Associativity of `mul4`. -/
lemma mul4_assoc (a b c : Fin 4) : mul4 (mul4 a b) c = mul4 a (mul4 b c) := by
  revert a b c; decide

/-- Left unit law for `mul4` with identity `3`. -/
lemma mul4_three_left (a : Fin 4) : mul4 3 a = a := by revert a; decide

/-- Right unit law for `mul4` with identity `3`. -/
lemma mul4_three_right (a : Fin 4) : mul4 a 3 = a := by revert a; decide

/-- Bimonotonicity of `mul4`. -/
lemma mul4_le_mul4 {a b c d : Fin 4} (hab : a ≤ b) (hcd : c ≤ d) :
    mul4 a c ≤ mul4 b d := by
  revert a b c d; decide

/-- Left residuation law for `mul4` and `ldiv4`. -/
lemma mul4_le_iff_le_ldiv4 (a b c : Fin 4) : mul4 a b ≤ c ↔ b ≤ ldiv4 a c := by
  revert a b c; decide

/-- Right residuation law for `mul4` and `rdiv4`. -/
lemma mul4_le_iff_le_rdiv4 (a b c : Fin 4) : mul4 a b ≤ c ↔ a ≤ rdiv4 b c := by
  revert a b c; decide

private lemma ldiv4_top (a : Fin 4) : ldiv4 a 3 = 3 := by revert a; decide

private lemma rdiv4_three (a : Fin 4) : rdiv4 3 a = a := by revert a; decide

/-- The 16-element cyclic non-commutative Chu construction over `(Fin 4, mul4, 3)`. -/
@[ext]
structure ChuNonComm4 : Type where
  /-- Positive coordinate in `Fin 4`. -/
  pos : Fin 4
  /-- Negative coordinate in `Fin 4`. -/
  neg : Fin 4
  /-- Chu orthogonality pairing `mul4 pos neg ≤ 3`. -/
  le_dual : mul4 pos neg ≤ 3 := Fin.le_last _

namespace ChuNonComm4

/-- Canonical constructor helper for `ChuNonComm4`. -/
def mkPair (p n : Fin 4) : ChuNonComm4 := ⟨p, n, Fin.le_last _⟩

/-- Positive coordinate of `ChuNonComm4.mkPair`. -/
@[simp, grind =] lemma mkPair_pos (p n : Fin 4) : (mkPair p n).pos = p := rfl

/-- Negative coordinate of `ChuNonComm4.mkPair`. -/
@[simp, grind =] lemma mkPair_neg (p n : Fin 4) : (mkPair p n).neg = n := rfl

instance : DecidableEq ChuNonComm4 :=
  fun a b ↦ decidable_of_iff (a.pos = b.pos ∧ a.neg = b.neg) ChuNonComm4.ext_iff.symm

instance : PartialOrder ChuNonComm4 where
  le a b := a.pos ≤ b.pos ∧ b.neg ≤ a.neg
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ := ChuNonComm4.ext (h₁.1.antisymm h₂.1) (h₂.2.antisymm h₁.2)

/-- Order characterization on `ChuNonComm4`. -/
lemma le_def (a b : ChuNonComm4) : a ≤ b ↔ a.pos ≤ b.pos ∧ b.neg ≤ a.neg := Iff.rfl

instance : DecidableLE ChuNonComm4 :=
  fun a b ↦ decidable_of_iff (a.pos ≤ b.pos ∧ b.neg ≤ a.neg) (le_def a b).symm

instance : SemilatticeInf ChuNonComm4 where
  inf a b := { pos := min a.pos b.pos, neg := max a.neg b.neg }
  inf_le_left _ _ := ⟨min_le_left _ _, le_max_left _ _⟩
  inf_le_right _ _ := ⟨min_le_right _ _, le_max_right _ _⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_min h₁.1 h₂.1, max_le h₁.2 h₂.2⟩

/-- Non-commutative cyclic Chu tensor on `ChuNonComm4`:
`((a⁺ · b⁺), (b⁺ \ a⁻) ⊓ (b⁻ / a⁺))`. -/
def tensor (a b : ChuNonComm4) : ChuNonComm4 where
  pos := mul4 a.pos b.pos
  neg := min (ldiv4 b.pos a.neg) (rdiv4 a.pos b.neg)

/-- Positive coordinate of `ChuNonComm4.tensor`. -/
@[simp, grind =] lemma tensor_pos (a b : ChuNonComm4) :
    (tensor a b).pos = mul4 a.pos b.pos := rfl

/-- Negative coordinate of `ChuNonComm4.tensor`. -/
@[simp, grind =] lemma tensor_neg (a b : ChuNonComm4) :
    (tensor a b).neg = min (ldiv4 b.pos a.neg) (rdiv4 a.pos b.neg) := rfl

/-- Linear negation `(a⁻, a⁺)` on `ChuNonComm4`. -/
def perp (a : ChuNonComm4) : ChuNonComm4 where
  pos := a.neg
  neg := a.pos

/-- Positive coordinate of `ChuNonComm4.perp`. -/
@[simp, grind =] lemma perp_pos (a : ChuNonComm4) : a.perp.pos = a.neg := rfl

/-- Negative coordinate of `ChuNonComm4.perp`. -/
@[simp, grind =] lemma perp_neg (a : ChuNonComm4) : a.perp.neg = a.pos := rfl

/-- Multiplicative unit `(3, 3)` on `ChuNonComm4`. -/
def unit : ChuNonComm4 := { pos := 3, neg := 3 }

/-- Positive coordinate of `ChuNonComm4.unit`. -/
@[simp, grind =] lemma unit_pos : unit.pos = 3 := rfl

/-- Negative coordinate of `ChuNonComm4.unit`. -/
@[simp, grind =] lemma unit_neg : unit.neg = 3 := rfl

private lemma le_tensor_neg_iff (d : Fin 4) (a b : ChuNonComm4) :
    d ≤ (tensor a b).neg ↔ mul4 b.pos d ≤ a.neg ∧ mul4 d a.pos ≤ b.neg := by
  rw [tensor_neg, le_min_iff, mul4_le_iff_le_ldiv4, mul4_le_iff_le_rdiv4]

private lemma fin4_eq_of_forall_le_iff {x y : Fin 4} (h : ∀ d : Fin 4, d ≤ x ↔ d ≤ y) :
    x = y :=
  le_antisymm ((h x).mp le_rfl) ((h y).mpr le_rfl)

/-- Non-commutative `*`-autonomous meet-semilattice with mix and self-dual duoidal `seq` on
`ChuNonComm4`, satisfying every MAV-algebra axiom except commutativity of `⊗`. -/
def chuNonComm4MavAlg : NonCommMavAlgebra ChuNonComm4 where
  mul := tensor
  one := unit
  mul_assoc' a b c := by
    refine ChuNonComm4.ext (mul4_assoc a.pos b.pos c.pos) (fin4_eq_of_forall_le_iff fun d ↦ ?_)
    simp only [le_tensor_neg_iff, tensor_pos, mul4_assoc]
    tauto
  one_mul' a := by
    refine ChuNonComm4.ext (mul4_three_left a.pos) ?_
    change min (ldiv4 a.pos 3) (rdiv4 3 a.neg) = a.neg
    rw [ldiv4_top, rdiv4_three]
    exact min_eq_right (Fin.le_last _)
  mul_one' a := by
    refine ChuNonComm4.ext (mul4_three_right a.pos) ?_
    change min (ldiv4 3 a.neg) (rdiv4 a.pos 3) = a.neg
    have hl : ∀ d : Fin 4, ldiv4 3 d = d := by decide
    have hr : ∀ d : Fin 4, rdiv4 d 3 = 3 := by decide
    rw [hl a.neg, hr a.pos]
    exact min_eq_left (Fin.le_last _)
  mul_le_mul' {a b c d} hab hcd := by
    refine ⟨mul4_le_mul4 hab.1 hcd.1, ?_⟩
    rw [le_tensor_neg_iff]
    have h1 := (le_tensor_neg_iff (tensor b d).neg b d).mp le_rfl
    exact ⟨(mul4_le_mul4 hcd.1 le_rfl).trans (h1.1.trans hab.2),
      (mul4_le_mul4 le_rfl hab.1).trans (h1.2.trans hcd.2)⟩
  neg := perp
  neg_anti' {_ _} hab := ⟨hab.2, hab.1⟩
  neg_neg' _ := rfl
  mul_le_neg_iff' a b c := by
    rw [le_def, le_def]
    change (mul4 a.pos b.pos ≤ c.neg ∧ c.pos ≤ (tensor a b).neg) ↔
      (a.pos ≤ (tensor b c).neg ∧ mul4 b.pos c.pos ≤ a.neg)
    rw [le_tensor_neg_iff, le_tensor_neg_iff]
    tauto
  mix' := rfl
  seq :=
    { mul := fun x y ↦ { pos := min x.pos y.pos, neg := min x.neg y.neg }
      one := unit
      mul_assoc' := fun x y z ↦ ChuNonComm4.ext (min_assoc _ _ _) (min_assoc _ _ _)
      one_mul' := fun x ↦ ChuNonComm4.ext (min_eq_right (Fin.le_last _))
        (min_eq_right (Fin.le_last _))
      mul_one' := fun x ↦ ChuNonComm4.ext (min_eq_left (Fin.le_last _))
        (min_eq_left (Fin.le_last _))
      mul_le_mul' := fun hab hcd ↦ ⟨min_le_min hab.1 hcd.1, min_le_min hab.2 hcd.2⟩ }
  seq_one' := rfl
  seq_selfDual' _ _ := rfl
  mul_duoidal_seq' := IsDuoidal.of_common_unit rfl fun w x y z ↦ by
    refine ⟨le_min (mul4_le_mul4 (min_le_left _ _) (min_le_left _ _))
      (mul4_le_mul4 (min_le_right _ _) (min_le_right _ _)), ?_⟩
    rw [le_tensor_neg_iff]
    have hwy := (le_tensor_neg_iff (tensor w y).neg w y).mp le_rfl
    have hxz := (le_tensor_neg_iff (tensor x z).neg x z).mp le_rfl
    refine ⟨le_min ?_ ?_, le_min ?_ ?_⟩
    · exact (mul4_le_mul4 (min_le_left _ _) (min_le_left _ _)).trans hwy.1
    · exact (mul4_le_mul4 (min_le_right _ _) (min_le_right _ _)).trans hxz.1
    · exact (mul4_le_mul4 (min_le_left _ _) (min_le_left _ _)).trans hwy.2
    · exact (mul4_le_mul4 (min_le_right _ _) (min_le_right _ _)).trans hxz.2

end ChuNonComm4

/-- Erratum counterexample (tensor non-commutativity): in `ChuNonComm4.chuNonComm4MavAlg`,
`mul` is non-commutative at `(1, 3)` and `(2, 3)`. -/
theorem erratum_starAutonomous_not_comm_mul :
    ChuNonComm4.chuNonComm4MavAlg.mul (ChuNonComm4.mkPair 1 3) (ChuNonComm4.mkPair 2 3) ≠
      ChuNonComm4.chuNonComm4MavAlg.mul (ChuNonComm4.mkPair 2 3) (ChuNonComm4.mkPair 1 3) := by
  decide

/-- Erratum counterexample for `parr` commutativity: without commutativity of `⊗`,
`parr` need not be commutative. -/
theorem erratum_starAutonomous_not_comm_parr :
    ChuNonComm4.chuNonComm4MavAlg.parr (ChuNonComm4.mkPair 3 1) (ChuNonComm4.mkPair 3 2) ≠
      ChuNonComm4.chuNonComm4MavAlg.parr (ChuNonComm4.mkPair 3 2) (ChuNonComm4.mkPair 3 1) := by
  decide

/-- Erratum counterexample for linear distributivity: without commutativity of `⊗`,
linear distributivity `x ⊗ (y ⅋ z) ≤ (x ⊗ y) ⅋ z` fails. -/
theorem erratum_starAutonomous_not_linear_distrib :
    ¬ (ChuNonComm4.chuNonComm4MavAlg.mul (ChuNonComm4.mkPair 1 3)
          (ChuNonComm4.chuNonComm4MavAlg.parr
            (ChuNonComm4.mkPair 0 1) (ChuNonComm4.mkPair 3 2)) ≤
        ChuNonComm4.chuNonComm4MavAlg.parr
          (ChuNonComm4.chuNonComm4MavAlg.mul
            (ChuNonComm4.mkPair 1 3) (ChuNonComm4.mkPair 0 1))
          (ChuNonComm4.mkPair 3 2)) := by
  decide

/-- Erratum counterexample for soundness and `Equiv.tens_comm`: omitting commutativity of `⊗`
breaks both congruence of `Equiv.tens_comm` and soundness of `Derives P .unit`. -/
theorem erratum_starAutonomous_unsound :
    let M := ChuNonComm4.chuNonComm4MavAlg
    let V : Bool → ChuNonComm4 :=
      fun b ↦ if b then ChuNonComm4.mkPair 2 0 else ChuNonComm4.mkPair 1 0
    let P : MavStructure Bool :=
      .parr (.tens (.pos false) (.pos true)) (.parr (.neg true) (.neg false))
    Equiv (.tens (.pos false) (.pos true)) (.tens (.pos true) (.pos false)) ∧
      M.interpNC V (.tens (.pos false) (.pos true)) ≠
        M.interpNC V (.tens (.pos true) (.pos false)) ∧
      Derives P .unit ∧
      ¬ (M.one ≤ M.interpNC V P) := by
  intro M V P
  refine ⟨Equiv.tens_comm (.pos false) (.pos true), ?_, ?_, ?_⟩
  · decide
  · refine (Derives.of_equiv
      (Equiv.parr_congr .rfl (Equiv.parr_comm (.neg true) (.neg false)))).trans ?_
    exact Derives.interact (.tens (.pos false) (.pos true))
  · decide

/-! ### Erratum 2: Printed Typo in Join-over-Seq Interchange (`mav-semantics.tex`) -/

/-- Erratum counterexample for the printed join-over-`seq` interchange typo: in the 4-element
MAV-algebra `chuBoolMixMavAlgebra`, `(w ◁ x) ⊕ (y ◁ z) ≤ (x ⊕ y) ◁ (x ⊕ z)` (with `x` in
place of `w` in the first factor on the right-hand side) fails at
`w = (false, false)`, `x = y = z = (false, true)`. -/
theorem erratum_printed_plus_seq_interchange_false :
    let w : ChuPoset.ChuBoolMix := ⟨false, false, by decide⟩
    let x : ChuPoset.ChuBoolMix := ⟨false, true, by decide⟩
    let y : ChuPoset.ChuBoolMix := ⟨false, true, by decide⟩
    let z : ChuPoset.ChuBoolMix := ⟨false, true, by decide⟩
    ¬ (chuBoolMixMavAlgebra.plus
          (chuBoolMixMavAlgebra.seq.mul w x) (chuBoolMixMavAlgebra.seq.mul y z) ≤
        chuBoolMixMavAlgebra.seq.mul
          (chuBoolMixMavAlgebra.plus x y) (chuBoolMixMavAlgebra.plus x z)) := by
  intro w x y z h
  rw [ChuPoset.le_def] at h
  revert h
  decide

end ErrataCounterexamples

end

end Papers.arxiv_2404_06233
