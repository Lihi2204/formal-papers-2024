module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem Conradie, Krishna Manoorkar,
   Alessandra Palmigiano, Mattia Panettiere, "Modal reduction principles: a parametric shift to
   graphs", arXiv:2403.14026, https://arxiv.org/abs/2403.14026. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14026.RelationalCompositions

/-!
# Correspondents of Inductive Modal Reduction Principles and Shifting

Sections 6.1–6.3 (`\label{sec:crisp}`, `MRP_graph.tex`,
lines 2025–2485) of Conradie, Manoorkar, Palmigiano, and Panettiere, *"Modal reduction principles:
a parametric shift to graphs"* (`arXiv:2403.14026v1`), formalized under standard Lean axioms.

## Main declarations

- `GraphBasedFrame.evalStarWord_diaWord_ofObjects_intent`,
  `GraphBasedFrame.evalStarWord_boxWord_ofAttributes_extent`,
  `GraphBasedFrame.evalStarWord_chi_atomConcept_intent`,
  `GraphBasedFrame.evalStarWord_zeta_coatomConcept_extent`: evaluation of $\mathcal{L}^*$-words on
  formal concepts and generators via $\mathsf{GRel}_{\mathcal{L}}$.
- `InductiveMRPTypeA.grelLhs`, `InductiveMRPTypeA.grelLhsExplicit`, `InductiveMRPTypeA.grelRhs`,
  `InductiveMRPTypeB.grelLhs`, `InductiveMRPTypeB.grelLhsExplicit`, `InductiveMRPTypeB.grelRhs`,
  `InductiveMRPTypeA.krelLhs`, `InductiveMRPTypeA.krelRhs`, `InductiveMRPTypeB.krelLhs`,
  `InductiveMRPTypeB.krelRhs`: $\mathsf{GRel}_{\mathcal{L}}$ and $\mathsf{KRel}_{\mathcal{L}}$
  correspondent terms and frame-correspondence equivalences.
- `IsShifting`, `isShifting_toKRel`, `InductiveMRPTypeA.isShifting_correspondent`,
  `InductiveMRPTypeB.isShifting_correspondent`, `IsInductiveMRP.exists_correspondent_isShifting`:
  shifting of $\mathsf{KRel}_{\mathcal{L}}$-inequalities to $\mathsf{GRel}_{\mathcal{L}}$ and the
  shifting theorem for all inductive modal reduction principles.

## Source correspondence

- `MRP_graph.tex`, §6 (`\label{prop: pure inclusions crisp}`, lines 2029–2032):
  `IsInductiveMRP.exists_grel_correspondent`, `IsInductiveMRP.exists_krel_correspondent`.
- `MRP_graph.tex`, §6.1 (`\label{lemma:molecular polarity}`, Eqs. (3)–(7), Examples 2–3, lines
  2070–2173):
  `GraphBasedFrame.evalStarWord_diaWord_ofObjects_intent`,
  `GraphBasedFrame.evalStarWord_boxWord_ofAttributes_extent`,
  `GraphBasedFrame.evalStarWord_chi_atomConcept_intent`,
  `GraphBasedFrame.evalStarWord_zeta_coatomConcept_extent`,
  `InductiveMRPTypeA.validSequent_iff_modelsGRelLe_explicit`,
  `InductiveMRPTypeB.validSequent_iff_modelsGRelLe_explicit`,
  `AnalyticInductiveMRP.validSequent_graphBasedFrame_iff_compDia`,
  `AnalyticInductiveMRP.validSequent_graphBasedFrame_iff_compBox`,
  `validSequent_var_le_dia_box_iff_modelsGRelLe`,
  `validSequent_box_dia_le_box_dia_dia_iff_modelsGRelLe`.
- `MRP_graph.tex`, §6.2 (`\label{lemma:molecular kripke}`, Eqs. (8)–(12), Examples 4–5,
  lines 2177–2356):
  `KripkeLFrame.evalStarWord_diaWord`, `KripkeLFrame.evalStarWord_boxWord`,
  `KripkeLFrame.evalStarWord_chi_singleton`, `KripkeLFrame.evalStarWord_zeta_compl_singleton`,
  `InductiveMRPTypeA.validSequent_iff_modelsKRelLe_explicit`,
  `InductiveMRPTypeB.validSequent_iff_modelsKRelLe_explicit`,
  `AnalyticInductiveMRP.validSequent_kripkeLFrame_iff_comp_dia`,
  `AnalyticInductiveMRP.validSequent_kripkeLFrame_iff_comp_box`,
  `validSequent_var_le_dia_box_iff_modelsKRelLe`,
  `validSequent_box_dia_le_box_dia_dia_iff_modelsKRelLe`.
- `MRP_graph.tex`, §6.3 (`\label{def:shifting}`, Examples 6–8, lines 2357–2484): `IsShifting`,
  `isShifting_toKRel`, `InductiveMRPTypeA.isShifting_correspondent`,
  `InductiveMRPTypeB.isShifting_correspondent`, `IsInductiveMRP.exists_correspondent_isShifting`,
  `isShifting_edge_relBox`, `isShifting_compBox_relBox`, `isShifting_var_le_dia_box`,
  `diaLeBoxDiaBoxMRP_spec`, `validSequent_dia_le_box_dia_box_iff_modelsGRelLe`,
  `validSequent_dia_le_box_dia_box_iff_modelsKRelLe`, `isShifting_dia_le_box_dia_box`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_14026
open Set

/-! ### 1. Correspondents on graph-based frames -/

namespace GraphBasedFrame
open ReflexiveGraph
section MolecularPolarity
variable {Z : Type*} (F : GraphBasedFrame Z)

/-- Monotonicity of `F.evalStarWord w` on the concept lattice $\mathbb{F}^+$. -/
lemma evalStarWord_mono (w : StarModalWord) : Monotone (F.evalStarWord w) := by
  rw [funext (F.evalStarWord_def w)]
  exact StarModalWord.evalOp_mono F.gc_blackDiaConcept_boxConcept.monotone_u
    F.gc_diaConcept_blackBoxConcept.monotone_l F.gc_diaConcept_blackBoxConcept.monotone_u
    F.gc_blackDiaConcept_boxConcept.monotone_l w

/-- Intent of $\varphi(c)$ equals $R_\varphi^{[0]}[\mathrm{extent}(c)]$ for any `φ : DiaWord`. -/
theorem evalStarWord_diaWord_intent (φ : DiaWord) (c : F.ConceptLattice) :
    (F.evalStarWord φ.toStar c).intent = relSqLower ((grelOfDiaWord φ).eval F) c.extent := by
  induction φ with
  | var =>
    change c.intent = relSqLower F.converseEdge c.extent
    rw [F.relSqLower_converseEdge]; exact c.upperPolar_extent.symm
  | dia w ih =>
    change relSqLower F.relDia (F.evalStarWord w.toStar c).extent = _
    rw [← (F.evalStarWord w.toStar c).lowerPolar_intent, eval_grelOfDiaWord_dia,
      F.relSqLower_compDia F.isDiaCompatible_relDia
        (isDiaCompatible_eval_grelOfDiaWord F w), ← ih]; rfl
  | blackDia w ih =>
    change relSqLower F.relBlackDia (F.evalStarWord w.toStar c).extent = _
    rw [← (F.evalStarWord w.toStar c).lowerPolar_intent, eval_grelOfDiaWord_blackDia,
      F.relSqLower_compDia F.isDiaCompatible_relBlackDia
        (isDiaCompatible_eval_grelOfDiaWord F w), ← ih]; rfl

/-- Companion intent evaluation of $\varphi(c)$ when $c = (B^{[10]}, B^{[1]})$. -/
theorem evalStarWord_diaWord_intent_of_cl10 (φ : DiaWord) {B : Set Z} {c : F.ConceptLattice}
    (hext : c.extent = F.cl10 B) :
    (F.evalStarWord φ.toStar c).intent = relSqLower ((grelOfDiaWord φ).eval F) B := by
  rw [F.evalStarWord_diaWord_intent φ c, hext,
    (isDiaCompatible_eval_grelOfDiaWord F φ).relSqLower_cl10]

/-- Intent of $\varphi(t)$ evaluated at $(B^{[10]}, B^{[1]})$ equals $R_\varphi^{[0]}[B]$. -/
theorem evalStarWord_diaWord_ofObjects_intent (φ : DiaWord) (B : Set Z) :
    (F.evalStarWord φ.toStar (Concept.ofObjects (fun a x ↦ (a, x) ∉ F.edge) B)).intent =
      relSqLower ((grelOfDiaWord φ).eval F) B :=
  F.evalStarWord_diaWord_intent_of_cl10 φ (B := B) rfl

/-- Extent of $\psi(c)$ equals $R_\psi^{[0]}[\mathrm{intent}(c)]$ for any `ψ : BoxWord`. -/
theorem evalStarWord_boxWord_extent (ψ : BoxWord) (c : F.ConceptLattice) :
    (F.evalStarWord ψ.toStar c).extent = relSqLower ((grelOfBoxWord ψ).eval F) c.intent := by
  induction ψ with
  | var =>
    change c.extent = relSqLower F.edge c.intent
    rw [F.relSqLower_edge]; exact c.lowerPolar_intent.symm
  | box w ih =>
    change relSqLower F.relBox (F.evalStarWord w.toStar c).intent = _
    rw [← (F.evalStarWord w.toStar c).upperPolar_extent, eval_grelOfBoxWord_box,
      F.relSqLower_compBox F.isBoxCompatible_relBox
        (isBoxCompatible_eval_grelOfBoxWord F w), ← ih]; rfl
  | blackBox w ih =>
    change relSqLower F.relBlackBox (F.evalStarWord w.toStar c).intent = _
    rw [← (F.evalStarWord w.toStar c).upperPolar_extent, eval_grelOfBoxWord_blackBox,
      F.relSqLower_compBox F.isBoxCompatible_relBlackBox
        (isBoxCompatible_eval_grelOfBoxWord F w), ← ih]; rfl

/-- Companion extent evaluation of $\psi(c)$ when $c = (Y^{[0]}, Y^{[01]})$. -/
theorem evalStarWord_boxWord_extent_of_cl01 (ψ : BoxWord) {Y : Set Z} {c : F.ConceptLattice}
    (hint : c.intent = F.cl01 Y) :
    (F.evalStarWord ψ.toStar c).extent = relSqLower ((grelOfBoxWord ψ).eval F) Y := by
  rw [F.evalStarWord_boxWord_extent ψ c, hint,
    (isBoxCompatible_eval_grelOfBoxWord F ψ).relSqLower_cl01]

/-- Extent of $\psi(t)$ evaluated at $(Y^{[0]}, Y^{[01]})$ equals $R_\psi^{[0]}[Y]$. -/
theorem evalStarWord_boxWord_ofAttributes_extent (ψ : BoxWord) (Y : Set Z) :
    (F.evalStarWord ψ.toStar (Concept.ofAttributes (fun a x ↦ (a, x) ∉ F.edge) Y)).extent =
      relSqLower ((grelOfBoxWord ψ).eval F) Y :=
  F.evalStarWord_boxWord_extent_of_cl01 ψ (Y := Y) rfl

private lemma evalStarWord_chi_atomConcept_intent_aux :
    ∀ (n : ℕ) {χ : StarModalWord}, χ.length ≤ n → (∀ u, χ ≠ .box u ∧ χ ≠ .blackBox u) →
      ∀ a : Z, (F.evalStarWord χ (F.atomConcept a)).intent =
        relSqLower ((grelOfChi χ).eval F) {a}
  | 0, χ, hn, _, a => by cases χ <;> simp at hn; simp [F.relSqLower_converseEdge]
  | n + 1, χ, hn, hχ, a => by
      by_cases hvar : χ = .var
      · subst hvar; simp [F.relSqLower_converseEdge]
      · have hdecomp := χ.leadDiaWord_comp_afterLeadDiaWord
        rw [grelOfChi_eq_of_dia hvar hχ]
        split_ifs with hw
        · conv_lhs => rw [← hdecomp, hw, StarModalWord.comp_var]
          exact F.evalStarWord_diaWord_intent_of_cl10 χ.leadDiaWord (F.atomConcept_extent a)
        · have hlt : χ.afterLeadDiaWord.afterLeadBoxWord.length ≤ n :=
            Nat.le_of_lt_succ ((χ.afterLeadDiaWord.afterLeadBoxWord_length_le.trans_lt
              (χ.afterLeadDiaWord_length_lt hvar hχ)).trans_le hn)
          have ih := evalStarWord_chi_atomConcept_intent_aux n hlt
            χ.afterLeadDiaWord.afterLeadBoxWord_not_box a
          conv_lhs =>
            rw [← hdecomp, ← χ.afterLeadDiaWord.leadBoxWord_comp_afterLeadBoxWord,
              evalStarWord_comp, evalStarWord_comp]
          rw [F.evalStarWord_diaWord_intent, F.evalStarWord_boxWord_extent, ih]; simp

/-- Singleton intent evaluation $\descr{\chi[\mathbf{j}/!t]}(\mathbf{j} := (a^{[10]}, a^{[1]})) =
R_\chi^{[0]}[a^{[10]}] = R_\chi^{[0]}[\{a\}]$ for any word $\chi$ not headed by a box. -/
theorem evalStarWord_chi_atomConcept_intent {χ : StarModalWord}
    (hχ : ∀ u, χ ≠ .box u ∧ χ ≠ .blackBox u) (a : Z) :
    (F.evalStarWord χ (F.atomConcept a)).intent =
        relSqLower ((grelOfChi χ).eval F) (F.cl10 {a}) ∧
      relSqLower ((grelOfChi χ).eval F) (F.cl10 {a}) =
        relSqLower ((grelOfChi χ).eval F) {a} := by
  have hsingle := evalStarWord_chi_atomConcept_intent_aux F χ.length le_rfl hχ
  have hcl : relSqLower ((grelOfChi χ).eval F) (F.cl10 {a}) =
      relSqLower ((grelOfChi χ).eval F) {a} := by
    refine subset_antisymm (relSqLower_anti _ (F.subset_cl10 {a})) fun x hx a' ha' ↦ ?_
    have ha'_ext : a' ∈ (F.atomConcept a).extent := (F.atomConcept_extent a).symm ▸ ha'
    have hint := Concept.intent_subset_intent_iff.mpr
      (F.evalStarWord_mono χ (F.atomConcept_le_iff.mpr ha'_ext))
    rw [hsingle a, hsingle a'] at hint; exact mem_relSqLower_singleton.mp (hint hx)
  exact ⟨(hsingle a).trans hcl.symm, hcl⟩
private lemma evalStarWord_chi_singleton {χ : StarModalWord}
    (hχ : ∀ u, χ ≠ .box u ∧ χ ≠ .blackBox u) (a : Z) :
    (F.evalStarWord χ (F.atomConcept a)).intent = relSqLower ((grelOfChi χ).eval F) {a} :=
  evalStarWord_chi_atomConcept_intent_aux F χ.length le_rfl hχ a

private lemma evalStarWord_zeta_coatomConcept_extent_aux :
    ∀ (n : ℕ) {ζ : StarModalWord}, ζ.length ≤ n → (∀ u, ζ ≠ .dia u ∧ ζ ≠ .blackDia u) →
      ∀ x : Z, (F.evalStarWord ζ (F.coatomConcept x)).extent =
        relSqLower ((grelOfZeta ζ).eval F) {x}
  | 0, ζ, hn, _, x => by cases ζ <;> simp at hn; simp [F.relSqLower_edge]
  | n + 1, ζ, hn, hζ, x => by
      by_cases hvar : ζ = .var
      · subst hvar; simp [F.relSqLower_edge]
      · have hdecomp := ζ.leadBoxWord_comp_afterLeadBoxWord
        rw [grelOfZeta_eq_of_box hvar hζ]
        split_ifs with hw
        · conv_lhs => rw [← hdecomp, hw, StarModalWord.comp_var]
          exact F.evalStarWord_boxWord_extent_of_cl01 ζ.leadBoxWord (F.coatomConcept_intent x)
        · have hlt : ζ.afterLeadBoxWord.afterLeadDiaWord.length ≤ n :=
            Nat.le_of_lt_succ ((ζ.afterLeadBoxWord.afterLeadDiaWord_length_le.trans_lt
              (ζ.afterLeadBoxWord_length_lt hvar hζ)).trans_le hn)
          have ih := evalStarWord_zeta_coatomConcept_extent_aux n hlt
            ζ.afterLeadBoxWord.afterLeadDiaWord_not_dia x
          conv_lhs =>
            rw [← hdecomp, ← ζ.afterLeadBoxWord.leadDiaWord_comp_afterLeadDiaWord,
              evalStarWord_comp, evalStarWord_comp]
          rw [F.evalStarWord_boxWord_extent, F.evalStarWord_diaWord_intent, ih]; simp

/-- Singleton extent evaluation $\val{\zeta[\mathbf{m}/!t]}(\mathbf{m} := (x^{[0]}, x^{[01]})) =
R_\zeta^{[0]}[x^{[01]}] = R_\zeta^{[0]}[\{x\}]$ for any word $\zeta$ not headed by a diamond. -/
theorem evalStarWord_zeta_coatomConcept_extent {ζ : StarModalWord}
    (hζ : ∀ u, ζ ≠ .dia u ∧ ζ ≠ .blackDia u) (x : Z) :
    (F.evalStarWord ζ (F.coatomConcept x)).extent =
        relSqLower ((grelOfZeta ζ).eval F) (F.cl01 {x}) ∧
      relSqLower ((grelOfZeta ζ).eval F) (F.cl01 {x}) =
        relSqLower ((grelOfZeta ζ).eval F) {x} := by
  have hsingle := evalStarWord_zeta_coatomConcept_extent_aux F ζ.length le_rfl hζ
  have hcl : relSqLower ((grelOfZeta ζ).eval F) (F.cl01 {x}) =
      relSqLower ((grelOfZeta ζ).eval F) {x} := by
    refine subset_antisymm (relSqLower_anti _ (F.subset_cl01 {x})) fun a ha x' hx' ↦ ?_
    have hx'_int : x' ∈ (F.coatomConcept x).intent := (F.coatomConcept_intent x).symm ▸ hx'
    have hext := Concept.extent_subset_extent_iff.mpr
      (F.evalStarWord_mono ζ (F.le_coatomConcept_iff.mpr hx'_int))
    rw [hsingle x, hsingle x'] at hext; exact mem_relSqLower_singleton.mp (hext ha)
  exact ⟨(hsingle x).trans hcl.symm, hcl⟩
private lemma evalStarWord_zeta_singleton {ζ : StarModalWord}
    (hζ : ∀ u, ζ ≠ .dia u ∧ ζ ≠ .blackDia u) (x : Z) :
    (F.evalStarWord ζ (F.coatomConcept x)).extent = relSqLower ((grelOfZeta ζ).eval F) {x} :=
  evalStarWord_zeta_coatomConcept_extent_aux F ζ.length le_rfl hζ x
end MolecularPolarity
end GraphBasedFrame

namespace InductiveMRPTypeA
/-- Compact $\mathsf{GRel}_{\mathcal{L}}$ left-hand term $R_{\mathsf{LA}(\psi)[\varphi/!u]}$. -/
def grelLhs (m : InductiveMRPTypeA) : GRelTerm := grelOfDiaWord m.albaLhsDia
/-- Explicit $\mathsf{GRel}_{\mathcal{L}}$ left-hand term
$R_{\mathsf{LA}(\psi)} \;;_\Diamond\; R_\varphi$. -/
def grelLhsExplicit (m : InductiveMRPTypeA) : GRelTerm :=
  .compDia (grelOfDiaWord m.ψ.leftAdj) (grelOfDiaWord m.φ.toDiaWord)
/-- $\mathsf{GRel}_{\mathcal{L}}$ right-hand term $R_{\chi[\mathsf{LA}(\alpha)/p]}$. -/
def grelRhs (m : InductiveMRPTypeA) : GRelTerm := grelOfChi m.albaRhs
lemma grelLhs_def (m : InductiveMRPTypeA) : m.grelLhs = grelOfDiaWord m.albaLhsDia := by rfl
lemma grelLhsExplicit_def (m : InductiveMRPTypeA) :
    m.grelLhsExplicit = .compDia (grelOfDiaWord m.ψ.leftAdj) (grelOfDiaWord m.φ.toDiaWord) := by
  rfl
lemma grelRhs_def (m : InductiveMRPTypeA) : m.grelRhs = grelOfChi m.albaRhs := by rfl
/-- Semantic agreement of `m.grelLhs` and `m.grelLhsExplicit` on every graph-based frame. -/
theorem eval_grelLhs_eq_eval_grelLhsExplicit {Z : Type*} (m : InductiveMRPTypeA)
    (F : GraphBasedFrame Z) : m.grelLhs.eval F = m.grelLhsExplicit.eval F := by
  rw [m.grelLhs_def, m.albaLhsDia_def, eval_grelOfDiaWord_comp, m.grelLhsExplicit_def]; rfl
/-- Graph-based first-order correspondence for a type (a) inductive MRP using `m.grelLhs`. -/
theorem validSequent_iff_modelsGRelLe {Z P : Type*} (m : InductiveMRPTypeA)
    (F : GraphBasedFrame Z) (p : P) :
    F.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      F.ModelsGRelLe m.grelLhs m.grelRhs := by
  rw [m.validSequent_graphBasedFrame_iff F p, F.modelsGRelLe_iff,
    ← ReflexiveGraph.relSqLower_singleton_subset_iff]
  refine forall_congr' fun a ↦ ?_
  rw [← Concept.intent_subset_intent_iff, m.albaLhs_def,
    F.evalStarWord_diaWord_intent_of_cl10 m.albaLhsDia (F.atomConcept_extent a),
    F.evalStarWord_chi_singleton m.albaRhs_not_box a, m.grelLhs_def, m.grelRhs_def]
/-- Graph-based correspondence $R_{\mathsf{LA}(\psi)} \;;_\Diamond\; R_\varphi \subseteq
R_{\chi[\mathsf{LA}(\alpha)/p]}$ for a type (a) inductive MRP. -/
theorem validSequent_iff_modelsGRelLe_explicit {Z P : Type*} (m : InductiveMRPTypeA)
    (F : GraphBasedFrame Z) (p : P) :
    F.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      F.ModelsGRelLe m.grelLhsExplicit m.grelRhs := by
  rw [m.validSequent_iff_modelsGRelLe F p, F.modelsGRelLe_iff, F.modelsGRelLe_iff,
    m.eval_grelLhs_eq_eval_grelLhsExplicit F]
end InductiveMRPTypeA

namespace InductiveMRPTypeB
/-- Compact $\mathsf{GRel}_{\mathcal{L}}$ left-hand term $R_{\mathsf{RA}(\varphi)[\psi/!u]}$. -/
def grelLhs (m : InductiveMRPTypeB) : GRelTerm := grelOfBoxWord m.albaRhsBox
/-- Explicit $\mathsf{GRel}_{\mathcal{L}}$ left-hand term
$R_{\mathsf{RA}(\varphi)} \;;_\Box\; R_\psi$. -/
def grelLhsExplicit (m : InductiveMRPTypeB) : GRelTerm :=
  .compBox (grelOfBoxWord m.φ.rightAdj) (grelOfBoxWord m.ψ.toBoxWord)
/-- $\mathsf{GRel}_{\mathcal{L}}$ right-hand term $R_{\zeta[\mathsf{RA}(\delta)/p]}$. -/
def grelRhs (m : InductiveMRPTypeB) : GRelTerm := grelOfZeta m.albaLhs
lemma grelLhs_def (m : InductiveMRPTypeB) : m.grelLhs = grelOfBoxWord m.albaRhsBox := by rfl
lemma grelLhsExplicit_def (m : InductiveMRPTypeB) :
    m.grelLhsExplicit = .compBox (grelOfBoxWord m.φ.rightAdj) (grelOfBoxWord m.ψ.toBoxWord) := by
  rfl
lemma grelRhs_def (m : InductiveMRPTypeB) : m.grelRhs = grelOfZeta m.albaLhs := by rfl
/-- Semantic agreement of `m.grelLhs` and `m.grelLhsExplicit` on every graph-based frame. -/
theorem eval_grelLhs_eq_eval_grelLhsExplicit {Z : Type*} (m : InductiveMRPTypeB)
    (F : GraphBasedFrame Z) : m.grelLhs.eval F = m.grelLhsExplicit.eval F := by
  rw [m.grelLhs_def, m.albaRhsBox_def, eval_grelOfBoxWord_comp, m.grelLhsExplicit_def]; rfl
/-- Graph-based first-order correspondence for a type (b) inductive MRP using `m.grelLhs`. -/
theorem validSequent_iff_modelsGRelLe {Z P : Type*} (m : InductiveMRPTypeB)
    (F : GraphBasedFrame Z) (p : P) :
    F.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      F.ModelsGRelLe m.grelLhs m.grelRhs := by
  rw [m.validSequent_graphBasedFrame_iff F p, F.modelsGRelLe_iff,
    ← ReflexiveGraph.relSqLower_singleton_subset_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← Concept.extent_subset_extent_iff, m.albaRhs_def,
    F.evalStarWord_boxWord_extent_of_cl01 m.albaRhsBox (F.coatomConcept_intent x),
    F.evalStarWord_zeta_singleton m.albaLhs_not_dia x, m.grelLhs_def, m.grelRhs_def]
/-- Graph-based correspondence $R_{\mathsf{RA}(\varphi)} \;;_\Box\; R_\psi \subseteq
R_{\zeta[\mathsf{RA}(\delta)/p]}$ for a type (b) inductive MRP. -/
theorem validSequent_iff_modelsGRelLe_explicit {Z P : Type*} (m : InductiveMRPTypeB)
    (F : GraphBasedFrame Z) (p : P) :
    F.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      F.ModelsGRelLe m.grelLhsExplicit m.grelRhs := by
  rw [m.validSequent_iff_modelsGRelLe F p, F.modelsGRelLe_iff, F.modelsGRelLe_iff,
    m.eval_grelLhs_eq_eval_grelLhsExplicit F]
end InductiveMRPTypeB

namespace AnalyticInductiveMRP
private lemma toTypeA_albaRhs_eq (m : AnalyticInductiveMRP) :
    m.toTypeA.albaRhs = (m.δ.toDiaWord.comp m.α.leftAdj).toStar := by
  rw [m.toTypeA.albaRhs_def]; change m.δ.toUnary.toStar.comp m.α.leftAdj.toStar = _
  rw [← m.δ.toDiaWord_toStar, DiaWord.toStar_comp]
private lemma toTypeB_albaLhs_eq (m : AnalyticInductiveMRP) :
    m.toTypeB.albaLhs = (m.α.toBoxWord.comp m.δ.rightAdj).toStar := by
  rw [m.toTypeB.albaLhs_def]; change m.α.toUnary.toStar.comp m.δ.rightAdj.toStar = _
  rw [← m.α.toBoxWord_toStar, BoxWord.toStar_comp]
/-- Type (a) simplified $\mathsf{GRel}_{\mathcal{L}}$ correspondent
$R_{\mathsf{LA}(\psi)} \;;_\Diamond\; R_\varphi \subseteq R_\delta \;;_\Diamond\;
R_{\mathsf{LA}(\alpha)}$ of an analytic inductive MRP on a graph-based frame. -/
theorem validSequent_graphBasedFrame_iff_compDia {Z P : Type*} (m : AnalyticInductiveMRP)
    (F : GraphBasedFrame Z) (p : P) :
    F.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      F.ModelsGRelLe (.compDia (grelOfDiaWord m.ψ.leftAdj) (grelOfDiaWord m.φ.toDiaWord))
        (.compDia (grelOfDiaWord m.δ.toDiaWord) (grelOfDiaWord m.α.leftAdj)) := by
  rw [← m.toTypeA_antecedent, ← m.toTypeA_consequent,
    m.toTypeA.validSequent_iff_modelsGRelLe_explicit F p, F.modelsGRelLe_iff, F.modelsGRelLe_iff,
    m.toTypeA.grelRhs_def, m.toTypeA_albaRhs_eq, grelOfChi_diaWord_toStar,
    eval_grelOfDiaWord_comp]; rfl
/-- Type (b) simplified $\mathsf{GRel}_{\mathcal{L}}$ correspondent
$R_{\mathsf{RA}(\varphi)} \;;_\Box\; R_\psi \subseteq R_\alpha \;;_\Box\; R_{\mathsf{RA}(\delta)}$
of an analytic inductive MRP on a graph-based frame. -/
theorem validSequent_graphBasedFrame_iff_compBox {Z P : Type*} (m : AnalyticInductiveMRP)
    (F : GraphBasedFrame Z) (p : P) :
    F.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      F.ModelsGRelLe (.compBox (grelOfBoxWord m.φ.rightAdj) (grelOfBoxWord m.ψ.toBoxWord))
        (.compBox (grelOfBoxWord m.α.toBoxWord) (grelOfBoxWord m.δ.rightAdj)) := by
  rw [← m.toTypeB_antecedent, ← m.toTypeB_consequent,
    m.toTypeB.validSequent_iff_modelsGRelLe_explicit F p, F.modelsGRelLe_iff, F.modelsGRelLe_iff,
    m.toTypeB.grelRhs_def, m.toTypeB_albaLhs_eq, grelOfZeta_boxWord_toStar,
    eval_grelOfBoxWord_comp]; rfl
end AnalyticInductiveMRP

/-- Type (a) decomposition of the inductive MRP $p \le \Diamond\Box p$. -/
def example2TypeAMRP : InductiveMRPTypeA := ⟨.var, .var, .var, .dia (.box .var), fun _ ↦ by simp⟩
@[simp] lemma example2TypeAMRP_grelLhs : example2TypeAMRP.grelLhs = .d := by rfl
@[simp] lemma example2TypeAMRP_grelRhs :
    example2TypeAMRP.grelRhs = .compAst .relDia (.compAst .relBox .d) := by rfl
/-- Graph-based correspondence $p \le \Diamond\Box p \iff D \subseteq R_\Diamond \ast R_\Box \ast
D$. -/
theorem validSequent_var_le_dia_box_iff_modelsGRelLe {Z P : Type*} (F : GraphBasedFrame Z)
    (p : P) : F.ValidSequent (.var p) (.dia (.box (.var p))) ↔
      F.ModelsGRelLe .d (.compAst .relDia (.compAst .relBox .d)) := by
  exact example2TypeAMRP.validSequent_iff_modelsGRelLe F p

/-- Type (b) decomposition of the inductive MRP $\Box\Diamond p \le \Box\Diamond\Diamond p$. -/
def example3TypeBMRP : InductiveMRPTypeB :=
  ⟨.var, .box (.dia .var), .box .var, .dia (.dia .var), fun _ ↦ by simp⟩
@[simp] lemma example3TypeBMRP_grelLhs : example3TypeBMRP.grelLhs = .relBox := by rfl
@[simp] lemma example3TypeBMRP_grelRhs : example3TypeBMRP.grelRhs =
    .compAst .relBox (.compAst .relDia (.compBox .relBlackBox .relBlackBox)) := by rfl
/-- Graph-based correspondence $\Box\Diamond p \le \Box\Diamond\Diamond p \iff R_\Box \subseteq
R_\Box \ast R_\Diamond \ast (R_{\blacksquare} \;;_\Box\; R_{\blacksquare})$. -/
theorem validSequent_box_dia_le_box_dia_dia_iff_modelsGRelLe {Z P : Type*} (F : GraphBasedFrame Z)
    (p : P) : F.ValidSequent (.box (.dia (.var p))) (.box (.dia (.dia (.var p)))) ↔
      F.ModelsGRelLe .relBox
        (.compAst .relBox (.compAst .relDia (.compBox .relBlackBox .relBlackBox))) := by
  exact example3TypeBMRP.validSequent_iff_modelsGRelLe F p

/-! ### 2. Correspondents on Kripke frames -/

namespace KripkeLFrame
open ReflexiveGraph
section MolecularKripke
variable {W : Type*} (X : KripkeLFrame W)

private lemma discreteConceptOrderIso_evalStarWord (w : StarModalWord)
    (c : (GraphBasedFrame.ofKripkeLFrame X).ConceptLattice) :
    discreteConceptOrderIso W ((GraphBasedFrame.ofKripkeLFrame X).evalStarWord w c) =
      X.evalStarWord w (discreteConceptOrderIso W c) := by
  induction w <;> simp_all [GraphBasedFrame.discreteConceptOrderIso_boxConcept_ofKripkeLFrame,
    GraphBasedFrame.discreteConceptOrderIso_diaConcept_ofKripkeLFrame,
    GraphBasedFrame.discreteConceptOrderIso_blackBoxConcept_ofKripkeLFrame,
    GraphBasedFrame.discreteConceptOrderIso_blackDiaConcept_ofKripkeLFrame]
private lemma evalStarWord_eq_extent_ofKripkeLFrame (w : StarModalWord) (S : Set W) :
    X.evalStarWord w S = ((GraphBasedFrame.ofKripkeLFrame X).evalStarWord w
      ((discreteConceptOrderIso W).symm S)).extent :=
  (discreteConceptOrderIso_evalStarWord X w ((discreteConceptOrderIso W).symm S)).symm

/-- On a Kripke $\mathcal{L}$-frame, $\val{\varphi(!w)}(w := S) = \langle R_\varphi \rangle S$. -/
theorem evalStarWord_diaWord (φ : DiaWord) (S : Set W) :
    X.evalStarWord φ.toStar S = ((krelOfDiaWord φ).eval X).preimage S := by
  let F := GraphBasedFrame.ofKripkeLFrame X
  let c := (discreteConceptOrderIso W).symm S
  rw [evalStarWord_eq_extent_ofKripkeLFrame X φ.toStar S,
    ← (F.evalStarWord φ.toStar c).lowerPolar_intent]
  change (discrete W).downPolar (F.evalStarWord φ.toStar c).intent = _
  rw [discrete_downPolar, F.evalStarWord_diaWord_intent φ c,
    discreteConceptOrderIso_symm_apply_extent, compl_relSqLower_eq_preimage,
    GRelTerm.eval_ofKripkeLFrame, toKRel_grelOfDiaWord]

/-- On a Kripke $\mathcal{L}$-frame, $\val{\psi(!w)}(w := S) = [R_\psi] S$. -/
theorem evalStarWord_boxWord (ψ : BoxWord) (S : Set W) :
    X.evalStarWord ψ.toStar S = ((krelOfBoxWord ψ).eval X).core S := by
  let F := GraphBasedFrame.ofKripkeLFrame X
  let c := (discreteConceptOrderIso W).symm S
  rw [evalStarWord_eq_extent_ofKripkeLFrame X ψ.toStar S, F.evalStarWord_boxWord_extent ψ c,
    discreteConceptOrderIso_symm_apply_intent, relSqLower_compl_eq_core,
    GRelTerm.eval_ofKripkeLFrame, toKRel_grelOfBoxWord]

/-- Singleton Kripke evaluation $\val{\chi[\mathbf{j}/!w]}(\mathbf{j} := \{a\}) =
\langle R_\chi \rangle \{a\}$ for any word $\chi$ not headed by a box connective. -/
theorem evalStarWord_chi_singleton {χ : StarModalWord}
    (hχ : ∀ u, χ ≠ .box u ∧ χ ≠ .blackBox u) (a : W) :
    X.evalStarWord χ {a} = ((krelOfChi χ).eval X).preimage {a} := by
  let F := GraphBasedFrame.ofKripkeLFrame X
  have hatom : (discreteConceptOrderIso W).symm {a} = F.atomConcept a := by
    apply Concept.ext; simp [F]
  rw [evalStarWord_eq_extent_ofKripkeLFrame X χ {a}, hatom,
    ← (F.evalStarWord χ (F.atomConcept a)).lowerPolar_intent]
  change (discrete W).downPolar (F.evalStarWord χ (F.atomConcept a)).intent = _
  rw [discrete_downPolar, F.evalStarWord_chi_singleton hχ a, compl_relSqLower_eq_preimage,
    GRelTerm.eval_ofKripkeLFrame, toKRel_grelOfChi]

/-- Co-singleton Kripke evaluation $\val{\zeta[\mathbf{m}/!w]}(\mathbf{m} := \{x\}^c) =
[R_\zeta] \{x\}^c$ for any word $\zeta$ not headed by a diamond connective. -/
theorem evalStarWord_zeta_compl_singleton {ζ : StarModalWord}
    (hζ : ∀ u, ζ ≠ .dia u ∧ ζ ≠ .blackDia u) (x : W) :
    X.evalStarWord ζ {x}ᶜ = ((krelOfZeta ζ).eval X).core {x}ᶜ := by
  let F := GraphBasedFrame.ofKripkeLFrame X
  have hcoatom : (discreteConceptOrderIso W).symm {x}ᶜ = F.coatomConcept x := by
    apply Concept.ext; simp [F]
  rw [evalStarWord_eq_extent_ofKripkeLFrame X ζ {x}ᶜ, hcoatom, F.evalStarWord_zeta_singleton hζ x,
    ← relSqLower_compl_eq_core, compl_compl, GRelTerm.eval_ofKripkeLFrame, toKRel_grelOfZeta]
end MolecularKripke
end KripkeLFrame

private lemma preimage_singleton_subset_iff {W : Type*} {R T : SetRel W W} :
    (∀ a : W, R.preimage {a} ⊆ T.preimage {a}) ↔ R ⊆ T :=
  ⟨fun h ⟨x, a⟩ hR ↦ by simpa [SetRel.mem_preimage] using h a (by simpa [SetRel.mem_preimage]),
    fun h _ _ ⟨y, hy, hxy⟩ ↦ ⟨y, hy, h hxy⟩⟩
private lemma core_compl_singleton_subset_iff {W : Type*} {R T : SetRel W W} :
    (∀ x : W, R.core {x}ᶜ ⊆ T.core {x}ᶜ) ↔ T ⊆ R := by
  simp only [← ReflexiveGraph.relSqLower_compl_eq_core, compl_compl]
  exact ReflexiveGraph.relSqLower_singleton_subset_iff

namespace InductiveMRPTypeA
/-- Compact $\mathsf{KRel}_{\mathcal{L}}$ left-hand term $R_{\mathsf{LA}(\psi)[\varphi/!u]}$. -/
def krelLhs (m : InductiveMRPTypeA) : KRelTerm := krelOfDiaWord m.albaLhsDia
/-- Explicit $\mathsf{KRel}_{\mathcal{L}}$ left-hand term
$R_{\mathsf{LA}(\psi)} \circ R_\varphi$. -/
def krelLhsExplicit (m : InductiveMRPTypeA) : KRelTerm :=
  .comp (krelOfDiaWord m.ψ.leftAdj) (krelOfDiaWord m.φ.toDiaWord)
/-- $\mathsf{KRel}_{\mathcal{L}}$ right-hand term $R_{\chi[\mathsf{LA}(\alpha)/p]}$. -/
def krelRhs (m : InductiveMRPTypeA) : KRelTerm := krelOfChi m.albaRhs
lemma krelLhs_def (m : InductiveMRPTypeA) : m.krelLhs = krelOfDiaWord m.albaLhsDia := by rfl
lemma krelLhsExplicit_def (m : InductiveMRPTypeA) :
    m.krelLhsExplicit = .comp (krelOfDiaWord m.ψ.leftAdj) (krelOfDiaWord m.φ.toDiaWord) := by rfl
lemma krelRhs_def (m : InductiveMRPTypeA) : m.krelRhs = krelOfChi m.albaRhs := by rfl
@[simp] theorem toKRel_grelLhs (m : InductiveMRPTypeA) : m.grelLhs.toKRel = m.krelLhs := by
  rw [m.grelLhs_def, m.krelLhs_def, toKRel_grelOfDiaWord]
@[simp] theorem toKRel_grelLhsExplicit (m : InductiveMRPTypeA) :
    m.grelLhsExplicit.toKRel = m.krelLhsExplicit := by
  simp [grelLhsExplicit_def, krelLhsExplicit_def]
@[simp] theorem toKRel_grelRhs (m : InductiveMRPTypeA) : m.grelRhs.toKRel = m.krelRhs := by rfl
/-- Semantic agreement of `m.krelLhs` and `m.krelLhsExplicit` on every Kripke frame. -/
theorem eval_krelLhs_eq_eval_krelLhsExplicit {W : Type*} (m : InductiveMRPTypeA)
    (X : KripkeLFrame W) : m.krelLhs.eval X = m.krelLhsExplicit.eval X := by
  rw [m.krelLhs_def, m.albaLhsDia_def, eval_krelOfDiaWord_comp, m.krelLhsExplicit_def]; rfl
/-- Kripke first-order correspondence for a type (a) inductive MRP using `m.krelLhs`. -/
theorem validSequent_iff_modelsKRelLe {W P : Type*} (m : InductiveMRPTypeA)
    (X : KripkeLFrame W) (p : P) :
    X.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      X.ModelsKRelLe m.krelLhs m.krelRhs := by
  rw [m.validSequent_kripkeLFrame_iff X p, X.modelsKRelLe_iff, ← preimage_singleton_subset_iff]
  refine forall_congr' fun a ↦ ?_
  rw [m.albaLhs_def, X.evalStarWord_diaWord m.albaLhsDia {a},
    X.evalStarWord_chi_singleton m.albaRhs_not_box a, m.krelLhs_def, m.krelRhs_def]
/-- Kripke correspondence $R_{\mathsf{LA}(\psi)} \circ R_\varphi \subseteq
R_{\chi[\mathsf{LA}(\alpha)/p]}$ for a type (a) inductive MRP. -/
theorem validSequent_iff_modelsKRelLe_explicit {W P : Type*} (m : InductiveMRPTypeA)
    (X : KripkeLFrame W) (p : P) :
    X.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      X.ModelsKRelLe m.krelLhsExplicit m.krelRhs := by
  rw [m.validSequent_iff_modelsKRelLe X p, X.modelsKRelLe_iff, X.modelsKRelLe_iff,
    m.eval_krelLhs_eq_eval_krelLhsExplicit X]
end InductiveMRPTypeA

namespace InductiveMRPTypeB
/-- Compact $\mathsf{KRel}_{\mathcal{L}}$ left-hand term $R_{\mathsf{RA}(\varphi)[\psi/!u]}$. -/
def krelLhs (m : InductiveMRPTypeB) : KRelTerm := krelOfBoxWord m.albaRhsBox
/-- Explicit $\mathsf{KRel}_{\mathcal{L}}$ left-hand term
$R_{\mathsf{RA}(\varphi)} \circ R_\psi$. -/
def krelLhsExplicit (m : InductiveMRPTypeB) : KRelTerm :=
  .comp (krelOfBoxWord m.φ.rightAdj) (krelOfBoxWord m.ψ.toBoxWord)
/-- $\mathsf{KRel}_{\mathcal{L}}$ right-hand term $R_{\zeta[\mathsf{RA}(\delta)/p]}$. -/
def krelRhs (m : InductiveMRPTypeB) : KRelTerm := krelOfZeta m.albaLhs
lemma krelLhs_def (m : InductiveMRPTypeB) : m.krelLhs = krelOfBoxWord m.albaRhsBox := by rfl
lemma krelLhsExplicit_def (m : InductiveMRPTypeB) :
    m.krelLhsExplicit = .comp (krelOfBoxWord m.φ.rightAdj) (krelOfBoxWord m.ψ.toBoxWord) := by rfl
lemma krelRhs_def (m : InductiveMRPTypeB) : m.krelRhs = krelOfZeta m.albaLhs := by rfl
@[simp] theorem toKRel_grelLhs (m : InductiveMRPTypeB) : m.grelLhs.toKRel = m.krelLhs := by
  rw [m.grelLhs_def, m.krelLhs_def, toKRel_grelOfBoxWord]
@[simp] theorem toKRel_grelLhsExplicit (m : InductiveMRPTypeB) :
    m.grelLhsExplicit.toKRel = m.krelLhsExplicit := by
  simp [grelLhsExplicit_def, krelLhsExplicit_def]
@[simp] theorem toKRel_grelRhs (m : InductiveMRPTypeB) : m.grelRhs.toKRel = m.krelRhs := by rfl
/-- Semantic agreement of `m.krelLhs` and `m.krelLhsExplicit` on every Kripke frame. -/
theorem eval_krelLhs_eq_eval_krelLhsExplicit {W : Type*} (m : InductiveMRPTypeB)
    (X : KripkeLFrame W) : m.krelLhs.eval X = m.krelLhsExplicit.eval X := by
  rw [m.krelLhs_def, m.albaRhsBox_def, eval_krelOfBoxWord_comp, m.krelLhsExplicit_def]; rfl
/-- Kripke first-order correspondence for a type (b) inductive MRP using `m.krelLhs`. -/
theorem validSequent_iff_modelsKRelLe {W P : Type*} (m : InductiveMRPTypeB)
    (X : KripkeLFrame W) (p : P) :
    X.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      X.ModelsKRelLe m.krelLhs m.krelRhs := by
  rw [m.validSequent_kripkeLFrame_iff X p, X.modelsKRelLe_iff, ← core_compl_singleton_subset_iff]
  refine forall_congr' fun x ↦ ?_
  rw [m.albaRhs_def, X.evalStarWord_boxWord m.albaRhsBox {x}ᶜ,
    X.evalStarWord_zeta_compl_singleton m.albaLhs_not_dia x, m.krelLhs_def, m.krelRhs_def]
/-- Kripke correspondence $R_{\mathsf{RA}(\varphi)} \circ R_\psi \subseteq
R_{\zeta[\mathsf{RA}(\delta)/p]}$ for a type (b) inductive MRP. -/
theorem validSequent_iff_modelsKRelLe_explicit {W P : Type*} (m : InductiveMRPTypeB)
    (X : KripkeLFrame W) (p : P) :
    X.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      X.ModelsKRelLe m.krelLhsExplicit m.krelRhs := by
  rw [m.validSequent_iff_modelsKRelLe X p, X.modelsKRelLe_iff, X.modelsKRelLe_iff,
    m.eval_krelLhs_eq_eval_krelLhsExplicit X]
end InductiveMRPTypeB

namespace AnalyticInductiveMRP
/-- Type (a) simplified $\mathsf{KRel}_{\mathcal{L}}$ correspondent
$R_{\mathsf{LA}(\psi)} \circ R_\varphi \subseteq R_\delta \circ R_{\mathsf{LA}(\alpha)}$ of an
analytic inductive MRP on a Kripke $\mathcal{L}$-frame. -/
theorem validSequent_kripkeLFrame_iff_comp_dia {W P : Type*} (m : AnalyticInductiveMRP)
    (X : KripkeLFrame W) (p : P) :
    X.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      X.ModelsKRelLe (.comp (krelOfDiaWord m.ψ.leftAdj) (krelOfDiaWord m.φ.toDiaWord))
        (.comp (krelOfDiaWord m.δ.toDiaWord) (krelOfDiaWord m.α.leftAdj)) := by
  rw [← m.toTypeA_antecedent, ← m.toTypeA_consequent,
    m.toTypeA.validSequent_iff_modelsKRelLe_explicit X p, X.modelsKRelLe_iff, X.modelsKRelLe_iff,
    m.toTypeA.krelRhs_def, m.toTypeA_albaRhs_eq, krelOfChi_diaWord_toStar,
    eval_krelOfDiaWord_comp]; rfl
/-- Type (b) simplified $\mathsf{KRel}_{\mathcal{L}}$ correspondent
$R_{\mathsf{RA}(\varphi)} \circ R_\psi \subseteq R_\alpha \circ R_{\mathsf{RA}(\delta)}$ of an
analytic inductive MRP on a Kripke $\mathcal{L}$-frame. -/
theorem validSequent_kripkeLFrame_iff_comp_box {W P : Type*} (m : AnalyticInductiveMRP)
    (X : KripkeLFrame W) (p : P) :
    X.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      X.ModelsKRelLe (.comp (krelOfBoxWord m.φ.rightAdj) (krelOfBoxWord m.ψ.toBoxWord))
        (.comp (krelOfBoxWord m.α.toBoxWord) (krelOfBoxWord m.δ.rightAdj)) := by
  rw [← m.toTypeB_antecedent, ← m.toTypeB_consequent,
    m.toTypeB.validSequent_iff_modelsKRelLe_explicit X p, X.modelsKRelLe_iff, X.modelsKRelLe_iff,
    m.toTypeB.krelRhs_def, m.toTypeB_albaLhs_eq, krelOfZeta_boxWord_toStar,
    eval_krelOfBoxWord_comp]; rfl
end AnalyticInductiveMRP

/-- Pure relational inclusion representation in $\mathsf{GRel}_{\mathcal{L}}$ of the first-order
correspondent of any inductive MRP on graph-based $\mathcal{L}$-frames. -/
theorem IsInductiveMRP.exists_grel_correspondent.{u} {P : Type*} {s t : UnaryModalWord}
    (h : IsInductiveMRP s t) (p : P) :
    ∃ γ₁ γ₂ : GRelTerm, ∀ ⦃Z : Type u⦄ (F : GraphBasedFrame Z),
      F.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ F.ModelsGRelLe γ₁ γ₂ := by
  rcases (isInductiveMRP_iff s t).mp h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ <;>
    exact ⟨_, _, fun _ F ↦ m.validSequent_iff_modelsGRelLe_explicit F p⟩

/-- Pure relational inclusion representation in $\mathsf{KRel}_{\mathcal{L}}$ of the first-order
correspondent of any inductive MRP on Kripke $\mathcal{L}$-frames. -/
theorem IsInductiveMRP.exists_krel_correspondent.{u} {P : Type*} {s t : UnaryModalWord}
    (h : IsInductiveMRP s t) (p : P) :
    ∃ ξ₁ ξ₂ : KRelTerm, ∀ ⦃W : Type u⦄ (X : KripkeLFrame W),
      X.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ X.ModelsKRelLe ξ₁ ξ₂ := by
  rcases (isInductiveMRP_iff s t).mp h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ <;>
    exact ⟨_, _, fun _ X ↦ m.validSequent_iff_modelsKRelLe_explicit X p⟩

@[simp] lemma example2TypeAMRP_krelLhs : example2TypeAMRP.krelLhs = .delta := by rfl
@[simp] lemma example2TypeAMRP_krelRhs :
    example2TypeAMRP.krelRhs = .star .relDia (.star .relBox .delta) := by rfl
/-- Kripke correspondence $p \le \Diamond\Box p \iff \Delta \subseteq R_\Diamond \star R_\Box
\star \Delta$. -/
theorem validSequent_var_le_dia_box_iff_modelsKRelLe {W P : Type*} (X : KripkeLFrame W) (p : P) :
    X.ValidSequent (.var p) (.dia (.box (.var p))) ↔
      X.ModelsKRelLe .delta (.star .relDia (.star .relBox .delta)) := by
  exact example2TypeAMRP.validSequent_iff_modelsKRelLe X p

@[simp] lemma example3TypeBMRP_krelLhs : example3TypeBMRP.krelLhs = .relBox := by rfl
@[simp] lemma example3TypeBMRP_krelRhs : example3TypeBMRP.krelRhs =
    .star .relBox (.star .relDia (.comp .relBlackBox .relBlackBox)) := by rfl
/-- Kripke correspondence $\Box\Diamond p \le \Box\Diamond\Diamond p \iff R_\Box \subseteq
R_\Box \star R_\Diamond \star (R_{\blacksquare} \circ R_{\blacksquare})$. -/
theorem validSequent_box_dia_le_box_dia_dia_iff_modelsKRelLe {W P : Type*} (X : KripkeLFrame W)
    (p : P) : X.ValidSequent (.box (.dia (.var p))) (.box (.dia (.dia (.var p)))) ↔
      X.ModelsKRelLe .relBox
        (.star .relBox (.star .relDia (.comp .relBlackBox .relBlackBox))) := by
  exact example3TypeBMRP.validSequent_iff_modelsKRelLe X p

/-! ### 3. Shifting Kripke frames to graph-based frames -/

/-- A $\mathsf{GRel}_{\mathcal{L}}$-inequality $\gamma_1 \subseteq \gamma_2$ is the *shifting* of
$\xi_1 \subseteq \xi_2$ if $\xi_i^{\mathbb{X}} = \gamma_i^{\mathbb{F}_{\mathbb{X}}}$ for every
Kripke $\mathcal{L}$-frame $\mathbb{X}$. -/
def IsShifting.{u} (γ₁ γ₂ : GRelTerm) (ξ₁ ξ₂ : KRelTerm) : Prop :=
  ∀ ⦃W : Type u⦄ (X : KripkeLFrame W),
    ξ₁.eval X = γ₁.eval (GraphBasedFrame.ofKripkeLFrame X) ∧
      ξ₂.eval X = γ₂.eval (GraphBasedFrame.ofKripkeLFrame X)
lemma isShifting_def.{u} (γ₁ γ₂ : GRelTerm) (ξ₁ ξ₂ : KRelTerm) :
    IsShifting.{u} γ₁ γ₂ ξ₁ ξ₂ = ∀ ⦃W : Type u⦄ (X : KripkeLFrame W),
      ξ₁.eval X = γ₁.eval (GraphBasedFrame.ofKripkeLFrame X) ∧
        ξ₂.eval X = γ₂.eval (GraphBasedFrame.ofKripkeLFrame X) := by rfl
@[simp] lemma isShifting_iff.{u} {γ₁ γ₂ : GRelTerm} {ξ₁ ξ₂ : KRelTerm} :
    IsShifting.{u} γ₁ γ₂ ξ₁ ξ₂ ↔ ∀ ⦃W : Type u⦄ (X : KripkeLFrame W),
      ξ₁.eval X = γ₁.eval (GraphBasedFrame.ofKripkeLFrame X) ∧
        ξ₂.eval X = γ₂.eval (GraphBasedFrame.ofKripkeLFrame X) := by rfl

/-- If $\gamma_1 \subseteq \gamma_2$ shifts $\xi_1 \subseteq \xi_2$, then satisfaction on
$\mathbb{F}_{\mathbb{X}}$ is equivalent to satisfaction on $\mathbb{X}$. -/
theorem IsShifting.modelsGRelLe_ofKripkeLFrame_iff.{u} {γ₁ γ₂ : GRelTerm} {ξ₁ ξ₂ : KRelTerm}
    (h : IsShifting.{u} γ₁ γ₂ ξ₁ ξ₂) {W : Type u} (X : KripkeLFrame W) :
    (GraphBasedFrame.ofKripkeLFrame X).ModelsGRelLe γ₁ γ₂ ↔ X.ModelsKRelLe ξ₁ ξ₂ := by
  rcases h X with ⟨h₁, h₂⟩
  rw [GraphBasedFrame.modelsGRelLe_iff, KripkeLFrame.modelsKRelLe_iff, h₁, h₂]

/-- Every $\mathsf{GRel}_{\mathcal{L}}$-inequality $\gamma_1 \subseteq \gamma_2$ shifts its
$\tau$-translation $\tau(\gamma_1) \subseteq \tau(\gamma_2)$. -/
theorem isShifting_toKRel.{u} (γ₁ γ₂ : GRelTerm) : IsShifting.{u} γ₁ γ₂ γ₁.toKRel γ₂.toKRel :=
  fun _ X ↦ ⟨(γ₁.eval_ofKripkeLFrame X).symm, (γ₂.eval_ofKripkeLFrame X).symm⟩

/-- Shifting of compact correspondents for any type (a) inductive MRP. -/
theorem InductiveMRPTypeA.isShifting_correspondent.{u} (m : InductiveMRPTypeA) :
    IsShifting.{u} m.grelLhs m.grelRhs m.krelLhs m.krelRhs := by
  rw [← m.toKRel_grelLhs, ← m.toKRel_grelRhs]; exact isShifting_toKRel m.grelLhs m.grelRhs
/-- Shifting of explicit correspondents for any type (a) inductive MRP. -/
theorem InductiveMRPTypeA.isShifting_correspondent_explicit.{u} (m : InductiveMRPTypeA) :
    IsShifting.{u} m.grelLhsExplicit m.grelRhs m.krelLhsExplicit m.krelRhs := by
  rw [← m.toKRel_grelLhsExplicit, ← m.toKRel_grelRhs]
  exact isShifting_toKRel m.grelLhsExplicit m.grelRhs
/-- Shifting of compact correspondents for any type (b) inductive MRP. -/
theorem InductiveMRPTypeB.isShifting_correspondent.{u} (m : InductiveMRPTypeB) :
    IsShifting.{u} m.grelLhs m.grelRhs m.krelLhs m.krelRhs := by
  rw [← m.toKRel_grelLhs, ← m.toKRel_grelRhs]; exact isShifting_toKRel m.grelLhs m.grelRhs
/-- Shifting of explicit correspondents for any type (b) inductive MRP. -/
theorem InductiveMRPTypeB.isShifting_correspondent_explicit.{u} (m : InductiveMRPTypeB) :
    IsShifting.{u} m.grelLhsExplicit m.grelRhs m.krelLhsExplicit m.krelRhs := by
  rw [← m.toKRel_grelLhsExplicit, ← m.toKRel_grelRhs]
  exact isShifting_toKRel m.grelLhsExplicit m.grelRhs

/-- For every inductive MRP $s(p) \le t(p)$, its $\mathsf{GRel}_{\mathcal{L}}$ first-order
correspondent on graph-based $\mathcal{L}$-frames is the shifting of its
$\mathsf{KRel}_{\mathcal{L}}$ first-order correspondent on Kripke $\mathcal{L}$-frames. -/
theorem IsInductiveMRP.exists_correspondent_isShifting.{u, v} {P : Type*}
    {s t : UnaryModalWord} (h : IsInductiveMRP s t) (p : P) :
    ∃ (γ₁ γ₂ : GRelTerm) (ξ₁ ξ₂ : KRelTerm),
      (∀ ⦃Z : Type v⦄ (F : GraphBasedFrame Z),
        F.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ F.ModelsGRelLe γ₁ γ₂) ∧
      (∀ ⦃W : Type u⦄ (X : KripkeLFrame W),
        X.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔ X.ModelsKRelLe ξ₁ ξ₂) ∧
      IsShifting.{u} γ₁ γ₂ ξ₁ ξ₂ := by
  rcases (isInductiveMRP_iff s t).mp h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ <;>
    exact ⟨_, _, _, _, fun _ F ↦ m.validSequent_iff_modelsGRelLe_explicit F p,
      fun _ X ↦ m.validSequent_iff_modelsKRelLe_explicit X p, m.isShifting_correspondent_explicit⟩

/-! ### 4. Worked shifting examples -/

/-- $E \subseteq R_\Box$ shifts the reflexivity inequality $\Delta \subseteq R_\Box$. -/
theorem isShifting_edge_relBox.{u} : IsShifting.{u} .e .relBox .delta .relBox :=
  isShifting_toKRel .e .relBox
/-- Characterization of $\Delta \subseteq R_\Box$ as reflexivity of $R_\Box$ on Kripke frames. -/
lemma modelsKRelLe_delta_relBox_iff_isRefl {W : Type*} (X : KripkeLFrame W) :
    X.ModelsKRelLe .delta .relBox ↔ X.relBox.IsRefl :=
  ⟨fun h ↦ ⟨fun _ ↦ h rfl⟩, fun h ⟨_, _⟩ hEq ↦ hEq ▸ h.refl _⟩
/-- $R_\Box \;;_\Box\; R_\Box \subseteq R_\Box$ shifts the transitivity inequality
$R_\Box \circ R_\Box \subseteq R_\Box$. -/
theorem isShifting_compBox_relBox.{u} :
    IsShifting.{u} (.compBox .relBox .relBox) .relBox (.comp .relBox .relBox) .relBox :=
  isShifting_toKRel (.compBox .relBox .relBox) .relBox
/-- Characterization of $R_\Box \circ R_\Box \subseteq R_\Box$ as transitivity of $R_\Box$. -/
lemma modelsKRelLe_comp_relBox_iff_isTrans {W : Type*} (X : KripkeLFrame W) :
    X.ModelsKRelLe (.comp .relBox .relBox) .relBox ↔ X.relBox.IsTrans :=
  ⟨fun h ↦ ⟨fun _ _ _ h₁ h₂ ↦ h ⟨_, h₁, h₂⟩⟩, fun h ⟨_, _⟩ ⟨_, h₁, h₂⟩ ↦ h.trans _ _ _ h₁ h₂⟩
/-- $D \subseteq R_\Diamond \ast R_\Box \ast D$ shifts $\Delta \subseteq R_\Diamond \star R_\Box
\star \Delta$. -/
theorem isShifting_var_le_dia_box.{u} :
    IsShifting.{u} .d (.compAst .relDia (.compAst .relBox .d))
      .delta (.star .relDia (.star .relBox .delta)) :=
  isShifting_toKRel .d (.compAst .relDia (.compAst .relBox .d))

/-- Type (a) decomposition of the inductive MRP $\Diamond p \le \Box\Diamond\Box p$. -/
def diaLeBoxDiaBoxMRP : InductiveMRPTypeA :=
  ⟨.dia .var, .var, .box .var, .dia (.box .var), fun _ ↦ by simp⟩
/-- Syntactic verification of $\Diamond p \le \Box\Diamond\Box p$, its ALBA output
$\Diamondblack\Diamond \mathbf{j} \le \Diamond\Box \mathbf{j}$, and its correspondent terms. -/
theorem diaLeBoxDiaBoxMRP_spec :
    diaLeBoxDiaBoxMRP.antecedent = .dia .var ∧
      diaLeBoxDiaBoxMRP.consequent = .box (.dia (.box .var)) ∧
      diaLeBoxDiaBoxMRP.albaLhs = .blackDia (.dia .var) ∧
      diaLeBoxDiaBoxMRP.albaRhs = .dia (.box .var) ∧
      diaLeBoxDiaBoxMRP.grelLhsExplicit = .compDia .relBlackDia .relDia ∧
      diaLeBoxDiaBoxMRP.grelRhs = .compAst .relDia (.compAst .relBox .d) ∧
      diaLeBoxDiaBoxMRP.krelLhsExplicit = .comp .relBlackDia .relDia ∧
      diaLeBoxDiaBoxMRP.krelRhs = .star .relDia (.star .relBox .delta) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Graph-based correspondence $\Diamond p \le \Box\Diamond\Box p \iff R_{\Diamondblack}
\;;_\Diamond\; R_\Diamond \subseteq R_\Diamond \ast R_\Box \ast D$. -/
theorem validSequent_dia_le_box_dia_box_iff_modelsGRelLe {Z P : Type*} (F : GraphBasedFrame Z)
    (p : P) : F.ValidSequent (.dia (.var p)) (.box (.dia (.box (.var p)))) ↔
      F.ModelsGRelLe (.compDia .relBlackDia .relDia)
        (.compAst .relDia (.compAst .relBox .d)) := by
  exact diaLeBoxDiaBoxMRP.validSequent_iff_modelsGRelLe_explicit F p
/-- Kripke correspondence $\Diamond p \le \Box\Diamond\Box p \iff R_{\Diamondblack} \circ
R_\Diamond \subseteq R_\Diamond \star R_\Box \star \Delta$. -/
theorem validSequent_dia_le_box_dia_box_iff_modelsKRelLe {W P : Type*} (X : KripkeLFrame W)
    (p : P) : X.ValidSequent (.dia (.var p)) (.box (.dia (.box (.var p)))) ↔
      X.ModelsKRelLe (.comp .relBlackDia .relDia)
        (.star .relDia (.star .relBox .delta)) := by
  exact diaLeBoxDiaBoxMRP.validSequent_iff_modelsKRelLe_explicit X p
/-- $R_{\Diamondblack} \;;_\Diamond\; R_\Diamond \subseteq R_\Diamond \ast R_\Box \ast D$ shifts
$R_{\Diamondblack} \circ R_\Diamond \subseteq R_\Diamond \star R_\Box \star \Delta$. -/
theorem isShifting_dia_le_box_dia_box.{u} :
    IsShifting.{u} (.compDia .relBlackDia .relDia) (.compAst .relDia (.compAst .relBox .d))
      (.comp .relBlackDia .relDia) (.star .relDia (.star .relBox .delta)) := by
  exact diaLeBoxDiaBoxMRP.isShifting_correspondent_explicit

end Papers.arxiv_2403_14026
