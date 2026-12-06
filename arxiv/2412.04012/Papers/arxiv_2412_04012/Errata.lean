module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "On Explicit Solutions to
   Fixed-Point Equations in Propositional Dynamic Logic", arXiv:2412.04012 (v1),
   https://arxiv.org/abs/2412.04012. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04012.MainResults

/-!
# Counterexamples for Compiled Source Discrepancies (`README.md#formalization-notes`)

This module provides compiling, standard-Lean-axioms counterexample theorems on genuine
non-empty Kripke models (`Model`) for each compiled discrepancy logged in
`README.md#formalization-notes` for Tim S. Lyon,
*On Explicit Solutions to Fixed-Point Equations in Propositional Dynamic Logic*
(`arXiv:2412.04012v1`).

## Main declarations

- `erratum1_iffLit_top_bot_valid`: Under the literal definition `φ ≡ ψ := (ψ → φ) ∧ (ψ → φ)`
  (`body-logical-prelims.tex:13`), `⊨ ⊤ ≡_lit ⊥` holds even though `⊤` and `⊥` are not
  semantically equivalent.
- `erratum2_E10_not_valid`: The literal Figure 1 item E10 (`⟨⊥?⟩φ ≡ φ`,
  `body-logical-prelims.tex:85`) is not valid even for variable-free `φ = ⊤ ∈ L_PDL`.
- `erratum3_lambda3Lit_eq3_not_solution`, `erratum3_lambda4Lit_eq3_not_solution`,
  `erratum3_lambda3Lit_preNeg_not_solution`, `erratum3_lambda4Lit_preNeg_not_solution`:
  The literal printed formulae `λ₃` and `λ₄` (`body-eq-solutions.tex:46,48`) fail to solve
  their fixed-point equations under both the Equation (3) coordinate reading and the
  pre-negation coordinate reading, even for variable-free side formulae in `L_PDL`.
- `erratum4_E7_not_valid_with_var`, `erratum4_iffSyn_no_solution_with_extra_var`,
  `erratum4_lambda1_not_solution_with_extra_var`,
  `erratum4_lambda2_not_solution_with_extra_var`: Because `ȳ := y` fixes every variable
  (`body-logical-prelims.tex:13`), E7, the syntactic biconditional `iffSyn`, and literal
  `λ₁`/`λ₂` fail when a second variable `y ≠ x` occurs in side formulae of `L_x`.
- `nonvacuity_errata_countable`: Simultaneous inhabitation of the paper's standing hypotheses
  on countable `Prop`, `Var`, `Prog` (`ℕ`).
-/

public section

namespace Papers.arxiv_2412_04012

universe u v w t

variable {PropAtom : Type u} {Var : Type v} {AtomProg : Type w}

/-- Canonical 1-world Kripke model in universe `t` with reflexive atomic relations and empty
valuation (for proving invalidity at any universe level `t`). -/
private def oneWorldReflModel : Model PropAtom Var AtomProg PUnit.{t + 1} where
  nonempty := ⟨PUnit.unit⟩
  rel := fun _ _ _ => True
  val := fun _ => ∅

private theorem sat_negNNF_bot (p₀ : PropAtom) :
    (Formula.bot p₀ : Formula PropAtom Var AtomProg).negNNF.Sat
      oneWorldReflModel.{u, v, w, t} PUnit.unit := by
  rw [Formula.sat_negNNF_iff_of_isPDL oneWorldReflModel (.bot p₀) (by simp)]
  simp

/-! ### Erratum 1: Literal biconditional definition (`body-logical-prelims.tex:13`) -/

/-- Under the literal definition `φ ≡ ψ := (ψ → φ) ∧ (ψ → φ)` (`body-logical-prelims.tex:13`),
`⊤ ≡_lit ⊥` is valid even though `⊤` and `⊥` are not semantically equivalent. -/
theorem erratum1_iffLit_top_bot_valid (p₀ : PropAtom) :
    ((Formula.top p₀ : Formula PropAtom Var AtomProg).iffLit (.bot p₀)).Valid.{u, v, w, t} ∧
      ¬ Formula.SemEquiv.{u, v, w, t}
        (Formula.top p₀ : Formula PropAtom Var AtomProg) (.bot p₀) := by
  constructor
  · rw [Formula.valid_def]
    intro W M w
    simp
  · intro h
    have hw := (Formula.semEquiv_def _ _).mp h PUnit.{t + 1} oneWorldReflModel PUnit.unit
    simp at hw

/-! ### Erratum 2: Figure 1, E10 (`body-logical-prelims.tex:85`) -/

/-- Literal Figure 1 equivalence E10 (`⟨⊥?⟩φ ≡ φ`, `body-logical-prelims.tex:85`) fails for
the variable-free formula `φ = ⊤ ∈ L_PDL` on any non-empty Kripke model. -/
theorem erratum2_E10_not_valid (p₀ : PropAtom) :
    (Formula.top p₀ : Formula PropAtom Var AtomProg).IsPDL ∧
      ¬ Formula.SemEquiv.{u, v, w, t}
        (.dia (.test (.bot p₀)) (.top p₀ : Formula PropAtom Var AtomProg)) (.top p₀) ∧
      ¬ (((Formula.dia (.test (.bot p₀))
            (.top p₀ : Formula PropAtom Var AtomProg)).iffSyn (.top p₀))).Valid.{u, v, w, t} := by
  have hnotSem : ¬ Formula.SemEquiv.{u, v, w, t}
      (.dia (.test (.bot p₀)) (.top p₀ : Formula PropAtom Var AtomProg)) (.top p₀) := by
    intro h
    have hw := (Formula.semEquiv_def _ _).mp h PUnit.{t + 1} oneWorldReflModel PUnit.unit
    simp at hw
  refine ⟨by simp, hnotSem, ?_⟩
  intro hval
  exact hnotSem
    ((Formula.valid_iffSyn_iff_semEquiv_of_isPDL (by simp) (by simp)).mp hval)

/-! ### Erratum 3: Literal `λ₃` and `λ₄` (`body-eq-solutions.tex:46,48`) -/

/-- Under the Equation (3) coordinate reading (`body-eq-solutions.tex:32,46`), literal `λ₃`
with `φ̄₁?` fails to solve `x ≡ ⊥ ∧ (⊤ ∨ x)` in `Σ_0^x` (all side formulae in `L_PDL`). -/
theorem erratum3_lambda3Lit_eq3_not_solution (p₀ : PropAtom) (x : Var) :
    let φ : Formula PropAtom Var AtomProg := sigmaEvenForm (.bot p₀) (.top p₀) [] (.var x)
    φ ∈ SigmaLevel x 0 ∧ φ.vars ⊆ {x} ∧
      ¬ IsSolution.{u, v, w, t} x φ (lambda3Lit (.bot p₀) (.top p₀) []) := by
  dsimp only
  have hmem : sigmaEvenForm (.bot p₀ : Formula PropAtom Var AtomProg) (.top p₀) [] (.var x) ∈
      SigmaLevel x 0 := by
    rw [mem_sigmaLevel_iff]
    refine ⟨((Formula.bot p₀).negNNF).or (((Formula.top p₀).negNNF).and (.var x)), ?_, ?_⟩
    · rw [mem_piLevel_zero]
      exact ⟨(Formula.bot p₀).negNNF, (Formula.top p₀).negNNF, by simp, by simp, rfl⟩
    · simp [sigmaEvenForm_def]
  have hvars : (sigmaEvenForm (.bot p₀ : Formula PropAtom Var AtomProg) (.top p₀) []
      (.var x)).vars ⊆ {x} := by
    simp [sigmaEvenForm_def]
  refine ⟨hmem, hvars, ?_⟩
  intro hsol
  have hsem := ((isSolution_def _ _ _).mp hsol).2
  have hw := (Formula.semEquiv_def _ _).mp hsem PUnit.{t + 1} oneWorldReflModel PUnit.unit
  have hL : (lambda3Lit (.bot p₀ : Formula PropAtom Var AtomProg) (.top p₀) []).Sat
      oneWorldReflModel PUnit.unit := by
    rw [lambda3Lit_def, diaChainSolution_def]
    simp only [List.map_nil, Program.compChainLeft_nil, diaPrefixDisj_nil, Formula.sat_dia,
      Program.rel_star, Program.rel_test, Formula.sat_top]
    exact ⟨PUnit.unit, Relation.ReflTransGen.refl, PUnit.unit,
      ⟨trivial, sat_negNNF_bot p₀⟩, trivial⟩
  have hR := hw.mp hL
  rw [subst_sigmaEvenForm (by simp) (by simp) [] (by simp)] at hR
  simp [sigmaEvenForm_def] at hR

/-- Under the Equation (3) coordinate reading (`body-eq-solutions.tex:32,48`), literal `λ₄`
with `φ̄₁?` fails to solve `x ≡ ⟨a⟩(⊥ ∧ (⊤ ∨ x))` in `Σ_1^x` (all side formulae in `L_PDL`). -/
theorem erratum3_lambda4Lit_eq3_not_solution (p₀ : PropAtom) (x : Var) (a : AtomProg) :
    let φ : Formula PropAtom Var AtomProg :=
      sigmaOddForm [(.atom a, .bot p₀, .top p₀)] (.var x)
    φ ∈ SigmaLevel x 1 ∧ φ.vars ⊆ {x} ∧
      ¬ IsSolution.{u, v, w, t} x φ (lambda4Lit (.atom a) (.bot p₀) (.top p₀) []) := by
  dsimp only
  have hmem : sigmaOddForm [(.atom a, (.bot p₀ : Formula PropAtom Var AtomProg), .top p₀)]
      (.var x) ∈ SigmaLevel x 1 := by
    rw [mem_sigmaLevel_iff]
    refine ⟨.box (.atom a) (((Formula.bot p₀).negNNF).or (((Formula.top p₀).negNNF).and (.var x))),
      ?_, ?_⟩
    · change _ ∈ PiLevel x (2 * 0 + 1)
      rw [mem_piLevel_two_mul_add_one]
      refine ⟨.atom a, _, by simp, ?_, rfl⟩
      rw [mem_piLevel_zero]
      exact ⟨(Formula.bot p₀).negNNF, (Formula.top p₀).negNNF, by simp, by simp, rfl⟩
    · simp
  have hvars : (sigmaOddForm [(.atom a, (.bot p₀ : Formula PropAtom Var AtomProg), .top p₀)]
      (.var x)).vars ⊆ {x} := by
    simp
  refine ⟨hmem, hvars, ?_⟩
  intro hsol
  have hsem := ((isSolution_def _ _ _).mp hsol).2
  have hw := (Formula.semEquiv_def _ _).mp hsem PUnit.{t + 1} oneWorldReflModel PUnit.unit
  have hL : (lambda4Lit (.atom a) (.bot p₀ : Formula PropAtom Var AtomProg) (.top p₀) []).Sat
      oneWorldReflModel PUnit.unit := by
    rw [lambda4Lit_def, diaChainSolution_def]
    simp only [List.map_nil, Program.compChainLeft_nil, diaPrefixDisj_nil, Formula.sat_dia,
      Program.rel_star, Program.rel_comp, Program.rel_atom, Program.rel_test, Formula.sat_top]
    exact ⟨PUnit.unit, Relation.ReflTransGen.refl, PUnit.unit,
      ⟨PUnit.unit, trivial, trivial, sat_negNNF_bot p₀⟩, trivial⟩
  have hR := hw.mp hL
  rw [subst_sigmaOddForm [(.atom a, .bot p₀, .top p₀)] (by simp)] at hR
  simp at hR

/-- Under the pre-negation coordinate reading (taking `φ ∈ Π_0^x` and dualizing to `φ̄ ∈ Σ_0^x`),
literal `λ₃` with unnegated `ψ₁` fails for `φ(x) = ⊥ ∨ (⊥ ∧ x) ∈ Π_0^x`. -/
theorem erratum3_lambda3Lit_preNeg_not_solution (p₀ : PropAtom) (x : Var) :
    let φ : Formula PropAtom Var AtomProg := piEvenForm (.bot p₀) (.bot p₀) [] (.var x)
    φ ∈ PiLevel x 0 ∧ φ.negNNF ∈ SigmaLevel x 0 ∧
      ¬ IsSolution.{u, v, w, t} x φ.negNNF (lambda3Lit (.bot p₀) (.bot p₀) []) := by
  dsimp only
  have hpi : piEvenForm (.bot p₀ : Formula PropAtom Var AtomProg) (.bot p₀) [] (.var x) ∈
      PiLevel x 0 := by
    rw [mem_piLevel_zero]
    exact ⟨.bot p₀, .bot p₀, by simp, by simp, by simp [piEvenForm_def]⟩
  have hsig : (piEvenForm (.bot p₀ : Formula PropAtom Var AtomProg) (.bot p₀) []
      (.var x)).negNNF ∈ SigmaLevel x 0 :=
    (mem_sigmaLevel_iff x 0 _).mpr ⟨_, hpi, rfl⟩
  refine ⟨hpi, hsig, ?_⟩
  intro hsol
  have hsem := ((isSolution_def _ _ _).mp hsol).2
  have hw := (Formula.semEquiv_def _ _).mp hsem PUnit.{t + 1} oneWorldReflModel PUnit.unit
  have hR : ((piEvenForm (.bot p₀ : Formula PropAtom Var AtomProg) (.bot p₀) []
      (.var x)).negNNF.subst x (lambda3Lit (.bot p₀) (.bot p₀) [])).Sat
      oneWorldReflModel PUnit.unit := by
    rw [negNNF_piEvenForm, Formula.negNNF_var, List.map_nil,
      subst_sigmaEvenForm (by simp) (by simp) [] (by simp), sigmaEvenForm_def]
    simp only [Formula.sat_and, Formula.sat_or]
    exact ⟨sat_negNNF_bot p₀, Or.inl (sat_negNNF_bot p₀)⟩
  have hL := hw.mpr hR
  rw [lambda3Lit_def, diaChainSolution_def] at hL
  simp at hL

/-- Under the pre-negation coordinate reading (taking `φ ∈ Π_1^x` and dualizing to `φ̄ ∈ Σ_1^x`),
literal `λ₄` with unnegated `ψ₁` fails for `φ(x) = [a](⊥ ∨ (⊥ ∧ x)) ∈ Π_1^x`. -/
theorem erratum3_lambda4Lit_preNeg_not_solution (p₀ : PropAtom) (x : Var) (a : AtomProg) :
    let φ : Formula PropAtom Var AtomProg :=
      piOddForm [(.atom a, .bot p₀, .bot p₀)] (.var x)
    φ ∈ PiLevel x 1 ∧ φ.negNNF ∈ SigmaLevel x 1 ∧
      ¬ IsSolution.{u, v, w, t} x φ.negNNF (lambda4Lit (.atom a) (.bot p₀) (.bot p₀) []) := by
  dsimp only
  have hpi : piOddForm [(.atom a, (.bot p₀ : Formula PropAtom Var AtomProg), .bot p₀)]
      (.var x) ∈ PiLevel x 1 := by
    change _ ∈ PiLevel x (2 * 0 + 1)
    rw [mem_piLevel_two_mul_add_one]
    refine ⟨.atom a, (Formula.bot p₀).or ((Formula.bot p₀).and (.var x)), by simp, ?_, by simp⟩
    rw [mem_piLevel_zero]
    exact ⟨.bot p₀, .bot p₀, by simp, by simp, rfl⟩
  have hsig : (piOddForm [(.atom a, (.bot p₀ : Formula PropAtom Var AtomProg), .bot p₀)]
      (.var x)).negNNF ∈ SigmaLevel x 1 :=
    (mem_sigmaLevel_iff x 1 _).mpr ⟨_, hpi, rfl⟩
  refine ⟨hpi, hsig, ?_⟩
  intro hsol
  have hsem := ((isSolution_def _ _ _).mp hsol).2
  have hw := (Formula.semEquiv_def _ _).mp hsem PUnit.{t + 1} oneWorldReflModel PUnit.unit
  have hR : ((piOddForm [(.atom a, (.bot p₀ : Formula PropAtom Var AtomProg), .bot p₀)]
      (.var x)).negNNF.subst x (lambda4Lit (.atom a) (.bot p₀) (.bot p₀) [])).Sat
      oneWorldReflModel PUnit.unit := by
    rw [negNNF_piOddForm, Formula.negNNF_var, List.map_cons, List.map_nil,
      subst_sigmaOddForm _ (by simp)]
    simp only [sigmaOddForm_cons, Formula.sat_dia, Program.rel_atom, Formula.sat_and,
      Formula.sat_or]
    exact ⟨PUnit.unit, trivial, sat_negNNF_bot p₀, Or.inl (sat_negNNF_bot p₀)⟩
  have hL := hw.mpr hR
  rw [lambda4Lit_def, diaChainSolution_def] at hL
  simp at hL

/-! ### Erratum 4: Extra variables `y ≠ x` under `ȳ := y` -/

/-- Because `ȳ := y` (`body-logical-prelims.tex:13`), E7 (`φ ∨ ψ ≡ [φ̄?]ψ`,
`body-logical-prelims.tex:79`) fails when `φ` is a variable `y ∈ Var`. -/
theorem erratum4_E7_not_valid_with_var (p₀ : PropAtom) (y : Var) :
    ¬ Formula.SemEquiv.{u, v, w, t}
      ((Formula.var y : Formula PropAtom Var AtomProg).or (.bot p₀))
      (.box (.test (Formula.var y).negNNF) (.bot p₀)) := by
  intro h
  have hw := (Formula.semEquiv_def _ _).mp h PUnit.{t + 1} oneWorldReflModel PUnit.unit
  have hR : (Formula.box (.test (Formula.var y).negNNF)
      (.bot p₀ : Formula PropAtom Var AtomProg)).Sat oneWorldReflModel PUnit.unit := by
    simp [oneWorldReflModel]
  have hL := hw.mpr hR
  simp [oneWorldReflModel] at hL

/-- Because `ȳ := y` (`body-logical-prelims.tex:13`), for distinct variables `y ≠ x` the
formula `φ(x) = y ∨ (y ∧ x)` lies in `Π_0^x`, yet NO formula `ψ ∈ L_x` satisfies the
repaired syntactic biconditional `iffSyn ψ (φ(ψ))`! -/
theorem erratum4_iffSyn_no_solution_with_extra_var {x y : Var} (hxy : y ≠ x) :
    let φ : Formula PropAtom Var AtomProg := (Formula.var y).or ((Formula.var y).and (.var x))
    φ ∈ PiLevel x 0 ∧
      ∀ ψ : Formula PropAtom Var AtomProg, ¬ IsSynSolution.{u, v, w, t} x φ ψ := by
  dsimp only
  have hmem : (Formula.var y : Formula PropAtom Var AtomProg).or
      ((Formula.var y).and (.var x)) ∈ PiLevel x 0 := by
    rw [mem_piLevel_zero]
    exact ⟨.var y, .var y, by simp [Formula.isXFree_def, hxy.symm],
      by simp [Formula.isXFree_def, hxy.symm], rfl⟩
  refine ⟨hmem, ?_⟩
  intro ψ hsol
  have hval := ((isSynSolution_def _ _ _).mp hsol).2
  have hw := (Formula.valid_def _).mp hval PUnit.{t + 1} oneWorldReflModel PUnit.unit
  simp only [Formula.sat_iffSyn, Formula.subst_or, Formula.subst_and,
    Formula.subst_var_of_ne hxy, Formula.subst_var_self, Formula.sat_or, Formula.sat_and,
    Formula.sat_var, Formula.negNNF_or, Formula.negNNF_and, Formula.negNNF_var,
    oneWorldReflModel, Set.mem_empty_iff_false, false_or, false_and, or_false] at hw
  exact Formula.not_sat_and_negNNF_of_valVar_empty oneWorldReflModel (fun _ => rfl) ψ PUnit.unit
    ⟨hw.2, hw.1⟩

/-- Under semantic equivalence, the literal formula `λ₁` (`body-eq-solutions.tex:40`, using
`φ̄₁?`) fails for `φ(x) = y ∨ (⊥ ∧ x) ∈ Π_0^x` when `y ≠ x`: at a world with `w ∉ V(y)`, `λ₁`
holds vacuously whereas `φ(λ₁)` is false. -/
theorem erratum4_lambda1_not_solution_with_extra_var (p₀ : PropAtom) {x y : Var}
    (hxy : y ≠ x) :
    let φ : Formula PropAtom Var AtomProg := piEvenForm (.var y) (.bot p₀) [] (.var x)
    φ ∈ PiLevel x 0 ∧ ¬ IsSolution.{u, v, w, t} x φ (lambda1 (.var y) (.bot p₀) []) := by
  dsimp only
  have hmem : piEvenForm (.var y : Formula PropAtom Var AtomProg) (.bot p₀) [] (.var x) ∈
      PiLevel x 0 := by
    rw [mem_piLevel_zero]
    exact ⟨.var y, .bot p₀, by simp [Formula.isXFree_def, hxy.symm], by simp,
      by simp [piEvenForm_def]⟩
  refine ⟨hmem, ?_⟩
  intro hsol
  have hsem := ((isSolution_def _ _ _).mp hsol).2
  have hw := (Formula.semEquiv_def _ _).mp hsem PUnit.{t + 1} oneWorldReflModel PUnit.unit
  have hL : (lambda1 (.var y : Formula PropAtom Var AtomProg) (.bot p₀) []).Sat
      oneWorldReflModel PUnit.unit := by
    rw [lambda1_def, boxChainSolution_def]
    simp [oneWorldReflModel]
  have hR := hw.mp hL
  rw [subst_piEvenForm (by simp [Formula.isXFree_def, hxy.symm]) (by simp) [] (by simp)] at hR
  simp [piEvenForm_def, oneWorldReflModel] at hR

/-- Under semantic equivalence, the literal formula `λ₂` (`body-eq-solutions.tex:42`) fails for
`φ(x) = [a](y ∨ (⊥ ∧ x)) ∈ Π_1^x` when `y ≠ x`: on the 1-world reflexive model with `V(y) = ∅`,
`λ₂` holds vacuously whereas `φ(λ₂)` is false. -/
theorem erratum4_lambda2_not_solution_with_extra_var (p₀ : PropAtom) {x y : Var} (hxy : y ≠ x)
    (a : AtomProg) :
    let φ : Formula PropAtom Var AtomProg :=
      piOddForm [(.atom a, .var y, .bot p₀)] (.var x)
    φ ∈ PiLevel x 1 ∧ ¬ IsSolution.{u, v, w, t} x φ (lambda2 (.atom a) (.var y) (.bot p₀) []) := by
  dsimp only
  have hmem : piOddForm [(.atom a, (.var y : Formula PropAtom Var AtomProg), .bot p₀)] (.var x) ∈
      PiLevel x 1 := by
    change _ ∈ PiLevel x (2 * 0 + 1)
    rw [mem_piLevel_two_mul_add_one]
    refine ⟨.atom a, (Formula.var y).or ((Formula.bot p₀).and (.var x)), by simp, ?_, by simp⟩
    rw [mem_piLevel_zero]
    exact ⟨.var y, .bot p₀, by simp [Formula.isXFree_def, hxy.symm], by simp, rfl⟩
  refine ⟨hmem, ?_⟩
  intro hsol
  have hsem := ((isSolution_def _ _ _).mp hsol).2
  have hw := (Formula.semEquiv_def _ _).mp hsem PUnit.{t + 1} oneWorldReflModel PUnit.unit
  have hL : (lambda2 (.atom a) (.var y : Formula PropAtom Var AtomProg) (.bot p₀) []).Sat
      oneWorldReflModel PUnit.unit := by
    rw [lambda2_def, boxChainSolution_def]
    simp [oneWorldReflModel]
  have hR := hw.mp hL
  rw [subst_piOddForm _ (by simp [Formula.isXFree_def, hxy.symm])] at hR
  simp [oneWorldReflModel] at hR

/-- Concrete inhabitation of the paper's standing hypotheses (countable `Prop`, `Var`, `Prog`
modeled by `ℕ`) showing all four errata counterexamples apply simultaneously. -/
theorem nonvacuity_errata_countable :
    let p₀ : ℕ := 0
    let x : ℕ := 0
    let y : ℕ := 1
    let a : ℕ := 0
    y ≠ x ∧
      ((Formula.top p₀ : Formula ℕ ℕ ℕ).iffLit (.bot p₀)).Valid.{0, 0, 0, 0} ∧
      ¬ Formula.SemEquiv.{0, 0, 0, 0}
        (.dia (.test (.bot p₀)) (.top p₀ : Formula ℕ ℕ ℕ)) (.top p₀) ∧
      ¬ IsSolution.{0, 0, 0, 0} x
        (sigmaOddForm [(.atom a, .bot p₀, .top p₀)] (.var x))
        (lambda4Lit (.atom a) (.bot p₀) (.top p₀) []) ∧
      (∀ ψ : Formula ℕ ℕ ℕ,
        ¬ IsSynSolution.{0, 0, 0, 0} x ((Formula.var y).or ((Formula.var y).and (.var x))) ψ) :=
  ⟨by decide,
    (erratum1_iffLit_top_bot_valid 0).1,
    (erratum2_E10_not_valid 0).2.1,
    (erratum3_lambda4Lit_eq3_not_solution 0 0 0).2.2,
    (erratum4_iffSyn_no_solution_with_extra_var (by decide : (1 : ℕ) ≠ 0)).2⟩

end Papers.arxiv_2412_04012

end
