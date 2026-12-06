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

public import Papers.arxiv_2412_04012.Solutions
import Mathlib.Data.Fin.Basic

/-!
# Main Results: Theorem 1 and the Worked Example (Section 3)

This module proves Theorem 1 (`thm:fixed-point-solution`, `body-eq-solutions.tex`, lines 53--76)
and verifies every step of the worked Example (`body-eq-solutions.tex`, lines 79--93) of
Tim S. Lyon, *On Explicit Solutions to Fixed-Point Equations in Propositional Dynamic Logic*
(`arXiv:2412.04012v1`).

## Main declarations

- `lambda1_isSolution_piEven`, `lambda2_isSolution_piOdd`, `lambda1True_isSolution_piEven`,
  `lambda2True_isSolution_piOdd`, `lambda3Repaired_isSolution_sigmaEven`,
  `lambda4Repaired_isSolution_sigmaOdd`: Explicit witness verification for all four families.
- `fixed_point_solution_pdl`: Theorem 1 on variable-free side formulae (`Var(φ) ⊆ {x}`),
  giving explicit `L_PDL` solutions under both semantic equivalence and the repaired syntactic
  biconditional `iffSyn`.
- `fixed_point_solution_general`: Theorem 1 on the full hierarchy `Π^x ∪ Σ^x` with arbitrary
  extra variables `y ≠ x`, giving explicit `L_x` solutions under semantic equivalence and
  the true-negation biconditional `iffTrue`.
- `examplePhi`, `exampleLambda1`, `example_bot_or_mem_piLevel_two`, `example_semEquiv_bot_or`,
  `example_lambda1_isSolution`, `example_lambda1_isSynSolution`: Step-by-step formalization
  of the worked Example (`body-eq-solutions.tex`, lines 79--93).
- `nonvacuity_example_three_world`: Non-degenerate 3-world Kripke model demonstrating
  joint non-vacuity and two-step recursive evaluation.
-/

public section

namespace Papers.arxiv_2412_04012

universe u v w t

variable {PropAtom : Type u} {Var : Type v} {AtomProg : Type w}

/-! ### Explicit verification of all four solution families -/

/-- Explicit solution theorem for `λ₁` on `Π_{2n}^x` with variable-free side formulae. -/
theorem lambda1_isSolution_piEven {x : Var} {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hφ₁ : φ₁.IsPDL) (hψ₁ : ψ₁.IsPDL)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.1.IsPDL ∧ l.2.1.IsPDL ∧ l.2.2.IsPDL) :
    (lambda1 φ₁ ψ₁ rest).IsPDL ∧
      IsSolution.{u, v, w, t} x (piEvenForm φ₁ ψ₁ rest (.var x)) (lambda1 φ₁ ψ₁ rest) := by
  have hPDL : (lambda1 φ₁ ψ₁ rest).IsPDL := by
    rw [lambda1_def]
    refine isPDL_boxChainSolution (by simp [hφ₁]) hψ₁ ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
    have hm := hrest l hl
    exact ⟨by simp [hm.1, hm.2.1], hm.2.2⟩
  refine ⟨hPDL, (isSolution_def _ _ _).mpr ⟨hPDL.isXFree x, ?_⟩⟩
  rw [subst_piEvenForm (hφ₁.isXFree x) (hψ₁.isXFree x) rest
    (fun l hl => ⟨(hrest l hl).1.isXFree x, (hrest l hl).2.1.isXFree x,
      (hrest l hl).2.2.isXFree x⟩)]
  rw [lambda1_def]
  exact (semEquiv_boxChainSolution (.test φ₁.negNNF) ψ₁ _).trans
    (semEquiv_piEvenForm_boxDiaChain_of_isPDL hφ₁ rest (fun l hl => (hrest l hl).2.1) _).symm

/-- Explicit solution theorem for `λ₂` on `Π_{2n+1}^x` with variable-free side formulae
(the case explicitly proved in `body-eq-solutions.tex`, lines 58--75). -/
theorem lambda2_isSolution_piOdd {x : Var} {α₁ : Program PropAtom Var AtomProg}
    {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hα₁ : α₁.IsPDL) (hφ₁ : φ₁.IsPDL) (hψ₁ : ψ₁.IsPDL)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.1.IsPDL ∧ l.2.1.IsPDL ∧ l.2.2.IsPDL) :
    (lambda2 α₁ φ₁ ψ₁ rest).IsPDL ∧
      IsSolution.{u, v, w, t} x
        (piOddForm ((α₁, φ₁, ψ₁) :: rest) (.var x)) (lambda2 α₁ φ₁ ψ₁ rest) := by
  have hPDL : (lambda2 α₁ φ₁ ψ₁ rest).IsPDL := by
    rw [lambda2_def]
    refine isPDL_boxChainSolution (by simp [hα₁, hφ₁]) hψ₁ ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
    have hm := hrest l hl
    exact ⟨by simp [hm.1, hm.2.1], hm.2.2⟩
  refine ⟨hPDL, (isSolution_def _ _ _).mpr ⟨hPDL.isXFree x, ?_⟩⟩
  have hAllX : ∀ l ∈ (α₁, φ₁, ψ₁) :: rest,
      l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x :=
    List.forall_mem_cons.mpr ⟨⟨hα₁.isXFree x, hφ₁.isXFree x, hψ₁.isXFree x⟩,
      fun l hl => ⟨(hrest l hl).1.isXFree x, (hrest l hl).2.1.isXFree x,
        (hrest l hl).2.2.isXFree x⟩⟩
  have hAllPhi : ∀ l ∈ (α₁, φ₁, ψ₁) :: rest, l.2.1.IsPDL :=
    List.forall_mem_cons.mpr ⟨hφ₁, fun l hl => (hrest l hl).2.1⟩
  rw [subst_piOddForm ((α₁, φ₁, ψ₁) :: rest) hAllX, lambda2_def]
  exact (semEquiv_boxChainSolution (α₁.comp (.test φ₁.negNNF)) ψ₁ _).trans
    (semEquiv_piOddForm_boxDiaChain_of_isPDL ((α₁, φ₁, ψ₁) :: rest) hAllPhi _).symm

/-- Explicit solution theorem for `lambda1True` on arbitrary `L_x` formulae in `Π_{2n}^x`. -/
theorem lambda1True_isSolution_piEven (p₀ : PropAtom) {x : Var}
    {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hφ₁ : φ₁.IsXFree x) (hψ₁ : ψ₁.IsXFree x)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x) :
    IsSolution.{u, v, w, t} x (piEvenForm φ₁ ψ₁ rest (.var x)) (lambda1True p₀ φ₁ ψ₁ rest) := by
  rw [isSolution_def, lambda1True_def]
  refine ⟨?_, ?_⟩
  · refine isXFree_boxChainSolution (by simp [hφ₁]) hψ₁ ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
    have hm := hrest l hl
    exact ⟨by simp [hm.1, hm.2.1], hm.2.2⟩
  · rw [subst_piEvenForm hφ₁ hψ₁ rest hrest]
    exact (semEquiv_boxChainSolution (.test (φ₁.trueNeg p₀)) ψ₁ _).trans
      (semEquiv_piEvenForm_boxDiaChain_trueNeg p₀ φ₁ ψ₁ rest _).symm

/-- Explicit solution theorem for `lambda2True` on arbitrary `L_x` formulae in `Π_{2n+1}^x`. -/
theorem lambda2True_isSolution_piOdd (p₀ : PropAtom) {x : Var}
    {α₁ : Program PropAtom Var AtomProg} {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hα₁ : α₁.IsXFree x) (hφ₁ : φ₁.IsXFree x) (hψ₁ : ψ₁.IsXFree x)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x) :
    IsSolution.{u, v, w, t} x
      (piOddForm ((α₁, φ₁, ψ₁) :: rest) (.var x)) (lambda2True p₀ α₁ φ₁ ψ₁ rest) := by
  rw [isSolution_def, lambda2True_def]
  refine ⟨?_, ?_⟩
  · refine isXFree_boxChainSolution (by simp [hα₁, hφ₁]) hψ₁ ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
    have hm := hrest l hl
    exact ⟨by simp [hm.1, hm.2.1], hm.2.2⟩
  · have hAllX : ∀ l ∈ (α₁, φ₁, ψ₁) :: rest,
        l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x :=
      List.forall_mem_cons.mpr ⟨⟨hα₁, hφ₁, hψ₁⟩, hrest⟩
    rw [subst_piOddForm ((α₁, φ₁, ψ₁) :: rest) hAllX]
    exact (semEquiv_boxChainSolution (α₁.comp (.test (φ₁.trueNeg p₀))) ψ₁ _).trans
      (semEquiv_piOddForm_boxDiaChain_trueNeg p₀ ((α₁, φ₁, ψ₁) :: rest) _).symm

/-- Explicit solution theorem for `lambda3Repaired` on arbitrary `L_x` formulae in `Σ_{2n}^x`. -/
theorem lambda3Repaired_isSolution_sigmaEven {x : Var}
    {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hφ₁ : φ₁.IsXFree x) (hψ₁ : ψ₁.IsXFree x)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x) :
    IsSolution.{u, v, w, t} x (sigmaEvenForm φ₁ ψ₁ rest (.var x))
      (lambda3Repaired φ₁ ψ₁ rest) := by
  rw [isSolution_def, lambda3Repaired_def]
  refine ⟨?_, ?_⟩
  · refine isXFree_diaChainSolution (by simp [hφ₁]) hψ₁ ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
    have hm := hrest l hl
    exact ⟨by simp [hm.1, hm.2.1], hm.2.2⟩
  · rw [subst_sigmaEvenForm hφ₁ hψ₁ rest hrest]
    exact (semEquiv_diaChainSolution (.test φ₁) ψ₁ _).trans
      (semEquiv_sigmaEvenForm_diaOrChain φ₁ ψ₁ rest _).symm

/-- Explicit solution theorem for `lambda4Repaired` on arbitrary `L_x` formulae in `Σ_{2n+1}^x`. -/
theorem lambda4Repaired_isSolution_sigmaOdd {x : Var}
    {α₁ : Program PropAtom Var AtomProg} {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hα₁ : α₁.IsXFree x) (hφ₁ : φ₁.IsXFree x) (hψ₁ : ψ₁.IsXFree x)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x) :
    IsSolution.{u, v, w, t} x
      (sigmaOddForm ((α₁, φ₁, ψ₁) :: rest) (.var x)) (lambda4Repaired α₁ φ₁ ψ₁ rest) := by
  rw [isSolution_def, lambda4Repaired_def]
  refine ⟨?_, ?_⟩
  · refine isXFree_diaChainSolution (by simp [hα₁, hφ₁]) hψ₁ ?_
    intro p hp
    rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
    have hm := hrest l hl
    exact ⟨by simp [hm.1, hm.2.1], hm.2.2⟩
  · have hAllX : ∀ l ∈ (α₁, φ₁, ψ₁) :: rest,
        l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x :=
      List.forall_mem_cons.mpr ⟨⟨hα₁, hφ₁, hψ₁⟩, hrest⟩
    rw [subst_sigmaOddForm ((α₁, φ₁, ψ₁) :: rest) hAllX]
    exact (semEquiv_diaChainSolution (α₁.comp (.test φ₁)) ψ₁ _).trans
      (semEquiv_sigmaOddForm_diaOrChain ((α₁, φ₁, ψ₁) :: rest) _).symm

/-! ### Theorem 1 (`thm:fixed-point-solution`, `body-eq-solutions.tex`, lines 53--76) -/

private theorem nat_even_or_odd (n : ℕ) : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  by_cases h : n % 2 = 0
  · exact Or.inl ⟨n / 2, by omega⟩
  · exact Or.inr ⟨n / 2, by omega⟩

/-- **Theorem 1 (variable-free side formulae; `thm:fixed-point-solution`,
`body-eq-solutions.tex`, lines 53--56)**: If `φ(x) ∈ Π^x ∪ Σ^x` and `Var(φ) ⊆ {x}` (so all
side formulae lie in `L_PDL`), then `x ≡ φ(x)` has an explicit variable-free solution
`λ ∈ L_PDL` satisfying both semantic equivalence and the repaired syntactic biconditional
`iffSyn`. -/
theorem fixed_point_solution_pdl {x : Var} {φ : Formula PropAtom Var AtomProg}
    (hφ : φ ∈ PiSet x ∪ SigmaSet x) (hvars : φ.vars ⊆ {x}) :
    ∃ ψ : Formula PropAtom Var AtomProg,
      ψ.IsPDL ∧ IsSolution.{u, v, w, t} x φ ψ ∧ IsSynSolution.{u, v, w, t} x φ ψ := by
  rcases hφ with hpi | hsig
  · rw [mem_piSet_iff] at hpi
    rcases hpi with ⟨n, hn⟩
    rcases nat_even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases piLevel_even_decomp x k hn with ⟨φ₁, ψ₁, rest, _, hφ₁, hψ₁, hrest, rfl⟩
      have ⟨hφ₁P, hψ₁P, hrestP⟩ := piEvenForm_components_isPDL hφ₁ hψ₁ rest hrest hvars
      have ⟨hPDL, hsol⟩ := lambda1_isSolution_piEven.{u, v, w, t} (x := x) hφ₁P hψ₁P rest hrestP
      exact ⟨lambda1 φ₁ ψ₁ rest, hPDL, hsol,
        isSynSolution_of_isSolution_of_vars_subset hvars hPDL hsol⟩
    · rcases piLevel_odd_decomp x k hn with ⟨α₁, φ₁, ψ₁, rest, _, hα₁, hφ₁, hψ₁, hrest, rfl⟩
      have hAllX : ∀ l ∈ (α₁, φ₁, ψ₁) :: rest,
          l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x :=
        List.forall_mem_cons.mpr ⟨⟨hα₁, hφ₁, hψ₁⟩, hrest⟩
      have hAllP := piOddForm_components_isPDL ((α₁, φ₁, ψ₁) :: rest) hAllX hvars
      rcases List.forall_mem_cons.mp hAllP with ⟨⟨hα₁P, hφ₁P, hψ₁P⟩, hrestP⟩
      have ⟨hPDL, hsol⟩ :=
        lambda2_isSolution_piOdd.{u, v, w, t} (x := x) hα₁P hφ₁P hψ₁P rest hrestP
      exact ⟨lambda2 α₁ φ₁ ψ₁ rest, hPDL, hsol,
        isSynSolution_of_isSolution_of_vars_subset hvars hPDL hsol⟩
  · rw [mem_sigmaSet_iff] at hsig
    rcases hsig with ⟨ξ, hξ, rfl⟩
    rw [Formula.vars_negNNF] at hvars
    rw [mem_piSet_iff] at hξ
    rcases hξ with ⟨n, hn⟩
    rcases nat_even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases piLevel_even_decomp x k hn with ⟨φ₁, ψ₁, rest, _, hφ₁, hψ₁, hrest, rfl⟩
      have ⟨hφ₁P, hψ₁P, hrestP⟩ := piEvenForm_components_isPDL hφ₁ hψ₁ rest hrest hvars
      let rest' := rest.map fun l => (l.1, l.2.1.negNNF, l.2.2.negNNF)
      have hrest'X : ∀ l ∈ rest', l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x := by
        intro l hl
        rcases List.mem_map.mp hl with ⟨m, hm, rfl⟩
        exact ⟨(hrest m hm).1, by simp [(hrest m hm).2.1], by simp [(hrest m hm).2.2]⟩
      have hPDL : (lambda3Repaired φ₁.negNNF ψ₁.negNNF rest').IsPDL := by
        rw [lambda3Repaired_def]
        refine isPDL_diaChainSolution (by simp [hφ₁P]) (by simp [hψ₁P]) ?_
        intro p hp
        rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
        rcases List.mem_map.mp hl with ⟨m, hm, rfl⟩
        have hmp := hrestP m hm
        exact ⟨by simp [hmp.1, hmp.2.1], by simp [hmp.2.2]⟩
      have hsol : IsSolution.{u, v, w, t} x
          (piEvenForm φ₁ ψ₁ rest (.var x)).negNNF
          (lambda3Repaired φ₁.negNNF ψ₁.negNNF rest') := by
        rw [negNNF_piEvenForm, Formula.negNNF_var]
        exact lambda3Repaired_isSolution_sigmaEven (by simp [hφ₁]) (by simp [hψ₁]) rest' hrest'X
      have hvars' : (piEvenForm φ₁ ψ₁ rest (.var x)).negNNF.vars ⊆ {x} := by
        simpa [Formula.vars_negNNF] using hvars
      exact ⟨lambda3Repaired φ₁.negNNF ψ₁.negNNF rest', hPDL, hsol,
        isSynSolution_of_isSolution_of_vars_subset hvars' hPDL hsol⟩
    · rcases piLevel_odd_decomp x k hn with ⟨α₁, φ₁, ψ₁, rest, _, hα₁, hφ₁, hψ₁, hrest, rfl⟩
      have hAllX : ∀ l ∈ (α₁, φ₁, ψ₁) :: rest,
          l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x :=
        List.forall_mem_cons.mpr ⟨⟨hα₁, hφ₁, hψ₁⟩, hrest⟩
      have hAllP := piOddForm_components_isPDL ((α₁, φ₁, ψ₁) :: rest) hAllX hvars
      rcases List.forall_mem_cons.mp hAllP with ⟨⟨hα₁P, hφ₁P, hψ₁P⟩, hrestP⟩
      let rest' := rest.map fun l => (l.1, l.2.1.negNNF, l.2.2.negNNF)
      have hrest'X : ∀ l ∈ rest', l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x := by
        intro l hl
        rcases List.mem_map.mp hl with ⟨m, hm, rfl⟩
        exact ⟨(hrest m hm).1, by simp [(hrest m hm).2.1], by simp [(hrest m hm).2.2]⟩
      have hPDL : (lambda4Repaired α₁ φ₁.negNNF ψ₁.negNNF rest').IsPDL := by
        rw [lambda4Repaired_def]
        refine isPDL_diaChainSolution (by simp [hα₁P, hφ₁P]) (by simp [hψ₁P]) ?_
        intro p hp
        rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
        rcases List.mem_map.mp hl with ⟨m, hm, rfl⟩
        have hmp := hrestP m hm
        exact ⟨by simp [hmp.1, hmp.2.1], by simp [hmp.2.2]⟩
      have hsol : IsSolution.{u, v, w, t} x
          (piOddForm ((α₁, φ₁, ψ₁) :: rest) (.var x)).negNNF
          (lambda4Repaired α₁ φ₁.negNNF ψ₁.negNNF rest') := by
        rw [negNNF_piOddForm, Formula.negNNF_var]
        exact lambda4Repaired_isSolution_sigmaOdd hα₁ (by simp [hφ₁]) (by simp [hψ₁])
          rest' hrest'X
      have hvars' : (piOddForm ((α₁, φ₁, ψ₁) :: rest) (.var x)).negNNF.vars ⊆ {x} := by
        simpa [Formula.vars_negNNF] using hvars
      exact ⟨lambda4Repaired α₁ φ₁.negNNF ψ₁.negNNF rest', hPDL, hsol,
        isSynSolution_of_isSolution_of_vars_subset hvars' hPDL hsol⟩

/-- **Theorem 1 (general `L_x` with arbitrary extra variables `y ≠ x`; `thm:fixed-point-solution`,
`body-eq-solutions.tex`, lines 53--56)**: For any fixed atom `p₀` and any formula
`φ(x) ∈ Π^x ∪ Σ^x` (without restricting extra variables), `x ≡ φ(x)` has an explicit solution
`λ ∈ L_x` under semantic equivalence and the true-negation biconditional `iffTrue`. -/
theorem fixed_point_solution_general (p₀ : PropAtom) {x : Var}
    {φ : Formula PropAtom Var AtomProg} (hφ : φ ∈ PiSet x ∪ SigmaSet x) :
    ∃ ψ : Formula PropAtom Var AtomProg,
      IsSolution.{u, v, w, t} x φ ψ ∧ IsTrueSynSolution.{u, v, w, t} p₀ x φ ψ := by
  rcases hφ with hpi | hsig
  · rw [mem_piSet_iff] at hpi
    rcases hpi with ⟨n, hn⟩
    rcases nat_even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases piLevel_even_decomp x k hn with ⟨φ₁, ψ₁, rest, _, hφ₁, hψ₁, hrest, rfl⟩
      have hsol := lambda1True_isSolution_piEven.{u, v, w, t} p₀ hφ₁ hψ₁ rest hrest
      exact ⟨lambda1True p₀ φ₁ ψ₁ rest, hsol,
        (isSolution_iff_isTrueSynSolution p₀ x _ _).mp hsol⟩
    · rcases piLevel_odd_decomp x k hn with ⟨α₁, φ₁, ψ₁, rest, _, hα₁, hφ₁, hψ₁, hrest, rfl⟩
      have hsol := lambda2True_isSolution_piOdd.{u, v, w, t} p₀ hα₁ hφ₁ hψ₁ rest hrest
      exact ⟨lambda2True p₀ α₁ φ₁ ψ₁ rest, hsol,
        (isSolution_iff_isTrueSynSolution p₀ x _ _).mp hsol⟩
  · rw [sigmaSet_eq_iUnion, Set.mem_iUnion] at hsig
    rcases hsig with ⟨n, hn⟩
    rcases nat_even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases sigmaLevel_even_decomp x k hn with ⟨φ₁, ψ₁, rest, _, hφ₁, hψ₁, hrest, rfl⟩
      have hsol := lambda3Repaired_isSolution_sigmaEven.{u, v, w, t} hφ₁ hψ₁ rest hrest
      exact ⟨lambda3Repaired φ₁ ψ₁ rest, hsol,
        (isSolution_iff_isTrueSynSolution p₀ x _ _).mp hsol⟩
    · rcases sigmaLevel_odd_decomp x k hn with ⟨α₁, φ₁, ψ₁, rest, _, hα₁, hφ₁, hψ₁, hrest, rfl⟩
      have hsol := lambda4Repaired_isSolution_sigmaOdd.{u, v, w, t} hα₁ hφ₁ hψ₁ rest hrest
      exact ⟨lambda4Repaired α₁ φ₁ ψ₁ rest, hsol,
        (isSolution_iff_isTrueSynSolution p₀ x _ _).mp hsol⟩

/-! ### Worked Example (`body-eq-solutions.tex`, lines 79--93) -/

/-- The formula `φ(x) = p ∧ [a](q ∨ (r ∧ x))` from the worked Example
(`body-eq-solutions.tex`, line 79). -/
def examplePhi (x : Var) (p q r : PropAtom) (a : AtomProg) : Formula PropAtom Var AtomProg :=
  (Formula.posAtom p).and
    (.box (.atom a) ((Formula.posAtom q).or ((Formula.posAtom r).and (.var x))))

/-- The explicit solution `λ₁ = [(⊤? ; a ; q̄?)*]([⊤?]p ∧ [⊤? ; a ; q̄?]r)` from the worked
Example (`body-eq-solutions.tex`, line 82). -/
def exampleLambda1 (p₀ p q r : PropAtom) (a : AtomProg) : Formula PropAtom Var AtomProg :=
  let prog : Program PropAtom Var AtomProg :=
    (Program.test (.top p₀)).comp ((Program.atom a).comp (.test (.negAtom q)))
  .box prog.star ((Formula.box (.test (.top p₀)) (.posAtom p)).and (.box prog (.posAtom r)))

theorem examplePhi_def (x : Var) (p q r : PropAtom) (a : AtomProg) :
    examplePhi x p q r a =
      (Formula.posAtom p).and
        (.box (.atom a) ((Formula.posAtom q).or ((Formula.posAtom r).and (.var x)))) := by rfl

theorem exampleLambda1_def (p₀ p q r : PropAtom) (a : AtomProg) :
    exampleLambda1 (Var := Var) p₀ p q r a =
      let prog : Program PropAtom Var AtomProg :=
        (Program.test (.top p₀)).comp ((Program.atom a).comp (.test (.negAtom q)))
      .box prog.star
        ((Formula.box (.test (.top p₀)) (.posAtom p)).and (.box prog (.posAtom r))) := by rfl

/-- `⊥ ∨ φ(x) ∈ Π_2^x` (`body-eq-solutions.tex`, line 79). -/
theorem example_bot_or_mem_piLevel_two (p₀ : PropAtom) (x : Var) (p q r : PropAtom)
    (a : AtomProg) :
    (Formula.bot p₀).or (examplePhi x p q r a) ∈ PiLevel x 2 := by
  have h0 : (Formula.posAtom q).or ((Formula.posAtom r).and (.var x)) ∈
      (PiLevel x 0 : Set (Formula PropAtom Var AtomProg)) := by
    rw [mem_piLevel_zero]
    exact ⟨.posAtom q, .posAtom r, by simp, by simp, rfl⟩
  have h1 : Formula.box (.atom a) ((Formula.posAtom q).or ((Formula.posAtom r).and (.var x))) ∈
      (PiLevel x (2 * 0 + 1) : Set (Formula PropAtom Var AtomProg)) := by
    rw [mem_piLevel_two_mul_add_one]
    exact ⟨.atom a, _, by simp, h0, rfl⟩
  change (Formula.bot p₀).or (examplePhi x p q r a) ∈ PiLevel x (2 * 0 + 2)
  rw [mem_piLevel_two_mul_add_two]
  exact ⟨.bot p₀, .posAtom p, _, by simp, by simp, h1, rfl⟩

/-- `φ(x) ≡ ⊥ ∨ φ(x)` (`body-eq-solutions.tex`, line 79). -/
theorem example_semEquiv_bot_or (p₀ : PropAtom) (x : Var) (p q r : PropAtom) (a : AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (examplePhi x p q r a)
      ((Formula.bot p₀).or (examplePhi x p q r a)) := by
  rw [Formula.semEquiv_def]
  intro W M w
  simp

/-- Complete step-by-step verification of the worked Example (`body-eq-solutions.tex`,
lines 81--91), following every displayed equivalence (E4, E1+E3, E1+E5, E3, E7) in order. -/
theorem example_lambda1_isSolution (p₀ : PropAtom) (x : Var) (p q r : PropAtom) (a : AtomProg) :
    IsSolution.{u, v, w, t} x (examplePhi x p q r a) (exampleLambda1 p₀ p q r a) := by
  let tail : Program PropAtom Var AtomProg := (Program.atom a).comp (.test (.negAtom q))
  let prog : Program PropAtom Var AtomProg := (Program.test (.top p₀)).comp tail
  let lam : Formula PropAtom Var AtomProg := exampleLambda1 p₀ p q r a
  have hPDL : lam.IsPDL := by
    simp [lam, exampleLambda1_def]
  rw [isSolution_def]
  refine ⟨hPDL.isXFree x, ?_⟩
  -- Line 83 (by E4): λ₁ ≡ ([⊤?]p ∧ [⊤?;a;q̄?]r) ∧ [⊤?;a;q̄?]λ₁
  have h83 : Formula.SemEquiv.{u, v, w, t} lam
      (((Formula.box (.test (.top p₀)) (.posAtom p)).and (.box prog (.posAtom r))).and
        (.box prog lam)) :=
    equiv_E4 prog _
  -- Line 84 (by E1, E3): ≡ [⊤?](p ∧ ([a;q̄?]r ∧ [a;q̄?]λ₁))
  have h84 : Formula.SemEquiv.{u, v, w, t}
      (((Formula.box (.test (.top p₀)) (.posAtom p)).and (.box prog (.posAtom r))).and
        (.box prog lam))
      (.box (.test (.top p₀))
        ((Formula.posAtom p).and ((Formula.box tail (.posAtom r)).and (.box tail lam)))) := by
    have h1 := (equiv_E1.{u, v, w, t} (.test (.top p₀)) tail (.posAtom r)).symm
    have h2 := (equiv_E1.{u, v, w, t} (.test (.top p₀)) tail lam).symm
    have hA : Formula.SemEquiv.{u, v, w, t}
        (((Formula.box (.test (.top p₀)) (.posAtom p)).and (.box prog (.posAtom r))).and
          (.box prog lam))
        ((Formula.box (.test (.top p₀)) (.posAtom p)).and
          ((Formula.box (.test (.top p₀)) (.box tail (.posAtom r))).and
            (.box (.test (.top p₀)) (.box tail lam)))) := by
      rw [Formula.semEquiv_def]
      intro W M w
      have h1w := (Formula.semEquiv_def _ _).mp h1 W M w
      have h2w := (Formula.semEquiv_def _ _).mp h2 W M w
      simp only [Formula.sat_and, prog, h1w, h2w, and_assoc]
    have hE3a := (equiv_E3.{u, v, w, t} (.test (.top p₀)) (.box tail (.posAtom r))
      (.box tail lam)).symm
    have hE3b := (equiv_E3.{u, v, w, t} (.test (.top p₀)) (.posAtom p)
      ((Formula.box tail (.posAtom r)).and (.box tail lam))).symm
    exact hA.trans ((Formula.SemEquiv.and_congr (Formula.SemEquiv.refl _) hE3a).trans hE3b)
  -- Line 85 (by E1, E5): ≡ p ∧ ([a][q̄?]r ∧ [a][q̄?]λ₁)
  have h85 : Formula.SemEquiv.{u, v, w, t}
      (.box (.test (.top p₀))
        ((Formula.posAtom p).and ((Formula.box tail (.posAtom r)).and (.box tail lam))))
      ((Formula.posAtom p).and
        ((Formula.box (.atom a) (.box (.test (.negAtom q)) (.posAtom r))).and
          (.box (.atom a) (.box (.test (.negAtom q)) lam)))) := by
    have hE5 := equiv_E5.{u, v, w, t} p₀
      ((Formula.posAtom p).and ((Formula.box tail (.posAtom r)).and (.box tail lam)))
    have hE1r := (equiv_E1.{u, v, w, t} (Var := Var)
      (.atom a) (.test (.negAtom q)) (.posAtom r)).symm
    have hE1l := (equiv_E1.{u, v, w, t} (.atom a) (.test (.negAtom q)) lam).symm
    exact hE5.trans
      (Formula.SemEquiv.and_congr (Formula.SemEquiv.refl _)
        (Formula.SemEquiv.and_congr hE1r hE1l))
  -- Line 86 (by E3): ≡ p ∧ [a][q̄?](r ∧ λ₁)
  have h86 : Formula.SemEquiv.{u, v, w, t}
      ((Formula.posAtom p).and
        ((Formula.box (.atom a) (.box (.test (.negAtom q)) (.posAtom r))).and
          (.box (.atom a) (.box (.test (.negAtom q)) lam))))
      ((Formula.posAtom p).and
        (.box (.atom a) (.box (.test (.negAtom q)) ((Formula.posAtom r).and lam)))) := by
    have hE3a := (equiv_E3.{u, v, w, t} (.atom a)
      (.box (.test (.negAtom q)) (.posAtom r)) (.box (.test (.negAtom q)) lam)).symm
    have hE3q := (equiv_E3.{u, v, w, t} (.test (.negAtom q)) (.posAtom r) lam).symm
    exact Formula.SemEquiv.and_congr (Formula.SemEquiv.refl _)
      (hE3a.trans (Formula.SemEquiv.box_congr (Program.SemEquiv.refl (.atom a)) hE3q))
  -- Line 87 (by E7): ≡ p ∧ [a](q ∨ (r ∧ λ₁)) = φ(λ₁)
  have h87 : Formula.SemEquiv.{u, v, w, t}
      ((Formula.posAtom p).and
        (.box (.atom a) (.box (.test (.negAtom q)) ((Formula.posAtom r).and lam))))
      ((examplePhi x p q r a).subst x lam) := by
    have hE7 := (equiv_E7_of_isPDL.{u, v, w, t} (φ := .posAtom q) (by simp)
      ((Formula.posAtom r).and lam)).symm
    rw [Formula.negNNF_posAtom] at hE7
    have hsubst : (examplePhi x p q r a).subst x lam =
        (Formula.posAtom p).and
          (.box (.atom a) ((Formula.posAtom q).or ((Formula.posAtom r).and lam))) := by
      simp [examplePhi_def]
    rw [hsubst]
    exact Formula.SemEquiv.and_congr (Formula.SemEquiv.refl _)
      (Formula.SemEquiv.box_congr (Program.SemEquiv.refl (.atom a)) hE7)
  exact (((h83.trans h84).trans h85).trans h86).trans h87

/-- Syntactic validity of `λ₁ ≡ φ(λ₁)` for the worked Example under `iffSyn`. -/
theorem example_lambda1_isSynSolution (p₀ : PropAtom) (x : Var) (p q r : PropAtom) (a : AtomProg) :
    IsSynSolution.{u, v, w, t} x (examplePhi x p q r a) (exampleLambda1 p₀ p q r a) := by
  have hvars : (examplePhi x p q r a).vars ⊆ {x} := by
    simp [examplePhi_def]
  have hPDL : (exampleLambda1 (Var := Var) p₀ p q r a).IsPDL := by
    simp [exampleLambda1_def]
  exact isSynSolution_of_isSolution_of_vars_subset hvars hPDL
    (example_lambda1_isSolution p₀ x p q r a)

/-! ### Non-vacuity witness on a concrete 3-world Kripke model -/

/-- A non-degenerate 3-world Kripke model over `Fin 3` (`0 → 1 → 2` under atomic program `()`),
where `p` holds at `{0, 1}`, `q` holds at `{2}`, and `r` holds at `{1}`, showing that the
worked Example solution `exampleLambda1` is satisfied at worlds `0` and `1` (exercising both
the recursive branch `r ∧ λ₁` at `1` and the base branch `q` at `2`) and falsified at world
`2`, while agreeing with `examplePhi (exampleLambda1)` at every world. -/
theorem nonvacuity_example_three_world :
    ∃ (M : Model (Fin 3) Unit Unit (Fin 3)),
      let φ := examplePhi () (0 : Fin 3) 1 2 ()
      let lam := exampleLambda1 (0 : Fin 3) 0 1 2 ()
      lam.Sat M 0 ∧ lam.Sat M 1 ∧ ¬ lam.Sat M 2 ∧
      (∀ w : Fin 3, lam.Sat M w ↔ (φ.subst () lam).Sat M w) := by
  let M : Model (Fin 3) Unit Unit (Fin 3) :=
    { nonempty := ⟨0⟩
      rel := fun _ w u => (w = 0 ∧ u = 1) ∨ (w = 1 ∧ u = 2)
      val := fun
        | .inl 0 => {0, 1}
        | .inl 1 => {2}
        | .inl 2 => {1}
        | .inr () => ∅ }
  refine ⟨M, ?_⟩
  dsimp only
  have hEquiv : ∀ w : Fin 3,
      (exampleLambda1 (0 : Fin 3) 0 1 2 ()).Sat M w ↔
        ((examplePhi () (0 : Fin 3) 1 2 ()).subst ()
          (exampleLambda1 (0 : Fin 3) 0 1 2 ())).Sat M w :=
    fun w => (Formula.semEquiv_def _ _).mp
      ((isSolution_def _ _ _).mp (example_lambda1_isSolution (0 : Fin 3) () 0 1 2 ())).2
      (Fin 3) M w
  have h2 : ¬ (exampleLambda1 (0 : Fin 3) 0 1 2 ()).Sat M 2 := by
    intro hsat
    rw [hEquiv 2] at hsat
    simp only [examplePhi_def, Formula.subst_and, Formula.subst_posAtom, Formula.sat_and,
      Formula.sat_posAtom, M] at hsat
    rcases hsat.1 with h | h <;> exact absurd h (by decide)
  have h1 : (exampleLambda1 (0 : Fin 3) 0 1 2 ()).Sat M 1 := by
    rw [hEquiv 1]
    simp only [examplePhi_def, Formula.subst_and, Formula.subst_posAtom, Formula.subst_box,
      Program.subst_atom, Formula.subst_or, Formula.subst_var_self, Formula.sat_and,
      Formula.sat_posAtom, Formula.sat_box, Program.rel_atom, Formula.sat_or]
    refine ⟨by simp [M], ?_⟩
    intro u hu
    have hu2 : u = 2 := by simp only [M] at hu; omega
    subst hu2
    exact Or.inl (by simp [M])
  have h0 : (exampleLambda1 (0 : Fin 3) 0 1 2 ()).Sat M 0 := by
    rw [hEquiv 0]
    simp only [examplePhi_def, Formula.subst_and, Formula.subst_posAtom, Formula.subst_box,
      Program.subst_atom, Formula.subst_or, Formula.subst_var_self, Formula.sat_and,
      Formula.sat_posAtom, Formula.sat_box, Program.rel_atom, Formula.sat_or]
    refine ⟨by simp [M], ?_⟩
    intro u hu
    have hu1 : u = 1 := by simp only [M] at hu; omega
    subst hu1
    exact Or.inr ⟨by simp [M], h1⟩
  exact ⟨h0, h1, h2, hEquiv⟩

end Papers.arxiv_2412_04012

end
