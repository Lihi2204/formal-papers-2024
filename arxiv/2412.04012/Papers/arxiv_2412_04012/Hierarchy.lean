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

public import Papers.arxiv_2412_04012.Semantics
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Insert

/-!
# Fixed-Point Equations, the `Π^x` and `Σ^x` Hierarchies, and Normal Forms (Section 3)

This module formalizes fixed-point equations and solutions (`body-eq-solutions.tex`, line 3),
the dual hierarchies `Π_n^x`, `Π^x`, `Σ_n^x`, and `Σ^x` (`body-eq-solutions.tex`,
lines 11--23), and the normal-form equivalences Equations (1)--(4) (`body-eq-solutions.tex`,
lines 27--34) of Tim S. Lyon,
*On Explicit Solutions to Fixed-Point Equations in Propositional Dynamic Logic*
(`arXiv:2412.04012v1`).

## Main declarations

- `IsSolution`, `IsSynSolution`, `IsTrueSynSolution`: Semantic and syntactic solution notions
  for a fixed-point equation `x ≡ φ(x)`.
- `PiLevel`, `PiSet`, `SigmaLevel`, `SigmaSet`: The dual hierarchies `Π_n^x`, `Π^x`, `Σ_n^x`,
  and `Σ^x`.
- `piOddForm`, `piEvenForm`, `sigmaOddForm`, `sigmaEvenForm`, `boxDiaChain`, `diaBoxChain`,
  `diaOrChain`: Explicit multi-layer representations matching Equations (1)--(4).
- `piLevel_even_decomp`, `piLevel_odd_decomp`, `sigmaLevel_even_decomp`,
  `sigmaLevel_odd_decomp`: Structural decomposition of hierarchy members into explicit layers.
- `semEquiv_piOddForm_boxDiaChain_of_isPDL`, `semEquiv_piOddForm_boxDiaChain_trueNeg`,
  `semEquiv_sigmaOddForm_diaBoxChain_of_isPDL`, `semEquiv_sigmaOddForm_diaOrChain`:
  Normal-form equivalences Equations (1) ↔ (2) and (3) ↔ (4) (and their even counterparts).
-/

public section

namespace Papers.arxiv_2412_04012

universe u v w t

variable {PropAtom : Type u} {Var : Type v} {AtomProg : Type w}

/-! ### Fixed-point equations and solutions (`body-eq-solutions.tex`, line 3) -/

/-- A semantic solution to the fixed-point equation `x ≡ φ(x)`: an `x`-free formula `ψ ∈ L_x`
semantically equivalent to `φ(ψ)` (`body-eq-solutions.tex`, line 3). -/
def IsSolution (x : Var) (φ ψ : Formula PropAtom Var AtomProg) : Prop :=
  ψ.IsXFree x ∧ Formula.SemEquiv.{u, v, w, t} ψ (φ.subst x ψ)

/-- A syntactic solution to `x ≡ φ(x)` under the repaired syntactic biconditional `iffSyn`:
`ψ ∈ L_x` and `⊨ (ψ → φ(ψ)) ∧ (φ(ψ) → ψ)`. -/
def IsSynSolution (x : Var) (φ ψ : Formula PropAtom Var AtomProg) : Prop :=
  ψ.IsXFree x ∧ (ψ.iffSyn (φ.subst x ψ)).Valid.{u, v, w, t}

/-- A syntactic solution to `x ≡ φ(x)` under the true-negation biconditional `iffTrue`,
applicable to all formulae in `L` including those with extra variables `y ≠ x`. -/
def IsTrueSynSolution (p₀ : PropAtom) (x : Var) (φ ψ : Formula PropAtom Var AtomProg) : Prop :=
  ψ.IsXFree x ∧ (Formula.iffTrue p₀ ψ (φ.subst x ψ)).Valid.{u, v, w, t}

theorem isSolution_def (x : Var) (φ ψ : Formula PropAtom Var AtomProg) :
    IsSolution.{u, v, w, t} x φ ψ ↔
      ψ.IsXFree x ∧ Formula.SemEquiv.{u, v, w, t} ψ (φ.subst x ψ) := by rfl

theorem isSynSolution_def (x : Var) (φ ψ : Formula PropAtom Var AtomProg) :
    IsSynSolution.{u, v, w, t} x φ ψ ↔
      ψ.IsXFree x ∧ (ψ.iffSyn (φ.subst x ψ)).Valid.{u, v, w, t} := by rfl

theorem isTrueSynSolution_def (p₀ : PropAtom) (x : Var) (φ ψ : Formula PropAtom Var AtomProg) :
    IsTrueSynSolution.{u, v, w, t} p₀ x φ ψ ↔
      ψ.IsXFree x ∧ (Formula.iffTrue p₀ ψ (φ.subst x ψ)).Valid.{u, v, w, t} := by rfl

/-- Semantic solutions coincide with syntactic solutions under the true-negation biconditional. -/
theorem isSolution_iff_isTrueSynSolution (p₀ : PropAtom) (x : Var)
    (φ ψ : Formula PropAtom Var AtomProg) :
    IsSolution.{u, v, w, t} x φ ψ ↔ IsTrueSynSolution.{u, v, w, t} p₀ x φ ψ := by
  simp [isSolution_def, isTrueSynSolution_def, Formula.valid_iffTrue_iff_semEquiv]

/-- When `φ` contains at most the variable `x` (`Var(φ) ⊆ {x}`) and `ψ ∈ L_PDL`, any semantic
solution is also a syntactic solution under the repaired biconditional `iffSyn`. -/
theorem isSynSolution_of_isSolution_of_vars_subset {x : Var}
    {φ ψ : Formula PropAtom Var AtomProg} (hφ : φ.vars ⊆ {x}) (hψ : ψ.IsPDL)
    (hsol : IsSolution.{u, v, w, t} x φ ψ) :
    IsSynSolution.{u, v, w, t} x φ ψ := by
  refine ⟨hsol.1, ?_⟩
  exact (Formula.valid_iffSyn_iff_semEquiv_of_isPDL hψ (Formula.isPDL_subst hφ hψ)).mpr hsol.2

/-! ### The dual hierarchies `Π_n^x`, `Π^x`, `Σ_n^x`, `Σ^x` (`body-eq-solutions.tex`, L11--23) -/

/-- Level `n` of the `Π^x` hierarchy (`body-eq-solutions.tex`, lines 14--19):
- `Π_0^x = { φ ∨ (ψ ∧ x) | φ, ψ ∈ L_x }`
- `Π_{2n+1}^x = { [α] φ | φ ∈ Π_{2n}^x ∧ x ∉ Var(α) }`
- `Π_{2n+2}^x = { φ ∨ (ψ ∧ χ) | χ ∈ Π_{2n+1}^x ∧ φ, ψ ∈ L_x }`. -/
def PiLevel (x : Var) : ℕ → Set (Formula PropAtom Var AtomProg)
  | 0 =>
    { χ | ∃ (φ ψ : Formula PropAtom Var AtomProg),
        φ.IsXFree x ∧ ψ.IsXFree x ∧ χ = φ.or (ψ.and (.var x)) }
  | n + 1 =>
    if n % 2 = 0 then
      { χ | ∃ (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg),
          α.IsXFree x ∧ φ ∈ PiLevel x n ∧ χ = .box α φ }
    else
      { χ | ∃ (φ ψ θ : Formula PropAtom Var AtomProg),
          φ.IsXFree x ∧ ψ.IsXFree x ∧ θ ∈ PiLevel x n ∧ χ = φ.or (ψ.and θ) }

/-- The hierarchy `Π^x := ⋃_{n ∈ ℕ} Π_n^x` (`body-eq-solutions.tex`, line 21). -/
def PiSet (x : Var) : Set (Formula PropAtom Var AtomProg) :=
  ⋃ n : ℕ, PiLevel x n

/-- Level `n` of the dual hierarchy `Σ_n^x := { φ̄ | φ ∈ Π_n^x }`
(`body-eq-solutions.tex`, line 23). -/
def SigmaLevel (x : Var) (n : ℕ) : Set (Formula PropAtom Var AtomProg) :=
  Formula.negNNF '' PiLevel x n

/-- The dual hierarchy `Σ^x := { φ̄ | φ ∈ Π^x }` (`body-eq-solutions.tex`, line 23). -/
def SigmaSet (x : Var) : Set (Formula PropAtom Var AtomProg) :=
  Formula.negNNF '' PiSet x

@[simp] theorem mem_piLevel_zero (x : Var) (χ : Formula PropAtom Var AtomProg) :
    χ ∈ PiLevel x 0 ↔
      ∃ (φ ψ : Formula PropAtom Var AtomProg),
        φ.IsXFree x ∧ ψ.IsXFree x ∧ χ = φ.or (ψ.and (.var x)) := by rfl

@[simp] theorem mem_piLevel_two_mul_add_one (x : Var) (n : ℕ)
    (χ : Formula PropAtom Var AtomProg) :
    χ ∈ PiLevel x (2 * n + 1) ↔
      ∃ (α : Program PropAtom Var AtomProg) (φ : Formula PropAtom Var AtomProg),
        α.IsXFree x ∧ φ ∈ PiLevel x (2 * n) ∧ χ = .box α φ := by
  have hmod : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
  change χ ∈ (if (2 * n) % 2 = 0 then _ else _) ↔ _
  simp [hmod]

@[simp] theorem mem_piLevel_two_mul_add_two (x : Var) (n : ℕ)
    (χ : Formula PropAtom Var AtomProg) :
    χ ∈ PiLevel x (2 * n + 2) ↔
      ∃ (φ ψ θ : Formula PropAtom Var AtomProg),
        φ.IsXFree x ∧ ψ.IsXFree x ∧ θ ∈ PiLevel x (2 * n + 1) ∧ χ = φ.or (ψ.and θ) := by
  change χ ∈ (if (2 * n + 1) % 2 = 0 then _ else _) ↔ _
  simp

@[simp] theorem mem_piSet_iff (x : Var) (χ : Formula PropAtom Var AtomProg) :
    χ ∈ PiSet x ↔ ∃ n : ℕ, χ ∈ PiLevel x n := by
  simp [PiSet]

@[simp] theorem mem_sigmaLevel_iff (x : Var) (n : ℕ) (χ : Formula PropAtom Var AtomProg) :
    χ ∈ SigmaLevel x n ↔ ∃ φ ∈ PiLevel x n, φ.negNNF = χ := by rfl

@[simp] theorem mem_sigmaSet_iff (x : Var) (χ : Formula PropAtom Var AtomProg) :
    χ ∈ SigmaSet x ↔ ∃ φ ∈ PiSet x, φ.negNNF = χ := by rfl

/-- `Σ^x` is the union of all levels `Σ_n^x`. -/
theorem sigmaSet_eq_iUnion (x : Var) :
    (SigmaSet x : Set (Formula PropAtom Var AtomProg)) = ⋃ n : ℕ, SigmaLevel x n := by
  ext χ
  simp only [mem_sigmaSet_iff, mem_piSet_iff, Set.mem_iUnion, mem_sigmaLevel_iff]
  constructor
  · rintro ⟨φ, ⟨n, hφ⟩, rfl⟩
    exact ⟨n, φ, hφ, rfl⟩
  · rintro ⟨n, φ, hφ, rfl⟩
    exact ⟨φ, ⟨n, hφ⟩, rfl⟩

/-! ### Multi-layer representations and Equations (1)--(4) (`body-eq-solutions.tex`, L27--34) -/

/-- Explicit odd `Π_{2n+1}^x` shape (Equation (1), `body-eq-solutions.tex:30`):
for layers `[(α₁, φ₁, ψ₁), ..., (αₘ, φₘ, ψₘ)]` and hole `θ`, constructs
`[α₁](φ₁ ∨ (ψ₁ ∧ ... [αₘ](φₘ ∨ (ψₘ ∧ θ)) ...))`. -/
def piOddForm :
    List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg) →
    Formula PropAtom Var AtomProg → Formula PropAtom Var AtomProg
  | [], θ => θ
  | (α, φ, ψ) :: rest, θ => .box α (φ.or (ψ.and (piOddForm rest θ)))

/-- Explicit even `Π_{2n}^x` shape (`body-eq-solutions.tex:27`):
`φ₁ ∨ (ψ₁ ∧ piOddForm rest θ)`. -/
def piEvenForm (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) : Formula PropAtom Var AtomProg :=
  φ₁.or (ψ₁.and (piOddForm rest θ))

/-- Explicit odd `Σ_{2n+1}^x` shape (Equation (3), `body-eq-solutions.tex:32`):
for layers `[(α₁, φ₁, ψ₁), ..., (αₘ, φₘ, ψₘ)]` and hole `θ`, constructs
`⟨α₁⟩(φ₁ ∧ (ψ₁ ∨ ... ⟨αₘ⟩(φₘ ∧ (ψₘ ∨ θ)) ...))`. -/
def sigmaOddForm :
    List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg) →
    Formula PropAtom Var AtomProg → Formula PropAtom Var AtomProg
  | [], θ => θ
  | (α, φ, ψ) :: rest, θ => .dia α (φ.and (ψ.or (sigmaOddForm rest θ)))

/-- Explicit even `Σ_{2n}^x` shape (`body-eq-solutions.tex:27`):
`φ₁ ∧ (ψ₁ ∨ sigmaOddForm rest θ)`. -/
def sigmaEvenForm (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) : Formula PropAtom Var AtomProg :=
  φ₁.and (ψ₁.or (sigmaOddForm rest θ))

/-- Iterated box-diamond chain (Equation (2), `body-eq-solutions.tex:31`):
`[γ₁]⟨ψ₁?⟩ [γ₂]⟨ψ₂?⟩ ... [γₘ]⟨ψₘ?⟩ θ`. -/
def boxDiaChain :
    List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg) →
    Formula PropAtom Var AtomProg → Formula PropAtom Var AtomProg
  | [], θ => θ
  | (γ, ψ) :: rest, θ => .box γ (.dia (.test ψ) (boxDiaChain rest θ))

/-- Iterated diamond-box chain (Equation (4), `body-eq-solutions.tex:33`):
`⟨δ₁⟩[χ₁?] ⟨δ₂⟩[χ₂?] ... ⟨δₘ⟩[χₘ?] θ`. -/
def diaBoxChain :
    List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg) →
    Formula PropAtom Var AtomProg → Formula PropAtom Var AtomProg
  | [], θ => θ
  | (δ, χ) :: rest, θ => .dia δ (.box (.test χ) (diaBoxChain rest θ))

/-- Iterated diamond-disjunction chain `⟨δ₁⟩(ψ₁ ∨ ⟨δ₂⟩(ψ₂ ∨ ... θ))`, which avoids negation
entirely and is equivalent to `sigmaOddForm` for all `L_x` formulae. -/
def diaOrChain :
    List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg) →
    Formula PropAtom Var AtomProg → Formula PropAtom Var AtomProg
  | [], θ => θ
  | (δ, ψ) :: rest, θ => .dia δ (ψ.or (diaOrChain rest θ))

@[simp] theorem piOddForm_nil (θ : Formula PropAtom Var AtomProg) :
    piOddForm ([] : List _) θ = θ := by rfl

@[simp] theorem piOddForm_cons (α : Program PropAtom Var AtomProg)
    (φ ψ θ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    piOddForm ((α, φ, ψ) :: rest) θ = .box α (φ.or (ψ.and (piOddForm rest θ))) := by rfl

theorem piEvenForm_def (φ₁ ψ₁ θ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    piEvenForm φ₁ ψ₁ rest θ = φ₁.or (ψ₁.and (piOddForm rest θ)) := by rfl

@[simp] theorem sigmaOddForm_nil (θ : Formula PropAtom Var AtomProg) :
    sigmaOddForm ([] : List _) θ = θ := by rfl

@[simp] theorem sigmaOddForm_cons (α : Program PropAtom Var AtomProg)
    (φ ψ θ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    sigmaOddForm ((α, φ, ψ) :: rest) θ = .dia α (φ.and (ψ.or (sigmaOddForm rest θ))) := by rfl

theorem sigmaEvenForm_def (φ₁ ψ₁ θ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    sigmaEvenForm φ₁ ψ₁ rest θ = φ₁.and (ψ₁.or (sigmaOddForm rest θ)) := by rfl

@[simp] theorem boxDiaChain_nil (θ : Formula PropAtom Var AtomProg) :
    boxDiaChain ([] : List _) θ = θ := by rfl

@[simp] theorem boxDiaChain_cons (γ : Program PropAtom Var AtomProg)
    (ψ θ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    boxDiaChain ((γ, ψ) :: rest) θ = .box γ (.dia (.test ψ) (boxDiaChain rest θ)) := by rfl

@[simp] theorem diaBoxChain_nil (θ : Formula PropAtom Var AtomProg) :
    diaBoxChain ([] : List _) θ = θ := by rfl

@[simp] theorem diaBoxChain_cons (δ : Program PropAtom Var AtomProg)
    (χ θ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    diaBoxChain ((δ, χ) :: rest) θ = .dia δ (.box (.test χ) (diaBoxChain rest θ)) := by rfl

@[simp] theorem diaOrChain_nil (θ : Formula PropAtom Var AtomProg) :
    diaOrChain ([] : List _) θ = θ := by rfl

@[simp] theorem diaOrChain_cons (δ : Program PropAtom Var AtomProg)
    (ψ θ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    diaOrChain ((δ, ψ) :: rest) θ = .dia δ (ψ.or (diaOrChain rest θ)) := by rfl

/-- Negating `piOddForm` yields `sigmaOddForm` with negated component formulae and fixed
hole variable `x` (`x̄ = x`). -/
theorem negNNF_piOddForm
    (L : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) :
    (piOddForm L θ).negNNF =
      sigmaOddForm (L.map fun l => (l.1, l.2.1.negNNF, l.2.2.negNNF)) θ.negNNF := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨α, φ, ψ⟩
    simp [ih]

/-- Negating `piEvenForm` yields `sigmaEvenForm` with negated component formulae. -/
theorem negNNF_piEvenForm (φ₁ ψ₁ θ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    (piEvenForm φ₁ ψ₁ rest θ).negNNF =
      sigmaEvenForm φ₁.negNNF ψ₁.negNNF
        (rest.map fun l => (l.1, l.2.1.negNNF, l.2.2.negNNF)) θ.negNNF := by
  simp [piEvenForm_def, sigmaEvenForm_def, negNNF_piOddForm]

/-- Substituting `θ` for `x` in `piOddForm L (.var x)` replaces only the innermost `x` when
every layer component is `x`-free. -/
theorem subst_piOddForm {x : Var}
    (L : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hL : ∀ l ∈ L, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x)
    (θ : Formula PropAtom Var AtomProg) :
    (piOddForm L (.var x)).subst x θ = piOddForm L θ := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    let (α, φ, ψ) := hd
    rcases List.forall_mem_cons.mp hL with ⟨⟨hα, hφ, hψ⟩, htl⟩
    simp [Program.subst_eq_self_of_isXFree α hα, Formula.subst_eq_self_of_isXFree φ hφ,
      Formula.subst_eq_self_of_isXFree ψ hψ, ih htl]

/-- Substituting `θ` for `x` in `piEvenForm φ₁ ψ₁ rest (.var x)`. -/
theorem subst_piEvenForm {x : Var} {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hφ₁ : φ₁.IsXFree x) (hψ₁ : ψ₁.IsXFree x)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x)
    (θ : Formula PropAtom Var AtomProg) :
    (piEvenForm φ₁ ψ₁ rest (.var x)).subst x θ = piEvenForm φ₁ ψ₁ rest θ := by
  simp [piEvenForm_def, Formula.subst_eq_self_of_isXFree φ₁ hφ₁,
    Formula.subst_eq_self_of_isXFree ψ₁ hψ₁, subst_piOddForm rest hrest]

/-- Substituting `θ` for `x` in `sigmaOddForm L (.var x)`. -/
theorem subst_sigmaOddForm {x : Var}
    (L : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hL : ∀ l ∈ L, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x)
    (θ : Formula PropAtom Var AtomProg) :
    (sigmaOddForm L (.var x)).subst x θ = sigmaOddForm L θ := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    let (α, φ, ψ) := hd
    rcases List.forall_mem_cons.mp hL with ⟨⟨hα, hφ, hψ⟩, htl⟩
    simp [Program.subst_eq_self_of_isXFree α hα, Formula.subst_eq_self_of_isXFree φ hφ,
      Formula.subst_eq_self_of_isXFree ψ hψ, ih htl]

/-- Substituting `θ` for `x` in `sigmaEvenForm φ₁ ψ₁ rest (.var x)`. -/
theorem subst_sigmaEvenForm {x : Var} {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hφ₁ : φ₁.IsXFree x) (hψ₁ : ψ₁.IsXFree x)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x)
    (θ : Formula PropAtom Var AtomProg) :
    (sigmaEvenForm φ₁ ψ₁ rest (.var x)).subst x θ = sigmaEvenForm φ₁ ψ₁ rest θ := by
  simp [sigmaEvenForm_def, Formula.subst_eq_self_of_isXFree φ₁ hφ₁,
    Formula.subst_eq_self_of_isXFree ψ₁ hψ₁, subst_sigmaOddForm rest hrest]

private theorem isPDL_of_isXFree_of_vars_subset_singleton {x : Var}
    {φ : Formula PropAtom Var AtomProg} (hx : φ.IsXFree x) (hsub : φ.vars ⊆ {x}) :
    φ.IsPDL := by
  rw [Formula.isPDL_def, Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hyx : y = x := Set.mem_singleton_iff.mp (hsub hy)
  exact (Formula.isXFree_def x φ).mp hx (hyx ▸ hy)

private theorem prog_isPDL_of_isXFree_of_vars_subset_singleton {x : Var}
    {α : Program PropAtom Var AtomProg} (hx : α.IsXFree x) (hsub : α.vars ⊆ {x}) :
    α.IsPDL := by
  rw [Program.isPDL_def, Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hyx : y = x := Set.mem_singleton_iff.mp (hsub hy)
  exact (Program.isXFree_def x α).mp hx (hyx ▸ hy)

/-- If `piOddForm L (.var x)` has all variables in `{x}` and every layer component is `x`-free,
then every layer component is variable-free (`IsPDL`). -/
theorem piOddForm_components_isPDL {x : Var}
    (L : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hL : ∀ l ∈ L, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x)
    (hsub : (piOddForm L (.var x)).vars ⊆ {x}) :
    ∀ l ∈ L, l.1.IsPDL ∧ l.2.1.IsPDL ∧ l.2.2.IsPDL := by
  induction L with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    let (α, φ, ψ) := hd
    rcases List.forall_mem_cons.mp hL with ⟨⟨hαx, hφx, hψx⟩, htl⟩
    simp only [piOddForm_cons, Formula.vars_box, Formula.vars_or, Formula.vars_and,
      Set.union_subset_iff] at hsub
    exact List.forall_mem_cons.mpr
      ⟨⟨prog_isPDL_of_isXFree_of_vars_subset_singleton hαx hsub.1,
        isPDL_of_isXFree_of_vars_subset_singleton hφx hsub.2.1,
        isPDL_of_isXFree_of_vars_subset_singleton hψx hsub.2.2.1⟩,
       ih htl hsub.2.2.2⟩

/-- If `piEvenForm φ₁ ψ₁ rest (.var x)` has all variables in `{x}` and all components are
`x`-free, then `φ₁`, `ψ₁`, and all components of `rest` are variable-free (`IsPDL`). -/
theorem piEvenForm_components_isPDL {x : Var} {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hφ₁ : φ₁.IsXFree x) (hψ₁ : ψ₁.IsXFree x)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x)
    (hsub : (piEvenForm φ₁ ψ₁ rest (.var x)).vars ⊆ {x}) :
    φ₁.IsPDL ∧ ψ₁.IsPDL ∧ ∀ l ∈ rest, l.1.IsPDL ∧ l.2.1.IsPDL ∧ l.2.2.IsPDL := by
  simp only [piEvenForm_def, Formula.vars_or, Formula.vars_and, Set.union_subset_iff] at hsub
  exact ⟨isPDL_of_isXFree_of_vars_subset_singleton hφ₁ hsub.1,
    isPDL_of_isXFree_of_vars_subset_singleton hψ₁ hsub.2.1,
    piOddForm_components_isPDL rest hrest hsub.2.2⟩

/-- Structural decomposition of even levels `Π_{2n}^x` into `piEvenForm` with `n` nested
box-layers (total `n + 1` layers). -/
theorem piLevel_even_decomp (x : Var) (n : ℕ) {χ : Formula PropAtom Var AtomProg}
    (hχ : χ ∈ PiLevel x (2 * n)) :
    ∃ (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
      (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
        Formula PropAtom Var AtomProg)),
      rest.length = n ∧ φ₁.IsXFree x ∧ ψ₁.IsXFree x ∧
      (∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x) ∧
      χ = piEvenForm φ₁ ψ₁ rest (.var x) := by
  induction n generalizing χ with
  | zero =>
    rw [Nat.mul_zero, mem_piLevel_zero] at hχ
    rcases hχ with ⟨φ, ψ, hφ, hψ, rfl⟩
    exact ⟨φ, ψ, [], rfl, hφ, hψ, by simp, rfl⟩
  | succ k ih =>
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx, mem_piLevel_two_mul_add_two] at hχ
    rcases hχ with ⟨φ₁, ψ₁, θ, hφ₁, hψ₁, hθ, rfl⟩
    rw [mem_piLevel_two_mul_add_one] at hθ
    rcases hθ with ⟨α₂, ξ, hα₂, hξ, rfl⟩
    rcases ih hξ with ⟨φ₂, ψ₂, rest, hlen, hφ₂, hψ₂, hrest, rfl⟩
    refine ⟨φ₁, ψ₁, (α₂, φ₂, ψ₂) :: rest, by simp [hlen], hφ₁, hψ₁, ?_, rfl⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact ⟨hα₂, hφ₂, hψ₂⟩
    · exact hrest l hl'

/-- Structural decomposition of odd levels `Π_{2n+1}^x` into `piOddForm` with `n + 1` layers
(Equation (1), `body-eq-solutions.tex:30`). -/
theorem piLevel_odd_decomp (x : Var) (n : ℕ) {χ : Formula PropAtom Var AtomProg}
    (hχ : χ ∈ PiLevel x (2 * n + 1)) :
    ∃ (α₁ : Program PropAtom Var AtomProg) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
      (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
        Formula PropAtom Var AtomProg)),
      rest.length = n ∧ α₁.IsXFree x ∧ φ₁.IsXFree x ∧ ψ₁.IsXFree x ∧
      (∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x) ∧
      χ = piOddForm ((α₁, φ₁, ψ₁) :: rest) (.var x) := by
  rw [mem_piLevel_two_mul_add_one] at hχ
  rcases hχ with ⟨α₁, ξ, hα₁, hξ, rfl⟩
  rcases piLevel_even_decomp x n hξ with ⟨φ₁, ψ₁, rest, hlen, hφ₁, hψ₁, hrest, rfl⟩
  exact ⟨α₁, φ₁, ψ₁, rest, hlen, hα₁, hφ₁, hψ₁, hrest, rfl⟩

/-- Structural decomposition of even dual levels `Σ_{2n}^x` into `sigmaEvenForm`. -/
theorem sigmaLevel_even_decomp (x : Var) (n : ℕ) {χ : Formula PropAtom Var AtomProg}
    (hχ : χ ∈ SigmaLevel x (2 * n)) :
    ∃ (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
      (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
        Formula PropAtom Var AtomProg)),
      rest.length = n ∧ φ₁.IsXFree x ∧ ψ₁.IsXFree x ∧
      (∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x) ∧
      χ = sigmaEvenForm φ₁ ψ₁ rest (.var x) := by
  rw [mem_sigmaLevel_iff] at hχ
  rcases hχ with ⟨ξ, hξ, rfl⟩
  rcases piLevel_even_decomp x n hξ with ⟨φ₁, ψ₁, rest, hlen, hφ₁, hψ₁, hrest, rfl⟩
  refine ⟨φ₁.negNNF, ψ₁.negNNF, rest.map fun l => (l.1, l.2.1.negNNF, l.2.2.negNNF),
    by simp [hlen], by simp [hφ₁], by simp [hψ₁], ?_, ?_⟩
  · intro l hl
    rcases List.mem_map.mp hl with ⟨⟨α, φ, ψ⟩, hmem, rfl⟩
    have hm := hrest (α, φ, ψ) hmem
    exact ⟨hm.1, by simp [hm.2.1], by simp [hm.2.2]⟩
  · simpa [Formula.negNNF_var] using negNNF_piEvenForm φ₁ ψ₁ (.var x) rest

/-- Structural decomposition of odd dual levels `Σ_{2n+1}^x` into `sigmaOddForm`
(Equation (3), `body-eq-solutions.tex:32`). -/
theorem sigmaLevel_odd_decomp (x : Var) (n : ℕ) {χ : Formula PropAtom Var AtomProg}
    (hχ : χ ∈ SigmaLevel x (2 * n + 1)) :
    ∃ (α₁ : Program PropAtom Var AtomProg) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
      (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
        Formula PropAtom Var AtomProg)),
      rest.length = n ∧ α₁.IsXFree x ∧ φ₁.IsXFree x ∧ ψ₁.IsXFree x ∧
      (∀ l ∈ rest, l.1.IsXFree x ∧ l.2.1.IsXFree x ∧ l.2.2.IsXFree x) ∧
      χ = sigmaOddForm ((α₁, φ₁, ψ₁) :: rest) (.var x) := by
  rw [mem_sigmaLevel_iff] at hχ
  rcases hχ with ⟨ξ, hξ, rfl⟩
  rcases piLevel_odd_decomp x n hξ with ⟨α₁, φ₁, ψ₁, rest, hlen, hα₁, hφ₁, hψ₁, hrest, rfl⟩
  refine ⟨α₁, φ₁.negNNF, ψ₁.negNNF, rest.map fun l => (l.1, l.2.1.negNNF, l.2.2.negNNF),
    by simp [hlen], hα₁, by simp [hφ₁], by simp [hψ₁], ?_, ?_⟩
  · intro l hl
    rcases List.mem_map.mp hl with ⟨⟨α, φ, ψ⟩, hmem, rfl⟩
    have hm := hrest (α, φ, ψ) hmem
    exact ⟨hm.1, by simp [hm.2.1], by simp [hm.2.2]⟩
  · simpa [Formula.negNNF_var] using negNNF_piOddForm ((α₁, φ₁, ψ₁) :: rest) (.var x)

/-! ### Normal-form equivalences: Equations (1) ↔ (2) and (3) ↔ (4) -/

/-- Equation (1) ↔ Equation (2) (`body-eq-solutions.tex`, lines 30--31) via E1, E2, and E7
for variable-free layer formulae `φᵢ ∈ L_PDL`. -/
theorem semEquiv_piOddForm_boxDiaChain_of_isPDL
    (L : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hL : ∀ l ∈ L, l.2.1.IsPDL) (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (piOddForm L θ)
      (boxDiaChain (L.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2)) θ) := by
  induction L with
  | nil => exact Formula.SemEquiv.refl θ
  | cons hd tl ih =>
    rcases hd with ⟨α, φ, ψ⟩
    have hφ : φ.IsPDL := hL (α, φ, ψ) (by simp)
    have htl : ∀ l ∈ tl, l.2.1.IsPDL := fun l hl => hL l (by simp [hl])
    have step1 : Formula.SemEquiv.{u, v, w, t}
        (.box α (φ.or (ψ.and (piOddForm tl θ))))
        (.box α (.box (.test φ.negNNF) (ψ.and (piOddForm tl θ)))) :=
      Formula.SemEquiv.box_congr (Program.SemEquiv.refl α) (equiv_E7_of_isPDL hφ _)
    have step2 : Formula.SemEquiv.{u, v, w, t}
        (.box α (.box (.test φ.negNNF) (ψ.and (piOddForm tl θ))))
        (.box (α.comp (.test φ.negNNF)) (ψ.and (piOddForm tl θ))) :=
      equiv_E1 α (.test φ.negNNF) _
    have step3 : Formula.SemEquiv.{u, v, w, t}
        (.box (α.comp (.test φ.negNNF)) (ψ.and (piOddForm tl θ)))
        (.box (α.comp (.test φ.negNNF)) (.dia (.test ψ) (piOddForm tl θ))) :=
      Formula.SemEquiv.box_congr (Program.SemEquiv.refl _) (equiv_E2 ψ _)
    have step4 : Formula.SemEquiv.{u, v, w, t}
        (.box (α.comp (.test φ.negNNF)) (.dia (.test ψ) (piOddForm tl θ)))
        (.box (α.comp (.test φ.negNNF))
          (.dia (.test ψ)
            (boxDiaChain (tl.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2)) θ))) :=
      Formula.SemEquiv.box_congr (Program.SemEquiv.refl _)
        (Formula.SemEquiv.dia_congr (Program.SemEquiv.refl _) (ih htl))
    exact ((step1.trans step2).trans step3).trans step4

/-- Equation (1) ↔ Equation (2) repaired for arbitrary `L_x` formulae (including extra
variables `y ≠ x`) using PDL-definable exact negation `trueNeg`. -/
theorem semEquiv_piOddForm_boxDiaChain_trueNeg (p₀ : PropAtom)
    (L : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (piOddForm L θ)
      (boxDiaChain (L.map fun l => (l.1.comp (.test (l.2.1.trueNeg p₀)), l.2.2)) θ) := by
  induction L with
  | nil => exact Formula.SemEquiv.refl θ
  | cons hd tl ih =>
    rcases hd with ⟨α, φ, ψ⟩
    have step1 := Formula.SemEquiv.box_congr (Program.SemEquiv.refl α)
      (equiv_E7_trueNeg.{u, v, w, t} p₀ φ (ψ.and (piOddForm tl θ)))
    have step2 := equiv_E1.{u, v, w, t} α (.test (φ.trueNeg p₀)) (ψ.and (piOddForm tl θ))
    have step3 := Formula.SemEquiv.box_congr (Program.SemEquiv.refl (α.comp (.test (φ.trueNeg p₀))))
      (equiv_E2.{u, v, w, t} ψ (piOddForm tl θ))
    have step4 := Formula.SemEquiv.box_congr (Program.SemEquiv.refl (α.comp (.test (φ.trueNeg p₀))))
      (Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (.test ψ)) ih)
    exact ((step1.trans step2).trans step3).trans step4

/-- Even `Π_{2n}^x` normal form (`body-eq-solutions.tex:27`) for variable-free `φᵢ ∈ L_PDL`:
`φ₁ ∨ (ψ₁ ∧ piOddForm rest θ) ≡ [φ̄₁?]⟨ψ₁?⟩ boxDiaChain ... θ`. -/
theorem semEquiv_piEvenForm_boxDiaChain_of_isPDL {φ₁ ψ₁ : Formula PropAtom Var AtomProg}
    (hφ₁ : φ₁.IsPDL)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hrest : ∀ l ∈ rest, l.2.1.IsPDL) (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (piEvenForm φ₁ ψ₁ rest θ)
      (boxDiaChain
        ((.test φ₁.negNNF, ψ₁) :: rest.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2))
        θ) := by
  have step1 := equiv_E7_of_isPDL.{u, v, w, t} hφ₁ (ψ₁.and (piOddForm rest θ))
  have step2 := Formula.SemEquiv.box_congr (Program.SemEquiv.refl (.test φ₁.negNNF))
    (equiv_E2.{u, v, w, t} ψ₁ (piOddForm rest θ))
  have step3 := Formula.SemEquiv.box_congr (Program.SemEquiv.refl (.test φ₁.negNNF))
    (Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (.test ψ₁))
      (semEquiv_piOddForm_boxDiaChain_of_isPDL.{u, v, w, t} rest hrest θ))
  exact (step1.trans step2).trans step3

/-- Even `Π_{2n}^x` normal form repaired for arbitrary `L_x` formulae via `trueNeg`. -/
theorem semEquiv_piEvenForm_boxDiaChain_trueNeg (p₀ : PropAtom)
    (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (piEvenForm φ₁ ψ₁ rest θ)
      (boxDiaChain
        ((.test (φ₁.trueNeg p₀), ψ₁) ::
          rest.map fun l => (l.1.comp (.test (l.2.1.trueNeg p₀)), l.2.2))
        θ) := by
  have step1 := equiv_E7_trueNeg.{u, v, w, t} p₀ φ₁ (ψ₁.and (piOddForm rest θ))
  have step2 := Formula.SemEquiv.box_congr (Program.SemEquiv.refl (.test (φ₁.trueNeg p₀)))
    (equiv_E2.{u, v, w, t} ψ₁ (piOddForm rest θ))
  have step3 := Formula.SemEquiv.box_congr (Program.SemEquiv.refl (.test (φ₁.trueNeg p₀)))
    (Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (.test ψ₁))
      (semEquiv_piOddForm_boxDiaChain_trueNeg.{u, v, w, t} p₀ rest θ))
  exact (step1.trans step2).trans step3

/-- Equation (3) rewritten via E2 and E6 into `diaOrChain` (valid for ALL `L_x` formulae,
without invoking negation or E7). -/
theorem semEquiv_sigmaOddForm_diaOrChain
    (L : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (sigmaOddForm L θ)
      (diaOrChain (L.map fun l => (l.1.comp (.test l.2.1), l.2.2)) θ) := by
  induction L with
  | nil => exact Formula.SemEquiv.refl θ
  | cons hd tl ih =>
    rcases hd with ⟨α, φ, ψ⟩
    have step1 := Formula.SemEquiv.dia_congr (Program.SemEquiv.refl α)
      (equiv_E2.{u, v, w, t} φ (ψ.or (sigmaOddForm tl θ)))
    have step2 := equiv_E6.{u, v, w, t} α (.test φ) (ψ.or (sigmaOddForm tl θ))
    have step3 := Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (α.comp (.test φ)))
      (Formula.SemEquiv.or_congr (Formula.SemEquiv.refl ψ) ih)
    exact (step1.trans step2).trans step3

/-- Even `Σ_{2n}^x` rewritten via E2 into `diaOrChain` (valid for ALL `L_x` formulae). -/
theorem semEquiv_sigmaEvenForm_diaOrChain (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (sigmaEvenForm φ₁ ψ₁ rest θ)
      (diaOrChain ((.test φ₁, ψ₁) :: rest.map fun l => (l.1.comp (.test l.2.1), l.2.2)) θ) := by
  have step1 := equiv_E2.{u, v, w, t} φ₁ (ψ₁.or (sigmaOddForm rest θ))
  have step2 := Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (.test φ₁))
    (Formula.SemEquiv.or_congr (Formula.SemEquiv.refl ψ₁)
      (semEquiv_sigmaOddForm_diaOrChain.{u, v, w, t} rest θ))
  exact step1.trans step2

/-- Equation (3) ↔ Equation (4) (`body-eq-solutions.tex`, lines 32--33) via E2, E6, and E7
for variable-free `ψᵢ ∈ L_PDL`. -/
theorem semEquiv_sigmaOddForm_diaBoxChain_of_isPDL
    (L : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (hL : ∀ l ∈ L, l.2.2.IsPDL) (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (sigmaOddForm L θ)
      (diaBoxChain (L.map fun l => (l.1.comp (.test l.2.1), l.2.2.negNNF)) θ) := by
  induction L with
  | nil => exact Formula.SemEquiv.refl θ
  | cons hd tl ih =>
    rcases hd with ⟨α, φ, ψ⟩
    have hψ : ψ.IsPDL := hL (α, φ, ψ) (by simp)
    have htl : ∀ l ∈ tl, l.2.2.IsPDL := fun l hl => hL l (by simp [hl])
    have step1 := Formula.SemEquiv.dia_congr (Program.SemEquiv.refl α)
      (equiv_E2.{u, v, w, t} φ (ψ.or (sigmaOddForm tl θ)))
    have step2 := equiv_E6.{u, v, w, t} α (.test φ) (ψ.or (sigmaOddForm tl θ))
    have step3 := Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (α.comp (.test φ)))
      (equiv_E7_of_isPDL.{u, v, w, t} hψ (sigmaOddForm tl θ))
    have step4 := Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (α.comp (.test φ)))
      (Formula.SemEquiv.box_congr (Program.SemEquiv.refl (.test ψ.negNNF)) (ih htl))
    exact ((step1.trans step2).trans step3).trans step4

/-- Equation (3) ↔ Equation (4) repaired for arbitrary `L_x` formulae via `trueNeg`. -/
theorem semEquiv_sigmaOddForm_diaBoxChain_trueNeg (p₀ : PropAtom)
    (L : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t} (sigmaOddForm L θ)
      (diaBoxChain (L.map fun l => (l.1.comp (.test l.2.1), l.2.2.trueNeg p₀)) θ) := by
  induction L with
  | nil => exact Formula.SemEquiv.refl θ
  | cons hd tl ih =>
    rcases hd with ⟨α, φ, ψ⟩
    have step1 := Formula.SemEquiv.dia_congr (Program.SemEquiv.refl α)
      (equiv_E2.{u, v, w, t} φ (ψ.or (sigmaOddForm tl θ)))
    have step2 := equiv_E6.{u, v, w, t} α (.test φ) (ψ.or (sigmaOddForm tl θ))
    have step3 := Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (α.comp (.test φ)))
      (equiv_E7_trueNeg.{u, v, w, t} p₀ ψ (sigmaOddForm tl θ))
    have step4 := Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (α.comp (.test φ)))
      (Formula.SemEquiv.box_congr (Program.SemEquiv.refl (.test (ψ.trueNeg p₀))) ih)
    exact ((step1.trans step2).trans step3).trans step4

end Papers.arxiv_2412_04012

end
