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

public import Papers.arxiv_2412_04012.Hierarchy

/-!
# Explicit Solution Formulae and the Unfolding Proof Chain (Section 3)

This module defines the explicit fixed-point solution constructors (`λ₁`--`λ₄`,
`body-eq-solutions.tex`, lines 37--49) and proves the core unfolding equivalences matching
Equations (5)--(9) (`body-eq-solutions.tex`, lines 60--73) of Tim S. Lyon,
*On Explicit Solutions to Fixed-Point Equations in Propositional Dynamic Logic*
(`arXiv:2412.04012v1`).

## Main declarations

- `Program.compChainLeft`, `boxPrefixConj`, `diaPrefixDisj`: Left-associated iterated
  program composition `⨀` and prefix box/diamond folds.
- `boxChainSolution`, `diaChainSolution`, `boxStepTail`, `diaStepTail`: Unified box-chain
  and diamond-chain fixed-point solutions and intermediate unfolding steps.
- `semEquiv_boxStepTail_boxDiaChain`, `semEquiv_boxChainSolution`,
  `semEquiv_diaStepTail_diaOrChain`, `semEquiv_diaChainSolution`: Equations (5)--(9) and
  their diamond-chain duals.
- `lambda1`, `lambda2`, `lambda1True`, `lambda2True`, `lambda3Repaired`, `lambda4Repaired`,
  `lambda3Lit`, `lambda4Lit`: Explicit solutions for `Π_{2n}^x`, `Π_{2n+1}^x`, `Σ_{2n}^x`,
  and `Σ_{2n+1}^x`.
-/

public section

namespace Papers.arxiv_2412_04012

universe u v w t

variable {PropAtom : Type u} {Var : Type v} {AtomProg : Type w}

/-! ### Left-associated program chains and prefix box/diamond constructors -/

/-- Left-associated non-empty program composition `((α₀ ; α₁) ; ... ) ; αₙ`, matching
`⨀_{i=1}^n α_i` in `body-eq-solutions.tex`, line 37. -/
def Program.compChainLeft (acc : Program PropAtom Var AtomProg) :
    List (Program PropAtom Var AtomProg) → Program PropAtom Var AtomProg
  | [] => acc
  | β :: bs => Program.compChainLeft (acc.comp β) bs

@[simp] theorem Program.compChainLeft_nil (acc : Program PropAtom Var AtomProg) :
    Program.compChainLeft acc [] = acc := by rfl

@[simp] theorem Program.compChainLeft_cons (acc β : Program PropAtom Var AtomProg)
    (bs : List (Program PropAtom Var AtomProg)) :
    Program.compChainLeft acc (β :: bs) = Program.compChainLeft (acc.comp β) bs := by rfl

theorem Program.isXFree_compChainLeft (x : Var) (acc : Program PropAtom Var AtomProg)
    (bs : List (Program PropAtom Var AtomProg)) :
    (Program.compChainLeft acc bs).IsXFree x ↔ acc.IsXFree x ∧ ∀ β ∈ bs, β.IsXFree x := by
  induction bs generalizing acc with
  | nil => simp
  | cons β bs ih =>
    simp only [Program.compChainLeft_cons, ih, Program.isXFree_comp, List.mem_cons,
      forall_eq_or_imp, and_assoc]

theorem Program.isPDL_compChainLeft (acc : Program PropAtom Var AtomProg)
    (bs : List (Program PropAtom Var AtomProg)) :
    (Program.compChainLeft acc bs).IsPDL ↔ acc.IsPDL ∧ ∀ β ∈ bs, β.IsPDL := by
  induction bs generalizing acc with
  | nil => simp
  | cons β bs ih =>
    simp only [Program.compChainLeft_cons, ih, Program.isPDL_comp, List.mem_cons,
      forall_eq_or_imp, and_assoc]

private theorem compChainLeft_congr_acc {p q : Program PropAtom Var AtomProg}
    (hpq : Program.SemEquiv.{u, v, w, t} p q) (bs : List (Program PropAtom Var AtomProg)) :
    Program.SemEquiv.{u, v, w, t} (Program.compChainLeft p bs) (Program.compChainLeft q bs) := by
  induction bs generalizing p q with
  | nil => exact hpq
  | cons δ tl ih =>
    exact ih (Program.SemEquiv.comp_congr hpq (Program.SemEquiv.refl δ))

/-- Peeling off the leading program from a left-associated composition chain via associativity. -/
theorem Program.semEquiv_compChainLeft_comp (α β : Program PropAtom Var AtomProg)
    (bs : List (Program PropAtom Var AtomProg)) :
    Program.SemEquiv.{u, v, w, t}
      (Program.compChainLeft (α.comp β) bs)
      (α.comp (Program.compChainLeft β bs)) := by
  induction bs generalizing β with
  | nil => exact Program.SemEquiv.refl (α.comp β)
  | cons γ bs ih =>
    exact (compChainLeft_congr_acc (Program.semEquiv_comp_assoc α β γ) bs).trans (ih (β.comp γ))

/-- Conjunction of prefix boxes `⋀_{j=0}^n [pfx ; γ₁ ; ... ; γⱼ] ψⱼ`. -/
def boxPrefixConj (pfx : Program PropAtom Var AtomProg) (ψ₀ : Formula PropAtom Var AtomProg) :
    List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg) →
    Formula PropAtom Var AtomProg
  | [] => .box pfx ψ₀
  | (γ, ψ) :: rest => (Formula.box pfx ψ₀).and (boxPrefixConj (pfx.comp γ) ψ rest)

/-- Disjunction of prefix diamonds `⋁_{j=0}^n ⟨pfx ; δ₁ ; ... ; δⱼ⟩ ψⱼ`. -/
def diaPrefixDisj (pfx : Program PropAtom Var AtomProg) (ψ₀ : Formula PropAtom Var AtomProg) :
    List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg) →
    Formula PropAtom Var AtomProg
  | [] => .dia pfx ψ₀
  | (δ, ψ) :: rest => (Formula.dia pfx ψ₀).or (diaPrefixDisj (pfx.comp δ) ψ rest)

@[simp] theorem boxPrefixConj_nil (pfx : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg) :
    boxPrefixConj pfx ψ₀ [] = .box pfx ψ₀ := by rfl

@[simp] theorem boxPrefixConj_cons (pfx γ : Program PropAtom Var AtomProg)
    (ψ₀ ψ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    boxPrefixConj pfx ψ₀ ((γ, ψ) :: rest) =
      (Formula.box pfx ψ₀).and (boxPrefixConj (pfx.comp γ) ψ rest) := by rfl

@[simp] theorem diaPrefixDisj_nil (pfx : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg) :
    diaPrefixDisj pfx ψ₀ [] = .dia pfx ψ₀ := by rfl

@[simp] theorem diaPrefixDisj_cons (pfx δ : Program PropAtom Var AtomProg)
    (ψ₀ ψ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    diaPrefixDisj pfx ψ₀ ((δ, ψ) :: rest) =
      (Formula.dia pfx ψ₀).or (diaPrefixDisj (pfx.comp δ) ψ rest) := by rfl

theorem isXFree_boxPrefixConj (x : Var) (pfx : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    (boxPrefixConj pfx ψ₀ rest).IsXFree x ↔
      pfx.IsXFree x ∧ ψ₀.IsXFree x ∧ ∀ p ∈ rest, p.1.IsXFree x ∧ p.2.IsXFree x := by
  induction rest generalizing pfx ψ₀ with
  | nil => simp
  | cons hd tl ih =>
    let (γ, ψ) := hd
    simp only [boxPrefixConj_cons, Formula.isXFree_and, Formula.isXFree_box, ih,
      Program.isXFree_comp, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨hp, hψ₀⟩, ⟨_, hγ⟩, hψ, htl⟩ => ⟨hp, hψ₀, ⟨hγ, hψ⟩, htl⟩,
      fun ⟨hp, hψ₀, ⟨hγ, hψ⟩, htl⟩ => ⟨⟨hp, hψ₀⟩, ⟨hp, hγ⟩, hψ, htl⟩⟩

theorem isPDL_boxPrefixConj (pfx : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    (boxPrefixConj pfx ψ₀ rest).IsPDL ↔
      pfx.IsPDL ∧ ψ₀.IsPDL ∧ ∀ p ∈ rest, p.1.IsPDL ∧ p.2.IsPDL := by
  induction rest generalizing pfx ψ₀ with
  | nil => simp
  | cons hd tl ih =>
    let (γ, ψ) := hd
    simp only [boxPrefixConj_cons, Formula.isPDL_and, Formula.isPDL_box, ih,
      Program.isPDL_comp, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨hp, hψ₀⟩, ⟨_, hγ⟩, hψ, htl⟩ => ⟨hp, hψ₀, ⟨hγ, hψ⟩, htl⟩,
      fun ⟨hp, hψ₀, ⟨hγ, hψ⟩, htl⟩ => ⟨⟨hp, hψ₀⟩, ⟨hp, hγ⟩, hψ, htl⟩⟩

theorem isXFree_diaPrefixDisj (x : Var) (pfx : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    (diaPrefixDisj pfx ψ₀ rest).IsXFree x ↔
      pfx.IsXFree x ∧ ψ₀.IsXFree x ∧ ∀ p ∈ rest, p.1.IsXFree x ∧ p.2.IsXFree x := by
  induction rest generalizing pfx ψ₀ with
  | nil => simp
  | cons hd tl ih =>
    let (δ, ψ) := hd
    simp only [diaPrefixDisj_cons, Formula.isXFree_or, Formula.isXFree_dia, ih,
      Program.isXFree_comp, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨hp, hψ₀⟩, ⟨_, hδ⟩, hψ, htl⟩ => ⟨hp, hψ₀, ⟨hδ, hψ⟩, htl⟩,
      fun ⟨hp, hψ₀, ⟨hδ, hψ⟩, htl⟩ => ⟨⟨hp, hψ₀⟩, ⟨hp, hδ⟩, hψ, htl⟩⟩

theorem isPDL_diaPrefixDisj (pfx : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    (diaPrefixDisj pfx ψ₀ rest).IsPDL ↔
      pfx.IsPDL ∧ ψ₀.IsPDL ∧ ∀ p ∈ rest, p.1.IsPDL ∧ p.2.IsPDL := by
  induction rest generalizing pfx ψ₀ with
  | nil => simp
  | cons hd tl ih =>
    let (δ, ψ) := hd
    simp only [diaPrefixDisj_cons, Formula.isPDL_or, Formula.isPDL_dia, ih,
      Program.isPDL_comp, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨hp, hψ₀⟩, ⟨_, hδ⟩, hψ, htl⟩ => ⟨hp, hψ₀, ⟨hδ, hψ⟩, htl⟩,
      fun ⟨hp, hψ₀, ⟨hδ, hψ⟩, htl⟩ => ⟨⟨hp, hψ₀⟩, ⟨hp, hδ⟩, hψ, htl⟩⟩

/-- Negation duality between `boxPrefixConj` and `diaPrefixDisj`. -/
theorem negNNF_boxPrefixConj (pfx : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    (boxPrefixConj pfx ψ₀ rest).negNNF =
      diaPrefixDisj pfx ψ₀.negNNF (rest.map fun p => (p.1, p.2.negNNF)) := by
  induction rest generalizing pfx ψ₀ with
  | nil => simp
  | cons hd tl ih =>
    let (γ, ψ) := hd
    simp [ih]

private theorem boxPrefixConj_congr_pfx {p q : Program PropAtom Var AtomProg}
    (hpq : Program.SemEquiv.{u, v, w, t} p q) (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    Formula.SemEquiv.{u, v, w, t} (boxPrefixConj p ψ₀ rest) (boxPrefixConj q ψ₀ rest) := by
  induction rest generalizing p q ψ₀ with
  | nil =>
    exact Formula.SemEquiv.box_congr hpq (Formula.SemEquiv.refl ψ₀)
  | cons hd tl ih =>
    let (γ, ψ) := hd
    exact Formula.SemEquiv.and_congr
      (Formula.SemEquiv.box_congr hpq (Formula.SemEquiv.refl ψ₀))
      (ih (Program.SemEquiv.comp_congr hpq (Program.SemEquiv.refl γ)) ψ)

private theorem diaPrefixDisj_congr_pfx {p q : Program PropAtom Var AtomProg}
    (hpq : Program.SemEquiv.{u, v, w, t} p q) (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    Formula.SemEquiv.{u, v, w, t} (diaPrefixDisj p ψ₀ rest) (diaPrefixDisj q ψ₀ rest) := by
  induction rest generalizing p q ψ₀ with
  | nil =>
    exact Formula.SemEquiv.dia_congr hpq (Formula.SemEquiv.refl ψ₀)
  | cons hd tl ih =>
    let (δ, ψ) := hd
    exact Formula.SemEquiv.or_congr
      (Formula.SemEquiv.dia_congr hpq (Formula.SemEquiv.refl ψ₀))
      (ih (Program.SemEquiv.comp_congr hpq (Program.SemEquiv.refl δ)) ψ)

/-- Factoring out the leading box modality `[α]` from `boxPrefixConj (α ; β) ψ₀ rest` via E1
and E3 (step (6) → (7) in the proof of Theorem 1, `body-eq-solutions.tex`, lines 60--66). -/
theorem semEquiv_boxPrefixConj_comp (α β : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    Formula.SemEquiv.{u, v, w, t}
      (boxPrefixConj (α.comp β) ψ₀ rest)
      (.box α (boxPrefixConj β ψ₀ rest)) := by
  induction rest generalizing β ψ₀ with
  | nil => exact (equiv_E1 α β ψ₀).symm
  | cons hd tl ih =>
    let (γ, ψ) := hd
    have h₁ := (equiv_E1.{u, v, w, t} α β ψ₀).symm
    have h₂ := boxPrefixConj_congr_pfx.{u, v, w, t} (Program.semEquiv_comp_assoc α β γ) ψ tl
    have h₃ := ih (β.comp γ) ψ
    exact (Formula.SemEquiv.and_congr h₁ (h₂.trans h₃)).trans
      (equiv_E3 α (.box β ψ₀) (boxPrefixConj (β.comp γ) ψ tl)).symm

/-- Dual factoring of the leading diamond modality `⟨α⟩` from `diaPrefixDisj (α ; β) ψ₀ rest`
via E6 and E8. -/
theorem semEquiv_diaPrefixDisj_comp (α β : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    Formula.SemEquiv.{u, v, w, t}
      (diaPrefixDisj (α.comp β) ψ₀ rest)
      (.dia α (diaPrefixDisj β ψ₀ rest)) := by
  induction rest generalizing β ψ₀ with
  | nil => exact (equiv_E6 α β ψ₀).symm
  | cons hd tl ih =>
    let (δ, ψ) := hd
    have h₁ := (equiv_E6.{u, v, w, t} α β ψ₀).symm
    have h₂ := diaPrefixDisj_congr_pfx.{u, v, w, t} (Program.semEquiv_comp_assoc α β δ) ψ tl
    have h₃ := ih (β.comp δ) ψ
    exact (Formula.SemEquiv.or_congr h₁ (h₂.trans h₃)).trans
      (equiv_E8 α (.dia β ψ₀) (diaPrefixDisj (β.comp δ) ψ tl)).symm

/-! ### Unified box-chain and diamond-chain solutions and Equations (5)--(9) -/

/-- Unified explicit box-chain fixed-point solution
`[(γ₀ ; ... ; γₙ)*] ⋀_{j=0}^n [γ₀ ; ... ; γⱼ] ψⱼ`. -/
def boxChainSolution (γ₀ : Program PropAtom Var AtomProg) (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    Formula PropAtom Var AtomProg :=
  .box (Program.compChainLeft γ₀ (rest.map Prod.fst)).star (boxPrefixConj γ₀ ψ₀ rest)

/-- Unified explicit diamond-chain fixed-point solution
`⟨(δ₀ ; ... ; δₙ)*⟩ ⋁_{j=0}^n ⟨δ₀ ; ... ; δⱼ⟩ ψⱼ`. -/
def diaChainSolution (δ₀ : Program PropAtom Var AtomProg) (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    Formula PropAtom Var AtomProg :=
  .dia (Program.compChainLeft δ₀ (rest.map Prod.fst)).star (diaPrefixDisj δ₀ ψ₀ rest)

/-- Intermediate unfolded formula `boxPrefixConj γ₀ ψ₀ rest ∧ [γ₀ ; ... ; γₙ] θ`, corresponding
to Equations (6) and `χ` in Equation (8) (`body-eq-solutions.tex`, lines 65--67). -/
def boxStepTail (γ₀ : Program PropAtom Var AtomProg) (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) : Formula PropAtom Var AtomProg :=
  (boxPrefixConj γ₀ ψ₀ rest).and (.box (Program.compChainLeft γ₀ (rest.map Prod.fst)) θ)

/-- Dual intermediate unfolded formula `diaPrefixDisj δ₀ ψ₀ rest ∨ ⟨δ₀ ; ... ; δₙ⟩ θ`. -/
def diaStepTail (δ₀ : Program PropAtom Var AtomProg) (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) : Formula PropAtom Var AtomProg :=
  (diaPrefixDisj δ₀ ψ₀ rest).or (.dia (Program.compChainLeft δ₀ (rest.map Prod.fst)) θ)

theorem boxChainSolution_def (γ₀ : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    boxChainSolution γ₀ ψ₀ rest =
      .box (Program.compChainLeft γ₀ (rest.map Prod.fst)).star (boxPrefixConj γ₀ ψ₀ rest) := by rfl

theorem diaChainSolution_def (δ₀ : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    diaChainSolution δ₀ ψ₀ rest =
      .dia (Program.compChainLeft δ₀ (rest.map Prod.fst)).star (diaPrefixDisj δ₀ ψ₀ rest) := by rfl

theorem isXFree_boxChainSolution {x : Var} {γ₀ : Program PropAtom Var AtomProg}
    {ψ₀ : Formula PropAtom Var AtomProg}
    {rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)}
    (hγ₀ : γ₀.IsXFree x) (hψ₀ : ψ₀.IsXFree x)
    (hrest : ∀ p ∈ rest, p.1.IsXFree x ∧ p.2.IsXFree x) :
    (boxChainSolution γ₀ ψ₀ rest).IsXFree x := by
  rw [boxChainSolution_def, Formula.isXFree_box, Program.isXFree_star,
    Program.isXFree_compChainLeft, isXFree_boxPrefixConj]
  refine ⟨⟨hγ₀, ?_⟩, hγ₀, hψ₀, hrest⟩
  intro β hβ
  rcases List.mem_map.mp hβ with ⟨p, hp, rfl⟩
  exact (hrest p hp).1

theorem isPDL_boxChainSolution {γ₀ : Program PropAtom Var AtomProg}
    {ψ₀ : Formula PropAtom Var AtomProg}
    {rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)}
    (hγ₀ : γ₀.IsPDL) (hψ₀ : ψ₀.IsPDL)
    (hrest : ∀ p ∈ rest, p.1.IsPDL ∧ p.2.IsPDL) :
    (boxChainSolution γ₀ ψ₀ rest).IsPDL := by
  rw [boxChainSolution_def, Formula.isPDL_box, Program.isPDL_star,
    Program.isPDL_compChainLeft, isPDL_boxPrefixConj]
  refine ⟨⟨hγ₀, ?_⟩, hγ₀, hψ₀, hrest⟩
  intro β hβ
  rcases List.mem_map.mp hβ with ⟨p, hp, rfl⟩
  exact (hrest p hp).1

theorem isXFree_diaChainSolution {x : Var} {δ₀ : Program PropAtom Var AtomProg}
    {ψ₀ : Formula PropAtom Var AtomProg}
    {rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)}
    (hδ₀ : δ₀.IsXFree x) (hψ₀ : ψ₀.IsXFree x)
    (hrest : ∀ p ∈ rest, p.1.IsXFree x ∧ p.2.IsXFree x) :
    (diaChainSolution δ₀ ψ₀ rest).IsXFree x := by
  rw [diaChainSolution_def, Formula.isXFree_dia, Program.isXFree_star,
    Program.isXFree_compChainLeft, isXFree_diaPrefixDisj]
  refine ⟨⟨hδ₀, ?_⟩, hδ₀, hψ₀, hrest⟩
  intro β hβ
  rcases List.mem_map.mp hβ with ⟨p, hp, rfl⟩
  exact (hrest p hp).1

theorem isPDL_diaChainSolution {δ₀ : Program PropAtom Var AtomProg}
    {ψ₀ : Formula PropAtom Var AtomProg}
    {rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)}
    (hδ₀ : δ₀.IsPDL) (hψ₀ : ψ₀.IsPDL)
    (hrest : ∀ p ∈ rest, p.1.IsPDL ∧ p.2.IsPDL) :
    (diaChainSolution δ₀ ψ₀ rest).IsPDL := by
  rw [diaChainSolution_def, Formula.isPDL_dia, Program.isPDL_star,
    Program.isPDL_compChainLeft, isPDL_diaPrefixDisj]
  refine ⟨⟨hδ₀, ?_⟩, hδ₀, hψ₀, hrest⟩
  intro β hβ
  rcases List.mem_map.mp hβ with ⟨p, hp, rfl⟩
  exact (hrest p hp).1

/-- Step (6) → (7) → (8) → (9) (`body-eq-solutions.tex`, lines 65--70): by repeated application
of E1, E3, and E2, `boxStepTail γ₀ ψ₀ rest θ ≡ boxDiaChain ((γ₀, ψ₀) :: rest) θ`. -/
theorem semEquiv_boxStepTail_boxDiaChain (γ₀ : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t}
      (boxStepTail γ₀ ψ₀ rest θ)
      (boxDiaChain ((γ₀, ψ₀) :: rest) θ) := by
  induction rest generalizing γ₀ ψ₀ with
  | nil =>
    rw [boxDiaChain_cons, boxDiaChain_nil]
    have hE3 := (equiv_E3.{u, v, w, t} γ₀ ψ₀ θ).symm
    have hE2 := Formula.SemEquiv.box_congr (Program.SemEquiv.refl γ₀) (equiv_E2.{u, v, w, t} ψ₀ θ)
    exact hE3.trans hE2
  | cons hd tl ih =>
    let (γ₁, ψ₁) := hd
    have hAssoc : Formula.SemEquiv.{u, v, w, t}
        (boxStepTail γ₀ ψ₀ ((γ₁, ψ₁) :: tl) θ)
        ((Formula.box γ₀ ψ₀).and
          ((boxPrefixConj (γ₀.comp γ₁) ψ₁ tl).and
            (.box (Program.compChainLeft (γ₀.comp γ₁) (tl.map Prod.fst)) θ))) := by
      rw [Formula.semEquiv_def]
      intro W M w
      simp only [boxStepTail, boxPrefixConj_cons, List.map_cons, Program.compChainLeft_cons,
        Formula.sat_and, and_assoc]
    have hE1_tail : Formula.SemEquiv.{u, v, w, t}
        (.box (Program.compChainLeft (γ₀.comp γ₁) (tl.map Prod.fst)) θ)
        (.box γ₀ (.box (Program.compChainLeft γ₁ (tl.map Prod.fst)) θ)) :=
      (Formula.SemEquiv.box_congr
        (Program.semEquiv_compChainLeft_comp γ₀ γ₁ (tl.map Prod.fst))
        (Formula.SemEquiv.refl θ)).trans (equiv_E1 γ₀ _ θ).symm
    have hInner := Formula.SemEquiv.and_congr
      (semEquiv_boxPrefixConj_comp.{u, v, w, t} γ₀ γ₁ ψ₁ tl) hE1_tail
    have hE3_inner := (equiv_E3.{u, v, w, t} γ₀ (boxPrefixConj γ₁ ψ₁ tl)
      (.box (Program.compChainLeft γ₁ (tl.map Prod.fst)) θ)).symm
    have hE3_outer := (equiv_E3.{u, v, w, t} γ₀ ψ₀ (boxStepTail γ₁ ψ₁ tl θ)).symm
    have hStep3 : Formula.SemEquiv.{u, v, w, t}
        (boxStepTail γ₀ ψ₀ ((γ₁, ψ₁) :: tl) θ)
        (.box γ₀ (ψ₀.and (boxStepTail γ₁ ψ₁ tl θ))) :=
      hAssoc.trans
        ((Formula.SemEquiv.and_congr (Formula.SemEquiv.refl _) (hInner.trans hE3_inner)).trans
          hE3_outer)
    have hStep4 : Formula.SemEquiv.{u, v, w, t}
        (.box γ₀ (ψ₀.and (boxStepTail γ₁ ψ₁ tl θ)))
        (.box γ₀ (.dia (.test ψ₀) (boxStepTail γ₁ ψ₁ tl θ))) :=
      Formula.SemEquiv.box_congr (Program.SemEquiv.refl γ₀) (equiv_E2 ψ₀ _)
    have hIH : Formula.SemEquiv.{u, v, w, t}
        (.box γ₀ (.dia (.test ψ₀) (boxStepTail γ₁ ψ₁ tl θ)))
        (boxDiaChain ((γ₀, ψ₀) :: (γ₁, ψ₁) :: tl) θ) := by
      rw [boxDiaChain_cons]
      exact Formula.SemEquiv.box_congr (Program.SemEquiv.refl γ₀)
        (Formula.SemEquiv.dia_congr (Program.SemEquiv.refl (.test ψ₀)) (ih γ₁ ψ₁))
    exact (hStep3.trans hStep4).trans hIH

/-- Complete fixed-point identity for `boxChainSolution` (Equations (5)--(9),
`body-eq-solutions.tex`, lines 64--70): applying E4 followed by
`semEquiv_boxStepTail_boxDiaChain`. -/
theorem semEquiv_boxChainSolution (γ₀ : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    Formula.SemEquiv.{u, v, w, t}
      (boxChainSolution γ₀ ψ₀ rest)
      (boxDiaChain ((γ₀, ψ₀) :: rest) (boxChainSolution γ₀ ψ₀ rest)) :=
  (equiv_E4 (Program.compChainLeft γ₀ (rest.map Prod.fst)) (boxPrefixConj γ₀ ψ₀ rest)).trans
    (semEquiv_boxStepTail_boxDiaChain γ₀ ψ₀ rest (boxChainSolution γ₀ ψ₀ rest))

/-- Dual induction step: by repeated application of E6 and E8,
`diaStepTail δ₀ ψ₀ rest θ ≡ diaOrChain ((δ₀, ψ₀) :: rest) θ`. -/
theorem semEquiv_diaStepTail_diaOrChain (δ₀ : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg))
    (θ : Formula PropAtom Var AtomProg) :
    Formula.SemEquiv.{u, v, w, t}
      (diaStepTail δ₀ ψ₀ rest θ)
      (diaOrChain ((δ₀, ψ₀) :: rest) θ) := by
  induction rest generalizing δ₀ ψ₀ with
  | nil =>
    rw [diaOrChain_cons, diaOrChain_nil]
    exact (equiv_E8.{u, v, w, t} δ₀ ψ₀ θ).symm
  | cons hd tl ih =>
    let (δ₁, ψ₁) := hd
    have hAssoc : Formula.SemEquiv.{u, v, w, t}
        (diaStepTail δ₀ ψ₀ ((δ₁, ψ₁) :: tl) θ)
        ((Formula.dia δ₀ ψ₀).or
          ((diaPrefixDisj (δ₀.comp δ₁) ψ₁ tl).or
            (.dia (Program.compChainLeft (δ₀.comp δ₁) (tl.map Prod.fst)) θ))) := by
      rw [Formula.semEquiv_def]
      intro W M w
      simp only [diaStepTail, diaPrefixDisj_cons, List.map_cons, Program.compChainLeft_cons,
        Formula.sat_or, or_assoc]
    have hE6_tail : Formula.SemEquiv.{u, v, w, t}
        (.dia (Program.compChainLeft (δ₀.comp δ₁) (tl.map Prod.fst)) θ)
        (.dia δ₀ (.dia (Program.compChainLeft δ₁ (tl.map Prod.fst)) θ)) :=
      (Formula.SemEquiv.dia_congr
        (Program.semEquiv_compChainLeft_comp δ₀ δ₁ (tl.map Prod.fst))
        (Formula.SemEquiv.refl θ)).trans (equiv_E6 δ₀ _ θ).symm
    have hInner := Formula.SemEquiv.or_congr
      (semEquiv_diaPrefixDisj_comp.{u, v, w, t} δ₀ δ₁ ψ₁ tl) hE6_tail
    have hE8_inner := (equiv_E8.{u, v, w, t} δ₀ (diaPrefixDisj δ₁ ψ₁ tl)
      (.dia (Program.compChainLeft δ₁ (tl.map Prod.fst)) θ)).symm
    have hE8_outer := (equiv_E8.{u, v, w, t} δ₀ ψ₀ (diaStepTail δ₁ ψ₁ tl θ)).symm
    have hStep : Formula.SemEquiv.{u, v, w, t}
        (diaStepTail δ₀ ψ₀ ((δ₁, ψ₁) :: tl) θ)
        (.dia δ₀ (ψ₀.or (diaStepTail δ₁ ψ₁ tl θ))) :=
      hAssoc.trans
        ((Formula.SemEquiv.or_congr (Formula.SemEquiv.refl _) (hInner.trans hE8_inner)).trans
          hE8_outer)
    rw [diaOrChain_cons]
    exact hStep.trans
      (Formula.SemEquiv.dia_congr (Program.SemEquiv.refl δ₀)
        (Formula.SemEquiv.or_congr (Formula.SemEquiv.refl ψ₀) (ih δ₁ ψ₁)))

/-- Complete fixed-point identity for `diaChainSolution`: applying E9 followed by
`semEquiv_diaStepTail_diaOrChain`. -/
theorem semEquiv_diaChainSolution (δ₀ : Program PropAtom Var AtomProg)
    (ψ₀ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg)) :
    Formula.SemEquiv.{u, v, w, t}
      (diaChainSolution δ₀ ψ₀ rest)
      (diaOrChain ((δ₀, ψ₀) :: rest) (diaChainSolution δ₀ ψ₀ rest)) :=
  (equiv_E9 (Program.compChainLeft δ₀ (rest.map Prod.fst)) (diaPrefixDisj δ₀ ψ₀ rest)).trans
    (semEquiv_diaStepTail_diaOrChain δ₀ ψ₀ rest (diaChainSolution δ₀ ψ₀ rest))

/-! ### Explicit solution formulae `λ₁`, `λ₂`, `λ₃`, `λ₄` (`body-eq-solutions.tex`, L40--49) -/

/-- Explicit solution `λ₁` (`body-eq-solutions.tex:40`) for `φ(x) ∈ Π_{2n}^x` with
variable-free side formulae. -/
def lambda1 (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) : Formula PropAtom Var AtomProg :=
  boxChainSolution (.test φ₁.negNNF) ψ₁
    (rest.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2))

/-- Explicit solution `λ₂` (`body-eq-solutions.tex:42`) for `φ(x) ∈ Π_{2n+1}^x` with
variable-free side formulae. -/
def lambda2 (α₁ : Program PropAtom Var AtomProg) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) : Formula PropAtom Var AtomProg :=
  boxChainSolution (α₁.comp (.test φ₁.negNNF)) ψ₁
    (rest.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2))

/-- Repaired explicit solution `λ₁` for arbitrary `L_x` formulae in `Π_{2n}^x` (allowing extra
variables `y ≠ x`), replacing `φ̄ᵢ?` with PDL-definable exact negation `([φᵢ?]⊥)?`. -/
def lambda1True (p₀ : PropAtom) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) : Formula PropAtom Var AtomProg :=
  boxChainSolution (.test (φ₁.trueNeg p₀)) ψ₁
    (rest.map fun l => (l.1.comp (.test (l.2.1.trueNeg p₀)), l.2.2))

/-- Repaired explicit solution `λ₂` for arbitrary `L_x` formulae in `Π_{2n+1}^x` (allowing extra
variables `y ≠ x`), replacing `φ̄ᵢ?` with PDL-definable exact negation `([φᵢ?]⊥)?`. -/
def lambda2True (p₀ : PropAtom) (α₁ : Program PropAtom Var AtomProg)
    (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) : Formula PropAtom Var AtomProg :=
  boxChainSolution (α₁.comp (.test (φ₁.trueNeg p₀))) ψ₁
    (rest.map fun l => (l.1.comp (.test (l.2.1.trueNeg p₀)), l.2.2))

/-- Repaired explicit solution `λ₃` (`body-eq-solutions.tex:46`; Erratum 3) for `ψ(x) ∈ Σ_{2n}^x`
in Equation (3) coordinates (`φᵢ?` instead of `φ̄ᵢ?`). Works for all `L_x` formulae. -/
def lambda3Repaired (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) : Formula PropAtom Var AtomProg :=
  diaChainSolution (.test φ₁) ψ₁ (rest.map fun l => (l.1.comp (.test l.2.1), l.2.2))

/-- Repaired explicit solution `λ₄` (`body-eq-solutions.tex:48`; Erratum 3) for
`ψ(x) ∈ Σ_{2n+1}^x` in Equation (3) coordinates (`φᵢ?` instead of `φ̄ᵢ?`). Works for all
`L_x` formulae. -/
def lambda4Repaired (α₁ : Program PropAtom Var AtomProg) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) : Formula PropAtom Var AtomProg :=
  diaChainSolution (α₁.comp (.test φ₁)) ψ₁ (rest.map fun l => (l.1.comp (.test l.2.1), l.2.2))

/-- Literal printed `λ₃` (`body-eq-solutions.tex:46`, retaining `φ̄ᵢ?` and `ψⱼ`; disproved in
`Errata.lean`). -/
def lambda3Lit (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) : Formula PropAtom Var AtomProg :=
  diaChainSolution (.test φ₁.negNNF) ψ₁
    (rest.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2))

/-- Literal printed `λ₄` (`body-eq-solutions.tex:48`, retaining `φ̄ᵢ?` and `ψⱼ`; disproved in
`Errata.lean`). -/
def lambda4Lit (α₁ : Program PropAtom Var AtomProg) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) : Formula PropAtom Var AtomProg :=
  diaChainSolution (α₁.comp (.test φ₁.negNNF)) ψ₁
    (rest.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2))

theorem lambda1_def (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    lambda1 φ₁ ψ₁ rest =
      boxChainSolution (.test φ₁.negNNF) ψ₁
        (rest.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2)) := by rfl

theorem lambda2_def (α₁ : Program PropAtom Var AtomProg) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    lambda2 α₁ φ₁ ψ₁ rest =
      boxChainSolution (α₁.comp (.test φ₁.negNNF)) ψ₁
        (rest.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2)) := by rfl

theorem lambda1True_def (p₀ : PropAtom) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    lambda1True p₀ φ₁ ψ₁ rest =
      boxChainSolution (.test (φ₁.trueNeg p₀)) ψ₁
        (rest.map fun l => (l.1.comp (.test (l.2.1.trueNeg p₀)), l.2.2)) := by rfl

theorem lambda2True_def (p₀ : PropAtom) (α₁ : Program PropAtom Var AtomProg)
    (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    lambda2True p₀ α₁ φ₁ ψ₁ rest =
      boxChainSolution (α₁.comp (.test (φ₁.trueNeg p₀))) ψ₁
        (rest.map fun l => (l.1.comp (.test (l.2.1.trueNeg p₀)), l.2.2)) := by rfl

theorem lambda3Repaired_def (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    lambda3Repaired φ₁ ψ₁ rest =
      diaChainSolution (.test φ₁) ψ₁ (rest.map fun l => (l.1.comp (.test l.2.1), l.2.2)) := by rfl

theorem lambda4Repaired_def (α₁ : Program PropAtom Var AtomProg)
    (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    lambda4Repaired α₁ φ₁ ψ₁ rest =
      diaChainSolution (α₁.comp (.test φ₁)) ψ₁
        (rest.map fun l => (l.1.comp (.test l.2.1), l.2.2)) := by rfl

theorem lambda3Lit_def (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    lambda3Lit φ₁ ψ₁ rest =
      diaChainSolution (.test φ₁.negNNF) ψ₁
        (rest.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2)) := by rfl

theorem lambda4Lit_def (α₁ : Program PropAtom Var AtomProg) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    lambda4Lit α₁ φ₁ ψ₁ rest =
      diaChainSolution (α₁.comp (.test φ₁.negNNF)) ψ₁
        (rest.map fun l => (l.1.comp (.test l.2.1.negNNF), l.2.2)) := by rfl

/-- Exact syntactic duality: negating `λ₁` gives `lambda3Repaired` on the negated layer
components. -/
theorem negNNF_lambda1 (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    (lambda1 φ₁ ψ₁ rest).negNNF =
      lambda3Repaired φ₁.negNNF ψ₁.negNNF
        (rest.map fun l => (l.1, l.2.1.negNNF, l.2.2.negNNF)) := by
  simp only [lambda1_def, lambda3Repaired_def, boxChainSolution_def, diaChainSolution_def,
    Formula.negNNF_box, negNNF_boxPrefixConj, List.map_map]
  rfl

/-- Exact syntactic duality: negating `λ₂` gives `lambda4Repaired` on the negated layer
components. -/
theorem negNNF_lambda2 (α₁ : Program PropAtom Var AtomProg) (φ₁ ψ₁ : Formula PropAtom Var AtomProg)
    (rest : List (Program PropAtom Var AtomProg × Formula PropAtom Var AtomProg ×
      Formula PropAtom Var AtomProg)) :
    (lambda2 α₁ φ₁ ψ₁ rest).negNNF =
      lambda4Repaired α₁ φ₁.negNNF ψ₁.negNNF
        (rest.map fun l => (l.1, l.2.1.negNNF, l.2.2.negNNF)) := by
  simp only [lambda2_def, lambda4Repaired_def, boxChainSolution_def, diaChainSolution_def,
    Formula.negNNF_box, negNNF_boxPrefixConj, List.map_map]
  rfl

end Papers.arxiv_2412_04012

end
