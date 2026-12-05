module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Marin, "Counting Polyominoes in a Rectangle b x h", arXiv:2406.16413 (v1),
https://arxiv.org/abs/2406.16413v1, EPTCS 403 (2024), pp. 145-149, DOI: 10.4204/EPTCS.403.30.
Original paper copyright (c) 2024 Louis Marin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2406_16413.Bijection

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Transfer Matrix, Linear Recurrence, Rational Generating Function $G_b$, and $b = 2$ Formula

This module establishes the enumerative consequences of Marin's automaton $\mathcal{A}_b$
(Section 1, lines 126–134, and Section 3, lines 346–350):

1. **Transfer matrix of $\mathcal{A}_b$**: for every width $b \in \mathbb{N}$, let
   $M_b \in \mathrm{Mat}_{Q_b \times Q_b}(\mathbb{Z})$ be the transition matrix counting
   letters $u \in \Sigma_b$ taking state $q_1$ to state $q_2$. We prove that for every
   height $h \in \mathbb{N}$, the number of inscribed polyominoes in a $b \times h$ rectangle
   equals the bilinear entry $\sum_{q \in F_b} (M_b^h)_{q_{0,b}, q}$.
2. **General linear recurrence for fixed $b$** (Section 1, line 126): by the Cayley–Hamilton
   theorem applied to $M_b$, the sequence $h \mapsto |\mathrm{InscribedPolyomino}(b, h)|$
   (as a sequence in $\mathbb{Z}$) satisfies a homogeneous linear recurrence relation of order
   $|Q_b|$ with integer coefficients (`LinearRecurrence.IsSolution`), and its formal generating
   series $G_b^{\mathrm{pos}}(x) = \sum_{h \ge 0} a_b(h)\,x^h \in \mathbb{Z}\llbracket X \rrbracket$
   (and $G_b(x) = 1 + G_b^{\mathrm{pos}}(x)$) is rational, annihilated by the reversed
   characteristic polynomial $Q_b^{\mathrm{den}}(X)$ with constant term $1$ (a unit in
   $\mathbb{Z}\llbracket X \rrbracket$).
3. **Exact formula for $b = 2$ (Section 1, lines 130–134, OEIS A034182)**:
   we prove from the exact $6$-state automaton $\mathcal{A}_2$ that for every $h \ge 1$ the
   inscribed polyomino count $a_2(h)$ satisfies:
   - $a_2(1) = 1$, $a_2(2) = 5$, $a_2(3) = 15$, $a_2(4) = 39$, $a_2(5) = 97$, $a_2(6) = 237$;
   - the order-$3$ linear recurrence $a_2(h + 3) = 3 a_2(h + 2) - a_2(h + 1) - a_2(h)$ for all
     $h \ge 1$;
   - the exact formal power-series identity for $G_2(x) = 1 + \sum_{h \ge 1} a_2(h)\,x^h$:
     $$
       (x - 1)(x^2 + 2x - 1) \cdot G_2(x) = 2x^3 + 3x^2 - 2x + 1
     $$
     in $\mathbb{Z}\llbracket X \rrbracket$ (with $(x - 1)(x^2 + 2x - 1)$ a unit in
     $\mathbb{Z}\llbracket X \rrbracket$, and equivalently
     $(1 - 3x + x^2 + x^3) \cdot \sum_{h \ge 1} a_2(h)\,x^h = x(1 + x)^2$).

## Main declarations

- `transferMatrix`: the integer transition matrix $M_b$ on `AutomatonState b`.
- `card_inscribedPolyomino_eq_sum_transferMatrix_pow`: for every $b, h$,
  the number of inscribed polyominoes in $b \times h$ equals
  $\sum_{q \in F_b} (M_b^h)_{q_{0,b}, q}$.
- `transferLinearRecurrence`,
  `inscribedPolyomino_isSolution_linearRecurrence`: for every fixed
  $b \in \mathbb{N}$, the sequence $h \mapsto |\mathrm{InscribedPolyomino}(b, h)|$ satisfies an
  explicit homogeneous `LinearRecurrence ℤ` of order $|Q_b|$.
- `inscribedPolyominoSeries`, `inscribedPolyominoGenFun`, `transferDenomPoly`,
  `isUnit_transferDenomPoly`, `inscribedPolyominoSeries_rational`,
  `inscribedPolyominoGenFun_rational`: the formal generating functions and
  their polynomial-annihilation rationality theorems with unit denominator.
- `inscribedPolyomino_widthTwo_recurrence`,
  `isUnit_widthTwo_denom`,
  `inscribedPolyomino_widthTwo_genFun`: exact proof of the $b = 2$ recurrence
  and rational generating function $G_2$ (Section 1, line 132).

## Source correspondence

- `main.tex` (arXiv:2406.16413v1), Section 1 (lines 126–134):
  linear recurrence for fixed $b$ and variable $h$, generating function $G_b$, and exact formula
  for $G_2 = (2x^3 + 3x^2 - 2x + 1) / ((x - 1)(x^2 + 2x - 1))$ (OEIS A034182).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16413

open scoped BigOperators PowerSeries Matrix
open Combinatorics.Grid

/-! ### Transfer Matrix of $\mathcal{A}_b$ and Matrix-Power Enumeration -/

section TransferMatrix

/-- The integer transfer matrix $M_b \in \mathrm{Mat}_{Q_b \times Q_b}(\mathbb{Z})$ of Marin's
automaton $\mathcal{A}_b$: entry $(q_1, q_2)$ counts the number of rows $u \in \Sigma_b$ such
that $\delta_b(q_1, u) = q_2$. -/
def transferMatrix (b : ℕ) : Matrix (AutomatonState b) (AutomatonState b) ℤ :=
  Matrix.of fun q₁ q₂ ↦
    ((Finset.univ.filter fun u : PolyominoRow b ↦ transitionPartial q₁ u = some q₂).card : ℤ)

/-- Definitional unfolding of `transferMatrix`. -/
lemma transferMatrix_def (b : ℕ) (q₁ q₂ : AutomatonState b) :
    transferMatrix b q₁ q₂ =
      ((Finset.univ.filter fun u : PolyominoRow b ↦ transitionPartial q₁ u = some q₂).card : ℤ) :=
  rfl

/-- Number of stacks of length $h$ in $\Sigma_b^*$ driving $\mathcal{A}_b$ from state $q_1$ to
state $q_2$. -/
def pathCount (b : ℕ) (q₁ q₂ : AutomatonState b) (h : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin h → PolyominoRow b ↦
    (polyominoDFA b).evalFrom (some q₁) (List.ofFn f) = some q₂).card

/-- Definitional unfolding of `pathCount`. -/
lemma pathCount_def (b : ℕ) (q₁ q₂ : AutomatonState b) (h : ℕ) :
    pathCount b q₁ q₂ h =
      (Finset.univ.filter fun f : Fin h → PolyominoRow b ↦
        (polyominoDFA b).evalFrom (some q₁) (List.ofFn f) = some q₂).card := rfl

/-- Exact matrix-power evaluation: for all $b, h \in \mathbb{N}$ and all states $q_1, q_2 \in Q_b$,
`((transferMatrix b) ^ h) q₁ q₂ = pathCount b q₁ q₂ h`. -/
theorem transferMatrix_pow_eq_pathCount (b h : ℕ) (q₁ q₂ : AutomatonState b) :
    ((transferMatrix b) ^ h) q₁ q₂ = (pathCount b q₁ q₂ h : ℤ) := by
  induction h generalizing q₂ with
  | zero =>
    rw [pow_zero, Matrix.one_apply, pathCount_def]
    by_cases heq : q₁ = q₂
    · subst heq
      rw [ite_eq_left rfl]
      have hfilt : (Finset.univ.filter fun f : Fin 0 → PolyominoRow b ↦
          (polyominoDFA b).evalFrom (some q₁) (List.ofFn f) = some q₁) = Finset.univ := by
        ext f; simp
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
      rfl
    · rw [ite_eq_right heq]
      have hfilt : (Finset.univ.filter fun f : Fin 0 → PolyominoRow b ↦
          (polyominoDFA b).evalFrom (some q₁) (List.ofFn f) = some q₂) = ∅ := by
        ext f; simp [heq]
      rw [hfilt, Finset.card_empty]
      rfl
  | succ h ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, transferMatrix_def, ← Nat.cast_mul]
    rw [← Nat.cast_sum]
    congr 1
    rw [pathCount_def]
    have hbij :
        (Finset.univ.filter fun f : Fin (h + 1) → PolyominoRow b ↦
          (polyominoDFA b).evalFrom (some q₁) (List.ofFn f) = some q₂).card =
        ∑ qm : AutomatonState b,
          pathCount b q₁ qm h *
            (Finset.univ.filter fun u : PolyominoRow b ↦
              transitionPartial qm u = some q₂).card := by
      have hofFn_snoc : ∀ (f : Fin (h + 1) → PolyominoRow b),
          List.ofFn f = List.ofFn (Fin.init f) ++ [f (Fin.last h)] := by
        intro f
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      have hsnoc_eval : ∀ (f : Fin (h + 1) → PolyominoRow b),
          (polyominoDFA b).evalFrom (some q₁) (List.ofFn f) =
            automatonStep ((polyominoDFA b).evalFrom (some q₁) (List.ofFn (Fin.init f)))
              (f (Fin.last h)) := by
        intro f
        rw [hofFn_snoc f, DFA.evalFrom_append_singleton, polyominoDFA_step]
      let e : (Fin (h + 1) → PolyominoRow b) ≃ (Fin h → PolyominoRow b) × PolyominoRow b :=
        { toFun := fun f ↦ (Fin.init f, f (Fin.last h))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun f ↦ Fin.snoc_init_self f
          right_inv := fun ⟨g, u⟩ ↦ Prod.ext (by funext i; simp [Fin.init]) (by simp) }
      have hmap :
          (Finset.univ.filter fun f : Fin (h + 1) → PolyominoRow b ↦
            (polyominoDFA b).evalFrom (some q₁) (List.ofFn f) = some q₂).map e.toEmbedding =
          Finset.univ.filter fun p : (Fin h → PolyominoRow b) × PolyominoRow b ↦
            automatonStep ((polyominoDFA b).evalFrom (some q₁) (List.ofFn p.1)) p.2 = some q₂ := by
        ext ⟨g, u⟩
        simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : Fin.init (e.symm (g, u)) = g := congrArg Prod.fst (e.right_inv (g, u))
        have h2 : e.symm (g, u) (Fin.last h) = u := congrArg Prod.snd (e.right_inv (g, u))
        rw [hsnoc_eval (e.symm (g, u)), h1, h2]
      rw [← Finset.card_map e.toEmbedding, hmap]
      have hbiUnion :
          (Finset.univ.filter fun p : (Fin h → PolyominoRow b) × PolyominoRow b ↦
            automatonStep ((polyominoDFA b).evalFrom (some q₁) (List.ofFn p.1)) p.2 = some q₂) =
          Finset.univ.biUnion fun qm : AutomatonState b ↦
            (Finset.univ.filter fun g : Fin h → PolyominoRow b ↦
              (polyominoDFA b).evalFrom (some q₁) (List.ofFn g) = some qm) ×ˢ
            (Finset.univ.filter fun u : PolyominoRow b ↦
              transitionPartial qm u = some q₂) := by
        ext ⟨g, u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product]
        constructor
        · intro hstep
          cases h0 : (polyominoDFA b).evalFrom (some q₁) (List.ofFn g) with
          | none => rw [h0, automatonStep_none] at hstep; cases hstep
          | some qm =>
            rw [h0, automatonStep_some] at hstep
            exact ⟨qm, rfl, hstep⟩
        · rintro ⟨qm, h0, htr⟩
          rw [h0, automatonStep_some, htr]
      rw [hbiUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun qm _ ↦ ?_
        rw [Finset.card_product, pathCount_def]
      · intro qm₁ _ qm₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨g, u⟩ h₁ h₂
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (Option.some.inj (h₁.1.symm.trans h₂.1))
    rw [hbij]

/-- **Transfer-Matrix Counting Formula**: for every width $b \in \mathbb{N}$ and height
$h \in \mathbb{N}$, the number of polyominoes inscribed in a $b \times h$ rectangle equals the
sum of entries of $M_b^h$ from the initial state $q_{0, b}$ to all accepting states $q \in F_b$:
$$
  |\mathrm{InscribedPolyomino}(b, h)| =
    \sum_{q \in F_b} \bigl(M_b^h\bigr)_{q_{0, b},\, q}.
$$ -/
theorem card_inscribedPolyomino_eq_sum_transferMatrix_pow (b h : ℕ) :
    (Fintype.card (InscribedPolyomino b h) : ℤ) =
      ∑ q ∈ Finset.univ.filter (AutomatonState.IsAccepting (b := b)),
        ((transferMatrix b) ^ h) (AutomatonState.initial b) q := by
  rw [card_inscribedPolyomino_eq_card_acceptedStack]
  simp_rw [transferMatrix_pow_eq_pathCount]
  rw [← Nat.cast_sum]
  congr 1
  let e : AcceptedStack b h ≃
      { f : Fin h → PolyominoRow b // List.ofFn f ∈ (polyominoDFA b).accepts } :=
    { toFun := fun ⟨rows, hlen, hacc⟩ ↦
        let f : Fin h → PolyominoRow b := fun k ↦ rows[k.1]'(hlen.symm ▸ k.2)
        have hof : List.ofFn f = rows := by
          apply List.ext_getElem
          · simp [hlen]
          · intro k hk1 hk2; simp [f]
        ⟨f, by rwa [hof]⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨List.ofFn f, List.length_ofFn, hf⟩
      left_inv := fun ⟨rows, hlen, _⟩ ↦ Subtype.ext (by
        apply List.ext_getElem
        · simp [hlen]
        · intro k hk1 hk2; simp)
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (by funext k; simp) }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have hbiUnion :
      (Finset.univ.filter fun f : Fin h → PolyominoRow b ↦
        List.ofFn f ∈ (polyominoDFA b).accepts) =
      (Finset.univ.filter (AutomatonState.IsAccepting (b := b))).biUnion
        (fun q ↦ Finset.univ.filter fun f : Fin h → PolyominoRow b ↦
          (polyominoDFA b).evalFrom (some (AutomatonState.initial b)) (List.ofFn f) = some q) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_accepts_polyominoDFA_iff, DFA.eval, polyominoDFA_start]
    exact ⟨fun ⟨q, hq, hacc⟩ ↦ ⟨q, hacc, hq⟩, fun ⟨q, hacc, hq⟩ ↦ ⟨q, hq, hacc⟩⟩
  rw [hbiUnion, Finset.card_biUnion]
  · rfl
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    exact hne (Option.some.inj (hf₁.symm.trans hf₂))

end TransferMatrix

/-! ### Linear Recurrence and Rational Generating Function for Any Width $b$ -/

section LinearRecurrenceTheorem

/-- The canonical homogeneous linear recurrence over $\mathbb{Z}$ associated to the characteristic
polynomial of the transfer matrix $M_b$: its order is $d = |Q_b|$ and its coefficients are
$c_k = -[X^k]\,\chi_{M_b}(X)$ for $k \in \mathrm{Fin}\,d$. -/
noncomputable def transferLinearRecurrence (b : ℕ) : LinearRecurrence ℤ where
  order := Fintype.card (AutomatonState b)
  coeffs := fun k ↦ -((transferMatrix b).charpoly.coeff k.1)

/-- **Marin's Linear Recurrence Theorem (Section 1, line 126)**: for every fixed width
$b \in \mathbb{N}$, the sequence $h \mapsto |\mathrm{InscribedPolyomino}(b, h)|$ (viewed in
$\mathbb{Z}$) is an exact solution of the homogeneous linear recurrence
`transferLinearRecurrence b` of order $|Q_b|$ coming from the characteristic polynomial of the
transfer matrix $M_b$. -/
theorem inscribedPolyomino_isSolution_linearRecurrence (b : ℕ) :
    (transferLinearRecurrence b).IsSolution
      (fun h ↦ (Fintype.card (InscribedPolyomino b h) : ℤ)) := by
  intro h
  set d := Fintype.card (AutomatonState b)
  set M := transferMatrix b
  set p := M.charpoly
  have hdeg : p.natDegree = d := Matrix.charpoly_natDegree_eq_dim M
  have hmon : p.Monic := Matrix.charpoly_monic M
  have hCH : Polynomial.aeval M p = 0 := Matrix.aeval_self_charpoly M
  -- Expand `p = X^d + ∑ k : Fin d, p.coeff k * X^k` via `Polynomial.as_sum_range_C_mul_X_pow`:
  have hpow_eq : M ^ d = ∑ k : Fin d, (-(p.coeff k.1)) • M ^ k.1 := by
    have hexp : p = ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
      rw [← hdeg]; exact p.as_sum_range_C_mul_X_pow
    have haeval :
        Polynomial.aeval M p =
          ∑ i ∈ Finset.range (d + 1), p.coeff i • M ^ i := by
      conv_lhs => rw [hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    rw [hCH] at haeval
    have hlead : p.coeff d = 1 := by rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
    rw [Finset.sum_range_succ, hlead, one_smul] at haeval
    have hsum_fin : ∑ i ∈ Finset.range d, p.coeff i • M ^ i =
        ∑ k : Fin d, p.coeff k.1 • M ^ k.1 := (Fin.sum_univ_eq_sum_range _ d).symm
    rw [hsum_fin] at haeval
    have hneg : M ^ d = -(∑ k : Fin d, p.coeff k.1 • M ^ k.1) := by
      have : (∑ k : Fin d, p.coeff k.1 • M ^ k.1) + M ^ d = 0 := haeval.symm
      exact eq_neg_of_add_eq_zero_right this
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_smul]
  -- Multiply on the left by `M ^ h`:
  have hMh : M ^ (h + d) = ∑ k : Fin d, (-(p.coeff k.1)) • M ^ (h + k.1) := by
    rw [pow_add, hpow_eq, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, ← pow_add]
  -- Evaluate at `(initial b, q)` and sum over accepting states `q ∈ F_b`:
  change (Fintype.card (InscribedPolyomino b (h + d)) : ℤ) =
    ∑ k : Fin d, (-(p.coeff k.1)) * (Fintype.card (InscribedPolyomino b (h + k.1)) : ℤ)
  simp only [card_inscribedPolyomino_eq_sum_transferMatrix_pow]
  rw [show transferMatrix b ^ (h + d) = M ^ (h + d) from rfl, hMh]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

/-- No polyomino can be inscribed in a rectangle of height $0$. -/
lemma card_inscribedPolyomino_zero (b : ℕ) :
    Fintype.card (InscribedPolyomino b 0) = 0 := by
  have : IsEmpty (InscribedPolyomino b 0) :=
    ⟨fun ⟨_, hP⟩ ↦ by have := hP.pos_dims; omega⟩
  exact Fintype.card_eq_zero

/-- The formal generating function $G_b^{\mathrm{pos}}(x) = \sum_{h \ge 0} a_b(h)\,x^h \in
\mathbb{Z}\llbracket X \rrbracket$ of polyominoes inscribed in a $b \times h$ rectangle. -/
noncomputable def inscribedPolyominoSeries (b : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun h ↦ (Fintype.card (InscribedPolyomino b h) : ℤ)

/-- Coefficient extraction on `inscribedPolyominoSeries`. -/
@[simp, grind =] lemma coeff_inscribedPolyominoSeries (b h : ℕ) :
    PowerSeries.coeff h (inscribedPolyominoSeries b) =
      (Fintype.card (InscribedPolyomino b h) : ℤ) :=
  PowerSeries.coeff_mk h _

/-- Marin's generating function $G_b(x) = 1 + \sum_{h \ge 1} a_b(h)\,x^h \in
\mathbb{Z}\llbracket X \rrbracket$ (Section 1, lines 130–134), whose constant term is $1$ and
whose coefficient of $x^h$ for $h \ge 1$ is $|\mathrm{InscribedPolyomino}(b, h)|$. -/
noncomputable def inscribedPolyominoGenFun (b : ℕ) : ℤ⟦X⟧ :=
  1 + inscribedPolyominoSeries b

/-- Definitional unfolding of `inscribedPolyominoGenFun`. -/
lemma inscribedPolyominoGenFun_def (b : ℕ) :
    inscribedPolyominoGenFun b = 1 + inscribedPolyominoSeries b := rfl

/-- Constant term of `inscribedPolyominoGenFun`: $[x^0]\,G_b(x) = 1$. -/
@[simp, grind =] lemma coeff_inscribedPolyominoGenFun_zero (b : ℕ) :
    PowerSeries.coeff 0 (inscribedPolyominoGenFun b) = 1 := by
  rw [inscribedPolyominoGenFun_def, map_add, PowerSeries.coeff_one, ite_eq_left rfl,
    coeff_inscribedPolyominoSeries, card_inscribedPolyomino_zero]
  norm_num

/-- Positive-height coefficients of `inscribedPolyominoGenFun`:
$[x^{h+1}]\,G_b(x) = |\mathrm{InscribedPolyomino}(b, h + 1)|$. -/
@[simp, grind =] lemma coeff_inscribedPolyominoGenFun_succ (b h : ℕ) :
    PowerSeries.coeff (h + 1) (inscribedPolyominoGenFun b) =
      (Fintype.card (InscribedPolyomino b (h + 1)) : ℤ) := by
  rw [inscribedPolyominoGenFun_def, map_add, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero h), zero_add, coeff_inscribedPolyominoSeries]

/-- The denominator polynomial $Q_b^{\mathrm{den}}(X) = 1 - \sum_{j=1}^{|Q_b|} c_{|Q_b| - j} X^j
\in \mathbb{Z}[X]$ (the reversed characteristic polynomial of $M_b$). -/
noncomputable def transferDenomPoly (b : ℕ) : Polynomial ℤ :=
  1 - ∑ j : Fin (Fintype.card (AutomatonState b)),
    Polynomial.C ((transferLinearRecurrence b).coeffs j.rev) *
      Polynomial.X ^ (j.1 + 1)

/-- Definitional unfolding of `transferDenomPoly`. -/
theorem transferDenomPoly_def (b : ℕ) :
    transferDenomPoly b =
      1 - ∑ j : Fin (Fintype.card (AutomatonState b)),
        Polynomial.C ((transferLinearRecurrence b).coeffs j.rev) *
          Polynomial.X ^ (j.1 + 1) := rfl

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- The constant term of `transferDenomPoly b` is $1$. -/
@[simp, grind =] theorem constantCoeff_transferDenomPoly (b : ℕ) :
    (transferDenomPoly b).coeff 0 = 1 := by
  rw [transferDenomPoly_def, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
    coeff_finset_sum]
  have hzero :
      ∑ j : Fin (Fintype.card (AutomatonState b)),
        (Polynomial.C ((transferLinearRecurrence b).coeffs j.rev) *
          Polynomial.X ^ (j.1 + 1)).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Nat.succ_ne_zero j.1).symm]
  rw [hzero, sub_zero]

/-- Degree bound for `transferDenomPoly b`: $\deg(Q_b^{\mathrm{den}}) \le |Q_b|$. -/
theorem natDegree_transferDenomPoly_le (b : ℕ) :
    (transferDenomPoly b).natDegree ≤ Fintype.card (AutomatonState b) := by
  rw [transferDenomPoly_def]
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
  refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
  omega

/-- Because $Q_b^{\mathrm{den}}(0) = 1$, the denominator polynomial is a unit in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem isUnit_transferDenomPoly (b : ℕ) :
    IsUnit (transferDenomPoly b : ℤ⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    constantCoeff_transferDenomPoly]
  exact isUnit_one

/-- **Rationality of the Generating Function $G_b^{\mathrm{pos}}(x)$ for Every Fixed Width $b$**:
there exists a polynomial $P_b(X) \in \mathbb{Z}[X]$ of degree $< |Q_b|$ such that
$$
  Q_b^{\mathrm{den}}(X) \cdot G_b^{\mathrm{pos}}(X) = P_b(X)
$$
in $\mathbb{Z}\llbracket X \rrbracket$, where $Q_b^{\mathrm{den}}(X)$ is a unit in
$\mathbb{Z}\llbracket X \rrbracket$ (`isUnit_transferDenomPoly`). -/
theorem inscribedPolyominoSeries_rational (b : ℕ) :
    ∃ P : Polynomial ℤ,
      P.natDegree < Fintype.card (AutomatonState b) ∧
      (transferDenomPoly b : ℤ⟦X⟧) * inscribedPolyominoSeries b = (P : ℤ⟦X⟧) := by
  set d := Fintype.card (AutomatonState b)
  set F : ℤ⟦X⟧ := (transferDenomPoly b : ℤ⟦X⟧) * inscribedPolyominoSeries b
  have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨AutomatonState.initial b⟩
  have hcoe_sum : ∀ (s : Finset (Fin d)) (g : Fin d → Polynomial ℤ),
      ((∑ j ∈ s, g j : Polynomial ℤ) : ℤ⟦X⟧) = ∑ j ∈ s, (g j : ℤ⟦X⟧) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coe_add, ih, Finset.sum_insert ha]
  -- Show that every coefficient of `F` at index `n ≥ d` vanishes!
  have hvanish : ∀ n : ℕ, d ≤ n → PowerSeries.coeff n F = 0 := by
    intro n hn
    set m := n - d
    have hnm : n = m + d := by omega
    rw [hnm]
    have hrec := inscribedPolyomino_isSolution_linearRecurrence b m
    -- Compute `coeff (m + d) F` directly using `transferDenomPoly`:
    have hcoeff_F : PowerSeries.coeff (m + d) F =
        PowerSeries.coeff (m + d) (inscribedPolyominoSeries b) -
          ∑ j : Fin d, (transferLinearRecurrence b).coeffs j.rev *
            PowerSeries.coeff (m + d - (j.1 + 1)) (inscribedPolyominoSeries b) := by
      dsimp only [F]
      rw [transferDenomPoly_def, Polynomial.coe_sub, Polynomial.coe_one, hcoe_sum]
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
        sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      have hle : j.1 + 1 ≤ m + d := by omega
      rw [ite_eq_left hle]
    rw [hcoeff_F]
    simp only [coeff_inscribedPolyominoSeries]
    -- Re-index `j ↦ j.rev` in the sum to match `hrec`!
    have hreindex :
        ∑ j : Fin d, (transferLinearRecurrence b).coeffs j.rev *
          (Fintype.card (InscribedPolyomino b (m + d - (j.1 + 1))) : ℤ) =
        ∑ i : Fin d, (transferLinearRecurrence b).coeffs i *
          (Fintype.card (InscribedPolyomino b (m + i.1)) : ℤ) := by
      refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        exact Fin.rev_injective h
      · intro i _
        exact ⟨i.rev, Finset.mem_univ _, Fin.rev_rev i⟩
      · intro j _
        have hrev : m + d - (j.1 + 1) = m + (j.rev : ℕ) := by
          have := Fin.val_rev j; omega
        rw [hrev]
    rw [hreindex]
    have hrec' : (Fintype.card (InscribedPolyomino b (m + d)) : ℤ) =
        ∑ i : Fin d, (transferLinearRecurrence b).coeffs i *
          (Fintype.card (InscribedPolyomino b (m + i.1)) : ℤ) := hrec
    rw [hrec', sub_self]
  -- Hence `F` equals the polynomial `P = ∑ k ∈ Finset.range d, C (coeff k F) * X ^ k`!
  let P : Polynomial ℤ :=
    ∑ k ∈ Finset.range d, Polynomial.C (PowerSeries.coeff k F) * Polynomial.X ^ k
  have hP_deg : P.natDegree < d := by
    by_cases hP0 : P = 0
    · simpa [hP0] using hd_pos
    · by_contra hge
      have hne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      have hzero : P.coeff P.natDegree = 0 := by
        rw [show P.coeff P.natDegree =
            (∑ k ∈ Finset.range d, Polynomial.C (PowerSeries.coeff k F) *
              Polynomial.X ^ k).coeff P.natDegree from rfl, coeff_finset_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : P.natDegree ≠ k := by have := Finset.mem_range.mp hk; omega
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hkn]
      exact hne hzero
  refine ⟨P, hP_deg, ?_⟩
  ext n
  rw [Polynomial.coeff_coe]
  dsimp only [P]
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < d
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [hvanish n (by omega)]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : n ≠ k := by have := Finset.mem_range.mp hk; omega
    simp [hkn]

/-- **Rationality of Marin's Generating Function $G_b(x) = 1 + G_b^{\mathrm{pos}}(x)$**:
for every width $b \in \mathbb{N}$, there exists $P_b(X) \in \mathbb{Z}[X]$ of degree $\le |Q_b|$
such that $Q_b^{\mathrm{den}}(X) \cdot G_b(X) = P_b(X)$ and
$G_b(X) = P_b(X) \cdot (Q_b^{\mathrm{den}}(X))^{-1}$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem inscribedPolyominoGenFun_rational (b : ℕ) :
    ∃ P : Polynomial ℤ,
      P.natDegree ≤ Fintype.card (AutomatonState b) ∧
      (transferDenomPoly b : ℤ⟦X⟧) * inscribedPolyominoGenFun b = (P : ℤ⟦X⟧) ∧
      inscribedPolyominoGenFun b =
        (P : ℤ⟦X⟧) * (↑((isUnit_transferDenomPoly b).unit⁻¹) : ℤ⟦X⟧) := by
  obtain ⟨P₀, hdeg₀, hrat₀⟩ := inscribedPolyominoSeries_rational b
  refine ⟨transferDenomPoly b + P₀, ?_, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (natDegree_transferDenomPoly_le b) (le_of_lt hdeg₀))
  · rw [inscribedPolyominoGenFun_def, mul_add, mul_one, hrat₀, Polynomial.coe_add]
  · have hmul : (transferDenomPoly b : ℤ⟦X⟧) * inscribedPolyominoGenFun b =
        ((transferDenomPoly b + P₀ : Polynomial ℤ) : ℤ⟦X⟧) := by
      rw [inscribedPolyominoGenFun_def, mul_add, mul_one, hrat₀, Polynomial.coe_add]
    have hu : ((isUnit_transferDenomPoly b).unit : ℤ⟦X⟧) = (transferDenomPoly b : ℤ⟦X⟧) :=
      (isUnit_transferDenomPoly b).unit_spec
    calc
      inscribedPolyominoGenFun b
          = (↑((isUnit_transferDenomPoly b).unit⁻¹) : ℤ⟦X⟧) *
              (((isUnit_transferDenomPoly b).unit : ℤ⟦X⟧) * inscribedPolyominoGenFun b) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((transferDenomPoly b + P₀ : Polynomial ℤ) : ℤ⟦X⟧) *
            (↑((isUnit_transferDenomPoly b).unit⁻¹) : ℤ⟦X⟧) := by
            rw [hu, hmul, mul_comm]

end LinearRecurrenceTheorem

/-! ### Exact Analysis of Width $b = 2$ (Marin Section 1, OEIS A034182) -/

section WidthTwo

/-- The six explicit states of $\mathcal{A}_2$:
- `q₀ = (00, F, F)` (initial),
- `q₁ = (01, F, T)` (non-accepting),
- `q₂ = (10, T, F)` (non-accepting),
- `q₃ = (11, T, T)` (accepting),
- `q₄ = (01, T, T)` (accepting),
- `q₅ = (10, T, T)` (accepting). -/
private def mkState2 (a0 a1 : Fin 2) (l r : Bool)
    (hv : IsValidStateTuple (b := 2) ![a0, a1] l r)
    (hc : RowWord.IsCanonical (b := 2) ![a0, a1]) : AutomatonState 2 :=
  ⟨![a0, a1], l, r, hv, hc⟩

private def q2_0 : AutomatonState 2 := AutomatonState.initial 2
private def q2_1 : AutomatonState 2 := mkState2 0 1 false true (by decide) (by decide)
private def q2_2 : AutomatonState 2 := mkState2 1 0 true false (by decide) (by decide)
private def q2_3 : AutomatonState 2 := mkState2 1 1 true true (by decide) (by decide)
private def q2_4 : AutomatonState 2 := mkState2 0 1 true true (by decide) (by decide)
private def q2_5 : AutomatonState 2 := mkState2 1 0 true true (by decide) (by decide)

/-- The three letters of $\Sigma_2$: `01`, `10`, `11`. -/
private def r2_01 : PolyominoRow 2 := ⟨![false, true], by decide⟩
private def r2_10 : PolyominoRow 2 := ⟨![true, false], by decide⟩
private def r2_11 : PolyominoRow 2 := ⟨![true, true], by decide⟩

/-- Explicit classification of the 6 states of `AutomatonState 2`. -/
private lemma automatonState2_cases (q : AutomatonState 2) :
    q = q2_0 ∨ q = q2_1 ∨ q = q2_2 ∨ q = q2_3 ∨ q = q2_4 ∨ q = q2_5 := by
  have hdec : ∀ (a0 a1 : Fin 2) (l r : Bool),
      IsValidStateTuple (b := 2) ![a0, a1] l r → RowWord.IsCanonical (b := 2) ![a0, a1] →
      (a0 = 0 ∧ a1 = 0 ∧ l = false ∧ r = false) ∨
      (a0 = 0 ∧ a1 = 1 ∧ l = false ∧ r = true) ∨
      (a0 = 1 ∧ a1 = 0 ∧ l = true ∧ r = false) ∨
      (a0 = 1 ∧ a1 = 1 ∧ l = true ∧ r = true) ∨
      (a0 = 0 ∧ a1 = 1 ∧ l = true ∧ r = true) ∨
      (a0 = 1 ∧ a1 = 0 ∧ l = true ∧ r = true) := by decide
  have hw : q.word = ![q.word 0, q.word 1] := by
    funext i; fin_cases i <;> rfl
  have hv := hw ▸ q.valid
  have hc := hw ▸ q.canonical
  rcases hdec (q.word 0) (q.word 1) q.touchedLeft q.touchedRight hv hc with
    ⟨h0, h1, hl, hr⟩ | ⟨h0, h1, hl, hr⟩ | ⟨h0, h1, hl, hr⟩ |
    ⟨h0, h1, hl, hr⟩ | ⟨h0, h1, hl, hr⟩ | ⟨h0, h1, hl, hr⟩
  · left; apply AutomatonState.ext _ hl hr; funext i; fin_cases i <;> [exact h0; exact h1]
  · right; left; apply AutomatonState.ext _ hl hr; funext i; fin_cases i <;> [exact h0; exact h1]
  · right; right; left; apply AutomatonState.ext _ hl hr
    funext i; fin_cases i <;> [exact h0; exact h1]
  · right; right; right; left; apply AutomatonState.ext _ hl hr
    funext i; fin_cases i <;> [exact h0; exact h1]
  · right; right; right; right; left; apply AutomatonState.ext _ hl hr
    funext i; fin_cases i <;> [exact h0; exact h1]
  · right; right; right; right; right; apply AutomatonState.ext _ hl hr
    funext i; fin_cases i <;> [exact h0; exact h1]

/-- Exact coupled recurrence for the six state counts
$c_k(h) = (M_2^h)_{q_0, q_k}$ of $\mathcal{A}_2$ for $h \ge 1$. -/
private lemma widthTwo_matrix_entries :
    transferMatrix 2 q2_0 q2_0 = 0 ∧ transferMatrix 2 q2_0 q2_1 = 1 ∧
    transferMatrix 2 q2_0 q2_2 = 1 ∧ transferMatrix 2 q2_0 q2_3 = 1 ∧
    transferMatrix 2 q2_0 q2_4 = 0 ∧ transferMatrix 2 q2_0 q2_5 = 0 ∧
    transferMatrix 2 q2_1 q2_0 = 0 ∧ transferMatrix 2 q2_1 q2_1 = 1 ∧
    transferMatrix 2 q2_1 q2_2 = 0 ∧ transferMatrix 2 q2_1 q2_3 = 1 ∧
    transferMatrix 2 q2_1 q2_4 = 0 ∧ transferMatrix 2 q2_1 q2_5 = 0 ∧
    transferMatrix 2 q2_2 q2_0 = 0 ∧ transferMatrix 2 q2_2 q2_1 = 0 ∧
    transferMatrix 2 q2_2 q2_2 = 1 ∧ transferMatrix 2 q2_2 q2_3 = 1 ∧
    transferMatrix 2 q2_2 q2_4 = 0 ∧ transferMatrix 2 q2_2 q2_5 = 0 ∧
    transferMatrix 2 q2_3 q2_0 = 0 ∧ transferMatrix 2 q2_3 q2_1 = 0 ∧
    transferMatrix 2 q2_3 q2_2 = 0 ∧ transferMatrix 2 q2_3 q2_3 = 1 ∧
    transferMatrix 2 q2_3 q2_4 = 1 ∧ transferMatrix 2 q2_3 q2_5 = 1 ∧
    transferMatrix 2 q2_4 q2_0 = 0 ∧ transferMatrix 2 q2_4 q2_1 = 0 ∧
    transferMatrix 2 q2_4 q2_2 = 0 ∧ transferMatrix 2 q2_4 q2_3 = 1 ∧
    transferMatrix 2 q2_4 q2_4 = 1 ∧ transferMatrix 2 q2_4 q2_5 = 0 ∧
    transferMatrix 2 q2_5 q2_0 = 0 ∧ transferMatrix 2 q2_5 q2_1 = 0 ∧
    transferMatrix 2 q2_5 q2_2 = 0 ∧ transferMatrix 2 q2_5 q2_3 = 1 ∧
    transferMatrix 2 q2_5 q2_4 = 0 ∧ transferMatrix 2 q2_5 q2_5 = 1 := by
  decide

private lemma univ_automatonState2 :
    (Finset.univ : Finset (AutomatonState 2)) = {q2_0, q2_1, q2_2, q2_3, q2_4, q2_5} := by
  ext q
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact automatonState2_cases q

private lemma accepting_automatonState2 :
    Finset.univ.filter (AutomatonState.IsAccepting (b := 2)) = {q2_3, q2_4, q2_5} := by
  rw [univ_automatonState2]
  decide

/-- Closed-form coupled recurrence for the 6-state transfer vector of $\mathcal{A}_2$:
for every $h \ge 1$, letting $v_k(h) = (M_2^h)_{q_0, q_k}$:
- $v_0(h) = 0$, $v_1(h) = 1$, $v_2(h) = 1$;
- $v_3(h + 1) = 2 + v_3(h) + v_4(h) + v_5(h)$;
- $v_4(h + 1) = v_3(h) + v_4(h)$ and $v_5(h + 1) = v_3(h) + v_5(h)$. -/
private lemma widthTwo_state_recurrence (h : ℕ) :
    ((transferMatrix 2) ^ (h + 1)) q2_0 q2_0 = 0 ∧
    ((transferMatrix 2) ^ (h + 1)) q2_0 q2_1 = 1 ∧
    ((transferMatrix 2) ^ (h + 1)) q2_0 q2_2 = 1 ∧
    (((transferMatrix 2) ^ (h + 2)) q2_0 q2_3 =
      2 + ((transferMatrix 2) ^ (h + 1)) q2_0 q2_3 +
        ((transferMatrix 2) ^ (h + 1)) q2_0 q2_4 +
        ((transferMatrix 2) ^ (h + 1)) q2_0 q2_5) ∧
    (((transferMatrix 2) ^ (h + 2)) q2_0 q2_4 =
      ((transferMatrix 2) ^ (h + 1)) q2_0 q2_3 + ((transferMatrix 2) ^ (h + 1)) q2_0 q2_4) ∧
    (((transferMatrix 2) ^ (h + 2)) q2_0 q2_5 =
      ((transferMatrix 2) ^ (h + 1)) q2_0 q2_3 + ((transferMatrix 2) ^ (h + 1)) q2_0 q2_5) := by
  have hM := widthTwo_matrix_entries
  have hmul : ∀ (n : ℕ) (q : AutomatonState 2),
      ((transferMatrix 2) ^ (n + 1)) q2_0 q =
        ((transferMatrix 2) ^ n) q2_0 q2_0 * transferMatrix 2 q2_0 q +
        ((transferMatrix 2) ^ n) q2_0 q2_1 * transferMatrix 2 q2_1 q +
        ((transferMatrix 2) ^ n) q2_0 q2_2 * transferMatrix 2 q2_2 q +
        ((transferMatrix 2) ^ n) q2_0 q2_3 * transferMatrix 2 q2_3 q +
        ((transferMatrix 2) ^ n) q2_0 q2_4 * transferMatrix 2 q2_4 q +
        ((transferMatrix 2) ^ n) q2_0 q2_5 * transferMatrix 2 q2_5 q := by
    intro n q
    rw [pow_succ, Matrix.mul_apply, univ_automatonState2]
    have hnd :
        q2_0 ∉ ({q2_1, q2_2, q2_3, q2_4, q2_5} : Finset (AutomatonState 2)) ∧
        q2_1 ∉ ({q2_2, q2_3, q2_4, q2_5} : Finset (AutomatonState 2)) ∧
        q2_2 ∉ ({q2_3, q2_4, q2_5} : Finset (AutomatonState 2)) ∧
        q2_3 ∉ ({q2_4, q2_5} : Finset (AutomatonState 2)) ∧
        q2_4 ∉ ({q2_5} : Finset (AutomatonState 2)) := by decide
    simp only [Finset.sum_insert hnd.1, Finset.sum_insert hnd.2.1, Finset.sum_insert hnd.2.2.1,
      Finset.sum_insert hnd.2.2.2.1, Finset.sum_insert hnd.2.2.2.2, Finset.sum_singleton]
    ring
  -- First prove the base-invariant facts `(M ^ (n + 1)) q2_0 q2_0 = 0`, `q2_1 = 1`, `q2_2 = 1`:
  have h012 : ∀ n : ℕ,
      ((transferMatrix 2) ^ (n + 1)) q2_0 q2_0 = 0 ∧
      ((transferMatrix 2) ^ (n + 1)) q2_0 q2_1 = 1 ∧
      ((transferMatrix 2) ^ (n + 1)) q2_0 q2_2 = 1 := by
    intro n
    induction n with
    | zero =>
      rw [Nat.zero_add, pow_one]
      exact ⟨hM.1, hM.2.1, hM.2.2.1⟩
    | succ n ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [hmul (n + 1) q2_0, hM.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
      · rw [hmul (n + 1) q2_1, h0, h1, h2, hM.2.1, hM.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
      · rw [hmul (n + 1) q2_2, h0, h1, h2, hM.2.2.1, hM.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  obtain ⟨h0, h1, h2⟩ := h012 h
  refine ⟨h0, h1, h2, ?_, ?_, ?_⟩
  · rw [hmul (h + 1) q2_3, h0, h1, h2, hM.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  · rw [hmul (h + 1) q2_4, h0, h1, h2, hM.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  · rw [hmul (h + 1) q2_5, h0, h1, h2, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; ring

/-- Expression of `(Fintype.card (InscribedPolyomino 2 h) : ℤ)` as `v₃(h) + v₄(h) + v₅(h)`. -/
private lemma card_inscribedPolyomino_two_eq (h : ℕ) :
    (Fintype.card (InscribedPolyomino 2 h) : ℤ) =
      ((transferMatrix 2) ^ h) q2_0 q2_3 +
      ((transferMatrix 2) ^ h) q2_0 q2_4 +
      ((transferMatrix 2) ^ h) q2_0 q2_5 := by
  rw [card_inscribedPolyomino_eq_sum_transferMatrix_pow, accepting_automatonState2]
  have hnd : q2_3 ∉ ({q2_4, q2_5} : Finset (AutomatonState 2)) ∧
      q2_4 ∉ ({q2_5} : Finset (AutomatonState 2)) := by decide
  simp only [Finset.sum_insert hnd.1, Finset.sum_insert hnd.2, Finset.sum_singleton]
  dsimp only [q2_0]
  ring

/-- Initial values of $a_2(h) = |\mathrm{InscribedPolyomino}(2, h)|$ (OEIS A034182):
$a_2(0) = 0$, $a_2(1) = 1$, $a_2(2) = 5$, $a_2(3) = 15$. -/
theorem card_inscribedPolyomino_two_initial :
    Fintype.card (InscribedPolyomino 2 0) = 0 ∧
    Fintype.card (InscribedPolyomino 2 1) = 1 ∧
    Fintype.card (InscribedPolyomino 2 2) = 5 ∧
    Fintype.card (InscribedPolyomino 2 3) = 15 := by
  have hM := widthTwo_matrix_entries
  have h0 : (Fintype.card (InscribedPolyomino 2 0) : ℤ) = 0 := by
    rw [card_inscribedPolyomino_two_eq, pow_zero]
    have hne : q2_0 ≠ q2_3 ∧ q2_0 ≠ q2_4 ∧ q2_0 ≠ q2_5 := by decide
    simp [hne.1, hne.2.1, hne.2.2]
  have h1 : (Fintype.card (InscribedPolyomino 2 1) : ℤ) = 1 := by
    rw [card_inscribedPolyomino_two_eq, pow_one, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1]
    norm_num
  have hstep1 := widthTwo_state_recurrence 0
  have h2 : (Fintype.card (InscribedPolyomino 2 2) : ℤ) = 5 := by
    rw [card_inscribedPolyomino_two_eq, hstep1.2.2.2.1, hstep1.2.2.2.2.1, hstep1.2.2.2.2.2]
    rw [Nat.zero_add, pow_one, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1]
    norm_num
  have hstep2 := widthTwo_state_recurrence 1
  have h3 : (Fintype.card (InscribedPolyomino 2 3) : ℤ) = 15 := by
    rw [card_inscribedPolyomino_two_eq, hstep2.2.2.2.1, hstep2.2.2.2.2.1, hstep2.2.2.2.2.2,
      hstep1.2.2.2.1, hstep1.2.2.2.2.1, hstep1.2.2.2.2.2]
    rw [Nat.zero_add, pow_one, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1]
    norm_num
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- **Exact Linear Recurrence for Width $b = 2$ (OEIS A034182)**:
for every $h \ge 1$, the number $a_2(h) = |\mathrm{InscribedPolyomino}(2, h)|$ satisfies the
inhomogeneous recurrence $a_2(h + 2) = 2 a_2(h + 1) + a_2(h) + 4$ and the homogeneous order-$3$
recurrence
$$
  a_2(h + 3) = 3 a_2(h + 2) - a_2(h + 1) - a_2(h).
$$ -/
theorem inscribedPolyomino_widthTwo_recurrence (h : ℕ) (hh : 1 ≤ h) :
    (Fintype.card (InscribedPolyomino 2 (h + 2)) : ℤ) =
      2 * (Fintype.card (InscribedPolyomino 2 (h + 1)) : ℤ) +
        (Fintype.card (InscribedPolyomino 2 h) : ℤ) + 4 ∧
    (Fintype.card (InscribedPolyomino 2 (h + 3)) : ℤ) =
      3 * (Fintype.card (InscribedPolyomino 2 (h + 2)) : ℤ) -
        (Fintype.card (InscribedPolyomino 2 (h + 1)) : ℤ) -
        (Fintype.card (InscribedPolyomino 2 h) : ℤ) := by
  have hinhom : ∀ m : ℕ,
      (Fintype.card (InscribedPolyomino 2 (m + 3)) : ℤ) =
        2 * (Fintype.card (InscribedPolyomino 2 (m + 2)) : ℤ) +
          (Fintype.card (InscribedPolyomino 2 (m + 1)) : ℤ) + 4 := by
    intro m
    have hs1 := widthTwo_state_recurrence m
    have hs2 := widthTwo_state_recurrence (m + 1)
    rw [card_inscribedPolyomino_two_eq (m + 3), card_inscribedPolyomino_two_eq (m + 2),
      card_inscribedPolyomino_two_eq (m + 1)]
    have h3_2 := hs1.2.2.2.1
    have h3_3 := hs2.2.2.2.1
    have h4_3 := hs2.2.2.2.2.1
    have h5_3 := hs2.2.2.2.2.2
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have h1 := hinhom m
  have h2 := hinhom (m + 1)
  refine ⟨by simpa [Nat.add_assoc] using h1, ?_⟩
  linarith

/-- The denominator $(x - 1)(x^2 + 2x - 1) = 1 - 3x + x^2 + x^3$ of Marin's $b = 2$ generating
function $G_2(x)$ is a unit in $\mathbb{Z}\llbracket X \rrbracket$, since its constant term
is $1$. -/
theorem isUnit_widthTwo_denom :
    IsUnit (((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1)) : ℤ⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hden :
      ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℤ⟦X⟧) =
        1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    ring
  rw [hden]
  simp only [map_add, map_sub, map_one, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_X,
    mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), sub_zero, add_zero]
  exact isUnit_one

/-- **Marin's Generating Function Formula for $b = 2$ (Section 1, lines 130–134, OEIS A034182)**:
for $G_2(x) = 1 + \sum_{h \ge 1} |\mathrm{InscribedPolyomino}(2, h)|\,x^h \in
\mathbb{Z}\llbracket X \rrbracket$ (`inscribedPolyominoGenFun 2`), we have the exact rational
generating-function identities
$$
  (x - 1)(x^2 + 2x - 1) \cdot G_2(x) = 2x^3 + 3x^2 - 2x + 1,
  \qquad
  G_2(x) = (2x^3 + 3x^2 - 2x + 1) \cdot \bigl((x - 1)(x^2 + 2x - 1)\bigr)^{-1}
$$
in $\mathbb{Z}\llbracket X \rrbracket$, and equivalently for the strictly positive-height series
$G_2^{\mathrm{pos}}(x) = \sum_{h \ge 1} a_2(h)\,x^h$:
$$
  (x - 1)(x^2 + 2x - 1) \cdot G_2^{\mathrm{pos}}(x) = x^3 + 2x^2 + x.
$$ -/
theorem inscribedPolyomino_widthTwo_genFun :
    let den : ℤ⟦X⟧ := (PowerSeries.X - 1) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1)
    den * inscribedPolyominoGenFun 2 =
      2 * PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1 ∧
    inscribedPolyominoGenFun 2 =
      (2 * PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1) *
        (↑(isUnit_widthTwo_denom.unit⁻¹) : ℤ⟦X⟧) ∧
    den * inscribedPolyominoSeries 2 =
      PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 2 + PowerSeries.X := by
  have hden :
      ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℤ⟦X⟧) =
        1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    ring
  have hpos :
      ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℤ⟦X⟧) *
        inscribedPolyominoSeries 2 =
      PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 2 + PowerSeries.X := by
    rw [hden]
    ext n
    have hcoeff_lhs :
        PowerSeries.coeff n
          ((1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 : ℤ⟦X⟧) *
            inscribedPolyominoSeries 2) =
        PowerSeries.coeff n (inscribedPolyominoSeries 2) -
          (if 1 ≤ n then 3 * PowerSeries.coeff (n - 1) (inscribedPolyominoSeries 2) else 0) +
          (if 2 ≤ n then PowerSeries.coeff (n - 2) (inscribedPolyominoSeries 2) else 0) +
          (if 3 ≤ n then PowerSeries.coeff (n - 3) (inscribedPolyominoSeries 2) else 0) := by
      have h1 :
          ((1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 : ℤ⟦X⟧) *
            inscribedPolyominoSeries 2) =
          inscribedPolyominoSeries 2 -
            PowerSeries.C 3 * (PowerSeries.X ^ 1 * inscribedPolyominoSeries 2) +
            PowerSeries.X ^ 2 * inscribedPolyominoSeries 2 +
            PowerSeries.X ^ 3 * inscribedPolyominoSeries 2 := by
        simp only [pow_one, map_ofNat]; ring
      rw [h1, map_add, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs <;> ring
    have hcoeff_rhs :
        PowerSeries.coeff n
          (PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 2 + PowerSeries.X : ℤ⟦X⟧) =
        (if n = 3 then 1 else 0) + (if n = 2 then 2 else 0) + (if n = 1 then 1 else 0) := by
      have h2 :
          (PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 2 + PowerSeries.X : ℤ⟦X⟧) =
          PowerSeries.X ^ 3 + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 1 := by
        simp only [pow_one, map_ofNat]
      rw [h2, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      split_ifs <;> ring
    rw [hcoeff_lhs, hcoeff_rhs]
    have hinit := card_inscribedPolyomino_two_initial
    match n with
    | 0 => simp [hinit.1]
    | 1 => simp [hinit.1, hinit.2.1]
    | 2 => simp [hinit.1, hinit.2.1, hinit.2.2.1]
    | 3 => simp [hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2]
    | m + 4 =>
      have hrec := (inscribedPolyomino_widthTwo_recurrence (m + 1) (by omega)).2
      simp only [coeff_inscribedPolyominoSeries, show 1 ≤ m + 4 by omega,
        show 2 ≤ m + 4 by omega, show 3 ≤ m + 4 by omega, ↓reduceIte,
        show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, show m + 4 ≠ 3 by omega,
        show m + 4 ≠ 2 by omega, show m + 4 ≠ 1 by omega]
      linarith
  have hG₂ :
      ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) : ℤ⟦X⟧) *
        inscribedPolyominoGenFun 2 =
      2 * PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1 := by
    rw [inscribedPolyominoGenFun_def, mul_add, mul_one, hpos, hden]
    ring
  refine ⟨hG₂, ?_, hpos⟩
  have hu : (isUnit_widthTwo_denom.unit : ℤ⟦X⟧) =
      (PowerSeries.X - 1) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) :=
    isUnit_widthTwo_denom.unit_spec
  calc
    inscribedPolyominoGenFun 2
        = (↑(isUnit_widthTwo_denom.unit⁻¹) : ℤ⟦X⟧) *
            ((isUnit_widthTwo_denom.unit : ℤ⟦X⟧) * inscribedPolyominoGenFun 2) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (2 * PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1) *
          (↑(isUnit_widthTwo_denom.unit⁻¹) : ℤ⟦X⟧) := by
          rw [hu, hG₂, mul_comm]

end WidthTwo

end Papers.arxiv_2406_16413
