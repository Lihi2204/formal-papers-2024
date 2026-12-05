module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2402_14019.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Associated Linear Feasibility Problem, Farkas Duality, and Non-Connected Labyrinths

Formalizes Sections 3.3 and 3.4 of Pierre Collet and Servet Martínez, *"Maxentropy completion and
properties of some partially defined Stationary Markov chains"* (`arXiv:2402.14019`), under
standard Lean axioms:

* Vectorization of the rescaled labyrinth matrix $\widehat{P}$ and formulation of `(H3)` together
  with Equations (11)–(12) as a linear system $D \vec{p} = \vec{b}$, $\vec{p} \ge 0$ (`Section
  3.3`).
* Farkas' lemma dual characterization (`Equations (19)–(20)`),
  reduction of the dual multipliers to the active communication edges (`Proposition 3.5`), and
  universal feasibility when $L(d,d) = 1$ for all
  $d \in \mathcal{E}$ (`Proposition 3.6`).
* Constructive existence of a strictly positive interior feasible transition matrix on
  $\{L = 1\}$ when $L$ is irreducible with unit diagonal and $\widehat{\pi}_{\mathcal{E}} > 0$.
* Decomposition of `(H1)`, `(H2)`, Equation (3), Equation (4), `LabyrinthFeasible`, and the
  reduced labyrinth entropy $H'(P_{\mathcal{E} \times \mathcal{E}})$ across disjoint
  labyrinths $\mathcal{E} = \bigsqcup_{m \in M} \mathcal{E}_m$, entry from $I$ under
  irreducibility, block assembly, and equivalence between global and componentwise maximum-entropy
  optimization (`Section 3.4`).

## Main declarations

* `Papers.arxiv_2402_14019.vecOfMatrix`, `Papers.arxiv_2402_14019.matrixOfVec`,
  `Papers.arxiv_2402_14019.systemMatrix`, `Papers.arxiv_2402_14019.systemRhs`,
  `Papers.arxiv_2402_14019.labyrinthFeasible_iff_exists_nonneg_mulVec`: linear-system
  equivalence for `LabyrinthFeasible`.
* `Papers.arxiv_2402_14019.exists_nonneg_mulVec_eq_iff_not_exists_dual`,
  `Papers.arxiv_2402_14019.FarkasObjective`, `Papers.arxiv_2402_14019.FarkasFullConstraint`,
  `Papers.arxiv_2402_14019.labyrinthFeasible_iff_not_exists_farkasDual`: Farkas alternative.
* `Papers.arxiv_2402_14019.FarkasReducedConstraint`,
  `Papers.arxiv_2402_14019.farkas_dual_equiv_reduced`,
  `Papers.arxiv_2402_14019.labyrinthFeasible_of_diag_one`,
  `Papers.arxiv_2402_14019.exists_interior_labyrinthFeasible_of_diag_one_irreducible`:
  Propositions 3.5 and 3.6 and interior feasibility under irreducibility.
* `Papers.arxiv_2402_14019.IsBlockDiagonalLabyrinth`,
  `Papers.arxiv_2402_14019.nonconnected_exists_entry_from_visible`,
  `Papers.arxiv_2402_14019.nonconnected_h1_iff`,
  `Papers.arxiv_2402_14019.nonconnected_blockEE_rowSum_eq`,
  `Papers.arxiv_2402_14019.nonconnected_h2_iff`,
  `Papers.arxiv_2402_14019.nonconnected_piEm_eq`,
  `Papers.arxiv_2402_14019.nonconnected_labyrinthEntropy_eq_sum`: componentwise decoupling for
  non-connected labyrinths and visibility entry under irreducibility.
* `Papers.arxiv_2402_14019.nonconnectedBlock`,
  `Papers.arxiv_2402_14019.nonconnectedComponentEntropy`,
  `Papers.arxiv_2402_14019.nonconnectedAssemble`,
  `Papers.arxiv_2402_14019.NonconnectedComponentFeasible`,
  `Papers.arxiv_2402_14019.nonconnected_labyrinthFeasible_iff`,
  `Papers.arxiv_2402_14019.nonconnected_exists_labyrinthFeasible_iff`,
  `Papers.arxiv_2402_14019.nonconnected_rescaled_labyrinthFeasible_iff`,
  `Papers.arxiv_2402_14019.nonconnected_assemble_feasible`,
  `Papers.arxiv_2402_14019.nonconnected_chainEntropy_le_iff_labyrinthEntropy_le`,
  `Papers.arxiv_2402_14019.nonconnected_labyrinthEntropy_le_of_component_le`,
  `Papers.arxiv_2402_14019.nonconnected_max_labyrinthEntropy_iff`,
  `Papers.arxiv_2402_14019.nonconnected_max_chainEntropy_iff`: block assembly, componentwise
  feasibility, and global-to-componentwise entropy maximization equivalences.

## Source correspondence

* Subsection 3.3 (`\label{Secal}`, `obsres6.7.tex` lines 921–1080), Equations (19)–(21),
  Propositions 3.5 and
  3.6, and Subsection 3.4 (`\label{SecNTL}`, lines 1083–1160).
-/

public section

namespace Papers.arxiv_2402_14019

open InformationTheory ProbabilityTheory
open scoped Matrix

section VectorizationAndLinearSystem

variable {E : Type*}

/-- Column-stacked vectorization $\vec{p}(t, s) = \widehat{P}(t, s)$ of a labyrinth matrix
$\widehat{P} \in \mathbb{R}^{\mathcal{E} \times \mathcal{E}}$. -/
@[expose] def vecOfMatrix (PHat : Matrix E E ℝ) : E × E → ℝ :=
  fun p ↦ PHat p.1 p.2

theorem vecOfMatrix_def (PHat : Matrix E E ℝ) :
    vecOfMatrix PHat = fun p ↦ PHat p.1 p.2 := rfl

@[simp]
theorem vecOfMatrix_apply (PHat : Matrix E E ℝ) (p : E × E) :
    vecOfMatrix PHat p = PHat p.1 p.2 := rfl

/-- Inverse reshaping from a vector $p : \mathcal{E} \times \mathcal{E} \to \mathbb{R}$ back to a
matrix on $\mathcal{E} \times \mathcal{E}$. -/
@[expose] def matrixOfVec (p : E × E → ℝ) : Matrix E E ℝ :=
  fun d e ↦ p (d, e)

theorem matrixOfVec_def (p : E × E → ℝ) :
    matrixOfVec p = fun d e ↦ p (d, e) := rfl

@[simp]
theorem matrixOfVec_apply (p : E × E → ℝ) (d e : E) :
    matrixOfVec p d e = p (d, e) := rfl

@[simp]
theorem matrixOfVec_vecOfMatrix (PHat : Matrix E E ℝ) :
    matrixOfVec (vecOfMatrix PHat) = PHat := rfl

@[simp]
theorem vecOfMatrix_matrixOfVec (p : E × E → ℝ) :
    vecOfMatrix (matrixOfVec p) = p := rfl

/-- Stacked constraint matrix $D = [A; B; C]$ indexed by `(Fin 3 × E) × (E × E)`, where block `0`
encodes row-stochasticity ($A$), block `1` encodes stationarity ($B$), and block `2` encodes the
communication constraint `(H3)` ($C$). -/
@[expose] def systemMatrix [DecidableEq E] (L : Matrix E E ℝ) (piHatE : E → ℝ) :
    Matrix (Fin 3 × E) (E × E) ℝ :=
  fun row col ↦
    match row.1 with
    | 0 => if col.1 = row.2 then 1 else 0
    | 1 => if col.2 = row.2 then piHatE col.1 else 0
    | 2 => if col.2 = row.2 then 1 - L col.1 col.2 else 0

theorem systemMatrix_def [DecidableEq E] (L : Matrix E E ℝ) (piHatE : E → ℝ) :
    systemMatrix L piHatE = fun row col ↦
      match row.1 with
      | 0 => if col.1 = row.2 then 1 else 0
      | 1 => if col.2 = row.2 then piHatE col.1 else 0
      | 2 => if col.2 = row.2 then 1 - L col.1 col.2 else 0 := rfl

@[simp]
theorem systemMatrix_zero_apply [DecidableEq E] (L : Matrix E E ℝ) (piHatE : E → ℝ)
    (r t s : E) :
    systemMatrix L piHatE (0, r) (t, s) = if t = r then 1 else 0 := rfl

@[simp]
theorem systemMatrix_one_apply [DecidableEq E] (L : Matrix E E ℝ) (piHatE : E → ℝ)
    (r t s : E) :
    systemMatrix L piHatE (1, r) (t, s) = if s = r then piHatE t else 0 := rfl

@[simp]
theorem systemMatrix_two_apply [DecidableEq E] (L : Matrix E E ℝ) (piHatE : E → ℝ)
    (r t s : E) :
    systemMatrix L piHatE (2, r) (t, s) = if s = r then 1 - L t s else 0 := rfl

/-- Right-hand side vector $\vec{b} = (\mathbf{1}_{\mathcal{E}}, \widehat{\pi}_{\mathcal{E}},
\mathbf{0}_{\mathcal{E}})$ indexed by `Fin 3 × E`. -/
@[expose] def systemRhs (piHatE : E → ℝ) : Fin 3 × E → ℝ :=
  fun row ↦
    match row.1 with
    | 0 => 1
    | 1 => piHatE row.2
    | 2 => 0

theorem systemRhs_def (piHatE : E → ℝ) :
    systemRhs piHatE = fun row ↦
      match row.1 with
      | 0 => 1
      | 1 => piHatE row.2
      | 2 => 0 := rfl

@[simp]
theorem systemRhs_zero_apply (piHatE : E → ℝ) (r : E) :
    systemRhs piHatE (0, r) = 1 := rfl

@[simp]
theorem systemRhs_one_apply (piHatE : E → ℝ) (r : E) :
    systemRhs piHatE (1, r) = piHatE r := rfl

@[simp]
theorem systemRhs_two_apply (piHatE : E → ℝ) (r : E) :
    systemRhs piHatE (2, r) = 0 := rfl

theorem systemMatrix_mulVec_zero [Fintype E] [DecidableEq E] (L : Matrix E E ℝ)
    (piHatE : E → ℝ) (p : E × E → ℝ) (r : E) :
    (systemMatrix L piHatE *ᵥ p) (0, r) = ∑ s : E, p (r, s) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

theorem systemMatrix_mulVec_one [Fintype E] [DecidableEq E] (L : Matrix E E ℝ)
    (piHatE : E → ℝ) (p : E × E → ℝ) (r : E) :
    (systemMatrix L piHatE *ᵥ p) (1, r) = ∑ t : E, piHatE t * p (t, r) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

theorem systemMatrix_mulVec_two [Fintype E] [DecidableEq E] (L : Matrix E E ℝ)
    (piHatE : E → ℝ) (p : E × E → ℝ) (r : E) :
    (systemMatrix L piHatE *ᵥ p) (2, r) = ∑ t : E, (1 - L t r) * p (t, r) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Equivalence between matrix feasibility `LabyrinthFeasible L piHatE PHat` (Equations (11), (12),
and `(H3)`) and nonnegative solutions $\vec{p} \ge 0$ to the stacked linear system
$D \vec{p} = \vec{b}$ (`Section 3.3`). -/
theorem labyrinthFeasible_iff_exists_nonneg_mulVec [Fintype E] [DecidableEq E]
    {L : Matrix E E ℝ} (hL : Matrix.IsZeroOneMatrix L) (piHatE : E → ℝ) :
    (∃ PHat, LabyrinthFeasible L piHatE PHat) ↔
      ∃ p : E × E → ℝ, (∀ x, 0 ≤ p x) ∧ systemMatrix L piHatE *ᵥ p = systemRhs piHatE := by
  constructor
  · rintro ⟨PHat, hnonneg, hrow, hstat, hH3⟩
    refine ⟨vecOfMatrix PHat, fun x ↦ hnonneg x.1 x.2, ?_⟩
    ext ⟨k, r⟩
    fin_cases k
    · simp [systemMatrix_mulVec_zero, hrow r]
    · simp [systemMatrix_mulVec_one, hstat r]
    · simp only [Fin.reduceFinMk, Fin.isValue, systemMatrix_mulVec_two, vecOfMatrix_apply,
        systemRhs_two_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rcases hL t r with h0 | h1
      · simp [hH3 t r h0]
      · simp [h1]
  · rintro ⟨p, hp, hsys⟩
    refine ⟨matrixOfVec p, fun d e ↦ hp (d, e), ?_, ?_, ?_⟩
    · intro d
      have h0 := congrFun hsys (0, d)
      simpa [systemMatrix_mulVec_zero] using h0
    · intro e
      have h1 := congrFun hsys (1, e)
      simpa [systemMatrix_mulVec_one] using h1
    · intro d e hLde
      have h2 := congrFun hsys (2, e)
      rw [systemMatrix_mulVec_two, systemRhs_two_apply] at h2
      have hterm_nonneg : ∀ t ∈ (Finset.univ : Finset E), 0 ≤ (1 - L t e) * p (t, e) := by
        intro t _
        have h1L : 0 ≤ 1 - L t e := by
          rcases hL t e with h0 | h1 <;> linarith
        exact mul_nonneg h1L (hp (t, e))
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h2
      have hd := hall d (Finset.mem_univ d)
      simp only [hLde, sub_zero, one_mul, matrixOfVec_apply] at hd ⊢
      exact hd

end VectorizationAndLinearSystem

section FarkasDuality

/-- **Farkas' lemma for equality systems with nonnegative variables.** Over `ℝ`, the system
$D \vec{p} = \vec{b}$ has a solution $\vec{p} \ge 0$ if and only if there is no dual vector
$y$ satisfying $D^t y \ge 0$ and $b^t y < 0$. -/
theorem exists_nonneg_mulVec_eq_iff_not_exists_dual {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) (b : m → ℝ) :
    (∃ p : n → ℝ, (∀ x, 0 ≤ p x) ∧ D *ᵥ p = b) ↔
      ¬ ∃ y : m → ℝ, (∀ x, 0 ≤ (Dᵀ *ᵥ y) x) ∧ y ⬝ᵥ b < 0 := by
  classical
  let M : Matrix ((m ⊕ m) ⊕ n) n ℝ := fun r c ↦
    match r with
    | .inl (.inl i) => D i c
    | .inl (.inr i) => -D i c
    | .inr j => if j = c then -1 else 0
  let d : (m ⊕ m) ⊕ n → ℝ := fun r ↦
    match r with
    | .inl (.inl i) => b i
    | .inl (.inr i) => -b i
    | .inr _ => 0
  have hprimal :
      (∃ p : n → ℝ, (∀ x, 0 ≤ p x) ∧ D *ᵥ p = b) ↔ ∃ p : n → ℝ, M *ᵥ p ≤ d := by
    constructor
    · rintro ⟨p, hp, hDp⟩
      refine ⟨p, ?_⟩
      rintro ((i | i) | j)
      · have hi : (D *ᵥ p) i = b i := congrFun hDp i
        simpa [M, d, Matrix.mulVec, dotProduct] using hi.le
      · have hi : (D *ᵥ p) i = b i := congrFun hDp i
        simpa [M, d, Matrix.mulVec, dotProduct] using hi.ge
      · simpa [M, d, Matrix.mulVec, dotProduct] using hp j
    · rintro ⟨p, hMp⟩
      refine ⟨p, fun j ↦ ?_, ?_⟩
      · have hj := hMp (.inr j)
        simpa [M, d, Matrix.mulVec, dotProduct] using hj
      · ext i
        have hi₁ := hMp (.inl (.inl i))
        have hi₂ := hMp (.inl (.inr i))
        simp only [M, d, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] at hi₁ hi₂
        exact le_antisymm hi₁ (neg_le_neg_iff.mp hi₂)
  have hdual :
      (∃ w : (m ⊕ m) ⊕ n → ℝ, 0 ≤ w ∧ Mᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0) ↔
        ∃ y : m → ℝ, (∀ x, 0 ≤ (Dᵀ *ᵥ y) x) ∧ y ⬝ᵥ b < 0 := by
    constructor
    · rintro ⟨w, hw, hMw, hwd⟩
      let y : m → ℝ := fun i ↦ w (.inl (.inl i)) - w (.inl (.inr i))
      refine ⟨y, fun x ↦ ?_, ?_⟩
      · have hx := congrFun hMw x
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          Pi.zero_apply] at hx
        simp [M] at hx
        have hDyx : (Dᵀ *ᵥ y) x = w (.inr x) := by
          simp only [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_sub,
            Finset.sum_sub_distrib]
          linarith
        rw [hDyx]
        exact hw (.inr x)
      · have hdot : w ⬝ᵥ d = y ⬝ᵥ b := by
          simp only [y, d, dotProduct, Fintype.sum_sum_type, mul_neg, mul_zero,
            Finset.sum_const_zero, add_zero, add_mul, neg_mul, sub_eq_add_neg,
            ← Finset.sum_add_distrib]
        rwa [← hdot]
    · rintro ⟨y, hDy, hyb⟩
      let w : (m ⊕ m) ⊕ n → ℝ := fun r ↦
        match r with
        | .inl (.inl i) => max (y i) 0
        | .inl (.inr i) => max (-y i) 0
        | .inr x => (Dᵀ *ᵥ y) x
      have hy_decomp : ∀ i : m, max (y i) 0 - max (-y i) 0 = y i := by
        intro i
        rcases le_total 0 (y i) with hi | hi
        · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
        · simp [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]
      refine ⟨w, ?_, ?_, ?_⟩
      · rintro ((i | i) | x)
        · exact le_max_right _ _
        · exact le_max_right _ _
        · exact hDy x
      · ext x
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          Pi.zero_apply]
        simp only [w, M, neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        have hsum :
            (∑ i : m, D i x * max (y i) 0) - ∑ i : m, D i x * max (-y i) 0 =
              (Dᵀ *ᵥ y) x := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc
            D i x * max (y i) 0 - D i x * max (-y i) 0
              = D i x * (max (y i) 0 - max (-y i) 0) := by ring
            _ = D i x * y i := by rw [hy_decomp i]
        linarith
      · have hdot : w ⬝ᵥ d = y ⬝ᵥ b := by
          simp only [w, d, dotProduct, Fintype.sum_sum_type, mul_neg, mul_zero,
            Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc
            max (y i) 0 * b i + -(max (-y i) 0 * b i)
              = (max (y i) 0 - max (-y i) 0) * b i := by ring
            _ = y i * b i := by rw [hy_decomp i]
        rwa [hdot]
  rw [hprimal, M.exists_mulVec_le_iff_not_exists_dual d, hdual]

/-- Strict dual objective condition $\sum_{r \in \mathcal{E}} (u(r) + \widehat{\pi}(r) v(r)) < 0$
(`Equation (19)`). -/
@[expose] def FarkasObjective {E : Type*} [Fintype E] (piHatE u v : E → ℝ) : Prop :=
  ∑ r : E, (u r + piHatE r * v r) < 0

theorem farkasObjective_iff {E : Type*} [Fintype E] (piHatE u v : E → ℝ) :
    FarkasObjective piHatE u v ↔ ∑ r : E, (u r + piHatE r * v r) < 0 := Iff.rfl

/-- Dual nonnegativity constraint $u(t) + v(s) \widehat{\pi}(t) + w(s)(1 - L(t,s)) \ge 0$ for
all $t, s \in \mathcal{E}$ (`Equation (20)`). -/
@[expose] def FarkasFullConstraint {E : Type*} (L : Matrix E E ℝ) (piHatE u v w : E → ℝ) : Prop :=
  ∀ t s : E, 0 ≤ u t + v s * piHatE t + w s * (1 - L t s)

theorem farkasFullConstraint_iff {E : Type*} (L : Matrix E E ℝ) (piHatE u v w : E → ℝ) :
    FarkasFullConstraint L piHatE u v w ↔
      ∀ t s : E, 0 ≤ u t + v s * piHatE t + w s * (1 - L t s) := Iff.rfl

/-- Farkas characterization of `LabyrinthFeasible` in terms of dual multipliers
$(u, v, w) \in \mathbb{R}^{\mathcal{E}} \times \mathbb{R}^{\mathcal{E}} \times
\mathbb{R}^{\mathcal{E}}$ (`Equations (19)–(20)`). -/
theorem labyrinthFeasible_iff_not_exists_farkasDual {E : Type*} [Fintype E]
    {L : Matrix E E ℝ} (hL : Matrix.IsZeroOneMatrix L) (piHatE : E → ℝ) :
    (∃ PHat, LabyrinthFeasible L piHatE PHat) ↔
      ¬ ∃ u v w : E → ℝ,
        FarkasObjective piHatE u v ∧ FarkasFullConstraint L piHatE u v w := by
  classical
  rw [labyrinthFeasible_iff_exists_nonneg_mulVec hL piHatE,
    exists_nonneg_mulVec_eq_iff_not_exists_dual]
  refine not_congr ?_
  constructor
  · rintro ⟨y, hyD, hyb⟩
    let u : E → ℝ := fun r ↦ y (0, r)
    let v : E → ℝ := fun r ↦ y (1, r)
    let w : E → ℝ := fun r ↦ y (2, r)
    refine ⟨u, v, w, ?_, ?_⟩
    · rw [farkasObjective_iff]
      have hdot :
          y ⬝ᵥ systemRhs piHatE = ∑ r : E, (u r + piHatE r * v r) := by
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
          systemRhs_zero_apply, systemRhs_one_apply, systemRhs_two_apply,
          mul_one, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [u, v]
        ring
      rwa [← hdot]
    · intro t s
      have hts := hyD (t, s)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, systemMatrix_zero_apply, systemMatrix_one_apply,
        systemMatrix_two_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hts
      have heq :
          u t + v s * piHatE t + w s * (1 - L t s) =
            y (0, t) + piHatE t * y (1, s) + (1 - L t s) * y (2, s) := by
        simp only [u, v, w]
        ring
      rw [heq]
      exact hts
  · rintro ⟨u, v, w, hobj, hfull⟩
    let y : Fin 3 × E → ℝ := fun row ↦
      match row.1 with
      | 0 => u row.2
      | 1 => v row.2
      | 2 => w row.2
    refine ⟨y, ?_, ?_⟩
    · rintro ⟨t, s⟩
      simp only [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, systemMatrix_zero_apply, systemMatrix_one_apply,
        systemMatrix_two_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      have heq :
          u t + piHatE t * v s + (1 - L t s) * w s =
            u t + v s * piHatE t + w s * (1 - L t s) := by ring
      rw [heq]
      exact hfull t s
    · have hdot :
          y ⬝ᵥ systemRhs piHatE = ∑ r : E, (u r + piHatE r * v r) := by
        simp only [y, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
          systemRhs_zero_apply, systemRhs_one_apply, systemRhs_two_apply,
          mul_one, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hdot]
      exact hobj

end FarkasDuality

section Propositions35And36

/-- Reduced dual constraint $u(t) + v(s) \widehat{\pi}(t) \ge 0$ whenever $L(t, s) = 1$
(`Equation (21)`). -/
@[expose] def FarkasReducedConstraint {E : Type*} (L : Matrix E E ℝ) (piHatE u v : E → ℝ) : Prop :=
  ∀ t s : E, L t s = 1 → 0 ≤ u t + v s * piHatE t

theorem farkasReducedConstraint_iff {E : Type*} (L : Matrix E E ℝ) (piHatE u v : E → ℝ) :
    FarkasReducedConstraint L piHatE u v ↔
      ∀ t s : E, L t s = 1 → 0 ≤ u t + v s * piHatE t := Iff.rfl

/-- **Proposition 3.5** (`\label{propp1}`, `obsres6.7.tex` lines 1047–1063): existence of a dual
triple $(u, v, w)$ satisfying `(19)` and `(20)` is equivalent to existence of $(u, v)$ satisfying
`(19)` and `(21)`. -/
theorem farkas_dual_equiv_reduced {E : Type*} [Fintype E]
    {L : Matrix E E ℝ} (hL : Matrix.IsZeroOneMatrix L) (piHatE : E → ℝ) :
    (∃ u v w : E → ℝ, FarkasObjective piHatE u v ∧ FarkasFullConstraint L piHatE u v w) ↔
      (∃ u v : E → ℝ, FarkasObjective piHatE u v ∧ FarkasReducedConstraint L piHatE u v) := by
  constructor
  · rintro ⟨u, v, w, hobj, hfull⟩
    refine ⟨u, v, hobj, fun t s hLts ↦ ?_⟩
    have h := hfull t s
    rw [hLts, sub_self, mul_zero, add_zero] at h
    exact h
  · rintro ⟨u, v, hobj, hred⟩
    let w : E → ℝ := fun s ↦ ∑ t : E, (|u t| + |v s| * |piHatE t|)
    refine ⟨u, v, w, hobj, fun t s ↦ ?_⟩
    rcases hL t s with h0 | h1
    · rw [h0, sub_zero, mul_one]
      have hterm_nonneg : ∀ r ∈ (Finset.univ : Finset E), 0 ≤ |u r| + |v s| * |piHatE r| :=
        fun r _ ↦ add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hw_bound : |u t| + |v s| * |piHatE t| ≤ w s :=
        Finset.single_le_sum hterm_nonneg (Finset.mem_univ t)
      have hu : -|u t| ≤ u t := neg_abs_le (u t)
      have hv : -(|v s| * |piHatE t|) ≤ v s * piHatE t := by
        rw [← abs_mul]
        exact neg_abs_le (v s * piHatE t)
      linarith
    · rw [h1, sub_self, mul_zero, add_zero]
      exact hred t s h1

/-- **Proposition 3.6** (`\label{propp2}`, `obsres6.7.tex` lines 1065–1077): if $L(d, d) = 1$ for
every $d \in \mathcal{E}$, then there always exists a nonnegative matrix $\widehat{P}$ satisfying
Equations (11), (12), and `(H3)`. -/
theorem labyrinthFeasible_of_diag_one {E : Type*} [Fintype E]
    {L : Matrix E E ℝ} (hL : Matrix.IsZeroOneMatrix L) (hdiag : ∀ d : E, L d d = 1)
    (piHatE : E → ℝ) :
    ∃ PHat, LabyrinthFeasible L piHatE PHat := by
  rw [labyrinthFeasible_iff_not_exists_farkasDual hL piHatE, farkas_dual_equiv_reduced hL piHatE]
  rintro ⟨u, v, hobj, hred⟩
  have hsum_nonneg : 0 ≤ ∑ r : E, (u r + piHatE r * v r) := by
    refine Finset.sum_nonneg fun r _ ↦ ?_
    have hr := hred r r (hdiag r)
    linarith
  exact not_lt_of_ge hsum_nonneg hobj

private def stripSelfLoops {V : Type*} [Quiver V] [DecidableEq V] :
    ∀ {a b : V}, Quiver.Path a b → Quiver.Path a b
  | _, _, .nil => .nil
  | _, _, @Quiver.Path.cons _ _ _ u v p e =>
    if h : u = v then h ▸ stripSelfLoops p else (stripSelfLoops p).cons e

private def pathEdgeCount {V : Type*} [Quiver V] [DecidableEq V] :
    ∀ {a b : V}, Quiver.Path a b → V → V → ℝ
  | _, _, .nil, _, _ => 0
  | _, _, @Quiver.Path.cons _ _ _ u v p _, x, y =>
    pathEdgeCount p x y + if u = x ∧ v = y then 1 else 0

private theorem pathEdgeCount_nonneg {V : Type*} [Quiver V] [DecidableEq V]
    {a b : V} (p : Quiver.Path a b) (x y : V) :
    0 ≤ pathEdgeCount p x y := by
  induction p with
  | nil => simp [pathEdgeCount]
  | cons p e ih =>
    simp only [pathEdgeCount]
    split_ifs <;> linarith

private theorem pathEdgeCount_balance {V : Type*} [Fintype V] [Quiver V] [DecidableEq V]
    {a b : V} (p : Quiver.Path a b) (z : V) :
    (∑ y : V, pathEdgeCount p z y) + (if b = z then 1 else 0) =
      (∑ y : V, pathEdgeCount p y z) + (if a = z then 1 else 0) := by
  induction p with
  | nil => simp [pathEdgeCount]
  | @cons u v p' e ih =>
    simp only [pathEdgeCount, Finset.sum_add_distrib]
    have hout :
        (∑ y : V, if u = z ∧ v = y then (1 : ℝ) else 0) = if u = z then 1 else 0 := by
      by_cases huz : u = z
      · subst huz
        simp
      · simp [huz]
    have hin :
        (∑ y : V, if u = y ∧ v = z then (1 : ℝ) else 0) = if v = z then 1 else 0 := by
      by_cases hvz : v = z
      · subst hvz
        simp
      · simp [hvz]
    rw [hout, hin]
    linarith

private theorem stripSelfLoops_off_diag {E : Type*} [DecidableEq E] (L : Matrix E E ℝ) :
    ∀ {a b : E} (p : @Quiver.Path E L.toQuiver a b) (x y : E),
      @pathEdgeCount E L.toQuiver _ a b (@stripSelfLoops E L.toQuiver _ a b p) x y ≠ 0 →
        0 < L x y ∧ x ≠ y := by
  intro a b p
  induction p with
  | nil =>
    intro x y hne
    simp [stripSelfLoops, pathEdgeCount] at hne
  | @cons u v p' e ih =>
    intro x y hne
    simp only [stripSelfLoops] at hne
    split_ifs at hne with huv
    · subst huv
      exact ih x y hne
    · simp only [pathEdgeCount] at hne
      split_ifs at hne with hxy
      · rcases hxy with ⟨rfl, rfl⟩
        exact ⟨e.down, huv⟩
      · rw [add_zero] at hne
        exact ih x y hne

private theorem pathEdgeCount_comp {V : Type*} [Quiver V] [DecidableEq V]
    {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c) (x y : V) :
    pathEdgeCount (p.comp q) x y = pathEdgeCount p x y + pathEdgeCount q x y := by
  induction q with
  | nil => simp [pathEdgeCount]
  | cons q' e ih =>
    simp only [Quiver.Path.comp_cons, pathEdgeCount, ih]
    ring

/-- **Constructive interior feasibility under irreducibility:** if $L$ is a `0`–`1` irreducible
matrix with $L(d, d) = 1$ for all $d \in \mathcal{E}$ and $\widehat{\pi}_{\mathcal{E}} > 0$,
then there exists a feasible transition matrix $Q$ with strictly positive entries on all allowed
transitions $\{L(d, e) = 1\}$. -/
theorem exists_interior_labyrinthFeasible_of_diag_one_irreducible {E : Type*} [Fintype E]
    {L : Matrix E E ℝ} (hL : Matrix.IsZeroOneMatrix L) (hirr : L.IsIrreducible)
    (hdiag : ∀ d : E, L d d = 1) {piHatE : E → ℝ} (hpi : IsPositiveDist piHatE) :
    ∃ Q : Matrix E E ℝ, LabyrinthFeasible L piHatE Q ∧ ∀ d e, L d e = 1 → 0 < Q d e := by
  classical
  let : Quiver E := L.toQuiver
  have hedge : ∀ d₀ d₁ : E, L d₀ d₁ = 1 → d₀ ≠ d₁ →
      ∃ C : Matrix E E ℝ,
        (∀ x y, 0 ≤ C x y) ∧
        (∀ x y, C x y ≠ 0 → L x y = 1 ∧ x ≠ y) ∧
        1 ≤ C d₀ d₁ ∧
        ∀ z, ∑ y : E, C z y = ∑ y : E, C y z := by
    intro d₀ d₁ h01 hne
    obtain ⟨p, _⟩ := hirr.connected d₁ d₀
    have hL01_pos : 0 < L d₀ d₁ := by linarith
    let e₀ : d₀ ⟶ d₁ := PLift.up hL01_pos
    let w : Quiver.Path d₀ d₀ := e₀.toPath.comp (stripSelfLoops p)
    refine ⟨fun x y ↦ pathEdgeCount w x y, ?_, ?_, ?_, ?_⟩
    · intro x y
      exact pathEdgeCount_nonneg w x y
    · intro x y hxy
      dsimp only at hxy
      rw [pathEdgeCount_comp] at hxy
      have hsupp : 0 < L x y ∧ x ≠ y := by
        by_cases h1 : pathEdgeCount e₀.toPath x y ≠ 0
        · change pathEdgeCount (Quiver.Path.nil.cons e₀) x y ≠ 0 at h1
          simp only [pathEdgeCount, zero_add] at h1
          split_ifs at h1 with hpair
          · rcases hpair with ⟨rfl, rfl⟩
            exact ⟨hL01_pos, hne⟩
          · exact absurd rfl h1
        · push Not at h1
          rw [h1, zero_add] at hxy
          exact stripSelfLoops_off_diag L p x y hxy
      rcases hL x y with hL0 | hL1
      · linarith [hsupp.1]
      · exact ⟨hL1, hsupp.2⟩
    · dsimp only
      rw [pathEdgeCount_comp]
      have hfirst : pathEdgeCount e₀.toPath d₀ d₁ = 1 := by
        change pathEdgeCount (Quiver.Path.nil.cons e₀) d₀ d₁ = 1
        simp [pathEdgeCount]
      linarith [pathEdgeCount_nonneg (stripSelfLoops p) d₀ d₁]
    · intro z
      have hbal := pathEdgeCount_balance w z
      linarith
  choose cyc hcyc_nonneg hcyc_supp hcyc_one hcyc_bal using hedge
  let offEdges : Finset (E × E) :=
    Finset.univ.filter fun p : E × E ↦ L p.1 p.2 = 1 ∧ p.1 ≠ p.2
  let Ctot : Matrix E E ℝ := fun d e ↦
    ∑ p ∈ offEdges.attach, cyc p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2.1
      (Finset.mem_filter.mp p.2).2.2 d e
  have hCtot_nonneg : ∀ d e, 0 ≤ Ctot d e := fun d e ↦
    Finset.sum_nonneg fun p _ ↦
      hcyc_nonneg p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2.1
        (Finset.mem_filter.mp p.2).2.2 d e
  have hCtot_pos : ∀ d e, L d e = 1 → d ≠ e → 0 < Ctot d e := by
    intro d e hLde hde
    have hmem : (d, e) ∈ offEdges :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLde, hde⟩
    have hle :
        cyc d e hLde hde d e ≤ Ctot d e :=
      Finset.single_le_sum
        (fun p _ ↦ hcyc_nonneg p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2.1
          (Finset.mem_filter.mp p.2).2.2 d e)
        (Finset.mem_attach offEdges ⟨(d, e), hmem⟩)
    linarith [hcyc_one d e hLde hde]
  have hCtot_zero_of_not : ∀ d e, ¬ (L d e = 1 ∧ d ≠ e) → Ctot d e = 0 := by
    intro d e hnot
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_contra hne0
    have hsp := hcyc_supp p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2.1
      (Finset.mem_filter.mp p.2).2.2 d e hne0
    exact hnot hsp
  have hCtot_bal : ∀ z, ∑ y : E, Ctot z y = ∑ y : E, Ctot y z := by
    intro z
    simp only [Ctot]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact hcyc_bal p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2.1
      (Finset.mem_filter.mp p.2).2.2 z
  let deg : E → ℝ := fun d ↦ ∑ e : E, Ctot d e
  have hdeg_nonneg : ∀ d, 0 ≤ deg d := fun d ↦
    Finset.sum_nonneg fun e _ ↦ hCtot_nonneg d e
  let candidates : Finset ℝ :=
    {1} ∪ Finset.univ.image fun d : E ↦ piHatE d / (deg d + 1)
  have hcand_ne : candidates.Nonempty := by simp [candidates]
  let eps : ℝ := candidates.min' hcand_ne
  have heps_pos : 0 < eps := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [candidates, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hr
    rcases hr with rfl | ⟨d, rfl⟩
    · exact zero_lt_one
    · exact div_pos (hpi.1 d) (by linarith [hdeg_nonneg d])
  have heps_bound : ∀ d : E, eps * deg d < piHatE d := by
    intro d
    have hmem : piHatE d / (deg d + 1) ∈ candidates := by
      simp [candidates]
    have hle : eps ≤ piHatE d / (deg d + 1) := Finset.min'_le candidates _ hmem
    have hpos : 0 < deg d + 1 := by linarith [hdeg_nonneg d]
    have hmul : eps * (deg d + 1) ≤ piHatE d := (le_div_iff₀ hpos).mp hle
    linarith
  let M : Matrix E E ℝ := fun d e ↦
    (if d = e then piHatE d - eps * deg d else 0) + eps * Ctot d e
  let Q : Matrix E E ℝ := fun d e ↦ (piHatE d)⁻¹ * M d e
  have hM_nonneg : ∀ d e, 0 ≤ M d e := by
    intro d e
    simp only [M]
    by_cases hde : d = e
    · subst hde
      simp only [↓reduceIte, hCtot_zero_of_not d d (by simp), mul_zero, add_zero]
      linarith [heps_bound d]
    · simp only [hde, ↓reduceIte, zero_add]
      exact mul_nonneg heps_pos.le (hCtot_nonneg d e)
  refine ⟨Q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d e
    exact mul_nonneg (inv_nonneg.mpr (hpi.1 d).le) (hM_nonneg d e)
  · intro d
    have hrowM : ∑ e : E, M d e = piHatE d := by
      simp [M, Finset.sum_add_distrib, ← Finset.mul_sum, deg]
    simp only [Q, ← Finset.mul_sum, hrowM]
    exact inv_mul_cancel₀ (hpi.1 d).ne'
  · intro e
    have hcolM : ∑ d : E, M d e = piHatE e := by
      simp [M, Finset.sum_add_distrib, ← Finset.mul_sum, ← hCtot_bal e, deg]
    have hterm : ∀ d : E, piHatE d * Q d e = M d e := fun d ↦
      mul_inv_cancel_left₀ (hpi.1 d).ne' (M d e)
    simp_rw [hterm]
    exact hcolM
  · intro d e hL0
    have hne : d ≠ e := by
      rintro rfl
      linarith [hdiag d]
    have hC0 : Ctot d e = 0 := hCtot_zero_of_not d e (by intro h; linarith [h.1])
    simp [Q, M, hne, hC0]
  · intro d e hL1
    have hMpos : 0 < M d e := by
      by_cases hde : d = e
      · subst hde
        simp only [M, ↓reduceIte, hCtot_zero_of_not d d (by simp), mul_zero, add_zero]
        linarith [heps_bound d]
      · simp only [M, hde, ↓reduceIte, zero_add]
        exact mul_pos heps_pos (hCtot_pos d e hL1 hde)
    exact mul_pos (inv_pos.mpr (hpi.1 d)) hMpos

end Propositions35And36

section NonConnectedLabyrinths

/-- Block-diagonality across disjoint labyrinth components $\mathcal{E} = \bigsqcup_{m \in M}
\mathcal{E}_m$: transitions between distinct components $m \neq m'$ have zero probability
(`Section 3.4`). -/
@[expose] def IsBlockDiagonalLabyrinth {I M : Type*} {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ) : Prop :=
  ∀ (m m' : M) (d : E_m m) (e : E_m m'), m ≠ m' → P (.inr ⟨m, d⟩) (.inr ⟨m', e⟩) = 0

theorem isBlockDiagonalLabyrinth_iff {I M : Type*} {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ) :
    IsBlockDiagonalLabyrinth P ↔
      ∀ (m m' : M) (d : E_m m) (e : E_m m'), m ≠ m' → P (.inr ⟨m, d⟩) (.inr ⟨m', e⟩) = 0 :=
  Iff.rfl

/-- Hypothesis `(H1)` on a disjoint union of labyrinths $\mathcal{E} = \bigsqcup_{m \in M}
\mathcal{E}_m$ is equivalent to $P_{\mathcal{E}_m \times I} = \mathbf{1}_{\mathcal{E}_m} \pi_I^t$
for every component $m \in M$ (`Section 3.4`). -/
theorem nonconnected_h1_iff {I M : Type*} {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ)
    (pi : (I ⊕ Σ m, E_m m) → ℝ) :
    SatisfiesH1 P pi ↔
      ∀ (m : M) (d : E_m m) (i : I), P (.inr ⟨m, d⟩) (.inl i) = pi (.inl i) := by
  rw [satisfiesH1_iff]
  exact ⟨fun h m d i ↦ h ⟨m, d⟩ i, fun h ⟨m, d⟩ i ↦ h m d i⟩

/-- Componentwise row-sum identity $P_{\mathcal{E}_m \times \mathcal{E}_m}
\mathbf{1}_{\mathcal{E}_m} = \pi(\mathcal{E}) \mathbf{1}_{\mathcal{E}_m}$ for non-connected
labyrinths (`Section 3.4`). -/
theorem nonconnected_blockEE_rowSum_eq {I M : Type*} [Fintype I] [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ}
    {pi : (I ⊕ Σ m, E_m m) → ℝ}
    (hP : IsStochasticMatrix P) (hpi : IsProbDist pi)
    (hH1 : SatisfiesH1 P pi) (hdiag : IsBlockDiagonalLabyrinth P)
    (m : M) (d : E_m m) :
    ∑ e : E_m m, P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩) = piMassE pi := by
  have hrow := blockEE_rowSum_eq hP hpi hH1 ⟨m, d⟩
  simp only [blockEE_apply, Fintype.sum_sigma] at hrow
  have hsingle :
      ∑ m' : M, ∑ e : E_m m', P (.inr ⟨m, d⟩) (.inr ⟨m', e⟩) =
        ∑ e : E_m m, P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩) := by
    refine Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
    exact Finset.sum_eq_zero fun e _ ↦ hdiag m m' d e (Ne.symm hm')
  rwa [hsingle] at hrow

/-- Hypothesis `(H2)` on block-diagonal non-connected labyrinths decouples into
$\pi(\mathcal{E}) \pi_{\mathcal{E}_m}^t = \pi_{\mathcal{E}_m}^t
P_{\mathcal{E}_m \times \mathcal{E}_m}$ for each $m \in M$ (`Section 3.4`). -/
theorem nonconnected_h2_iff {I M : Type*} [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ}
    {pi : (I ⊕ Σ m, E_m m) → ℝ}
    (hdiag : IsBlockDiagonalLabyrinth P) :
    SatisfiesH2 P pi ↔
      ∀ (m : M) (e : E_m m),
        ∑ d : E_m m, pi (.inr ⟨m, d⟩) * P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩) =
          piMassE pi * pi (.inr ⟨m, e⟩) := by
  rw [satisfiesH2_iff]
  have hsum : ∀ (m : M) (e : E_m m),
      ∑ x : Σ m', E_m m', pi (.inr x) * P (.inr x) (.inr ⟨m, e⟩) =
        ∑ d : E_m m, pi (.inr ⟨m, d⟩) * P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩) := by
    intro m e
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [hdiag m' m d e hm', mul_zero]
  constructor
  · intro h m e
    rw [← hsum m e]
    exact h ⟨m, e⟩
  · rintro h ⟨m, e⟩
    rw [hsum m e]
    exact h m e

/-- Componentwise stationary distribution formula
$\pi_{\mathcal{E}_m} = \pi(I)^{-1} \pi_I^t P_{I \times \mathcal{E}_m}$ for each $m \in M$
(`Section 3.4`). -/
theorem nonconnected_piEm_eq {I M : Type*} [Fintype I] [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ}
    {pi : (I ⊕ Σ m, E_m m) → ℝ}
    (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (hH2 : SatisfiesH2 P pi) (hdiag : IsBlockDiagonalLabyrinth P)
    (hI : piMassI pi ≠ 0) (m : M) (e : E_m m) :
    pi (.inr ⟨m, e⟩) = (piMassI pi)⁻¹ * ∑ i : I, pi (.inl i) * P (.inl i) (.inr ⟨m, e⟩) := by
  have hst := congr_fun hstat (.inr ⟨m, e⟩)
  change ∑ a : I ⊕ Σ m', E_m m', pi a * P a (.inr ⟨m, e⟩) = pi (.inr ⟨m, e⟩) at hst
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hst
  have hsingle :
      ∑ m' : M, ∑ d : E_m m', pi (.inr ⟨m', d⟩) * P (.inr ⟨m', d⟩) (.inr ⟨m, e⟩) =
        ∑ d : E_m m, pi (.inr ⟨m, d⟩) * P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩) := by
    refine Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [hdiag m' m d e hm', mul_zero]
  rw [hsingle, (nonconnected_h2_iff hdiag).mp hH2 m e] at hst
  have hmass : piMassI pi + piMassE pi = 1 := piMassI_add_piMassE_eq_one hpi
  have hsplit : pi (.inr ⟨m, e⟩) =
      piMassI pi * pi (.inr ⟨m, e⟩) + piMassE pi * pi (.inr ⟨m, e⟩) := by
    rw [← add_mul, hmass, one_mul]
  have hcleared : piMassI pi * pi (.inr ⟨m, e⟩) =
      ∑ i : I, pi (.inl i) * P (.inl i) (.inr ⟨m, e⟩) := by
    linarith
  rw [← hcleared, inv_mul_cancel_left₀ hI]

/-- Additive decomposition of the reduced labyrinth entropy $H'(P_{\mathcal{E} \times \mathcal{E}})$
across disjoint labyrinth components (`Section 3.4`): maximizing $H'(P_{\mathcal{E} \times
\mathcal{E}})$ decouples into independent componentwise maximizations on each $m \in M$. -/
theorem nonconnected_labyrinthEntropy_eq_sum {I M : Type*} [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ}
    {pi : (I ⊕ Σ m, E_m m) → ℝ}
    (hdiag : IsBlockDiagonalLabyrinth P) :
    labyrinthEntropy (blockEE P) pi =
      ∑ m : M, -∑ d : E_m m,
        pi (.inr ⟨m, d⟩) * ∑ e : E_m m,
          P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩) * Real.log (P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩)) := by
  rw [labyrinthEntropy_def, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  simp [blockEE_apply, hdiag m m' d e (Ne.symm hm')]

/-- Under irreducibility of a block-diagonal chain $P$ on $I \sqcup \bigsqcup_{m \in M}
\mathcal{E}_m$, every nonempty labyrinth component $\mathcal{E}_m$ receives positive transition
mass from at least one visible state $i_m \in I$ (`Section 3.4`). -/
theorem nonconnected_exists_entry_from_visible {I M : Type*} [Fintype I] [Nonempty I] [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ}
    (hP : IsStochasticMatrix P) (hirr : P.IsIrreducible)
    (hdiag : IsBlockDiagonalLabyrinth P) (m : M) (d₀ : E_m m) :
    ∃ i : I, 0 < ∑ d : E_m m, P (.inl i) (.inr ⟨m, d⟩) := by
  let _ : Quiver (I ⊕ Σ m', E_m m') := P.toQuiver
  let i₀ : I := Classical.arbitrary I
  obtain ⟨p, _⟩ := hirr.connected (.inl i₀) (.inr ⟨m, d₀⟩)
  have hcross :
      ∀ {v : I ⊕ Σ m', E_m m'}, Quiver.Path (.inl i₀) v →
        ∀ d : E_m m, v = .inr ⟨m, d⟩ →
          ∃ (i : I) (e : E_m m), 0 < P (.inl i) (.inr ⟨m, e⟩) := by
    intro v q
    induction q with
    | nil => intro d hv; cases hv
    | @cons w z q' edge ih =>
      intro d hv
      cases w with
      | inl i => rw [hv] at edge; exact ⟨i, d, edge.down⟩
      | inr x =>
        rcases x with ⟨m', e'⟩
        by_cases hm : m' = m
        · subst hm; exact ih e' rfl
        · rw [hv] at edge
          have hzero : P (.inr ⟨m', e'⟩) (.inr ⟨m, d⟩) = 0 := hdiag m' m e' d hm
          linarith [edge.down]
  obtain ⟨i, e, hpos⟩ := hcross p d₀ rfl
  refine ⟨i, lt_of_lt_of_le hpos ?_⟩
  exact Finset.single_le_sum (fun d _ ↦ hP.1 (.inl i) (.inr ⟨m, d⟩)) (Finset.mem_univ e)

section ComponentOptimization

private lemma sum_sigma_eq_single_row {M : Type*} [Fintype M] {E_m : M → Type*}
    [∀ m, Fintype (E_m m)] {A : (Σ m, E_m m) → (Σ m, E_m m) → ℝ}
    (hA : ∀ m m' d e, m ≠ m' → A ⟨m, d⟩ ⟨m', e⟩ = 0) (m : M) (d : E_m m) :
    ∑ y : Σ m', E_m m', A ⟨m, d⟩ y = ∑ e : E_m m, A ⟨m, d⟩ ⟨m, e⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
  exact Finset.sum_eq_zero fun e _ ↦ hA m m' d e hm'.symm

private lemma sum_sigma_eq_single_col {M : Type*} [Fintype M] {E_m : M → Type*}
    [∀ m, Fintype (E_m m)] {A : (Σ m, E_m m) → (Σ m, E_m m) → ℝ}
    (hA : ∀ m m' d e, m ≠ m' → A ⟨m, d⟩ ⟨m', e⟩ = 0) (v : (Σ m, E_m m) → ℝ)
    (m : M) (e : E_m m) :
    ∑ x : Σ m', E_m m', v x * A x ⟨m, e⟩ = ∑ d : E_m m, v ⟨m, d⟩ * A ⟨m, d⟩ ⟨m, e⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [hA m' m d e hm', mul_zero]

/-- Diagonal block $P_{\mathcal{E}_m \times \mathcal{E}_m}$ extracted on component $m \in M$. -/
@[expose] def nonconnectedBlock {I M : Type*} {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ) (m : M) : Matrix (E_m m) (E_m m) ℝ :=
  fun d e ↦ P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩)

theorem nonconnectedBlock_def {I M : Type*} {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ) (m : M) :
    nonconnectedBlock P m = fun d e ↦ P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩) := rfl

@[simp]
theorem nonconnectedBlock_apply {I M : Type*} {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ) (m : M) (d e : E_m m) :
    nonconnectedBlock P m d e = P (.inr ⟨m, d⟩) (.inr ⟨m, e⟩) := rfl

/-- Componentwise labyrinth entropy
$-\sum_{d \in \mathcal{E}_m} \pi(d) \sum_{e \in \mathcal{E}_m} Q(d, e) \log Q(d, e)$
for a component block $Q \in \mathbb{R}^{\mathcal{E}_m \times \mathcal{E}_m}$
(`Section 3.4`). -/
@[expose] noncomputable def nonconnectedComponentEntropy {I M : Type*} {E_m : M → Type*}
    (m : M) [Fintype (E_m m)] (Q : Matrix (E_m m) (E_m m) ℝ)
    (pi : (I ⊕ Σ m', E_m m') → ℝ) : ℝ :=
  -∑ d : E_m m, pi (.inr ⟨m, d⟩) * ∑ e : E_m m, Q d e * Real.log (Q d e)

theorem nonconnectedComponentEntropy_def {I M : Type*} {E_m : M → Type*}
    (m : M) [Fintype (E_m m)] (Q : Matrix (E_m m) (E_m m) ℝ)
    (pi : (I ⊕ Σ m', E_m m') → ℝ) :
    nonconnectedComponentEntropy m Q pi =
      -∑ d : E_m m, pi (.inr ⟨m, d⟩) * ∑ e : E_m m, Q d e * Real.log (Q d e) := rfl

theorem nonconnected_labyrinthEntropy_eq_sum_componentEntropy {I M : Type*} [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi : (I ⊕ Σ m, E_m m) → ℝ}
    (hdiag : IsBlockDiagonalLabyrinth P) :
    labyrinthEntropy (blockEE P) pi =
      ∑ m : M, nonconnectedComponentEntropy m (nonconnectedBlock P m) pi := by
  rw [nonconnected_labyrinthEntropy_eq_sum hdiag]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nonconnectedComponentEntropy_def]
  simp only [nonconnectedBlock_apply]

/-- Assemble component labyrinth matrices $Q_m \in \mathbb{R}^{\mathcal{E}_m \times \mathcal{E}_m}$
into a block-diagonal transition matrix preserving $P_{I \times (I \sqcup \mathcal{E})}$ and
$P_{\mathcal{E} \times I}$ (`Section 3.4`). -/
@[expose] def nonconnectedAssemble {I M : Type*} [DecidableEq M] {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ)
    (Q : ∀ m : M, Matrix (E_m m) (E_m m) ℝ) :
    Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ :=
  fun a b ↦
    match a, b with
    | .inl i, b => P (.inl i) b
    | .inr x, .inl j => P (.inr x) (.inl j)
    | .inr ⟨m, d⟩, .inr ⟨m', e⟩ => if h : m = m' then Q m d (h ▸ e) else 0

theorem nonconnectedAssemble_def {I M : Type*} [DecidableEq M] {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ)
    (Q : ∀ m : M, Matrix (E_m m) (E_m m) ℝ) :
    nonconnectedAssemble P Q = fun a b ↦
      match a, b with
      | .inl i, b => P (.inl i) b
      | .inr x, .inl j => P (.inr x) (.inl j)
      | .inr ⟨m, d⟩, .inr ⟨m', e⟩ => if h : m = m' then Q m d (h ▸ e) else 0 := rfl

@[simp]
theorem nonconnectedAssemble_inl {I M : Type*} [DecidableEq M] {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ)
    (Q : ∀ m : M, Matrix (E_m m) (E_m m) ℝ) (i : I) (b : I ⊕ Σ m, E_m m) :
    nonconnectedAssemble P Q (.inl i) b = P (.inl i) b := rfl

@[simp]
theorem nonconnectedAssemble_inr_inl {I M : Type*} [DecidableEq M] {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ)
    (Q : ∀ m : M, Matrix (E_m m) (E_m m) ℝ) (x : Σ m, E_m m) (j : I) :
    nonconnectedAssemble P Q (.inr x) (.inl j) = P (.inr x) (.inl j) := rfl

@[simp]
theorem nonconnectedAssemble_inr_inr_same {I M : Type*} [DecidableEq M] {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ)
    (Q : ∀ m : M, Matrix (E_m m) (E_m m) ℝ) (m : M) (d e : E_m m) :
    nonconnectedAssemble P Q (.inr ⟨m, d⟩) (.inr ⟨m, e⟩) = Q m d e := by
  simp [nonconnectedAssemble]

@[simp]
theorem nonconnectedAssemble_inr_inr_ne {I M : Type*} [DecidableEq M] {E_m : M → Type*}
    (P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ)
    (Q : ∀ m : M, Matrix (E_m m) (E_m m) ℝ) {m m' : M} (h : m ≠ m')
    (d : E_m m) (e : E_m m') :
    nonconnectedAssemble P Q (.inr ⟨m, d⟩) (.inr ⟨m', e⟩) = 0 := by
  simp [nonconnectedAssemble, h]

/-- Feasibility of an unrescaled component labyrinth block $Q \in \mathbb{R}^{\mathcal{E}_m
\times \mathcal{E}_m}$: nonnegativity, row sums $\pi(\mathcal{E})$, component `(H2)`, and
`(H3)` relative to $L_m$ (`Section 3.4`). -/
@[expose] def NonconnectedComponentFeasible {I M : Type*} [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)] (m : M)
    (L_m : Matrix (E_m m) (E_m m) ℝ) (pi : (I ⊕ Σ m', E_m m') → ℝ)
    (Q : Matrix (E_m m) (E_m m) ℝ) : Prop :=
  (∀ d e, 0 ≤ Q d e) ∧
    (∀ d, ∑ e, Q d e = piMassE pi) ∧
    (∀ e, ∑ d, pi (.inr ⟨m, d⟩) * Q d e = piMassE pi * pi (.inr ⟨m, e⟩)) ∧
    SatisfiesH3 L_m Q

theorem nonconnectedComponentFeasible_iff {I M : Type*} [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)] (m : M)
    (L_m : Matrix (E_m m) (E_m m) ℝ) (pi : (I ⊕ Σ m', E_m m') → ℝ)
    (Q : Matrix (E_m m) (E_m m) ℝ) :
    NonconnectedComponentFeasible m L_m pi Q ↔
      (∀ d e, 0 ≤ Q d e) ∧
        (∀ d, ∑ e, Q d e = piMassE pi) ∧
        (∀ e, ∑ d, pi (.inr ⟨m, d⟩) * Q d e = piMassE pi * pi (.inr ⟨m, e⟩)) ∧
        SatisfiesH3 L_m Q := Iff.rfl

/-- Componentwise decoupling of `LabyrinthFeasible` for a block-diagonal communication matrix $L$
on $\bigsqcup_{m \in M} \mathcal{E}_m$ (`Section 3.4`). -/
theorem nonconnected_labyrinthFeasible_iff {M : Type*} [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {L : Matrix (Σ m, E_m m) (Σ m, E_m m) ℝ}
    (hLdiag : ∀ (m m' : M) (d : E_m m) (e : E_m m'), m ≠ m' → L ⟨m, d⟩ ⟨m', e⟩ = 0)
    (piHatE : (Σ m, E_m m) → ℝ) (PHat : Matrix (Σ m, E_m m) (Σ m, E_m m) ℝ) :
    LabyrinthFeasible L piHatE PHat ↔
      (∀ (m m' : M) (d : E_m m) (e : E_m m'), m ≠ m' → PHat ⟨m, d⟩ ⟨m', e⟩ = 0) ∧
        ∀ m : M,
          LabyrinthFeasible (fun d e ↦ L ⟨m, d⟩ ⟨m, e⟩) (fun d ↦ piHatE ⟨m, d⟩)
            (fun d e ↦ PHat ⟨m, d⟩ ⟨m, e⟩) := by
  constructor
  · rintro ⟨hnonneg, hrow, hstat, hH3⟩
    have hoff : ∀ m m' d e, m ≠ m' → PHat ⟨m, d⟩ ⟨m', e⟩ = 0 :=
      fun m m' d e hm ↦ hH3 ⟨m, d⟩ ⟨m', e⟩ (hLdiag m m' d e hm)
    refine ⟨hoff, fun m ↦ ⟨fun d e ↦ hnonneg ⟨m, d⟩ ⟨m, e⟩, fun d ↦ ?_, fun e ↦ ?_, ?_⟩⟩
    · simpa only [sum_sigma_eq_single_row hoff m d] using hrow ⟨m, d⟩
    · simpa only [sum_sigma_eq_single_col hoff piHatE m e] using hstat ⟨m, e⟩
    · exact fun d e h0 ↦ hH3 ⟨m, d⟩ ⟨m, e⟩ h0
  · rintro ⟨hoff, hcomp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨m, d⟩ ⟨m', e⟩
      by_cases hm : m = m'
      · subst hm; exact (hcomp m).1 d e
      · rw [hoff m m' d e hm]
    · rintro ⟨m, d⟩
      rw [sum_sigma_eq_single_row hoff m d]; exact (hcomp m).2.1 d
    · rintro ⟨m, e⟩
      rw [sum_sigma_eq_single_col hoff piHatE m e]; exact (hcomp m).2.2.1 e
    · rintro ⟨m, d⟩ ⟨m', e⟩ h0
      by_cases hm : m = m'
      · subst hm; exact (hcomp m).2.2.2 d e h0
      · exact hoff m m' d e hm

/-- Existence of a feasible rescaled matrix $\widehat{P}$ for a block-diagonal $L$ decouples into
independent componentwise feasibility problems on each $\mathcal{E}_m$ (`Section 3.4`). -/
theorem nonconnected_exists_labyrinthFeasible_iff {M : Type*} [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {L : Matrix (Σ m, E_m m) (Σ m, E_m m) ℝ}
    (hLdiag : ∀ (m m' : M) (d : E_m m) (e : E_m m'), m ≠ m' → L ⟨m, d⟩ ⟨m', e⟩ = 0)
    (piHatE : (Σ m, E_m m) → ℝ) :
    (∃ PHat : Matrix (Σ m, E_m m) (Σ m, E_m m) ℝ, LabyrinthFeasible L piHatE PHat) ↔
      ∀ m : M, ∃ Q : Matrix (E_m m) (E_m m) ℝ,
        LabyrinthFeasible (fun d e ↦ L ⟨m, d⟩ ⟨m, e⟩) (fun d ↦ piHatE ⟨m, d⟩) Q := by
  classical
  constructor
  · rintro ⟨PHat, hPHat⟩ m
    exact ⟨fun d e ↦ PHat ⟨m, d⟩ ⟨m, e⟩,
      ((nonconnected_labyrinthFeasible_iff hLdiag piHatE PHat).mp hPHat).2 m⟩
  · intro hcomp
    choose Q hQ using hcomp
    let PHat : Matrix (Σ m, E_m m) (Σ m, E_m m) ℝ := fun x y ↦
      if h : x.1 = y.1 then Q x.1 x.2 (h ▸ y.2) else 0
    refine ⟨PHat, (nonconnected_labyrinthFeasible_iff hLdiag piHatE PHat).mpr ⟨?_, ?_⟩⟩
    · intro m m' d e hm; simp [PHat, hm]
    · intro m
      have heq : (fun d e ↦ PHat ⟨m, d⟩ ⟨m, e⟩) = Q m := by ext d e; simp [PHat]
      rw [heq]; exact hQ m

/-- Rescaling a component weight vector $\pi_{\mathcal{E}_m}$ by its nonzero mass preserves
componentwise `LabyrinthFeasible` (`Section 3.4`). -/
theorem nonconnected_labyrinthFeasible_component_norm_iff {M : Type*}
    {E_m : M → Type*} [∀ m, Fintype (E_m m)] (m : M)
    (L_m : Matrix (E_m m) (E_m m) ℝ) (piHatE : (Σ m', E_m m') → ℝ)
    (hmass : ∑ d : E_m m, piHatE ⟨m, d⟩ ≠ 0) (Q : Matrix (E_m m) (E_m m) ℝ) :
    LabyrinthFeasible L_m (fun d ↦ piHatE ⟨m, d⟩) Q ↔
      LabyrinthFeasible L_m
        (fun d ↦ (∑ c : E_m m, piHatE ⟨m, c⟩)⁻¹ * piHatE ⟨m, d⟩) Q := by
  let w : ℝ := ∑ c : E_m m, piHatE ⟨m, c⟩
  simp only [labyrinthFeasible_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  have hsum : ∀ e : E_m m,
      ∑ d : E_m m, (w⁻¹ * piHatE ⟨m, d⟩) * Q d e =
        w⁻¹ * ∑ d : E_m m, piHatE ⟨m, d⟩ * Q d e := fun e ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
  constructor
  · intro hstat e; rw [hsum e, hstat e]
  · intro hstat e; exact mul_left_cancel₀ (inv_ne_zero hmass) ((hsum e).symm.trans (hstat e))

/-- For $\pi(\mathcal{E}) > 0$, `NonconnectedComponentFeasible` of $Q$ is equivalent to
`LabyrinthFeasible` of $\pi(\mathcal{E})^{-1} Q$ (`Section 3.4`). -/
theorem nonconnectedComponentFeasible_iff_labyrinthFeasible {I M : Type*} [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)] (m : M)
    (L_m : Matrix (E_m m) (E_m m) ℝ) {pi : (I ⊕ Σ m', E_m m') → ℝ}
    (hE : 0 < piMassE pi) (Q : Matrix (E_m m) (E_m m) ℝ) :
    NonconnectedComponentFeasible m L_m pi Q ↔
      LabyrinthFeasible L_m (fun d ↦ piHatE pi ⟨m, d⟩) ((piMassE pi)⁻¹ • Q) := by
  have hE_ne : piMassE pi ≠ 0 := hE.ne'
  rw [nonconnectedComponentFeasible_iff, labyrinthFeasible_iff]
  have hstat_eq : ∀ e : E_m m,
      ∑ d : E_m m, piHatE pi ⟨m, d⟩ * ((piMassE pi)⁻¹ • Q) d e =
        (piMassE pi)⁻¹ * ((piMassE pi)⁻¹ * ∑ d : E_m m, pi (.inr ⟨m, d⟩) * Q d e) := fun e ↦ by
    simp only [piHatE_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  constructor
  · rintro ⟨hnonneg, hrow, hH2, hH3⟩
    refine ⟨fun d e ↦ mul_nonneg (inv_nonneg.mpr hE.le) (hnonneg d e), fun d ↦ ?_, fun e ↦ ?_,
      fun d e hL0 ↦ by simp [hH3 d e hL0]⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow d, inv_mul_cancel₀ hE_ne]
    · rw [hstat_eq e, hH2 e, inv_mul_cancel_left₀ hE_ne, piHatE_apply]
  · rintro ⟨hnonneg, hrow, hH2, hH3⟩
    refine ⟨fun d e ↦ ?_, fun d ↦ ?_, fun e ↦ ?_, fun d e hL0 ↦ ?_⟩
    · simpa [mul_inv_cancel_left₀ hE_ne] using mul_nonneg hE.le (hnonneg d e)
    · have hd := congrArg (piMassE pi * ·) (hrow d)
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hd
      rwa [← mul_assoc, mul_inv_cancel₀ hE_ne, one_mul, mul_one] at hd
    · have h1 := (hstat_eq e).symm.trans (hH2 e)
      rw [piHatE_apply] at h1
      have h2 := mul_left_cancel₀ (inv_ne_zero hE_ne) h1
      calc
        ∑ d : E_m m, pi (.inr ⟨m, d⟩) * Q d e
          = piMassE pi * ((piMassE pi)⁻¹ * ∑ d : E_m m, pi (.inr ⟨m, d⟩) * Q d e) := by
            rw [mul_inv_cancel_left₀ hE_ne]
        _ = piMassE pi * pi (.inr ⟨m, e⟩) := by rw [h2]
    · have h0 := hH3 d e hL0
      simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero] at h0
      exact h0.resolve_left hE_ne

/-- Under `(H1)` and $\pi(\mathcal{E}) > 0$, `LabyrinthFeasible` for `rescaledLabyrinthMatrix P pi`
with a block-diagonal communication matrix $L$ is equivalent to $P$ being block-diagonal,
satisfying `(H2)`, and satisfying componentwise `(H3)` (`Section 3.4`). -/
theorem nonconnected_rescaled_labyrinthFeasible_iff {I M : Type*} [Fintype I] [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi : (I ⊕ Σ m, E_m m) → ℝ}
    (hP : IsStochasticMatrix P) (hpi : IsProbDist pi) (hH1 : SatisfiesH1 P pi)
    (hE : 0 < piMassE pi) {L : Matrix (Σ m, E_m m) (Σ m, E_m m) ℝ}
    (hLdiag : ∀ (m m' : M) (d : E_m m) (e : E_m m'), m ≠ m' → L ⟨m, d⟩ ⟨m', e⟩ = 0) :
    LabyrinthFeasible L (piHatE pi) (rescaledLabyrinthMatrix P pi) ↔
      IsBlockDiagonalLabyrinth P ∧ SatisfiesH2 P pi ∧
        ∀ m : M, SatisfiesH3 (fun d e ↦ L ⟨m, d⟩ ⟨m, e⟩) (nonconnectedBlock P m) := by
  have hE_ne : piMassE pi ≠ 0 := hE.ne'
  constructor
  · intro hfeas
    have hdiag : IsBlockDiagonalLabyrinth P := fun m m' d e hm ↦ by
      have h0 := hfeas.2.2.2 ⟨m, d⟩ ⟨m', e⟩ (hLdiag m m' d e hm)
      rw [rescaledLabyrinthMatrix_apply, mul_eq_zero, inv_eq_zero] at h0
      exact h0.resolve_left hE_ne
    refine ⟨hdiag, (satisfiesH2_iff_stationary_rescaled hE_ne).mpr (funext hfeas.2.2.1),
      fun m d e hL0 ↦ ?_⟩
    have h0 := hfeas.2.2.2 ⟨m, d⟩ ⟨m, e⟩ hL0
    rw [rescaledLabyrinthMatrix_apply, mul_eq_zero, inv_eq_zero] at h0
    exact h0.resolve_left hE_ne
  · rintro ⟨hdiag, hH2, hH3⟩
    have hresP := rescaledLabyrinthMatrix_isRowStochasticMatrix hP hpi hH1 hE
    refine ⟨hresP.1, hresP.2,
      fun e ↦ congr_fun ((satisfiesH2_iff_stationary_rescaled hE_ne).mp hH2) e, ?_⟩
    rintro ⟨m, d⟩ ⟨m', e⟩ hL0
    rw [rescaledLabyrinthMatrix_apply]
    by_cases hm : m = m'
    · subst hm; rw [← nonconnectedBlock_apply P m d e, hH3 m d e hL0, mul_zero]
    · rw [hdiag m m' d e hm, mul_zero]

/-- Assembling componentwise feasible blocks $Q_m$ into `nonconnectedAssemble P Q` preserves
$P_{I \times (I \sqcup \mathcal{E})}$ and $P_{\mathcal{E} \times I}$ and yields a stationary
row-stochastic chain satisfying `IsBlockDiagonalLabyrinth`, `(H1)`, `(H2)`, and componentwise
`(H3)` (`Section 3.4`). -/
theorem nonconnected_assemble_feasible {I M : Type*} [Fintype I] [Fintype M] [DecidableEq M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi : (I ⊕ Σ m, E_m m) → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    (L_m : ∀ m : M, Matrix (E_m m) (E_m m) ℝ) (Q : ∀ m : M, Matrix (E_m m) (E_m m) ℝ)
    (hQ : ∀ m : M, NonconnectedComponentFeasible m (L_m m) pi (Q m)) :
    (∀ (i : I) (b : I ⊕ Σ m, E_m m), nonconnectedAssemble P Q (.inl i) b = P (.inl i) b) ∧
      (∀ (x : Σ m, E_m m) (j : I),
        nonconnectedAssemble P Q (.inr x) (.inl j) = P (.inr x) (.inl j)) ∧
      (∀ (m : M) (d e : E_m m), nonconnectedBlock (nonconnectedAssemble P Q) m d e = Q m d e) ∧
      IsStochasticMatrix (nonconnectedAssemble P Q) ∧
      IsStationaryMeasure (nonconnectedAssemble P Q) pi ∧
      IsBlockDiagonalLabyrinth (nonconnectedAssemble P Q) ∧
      SatisfiesH1 (nonconnectedAssemble P Q) pi ∧
      SatisfiesH2 (nonconnectedAssemble P Q) pi ∧
      ∀ m : M, SatisfiesH3 (L_m m) (nonconnectedBlock (nonconnectedAssemble P Q) m) := by
  set P' := nonconnectedAssemble P Q
  have hdiag' : IsBlockDiagonalLabyrinth P' := fun m m' d e hm ↦
    nonconnectedAssemble_inr_inr_ne P Q hm d e
  have hH1' : SatisfiesH1 P' pi := fun x i ↦ by simpa [P'] using hH1 x i
  have hH2' : SatisfiesH2 P' pi := by
    rw [nonconnected_h2_iff hdiag']
    intro m e
    simp only [P', nonconnectedAssemble_inr_inr_same]
    exact (hQ m).2.2.1 e
  have hP' : IsStochasticMatrix P' := by
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨m, d⟩) (j | ⟨m', e⟩)
      · exact hP.1 (.inl i) (.inl j)
      · exact hP.1 (.inl i) (.inr ⟨m', e⟩)
      · exact hP.1 (.inr ⟨m, d⟩) (.inl j)
      · by_cases hm : m = m'
        · subst hm; simpa [P'] using (hQ m).1 d e
        · simp [P', hm]
    · rintro (i | ⟨m, d⟩)
      · simpa [P'] using hP.2 (.inl i)
      · rw [Fintype.sum_sum_type]
        have hI_sum : ∑ j : I, P' (.inr ⟨m, d⟩) (.inl j) = piMassI pi := by
          simp only [P', nonconnectedAssemble_inr_inl, hH1 ⟨m, d⟩, piMassI_def]
        have hE_sum : ∑ y : Σ m', E_m m', P' (.inr ⟨m, d⟩) (.inr y) = piMassE pi := by
          have hsingle := sum_sigma_eq_single_row (A := fun x y ↦ P' (.inr x) (.inr y))
            (fun m₁ m₂ d₁ e₁ hne ↦ hdiag' m₁ m₂ d₁ e₁ hne) m d
          rw [hsingle]
          simp only [P', nonconnectedAssemble_inr_inr_same]
          exact (hQ m).2.1 d
        rw [hI_sum, hE_sum, piMassI_add_piMassE_eq_one hpi]
  have hstat' : IsStationaryMeasure P' pi := by
    funext x
    rcases x with j | ⟨m, e⟩
    · change ∑ a : I ⊕ Σ m', E_m m', pi a * P' a (.inl j) = pi (.inl j)
      rw [Fintype.sum_sum_type]
      have hst := congr_fun hstat (.inl j)
      change ∑ a : I ⊕ Σ m', E_m m', pi a * P a (.inl j) = pi (.inl j) at hst
      simpa [P', Fintype.sum_sum_type] using hst
    · change ∑ a : I ⊕ Σ m', E_m m', pi a * P' a (.inr ⟨m, e⟩) = pi (.inr ⟨m, e⟩)
      rw [Fintype.sum_sum_type]
      have hI_term :
          ∑ i : I, pi (.inl i) * P' (.inl i) (.inr ⟨m, e⟩) =
            piMassI pi * pi (.inr ⟨m, e⟩) := by
        simp only [P', nonconnectedAssemble_inl]
        simpa [blockIE_apply] using (piMassI_mul_piE_eq hstat hpi hH2 ⟨m, e⟩).symm
      have hE_term :
          ∑ x : Σ m', E_m m', pi (.inr x) * P' (.inr x) (.inr ⟨m, e⟩) =
            piMassE pi * pi (.inr ⟨m, e⟩) := by
        have hsingle := sum_sigma_eq_single_col (A := fun x y ↦ P' (.inr x) (.inr y))
          (fun m₁ m₂ d₁ e₁ hne ↦ hdiag' m₁ m₂ d₁ e₁ hne) (fun x ↦ pi (.inr x)) m e
        rw [hsingle]
        simp only [P', nonconnectedAssemble_inr_inr_same]
        exact (hQ m).2.2.1 e
      rw [hI_term, hE_term, ← add_mul, piMassI_add_piMassE_eq_one hpi, one_mul]
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun m d e ↦ nonconnectedAssemble_inr_inr_same P Q m d e,
    hP', hstat', hdiag', hH1', hH2', fun m d e hL0 ↦ ?_⟩
  simp only [P', nonconnectedBlock_apply, nonconnectedAssemble_inr_inr_same]
  exact (hQ m).2.2.2 d e hL0

/-- Comparing total chain entropies $h(P_1, \pi_1) \le h(P_2, \pi_2)$ under `(H1)` and matching
$\pi_I$, $\pi_{\mathcal{E}}$, $P_{I \times (I \sqcup \mathcal{E})}$ is equivalent to comparing
reduced labyrinth entropies $H'(P_{1,\mathcal{E}\times\mathcal{E}}) \le
H'(P_{2,\mathcal{E}\times\mathcal{E}})$ (`Section 3.4`). -/
theorem nonconnected_chainEntropy_le_iff_labyrinthEntropy_le {I M : Type*} [Fintype I] [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P₁ P₂ : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi₁ pi₂ : (I ⊕ Σ m, E_m m) → ℝ}
    (hH1₁ : SatisfiesH1 P₁ pi₁) (hH1₂ : SatisfiesH1 P₂ pi₂)
    (hpiI : ∀ i : I, pi₁ (.inl i) = pi₂ (.inl i))
    (hpiE : ∀ x : Σ m, E_m m, pi₁ (.inr x) = pi₂ (.inr x))
    (hPI : ∀ (i : I) (b : I ⊕ Σ m, E_m m), P₁ (.inl i) b = P₂ (.inl i) b) :
    markovEntropyRate pi₁ P₁ ≤ markovEntropyRate pi₂ P₂ ↔
      labyrinthEntropy (blockEE P₁) pi₁ ≤ labyrinthEntropy (blockEE P₂) pi₂ :=
  chainEntropy_le_iff_labyrinthEntropy_le hH1₁ hH1₂ hpiI hpiE hPI

/-- Version of `nonconnected_chainEntropy_le_iff_labyrinthEntropy_le` deducing $\pi_{\mathcal{E}}$
from Equation (4) when $\pi(I) \ne 0$, stationarity, and `(H2)` hold (`Section 3.4`). -/
theorem nonconnected_chainEntropy_le_iff_labyrinthEntropy_le_of_H2 {I M : Type*} [Fintype I]
    [Fintype M] {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P₁ P₂ : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi₁ pi₂ : (I ⊕ Σ m, E_m m) → ℝ}
    (hstat₁ : IsStationaryMeasure P₁ pi₁) (hstat₂ : IsStationaryMeasure P₂ pi₂)
    (hpi₁ : IsProbDist pi₁) (hpi₂ : IsProbDist pi₂)
    (hH1₁ : SatisfiesH1 P₁ pi₁) (hH1₂ : SatisfiesH1 P₂ pi₂)
    (hH2₁ : SatisfiesH2 P₁ pi₁) (hH2₂ : SatisfiesH2 P₂ pi₂)
    (hI : piMassI pi₁ ≠ 0) (hpiI : ∀ i : I, pi₁ (.inl i) = pi₂ (.inl i))
    (hPI : ∀ (i : I) (b : I ⊕ Σ m, E_m m), P₁ (.inl i) b = P₂ (.inl i) b) :
    markovEntropyRate pi₁ P₁ ≤ markovEntropyRate pi₂ P₂ ↔
      labyrinthEntropy (blockEE P₁) pi₁ ≤ labyrinthEntropy (blockEE P₂) pi₂ :=
  chainEntropy_le_iff_labyrinthEntropy_le_of_H2 hstat₁ hstat₂ hpi₁ hpi₂ hH1₁ hH1₂ hH2₁ hH2₂ hI
    hpiI hPI

/-- Componentwise dominance of `nonconnectedComponentEntropy` across every $m \in M$ implies
$H'(P_{1,\mathcal{E}\times\mathcal{E}}) \le H'(P_{2,\mathcal{E}\times\mathcal{E}})$
(`Section 3.4`). -/
theorem nonconnected_labyrinthEntropy_le_of_component_le {I M : Type*} [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P₁ P₂ : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi₁ pi₂ : (I ⊕ Σ m, E_m m) → ℝ}
    (hdiag₁ : IsBlockDiagonalLabyrinth P₁) (hdiag₂ : IsBlockDiagonalLabyrinth P₂)
    (hle : ∀ m : M,
      nonconnectedComponentEntropy m (nonconnectedBlock P₁ m) pi₁ ≤
        nonconnectedComponentEntropy m (nonconnectedBlock P₂ m) pi₂) :
    labyrinthEntropy (blockEE P₁) pi₁ ≤ labyrinthEntropy (blockEE P₂) pi₂ := by
  rw [nonconnected_labyrinthEntropy_eq_sum_componentEntropy hdiag₁,
    nonconnected_labyrinthEntropy_eq_sum_componentEntropy hdiag₂]
  exact Finset.sum_le_sum fun m _ ↦ hle m

/-- Componentwise dominance of `nonconnectedComponentEntropy` across every $m \in M$ implies
both $H'$ and $h$ dominance under `(H1)` and matching $\pi_I$, $\pi_{\mathcal{E}}$, and
$P_{I \times (I \sqcup \mathcal{E})}$ (`Section 3.4`). -/
theorem nonconnected_chainEntropy_le_of_component_le {I M : Type*} [Fintype I] [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P₁ P₂ : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi₁ pi₂ : (I ⊕ Σ m, E_m m) → ℝ}
    (hdiag₁ : IsBlockDiagonalLabyrinth P₁) (hdiag₂ : IsBlockDiagonalLabyrinth P₂)
    (hH1₁ : SatisfiesH1 P₁ pi₁) (hH1₂ : SatisfiesH1 P₂ pi₂)
    (hpiI : ∀ i : I, pi₁ (.inl i) = pi₂ (.inl i))
    (hpiE : ∀ x : Σ m, E_m m, pi₁ (.inr x) = pi₂ (.inr x))
    (hPI : ∀ (i : I) (b : I ⊕ Σ m, E_m m), P₁ (.inl i) b = P₂ (.inl i) b)
    (hle : ∀ m : M,
      nonconnectedComponentEntropy m (nonconnectedBlock P₁ m) pi₁ ≤
        nonconnectedComponentEntropy m (nonconnectedBlock P₂ m) pi₂) :
    labyrinthEntropy (blockEE P₁) pi₁ ≤ labyrinthEntropy (blockEE P₂) pi₂ ∧
      markovEntropyRate pi₁ P₁ ≤ markovEntropyRate pi₂ P₂ :=
  have hlab := nonconnected_labyrinthEntropy_le_of_component_le hdiag₁ hdiag₂ hle
  ⟨hlab, (chainEntropy_le_iff_labyrinthEntropy_le hH1₁ hH1₂ hpiI hpiE hPI).mpr hlab⟩

/-- If each $m$-block of $P_2$ maximizes `nonconnectedComponentEntropy m · pi₂` among nonnegative
matrices with row sums $\pi(\mathcal{E})$ and component `(H2)` stationarity, then $P_2$ dominates
every block-diagonal stationary completion $(P_1, \pi_1)$ matching $\pi_I$ and
$P_{I \times (I \sqcup \mathcal{E})}$ in both $H'$ and $h$ (`Section 3.4`). -/
theorem nonconnected_entropy_le_of_component_max {I M : Type*} [Fintype I] [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P₁ P₂ : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi₁ pi₂ : (I ⊕ Σ m, E_m m) → ℝ}
    (hP₁ : IsStochasticMatrix P₁) (hstat₁ : IsStationaryMeasure P₁ pi₁)
    (hstat₂ : IsStationaryMeasure P₂ pi₂) (hpi₁ : IsProbDist pi₁) (hpi₂ : IsProbDist pi₂)
    (hH1₁ : SatisfiesH1 P₁ pi₁) (hH1₂ : SatisfiesH1 P₂ pi₂)
    (hH2₁ : SatisfiesH2 P₁ pi₁) (hH2₂ : SatisfiesH2 P₂ pi₂)
    (hdiag₁ : IsBlockDiagonalLabyrinth P₁) (hdiag₂ : IsBlockDiagonalLabyrinth P₂)
    (hI : piMassI pi₁ ≠ 0) (hpiI : ∀ i : I, pi₁ (.inl i) = pi₂ (.inl i))
    (hPI : ∀ (i : I) (b : I ⊕ Σ m, E_m m), P₁ (.inl i) b = P₂ (.inl i) b)
    (hmax : ∀ (m : M) (Q : Matrix (E_m m) (E_m m) ℝ),
      (∀ d e, 0 ≤ Q d e) →
      (∀ d, ∑ e, Q d e = piMassE pi₂) →
      (∀ e, ∑ d, pi₂ (.inr ⟨m, d⟩) * Q d e = piMassE pi₂ * pi₂ (.inr ⟨m, e⟩)) →
      nonconnectedComponentEntropy m Q pi₂ ≤
        nonconnectedComponentEntropy m (nonconnectedBlock P₂ m) pi₂) :
    labyrinthEntropy (blockEE P₁) pi₁ ≤ labyrinthEntropy (blockEE P₂) pi₂ ∧
      markovEntropyRate pi₁ P₁ ≤ markovEntropyRate pi₂ P₂ := by
  have hmassI : piMassI pi₁ = piMassI pi₂ := by
    simp only [piMassI_def]; exact Finset.sum_congr rfl fun i _ ↦ hpiI i
  have hpiE : ∀ x : Σ m, E_m m, pi₁ (.inr x) = pi₂ (.inr x) := fun x ↦ by
    rw [piE_eq_inv_piMassI_mul hstat₁ hpi₁ hH2₁ hI x,
      piE_eq_inv_piMassI_mul hstat₂ hpi₂ hH2₂ (hmassI ▸ hI) x, hmassI]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [blockIE_apply, hpiI i, hPI i (.inr x)]
  have hmassE : piMassE pi₁ = piMassE pi₂ := by
    simp only [piMassE_def]; exact Finset.sum_congr rfl fun x _ ↦ hpiE x
  refine nonconnected_chainEntropy_le_of_component_le hdiag₁ hdiag₂ hH1₁ hH1₂ hpiI hpiE hPI ?_
  intro m
  have hcomp_eq :
      nonconnectedComponentEntropy m (nonconnectedBlock P₁ m) pi₁ =
        nonconnectedComponentEntropy m (nonconnectedBlock P₁ m) pi₂ := by
    simp only [nonconnectedComponentEntropy_def]
    congr 1; exact Finset.sum_congr rfl fun d _ ↦ by rw [hpiE ⟨m, d⟩]
  rw [hcomp_eq]
  refine hmax m (nonconnectedBlock P₁ m)
    (fun d e ↦ hP₁.1 (.inr ⟨m, d⟩) (.inr ⟨m, e⟩))
    (fun d ↦ (nonconnected_blockEE_rowSum_eq hP₁ hpi₁ hH1₁ hdiag₁ m d).trans hmassE)
    (fun e ↦ ?_)
  simp only [nonconnectedBlock_apply, ← hpiE, ← hmassE]
  exact (nonconnected_h2_iff hdiag₁).mp hH2₁ m e

/-- Componentwise optimization equivalence for the reduced labyrinth entropy
$H'(P_{\mathcal{E}\times\mathcal{E}})$ (`Section 3.4`): a feasible block-diagonal completion
$P$ maximizes $H'$ among feasible block-diagonal completions agreeing with $P$ on
$I \times (I \sqcup \mathcal{E})$ if and only if each $m$-th block maximizes
`nonconnectedComponentEntropy m · pi` over `NonconnectedComponentFeasible m (L_m m) pi`. -/
theorem nonconnected_max_labyrinthEntropy_iff {I M : Type*} [Fintype I] [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi : (I ⊕ Σ m, E_m m) → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (hdiag : IsBlockDiagonalLabyrinth P)
    (L_m : ∀ m : M, Matrix (E_m m) (E_m m) ℝ)
    (hH3 : ∀ m : M, SatisfiesH3 (L_m m) (nonconnectedBlock P m)) :
    (∀ P' : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ,
        IsStochasticMatrix P' → IsStationaryMeasure P' pi →
        IsBlockDiagonalLabyrinth P' → SatisfiesH1 P' pi → SatisfiesH2 P' pi →
        (∀ m : M, SatisfiesH3 (L_m m) (nonconnectedBlock P' m)) →
        (∀ (i : I) (b : I ⊕ Σ m, E_m m), P' (.inl i) b = P (.inl i) b) →
        labyrinthEntropy (blockEE P') pi ≤ labyrinthEntropy (blockEE P) pi) ↔
      (∀ (m : M) (Q : Matrix (E_m m) (E_m m) ℝ),
        NonconnectedComponentFeasible m (L_m m) pi Q →
        nonconnectedComponentEntropy m Q pi ≤
          nonconnectedComponentEntropy m (nonconnectedBlock P m) pi) := by
  classical
  constructor
  · intro hmax m₀ Q₀ hQ₀
    let Q : ∀ m : M, Matrix (E_m m) (E_m m) ℝ := fun m ↦
      if h : m = m₀ then h.symm ▸ Q₀ else nonconnectedBlock P m
    have hQ : ∀ m : M, NonconnectedComponentFeasible m (L_m m) pi (Q m) := by
      intro m
      by_cases hm : m = m₀
      · subst hm; simpa [Q] using hQ₀
      · have hQm : Q m = nonconnectedBlock P m := by
          dsimp [Q]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hm
        rw [hQm]
        exact ⟨fun d e ↦ hP.1 (.inr ⟨m, d⟩) (.inr ⟨m, e⟩),
          fun d ↦ nonconnected_blockEE_rowSum_eq hP hpi hH1 hdiag m d,
          fun e ↦ (nonconnected_h2_iff hdiag).mp hH2 m e, hH3 m⟩
    obtain ⟨hPI', _, hQ', hP', hstat', hdiag', hH1', hH2', hH3'⟩ :=
      nonconnected_assemble_feasible hP hstat hpi hH1 hH2 L_m Q hQ
    have hle := hmax (nonconnectedAssemble P Q) hP' hstat' hdiag' hH1' hH2' hH3' hPI'
    rw [nonconnected_labyrinthEntropy_eq_sum_componentEntropy hdiag',
      nonconnected_labyrinthEntropy_eq_sum_componentEntropy hdiag] at hle
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)] at hle
    conv_rhs at hle => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
    have hrest :
        ∑ m ∈ Finset.univ.erase m₀,
            nonconnectedComponentEntropy m (nonconnectedBlock (nonconnectedAssemble P Q) m) pi =
          ∑ m ∈ Finset.univ.erase m₀,
            nonconnectedComponentEntropy m (nonconnectedBlock P m) pi := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
      have hQm : Q m = nonconnectedBlock P m := by
        dsimp [Q]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hne
      have hblk : nonconnectedBlock (nonconnectedAssemble P Q) m = nonconnectedBlock P m := by
        ext d e; rw [hQ' m d e, hQm]
      rw [hblk]
    have hm₀_blk : nonconnectedBlock (nonconnectedAssemble P Q) m₀ = Q₀ := by
      ext d e; rw [hQ' m₀ d e]; simp [Q]
    rw [hrest, hm₀_blk] at hle
    linarith
  · intro hmax P' hP' _ hdiag' hH1' hH2' hH3' _
    refine nonconnected_labyrinthEntropy_le_of_component_le hdiag' hdiag fun m ↦ ?_
    exact hmax m (nonconnectedBlock P' m)
      ⟨fun d e ↦ hP'.1 (.inr ⟨m, d⟩) (.inr ⟨m, e⟩),
        fun d ↦ nonconnected_blockEE_rowSum_eq hP' hpi hH1' hdiag' m d,
        fun e ↦ (nonconnected_h2_iff hdiag').mp hH2' m e, hH3' m⟩

/-- Componentwise optimization equivalence for the total chain entropy $h(P, \pi)$
(`Section 3.4`): when $\pi(I) \neq 0$, a feasible block-diagonal completion $(P, \pi)$
maximizes $h(P', \pi')$ over all feasible block-diagonal completions matching $\pi_I$ and
$P_{I \times (I \sqcup \mathcal{E})}$ if and only if each $m$-th block maximizes
`nonconnectedComponentEntropy m · pi` over `NonconnectedComponentFeasible m (L_m m) pi`. -/
theorem nonconnected_max_chainEntropy_iff {I M : Type*} [Fintype I] [Fintype M]
    {E_m : M → Type*} [∀ m, Fintype (E_m m)]
    {P : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ} {pi : (I ⊕ Σ m, E_m m) → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P pi) (hpi : IsProbDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) (hdiag : IsBlockDiagonalLabyrinth P)
    (hI : piMassI pi ≠ 0) (L_m : ∀ m : M, Matrix (E_m m) (E_m m) ℝ)
    (hH3 : ∀ m : M, SatisfiesH3 (L_m m) (nonconnectedBlock P m)) :
    (∀ (P' : Matrix (I ⊕ Σ m, E_m m) (I ⊕ Σ m, E_m m) ℝ)
        (pi' : (I ⊕ Σ m, E_m m) → ℝ),
        IsStochasticMatrix P' → IsStationaryMeasure P' pi' → IsProbDist pi' →
        IsBlockDiagonalLabyrinth P' → SatisfiesH1 P' pi' → SatisfiesH2 P' pi' →
        (∀ m : M, SatisfiesH3 (L_m m) (nonconnectedBlock P' m)) →
        (∀ i : I, pi' (.inl i) = pi (.inl i)) →
        (∀ (i : I) (b : I ⊕ Σ m, E_m m), P' (.inl i) b = P (.inl i) b) →
        markovEntropyRate pi' P' ≤ markovEntropyRate pi P) ↔
      (∀ (m : M) (Q : Matrix (E_m m) (E_m m) ℝ),
        NonconnectedComponentFeasible m (L_m m) pi Q →
        nonconnectedComponentEntropy m Q pi ≤
          nonconnectedComponentEntropy m (nonconnectedBlock P m) pi) := by
  constructor
  · intro hmax
    refine (nonconnected_max_labyrinthEntropy_iff hP hstat hpi hH1 hH2 hdiag L_m hH3).mp ?_
    intro P' hP' hstat' hdiag' hH1' hH2' hH3' hPI'
    have hc := hmax P' pi hP' hstat' hpi hdiag' hH1' hH2' hH3' (fun _ ↦ rfl) hPI'
    exact (chainEntropy_le_iff_labyrinthEntropy_le hH1' hH1 (fun _ ↦ rfl) (fun _ ↦ rfl) hPI').mp
      hc
  · intro hmax P' pi' hP' hstat' hpi' hdiag' hH1' hH2' hH3' hpiI' hPI'
    have hmassI : piMassI pi' = piMassI pi := by
      simp only [piMassI_def]; exact Finset.sum_congr rfl fun i _ ↦ hpiI' i
    have hI' : piMassI pi' ≠ 0 := hmassI ▸ hI
    have hpiE' : ∀ x : Σ m, E_m m, pi' (.inr x) = pi (.inr x) := fun x ↦ by
      rw [piE_eq_inv_piMassI_mul hstat' hpi' hH2' hI' x,
        piE_eq_inv_piMassI_mul hstat hpi hH2 hI x, hmassI]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [blockIE_apply, hpiI' i, hPI' i (.inr x)]
    have hmassE' : piMassE pi' = piMassE pi := by
      simp only [piMassE_def]; exact Finset.sum_congr rfl fun x _ ↦ hpiE' x
    have hlab : labyrinthEntropy (blockEE P') pi' ≤ labyrinthEntropy (blockEE P) pi := by
      refine nonconnected_labyrinthEntropy_le_of_component_le hdiag' hdiag fun m ↦ ?_
      have hcomp_eq :
          nonconnectedComponentEntropy m (nonconnectedBlock P' m) pi' =
            nonconnectedComponentEntropy m (nonconnectedBlock P' m) pi := by
        simp only [nonconnectedComponentEntropy_def]
        congr 1; exact Finset.sum_congr rfl fun d _ ↦ by rw [hpiE' ⟨m, d⟩]
      rw [hcomp_eq]
      refine hmax m (nonconnectedBlock P' m)
        ⟨fun d e ↦ hP'.1 (.inr ⟨m, d⟩) (.inr ⟨m, e⟩),
          fun d ↦ (nonconnected_blockEE_rowSum_eq hP' hpi' hH1' hdiag' m d).trans hmassE',
          fun e ↦ ?_, hH3' m⟩
      simp only [nonconnectedBlock_apply, ← hpiE', ← hmassE']
      exact (nonconnected_h2_iff hdiag').mp hH2' m e
    exact (chainEntropy_le_iff_labyrinthEntropy_le_of_H2 hstat' hstat hpi' hpi hH1' hH1 hH2' hH2
      hI' hpiI' hPI').mpr hlab

end ComponentOptimization

end NonConnectedLabyrinths

end Papers.arxiv_2402_14019
