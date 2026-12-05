module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aloïs Duguet, Margarida Carvalho, Gabriele
   Dragotto, Sandra Ulrich Ngueveu, "Computing Approximate Nash Equilibria for Integer
   Programming Games", arXiv:2402.04250, https://arxiv.org/abs/2402.04250, DOI:
   https://doi.org/10.1007/s11590-025-02221-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04250.ApproximationEquilibrium
public import Papers.arxiv_2402_04250.CybersecurityCosts
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.FinCases

/-!
# The Cybersecurity Investment Game: Model, IPG Embedding, and Budget Equivalence

This module formalizes the Cybersecurity Investment Game (CIG) formulation and budget-constraint
reduction of Section 4.1 (`\label{subsection_model}`,
`\eqref{opt_problem}`–`\eqref{opt_problem_c}`) in Duguet, Carvalho, Dragotto, and Ngueveu,
*Computing Approximate Nash Equilibria for Integer Programming Games* (`arXiv:2402.04250`):

1. **CIG structure and natural payoffs**: `CybersecurityInvestmentGame M J`, `avgSec`,
   `totalQuantity`, `CybersecurityInvestmentGame.marketPrice`, `damageProb`,
   `CybersecurityInvestmentGame.cigQuadPayoff`, `CybersecurityInvestmentGame.cigPayoff`, and the
   separable decomposition `CybersecurityInvestmentGame.cigPayoff_eq_decomp`.
2. **Coordinate packing and linear mixed-integer embeddings**: `cigVec`, `cigSec`, `cigQty`,
   `cigBin`, `cigConsEquiv`, `cigConstraintMatrix`, `cigConstraintRhs`, `cigPayoffVec`,
   `CybersecurityInvestmentGame.toMixedIntLinearGame`, and the rational
   `CybersecurityInvestmentGame.toIntegerProgrammingGame`.
3. **Feasible strategy sets, compactness, and budget-constraint equivalence**: exact
   characterization `CybersecurityInvestmentGame.mem_strategySet_toMixedIntLinearGame_iff`, compact
   box containment, and equivalence between the nonlinear budget constraint `h^p(s^p) ≤ B^p` and
   the linear bound `s^p ≤ sBar^p` in general (`mem_strategySet_with_budget_iff_of_strictMonoOn`)
   and for `invSqrtSecCost` and `logSecCost`.

## Main declarations

Inside `namespace Papers.arxiv_2402_04250`:
- `CybersecurityInvestmentGame`, `avgSec`, `avgSec_mem_Icc`, `totalQuantity`,
  `CybersecurityInvestmentGame.marketPrice`, `damageProb`, `damageProb_mem_Icc`,
  `CybersecurityInvestmentGame.cigQuadPayoff`, `CybersecurityInvestmentGame.cigPayoff`,
  `CybersecurityInvestmentGame.cigPayoff_eq_decomp`.
- `cigVec`, `cigSec`, `cigQty`, `cigBin`, `cigConsEquiv`, `cigConstraintMatrix`,
  `cigConstraintRhs`, `cigPayoffVec`, `CybersecurityInvestmentGame.toMixedIntLinearGame`,
  `CybersecurityInvestmentGame.toIntegerProgrammingGame`,
  `CybersecurityInvestmentGame.toMixedIntLinearGame_toIntegerProgrammingGame`.
- `CybersecurityInvestmentGame.mem_strategySet_toMixedIntLinearGame_iff`,
  `CybersecurityInvestmentGame.strategySet_subset_box`,
  `CybersecurityInvestmentGame.isCompact_strategySet_toMixedIntLinearGame`,
  `CybersecurityInvestmentGame.mem_strategySet_with_budget_iff_of_strictMonoOn`,
  `CybersecurityInvestmentGame.mem_strategySet_invSqrt_budget_iff`,
  `CybersecurityInvestmentGame.mem_strategySet_log_budget_iff`.

## Source correspondence

Formalizes `main.tex`:
- Section 4.1 (`\label{subsection_model}`,
  `\eqref{opt_problem}`–`\eqref{opt_problem_c}`, lines 320–347): game parameters, payoffs, and
  mixed-integer constraints.
- Section 4.1.1 (`main.tex` lines 349–354): replacement of `h^p(s^p) ≤ B^p` by `s^p ≤ sBar^p`.

## Formalization Notes

None in this module; see `Papers/arxiv_2402_04250/CybersecurityCosts.lean` and
`Papers/arxiv_2402_04250/CybersecurityGameAnalysis.lean` for Section 4.1.1 / Appendix notes.
-/

@[expose] public section

namespace Papers.arxiv_2402_04250

open MeasureTheory
open scoped Matrix Topology

/-! ### Cybersecurity investment game structure and natural payoff -/

section ModelDefs

/-- Cybersecurity Investment Game (CIG) among players `M` competing across markets `J`. -/
@[ext]
structure CybersecurityInvestmentGame (M J : Type*) where
  /-- Inverse demand intercept `q_j` for market `j`. -/
  q : J → ℝ
  /-- Inverse demand price sensitivity `m_j` to total sales quantity in market `j`. -/
  marketSlope : J → ℝ
  /-- Inverse demand price sensitivity `r_j` to players' average cybersecurity level. -/
  secSensitivity : J → ℝ
  /-- Unit production cost `c^p_{prod}` for player `p`. -/
  cProd : M → ℝ
  /-- Fixed market-entry setup cost `c^p_{j,setup}` for player `p` in market `j`. -/
  cSetup : M → J → ℝ
  /-- Linear variable transaction cost coefficient `c^p_{j,lin}` for player `p` in market `j`. -/
  cLin : M → J → ℝ
  /-- Quadratic variable transaction cost coefficient `c^p_{j,quad}` for player `p` in market
  `j`. -/
  cQuad : M → J → ℝ
  /-- Nonlinear cybersecurity investment cost function `h^p` of player `p`. -/
  secCost : M → ℝ → ℝ
  /-- Expected damage cost `D^p` incurred by player `p` upon a successful cyberattack. -/
  damageCost : M → ℝ
  /-- Upper bound `Qbar^p_j` on product sales quantity in market `j` for player `p`. -/
  qBar : M → J → ℝ
  /-- Maximum feasible cybersecurity level `sBar^p` for player `p` (`sBar^p < 1`). -/
  sBar : M → ℝ

end ModelDefs

section AvgAndDamage

variable {M J : Type*} [Fintype M]

/-- Players' average cybersecurity level `sBar = (1 / |M|) ∑ p, s p`. -/
noncomputable def avgSec (s : M → ℝ) : ℝ :=
  (∑ p : M, s p) / (Fintype.card M : ℝ)

/-- Definitional equality for `avgSec`. -/
lemma avgSec_def : avgSec (M := M) = fun s ↦ (∑ p : M, s p) / (Fintype.card M : ℝ) := rfl

/-- Evaluation formula for `avgSec`. -/
@[simp, grind =] lemma avgSec_apply (s : M → ℝ) :
    avgSec s = (∑ p : M, s p) / (Fintype.card M : ℝ) := rfl

/-- Average cybersecurity level lies in `[a, b]` whenever every player's security level does. -/
lemma avgSec_mem_Icc [Nonempty M] {s : M → ℝ} {a b : ℝ} (hs : ∀ p, s p ∈ Set.Icc a b) :
    avgSec s ∈ Set.Icc a b := by
  have hcard : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlo : a * (Fintype.card M : ℝ) ≤ ∑ p : M, s p := by
    calc
      a * (Fintype.card M : ℝ) = ∑ _p : M, a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ p : M, s p := Finset.sum_le_sum fun p _ ↦ (hs p).1
  have hhi : ∑ p : M, s p ≤ b * (Fintype.card M : ℝ) := by
    calc
      ∑ p : M, s p ≤ ∑ _p : M, b := Finset.sum_le_sum fun p _ ↦ (hs p).2
      _ = b * (Fintype.card M : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [avgSec_apply]
  exact ⟨(le_div_iff₀ hcard).mpr hlo, (div_le_iff₀ hcard).mpr hhi⟩

/-- Market `j` unitary selling price `(q_j + r_j * sBar) - m_j * ∑ i, Q i j`. -/
noncomputable def CybersecurityInvestmentGame.marketPrice (G : CybersecurityInvestmentGame M J)
    (j : J) (Q : M → J → ℝ) (s : M → ℝ) : ℝ :=
  (G.q j + G.secSensitivity j * avgSec s) - G.marketSlope j * ∑ i : M, Q i j

/-- Definitional equality for `CybersecurityInvestmentGame.marketPrice`. -/
lemma CybersecurityInvestmentGame.marketPrice_def (G : CybersecurityInvestmentGame M J) :
    G.marketPrice = fun j Q s ↦
      (G.q j + G.secSensitivity j * avgSec s) - G.marketSlope j * ∑ i : M, Q i j := rfl

/-- Evaluation formula for `CybersecurityInvestmentGame.marketPrice`. -/
@[simp, grind =] lemma CybersecurityInvestmentGame.marketPrice_apply
    (G : CybersecurityInvestmentGame M J) (j : J) (Q : M → J → ℝ) (s : M → ℝ) :
    G.marketPrice j Q s =
      (G.q j + G.secSensitivity j * avgSec s) - G.marketSlope j * ∑ i : M, Q i j := rfl

/-- Probability `β(s) = (1 - s^p)(1 - sBar)` of a successful cyberattack on player `p`. -/
noncomputable def damageProb (s : M → ℝ) (p : M) : ℝ :=
  (1 - s p) * (1 - avgSec s)

/-- Definitional equality for `damageProb`. -/
lemma damageProb_def : damageProb (M := M) = fun s p ↦ (1 - s p) * (1 - avgSec s) := rfl

/-- Evaluation formula for `damageProb`. -/
@[simp, grind =] lemma damageProb_apply (s : M → ℝ) (p : M) :
    damageProb s p = (1 - s p) * (1 - avgSec s) := rfl

/-- When all cybersecurity levels lie in `[0, 1]`, `damageProb s p ∈ [0, 1]`. -/
lemma damageProb_mem_Icc [Nonempty M] {s : M → ℝ} (hs : ∀ q, s q ∈ Set.Icc (0 : ℝ) 1) (p : M) :
    damageProb s p ∈ Set.Icc (0 : ℝ) 1 := by
  have havg := avgSec_mem_Icc hs
  have hp := hs p
  rw [damageProb_apply]
  refine ⟨mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr havg.2), ?_⟩
  nlinarith [hp.1, hp.2, havg.1, havg.2]

end AvgAndDamage

section PayoffSum

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Total product sales volume `Q_total = ∑ i, ∑ j, Q i j` (`main.tex` line 331). -/
def totalQuantity (Q : M → J → ℝ) : ℝ :=
  ∑ i : M, ∑ j : J, Q i j

/-- Definitional equality for `totalQuantity`. -/
lemma totalQuantity_def : totalQuantity (M := M) (J := J) = fun Q ↦ ∑ i : M, ∑ j : J, Q i j := rfl

/-- Linear-quadratic and damage part `g^p_{CIG}` of player `p`'s CIG payoff excluding
`-h^p(s^p)`. -/
noncomputable def CybersecurityInvestmentGame.cigQuadPayoff (G : CybersecurityInvestmentGame M J)
    (p : M) (s : M → ℝ) (Q b : M → J → ℝ) : ℝ :=
  (∑ j : J, G.marketPrice j Q s * Q p j) -
    G.cProd p * (∑ j : J, Q p j) -
    (∑ j : J, G.cSetup p j * b p j) -
    (∑ j : J, (G.cQuad p j * (Q p j) ^ 2 + G.cLin p j * Q p j)) -
    damageProb s p * G.damageCost p

/-- Definitional equality for `CybersecurityInvestmentGame.cigQuadPayoff`. -/
lemma CybersecurityInvestmentGame.cigQuadPayoff_def (G : CybersecurityInvestmentGame M J) (p : M) :
    G.cigQuadPayoff p = fun s Q b ↦
      (∑ j : J, G.marketPrice j Q s * Q p j) -
        G.cProd p * (∑ j : J, Q p j) -
        (∑ j : J, G.cSetup p j * b p j) -
        (∑ j : J, (G.cQuad p j * (Q p j) ^ 2 + G.cLin p j * Q p j)) -
        damageProb s p * G.damageCost p := rfl

/-- Full CIG objective `\eqref{opt_problem}` for player `p`. -/
noncomputable def CybersecurityInvestmentGame.cigPayoff (G : CybersecurityInvestmentGame M J)
    (p : M) (s : M → ℝ) (Q b : M → J → ℝ) : ℝ :=
  (∑ j : J, G.marketPrice j Q s * Q p j) -
    G.cProd p * (∑ j : J, Q p j) -
    (∑ j : J, G.cSetup p j * b p j) -
    (∑ j : J, (G.cQuad p j * (Q p j) ^ 2 + G.cLin p j * Q p j)) -
    G.secCost p (s p) -
    damageProb s p * G.damageCost p

/-- Separable decomposition of `cigPayoff` into `-h^p(s^p)` plus the quadratic-bilinear terms. -/
theorem CybersecurityInvestmentGame.cigPayoff_eq_decomp (G : CybersecurityInvestmentGame M J)
    (p : M) (s : M → ℝ) (Q b : M → J → ℝ) :
    G.cigPayoff p s Q b = -G.secCost p (s p) + G.cigQuadPayoff p s Q b := by
  dsimp only [CybersecurityInvestmentGame.cigPayoff, CybersecurityInvestmentGame.cigQuadPayoff]
  ring

end PayoffSum

/-! ### Coordinate packing, linear feasibility, and IPG embedding -/

section CoordinatePacking

/-- Pack `(s, Q, b)` into `(Fin (card J + 1) ⊕ Fin (card J)) → ℝ`. -/
noncomputable def cigVec (J : Type*) [Fintype J] (s : ℝ) (Q b : J → ℝ) :
    Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ :=
  Sum.elim (Fin.cons s (fun k ↦ Q ((Fintype.equivFin J).symm k)))
    (fun k ↦ b ((Fintype.equivFin J).symm k))

/-- Extract the cybersecurity investment level `s^p` from a packed CIG vector. -/
def cigSec {n : ℕ} (y : Fin (n + 1) ⊕ Fin n → ℝ) : ℝ :=
  y (Sum.inl 0)

/-- Extract the market quantity vector `Q^p` from a packed CIG vector. -/
noncomputable def cigQty {J : Type*} [Fintype J]
    (y : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) (j : J) : ℝ :=
  y (Sum.inl (Fintype.equivFin J j).succ)

/-- Extract the market entry binary vector `b^p` from a packed CIG vector. -/
noncomputable def cigBin {J : Type*} [Fintype J]
    (y : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) (j : J) : ℝ :=
  y (Sum.inr (Fintype.equivFin J j))

@[simp, grind =] lemma cigSec_cigVec {J : Type*} [Fintype J] (s : ℝ) (Q b : J → ℝ) :
    cigSec (cigVec J s Q b) = s := by
  simp [cigVec, cigSec]

@[simp, grind =] lemma cigQty_cigVec {J : Type*} [Fintype J] (s : ℝ) (Q b : J → ℝ) (j : J) :
    cigQty (cigVec J s Q b) j = Q j := by
  simp [cigVec, cigQty]

@[simp, grind =] lemma cigBin_cigVec {J : Type*} [Fintype J] (s : ℝ) (Q b : J → ℝ) (j : J) :
    cigBin (cigVec J s Q b) j = b j := by
  simp [cigVec, cigBin]

@[simp] lemma cigVec_eta {J : Type*} [Fintype J]
    (y : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) :
    cigVec J (cigSec y) (cigQty y) (cigBin y) = y := by
  ext c
  cases c with
  | inl j =>
    refine Fin.cases ?_ ?_ j
    · simp [cigVec, cigSec]
    · intro k; simp [cigVec, cigQty]
  | inr k => simp [cigVec, cigBin]

/-- Continuity of `cigSec`. -/
@[fun_prop] lemma continuous_cigSec {n : ℕ} :
    Continuous (cigSec : (Fin (n + 1) ⊕ Fin n → ℝ) → ℝ) :=
  continuous_apply _

/-- Continuity of `cigQty · j`. -/
@[fun_prop] lemma continuous_cigQty {J : Type*} [Fintype J] (j : J) :
    Continuous (fun y : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦ cigQty y j) :=
  continuous_apply _

/-- Continuity of `cigBin · j`. -/
@[fun_prop] lemma continuous_cigBin {J : Type*} [Fintype J] (j : J) :
    Continuous (fun y : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦ cigBin y j) :=
  continuous_apply _

/-- Constraint index equivalence `Fin 2 ⊕ (Fin 4 × Fin n) ≃ Fin (2 + 4 * n)`. -/
def cigConsEquiv (n : ℕ) : Fin 2 ⊕ (Fin 4 × Fin n) ≃ Fin (2 + 4 * n) :=
  (Equiv.sumCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finSumFinEquiv

end CoordinatePacking

/-- Row entries of player `p`'s CIG constraint matrix indexed by `Fin 2 ⊕ (Fin 4 × Fin n)`. -/
def cigRowEntry {K : Type*} [Zero K] [One K] [Neg K] {n : ℕ} (qBar : Fin n → K) :
    Fin 2 ⊕ (Fin 4 × Fin n) → Fin (n + 1) ⊕ Fin n → K
  | Sum.inl i, Sum.inl j => if j = 0 then (if i = 0 then -1 else 1) else 0
  | Sum.inr (m, k), Sum.inl j =>
    if j = k.succ then (if m = 0 then -1 else if m = 1 then 1 else 0) else 0
  | Sum.inr (m, k), Sum.inr j =>
    if j = k then
      (if m = 1 then -qBar k else if m = 2 then -1 else if m = 3 then 1 else 0)
    else 0
  | _, _ => 0

private lemma cigRowEntry_ratCast {n : ℕ} (qBarRat : Fin n → ℚ)
    (r : Fin 2 ⊕ (Fin 4 × Fin n)) (c : Fin (n + 1) ⊕ Fin n) :
    ((cigRowEntry qBarRat r c : ℚ) : ℝ) = cigRowEntry (fun k ↦ (qBarRat k : ℝ)) r c := by
  rcases r with i | ⟨m, k⟩
  · fin_cases i <;> rcases c with j | j <;> simp [cigRowEntry] <;> split_ifs <;> simp
  · fin_cases m <;> rcases c with j | j <;> simp [cigRowEntry] <;> split_ifs <;> simp

/-- Right-hand side entries of player `p`'s CIG constraints indexed by `Fin 2 ⊕ (Fin 4 × Fin n)`. -/
def cigRhsEntry {K : Type*} [Zero K] [One K] {n : ℕ} (sBar : K) :
    Fin 2 ⊕ (Fin 4 × Fin n) → K
  | Sum.inl i => if i = 0 then 0 else sBar
  | Sum.inr (m, _) => if m = 3 then 1 else 0

private lemma cigRhsEntry_ratCast {n : ℕ} (sBarRat : ℚ) (r : Fin 2 ⊕ (Fin 4 × Fin n)) :
    ((cigRhsEntry sBarRat r : ℚ) : ℝ) = cigRhsEntry (sBarRat : ℝ) r := by
  rcases r with i | ⟨m, k⟩
  · fin_cases i <;> simp [cigRhsEntry]
  · fin_cases m <;> simp [cigRhsEntry]

private lemma cig_mulVec_apply {n : ℕ} (qBar : Fin n → ℝ)
    (y : Fin (n + 1) ⊕ Fin n → ℝ) (r : Fin 2 ⊕ (Fin 4 × Fin n)) :
    ((Matrix.of fun i c ↦ cigRowEntry qBar ((cigConsEquiv n).symm i) c) *ᵥ y)
        (cigConsEquiv n r) =
      match r with
      | Sum.inl i => if i = 0 then -y (Sum.inl 0) else y (Sum.inl 0)
      | Sum.inr (m, k) =>
        if m = 0 then -y (Sum.inl k.succ)
        else if m = 1 then y (Sum.inl k.succ) + (-qBar k) * y (Sum.inr k)
        else if m = 2 then -y (Sum.inr k)
        else y (Sum.inr k) := by
  rw [Matrix.mulVec_apply]
  simp only [dotProduct, Fintype.sum_sum_type]
  rcases r with i | ⟨m, k⟩
  · fin_cases i <;> simp [cigRowEntry, ite_mul]
  · fin_cases m <;> simp [cigRowEntry, ite_mul]

private lemma mem_zero_or_one_iff_int_bounds {y : ℝ} :
    ((∃ z : ℤ, (z : ℝ) = y) ∧ 0 ≤ y ∧ y ≤ 1) ↔ y = 0 ∨ y = 1 := by
  constructor
  · rintro ⟨⟨z, rfl⟩, hz0, hz1⟩
    have hz0' : (0 : ℤ) ≤ z := by exact_mod_cast hz0
    have hz1' : z ≤ 1 := by exact_mod_cast hz1
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by simp⟩, le_rfl, zero_le_one⟩
    · exact ⟨⟨1, by simp⟩, zero_le_one, le_rfl⟩

section CIGConstraintDefs

variable {M J : Type*} [Fintype J]

/-- Linear constraint matrix for player `p` of a CIG over scalar field `K`, parameterized solely
by the quantity upper-bound family `qBar`. -/
noncomputable def cigConstraintMatrix {K : Type*} [Zero K] [One K] [Neg K]
    (qBar : M → J → K) (p : M) :
    Matrix (Fin (2 + 4 * Fintype.card J))
      (Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J)) K :=
  Matrix.of fun i c ↦
    cigRowEntry (fun k ↦ qBar p ((Fintype.equivFin J).symm k))
      ((cigConsEquiv (Fintype.card J)).symm i) c

/-- Right-hand side vector for player `p` of a CIG over scalar field `K`, parameterized solely
by the cybersecurity cap family `sBar`. -/
def cigConstraintRhs {K : Type*} [Zero K] [One K]
    (sBar : M → K) (p : M) : Fin (2 + 4 * Fintype.card J) → K :=
  fun i ↦ cigRhsEntry (sBar p) ((cigConsEquiv (Fintype.card J)).symm i)

end CIGConstraintDefs

section CIGEmbeddings

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Packed-coordinate payoff function `G.cigPayoff p` on profile vectors. -/
noncomputable def cigPayoffVec (G : CybersecurityInvestmentGame M J) (p : M)
    (x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) : ℝ :=
  G.cigPayoff p (fun q ↦ cigSec (x q)) (fun q ↦ cigQty (x q)) (fun q ↦ cigBin (x q))

/-- Definitional equality for `cigPayoffVec`. -/
lemma cigPayoffVec_def (G : CybersecurityInvestmentGame M J) (p : M) :
    cigPayoffVec G p =
      fun x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦
        G.cigPayoff p (fun q ↦ cigSec (x q)) (fun q ↦ cigQty (x q)) (fun q ↦ cigBin (x q)) := rfl

/-- Evaluation formula for `cigPayoffVec`. -/
@[simp, grind =] lemma cigPayoffVec_apply (G : CybersecurityInvestmentGame M J) (p : M)
    (x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) :
    cigPayoffVec G p x =
      G.cigPayoff p (fun q ↦ cigSec (x q)) (fun q ↦ cigQty (x q)) (fun q ↦ cigBin (x q)) := rfl

/-- View a `CybersecurityInvestmentGame M J` as a `MixedIntLinearGame M`. -/
noncomputable abbrev CybersecurityInvestmentGame.toMixedIntLinearGame
    (G : CybersecurityInvestmentGame M J) : MixedIntLinearGame M where
  nCont _ := Fintype.card J + 1
  nInt _ := Fintype.card J
  nCons _ := 2 + 4 * Fintype.card J
  A := cigConstraintMatrix G.qBar
  b := cigConstraintRhs G.sBar
  payoff := cigPayoffVec G

/-- Definitional equality for `CybersecurityInvestmentGame.toMixedIntLinearGame`. -/
theorem CybersecurityInvestmentGame.toMixedIntLinearGame_def
    (G : CybersecurityInvestmentGame M J) :
    G.toMixedIntLinearGame =
      { nCont := fun _ ↦ Fintype.card J + 1, nInt := fun _ ↦ Fintype.card J,
        nCons := fun _ ↦ 2 + 4 * Fintype.card J, A := cigConstraintMatrix G.qBar,
        b := cigConstraintRhs G.sBar, payoff := cigPayoffVec G } := rfl

/-- Rational `IntegerProgrammingGame M` embedding of a `CybersecurityInvestmentGame` when
`qBar` and `sBar` admit rational representations. -/
noncomputable abbrev CybersecurityInvestmentGame.toIntegerProgrammingGame
    (G : CybersecurityInvestmentGame M J) (qBarRat : M → J → ℚ) (sBarRat : M → ℚ) :
    IntegerProgrammingGame M where
  nCont _ := Fintype.card J + 1
  nInt _ := Fintype.card J
  nCons _ := 2 + 4 * Fintype.card J
  A := cigConstraintMatrix qBarRat
  b := cigConstraintRhs sBarRat
  payoff := cigPayoffVec G

/-- Definitional equality for `CybersecurityInvestmentGame.toIntegerProgrammingGame`. -/
theorem CybersecurityInvestmentGame.toIntegerProgrammingGame_def
    (G : CybersecurityInvestmentGame M J) (qBarRat : M → J → ℚ) (sBarRat : M → ℚ) :
    G.toIntegerProgrammingGame qBarRat sBarRat =
      { nCont := fun _ ↦ Fintype.card J + 1, nInt := fun _ ↦ Fintype.card J,
        nCons := fun _ ↦ 2 + 4 * Fintype.card J, A := cigConstraintMatrix qBarRat,
        b := cigConstraintRhs sBarRat, payoff := cigPayoffVec G } := rfl

/-- When `G.qBar` and `G.sBar` match `qBarRat` and `sBarRat`, `toIntegerProgrammingGame` coerces to
`G.toMixedIntLinearGame`. -/
theorem CybersecurityInvestmentGame.toMixedIntLinearGame_toIntegerProgrammingGame
    (G : CybersecurityInvestmentGame M J) {qBarRat : M → J → ℚ} {sBarRat : M → ℚ}
    (hq : ∀ p j, G.qBar p j = (qBarRat p j : ℝ)) (hs : ∀ p, G.sBar p = (sBarRat p : ℝ)) :
    (G.toIntegerProgrammingGame qBarRat sBarRat).toMixedIntLinearGame =
      G.toMixedIntLinearGame := by
  rw [IntegerProgrammingGame.toMixedIntLinearGame_def]
  dsimp only [CybersecurityInvestmentGame.toIntegerProgrammingGame,
    CybersecurityInvestmentGame.toMixedIntLinearGame]
  congr 1
  · funext p
    ext i c
    simp only [Matrix.map_apply, cigConstraintMatrix, Matrix.of_apply]
    rw [cigRowEntry_ratCast]
    congr 1
    funext k
    exact (hq p ((Fintype.equivFin J).symm k)).symm
  · funext p i
    simp only [cigConstraintRhs]
    rw [cigRhsEntry_ratCast, ← hs p]

/-- Replacing only `G.secCost` preserves `toMixedIntLinearGame` up to `withPayoff`. -/
theorem CybersecurityInvestmentGame.toMixedIntLinearGame_with_secCost
    (G : CybersecurityInvestmentGame M J) (hHat : M → ℝ → ℝ) :
    ({ G with secCost := hHat }).toMixedIntLinearGame =
      G.toMixedIntLinearGame.withPayoff (cigPayoffVec { G with secCost := hHat }) := rfl

/-- Exact strategy-set characterization of `G.toMixedIntLinearGame.strategySet p`:
`0 ≤ s ≤ sBar p`, `0 ≤ Q_j ≤ b_j * qBar^p_j`, and `b_j ∈ {0, 1}`. -/
theorem CybersecurityInvestmentGame.mem_strategySet_toMixedIntLinearGame_iff
    (G : CybersecurityInvestmentGame M J) (p : M)
    {y : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ} :
    y ∈ G.toMixedIntLinearGame.strategySet p ↔
      (0 ≤ cigSec y ∧ cigSec y ≤ G.sBar p) ∧
        ∀ j : J, 0 ≤ cigQty y j ∧ cigQty y j ≤ cigBin y j * G.qBar p j ∧
          (cigBin y j = 0 ∨ cigBin y j = 1) := by
  rw [MixedIntLinearGame.mem_strategySet_iff]
  have hlin :
      (cigConstraintMatrix G.qBar p *ᵥ y ≤ cigConstraintRhs G.sBar p) ↔
        (0 ≤ cigSec y ∧ cigSec y ≤ G.sBar p) ∧
          ∀ j : J, 0 ≤ cigQty y j ∧ cigQty y j ≤ cigBin y j * G.qBar p j ∧
            0 ≤ cigBin y j ∧ cigBin y j ≤ 1 := by
    rw [Pi.le_def, (cigConsEquiv (Fintype.card J)).surjective.forall]
    simp_rw [cigConstraintMatrix, cigConstraintRhs, cig_mulVec_apply, Equiv.symm_apply_apply]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, fun j ↦ ?_⟩
      · have h0 := h (Sum.inl 0); simp only [cigRhsEntry, ↓reduceIte] at h0
        exact neg_nonpos.mp h0
      · have h1 := h (Sum.inl 1); simp only [cigRhsEntry] at h1; exact h1
      · let k := Fintype.equivFin J j
        have hk0 := h (Sum.inr (0, k))
        have hk1 := h (Sum.inr (1, k))
        have hk2 := h (Sum.inr (2, k))
        have hk3 := h (Sum.inr (3, k))
        simp only [cigRhsEntry] at hk0 hk1 hk2 hk3
        norm_num at hk0 hk1 hk2 hk3
        simp only [k, Equiv.symm_apply_apply] at hk1
        refine ⟨hk0, ?_, hk2, hk3⟩
        change y (Sum.inl k.succ) ≤ y (Sum.inr k) * G.qBar p j
        linarith
    · rintro ⟨⟨hs0, hs1⟩, hj⟩ r
      rcases r with i | ⟨m, k⟩
      · fin_cases i
        · simp only [cigRhsEntry]; norm_num; exact hs0
        · simp only [cigRhsEntry]; exact hs1
      · have hjk := hj ((Fintype.equivFin J).symm k)
        simp only [cigQty, cigBin, Equiv.apply_symm_apply] at hjk
        fin_cases m <;> simp only [cigRhsEntry] <;> norm_num
        · linarith
        · linarith
        · linarith
        · exact hjk.2.2.2
  have hint :
      (∀ k : Fin (Fintype.card J), ∃ z : ℤ, (z : ℝ) = y (Sum.inr k)) ↔
        ∀ j : J, ∃ z : ℤ, (z : ℝ) = cigBin y j :=
    (Fintype.equivFin J).surjective.forall
  change (cigConstraintMatrix G.qBar p *ᵥ y ≤ cigConstraintRhs G.sBar p ∧
    ∀ k : Fin (Fintype.card J), ∃ z : ℤ, (z : ℝ) = y (Sum.inr k)) ↔ _
  rw [hlin, hint]
  constructor
  · rintro ⟨⟨hs, hj⟩, hint'⟩
    refine ⟨hs, fun j ↦ ?_⟩
    have hj' := hj j
    have hb := mem_zero_or_one_iff_int_bounds.mp ⟨hint' j, hj'.2.2.1, hj'.2.2.2⟩
    exact ⟨hj'.1, hj'.2.1, hb⟩
  · rintro ⟨hs, hj⟩
    refine ⟨⟨hs, fun j ↦ ?_⟩, fun j ↦ ?_⟩
    · have hj' := hj j
      have hb := mem_zero_or_one_iff_int_bounds.mpr hj'.2.2
      exact ⟨hj'.1, hj'.2.1, hb.2.1, hb.2.2⟩
    · exact (mem_zero_or_one_iff_int_bounds.mpr (hj j).2.2).1

/-- Box containment of each CIG strategy set when `0 ≤ G.qBar p j`. -/
theorem CybersecurityInvestmentGame.strategySet_subset_box
    (G : CybersecurityInvestmentGame M J) {p : M} (hq : ∀ j, 0 ≤ G.qBar p j) :
    G.toMixedIntLinearGame.strategySet p ⊆
      Set.pi Set.univ fun c ↦ Set.Icc (0 : ℝ) (match c with
        | Sum.inl j => Fin.cases (G.sBar p) (fun k ↦ G.qBar p ((Fintype.equivFin J).symm k)) j
        | Sum.inr _ => 1) := by
  intro y hy c _
  rw [G.mem_strategySet_toMixedIntLinearGame_iff p] at hy
  cases c with
  | inl j =>
    refine Fin.cases ?_ ?_ j
    · exact hy.1
    · intro k
      have hk := hy.2 ((Fintype.equivFin J).symm k)
      simp only [cigQty, cigBin, Equiv.apply_symm_apply] at hk
      rcases hk.2.2 with h0 | h1
      · refine ⟨hk.1, ?_⟩
        have hq0 : y (Sum.inl k.succ) ≤ 0 := by simpa [h0] using hk.2.1
        exact hq0.trans (hq ((Fintype.equivFin J).symm k))
      · refine ⟨hk.1, ?_⟩
        simpa [h1] using hk.2.1
  | inr k =>
    rcases (hy.2 ((Fintype.equivFin J).symm k)).2.2 with h0 | h1
    · simp only [cigBin, Equiv.apply_symm_apply] at h0; rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · simp only [cigBin, Equiv.apply_symm_apply] at h1; rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- Every CIG strategy set is compact when `0 ≤ G.qBar p j`. -/
theorem CybersecurityInvestmentGame.isCompact_strategySet_toMixedIntLinearGame
    (G : CybersecurityInvestmentGame M J) {p : M} (hq : ∀ j, 0 ≤ G.qBar p j) :
    IsCompact (G.toMixedIntLinearGame.strategySet p) :=
  G.toMixedIntLinearGame.isCompact_strategySet_of_subset_box p (G.strategySet_subset_box hq)

/-- **Budget-constraint replacement (`main.tex` line 351)**: for any strictly monotone
cybersecurity cost `h` on `[0, 1)` with `h 0 = 0`, continuity on `[0, 1)`, and boundary blowup
at `1`, replacing the nonlinear budget constraint `h(s^p) ≤ B^p` (`s^p ∈ [0, 1)`) by
`0 ≤ s^p ≤ G.sBar p` defines the exact same feasible strategy set. -/
theorem CybersecurityInvestmentGame.mem_strategySet_with_budget_iff_of_strictMonoOn
    (G : CybersecurityInvestmentGame M J) (p : M) {h : ℝ → ℝ} {B : ℝ}
    (h0 : h 0 = 0) (hcont : ContinuousOn h (Set.Ico 0 1)) (hmono : StrictMonoOn h (Set.Ico 0 1))
    (htend : Filter.Tendsto h (𝓝[<] 1) Filter.atTop) (hsBar : G.sBar p ∈ Set.Ico (0 : ℝ) 1)
    (heq : h (G.sBar p) = B) {y : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ} :
    y ∈ G.toMixedIntLinearGame.strategySet p ↔
      (cigSec y ∈ Set.Ico (0 : ℝ) 1 ∧ h (cigSec y) ≤ B) ∧
        ∀ j : J, 0 ≤ cigQty y j ∧ cigQty y j ≤ cigBin y j * G.qBar p j ∧
          (cigBin y j = 0 ∨ cigBin y j = 1) := by
  have hB : 0 ≤ B := by
    rw [← heq, ← h0]
    exact hmono.monotoneOn (Set.left_mem_Ico.mpr zero_lt_one) hsBar hsBar.1
  have hiff := (existsUnique_budgetCap_of_strictMonoOn h0 hcont hmono htend hB).2
    (G.sBar p) hsBar heq
  rw [G.mem_strategySet_toMixedIntLinearGame_iff p]
  refine and_congr_left' ⟨fun ⟨hs0, hs1⟩ ↦ ?_, fun ⟨hs, hle⟩ ↦ ?_⟩
  · have hmem : cigSec y ∈ Set.Ico (0 : ℝ) 1 := ⟨hs0, hs1.trans_lt hsBar.2⟩
    exact ⟨hmem, (hiff (cigSec y) hmem).mpr hs1⟩
  · exact ⟨hs.1, (hiff (cigSec y) hs).mp hle⟩

/-- Budget-constraint equivalence specialized to `invSqrtSecCost α` (`sBar = invSqrtSecCap α B`). -/
theorem CybersecurityInvestmentGame.mem_strategySet_invSqrt_budget_iff
    (G : CybersecurityInvestmentGame M J) (p : M) {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (hsBar : G.sBar p = invSqrtSecCap α B)
    {y : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ} :
    y ∈ G.toMixedIntLinearGame.strategySet p ↔
      (cigSec y ∈ Set.Ico (0 : ℝ) 1 ∧ invSqrtSecCost α (cigSec y) ≤ B) ∧
        ∀ j : J, 0 ≤ cigQty y j ∧ cigQty y j ≤ cigBin y j * G.qBar p j ∧
          (cigBin y j = 0 ∨ cigBin y j = 1) :=
  G.mem_strategySet_with_budget_iff_of_strictMonoOn p (invSqrtSecCost_zero α)
    (continuousOn_invSqrtSecCost α) (strictMonoOn_invSqrtSecCost hα)
    (tendsto_invSqrtSecCost_nhdsLT_one hα)
    (hsBar ▸ invSqrtSecCap_mem_Ico hα hB) (hsBar ▸ invSqrtSecCost_invSqrtSecCap hα hB)

/-- Budget-constraint equivalence specialized to `logSecCost α` (`sBar = logSecCap α B`). -/
theorem CybersecurityInvestmentGame.mem_strategySet_log_budget_iff
    (G : CybersecurityInvestmentGame M J) (p : M) {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (hsBar : G.sBar p = logSecCap α B)
    {y : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ} :
    y ∈ G.toMixedIntLinearGame.strategySet p ↔
      (cigSec y ∈ Set.Ico (0 : ℝ) 1 ∧ logSecCost α (cigSec y) ≤ B) ∧
        ∀ j : J, 0 ≤ cigQty y j ∧ cigQty y j ≤ cigBin y j * G.qBar p j ∧
          (cigBin y j = 0 ∨ cigBin y j = 1) :=
  G.mem_strategySet_with_budget_iff_of_strictMonoOn p (logSecCost_zero α)
    (continuousOn_logSecCost α) (strictMonoOn_logSecCost hα)
    (tendsto_logSecCost_nhdsLT_one hα)
    (hsBar ▸ logSecCap_mem_Ico hα hB) (hsBar ▸ logSecCost_logSecCap hα.ne')

end CIGEmbeddings

end Papers.arxiv_2402_04250
