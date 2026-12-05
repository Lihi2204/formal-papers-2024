module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wlodek Bryc, "Stationary Distribution of
   open Asymmetric Simple Exclusion Processes on an Interval as a marginal of a two-layer
   ensemble", arXiv:2408.06535, https://arxiv.org/abs/2408.06535, DOI:
   https://doi.org/10.30757/ALEA.v22-04. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06535.Defs
public import Papers.arxiv_2408_06535.OpenASEP
public import Papers.arxiv_2408_06535.QPoly
public import Papers.arxiv_2408_06535.BoundaryIdentities
public import PaperLib.Combinatorics.LatticePath.Motzkin

import Mathlib.Topology.ContinuousOn

/-!
# Theorem 1, Support Characterization, and Duchi–Schaeffer Comparison (`arXiv:2408.06535`)

Formalization of the proof of Theorem 1 via Theorem 2 and the
basic weight equations (`\eqref{Phi-sol}`), continuity extension to all `a, b ≥ 0`, the support
remarks, the Motzkin-path correspondence, and the Duchi–Schaeffer comparison
(`Subsection \ref{sec:compare}`) including Case 1 Erratum #1 on Figure `\ref{Fig:2L}`, from
Wlodek Bryc, *"Stationary distribution of open asymmetric simple exclusion processes on an
interval as a marginal of a two-layer ensemble"* (`arXiv:2408.06535`, ALEA 22, 131-148, 2025).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2408_06535.twoLayerWeight_nonneg`,
  `Papers.arxiv_2408_06535.partitionFun_pos`,
  `Papers.arxiv_2408_06535.twoLayerProb_isProbDist`,
  `Papers.arxiv_2408_06535.twoLayerTopProb_isProbDist`: positivity of the partition function
  `Z_L` and probability-distribution properties of `P_{TL}` and its top marginal.
* `Papers.arxiv_2408_06535.phiSol`, `Papers.arxiv_2408_06535.phiSol_isBasicWeightSolution`,
  `Papers.arxiv_2408_06535.twoLayerTopProb_eq_openASEPStationary`,
  `Papers.arxiv_2408_06535.theorem1`: proof of Theorem 1 via Theorem 2 in the nonsingular
  regime and continuity extension to all `a, b ≥ 0`.
* `Papers.arxiv_2408_06535.IsMotzkinTwoLayer`,
  `Papers.arxiv_2408_06535.motzkinPathOfTwoLayer`,
  `Papers.arxiv_2408_06535.twoLayerProb_pos_of_pos`,
  `Papers.arxiv_2408_06535.twoLayerProb_pos_iff_zero_left`,
  `Papers.arxiv_2408_06535.twoLayerProb_pos_iff_zero_right`,
  `Papers.arxiv_2408_06535.twoLayerProb_zero_zero_eq`,
  `Papers.arxiv_2408_06535.twoLayerProb_zero_zero_q_zero`: support characterization and
  Motzkin-path bridge (`\eqref{P4AB=0}`).
* `Papers.arxiv_2408_06535.duchiWeight`, `Papers.arxiv_2408_06535.duchiProb`,
  `Papers.arxiv_2408_06535.sum_duchiWeight_isBasicWeightSolution`,
  `Papers.arxiv_2408_06535.duchiProb_zero_zero_eq_twoLayerProb`,
  `Papers.arxiv_2408_06535.erratum_fig2L_duchiWeight_ne`: Duchi–Schaeffer comparison, proof
  that `\eqref{P-Duchi}` solves the TASEP (`q = 0`) basic weight equations, and Case 1 Erratum #1
  on Figure `\ref{Fig:2L}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06535`):
* Theorem 1 (`\label{thm1}`, lines 514-525) and its proof (`\eqref{Phi-sol}`,
  lines 616-683).
* Remarks 1 and 2 (`\label{P4AB=0}`, lines 684-704).
* Subsection `\ref{sec:compare}` (`\label{P-Duchi}`, lines 705-829).

## Formalization Notes

* Case 1 Erratum #1 (`\label{Fig:2L}`, lines 759-761 and 810-812 vs. lines 712-719): the
  text rule `\eqref{P-Duchi}` assigns `N(W) = 1`, `N(B) = 0`, and weight `1 + b` to the
  `L = 10` example (`tauFig2L`, `xiFig2L`), whereas the left diagram labels and caption claim
  `(1 + a)(1 + b)^2` (see `erratum_fig2L_duchiWeight_ne`).
-/

public section

namespace Papers.arxiv_2408_06535

open Filter
open scoped BigOperators Topology

/-! ### 1. Partition function positivity and probability distributions -/

section PositivityAndProbDist

/-- Nonnegativity of `twoLayerWeight q a b τ ξ` for `0 ≤ q < 1` and `a, b ≥ 0`. -/
theorem twoLayerWeight_nonneg {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {L : ℕ} (τ ξ : Config L) : 0 ≤ twoLayerWeight q a b τ ξ := by
  rw [twoLayerWeight_def]
  exact mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))
    (wPoly_pos_of_nonneg hq0 hq1 _ (mul_nonneg ha hb)).le

private lemma rwPath_eq_zero_of_eq {L : ℕ} (τ : Config L) (k : Fin (L + 1)) :
    rwPath τ τ k = 0 := by
  rw [rwPath_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by simp

private lemma rwPathMin_eq_zero_of_eq {L : ℕ} (τ : Config L) : rwPathMin (rwPath τ τ) = 0 := by
  refine le_antisymm (rwPathMin_nonpos τ τ) ?_
  rw [rwPathMin_def]
  exact Finset.le_inf' _ _ fun k _ ↦ by rw [rwPath_eq_zero_of_eq]

/-- Strict positivity of `twoLayerWeight q a b` on identical layers `(τ, τ)` for `0 ≤ q < 1`
and `a, b ≥ 0`. -/
theorem twoLayerWeight_diag_pos {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {L : ℕ} (τ : Config L) : 0 < twoLayerWeight q a b τ τ := by
  rw [twoLayerWeight_def, rwPathMin_eq_zero_of_eq τ, rwPath_eq_zero_of_eq τ]
  simp only [neg_zero, Int.toNat_zero, pow_zero, sub_self, one_mul]
  exact wPoly_pos_of_nonneg hq0 hq1 _ (mul_nonneg ha hb)

/-- Strict positivity of the partition function `partitionFun q a b L` for `0 ≤ q < 1` and
`a, b ≥ 0`. -/
theorem partitionFun_pos {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (L : ℕ) : 0 < partitionFun q a b L := by
  rw [partitionFun_def]
  let τ₀ : Config L := fun _ ↦ false
  have hterm : 0 < twoLayerWeight q a b τ₀ τ₀ := twoLayerWeight_diag_pos hq0 hq1 ha hb τ₀
  have hle : twoLayerWeight q a b τ₀ τ₀ ≤
      ∑ τ : Config L, ∑ ξ : Config L, twoLayerWeight q a b τ ξ := by
    refine le_trans ?_ (Finset.single_le_sum (fun τ _ ↦ Finset.sum_nonneg fun ξ _ ↦
      twoLayerWeight_nonneg hq0 hq1 ha hb τ ξ) (Finset.mem_univ τ₀))
    exact Finset.single_le_sum (fun ξ _ ↦ twoLayerWeight_nonneg hq0 hq1 ha hb τ₀ ξ)
      (Finset.mem_univ τ₀)
  exact lt_of_lt_of_le hterm hle

/-- Nonnegativity of `twoLayerProb q a b τ ξ` for `0 ≤ q < 1` and `a, b ≥ 0`. -/
theorem twoLayerProb_nonneg {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {L : ℕ} (τ ξ : Config L) : 0 ≤ twoLayerProb q a b τ ξ := by
  rw [twoLayerProb_def]
  exact div_nonneg (twoLayerWeight_nonneg hq0 hq1 ha hb τ ξ)
    (partitionFun_pos hq0 hq1 ha hb L).le

/-- Normalization of `twoLayerProb q a b` over `Config L × Config L`. -/
theorem sum_twoLayerProb {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (L : ℕ) : ∑ p : Config L × Config L, twoLayerProb q a b p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [twoLayerProb_def, ← Finset.sum_div, ← partitionFun_def]
  exact div_self (partitionFun_pos hq0 hq1 ha hb L).ne'

/-- `twoLayerProb q a b` is a finite probability distribution on `Config L × Config L` for
`0 ≤ q < 1` and `a, b ≥ 0`. -/
theorem twoLayerProb_isProbDist {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (L : ℕ) :
    ProbabilityTheory.IsProbDist (fun p : Config L × Config L ↦ twoLayerProb q a b p.1 p.2) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun p ↦ twoLayerProb_nonneg hq0 hq1 ha hb p.1 p.2, sum_twoLayerProb hq0 hq1 ha hb L⟩

/-- Nonnegativity of the top-layer marginal `twoLayerTopProb q a b τ`. -/
theorem twoLayerTopProb_nonneg {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {L : ℕ} (τ : Config L) : 0 ≤ twoLayerTopProb q a b τ := by
  rw [twoLayerTopProb_def]
  exact Finset.sum_nonneg fun ξ _ ↦ twoLayerProb_nonneg hq0 hq1 ha hb τ ξ

/-- Normalization of `twoLayerTopProb q a b` over `Config L`. -/
theorem sum_twoLayerTopProb {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (L : ℕ) : ∑ τ : Config L, twoLayerTopProb q a b τ = 1 := by
  simp_rw [twoLayerTopProb_def]
  rw [← Fintype.sum_prod_type (f := fun p : Config L × Config L ↦ twoLayerProb q a b p.1 p.2)]
  exact sum_twoLayerProb hq0 hq1 ha hb L

/-- `twoLayerTopProb q a b` is a finite probability distribution on `Config L` for `0 ≤ q < 1`
and `a, b ≥ 0`. -/
theorem twoLayerTopProb_isProbDist {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (L : ℕ) :
    ProbabilityTheory.IsProbDist (twoLayerTopProb q a b (L := L)) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨twoLayerTopProb_nonneg hq0 hq1 ha hb, sum_twoLayerTopProb hq0 hq1 ha hb L⟩

end PositivityAndProbDist

/-! ### 2. Proof of Theorem 1 (`\label{thm1}`, `\eqref{Phi-sol}`) -/

section TheoremOne

/-- Rescaled basic weight candidate `\Phi(\tau) = \sum_{\xi \in \Omega_L} \widetilde{Q}(\tau /
\xi)` (`\eqref{Phi-sol}`). -/
noncomputable def phiSol (q a b : ℝ) (L : ℕ) (τ : Config L) : ℝ :=
  ∑ ξ : Config L, twoLayerTildeWeight q a b τ ξ

/-- Definitional expansion of `phiSol`. -/
theorem phiSol_def (q a b : ℝ) (L : ℕ) :
    phiSol q a b L = fun τ ↦ ∑ ξ : Config L, twoLayerTildeWeight q a b τ ξ := by
  ext τ; rw [phiSol]

/-- Pointwise evaluation of `phiSol`. -/
@[simp, grind =]
theorem phiSol_apply (q a b : ℝ) (L : ℕ) (τ : Config L) :
    phiSol q a b L τ = ∑ ξ : Config L, twoLayerTildeWeight q a b τ ξ := by
  rw [phiSol]

private def configConsEquiv (L : ℕ) : Bool × Config L ≃ Config (L + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun ξ := (ξ 0, Fin.tail ξ)
  left_inv p := by
    ext1
    · simp
    · ext i; simp
  right_inv ξ := by
    ext j
    induction j using Fin.cases with
    | zero => simp
    | succ k => rfl

private def configSnocEquiv (L : ℕ) : Config L × Bool ≃ Config (L + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun ξ := (Fin.init ξ, ξ (Fin.last L))
  left_inv p := by
    ext1
    · ext i; simp
    · simp
  right_inv ξ := by
    ext j
    induction j using Fin.lastCases with
    | last => simp
    | cast k => simp; rfl

private def configAppendEquiv (L₁ L₂ : ℕ) : Config L₁ × Config L₂ ≃ Config (L₁ + L₂) where
  toFun p := Fin.append p.1 p.2
  invFun ξ := (fun i ↦ ξ (Fin.castAdd L₂ i), fun j ↦ ξ (Fin.natAdd L₁ j))
  left_inv p := by
    ext1
    · ext i; simp
    · ext j; simp
  right_inv ξ := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private def configBulkEquiv (L₁ L₂ : ℕ) :
    Config L₁ × Bool × Bool × Config L₂ ≃ Config (L₁ + (L₂ + 2)) :=
  (Equiv.prodCongr (Equiv.refl (Config L₁))
    (((Equiv.refl Bool).prodCongr (configConsEquiv L₂)).trans (configConsEquiv (L₂ + 1)))).trans
    (configAppendEquiv L₁ (L₂ + 2))

private lemma configBulkEquiv_apply {L₁ L₂ : ℕ} (ξ₁ : Config L₁) (ξ' ξ'' : Bool)
    (ξ₂ : Config L₂) :
    configBulkEquiv L₁ L₂ (ξ₁, ξ', ξ'', ξ₂) =
      Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂)) := rfl

private def configBulkRhsEquiv (L₁ L₂ : ℕ) :
    Config L₁ × Bool × Config L₂ ≃ Config (L₁ + (L₂ + 1)) :=
  (Equiv.prodCongr (Equiv.refl (Config L₁)) (configConsEquiv L₂)).trans
    (configAppendEquiv L₁ (L₂ + 1))

private lemma configBulkRhsEquiv_apply {L₁ L₂ : ℕ} (ξ₁ : Config L₁) (ξ' : Bool)
    (ξ₂ : Config L₂) :
    configBulkRhsEquiv L₁ L₂ (ξ₁, ξ', ξ₂) = Fin.append ξ₁ (Fin.cons ξ' ξ₂) := rfl

private lemma twoLayerTildeWeight_finZero {q a b : ℝ}
    (hP : QAnalogue.qPochhammer (a * b) q 2 ≠ 0) (τ ξ : Config 0) :
    twoLayerTildeWeight q a b τ ξ = 1 := by
  have hτ : τ = Fin.elim0 := Subsingleton.elim τ Fin.elim0
  have hξ : ξ = Fin.elim0 := Subsingleton.elim ξ Fin.elim0
  subst hτ; subst hξ
  have hcomp : (twoLayerComposition (Fin.elim0 : Config 0) Fin.elim0).blocks = [1] := by
    rw [twoLayerComposition_blocks, pathBlocks_def, rwPathMin_eq_zero_of_eq]
    have hmax : rwPathMax (rwPath (Fin.elim0 : Config 0) Fin.elim0) = 0 := by
      refine le_antisymm ?_ (rwPathMax_nonneg _ _)
      rw [rwPathMax_def]
      exact Finset.sup'_le _ _ fun k _ ↦ by rw [rwPath_eq_zero_of_eq]
    rw [hmax, sub_self, Int.toNat_zero, zero_add, List.range_one, List.map_singleton,
      heightCount_def]
    simp [rwPath_eq_zero_of_eq]
  have hw : wPoly q (twoLayerComposition (Fin.elim0 : Config 0) Fin.elim0) = 1 := by
    rw [wPoly_def, hcomp, wBlocksPoly_cons, wBlocksPoly_nil, List.sum_nil, zero_add]
    change qStepD q 1 1 = 1
    rw [← Polynomial.C_1, qStepD_C, QAnalogue.qInt_one_right, mul_one, Polynomial.C_1]
  rw [twoLayerTildeWeight_def, twoLayerWeight_def, rwPathMin_eq_zero_of_eq, rwPath_eq_zero_of_eq,
    hw, Polynomial.eval_one, div_self hP]
  norm_num

/-- In the nonsingular regime `∀ k, a * b * q ^ k ≠ 1`, `phiSol q a b` solves all four
basic weight equations `IsBasicWeightSolution q a b`. -/
theorem phiSol_isBasicWeightSolution {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {a b : ℝ}
    (hab : ∀ k : ℕ, a * b * q ^ k ≠ 1) :
    IsBasicWeightSolution q a b (phiSol q a b) := by
  have hthm2 := theorem2 hq0 hq1 hab
  have hP2 : QAnalogue.qPochhammer (a * b) q 2 ≠ 0 := by
    rw [QAnalogue.qPochhammer_def, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ sub_ne_zero.mpr (hab k).symm
  rw [isBasicWeightSolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    rw [phiSol_apply]
    have _ : Unique (Config 0) := inferInstance
    rw [Fintype.sum_unique]
    exact twoLayerTildeWeight_finZero hP2 τ _
  · intro L τ
    simp only [phiSol_apply]
    rw [← Fintype.sum_equiv (configConsEquiv L)
        (fun p ↦ twoLayerTildeWeight q a b (Fin.cons false τ) (configConsEquiv L p)) _
        (fun _ ↦ rfl),
      ← Fintype.sum_equiv (configConsEquiv L)
        (fun p ↦ twoLayerTildeWeight q a b (Fin.cons true τ) (configConsEquiv L p)) _
        (fun _ ↦ rfl)]
    simp only [configConsEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hthm2.1 x τ y,
      Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, pow_one, pow_zero, one_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ ↦ by ring
  · intro L τ
    simp only [phiSol_apply]
    rw [← Fintype.sum_equiv (configSnocEquiv L)
        (fun p ↦ twoLayerTildeWeight q a b (Fin.snoc τ true) (configSnocEquiv L p)) _
        (fun _ ↦ rfl),
      ← Fintype.sum_equiv (configSnocEquiv L)
        (fun p ↦ twoLayerTildeWeight q a b (Fin.snoc τ false) (configSnocEquiv L p)) _
        (fun _ ↦ rfl)]
    simp only [configSnocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Config L))),
      Finset.sum_comm (s := (Finset.univ : Finset (Config L)))]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hthm2.2.1 x τ y,
      Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, pow_zero, pow_one, one_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ ↦ by ring
  · intro L₁ L₂ τ₁ τ₂
    simp only [phiSol_apply]
    rw [← Fintype.sum_equiv (configBulkEquiv L₁ L₂)
        (fun p ↦ twoLayerTildeWeight q a b
          (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂))) (configBulkEquiv L₁ L₂ p)) _
        (fun _ ↦ rfl),
      ← Fintype.sum_equiv (configBulkEquiv L₁ L₂)
        (fun p ↦ twoLayerTildeWeight q a b
          (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂))) (configBulkEquiv L₁ L₂ p)) _
        (fun _ ↦ rfl),
      ← Fintype.sum_equiv (configBulkRhsEquiv L₁ L₂)
        (fun p ↦ twoLayerTildeWeight q a b
          (Fin.append τ₁ (Fin.cons false τ₂)) (configBulkRhsEquiv L₁ L₂ p)) _
        (fun _ ↦ rfl),
      ← Fintype.sum_equiv (configBulkRhsEquiv L₁ L₂)
        (fun p ↦ twoLayerTildeWeight q a b
          (Fin.append τ₁ (Fin.cons true τ₂)) (configBulkRhsEquiv L₁ L₂ p)) _
        (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, configBulkEquiv_apply, configBulkRhsEquiv_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun ξ₁ _ ↦ Finset.sum_congr rfl fun ξ' _ ↦
        Finset.sum_congr rfl fun ξ'' _ ↦ Finset.sum_congr rfl fun ξ₂ _ ↦
          hthm2.2.2 ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]
    ring

private lemma qPochhammer_ne_zero_of_forall {z q : ℝ} (h : ∀ k : ℕ, z * q ^ k ≠ 1) (n : ℕ) :
    QAnalogue.qPochhammer z q n ≠ 0 := by
  rw [QAnalogue.qPochhammer_def, Finset.prod_ne_zero_iff]
  exact fun k _ ↦ sub_ne_zero.mpr (h k).symm

/-- Agreement `twoLayerTopProb q a b τ = openASEPStationary ... τ` in the nonsingular regime
`∀ k, a * b * q ^ k ≠ 1` for `0 ≤ q < 1` and `a, b ≥ 0`. -/
theorem twoLayerTopProb_eq_openASEPStationary_of_nonsingular (L : ℕ) {q a b : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : ∀ k : ℕ, a * b * q ^ k ≠ 1)
    (τ : Config L) :
    twoLayerTopProb q a b τ =
      openASEPStationary L q (1 + a)⁻¹ (1 + b)⁻¹
        (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹)) τ := by
  have ha1 : 1 + a ≠ 0 := by linarith
  have hb1 : 1 + b ≠ 0 := by linarith
  have hα : 0 < (1 + a)⁻¹ := inv_pos.mpr (by linarith)
  have hβ : 0 < (1 + b)⁻¹ := inv_pos.mpr (by linarith)
  have hγ : 0 ≤ q * (1 - (1 + a)⁻¹) :=
    mul_nonneg hq0 (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))
  have hδ : 0 ≤ q * (1 - (1 + b)⁻¹) :=
    mul_nonneg hq0 (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))
  have hvec := vecMul_openASEPGenerator_eq_zero_of_isBasicWeight ha1 hb1
    (phiSol_isBasicWeightSolution hq0 hq1 hab) L
  let c : ℝ := QAnalogue.qPochhammer (a * b) q 2 / QAnalogue.qPochhammer (a * b) q (L + 2)
  have hc : c ≠ 0 := div_ne_zero (qPochhammer_ne_zero_of_forall hab 2)
    (qPochhammer_ne_zero_of_forall hab (L + 2))
  have hphi_eq : ∀ σ : Config L,
      phiSol q a b L σ = c * ∑ ξ : Config L, twoLayerWeight q a b σ ξ := fun σ ↦ by
    simp only [phiSol_apply, twoLayerTildeWeight_def, c, Finset.mul_sum]
  have hZ : partitionFun q a b L ≠ 0 := (partitionFun_pos hq0 hq1 ha hb L).ne'
  have hsum : ∑ σ : Config L, phiSol q a b L σ ≠ 0 := by
    simp_rw [hphi_eq, ← Finset.mul_sum, ← partitionFun_def]
    exact mul_ne_zero hc hZ
  have hstat := openASEPStationary_eq_div_of_vecMul_eq_zero L hq0 hα hβ hγ hδ hvec hsum τ
  rw [hstat, hphi_eq]
  simp_rw [hphi_eq, ← Finset.mul_sum, ← partitionFun_def]
  rw [mul_div_mul_left _ _ hc, twoLayerTopProb_def]
  simp_rw [twoLayerProb_def, Finset.sum_div]

/-- Continuity of `(a, b) ↦ twoLayerTopProb q a b τ` on `{p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}` for
`0 ≤ q < 1`. -/
theorem continuousOn_twoLayerTopProb (L : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (τ : Config L) :
    ContinuousOn (fun p : ℝ × ℝ ↦ twoLayerTopProb q p.1 p.2 τ)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  have hweight : ∀ σ ξ : Config L, Continuous fun p : ℝ × ℝ ↦ twoLayerWeight q p.1 p.2 σ ξ := by
    intro σ ξ
    simp only [twoLayerWeight_def]
    refine ((continuous_fst.pow _).mul (continuous_snd.pow _)).mul ?_
    exact (wPoly q (twoLayerComposition σ ξ)).continuous.comp (continuous_fst.mul continuous_snd)
  have htop : Continuous fun p : ℝ × ℝ ↦ ∑ ξ : Config L, twoLayerWeight q p.1 p.2 τ ξ :=
    continuous_finsetSum _ fun ξ _ ↦ hweight τ ξ
  have hZ : Continuous fun p : ℝ × ℝ ↦ partitionFun q p.1 p.2 L := by
    simp_rw [partitionFun_def]
    exact continuous_finsetSum _ fun σ _ ↦ continuous_finsetSum _ fun ξ _ ↦ hweight σ ξ
  have hdiv : ContinuousOn
      (fun p : ℝ × ℝ ↦ (∑ ξ : Config L, twoLayerWeight q p.1 p.2 τ ξ) / partitionFun q p.1 p.2 L)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    htop.continuousOn.div hZ.continuousOn fun p hp ↦ (partitionFun_pos hq0 hq1 hp.1 hp.2 L).ne'
  refine hdiv.congr fun p _ ↦ ?_
  simp_rw [twoLayerTopProb_def, twoLayerProb_def, Finset.sum_div]

private lemma eventually_nonsingular_seq {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hab : 0 < a * b) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n ∧ t n < 1) ∧ Tendsto t atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, ∀ k : ℕ, (t n * a) * (t n * b) * q ^ k ≠ 1 := by
  let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ht0 : ∀ n, 0 < t n := fun n ↦ by
    dsimp only [t]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have ht1 : ∀ n, t n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have ht_mono : StrictMono t := fun m n hmn ↦ by
    have hlt : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
    dsimp only [t]; linarith [div_lt_div_of_pos_left zero_lt_one (by positivity) hlt]
  have ht_tend : Tendsto t atTop (𝓝 1) := by
    have hadd := tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    simpa [t, one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hadd)
  have hq_tend : Tendsto (fun k : ℕ ↦ a * b * q ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a * b)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hq_tend (Iio_mem_nhds zero_lt_one))
  have hsingle : ∀ k : ℕ, ∀ᶠ n in atTop, (t n * a) * (t n * b) * q ^ k ≠ 1 := fun k ↦ by
    by_cases hqk : q ^ k = 0
    · exact Eventually.of_forall fun n ↦ by simp [hqk]
    · have hqk_pos : 0 < q ^ k := lt_of_le_of_ne (pow_nonneg hq0 k) (Ne.symm hqk)
      let f : ℕ → ℝ := fun n ↦ (t n * a) * (t n * b) * q ^ k
      have hf_mono : StrictMono f := fun m n hmn ↦ by
        have hsq : t m ^ 2 < t n ^ 2 := by nlinarith [ht0 m, ht0 n, ht_mono hmn]
        have hm := mul_lt_mul_of_pos_right hsq (mul_pos hab hqk_pos)
        have heqm : (t m * a) * (t m * b) * q ^ k = t m ^ 2 * (a * b * q ^ k) := by ring
        have heqn : (t n * a) * (t n * b) * q ^ k = t n ^ 2 * (a * b * q ^ k) := by ring
        dsimp only [f]; linarith
      by_cases hex : ∃ n₀, f n₀ = 1
      · obtain ⟨n₀, hn₀⟩ := hex
        exact eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ hn₀ ▸ (hf_mono (by omega : n₀ < n)).ne'⟩
      · push Not at hex; exact Eventually.of_forall hex
  have hfin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K, (t n * a) * (t n * b) * q ^ k ≠ 1 :=
    (Filter.eventually_all_finset (Finset.range K)).mpr fun k _ ↦ hsingle k
  refine ⟨t, fun n ↦ ⟨ht0 n, ht1 n⟩, ht_tend, hfin.mono fun n hn k ↦ ?_⟩
  rcases lt_or_ge k K with hk | hk
  · exact hn k (Finset.mem_range.mpr hk)
  · have h1 := hK k hk
    have hsq : t n ^ 2 < 1 := by nlinarith [ht0 n, ht1 n]
    have hlt : (t n * a) * (t n * b) * q ^ k < 1 := by
      have hm := mul_le_mul_of_nonneg_right hsq.le (mul_nonneg hab.le (pow_nonneg hq0 k))
      have heq : (t n * a) * (t n * b) * q ^ k = t n ^ 2 * (a * b * q ^ k) := by ring
      rw [Set.mem_Iio] at h1; linarith
    exact hlt.ne

/-- **Theorem 1** in Liggett's parameterization `(q, a, b)` for all `0 ≤ q < 1` and `a, b ≥ 0`:
`twoLayerTopProb q a b τ = openASEPStationary L q (1+a)⁻¹ (1+b)⁻¹ (q*(1-(1+a)⁻¹)) ...`. -/
theorem twoLayerTopProb_eq_openASEPStationary (L : ℕ) {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (τ : Config L) :
    twoLayerTopProb q a b τ =
      openASEPStationary L q (1 + a)⁻¹ (1 + b)⁻¹
        (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹)) τ := by
  rcases eq_or_lt_of_le (mul_nonneg ha hb) with hab0 | hab_pos
  · refine twoLayerTopProb_eq_openASEPStationary_of_nonsingular L hq0 hq1 ha hb ?_ τ
    intro k; rw [← hab0, zero_mul]; exact zero_ne_one
  · obtain ⟨t, ht_mem, ht_tend, hev⟩ := eventually_nonsingular_seq hq0 hq1 hab_pos
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
    let u : ℕ → ℝ × ℝ := fun n ↦ (t n * a, t n * b)
    have hu_mem : ∀ n, u n ∈ S := fun n ↦
      ⟨mul_nonneg (ht_mem n).1.le ha, mul_nonneg (ht_mem n).1.le hb⟩
    have hu_tend : Tendsto u atTop (𝓝[S] (a, b)) := by
      have h1 : Tendsto (fun n ↦ t n * a) atTop (𝓝 a) := by simpa using ht_tend.mul_const a
      have h2 : Tendsto (fun n ↦ t n * b) atTop (𝓝 b) := by simpa using ht_tend.mul_const b
      exact tendsto_nhdsWithin_iff.mpr ⟨h1.prodMk_nhds h2, Eventually.of_forall hu_mem⟩
    let f : ℝ × ℝ → ℝ := fun p ↦ twoLayerTopProb q p.1 p.2 τ
    let g : ℝ × ℝ → ℝ := fun p ↦
      openASEPStationary L q (1 + p.1)⁻¹ (1 + p.2)⁻¹
        (q * (1 - (1 + p.1)⁻¹)) (q * (1 - (1 + p.2)⁻¹)) τ
    have hf_cont : ContinuousWithinAt f S (a, b) :=
      (continuousOn_twoLayerTopProb L hq0 hq1 τ) (a, b) ⟨ha, hb⟩
    have hg_cont : ContinuousWithinAt g S (a, b) :=
      (continuousOn_openASEPStationary_liggett L hq0 τ) (a, b) ⟨ha, hb⟩
    have heq : ∀ᶠ n in atTop, f (u n) = g (u n) := hev.mono fun n hn ↦
      twoLayerTopProb_eq_openASEPStationary_of_nonsingular L hq0 hq1
        (hu_mem n).1 (hu_mem n).2 hn τ
    exact tendsto_nhds_unique ((hf_cont.tendsto.comp hu_tend).congr' heq)
      (hg_cont.tendsto.comp hu_tend)

/-- **Theorem 1**: under Liggett's condition
`IsLiggettCondition q α β γ δ` with `0 ≤ q < 1` and `0 < α, β ≤ 1`, the stationary measure of
open ASEP is the top-layer marginal of the two-layer ensemble with `a = (1 - α) / α` and
`b = (1 - β) / β`. -/
theorem theorem1 {L : ℕ} {q α β γ δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hLig : IsLiggettCondition q α β γ δ)
    (τ : Config L) :
    openASEPStationary L q α β γ δ τ =
      twoLayerTopProb q ((1 - α) / α) ((1 - β) / β) τ := by
  have hrep := liggett_reparam_identities hq0 hq1 hα0 hα1 hβ0 hβ1 hLig
  dsimp only at hrep
  obtain ⟨ha0, hb0, hα_eq, hβ_eq, hγ_eq, hδ_eq, _⟩ := hrep
  have hmain := twoLayerTopProb_eq_openASEPStationary L hq0 hq1 ha0 hb0 τ
  rw [← hγ_eq, ← hδ_eq, ← hα_eq, ← hβ_eq] at hmain
  exact hmain.symm

/-- **Theorem 1** written with `kappaPlus q α γ` and `kappaPlus q β δ`. -/
theorem theorem1_kappaPlus {L : ℕ} {q α β γ δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hLig : IsLiggettCondition q α β γ δ)
    (τ : Config L) :
    openASEPStationary L q α β γ δ τ =
      twoLayerTopProb q (kappaPlus q α γ) (kappaPlus q β δ) τ := by
  have hrep := liggett_reparam_identities hq0 hq1 hα0 hα1 hβ0 hβ1 hLig
  dsimp only at hrep
  obtain ⟨_, _, _, _, _, _, hka, _, hkb, _⟩ := hrep
  rw [hka, hkb]
  exact theorem1 hq0 hq1 hα0 hα1 hβ0 hβ1 hLig τ

end TheoremOne

/-! ### 3. Support Remark and Motzkin Path Correspondence -/

section SupportAndMotzkin

/-- Configuration pairs `(\tau, \xi) \in \Omega_L \times \Omega_L` whose random walk path
`\gamma(\tau, \xi)` is a Motzkin path (`\gamma_k \ge 0` for all `k` and `\gamma_L = 0`). -/
def IsMotzkinTwoLayer {L : ℕ} (τ ξ : Config L) : Prop :=
  (∀ k : Fin (L + 1), 0 ≤ rwPath τ ξ k) ∧ rwPath τ ξ (Fin.last L) = 0

/-- Definitional expansion of `IsMotzkinTwoLayer`. -/
theorem isMotzkinTwoLayer_def {L : ℕ} (τ ξ : Config L) :
    IsMotzkinTwoLayer τ ξ =
      ((∀ k : Fin (L + 1), 0 ≤ rwPath τ ξ k) ∧ rwPath τ ξ (Fin.last L) = 0) := by
  rw [IsMotzkinTwoLayer]

/-- Characterization of `IsMotzkinTwoLayer`. -/
@[simp, grind =]
theorem isMotzkinTwoLayer_iff {L : ℕ} {τ ξ : Config L} :
    IsMotzkinTwoLayer τ ξ ↔
      (∀ k : Fin (L + 1), 0 ≤ rwPath τ ξ k) ∧ rwPath τ ξ (Fin.last L) = 0 := by
  rw [IsMotzkinTwoLayer]

instance instDecidableIsMotzkinTwoLayer {L : ℕ} (τ ξ : Config L) :
    Decidable (IsMotzkinTwoLayer τ ξ) :=
  decidable_of_iff _ isMotzkinTwoLayer_iff.symm

private def stepOfDiff (d : ℤ) : Combinatorics.MotzkinStep :=
  if d = 1 then .up else if d = 0 then .level else .down

private lemma nextHeight?_stepOfDiff {j k : ℕ} {d : ℤ} (hstep : |d| ≤ 1)
    (hd : (k : ℤ) = (j : ℤ) + d) :
    (stepOfDiff d).nextHeight? j = some k := by
  have h1 : d = 1 ∨ d = 0 ∨ d = -1 := by
    have := abs_le.mp hstep
    omega
  rcases h1 with rfl | rfl | rfl
  · simp [stepOfDiff]; omega
  · simp [stepOfDiff]; omega
  · have hj : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rcases hj with ⟨j', rfl⟩
    simp [stepOfDiff]; omega

private def motzkinPathOfNonnegNN :
    ∀ {p j l : ℕ} (γ : Fin (p + 1) → ℤ),
      IsNearestNeighborPath γ → (∀ k, 0 ≤ γ k) →
      γ 0 = j → γ (Fin.last p) = l → Combinatorics.MotzkinPath p j l
  | 0, j, l, γ, _, _, h0, hl =>
      have hjl : j = l := by
        have hcast : (0 : Fin 1) = Fin.last 0 := rfl
        exact Int.ofNat.inj (h0.symm.trans (hcast ▸ hl))
      hjl ▸ .nil j
  | p + 1, j, l, γ, hnn, hnonneg, h0, hl =>
      let k : ℕ := (γ 1).toNat
      have hk_eq : (k : ℤ) = γ 1 := Int.toNat_of_nonneg (hnonneg 1)
      have hs0 : |γ 1 - γ 0| ≤ 1 := isNearestNeighborPath_iff.mp hnn 0
      have hs : (stepOfDiff (γ 1 - γ 0)).nextHeight? j = some k :=
        nextHeight?_stepOfDiff hs0 (by omega)
      let γ' : Fin (p + 1) → ℤ := fun t ↦ γ t.succ
      have hnn' : IsNearestNeighborPath γ' :=
        isNearestNeighborPath_iff.mpr fun i ↦ isNearestNeighborPath_iff.mp hnn i.succ
      have hnonneg' : ∀ t, 0 ≤ γ' t := fun t ↦ hnonneg t.succ
      have h0' : γ' 0 = k := hk_eq.symm
      have hl' : γ' (Fin.last p) = l := hl
      .cons (stepOfDiff (γ 1 - γ 0)) hs (motzkinPathOfNonnegNN γ' hnn' hnonneg' h0' hl')

private lemma motzkinPathOfNonnegNN_height :
    ∀ {p j l : ℕ} (γ : Fin (p + 1) → ℤ)
      (hnn : IsNearestNeighborPath γ) (hnonneg : ∀ k, 0 ≤ γ k)
      (h0 : γ 0 = j) (hl : γ (Fin.last p) = l) (t : Fin (p + 1)),
      ((motzkinPathOfNonnegNN γ hnn hnonneg h0 hl).height t : ℤ) = γ t
  | 0, j, l, γ, _, _, h0, hl, t => by
      have hjl : j = l := Int.ofNat.inj (h0.symm.trans (by simpa using hl))
      subst hjl
      have ht : t = 0 := Fin.eq_zero t
      subst ht
      simpa [motzkinPathOfNonnegNN] using h0.symm
  | p + 1, j, l, γ, hnn, hnonneg, h0, hl, t => by
      induction t using Fin.cases with
      | zero => simpa [motzkinPathOfNonnegNN] using h0.symm
      | succ s =>
        rw [motzkinPathOfNonnegNN, Combinatorics.MotzkinPath.height_cons_succ]
        exact motzkinPathOfNonnegNN_height (fun u ↦ γ u.succ)
          (isNearestNeighborPath_iff.mpr fun i ↦ isNearestNeighborPath_iff.mp hnn i.succ)
          (fun u ↦ hnonneg u.succ) (Int.toNat_of_nonneg (hnonneg 1)).symm hl s

/-- Canonical map sending every two-layer Motzkin pair `(\tau, \xi)` to its discrete
`Combinatorics.MotzkinPath L 0 0`. -/
def motzkinPathOfTwoLayer {L : ℕ}
    (p : {p : Config L × Config L // IsMotzkinTwoLayer p.1 p.2}) :
    Combinatorics.MotzkinPath L 0 0 :=
  motzkinPathOfNonnegNN (rwPath p.1.1 p.1.2)
    (isNearestNeighborPath_rwPath p.1.1 p.1.2) p.2.1 (rwPath_zero p.1.1 p.1.2) p.2.2

/-- The height profile of `motzkinPathOfTwoLayer p` equals `rwPath p.1.1 p.1.2`. -/
theorem motzkinPathOfTwoLayer_height {L : ℕ}
    (p : {p : Config L × Config L // IsMotzkinTwoLayer p.1 p.2}) (k : Fin (L + 1)) :
    ((motzkinPathOfTwoLayer p).height k : ℤ) = rwPath p.1.1 p.1.2 k :=
  motzkinPathOfNonnegNN_height _ _ _ _ _ k

/-- Surjectivity of `motzkinPathOfTwoLayer` onto `Combinatorics.MotzkinPath L 0 0`. -/
theorem motzkinPathOfTwoLayer_surjective (L : ℕ) :
    Function.Surjective (motzkinPathOfTwoLayer (L := L)) := by
  intro ω
  let τ : Config L := fun t ↦ ω.step t = .up
  let ξ : Config L := fun t ↦ ω.step t = .down
  have hheight : ∀ k : Fin (L + 1), rwPath τ ξ k = (ω.height k : ℤ) := by
    intro k
    induction k using Fin.induction with
    | zero => simp [rwPath_zero]
    | succ i ih =>
      rw [rwPath_succ, ih]
      have hnext := ω.nextHeight?_height_castSucc i
      cases hs : ω.step i
      · rw [hs, Combinatorics.MotzkinStep.nextHeight?_up, Option.some.injEq] at hnext
        simp [τ, ξ, hs, ← hnext]
      · rw [hs, Combinatorics.MotzkinStep.nextHeight?_level, Option.some.injEq] at hnext
        simp [τ, ξ, hs, ← hnext]
      · cases hj : ω.height i.castSucc with
        | zero => simp [hs, hj] at hnext
        | succ y' =>
          rw [hs, hj, Combinatorics.MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hnext
          simp [τ, ξ, hs, ← hnext]
  have hM : IsMotzkinTwoLayer τ ξ := by
    refine ⟨fun k ↦ by rw [hheight k]; exact Int.natCast_nonneg _, ?_⟩
    rw [hheight (Fin.last L), ω.height_last]; rfl
  refine ⟨⟨(τ, ξ), hM⟩, Combinatorics.MotzkinPath.step_injective (funext fun i ↦ ?_)⟩
  have hnext := (motzkinPathOfTwoLayer ⟨(τ, ξ), hM⟩).nextHeight?_height_castSucc i
  have hnext_ω := ω.nextHeight?_height_castSucc i
  have hi0 : (motzkinPathOfTwoLayer ⟨(τ, ξ), hM⟩).height i.castSucc = ω.height i.castSucc :=
    Int.natCast_inj.mp (by rw [motzkinPathOfTwoLayer_height, hheight])
  have hi1 : (motzkinPathOfTwoLayer ⟨(τ, ξ), hM⟩).height i.succ = ω.height i.succ :=
    Int.natCast_inj.mp (by rw [motzkinPathOfTwoLayer_height, hheight])
  rw [hi0, hi1] at hnext
  cases h1 : (motzkinPathOfTwoLayer ⟨(τ, ξ), hM⟩).step i <;> cases h2 : ω.step i <;>
    simp [h1, h2] at hnext hnext_ω
  all_goals try exact rfl
  all_goals try omega
  all_goals
    cases hj : ω.height i.castSucc <;>
      simp [hj, Combinatorics.MotzkinStep.nextHeight?_down_succ] at hnext hnext_ω
    omega

/-- Full support: when `0 ≤ q < 1` and `a, b > 0`, `twoLayerProb q a b τ ξ > 0` for all
`τ, ξ : Config L`. -/
theorem twoLayerProb_pos_of_pos {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 < a)
    (hb : 0 < b) {L : ℕ} (τ ξ : Config L) : 0 < twoLayerProb q a b τ ξ := by
  rw [twoLayerProb_def, twoLayerWeight_def]
  exact div_pos (mul_pos (mul_pos (pow_pos ha _) (pow_pos hb _))
    (wPoly_pos_of_nonneg hq0 hq1 _ (mul_nonneg ha.le hb.le)))
    (partitionFun_pos hq0 hq1 ha.le hb.le L)

/-- Left-boundary zero support (`a = 0`, `0 < b`): `P_{TL}(\tau/\xi) > 0` iff
`\gamma(\tau,\xi) ≥ 0`. -/
theorem twoLayerProb_pos_iff_zero_left {q b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : 0 < b)
    {L : ℕ} (τ ξ : Config L) :
    0 < twoLayerProb q 0 b τ ξ ↔ ∀ k : Fin (L + 1), 0 ≤ rwPath τ ξ k := by
  rw [twoLayerProb_def, twoLayerWeight_def, div_pos_iff_of_pos_right
    (partitionFun_pos hq0 hq1 le_rfl hb.le L), zero_mul]
  have hw := wPoly_pos_of_nonneg hq0 hq1 (twoLayerComposition τ ξ) le_rfl
  rw [mul_pos_iff_of_pos_right hw, mul_pos_iff_of_pos_right (pow_pos hb _)]
  have hm := rwPathMin_nonpos τ ξ
  refine ⟨fun ha k ↦ ?_, fun hnonneg ↦ ?_⟩
  · have hpow : (-rwPathMin (rwPath τ ξ)).toNat = 0 := by
      by_contra hne; rw [zero_pow hne] at ha; exact lt_irrefl 0 ha
    exact (by omega : rwPathMin (rwPath τ ξ) = 0) ▸ rwPathMin_le (rwPath τ ξ) k
  · have hmin0 : rwPathMin (rwPath τ ξ) = 0 :=
      le_antisymm hm (by rw [rwPathMin_def]; exact Finset.le_inf' _ _ fun k _ ↦ hnonneg k)
    simp [hmin0]

/-- Right-boundary zero support (`a > 0`, `b = 0`): `P_{TL}(\tau/\xi) > 0` iff
`\gamma_L = \min(\gamma)`. -/
theorem twoLayerProb_pos_iff_zero_right {q a : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 < a)
    {L : ℕ} (τ ξ : Config L) :
    0 < twoLayerProb q a 0 τ ξ ↔
      rwPath τ ξ (Fin.last L) = rwPathMin (rwPath τ ξ) := by
  rw [twoLayerProb_def, twoLayerWeight_def, div_pos_iff_of_pos_right
    (partitionFun_pos hq0 hq1 ha.le le_rfl L), mul_zero]
  have hw := wPoly_pos_of_nonneg hq0 hq1 (twoLayerComposition τ ξ) le_rfl
  rw [mul_pos_iff_of_pos_right hw, mul_pos_iff_of_pos_left (pow_pos ha _)]
  have hle := rwPathMin_le (rwPath τ ξ) (Fin.last L)
  refine ⟨fun hb ↦ ?_, fun heq ↦ by simp [heq]⟩
  have hpow : (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat = 0 := by
    by_contra hne; rw [zero_pow hne] at hb; exact lt_irrefl 0 hb
  omega

/-- Explicit weight at `a = b = 0` (`\eqref{P4AB=0}` numerator). -/
theorem twoLayerWeight_zero_zero_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : ℕ}
    (τ ξ : Config L) :
    twoLayerWeight q 0 0 τ ξ =
      if IsMotzkinTwoLayer τ ξ then
        ∏ j : Fin (twoLayerComposition τ ξ).blocks.length,
          QAnalogue.qInt q (j + 1) ^ (twoLayerComposition τ ξ).blocks[j]
      else 0 := by
  rw [twoLayerWeight_def, zero_mul, wPoly_eval_zero hq0 hq1]
  have hm := rwPathMin_nonpos τ ξ
  have hle := rwPathMin_le (rwPath τ ξ) (Fin.last L)
  by_cases hM : IsMotzkinTwoLayer τ ξ
  · have hmin0 : rwPathMin (rwPath τ ξ) = 0 :=
      le_antisymm hm (by rw [rwPathMin_def]; exact Finset.le_inf' _ _ fun k _ ↦ hM.1 k)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM h)]; simp [hmin0, hM.2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hM)]
    have hne : (-rwPathMin (rwPath τ ξ)).toNat ≠ 0 ∨
        (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hM ⟨fun k ↦ (by omega : rwPathMin (rwPath τ ξ) = 0) ▸ rwPathMin_le (rwPath τ ξ) k,
        by omega⟩
    rcases hne with h1 | h2 <;> simp [*]

/-- Explicit probability formula at `a = b = 0` (`\eqref{P4AB=0}`). -/
theorem twoLayerProb_zero_zero_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : ℕ}
    (τ ξ : Config L) :
    twoLayerProb q 0 0 τ ξ =
      if IsMotzkinTwoLayer τ ξ then
        (∏ j : Fin (twoLayerComposition τ ξ).blocks.length,
          QAnalogue.qInt q (j + 1) ^ (twoLayerComposition τ ξ).blocks[j]) /
          partitionFun q 0 0 L
      else 0 := by
  rw [twoLayerProb_def, twoLayerWeight_zero_zero_eq hq0 hq1 τ ξ]
  split_ifs <;> simp

/-- Support equivalence at `a = b = 0`: `twoLayerProb q 0 0 τ ξ > 0 ↔ IsMotzkinTwoLayer τ ξ`. -/
theorem twoLayerProb_zero_zero_pos_iff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : ℕ}
    (τ ξ : Config L) : 0 < twoLayerProb q 0 0 τ ξ ↔ IsMotzkinTwoLayer τ ξ := by
  rw [twoLayerProb_zero_zero_eq hq0 hq1 τ ξ]
  by_cases hM : IsMotzkinTwoLayer τ ξ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM h)]
    exact iff_of_true (div_pos (Finset.prod_pos fun j _ ↦
      pow_pos (QCalculus.qInt_pos hq0 (Nat.succ_pos _)) _)
      (partitionFun_pos hq0 hq1 le_rfl le_rfl L)) hM
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hM)]; exact iff_of_false (lt_irrefl 0) hM

/-- At `a = b = q = 0`, `twoLayerWeight` is the indicator of `IsMotzkinTwoLayer`. -/
theorem twoLayerWeight_zero_zero_q_zero {L : ℕ} (τ ξ : Config L) :
    twoLayerWeight 0 0 0 τ ξ = if IsMotzkinTwoLayer τ ξ then 1 else 0 := by
  rw [twoLayerWeight_zero_zero_eq le_rfl zero_lt_one τ ξ]
  split_ifs with hM
  · exact Finset.prod_eq_one fun j _ ↦ by rw [QAnalogue.qInt_succ', zero_mul, add_zero, one_pow]
  · rfl

/-- At `a = b = q = 0`, `partitionFun 0 0 0 L` counts the pairs satisfying `IsMotzkinTwoLayer`. -/
theorem partitionFun_zero_zero_q_zero (L : ℕ) :
    partitionFun 0 0 0 L =
      (Fintype.card {p : Config L × Config L // IsMotzkinTwoLayer p.1 p.2} : ℝ) := by
  rw [partitionFun_def,
    ← Fintype.sum_prod_type (f := fun p : Config L × Config L ↦ twoLayerWeight 0 0 0 p.1 p.2)]
  simp_rw [twoLayerWeight_zero_zero_q_zero, Finset.sum_boole, Fintype.card_subtype]

/-- At `a = b = q = 0`, `twoLayerProb 0 0 0` is the uniform distribution on
`{p : Config L × Config L // IsMotzkinTwoLayer p.1 p.2}`. -/
theorem twoLayerProb_zero_zero_q_zero {L : ℕ} (τ ξ : Config L) :
    twoLayerProb 0 0 0 τ ξ =
      if IsMotzkinTwoLayer τ ξ then
        (Fintype.card {p : Config L × Config L // IsMotzkinTwoLayer p.1 p.2} : ℝ)⁻¹
      else 0 := by
  rw [twoLayerProb_def, twoLayerWeight_zero_zero_q_zero, partitionFun_zero_zero_q_zero]
  split_ifs <;> simp [div_eq_mul_inv]

end SupportAndMotzkin

/-! ### 4. Duchi–Schaeffer Comparison and Case 1 Erratum #1 -/

section DuchiSchaeffer

/-- Site `j : Fin L` is labeled `W` in the Duchi–Schaeffer / Bertini rule (`main.tex:712-713`)
iff `\gamma_j = \gamma_{j+1} = 0` and `\xi_{j+1} = 1` (in 1-based indexing). -/
def isDuchiW {L : ℕ} (τ ξ : Config L) (j : Fin L) : Prop :=
  rwPath τ ξ j.castSucc = 0 ∧ rwPath τ ξ j.succ = 0 ∧ ξ j = true

/-- Definitional expansion of `isDuchiW`. -/
theorem isDuchiW_def {L : ℕ} (τ ξ : Config L) (j : Fin L) :
    isDuchiW τ ξ j =
      (rwPath τ ξ j.castSucc = 0 ∧ rwPath τ ξ j.succ = 0 ∧ ξ j = true) := by
  rw [isDuchiW]

/-- Characterization of `isDuchiW`. -/
@[simp, grind =]
theorem isDuchiW_iff {L : ℕ} {τ ξ : Config L} {j : Fin L} :
    isDuchiW τ ξ j ↔ rwPath τ ξ j.castSucc = 0 ∧ rwPath τ ξ j.succ = 0 ∧ ξ j = true := by
  rw [isDuchiW]

instance instDecidableIsDuchiW {L : ℕ} (τ ξ : Config L) (j : Fin L) :
    Decidable (isDuchiW τ ξ j) :=
  decidable_of_iff _ isDuchiW_iff.symm

/-- Every `W`-labeled site necessarily satisfies `\tau_j = true` (`main.tex:713`). -/
theorem tau_eq_true_of_isDuchiW {L : ℕ} {τ ξ : Config L} {j : Fin L} (hW : isDuchiW τ ξ j) :
    τ j = true := by
  rw [isDuchiW_iff] at hW
  have hstep := rwPath_succ τ ξ j
  rw [hW.1, hW.2.1, hW.2.2, bitInt_true, zero_add] at hstep
  cases hτ : τ j
  · simp [hτ] at hstep
  · rfl

/-- Site `j : Fin L` is labeled `B` in the Duchi–Schaeffer / Bertini rule (`main.tex:713-714`)
iff `\gamma_j = 0`, `\xi_{j+1} = 0`, and no site strictly to the left of `j` is labeled `W`. -/
def isDuchiB {L : ℕ} (τ ξ : Config L) (j : Fin L) : Prop :=
  rwPath τ ξ j.castSucc = 0 ∧ ξ j = false ∧ ∀ i : Fin L, i < j → ¬ isDuchiW τ ξ i

/-- Definitional expansion of `isDuchiB`. -/
theorem isDuchiB_def {L : ℕ} (τ ξ : Config L) (j : Fin L) :
    isDuchiB τ ξ j =
      (rwPath τ ξ j.castSucc = 0 ∧ ξ j = false ∧ ∀ i : Fin L, i < j → ¬ isDuchiW τ ξ i) := by
  rw [isDuchiB]

/-- Characterization of `isDuchiB`. -/
@[simp, grind =]
theorem isDuchiB_iff {L : ℕ} {τ ξ : Config L} {j : Fin L} :
    isDuchiB τ ξ j ↔
      rwPath τ ξ j.castSucc = 0 ∧ ξ j = false ∧ ∀ i : Fin L, i < j → ¬ isDuchiW τ ξ i := by
  rw [isDuchiB]

instance instDecidableIsDuchiB {L : ℕ} (τ ξ : Config L) (j : Fin L) :
    Decidable (isDuchiB τ ξ j) :=
  decidable_of_iff _ isDuchiB_iff.symm

/-- Number `N(W)` of `W`-labeled sites (`main.tex:714`). -/
def duchiCountW {L : ℕ} (τ ξ : Config L) : ℕ :=
  (Finset.univ.filter fun j : Fin L ↦ isDuchiW τ ξ j).card

/-- Definitional expansion of `duchiCountW`. -/
theorem duchiCountW_def {L : ℕ} (τ ξ : Config L) :
    duchiCountW τ ξ = (Finset.univ.filter fun j : Fin L ↦ isDuchiW τ ξ j).card := by
  rw [duchiCountW]

/-- Number `N(B)` of `B`-labeled sites (`main.tex:714`). -/
def duchiCountB {L : ℕ} (τ ξ : Config L) : ℕ :=
  (Finset.univ.filter fun j : Fin L ↦ isDuchiB τ ξ j).card

/-- Definitional expansion of `duchiCountB`. -/
theorem duchiCountB_def {L : ℕ} (τ ξ : Config L) :
    duchiCountB τ ξ = (Finset.univ.filter fun j : Fin L ↦ isDuchiB τ ξ j).card := by
  rw [duchiCountB]

/-- Unnormalized Duchi–Schaeffer weight `\mathcal{Q}(\tau / \xi) = (1 + a)^{N(B)}
(1 + b)^{N(W)}` supported on `IsMotzkinTwoLayer` (`\eqref{P-Duchi}`, `main.tex:715-719`). -/
noncomputable def duchiWeight (a b : ℝ) {L : ℕ} (τ ξ : Config L) : ℝ :=
  if IsMotzkinTwoLayer τ ξ then
    (1 + a) ^ duchiCountB τ ξ * (1 + b) ^ duchiCountW τ ξ
  else 0

/-- Definitional expansion of `duchiWeight`. -/
theorem duchiWeight_def (a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    duchiWeight a b τ ξ =
      if IsMotzkinTwoLayer τ ξ then
        (1 + a) ^ duchiCountB τ ξ * (1 + b) ^ duchiCountW τ ξ
      else 0 := by
  rw [duchiWeight]

/-- Normalization constant of the Duchi–Schaeffer two-layer measure on `\Omega_L \times \Omega_L`.
-/
noncomputable def duchiPartitionFun (a b : ℝ) (L : ℕ) : ℝ :=
  ∑ τ : Config L, ∑ ξ : Config L, duchiWeight a b τ ξ

/-- Definitional expansion of `duchiPartitionFun`. -/
theorem duchiPartitionFun_def (a b : ℝ) (L : ℕ) :
    duchiPartitionFun a b L = ∑ τ : Config L, ∑ ξ : Config L, duchiWeight a b τ ξ := by
  rw [duchiPartitionFun]

/-- Normalized Duchi–Schaeffer probability measure on `Config L × Config L`. -/
noncomputable def duchiProb (a b : ℝ) {L : ℕ} (τ ξ : Config L) : ℝ :=
  duchiWeight a b τ ξ / duchiPartitionFun a b L

/-- Definitional expansion of `duchiProb`. -/
theorem duchiProb_def (a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    duchiProb a b τ ξ = duchiWeight a b τ ξ / duchiPartitionFun a b L := by
  rw [duchiProb]

/-- Nonnegativity of `duchiWeight a b τ ξ` for `a, b ≥ 0`. -/
theorem duchiWeight_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {L : ℕ} (τ ξ : Config L) :
    0 ≤ duchiWeight a b τ ξ := by
  rw [duchiWeight_def]
  split_ifs
  · exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  · exact le_rfl

/-- Strict positivity of `duchiPartitionFun a b L` for `a, b ≥ 0`. -/
theorem duchiPartitionFun_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (L : ℕ) :
    0 < duchiPartitionFun a b L := by
  rw [duchiPartitionFun_def]
  let τ₀ : Config L := fun _ ↦ false
  have hM : IsMotzkinTwoLayer τ₀ τ₀ :=
    ⟨fun k ↦ by rw [rwPath_eq_zero_of_eq], rwPath_eq_zero_of_eq τ₀ (Fin.last L)⟩
  have hpos : 0 < duchiWeight a b τ₀ τ₀ := by
    rw [duchiWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hM h)]
    exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
  have hle : duchiWeight a b τ₀ τ₀ ≤ ∑ τ : Config L, ∑ ξ : Config L, duchiWeight a b τ ξ := by
    refine le_trans ?_ (Finset.single_le_sum (fun τ _ ↦ Finset.sum_nonneg fun ξ _ ↦
      duchiWeight_nonneg ha hb τ ξ) (Finset.mem_univ τ₀))
    exact Finset.single_le_sum (fun ξ _ ↦ duchiWeight_nonneg ha hb τ₀ ξ) (Finset.mem_univ τ₀)
  exact lt_of_lt_of_le hpos hle

/-- `duchiProb a b` is a probability distribution on `Config L × Config L` for `a, b ≥ 0`. -/
theorem duchiProb_isProbDist {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (L : ℕ) :
    ProbabilityTheory.IsProbDist (fun p : Config L × Config L ↦ duchiProb a b p.1 p.2) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun p ↦ div_nonneg (duchiWeight_nonneg ha hb p.1 p.2)
    (duchiPartitionFun_pos ha hb L).le, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [duchiProb_def, ← Finset.sum_div, ← duchiPartitionFun_def]
  exact div_self (duchiPartitionFun_pos ha hb L).ne'

/-- At `a = b = 0`, `duchiWeight 0 0` is the indicator of `IsMotzkinTwoLayer`. -/
theorem duchiWeight_zero_zero {L : ℕ} (τ ξ : Config L) :
    duchiWeight 0 0 τ ξ = if IsMotzkinTwoLayer τ ξ then 1 else 0 := by
  rw [duchiWeight_def]
  split_ifs <;> simp

/-- At `a = b = q = 0`, `duchiProb 0 0` and `twoLayerProb 0 0 0` are the exact same uniform
probability measure on `{p : Config L × Config L // IsMotzkinTwoLayer p.1 p.2}`
(`main.tex:702, 820`). -/
theorem duchiProb_zero_zero_eq_twoLayerProb {L : ℕ} (τ ξ : Config L) :
    duchiProb 0 0 τ ξ = twoLayerProb 0 0 0 τ ξ := by
  have hZ : duchiPartitionFun 0 0 L =
      (Fintype.card {p : Config L × Config L // IsMotzkinTwoLayer p.1 p.2} : ℝ) := by
    rw [duchiPartitionFun_def,
      ← Fintype.sum_prod_type (f := fun p : Config L × Config L ↦ duchiWeight 0 0 p.1 p.2)]
    simp_rw [duchiWeight_zero_zero, Finset.sum_boole, Fintype.card_subtype]
  rw [duchiProb_def, duchiWeight_zero_zero, hZ, twoLayerProb_zero_zero_q_zero]
  split_ifs <;> simp [div_eq_mul_inv]

private lemma duchiWeight_cons_false_true (a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    duchiWeight a b (Fin.cons false τ) (Fin.cons true ξ) = 0 := by
  rw [duchiWeight_def]
  refine ite_eq_right_iff.mpr fun hM ↦ ?_
  have h1 := hM.1 1
  rw [show (1 : Fin (L + 2)) = (0 : Fin (L + 1)).succ from rfl,
    rwPath_cons_succ, rwPath_zero, bitInt_false, bitInt_true] at h1
  omega

private lemma duchiWeight_cons_false (a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    duchiWeight a b (Fin.cons false τ) (Fin.cons false ξ) = (1 + a) * duchiWeight a b τ ξ := by
  have hM : IsMotzkinTwoLayer (Fin.cons false τ) (Fin.cons false ξ) ↔
      IsMotzkinTwoLayer τ ξ := by
    rw [isMotzkinTwoLayer_iff, isMotzkinTwoLayer_iff, ← Fin.succ_last, rwPath_cons_succ,
      bitInt_false, sub_self, zero_add]
    refine and_congr ?_ Iff.rfl
    rw [Fin.forall_fin_succ, rwPath_zero]
    simp_rw [rwPath_cons_succ, bitInt_false, sub_self, zero_add]
    exact and_iff_right le_rfl
  by_cases h : IsMotzkinTwoLayer τ ξ
  · have h' : IsMotzkinTwoLayer (Fin.cons false τ) (Fin.cons false ξ) := hM.mpr h
    have hW0 : ¬ isDuchiW (Fin.cons false τ) (Fin.cons false ξ) 0 := by simp [isDuchiW_iff]
    have hW : ∀ j : Fin L, isDuchiW (Fin.cons false τ) (Fin.cons false ξ) j.succ ↔
        isDuchiW τ ξ j := fun j ↦ by
      rw [isDuchiW_iff, isDuchiW_iff, Fin.cons_succ, ← Fin.succ_castSucc j,
        rwPath_cons_succ, rwPath_cons_succ, bitInt_false, sub_self, zero_add, zero_add]
    have hB0 : isDuchiB (Fin.cons false τ) (Fin.cons false ξ) 0 := by
      simp [isDuchiB_iff, rwPath_zero]
    have hB : ∀ j : Fin L, isDuchiB (Fin.cons false τ) (Fin.cons false ξ) j.succ ↔
        isDuchiB τ ξ j := fun j ↦ by
      rw [isDuchiB_iff, isDuchiB_iff, Fin.cons_succ, ← Fin.succ_castSucc j,
        rwPath_cons_succ, bitInt_false, sub_self, zero_add]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      rw [Fin.forall_fin_succ]
      refine ⟨fun H i hi ↦ mt (hW i).mpr (H.2 i (Fin.succ_lt_succ_iff.mpr hi)), fun H ↦ ?_⟩
      exact ⟨fun _ ↦ hW0, fun i hi ↦ mt (hW i).mp (H i (Fin.succ_lt_succ_iff.mp hi))⟩
    have hcW : duchiCountW (Fin.cons false τ) (Fin.cons false ξ) = duchiCountW τ ξ := by
      rw [duchiCountW_def, duchiCountW_def, Finset.card_filter, Finset.card_filter,
        Fin.sum_univ_succ]
      simp only [hW0, hW, ↓reduceIte, zero_add]
    have hcB : duchiCountB (Fin.cons false τ) (Fin.cons false ξ) = duchiCountB τ ξ + 1 := by
      rw [duchiCountB_def, duchiCountB_def, Finset.card_filter, Finset.card_filter,
        Fin.sum_univ_succ]
      simp only [hB0, hB, ↓reduceIte, add_comm]
    rw [duchiWeight_def, duchiWeight_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), hcB, hcW, pow_succ']
    ring
  · rw [duchiWeight_def, duchiWeight_def,
      ite_eq_right_iff.mpr (fun hn ↦ absurd (hM.mp hn) h),
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn h), mul_zero]

private lemma duchiWeight_snoc_true_false (a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    duchiWeight a b (Fin.snoc τ true) (Fin.snoc ξ false) = 0 := by
  rw [duchiWeight_def]
  refine ite_eq_right_iff.mpr fun hM ↦ ?_
  have h1 := hM.1 (Fin.last L).castSucc
  have h2 := hM.2
  rw [rwPath_snoc_castSucc] at h1
  rw [rwPath_snoc_last, bitInt_true, bitInt_false] at h2
  omega

private lemma duchiWeight_snoc_true (a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    duchiWeight a b (Fin.snoc τ true) (Fin.snoc ξ true) = (1 + b) * duchiWeight a b τ ξ := by
  have hM : IsMotzkinTwoLayer (Fin.snoc τ true) (Fin.snoc ξ true) ↔ IsMotzkinTwoLayer τ ξ := by
    rw [isMotzkinTwoLayer_iff, isMotzkinTwoLayer_iff, rwPath_snoc_last, bitInt_true, sub_self,
      add_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun k ↦ by simpa [rwPath_snoc_castSucc] using h1 k.castSucc, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Fin.lastCases ?_ (fun k ↦ ?_), h2⟩
      · rw [rwPath_snoc_last, bitInt_true, sub_self, add_zero, h2]
      · rw [rwPath_snoc_castSucc]; exact h1 k
  by_cases h : IsMotzkinTwoLayer τ ξ
  · have h' : IsMotzkinTwoLayer (Fin.snoc τ true) (Fin.snoc ξ true) := hM.mpr h
    have hWl : isDuchiW (Fin.snoc τ true) (Fin.snoc ξ true) (Fin.last L) := by
      simp only [isDuchiW_iff, Fin.snoc_last, Fin.succ_last, rwPath_snoc_castSucc,
        rwPath_snoc_last, bitInt_true, sub_self, add_zero, h.2, and_self]
    have hW : ∀ j : Fin L, isDuchiW (Fin.snoc τ true) (Fin.snoc ξ true) j.castSucc ↔
        isDuchiW τ ξ j := fun j ↦ by
      simp only [isDuchiW_iff, Fin.snoc_castSucc, Fin.succ_castSucc, rwPath_snoc_castSucc]
    have hBl : ¬ isDuchiB (Fin.snoc τ true) (Fin.snoc ξ true) (Fin.last L) := by
      simp [isDuchiB_iff]
    have hB : ∀ j : Fin L, isDuchiB (Fin.snoc τ true) (Fin.snoc ξ true) j.castSucc ↔
        isDuchiB τ ξ j := fun j ↦ by
      rw [isDuchiB_iff, isDuchiB_iff, Fin.snoc_castSucc, rwPath_snoc_castSucc]
      refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H i hi ↦ ?_, fun H i hi ↦ ?_⟩)
      · exact mt (hW i).mpr (H i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hi))
      · induction i using Fin.lastCases with
        | last => exact absurd (Fin.castSucc_lt_last j) (not_lt.mpr hi.le)
        | cast k => exact mt (hW k).mp (H k (Fin.castSucc_lt_castSucc_iff.mp hi))
    have hcW : duchiCountW (Fin.snoc τ true) (Fin.snoc ξ true) = duchiCountW τ ξ + 1 := by
      rw [duchiCountW_def, duchiCountW_def, Finset.card_filter, Finset.card_filter,
        Fin.sum_univ_castSucc]
      simp only [hW, hWl, ↓reduceIte]
    have hcB : duchiCountB (Fin.snoc τ true) (Fin.snoc ξ true) = duchiCountB τ ξ := by
      rw [duchiCountB_def, duchiCountB_def, Finset.card_filter, Finset.card_filter,
        Fin.sum_univ_castSucc]
      simp only [hB, hBl, ↓reduceIte, add_zero]
    rw [duchiWeight_def, duchiWeight_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), hcB, hcW, pow_succ']
    ring
  · rw [duchiWeight_def, duchiWeight_def,
      ite_eq_right_iff.mpr (fun hn ↦ absurd (hM.mp hn) h),
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn h), mul_zero]

private lemma strictMono_succAbove {n : ℕ} (p : Fin (n + 1)) : StrictMono p.succAbove := by
  intro a b hab
  by_cases ha : a.castSucc < p <;> by_cases hb : b.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ ha, Fin.succAbove_of_castSucc_lt _ _ hb]
    exact Fin.castSucc_lt_castSucc_iff.mpr hab
  · rw [Fin.succAbove_of_castSucc_lt _ _ ha, Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp hb)]
    exact Fin.castSucc_lt_succ_iff.mpr hab.le
  · exact absurd (hb.trans_le (Fin.not_lt.mp ha))
      (not_lt.mpr (Fin.castSucc_lt_castSucc_iff.mpr hab).le)
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp ha),
      Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp hb)]
    exact Fin.succ_lt_succ_iff.mpr hab

private lemma card_filter_eq_of_succAbove {n : ℕ} (p : Fin (n + 1)) (P : Fin (n + 1) → Prop)
    [DecidablePred P] (Q : Fin n → Prop) [DecidablePred Q]
    (hp : ¬ P p) (hPQ : ∀ i, P (p.succAbove i) ↔ Q i) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  symm
  refine Finset.card_bij (fun i _ ↦ p.succAbove i)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                   exact (hPQ i).mpr hi)
    (fun _ _ _ _ hab ↦ Fin.succAbove_right_injective hab) (fun k hk ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hne : k ≠ p := fun heq ↦ hp (heq ▸ hk)
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hPQ i).mp hk⟩, rfl⟩

private lemma duchiWeight_bulk_pointwise (a b : ℝ) {L₁ L₂ : ℕ} (ξ' ξ'' : Bool)
    (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂) :
    duchiWeight a b (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) =
      duchiWeight a b (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂)) := by
  let τL := Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂))
  let ξL := Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))
  let τR := Fin.append τ₁ (Fin.cons (!ξ'') τ₂)
  let ξR := Fin.append ξ₁ (Fin.cons ξ' ξ₂)
  let p : Fin (L₁ + (L₂ + 2)) := ⟨L₁ + 1, by omega⟩
  let q : Fin (L₁ + (L₂ + 2) + 1) := p.castSucc
  have hrw : ∀ k : Fin (L₁ + (L₂ + 1) + 1), rwPath τL ξL (q.succAbove k) = rwPath τR ξR k := by
    intro k
    by_cases hk : k.1 ≤ L₁
    · rw [Fin.succAbove_of_castSucc_lt q k (Fin.lt_def.mpr (by dsimp [q, p]; omega))]
      exact (rwPath_append_castLE τ₁ ξ₁ _ _ ⟨k.1, Nat.lt_succ_of_le hk⟩).trans
        (rwPath_append_castLE τ₁ ξ₁ _ _ ⟨k.1, Nat.lt_succ_of_le hk⟩).symm
    · rw [Fin.succAbove_of_le_castSucc q k (Fin.le_def.mpr (by dsimp [q, p]; omega))]
      have hL := rwPath_append_natAdd τ₁ ξ₁ (Fin.cons true (Fin.cons false τ₂))
        (Fin.cons ξ' (Fin.cons ξ'' ξ₂)) ⟨k.1 + 1 - L₁, by omega⟩
      have hR := rwPath_append_natAdd τ₁ ξ₁ (Fin.cons (!ξ'') τ₂) (Fin.cons ξ' ξ₂)
        ⟨k.1 - L₁, by omega⟩
      rw [show (⟨L₁ + (k.1 + 1 - L₁), by omega⟩ : Fin (L₁ + (L₂ + 2) + 1)) = k.succ from
        Fin.ext (by dsimp; omega)] at hL
      rw [show (⟨L₁ + (k.1 - L₁), by omega⟩ : Fin (L₁ + (L₂ + 1) + 1)) = k from
        Fin.ext (by dsimp; omega)] at hR
      dsimp only [τL, ξL, τR, ξR]
      rw [hL, hR, show (⟨k.1 + 1 - L₁, by omega⟩ : Fin (L₂ + 3)) =
          (⟨k.1 - L₁ - 1, by omega⟩ : Fin (L₂ + 1)).succ.succ from Fin.ext (by dsimp; omega),
        show (⟨k.1 - L₁, by omega⟩ : Fin (L₂ + 2)) =
          (⟨k.1 - L₁ - 1, by omega⟩ : Fin (L₂ + 1)).succ from Fin.ext (by dsimp; omega),
        rwPath_cons_succ, rwPath_cons_succ, rwPath_cons_succ]
      have hbit : (bitInt true - bitInt ξ') + (bitInt false - bitInt ξ'') =
          bitInt (!ξ'') - bitInt ξ' := by cases ξ' <;> cases ξ'' <;> simp
      linarith
  have hmid : rwPath τL ξL q = rwPath τ₁ ξ₁ (Fin.last L₁) + (1 - bitInt ξ') := by
    have h := rwPath_append_natAdd τ₁ ξ₁ (Fin.cons true (Fin.cons false τ₂))
      (Fin.cons ξ' (Fin.cons ξ'' ξ₂)) (1 : Fin (L₂ + 3))
    change rwPath τL ξL q = _ at h
    rw [h, show (1 : Fin (L₂ + 3)) = (0 : Fin (L₂ + 2)).succ from rfl,
      rwPath_cons_succ, rwPath_zero, bitInt_true, add_zero]
  have hM : IsMotzkinTwoLayer τL ξL ↔ IsMotzkinTwoLayer τR ξR := by
    have hlast : Fin.last (L₁ + (L₂ + 2)) = q.succAbove (Fin.last (L₁ + (L₂ + 1))) :=
      (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last p)).symm
    rw [isMotzkinTwoLayer_iff, isMotzkinTwoLayer_iff, hlast, hrw]
    refine and_congr ⟨fun h1 k ↦ hrw k ▸ h1 (q.succAbove k), fun h1 j ↦ ?_⟩ Iff.rfl
    by_cases hj : j = q
    · subst hj; rw [hmid]
      have hL1 := h1 (Fin.castLE (by omega) (Fin.last L₁))
      rw [rwPath_append_castLE] at hL1
      have hξ' : 0 ≤ 1 - bitInt ξ' := by cases ξ' <;> simp
      omega
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [hrw]; exact h1 k
  by_cases h : IsMotzkinTwoLayer τR ξR
  · have hL : IsMotzkinTwoLayer τL ξL := hM.mpr h
    have hξ_shift : ∀ i : Fin (L₁ + (L₂ + 1)), ξL (p.succAbove i) = ξR i := fun i ↦ by
      rcases lt_trichotomy i.1 L₁ with hi | hi | hi
      · rw [Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.mpr (by dsimp [p]; omega)),
          show i.castSucc = Fin.castAdd (L₂ + 2) ⟨i.1, hi⟩ from Fin.ext rfl]
        conv_rhs => rw [show i = Fin.castAdd (L₂ + 1) ⟨i.1, hi⟩ from Fin.ext rfl]
        dsimp only [ξL, ξR]; rw [Fin.append_left, Fin.append_left]
      · rw [Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.mpr (by dsimp [p]; omega)),
          show i.castSucc = Fin.natAdd L₁ (0 : Fin (L₂ + 2)) from Fin.ext (by simp [hi])]
        conv_rhs => rw [show i = Fin.natAdd L₁ (0 : Fin (L₂ + 1)) from Fin.ext (by simp [hi])]
        dsimp only [ξL, ξR]; rw [Fin.append_right, Fin.append_right]; rfl
      · let r : Fin L₂ := ⟨i.1 - L₁ - 1, by omega⟩
        rw [Fin.succAbove_of_le_castSucc p i (Fin.le_def.mpr (by dsimp [p]; omega)),
          show i.succ = Fin.natAdd L₁ r.succ.succ from Fin.ext (by simp [r]; omega)]
        conv_rhs => rw [show i = Fin.natAdd L₁ r.succ from Fin.ext (by simp [r]; omega)]
        dsimp only [ξL, ξR]; rw [Fin.append_right, Fin.append_right]; rfl
    have hcast_eq : ∀ i : Fin (L₁ + (L₂ + 1)),
        rwPath τL ξL (p.succAbove i).castSucc = rwPath τR ξR i.castSucc := fun i ↦ by
      rw [← Fin.castSucc_succAbove_castSucc, hrw]
    have hW_mid : ¬ isDuchiW τL ξL p := fun hW ↦ by
      have hτ := tau_eq_true_of_isDuchiW hW
      rw [show p = Fin.natAdd L₁ (0 : Fin (L₂ + 1)).succ from Fin.ext (by simp [p])] at hτ
      simp [τL, Fin.append_right] at hτ
    have hW_shift : ∀ i : Fin (L₁ + (L₂ + 1)),
        isDuchiW τL ξL (p.succAbove i) ↔ isDuchiW τR ξR i := fun i ↦ by
      rw [isDuchiW_iff, isDuchiW_iff, hcast_eq i, hξ_shift i]
      refine and_congr_right fun h0 ↦ ?_
      rcases lt_trichotomy i.1 L₁ with hi | hi | hi
      · rw [show (p.succAbove i).succ = q.succAbove i.succ from by
          rw [Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.mpr (by dsimp [p]; omega)),
            Fin.succAbove_of_castSucc_lt q i.succ (Fin.lt_def.mpr (by dsimp [q, p]; omega))]; rfl,
          hrw]
      · have hL1_0 : rwPath τ₁ ξ₁ (Fin.last L₁) = 0 := by
          have hc := rwPath_append_castLE τ₁ ξ₁ (Fin.cons (!ξ'') τ₂) (Fin.cons ξ' ξ₂)
            (Fin.last L₁)
          change rwPath τR ξR ⟨L₁, by omega⟩ = _ at hc
          rwa [show i.castSucc = ⟨L₁, by omega⟩ from Fin.ext (by simp [hi]), hc] at h0
        have hsL : (p.succAbove i).succ = q := by
          rw [Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.mpr (by dsimp [p]; omega))]
          exact Fin.ext (by simp [q, p, hi])
        have hR : rwPath τR ξR i.succ = rwPath τ₁ ξ₁ (Fin.last L₁) +
            (bitInt (!ξ'') - bitInt ξ') := by
          have ha := rwPath_append_natAdd τ₁ ξ₁ (Fin.cons (!ξ'') τ₂) (Fin.cons ξ' ξ₂)
            (1 : Fin (L₂ + 2))
          change rwPath τR ξR ⟨L₁ + 1, by omega⟩ = _ at ha
          rw [show i.succ = ⟨L₁ + 1, by omega⟩ from Fin.ext (by simp [hi]), ha,
            show (1 : Fin (L₂ + 2)) = (0 : Fin (L₂ + 1)).succ from rfl,
            rwPath_cons_succ, rwPath_zero, add_zero]
        have hξi : ξR i = ξ' := by
          rw [show i = Fin.natAdd L₁ (0 : Fin (L₂ + 1)) from Fin.ext (by simp [hi])]
          dsimp only [ξR]; rw [Fin.append_right]; rfl
        rw [hsL, hmid, hR, hL1_0, hξi]
        cases ξ'
        · simp
        · cases ξ''
          · simp
          · have hneg := h.1 ⟨L₁ + 1, by omega⟩
            rw [show (⟨L₁ + 1, by omega⟩ : Fin (L₁ + (L₂ + 1) + 1)) = i.succ from
              Fin.ext (by simp [hi]), hR, hL1_0] at hneg
            simp at hneg
      · rw [show (p.succAbove i).succ = q.succAbove i.succ from by
          rw [Fin.succAbove_of_le_castSucc p i (Fin.le_def.mpr (by dsimp [p]; omega)),
            Fin.succAbove_of_le_castSucc q i.succ (Fin.le_def.mpr (by dsimp [q, p]; omega))], hrw]
    have hB_mid : ¬ isDuchiB τL ξL p := by
      rw [isDuchiB_iff]
      rintro ⟨h1, hξ, hno⟩
      change rwPath τL ξL q = 0 at h1
      rw [hmid] at h1
      have hL1_nn := h.1 (Fin.castLE (by omega) (Fin.last L₁))
      rw [rwPath_append_castLE] at hL1_nn
      have hξ'_nn : 0 ≤ 1 - bitInt ξ' := by cases ξ' <;> simp
      have hL1_0 : rwPath τ₁ ξ₁ (Fin.last L₁) = 0 := by omega
      have hξ'_true : ξ' = true := by cases ξ' <;> simp_all
      have hξ''_false : ξ'' = false := by
        rw [show p = Fin.natAdd L₁ (0 : Fin (L₂ + 1)).succ from Fin.ext (by simp [p])] at hξ
        simpa [ξL, Fin.append_right] using hξ
      let i₀ : Fin (L₁ + (L₂ + 1)) := ⟨L₁, by omega⟩
      have hW0 : isDuchiW τL ξL (p.succAbove i₀) := by
        rw [hW_shift, isDuchiW_iff]
        refine ⟨?_, ?_, ?_⟩
        · have hc := rwPath_append_castLE τ₁ ξ₁ (Fin.cons (!ξ'') τ₂) (Fin.cons ξ' ξ₂)
            (Fin.last L₁)
          change rwPath τR ξR i₀.castSucc = _ at hc; rw [hc, hL1_0]
        · have ha := rwPath_append_natAdd τ₁ ξ₁ (Fin.cons (!ξ'') τ₂) (Fin.cons ξ' ξ₂)
            (1 : Fin (L₂ + 2))
          change rwPath τR ξR i₀.succ = _ at ha
          rw [ha, show (1 : Fin (L₂ + 2)) = (0 : Fin (L₂ + 1)).succ from rfl,
            rwPath_cons_succ, rwPath_zero, hL1_0, hξ'_true, hξ''_false]
          simp
        · rw [show i₀ = Fin.natAdd L₁ (0 : Fin (L₂ + 1)) from Fin.ext (by simp [i₀])]
          simpa [ξR, Fin.append_right] using hξ'_true
      exact hno _ ((Fin.succAbove_lt_iff p i₀).mpr (Fin.lt_def.mpr (by dsimp [p, i₀]; omega))) hW0
    have hB_shift : ∀ i : Fin (L₁ + (L₂ + 1)),
        isDuchiB τL ξL (p.succAbove i) ↔ isDuchiB τR ξR i := fun i ↦ by
      rw [isDuchiB_iff, isDuchiB_iff, hcast_eq i, hξ_shift i]
      refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H k hk ↦ ?_, fun H k hk hWk ↦ ?_⟩)
      · exact mt (hW_shift k).mpr (H _ (strictMono_succAbove p hk))
      · by_cases hkp : k = p
        · exact hW_mid (hkp ▸ hWk)
        · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkp
          exact H k' ((strictMono_succAbove p).lt_iff_lt.mp hk) ((hW_shift k').mp hWk)
    have hcW : duchiCountW τL ξL = duchiCountW τR ξR := by
      rw [duchiCountW_def, duchiCountW_def]
      exact card_filter_eq_of_succAbove p _ _ hW_mid hW_shift
    have hcB : duchiCountB τL ξL = duchiCountB τR ξR := by
      rw [duchiCountB_def, duchiCountB_def]
      exact card_filter_eq_of_succAbove p _ _ hB_mid hB_shift
    rw [duchiWeight_def, duchiWeight_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hL hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), hcB, hcW]
  · rw [duchiWeight_def, duchiWeight_def,
      ite_eq_right_iff.mpr (fun hn ↦ absurd (hM.mp hn) h),
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]

/-- The Duchi–Schaeffer / Bertini weight rule `\eqref{P-Duchi}` (`main.tex:712-719`) solves the
TASEP (`q = 0`) basic weight equations `IsBasicWeightSolution 0 a b` for all `L : ℕ` and
`a, b : ℝ`. -/
theorem sum_duchiWeight_isBasicWeightSolution (a b : ℝ) :
    IsBasicWeightSolution 0 a b (fun L τ ↦ ∑ ξ : Config L, duchiWeight a b τ ξ) := by
  rw [isBasicWeightSolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    rw [Finset.sum_eq_single (Fin.elim0 : Config 0)
      (fun ξ _ hne ↦ absurd (Subsingleton.elim ξ Fin.elim0) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h), duchiWeight_def]
    have hM : IsMotzkinTwoLayer τ (Fin.elim0 : Config 0) :=
      ⟨fun k ↦ by rw [Fin.eq_zero k, rwPath_zero], by rw [Fin.eq_zero (Fin.last 0), rwPath_zero]⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hM hn)]
    simp [duchiCountB_def, duchiCountW_def]
  · intro L τ
    rw [zero_mul, zero_mul, sub_zero,
      ← Fintype.sum_equiv (configConsEquiv L)
        (fun p ↦ duchiWeight a b (Fin.cons false τ) (configConsEquiv L p)) _ (fun _ ↦ rfl)]
    simp only [configConsEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool,
      duchiWeight_cons_false_true, duchiWeight_cons_false, Finset.sum_const_zero, zero_add,
      ← Finset.mul_sum]
  · intro L τ
    rw [zero_mul, zero_mul, sub_zero,
      ← Fintype.sum_equiv (configSnocEquiv L)
        (fun p ↦ duchiWeight a b (Fin.snoc τ true) (configSnocEquiv L p)) _ (fun _ ↦ rfl)]
    simp only [configSnocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Config L)))]
    simp only [Fintype.sum_bool, duchiWeight_snoc_true, duchiWeight_snoc_true_false,
      Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  · intro L₁ L₂ τ₁ τ₂
    rw [zero_mul, sub_zero,
      ← Fintype.sum_equiv (configBulkEquiv L₁ L₂)
        (fun p ↦ duchiWeight a b
          (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂))) (configBulkEquiv L₁ L₂ p)) _
        (fun _ ↦ rfl),
      ← Fintype.sum_equiv (configBulkRhsEquiv L₁ L₂)
        (fun p ↦ duchiWeight a b
          (Fin.append τ₁ (Fin.cons false τ₂)) (configBulkRhsEquiv L₁ L₂ p)) _
        (fun _ ↦ rfl),
      ← Fintype.sum_equiv (configBulkRhsEquiv L₁ L₂)
        (fun p ↦ duchiWeight a b
          (Fin.append τ₁ (Fin.cons true τ₂)) (configBulkRhsEquiv L₁ L₂ p)) _
        (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, configBulkEquiv_apply, configBulkRhsEquiv_apply]
    rw [Finset.sum_congr rfl fun ξ₁ _ ↦ Finset.sum_congr rfl fun ξ' _ ↦
        Finset.sum_congr rfl fun ξ'' _ ↦ Finset.sum_congr rfl fun ξ₂ _ ↦
          duchiWeight_bulk_pointwise a b ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]
    ring

/-- The top-layer marginal of `duchiProb a b` equals the stationary distribution of open TASEP
(`q = 0`) for every system size `L : ℕ` and `a, b ≥ 0`. -/
theorem duchiProb_eq_openASEPStationary_tasep (L : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (τ : Config L) :
    ∑ ξ : Config L, duchiProb a b τ ξ =
      openASEPStationary L 0 (1 + a)⁻¹ (1 + b)⁻¹ 0 0 τ := by
  have ha1 : 1 + a ≠ 0 := by linarith
  have hb1 : 1 + b ≠ 0 := by linarith
  have hα : 0 < (1 + a)⁻¹ := inv_pos.mpr (by linarith)
  have hβ : 0 < (1 + b)⁻¹ := inv_pos.mpr (by linarith)
  have hvec := vecMul_openASEPGenerator_eq_zero_of_isBasicWeight ha1 hb1
    (sum_duchiWeight_isBasicWeightSolution a b) L
  simp only [zero_mul] at hvec
  have hZ : duchiPartitionFun a b L ≠ 0 := (duchiPartitionFun_pos ha hb L).ne'
  have hsum : ∑ σ : Config L, ∑ ξ : Config L, duchiWeight a b σ ξ ≠ 0 := by
    rwa [← duchiPartitionFun_def]
  have hstat := openASEPStationary_eq_div_of_vecMul_eq_zero L le_rfl hα hβ le_rfl le_rfl hvec
    hsum τ
  rw [hstat, ← duchiPartitionFun_def]
  simp_rw [duchiProb_def, Finset.sum_div]

/-- Explicit `L = 1` TASEP check for `\eqref{P-Duchi}`:
`\sum_\xi \mathcal{Q}((0)/\xi) = 1 + a` and `\sum_\xi \mathcal{Q}((1)/\xi) = 1 + b`. -/
theorem sum_duchiWeight_finOne (a b : ℝ) (τ : Config 1) :
    ∑ ξ : Config 1, duchiWeight a b τ ξ = if τ 0 then 1 + b else 1 + a := by
  have hsol := isBasicWeightSolution_iff.mp (sum_duchiWeight_isBasicWeightSolution a b)
  have h00 := hsol.1 Fin.elim0
  have h0 : τ = Fin.cons (τ 0) (Fin.elim0 : Config 0) := by ext j; rw [Fin.eq_zero j]; rfl
  cases hτ0 : τ 0
  · have hτ : τ = Fin.cons false Fin.elim0 := by rw [h0, hτ0]
    have hl := hsol.2.1 0 Fin.elim0
    rw [zero_mul, zero_mul, sub_zero, h00, mul_one] at hl
    simpa [hτ] using hl
  · have hτ : τ = Fin.cons true Fin.elim0 := by rw [h0, hτ0]
    have hr := hsol.2.2.1 0 Fin.elim0
    have hsnoc : Fin.snoc (Fin.elim0 : Config 0) true = (Fin.cons true Fin.elim0 : Config 1) := by
      ext j; rw [Fin.eq_zero j]; rfl
    rw [zero_mul, zero_mul, sub_zero, h00, mul_one, hsnoc] at hr
    simpa [hτ] using hr

/-- Explicit `L = 2` TASEP check for `\eqref{P-Duchi}` matching `phiSol 0 a b 2 τ` on all four
configurations in `\Omega_2`. -/
theorem sum_duchiWeight_finTwo (a b : ℝ) (τ : Config 2) :
    ∑ ξ : Config 2, duchiWeight a b τ ξ =
      if τ 0 = false then (1 + a) * (if τ 1 then 1 + b else 1 + a)
      else if τ 1 = true then (1 + b) ^ 2
      else (1 + a) + (1 + b) := by
  have hsol := isBasicWeightSolution_iff.mp (sum_duchiWeight_isBasicWeightSolution a b)
  have h1f := sum_duchiWeight_finOne a b (Fin.cons false Fin.elim0)
  have h1t := sum_duchiWeight_finOne a b (Fin.cons true Fin.elim0)
  simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte] at h1f h1t
  have h0 : τ = Fin.cons (τ 0) (Fin.cons (τ 1) Fin.elim0) := by ext j; fin_cases j <;> rfl
  cases hτ0 : τ 0 <;> cases hτ1 : τ 1
  · have hτ : τ = Fin.cons false (Fin.cons false Fin.elim0) := by rw [h0, hτ0, hτ1]
    have hl := hsol.2.1 1 (Fin.cons false Fin.elim0)
    rw [zero_mul, zero_mul, sub_zero, h1f] at hl; simpa [hτ] using hl
  · have hτ : τ = Fin.cons false (Fin.cons true Fin.elim0) := by rw [h0, hτ0, hτ1]
    have hl := hsol.2.1 1 (Fin.cons true Fin.elim0)
    rw [zero_mul, zero_mul, sub_zero, h1t] at hl; simpa [hτ] using hl
  · have hτ : τ = Fin.cons true (Fin.cons false Fin.elim0) := by rw [h0, hτ0, hτ1]
    have hb := hsol.2.2.2 0 0 Fin.elim0 Fin.elim0
    have haL : Fin.append (Fin.elim0 : Config 0) (Fin.cons true (Fin.cons false Fin.elim0)) =
        (Fin.cons true (Fin.cons false Fin.elim0) : Config 2) := by ext j; fin_cases j <;> rfl
    have haF : Fin.append (Fin.elim0 : Config 0) (Fin.cons false Fin.elim0) =
        (Fin.cons false Fin.elim0 : Config 1) := by ext j; rw [Fin.eq_zero j]; rfl
    have haT : Fin.append (Fin.elim0 : Config 0) (Fin.cons true Fin.elim0) =
        (Fin.cons true Fin.elim0 : Config 1) := by ext j; rw [Fin.eq_zero j]; rfl
    rw [zero_mul, sub_zero, haL, haF, haT, h1f, h1t] at hb; simpa [hτ] using hb
  · have hτ : τ = Fin.cons true (Fin.cons true Fin.elim0) := by rw [h0, hτ0, hτ1]
    have hr := hsol.2.2.1 1 (Fin.cons true Fin.elim0)
    have hsnoc : Fin.snoc (Fin.cons true (Fin.elim0 : Config 0)) true =
        (Fin.cons true (Fin.cons true Fin.elim0) : Config 2) := by ext j; fin_cases j <;> rfl
    rw [zero_mul, zero_mul, sub_zero, hsnoc, h1t] at hr; simpa [hτ, sq] using hr

/-- Top-layer configuration in Figure `\ref{Fig:2L}` (`main.tex:813`). -/
def tauFig2L : Config 10 :=
  ![true, false, true, true, false, false, true, false, false, false]

/-- Bottom-layer configuration in Figure `\ref{Fig:2L}` (`main.tex:813`). -/
def xiFig2L : Config 10 :=
  ![true, false, false, false, true, true, false, true, false, false]

/-- Random walk path `\gamma(\tau, \xi)` for Figure `\ref{Fig:2L}` (`main.tex:813`). -/
theorem rwPath_fig2L : rwPath tauFig2L xiFig2L = ![0, 0, 0, 1, 2, 1, 0, 1, 0, 0, 0] := by
  ext k
  rw [rwPath_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, tauFig2L, xiFig2L, bitInt_def]
  fin_cases k <;> decide

/-- The Figure `\ref{Fig:2L}` pair lies in `\mathcal{C}` (`IsMotzkinTwoLayer`). -/
theorem isMotzkinTwoLayer_fig2L : IsMotzkinTwoLayer tauFig2L xiFig2L := by
  rw [isMotzkinTwoLayer_iff, rwPath_fig2L]
  refine ⟨fun k ↦ by fin_cases k <;> decide, rfl⟩

private lemma rwPathMin_fig2L : rwPathMin (rwPath tauFig2L xiFig2L) = 0 := by
  refine le_antisymm (rwPathMin_nonpos _ _) ?_
  rw [rwPathMin_def]
  exact Finset.le_inf' _ _ fun k _ ↦ isMotzkinTwoLayer_fig2L.1 k

/-- Induced composition `\sigma(\gamma) = (7, 3, 1)` for Figure `\ref{Fig:2L}`
(`main.tex:813`). -/
theorem twoLayerComposition_fig2L :
    (twoLayerComposition tauFig2L xiFig2L).blocks = [7, 3, 1] := by
  have hmax : rwPathMax (rwPath tauFig2L xiFig2L) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [rwPathMax_def]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      rw [rwPath_fig2L]
      fin_cases k <;> decide
    · rw [rwPathMax_def]
      have h4 : (2 : ℤ) = rwPath tauFig2L xiFig2L 4 := by rw [rwPath_fig2L]; decide
      exact h4.trans_le (Finset.le_sup' _ (Finset.mem_univ 4))
  rw [twoLayerComposition_blocks, pathBlocks_def, rwPathMin_fig2L, hmax]
  have h3 : ((2 : ℤ) - 0).toNat + 1 = 3 := rfl
  rw [h3, List.range_succ, List.range_succ, List.range_succ, List.range_zero]
  simp only [List.nil_append, List.cons_append, zero_add, heightCount_def, rwPath_fig2L]
  decide

/-- At `q = 0`, `twoLayerWeight 0 a b tauFig2L xiFig2L = 1` (`main.tex:814-817`). -/
theorem twoLayerWeight_fig2L (a b : ℝ) : twoLayerWeight 0 a b tauFig2L xiFig2L = 1 := by
  rw [twoLayerWeight_def, wPoly_q_zero, Polynomial.eval_one, mul_one, rwPathMin_fig2L,
    isMotzkinTwoLayer_fig2L.2]
  simp

/-- Exact `W`-label count for Figure `\ref{Fig:2L}` under the text rule `main.tex:712-714`:
only site `0` (1-based site `1`) is labeled `W`, so `N(W) = 1`. -/
theorem duchiCountW_fig2L : duchiCountW tauFig2L xiFig2L = 1 := by
  rw [duchiCountW_def]
  simp_rw [isDuchiW_iff, rwPath_fig2L]
  decide

/-- Exact `B`-label count for Figure `\ref{Fig:2L}` under the text rule `main.tex:712-714`:
since site `0` is labeled `W`, no site has zero `W`-sites to its left, so `N(B) = 0`. -/
theorem duchiCountB_fig2L : duchiCountB tauFig2L xiFig2L = 0 := by
  rw [duchiCountB_def]
  simp_rw [isDuchiB_iff, isDuchiW_iff, rwPath_fig2L]
  decide

/-- Exact Duchi–Schaeffer weight assigned by `\eqref{P-Duchi}` (`main.tex:712-719`) to the
Figure `\ref{Fig:2L}` configuration: `\mathcal{Q}(\tau/\xi) = 1 + b`. -/
theorem duchiWeight_fig2L (a b : ℝ) : duchiWeight a b tauFig2L xiFig2L = 1 + b := by
  rw [duchiWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd isMotzkinTwoLayer_fig2L h),
    duchiCountB_fig2L, duchiCountW_fig2L]
  ring

/-- **Case 1 Erratum #1** (`\label{Fig:2L}`, `main.tex:759-761, 810-812` vs. `712-719`): for all
`a, b ≥ 0` with `0 < a ∨ 0 < b`, the true `\eqref{P-Duchi}` weight `1 + b` differs from the
value `(1 + a)(1 + b)^2` claimed in the Figure `\ref{Fig:2L}` diagram and caption. -/
theorem erratum_fig2L_duchiWeight_ne {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a ∨ 0 < b) :
    duchiWeight a b tauFig2L xiFig2L ≠ (1 + a) * (1 + b) ^ 2 := by
  rw [duchiWeight_fig2L]
  intro heq
  have hfac : (1 + a) * (1 + b) ^ 2 - (1 + b) = (1 + b) * (a + b + a * b) := by ring
  have hpos : 0 < (1 + b) * (a + b + a * b) := by
    refine mul_pos (by linarith) ?_
    rcases hab with ha_pos | hb_pos <;> nlinarith
  linarith

/-- Concrete numeric check of Erratum #1 at `a = b = 1`: `2 ≠ 8`. -/
theorem erratum_fig2L_duchiWeight_one_one :
    duchiWeight 1 1 tauFig2L xiFig2L = 2 ∧
      (1 + (1 : ℝ)) * (1 + 1) ^ 2 = 8 ∧
      duchiWeight 1 1 tauFig2L xiFig2L ≠ (1 + 1) * (1 + 1) ^ 2 := by
  rw [duchiWeight_fig2L]
  norm_num

end DuchiSchaeffer

end Papers.arxiv_2408_06535
