module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial
public import Mathlib.Combinatorics.Matroid.Constructions
public import Papers.arxiv_2406_18932.ExtendedAbExpansion

import Mathlib.Tactic.FinCases

/-!
# Tie-Breaking Counterexamples and Repairs for `Theorem 2.4` (`statMonLiteral` vs. `statMon`)

In Section 2 of Stump (`arXiv:2406.18932`, `24-06_Stu.tex`, lines 381--401), the combinatorial
monomial $\mathrm{StatMon}_{\mathcal{F}, E}(\mathbf{a}, \mathbf{b})$ is defined literally using
$\lambda'_i \le \lambda'_{i+1}$ for all $i$ (`statMonLiteral`). When a positive $R$-labeling has
equal adjacent edge labels $\lambda_i = \lambda_{i+1} > 0$ along a maximal chain $\mathcal{F}$ and
both $i, i + 1 \in E$, the signed labels satisfy $\lambda'_i = \lambda'_{i+1} < 0$, so the literal
inequality $\lambda'_i \le \lambda'_{i+1}$ produces $\mathbf{a}$ instead of the required
$\mathbf{b}$.

This module formalizes two genuine counterexamples to the literal `statMonLiteral` formula in
`Theorem 2.4` together with their repairs via the tie-breaking definition `statMon`:

1. The 3-element chain `Fin 3` (`0 < 1 < 2`) with the constant-`1` positive $R$-labeling
   `constOneLabel`.
2. The genuine geometric lattice `free2Matroid.Flat` of the rank-`2` free matroid
   `free2Matroid = Matroid.freeOn (Set.univ : Set (Fin 2))` ($U_{2,2} \cong B_2$) equipped with the
   positive $R$-labeling `free2TieLabel` (`⊥ ⋖ {0} ↦ 1`, `{0} ⋖ ⊤ ↦ 1`, `⊥ ⋖ {1} ↦ 2`,
   `{1} ⋖ ⊤ ↦ 1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.18932».constOneLabel`,
  `Papers.«arxiv-2406.18932».constOneLabel_isPosRLabeling_fin3`,
  `Papers.«arxiv-2406.18932».fin3_statMonLiteral_ne_statMon`,
  `Papers.«arxiv-2406.18932».extPsi_fin3_ne_sum_statMonLiteral`,
  `Papers.«arxiv-2406.18932».extPsi_fin3_eq_sum_statMon`: literal counterexample and tie-breaking
  repair on `Fin 3`.
- `Papers.«arxiv-2406.18932».free2Matroid`,
  `Papers.«arxiv-2406.18932».free2Flat0`,
  `Papers.«arxiv-2406.18932».free2Flat1`,
  `Papers.«arxiv-2406.18932».free2TieLabel`,
  `Papers.«arxiv-2406.18932».free2TieLabel_isPosRLabeling`,
  `Papers.«arxiv-2406.18932».extPsi_free2_ne_sum_statMonLiteral`,
  `Papers.«arxiv-2406.18932».extPsi_free2_eq_sum_statMon`: literal counterexample and tie-breaking
  repair on the geometric lattice `free2Matroid.Flat`.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:abindex}`):

- Lines 381--390 (literal definition of `\StatMon_{\cF, E}`): `fin3_statMonLiteral_ne_statMon`.
- Theorem 2.4 (`\label{thm:combinatorial-interp}`, lines 392--401):
  `extPsi_fin3_ne_sum_statMonLiteral`, `extPsi_fin3_eq_sum_statMon`,
  `extPsi_free2_ne_sum_statMonLiteral`, `extPsi_free2_eq_sum_statMon`.

-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. Rank-2 Evaluation Helpers for `statMon` and `statMonLiteral` -/

section Rank2Helpers

private lemma powerset_Icc_one_two :
    (Finset.Icc 1 2).powerset = ({∅, {1}, {2}, {1, 2}} : Finset (Finset ℕ)) := by
  decide

private lemma abWordCoeff_aa_bb : abWordCoeff (varA * varA) [true, true] = 0 := by
  rw [show varA * varA = abWord [false, false] by simp, abWordCoeff_abWord]; simp

private lemma abWordCoeff_ab_bb : abWordCoeff (varA * varB) [true, true] = 0 := by
  rw [show varA * varB = abWord [false, true] by simp, abWordCoeff_abWord]; simp

private lemma abWordCoeff_ba_bb : abWordCoeff (varB * varA) [true, true] = 0 := by
  rw [show varB * varA = abWord [true, false] by simp, abWordCoeff_abWord]; simp

private lemma abWordCoeff_bb_bb : abWordCoeff (varB * varB) [true, true] = 1 := by
  rw [show varB * varB = abWord [true, true] by simp, abWordCoeff_abWord]; simp

private lemma rank2_statMon_eval {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (hr : totalRank P = 2) (a b : ℕ)
    (ha : F.edgeLabel lam
      ⟨0, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = a)
    (hb : F.edgeLabel lam
      ⟨1, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = b)
    (E : Finset ℕ) :
    statMon F lam E =
      (if (if 1 ∈ E then (0 : ℤ) < -a else (0 : ℤ) ≤ a) then varA else varB) *
      (if (if 2 ∈ E then (if 1 ∈ E then -(a : ℤ) else a) < -(b : ℤ)
        else (if 1 ∈ E then -(a : ℤ) else a) ≤ (b : ℤ)) then varA else varB) := by
  rw [statMon_def, hr]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    signedEdgeLabel_zero, signedEdgeLabel_succ_of_lt F lam E (by omega : 0 < totalRank P),
    signedEdgeLabel_succ_of_lt F lam E (by omega : 1 < totalRank P), ha, hb]
  by_cases h1 : 1 ∈ E <;> by_cases h2 : 2 ∈ E <;> simp [h1, h2]

private lemma rank2_statMonLiteral_eval {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) (hr : totalRank P = 2) (a b : ℕ)
    (ha : F.edgeLabel lam
      ⟨0, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = a)
    (hb : F.edgeLabel lam
      ⟨1, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = b)
    (E : Finset ℕ) :
    statMonLiteral F lam E =
      (if (0 : ℤ) ≤ (if 1 ∈ E then -(a : ℤ) else a) then varA else varB) *
      (if (if 1 ∈ E then -(a : ℤ) else a) ≤ (if 2 ∈ E then -(b : ℤ) else b)
        then varA else varB) := by
  rw [statMonLiteral_def, hr]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    signedEdgeLabel_zero, signedEdgeLabel_succ_of_lt F lam E (by omega : 0 < totalRank P),
    signedEdgeLabel_succ_of_lt F lam E (by omega : 1 < totalRank P), ha, hb]

private lemma abWordCoeff_sum_statMon_one_one {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) (hr : totalRank P = 2)
    (ha : F.edgeLabel lam
      ⟨0, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = 1)
    (hb : F.edgeLabel lam
      ⟨1, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = 1) :
    abWordCoeff
      (∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset, ((X : ℤ[X]) ^ E.card) • statMon F lam E)
      [true, true] = (X : ℤ[X]) ^ 2 := by
  rw [hr, powerset_Icc_one_two, abWordCoeff_sum,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [abWordCoeff_smul, rank2_statMon_eval F lam hr 1 1 ha hb]
  simp [abWordCoeff_aa_bb, abWordCoeff_ab_bb, abWordCoeff_ba_bb, abWordCoeff_bb_bb]

private lemma abWordCoeff_sum_statMonLiteral_one_one {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) (hr : totalRank P = 2)
    (ha : F.edgeLabel lam
      ⟨0, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = 1)
    (hb : F.edgeLabel lam
      ⟨1, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = 1) :
    abWordCoeff
      (∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset,
        ((X : ℤ[X]) ^ E.card) • statMonLiteral F lam E)
      [true, true] = 0 := by
  rw [hr, powerset_Icc_one_two, abWordCoeff_sum,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [abWordCoeff_smul, rank2_statMonLiteral_eval F lam hr 1 1 ha hb]
  simp [abWordCoeff_aa_bb, abWordCoeff_ab_bb, abWordCoeff_ba_bb]

private lemma abWordCoeff_sum_statMon_two_one {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) (hr : totalRank P = 2)
    (ha : F.edgeLabel lam
      ⟨0, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = 2)
    (hb : F.edgeLabel lam
      ⟨1, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = 1) :
    abWordCoeff
      (∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset, ((X : ℤ[X]) ^ E.card) • statMon F lam E)
      [true, true] = 0 := by
  rw [hr, powerset_Icc_one_two, abWordCoeff_sum,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [abWordCoeff_smul, rank2_statMon_eval F lam hr 2 1 ha hb]
  simp [abWordCoeff_ab_bb, abWordCoeff_ba_bb]

private lemma abWordCoeff_sum_statMonLiteral_two_one {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) (hr : totalRank P = 2)
    (ha : F.edgeLabel lam
      ⟨0, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = 2)
    (hb : F.edgeLabel lam
      ⟨1, by rw [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) = 2 from hr]; decide⟩ = 1) :
    abWordCoeff
      (∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset,
        ((X : ℤ[X]) ^ E.card) • statMonLiteral F lam E)
      [true, true] = 0 := by
  rw [hr, powerset_Icc_one_two, abWordCoeff_sum,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [abWordCoeff_smul, rank2_statMonLiteral_eval F lam hr 2 1 ha hb]
  simp [abWordCoeff_ab_bb, abWordCoeff_ba_bb]

end Rank2Helpers

/-! ### 2. Counterexample 1: Constant-`1` Positive $R$-Labeling on `Fin 3` -/

section Fin3Counterexample

/-- Scoped `GradeOrder ℕ` instance on `Fin 3` via `GradeOrder.finToNat 3`. -/
scoped instance instGradeOrderNatFin3 : GradeOrder ℕ (Fin 3) :=
  GradeOrder.finToNat 3

/-- Scoped `Fintype` instance on `MaxChain (Fin 3)`. -/
noncomputable scoped instance instFintypeMaxChainFin3 : Fintype (MaxChain (Fin 3)) :=
  Fintype.ofFinite _

/-- The constant-`1` edge labeling assigning `1` to every covering relation `u ⋖ v`. -/
def constOneLabel {P : Type*} [PartialOrder P] : EdgeLabeling P :=
  fun _ _ _ ↦ 1

/-- Evaluation of `constOneLabel` on any covering relation. -/
@[simp]
theorem constOneLabel_apply {P : Type*} [PartialOrder P] {u v : P} (h : u ⋖ v) :
    constOneLabel h = 1 := by
  rw [constOneLabel]

private lemma totalRank_fin3 : totalRank (Fin 3) = 2 := rfl

private lemma fin3_covBy_of_succ {a b : Fin 3} (h : a.1 + 1 = b.1) : a ⋖ b := by
  refine ⟨by rw [Fin.lt_def]; omega, fun c hac hcb ↦ ?_⟩
  rw [Fin.lt_def] at hac hcb
  omega

private def fin3IntervalChain {u v : Fin 3} (huv : u ≤ v) : IntervalMaxChain (Fin 3) u v :=
  ⟨fun i ↦ ⟨u.1 + i.1, by have hi : i.1 < v.1 - u.1 + 1 := i.2; omega⟩,
    Fin.ext (by simp),
    Fin.ext (by have hle : u.1 ≤ v.1 := Fin.le_def.mp huv; change u.1 + (v.1 - u.1) = v.1; omega),
    fun i ↦ fin3_covBy_of_succ (by dsimp only [Fin.val_castSucc, Fin.val_succ]; omega)⟩

private lemma fin3IntervalChain_unique {u v : Fin 3} (huv : u ≤ v)
    (c : IntervalMaxChain (Fin 3) u v) : c = fin3IntervalChain huv := by
  refine IntervalMaxChain.ext (funext fun i ↦ Fin.ext ?_)
  exact c.grade_apply i

/-- The unique maximal chain `0 ⋖ 1 ⋖ 2` of `Fin 3`. -/
def fin3MaxChain : MaxChain (Fin 3) :=
  fin3IntervalChain bot_le

/-- Every maximal chain of `Fin 3` equals `fin3MaxChain`. -/
theorem fin3MaxChain_unique (F : MaxChain (Fin 3)) : F = fin3MaxChain :=
  fin3IntervalChain_unique bot_le F

/-- `constOneLabel` is a positive $R$-labeling on the graded chain `Fin 3`. -/
theorem constOneLabel_isPosRLabeling_fin3 : IsPosRLabeling (Fin 3) constOneLabel := by
  rw [isPosRLabeling_def, isRLabeling_def]
  refine ⟨fun u v huv ↦ ⟨fin3IntervalChain huv, ?_, fun c _ ↦ fin3IntervalChain_unique huv c⟩,
    fun _ _ _ ↦ Nat.one_pos⟩
  dsimp only
  rw [IntervalMaxChain.isWeaklyInc_def]
  intro i j _
  simp [IntervalMaxChain.edgeLabel_def]

/-- On `Fin 3` with `constOneLabel` and `E = {1, 2}`, the literal monomial `statMonLiteral`
evaluates to `varB * varA` whereas the tie-breaking monomial `statMon` evaluates to `varB * varB`,
so they disagree. -/
theorem fin3_statMonLiteral_ne_statMon (F : MaxChain (Fin 3)) :
    statMonLiteral F constOneLabel ({1, 2} : Finset ℕ) = varB * varA ∧
      statMon F constOneLabel ({1, 2} : Finset ℕ) = varB * varB ∧
      statMonLiteral F constOneLabel ({1, 2} : Finset ℕ) ≠
        statMon F constOneLabel ({1, 2} : Finset ℕ) := by
  have ha : F.edgeLabel constOneLabel ⟨0, by decide⟩ = 1 := by
    simp [IntervalMaxChain.edgeLabel_def]
  have hb : F.edgeLabel constOneLabel ⟨1, by decide⟩ = 1 := by
    simp [IntervalMaxChain.edgeLabel_def]
  have hlit : statMonLiteral F constOneLabel ({1, 2} : Finset ℕ) = varB * varA := by
    rw [rank2_statMonLiteral_eval F constOneLabel totalRank_fin3 1 1 ha hb]; simp
  have hstat : statMon F constOneLabel ({1, 2} : Finset ℕ) = varB * varB := by
    rw [rank2_statMon_eval F constOneLabel totalRank_fin3 1 1 ha hb]; simp
  refine ⟨hlit, hstat, ?_⟩
  rw [hlit, hstat]
  intro heq
  have hc := congrArg (fun f ↦ abWordCoeff f [true, true]) heq
  rw [abWordCoeff_ba_bb, abWordCoeff_bb_bb] at hc
  exact zero_ne_one hc

/-- **Repair on `Fin 3`**: with the tie-breaking definition `statMon`, the combinatorial expansion
of `extPsi` holds on `Fin 3` with the positive $R$-labeling `constOneLabel`. -/
theorem extPsi_fin3_eq_sum_statMon :
    extPsi (Fin 3) =
      ∑ F : MaxChain (Fin 3), ∑ E ∈ (Finset.Icc 1 (totalRank (Fin 3))).powerset,
        ((X : ℤ[X]) ^ E.card) • statMon F constOneLabel E :=
  extPsi_eq_sum_statMon constOneLabel_isPosRLabeling_fin3.isRLabeling

/-- **Counterexample on `Fin 3`**: the literal `statMonLiteral` combinatorial expansion fails on
`Fin 3` equipped with the positive $R$-labeling `constOneLabel`. -/
theorem extPsi_fin3_ne_sum_statMonLiteral :
    extPsi (Fin 3) ≠
      ∑ F : MaxChain (Fin 3), ∑ E ∈ (Finset.Icc 1 (totalRank (Fin 3))).powerset,
        ((X : ℤ[X]) ^ E.card) • statMonLiteral F constOneLabel E := by
  intro heq
  rw [extPsi_fin3_eq_sum_statMon] at heq
  have hc := congrArg (fun f ↦ abWordCoeff f [true, true]) heq
  rw [abWordCoeff_sum, abWordCoeff_sum, Finset.sum_eq_single fin3MaxChain,
    Finset.sum_eq_single fin3MaxChain] at hc
  · have ha : fin3MaxChain.edgeLabel constOneLabel ⟨0, by decide⟩ = 1 := by
      simp [IntervalMaxChain.edgeLabel_def]
    have hb : fin3MaxChain.edgeLabel constOneLabel ⟨1, by decide⟩ = 1 := by
      simp [IntervalMaxChain.edgeLabel_def]
    rw [abWordCoeff_sum_statMon_one_one fin3MaxChain constOneLabel totalRank_fin3 ha hb,
      abWordCoeff_sum_statMonLiteral_one_one fin3MaxChain constOneLabel totalRank_fin3 ha hb] at hc
    exact pow_ne_zero 2 X_ne_zero hc
  · intro F _ hne; exact absurd (fin3MaxChain_unique F) hne
  · intro hnot; exact absurd (Finset.mem_univ fin3MaxChain) hnot
  · intro F _ hne; exact absurd (fin3MaxChain_unique F) hne
  · intro hnot; exact absurd (Finset.mem_univ fin3MaxChain) hnot

end Fin3Counterexample

/-! ### 3. Counterexample 2: Geometric Lattice `free2Matroid.Flat` ($U_{2,2} \cong B_2$) -/

section Free2Counterexample

/-- The rank-`2` free matroid $U_{2,2}$ on `Fin 2`. -/
def free2Matroid : Matroid (Fin 2) :=
  Matroid.freeOn (Set.univ : Set (Fin 2))

/-- Unfolding equation for `free2Matroid`. -/
theorem free2Matroid_def : free2Matroid = Matroid.freeOn (Set.univ : Set (Fin 2)) := by
  rw [free2Matroid]

/-- Scoped `Fintype` instance on `MaxChain free2Matroid.Flat`. -/
noncomputable scoped instance instFintypeMaxChainFree2 :
    Fintype (MaxChain free2Matroid.Flat) :=
  Fintype.ofFinite _

private lemma free2Matroid_isFlat (s : Set (Fin 2)) : free2Matroid.IsFlat s := by
  rw [free2Matroid_def, Matroid.isFlat_iff_closure_eq, Matroid.freeOn_closure_eq, Set.inter_univ]

private lemma free2Matroid_rk (s : Set (Fin 2)) : free2Matroid.rk s = s.ncard := by
  rw [free2Matroid_def]
  exact Matroid.Indep.rk_eq_ncard (Matroid.freeOn_indep (Set.subset_univ s))

/-- The rank-`1` flat `{0}` of `free2Matroid`. -/
def free2Flat0 : free2Matroid.Flat :=
  ⟨{(0 : Fin 2)}, free2Matroid_isFlat _⟩

/-- The rank-`1` flat `{1}` of `free2Matroid`. -/
def free2Flat1 : free2Matroid.Flat :=
  ⟨{(1 : Fin 2)}, free2Matroid_isFlat _⟩

/-- Carrier of `free2Flat0`. -/
@[simp]
theorem coe_free2Flat0 : (free2Flat0 : Set (Fin 2)) = {(0 : Fin 2)} := by
  rw [free2Flat0]; rfl

/-- Carrier of `free2Flat1`. -/
@[simp]
theorem coe_free2Flat1 : (free2Flat1 : Set (Fin 2)) = {(1 : Fin 2)} := by
  rw [free2Flat1]; rfl

private lemma coe_bot_free2 : ((⊥ : free2Matroid.Flat) : Set (Fin 2)) = ∅ := by
  rw [Matroid.Flat.coe_bot, free2Matroid_def, Matroid.loops, Matroid.freeOn_closure_eq,
    Set.empty_inter]

private lemma coe_top_free2 : ((⊤ : free2Matroid.Flat) : Set (Fin 2)) = Set.univ := by
  rw [Matroid.Flat.coe_top, free2Matroid_def, Matroid.freeOn_ground]

private lemma free2Flat_cases (F : free2Matroid.Flat) :
    F = ⊥ ∨ F = free2Flat0 ∨ F = free2Flat1 ∨ F = ⊤ := by
  by_cases h0 : (0 : Fin 2) ∈ (F : Set (Fin 2)) <;> by_cases h1 : (1 : Fin 2) ∈ (F : Set (Fin 2))
  · right; right; right
    refine Matroid.Flat.ext fun x ↦ ?_
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, coe_top_free2]; fin_cases x <;> simp [h0, h1]
  · right; left
    refine Matroid.Flat.ext fun x ↦ ?_
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, coe_free2Flat0]; fin_cases x <;> simp [h0, h1]
  · right; right; left
    refine Matroid.Flat.ext fun x ↦ ?_
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, coe_free2Flat1]; fin_cases x <;> simp [h0, h1]
  · left
    refine Matroid.Flat.ext fun x ↦ ?_
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, coe_bot_free2]; fin_cases x <;> simp [h0, h1]

private lemma free2_grade_bot : grade ℕ (⊥ : free2Matroid.Flat) = 0 := by
  rw [Matroid.Flat.grade_nat_eq_rk, coe_bot_free2, free2Matroid_rk, Set.ncard_empty]

private lemma free2_grade_flat0 : grade ℕ free2Flat0 = 1 := by
  rw [Matroid.Flat.grade_nat_eq_rk, coe_free2Flat0, free2Matroid_rk, Set.ncard_singleton]

private lemma free2_grade_flat1 : grade ℕ free2Flat1 = 1 := by
  rw [Matroid.Flat.grade_nat_eq_rk, coe_free2Flat1, free2Matroid_rk, Set.ncard_singleton]

private lemma free2_grade_top : grade ℕ (⊤ : free2Matroid.Flat) = 2 := by
  rw [Matroid.Flat.grade_nat_eq_rk, coe_top_free2, free2Matroid_rk, Set.ncard_univ, Nat.card_fin]

private lemma free2_grade_sub :
    grade ℕ (⊤ : free2Matroid.Flat) - grade ℕ (⊥ : free2Matroid.Flat) = 2 := by
  rw [free2_grade_top, free2_grade_bot]

private lemma totalRank_free2 : totalRank free2Matroid.Flat = 2 := free2_grade_sub

private lemma free2Flat0_ne_free2Flat1 : free2Flat0 ≠ free2Flat1 := by
  intro h
  have hmem : (0 : Fin 2) ∈ (free2Flat1 : Set (Fin 2)) := by rw [← h, coe_free2Flat0]; rfl
  rw [coe_free2Flat1] at hmem
  exact absurd hmem (by decide)

private lemma free2_ne_of_grade {x y : free2Matroid.Flat} (h : grade ℕ x ≠ grade ℕ y) : x ≠ y :=
  fun heq ↦ h (congrArg (grade ℕ) heq)

private lemma free2_flat0_ne_bot : free2Flat0 ≠ (⊥ : free2Matroid.Flat) :=
  free2_ne_of_grade (by rw [free2_grade_flat0, free2_grade_bot]; decide)

private lemma free2_flat1_ne_bot : free2Flat1 ≠ (⊥ : free2Matroid.Flat) :=
  free2_ne_of_grade (by rw [free2_grade_flat1, free2_grade_bot]; decide)

private lemma free2_covBy_of_le_grade {u v : free2Matroid.Flat} (huv : u ≤ v)
    (hg : grade ℕ u + 1 = grade ℕ v) : u ⋖ v := by
  refine ⟨huv.lt_of_ne fun h ↦ by subst h; omega, fun z huz hzv ↦ ?_⟩
  have h1 : grade ℕ u < grade ℕ z := grade_strictMono huz
  have h2 : grade ℕ z < grade ℕ v := grade_strictMono hzv
  omega

private lemma free2_bot_covBy_flat0 : (⊥ : free2Matroid.Flat) ⋖ free2Flat0 :=
  free2_covBy_of_le_grade bot_le (by rw [free2_grade_bot, free2_grade_flat0])

private lemma free2_bot_covBy_flat1 : (⊥ : free2Matroid.Flat) ⋖ free2Flat1 :=
  free2_covBy_of_le_grade bot_le (by rw [free2_grade_bot, free2_grade_flat1])

private lemma free2_flat0_covBy_top : free2Flat0 ⋖ (⊤ : free2Matroid.Flat) :=
  free2_covBy_of_le_grade le_top (by rw [free2_grade_flat0, free2_grade_top])

private lemma free2_flat1_covBy_top : free2Flat1 ⋖ (⊤ : free2Matroid.Flat) :=
  free2_covBy_of_le_grade le_top (by rw [free2_grade_flat1, free2_grade_top])

/-- Positive $R$-labeling on `free2Matroid.Flat` mapping `⊥ ⋖ {0} ↦ 1`, `{0} ⋖ ⊤ ↦ 1`,
`⊥ ⋖ {1} ↦ 2`, and `{1} ⋖ ⊤ ↦ 1`. -/
noncomputable def free2TieLabel : EdgeLabeling free2Matroid.Flat :=
  fun u v _ ↦
    let _ : DecidableEq free2Matroid.Flat := Classical.decEq _
    if u = ⊥ ∧ v = free2Flat1 then 2 else 1

/-- `free2TieLabel` takes strictly positive values on every covering relation. -/
theorem free2TieLabel_pos {u v : free2Matroid.Flat} (h : u ⋖ v) : 0 < free2TieLabel h := by
  rw [free2TieLabel]; split_ifs <;> decide

/-- `free2TieLabel` assigns `1` to `⊥ ⋖ {0}`. -/
@[simp]
theorem free2TieLabel_bot_flat0 (h : (⊥ : free2Matroid.Flat) ⋖ free2Flat0) :
    free2TieLabel h = 1 := by
  rw [free2TieLabel]; simp [free2Flat0_ne_free2Flat1]

/-- `free2TieLabel` assigns `1` to `{0} ⋖ ⊤`. -/
@[simp]
theorem free2TieLabel_flat0_top (h : free2Flat0 ⋖ (⊤ : free2Matroid.Flat)) :
    free2TieLabel h = 1 := by
  rw [free2TieLabel]; simp [free2_flat0_ne_bot]

/-- `free2TieLabel` assigns `2` to `⊥ ⋖ {1}`. -/
@[simp]
theorem free2TieLabel_bot_flat1 (h : (⊥ : free2Matroid.Flat) ⋖ free2Flat1) :
    free2TieLabel h = 2 := by
  rw [free2TieLabel]; simp

/-- `free2TieLabel` assigns `1` to `{1} ⋖ ⊤`. -/
@[simp]
theorem free2TieLabel_flat1_top (h : free2Flat1 ⋖ (⊤ : free2Matroid.Flat)) :
    free2TieLabel h = 1 := by
  rw [free2TieLabel]; simp [free2_flat1_ne_bot]

private def free2Chain0 : MaxChain free2Matroid.Flat :=
  ⟨fun i ↦ match i.1 with | 0 => ⊥ | 1 => free2Flat0 | _ => ⊤,
    rfl,
    by dsimp only; rw [free2_grade_sub]; rfl,
    fun ⟨i, hi⟩ ↦ by
      rw [free2_grade_sub] at hi
      match i with
      | 0 => exact free2_bot_covBy_flat0
      | 1 => exact free2_flat0_covBy_top
      | _ + 2 => omega⟩

private def free2Chain1 : MaxChain free2Matroid.Flat :=
  ⟨fun i ↦ match i.1 with | 0 => ⊥ | 1 => free2Flat1 | _ => ⊤,
    rfl,
    by dsimp only; rw [free2_grade_sub]; rfl,
    fun ⟨i, hi⟩ ↦ by
      rw [free2_grade_sub] at hi
      match i with
      | 0 => exact free2_bot_covBy_flat1
      | 1 => exact free2_flat1_covBy_top
      | _ + 2 => omega⟩

private lemma free2Chain0_ne_free2Chain1 : free2Chain0 ≠ free2Chain1 := fun h ↦ by
  have h1 := congrArg (fun c : MaxChain free2Matroid.Flat ↦
    c.1 ⟨1, by rw [free2_grade_sub]; decide⟩) h
  dsimp only [free2Chain0, free2Chain1] at h1
  exact free2Flat0_ne_free2Flat1 h1

private lemma free2_maxChain_cases (F : MaxChain free2Matroid.Flat) :
    F = free2Chain0 ∨ F = free2Chain1 := by
  have hg1 : grade ℕ (F.1 ⟨1, by rw [free2_grade_sub]; decide⟩) = 1 := by
    have h := F.grade_apply ⟨1, by rw [free2_grade_sub]; decide⟩
    have hb := free2_grade_bot
    dsimp only at h
    omega
  have hmid : F.1 ⟨1, by rw [free2_grade_sub]; decide⟩ = free2Flat0 ∨
      F.1 ⟨1, by rw [free2_grade_sub]; decide⟩ = free2Flat1 := by
    rcases free2Flat_cases (F.1 ⟨1, by rw [free2_grade_sub]; decide⟩) with h | h | h | h
    · exfalso; rw [h, free2_grade_bot] at hg1; omega
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rw [h, free2_grade_top] at hg1; omega
  rcases hmid with h0 | h1
  · left
    refine IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ ?_)
    have hi' : i < 3 := by rw [free2_grade_sub] at hi; exact hi
    match i with
    | 0 => exact F.apply_zero
    | 1 => exact h0
    | 2 => exact (congrArg F.1 (Fin.ext free2_grade_sub.symm)).trans F.apply_last
    | _ + 3 => omega
  · right
    refine IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ ?_)
    have hi' : i < 3 := by rw [free2_grade_sub] at hi; exact hi
    match i with
    | 0 => exact F.apply_zero
    | 1 => exact h1
    | 2 => exact (congrArg F.1 (Fin.ext free2_grade_sub.symm)).trans F.apply_last
    | _ + 3 => omega

private lemma free2Chain0_edgeLabel0 :
    free2Chain0.edgeLabel free2TieLabel ⟨0, by rw [free2_grade_sub]; decide⟩ = 1 := by
  rw [IntervalMaxChain.edgeLabel_def]; exact free2TieLabel_bot_flat0 _

private lemma free2Chain0_edgeLabel1 :
    free2Chain0.edgeLabel free2TieLabel ⟨1, by rw [free2_grade_sub]; decide⟩ = 1 := by
  rw [IntervalMaxChain.edgeLabel_def]; exact free2TieLabel_flat0_top _

private lemma free2Chain1_edgeLabel0 :
    free2Chain1.edgeLabel free2TieLabel ⟨0, by rw [free2_grade_sub]; decide⟩ = 2 := by
  rw [IntervalMaxChain.edgeLabel_def]; exact free2TieLabel_bot_flat1 _

private lemma free2Chain1_edgeLabel1 :
    free2Chain1.edgeLabel free2TieLabel ⟨1, by rw [free2_grade_sub]; decide⟩ = 1 := by
  rw [IntervalMaxChain.edgeLabel_def]; exact free2TieLabel_flat1_top _

private lemma free2Chain0_isWeaklyInc : free2Chain0.IsWeaklyInc free2TieLabel := by
  rw [IntervalMaxChain.isWeaklyInc_iff_adj]
  rintro ⟨i, hi⟩
  have hi0 : i = 0 := by rw [free2_grade_sub] at hi; omega
  subst hi0
  rw [free2Chain0_edgeLabel0, free2Chain0_edgeLabel1]

private lemma free2Chain1_not_isWeaklyInc : ¬ free2Chain1.IsWeaklyInc free2TieLabel := by
  intro hw
  have hle := (IntervalMaxChain.isWeaklyInc_def.mp hw)
    (show (⟨0, by rw [free2_grade_sub]; decide⟩ :
        Fin (grade ℕ (⊤ : free2Matroid.Flat) - grade ℕ (⊥ : free2Matroid.Flat))) ≤
      ⟨1, by rw [free2_grade_sub]; decide⟩ from Fin.le_def.mpr (by decide))
  rw [free2Chain1_edgeLabel0, free2Chain1_edgeLabel1] at hle
  omega

private lemma free2_unique_chain_of_covBy {u v : free2Matroid.Flat} (hcov : u ⋖ v) :
    ∃! c : IntervalMaxChain free2Matroid.Flat u v, c.IsWeaklyInc free2TieLabel := by
  have hg : grade ℕ v - grade ℕ u = 1 := by
    have := Nat.covBy_iff_add_one_eq.mp (CovBy.grade (𝕆 := ℕ) hcov); omega
  let c₀ : IntervalMaxChain free2Matroid.Flat u v :=
    ⟨fun i ↦ if i.1 = 0 then u else v,
      by simp,
      ite_eq_right_iff.mpr fun h0 ↦ absurd (h0.symm.trans hg) (by decide),
      fun ⟨i, hi⟩ ↦ by
        have hi0 : i = 0 := by omega
        subst hi0
        dsimp only [Fin.castSucc_mk, Fin.succ_mk]
        simp [hcov]⟩
  refine ⟨c₀, ?_, fun c _ ↦ IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ ?_)⟩
  · dsimp only
    rw [IntervalMaxChain.isWeaklyInc_iff_adj]
    rintro ⟨i, hi⟩; omega
  · have hi2 : i < 2 := by omega
    match i with
    | 0 => exact c.apply_zero
    | 1 =>
      have hlast : (⟨1, hi⟩ : Fin (grade ℕ v - grade ℕ u + 1)) =
          ⟨grade ℕ v - grade ℕ u, Nat.lt_succ_self _⟩ := Fin.ext hg.symm
      exact (congrArg c.1 hlast).trans c.apply_last
    | _ + 2 => omega

private lemma free2_unique_chain_refl (u : free2Matroid.Flat) :
    ∃! c : IntervalMaxChain free2Matroid.Flat u u, c.IsWeaklyInc free2TieLabel := by
  refine ⟨IntervalMaxChain.refl u, ?_, fun c _ ↦ IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ ?_)⟩
  · dsimp only
    rw [IntervalMaxChain.isWeaklyInc_iff_adj]
    rintro ⟨i, hi⟩; omega
  · have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rw [IntervalMaxChain.refl_apply]
    exact c.apply_zero

/-- `free2TieLabel` is a positive $R$-labeling on the geometric lattice `free2Matroid.Flat`. -/
theorem free2TieLabel_isPosRLabeling : IsPosRLabeling free2Matroid.Flat free2TieLabel := by
  rw [isPosRLabeling_def, isRLabeling_def]
  refine ⟨fun u v huv ↦ ?_, fun _ _ hcov ↦ free2TieLabel_pos hcov⟩
  rcases free2Flat_cases u with rfl | rfl | rfl | rfl <;>
    rcases free2Flat_cases v with rfl | rfl | rfl | rfl
  · exact free2_unique_chain_refl ⊥
  · exact free2_unique_chain_of_covBy free2_bot_covBy_flat0
  · exact free2_unique_chain_of_covBy free2_bot_covBy_flat1
  · refine ⟨free2Chain0, free2Chain0_isWeaklyInc, fun c hc ↦ ?_⟩
    rcases free2_maxChain_cases c with rfl | rfl
    · rfl
    · exact absurd hc free2Chain1_not_isWeaklyInc
  · exact absurd (le_antisymm huv bot_le) free2_flat0_ne_bot
  · exact free2_unique_chain_refl free2Flat0
  · exfalso
    have h0 : (0 : Fin 2) ∈ (free2Flat1 : Set (Fin 2)) :=
      huv (show (0 : Fin 2) ∈ (free2Flat0 : Set (Fin 2)) by rw [coe_free2Flat0]; rfl)
    rw [coe_free2Flat1] at h0; exact absurd h0 (by decide)
  · exact free2_unique_chain_of_covBy free2_flat0_covBy_top
  · exact absurd (le_antisymm huv bot_le) free2_flat1_ne_bot
  · exfalso
    have h1 : (1 : Fin 2) ∈ (free2Flat0 : Set (Fin 2)) :=
      huv (show (1 : Fin 2) ∈ (free2Flat1 : Set (Fin 2)) by rw [coe_free2Flat1]; rfl)
    rw [coe_free2Flat0] at h1; exact absurd h1 (by decide)
  · exact free2_unique_chain_refl free2Flat1
  · exact free2_unique_chain_of_covBy free2_flat1_covBy_top
  · exact absurd (le_antisymm huv bot_le)
      (free2_ne_of_grade (by rw [free2_grade_top, free2_grade_bot]; decide))
  · exact absurd (le_antisymm le_top huv)
      (free2_ne_of_grade (by rw [free2_grade_top, free2_grade_flat0]; decide))
  · exact absurd (le_antisymm le_top huv)
      (free2_ne_of_grade (by rw [free2_grade_top, free2_grade_flat1]; decide))
  · exact free2_unique_chain_refl ⊤

/-- **Repair on `free2Matroid.Flat`**: with the tie-breaking definition `statMon`, the
combinatorial expansion of `extPsi` holds on the geometric lattice `free2Matroid.Flat` equipped
with `free2TieLabel`. -/
theorem extPsi_free2_eq_sum_statMon :
    extPsi free2Matroid.Flat =
      ∑ F : MaxChain free2Matroid.Flat,
        ∑ E ∈ (Finset.Icc 1 (totalRank free2Matroid.Flat)).powerset,
          ((X : ℤ[X]) ^ E.card) • statMon F free2TieLabel E :=
  extPsi_eq_sum_statMon free2TieLabel_isPosRLabeling.isRLabeling

/-- **Counterexample on `free2Matroid.Flat`**: the literal `statMonLiteral` combinatorial expansion
fails on the genuine geometric lattice `free2Matroid.Flat` equipped with the positive $R$-labeling
`free2TieLabel`. -/
theorem extPsi_free2_ne_sum_statMonLiteral :
    extPsi free2Matroid.Flat ≠
      ∑ F : MaxChain free2Matroid.Flat,
        ∑ E ∈ (Finset.Icc 1 (totalRank free2Matroid.Flat)).powerset,
          ((X : ℤ[X]) ^ E.card) • statMonLiteral F free2TieLabel E := by
  classical
  intro heq
  rw [extPsi_free2_eq_sum_statMon] at heq
  have hc := congrArg (fun f ↦ abWordCoeff f [true, true]) heq
  have huniv : (Finset.univ : Finset (MaxChain free2Matroid.Flat)) =
      {free2Chain0, free2Chain1} := by
    ext F
    simp [free2_maxChain_cases F]
  rw [abWordCoeff_sum, abWordCoeff_sum, huniv,
    Finset.sum_pair free2Chain0_ne_free2Chain1,
    Finset.sum_pair free2Chain0_ne_free2Chain1,
    abWordCoeff_sum_statMon_one_one free2Chain0 free2TieLabel totalRank_free2
      free2Chain0_edgeLabel0 free2Chain0_edgeLabel1,
    abWordCoeff_sum_statMon_two_one free2Chain1 free2TieLabel totalRank_free2
      free2Chain1_edgeLabel0 free2Chain1_edgeLabel1,
    abWordCoeff_sum_statMonLiteral_one_one free2Chain0 free2TieLabel totalRank_free2
      free2Chain0_edgeLabel0 free2Chain0_edgeLabel1,
    abWordCoeff_sum_statMonLiteral_two_one free2Chain1 free2TieLabel totalRank_free2
      free2Chain1_edgeLabel0 free2Chain1_edgeLabel1,
    add_zero, add_zero] at hc
  exact pow_ne_zero 2 X_ne_zero hc

end Free2Counterexample

end Papers.arxiv_2406_18932
