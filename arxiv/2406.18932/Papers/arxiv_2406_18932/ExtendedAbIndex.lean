module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2406_18932.AbAlgebra
public import Papers.arxiv_2406_18932.StanleyMobius

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# The Poincaré-Extended `ab`-Index, `Proposition 2.3`, and $\omega$-Substitution Identity

This module formalizes the chain weight monomial $\mathrm{wt}_{\mathcal{C}}(\mathbf{a},\mathbf{b})$,
the Poincaré-extended $\mathbf{ab}$-index $\mathrm{ex}\Psi_P(y,\mathbf{a},\mathbf{b})$
(`Definition 2.2`), $\mathrm{ex}\widetilde{\Psi}_P$, the ordinary $\mathbf{ab}$-index $\Psi_P$,
`Proposition 2.3` ($\mathbf{b} \cdot \iota(\mathrm{ex}\Psi_P)$), the combinatorial monomial
`statMon` (`\StatMon_{\cF, E}` with tie-breaking) and literal monomial `statMonLiteral`, and the
per-chain $\omega$-substitution identity `sum_statMon_eq_omegaSub`.

## Main declarations

- `Papers.«arxiv-2406.18932».wtSet`, `Papers.«arxiv-2406.18932».TopChain.wtChain`,
  `Papers.«arxiv-2406.18932».extPsi`, `Papers.«arxiv-2406.18932».extPsiIota`,
  `Papers.«arxiv-2406.18932».abIndex`: extended and ordinary `ab`-indices (`Definition 2.2` and
  `(2.1)`).
- `Papers.«arxiv-2406.18932».varB_mul_extPsiIota_eq`: `Proposition 2.3`.
- `Papers.«arxiv-2406.18932».signedEdgeLabel`, `Papers.«arxiv-2406.18932».statMon`,
  `Papers.«arxiv-2406.18932».statMonLiteral`,
  `Papers.«arxiv-2406.18932».statMon_eq_statMonLiteral_of_ne`,
  `Papers.«arxiv-2406.18932».statMon_empty_letter_eq`,
  `Papers.«arxiv-2406.18932».statMon_empty_eq_varA_mul`: combinatorial signed-label monomials.
- `Papers.«arxiv-2406.18932».sum_statMon_eq_omegaSub`,
  `Papers.«arxiv-2406.18932».abWordCoeff_sum_statMon_nonneg`: per-chain $\omega$-substitution
  identity and nonnegativity of coefficients.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:abindex}`):

- Lines 331--353 (`\label{eqn:ext-weights}`, `\label{def:extab}`):
  `wtSet`, `TopChain.wtChain`, `extPsi`.
- Lines 355--362 (`\label{eq:abindex}`): `abIndex`.
- Proposition 2.3 (`\label{prop:iotaapp}`, lines 364--377, `\label{eq:extpsiiota}`):
  `extPsiIota`, `varB_mul_extPsiIota_eq`.
- Lines 380--391, 416--422: `signedEdgeLabel`, `statMon`, `statMonLiteral`,
  `statMon_empty_eq_varA_mul`, `sum_statMon_eq_omegaSub`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. Chain Weights, `extPsi`, `extPsiIota`, `abIndex`, and `Proposition 2.3` -/

section ExtPsiDefs

/-- Weight monomial $\mathrm{wt}_S(\mathbf{a}, \mathbf{b}) = w_0 \cdots w_{n-1}$ where
$w_k = \mathbf{b}$ if $k \in S$ and $\mathbf{a} - \mathbf{b}$ if $k \notin S$. -/
noncomputable def wtSet (n : ℕ) (S : Finset ℕ) : AbAlgebra :=
  ((List.range n).map fun k ↦ if k ∈ S then varB else varA - varB).prod

/-- Unfolding equation for `wtSet`. -/
theorem wtSet_def (n : ℕ) (S : Finset ℕ) :
    wtSet n S = ((List.range n).map fun k ↦ if k ∈ S then varB else varA - varB).prod := by
  rw [wtSet]

/-- Weight of rank `0` is `1`. -/
@[simp]
theorem wtSet_zero (S : Finset ℕ) : wtSet 0 S = 1 := by
  rw [wtSet_def]; rfl

/-- Splitting `wtSet (n + 1) S` at the first letter `0`. -/
theorem wtSet_succ_zero (n : ℕ) (S : Finset ℕ) :
    wtSet (n + 1) S =
      (if 0 ∈ S then varB else varA - varB) *
        wtSet n (S.preimage Nat.succ Nat.succ_injective.injOn) := by
  rw [wtSet_def, wtSet_def, List.range_succ_eq_map, List.map_cons, List.prod_cons,
    List.map_map]
  congr 2
  refine List.map_congr_left fun k _ ↦ ?_
  simp [Finset.mem_preimage]

/-- Splitting `wtSet (n + 1) S` at the last letter `n`. -/
theorem wtSet_succ_right (n : ℕ) (S : Finset ℕ) :
    wtSet (n + 1) S = wtSet n S * (if n ∈ S then varB else varA - varB) := by
  rw [wtSet_def, wtSet_def, List.range_succ, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton]

/-- Inserting `n` into `S` does not change `wtSet n S`. -/
theorem wtSet_insert_eq {n : ℕ} (S : Finset ℕ) : wtSet n (insert n S) = wtSet n S := by
  rw [wtSet_def, wtSet_def]
  exact congrArg List.prod (List.map_congr_left fun k hk ↦ by
    simp only [Finset.mem_insert, (List.mem_range.mp hk).ne, false_or])

/-- When `1 ≤ n` and `0 ∈ S`, `wtSet n S` factors on the left with `varB`. -/
theorem wtSet_mem_zero {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (h0 : 0 ∈ S) :
    wtSet n S = varB * wtSet (n - 1) (S.preimage Nat.succ Nat.succ_injective.injOn) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m => rw [wtSet_succ_zero, Nat.add_sub_cancel]; simp only [h0, ↓reduceIte]

/-- When `1 ≤ n` and `0 ∉ S`, `wtSet n S` factors on the left with `varA - varB`. -/
theorem wtSet_notMem_zero {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (h0 : 0 ∉ S) :
    wtSet n S =
      (varA - varB) * wtSet (n - 1) (S.preimage Nat.succ Nat.succ_injective.injOn) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m => rw [wtSet_succ_zero, Nat.add_sub_cancel]; simp only [h0, ↓reduceIte]

/-- `iotaLin` annihilates `wtSet n S` when `1 ≤ n` and `0 ∉ S`. -/
theorem iotaLin_wtSet_notMem_zero {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (h0 : 0 ∉ S) :
    iotaLin (wtSet n S) = 0 := by
  rw [wtSet_notMem_zero hn h0, iotaLin_varA_sub_varB_mul]

/-- Multiplying `iotaLin (wtSet n S)` on the left by `varB` recovers `wtSet n S` when `1 ≤ n`
and `0 ∈ S`. -/
theorem varB_mul_iotaLin_wtSet_mem_zero {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (h0 : 0 ∈ S) :
    varB * iotaLin (wtSet n S) = wtSet n S := by
  rw [wtSet_mem_zero hn h0, iotaLin_varB_mul]

/-- `zeroEval` fixes `wtSet n S`. -/
@[simp]
theorem zeroEval_wtSet (n : ℕ) (S : Finset ℕ) : zeroEval (wtSet n S) = wtSet n S := by
  rw [wtSet_def, map_list_prod]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs
  · exact zeroEval_varB
  · rw [map_sub, zeroEval_varA, zeroEval_varB]

/-- Evaluation of `wtSet n S` at `(y, a, b)` depends only on `n` and `#(S ∩ range n)`. -/
theorem abEval_wtSet {R : Type*} [CommRing R] (y a b : R) (n : ℕ) (S : Finset ℕ) :
    abEval y a b (wtSet n S) =
      b ^ (S ∩ Finset.range n).card * (a - b) ^ (n - (S ∩ Finset.range n).card) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [wtSet_succ_right, map_mul, ih]
    by_cases hm : m ∈ S
    · have hinter : S ∩ Finset.range (m + 1) = insert m (S ∩ Finset.range m) := by
        ext x
        simp only [mem_inter, mem_range, mem_insert]
        exact ⟨fun ⟨hxS, hxm⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hxm).elim
          (fun h ↦ Or.inr ⟨hxS, h⟩) fun h ↦ Or.inl h,
          fun h ↦ h.elim (fun h ↦ h.symm ▸ ⟨hm, Nat.lt_succ_self m⟩)
            fun ⟨hxS, hxm⟩ ↦ ⟨hxS, Nat.lt_succ_of_lt hxm⟩⟩
      have hnot : m ∉ S ∩ Finset.range m := by simp
      have hcard : (S ∩ Finset.range m).card ≤ m :=
        (Finset.card_le_card inter_subset_right).trans_eq (card_range m)
      rw [ite_eq_left hm, abEval_varB, hinter, card_insert_of_notMem hnot,
        show m + 1 - ((S ∩ Finset.range m).card + 1) = m - (S ∩ Finset.range m).card by omega,
        pow_succ]
      ring
    · have hinter : S ∩ Finset.range (m + 1) = S ∩ Finset.range m := by
        ext x
        simp only [mem_inter, mem_range]
        exact ⟨fun ⟨hxS, hxm⟩ ↦ ⟨hxS, (Nat.lt_succ_iff_lt_or_eq.mp hxm).elim id
          fun heq ↦ absurd (heq ▸ hxS) hm⟩, fun ⟨hxS, hxm⟩ ↦ ⟨hxS, Nat.lt_succ_of_lt hxm⟩⟩
      have hcard : (S ∩ Finset.range m).card ≤ m :=
        (Finset.card_le_card inter_subset_right).trans_eq (card_range m)
      rw [ite_eq_right hm, map_sub, abEval_varA, abEval_varB, hinter,
        show m + 1 - (S ∩ Finset.range m).card = (m - (S ∩ Finset.range m).card) + 1 by omega,
        pow_succ]
      ring

/-- Weight monomial $\mathrm{wt}_{\mathcal{C}}(\mathbf{a}, \mathbf{b})$ associated to a chain
`C : TopChain P`. -/
noncomputable def TopChain.wtChain {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (C : TopChain P) : AbAlgebra :=
  wtSet (totalRank P) C.rankSet

/-- Unfolding equation for `TopChain.wtChain`. -/
theorem TopChain.wtChain_def {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (C : TopChain P) : C.wtChain = wtSet (totalRank P) C.rankSet := by
  rw [TopChain.wtChain]

/-- Specialization of `C.wtChain` at `(y, a, b)` in any commutative ring `R`. -/
theorem TopChain.abEval_wtChain {R P : Type*} [CommRing R] [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (y a b : R) (C : TopChain P) :
    abEval y a b C.wtChain =
      b ^ (C.1.card - 1) * (a - b) ^ (totalRank P - (C.1.card - 1)) := by
  rw [TopChain.wtChain_def, abEval_wtSet]
  have hinter : C.rankSet ∩ Finset.range (totalRank P) = C.rankSet :=
    Finset.inter_eq_left.mpr fun k hk ↦ Finset.mem_range.mpr (C.mem_rankSet_lt hk)
  rw [hinter, C.card_rankSet]

/-- Order isomorphisms preserve `TopChain.wtChain`. -/
@[simp]
theorem TopChain.wtChain_orderIsoEquiv {P Q : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] [PartialOrder Q] [BoundedOrder Q] [GradeOrder ℕ Q]
    (e : P ≃o Q) (C : TopChain P) :
    (TopChain.orderIsoEquiv e C).wtChain = C.wtChain := by
  rw [TopChain.wtChain_def, TopChain.wtChain_def, orderIso_totalRank_map e,
    TopChain.rankSet_orderIsoEquiv e C]

/-- For `1 ≤ totalRank P`, `0 ∈ C.rankSet` iff `C.minElem = ⊥`. -/
theorem TopChain.zero_mem_rankSet_iff {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (hr : 1 ≤ totalRank P) (C : TopChain P) :
    0 ∈ C.rankSet ↔ C.minElem = ⊥ := by
  rw [TopChain.mem_rankSet_iff, TopChain.minElem_eq_bot_iff]
  constructor
  · rintro ⟨x, hx, _, hr0⟩
    rw [relRank_eq_zero_iff.mp hr0] at hx
    exact hx
  · intro hbot
    have hne : (⊥ : P) ≠ ⊤ := fun h ↦ by
      have : totalRank P = 0 := by rw [← relRank_top, ← h, relRank_bot]
      omega
    exact ⟨⊥, hbot, hne, relRank_bot⟩

/-- The Poincaré-extended `ab`-index $\mathrm{ex}\Psi_P(y, \mathbf{a}, \mathbf{b})$ of a finite
graded bounded poset `P`. -/
noncomputable def extPsi (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : AbAlgebra :=
  let _ : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
  ∑ C : TopChain P, C.chainPoin • C.wtChain

/-- Sum formula for `extPsi P` over any `[Fintype (TopChain P)]` instance. -/
theorem extPsi_eq_sum (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P] [GradeOrder ℕ P]
    [instFT : Fintype (TopChain P)] :
    extPsi P = ∑ C : TopChain P, C.chainPoin • C.wtChain := by
  rw [extPsi]
  have hft : Fintype.ofFinite (TopChain P) = instFT := Subsingleton.elim _ _
  rw [hft]

/-- When `totalRank P = 0`, `extPsi P = 1`. -/
@[simp]
theorem extPsi_of_totalRank_zero {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] (hr : totalRank P = 0) : extPsi P = 1 := by
  classical
  let _ : Fintype (TopChain P) := Fintype.ofFinite _
  have hbot : (⊥ : P) = ⊤ := (relRank_eq_zero_iff.mp (by rw [relRank_top (P := P), hr])).symm
  let C₀ : TopChain P := ⟨{⊤}, by simp⟩
  have huniv : (Finset.univ : Finset (TopChain P)) = {C₀} := by
    ext C
    rw [Finset.mem_singleton]
    refine ⟨fun _ ↦ TopChain.ext (Finset.ext fun x ↦
      ⟨fun _ ↦ Finset.mem_singleton.mpr (le_antisymm le_top (hbot ▸ bot_le)),
       fun hx ↦ (Finset.mem_singleton.mp hx) ▸ C.2.2⟩), fun _ ↦ Finset.mem_univ _⟩
  rw [extPsi_eq_sum, huniv, Finset.sum_singleton, TopChain.wtChain_def, hr, wtSet_zero]
  have hmin : C₀.minElem = ⊤ := (TopChain.minElem_eq_top_iff _).mpr rfl
  rw [TopChain.chainPoin_of_minElem_eq_top hmin, one_smul]

/-- The $\iota$-reduced Poincaré-extended `ab`-index
$\mathrm{ex}\widetilde{\Psi}_P(y, \mathbf{a}, \mathbf{b}) = \iota(\mathrm{ex}\Psi_P)$. -/
noncomputable def extPsiIota (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : AbAlgebra :=
  iotaLin (extPsi P)

/-- Unfolding equation for `extPsiIota`. -/
theorem extPsiIota_def {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : extPsiIota P = iotaLin (extPsi P) := by
  rw [extPsiIota]

/-- When `totalRank P = 0`, `extPsiIota P = 1`. -/
@[simp]
theorem extPsiIota_of_totalRank_zero {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] (hr : totalRank P = 0) : extPsiIota P = 1 := by
  rw [extPsiIota_def, extPsi_of_totalRank_zero hr, iotaLin_one]

/-- The ordinary `ab`-index
$\Psi_P(\mathbf{a}, \mathbf{b}) = \mathrm{ex}\Psi_P(0, \mathbf{a}, \mathbf{b})$. -/
noncomputable def abIndex (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : AbAlgebra :=
  zeroEval (extPsi P)

/-- Unfolding equation for `abIndex`. -/
theorem abIndex_def {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P] [GradeOrder ℕ P] :
    abIndex P = zeroEval (extPsi P) := by
  rw [abIndex]

/-- When `totalRank P = 0`, `abIndex P = 1`. -/
@[simp]
theorem abIndex_of_totalRank_zero {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] (hr : totalRank P = 0) : abIndex P = 1 := by
  rw [abIndex_def, extPsi_of_totalRank_zero hr, map_one]

/-- Order isomorphisms preserve `extPsi`. -/
theorem orderIso_extPsi_map {P Q : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] [PartialOrder Q] [BoundedOrder Q] [Finite Q] [GradeOrder ℕ Q]
    (e : P ≃o Q) : extPsi Q = extPsi P := by
  classical
  let instFTP : Fintype (TopChain P) := Fintype.ofFinite _
  let instFTQ : Fintype (TopChain Q) := Fintype.ofFinite _
  let _ := instFTP
  let _ := instFTQ
  rw [extPsi_eq_sum, extPsi_eq_sum]
  symm
  refine Finset.sum_bij (fun C _ ↦ TopChain.orderIsoEquiv e C) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (TopChain.orderIsoEquiv e).injective h)
    (fun D _ ↦ ⟨(TopChain.orderIsoEquiv e).symm D, Finset.mem_univ _,
      (TopChain.orderIsoEquiv e).apply_symm_apply D⟩)
    (fun C _ ↦ ?_)
  rw [TopChain.chainPoin_orderIsoEquiv, TopChain.wtChain_orderIsoEquiv]

/-- Order isomorphisms preserve `extPsiIota`. -/
theorem orderIso_extPsiIota_map {P Q : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] [PartialOrder Q] [BoundedOrder Q] [Finite Q] [GradeOrder ℕ Q]
    (e : P ≃o Q) : extPsiIota Q = extPsiIota P := by
  rw [extPsiIota_def, extPsiIota_def, orderIso_extPsi_map e]

/-- Order isomorphisms preserve `abIndex`. -/
theorem orderIso_abIndex_map {P Q : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] [PartialOrder Q] [BoundedOrder Q] [Finite Q] [GradeOrder ℕ Q]
    (e : P ≃o Q) : abIndex Q = abIndex P := by
  rw [abIndex_def, abIndex_def, orderIso_extPsi_map e]

/-- When `1 ≤ totalRank P`,
$\mathbf{b} \cdot \iota(\mathrm{ex}\Psi_P) = \sum_{\mathcal{C}_1 = \hat{0}}
\mathrm{Poin}_{P,\mathcal{C}}(y) \cdot \mathrm{wt}_{\mathcal{C}}(\mathbf{a}, \mathbf{b})$. -/
theorem varB_mul_extPsiIota_eq {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] (hr : 1 ≤ totalRank P) [instFT : Fintype (TopChain P)]
    [instDP : DecidablePred (fun C : TopChain P ↦ C.minElem = ⊥)] :
    varB * extPsiIota P =
      ∑ C : TopChain P with C.minElem = ⊥, C.chainPoin • C.wtChain := by
  rw [extPsiIota_def, extPsi_eq_sum, map_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [map_smul, mul_smul_comm]
  by_cases hbot : C.minElem = ⊥
  · simp only [hbot, ↓reduceIte]
    rw [TopChain.wtChain_def,
      varB_mul_iotaLin_wtSet_mem_zero hr ((C.zero_mem_rankSet_iff hr).mpr hbot)]
  · simp only [hbot, ↓reduceIte]
    rw [TopChain.wtChain_def,
      iotaLin_wtSet_notMem_zero hr (mt (C.zero_mem_rankSet_iff hr).mp hbot),
      mul_zero, smul_zero]

end ExtPsiDefs

/-! ### 2. Combinatorial Monomials and $\omega$-Substitution Identity -/

section StatMonSection

/-- The signed edge-label sequence $\lambda_{\mathcal{F}, E} = (\lambda'_0, \dots, \lambda'_n)$:
$\lambda'_0 = 0$ and for `1 ≤ j ≤ totalRank P`, $\lambda'_j = -\lambda_j$ if $j \in E$ and
$\lambda_j$ otherwise. -/
def signedEdgeLabel {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) : ℕ → ℤ
  | 0 => 0
  | j + 1 =>
    if h : j < totalRank P then
      if j + 1 ∈ E then -(F.edgeLabel lam ⟨j, h⟩ : ℤ) else (F.edgeLabel lam ⟨j, h⟩ : ℤ)
    else 0

/-- `signedEdgeLabel F lam E 0 = 0`. -/
@[simp]
theorem signedEdgeLabel_zero {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) :
    signedEdgeLabel F lam E 0 = 0 := by
  rw [signedEdgeLabel]

/-- Evaluation of `signedEdgeLabel` at `j + 1` when `j < totalRank P`. -/
@[simp]
theorem signedEdgeLabel_succ_of_lt {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) {j : ℕ} (hj : j < totalRank P) :
    signedEdgeLabel F lam E (j + 1) =
      if j + 1 ∈ E then -(F.edgeLabel lam ⟨j, hj⟩ : ℤ) else (F.edgeLabel lam ⟨j, hj⟩ : ℤ) := by
  simp [signedEdgeLabel, hj]

private def statCond {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) (i : ℕ) : Prop :=
  if i + 1 ∈ E then signedEdgeLabel F lam E i < signedEdgeLabel F lam E (i + 1)
  else signedEdgeLabel F lam E i ≤ signedEdgeLabel F lam E (i + 1)

private noncomputable instance instDecidableStatCond {P : Type*} [PartialOrder P]
    [BoundedOrder P] [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ)
    (i : ℕ) : Decidable (statCond F lam E i) :=
  inferInstanceAs (Decidable (if i + 1 ∈ E then _ else _))

/-- Combinatorial monomial $\mathrm{StatMon}_{\mathcal{F}, E}(\mathbf{a}, \mathbf{b})$ with
tie-breaking when adjacent edge labels coincide: at index `i`, tests strict `<` when `i + 1 ∈ E`
and `≤` when `i + 1 ∉ E`. -/
noncomputable def statMon {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) : AbAlgebra :=
  ((List.range (totalRank P)).map fun i ↦
    if statCond F lam E i then varA else varB).prod

/-- Unfolding equation for `statMon`. -/
theorem statMon_def {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) :
    statMon F lam E = ((List.range (totalRank P)).map fun i ↦
      if (if i + 1 ∈ E then signedEdgeLabel F lam E i < signedEdgeLabel F lam E (i + 1)
          else signedEdgeLabel F lam E i ≤ signedEdgeLabel F lam E (i + 1))
      then varA else varB).prod := by
  rw [statMon]; rfl

/-- Literal signed-descent monomial using weak inequality `≤` at every index `i`, without
strict-inequality tie-breaking when adjacent negated labels coincide. -/
noncomputable def statMonLiteral {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) : AbAlgebra :=
  ((List.range (totalRank P)).map fun i ↦
    if signedEdgeLabel F lam E i ≤ signedEdgeLabel F lam E (i + 1) then varA else varB).prod

/-- Unfolding equation for `statMonLiteral`. -/
theorem statMonLiteral_def {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) :
    statMonLiteral F lam E = ((List.range (totalRank P)).map fun i ↦
      if signedEdgeLabel F lam E i ≤ signedEdgeLabel F lam E (i + 1)
      then varA else varB).prod := by
  rw [statMonLiteral]

/-- When `E = ∅`, `statMon` and `statMonLiteral` coincide identically. -/
@[simp]
theorem statMon_empty_eq_statMonLiteral_empty {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) :
    statMon F lam ∅ = statMonLiteral F lam ∅ := by
  simp only [statMon_def, statMonLiteral_def, notMem_empty, ↓reduceIte]

/-- When all edge labels along `F` are positive and no two adjacent labels coincide, `statMon` and
`statMonLiteral` agree for every `E : Finset ℕ`. -/
theorem statMon_eq_statMonLiteral_of_ne {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P)
    (hpos : ∀ (i : ℕ) (hi : i < totalRank P), 0 < F.edgeLabel lam ⟨i, hi⟩)
    (hne : ∀ (i : ℕ) (hi : i + 1 < totalRank P),
      F.edgeLabel lam ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ F.edgeLabel lam ⟨i + 1, hi⟩)
    (E : Finset ℕ) :
    statMon F lam E = statMonLiteral F lam E := by
  rw [statMon_def, statMonLiteral_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  by_cases hi1 : i + 1 ∈ E
  · simp only [hi1, ↓reduceIte]
    have hneq : signedEdgeLabel F lam E i ≠ signedEdgeLabel F lam E (i + 1) := by
      cases i with
      | zero =>
        rw [signedEdgeLabel_zero, signedEdgeLabel_succ_of_lt _ _ _ hi]
        simp only [hi1, ↓reduceIte]
        have hp : (0 : ℤ) < F.edgeLabel lam ⟨0, hi⟩ := Int.natCast_pos.mpr (hpos 0 hi)
        omega
      | succ m =>
        have hm : m < totalRank P := Nat.lt_of_succ_lt hi
        rw [signedEdgeLabel_succ_of_lt _ _ _ hm, signedEdgeLabel_succ_of_lt _ _ _ hi]
        by_cases hm1 : m + 1 ∈ E
        · simp only [hm1, hi1, ↓reduceIte, ne_eq, neg_inj, Int.natCast_inj]
          exact hne m hi
        · simp only [hm1, hi1, ↓reduceIte]
          have hp1 : (0 : ℤ) < F.edgeLabel lam ⟨m, hm⟩ := Int.natCast_pos.mpr (hpos m hm)
          have hp2 : (0 : ℤ) < F.edgeLabel lam ⟨m + 1, hi⟩ := Int.natCast_pos.mpr (hpos (m + 1) hi)
          omega
    simp only [lt_iff_le_and_ne, hneq, ne_eq, not_false_eq_true, and_true]
  · simp only [hi1, ↓reduceIte]

/-- Shifting every edge label by `+ 1` leaves `statMon F lam E` unchanged. -/
@[simp]
theorem statMon_shiftPosLabel {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) :
    statMon F (shiftPosLabel lam) E = statMon F lam E := by
  rw [statMon_def, statMon_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  have hedge : ∀ (j : ℕ) (hj : j < totalRank P),
      F.edgeLabel (shiftPosLabel lam) ⟨j, hj⟩ = F.edgeLabel lam ⟨j, hj⟩ + 1 := fun j hj ↦ by
    rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def, shiftPosLabel_apply]
  cases i with
  | zero =>
    rw [signedEdgeLabel_zero, signedEdgeLabel_zero,
      signedEdgeLabel_succ_of_lt _ _ _ hi, signedEdgeLabel_succ_of_lt _ _ _ hi, hedge 0 hi]
    by_cases h1 : 1 ∈ E <;> simp only [h1, ↓reduceIte] <;> split_ifs <;> first | rfl | omega
  | succ m =>
    have hm : m < totalRank P := Nat.lt_of_succ_lt hi
    rw [signedEdgeLabel_succ_of_lt _ _ _ hm, signedEdgeLabel_succ_of_lt _ _ _ hi,
      signedEdgeLabel_succ_of_lt _ _ _ hm, signedEdgeLabel_succ_of_lt _ _ _ hi,
      hedge m hm, hedge (m + 1) hi]
    by_cases hm1 : m + 1 ∈ E <;> by_cases hm2 : m + 1 + 1 ∈ E <;>
      simp only [hm1, hm2, ↓reduceIte] <;> split_ifs <;> first | rfl | omega

/-- Explicit description of `statMon F lam ∅` in terms of `F.desSet lam`: letter `0` is `varA`
and for `1 ≤ i < totalRank P`, letter `i` is `varB` iff `i ∈ F.desSet lam`. -/
theorem statMon_empty_letter_eq {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) :
    statMon F lam ∅ = ((List.range (totalRank P)).map fun i ↦
      if i = 0 then varA else if i ∈ F.desSet lam then varB else varA).prod := by
  rw [statMon_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  simp only [notMem_empty, ↓reduceIte]
  cases i with
  | zero =>
    rw [signedEdgeLabel_zero, signedEdgeLabel_succ_of_lt _ _ _ hi]
    simp
  | succ m =>
    have hm : m < totalRank P := Nat.lt_of_succ_lt hi
    rw [signedEdgeLabel_succ_of_lt _ _ _ hm, signedEdgeLabel_succ_of_lt _ _ _ hi]
    simp only [notMem_empty, ↓reduceIte, Int.ofNat_le, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    have hdes : m + 1 ∈ F.desSet lam ↔
        F.edgeLabel lam ⟨m + 1, hi⟩ < F.edgeLabel lam ⟨m, hm⟩ := by
      have hm' : m < totalRank P - 1 := by omega
      simpa using (MaxChain.succ_mem_desSet_iff (F := F) (lam := lam) (i := ⟨m, hm'⟩))
    by_cases h : F.edgeLabel lam ⟨m, hm⟩ ≤ F.edgeLabel lam ⟨m + 1, hi⟩
    · have hnot : m + 1 ∉ F.desSet lam := by rw [hdes]; omega
      simp [h, hnot]
    · have hmem : m + 1 ∈ F.desSet lam := by rw [hdes]; omega
      simp [h, hmem]

/-- When `1 ≤ totalRank P`, `statMon F lam ∅` starts with `varA`. -/
theorem statMon_empty_eq_varA_mul {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (hr : 1 ≤ totalRank P) :
    statMon F lam ∅ = varA * abWord ((List.range (totalRank P - 1)).map fun i ↦
      decide (i + 1 ∈ F.desSet lam)) := by
  rw [statMon_empty_letter_eq, abWord_def, List.map_map]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : totalRank P ≠ 0)
  rw [hm, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map,
    Nat.succ_sub_one]
  simp only [↓reduceIte]
  refine congrArg (varA * ·.prod) (List.map_congr_left fun i _ ↦ ?_)
  dsimp only [Function.comp_apply]
  by_cases hmem : i + 1 ∈ F.desSet lam <;> simp [hmem, varA_def, varB_def]

private def flipLetter (prev cur w : Bool) : Bool :=
  match prev, cur with
  | false, false => w
  | true, false => false
  | false, true => true
  | true, true => !w

private def flipBoolList (n : ℕ) (prev : Bool) (d E : ℕ → Bool) (k : ℕ) : List Bool :=
  (List.range n).map fun j ↦
    flipLetter (if j = 0 then prev else E (k + j - 1)) (E (k + j)) (d (k + j))

private noncomputable def flipProd (n : ℕ) (prev : Bool) (d E : ℕ → Bool) (k : ℕ) : AbAlgebra :=
  abWord (flipBoolList n prev d E k)

private lemma flipProd_zero (prev : Bool) (d E : ℕ → Bool) (k : ℕ) :
    flipProd 0 prev d E k = 1 := by
  simp [flipProd, flipBoolList]

private lemma flipProd_succ (n : ℕ) (prev : Bool) (d E : ℕ → Bool) (k : ℕ) :
    flipProd (n + 1) prev d E k =
      (if flipLetter prev (E k) (d k) then varB else varA) *
        flipProd n (E k) d E (k + 1) := by
  rw [flipProd, flipBoolList, List.range_succ_eq_map, List.map_cons, abWord_def, List.map_cons,
    List.prod_cons, add_zero]
  simp only [↓reduceIte]
  congr 1
  · cases flipLetter prev (E k) (d k) <;> simp [varA_def, varB_def]
  · rw [flipProd, flipBoolList, abWord_def]
    simp only [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
    dsimp only [Function.comp_apply]
    cases j with
    | zero => simp
    | succ r =>
      have h1 : k + (r + 1 + 1) - 1 = k + 1 + (r + 1) - 1 := by omega
      have h2 : k + (r + 1 + 1) = k + 1 + (r + 1) := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [h1, h2]

private lemma flipProd_congr (n : ℕ) (prev : Bool) (d : ℕ → Bool) {E₁ E₂ : ℕ → Bool} (k : ℕ)
    (h : ∀ j, j < n → E₁ (k + j) = E₂ (k + j)) :
    flipProd n prev d E₁ k = flipProd n prev d E₂ k := by
  rw [flipProd, flipProd, abWord_def, abWord_def, flipBoolList, flipBoolList,
    List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j hj ↦ ?_)
  rw [List.mem_range] at hj
  dsimp only [Function.comp_apply]
  have hj1 : E₁ (k + j) = E₂ (k + j) := h j hj
  cases j with
  | zero =>
    rw [add_zero] at hj1
    simp [hj1]
  | succ r =>
    have hj0 : E₁ (k + r) = E₂ (k + r) := h r (by omega)
    have hsub : k + (r + 1) - 1 = k + r := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [hsub, hj0, hj1]

private lemma statMon_eq_flipProd {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) :
    statMon F lam E =
      flipProd (totalRank P) false
        (fun x ↦ if x = 0 then false else decide (x ∈ F.desSet lam))
        (fun j ↦ decide (j + 1 ∈ E)) 0 := by
  rw [statMon_def, flipProd, flipBoolList, abWord_def, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j hj ↦ ?_)
  rw [List.mem_range] at hj
  dsimp only [Function.comp_apply]
  simp only [zero_add]
  cases j with
  | zero =>
    rw [signedEdgeLabel_zero, signedEdgeLabel_succ_of_lt _ _ _ hj]
    by_cases h1 : 1 ∈ E <;> simp [h1, flipLetter, varA_def, varB_def]
  | succ m =>
    have hm : m < totalRank P := Nat.lt_of_succ_lt hj
    rw [signedEdgeLabel_succ_of_lt _ _ _ hm, signedEdgeLabel_succ_of_lt _ _ _ hj]
    have hdes : m + 1 ∈ F.desSet lam ↔
        F.edgeLabel lam ⟨m + 1, hj⟩ < F.edgeLabel lam ⟨m, hm⟩ := by
      simpa using (MaxChain.succ_mem_desSet_iff (F := F) (lam := lam) (i := ⟨m, by omega⟩))
    have hsub : m + 1 - 1 + 1 = m + 1 := by omega
    rw [hsub]
    have hnonneg : ∀ x y : ℕ, -(x : ℤ) ≤ (y : ℤ) := fun x y ↦ by omega
    have hneg : ∀ x y : ℕ, ¬ ((x : ℤ) < -(y : ℤ)) := fun x y ↦ by omega
    by_cases hd : m + 1 ∈ F.desSet lam
    · have hlt := hdes.mp hd
      by_cases hm1 : m + 1 ∈ E <;> by_cases hm2 : m + 1 + 1 ∈ E <;>
        simp [hm1, hm2, hd, flipLetter, varA_def, varB_def, hlt, Nat.not_le.mpr hlt, hnonneg, hneg]
    · have hle : F.edgeLabel lam ⟨m, hm⟩ ≤ F.edgeLabel lam ⟨m + 1, hj⟩ :=
        Nat.le_of_not_lt fun h ↦ hd (hdes.mpr h)
      by_cases hm1 : m + 1 ∈ E <;> by_cases hm2 : m + 1 + 1 ∈ E <;>
        simp [hm1, hm2, hd, flipLetter, varA_def, varB_def, hle, Nat.not_lt.mpr hle, hnonneg, hneg]

private noncomputable def sumFlipProd (n : ℕ) (prev : Bool) (d : ℕ → Bool) (k : ℕ) : AbAlgebra :=
  ∑ E ∈ (Finset.Icc (k + 1) (k + n)).powerset,
    ((X : ℤ[X]) ^ E.card) • flipProd n prev d (fun j ↦ decide (j + 1 ∈ E)) k

private lemma sumFlipProd_zero (prev : Bool) (d : ℕ → Bool) (k : ℕ) :
    sumFlipProd 0 prev d k = 1 := by
  simp [sumFlipProd, flipProd_zero]

private lemma sumFlipProd_succ (n : ℕ) (prev : Bool) (d : ℕ → Bool) (k : ℕ) :
    sumFlipProd (n + 1) prev d k =
      (if flipLetter prev false (d k) then varB else varA) * sumFlipProd n false d (k + 1) +
        (X : ℤ[X]) • ((if flipLetter prev true (d k) then varB else varA) *
          sumFlipProd n true d (k + 1)) := by
  let A := Finset.Icc (k + 1 + 1) (k + 1 + n)
  have hkA : k + 1 ∉ A := by simp [A]
  have hIcc : Finset.Icc (k + 1) (k + (n + 1)) = insert (k + 1) A := by
    ext x; simp only [A, Finset.mem_Icc, Finset.mem_insert]; omega
  have hdisj : Disjoint A.powerset (A.powerset.image (insert (k + 1))) :=
    Finset.disjoint_left.mpr fun _ hE hE' ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hE'
      exact hkA (Finset.mem_powerset.mp hE (Finset.mem_insert_self _ _))
  rw [sumFlipProd, hIcc, Finset.powerset_insert, Finset.sum_union hdisj,
    Finset.sum_image fun E₁ h₁ E₂ h₂ h ↦ by
      rw [← Finset.erase_insert fun hm ↦ hkA (Finset.mem_powerset.mp h₁ hm), h,
        Finset.erase_insert fun hm ↦ hkA (Finset.mem_powerset.mp h₂ hm)]]
  congr 1
  · rw [sumFlipProd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    rw [flipProd_succ, decide_eq_false (fun hm ↦ hkA (Finset.mem_powerset.mp hE hm)), mul_smul_comm]
  · rw [sumFlipProd, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hnot : k + 1 ∉ E := fun hm ↦ hkA (Finset.mem_powerset.mp hE hm)
    rw [Finset.card_insert_of_notMem hnot, pow_add, pow_one, mul_comm _ (X : ℤ[X]), ← smul_smul,
      flipProd_succ, decide_eq_true (Finset.mem_insert_self _ _), mul_smul_comm]
    refine congrArg ((X : ℤ[X]) • ·) (congrArg (((X : ℤ[X]) ^ E.card) • ·)
      (congrArg (_ * ·) (flipProd_congr n true d (k + 1) fun j _ ↦ ?_)))
    simp only [Finset.mem_insert, show k + 1 + j + 1 ≠ k + 1 by omega, false_or]

private lemma sumFlipProd_omega_strong :
    ∀ n : ℕ, ∀ (d : ℕ → Bool) (k : ℕ),
      (sumFlipProd n false d k + (X : ℤ[X]) • sumFlipProd n true d k =
        (1 + (X : ℤ[X])) • omegaSub (abWord ((List.range n).map fun j ↦ d (k + j)))) ∧
      (0 < n → d k = false →
        sumFlipProd n false d k = omegaSub (abWord ((List.range n).map fun j ↦ d (k + j)))) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d k
    cases n with
    | zero =>
      exact ⟨by simp [sumFlipProd_zero, add_smul], fun h _ ↦ absurd h (by omega)⟩
    | succ m =>
      have hlist' : ∀ k₀ r, (List.range (r + 1)).map (fun j ↦ d (k₀ + j)) =
          d k₀ :: (List.range r).map (fun j ↦ d (k₀ + 1 + j)) := fun k₀ r ↦ by
        rw [List.range_succ_eq_map, List.map_cons, add_zero, List.map_map]
        exact congrArg (d k₀ :: ·) (List.map_congr_left fun j _ ↦ by
          dsimp only [Function.comp_apply]; congr 1; omega)
      obtain ⟨ih_sum, ih_false⟩ := ih m (Nat.lt_succ_self m) d (k + 1)
      by_cases hdk : d k = false
      · have hsame : sumFlipProd (m + 1) true d k = sumFlipProd (m + 1) false d k := by
          simp [sumFlipProd_succ, hdk, flipLetter]
        have hmain : sumFlipProd (m + 1) false d k =
            omegaSub (abWord ((List.range (m + 1)).map fun j ↦ d (k + j))) := by
          cases m with
          | zero => simp [sumFlipProd_succ, sumFlipProd_zero, hdk, flipLetter]
          | succ m' =>
            by_cases hdk1 : d (k + 1) = false
            · have hsame1 : sumFlipProd (m' + 1) true d (k + 1) =
                  sumFlipProd (m' + 1) false d (k + 1) := by
                simp [sumFlipProd_succ, hdk1, flipLetter]
              rw [sumFlipProd_succ, hdk]
              simp only [flipLetter, Bool.false_eq_true, ↓reduceIte]
              rw [hsame1, ← smul_mul_assoc, ← add_mul, ih_false (Nat.succ_pos _) hdk1,
                hlist' k (m' + 1), hdk, hlist' (k + 1) m', hdk1,
                abWord_cons_false, abWord_cons_false, abWord_cons_false,
                omegaSub_varA_mul_varA_mul]
            · have hdk1' : d (k + 1) = true := Bool.eq_true_of_not_eq_false hdk1
              obtain ⟨ih2, _⟩ := ih m' (by omega) d (k + 1 + 1)
              have hS1 : sumFlipProd (m' + 1) false d (k + 1) = varB * ((1 + (X : ℤ[X])) •
                  omegaSub (abWord ((List.range m').map fun j ↦ d (k + 1 + 1 + j)))) := by
                rw [sumFlipProd_succ, hdk1']; simp only [flipLetter, ↓reduceIte]
                rw [← mul_smul_comm, ← mul_add, ih2]
              have hS2 : sumFlipProd (m' + 1) true d (k + 1) = varA * ((1 + (X : ℤ[X])) •
                  omegaSub (abWord ((List.range m').map fun j ↦ d (k + 1 + 1 + j)))) := by
                rw [sumFlipProd_succ, hdk1']
                simp only [flipLetter, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [← mul_smul_comm, ← mul_add, ih2]
              rw [sumFlipProd_succ, hdk]
              simp only [flipLetter, Bool.false_eq_true, ↓reduceIte]
              rw [hS1, hS2, hlist' k (m' + 1), hdk, hlist' (k + 1) m', hdk1',
                abWord_cons_false, abWord_cons_true, omegaSub_varA_mul_varB_mul,
                mul_smul_comm (1 + (X : ℤ[X])) varB, mul_smul_comm (1 + (X : ℤ[X])) varA,
                ← mul_assoc varA varB, ← smul_mul_assoc (1 + (X : ℤ[X])) (varA * varB),
                mul_smul_comm (1 + (X : ℤ[X])) varA, mul_smul_comm (1 + (X : ℤ[X])) varB,
                smul_smul, ← mul_assoc varB varA,
                ← smul_mul_assoc ((X : ℤ[X]) * (1 + X)) (varB * varA), ← add_mul]
        exact ⟨by rw [hsame, hmain, add_smul, one_smul], fun _ _ ↦ hmain⟩
      · have hdk' : d k = true := Bool.eq_true_of_not_eq_false hdk
        refine ⟨?_, fun _ h ↦ absurd h (by simp [hdk'])⟩
        rw [hlist' k m, hdk', abWord_cons_true, omegaSub_varB_mul, sumFlipProd_succ,
          sumFlipProd_succ]
        simp only [hdk', flipLetter, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [← mul_smul_comm (X : ℤ[X]) varB, ← mul_add varB,
          ← mul_smul_comm (X : ℤ[X]) varA, ← mul_add varA, ih_sum,
          mul_smul_comm, mul_smul_comm, smul_smul, mul_comm (X : ℤ[X]) (1 + (X : ℤ[X])),
          ← smul_smul, ← smul_add, ← smul_mul_assoc, ← add_mul]

/-- Combinatorial $\omega$-substitution identity for every maximal chain `F` and edge labeling
`lam`: summing $y^{|E|} \cdot \mathrm{StatMon}_{\mathcal{F}, E}(\mathbf{a}, \mathbf{b})$ over
all $E \subseteq \{1, \dots, n\}$ equals $\omega(\mathrm{StatMon}_{\mathcal{F}, \emptyset})$. -/
theorem sum_statMon_eq_omegaSub {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) :
    ∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset,
        ((X : ℤ[X]) ^ E.card) • statMon F lam E =
      omegaSub (statMon F lam ∅) := by
  let d : ℕ → Bool := fun x ↦ if x = 0 then false else decide (x ∈ F.desSet lam)
  have hsum : (∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset,
      ((X : ℤ[X]) ^ E.card) • statMon F lam E) = sumFlipProd (totalRank P) false d 0 := by
    simp only [sumFlipProd, zero_add]
    exact Finset.sum_congr rfl fun E _ ↦ by rw [statMon_eq_flipProd]
  have hab : abWord ((List.range (totalRank P)).map fun j ↦ d (0 + j)) = statMon F lam ∅ := by
    rw [statMon_empty_letter_eq, abWord_def, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    dsimp only [Function.comp_apply, d]; simp only [zero_add]
    by_cases hi0 : i = 0 <;> by_cases hdes : i ∈ F.desSet lam <;>
      simp [hi0, hdes, varA_def, varB_def]
  rw [hsum, ← hab]
  cases hr : totalRank P with
  | zero => simp [sumFlipProd_zero]
  | succ m => exact (sumFlipProd_omega_strong (m + 1) d 0).2 (Nat.succ_pos _) (by simp [d])

/-- Every word coefficient of `∑ E, (X ^ E.card) • statMon F lam E` has nonnegative polynomial
coefficients. -/
theorem abWordCoeff_sum_statMon_nonneg {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) (w : List Bool) (k : ℕ) :
    0 ≤ (abWordCoeff
      (∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset, ((X : ℤ[X]) ^ E.card) • statMon F lam E)
      w).coeff k := by
  rw [abWordCoeff_sum, ← lcoeff_apply, map_sum]
  refine Finset.sum_nonneg fun E _ ↦ ?_
  rw [lcoeff_apply, statMon_eq_flipProd, flipProd, abWordCoeff_smul, abWordCoeff_abWord]
  split_ifs with heq
  · rw [mul_one, coeff_X_pow]
    split_ifs <;> norm_num
  · simp

end StatMonSection

end Papers.arxiv_2406_18932
