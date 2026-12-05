module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stephan Mertens, "Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph",
arXiv:2408.08053 (v1), https://arxiv.org/abs/2408.08053. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_08053.TransferMatrix

import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Transfer-Matrix `extend` Algorithms, Kink Signatures, Ternary Encoding, and CRT Recovery

Vertex-by-vertex `extend` algorithms for grid, cylinder, and torus domination polynomials,
kink-signature recurrences, base-3 signature encoding, and Chinese Remainder Theorem recovery.

## Main declarations

- **Kink signatures**: `IsKinkSignature`, `isKinkSignature_zero`, `isKinkSignature_of_le`,
  `isKinkSignature_self`, `kinkSigCount`, `kinkSigCount_kink`, `kinkSigCount_recurrence`,
  `kinkSigCount_le_card_gridSignature_succ`, `kinkSigCount_le_three_mul_card_gridSignature`.
- **Grid `extend`**: `extendOcc`, `extendUnocc`, `isKinkSignature_extendOcc`,
  `isKinkSignature_extendUnocc`, `stepGridCol`, `stepGridPrefix`, `stepGridRow`,
  `gridDomPolyAlgo`, `stepGridRow_support`, `stepGridRow_eq_mulVec`,
  `gridDomPolyAlgo_eq_sum_gridTransferMatrix`, `gridDomPolyAlgo_eq_dominationPolynomial`.
- **Cylinder and torus `extend`**: `extendCylOcc`, `extendCylUnocc`,
  `isCyclicSignature_extendCylOcc_last`, `isCyclicSignature_extendCylUnocc_last`, `stepCylCol`,
  `stepCylPrefix`, `stepCylRow`, `cylDomPolyAlgo`, `stepCylRow_support`, `stepCylRow_eq_mulVec`,
  `cylDomPolyAlgo_eq_sum_cylTransferMatrix`, `cylDomPolyAlgo_eq_dominationPolynomial`,
  `torusDomPolyAlgo`, `torusDomPolyAlgo_eq_trace`, `torusDomPolyAlgo_eq_dominationPolynomial`.
- **Ternary & CRT**: `VertexState.toNat`, `ternaryEncode`, `ternaryEncode_lt`,
  `ternaryEncode_injective`, `coeff_dominationPolynomial_nonneg`,
  `coeff_dominationPolynomial_le_two_pow`, `coeff_dominationPolynomial_lt_two_pow`,
  `poly_eq_of_map_zmod_eq`, `dominationPolynomial_eq_of_map_zmod_eq`,
  `chineseRemainder_recover_dominationPolynomial`, `poly_mapRingHom_chineseRemainder`.

## Source correspondence

Corresponds to `grid_dominance.tex` (`arXiv:2408.08053v1`),
Section `\label{sec:algorithm}` (Figures `\label{fig:kink}`–`\label{fig:loop}`, lines 560–756)
and Appendix `\label{sec:n_signatures}` (`\label{eq:pell-c}`, lines 1233–1244).
-/

@[expose] public section

namespace Papers.arxiv_2408_08053

open SimpleGraph
open scoped SimpleGraph

/-! ### 1. Kink Signatures and Cardinality Recurrence -/

section KinkSignatures

/-- A **kink signature** of length `m` with kink at 0-indexed column `c` (`0 ≤ c ≤ m`) satisfies
`ValidPair (σ i) (σ ⟨i.1 + 1, h⟩)` at all adjacent pairs except across `(c - 1, c)`. -/
def IsKinkSignature {m : ℕ} (c : ℕ) (σ : Fin m → VertexState) : Prop :=
  ∀ (i : Fin m) (h : (i : ℕ) + 1 < m), (i : ℕ) + 1 ≠ c → ValidPair (σ i) (σ ⟨i.1 + 1, h⟩)

lemma isKinkSignature_def {m : ℕ} (c : ℕ) (σ : Fin m → VertexState) : IsKinkSignature c σ =
    ∀ (i : Fin m) (h : (i : ℕ) + 1 < m), (i : ℕ) + 1 ≠ c → ValidPair (σ i) (σ ⟨i.1 + 1, h⟩) := rfl

lemma isKinkSignature_iff {m : ℕ} (c : ℕ) (σ : Fin m → VertexState) :
    IsKinkSignature c σ ↔ ∀ (i : Fin m) (h : (i : ℕ) + 1 < m),
      (i : ℕ) + 1 ≠ c → ValidPair (σ i) (σ ⟨i.1 + 1, h⟩) := Iff.rfl

/-- Decidability of `IsKinkSignature`. -/
instance instDecidablePredIsKinkSignature (m c : ℕ) : DecidablePred (@IsKinkSignature m c) :=
  fun σ ↦ decidable_of_iff' _ (isKinkSignature_iff c σ)

/-- At `c = 0`, kink signatures coincide with grid signatures. -/
@[simp] theorem isKinkSignature_zero {m : ℕ} (σ : Fin m → VertexState) :
    IsKinkSignature 0 σ ↔ IsGridSignature σ := by simp [isKinkSignature_iff, isGridSignature_iff]

/-- Whenever `m ≤ c`, kink signatures coincide with grid signatures. -/
theorem isKinkSignature_of_le {m c : ℕ} (hmc : m ≤ c) (σ : Fin m → VertexState) :
    IsKinkSignature c σ ↔ IsGridSignature σ :=
  ⟨fun h ↦ (isGridSignature_iff _).mpr fun i hi ↦ (isKinkSignature_iff _ _).mp h i hi (by omega),
   fun h i hi _ ↦ (isGridSignature_iff _).mp h i hi⟩

/-- At `c = m`, kink signatures coincide with grid signatures. -/
@[simp] theorem isKinkSignature_self {m : ℕ} (σ : Fin m → VertexState) :
    IsKinkSignature m σ ↔ IsGridSignature σ := isKinkSignature_of_le le_rfl σ

/-- Every grid signature is a kink signature for every `c`. -/
theorem IsGridSignature.isKinkSignature {m : ℕ} {σ : Fin m → VertexState}
    (h : IsGridSignature σ) (c : ℕ) : IsKinkSignature c σ :=
  fun i hi _ ↦ (isGridSignature_iff _).mp h i hi

/-- The number $a_c(m)$ of kink signatures of length `m` with kink at 0-indexed column `c`. -/
def kinkSigCount (c m : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Fin m → VertexState ↦ IsKinkSignature c σ).card

lemma kinkSigCount_def (c m : ℕ) : kinkSigCount c m =
    (Finset.univ.filter fun σ : Fin m → VertexState ↦ IsKinkSignature c σ).card := rfl

/-- `kinkSigCount 0 m` equals the number of grid signatures of length `m`. -/
@[simp] theorem kinkSigCount_zero (m : ℕ) : kinkSigCount 0 m = Fintype.card (GridSignature m) := by
  rw [kinkSigCount_def, Fintype.card_subtype]; congr 1; ext σ; simp

/-- For `m ≤ c`, `kinkSigCount c m` equals the number of grid signatures of length `m`. -/
theorem kinkSigCount_of_le {c m : ℕ} (hmc : m ≤ c) :
    kinkSigCount c m = Fintype.card (GridSignature m) := by
  rw [kinkSigCount_def, Fintype.card_subtype]; congr 1; ext σ; simp only [isKinkSignature_of_le hmc]

/-- `kinkSigCount m m` equals the number of grid signatures of length `m`. -/
@[simp] theorem kinkSigCount_self (m : ℕ) : kinkSigCount m m = Fintype.card (GridSignature m) :=
  kinkSigCount_of_le le_rfl

private lemma card_gridSignature_zero : Fintype.card (GridSignature 0) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨gridAllCovered 0, fun σ ↦ Subtype.ext (Subsingleton.elim σ.1 _)⟩

private lemma isGridSignature_cons_iff {m : ℕ} (a : VertexState) (σ : Fin (m + 1) → VertexState) :
    IsGridSignature (Fin.cons a σ) ↔ ValidPair a (σ 0) ∧ IsGridSignature σ := by
  rw [isGridSignature_iff, isGridSignature_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (Nat.one_lt_succ_succ m), fun i hi ↦ ?_⟩,
    fun ⟨ha, hσ⟩ i hi ↦ ?_⟩
  · have hs : (⟨i.succ.1 + 1, Nat.succ_lt_succ hi⟩ : Fin (m + 2)) =
        (⟨i.1 + 1, hi⟩ : Fin (m + 1)).succ := Fin.ext rfl
    have h' := h i.succ (Nat.succ_lt_succ hi); rwa [hs, Fin.cons_succ, Fin.cons_succ] at h'
  · cases i using Fin.cases with
    | zero => simpa using ha
    | succ j =>
      have hj : j.1 + 1 < m + 1 := by simp at hi; omega
      have hs : (⟨j.succ.1 + 1, hi⟩ : Fin (m + 2)) = (⟨j.1 + 1, hj⟩ : Fin (m + 1)).succ :=
        Fin.ext rfl
      rw [hs, Fin.cons_succ, Fin.cons_succ]; exact hσ j hj

private def gridSigStart (n : ℕ) (s : VertexState) : ℕ :=
  (Finset.univ.filter fun σ : GridSignature (n + 1) ↦ σ.1 0 = s).card

private lemma card_gridSignature_succ_eq_sum_start (n : ℕ) :
    Fintype.card (GridSignature (n + 1)) =
      gridSigStart n .uncovered + gridSigStart n .covered + gridSigStart n .occupied := by
  have hp := Finset.card_eq_sum_card_fiberwise (f := fun σ : GridSignature (n + 1) ↦ σ.1 0)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hu : (Finset.univ : Finset VertexState) = {.uncovered, .covered, .occupied} := rfl
  rw [← Finset.card_univ, hp, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [gridSigStart]; omega

private lemma gridSigStart_succ_step (n : ℕ) :
    gridSigStart (n + 1) .uncovered = gridSigStart n .uncovered + gridSigStart n .covered ∧
      gridSigStart (n + 1) .covered = Fintype.card (GridSignature (n + 1)) ∧
      gridSigStart (n + 1) .occupied = gridSigStart n .covered + gridSigStart n .occupied := by
  have hc : ∀ (σ : GridSignature (n + 2)), Fin.cons (σ.1 0) (fun i ↦ σ.1 i.succ) = σ.1 :=
    fun σ ↦ funext fun i ↦ i.cases rfl (fun _ ↦ rfl)
  have hbij : ∀ s : VertexState, gridSigStart (n + 1) s =
      (Finset.univ.filter fun σ : GridSignature (n + 1) ↦ ValidPair s (σ.1 0)).card := fun s ↦
    Finset.card_bij (fun σ _ ↦ ⟨fun i ↦ σ.1 i.succ,
        ((isGridSignature_cons_iff (σ.1 0) (fun i ↦ σ.1 i.succ)).mp (hc σ ▸ σ.2)).2⟩)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2 ▸
        ((isGridSignature_cons_iff (σ.1 0) (fun i ↦ σ.1 i.succ)).mp (hc σ ▸ σ.2)).1⟩)
      (fun σ₁ hσ₁ σ₂ hσ₂ h ↦ Subtype.ext <| funext fun i ↦ i.cases
        ((Finset.mem_filter.mp hσ₁).2.trans (Finset.mem_filter.mp hσ₂).2.symm)
        (fun j ↦ congrFun (congrArg Subtype.val h) j))
      (fun σ hσ ↦ ⟨⟨Fin.cons s σ.1, (isGridSignature_cons_iff s σ.1).mpr
          ⟨(Finset.mem_filter.mp hσ).2, σ.2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Subtype.ext (funext fun i ↦ by simp)⟩)
  have hsp : ∀ s a b : VertexState, a ≠ b → (∀ x, ValidPair s x ↔ x = a ∨ x = b) →
      gridSigStart (n + 1) s = gridSigStart n a + gridSigStart n b := fun s a b hab hv ↦ by
    have hf : (Finset.univ.filter fun σ : GridSignature (n + 1) ↦ ValidPair s (σ.1 0)) =
        (Finset.univ.filter fun σ ↦ σ.1 0 = a) ∪ (Finset.univ.filter fun σ ↦ σ.1 0 = b) := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; exact hv _
    rw [hbij s, hf, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]; rfl
  refine ⟨hsp .uncovered .uncovered .covered (by decide) (fun x ↦ by cases x <;> simp), ?_,
    hsp .occupied .covered .occupied (by decide) (fun x ↦ by cases x <;> simp)⟩
  rw [hbij .covered, show (Finset.univ.filter fun σ : GridSignature (n + 1) ↦
    ValidPair .covered (σ.1 0)) = Finset.univ by ext σ; simp, Finset.card_univ]

private lemma card_gridSignature_add_two (m : ℕ) :
    Fintype.card (GridSignature (m + 2)) =
      2 * Fintype.card (GridSignature (m + 1)) + Fintype.card (GridSignature m) := by
  have hs := gridSigStart_succ_step m
  have hcov : gridSigStart m .covered = Fintype.card (GridSignature m) := by
    cases m with
    | zero =>
      rw [card_gridSignature_zero, gridSigStart, Finset.card_eq_one]
      exact ⟨gridAllCovered 1, Finset.ext fun σ ↦ by
        simp [Subtype.ext_iff, funext_iff, Fin.forall_fin_one]⟩
    | succ k => exact (gridSigStart_succ_step k).2.1
  rw [card_gridSignature_succ_eq_sum_start (m + 1), hs.1, hs.2.1, hs.2.2,
    card_gridSignature_succ_eq_sum_start m, hcov]; omega

private lemma card_gridSignature_le_succ (m : ℕ) :
    Fintype.card (GridSignature m) ≤ Fintype.card (GridSignature (m + 1)) :=
  Fintype.card_le_of_injective (fun σ ↦ ⟨Fin.cons .covered σ.1, by
    rw [isGridSignature_iff]; intro i hi; cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have hj : j.1 + 1 < m := by simp at hi; omega
      have hs : (⟨j.succ.1 + 1, hi⟩ : Fin (m + 1)) = (⟨j.1 + 1, hj⟩ : Fin m).succ := Fin.ext rfl
      rw [hs, Fin.cons_succ, Fin.cons_succ]; exact (isGridSignature_iff _).mp σ.2 j hj⟩)
    (fun _ _ h ↦ Subtype.ext <| funext fun j ↦ by
      simpa [Fin.cons_succ] using congrFun (congrArg Subtype.val h) j.succ)

private def kinkSplitEquiv {c m : ℕ} (hcm : c ≤ m) :
    {σ : Fin m → VertexState // IsKinkSignature c σ} ≃ GridSignature c × GridSignature (m - c) where
  toFun σ :=
    (⟨fun i ↦ σ.1 ⟨i.1, lt_of_lt_of_le i.2 hcm⟩, fun i hi ↦
        (isKinkSignature_iff _ _).mp σ.2 ⟨i.1, lt_of_lt_of_le i.2 hcm⟩
          (lt_of_lt_of_le hi hcm) (ne_of_lt hi)⟩,
     ⟨fun j ↦ σ.1 ⟨c + j.1, by omega⟩, fun j hj ↦ by
        simpa [Nat.add_assoc] using (isKinkSignature_iff _ _).mp σ.2 ⟨c + j.1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)⟩)
  invFun p :=
    ⟨fun k ↦ if hk : k.1 < c then p.1.1 ⟨k.1, hk⟩ else p.2.1 ⟨k.1 - c, by omega⟩, fun i hi hne ↦ by
      dsimp only; by_cases hic : i.1 + 1 < c
      · simp only [show i.1 < c by omega, hic, ↓reduceDIte]
        exact (isGridSignature_iff _).mp p.1.2 ⟨i.1, by omega⟩ hic
      · have hlt : i.1 - c + 1 < m - c := by omega
        have heq : (⟨i.1 - c + 1, hlt⟩ : Fin (m - c)) = ⟨i.1 + 1 - c, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [show ¬ i.1 < c by omega, hic, ↓reduceDIte, ← heq]
        exact (isGridSignature_iff _).mp p.2.2 ⟨i.1 - c, by omega⟩ hlt⟩
  left_inv σ := Subtype.ext <| funext fun k ↦ by
    dsimp only; split_ifs with hk
    · rfl
    · exact congrArg σ.1 (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (Subtype.ext <| funext fun i ↦ by simp [i.2])
    (Subtype.ext <| funext fun j ↦ by simp [show ¬ c + j.1 < c by omega])

/-- Multiplicative splitting of `kinkSigCount c m` for `c ≤ m`: $a_c(m) = a(c) \cdot a(m - c)$. -/
theorem kinkSigCount_eq_mul_of_le {c m : ℕ} (hcm : c ≤ m) :
    kinkSigCount c m = Fintype.card (GridSignature c) * Fintype.card (GridSignature (m - c)) := by
  rw [kinkSigCount_def, ← Fintype.card_subtype, Fintype.card_congr (kinkSplitEquiv hcm),
    Fintype.card_prod]

/-- Kink-step jump $a_c(c + 1) = 3 a_c(c)$ at the kink column. -/
theorem kinkSigCount_kink (c : ℕ) : kinkSigCount c (c + 1) = 3 * kinkSigCount c c := by
  have h1 : Fintype.card (GridSignature 1) = 3 := by
    have heq : (Finset.univ : Finset (Fin 1 → VertexState)).filter IsGridSignature = Finset.univ :=
      Finset.filter_eq_self.mpr fun σ _ i hi ↦ absurd hi (by have := i.2; omega)
    rw [Fintype.card_subtype, heq, Finset.card_univ, Fintype.card_fun, card_vertexState,
      Fintype.card_fin]; norm_num
  rw [kinkSigCount_eq_mul_of_le (Nat.le_succ c), show c + 1 - c = 1 by omega, h1,
    kinkSigCount_self, mul_comm]

/-- Complete piecewise recurrence for `kinkSigCount c`. -/
theorem kinkSigCount_recurrence (c m : ℕ) :
    kinkSigCount c (m + 2) =
      if m + 1 = c then 3 * kinkSigCount c (m + 1)
      else 2 * kinkSigCount c (m + 1) + kinkSigCount c m := by
  split_ifs with h
  · subst h; exact kinkSigCount_kink (m + 1)
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [kinkSigCount_of_le (by omega), kinkSigCount_of_le (by omega),
        kinkSigCount_of_le (by omega), card_gridSignature_add_two m]
    · rw [kinkSigCount_eq_mul_of_le (by omega), kinkSigCount_eq_mul_of_le (by omega),
        kinkSigCount_eq_mul_of_le (by omega), show m + 2 - c = (m - c) + 2 by omega,
        show m + 1 - c = (m - c) + 1 by omega, card_gridSignature_add_two (m - c)]; ring

/-- Inserting `.covered` at the kink embeds kink signatures of length `m` into grid signatures of
length `m + 1`, proving $a_c(m) \le a(m + 1)$. -/
theorem kinkSigCount_le_card_gridSignature_succ (c m : ℕ) :
    kinkSigCount c m ≤ Fintype.card (GridSignature (m + 1)) := by
  by_cases hcm : c ≤ m
  · rw [kinkSigCount_eq_mul_of_le hcm, ← Fintype.card_prod]
    let f : GridSignature c × GridSignature (m - c) → GridSignature (m + 1) := fun ⟨σL, σR⟩ ↦
      ⟨fun k ↦ if hk : k.1 < c then σL.1 ⟨k.1, hk⟩
        else if heq : k.1 = c then .covered else σR.1 ⟨k.1 - (c + 1), by omega⟩, by
        rw [isGridSignature_iff]; intro i hi; dsimp only
        split_ifs with h1 h2 h3 h4 <;> try omega
        · exact (isGridSignature_iff _).mp σL.2 ⟨i.1, h1⟩ h2
        · exact validPair_covered_right _
        · exact validPair_covered_left _
        · have hlt_i : i.1 - (c + 1) < m - c := by omega
          have hlt_s : i.1 - (c + 1) + 1 < m - c := by omega
          have heq : (⟨i.1 - (c + 1) + 1, hlt_s⟩ : Fin (m - c)) =
              ⟨i.1 + 1 - (c + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          exact heq ▸ (isGridSignature_iff _).mp σR.2 ⟨i.1 - (c + 1), hlt_i⟩ hlt_s⟩
    refine Fintype.card_le_of_injective f fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext
      (Subtype.ext <| funext fun i ↦ by
        simpa [f, i.2] using congrFun (congrArg Subtype.val h) ⟨i.1, by omega⟩)
      (Subtype.ext <| funext fun j ↦ by
        simpa [f, show ¬ c + 1 + j.1 < c by omega, show c + 1 + j.1 ≠ c by omega] using
          congrFun (congrArg Subtype.val h) ⟨c + 1 + j.1, by omega⟩)
  · rw [kinkSigCount_of_le (by omega)]; exact card_gridSignature_le_succ m

/-- For every kink position `c` and width `m`, $a_c(m) \le 3 a(m)$. -/
theorem kinkSigCount_le_three_mul_card_gridSignature (c m : ℕ) :
    kinkSigCount c m ≤ 3 * Fintype.card (GridSignature m) := by
  refine (kinkSigCount_le_card_gridSignature_succ c m).trans ?_
  cases m with
  | zero =>
    have h1 : Fintype.card (GridSignature 1) = 3 := by
      simpa [card_gridSignature_zero] using kinkSigCount_kink 0
    rw [h1, card_gridSignature_zero]
  | succ k => rw [card_gridSignature_add_two k]; have := card_gridSignature_le_succ k; omega

end KinkSignatures

/-! ### 2. Generic Transfer-Row Engine (`private`) -/

section GenericRowEngine

private def IsHSig {m : ℕ} (H : SimpleGraph (Fin m)) (σ : Fin m → VertexState) : Prop :=
  ∀ u v : Fin m, H.Adj u v → ValidPair (σ u) (σ v)

private instance instDecidablePredIsHSig {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    DecidablePred (IsHSig H) :=
  fun σ ↦ decidable_of_iff' (∀ u v : Fin m, H.Adj u v → ValidPair (σ u) (σ v)) Iff.rfl

private lemma isHSig_pathGraph_iff {m : ℕ} (σ : Fin m → VertexState) :
    IsHSig (pathGraph m) σ ↔ IsGridSignature σ := (isGridSignature_iff_pathGraph σ).symm

private lemma isHSig_cycleGraph_iff {m : ℕ} (σ : Fin m → VertexState) :
    IsHSig (cycleGraph m) σ ↔ IsCyclicSignature σ := by rw [isCyclicSignature_iff]; rfl

private def hExtendOcc {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (c : Fin m) (σ : Fin m → VertexState) : Fin m → VertexState := fun i ↦
  if i = c then .occupied
  else if H.Adj c i ∧ i.1 < c.1 ∧ σ i = .uncovered then .covered else σ i

private def hExtendUnocc {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (c : Fin m) (σ : Fin m → VertexState) : Option (Fin m → VertexState) :=
  if σ c = .uncovered then none
  else some fun i ↦ if i = c then
      if σ c = .occupied ∨ ∃ j : Fin m, H.Adj c j ∧ j.1 < c.1 ∧ σ j = .occupied
      then .covered else .uncovered
    else σ i

private noncomputable def hStepCol {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (c : Fin m) (state : (Fin m → VertexState) → Polynomial ℤ) :
    (Fin m → VertexState) → Polynomial ℤ := fun τ ↦
  (∑ σ ∈ Finset.univ.filter (fun σ ↦ hExtendUnocc H c σ = some τ), state σ) +
    Polynomial.X * ∑ σ ∈ Finset.univ.filter (fun σ ↦ hExtendOcc H c σ = τ), state σ

private noncomputable def hStepPrefix {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    ℕ → ((Fin m → VertexState) → Polynomial ℤ) → (Fin m → VertexState) → Polynomial ℤ
  | 0, state => state
  | k + 1, state =>
      if hk : k < m then hStepCol H ⟨k, hk⟩ (hStepPrefix H k state) else hStepPrefix H k state

private def IsHKinkSig {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) (σ : Fin m → VertexState) :
    Prop := ∀ u v : Fin m, H.Adj u v → (u.1 < k ↔ v.1 < k) → ValidPair (σ u) (σ v)

private lemma isHKinkSig_of_le {m : ℕ} (H : SimpleGraph (Fin m)) {k : ℕ} (hmk : m ≤ k)
    (σ : Fin m → VertexState) : IsHKinkSig H k σ ↔ IsHSig H σ :=
  ⟨fun h u v huv ↦ h u v huv (by simp [lt_of_lt_of_le u.2 hmk, lt_of_lt_of_le v.2 hmk]),
    fun h u v huv _ ↦ h u v huv⟩

private lemma isHKinkSig_hExtendOcc {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {c : Fin m} {s : Fin m → VertexState} (hs : IsHKinkSig H c.1 s) :
    IsHKinkSig H (c.1 + 1) (hExtendOcc H c s) := by
  intro u v huv heq; wlog hle : u.1 ≤ v.1 generalizing u v
  · exact validPair_symm (this v u huv.symm heq.symm (by omega))
  by_cases hvc : v.1 = c.1
  · obtain rfl : v = c := Fin.ext hvc
    have hu : u.1 < v.1 := lt_of_le_of_ne hle (fun h ↦ H.ne_of_adj huv (Fin.ext h))
    have hu_ne : hExtendOcc H v s u ≠ .uncovered := by
      simp only [hExtendOcc, Fin.ne_of_lt hu, ↓reduceIte, huv.symm, hu, true_and]
      split_ifs with h <;> simp [h]
    rw [show hExtendOcc H v s v = .occupied by simp [hExtendOcc]]
    cases hval : hExtendOcc H v s u <;> simp_all
  · by_cases hv_lt : v.1 < c.1
    · have hu_lt : u.1 < c.1 := by omega
      have horig := hs u v huv (by simp [hu_lt, hv_lt])
      simp only [hExtendOcc, Fin.ne_of_lt hu_lt, Fin.ne_of_lt hv_lt, ↓reduceIte]
      split_ifs <;> simp_all
    · have hge_u : c.1 + 1 ≤ u.1 := by have : ¬ u.1 < c.1 + 1 := mt heq.mp (by omega); omega
      simp only [hExtendOcc, show u ≠ c from fun h ↦ by omega, show v ≠ c from fun h ↦ by omega,
        show ¬ u.1 < c.1 by omega, show ¬ v.1 < c.1 by omega, ↓reduceIte, false_and, and_false]
      exact hs u v huv (by simp [show ¬ u.1 < c.1 by omega, hv_lt])

private lemma isHKinkSig_hExtendUnocc {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {c : Fin m} {s τ : Fin m → VertexState} (hs : IsHKinkSig H c.1 s)
    (hext : hExtendUnocc H c s = some τ) : IsHKinkSig H (c.1 + 1) τ := by
  by_cases hunc : s c = .uncovered
  · simp [hExtendUnocc, hunc] at hext
  · simp only [hExtendUnocc, hunc, ↓reduceIte, Option.some.injEq] at hext; subst hext
    intro u v huv heq; wlog hle : u.1 ≤ v.1 generalizing u v
    · exact validPair_symm (this v u huv.symm heq.symm (by omega))
    by_cases hvc : v.1 = c.1
    · obtain rfl : v = c := Fin.ext hvc
      have hu : u.1 < v.1 := lt_of_le_of_ne hle (fun h ↦ H.ne_of_adj huv (Fin.ext h))
      simp only [Fin.ne_of_lt hu, ↓reduceIte]; split_ifs with hcov
      · exact validPair_covered_right _
      · have hsu : s u ≠ .occupied := fun hocc ↦ hcov (Or.inr ⟨u, huv.symm, hu, hocc⟩)
        cases hval : s u <;> simp_all
    · have hu_ne : u ≠ c := fun h ↦ by
        subst h; simp only [show u.1 < u.1 + 1 by omega, true_iff] at heq; omega
      simp only [hu_ne, show v ≠ c from fun h ↦ hvc (congrArg Fin.val h), ↓reduceIte]
      exact hs u v huv (by
        have h1 : u.1 < c.1 ↔ u.1 < c.1 + 1 := by omega
        have h2 : v.1 < c.1 ↔ v.1 < c.1 + 1 := by omega
        exact h1.trans (heq.trans h2.symm))

private lemma hStepCol_linear {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] (c : Fin m) (f : ι → (Fin m → VertexState) → Polynomial ℤ)
    (a : ι → Polynomial ℤ) (τ : Fin m → VertexState) :
    hStepCol H c (fun s ↦ ∑ i : ι, f i s * a i) τ = ∑ i : ι, hStepCol H c (f i) τ * a i := by
  simp only [hStepCol, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ.filter _), Finset.sum_comm (s := Finset.univ.filter _),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [add_mul, Finset.sum_mul, mul_assoc]

private lemma hStepPrefix_linear {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] (k : ℕ) (f : ι → (Fin m → VertexState) → Polynomial ℤ)
    (a : ι → Polynomial ℤ) (τ : Fin m → VertexState) :
    hStepPrefix H k (fun s ↦ ∑ i : ι, f i s * a i) τ = ∑ i : ι, hStepPrefix H k (f i) τ * a i := by
  induction k generalizing τ with
  | zero => rfl
  | succ k ih =>
    dsimp only [hStepPrefix]; split_ifs
    · rw [show hStepPrefix H k (fun s ↦ ∑ i, f i s * a i) =
          fun s ↦ ∑ i, hStepPrefix H k (f i) s * a i from funext ih, hStepCol_linear]
    · exact ih τ

private def hRowState {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ)
    (σ : Fin m → VertexState) (R : Finset (Fin m)) : Fin m → VertexState := fun i ↦
  if i.1 < k then
    if i ∈ R then .occupied
    else if σ i = .occupied ∨ ∃ j ∈ R, H.Adj i j then .covered else .uncovered
  else σ i

private def hValidR (m k : ℕ) (σ : Fin m → VertexState) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun R : Finset (Fin m) ↦
    (∀ i ∈ R, i.1 < k) ∧ (∀ i : Fin m, i.1 < k → σ i = .uncovered → i ∈ R)

private lemma hExtendOcc_hRowState {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {k : ℕ} (hk : k < m) (σ : Fin m → VertexState) (R : Finset (Fin m)) :
    hExtendOcc H ⟨k, hk⟩ (hRowState H k σ R) = hRowState H (k + 1) σ (insert ⟨k, hk⟩ R) := by
  ext i; by_cases hic : i = ⟨k, hk⟩
  · subst hic; simp [hExtendOcc, hRowState]
  · have hne : i.1 ≠ k := fun h ↦ hic (Fin.ext h)
    by_cases hi : i.1 < k
    · simp only [hExtendOcc, hic, ↓reduceIte, hRowState, hi, show i.1 < k + 1 by omega,
        Finset.mem_insert, false_or]
      by_cases hm : i ∈ R
      · simp [hm]
      · by_cases hcov : σ i = .occupied ∨ ∃ j ∈ R, H.Adj i j
        · have h1 : σ i = .occupied ∨ ∃ j, (j = ⟨k, hk⟩ ∨ j ∈ R) ∧ H.Adj i j :=
            hcov.elim Or.inl (fun ⟨j, hj, hadj⟩ ↦ Or.inr ⟨j, Or.inr hj, hadj⟩)
          simp only [hm, ↓reduceIte, hcov, h1]; simp
        · have hcov' := not_or.mp hcov; simp [hm, hcov'.1, hcov'.2, H.adj_comm i ⟨k, hk⟩]
    · simp [hExtendOcc, hic, hRowState, hi, show ¬ i.1 < k + 1 by omega]

private lemma hExtendUnocc_hRowState {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {k : ℕ} (hk : k < m) (σ : Fin m → VertexState) {R : Finset (Fin m)}
    (hR : ∀ i ∈ R, i.1 < k) (hunc : σ ⟨k, hk⟩ ≠ .uncovered) :
    hExtendUnocc H ⟨k, hk⟩ (hRowState H k σ R) = some (hRowState H (k + 1) σ R) := by
  have hc : hRowState H k σ R ⟨k, hk⟩ = σ ⟨k, hk⟩ := by simp [hRowState]
  simp only [hExtendUnocc, hc, hunc, ↓reduceIte, Option.some.injEq]; ext i
  by_cases hic : i = ⟨k, hk⟩
  · subst hic
    have hex : (∃ j : Fin m, H.Adj ⟨k, hk⟩ j ∧ j.1 < k ∧ hRowState H k σ R j = .occupied) ↔
        ∃ j ∈ R, H.Adj ⟨k, hk⟩ j :=
      ⟨fun ⟨j, hadj, hj, hjocc⟩ ↦ ⟨j, (by
          simp only [hRowState, hj, ↓reduceIte] at hjocc
          split_ifs at hjocc with hm
          exact hm), hadj⟩,
       fun ⟨j, hjR, hadj⟩ ↦ ⟨j, hadj, hR j hjR, by simp [hRowState, hR j hjR, hjR]⟩⟩
    have hor : (σ ⟨k, hk⟩ = .occupied ∨
        ∃ j : Fin m, H.Adj ⟨k, hk⟩ j ∧ j.1 < k ∧ hRowState H k σ R j = .occupied) ↔
        (σ ⟨k, hk⟩ = .occupied ∨ ∃ j ∈ R, H.Adj ⟨k, hk⟩ j) := or_congr_right hex
    have hcR : (⟨k, hk⟩ : Fin m) ∉ R := fun hm ↦ Nat.lt_irrefl k (hR _ hm)
    simp only [↓reduceIte]
    by_cases h1 : σ ⟨k, hk⟩ = .occupied ∨ ∃ j ∈ R, H.Adj ⟨k, hk⟩ j
    · simp only [hor.mpr h1, ↓reduceIte]; simp [hRowState, hcR, h1]
    · simp only [mt hor.mp h1, ↓reduceIte]; simp [hRowState, hcR, h1]
  · have hne : i.1 ≠ k := fun h ↦ hic (Fin.ext h)
    simp only [hic, ↓reduceIte, hRowState, show i.1 < k + 1 ↔ i.1 < k by omega]

private lemma sum_filter_comm_eq {α β : Type*} [Fintype α] [DecidableEq α]
    (V : Finset β) (f : α → Prop) [DecidablePred f] (g : β → α) (w : β → Polynomial ℤ) :
    (∑ s ∈ Finset.univ.filter f, ∑ R ∈ V, if g R = s then w R else 0) =
      ∑ R ∈ V, if f (g R) then w R else 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_eq_single (g R)]
  · simp
  · intro s _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hStepPrefix_basis_eq {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (σ : Fin m → VertexState) (k : ℕ) (hk : k ≤ m) (τ : Fin m → VertexState) :
    hStepPrefix H k (fun s ↦ if s = σ then 1 else 0) τ =
      ∑ R ∈ hValidR m k σ, if hRowState H k σ R = τ then Polynomial.X ^ R.card else 0 := by
  classical
  induction k generalizing τ with
  | zero =>
    have hv0 : hValidR m 0 σ = {∅} := by
      ext R; simp only [hValidR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, _⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
          have := h1 i hi; omega,
        fun h ↦ h ▸ ⟨fun _ hi ↦ by simp at hi, fun _ hi ↦ by omega⟩⟩
    have hr0 : hRowState H 0 σ ∅ = σ := funext fun i ↦ by simp [hRowState]
    rw [hStepPrefix, hv0, Finset.sum_singleton, hr0, Finset.card_empty, pow_zero]; simp [eq_comm]
  | succ k ih =>
    have hk' : k < m := hk; let c : Fin m := ⟨k, hk'⟩
    have hstep : hStepPrefix H (k + 1) (fun s ↦ if s = σ then 1 else 0) τ =
        (∑ R ∈ hValidR m k σ,
          if hExtendUnocc H c (hRowState H k σ R) = some τ then Polynomial.X ^ R.card else 0) +
        (∑ R ∈ hValidR m k σ,
          if hExtendOcc H c (hRowState H k σ R) = τ then Polynomial.X ^ (R.card + 1) else 0) := by
      dsimp only [hStepPrefix]; split_ifs
      rw [hStepCol]
      have ih' : ∀ s, hStepPrefix H k (fun x ↦ if x = σ then 1 else 0) s =
          ∑ R ∈ hValidR m k σ, if hRowState H k σ R = s then Polynomial.X ^ R.card else 0 :=
        ih (by omega)
      simp_rw [ih']; congr 1
      · exact sum_filter_comm_eq (hValidR m k σ) (fun s ↦ hExtendUnocc H c s = some τ)
          (hRowState H k σ) (fun R ↦ Polynomial.X ^ R.card)
      · simp_rw [Finset.mul_sum]
        have heq : (∑ s ∈ Finset.univ.filter (fun s ↦ hExtendOcc H c s = τ),
            ∑ R ∈ hValidR m k σ, (Polynomial.X : Polynomial ℤ) *
              if hRowState H k σ R = s then Polynomial.X ^ R.card else 0) =
            ∑ s ∈ Finset.univ.filter (fun s ↦ hExtendOcc H c s = τ),
            ∑ R ∈ hValidR m k σ,
              if hRowState H k σ R = s then Polynomial.X ^ (R.card + 1) else 0 :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun R _ ↦ by
            split_ifs <;> simp [pow_succ']
        rw [heq]; exact sum_filter_comm_eq (hValidR m k σ) (fun s ↦ hExtendOcc H c s = τ)
          (hRowState H k σ) (fun R ↦ Polynomial.X ^ (R.card + 1))
    rw [hstep]
    have hocc_bij : (∑ R ∈ hValidR m k σ,
        if hExtendOcc H c (hRowState H k σ R) = τ then (Polynomial.X : Polynomial ℤ) ^ (R.card + 1)
        else 0) = ∑ R' ∈ (hValidR m (k + 1) σ).filter (c ∈ ·),
          if hRowState H (k + 1) σ R' = τ then Polynomial.X ^ R'.card else 0 := by
      refine Finset.sum_bij (fun R _ ↦ insert c R) ?_ ?_ ?_ ?_
      · intro R hR; have hR' := (Finset.mem_filter.mp hR).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun i hi ↦ (Finset.mem_insert.mp hi).elim
              (fun heq ↦ by subst heq; exact Nat.lt_succ_self k)
              (fun hm ↦ Nat.lt_succ_of_lt (hR'.1 i hm)),
           fun i hi hu ↦ if hic : i = c then hic ▸ Finset.mem_insert_self _ _
            else Finset.mem_insert_of_mem
              (hR'.2 i (by have : i.1 ≠ k := fun h ↦ hic (Fin.ext h); omega) hu)⟩⟩,
          Finset.mem_insert_self _ _⟩
      · intro R₁ hR₁ R₂ hR₂ heq
        exact Finset.erase_insert (fun hm ↦ Nat.lt_irrefl k ((Finset.mem_filter.mp hR₁).2.1 c hm)) ▸
          Finset.erase_insert (fun hm ↦ Nat.lt_irrefl k ((Finset.mem_filter.mp hR₂).2.1 c hm)) ▸
          congrArg (·.erase c) heq
      · intro R' hR'; rcases Finset.mem_filter.mp hR' with ⟨hR'v, hcR'⟩
        have hR'' := (Finset.mem_filter.mp hR'v).2
        refine ⟨R'.erase c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (fun i hi ↦ by
            have hm := Finset.mem_erase.mp hi
            have hne : i.1 ≠ k := fun h ↦ hm.1 (Fin.ext h)
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hR''.1 i hm.2)) hne),
          fun i hi hu ↦ Finset.mem_erase.mpr
            ⟨Fin.ne_of_lt hi, hR''.2 i (Nat.lt_succ_of_lt hi) hu⟩⟩,
          Finset.insert_erase hcR'⟩
      · intro R hR; have hR' := (Finset.mem_filter.mp hR).2.1
        rw [hExtendOcc_hRowState H hk' σ R,
          Finset.card_insert_of_notMem fun hm ↦ Nat.lt_irrefl k (hR' c hm)]
    rw [hocc_bij]
    by_cases hunc : σ c = .uncovered
    · have hu_empty : (hValidR m (k + 1) σ).filter (c ∉ ·) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun R' hR' hc ↦
          hc ((Finset.mem_filter.mp hR').2.2 c (Nat.lt_succ_self k) hunc)
      have hu_zero : (∑ R ∈ hValidR m k σ,
          if hExtendUnocc H c (hRowState H k σ R) = some τ then
            (Polynomial.X : Polynomial ℤ) ^ R.card else 0) = 0 :=
        Finset.sum_eq_zero fun R _ ↦ by
          have : hRowState H k σ R c = .uncovered := by simp [hRowState, c, hunc]
          simp [hExtendUnocc, this]
      rw [hu_zero, zero_add,
        ← Finset.sum_filter_add_sum_filter_not (hValidR m (k + 1) σ) (c ∈ ·),
        hu_empty, Finset.sum_empty, add_zero]
    · have hu_eq : (∑ R ∈ hValidR m k σ,
          if hExtendUnocc H c (hRowState H k σ R) = some τ then
            (Polynomial.X : Polynomial ℤ) ^ R.card else 0) =
          ∑ R' ∈ (hValidR m (k + 1) σ).filter (c ∉ ·),
            if hRowState H (k + 1) σ R' = τ then Polynomial.X ^ R'.card else 0 := by
        have hfilt : hValidR m k σ = (hValidR m (k + 1) σ).filter (c ∉ ·) := by
          ext R; simp only [hValidR, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun i hi ↦ Nat.lt_succ_of_lt (h1 i hi), fun i hi hu ↦ ?_⟩,
            fun hcR ↦ Nat.lt_irrefl k (h1 c hcR)⟩,
            fun ⟨⟨h1, h2⟩, hcR⟩ ↦ ⟨fun i hi ↦ by
              have hne : i ≠ c := fun h ↦ hcR (h ▸ hi)
              have := h1 i hi; have : i.1 ≠ k := fun h ↦ hne (Fin.ext h); omega,
              fun i hi hu ↦ h2 i (Nat.lt_succ_of_lt hi) hu⟩⟩
          by_cases hic : i = c
          · subst hic; exact absurd hu hunc
          · exact h2 i (by have : i.1 ≠ k := fun h ↦ hic (Fin.ext h); omega) hu
        rw [hfilt]; refine Finset.sum_congr rfl fun R hR ↦ ?_
        rw [hExtendUnocc_hRowState H hk' σ
          (fun i hi ↦ ((Finset.mem_filter.mp (hfilt ▸ hR)).2.1 i hi)) hunc]
        simp only [Option.some.injEq]
      rw [hu_eq, add_comm, Finset.sum_filter_add_sum_filter_not]

private lemma hStepPrefix_basis_m_eq {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (σ τ : Fin m → VertexState) :
    hStepPrefix H m (fun s ↦ if s = σ then 1 else 0) τ =
      if IsHSig H τ ∧ IsCompatible H τ σ then Polynomial.X ^ occCount τ else 0 := by
  classical
  rw [hStepPrefix_basis_eq H σ m le_rfl τ]
  let R₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ τ i = .occupied
  have hvp_row : ∀ R u v, H.Adj u v → ValidPair (hRowState H m σ R u) (hRowState H m σ R v) := by
    have hside : ∀ R a b, H.Adj a b → hRowState H m σ R a = .uncovered →
        hRowState H m σ R b ≠ .occupied := by
      intro R a b hab ha; by_cases haR : a ∈ R
      · simp [hRowState, a.2, haR] at ha
      · have hno : ¬ ∃ j ∈ R, H.Adj a j := by
          simp only [hRowState, a.2, haR, ↓reduceIte] at ha
          split_ifs at ha with hcov; exact fun hex ↦ hcov (Or.inr hex)
        have hbR : b ∉ R := fun h ↦ hno ⟨b, h, hab⟩
        simp [hRowState, b.2, hbR]; split_ifs <;> simp
    intro R u v huv; rw [validPair_iff]
    exact ⟨fun ⟨hu, hv⟩ ↦ hside R u v huv hu hv, fun ⟨hu, hv⟩ ↦ hside R v u huv.symm hv hu⟩
  have hiff : ∀ R : Finset (Fin m), (R ∈ hValidR m m σ ∧ hRowState H m σ R = τ) ↔
      (IsHSig H τ ∧ IsCompatible H τ σ ∧ R = R₀) := fun R ↦ by
    simp only [hValidR, Finset.mem_filter, Finset.mem_univ, true_and, isCompatible_iff, IsHSig]
    constructor
    · rintro ⟨⟨_, hunc⟩, rfl⟩
      refine ⟨fun u v huv ↦ hvp_row R u v huv, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
      · simp [hRowState, i.2, hunc i i.2 hi]
      · by_cases hiR : i ∈ R <;> simp [hRowState, i.2, hiR, hi]
      · simp only [hRowState, i.2, ↓reduceIte] at hi; split_ifs at hi with hiR hcov
        · rcases hcov with h | ⟨j, hjR, hij⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, hij, by simp [hRowState, j.2, hjR]⟩
      · ext i; simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hiR : i ∈ R <;> simp [hRowState, i.2, hiR]; split_ifs <;> simp
    · rintro ⟨hτ, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨⟨fun i _ ↦ i.2, fun i _ hu ↦ by simp [R₀, h1 i hu]⟩, funext fun i ↦ ?_⟩
      simp only [hRowState, i.2, ↓reduceIte, R₀, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hτi : τ i with
      | occupied => simp
      | covered =>
        simp only [reduceCtorEq, ↓reduceIte]
        rcases h3 i hτi with h | ⟨j, hij, hj⟩
        · simp [h]
        · have hex : σ i = .occupied ∨ ∃ j, τ j = .occupied ∧ H.Adj i j := Or.inr ⟨j, hj, hij⟩
          simp [hex]
      | uncovered =>
        have hσi : σ i ≠ .occupied := fun h ↦ by rcases h2 i h with hc | hc <;> simp [hτi] at hc
        have hno : ¬ ∃ j : Fin m, τ j = .occupied ∧ H.Adj i j := by
          rintro ⟨j, hj, hij⟩; exact ((validPair_iff _ _).mp (hτ i j hij)).1 ⟨hτi, hj⟩
        simp [hσi, hno]
  split_ifs with hcond
  · rw [Finset.sum_eq_single R₀]
    · dsimp only [R₀]; rw [occCount_def]; split_ifs with hm
      · rfl
      · exact absurd ((hiff R₀).mpr ⟨hcond.1, hcond.2, rfl⟩).2 hm
    · intro R hR hne; rw [ite_eq_right]; intro hrow; exact absurd ((hiff R).mp ⟨hR, hrow⟩).2.2 hne
    · intro hnmem; rw [ite_eq_right]; intro hrow
      exact absurd ((hiff R₀).mpr ⟨hcond.1, hcond.2, rfl⟩).1 hnmem
  · refine Finset.sum_eq_zero fun R hR ↦ ?_
    rw [ite_eq_right]; intro hrow
    exact hcond ⟨((hiff R).mp ⟨hR, hrow⟩).1, ((hiff R).mp ⟨hR, hrow⟩).2.1⟩

private noncomputable def hTransferMatrix {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    Matrix {σ : Fin m → VertexState // IsHSig H σ}
      {σ : Fin m → VertexState // IsHSig H σ} (Polynomial ℤ) :=
  Matrix.of fun τ σ ↦ if IsCompatible H τ.1 σ.1 then Polynomial.X ^ occCount τ.1 else 0

private lemma hStepPrefix_m_eq_mulVec {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (state : (Fin m → VertexState) → Polynomial ℤ) (hsupp : ∀ σ, ¬ IsHSig H σ → state σ = 0) :
    (∀ τ, ¬ IsHSig H τ → hStepPrefix H m state τ = 0) ∧
      (∀ τ : {σ : Fin m → VertexState // IsHSig H σ},
        hStepPrefix H m state τ.1 = ∑ σ, hTransferMatrix H τ σ * state σ.1) := by
  classical
  have hdecomp : state = fun s ↦ ∑ σ : {σ // IsHSig H σ},
      (if s = σ.1 then (1 : Polynomial ℤ) else 0) * state σ.1 := funext fun s ↦ by
    by_cases hs : IsHSig H s
    · rw [Finset.sum_eq_single (⟨s, hs⟩ : {σ // IsHSig H σ})]
      · simp
      · intro a _ hne; simp [show s ≠ a.1 from fun h ↦ hne (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ (⟨s, hs⟩ : {σ // IsHSig H σ})) h
    · rw [hsupp s hs]; symm; exact Finset.sum_eq_zero fun σ _ ↦ by
        simp [show s ≠ σ.1 from fun heq ↦ hs (heq ▸ σ.2)]
  have hlin : ∀ τ, hStepPrefix H m state τ = ∑ σ : {σ // IsHSig H σ},
      (if IsHSig H τ ∧ IsCompatible H τ σ.1 then Polynomial.X ^ occCount τ else 0) * state σ.1 := by
    intro τ; have hst := congrArg (fun st ↦ hStepPrefix H m st τ) hdecomp
    rw [hst, hStepPrefix_linear]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [hStepPrefix_basis_m_eq]
  refine ⟨fun τ hτ ↦ by rw [hlin τ]; exact Finset.sum_eq_zero fun σ _ ↦ by simp [hτ],
    fun τ ↦ ?_⟩
  rw [hlin τ.1]; exact Finset.sum_congr rfl fun σ _ ↦ by simp [hTransferMatrix, τ.2]

private lemma stepRow_eq_mulVec_of {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    {P : (Fin m → VertexState) → Prop} [DecidablePred P] (hP : ∀ σ, P σ ↔ IsHSig H σ)
    (stepRow : ((Fin m → VertexState) → Polynomial ℤ) → (Fin m → VertexState) → Polynomial ℤ)
    (hstep : stepRow = hStepPrefix H m) (M : Matrix {σ // P σ} {σ // P σ} (Polynomial ℤ))
    (hM : ∀ τ σ, M τ σ = if IsCompatible H τ.1 σ.1 then Polynomial.X ^ occCount τ.1 else 0)
    (state : (Fin m → VertexState) → Polynomial ℤ) (hsupp : ∀ σ, ¬ P σ → state σ = 0) :
    (∀ τ, ¬ P τ → stepRow state τ = 0) ∧
      (∀ τ : {σ // P σ}, stepRow state τ.1 = ∑ σ : {σ // P σ}, M τ σ * state σ.1) := by
  let e : {σ // P σ} ≃ {σ : Fin m → VertexState // IsHSig H σ} := Equiv.subtypeEquivRight hP
  have hs' : ∀ σ, ¬ IsHSig H σ → state σ = 0 := fun σ h ↦ hsupp σ (mt (hP σ).mp h)
  refine ⟨fun τ hτ ↦ hstep ▸ (hStepPrefix_m_eq_mulVec H state hs').1 τ (mt (hP τ).mpr hτ),
    fun τ ↦ ?_⟩
  have hval : (e τ).1 = τ.1 := rfl
  rw [hstep, ← hval, (hStepPrefix_m_eq_mulVec H state hs').2 (e τ), ← e.sum_comp]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simp only [hTransferMatrix, Matrix.of_apply, hM, e, Equiv.subtypeEquivRight_apply]

private lemma domPolyAlgo_eq_sum_transferMatrix {m : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] {P : (Fin m → VertexState) → Prop} [DecidablePred P]
    (hP : ∀ σ, P σ ↔ IsHSig H σ)
    (stepRow : ((Fin m → VertexState) → Polynomial ℤ) → (Fin m → VertexState) → Polynomial ℤ)
    (hstep : stepRow = hStepPrefix H m) (M : Matrix {σ // P σ} {σ // P σ} (Polynomial ℤ))
    (hM : ∀ τ σ, M τ σ = if IsCompatible H τ.1 σ.1 then Polynomial.X ^ occCount τ.1 else 0)
    (initSig : {σ // P σ}) (hinit : initSig.1 = allCovered m) (n : ℕ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Fin m → VertexState ↦ P σ ∧ uncCount σ = 0),
        Nat.iterate stepRow n (fun σ ↦ if σ = allCovered m then 1 else 0) σ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : {σ // P σ} ↦ uncCount σ.1 = 0), (M ^ n) σ initSig := by
  have hit : ∀ k, (∀ σ, ¬ P σ →
        Nat.iterate stepRow k (fun σ ↦ if σ = allCovered m then 1 else 0) σ = 0) ∧
      (∀ τ : {σ // P σ},
        Nat.iterate stepRow k (fun σ ↦ if σ = allCovered m then 1 else 0) τ.1 =
          (M ^ k) τ initSig) := by
    intro k; induction k with
    | zero =>
      refine ⟨fun σ hσ ↦ ?_, fun τ ↦ ?_⟩
      · simp only [Function.iterate_zero_apply]; rw [ite_eq_right]; rintro rfl
        exact (hP _).mpr (fun _ _ _ ↦ validPair_covered_left _) |> (absurd · hσ)
      · simp [Function.iterate_zero_apply, pow_zero, Matrix.one_apply, Subtype.ext_iff, hinit]
    | succ r ihr =>
      have hm := stepRow_eq_mulVec_of H hP stepRow hstep M hM _ ihr.1
      refine ⟨fun σ hσ ↦ ?_, fun τ ↦ ?_⟩
      · rw [Function.iterate_succ_apply']; exact hm.1 σ hσ
      · rw [Function.iterate_succ_apply', hm.2 τ, pow_succ', Matrix.mul_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [ihr.2 σ]
  exact Finset.sum_bij (fun σ hσ ↦ ⟨σ, ((Finset.mem_filter.mp hσ).2).1⟩)
    (fun _ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hσ).2).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun σ hσ ↦ ⟨σ.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2, (Finset.mem_filter.mp hσ).2⟩, rfl⟩)
    (fun σ hσ ↦ (hit n).2 ⟨σ, ((Finset.mem_filter.mp hσ).2).1⟩)

end GenericRowEngine

/-! ### 3. Grid `extend` Subroutine and Full Algorithm -/

section GridAlgorithm

/-- Occupied branch of the grid `extend(σ, c)` subroutine. -/
def extendOcc {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) : Fin m → VertexState := fun i ↦
  if i = c then .occupied else if i.1 + 1 = c.1 ∧ σ i = .uncovered then .covered else σ i

lemma extendOcc_def {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) : extendOcc c σ = fun i ↦
    if i = c then .occupied else if i.1 + 1 = c.1 ∧ σ i = .uncovered then .covered else σ i := rfl

@[simp, grind =] lemma extendOcc_apply_self {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendOcc c σ c = .occupied := by simp [extendOcc]

/-- Unoccupied branch of the grid `extend(σ, c)` subroutine. -/
def extendUnocc {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) : Option (Fin m → VertexState) :=
  if σ c = .uncovered then none
  else some fun i ↦ if i = c then
      if σ c = .occupied ∨
          ∃ _ : 0 < c.1, σ ⟨c.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2⟩ = .occupied
      then .covered else .uncovered
    else σ i

lemma extendUnocc_def {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendUnocc c σ = if σ c = .uncovered then none
      else some fun i ↦ if i = c then
          if σ c = .occupied ∨
              ∃ _ : 0 < c.1, σ ⟨c.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2⟩ = .occupied
          then .covered else .uncovered
        else σ i := rfl

@[simp, grind =] lemma extendUnocc_eq_none_iff {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendUnocc c σ = none ↔ σ c = .uncovered := by
  rw [extendUnocc_def]; split_ifs with h <;> simp [h]

private lemma extendOcc_eq_hExtendOcc {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendOcc c σ = hExtendOcc (pathGraph m) c σ := by
  ext i
  have hadj : ((pathGraph m).Adj c i ∧ i.1 < c.1) ↔ i.1 + 1 = c.1 := by
    rw [pathGraph_adj]; omega
  simp only [extendOcc, hExtendOcc, ← and_assoc, hadj]

private lemma extendUnocc_eq_hExtendUnocc {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendUnocc c σ = hExtendUnocc (pathGraph m) c σ := by
  rw [extendUnocc_def, hExtendUnocc]
  have hex : (∃ _ : 0 < c.1, σ ⟨c.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2⟩ = .occupied) ↔
      ∃ j : Fin m, (pathGraph m).Adj c j ∧ j.1 < c.1 ∧ σ j = .occupied :=
    ⟨fun ⟨hc, hocc⟩ ↦ ⟨⟨c.1 - 1, _⟩, pathGraph_adj.mpr (Or.inr (by dsimp; omega)),
        by dsimp; omega, hocc⟩,
     fun ⟨j, hadj, hj, hocc⟩ ↦ by rw [pathGraph_adj] at hadj; exact ⟨by omega,
       (show j = ⟨c.1 - 1, _⟩ from Fin.ext (by dsimp; omega)) ▸ hocc⟩⟩
  simp [hex]

private lemma isKinkSignature_iff_isHKinkSig_pathGraph {m : ℕ} (k : ℕ)
    (σ : Fin m → VertexState) : IsKinkSignature k σ ↔ IsHKinkSig (pathGraph m) k σ := by
  rw [isKinkSignature_iff, IsHKinkSig]
  refine ⟨fun h u v huv heq ↦ ?_, fun h i hi _ ↦ h i ⟨i.1 + 1, hi⟩ (pathGraph_adj.mpr (Or.inl rfl))
    (by dsimp; omega)⟩
  rw [pathGraph_adj] at huv; rcases huv with huv | hvu
  · exact (Fin.ext huv.symm : v = ⟨u.1 + 1, by omega⟩) ▸ h u (by omega) fun heq_k ↦
      (by rw [← huv, heq_k]; exact lt_irrefl k : ¬ v.1 < k) (heq.mp (by omega))
  · exact validPair_symm ((Fin.ext hvu.symm : u = ⟨v.1 + 1, by omega⟩) ▸ h v (by omega)
      fun heq_k ↦ (by rw [← hvu, heq_k]; exact lt_irrefl k : ¬ u.1 < k) (heq.mpr (by omega)))

/-- `extendOcc` advances a kink signature at column `c` to a kink signature at column `c + 1`. -/
theorem isKinkSignature_extendOcc {m : ℕ} (c : Fin m) {σ : Fin m → VertexState}
    (hσ : IsKinkSignature c.1 σ) : IsKinkSignature (c.1 + 1) (extendOcc c σ) := by
  rw [isKinkSignature_iff_isHKinkSig_pathGraph, extendOcc_eq_hExtendOcc]
  exact isHKinkSig_hExtendOcc (pathGraph m) ((isKinkSignature_iff_isHKinkSig_pathGraph _ _).mp hσ)

/-- `extendUnocc` advances a kink signature at column `c` to a kink signature at `c + 1`. -/
theorem isKinkSignature_extendUnocc {m : ℕ} (c : Fin m) {σ τ : Fin m → VertexState}
    (hσ : IsKinkSignature c.1 σ) (hext : extendUnocc c σ = some τ) :
    IsKinkSignature (c.1 + 1) τ := by
  rw [isKinkSignature_iff_isHKinkSig_pathGraph]; rw [extendUnocc_eq_hExtendUnocc] at hext
  exact isHKinkSig_hExtendUnocc (pathGraph m)
    ((isKinkSignature_iff_isHKinkSig_pathGraph _ _).mp hσ) hext

/-- Single-column transfer operator for the grid graph at column `c`. -/
noncomputable def stepGridCol {m : ℕ} (c : Fin m)
    (state : (Fin m → VertexState) → Polynomial ℤ) : (Fin m → VertexState) → Polynomial ℤ :=
  fun τ ↦ (∑ σ ∈ Finset.univ.filter (fun σ ↦ extendUnocc c σ = some τ), state σ) +
    Polynomial.X * ∑ σ ∈ Finset.univ.filter (fun σ ↦ extendOcc c σ = τ), state σ

lemma stepGridCol_def {m : ℕ} (c : Fin m) (state : (Fin m → VertexState) → Polynomial ℤ) :
    stepGridCol c state = fun τ ↦
      (∑ σ ∈ Finset.univ.filter (fun σ ↦ extendUnocc c σ = some τ), state σ) +
        Polynomial.X * ∑ σ ∈ Finset.univ.filter (fun σ ↦ extendOcc c σ = τ), state σ := rfl

/-- Iterating `stepGridCol` over columns `0, ..., k - 1` of a grid row. -/
noncomputable def stepGridPrefix (m : ℕ) :
    ℕ → ((Fin m → VertexState) → Polynomial ℤ) → (Fin m → VertexState) → Polynomial ℤ
  | 0, state => state
  | k + 1, state =>
      if hk : k < m then stepGridCol ⟨k, hk⟩ (stepGridPrefix m k state)
      else stepGridPrefix m k state

/-- Full row-completion operator for the grid graph (`c = 0, ..., m - 1`). -/
noncomputable def stepGridRow (m : ℕ) (state : (Fin m → VertexState) → Polynomial ℤ) :
    (Fin m → VertexState) → Polynomial ℤ := stepGridPrefix m m state

lemma stepGridRow_def (m : ℕ) (state : (Fin m → VertexState) → Polynomial ℤ) :
    stepGridRow m state = stepGridPrefix m m state := rfl

private lemma stepGridPrefix_eq_hStepPrefix (m k : ℕ)
    (state : (Fin m → VertexState) → Polynomial ℤ) :
    stepGridPrefix m k state = hStepPrefix (pathGraph m) k state := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stepGridPrefix, hStepPrefix]; split_ifs with hk
    · rw [ih]; ext τ
      simp_rw [stepGridCol, hStepCol, extendOcc_eq_hExtendOcc, extendUnocc_eq_hExtendUnocc]
    · exact ih

/-- `stepGridRow m` preserves support within `IsGridSignature`. -/
theorem stepGridRow_support {m : ℕ} (state : (Fin m → VertexState) → Polynomial ℤ)
    (hsupp : ∀ σ, ¬ IsGridSignature σ → state σ = 0)
    (τ : Fin m → VertexState) (hτ : ¬ IsGridSignature τ) : stepGridRow m state τ = 0 :=
  (stepRow_eq_mulVec_of (pathGraph m) (fun σ ↦ (isHSig_pathGraph_iff σ).symm) (stepGridRow m)
    (funext fun st ↦ stepGridPrefix_eq_hStepPrefix m m st) (gridTransferMatrix m)
    (fun _ _ ↦ rfl) state hsupp).1 τ hτ

/-- **Row-completion theorem for the grid**: `stepGridRow m` multiplies by
`gridTransferMatrix m`. -/
theorem stepGridRow_eq_mulVec {m : ℕ} (state : (Fin m → VertexState) → Polynomial ℤ)
    (hsupp : ∀ σ, ¬ IsGridSignature σ → state σ = 0) (τ : GridSignature m) :
    stepGridRow m state τ.1 = ∑ σ : GridSignature m, gridTransferMatrix m τ σ * state σ.1 :=
  (stepRow_eq_mulVec_of (pathGraph m) (fun σ ↦ (isHSig_pathGraph_iff σ).symm) (stepGridRow m)
    (funext fun st ↦ stepGridPrefix_eq_hStepPrefix m m st) (gridTransferMatrix m)
    (fun _ _ ↦ rfl) state hsupp).2 τ

/-- Vertex-by-vertex algorithm computing the domination polynomial of `gridGraph m n`. -/
noncomputable def gridDomPolyAlgo (m n : ℕ) : Polynomial ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → VertexState ↦ IsGridSignature σ ∧ uncCount σ = 0),
    Nat.iterate (stepGridRow m) n (fun σ ↦ if σ = allCovered m then 1 else 0) σ

lemma gridDomPolyAlgo_def (m n : ℕ) : gridDomPolyAlgo m n =
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → VertexState ↦ IsGridSignature σ ∧ uncCount σ = 0),
      Nat.iterate (stepGridRow m) n (fun σ ↦ if σ = allCovered m then 1 else 0) σ := rfl

/-- `gridDomPolyAlgo m n` equals the sum of `(gridTransferMatrix m) ^ n` entries at column
`gridAllCovered m`. -/
theorem gridDomPolyAlgo_eq_sum_gridTransferMatrix (m n : ℕ) :
    gridDomPolyAlgo m n =
      ∑ σ ∈ Finset.univ.filter (fun σ : GridSignature m ↦ uncCount σ.1 = 0),
        ((gridTransferMatrix m) ^ n) σ (gridAllCovered m) :=
  domPolyAlgo_eq_sum_transferMatrix (pathGraph m) (fun σ ↦ (isHSig_pathGraph_iff σ).symm)
    (stepGridRow m) (funext fun st ↦ stepGridPrefix_eq_hStepPrefix m m st)
    (gridTransferMatrix m) (fun _ _ ↦ rfl) (gridAllCovered m) (coe_gridAllCovered m) n

/-- **Correctness of the grid `extend` algorithm**: `gridDomPolyAlgo m n` computes the domination
polynomial of `gridGraph m n`. -/
theorem gridDomPolyAlgo_eq_dominationPolynomial (m n : ℕ) :
    gridDomPolyAlgo m n = (gridGraph m n).dominationPolynomial :=
  (gridDomPolyAlgo_eq_sum_gridTransferMatrix m n).trans
    (dominationPolynomial_gridGraph_eq_sum_pow m n).symm

end GridAlgorithm

/-! ### 4. Cylinder and Torus `extend` Algorithms -/

section CylinderAlgorithm

/-- Occupied branch of the cylinder `extend(σ, c)` subroutine. -/
def extendCylOcc {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) : Fin m → VertexState := fun i ↦
  if i = c then .occupied
  else if (i.1 + 1 = c.1 ∨ (c.1 + 1 = m ∧ 0 < c.1 ∧ i.1 = 0)) ∧ σ i = .uncovered then .covered
  else σ i

lemma extendCylOcc_def {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendCylOcc c σ = fun i ↦ if i = c then .occupied
      else if (i.1 + 1 = c.1 ∨ (c.1 + 1 = m ∧ 0 < c.1 ∧ i.1 = 0)) ∧ σ i = .uncovered then .covered
      else σ i := rfl

/-- Unoccupied branch of the cylinder `extend(σ, c)` subroutine. -/
def extendCylUnocc {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) : Option (Fin m → VertexState) :=
  if σ c = .uncovered then none
  else some fun i ↦ if i = c then
      if σ c = .occupied ∨
          (∃ _ : 0 < c.1, σ ⟨c.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2⟩ = .occupied) ∨
          (c.1 + 1 = m ∧ 0 < c.1 ∧ σ ⟨0, Nat.zero_lt_of_lt c.2⟩ = .occupied)
      then .covered else .uncovered
    else σ i

lemma extendCylUnocc_def {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendCylUnocc c σ = if σ c = .uncovered then none
      else some fun i ↦ if i = c then
          if σ c = .occupied ∨
              (∃ _ : 0 < c.1, σ ⟨c.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2⟩ = .occupied) ∨
              (c.1 + 1 = m ∧ 0 < c.1 ∧ σ ⟨0, Nat.zero_lt_of_lt c.2⟩ = .occupied)
          then .covered else .uncovered
        else σ i := rfl

@[simp, grind =] lemma extendCylUnocc_eq_none_iff {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendCylUnocc c σ = none ↔ σ c = .uncovered := by
  rw [extendCylUnocc_def]; split_ifs with h <;> simp [h]

private lemma cycleGraph_adj_and_lt_iff {m : ℕ} (c i : Fin m) :
    ((cycleGraph m).Adj c i ∧ i.1 < c.1) ↔
      (i.1 + 1 = c.1 ∨ (c.1 + 1 = m ∧ 0 < c.1 ∧ i.1 = 0)) := by
  rcases m with _ | _ | k
  · exact c.elim0
  · simp [Fin.eq_zero c, Fin.eq_zero i]
  · rw [cycleGraph_adj', Fin.sub_def, Fin.sub_def]; dsimp only; constructor
    · rintro ⟨h | h, hlt⟩
      · have hmod : (k + 2 - i.1 + c.1) % (k + 2) = c.1 - i.1 := by
          rw [show k + 2 - i.1 + c.1 = (c.1 - i.1) + (k + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h; left; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; right; omega
    · rintro (h | ⟨h1, h2, h3⟩)
      · refine ⟨Or.inl ?_, by omega⟩
        rw [show k + 2 - i.1 + c.1 = 1 + (k + 2) by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · refine ⟨Or.inr ?_, by omega⟩
        rw [show k + 2 - c.1 + i.1 = 1 by omega]; exact Nat.mod_eq_of_lt (by omega)

private lemma extendCylOcc_eq_hExtendOcc {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendCylOcc c σ = hExtendOcc (cycleGraph m) c σ := by
  ext i; simp only [extendCylOcc, hExtendOcc, ← and_assoc, cycleGraph_adj_and_lt_iff]

private lemma extendCylUnocc_eq_hExtendUnocc {m : ℕ} (c : Fin m) (σ : Fin m → VertexState) :
    extendCylUnocc c σ = hExtendUnocc (cycleGraph m) c σ := by
  rw [extendCylUnocc_def, hExtendUnocc]
  split_ifs with hunc h1 h2 h3
  · rfl
  · rfl
  · exfalso; apply h2
    rcases h1 with hocc | ⟨hc, hocc⟩ | ⟨h1', h2', hocc⟩
    · exact Or.inl hocc
    · let j : Fin m := ⟨c.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2⟩
      have h' := (cycleGraph_adj_and_lt_iff c j).mpr (Or.inl (by dsimp only [j]; omega))
      exact Or.inr ⟨j, h'.1, h'.2, hocc⟩
    · let j : Fin m := ⟨0, Nat.zero_lt_of_lt c.2⟩
      have h' := (cycleGraph_adj_and_lt_iff c j).mpr (Or.inr ⟨h1', h2', rfl⟩)
      exact Or.inr ⟨j, h'.1, h'.2, hocc⟩
  · exfalso; apply h1
    rcases h3 with hocc | ⟨j, hadj, hj, hocc⟩
    · exact Or.inl hocc
    · rcases (cycleGraph_adj_and_lt_iff c j).mp ⟨hadj, hj⟩ with h | ⟨h1', h2', h3'⟩
      · exact Or.inr (Or.inl ⟨by omega,
          (Fin.ext (by dsimp only; omega) : j = ⟨c.1 - 1, _⟩) ▸ hocc⟩)
      · exact Or.inr (Or.inr ⟨h1', h2', (Fin.ext h3' : j = ⟨0, _⟩) ▸ hocc⟩)
  · rfl

private lemma isKinkSignature_imp_isHKinkSig_cycleGraph {m : ℕ} (c : Fin m)
    (hc : c.1 + 1 = m) {σ : Fin m → VertexState} (hσ : IsKinkSignature c.1 σ) :
    IsHKinkSig (cycleGraph m) c.1 σ := by
  intro u v huv heq; rcases m with _ | _ | k
  · exact c.elim0
  · exact absurd huv (by simp [cycleGraph_one_adj])
  · rw [isKinkSignature_iff_isHKinkSig_pathGraph] at hσ
    rcases lt_trichotomy u.1 v.1 with hlt | heq' | hlt
    · rcases (cycleGraph_adj_and_lt_iff v u).mp ⟨huv.symm, hlt⟩ with h | ⟨_, _, h3⟩
      · exact hσ u v (pathGraph_adj.mpr (Or.inl h)) heq
      · exact absurd (heq.mp (by omega)) (by omega)
    · exact absurd (Fin.ext heq') ((cycleGraph (k + 2)).ne_of_adj huv)
    · rcases (cycleGraph_adj_and_lt_iff u v).mp ⟨huv, hlt⟩ with h | ⟨_, _, h3⟩
      · exact hσ u v (pathGraph_adj.mpr (Or.inr h)) heq
      · exact absurd (heq.mpr (by omega)) (by omega)

/-- Completing the final column `c` (`c.1 + 1 = m`) via `extendCylOcc` yields a cyclic signature. -/
theorem isCyclicSignature_extendCylOcc_last {m : ℕ} (c : Fin m) (hc : c.1 + 1 = m)
    {σ : Fin m → VertexState} (hσ : IsKinkSignature c.1 σ) :
    IsCyclicSignature (extendCylOcc c σ) := by
  rw [← isHSig_cycleGraph_iff, ← isHKinkSig_of_le (cycleGraph m) (by omega : m ≤ c.1 + 1),
    extendCylOcc_eq_hExtendOcc]
  exact isHKinkSig_hExtendOcc (cycleGraph m) (isKinkSignature_imp_isHKinkSig_cycleGraph c hc hσ)

/-- Completing the final column `c` (`c.1 + 1 = m`) via `extendCylUnocc` yields a cyclic
signature. -/
theorem isCyclicSignature_extendCylUnocc_last {m : ℕ} (c : Fin m) (hc : c.1 + 1 = m)
    {σ τ : Fin m → VertexState} (hσ : IsKinkSignature c.1 σ)
    (hext : extendCylUnocc c σ = some τ) : IsCyclicSignature τ := by
  rw [← isHSig_cycleGraph_iff, ← isHKinkSig_of_le (cycleGraph m) (by omega : m ≤ c.1 + 1)]
  rw [extendCylUnocc_eq_hExtendUnocc] at hext
  exact isHKinkSig_hExtendUnocc (cycleGraph m)
    (isKinkSignature_imp_isHKinkSig_cycleGraph c hc hσ) hext

/-- Single-column transfer operator for the cylinder graph at column `c`. -/
noncomputable def stepCylCol {m : ℕ} (c : Fin m)
    (state : (Fin m → VertexState) → Polynomial ℤ) : (Fin m → VertexState) → Polynomial ℤ :=
  fun τ ↦ (∑ σ ∈ Finset.univ.filter (fun σ ↦ extendCylUnocc c σ = some τ), state σ) +
    Polynomial.X * ∑ σ ∈ Finset.univ.filter (fun σ ↦ extendCylOcc c σ = τ), state σ

lemma stepCylCol_def {m : ℕ} (c : Fin m) (state : (Fin m → VertexState) → Polynomial ℤ) :
    stepCylCol c state = fun τ ↦
      (∑ σ ∈ Finset.univ.filter (fun σ ↦ extendCylUnocc c σ = some τ), state σ) +
        Polynomial.X * ∑ σ ∈ Finset.univ.filter (fun σ ↦ extendCylOcc c σ = τ), state σ := rfl

/-- Iterating `stepCylCol` over columns `0, ..., k - 1` of a cylinder row. -/
noncomputable def stepCylPrefix (m : ℕ) :
    ℕ → ((Fin m → VertexState) → Polynomial ℤ) → (Fin m → VertexState) → Polynomial ℤ
  | 0, state => state
  | k + 1, state =>
      if hk : k < m then stepCylCol ⟨k, hk⟩ (stepCylPrefix m k state)
      else stepCylPrefix m k state

/-- Full row-completion operator for the cylinder graph (`c = 0, ..., m - 1`). -/
noncomputable def stepCylRow (m : ℕ) (state : (Fin m → VertexState) → Polynomial ℤ) :
    (Fin m → VertexState) → Polynomial ℤ := stepCylPrefix m m state

lemma stepCylRow_def (m : ℕ) (state : (Fin m → VertexState) → Polynomial ℤ) :
    stepCylRow m state = stepCylPrefix m m state := rfl

private lemma stepCylPrefix_eq_hStepPrefix (m k : ℕ)
    (state : (Fin m → VertexState) → Polynomial ℤ) :
    stepCylPrefix m k state = hStepPrefix (cycleGraph m) k state := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stepCylPrefix, hStepPrefix]; split_ifs with hk
    · rw [ih]; ext τ
      simp_rw [stepCylCol, hStepCol, extendCylOcc_eq_hExtendOcc, extendCylUnocc_eq_hExtendUnocc]
    · exact ih

/-- `stepCylRow m` preserves support within `IsCyclicSignature`. -/
theorem stepCylRow_support {m : ℕ} (state : (Fin m → VertexState) → Polynomial ℤ)
    (hsupp : ∀ σ, ¬ IsCyclicSignature σ → state σ = 0)
    (τ : Fin m → VertexState) (hτ : ¬ IsCyclicSignature τ) : stepCylRow m state τ = 0 :=
  (stepRow_eq_mulVec_of (cycleGraph m) (fun σ ↦ (isHSig_cycleGraph_iff σ).symm) (stepCylRow m)
    (funext fun st ↦ stepCylPrefix_eq_hStepPrefix m m st) (cylTransferMatrix m)
    (fun _ _ ↦ rfl) state hsupp).1 τ hτ

/-- **Row-completion theorem for the cylinder**: `stepCylRow m` multiplies by
`cylTransferMatrix m`. -/
theorem stepCylRow_eq_mulVec {m : ℕ} (state : (Fin m → VertexState) → Polynomial ℤ)
    (hsupp : ∀ σ, ¬ IsCyclicSignature σ → state σ = 0) (τ : CyclicSignature m) :
    stepCylRow m state τ.1 = ∑ σ : CyclicSignature m, cylTransferMatrix m τ σ * state σ.1 :=
  (stepRow_eq_mulVec_of (cycleGraph m) (fun σ ↦ (isHSig_cycleGraph_iff σ).symm) (stepCylRow m)
    (funext fun st ↦ stepCylPrefix_eq_hStepPrefix m m st) (cylTransferMatrix m)
    (fun _ _ ↦ rfl) state hsupp).2 τ

/-- Vertex-by-vertex algorithm computing the domination polynomial of `cylinderGraph m n`. -/
noncomputable def cylDomPolyAlgo (m n : ℕ) : Polynomial ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → VertexState ↦ IsCyclicSignature σ ∧ uncCount σ = 0),
    Nat.iterate (stepCylRow m) n (fun σ ↦ if σ = allCovered m then 1 else 0) σ

lemma cylDomPolyAlgo_def (m n : ℕ) : cylDomPolyAlgo m n =
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → VertexState ↦ IsCyclicSignature σ ∧ uncCount σ = 0),
      Nat.iterate (stepCylRow m) n (fun σ ↦ if σ = allCovered m then 1 else 0) σ := rfl

/-- `cylDomPolyAlgo m n` equals the sum of `(cylTransferMatrix m) ^ n` entries at column
`cyclicAllCovered m`. -/
theorem cylDomPolyAlgo_eq_sum_cylTransferMatrix (m n : ℕ) :
    cylDomPolyAlgo m n =
      ∑ σ ∈ Finset.univ.filter (fun σ : CyclicSignature m ↦ uncCount σ.1 = 0),
        ((cylTransferMatrix m) ^ n) σ (cyclicAllCovered m) :=
  domPolyAlgo_eq_sum_transferMatrix (cycleGraph m) (fun σ ↦ (isHSig_cycleGraph_iff σ).symm)
    (stepCylRow m) (funext fun st ↦ stepCylPrefix_eq_hStepPrefix m m st)
    (cylTransferMatrix m) (fun _ _ ↦ rfl) (cyclicAllCovered m) (coe_cyclicAllCovered m) n

/-- **Correctness of the cylinder `extend` algorithm**: `cylDomPolyAlgo m n` computes the
domination polynomial of `cylinderGraph m n`. -/
theorem cylDomPolyAlgo_eq_dominationPolynomial (m n : ℕ) :
    cylDomPolyAlgo m n = (cylinderGraph m n).dominationPolynomial :=
  (cylDomPolyAlgo_eq_sum_cylTransferMatrix m n).trans
    (dominationPolynomial_cylinderGraph_eq_sum_pow m n).symm

/-- Outer-loop vertex-by-vertex algorithm for the torus: runs `stepCylRow m` `n` times starting
from each cyclic signature `σ` in the zeroth row and sums the diagonal entries at `σ`. -/
noncomputable def torusDomPolyAlgo (m n : ℕ) : Polynomial ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → VertexState ↦ IsCyclicSignature σ),
    Nat.iterate (stepCylRow m) n (fun s ↦ if s = σ then 1 else 0) σ

lemma torusDomPolyAlgo_def (m n : ℕ) : torusDomPolyAlgo m n =
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → VertexState ↦ IsCyclicSignature σ),
      Nat.iterate (stepCylRow m) n (fun s ↦ if s = σ then 1 else 0) σ := rfl

/-- `torusDomPolyAlgo m n` equals `Matrix.trace ((cylTransferMatrix m) ^ n)`. -/
theorem torusDomPolyAlgo_eq_trace (m n : ℕ) :
    torusDomPolyAlgo m n = Matrix.trace ((cylTransferMatrix m) ^ n) := by
  have hit : ∀ (σ₀ : CyclicSignature m) (k : ℕ),
      (∀ s, ¬ IsCyclicSignature s →
        Nat.iterate (stepCylRow m) k (fun x ↦ if x = σ₀.1 then 1 else 0) s = 0) ∧
      (∀ τ : CyclicSignature m,
        Nat.iterate (stepCylRow m) k (fun x ↦ if x = σ₀.1 then 1 else 0) τ.1 =
          ((cylTransferMatrix m) ^ k) τ σ₀) := by
    intro σ₀ k; induction k with
    | zero =>
      refine ⟨fun s hs ↦ ?_, fun τ ↦ ?_⟩
      · simp only [Function.iterate_zero_apply]; rw [ite_eq_right]; rintro rfl
        exact absurd σ₀.2 hs
      · simp [Function.iterate_zero_apply, pow_zero, Matrix.one_apply, Subtype.ext_iff]
    | succ r ihr =>
      refine ⟨fun s hs ↦ ?_, fun τ ↦ ?_⟩
      · rw [Function.iterate_succ_apply']; exact stepCylRow_support _ ihr.1 s hs
      · rw [Function.iterate_succ_apply', stepCylRow_eq_mulVec _ ihr.1 τ, pow_succ',
          Matrix.mul_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [ihr.2 σ]
  rw [torusDomPolyAlgo_def, Matrix.trace]
  refine Finset.sum_bij (fun σ hσ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun σ _ ↦ ⟨σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩, rfl⟩)
    (fun σ hσ ↦ (hit ⟨σ, (Finset.mem_filter.mp hσ).2⟩ n).2 ⟨σ, (Finset.mem_filter.mp hσ).2⟩)

/-- **Correctness of the torus `extend` algorithm**: for `1 ≤ n` rows, `torusDomPolyAlgo m n`
computes the domination polynomial of `torusGraph m n`. -/
theorem torusDomPolyAlgo_eq_dominationPolynomial {m n : ℕ} (hn : 1 ≤ n) :
    torusDomPolyAlgo m n = (torusGraph m n).dominationPolynomial :=
  (torusDomPolyAlgo_eq_trace m n).trans (dominationPolynomial_torusGraph_eq_trace_of_one_le hn).symm

end CylinderAlgorithm

/-! ### 5. Ternary Signature Encoding and CRT Polynomial Recovery -/

section TernaryAndCRT

/-- Base-3 digit assigned to each `VertexState`: `.uncovered ↦ 0`, `.covered ↦ 1`,
`.occupied ↦ 2`. -/
def VertexState.toNat : VertexState → ℕ
  | .uncovered => 0
  | .covered => 1
  | .occupied => 2

@[simp, grind =] lemma vertexState_toNat_uncovered : VertexState.uncovered.toNat = 0 := rfl
@[simp, grind =] lemma vertexState_toNat_covered : VertexState.covered.toNat = 1 := rfl
@[simp, grind =] lemma vertexState_toNat_occupied : VertexState.occupied.toNat = 2 := rfl

lemma vertexState_toNat_lt (s : VertexState) : s.toNat < 3 := by cases s <;> decide

lemma vertexState_toNat_injective : Function.Injective VertexState.toNat := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Base-3 integer encoding $\sum_{i=0}^{m-1} d(\sigma_i) 3^i \in [0, 3^m - 1]$ of `σ`. -/
def ternaryEncode {m : ℕ} (σ : Fin m → VertexState) : ℕ := ∑ i : Fin m, (σ i).toNat * 3 ^ i.1

lemma ternaryEncode_def {m : ℕ} (σ : Fin m → VertexState) :
    ternaryEncode σ = ∑ i : Fin m, (σ i).toNat * 3 ^ i.1 := rfl

private lemma ternaryEncode_succ {m : ℕ} (σ : Fin (m + 1) → VertexState) :
    ternaryEncode σ = (σ 0).toNat + 3 * ternaryEncode (fun i : Fin m ↦ σ i.succ) := by
  rw [ternaryEncode_def, Fin.sum_univ_succ, ternaryEncode_def, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every base-3 encoded signature of length `m` lies strictly below `3 ^ m`. -/
theorem ternaryEncode_lt {m : ℕ} (σ : Fin m → VertexState) : ternaryEncode σ < 3 ^ m := by
  induction m with
  | zero => simp [ternaryEncode_def]
  | succ k ih =>
    rw [ternaryEncode_succ, pow_succ']
    have h0 := vertexState_toNat_lt (σ 0); have h1 := ih (fun i ↦ σ i.succ); omega

/-- Base-3 encoding is injective on `Fin m → VertexState`. -/
theorem ternaryEncode_injective (m : ℕ) : Function.Injective (@ternaryEncode m) := by
  induction m with
  | zero => intro σ τ _; exact Subsingleton.elim σ τ
  | succ k ih =>
    intro σ τ h; rw [ternaryEncode_succ, ternaryEncode_succ] at h
    have h0 := vertexState_toNat_lt (σ 0); have h1 := vertexState_toNat_lt (τ 0)
    have hhead : σ 0 = τ 0 := vertexState_toNat_injective (by omega)
    have htail := ih (by omega : ternaryEncode (fun i : Fin k ↦ σ i.succ) =
      ternaryEncode (fun i : Fin k ↦ τ i.succ))
    ext i; cases i using Fin.cases with
    | zero => exact hhead
    | succ j => exact congrFun htail j

/-- Every coefficient of `G.dominationPolynomial` is non-negative. -/
theorem coeff_dominationPolynomial_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ G.dominationPolynomial.coeff k := by
  rw [G.coeff_dominationPolynomial k]; exact Int.natCast_nonneg _

/-- Every coefficient of `G.dominationPolynomial` is at most $2^{|V|}$. -/
theorem coeff_dominationPolynomial_le_two_pow {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.dominationPolynomial.coeff k ≤ (2 : ℤ) ^ Fintype.card V := by
  classical
  rw [G.coeff_dominationPolynomial k, dominationCount_def]
  norm_cast; exact (Finset.card_le_univ _).trans_eq (by simp)

/-- On a nonempty finite graph, every coefficient of `G.dominationPolynomial` is `< 2 ^ |V|`. -/
theorem coeff_dominationPolynomial_lt_two_pow {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) : G.dominationPolynomial.coeff k < (2 : ℤ) ^ Fintype.card V := by
  classical
  rw [G.coeff_dominationPolynomial k, dominationCount_def]; norm_cast
  have hsub : G.dominatingSetsOfCard k ⊆ (Finset.univ : Finset (Finset V)).erase ∅ := by
    intro S hS; refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
    have hdom := ((G.mem_dominatingSetsOfCard k S).mp hS).1
    rw [h0, Finset.coe_empty, G.isDominatingSet_empty_iff] at hdom
    exact not_isEmpty_of_nonempty V hdom
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset] at hle
  have hpos : 0 < 2 ^ Fintype.card V := pow_pos (by decide) _; omega

private lemma eq_of_modEq_finset_prod {ι : Type*} (I : Finset ι) (p : ι → ℕ)
    (hcop : (I : Set ι).Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    {a b : ℕ} (ha : a < ∏ i ∈ I, p i) (hb : b < ∏ i ∈ I, p i)
    (hmod : ∀ i ∈ I, a ≡ b [MOD p i]) : a = b := by
  have hmod_list : a ≡ b [MOD (I.toList.map p).prod] :=
    (Nat.modEq_list_map_prod_iff (I.nodup_toList.pairwise_of_forall_ne fun x hx y hy hxy ↦
      hcop (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy) hxy)).mpr fun i hi ↦
      hmod i (Finset.mem_toList.mp hi)
  rw [show (I.toList.map p).prod = ∏ i ∈ I, p i by simp] at hmod_list
  exact hmod_list.eq_of_lt_of_lt ha hb

/-- Two polynomials over `ℤ` with coefficients in `[0, B)` agreeing modulo pairwise coprime moduli
with product `≥ B` are equal. -/
theorem poly_eq_of_map_zmod_eq {ι : Type*} (I : Finset ι) (p : ι → ℕ)
    (hcop : (I : Set ι).Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (B : ℕ) (hB : B ≤ ∏ i ∈ I, p i) {P Q : Polynomial ℤ}
    (hP : ∀ k, 0 ≤ P.coeff k ∧ P.coeff k < (B : ℤ))
    (hQ : ∀ k, 0 ≤ Q.coeff k ∧ Q.coeff k < (B : ℤ))
    (hmod : ∀ i ∈ I, P.map (Int.castRingHom (ZMod (p i))) =
      Q.map (Int.castRingHom (ZMod (p i)))) : P = Q := by
  ext k
  obtain ⟨a, ha⟩ : ∃ a : ℕ, P.coeff k = a :=
    ⟨(P.coeff k).natAbs, (Int.natAbs_of_nonneg (hP k).1).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, Q.coeff k = b :=
    ⟨(Q.coeff k).natAbs, (Int.natAbs_of_nonneg (hQ k).1).symm⟩
  have heq := eq_of_modEq_finset_prod I p hcop
    (lt_of_lt_of_le (by exact_mod_cast ha ▸ (hP k).2) hB)
    (lt_of_lt_of_le (by exact_mod_cast hb ▸ (hQ k).2) hB) fun i hi ↦ by
      have hc := congrArg (fun f : Polynomial (ZMod (p i)) ↦ f.coeff k) (hmod i hi)
      simp only [Polynomial.coeff_map, eq_intCast, ha, hb, Int.cast_natCast] at hc
      exact (ZMod.natCast_eq_natCast_iff a b (p i)).mp hc
  rw [ha, hb, heq]

/-- Modular determination of `G.dominationPolynomial` on `Fin m × Fin n` (`0 < m * n`) from
pairwise coprime moduli `p i` with `2 ^ (m * n) ≤ ∏ i ∈ I, p i`. -/
theorem dominationPolynomial_eq_of_map_zmod_eq {m n : ℕ} (hmn : 0 < m * n)
    {ι : Type*} (I : Finset ι) (p : ι → ℕ)
    (hcop : (I : Set ι).Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (hprod : 2 ^ (m * n) ≤ ∏ i ∈ I, p i) (G : SimpleGraph (Fin m × Fin n))
    {Q : Polynomial ℤ} (hQ : ∀ k, 0 ≤ Q.coeff k ∧ Q.coeff k < (2 ^ (m * n) : ℤ))
    (hmod : ∀ i ∈ I, G.dominationPolynomial.map (Int.castRingHom (ZMod (p i))) =
      Q.map (Int.castRingHom (ZMod (p i)))) : G.dominationPolynomial = Q := by
  have : Nonempty (Fin m × Fin n) := Fintype.card_pos_iff.mp (by simpa using hmn)
  exact poly_eq_of_map_zmod_eq I p hcop (2 ^ (m * n)) hprod
    (fun k ↦ ⟨coeff_dominationPolynomial_nonneg G k,
      by simpa using coeff_dominationPolynomial_lt_two_pow G k⟩)
    hQ hmod

/-- Explicit CRT reconstruction of `G.dominationCount k` from modular projections of
`G.dominationPolynomial` for `0 < m * n` and `2 ^ (m * n) ≤ ∏ i ∈ I, p i`. -/
theorem chineseRemainder_recover_dominationPolynomial {m n : ℕ} (hmn : 0 < m * n)
    {ι : Type*} (I : Finset ι) (p : ι → ℕ) (hp : ∀ i ∈ I, p i ≠ 0)
    (hcop : (I : Set ι).Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (hprod : 2 ^ (m * n) ≤ ∏ i ∈ I, p i) (G : SimpleGraph (Fin m × Fin n)) (k : ℕ) :
    (Nat.chineseRemainderOfFinset
      (fun i ↦ ((G.dominationPolynomial.map (Int.castRingHom (ZMod (p i)))).coeff k).val)
      p I hp hcop).1 = G.dominationCount k := by
  have : Nonempty (Fin m × Fin n) := Fintype.card_pos_iff.mp (by simpa using hmn)
  let r := Nat.chineseRemainderOfFinset
    (fun i ↦ ((G.dominationPolynomial.map (Int.castRingHom (ZMod (p i)))).coeff k).val) p I hp hcop
  have hc_lt : G.dominationCount k < ∏ i ∈ I, p i := by
    have hlt := coeff_dominationPolynomial_lt_two_pow G k
    rw [G.coeff_dominationPolynomial k, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hlt
    exact lt_of_lt_of_le (by exact_mod_cast hlt) hprod
  refine eq_of_modEq_finset_prod I p hcop (Nat.chineseRemainderOfFinset_lt_prod _ p hp hcop)
    hc_lt fun i hi ↦ ?_
  have : NeZero (p i) := ⟨hp i hi⟩
  have hval : (((G.dominationPolynomial.map (Int.castRingHom (ZMod (p i)))).coeff k).val :
      ZMod (p i)) = (G.dominationCount k : ZMod (p i)) := by
    simp [Polynomial.coeff_map, G.coeff_dominationPolynomial k]
  exact (r.2 i hi).trans ((ZMod.natCast_eq_natCast_iff _ _ (p i)).mp hval)

/-- Lifting `ZMod.chineseRemainder` to polynomial rings matches the product ring homomorphism
into `ZMod m₁ × ZMod m₂`. -/
theorem poly_mapRingHom_chineseRemainder {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) (P : Polynomial ℤ) :
    (P.map (Int.castRingHom (ZMod (m₁ * m₂)))).map (ZMod.chineseRemainder hcop).toRingHom =
      P.map (RingHom.prod (Int.castRingHom (ZMod m₁)) (Int.castRingHom (ZMod m₂))) := by
  rw [Polynomial.map_map]; congr 1; ext1; simp [ZMod.chineseRemainder]

end TernaryAndCRT

end Papers.arxiv_2408_08053
