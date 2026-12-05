module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16243.DualGrowthBase
public import Papers.arxiv_2403_16243.JackCase2

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 6.5 (Jack Limit Column Commutation) and Row Corollary

This module formalizes the main commutation theorems of Section 6.2 of Frieden and Schreier-Aigner
(`arXiv:2403.16243`) under standard Lean axioms:

- Adjacent column and row swap operations (`swapAdjCols`, `swapAdjRows`) and their basic
  involutive, sparsity-preserving, and transpose properties.
- **Theorem 6.5 (`jack_swap_adj_cols`)**: for any `m × n` `{0, 1}`-matrix `A` with at most one
  `1` per column and any `α > 0`, interchanging two adjacent columns preserves the Jack-limit
  marginal `P`-tableau probability `dRSKJackPProb α A P`.
- Limit and full column-permutation corollaries (`tendsto_dRSKPProb_swapAdjCols_jack`,
  `jack_permute_cols`).
- Transpose symmetry of Jack-limit probabilities (`jackFwdProb_transpose`,
  `dualGrowthJackFwdProb_transpose`) and the adjacent row-swap corollary (`jack_swap_adj_rows`,
  `jack_permute_rows`) for the marginal `Q`-tableau distribution `dRSKJackQProb`.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators Topology
open Finset Filter Set YoungDiagram

/-- Local decidable equality on `YoungDiagram` for `JackLimit`. -/
local instance instDecidableEqYDJackLim : DecidableEq YoungDiagram := decidableEqYD

/-! ### 1. Adjacent Column and Row Swaps -/

section Swaps

/-- Interchange columns `k` and `k + 1` of a `{0, 1}`-matrix `A`. -/
def swapAdjCols {m n : ℕ} (A : BoolMatrix m n) (k : Fin n) (hk : k.1 + 1 < n) : BoolMatrix m n :=
  fun i j ↦ A i (Equiv.swap k ⟨k.1 + 1, hk⟩ j)

/-- Interchange rows `k` and `k + 1` of a `{0, 1}`-matrix `A`. -/
def swapAdjRows {m n : ℕ} (A : BoolMatrix m n) (k : Fin m) (hk : k.1 + 1 < m) : BoolMatrix m n :=
  fun i j ↦ A (Equiv.swap k ⟨k.1 + 1, hk⟩ i) j

@[simp]
theorem swapAdjCols_apply {m n : ℕ} (A : BoolMatrix m n) (k : Fin n) (hk : k.1 + 1 < n)
    (i : Fin m) (j : Fin n) :
    swapAdjCols A k hk i j = A i (Equiv.swap k ⟨k.1 + 1, hk⟩ j) := by rfl

@[simp]
theorem swapAdjRows_apply {m n : ℕ} (A : BoolMatrix m n) (k : Fin m) (hk : k.1 + 1 < m)
    (i : Fin m) (j : Fin n) :
    swapAdjRows A k hk i j = A (Equiv.swap k ⟨k.1 + 1, hk⟩ i) j := by rfl

/-- Swapping the same pair of adjacent columns twice recovers `A`. -/
@[simp]
theorem swapAdjCols_involutive {m n : ℕ} (A : BoolMatrix m n) (k : Fin n) (hk : k.1 + 1 < n) :
    swapAdjCols (swapAdjCols A k hk) k hk = A := by ext i j; simp

/-- Swapping the same pair of adjacent rows twice recovers `A`. -/
@[simp]
theorem swapAdjRows_involutive {m n : ℕ} (A : BoolMatrix m n) (k : Fin m) (hk : k.1 + 1 < m) :
    swapAdjRows (swapAdjRows A k hk) k hk = A := by ext i j; simp

/-- Permuting columns preserves `HasAtMostOnePerCol`. -/
theorem hasAtMostOnePerCol_perm {m n : ℕ} {A : BoolMatrix m n} (hA : HasAtMostOnePerCol A)
    (σ : Equiv.Perm (Fin n)) :
    HasAtMostOnePerCol (fun i j ↦ A i (σ j)) := by
  let B : BoolMatrix m n := fun i j ↦ A i (σ j)
  exact (hasAtMostOnePerCol_iff B).mpr fun j ↦ (hasAtMostOnePerCol_iff A).mp hA (σ j)

/-- Swapping adjacent columns preserves `HasAtMostOnePerCol`. -/
theorem hasAtMostOnePerCol_swapAdjCols {m n : ℕ} {A : BoolMatrix m n} (hA : HasAtMostOnePerCol A)
    (k : Fin n) (hk : k.1 + 1 < n) :
    HasAtMostOnePerCol (swapAdjCols A k hk) :=
  hasAtMostOnePerCol_perm hA (Equiv.swap k ⟨k.1 + 1, hk⟩)

/-- Permuting rows preserves `HasAtMostOnePerRow`. -/
theorem hasAtMostOnePerRow_perm {m n : ℕ} {A : BoolMatrix m n} (hA : HasAtMostOnePerRow A)
    (σ : Equiv.Perm (Fin m)) :
    HasAtMostOnePerRow (fun i j ↦ A (σ i) j) := by
  let B : BoolMatrix m n := fun i j ↦ A (σ i) j
  exact (hasAtMostOnePerRow_iff B).mpr fun i ↦ (hasAtMostOnePerRow_iff A).mp hA (σ i)

/-- Swapping adjacent rows preserves `HasAtMostOnePerRow`. -/
theorem hasAtMostOnePerRow_swapAdjRows {m n : ℕ} {A : BoolMatrix m n} (hA : HasAtMostOnePerRow A)
    (k : Fin m) (hk : k.1 + 1 < m) :
    HasAtMostOnePerRow (swapAdjRows A k hk) :=
  hasAtMostOnePerRow_perm hA (Equiv.swap k ⟨k.1 + 1, hk⟩)

/-- Transposing a row-swapped matrix swaps the corresponding columns of the transpose. -/
theorem swapAdjRows_transpose_eq_swapAdjCols {m n : ℕ} (A : BoolMatrix m n)
    (k : Fin m) (hk : k.1 + 1 < m) :
    (swapAdjRows A k hk).transpose = swapAdjCols A.transpose k hk := by ext j i; rfl

private theorem eq_of_hasAtMostOnePerCol {m n : ℕ} {A : BoolMatrix m n}
    (hA : HasAtMostOnePerCol A) {i₁ i₂ : Fin m} {j : Fin n}
    (h1 : A i₁ j = true) (h2 : A i₂ j = true) : i₁ = i₂ :=
  Finset.card_le_one.mp ((hasAtMostOnePerCol_iff A).mp hA j) i₁
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) i₂
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)

private theorem nwCount_swapAdjCols_of_ne {m n : ℕ} (A : BoolMatrix m n)
    (k : Fin n) (hk : k.1 + 1 < n) (i : Fin (m + 1)) {j : Fin (n + 1)} (hj : j.1 ≠ k.1 + 1) :
    nwCount (swapAdjCols A k hk) i j = nwCount A i j := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap k ⟨k.1 + 1, hk⟩
  have hlt : ∀ c : Fin n, (τ c).1 < j.1 ↔ c.1 < j.1 := fun c ↦ by
    simp only [τ, Equiv.swap_apply_def]; split_ifs with h1 h2
    · subst h1; dsimp only; omega
    · subst h2; dsimp only; omega
    · rfl
  rw [nwCount_def, nwCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1, τ p.2))
    (fun ⟨r, c⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapAdjCols_apply] at hp ⊢
      exact ⟨hp.1, (hlt c).mpr hp.2.1, hp.2.2⟩)
    (fun ⟨r₁, c₁⟩ _ ⟨r₂, c₂⟩ _ h ↦ Prod.ext (Prod.mk.inj h).1 (τ.injective (Prod.mk.inj h).2))
    (fun ⟨r, c⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(r, τ c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, (hlt c).mpr hp.2.1,
        by simpa [τ] using hp.2.2⟩, by simp [τ]⟩)

private theorem nwCount_succ_right {m n : ℕ} (A : BoolMatrix m n) (i : Fin (m + 1)) (j : Fin n) :
    nwCount A i j.succ =
      nwCount A i j.castSucc +
        (Finset.univ.filter fun r : Fin m ↦ r.1 < i.1 ∧ A r j = true).card := by
  rw [nwCount_def, nwCount_def]; simp only [Fin.val_succ, Fin.val_castSucc]
  let S₁ := Finset.univ.filter fun p : Fin m × Fin n ↦ p.1.1 < i.1 ∧ p.2.1 < j.1 ∧ A p.1 p.2 = true
  let S₂ := Finset.univ.filter fun p : Fin m × Fin n ↦ p.1.1 < i.1 ∧ p.2.1 = j.1 ∧ A p.1 p.2 = true
  have hunion : (Finset.univ.filter fun p : Fin m × Fin n ↦
      p.1.1 < i.1 ∧ p.2.1 < j.1 + 1 ∧ A p.1 p.2 = true) = S₁ ∪ S₂ := by
    ext ⟨r, c⟩; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hr, hc, hA⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hc).imp (⟨hr, ·, hA⟩) (⟨hr, ·, hA⟩),
      fun h ↦ h.elim (fun ⟨hr, hl, hA⟩ ↦ ⟨hr, by omega, hA⟩)
        (fun ⟨hr, he, hA⟩ ↦ ⟨hr, by omega, hA⟩)⟩
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
  congr 1
  exact Finset.card_bij (fun p _ ↦ p.1)
    (fun ⟨r, c⟩ hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1, (Fin.ext hp'.2.1 : c = j) ▸ hp'.2.2⟩)
    (fun ⟨r₁, c₁⟩ h1 ⟨r₂, c₂⟩ h2 hre ↦ Prod.ext hre
      (Fin.ext ((Finset.mem_filter.mp h1).2.2.1.trans (Finset.mem_filter.mp h2).2.2.1.symm)))
    (fun r hr ↦ ⟨(r, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hr).2.1, rfl, (Finset.mem_filter.mp hr).2.2⟩, rfl⟩)

private theorem nwCount_succ_right_of_unique {m n : ℕ} {B : BoolMatrix m n} {j : Fin n}
    {r₀ : Fin m} (huniq : ∀ r : Fin m, B r j = true ↔ r = r₀) (i : Fin (m + 1)) :
    nwCount B i j.succ = nwCount B i j.castSucc + if r₀.1 < i.1 then 1 else 0 := by
  rw [nwCount_succ_right]; congr 1
  split_ifs with h
  · rw [show (Finset.univ.filter fun r : Fin m ↦ r.1 < i.1 ∧ B r j = true) = {r₀} from by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, huniq]
      exact ⟨fun hr ↦ hr.2, fun hr ↦ ⟨hr ▸ h, hr⟩⟩, Finset.card_singleton]
  · exact Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun r _ ⟨hr, hB⟩ ↦ h ((huniq r).mp hB ▸ hr))

private theorem nwCount_succ_right_of_false {m n : ℕ} {B : BoolMatrix m n} {j : Fin n}
    (hcol : ∀ r : Fin m, B r j = false) (i : Fin (m + 1)) :
    nwCount B i j.succ = nwCount B i j.castSucc := by
  rw [nwCount_succ_right, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ⟨_, hr⟩ ↦
    by simp [hcol r] at hr), add_zero]

end Swaps

/-! ### 2. Base Case of Theorem 6.5 (`M_k(A) = 0`) -/

section BaseCase

private theorem eq_of_le_of_card_eq {d₁ d₂ : YoungDiagram} (hle : d₁ ≤ d₂)
    (hcard : d₁.card = d₂.card) : d₁ = d₂ := by
  have heq : d₁.cells = d₂.cells :=
    Finset.eq_of_subset_of_card_le (cells_subset_iff.mpr hle) hcard.ge
  ext c; simp only [mem_cells, heq]

private theorem interlacedBy_self (d : YoungDiagram) : d.InterlacedBy d :=
  interlacedBy_iff.mpr fun i ↦ ⟨d.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩

private theorem isVerticalStrip_self (d : YoungDiagram) : d.IsVerticalStrip d :=
  isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩

private theorem jackFwdProb_self_interlaced (α : ℝ) {lam rho : YoungDiagram}
    (h : lam.InterlacedBy rho) : jackFwdProb α lam rho rho lam = 1 := by
  have h1 := jackFwdProb_eq_one_of_empty α (isCompatiblePair_of_interlacedBy h)
  rwa [inf_eq_right.mpr h.le, sup_eq_left.mpr h.le] at h1

private theorem jackFwdProb_self_vertical (α : ℝ) {lam rho : YoungDiagram}
    (h : rho.IsVerticalStrip lam) : jackFwdProb α lam rho lam rho = 1 := by
  have hc : IsCompatiblePair lam rho := by
    rw [isCompatiblePair_def, inf_eq_left.mpr h.le]; exact ⟨interlacedBy_self lam, h⟩
  have h1 := jackFwdProb_eq_one_of_empty α hc
  rwa [inf_eq_left.mpr h.le, sup_eq_right.mpr h.le] at h1

private def outerGrid {m n : ℕ} (k1 : Fin (n + 1))
    (g : Fin (m + 1) → Fin (n + 1) → YoungDiagram) :
    Fin (m + 1) → Fin (n + 1) → YoungDiagram :=
  fun i j ↦ if j = k1 then ⊥ else g i j

private theorem outerGrid_ne {m n : ℕ} (k1 : Fin (n + 1))
    (g : Fin (m + 1) → Fin (n + 1) → YoungDiagram) (i : Fin (m + 1)) {j : Fin (n + 1)}
    (hj : j ≠ k1) : outerGrid k1 g i j = g i j := by simp [outerGrid, hj]

private theorem sigma_ssyt_eq_of_subShape {m : ℕ} {d₁ d₂ : YoungDiagram}
    (T₁ : TauCeti.BoundedSSYT m d₁) (T₂ : TauCeti.BoundedSSYT m d₂)
    (h : ∀ i : Fin (m + 1), subShape T₁ i.1 = subShape T₂ i.1) :
    (⟨d₁, T₁⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) = ⟨d₂, T₂⟩ := by
  have hd : d₁ = d₂ := by
    have hm := h (Fin.last m); rw [Fin.val_last, subShape_self, subShape_self] at hm; exact hm
  subst hd; congr 1
  refine Subtype.ext (SemistandardYoungTableau.ext fun r c ↦ ?_)
  by_cases hmem : (r, c) ∈ d₁
  · have hle : ∀ (A B : TauCeti.BoundedSSYT m d₁),
        (∀ i : Fin (m + 1), subShape A i.1 = subShape B i.1) → B.1 r c ≤ A.1 r c := fun A B hab ↦
      Nat.lt_succ_iff.mp (mem_subShape.mp ((hab ⟨A.1 r c + 1, Nat.succ_lt_succ (A.2 r c hmem)⟩) ▸
        mem_subShape.mpr ⟨hmem, Nat.lt_succ_self _⟩)).2
    exact le_antisymm (hle T₂ T₁ fun i ↦ (h i).symm) (hle T₁ T₂ h)
  · rw [T₁.1.zeros hmem, T₂.1.zeros hmem]

private theorem toP_sigma_eq_iff_grid_last {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A)
    {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) :
    (⟨Λ.toShape, Λ.toP⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT m d) = ⟨lam, P⟩ ↔
      ∀ i : Fin (m + 1), Λ.grid i (Fin.last n) = subShape P i.1 := by
  refine ⟨fun h i ↦ ?_,
    fun h ↦ sigma_ssyt_eq_of_subShape Λ.toP P fun i ↦ (Λ.subShape_toP i).trans (h i)⟩
  rw [← Λ.subShape_toP i]
  exact (show ∀ {d₁ d₂ : YoungDiagram} (T₁ : TauCeti.BoundedSSYT m d₁)
      (T₂ : TauCeti.BoundedSSYT m d₂), (⟨d₁, T₁⟩ : Σ d, _) = ⟨d₂, T₂⟩ →
      subShape T₁ i.1 = subShape T₂ i.1 from by rintro d _ T₁ T₂ h'; cases h'; rfl) Λ.toP P h

private theorem dRSKJackPProb_eq_of_outerGrid_fibers {α : ℝ} {m n : ℕ} {A : BoolMatrix m n}
    (k : Fin n) (hk : k.1 + 1 < n) {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam)
    (hfib : ∀ G : Fin (m + 1) → Fin (n + 1) → YoungDiagram,
      (∑ Λ ∈ Finset.univ.filter
          (fun Λ : DualGrowth (swapAdjCols A k hk) ↦ outerGrid k.succ Λ.grid = G),
        dualGrowthJackFwdProb α Λ) =
      (∑ Λ ∈ Finset.univ.filter (fun Λ : DualGrowth A ↦ outerGrid k.succ Λ.grid = G),
        dualGrowthJackFwdProb α Λ)) :
    dRSKJackPProb α (swapAdjCols A k hk) P = dRSKJackPProb α A P := by
  classical
  set A' := swapAdjCols A k hk
  have hk1_ne_last : Fin.last n ≠ k.succ := fun h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_succ] at this; omega
  set hasP : (Fin (m + 1) → Fin (n + 1) → YoungDiagram) → Prop :=
    fun G ↦ ∀ i : Fin (m + 1), G i (Fin.last n) = subShape P i.1
  have hP_iff : ∀ {B : BoolMatrix m n} (Λ : DualGrowth B),
      ((⟨Λ.toShape, Λ.toP⟩ : Σ d, TauCeti.BoundedSSYT m d) = ⟨lam, P⟩) ↔
        hasP (outerGrid k.succ Λ.grid) := fun Λ ↦
    (toP_sigma_eq_iff_grid_last Λ P).trans
      (forall_congr' fun i ↦ by rw [outerGrid_ne k.succ Λ.grid i hk1_ne_last])
  set F := (Finset.univ.image (fun Λ : DualGrowth A' ↦ outerGrid k.succ Λ.grid)) ∪
    (Finset.univ.image (fun Λ : DualGrowth A ↦ outerGrid k.succ Λ.grid))
  have hdecomp : ∀ {B : BoolMatrix m n}
      (_ : Finset.univ.image (fun Λ : DualGrowth B ↦ outerGrid k.succ Λ.grid) ⊆ F),
      dRSKJackPProb α B P = ∑ G ∈ F, if hasP G then
        ∑ Λ ∈ Finset.univ.filter (fun Λ : DualGrowth B ↦ outerGrid k.succ Λ.grid = G),
          dualGrowthJackFwdProb α Λ else 0 := fun hsub ↦ by
    rw [dRSKJackPProb_def, ← Finset.sum_fiberwise_of_maps_to
      (g := fun Λ : DualGrowth _ ↦ outerGrid k.succ Λ.grid)
      (fun Λ _ ↦ hsub (Finset.mem_image_of_mem _ (Finset.mem_univ Λ)))]
    refine Finset.sum_congr rfl fun G _ ↦ by
      split_ifs with hG
      · exact Finset.sum_congr rfl fun Λ hΛ ↦ by
          simp [(hP_iff Λ).mpr ((Finset.mem_filter.mp hΛ).2.symm ▸ hG)]
      · exact Finset.sum_eq_zero fun Λ hΛ ↦ by
          simp [show ¬ (⟨Λ.toShape, Λ.toP⟩ : Σ d, TauCeti.BoundedSSYT m d) = ⟨lam, P⟩ from
            fun hp ↦ hG ((Finset.mem_filter.mp hΛ).2 ▸ (hP_iff Λ).mp hp)]
  rw [hdecomp Finset.subset_union_left, hdecomp Finset.subset_union_right]
  exact Finset.sum_congr rfl fun G _ ↦ by split_ifs <;> [exact hfib G; rfl]

private theorem succ_ne_succ_of_ne {n : ℕ} {j k : Fin n} (h : j ≠ k) : j.succ ≠ k.succ :=
  fun e ↦ h (Fin.succ_inj.mp e)

private theorem castSucc_ne_succ_of_ne {n : ℕ} {j k : Fin n} (hk : k.1 + 1 < n)
    (h : j ≠ ⟨k.1 + 1, hk⟩) : j.castSucc ≠ k.succ :=
  fun e ↦ h (Fin.ext (by have := congrArg Fin.val e; simp at this; omega))

private theorem castSucc_ne_succ_self {n : ℕ} (k : Fin n) : k.castSucc ≠ k.succ :=
  fun h ↦ by have := congrArg Fin.val h; simp at this

private theorem mk_add_two_ne_succ {n : ℕ} (k : Fin n) (hk : k.1 + 1 < n) :
    (⟨k.1 + 2, by omega⟩ : Fin (n + 1)) ≠ k.succ :=
  fun h ↦ by have := congrArg Fin.val h; simp at this

private theorem prod_fin_split_adj {n : ℕ} (k : Fin n) (hk : k.1 + 1 < n) (f : Fin n → ℝ) :
    (∏ j : Fin n, f j) =
      (f k * f ⟨k.1 + 1, hk⟩) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k ∧ j ≠ ⟨k.1 + 1, hk⟩), f j := by
  let k' : Fin n := ⟨k.1 + 1, hk⟩
  have hne : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; simp [k'] at this
  rw [← Finset.prod_sdiff (Finset.subset_univ ({k, k'} : Finset (Fin n))),
    Finset.prod_pair hne, mul_comm]
  congr 1; exact Finset.prod_congr (by ext j; simp [k']) fun _ _ ↦ rfl

private theorem prod_fin2_split {m n : ℕ} (j₀ : Fin m) (k : Fin n) (hk : k.1 + 1 < n)
    (f : Fin m → Fin n → ℝ) :
    (∏ i : Fin m, ∏ j : Fin n, f i j) =
      (∏ i : Fin m,
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k ∧ j ≠ ⟨k.1 + 1, hk⟩), f i j) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < j₀.1), f i k * f i ⟨k.1 + 1, hk⟩) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ j₀.1 < i.1), f i k * f i ⟨k.1 + 1, hk⟩) *
      (f j₀ k * f j₀ ⟨k.1 + 1, hk⟩) := by
  simp_rw [prod_fin_split_adj k hk]; rw [Finset.prod_mul_distrib]
  let S₁ := Finset.univ.filter fun i : Fin m ↦ i.1 < j₀.1
  let S₂ := Finset.univ.filter fun i : Fin m ↦ j₀.1 < i.1
  have huniv : (Finset.univ : Finset (Fin m)) = insert j₀ (S₁ ∪ S₂) := by
    ext i; simp only [S₁, S₂, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]
    exact (lt_trichotomy i.1 j₀.1).elim (Or.inr ∘ Or.inl)
      (fun h ↦ h.elim (Or.inl ∘ Fin.ext) (Or.inr ∘ Or.inr))
  have hcol : (∏ i : Fin m, f i k * f i ⟨k.1 + 1, hk⟩) =
      (f j₀ k * f j₀ ⟨k.1 + 1, hk⟩) *
        ((∏ i ∈ S₁, f i k * f i ⟨k.1 + 1, hk⟩) * (∏ i ∈ S₂, f i k * f i ⟨k.1 + 1, hk⟩)) := by
    conv_lhs => rw [huniv]
    rw [Finset.prod_insert (by simp [S₁, S₂]),
      Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
  rw [hcol]; ring

/-- Helper to construct a `DualGrowth B₂` from `Λ : DualGrowth B₁` when `B₁, B₂` agree on `nwCount`
outside column `k.succ`, replacing column `k.succ` by `col`. -/
private def replaceMidCol {m n : ℕ} {B₁ B₂ : BoolMatrix m n} (k : Fin n) (hk : k.1 + 1 < n)
    (Λ : DualGrowth B₁) (col : Fin (m + 1) → YoungDiagram)
    (hrow : ∀ i : Fin m, (col i.succ).InterlacedBy (col i.castSucc))
    (hvL : ∀ i : Fin (m + 1), (col i).IsVerticalStrip (Λ.grid i k.castSucc))
    (hvR : ∀ i : Fin (m + 1), (Λ.grid i ⟨k.1 + 2, by omega⟩).IsVerticalStrip (col i))
    (hcMid : ∀ i : Fin (m + 1), (col i).card = nwCount B₂ i k.succ)
    (hnw : ∀ i (j : Fin (n + 1)), j ≠ k.succ → nwCount B₁ i j = nwCount B₂ i j) :
    DualGrowth B₂ where
  grid i j := if j = k.succ then col i else Λ.grid i j
  interlaced_row i j := by
    by_cases hj : j = k.succ <;> simp only [hj, ↓reduceIte]
    · exact hrow i
    · exact Λ.interlaced_row i j
  vertical_col i j := by
    by_cases hjk : j = k
    · rcases hjk.symm with rfl; simp only [castSucc_ne_succ_self k, ↓reduceIte]; exact hvL i
    · by_cases hjk' : j = ⟨k.1 + 1, hk⟩
      · rcases hjk'.symm with rfl
        rw [show (⟨k.1 + 1, hk⟩ : Fin n).succ = ⟨k.1 + 2, by omega⟩ from rfl,
          show (⟨k.1 + 1, hk⟩ : Fin n).castSucc = k.succ from rfl]
        simp only [mk_add_two_ne_succ k hk, ↓reduceIte]; exact hvR i
      · simp only [succ_ne_succ_of_ne hjk, castSucc_ne_succ_of_ne hk hjk', ↓reduceIte]
        exact Λ.vertical_col i j
  card_eq i j := by
    by_cases hj : j = k.succ
    · rcases hj.symm with rfl; simp only [↓reduceIte]; exact hcMid i
    · simp only [hj, ↓reduceIte]; rw [Λ.card_eq, hnw i j hj]

/-- Trivial case of Theorem 6.5: if column `k` of `A` is all-`false`, swapping columns `k` and
`k + 1` leaves `dRSKJackPProb` unchanged. -/
private theorem jack_swap_adj_cols_of_col_false {α : ℝ} {m n : ℕ} {A : BoolMatrix m n}
    (k : Fin n) (hk : k.1 + 1 < n) (hcol : ∀ i : Fin m, A i k = false)
    {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) :
    dRSKJackPProb α (swapAdjCols A k hk) P = dRSKJackPProb α A P := by
  classical
  set A' := swapAdjCols A k hk
  let k2 : Fin (n + 1) := ⟨k.1 + 2, by omega⟩
  let k' : Fin n := ⟨k.1 + 1, hk⟩
  have hk2_ne : k2 ≠ k.succ := mk_add_two_ne_succ k hk
  have hk'_cast : k'.castSucc = k.succ := rfl; have hk'_succ : k'.succ = k2 := rfl
  have hnw_A := nwCount_succ_right_of_false hcol
  have hnw_A' : ∀ i, nwCount A' i k2 = nwCount A' i k.succ := fun i ↦ by
    simpa only [hk'_succ, hk'_cast] using
      nwCount_succ_right_of_false (B := A') (j := k') (fun r ↦ by simp [A', k', hcol r]) i
  have hmid_A : ∀ (Λ : DualGrowth A) i, Λ.grid i k.succ = Λ.grid i k.castSucc := fun Λ i ↦
    (eq_of_le_of_card_eq (Λ.vertical_col i k).le (by rw [Λ.card_eq, Λ.card_eq, hnw_A])).symm
  have hmid_A' : ∀ (Λ' : DualGrowth A') i, Λ'.grid i k.succ = Λ'.grid i k2 := fun Λ' i ↦
    eq_of_le_of_card_eq (hk'_cast ▸ hk'_succ ▸ (Λ'.vertical_col i k').le)
      (by rw [Λ'.card_eq, Λ'.card_eq, hnw_A'])
  let toA' : DualGrowth A → DualGrowth A' := fun Λ ↦
    replaceMidCol k hk Λ (fun i ↦ Λ.grid i k2) (fun i ↦ Λ.interlaced_row i k2)
      (fun i ↦ by have h := Λ.vertical_col i k'; rwa [hk'_cast, hk'_succ, hmid_A Λ i] at h)
      (fun _ ↦ isVerticalStrip_self _)
      (fun i ↦ by
        rw [Λ.card_eq, ← nwCount_swapAdjCols_of_ne A k hk i (j := k2) (by simp [k2]), hnw_A'])
      (fun i j hj ↦ (nwCount_swapAdjCols_of_ne A k hk i (fun hv ↦ hj (Fin.ext hv))).symm)
  let toA : DualGrowth A' → DualGrowth A := fun Λ' ↦
    replaceMidCol k hk Λ' (fun i ↦ Λ'.grid i k.castSucc) (fun i ↦ Λ'.interlaced_row i k.castSucc)
      (fun _ ↦ isVerticalStrip_self _)
      (fun i ↦ by have h := Λ'.vertical_col i k; rwa [hmid_A' Λ' i] at h)
      (fun i ↦ by
        rw [Λ'.card_eq, nwCount_swapAdjCols_of_ne A k hk i (j := k.castSucc) (by simp), hnw_A])
      (fun i j hj ↦ nwCount_swapAdjCols_of_ne A k hk i (fun hv ↦ hj (Fin.ext hv)))
  refine dRSKJackPProb_eq_of_outerGrid_fibers k hk P fun G ↦
    Finset.sum_bij (fun Λ' _ ↦ toA Λ')
      (fun Λ' hΛ' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← (Finset.mem_filter.mp hΛ').2]; funext i j
        by_cases hj : j = k.succ <;> simp [outerGrid, hj, toA, replaceMidCol]⟩)
      (fun Λ₁ _ Λ₂ _ heq ↦ by
        ext i j c; by_cases hj : j = k.succ
        · rcases hj.symm with rfl; rw [hmid_A' Λ₁ i, hmid_A' Λ₂ i]
          have := congrArg (fun Λ : DualGrowth A ↦ Λ.grid i k2) heq
          simp only [toA, replaceMidCol, hk2_ne, ↓reduceIte] at this; rw [this]
        · have := congrArg (fun Λ : DualGrowth A ↦ Λ.grid i j) heq
          simp only [toA, replaceMidCol, hj, ↓reduceIte] at this; rw [this])
      (fun Λ hΛ ↦ ⟨toA' Λ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← (Finset.mem_filter.mp hΛ).2]; funext i j
        by_cases hj : j = k.succ <;> simp [outerGrid, hj, toA', replaceMidCol]⟩, by
        ext i j c; by_cases hj : j = k.succ
        · rcases hj.symm with rfl
          simp only [toA, toA', replaceMidCol, castSucc_ne_succ_self k, ↓reduceIte]; rw [hmid_A Λ i]
        · simp [toA, toA', replaceMidCol, hj]⟩)
      (fun Λ' _ ↦ by
        rw [dualGrowthJackFwdProb_def, dualGrowthJackFwdProb_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [prod_fin_split_adj k hk, prod_fin_split_adj k hk]; congr 1
        · rw [show (⟨k.1 + 1, hk⟩ : Fin n).castSucc = k.succ from rfl,
            show (⟨k.1 + 1, hk⟩ : Fin n).succ = k2 from rfl]
          simp only [toA, replaceMidCol, castSucc_ne_succ_self k, hk2_ne, ↓reduceIte]
          rw [hmid_A' Λ' i.succ, hmid_A' Λ' i.castSucc,
            jackFwdProb_self_interlaced α (Λ'.interlaced_row i k2),
            jackFwdProb_self_interlaced α (Λ'.interlaced_row i k.castSucc), mul_one, one_mul]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne := (Finset.mem_filter.mp hj).2
          simp [toA, replaceMidCol, succ_ne_succ_of_ne hne.1, castSucc_ne_succ_of_ne hk hne.2])

private theorem nwCount_const_below {m n : ℕ} {B : BoolMatrix m n} {j₀ : Fin m} {k : Fin n}
    (hzero : ∀ (r : Fin m) (c : Fin n), j₀ < r → c.1 ≤ k.1 + 1 → B r c = false)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (hi : j₀.1 + 1 ≤ i.1) (hj : j.1 ≤ k.1 + 2) :
    nwCount B i j = nwCount B j₀.succ j := by
  rw [nwCount_def, nwCount_def]; congr 1; ext ⟨r, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
  refine ⟨fun ⟨_, hc, hB⟩ ↦ ⟨?_, hc, hB⟩, fun ⟨hr, hc, hB⟩ ↦ ⟨by omega, hc, hB⟩⟩
  by_contra hnot
  have := hzero r c (show j₀.1 < r.1 by omega) (by omega); simp [this] at hB

private theorem grid_const_below {m n : ℕ} {B : BoolMatrix m n} {j₀ : Fin m} {k : Fin n}
    (hzero : ∀ (r : Fin m) (c : Fin n), j₀ < r → c.1 ≤ k.1 + 1 → B r c = false)
    (Λ : DualGrowth B) (i : Fin (m + 1)) (j : Fin (n + 1))
    (hi : j₀.1 + 1 ≤ i.1) (hj : j.1 ≤ k.1 + 2) :
    Λ.grid i j = Λ.grid j₀.succ j := by
  have hle : Λ.grid j₀.succ j ≤ Λ.grid i j := by
    let rec aux : ∀ d (hi' : j₀.1 + 1 + d < m + 1), Λ.grid j₀.succ j ≤ Λ.grid ⟨j₀.1 + 1 + d, hi'⟩ j
      | 0, _ => le_rfl
      | d + 1, hi' => le_trans (aux d (by omega)) (Λ.interlaced_row ⟨j₀.1 + 1 + d, by omega⟩ j).le
    convert aux (i.1 - (j₀.1 + 1)) (by omega) using 2; ext; dsimp only; omega
  exact (eq_of_le_of_card_eq hle
    (by rw [Λ.card_eq, Λ.card_eq, nwCount_const_below hzero i j hi hj])).symm

private def ValidOuter {m n : ℕ} (B : BoolMatrix m n) (k : Fin n) (hk : k.1 + 1 < n) (j₀ : Fin m)
    (G : Fin (m + 1) → Fin (n + 1) → YoungDiagram) : Prop :=
  (∀ i, G i k.succ = ⊥) ∧ (∀ i j, j ≠ k.succ → (G i j).card = nwCount B i j) ∧
  (∀ (i : Fin m) j, j ≠ k.succ → (G i.succ j).InterlacedBy (G i.castSucc j)) ∧
  (∀ i (j : Fin n), j ≠ k → j ≠ ⟨k.1 + 1, hk⟩ → (G i j.succ).IsVerticalStrip (G i j.castSucc)) ∧
  (∀ i : Fin (m + 1), i.1 ≤ j₀.1 → (G i ⟨k.1 + 2, by omega⟩).IsVerticalStrip (G i k.castSucc)) ∧
  (∀ i : Fin (m + 1), j₀.1 + 1 ≤ i.1 → G i k.castSucc = G j₀.succ k.castSucc ∧
    G i ⟨k.1 + 2, by omega⟩ = G j₀.succ ⟨k.1 + 2, by omega⟩)

/-- Shared fiber-sum evaluation for Case I (`colRef = k2`) and Case II (`colRef = k0`) of the
base case of Theorem 6.5. -/
private theorem base_fiber_sum {α : ℝ} {m n : ℕ} {B : BoolMatrix m n}
    (k : Fin n) (hk : k.1 + 1 < n) (j₀ : Fin m)
    (G : Fin (m + 1) → Fin (n + 1) → YoungDiagram)
    (colRef : Fin (n + 1)) (hcolRef : colRef = ⟨k.1 + 2, by omega⟩ ∨ colRef = k.castSucc)
    (midSet : Finset YoungDiagram)
    (hzero : ∀ (r : Fin m) (c : Fin n), j₀ < r → c.1 ≤ k.1 + 1 → B r c = false)
    (hV : ValidOuter B k hk j₀ G)
    (hmid_le : ∀ (Λ : DualGrowth B) (i : Fin (m + 1)),
      i.1 ≤ j₀.1 → Λ.grid i k.succ = Λ.grid i colRef)
    (hnw_le : ∀ i : Fin (m + 1), i.1 ≤ j₀.1 → nwCount B i k.succ = nwCount B i colRef)
    (hnw_gt : nwCount B j₀.succ k.succ = (G j₀.succ k.castSucc).card + 1)
    (hmem_to : ∀ Λ : DualGrowth B, outerGrid k.succ Λ.grid = G → Λ.grid j₀.succ k.succ ∈ midSet)
    (hmem_from : ∀ pi ∈ midSet,
      pi.IsVerticalStrip (G j₀.succ k.castSucc) ∧ pi.InterlacedBy (G j₀.castSucc colRef) ∧
      (G j₀.succ ⟨k.1 + 2, by omega⟩).IsVerticalStrip pi ∧
      pi.card = (G j₀.succ k.castSucc).card + 1) :
    (∑ Λ ∈ Finset.univ.filter (fun Λ : DualGrowth B ↦ outerGrid k.succ Λ.grid = G),
      dualGrowthJackFwdProb α Λ) =
    ((∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ k ∧ j ≠ ⟨k.1 + 1, hk⟩),
        jackFwdProb α (G i.succ j.castSucc) (G i.castSucc j.succ)
          (G i.castSucc j.castSucc) (G i.succ j.succ)) *
     (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < j₀.1),
        jackFwdProb α (G i.succ k.castSucc) (G i.castSucc ⟨k.1 + 2, by omega⟩)
          (G i.castSucc k.castSucc) (G i.succ ⟨k.1 + 2, by omega⟩))) *
    ∑ pi ∈ midSet,
      jackFwdProb α (G j₀.succ k.castSucc) (G j₀.castSucc colRef) (G j₀.castSucc k.castSucc) pi *
      jackFwdProb α pi (G j₀.castSucc ⟨k.1 + 2, by omega⟩) (G j₀.castSucc colRef)
        (G j₀.succ ⟨k.1 + 2, by omega⟩) := by
  rcases hV with ⟨hGk1, hGcard, hGint, hGvert, hGstrip, hGconst⟩
  let k2 : Fin (n + 1) := ⟨k.1 + 2, by omega⟩; let k' : Fin n := ⟨k.1 + 1, hk⟩
  have hk0_ne : k.castSucc ≠ k.succ := castSucc_ne_succ_self k
  have hk2_ne : k2 ≠ k.succ := mk_add_two_ne_succ k hk
  have href_ne : colRef ≠ k.succ := hcolRef.elim (· ▸ hk2_ne) (· ▸ hk0_ne)
  have hk'_cast : k'.castSucc = k.succ := rfl; have hk'_succ : k'.succ = k2 := rfl
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun Λ _ ↦ Λ.grid j₀.succ k.succ)
    (fun Λ hΛ ↦ hmem_to Λ (Finset.mem_filter.mp hΛ).2) ?_ ?_ ?_
  · intro Λ₁ h1 Λ₂ h2 hpi
    have hG1 := (Finset.mem_filter.mp h1).2; have hG2 := (Finset.mem_filter.mp h2).2
    ext i j c; by_cases hj : j = k.succ
    · rcases hj.symm with rfl; by_cases hi : i.1 ≤ j₀.1
      · rw [hmid_le Λ₁ i hi, hmid_le Λ₂ i hi, ← outerGrid_ne k.succ Λ₁.grid i href_ne,
          ← outerGrid_ne k.succ Λ₂.grid i href_ne, hG1, hG2]
      · rw [grid_const_below hzero Λ₁ i k.succ (by omega) (by simp),
          grid_const_below hzero Λ₂ i k.succ (by omega) (by simp), hpi]
    · rw [← outerGrid_ne k.succ Λ₁.grid i hj, ← outerGrid_ne k.succ Λ₂.grid i hj, hG1, hG2]
  · intro pi hpi
    obtain ⟨hv1, hint_pi, hv2, hpi_card⟩ := hmem_from pi hpi
    let Λ : DualGrowth B :=
      { grid := fun i j ↦ if j = k.succ then (if i.1 ≤ j₀.1 then G i colRef else pi) else G i j
        interlaced_row := fun i j ↦ by
          by_cases hj : j = k.succ
          · rcases hj.symm with rfl; simp only [↓reduceIte, Fin.val_succ, Fin.val_castSucc]
            by_cases hi1 : i.1 + 1 ≤ j₀.1
            · simp only [hi1, show i.1 ≤ j₀.1 by omega, ↓reduceIte]; exact hGint i colRef href_ne
            · by_cases hi0 : i.1 ≤ j₀.1
              · obtain rfl : i = j₀ := Fin.ext (by omega)
                simp only [show ¬ i.1 + 1 ≤ i.1 by omega, le_rfl, ↓reduceIte]; exact hint_pi
              · simp only [hi1, hi0, ↓reduceIte]; exact interlacedBy_self pi
          · simp only [hj, ↓reduceIte]; exact hGint i j hj
        vertical_col := fun i j ↦ by
          by_cases hjk : j = k
          · rcases hjk.symm with rfl; simp only [hk0_ne, ↓reduceIte]; split_ifs with hi
            · exact hcolRef.elim (· ▸ hGstrip i hi) (· ▸ isVerticalStrip_self _)
            · rw [(hGconst i (by omega)).1]; exact hv1
          · by_cases hjk' : j = k'
            · rcases hjk'.symm with rfl; simp only [hk'_succ, hk'_cast, hk2_ne, ↓reduceIte]
              split_ifs with hi
              · exact hcolRef.elim (· ▸ isVerticalStrip_self _) (· ▸ hGstrip i hi)
              · rw [(hGconst i (by omega)).2]; exact hv2
            · simp only [succ_ne_succ_of_ne hjk, castSucc_ne_succ_of_ne hk hjk', ↓reduceIte]
              exact hGvert i j hjk hjk'
        card_eq := fun i j ↦ by
          by_cases hj : j = k.succ
          · rcases hj.symm with rfl; simp only [↓reduceIte]; split_ifs with hi
            · rw [hGcard i colRef href_ne, hnw_le i hi]
            · rw [hpi_card, nwCount_const_below hzero i k.succ (by omega) (by simp), hnw_gt]
          · simp only [hj, ↓reduceIte]; exact hGcard i j hj }
    exact ⟨Λ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      funext i j; by_cases hj : j = k.succ <;> simp [outerGrid, hj, hGk1, Λ]⟩, by simp [Λ]⟩
  · intro Λ hΛ
    have hEq : ∀ i j, j ≠ k.succ → Λ.grid i j = G i j := fun i j hj ↦ by
      rw [← (Finset.mem_filter.mp hΛ).2, outerGrid_ne k.succ Λ.grid i hj]
    rw [dualGrowthJackFwdProb_def, prod_fin2_split j₀ k hk,
      show (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ j₀.1 < i.1),
        jackFwdProb α (Λ.grid i.succ k.castSucc) (Λ.grid i.castSucc k.succ)
          (Λ.grid i.castSucc k.castSucc) (Λ.grid i.succ k.succ) *
        jackFwdProb α (Λ.grid i.succ k'.castSucc) (Λ.grid i.castSucc k'.succ)
          (Λ.grid i.castSucc k'.castSucc) (Λ.grid i.succ k'.succ)) = 1 from
        Finset.prod_eq_one fun i hi ↦ by
          have higt : j₀.1 < i.1 := (Finset.mem_filter.mp hi).2
          have hcb := fun (r : Fin (m + 1)) (hr : j₀.1 + 1 ≤ r.1) (c : Fin (n + 1))
            (hc : c.1 ≤ k.1 + 2) ↦ grid_const_below hzero Λ r c hr hc
          rw [hk'_cast, hk'_succ, hcb i.succ (by simp; omega) k.castSucc (by simp),
            hcb i.castSucc (by simp; omega) k.castSucc (by simp),
            hcb i.succ (by simp; omega) k.succ (by simp),
            hcb i.castSucc (by simp; omega) k.succ (by simp),
            hcb i.succ (by simp; omega) k2 (by simp [k2]),
            hcb i.castSucc (by simp; omega) k2 (by simp [k2]),
            jackFwdProb_self_vertical α (Λ.vertical_col j₀.succ k),
            jackFwdProb_self_vertical α (hk'_cast ▸ hk'_succ ▸ Λ.vertical_col j₀.succ k'), mul_one],
      mul_one]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ by
          have hne := (Finset.mem_filter.mp hj).2
          rw [hEq _ _ (castSucc_ne_succ_of_ne hk hne.2), hEq _ _ (succ_ne_succ_of_ne hne.1),
            hEq _ _ (castSucc_ne_succ_of_ne hk hne.2), hEq _ _ (succ_ne_succ_of_ne hne.1)]
      · refine Finset.prod_congr rfl fun i hi ↦ by
          have hilt : i.1 < j₀.1 := (Finset.mem_filter.mp hi).2
          rw [hk'_cast, hk'_succ, hmid_le Λ i.castSucc (by simp; omega),
            hmid_le Λ i.succ (by simp; omega)]
          rcases hcolRef with rfl | rfl <;>
            rw [hEq _ _ hk0_ne, hEq _ _ hk0_ne, hEq _ _ hk2_ne, hEq _ _ hk2_ne]
          · rw [jackFwdProb_self_interlaced α (hGint i k2 hk2_ne), mul_one]
          · rw [jackFwdProb_self_interlaced α (hGint i k.castSucc hk0_ne), one_mul]
    · rw [hk'_cast, hk'_succ, hmid_le Λ j₀.castSucc (by simp),
        hEq _ _ hk0_ne, hEq _ _ hk0_ne, hEq _ _ hk2_ne, hEq _ _ hk2_ne, hEq _ _ href_ne]

/-- Main base case (`M_k(A) = 0`, `i₀ < j₀`) of Theorem 6.5 (`degenerations.tex:529-664`). -/
private theorem jack_swap_adj_cols_base_lt {α : ℝ} (hα : 0 < α) {m n : ℕ} {A : BoolMatrix m n}
    (hA : HasAtMostOnePerCol A) (k : Fin n) (hk : k.1 + 1 < n)
    {i₀ j₀ : Fin m} (hij : i₀ < j₀)
    (hi₀ : A i₀ k = true) (hj₀ : A j₀ ⟨k.1 + 1, hk⟩ = true)
    (hM0 : ∀ (r : Fin m) (c : Fin n), j₀ < r → c < k → A r c = false)
    {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) :
    dRSKJackPProb α (swapAdjCols A k hk) P = dRSKJackPProb α A P := by
  classical
  set A' := swapAdjCols A k hk
  let k2 : Fin (n + 1) := ⟨k.1 + 2, by omega⟩; let k' : Fin n := ⟨k.1 + 1, hk⟩
  have hk0_ne : k.castSucc ≠ k.succ := castSucc_ne_succ_self k
  have hk2_ne : k2 ≠ k.succ := mk_add_two_ne_succ k hk
  have hk'_cast : k'.castSucc = k.succ := rfl; have hk'_succ : k'.succ = k2 := rfl
  have hAk_eq : ∀ r, A r k = true ↔ r = i₀ := fun r ↦
    ⟨fun h ↦ eq_of_hasAtMostOnePerCol hA h hi₀, (· ▸ hi₀)⟩
  have hAk'_eq : ∀ r, A r k' = true ↔ r = j₀ := fun r ↦
    ⟨fun h ↦ eq_of_hasAtMostOnePerCol hA h hj₀, (· ▸ hj₀)⟩
  have hA'k_eq : ∀ r, A' r k = true ↔ r = j₀ := fun r ↦ by
    simp only [A', swapAdjCols_apply, Equiv.swap_apply_left]; exact hAk'_eq r
  have hA'k'_eq : ∀ r, A' r k' = true ↔ r = i₀ := fun r ↦ by
    simp only [A', k', swapAdjCols_apply, Equiv.swap_apply_right]; exact hAk_eq r
  have hnw_A_k1 := nwCount_succ_right_of_unique hAk_eq
  have hnw_A_k2 : ∀ i, nwCount A i k2 = nwCount A i k.succ + if j₀.1 < i.1 then 1 else 0 :=
    fun i ↦ by simpa only [hk'_cast, hk'_succ] using nwCount_succ_right_of_unique hAk'_eq i
  have hnw_A'_k1 := nwCount_succ_right_of_unique hA'k_eq
  have hzero_A : ∀ (r : Fin m) (c : Fin n), j₀ < r → c.1 ≤ k.1 + 1 → A r c = false := by
    intro r c hr hc; by_cases hlt : c < k
    · exact hM0 r c hr hlt
    · by_cases hck : c = k
      · subst hck
        exact Bool.eq_false_iff.mpr fun hv ↦ absurd ((hAk_eq r).mp hv ▸ hij) (not_lt.mpr hr.le)
      · obtain rfl : c = k' := Fin.ext (by
          have : ¬ c.1 < k.1 := hlt; have : c.1 ≠ k.1 := fun h ↦ hck (Fin.ext h); dsimp [k']; omega)
        exact Bool.eq_false_iff.mpr fun hv ↦ absurd ((hAk'_eq r).mp hv ▸ hr) (lt_irrefl _)
  have hzero_A' : ∀ (r : Fin m) (c : Fin n), j₀ < r → c.1 ≤ k.1 + 1 → A' r c = false := by
    intro r c hr hc; simp only [A', swapAdjCols_apply, Equiv.swap_apply_def]
    refine hzero_A r _ hr ?_; split_ifs <;> simp_all [k']
  have hmid_A_le : ∀ (Λ : DualGrowth A) (i : Fin (m + 1)),
      i.1 ≤ j₀.1 → Λ.grid i k.succ = Λ.grid i k2 :=
    fun Λ i hi ↦ eq_of_le_of_card_eq (hk'_cast ▸ hk'_succ ▸ (Λ.vertical_col i k').le) (by
      rw [Λ.card_eq, Λ.card_eq, hnw_A_k2 i, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero])
  have hmid_A'_le : ∀ (Λ' : DualGrowth A') (i : Fin (m + 1)),
      i.1 ≤ j₀.1 → Λ'.grid i k.succ = Λ'.grid i k.castSucc := fun Λ' i hi ↦
    (eq_of_le_of_card_eq (Λ'.vertical_col i k).le (by
      rw [Λ'.card_eq, Λ'.card_eq, hnw_A'_k1 i,
        ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero])).symm
  refine dRSKJackPProb_eq_of_outerGrid_fibers k hk P fun G ↦ ?_
  let mu := G j₀.castSucc k.castSucc; let rho := G j₀.castSucc k2
  let lamG := G j₀.succ k.castSucc; let nu := G j₀.succ k2
  have hvalid : ∀ {B : BoolMatrix m n} (Λ : DualGrowth B), outerGrid k.succ Λ.grid = G →
      (∀ i j, j ≠ k.succ → nwCount B i j = nwCount A i j) →
      (∀ r c, j₀ < r → c.1 ≤ k.1 + 1 → B r c = false) →
      (∀ (i : Fin (m + 1)), i.1 ≤ j₀.1 → (Λ.grid i k2).IsVerticalStrip (Λ.grid i k.castSucc)) →
      ValidOuter A k hk j₀ G := fun Λ hG hnw hzb hst ↦ by
    have hEq : ∀ i j, j ≠ k.succ → G i j = Λ.grid i j := fun i j hj ↦ by
      rw [← hG, outerGrid_ne k.succ Λ.grid i hj]
    refine ⟨fun i ↦ by rw [← hG]; simp [outerGrid],
      fun i j hj ↦ by rw [hEq i j hj, Λ.card_eq, hnw i j hj],
      fun i j hj ↦ by rw [hEq _ j hj, hEq _ j hj]; exact Λ.interlaced_row i j,
      fun i j hjk hjk' ↦ by
        rw [hEq i j.succ (succ_ne_succ_of_ne hjk),
          hEq i j.castSucc (castSucc_ne_succ_of_ne hk hjk')]
        exact Λ.vertical_col i j,
      fun i hi ↦ by rw [hEq i k2 hk2_ne, hEq i k.castSucc hk0_ne]; exact hst i hi,
      fun i hi ↦ ⟨by rw [hEq i k.castSucc hk0_ne, hEq j₀.succ k.castSucc hk0_ne]
                     exact grid_const_below hzb Λ i k.castSucc hi (by simp),
        by rw [hEq i k2 hk2_ne, hEq j₀.succ k2 hk2_ne]
           exact grid_const_below hzb Λ i k2 hi (by simp [k2])⟩⟩
  by_cases hV : ValidOuter A k hk j₀ G
  swap
  · rw [Finset.filter_eq_empty_iff.mpr (fun Λ' _ hG ↦ hV (hvalid Λ' hG
          (fun i j hj ↦ nwCount_swapAdjCols_of_ne A k hk i (fun hv ↦ hj (Fin.ext hv)))
          hzero_A' (fun i hi ↦ by
            rw [← hmid_A'_le Λ' i hi]; exact hk'_cast ▸ hk'_succ ▸ Λ'.vertical_col i k'))),
        Finset.filter_eq_empty_iff.mpr (fun Λ _ hG ↦ hV (hvalid Λ hG (fun _ _ _ ↦ rfl) hzero_A
          (fun i hi ↦ by rw [← hmid_A_le Λ i hi]; exact Λ.vertical_col i k))),
        Finset.sum_empty, Finset.sum_empty]
  have hV' : ValidOuter A' k hk j₀ G :=
    ⟨hV.1, fun i j hj ↦ by
      rw [hV.2.1 i j hj, ← nwCount_swapAdjCols_of_ne A k hk i (fun hv ↦ hj (Fin.ext hv))],
      hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2⟩
  have hmu_le_rho : mu ≤ rho := (hV.2.2.2.2.1 j₀.castSucc (by simp)).le
  have hij_val : i₀.1 < j₀.1 := hij
  have hrho_card : rho.card = mu.card + 1 := by
    rw [hV.2.1 j₀.castSucc k2 hk2_ne, hV.2.1 j₀.castSucc k.castSucc hk0_ne,
      hnw_A_k2 j₀.castSucc, hnw_A_k1 j₀.castSucc]
    simp only [Fin.val_castSucc, hij_val, lt_irrefl, ↓reduceIte, add_zero]
  have hlam_mu : lamG.InterlacedBy mu := hV.2.2.1 j₀ k.castSucc hk0_ne
  have hU_pair : ∀ {B : BoolMatrix m n} (Λ : DualGrowth B) (top : YoungDiagram),
      outerGrid k.succ Λ.grid = G → Λ.grid j₀.castSucc k.succ = top →
      Λ.grid j₀.succ k.succ ∈ USet lamG top
        (((lamG ⊓ top).cells \ mu.cells).card + if B j₀ k then 1 else 0) ∧
      nu ∈ USet (Λ.grid j₀.succ k.succ) rho
        (((Λ.grid j₀.succ k.succ ⊓ rho).cells \ top.cells).card + if B j₀ k' then 1 else 0) := by
    intro B Λ top hG htop
    have hEq : ∀ i j, j ≠ k.succ → Λ.grid i j = G i j := fun i j hj ↦ by
      rw [← hG, outerGrid_ne k.succ Λ.grid i hj]
    have h1 := Λ.mem_USet_square j₀ k; rw [Λ.squareK_eq_rem_add j₀ k,
      hEq j₀.succ k.castSucc hk0_ne, hEq j₀.castSucc k.castSucc hk0_ne, htop] at h1
    have h2 := Λ.mem_USet_square j₀ k'; rw [Λ.squareK_eq_rem_add j₀ k', hk'_cast, hk'_succ,
      hEq j₀.castSucc k2 hk2_ne, hEq j₀.succ k2 hk2_ne, htop] at h2
    exact ⟨h1, h2⟩
  have hsumI := base_fiber_sum (α := α) (B := A) k hk j₀ G k2 (Or.inl rfl)
    (caseISet mu lamG rho nu) hzero_A hV hmid_A_le
    (fun i hi ↦ by rw [hnw_A_k2 i, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero])
    (by rw [hnw_A_k1 j₀.succ, hV.2.1 j₀.succ k.castSucc hk0_ne,
      ite_eq_left_iff.mpr (fun h ↦ absurd (show i₀.1 < j₀.succ.1 by simp; omega) h)])
    (fun Λ hG ↦ by
      have hp := hU_pair Λ rho hG ((hmid_A_le Λ j₀.castSucc (by simp)).trans
        (by rw [show rho = G j₀.castSucc k2 from rfl, ← hG, outerGrid_ne k.succ Λ.grid _ hk2_ne]))
      have hAkj₀ : A j₀ k = false :=
        Bool.eq_false_iff.mpr fun hv ↦ absurd ((hAk_eq j₀).mp hv) hij.ne'
      simp only [hAkj₀, show A j₀ k' = true from hj₀,
        Bool.false_eq_true, ↓reduceIte, add_zero] at hp
      exact mem_caseISet.mpr hp)
    (fun pi hpi ↦ by
      obtain ⟨hU1, hU2⟩ := mem_caseISet.mp hpi; rw [mem_USet] at hU1 hU2
      have h1c := hU1.2.2
      have hsup_inf : (lamG ⊔ rho).card + (lamG ⊓ rho).card = lamG.card + rho.card :=
        Finset.card_union_add_card_inter lamG.cells rho.cells
      have ha : (pi.cells \ (lamG ⊔ rho).cells).card + (lamG ⊔ rho).card = pi.card :=
        Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr (sup_le hU1.1.le hU1.2.1.le))
      have hb : ((lamG ⊓ rho).cells \ mu.cells).card + mu.card = (lamG ⊓ rho).card :=
        Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr (le_inf hlam_mu.le hmu_le_rho))
      refine ⟨hU1.1, hU1.2.1, hU2.1, ?_⟩; change pi.card = lamG.card + 1
      simp only [YoungDiagram.card] at hsup_inf ha hb hrho_card ⊢; omega)
  have hsumII := base_fiber_sum (α := α) (B := A') k hk j₀ G k.castSucc (Or.inr rfl)
    (caseIISet mu lamG rho nu) hzero_A' hV' hmid_A'_le
    (fun i hi ↦ by rw [hnw_A'_k1 i, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero])
    (by rw [hnw_A'_k1 j₀.succ, nwCount_swapAdjCols_of_ne A k hk j₀.succ (j := k.castSucc) (by simp),
      hV.2.1 j₀.succ k.castSucc hk0_ne,
      ite_eq_left_iff.mpr (fun h ↦ absurd (show j₀.1 < j₀.succ.1 by simp) h)])
    (fun Λ' hG ↦ by
      have hp := hU_pair Λ' mu hG ((hmid_A'_le Λ' j₀.castSucc (by simp)).trans
        (by rw [show mu = G j₀.castSucc k.castSucc from rfl, ← hG,
          outerGrid_ne k.succ Λ'.grid _ hk0_ne]))
      have hA'k'j₀ : A' j₀ k' = false :=
        Bool.eq_false_iff.mpr fun hv ↦ absurd ((hA'k'_eq j₀).mp hv) hij.ne'
      simp only [(hA'k_eq j₀).mpr rfl, hA'k'j₀, Bool.false_eq_true, ↓reduceIte, add_zero] at hp
      exact mem_caseIISet.mpr hp)
    (fun pi hpi ↦ by
      obtain ⟨hU1, hU2⟩ := mem_caseIISet.mp hpi; rw [mem_USet] at hU1 hU2
      have h1c := hU1.2.2
      rw [inf_eq_right.mpr hlam_mu.le, Finset.sdiff_self, Finset.card_empty, zero_add,
        sup_eq_left.mpr hlam_mu.le] at h1c
      have ha : (pi.cells \ lamG.cells).card + lamG.card = pi.card :=
        Finset.card_sdiff_add_card_eq_card (cells_subset_iff.mpr hU1.1.le)
      refine ⟨hU1.1, hU1.2.1, hU2.1, ?_⟩; change pi.card = lamG.card + 1
      simp only [YoungDiagram.card] at ha ⊢; omega)
  rw [hsumI, hsumII, ← jackCaseI_def, ← jackCaseII_def,
    jackCaseI_eq_jackCaseII hα hmu_le_rho hrho_card lamG nu]

end BaseCase

/-! ### 3. Induction on `M_k(A)` and Theorem 6.5 -/

section Theorem65

/-- Number of `1`-entries in `A` strictly below row `r` and strictly to the left of column `c`
(`M_k(A)` in the proof of Theorem 6.5). -/
def belowLeftCount {m n : ℕ} (A : BoolMatrix m n) (r : Fin m) (c : Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n ↦ r < p.1 ∧ p.2 < c ∧ A p.1 p.2 = true).card

theorem belowLeftCount_def {m n : ℕ} (A : BoolMatrix m n) (r : Fin m) (c : Fin n) :
    belowLeftCount A r c =
      (Finset.univ.filter fun p : Fin m × Fin n ↦ r < p.1 ∧ p.2 < c ∧ A p.1 p.2 = true).card := by
  rfl

/-- Permutation that moves column `l` right by `t` adjacent swaps (to position `l + t`). -/
private def moveRightPerm {n : ℕ} (l : Fin n) :
    ∀ (t : ℕ), l.1 + t < n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | t + 1, ht => moveRightPerm l t (by omega) * Equiv.swap ⟨l.1 + t, by omega⟩ ⟨l.1 + t + 1, ht⟩

private theorem moveRightPerm_val {n : ℕ} (l : Fin n) :
    ∀ (t : ℕ) (ht : l.1 + t < n) (j : Fin n),
      (moveRightPerm l t ht j).1 =
        if j.1 < l.1 then j.1 else if j.1 < l.1 + t then j.1 + 1
        else if j.1 = l.1 + t then l.1 else j.1
  | 0, _, j => by simp only [moveRightPerm, Equiv.Perm.one_apply, add_zero]; split_ifs <;> omega
  | t + 1, ht, j => by
    simp only [moveRightPerm, Equiv.Perm.mul_apply, moveRightPerm_val l t (by omega),
      Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private theorem moveRightPerm_comm {n : ℕ} (l k : Fin n) (hlk : l < k) (hk : k.1 + 1 < n) :
    let a : Fin n := ⟨k.1 - 1, by omega⟩
    let ha : a.1 + 1 < n := by have : l.1 < k.1 := hlk; dsimp only [a]; omega
    moveRightPerm l (k.1 + 1 - l.1) (by omega) * Equiv.swap a ⟨a.1 + 1, ha⟩ =
      Equiv.swap k ⟨k.1 + 1, hk⟩ * moveRightPerm l (k.1 + 1 - l.1) (by omega) := by
  intro a ha; have hlt : l.1 < k.1 := hlk
  rw [show (⟨a.1 + 1, ha⟩ : Fin n) = k from Fin.ext (by dsimp only [a]; omega)]
  ext j; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hma : (moveRightPerm l (k.1 + 1 - l.1) (by omega) a).1 = k.1 := by
    rw [moveRightPerm_val]; dsimp only [a]; split_ifs <;> omega
  have hmk : (moveRightPerm l (k.1 + 1 - l.1) (by omega) k).1 = k.1 + 1 := by
    rw [moveRightPerm_val]; split_ifs <;> omega
  have hmj := moveRightPerm_val l (k.1 + 1 - l.1) (by omega) j
  split_ifs at hmj ⊢ <;> simp only [Fin.ext_iff] at * <;> dsimp only [a] at * <;> omega

/-- Strong-induction core for Theorem 6.5 on `M = belowLeftCount A (max i₁ i₂) k`. -/
private theorem jack_swap_adj_cols_aux {α : ℝ} (hα : 0 < α) {m n : ℕ}
    {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) :
    ∀ M : ℕ, ∀ (A : BoolMatrix m n), HasAtMostOnePerCol A →
      ∀ (k : Fin n) (hk : k.1 + 1 < n) (i₁ i₂ : Fin m),
        A i₁ k = true → A i₂ ⟨k.1 + 1, hk⟩ = true →
        belowLeftCount A (max i₁ i₂) k ≤ M →
        dRSKJackPProb α (swapAdjCols A k hk) P = dRSKJackPProb α A P := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro A hA k hk i₁ i₂ hi₁ hi₂ hM
    set j₀ : Fin m := max i₁ i₂
    by_cases hM0 : belowLeftCount A j₀ k = 0
    · have hzero : ∀ (r : Fin m) (c : Fin n), j₀ < r → c < k → A r c = false := fun r c hr hc ↦
        Bool.eq_false_iff.mpr fun hval ↦ by
          have : 0 < belowLeftCount A j₀ k := Finset.card_pos.mpr
            ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hc, hval⟩⟩
          omega
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact jack_swap_adj_cols_base_lt hα hA k hk hlt hi₁ hi₂
          (max_eq_right hlt.le ▸ hzero) P
      · have hcol_eq : ∀ r : Fin m, A r ⟨k.1 + 1, hk⟩ = A r k := fun r ↦ by
          by_cases hr : r = i₁
          · rw [hr, hi₁, hi₂]
          · rw [Bool.eq_false_iff.mpr fun h ↦ hr (eq_of_hasAtMostOnePerCol hA h hi₂),
              Bool.eq_false_iff.mpr fun h ↦ hr (eq_of_hasAtMostOnePerCol hA h hi₁)]
        rw [show swapAdjCols A k hk = A by
          ext r c; simp only [swapAdjCols_apply, Equiv.swap_apply_def]
          split_ifs with h1 h2 <;> [rw [h1, hcol_eq]; rw [h2, ← hcol_eq]; rfl]]
      · have hj₀_eq : j₀ = i₁ := max_eq_left hgt.le
        have hzero' : ∀ (r : Fin m) (c : Fin n), i₁ < r → c < k →
            swapAdjCols A k hk r c = false := fun r c hr hc ↦ by
          simp only [swapAdjCols_apply, Equiv.swap_apply_def]
          have h1 : c ≠ k := ne_of_lt hc
          have h2 : c ≠ ⟨k.1 + 1, hk⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; have : c.1 < k.1 := hc; omega
          simp only [h1, h2, ↓reduceIte]; exact hzero r c (hj₀_eq ▸ hr) hc
        have hbase := jack_swap_adj_cols_base_lt hα (hasAtMostOnePerCol_swapAdjCols hA k hk)
          k hk hgt (by simp [hi₂]) (by simp [hi₁]) hzero' P
        rw [swapAdjCols_involutive] at hbase; exact hbase.symm
    · obtain ⟨⟨r_ex, c_ex⟩, hex⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hM0)
      have hex' := (Finset.mem_filter.mp hex).2
      let cols : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦
        c < k ∧ ∃ r : Fin m, j₀ < r ∧ A r c = true
      have hcols_ne : cols.Nonempty :=
        ⟨c_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex'.2.1, r_ex, hex'.1, hex'.2.2⟩⟩
      let l : Fin n := cols.max' hcols_ne
      have hl_mem := (Finset.mem_filter.mp (Finset.max'_mem cols hcols_ne)).2
      have hlk : l < k := hl_mem.1; have hlk_val : l.1 < k.1 := hlk
      obtain ⟨r₀, hr₀_gt, hr₀_A⟩ := hl_mem.2
      have hl_max : ∀ (c : Fin n) (r : Fin m), l < c → c < k → j₀ < r → A r c = false :=
        fun c r hlc hck hr ↦ Bool.eq_false_iff.mpr fun hval ↦ absurd hlc (not_lt.mpr
          (Finset.le_max' cols c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck, r, hr, hval⟩)))
      have hcard_lt : ∀ {B : BoolMatrix m n} {rB : Fin m} {cB : Fin n},
          (∀ p : Fin m × Fin n, rB < p.1 → p.2 < cB → B p.1 p.2 = true →
            j₀ < p.1 ∧ p.2 < k ∧ A p.1 p.2 = true) →
          ¬ (rB < r₀ ∧ l < cB ∧ B r₀ l = true) →
          belowLeftCount B rB cB < belowLeftCount A j₀ k := fun hsub hnot ↦ by
        rw [belowLeftCount_def, belowLeftCount_def]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hsub p hp.1 hp.2.1 hp.2.2
        · have hm : (r₀, l) ∈ Finset.univ.filter (fun p : Fin m × Fin n ↦
              j₀ < p.1 ∧ p.2 < k ∧ A p.1 p.2 = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀_gt, hlk, hr₀_A⟩
          rw [← heq, Finset.mem_filter] at hm; exact hnot hm.2
      have hmove : ∀ (B : BoolMatrix m n), HasAtMostOnePerCol B →
          (∀ (r : Fin m) (c : Fin n), c < k → B r c = A r c) →
          (∀ (r : Fin m), j₀ < r → B r k = false) →
          ∀ (t : ℕ) (ht : l.1 + t ≤ k.1 + 1),
            dRSKJackPProb α (fun i j ↦ B i (moveRightPerm l t (by omega) j)) P =
              dRSKJackPProb α B P := by
        intro B hB hB_lt hBk t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          let Bt : BoolMatrix m n := fun i j ↦ B i (moveRightPerm l t (by omega) j)
          let c : Fin n := ⟨l.1 + t, by omega⟩
          have hc : c.1 + 1 < n := by dsimp only [c]; omega
          let c' : Fin n := ⟨c.1 + 1, hc⟩
          rw [show (fun i j ↦ B i (moveRightPerm l (t + 1) (by omega) j)) =
            swapAdjCols Bt c hc by ext i j; rfl, ← iht (by omega)]
          have hBt : HasAtMostOnePerCol Bt := hasAtMostOnePerCol_perm hB (moveRightPerm l t _)
          by_cases hcol_c' : ∀ r : Fin m, Bt r c' = false
          · have hswap := jack_swap_adj_cols_of_col_false (α := α)
              (A := swapAdjCols Bt c hc) c hc (fun r ↦ by simp [c', hcol_c' r]) P
            rw [swapAdjCols_involutive] at hswap; exact hswap.symm
          · push Not at hcol_c'; obtain ⟨r', hr'⟩ := hcol_c'
            have hr₀_Bt : Bt r₀ c = true := by
              have hpc : moveRightPerm l t (by omega) c = l :=
                Fin.ext (by rw [moveRightPerm_val]; dsimp only [c]; split_ifs <;> omega)
              simp only [Bt, hpc, hB_lt r₀ l hlk]; exact hr₀_A
            have hcnt_lt : belowLeftCount Bt (max r₀ r') c < belowLeftCount A j₀ k :=
              hcard_lt (fun ⟨r, j⟩ hr hj hBt_val ↦ by
                have hr_gt : j₀ < r := lt_trans hr₀_gt (lt_of_le_of_lt (le_max_left r₀ r') hr)
                have hjlt : j.1 < l.1 + t := hj
                let j' : Fin n := moveRightPerm l t (by omega) j
                have hj'_val : j'.1 = if j.1 < l.1 then j.1 else j.1 + 1 := by
                  simp only [j', moveRightPerm_val]; split_ifs <;> omega
                change B r j' = true at hBt_val
                by_cases hjl : j.1 < l.1
                · have hjj' : j' = j := Fin.ext (by rw [hj'_val, ite_eq_left_iff.mpr (by omega)])
                  rw [hjj', hB_lt r j (lt_trans hjl hlk)] at hBt_val
                  exact ⟨hr_gt, lt_trans hjl hlk, hBt_val⟩
                · have hj'v : j'.1 = j.1 + 1 := by rw [hj'_val, ite_eq_right_iff.mpr (by omega)]
                  by_cases hj'k : j' < k
                  · rw [hB_lt r j' hj'k, hl_max j' r (show l.1 < j'.1 by omega) hj'k hr_gt]
                      at hBt_val; simp at hBt_val
                  · have hj'eq : j' = k := Fin.ext (by have : ¬ j'.1 < k.1 := hj'k; omega)
                    rw [hj'eq, hBk r hr_gt] at hBt_val; simp at hBt_val)
                (fun h ↦ absurd h.1 (not_lt.mpr (le_max_left r₀ r')))
            exact ih _ (lt_of_lt_of_le hcnt_lt hM) Bt hBt c hc r₀ r' hr₀_Bt
              (Bool.eq_true_of_not_eq_false hr') le_rfl
      set A' := swapAdjCols A k hk; set d : ℕ := k.1 + 1 - l.1
      have hbelow : ∀ {c : Fin n} {i : Fin m}, i ≤ j₀ → A i c = true →
          ∀ r : Fin m, j₀ < r → A r c = false := fun {c i} hi hic r hr ↦
        Bool.eq_false_iff.mpr fun hv ↦
          absurd hr (not_lt.mpr (eq_of_hasAtMostOnePerCol hA hv hic ▸ hi))
      have hA'_lt : ∀ (r : Fin m) (c : Fin n), c < k → A' r c = A r c := fun r c hc ↦ by
        simp only [A', swapAdjCols_apply, Equiv.swap_apply_def]
        have h1 : c ≠ k := ne_of_lt hc
        have h2 : c ≠ ⟨k.1 + 1, hk⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; have : c.1 < k.1 := hc; omega
        simp only [h1, h2, ↓reduceIte]
      have hmoveA := hmove A hA (fun _ _ _ ↦ rfl) (hbelow (le_max_left i₁ i₂) hi₁) d (by omega)
      have hmoveA' := hmove A' (hasAtMostOnePerCol_swapAdjCols hA k hk) hA'_lt
        (fun r hr ↦ by
          simpa only [A', swapAdjCols_apply, Equiv.swap_apply_left] using
            (hbelow (le_max_right i₁ i₂) hi₂ r hr)) d (by omega)
      let σ : Equiv.Perm (Fin n) := moveRightPerm l d (by omega)
      let Bd : BoolMatrix m n := fun i j ↦ A i (σ j)
      let k_prev : Fin n := ⟨k.1 - 1, by omega⟩
      have hk_prev : k_prev.1 + 1 < n := by dsimp only [k_prev]; omega
      have hBd_i₁ : Bd i₁ k_prev = true := by
        change A i₁ (σ k_prev) = true
        rw [show σ k_prev = k from
          Fin.ext (by simp only [σ, moveRightPerm_val, k_prev]; split_ifs <;> omega)]; exact hi₁
      have hBd_i₂ : Bd i₂ ⟨k_prev.1 + 1, hk_prev⟩ = true := by
        change A i₂ (σ ⟨k_prev.1 + 1, hk_prev⟩) = true
        rw [show σ ⟨k_prev.1 + 1, hk_prev⟩ = ⟨k.1 + 1, hk⟩ from
          Fin.ext (by simp only [σ, moveRightPerm_val, k_prev]; split_ifs <;> omega)]; exact hi₂
      have hmid_cnt_lt : belowLeftCount Bd j₀ k_prev < belowLeftCount A j₀ k :=
        hcard_lt (fun ⟨r, j⟩ hr hj hBd_val ↦ by
          have hj_lt : j.1 < k.1 - 1 := hj
          have hσ_val := moveRightPerm_val l d (by omega) j
          change A r (σ j) = true at hBd_val
          by_cases hjl : j.1 < l.1
          · rw [show σ j = j from Fin.ext (by simp only [σ, hσ_val, hjl, ↓reduceIte])] at hBd_val
            exact ⟨hr, lt_trans hjl hlk, hBd_val⟩
          · have hσv : (σ j).1 = j.1 + 1 := by simp only [σ, hσ_val]; split_ifs <;> omega
            rw [hl_max (σ j) r (show l.1 < (σ j).1 by omega)
              (show (σ j).1 < k.1 by omega) hr] at hBd_val; simp at hBd_val)
          (fun ⟨_, hl1, hBd_val⟩ ↦ by
            have : l.1 < k.1 - 1 := hl1
            have hσv : (σ l).1 = l.1 + 1 := by simp only [σ, moveRightPerm_val]; split_ifs <;> omega
            change A r₀ (σ l) = true at hBd_val
            rw [hl_max (σ l) r₀ (show l.1 < (σ l).1 by omega)
              (show (σ l).1 < k.1 by omega) hr₀_gt] at hBd_val; simp at hBd_val)
      have hmid_eq := ih _ (lt_of_lt_of_le hmid_cnt_lt hM) Bd (hasAtMostOnePerCol_perm hA σ)
        k_prev hk_prev i₁ i₂ hBd_i₁ hBd_i₂ le_rfl
      have hcomm : swapAdjCols Bd k_prev hk_prev = fun i j ↦ A' i (σ j) := by
        ext i j; exact congrArg (A i) (Equiv.congr_fun (moveRightPerm_comm l k hlk hk) j)
      rw [← hmoveA', ← hcomm, hmid_eq, hmoveA]

/-- **Theorem 6.5 (`thm:Jack`)**: Let `A` be an `m × n` `{0, 1}`-matrix with at most one `1` entry
in each column. In the Jack limit (`α > 0`), interchanging two adjacent columns of `A` leaves the
marginal `P`-tableau probability `dRSKJackPProb α A P` unchanged. -/
theorem jack_swap_adj_cols {α : ℝ} (hα : 0 < α) {m n : ℕ} {A : BoolMatrix m n}
    (hA : HasAtMostOnePerCol A) (k : Fin n) (hk : k.1 + 1 < n)
    {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) :
    dRSKJackPProb α (swapAdjCols A k hk) P = dRSKJackPProb α A P := by
  by_cases h1 : ∀ i : Fin m, A i k = false
  · exact jack_swap_adj_cols_of_col_false k hk h1 P
  · by_cases h2 : ∀ i : Fin m, A i ⟨k.1 + 1, hk⟩ = false
    · have h := jack_swap_adj_cols_of_col_false (α := α) (A := swapAdjCols A k hk) k hk
        (fun i ↦ by simp [h2 i]) P
      rw [swapAdjCols_involutive] at h; exact h.symm
    · push Not at h1 h2; obtain ⟨i₁, hi₁⟩ := h1; obtain ⟨i₂, hi₂⟩ := h2
      exact jack_swap_adj_cols_aux hα P (belowLeftCount A (max i₁ i₂) k) A hA k hk i₁ i₂
        (Bool.eq_true_of_not_eq_false hi₁) (Bool.eq_true_of_not_eq_false hi₂) le_rfl

/-- Limit formulation of Theorem 6.5: as `t → 1⁻` with `q = t^α`, the marginal `P`-tableau
distributions of `A` and `swapAdjCols A k hk` converge to the same limit `dRSKJackPProb α A P`. -/
theorem tendsto_dRSKPProb_swapAdjCols_jack {α : ℝ} (hα : 0 < α) {m n : ℕ} {A : BoolMatrix m n}
    (hA : HasAtMostOnePerCol A) (k : Fin n) (hk : k.1 + 1 < n)
    {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) :
    Tendsto (fun t : ℝ ↦ dRSKPProb (t ^ α) t A P) (𝓝[Ioo (0 : ℝ) 1] 1)
        (𝓝 (dRSKJackPProb α A P)) ∧
      Tendsto (fun t : ℝ ↦ dRSKPProb (t ^ α) t (swapAdjCols A k hk) P) (𝓝[Ioo (0 : ℝ) 1] 1)
        (𝓝 (dRSKJackPProb α A P)) :=
  ⟨tendsto_dRSKPProb_jack_Ioo hα A P,
    jack_swap_adj_cols hα hA k hk P ▸ tendsto_dRSKPProb_jack_Ioo hα (swapAdjCols A k hk) P⟩

private theorem jack_swap_cols_lt {α : ℝ} (hα : 0 < α) {m n : ℕ} {lam : YoungDiagram}
    (P : TauCeti.BoundedSSYT m lam) :
    ∀ (d : ℕ) (A : BoolMatrix m n), HasAtMostOnePerCol A →
      ∀ (a b : Fin n), b.1 = a.1 + d + 1 →
        dRSKJackPProb α (fun i j ↦ A i (Equiv.swap a b j)) P = dRSKJackPProb α A P := by
  intro d; induction d with
  | zero =>
    intro A hA a b hab; have ha : a.1 + 1 < n := by omega
    obtain rfl : b = ⟨a.1 + 1, ha⟩ := Fin.ext (by omega)
    exact jack_swap_adj_cols hα hA a ha P
  | succ d ih =>
    intro A hA a b hab
    have ha : a.1 + 1 < n := by omega
    let a' : Fin n := ⟨a.1 + 1, ha⟩
    have haa' : a ≠ a' := fun h ↦ by have := congrArg Fin.val h; simp [a'] at this
    have ha'b : a' ≠ b := fun h ↦ by have := congrArg Fin.val h; simp [a'] at this; omega
    have hab' : a ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
    have hconj : Equiv.swap a b = Equiv.swap a a' * Equiv.swap a' b * Equiv.swap a a' := by
      ext j; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all [haa'.symm, ha'b.symm, hab'.symm]
    have hcomp : (fun i j ↦ A i (Equiv.swap a b j)) =
        swapAdjCols (fun i j ↦ (swapAdjCols A a ha) i (Equiv.swap a' b j)) a ha := by
      ext i j; simp only [hconj, Equiv.Perm.mul_apply, swapAdjCols_apply]; rfl
    rw [hcomp]; have h1 := hasAtMostOnePerCol_swapAdjCols hA a ha
    rw [jack_swap_adj_cols hα (hasAtMostOnePerCol_perm h1 (Equiv.swap a' b)) a ha P,
      ih (swapAdjCols A a ha) h1 a' b (by simp [a']; omega), jack_swap_adj_cols hα hA a ha P]

/-- **Column-permutation corollary of Theorem 6.5**: for any `{0, 1}`-matrix `A` with at most one
`1` per column and any column permutation `σ : Equiv.Perm (Fin n)`, permuting the columns of `A`
leaves `dRSKJackPProb α A P` unchanged. -/
theorem jack_permute_cols {α : ℝ} (hα : 0 < α) {m n : ℕ} {A : BoolMatrix m n}
    (hA : HasAtMostOnePerCol A) (σ : Equiv.Perm (Fin n))
    {lam : YoungDiagram} (P : TauCeti.BoundedSSYT m lam) :
    dRSKJackPProb α (fun i j ↦ A i (σ j)) P = dRSKJackPProb α A P := by
  induction σ using Equiv.Perm.swap_induction_on generalizing A with
  | one => rfl
  | swap_mul τ x y hxy ih =>
    change dRSKJackPProb α (fun i j ↦ (fun r c ↦ A r (Equiv.swap x y c)) i (τ j)) P = _
    rw [ih (hasAtMostOnePerCol_perm hA (Equiv.swap x y))]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact jack_swap_cols_lt hα P (y.1 - x.1 - 1) A hA x y (by have : x.1 < y.1 := hlt; omega)
    · rw [Equiv.swap_comm]
      exact jack_swap_cols_lt hα P (x.1 - y.1 - 1) A hA y x (by have : y.1 < x.1 := hgt; omega)

end Theorem65

/-! ### 4. Transpose Symmetry and Row-Swap Corollary for `Q`-Tableaux -/

section RowCorollary

/-- Jack-limit marginal `Q`-tableau probability `𝒫^{Jack}_α(A → Q)`. -/
noncomputable def dRSKJackQProb (α : ℝ) {m n : ℕ} (A : BoolMatrix m n)
    {lam : YoungDiagram} (Q : TauCeti.BoundedSSYT n lam.transpose) : ℝ := by
  classical
  exact ∑ Λ : DualGrowth A,
    if (⟨Λ.toShape, Λ.toQ⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT n d.transpose) = ⟨lam, Q⟩
    then dualGrowthJackFwdProb α Λ else 0

theorem dRSKJackQProb_def (α : ℝ) {m n : ℕ} (A : BoolMatrix m n)
    {lam : YoungDiagram} (Q : TauCeti.BoundedSSYT n lam.transpose)
    [DecidableEq (Σ d : YoungDiagram, TauCeti.BoundedSSYT n d.transpose)] :
    dRSKJackQProb α A Q =
      ∑ Λ : DualGrowth A,
        if (⟨Λ.toShape, Λ.toQ⟩ : Σ d : YoungDiagram, TauCeti.BoundedSSYT n d.transpose) = ⟨lam, Q⟩
        then dualGrowthJackFwdProb α Λ else 0 := by
  classical
  unfold dRSKJackQProb; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Transpose duality of the local Jack-limit forward probability (`α ↦ α⁻¹`). -/
theorem jackFwdProb_transpose {α : ℝ} (hα : 0 < α) {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    jackFwdProb α rho.transpose lam.transpose mu.transpose nu.transpose =
      jackFwdProb α⁻¹ lam rho mu nu := by
  have hmuT : mu.transpose ∈ DSetUnion rho.transpose lam.transpose k := by
    rw [mem_DSetUnion] at hmu ⊢
    exact hmu.imp (fun h ↦ mem_DSet_transpose.mpr (by simpa using h))
      (fun ⟨hk, h⟩ ↦ ⟨hk, mem_DSet_transpose.mpr (by simpa using h)⟩)
  have hnuT : nu.transpose ∈ USet rho.transpose lam.transpose k :=
    mem_USet_transpose.mpr (by simpa using hnu)
  have hcont : ContinuousAt (fun t : ℝ ↦ (t ^ α)⁻¹) 1 :=
    (Real.continuousAt_rpow_const (1 : ℝ) α (Or.inl one_ne_zero)).inv₀ (by simp)
  have hmap : Tendsto (fun t : ℝ ↦ (t ^ α)⁻¹) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝[Ioi (1 : ℝ)] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht
          exact (one_lt_inv₀ (Real.rpow_pos_of_pos ht.1 α)).mpr (Real.rpow_lt_one ht.1.le ht.2 hα))
  have hlim2 : Tendsto (fun t : ℝ ↦ fwdProb (t ^ α) t rho.transpose lam.transpose
      mu.transpose nu.transpose) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (jackFwdProb α⁻¹ lam rho mu nu)) := by
    refine ((tendsto_fwdProb_jack_Ioi (inv_pos.mpr hα) hmu hnu).comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpow : ((t ^ α)⁻¹) ^ α⁻¹ = t⁻¹ := by
      rw [Real.inv_rpow (Real.rpow_nonneg ht.1.le α), ← Real.rpow_mul ht.1.le,
        mul_inv_cancel₀ hα.ne', Real.rpow_one]
    dsimp only [Function.comp_apply]; rw [hpow, fwdProb_inv_eq_transpose]
  have hne : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
  exact tendsto_nhds_unique (tendsto_fwdProb_jack_Ioo hα hmuT hnuT) hlim2

/-- Transpose duality of the global Jack-limit dual growth probability (`α ↦ α⁻¹`). -/
theorem dualGrowthJackFwdProb_transpose {α : ℝ} (hα : 0 < α) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) :
    dualGrowthJackFwdProb α Λ.transpose = dualGrowthJackFwdProb α⁻¹ Λ := by
  rw [dualGrowthJackFwdProb_def, dualGrowthJackFwdProb_def, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simpa only [DualGrowth.transpose_grid] using
    jackFwdProb_transpose hα (Λ.mem_DSetUnion_square i j) (Λ.mem_USet_square i j)

/-- Marginal `Q`-tableau probability in the Jack limit equals the marginal `P`-tableau probability
of the transposed matrix at parameter `α⁻¹`. -/
theorem dRSKJackQProb_eq_dRSKJackPProb_transpose {α : ℝ} (hα : 0 < α) {m n : ℕ}
    (A : BoolMatrix m n) {lam : YoungDiagram} (Q : TauCeti.BoundedSSYT n lam.transpose) :
    dRSKJackQProb α A Q = dRSKJackPProb α⁻¹ A.transpose Q := by
  classical
  rw [dRSKJackQProb_def, dRSKJackPProb_def]
  refine Finset.sum_bij (fun Λ _ ↦ Λ.transpose) (fun _ _ ↦ Finset.mem_univ _)
    (fun Λ₁ _ Λ₂ _ h ↦ by
      ext i j c
      have hg := congrArg (fun X : DualGrowth A.transpose ↦ (X.grid j i).transpose) h
      simp only [DualGrowth.transpose_grid, YoungDiagram.transpose_transpose] at hg; rw [hg])
    (fun Λ' _ ↦ ⟨cast (congrArg DualGrowth (Matrix.transpose_transpose A)) Λ'.transpose,
      Finset.mem_univ _, by
        ext j i c
        rw [DualGrowth.transpose_grid,
          DualGrowth.dualGrowth_cast_grid (Matrix.transpose_transpose A),
          DualGrowth.transpose_grid, YoungDiagram.transpose_transpose]⟩)
    (fun Λ _ ↦ ?_)
  have hiff :
      ((⟨Λ.toShape, Λ.toQ⟩ : Σ d, TauCeti.BoundedSSYT n d.transpose) = ⟨lam, Q⟩) ↔
      ((⟨Λ.transpose.toShape, Λ.transpose.toP⟩ : Σ d, TauCeti.BoundedSSYT n d) =
        ⟨lam.transpose, Q⟩) := by
    have hcast : ∀ {d₁ d₂ : YoungDiagram} (hd : d₁ = d₂) (T : TauCeti.BoundedSSYT n d₁),
        (⟨d₂, cast (congrArg (TauCeti.BoundedSSYT n) hd) T⟩ :
          Σ d, TauCeti.BoundedSSYT n d) = ⟨d₁, T⟩ := by rintro d _ rfl T; rfl
    rw [show (⟨Λ.transpose.toShape, Λ.transpose.toP⟩ : Σ d, TauCeti.BoundedSSYT n d) =
        ⟨Λ.toShape.transpose, Λ.toQ⟩ by
      rw [DualGrowth.toP_transpose Λ]; exact hcast (DualGrowth.transpose_toShape Λ).symm Λ.toQ]
    refine ⟨fun h ↦ by cases h; rfl, fun h ↦ ?_⟩
    have hs : Λ.toShape = lam := by
      simpa only [YoungDiagram.transpose_transpose] using
        congrArg YoungDiagram.transpose (congrArg Sigma.fst h)
    have hsub : ∀ j : Fin (n + 1), subShape Λ.toQ j.1 = subShape Q j.1 := fun j ↦
      (show ∀ {d₁ d₂ : YoungDiagram} (T₁ : TauCeti.BoundedSSYT n d₁)
        (T₂ : TauCeti.BoundedSSYT n d₂), (⟨d₁, T₁⟩ : Σ d, _) = ⟨d₂, T₂⟩ →
        subShape T₁ j.1 = subShape T₂ j.1 from by rintro d _ T₁ T₂ h'; cases h'; rfl) Λ.toQ Q h
    exact Sigma.ext hs (Sigma.ext_iff.mp (sigma_ssyt_eq_of_subShape Λ.toQ Q hsub)).2
  have hprob : dualGrowthJackFwdProb α Λ = dualGrowthJackFwdProb α⁻¹ Λ.transpose := by
    simpa only [inv_inv] using (dualGrowthJackFwdProb_transpose (inv_pos.mpr hα) Λ).symm
  simp only [hiff, hprob]

/-- **Row-swap corollary of Theorem 6.5 (`degenerations.tex:374`)**: for any `m × n` `{0, 1}`-matrix
`A` with at most one `1` entry in each row, interchanging two adjacent rows preserves the
Jack-limit marginal `Q`-tableau probability `dRSKJackQProb α A Q`. -/
theorem jack_swap_adj_rows {α : ℝ} (hα : 0 < α) {m n : ℕ} {A : BoolMatrix m n}
    (hA : HasAtMostOnePerRow A) (k : Fin m) (hk : k.1 + 1 < m)
    {lam : YoungDiagram} (Q : TauCeti.BoundedSSYT n lam.transpose) :
    dRSKJackQProb α (swapAdjRows A k hk) Q = dRSKJackQProb α A Q := by
  rw [dRSKJackQProb_eq_dRSKJackPProb_transpose hα, dRSKJackQProb_eq_dRSKJackPProb_transpose hα,
    swapAdjRows_transpose_eq_swapAdjCols]
  exact jack_swap_adj_cols (inv_pos.mpr hα)
    (by rwa [← hasAtMostOnePerRow_transpose_iff, Matrix.transpose_transpose]) k hk Q

/-- **Row-permutation corollary of Theorem 6.5**: permuting the rows of a `{0, 1}`-matrix with at
most one `1` per row preserves `dRSKJackQProb α A Q`. -/
theorem jack_permute_rows {α : ℝ} (hα : 0 < α) {m n : ℕ} {A : BoolMatrix m n}
    (hA : HasAtMostOnePerRow A) (σ : Equiv.Perm (Fin m))
    {lam : YoungDiagram} (Q : TauCeti.BoundedSSYT n lam.transpose) :
    dRSKJackQProb α (fun i j ↦ A (σ i) j) Q = dRSKJackQProb α A Q := by
  let B : BoolMatrix m n := fun i j ↦ A (σ i) j
  change dRSKJackQProb α B Q = dRSKJackQProb α A Q
  rw [dRSKJackQProb_eq_dRSKJackPProb_transpose hα B Q,
    dRSKJackQProb_eq_dRSKJackPProb_transpose hα A Q]
  exact jack_permute_cols (inv_pos.mpr hα)
    (by rwa [← hasAtMostOnePerRow_transpose_iff, Matrix.transpose_transpose]) σ Q

end RowCorollary

end Papers.arxiv_2403_16243
