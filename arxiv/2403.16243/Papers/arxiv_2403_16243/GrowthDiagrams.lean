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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2403_16243.CornerSets
public import Papers.arxiv_2403_16243.Corners
public import Papers.arxiv_2403_16243.MacdonaldWeights
public import Papers.arxiv_2403_16243.Operators
public import Papers.arxiv_2403_16243.ProbDefs
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.VerticalStrip

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import TauCeti.Combinatorics.Young.SemistandardTableau

/-!
# Tableau-Chain Equivalences and Dual Growth Diagrams

This module formalizes the combinatorial preliminaries for dual growth diagrams in Section 2.3
of Frieden and Schreier-Aigner (`arXiv:2403.16243`), using standard Lean axioms:

- Equivalences between `BoundedSSYT m λ` and horizontal-strip chains
  `⊥ = λ_0 ≺ λ_1 ≺ ⋯ ≺ λ_m = λ` (`chainToBoundedSSYT`, `boundedSSYTChainEquiv`), and duality
  with vertical-strip chains (`vertChainToDualSSYT`, `dualBoundedSSYTChainEquiv`).
- `DualGrowth A` for an `m × n` `{0, 1}`-matrix `A` (Definition 2.6), boundary tableaux
  `DualGrowth.toP` and `DualGrowth.toQ`, finiteness (`Fintype`), local square strip and cardinality
  relations (`squareK`, `mem_USet_square`, `squareK_eq_rem_add`, `mem_DSetUnion_square`), and
  matrix transposition (`DualGrowth.transpose`, `DualGrowth.transposeEquiv`).
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open Finset

/-- Local decidable equality on `YoungDiagram`. -/
local instance instDecidableEqYDGD : DecidableEq YoungDiagram := decidableEqYD

/-! ### Tableau / interlacing-chain equivalences -/

section TableauChains

/-- Helper lemma: casting a `TauCeti.BoundedSSYT m lam` along `lam = lam'` preserves entries. -/
theorem boundedSSYT_cast_val {m : ℕ} {lam lam' : YoungDiagram} (h : lam = lam')
    (T : TauCeti.BoundedSSYT m lam) (r j : ℕ) :
    (cast (congrArg (TauCeti.BoundedSSYT m) h) T).1 r j = T.1 r j := by
  subst h; rfl

/-- Helper lemma: casting a `TauCeti.BoundedSSYT m lam` preserves `subShape`. -/
theorem subShape_cast {m : ℕ} {lam lam' : YoungDiagram} (h : lam = lam')
    (T : TauCeti.BoundedSSYT m lam) (k : ℕ) :
    subShape (cast (congrArg (TauCeti.BoundedSSYT m) h) T) k = subShape T k := by
  subst h; rfl

/-- The transpose of the empty Young diagram is empty. -/
theorem transpose_bot_yd : (⊥ : YoungDiagram).transpose = ⊥ := by
  ext c; simp

/-- Build a bounded SSYT of shape `lam` inductively from a chain
`c 0 = ⊥ ≺ c 1 ≺ ⋯ ≺ c m = lam`. Returns `TauCeti.BoundedSSYT m (c (Fin.last m))`. -/
def chainToBoundedSSYT : ∀ (m : ℕ) (c : Fin (m + 1) → YoungDiagram),
    c 0 = ⊥ → (∀ i : Fin m, (c i.succ).InterlacedBy (c i.castSucc)) →
    TauCeti.BoundedSSYT m (c (Fin.last m))
  | 0, c, hc0, _ => by
    have h0 : ⊥ = c (Fin.last 0) := hc0.symm
    exact cast (congrArg (TauCeti.BoundedSSYT 0) h0) default
  | m + 1, c, hc0, hstep =>
    let prev := chainToBoundedSSYT m (fun i ↦ c i.castSucc) hc0 (fun i ↦ hstep i.castSucc)
    TauCeti.BoundedSSYT.extend (hstep (Fin.last m)) prev

theorem subShape_chainToBoundedSSYT : ∀ (m : ℕ) (c : Fin (m + 1) → YoungDiagram)
    (hc0 : c 0 = ⊥) (hstep : ∀ i : Fin m, (c i.succ).InterlacedBy (c i.castSucc))
    (k : Fin (m + 1)),
    subShape (chainToBoundedSSYT m c hc0 hstep) k.1 = c k
  | 0, c, hc0, _, k => by
    have hk : k = 0 := Fin.ext (Fin.val_eq_zero k)
    have h0 : ⊥ = c (Fin.last 0) := hc0.symm
    have heq : chainToBoundedSSYT 0 c hc0 (fun i ↦ i.elim0) =
        cast (congrArg (TauCeti.BoundedSSYT 0) h0) default := rfl
    rw [hk, heq, Fin.val_zero, subShape_cast h0, subShape_zero, hc0]
  | m + 1, c, hc0, hstep, k => by
    let prev := chainToBoundedSSYT m (fun i ↦ c i.castSucc) hc0 (fun i ↦ hstep i.castSucc)
    change subShape (TauCeti.BoundedSSYT.extend (hstep (Fin.last m)) prev) k.1 = c k
    by_cases hlast : k.1 = m + 1
    · have hk : k = Fin.last (m + 1) := Fin.ext hlast
      rw [hk, Fin.val_last]
      exact subShape_self _
    · have hklt : k.1 < m + 1 := by omega
      let k' : Fin (m + 1) := ⟨k.1, hklt⟩
      have hk : k = k'.castSucc := Fin.ext rfl
      rw [hk, Fin.val_castSucc, subShape_extend (hstep (Fin.last m)) prev (by omega)]
      exact subShape_chainToBoundedSSYT m (fun i ↦ c i.castSucc) hc0 (fun i ↦ hstep i.castSucc) k'

theorem chainToBoundedSSYT_subShape {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) :
    chainToBoundedSSYT m (fun i ↦ subShape T i.1) (subShape_zero T)
      (fun i ↦ interlacedBy_subShape_succ T i.1) =
    cast (congrArg (TauCeti.BoundedSSYT m) (subShape_self T).symm) T := by
  induction m generalizing lam with
  | zero =>
    have hbot : lam = ⊥ := by
      have hs : subShape T 0 = lam := subShape_self T
      rw [subShape_zero] at hs
      exact hs.symm
    subst hbot
    refine Subtype.ext (SemistandardYoungTableau.ext fun r j ↦ ?_)
    let T0 := chainToBoundedSSYT 0 (fun i ↦ subShape T i.1) (subShape_zero T)
      (fun i ↦ interlacedBy_subShape_succ T i.1)
    have hnot : (r, j) ∉ (subShape T (Fin.last 0).1) := by
      rw [Fin.val_last, subShape_zero]; exact YoungDiagram.notMem_bot _
    have hnot' : (r, j) ∉ (⊥ : YoungDiagram) := YoungDiagram.notMem_bot _
    change T0.1 r j = (cast (congrArg (TauCeti.BoundedSSYT 0) (subShape_self T).symm) T).1 r j
    rw [boundedSSYT_cast_val (subShape_self T).symm, T0.1.zeros hnot, T.1.zeros hnot']
  | succ m ih =>
    let T' : TauCeti.BoundedSSYT m (subShape T m) :=
      TauCeti.BoundedSSYT.restrict T (subShape T m) (subShape_eq_restrictShape T).symm
    have hsub : ∀ i : Fin (m + 1), subShape T' i.1 = subShape T i.1 := fun i ↦
      subShape_restrict T (subShape_eq_restrictShape T).symm (Nat.le_of_lt_succ i.isLt)
    have hcast :
        chainToBoundedSSYT m (fun i : Fin (m + 1) ↦ subShape T i.1) (subShape_zero T)
          (fun i ↦ interlacedBy_subShape_succ T i.1) = T' := by
      have ihT' := ih T'
      have heq_f : (fun i : Fin (m + 1) ↦ subShape T' i.1) = fun i ↦ subShape T i.1 :=
        funext hsub
      refine Subtype.ext (SemistandardYoungTableau.ext fun r j ↦ ?_)
      have hcongr : ∀ (c₁ c₂ : Fin (m + 1) → YoungDiagram) (hc : c₁ = c₂)
          (h10 : c₁ 0 = ⊥) (h20 : c₂ 0 = ⊥)
          (hs1 : ∀ i : Fin m, (c₁ i.succ).InterlacedBy (c₁ i.castSucc))
          (hs2 : ∀ i : Fin m, (c₂ i.succ).InterlacedBy (c₂ i.castSucc)),
          (chainToBoundedSSYT m c₁ h10 hs1).1 r j =
            (chainToBoundedSSYT m c₂ h20 hs2).1 r j := by
        rintro c _ rfl _ _ _ _; rfl
      have he := hcongr _ _ heq_f.symm (subShape_zero T) (subShape_zero T')
        (fun i ↦ interlacedBy_subShape_succ T i.1)
        (fun i ↦ interlacedBy_subShape_succ T' i.1)
      change (chainToBoundedSSYT m (fun i : Fin (m + 1) ↦ subShape T i.1) (subShape_zero T)
          (fun i ↦ interlacedBy_subShape_succ T i.1)).1 r j = T'.1 r j
      rw [he, ihT', boundedSSYT_cast_val (subShape_self T').symm]
    have hlam : subShape T (m + 1) = lam := subShape_self T
    refine Subtype.ext (SemistandardYoungTableau.ext fun r j ↦ ?_)
    rw [boundedSSYT_cast_val hlam.symm T r j]
    change (TauCeti.BoundedSSYT.extend (interlacedBy_subShape_succ T m)
      (chainToBoundedSSYT m (fun i ↦ subShape T i.1) (subShape_zero T)
        (fun i ↦ interlacedBy_subShape_succ T i.1))).1 r j = T.1 r j
    rw [hcast, TauCeti.BoundedSSYT.extend_apply]
    by_cases hmem_m : (r, j) ∈ subShape T m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem_m h),
        TauCeti.BoundedSSYT.restrict_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hmem_m h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem_m)]
      by_cases hmem_lam : (r, j) ∈ subShape T (m + 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem_lam h)]
        have h1 := mem_subShape.mp hmem_lam
        have hlt : T.1 r j < m + 1 := h1.2
        have hnot : ¬ T.1 r j < m := fun hlt' ↦ hmem_m (mem_subShape.mpr ⟨h1.1, hlt'⟩)
        omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem_lam)]
        have hnot : (r, j) ∉ lam := fun h ↦ hmem_lam (hlam.symm ▸ h)
        exact (T.1.zeros hnot).symm

/-- Equivalence between `TauCeti.BoundedSSYT m lam` and horizontal-strip chains
`⊥ = c 0 ≺ c 1 ≺ ... ≺ c m = lam`. -/
def boundedSSYTChainEquiv (m : ℕ) (lam : YoungDiagram) :
    TauCeti.BoundedSSYT m lam ≃
      {c : Fin (m + 1) → YoungDiagram //
        c 0 = ⊥ ∧ c (Fin.last m) = lam ∧
          ∀ i : Fin m, (c i.succ).InterlacedBy (c i.castSucc)} where
  toFun T := ⟨fun i ↦ subShape T i.1, subShape_zero T, subShape_self T,
    fun i ↦ interlacedBy_subShape_succ T i.1⟩
  invFun c := cast (congrArg (TauCeti.BoundedSSYT m) c.2.2.1)
    (chainToBoundedSSYT m c.1 c.2.1 c.2.2.2)
  left_inv T := by
    dsimp only
    rw [chainToBoundedSSYT_subShape T]
    refine Subtype.ext (SemistandardYoungTableau.ext fun r j ↦ ?_)
    rw [boundedSSYT_cast_val (subShape_self T), boundedSSYT_cast_val (subShape_self T).symm]
  right_inv c := by
    rcases c with ⟨c, hc0, hcl, hstep⟩
    refine Subtype.ext (funext fun i ↦ ?_)
    dsimp only
    rw [subShape_cast hcl, subShape_chainToBoundedSSYT]

/-- Build a dual bounded SSYT of shape `lam` (`TauCeti.BoundedSSYT n lam.transpose`) from a
vertical-strip chain `⊥ = c 0 ≺' c 1 ≺' ... ≺' c n = lam`. -/
def vertChainToDualSSYT (n : ℕ) (c : Fin (n + 1) → YoungDiagram)
    (hc0 : c 0 = ⊥) (hstep : ∀ j : Fin n, (c j.succ).IsVerticalStrip (c j.castSucc)) :
    TauCeti.BoundedSSYT n (c (Fin.last n)).transpose :=
  chainToBoundedSSYT n (fun j ↦ (c j).transpose) (by rw [hc0, transpose_bot_yd])
    (fun j ↦ YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp (hstep j))

theorem subShape_vertChainToDualSSYT (n : ℕ) (c : Fin (n + 1) → YoungDiagram)
    (hc0 : c 0 = ⊥) (hstep : ∀ j : Fin n, (c j.succ).IsVerticalStrip (c j.castSucc))
    (k : Fin (n + 1)) :
    (subShape (vertChainToDualSSYT n c hc0 hstep) k.1).transpose = c k := by
  rw [vertChainToDualSSYT, subShape_chainToBoundedSSYT, YoungDiagram.transpose_transpose]

theorem vertChainToDualSSYT_def (n : ℕ) (c : Fin (n + 1) → YoungDiagram)
    (hc0 : c 0 = ⊥) (hstep : ∀ j : Fin n, (c j.succ).IsVerticalStrip (c j.castSucc)) :
    vertChainToDualSSYT n c hc0 hstep =
      chainToBoundedSSYT n (fun j ↦ (c j).transpose) (by rw [hc0, transpose_bot_yd])
        (fun j ↦ YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp (hstep j)) :=
  (rfl)

/-- Equivalence between dual bounded SSYTs of shape `lam` (`TauCeti.BoundedSSYT n lam.transpose`)
and vertical-strip chains `⊥ = c 0 ≺' c 1 ≺' ... ≺' c n = lam`. -/
def dualBoundedSSYTChainEquiv (n : ℕ) (lam : YoungDiagram) :
    TauCeti.BoundedSSYT n lam.transpose ≃
      {c : Fin (n + 1) → YoungDiagram //
        c 0 = ⊥ ∧ c (Fin.last n) = lam ∧
          ∀ j : Fin n, (c j.succ).IsVerticalStrip (c j.castSucc)} where
  toFun Q := ⟨fun j ↦ (subShape Q j.1).transpose,
    by dsimp only; rw [Fin.val_zero, subShape_zero, transpose_bot_yd],
    by dsimp only; rw [Fin.val_last, subShape_self, YoungDiagram.transpose_transpose],
    fun j ↦ YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr (by
      rw [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose]
      have hsucc : (j.succ : ℕ) = (j.castSucc : ℕ) + 1 := rfl
      rw [hsucc]
      exact interlacedBy_subShape_succ Q j.castSucc.1)⟩
  invFun c := cast (congrArg (fun d ↦ TauCeti.BoundedSSYT n d.transpose) c.2.2.1)
    (vertChainToDualSSYT n c.1 c.2.1 c.2.2.2)
  left_inv Q := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun r j ↦ ?_)
    dsimp only
    have hcongr : ∀ (c₁ c₂ : Fin (n + 1) → YoungDiagram) (hc : c₁ = c₂)
        (h10 : c₁ 0 = ⊥) (h20 : c₂ 0 = ⊥)
        (hs1 : ∀ k : Fin n, (c₁ k.succ).InterlacedBy (c₁ k.castSucc))
        (hs2 : ∀ k : Fin n, (c₂ k.succ).InterlacedBy (c₂ k.castSucc)),
        (chainToBoundedSSYT n c₁ h10 hs1).1 r j =
          (chainToBoundedSSYT n c₂ h20 hs2).1 r j := by
      rintro c _ rfl _ _ _ _; rfl
    have heq_f : (fun k : Fin (n + 1) ↦ ((subShape Q k.1).transpose).transpose) =
        fun k ↦ subShape Q k.1 := funext fun k ↦ YoungDiagram.transpose_transpose _
    have hcast_d : ∀ (d₁ d₂ : YoungDiagram) (hd : d₁ = d₂) (T : TauCeti.BoundedSSYT n d₁.transpose),
        (cast (congrArg (fun d ↦ TauCeti.BoundedSSYT n d.transpose) hd) T).1 r j = T.1 r j := by
      rintro d _ rfl T; rfl
    rw [hcast_d _ _ (by rw [Fin.val_last, subShape_self, YoungDiagram.transpose_transpose])]
    change (chainToBoundedSSYT n (fun k : Fin (n + 1) ↦ ((subShape Q k.1).transpose).transpose) _
      _).1 r j = Q.1 r j
    rw [hcongr _ _ heq_f _ (subShape_zero Q) _ (fun k ↦ interlacedBy_subShape_succ Q k.1),
      chainToBoundedSSYT_subShape Q, boundedSSYT_cast_val (subShape_self Q).symm]
  right_inv c := by
    rcases c with ⟨c, hc0, hcl, hstep⟩
    refine Subtype.ext (funext fun k ↦ ?_)
    dsimp only
    rw [subShape_cast (congrArg YoungDiagram.transpose hcl), subShape_vertChainToDualSSYT]

end TableauChains

/-! ### Dual growth diagrams (Definition 2.6) -/

section DualGrowths

/-- An `m × n` `{0, 1}`-matrix represented canonically as `Matrix (Fin m) (Fin n) Bool`. -/
abbrev BoolMatrix (m n : ℕ) : Type := Matrix (Fin m) (Fin n) Bool

/-- Number of `1`-entries in `A` strictly northwest of grid vertex `(i, j)`. -/
def nwCount {m n : ℕ} (A : BoolMatrix m n) (i : Fin (m + 1)) (j : Fin (n + 1)) : ℕ :=
  #{p : Fin m × Fin n | p.1.1 < i.1 ∧ p.2.1 < j.1 ∧ A p.1 p.2 = true}

theorem nwCount_def {m n : ℕ} (A : BoolMatrix m n) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    nwCount A i j = #{p : Fin m × Fin n | p.1.1 < i.1 ∧ p.2.1 < j.1 ∧ A p.1 p.2 = true} :=
  (rfl)

/-- `nwCount` at top edge `i = 0` is `0`. -/
@[simp]
theorem nwCount_zero_left {m n : ℕ} (A : BoolMatrix m n) (j : Fin (n + 1)) :
    nwCount A 0 j = 0 := by
  simp [nwCount]

/-- `nwCount` at left edge `j = 0` is `0`. -/
@[simp]
theorem nwCount_zero_right {m n : ℕ} (A : BoolMatrix m n) (i : Fin (m + 1)) :
    nwCount A i 0 = 0 := by
  simp [nwCount]

/-- Rectangle identity for `nwCount` on a single grid square `(i, j)`. -/
theorem nwCount_square {m n : ℕ} (A : BoolMatrix m n) (i : Fin m) (j : Fin n) :
    nwCount A i.succ j.succ + nwCount A i.castSucc j.castSucc =
      nwCount A i.succ j.castSucc + nwCount A i.castSucc j.succ + if A i j then 1 else 0 := by
  classical
  have hsum_ij : ∀ (a : Fin (m + 1)) (b : Fin (n + 1)),
      nwCount A a b =
        ∑ r : Fin m, ∑ c : Fin n, if r.1 < a.1 ∧ c.1 < b.1 ∧ A r c = true then 1 else 0 := by
    intro a b
    rw [nwCount, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum_ij, hsum_ij, hsum_ij, hsum_ij]
  have h1 :
      (∑ r : Fin m, ∑ c : Fin n,
        if r.1 < i.succ.1 ∧ c.1 < j.succ.1 ∧ A r c = true then 1 else 0) +
      (∑ r : Fin m, ∑ c : Fin n,
        if r.1 < i.castSucc.1 ∧ c.1 < j.castSucc.1 ∧ A r c = true then 1 else 0) =
      ∑ r : Fin m, ∑ c : Fin n,
        ((if r.1 < i.succ.1 ∧ c.1 < j.succ.1 ∧ A r c = true then 1 else 0) +
         (if r.1 < i.castSucc.1 ∧ c.1 < j.castSucc.1 ∧ A r c = true then 1 else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
  have h2 :
      (∑ r : Fin m, ∑ c : Fin n,
        if r.1 < i.succ.1 ∧ c.1 < j.castSucc.1 ∧ A r c = true then 1 else 0) +
      (∑ r : Fin m, ∑ c : Fin n,
        if r.1 < i.castSucc.1 ∧ c.1 < j.succ.1 ∧ A r c = true then 1 else 0) =
      ∑ r : Fin m, ∑ c : Fin n,
        ((if r.1 < i.succ.1 ∧ c.1 < j.castSucc.1 ∧ A r c = true then 1 else 0) +
         (if r.1 < i.castSucc.1 ∧ c.1 < j.succ.1 ∧ A r c = true then 1 else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
  have h3 : (if A i j then 1 else 0) =
      ∑ r : Fin m, ∑ c : Fin n, if r.1 = i.1 ∧ c.1 = j.1 ∧ A r c = true then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hne
        have hne' : c.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
        simp [hne']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro r _ hne
      have hne' : r.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [hne']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [Fin.val_succ, Fin.val_castSucc]
  by_cases hA : A r c = true
  · simp only [hA, and_true]
    split_ifs <;> omega
  · simp [hA]

/-- `nwCount` under matrix transpose. -/
theorem nwCount_transpose {m n : ℕ} (A : BoolMatrix m n) (j : Fin (n + 1)) (i : Fin (m + 1)) :
    nwCount A.transpose j i = nwCount A i j := by
  simp only [nwCount]
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · intro ⟨c, r⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.2.1, hp.2.1, hp.2.2.2⟩
  · intro ⟨r, c⟩ hp
    rw [Finset.mem_filter] at hp
    exact ⟨(c, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1, hp.2.1, hp.2.2.2⟩, rfl⟩

/-- **Definition 2.6**: A dual growth associated with an `m × n` `{0, 1}`-matrix `A` is a vertex
assignment `grid : Fin (m + 1) → Fin (n + 1) → YoungDiagram` with horizontal strips going down
columns, vertical strips going across rows, and partition sizes equal to `nwCount A i j`. -/
@[ext]
structure DualGrowth {m n : ℕ} (A : BoolMatrix m n) where
  /-- Partition label at vertex `(i, j)`. -/
  grid : Fin (m + 1) → Fin (n + 1) → YoungDiagram
  /-- Vertical edges are horizontal strips: `Λ_{i, j} ≺ Λ_{i + 1, j}`. -/
  interlaced_row : ∀ (i : Fin m) (j : Fin (n + 1)),
    (grid i.succ j).InterlacedBy (grid i.castSucc j)
  /-- Horizontal edges are vertical strips: `Λ_{i, j} ≺' Λ_{i, j + 1}`. -/
  vertical_col : ∀ (i : Fin (m + 1)) (j : Fin n),
    (grid i j.succ).IsVerticalStrip (grid i j.castSucc)
  /-- Vertex sizes match northwest `1`-counts of `A`. -/
  card_eq : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
    (grid i j).card = nwCount A i j

namespace DualGrowth

variable {m n : ℕ} {A : BoolMatrix m n}

/-- Top row of a dual growth consists of empty partitions. -/
@[simp]
theorem grid_zero_left (Λ : DualGrowth A) (j : Fin (n + 1)) : Λ.grid 0 j = ⊥ := by
  have hc : (Λ.grid 0 j).card = 0 := by rw [Λ.card_eq, nwCount_zero_left]
  rw [YoungDiagram.card, Finset.card_eq_zero] at hc
  ext c; simp [hc]

/-- Left column of a dual growth consists of empty partitions. -/
@[simp]
theorem grid_zero_right (Λ : DualGrowth A) (i : Fin (m + 1)) : Λ.grid i 0 = ⊥ := by
  have hc : (Λ.grid i 0).card = 0 := by rw [Λ.card_eq, nwCount_zero_right]
  rw [YoungDiagram.card, Finset.card_eq_zero] at hc
  ext c; simp [hc]

/-- Every vertex diagram in `DualGrowth A` is bounded by the `m × n` rectangle. -/
theorem grid_le_rect (Λ : DualGrowth A) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Λ.grid i j ≤ rectDiagram m n := by
  have hcol_le : ∀ (a : Fin (m + 1)) (b : Fin (n + 1)), (Λ.grid a b).colLen 0 ≤ a.1 := by
    intro a b
    have aux : ∀ k : ℕ, (hk : k < m + 1) → (Λ.grid ⟨k, hk⟩ b).colLen 0 ≤ k := by
      intro k hk
      induction k with
      | zero =>
        change (Λ.grid 0 b).colLen 0 ≤ 0
        rw [grid_zero_left]; simp
      | succ k' ih =>
        let k0 : Fin m := ⟨k', Nat.lt_of_succ_lt_succ hk⟩
        have hk0 : k0.succ = ⟨k' + 1, hk⟩ := Fin.ext rfl
        have hcs : k0.castSucc = ⟨k', Nat.lt_of_succ_lt hk⟩ := Fin.ext rfl
        rw [← hk0]
        have hint := Λ.interlaced_row k0 b
        have ih' := ih (Nat.lt_of_succ_lt hk)
        rw [← hcs] at ih'
        by_contra hlt
        push Not at hlt
        have hmem : (k'.succ, 0) ∈ Λ.grid k0.succ b :=
          YoungDiagram.mem_iff_lt_colLen.mpr hlt
        have hmem' : (k', 0) ∈ Λ.grid k0.castSucc b := hint.mem_of_lt (Nat.lt_succ_self _) hmem
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem'
        omega
    exact aux a.1 a.isLt
  have hrow_le : ∀ (a : Fin (m + 1)) (b : Fin (n + 1)), (Λ.grid a b).rowLen 0 ≤ b.1 := by
    intro a b
    have aux : ∀ k : ℕ, (hk : k < n + 1) → (Λ.grid a ⟨k, hk⟩).rowLen 0 ≤ k := by
      intro k hk
      induction k with
      | zero =>
        change (Λ.grid a 0).rowLen 0 ≤ 0
        rw [grid_zero_right]; simp
      | succ k' ih =>
        let k0 : Fin n := ⟨k', Nat.lt_of_succ_lt_succ hk⟩
        have hk0 : k0.succ = ⟨k' + 1, hk⟩ := Fin.ext rfl
        have hcs : k0.castSucc = ⟨k', Nat.lt_of_succ_lt hk⟩ := Fin.ext rfl
        rw [← hk0]
        have hvert := (Λ.vertical_col a k0).rowLen_le_succ 0
        have ih' := ih (Nat.lt_of_succ_lt hk)
        rw [← hcs] at ih'
        omega
    exact aux b.1 b.isLt
  rw [le_rectDiagram_iff]
  exact ⟨(hcol_le i j).trans (Nat.lt_succ_iff.mp i.isLt),
    (hrow_le i j).trans (Nat.lt_succ_iff.mp j.isLt)⟩

/-- Every `DualGrowth A` injects into maps `Fin (m + 1) → Fin (n + 1) → subDiagrams (m × n)`,
making `DualGrowth A` finite. -/
noncomputable instance instFintypeDualGrowth (A : BoolMatrix m n) : Fintype (DualGrowth A) := by
  classical
  have hfin : Finite (DualGrowth A) := by
    refine Finite.of_injective (β := Fin (m + 1) → Fin (n + 1) →
        {d : YoungDiagram // d ∈ subDiagrams (rectDiagram m n)})
      (fun Λ i j ↦ ⟨Λ.grid i j, mem_subDiagrams.mpr (Λ.grid_le_rect i j)⟩) ?_
    intro Λ₁ Λ₂ h
    ext i j c
    have hij : Λ₁.grid i j = Λ₂.grid i j := congrArg (fun f ↦ (f i j).1) h
    change c ∈ Λ₁.grid i j ↔ c ∈ Λ₂.grid i j
    rw [hij]
  exact Fintype.ofFinite _

/-- Every square `(i, j)` of a dual growth satisfies `IsValidLocalQuad`. -/
theorem isValidLocalQuad_square (Λ : DualGrowth A) (i : Fin m) (j : Fin n) :
    IsValidLocalQuad (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ)
      (Λ.grid i.castSucc j.castSucc) (Λ.grid i.succ j.succ) :=
  (isValidLocalQuad_iff _ _ _ _).mpr
    ⟨Λ.interlaced_row i j.castSucc, Λ.vertical_col i.castSucc j,
      Λ.vertical_col i.succ j, Λ.interlaced_row i j.succ⟩

/-- Number of cells added at `(i, j)` relative to the join `(Λ_{i+1,j} ∪ Λ_{i,j+1})`. -/
def squareK (Λ : DualGrowth A) (i : Fin m) (j : Fin n) : ℕ :=
  ((Λ.grid i.succ j.succ).cells \
    (Λ.grid i.succ j.castSucc ⊔ Λ.grid i.castSucc j.succ).cells).card

theorem squareK_def (Λ : DualGrowth A) (i : Fin m) (j : Fin n) :
    Λ.squareK i j =
      ((Λ.grid i.succ j.succ).cells \
        (Λ.grid i.succ j.castSucc ⊔ Λ.grid i.castSucc j.succ).cells).card :=
  (rfl)

/-- At square `(i, j)`, `ν ∈ USet λ ρ k` where `k = Λ.squareK i j`. -/
theorem mem_USet_square (Λ : DualGrowth A) (i : Fin m) (j : Fin n) :
    Λ.grid i.succ j.succ ∈
      USet (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ) (Λ.squareK i j) := by
  have hv := (isValidLocalQuad_iff _ _ _ _).mp (Λ.isValidLocalQuad_square i j)
  exact mem_USet.mpr ⟨hv.2.2.1, hv.2.2.2, (rfl)⟩

/-- At square `(i, j)`, `k = |μ_0 \ μ| + (if A i j then 1 else 0)` where `μ_0 = λ ∩ ρ`. -/
theorem squareK_eq_rem_add (Λ : DualGrowth A) (i : Fin m) (j : Fin n) :
    Λ.squareK i j =
      ((Λ.grid i.succ j.castSucc ⊓ Λ.grid i.castSucc j.succ).cells \
        (Λ.grid i.castSucc j.castSucc).cells).card + (if A i j then 1 else 0) := by
  set lam := Λ.grid i.succ j.castSucc
  set rho := Λ.grid i.castSucc j.succ
  set mu := Λ.grid i.castSucc j.castSucc
  set nu := Λ.grid i.succ j.succ
  have hv := (isValidLocalQuad_iff _ _ _ _).mp (Λ.isValidLocalQuad_square i j)
  have hsup : lam ⊔ rho ≤ nu := sup_le hv.2.2.1.le hv.2.2.2.le
  have hinf : mu ≤ lam ⊓ rho := le_inf hv.1.le hv.2.1.le
  have hsup_inf : (lam ⊔ rho).card + (lam ⊓ rho).card = lam.card + rho.card := by
    change (lam.cells ∪ rho.cells).card + (lam.cells ∩ rho.cells).card =
      lam.cells.card + rho.cells.card
    exact Finset.card_union_add_card_inter lam.cells rho.cells
  have h1 : Λ.squareK i j = nu.card - (lam ⊔ rho).card :=
    Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)
  have h2 : ((lam ⊓ rho).cells \ mu.cells).card = (lam ⊓ rho).card - mu.card :=
    Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)
  have hle_sup : (lam ⊔ rho).card ≤ nu.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsup)
  have hle_inf : mu.card ≤ (lam ⊓ rho).card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinf)
  have hsq := nwCount_square A i j
  have hc1 : nu.card = nwCount A i.succ j.succ := Λ.card_eq i.succ j.succ
  have hc2 : mu.card = nwCount A i.castSucc j.castSucc := Λ.card_eq i.castSucc j.castSucc
  have hc3 : lam.card = nwCount A i.succ j.castSucc := Λ.card_eq i.succ j.castSucc
  have hc4 : rho.card = nwCount A i.castSucc j.succ := Λ.card_eq i.castSucc j.succ
  omega

/-- At square `(i, j)`, `μ ∈ DSetUnion λ ρ k` where `k = Λ.squareK i j`. -/
theorem mem_DSetUnion_square (Λ : DualGrowth A) (i : Fin m) (j : Fin n) :
    Λ.grid i.castSucc j.castSucc ∈
      DSetUnion (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ) (Λ.squareK i j) := by
  have hv := (isValidLocalQuad_iff _ _ _ _).mp (Λ.isValidLocalQuad_square i j)
  have hk := Λ.squareK_eq_rem_add i j
  rw [mem_DSetUnion]
  by_cases hA : A i j = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA h)] at hk
    right
    refine ⟨by omega, mem_DSet.mpr ⟨hv.1, hv.2.1, by omega⟩⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hA)] at hk
    left
    exact mem_DSet.mpr ⟨hv.1, hv.2.1, by omega⟩

/-- The final corner partition `Λ_{m, n}` of a dual growth. -/
def toShape (Λ : DualGrowth A) : YoungDiagram := Λ.grid (Fin.last m) (Fin.last n)

theorem toShape_def (Λ : DualGrowth A) :
    Λ.toShape = Λ.grid (Fin.last m) (Fin.last n) :=
  (rfl)

/-- The final shape of `DualGrowth A` fits inside `rectDiagram m n`. -/
theorem toShape_le_rect (Λ : DualGrowth A) : Λ.toShape ≤ rectDiagram m n :=
  Λ.grid_le_rect _ _

/-- The insertion tableau `P(Λ)` read off the rightmost column `Λ_{0, n} ≺ ⋯ ≺ Λ_{m, n}`. -/
def toP (Λ : DualGrowth A) : TauCeti.BoundedSSYT m Λ.toShape :=
  chainToBoundedSSYT m (fun i ↦ Λ.grid i (Fin.last n)) (Λ.grid_zero_left _)
    (fun i ↦ Λ.interlaced_row i (Fin.last n))

theorem toP_def (Λ : DualGrowth A) :
    Λ.toP =
      cast (congrArg (TauCeti.BoundedSSYT m) (toShape_def Λ).symm)
        (chainToBoundedSSYT m (fun i ↦ Λ.grid i (Fin.last n)) (Λ.grid_zero_left _)
          (fun i ↦ Λ.interlaced_row i (Fin.last n))) :=
  (rfl)

/-- The recording tableau `Q(Λ)` read off the bottom row `Λ_{m, 0} ≺' ⋯ ≺' Λ_{m, n}`. -/
def toQ (Λ : DualGrowth A) : TauCeti.BoundedSSYT n Λ.toShape.transpose :=
  vertChainToDualSSYT n (fun j ↦ Λ.grid (Fin.last m) j) (Λ.grid_zero_right _)
    (fun j ↦ Λ.vertical_col (Fin.last m) j)

theorem toQ_def (Λ : DualGrowth A) :
    Λ.toQ =
      cast (congrArg (fun d ↦ TauCeti.BoundedSSYT n d.transpose) (toShape_def Λ).symm)
        (vertChainToDualSSYT n (fun j ↦ Λ.grid (Fin.last m) j) (Λ.grid_zero_right _)
          (fun j ↦ Λ.vertical_col (Fin.last m) j)) :=
  (rfl)

@[simp]
theorem subShape_toP (Λ : DualGrowth A) (i : Fin (m + 1)) :
    subShape Λ.toP i.1 = Λ.grid i (Fin.last n) :=
  subShape_chainToBoundedSSYT m (fun k ↦ Λ.grid k (Fin.last n)) (Λ.grid_zero_left _)
    (fun k ↦ Λ.interlaced_row k (Fin.last n)) i

@[simp]
theorem subShape_toQ_transpose (Λ : DualGrowth A) (j : Fin (n + 1)) :
    (subShape Λ.toQ j.1).transpose = Λ.grid (Fin.last m) j :=
  subShape_vertChainToDualSSYT n (fun k ↦ Λ.grid (Fin.last m) k) (Λ.grid_zero_right _)
    (fun k ↦ Λ.vertical_col (Fin.last m) k) j

/-- Transpose of a dual growth: `(i, j) ↦ (Λ_{j, i})'`, associated with `A^T`. -/
def transpose (Λ : DualGrowth A) : DualGrowth A.transpose where
  grid j i := (Λ.grid i j).transpose
  interlaced_row j i :=
    YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp (Λ.vertical_col i j)
  vertical_col j i :=
    YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr (by
      simpa only [YoungDiagram.transpose_transpose] using Λ.interlaced_row i j)
  card_eq j i := by
    rw [YoungDiagram.card_transpose, Λ.card_eq, nwCount_transpose]

@[simp]
theorem transpose_grid (Λ : DualGrowth A) (j : Fin (n + 1)) (i : Fin (m + 1)) :
    Λ.transpose.grid j i = (Λ.grid i j).transpose :=
  (rfl)

@[simp]
theorem transpose_toShape (Λ : DualGrowth A) :
    Λ.transpose.toShape = Λ.toShape.transpose :=
  (rfl)

/-- Casting a `DualGrowth` along matrix equality preserves its grid entries. -/
theorem dualGrowth_cast_grid {B : BoolMatrix m n} (h : B = A) (Λ : DualGrowth B)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (cast (congrArg DualGrowth h) Λ).grid i j = Λ.grid i j := by
  subst h; rfl

@[simp]
theorem transpose_transpose (Λ : DualGrowth A) :
    Λ.transpose.transpose = cast (congrArg DualGrowth (Matrix.transpose_transpose A).symm) Λ := by
  ext j i c
  rw [dualGrowth_cast_grid (Matrix.transpose_transpose A).symm, transpose_grid, transpose_grid,
    YoungDiagram.transpose_transpose]

/-- Transposition bijection `DualGrowth A ≃ DualGrowth A.transpose`. -/
def transposeEquiv (A : BoolMatrix m n) : DualGrowth A ≃ DualGrowth A.transpose where
  toFun := DualGrowth.transpose
  invFun Λ' := cast (congrArg DualGrowth (Matrix.transpose_transpose A)) Λ'.transpose
  left_inv Λ := by
    dsimp only
    ext i j c
    rw [dualGrowth_cast_grid (Matrix.transpose_transpose A), transpose_grid, transpose_grid,
      YoungDiagram.transpose_transpose]
  right_inv Λ' := by
    dsimp only
    ext j i c
    rw [transpose_grid, dualGrowth_cast_grid (Matrix.transpose_transpose A), transpose_grid,
      YoungDiagram.transpose_transpose]

theorem toP_transpose (Λ : DualGrowth A) :
    Λ.transpose.toP =
      cast (congrArg (TauCeti.BoundedSSYT n) (transpose_toShape Λ).symm) Λ.toQ :=
  (rfl)

theorem toQ_transpose (Λ : DualGrowth A) :
    Λ.transpose.toQ =
      cast (congrArg (fun d ↦ TauCeti.BoundedSSYT m d.transpose) (transpose_toShape Λ).symm)
        (cast (congrArg (TauCeti.BoundedSSYT m) (YoungDiagram.transpose_transpose Λ.toShape).symm)
          Λ.toP) := by
  refine Subtype.ext (SemistandardYoungTableau.ext fun r c ↦ ?_)
  rw [boundedSSYT_cast_val (congrArg YoungDiagram.transpose (transpose_toShape Λ).symm),
    boundedSSYT_cast_val (YoungDiagram.transpose_transpose Λ.toShape).symm]
  have hcongr : ∀ (c₁ c₂ : Fin (m + 1) → YoungDiagram) (hc : c₁ = c₂)
      (h10 : c₁ 0 = ⊥) (h20 : c₂ 0 = ⊥)
      (hs1 : ∀ i : Fin m, (c₁ i.succ).InterlacedBy (c₁ i.castSucc))
      (hs2 : ∀ i : Fin m, (c₂ i.succ).InterlacedBy (c₂ i.castSucc)),
      (chainToBoundedSSYT m c₁ h10 hs1).1 r c =
        (chainToBoundedSSYT m c₂ h20 hs2).1 r c := by
    rintro d _ rfl _ _ _ _; rfl
  rw [toQ, vertChainToDualSSYT, toP]
  exact hcongr _ _ (funext fun i ↦ by rw [transpose_grid, YoungDiagram.transpose_transpose]) _ _ _ _

end DualGrowth

end DualGrowths

end Papers.arxiv_2403_16243
