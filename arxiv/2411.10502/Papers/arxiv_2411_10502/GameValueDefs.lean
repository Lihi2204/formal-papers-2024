module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10502.TreeGameDefs
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Misère Tree Search Game: Two-Player and Exploitative Game Values

Defines the optimal winning probabilities and optimal first-move predicates for both two-player
optimal play (`optimalWinProb`, `optimalMoveProb`, `IsOptimalTwoPlayerMove`) and exploitative
versus uniform-random play (`exploitativeFirstProb`, `exploitativeSecondProb`,
`exploitativeMoveProb`, `IsOptimalExploitativeMove`), together with bounds, isomorphism invariance,
and path/star recurrence formulas.

## Main declarations

- `optimalWinProb`, `optimalMoveProb`, `IsOptimalTwoPlayerMove`, `optimalWinProb_eq_sup'`,
  `optimalMoveProb_le_optimalWinProb`, `exists_isOptimalTwoPlayerMove`, `optimalWinProb_nonneg`,
  `optimalWinProb_le_one`, `optimalWinProb_iso`, `optimalMoveProb_pathGraph`,
  `optimalWinProb_starGraph`: two-player optimal game values and path/star recurrences.
- `exploitativePair`, `exploitativeFirstProb`, `exploitativeSecondProb`, `exploitativeMoveProb`,
  `IsOptimalExploitativeMove`, `exploitativeFirstProb_eq_sup'`, `exploitativeSecondProb_eq`,
  `exploitativeFirstProb_iso`, `exploitativeSecondProb_iso`, `exploitativeMoveProb_pathGraph`,
  `exploitativeFirstProb_pathGraph`, `exploitativeSecondProb_pathGraph`,
  `exploitativeFirstProb_starGraph`, `exploitativeSecondProb_starGraph`: exploitative vs random
  game values `P(T)`, `Q(T)` and path/star recurrences.

## Source correspondence

Formalizes the game values `P(T)`, `Q(T)` and path/star recurrences in Sections 1, 2, 3, and 4 of
Ben Andrews, *Strategies in a misère two-player tree search game* (`arXiv:2411.10502`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open SimpleGraph
open scoped BigOperators ENNReal

universe u u₁ u₂

/-! ### 1. Two-player optimal misère search (`MS(T)`) -/

/-- Step functional for `treeRec` computing the two-player optimal winning probability. -/
noncomputable def optimalWinStep {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (recVal : ∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.connected.nonempty) fun x ↦
    @Finset.sum (T.induce ({x}ᶜ : Set V)).ConnectedComponent ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
        ((@Fintype.card ↥C (Fintype.ofFinite _) : ℝ) / (Fintype.card V : ℝ)) *
          (1 - recVal x C)

/-- Optimal first-player winning probability in the two-player misère search game on `T`. -/
noncomputable def optimalWinProb {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) : ℝ :=
  treeRec optimalWinStep hT

/-- Winning probability for player 1 under two-player optimal play when choosing `x` first. -/
noncomputable def optimalMoveProb {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) : ℝ :=
  moveProbOf (fun hK ↦ 1 - optimalWinProb hK) hT x

/-- Definitional formula for `optimalMoveProb`. -/
theorem optimalMoveProb_def {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) :
    optimalMoveProb hT x = moveProbOf (fun hK ↦ 1 - optimalWinProb hK) hT x := rfl

/-- `optimalWinProb hT` equals the maximum over vertices `x` of `optimalMoveProb hT x`. -/
theorem optimalWinProb_eq_sup' {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    optimalWinProb hT = Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr hT.connected.nonempty) (optimalMoveProb hT) := by
  rw [optimalWinProb, treeRec_eq]
  rfl

/-- Predicate asserting that vertex `x` is an optimal first move for player 1 in `MS(T)`. -/
def IsOptimalTwoPlayerMove {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) : Prop :=
  optimalMoveProb hT x = optimalWinProb hT

/-- Characterization of `IsOptimalTwoPlayerMove`. -/
@[simp, grind =] theorem isOptimalTwoPlayerMove_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) :
    IsOptimalTwoPlayerMove hT x ↔ optimalMoveProb hT x = optimalWinProb hT := Iff.rfl

/-- Any move achieves at most the optimal two-player winning probability. -/
theorem optimalMoveProb_le_optimalWinProb {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) : optimalMoveProb hT x ≤ optimalWinProb hT := by
  rw [optimalWinProb_eq_sup']
  exact Finset.le_sup' (optimalMoveProb hT) (Finset.mem_univ x)

/-- Every finite tree has at least one optimal first move under two-player optimal play. -/
theorem exists_isOptimalTwoPlayerMove {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : ∃ x : V, IsOptimalTwoPlayerMove hT x := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr hT.connected.nonempty) (optimalMoveProb hT)
  exact ⟨x, hx.symm.trans (optimalWinProb_eq_sup' hT).symm⟩

private theorem optimalWinProb_nonneg_and_le_one {V : Type u} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : 0 ≤ optimalWinProb hT ∧ optimalWinProb hT ≤ 1 := by
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] {U : SimpleGraph W} (hU : U.IsTree),
      Fintype.card W = n → 0 ≤ optimalWinProb hU ∧ optimalWinProb hU ≤ 1 from
    h (Fintype.card V) hT rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind k ih =>
    intro W _ U hU hcard
    classical
    have hcomp : ∀ (x : W) (C : (U.induce ({x}ᶜ : Set W)).ConnectedComponent),
        0 ≤ optimalWinProb (hU.isAcyclic.induce _ |>.isTree_connectedComponent C) ∧
        optimalWinProb (hU.isAcyclic.induce _ |>.isTree_connectedComponent C) ≤ 1 :=
      fun x C ↦ ih (Fintype.card ↥C) (hcard ▸ card_connectedComponent_induce_compl_lt x C) _ rfl
    have hmove : ∀ x : W, 0 ≤ optimalMoveProb hU x ∧ optimalMoveProb hU x ≤ 1 := fun x ↦
      ⟨moveProbOf_nonneg_of (fun hK ↦ 1 - optimalWinProb hK) hU x
         fun C ↦ sub_nonneg.mpr (hcomp x C).2,
       (moveProbOf_le_pred_div_of (fun hK ↦ 1 - optimalWinProb hK) hU x
         fun C ↦ sub_le_self 1 (hcomp x C).1).trans
         (div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _))⟩
    rw [optimalWinProb_eq_sup']
    obtain ⟨x₀, -, _⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr hU.connected.nonempty) (optimalMoveProb hU)
    exact ⟨le_trans (hmove x₀).1 (Finset.le_sup' (optimalMoveProb hU) (Finset.mem_univ x₀)),
      Finset.sup'_le _ _ fun x _ ↦ (hmove x).2⟩

/-- `optimalWinProb` is non-negative. -/
theorem optimalWinProb_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    0 ≤ optimalWinProb hT := (optimalWinProb_nonneg_and_le_one hT).1

/-- `optimalWinProb` is at most `1`. -/
theorem optimalWinProb_le_one {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    optimalWinProb hT ≤ 1 := (optimalWinProb_nonneg_and_le_one hT).2

/-- `optimalMoveProb` is non-negative. -/
theorem optimalMoveProb_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) : 0 ≤ optimalMoveProb hT x := by
  classical
  exact moveProbOf_nonneg_of (fun hK ↦ 1 - optimalWinProb hK) hT x
    fun C ↦ sub_nonneg.mpr (optimalWinProb_le_one _)

/-- For any vertex `x`, `optimalMoveProb hT x ≤ (|V| - 1) / |V|`. -/
theorem optimalMoveProb_le_pred_div {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) :
    optimalMoveProb hT x ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  classical
  exact moveProbOf_le_pred_div_of (fun hK ↦ 1 - optimalWinProb hK) hT x
    fun C ↦ sub_le_self 1 (optimalWinProb_nonneg _)

/-- On any finite tree `T`, `optimalWinProb hT ≤ (|V| - 1) / |V|`. -/
theorem optimalWinProb_le_pred_div {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    optimalWinProb hT ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  rw [optimalWinProb_eq_sup']
  exact Finset.sup'_le _ _ fun x _ ↦ optimalMoveProb_le_pred_div hT x

/-- On a 1-vertex tree, `optimalWinProb` is `0`. -/
theorem optimalWinProb_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    {T : SimpleGraph V} (hT : T.IsTree) : optimalWinProb hT = 0 := by
  have hcard : Fintype.card V = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨hT.connected.nonempty.some, fun x ↦ Subsingleton.elim x _⟩
  have hle := optimalWinProb_le_pred_div hT
  rw [hcard, Nat.cast_one, sub_self, zero_div] at hle
  exact le_antisymm hle (optimalWinProb_nonneg hT)

/-- Cross-universe graph-isomorphism invariance of `optimalWinProb`. -/
theorem optimalWinProb_iso {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (e : T₁ ≃g T₂) : optimalWinProb hT₁ = optimalWinProb hT₂ := by
  rw [optimalWinProb, optimalWinProb]
  refine treeRec_iso optimalWinStep optimalWinStep
    (fun {W₁} {W₂} _ _ {U₁} {U₂} hU₁ hU₂ φ f₁ f₂ hf ↦ ?_) hT₁ hT₂ e
  dsimp only [optimalWinStep]
  let g₁ : W₁ → ℝ := fun x ↦
    @Finset.sum (SimpleGraph.induce ({x}ᶜ : Set W₁) U₁).ConnectedComponent ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
        ((@Fintype.card ↥C (Fintype.ofFinite _) : ℝ) / (Fintype.card W₁ : ℝ)) * (1 - f₁ x C)
  let g₂ : W₂ → ℝ := fun y ↦
    @Finset.sum (SimpleGraph.induce ({y}ᶜ : Set W₂) U₂).ConnectedComponent ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) fun D ↦
        ((@Fintype.card ↥D (Fintype.ofFinite _) : ℝ) / (Fintype.card W₂ : ℝ)) * (1 - f₂ y D)
  have hsup : ∀ x : W₁, g₁ x = g₂ (φ x) := fun x ↦
    @sum_connectedComponent_iso_congr _ _ _ _ _ _ φ x
      (fun C ↦ 1 - f₁ x C) (fun D ↦ 1 - f₂ (φ x) D) (fun C ↦ congrArg (1 - ·) (hf x C))
      (Fintype.ofFinite _) (fun _ ↦ Fintype.ofFinite _)
      (Fintype.ofFinite _) (fun _ ↦ Fintype.ofFinite _)
  refine le_antisymm (Finset.sup'_le _ g₁ fun x _ ↦ ?_) (Finset.sup'_le _ g₂ fun y _ ↦ ?_)
  · change g₁ x ≤ Finset.univ.sup' _ g₂
    rw [hsup x]
    exact Finset.le_sup' g₂ (Finset.mem_univ _)
  · obtain ⟨x, rfl⟩ := φ.surjective y
    change g₂ (φ x) ≤ Finset.univ.sup' _ g₁
    rw [← hsup x]
    exact Finset.le_sup' g₁ (Finset.mem_univ _)

/-- Graph-isomorphism equivariance of `optimalMoveProb`. -/
theorem optimalMoveProb_iso {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (e : T₁ ≃g T₂) (x : V₁) : optimalMoveProb hT₁ x = optimalMoveProb hT₂ (e x) :=
  moveProbOf_iso _ _ (fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso]) hT₁ hT₂ e x

/-- Symmetry of `optimalMoveProb` under path reversal on `pathGraph n`. -/
theorem optimalMoveProb_pathGraph_rev (n : ℕ) [NeZero n] (x : Fin n) :
    optimalMoveProb (isTree_pathGraph n) x.rev = optimalMoveProb (isTree_pathGraph n) x := by
  have h := optimalMoveProb_iso (isTree_pathGraph n) (isTree_pathGraph n)
    (TauCeti.pathGraphRevIso n) x
  simpa only [TauCeti.pathGraphRevIso_apply] using h.symm

/-- Recurrence reduction for `optimalMoveProb` on `pathGraph n` when deleting vertex `x`. -/
theorem optimalMoveProb_pathGraph (n : ℕ) [NeZero n] (x : Fin n) :
    optimalMoveProb (isTree_pathGraph n) x =
      (if hx : 0 < x.val then
        let _ : NeZero x.val := ⟨Nat.pos_iff_ne_zero.mp hx⟩
        ((x.val : ℝ) / (n : ℝ)) * (1 - optimalWinProb (isTree_pathGraph x.val))
      else 0) +
      (if hy : 0 < n - 1 - x.val then
        let _ : NeZero (n - 1 - x.val) := ⟨Nat.pos_iff_ne_zero.mp hy⟩
        (((n - 1 - x.val : ℕ) : ℝ) / (n : ℝ)) *
          (1 - optimalWinProb (isTree_pathGraph (n - 1 - x.val)))
      else 0) :=
  moveProbOf_pathGraph _ (fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso]) n x

/-- Guessing the center `r` of a star graph yields two-player win probability `(|V| - 1) / |V|`. -/
theorem optimalMoveProb_starGraph_center {V : Type*} [Fintype V] (r : V) :
    optimalMoveProb (SimpleGraph.isTree_starGraph r) r =
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  rw [optimalMoveProb, moveProbOf_starGraph_center
    (g := fun hK ↦ 1 - optimalWinProb hK) (g₀ := fun hK ↦ 1 - optimalWinProb hK)
    (fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso]) r,
    optimalWinProb_eq_zero_of_subsingleton]
  simp

/-- Guessing a non-center vertex `w ≠ r` of a star graph reduces to `starGraph` on `|V| - 1`. -/
theorem optimalMoveProb_starGraph_ne {V : Type*} [Fintype V] {r w : V} (hw : w ≠ r) :
    optimalMoveProb (SimpleGraph.isTree_starGraph r) w =
      (((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ)) *
        (1 - optimalWinProb (SimpleGraph.isTree_starGraph
          (⟨0, Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr ⟨w, r, hw⟩)⟩ :
            Fin (Fintype.card V - 1)))) :=
  moveProbOf_starGraph_ne
    (g := fun hK ↦ 1 - optimalWinProb hK) (g₀ := fun hK ↦ 1 - optimalWinProb hK)
    (fun hK₁ hK₂ iso ↦ by rw [optimalWinProb_iso hK₁ hK₂ iso]) hw

/-- The optimal two-player win probability on any star graph on `V` is `(|V| - 1) / |V|`. -/
theorem optimalWinProb_starGraph {V : Type*} [Fintype V] (r : V) :
    optimalWinProb (SimpleGraph.isTree_starGraph r) =
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  refine le_antisymm (optimalWinProb_le_pred_div _) ?_
  rw [← optimalMoveProb_starGraph_center r]
  exact optimalMoveProb_le_optimalWinProb _ r

/-! ### 2. Exploitative player `X` vs random player `R` -/

/-- Step functional for `treeRecGen` computing `(P(T), Q(T))` simultaneously. -/
noncomputable def exploitativePairStep {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (recVal : ∀ x : V, (T.induce ({x}ᶜ : Set V)).ConnectedComponent → ℝ × ℝ) : ℝ × ℝ :=
  let firstMove : V → ℝ := fun x ↦
    @Finset.sum (T.induce ({x}ᶜ : Set V)).ConnectedComponent ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
        ((@Fintype.card ↥C (Fintype.ofFinite _) : ℝ) / (Fintype.card V : ℝ)) *
          (recVal x C).2
  let pVal := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.connected.nonempty) firstMove
  let qVal := (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
    ((Fintype.card V : ℝ)⁻¹ +
      (@Finset.sum (T.induce ({v}ᶜ : Set V)).ConnectedComponent ℝ _
        (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
          ((@Fintype.card ↥C (Fintype.ofFinite _) : ℝ) / (Fintype.card V : ℝ)) *
            (recVal v C).1))
  (pVal, qVal)

/-- Simultaneous strong recursion computing `(P(T), Q(T))` for a finite tree `T`. -/
noncomputable def exploitativePair {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ℝ × ℝ := treeRecGen exploitativePairStep hT

/-- Winning probability `P(T)` for the exploitative player `X` moving first against `R`. -/
noncomputable def exploitativeFirstProb {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : ℝ := (exploitativePair hT).1

/-- Winning probability `Q(T)` for the exploitative player `X` moving second against `R`. -/
noncomputable def exploitativeSecondProb {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : ℝ := (exploitativePair hT).2

/-- Winning probability for the exploitative player `X` choosing `x` first against `R`. -/
noncomputable def exploitativeMoveProb {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) : ℝ := moveProbOf exploitativeSecondProb hT x

/-- Definitional formula for `exploitativeMoveProb`. -/
theorem exploitativeMoveProb_def {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) :
    exploitativeMoveProb hT x = moveProbOf exploitativeSecondProb hT x := rfl

/-- `P(T)` equals the maximum over vertices `x` of `exploitativeMoveProb hT x`. -/
theorem exploitativeFirstProb_eq_sup' {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    exploitativeFirstProb hT = Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr hT.connected.nonempty) (exploitativeMoveProb hT) := by
  rw [exploitativeFirstProb, exploitativePair, treeRecGen_eq]
  rfl

/-- Recurrence equation for `Q(T)` (`exploitativeSecondProb hT`). -/
theorem exploitativeSecondProb_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    [instCC : ∀ v : V, Fintype (T.induce ({v}ᶜ : Set V)).ConnectedComponent]
    [instSupp : ∀ (v : V) {C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent}, Fintype ↥C] :
    exploitativeSecondProb hT = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ((Fintype.card V : ℝ)⁻¹ +
      ∑ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        ((Fintype.card ↥C : ℝ) / (Fintype.card V : ℝ)) *
          exploitativeFirstProb (hT.isAcyclic.induce _ |>.isTree_connectedComponent C)) := by
  rw [exploitativeSecondProb, exploitativePair, treeRecGen_eq]
  simp only [exploitativePairStep, exploitativeFirstProb, exploitativePair]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  have hcc : Fintype.ofFinite (T.induce ({v}ᶜ : Set V)).ConnectedComponent = instCC v :=
    Subsingleton.elim _ _
  rw [hcc]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hinst : Fintype.ofFinite ↥C = @instSupp v C := Subsingleton.elim _ _
  rw [hinst]

/-- Predicate asserting that vertex `x` is an optimal first move for `X` on `T`. -/
def IsOptimalExploitativeMove {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) : Prop := exploitativeMoveProb hT x = exploitativeFirstProb hT

/-- Characterization of `IsOptimalExploitativeMove`. -/
@[simp, grind =] theorem isOptimalExploitativeMove_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) :
    IsOptimalExploitativeMove hT x ↔ exploitativeMoveProb hT x = exploitativeFirstProb hT := Iff.rfl

/-- Any move achieves at most `exploitativeFirstProb hT`. -/
theorem exploitativeMoveProb_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) : exploitativeMoveProb hT x ≤ exploitativeFirstProb hT := by
  rw [exploitativeFirstProb_eq_sup']
  exact Finset.le_sup' (exploitativeMoveProb hT) (Finset.mem_univ x)

/-- Every finite tree has at least one optimal first move for the exploitative player `X`. -/
theorem exists_isOptimalExploitativeMove {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : ∃ x : V, IsOptimalExploitativeMove hT x := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr hT.connected.nonempty) (exploitativeMoveProb hT)
  exact ⟨x, hx.symm.trans (exploitativeFirstProb_eq_sup' hT).symm⟩

private theorem exploitativeProbs_bounds {V : Type u} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (0 ≤ exploitativeFirstProb hT ∧ exploitativeFirstProb hT ≤ 1) ∧
    (0 ≤ exploitativeSecondProb hT ∧ exploitativeSecondProb hT ≤ 1) := by
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] {U : SimpleGraph W} (hU : U.IsTree),
      Fintype.card W = n → (0 ≤ exploitativeFirstProb hU ∧ exploitativeFirstProb hU ≤ 1) ∧
      (0 ≤ exploitativeSecondProb hU ∧ exploitativeSecondProb hU ≤ 1) from
    h (Fintype.card V) hT rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind k ih =>
    intro W _ U hU hcard
    classical
    have hneW : Nonempty W := hU.connected.nonempty
    have hcomp : ∀ (x : W) (C : (U.induce ({x}ᶜ : Set W)).ConnectedComponent),
        (0 ≤ exploitativeFirstProb (hU.isAcyclic.induce _ |>.isTree_connectedComponent C) ∧
         exploitativeFirstProb (hU.isAcyclic.induce _ |>.isTree_connectedComponent C) ≤ 1) ∧
        (0 ≤ exploitativeSecondProb (hU.isAcyclic.induce _ |>.isTree_connectedComponent C) ∧
         exploitativeSecondProb (hU.isAcyclic.induce _ |>.isTree_connectedComponent C) ≤ 1) :=
      fun x C ↦ ih (Fintype.card ↥C) (hcard ▸ card_connectedComponent_induce_compl_lt x C) _ rfl
    have hmove : ∀ x : W, 0 ≤ exploitativeMoveProb hU x ∧ exploitativeMoveProb hU x ≤ 1 := fun x ↦
      ⟨moveProbOf_nonneg_of exploitativeSecondProb hU x fun C ↦ (hcomp x C).2.1,
       (moveProbOf_le_pred_div_of exploitativeSecondProb hU x fun C ↦ (hcomp x C).2.2).trans
         (div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _))⟩
    refine ⟨?_, ?_⟩
    · rw [exploitativeFirstProb_eq_sup']
      obtain ⟨x₀, -, _⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty_iff.mpr hneW) (exploitativeMoveProb hU)
      exact ⟨le_trans (hmove x₀).1 (Finset.le_sup' (exploitativeMoveProb hU) (Finset.mem_univ x₀)),
        Finset.sup'_le _ _ fun x _ ↦ (hmove x).2⟩
    · rw [exploitativeSecondProb_eq]
      refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ add_nonneg (by positivity)
        (Finset.sum_nonneg fun C _ ↦ mul_nonneg (by positivity) (hcomp v C).1.1)), ?_⟩
      have hvle : ∀ v : W, (Fintype.card W : ℝ)⁻¹ +
          ∑ C : (U.induce ({v}ᶜ : Set W)).ConnectedComponent,
            ((Fintype.card ↥C : ℝ) / (Fintype.card W : ℝ)) *
              exploitativeFirstProb (hU.isAcyclic.induce _ |>.isTree_connectedComponent C) ≤ 1 := by
        intro v
        rw [← moveProbOf_eq exploitativeFirstProb hU v]
        have hle := moveProbOf_le_pred_div_of exploitativeFirstProb hU v fun C ↦ (hcomp v C).1.2
        have hne0 : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hid : (Fintype.card W : ℝ)⁻¹ +
            ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) = 1 := by
          rw [inv_eq_one_div, ← add_div, add_sub_cancel, div_self hne0]
        linarith
      calc (Fintype.card W : ℝ)⁻¹ * ∑ v : W, _
          ≤ (Fintype.card W : ℝ)⁻¹ * ∑ _v : W, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hvle v) (by positivity)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- `exploitativeFirstProb` is non-negative. -/
theorem exploitativeFirstProb_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : 0 ≤ exploitativeFirstProb hT := (exploitativeProbs_bounds hT).1.1

/-- `exploitativeFirstProb` is at most `1`. -/
theorem exploitativeFirstProb_le_one {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    exploitativeFirstProb hT ≤ 1 := (exploitativeProbs_bounds hT).1.2

/-- `exploitativeSecondProb` is non-negative. -/
theorem exploitativeSecondProb_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : 0 ≤ exploitativeSecondProb hT := (exploitativeProbs_bounds hT).2.1

/-- `exploitativeSecondProb` is at most `1`. -/
theorem exploitativeSecondProb_le_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : exploitativeSecondProb hT ≤ 1 := (exploitativeProbs_bounds hT).2.2

/-- For any vertex `x`, `exploitativeMoveProb hT x ≤ (|V| - 1) / |V|`. -/
theorem exploitativeMoveProb_le_pred_div {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) :
    exploitativeMoveProb hT x ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  classical
  exact moveProbOf_le_pred_div_of exploitativeSecondProb hT x
    fun _ ↦ exploitativeSecondProb_le_one _

/-- On any finite tree `T`, `exploitativeFirstProb hT ≤ (|V| - 1) / |V|`. -/
theorem exploitativeFirstProb_le_pred_div {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    exploitativeFirstProb hT ≤ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  rw [exploitativeFirstProb_eq_sup']
  exact Finset.sup'_le _ _ fun x _ ↦ exploitativeMoveProb_le_pred_div hT x

/-- On a 1-vertex tree, `exploitativeFirstProb` is `0`. -/
theorem exploitativeFirstProb_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    {T : SimpleGraph V} (hT : T.IsTree) : exploitativeFirstProb hT = 0 := by
  have hcard : Fintype.card V = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨hT.connected.nonempty.some, fun x ↦ Subsingleton.elim x _⟩
  have hle := exploitativeFirstProb_le_pred_div hT
  rw [hcard, Nat.cast_one, sub_self, zero_div] at hle
  exact le_antisymm hle (exploitativeFirstProb_nonneg hT)

/-- On a 1-vertex tree, `exploitativeSecondProb` is `1`. -/
theorem exploitativeSecondProb_eq_one_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    {T : SimpleGraph V} (hT : T.IsTree) : exploitativeSecondProb hT = 1 := by
  classical
  rw [exploitativeSecondProb_eq]
  let x₀ : V := hT.connected.nonempty.some
  rw [Fintype.sum_eq_single x₀ (fun x hne ↦ False.elim (hne (Subsingleton.elim x x₀)))]
  have hsum0 : (∑ C : (T.induce ({x₀}ᶜ : Set V)).ConnectedComponent,
      ((Fintype.card ↥C : ℝ) / (Fintype.card V : ℝ)) *
        exploitativeFirstProb (hT.isAcyclic.induce _ |>.isTree_connectedComponent C)) = 0 :=
    Finset.sum_eq_zero fun C _ ↦ C.ind fun y ↦ False.elim (y.2 (Subsingleton.elim y.1 x₀))
  have hcard : Fintype.card V = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨x₀, fun x ↦ Subsingleton.elim x x₀⟩
  rw [hsum0, add_zero, hcard]
  norm_num

private theorem exploitativePair_iso {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (e : T₁ ≃g T₂) : exploitativePair hT₁ = exploitativePair hT₂ := by
  rw [exploitativePair, exploitativePair]
  refine treeRecGen_iso exploitativePairStep exploitativePairStep
    (fun {W₁} {W₂} _ _ {U₁} {U₂} hU₁ hU₂ φ f₁ f₂ hf ↦ ?_) hT₁ hT₂ e
  classical
  dsimp only [exploitativePairStep]
  let g₁ : W₁ → ℝ := fun x ↦
    @Finset.sum (SimpleGraph.induce ({x}ᶜ : Set W₁) U₁).ConnectedComponent ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
        ((@Fintype.card ↥C (Fintype.ofFinite _) : ℝ) / (Fintype.card W₁ : ℝ)) * (f₁ x C).2
  let g₂ : W₂ → ℝ := fun y ↦
    @Finset.sum (SimpleGraph.induce ({y}ᶜ : Set W₂) U₂).ConnectedComponent ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) fun D ↦
        ((@Fintype.card ↥D (Fintype.ofFinite _) : ℝ) / (Fintype.card W₂ : ℝ)) * (f₂ y D).2
  let q₁ : W₁ → ℝ := fun v ↦
    @Finset.sum (SimpleGraph.induce ({v}ᶜ : Set W₁) U₁).ConnectedComponent ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) fun C ↦
        ((@Fintype.card ↥C (Fintype.ofFinite _) : ℝ) / (Fintype.card W₁ : ℝ)) * (f₁ v C).1
  let q₂ : W₂ → ℝ := fun w ↦
    @Finset.sum (SimpleGraph.induce ({w}ᶜ : Set W₂) U₂).ConnectedComponent ℝ _
      (@Finset.univ _ (Fintype.ofFinite _)) fun D ↦
        ((@Fintype.card ↥D (Fintype.ofFinite _) : ℝ) / (Fintype.card W₂ : ℝ)) * (f₂ w D).1
  have hcomp2 : ∀ x : W₁, g₁ x = g₂ (φ x) := fun x ↦
    @sum_connectedComponent_iso_congr _ _ _ _ _ _ φ x
      (fun C ↦ (f₁ x C).2) (fun D ↦ (f₂ (φ x) D).2) (fun C ↦ congrArg Prod.snd (hf x C))
      (Fintype.ofFinite _) (fun _ ↦ Fintype.ofFinite _)
      (Fintype.ofFinite _) (fun _ ↦ Fintype.ofFinite _)
  have hcomp1 : ∀ v : W₁, q₁ v = q₂ (φ v) := fun v ↦
    @sum_connectedComponent_iso_congr _ _ _ _ _ _ φ v
      (fun C ↦ (f₁ v C).1) (fun D ↦ (f₂ (φ v) D).1) (fun C ↦ congrArg Prod.fst (hf v C))
      (Fintype.ofFinite _) (fun _ ↦ Fintype.ofFinite _)
      (Fintype.ofFinite _) (fun _ ↦ Fintype.ofFinite _)
  ext
  · refine le_antisymm
      (Finset.sup'_le (Finset.univ_nonempty_iff.mpr hU₁.connected.nonempty) g₁ fun x _ ↦
        (hcomp2 x).trans_le (Finset.le_sup' g₂ (Finset.mem_univ (φ x))))
      (Finset.sup'_le (Finset.univ_nonempty_iff.mpr hU₂.connected.nonempty) g₂ fun y _ ↦ by
        obtain ⟨x, rfl⟩ := φ.surjective y
        exact (hcomp2 x).symm.trans_le (Finset.le_sup' g₁ (Finset.mem_univ x)))
  · change (Fintype.card W₁ : ℝ)⁻¹ * ∑ v : W₁, ((Fintype.card W₁ : ℝ)⁻¹ + q₁ v) =
        (Fintype.card W₂ : ℝ)⁻¹ * ∑ w : W₂, ((Fintype.card W₂ : ℝ)⁻¹ + q₂ w)
    rw [Fintype.card_congr φ.toEquiv]
    congr 1
    exact Fintype.sum_equiv φ.toEquiv
      (fun v : W₁ ↦ (Fintype.card W₂ : ℝ)⁻¹ + q₁ v)
      (fun w : W₂ ↦ (Fintype.card W₂ : ℝ)⁻¹ + q₂ w)
      (fun v ↦ by simp [hcomp1 v])

/-- Cross-universe graph-isomorphism invariance of `exploitativeFirstProb`. -/
theorem exploitativeFirstProb_iso {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (e : T₁ ≃g T₂) : exploitativeFirstProb hT₁ = exploitativeFirstProb hT₂ := by
  rw [exploitativeFirstProb, exploitativeFirstProb, exploitativePair_iso hT₁ hT₂ e]

/-- Cross-universe graph-isomorphism invariance of `exploitativeSecondProb`. -/
theorem exploitativeSecondProb_iso {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (e : T₁ ≃g T₂) : exploitativeSecondProb hT₁ = exploitativeSecondProb hT₂ := by
  rw [exploitativeSecondProb, exploitativeSecondProb, exploitativePair_iso hT₁ hT₂ e]

/-- Graph-isomorphism equivariance of `exploitativeMoveProb`. -/
theorem exploitativeMoveProb_iso {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (e : T₁ ≃g T₂) (x : V₁) : exploitativeMoveProb hT₁ x = exploitativeMoveProb hT₂ (e x) :=
  moveProbOf_iso _ _ exploitativeSecondProb_iso hT₁ hT₂ e x

/-- Symmetry of `exploitativeMoveProb` under path reversal on `pathGraph n`. -/
theorem exploitativeMoveProb_pathGraph_rev (n : ℕ) [NeZero n] (x : Fin n) :
    exploitativeMoveProb (isTree_pathGraph n) x.rev =
      exploitativeMoveProb (isTree_pathGraph n) x := by
  have h := exploitativeMoveProb_iso (isTree_pathGraph n) (isTree_pathGraph n)
    (TauCeti.pathGraphRevIso n) x
  simpa only [TauCeti.pathGraphRevIso_apply] using h.symm

/-- Recurrence reduction for `exploitativeMoveProb` on `pathGraph n` when deleting vertex `x`. -/
theorem exploitativeMoveProb_pathGraph (n : ℕ) [NeZero n] (x : Fin n) :
    exploitativeMoveProb (isTree_pathGraph n) x =
      (if hx : 0 < x.val then
        let _ : NeZero x.val := ⟨Nat.pos_iff_ne_zero.mp hx⟩
        ((x.val : ℝ) / (n : ℝ)) * exploitativeSecondProb (isTree_pathGraph x.val)
      else 0) +
      (if hy : 0 < n - 1 - x.val then
        let _ : NeZero (n - 1 - x.val) := ⟨Nat.pos_iff_ne_zero.mp hy⟩
        (((n - 1 - x.val : ℕ) : ℝ) / (n : ℝ)) *
          exploitativeSecondProb (isTree_pathGraph (n - 1 - x.val))
      else 0) :=
  moveProbOf_pathGraph _ exploitativeSecondProb_iso n x

/-- Base case `n = 1` for `exploitativeFirstProb` on `pathGraph`. -/
theorem exploitativeFirstProb_pathGraph_one : exploitativeFirstProb (isTree_pathGraph 1) = 0 :=
  exploitativeFirstProb_eq_zero_of_subsingleton _

/-- Base case `n = 1` for `exploitativeSecondProb` on `pathGraph`. -/
theorem exploitativeSecondProb_pathGraph_one : exploitativeSecondProb (isTree_pathGraph 1) = 1 :=
  exploitativeSecondProb_eq_one_of_subsingleton _

/-- Recurrence expression for `exploitativeFirstProb` on `pathGraph n`. -/
theorem exploitativeFirstProb_pathGraph (n : ℕ) [NeZero n] :
    exploitativeFirstProb (isTree_pathGraph n) =
      Finset.univ.sup' Finset.univ_nonempty (exploitativeMoveProb (isTree_pathGraph n)) :=
  exploitativeFirstProb_eq_sup' (isTree_pathGraph n)

/-- Recurrence expression for `exploitativeSecondProb` on `pathGraph n`. -/
theorem exploitativeSecondProb_pathGraph (n : ℕ) [NeZero n] :
    exploitativeSecondProb (isTree_pathGraph n) =
      (n : ℝ)⁻¹ * (1 + 2 * (n : ℝ)⁻¹ *
        ∑ k : Fin (n - 1), ((k.val + 1 : ℕ) : ℝ) *
          exploitativeFirstProb (isTree_pathGraph (k.val + 1))) := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  rw [exploitativeSecondProb_eq]
  simp_rw [← moveProbOf_eq exploitativeFirstProb (isTree_pathGraph (m + 1)),
    moveProbOf_pathGraph _ exploitativeFirstProb_iso (m + 1), Finset.sum_add_distrib]
  simp only [Fintype.card_fin]
  let term : ℕ → ℝ := fun k ↦
    if hk : 0 < k then
      let _ : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩
      ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * exploitativeFirstProb (isTree_pathGraph k)
    else 0
  have hn0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hconst : (∑ _v : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn0
  have h0 : term 0 = 0 := dite_eq_right fun h ↦ False.elim (lt_irrefl 0 h)
  have hs : ∀ k : ℕ, term (k + 1) = ((m + 1 : ℕ) : ℝ)⁻¹ *
      (((k + 1 : ℕ) : ℝ) * exploitativeFirstProb (isTree_pathGraph (k + 1))) := fun k ↦ by
    dsimp only [term]
    split_ifs with h
    · ring
    · exact absurd (Nat.succ_pos k) h
  have hleft : (∑ x : Fin (m + 1), term x.val) =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin m, ((k.val + 1 : ℕ) : ℝ) *
        exploitativeFirstProb (isTree_pathGraph (k.val + 1)) := by
    rw [Fin.sum_univ_succ, Fin.val_zero, h0, zero_add]
    simp_rw [Fin.val_succ, hs, ← Finset.mul_sum]
  have hright : (∑ x : Fin (m + 1), term (m + 1 - 1 - x.val)) =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin m, ((k.val + 1 : ℕ) : ℝ) *
        exploitativeFirstProb (isTree_pathGraph (k.val + 1)) := by
    refine (Fintype.sum_equiv Fin.revPerm
      (fun x : Fin (m + 1) ↦ term (m + 1 - 1 - x.val))
      (fun y : Fin (m + 1) ↦ term y.val) fun x ↦ ?_).trans hleft
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  have hrhs : (∑ k : Fin (m + 1 - 1), ((k.val + 1 : ℕ) : ℝ) *
      exploitativeFirstProb (isTree_pathGraph (k.val + 1))) =
      ∑ k : Fin m, ((k.val + 1 : ℕ) : ℝ) *
        exploitativeFirstProb (isTree_pathGraph (k.val + 1)) :=
    Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ fun _ ↦ rfl
  change ((m + 1 : ℕ) : ℝ)⁻¹ *
      ((∑ _v : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹) +
       ((∑ x : Fin (m + 1), term x.val) + (∑ x : Fin (m + 1), term (m + 1 - 1 - x.val)))) = _
  rw [hconst, hleft, hright, hrhs]
  ring

/-- Guessing the center `r` of a star graph yields exploitative win probability `(|V| - 1) / |V|`.
-/
theorem exploitativeMoveProb_starGraph_center {V : Type*} [Fintype V] (r : V) :
    exploitativeMoveProb (SimpleGraph.isTree_starGraph r) r =
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  have h := moveProbOf_starGraph_center
    (g := exploitativeSecondProb) (g₀ := exploitativeSecondProb) exploitativeSecondProb_iso r
  rw [exploitativeSecondProb_eq_one_of_subsingleton, mul_one] at h
  exact h

/-- Guessing a non-center vertex `w ≠ r` of a star graph reduces to `starGraph` on `|V| - 1`. -/
theorem exploitativeMoveProb_starGraph_ne {V : Type*} [Fintype V] {r w : V} (hw : w ≠ r) :
    exploitativeMoveProb (SimpleGraph.isTree_starGraph r) w =
      (((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ)) *
        exploitativeSecondProb (SimpleGraph.isTree_starGraph
          (⟨0, Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr ⟨w, r, hw⟩)⟩ :
            Fin (Fintype.card V - 1))) :=
  moveProbOf_starGraph_ne exploitativeSecondProb_iso hw

/-- The exploitative first-player win probability `P(S_n)` on any star graph is `(n - 1) / n`. -/
theorem exploitativeFirstProb_starGraph {V : Type*} [Fintype V] (r : V) :
    exploitativeFirstProb (SimpleGraph.isTree_starGraph r) =
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  refine le_antisymm (exploitativeFirstProb_le_pred_div _) ?_
  rw [← exploitativeMoveProb_starGraph_center r]
  exact exploitativeMoveProb_le _ r

/-- The exploitative second-player win probability `Q(S_n)` on any star graph is
`(n^2 - 2n + 2) / n^2`. -/
theorem exploitativeSecondProb_starGraph {V : Type*} [Fintype V] (r : V) :
    exploitativeSecondProb (SimpleGraph.isTree_starGraph r) =
      ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 2) / (Fintype.card V : ℝ) ^ 2 := by
  classical
  by_cases hsub : Subsingleton V
  · have hcard : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨r, fun x ↦ Subsingleton.elim x r⟩
    rw [exploitativeSecondProb_eq_one_of_subsingleton, hcard]
    norm_num
  · let instNontriv : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨w₀, r₀, hwr⟩ := @exists_pair_ne V instNontriv
    have hlt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨w₀, r₀, hwr⟩
    rw [exploitativeSecondProb_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    simp_rw [← moveProbOf_eq exploitativeFirstProb (SimpleGraph.isTree_starGraph r)]
    have hcenter := moveProbOf_starGraph_center
      (g := exploitativeFirstProb) (g₀ := exploitativeFirstProb) exploitativeFirstProb_iso r
    rw [exploitativeFirstProb_eq_zero_of_subsingleton, mul_zero] at hcenter
    have hne : ∀ w ∈ Finset.univ.erase r,
        (Fintype.card V : ℝ)⁻¹ +
          moveProbOf exploitativeFirstProb (SimpleGraph.isTree_starGraph r) w =
          ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := fun w hw ↦ by
      rw [moveProbOf_starGraph_ne exploitativeFirstProb_iso (Finset.ne_of_mem_erase hw),
        exploitativeFirstProb_starGraph, Fintype.card_fin,
        Nat.cast_sub (le_of_lt hlt), Nat.cast_one]
      have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card V ≠ 1))
      field_simp
      ring
    rw [hcenter, add_zero, Finset.sum_congr rfl hne, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (le_of_lt hlt), Nat.cast_one]
    have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring

end Papers.arxiv_2411_10502
