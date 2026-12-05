module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Petersen, Ibrahim Salama, "Arrival of
   information at a target set in a network", arXiv:2406.13033,
   https://arxiv.org/abs/2406.13033, DOI: https://doi.org/10.1007/s00605-025-02066-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13033.Examples

/-!
# Figure Realizations and Dimension-Bound Sharpness Benchmarks

Explicit tree-switch realizations and sharpness examples from *Arrival of information at a target
set in a network* (`arXiv:2406.13033`, `Arrival2025_03_14.tex`):

* Figure 1 & Example 5.5 (Section 5): explicit $\Delta_3$ labelings `figLamStar`, `figLamOne`,
  `figLam` over `ex1Matrix` and the two-switch transformation `figSwitches`.
* Example 5.7 & Example 2.5 (Section 5 & Section 2): `[0111 | 1011 | 1101 | 1110]`
  (`exSmallKMatrix`), having no positive row and no degree-1 relations, yet in $P^*(2, 2)$ and
  $P(2, 2)$ while outside $P(k)$ for all $k \ge 3$.

## Main declarations

* Figure 1 & Example 5.5:
  `Papers.arxiv_2406_13033.figLamStar`, `Papers.arxiv_2406_13033.figLamOne`,
  `Papers.arxiv_2406_13033.figLam`, `Papers.arxiv_2406_13033.figSwitches`,
  `Papers.arxiv_2406_13033.isFullLabeling_figLamStar`,
  `Papers.arxiv_2406_13033.isAllowedSubtree_figLamOne`,
  `Papers.arxiv_2406_13033.isAllowedSubtree_figLam`,
  `Papers.arxiv_2406_13033.figLamOne_agree_figLamStar`,
  `Papers.arxiv_2406_13033.applySwitches_figSwitches_figLamStar`,
  `Papers.arxiv_2406_13033.applySwitches_figSwitches_figLamOne`.
* Sharpness & no-positive-row (Example 5.7, Example 2.5):
  `Papers.arxiv_2406_13033.exSmallKMatrix`,
  `Papers.arxiv_2406_13033.no_pos_row_exSmallKMatrix`,
  `Papers.arxiv_2406_13033.exSmallKMatrix_relMatrix_eq_zero`,
  `Papers.arxiv_2406_13033.exSmallKMatrix_not_hasDegree_one`,
  `Papers.arxiv_2406_13033.canReplaceAt_exSmallKMatrix_two_one_iff`,
  `Papers.arxiv_2406_13033.isComplete_exSmallKMatrix_two_two`,
  `Papers.arxiv_2406_13033.canReplaceAt_exSmallKMatrix_two_two`,
  `Papers.arxiv_2406_13033.exSmallKMatrix_round_skip_witness`,
  `Papers.arxiv_2406_13033.exSmallKMatrix_not_isEventuallyFair`.

## Source correspondence

* `Arrival2025_03_14.tex`:
  - Example 2.5: `no_pos_row_exSmallKMatrix`, `isComplete_exSmallKMatrix_two_two`.
  - Figure 1 & Example 5.5: `figLamStar`, `figLamOne`, `figLam`, `figSwitches`,
    `isFullLabeling_figLamStar`, `applySwitches_figSwitches_figLamStar`,
    `applySwitches_figSwitches_figLamOne`.
  - Example 5.7: `exSmallKMatrix`, `exSmallKMatrix_not_hasDegree_one`,
    `canReplaceAt_exSmallKMatrix_two_two`, `exSmallKMatrix_round_skip_witness`,
    `exSmallKMatrix_not_isEventuallyFair`.
-/

@[expose] public section

namespace Papers.«arxiv_2406_13033»

open Set

/-! ### Part 1: Figure 1 (`\label{fig:switch}` and `\label{ex:fig}`) -/

section FigSwitch

/-- Left full labeling $\lambda^*$ of $\Delta_3$ with root `0` (`a = 1`) in `\label{fig:switch}`. -/
def figLamStar : List (Fin 2) → Fin 3
  | [] => 0
  | [0] => 0
  | [1] => 1
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0] => 2
  | [1, 1] => 2
  | [0, 0, 0] => 0
  | [0, 0, 1] => 1
  | [0, 1, 0] => 2
  | [0, 1, 1] => 2
  | [1, 0, 0] => 0
  | [1, 0, 1] => 0
  | [1, 1, 0] => 0
  | [1, 1, 1] => 0
  | _ => 0

/-- Definitional expansion of `figLamStar`. -/
theorem figLamStar_def :
    figLamStar = fun x : List (Fin 2) ↦
      match x with
      | [] => (0 : Fin 3)
      | [0] => 0
      | [1] => 1
      | [0, 0] => 0
      | [0, 1] => 1
      | [1, 0] => 2
      | [1, 1] => 2
      | [0, 0, 0] => 0
      | [0, 0, 1] => 1
      | [0, 1, 0] => 2
      | [0, 1, 1] => 2
      | [1, 0, 0] => 0
      | [1, 0, 1] => 0
      | [1, 1, 0] => 0
      | [1, 1, 1] => 0
      | _ => 0 := rfl

/-- Middle labeling $\lambda_1$ of $\Delta_3$ with root `2` (`b(a) = 3`) in `\label{fig:switch}`.
-/
def figLamOne : List (Fin 2) → Fin 3
  | [] => 2
  | [0] => 0
  | [1] => 0
  | [0, 0] => 0
  | [0, 1] => 1
  | [1, 0] => 0
  | [1, 1] => 0
  | [0, 0, 0] => 0
  | [0, 0, 1] => 1
  | [0, 1, 0] => 2
  | [0, 1, 1] => 2
  | [1, 0, 0] => 0
  | [1, 0, 1] => 0
  | [1, 1, 0] => 0
  | [1, 1, 1] => 0
  | _ => 0

/-- Definitional expansion of `figLamOne`. -/
theorem figLamOne_def :
    figLamOne = fun x : List (Fin 2) ↦
      match x with
      | [] => (2 : Fin 3)
      | [0] => 0
      | [1] => 0
      | [0, 0] => 0
      | [0, 1] => 1
      | [1, 0] => 0
      | [1, 1] => 0
      | [0, 0, 0] => 0
      | [0, 0, 1] => 1
      | [0, 1, 0] => 2
      | [0, 1, 1] => 2
      | [1, 0, 0] => 0
      | [1, 0, 1] => 0
      | [1, 1, 0] => 0
      | [1, 1, 1] => 0
      | _ => 0 := rfl

/-- Right target labeling $\lambda$ of $\Delta_3$ with root `0` (`a = 1`) in `\label{fig:switch}`.
-/
def figLam : List (Fin 2) → Fin 3
  | [] => 0
  | [0] => 1
  | [1] => 0
  | [0, 0] => 2
  | [0, 1] => 2
  | [1, 0] => 0
  | [1, 1] => 1
  | [0, 0, 0] => 0
  | [0, 0, 1] => 0
  | [0, 1, 0] => 0
  | [0, 1, 1] => 0
  | [1, 0, 0] => 1
  | [1, 0, 1] => 0
  | [1, 1, 0] => 2
  | [1, 1, 1] => 2
  | _ => 0

/-- Definitional expansion of `figLam`. -/
theorem figLam_def :
    figLam = fun x : List (Fin 2) ↦
      match x with
      | [] => (0 : Fin 3)
      | [0] => 1
      | [1] => 0
      | [0, 0] => 2
      | [0, 1] => 2
      | [1, 0] => 0
      | [1, 1] => 1
      | [0, 0, 0] => 0
      | [0, 0, 1] => 0
      | [0, 1, 0] => 0
      | [0, 1, 1] => 0
      | [1, 0, 0] => 1
      | [1, 0, 1] => 0
      | [1, 1, 0] => 2
      | [1, 1, 1] => 2
      | _ => 0 := rfl

/-- The two switches in `\label{fig:switch}`: first switch root children `0 ↔ 1`, then switch
children `0 ↔ 1` at node `[1, 0]`. -/
def figSwitches : List (List (Fin 2) × Fin 2 × Fin 2) :=
  [([], 0, 1), ([1, 0], 0, 1)]

/-- Definitional expansion of `figSwitches`. -/
theorem figSwitches_def :
    figSwitches = [(([] : List (Fin 2)), (0 : Fin 2), (1 : Fin 2)), ([1, 0], 0, 1)] := rfl

private theorem list_fin2_len_lt_three (x : List (Fin 2)) (hx : x.length < 3) :
    x = [] ∨ x = [0] ∨ x = [1] ∨
      x = [0, 0] ∨ x = [0, 1] ∨ x = [1, 0] ∨ x = [1, 1] := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩
  · exact Or.inl rfl
  · fin_cases a <;> simp
  · fin_cases a <;> fin_cases b <;> simp
  · simp at hx
    omega

private theorem list_fin2_len_eq_three (x : List (Fin 2)) (hx : x.length = 3) :
    x = [0, 0, 0] ∨ x = [0, 0, 1] ∨ x = [0, 1, 0] ∨ x = [0, 1, 1] ∨
      x = [1, 0, 0] ∨ x = [1, 0, 1] ∨ x = [1, 1, 0] ∨ x = [1, 1, 1] := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩
  · simp at hx
  · simp at hx
  · simp at hx
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  · simp at hx

/-- `figLamStar` is a full labeling of $\Delta_3$ under `ex1Matrix`. -/
theorem isFullLabeling_figLamStar : IsFullLabeling ex1Matrix 2 3 figLamStar := by
  refine ⟨fun x hx g ↦ ?_, fun x hx b hb ↦ ?_⟩
  · rcases list_fin2_len_lt_three x hx with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases g <;> decide
  · rcases list_fin2_len_lt_three x hx with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases b <;>
      first | exact absurd hb (by decide) | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

/-- `figLamOne` is an allowed labeling of $\Delta_3$ under `ex1Matrix`. -/
theorem isAllowedSubtree_figLamOne : IsAllowedSubtree ex1Matrix 2 3 figLamOne := fun x hx g ↦ by
  rcases list_fin2_len_lt_three x hx with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases g <;> decide

/-- `figLam` is an allowed labeling of $\Delta_3$ under `ex1Matrix`. -/
theorem isAllowedSubtree_figLam : IsAllowedSubtree ex1Matrix 2 3 figLam := fun x hx g ↦ by
  rcases list_fin2_len_lt_three x hx with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases g <;> decide

/-- Initially, `figLamOne` agrees with `figLamStar` on row $L_3$. -/
theorem figLamOne_agree_figLamStar :
    ∀ x ∈ treeLevel 2 3, figLamOne x = figLamStar x := fun x hx ↦ by
  rcases list_fin2_len_eq_three x (mem_treeLevel_iff.mp hx) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem applySwitches_figSwitches_eval (f : List (Fin 2) → Fin 3) (x : List (Fin 2)) :
    applySwitches figSwitches f x =
      subtreeSwitch [1, 0, 0] [1, 0, 1] (subtreeSwitch [0] [1] f) x := by
  rw [figSwitches_def, applySwitches_cons, applySwitches_cons, applySwitches_nil]
  rfl

/-- Applying `figSwitches` transforms `figLamStar` into `figLam` on all of $\Delta_3$
(`x.length ≤ 3`). -/
theorem applySwitches_figSwitches_figLamStar :
    ∀ x : List (Fin 2), x.length ≤ 3 →
      applySwitches figSwitches figLamStar x = figLam x := by
  intro x hx
  rw [applySwitches_figSwitches_eval]
  rcases lt_or_eq_of_le hx with hxlt | hxeq
  · rcases list_fin2_len_lt_three x hxlt with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [subtreeSwitch_def]
        decide
  · rcases list_fin2_len_eq_three x hxeq with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [subtreeSwitch_def]
        decide

/-- By Lemma `\label{lem:same}`, applying the same switches `figSwitches` to `figLamOne` yields an
allowed labeling of $\Delta_3$ with root `2` (`b(a) = 3`) agreeing with `figLam` on $L_3$
(lines 920–924). -/
theorem applySwitches_figSwitches_figLamOne :
    IsAllowedSubtree ex1Matrix 2 3 (applySwitches figSwitches figLamOne) ∧
    applySwitches figSwitches figLamOne [] = 2 ∧
    ∀ x ∈ treeLevel 2 3, applySwitches figSwitches figLamOne x = figLam x := by
  refine ⟨isAllowedSubtree_applySwitches (n := 3) ?_ isAllowedSubtree_figLamOne, ?_, fun x hx ↦ ?_⟩
  · intro m hm
    rw [figSwitches_def] at hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact by decide
    · rw [List.mem_singleton.mp hm']
      exact by decide
  · simp [applySwitches_nil_arg, figLamOne]
  · calc
      applySwitches figSwitches figLamOne x
        = applySwitches figSwitches figLamStar x :=
            agree_on_level_applySwitches figSwitches figLamOne_agree_figLamStar x hx
      _ = figLam x :=
          applySwitches_figSwitches_figLamStar x (Nat.le_of_eq (mem_treeLevel_iff.mp hx))

end FigSwitch

/-! ### Part 2: Necessity of `k ≥ s_A` (`\label{ex:smallk}`) and `\label{ex:nopositive row}` -/

section SmallK

/-- The $4 \times 4$ derangement transition matrix `[0111 | 1011 | 1101 | 1110]` of
`\label{ex:smallk}` and `\label{ex:nopositive row}`. -/
def exSmallKMatrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional expansion of `exSmallKMatrix`. -/
theorem exSmallKMatrix_def :
    exSmallKMatrix = Matrix.of fun i j : Fin 4 ↦ if i = j then 0 else 1 := rfl

/-- Entrywise evaluation of `exSmallKMatrix`. -/
@[simp, grind =]
theorem exSmallKMatrix_apply (i j : Fin 4) :
    exSmallKMatrix i j = if i = j then 0 else 1 := rfl

/-- `exSmallKMatrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_exSmallKMatrix : exSmallKMatrix.IsZeroOne := fun i j ↦ by
  by_cases h : i = j <;> simp [h]

/-- `exSmallKMatrix` is row-essential. -/
theorem essential_exSmallKMatrix : ∀ i : Fin 4, ∃ j : Fin 4, 0 < exSmallKMatrix i j := fun i ↦
  ⟨i + 1, by simp⟩

/-- Maximum row sum $s_A = 3$ for `exSmallKMatrix`. -/
theorem maxRowSum_exSmallKMatrix : maxRowSum exSmallKMatrix = 3 := by
  refine le_antisymm ?_ ?_
  · rw [maxRowSum_le_iff]
    intro i
    rw [rowSum_apply]
    fin_cases i <;> simp [Fin.sum_univ_four]
  · calc
      3 = rowSum exSmallKMatrix 0 := by rw [rowSum_apply]; simp [Fin.sum_univ_four]
      _ ≤ maxRowSum exSmallKMatrix := rowSum_le_maxRowSum exSmallKMatrix 0

/-- `\label{ex:nopositive row}`: `exSmallKMatrix` has no positive row. -/
theorem no_pos_row_exSmallKMatrix : ¬ ∃ i : Fin 4, ∀ j : Fin 4, 0 < exSmallKMatrix i j := by
  rintro ⟨i, hi⟩
  have h := hi i
  simp at h

/-- `relMatrix exSmallKMatrix` never discovers any off-diagonal pair (`relMatrix exSmallKMatrix n =
relMatrix exSmallKMatrix 0` for all `n`). -/
theorem exSmallKMatrix_relMatrix_eq_zero (n : ℕ) :
    relMatrix exSmallKMatrix n = relMatrix exSmallKMatrix 0 := by
  have h1 : relMatrix exSmallKMatrix 1 = relMatrix exSmallKMatrix 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [relMatrix_diag, relMatrix_diag]
    · rw [relMatrix_zero_of_ne exSmallKMatrix hij]
      refine relMatrix_succ_apply_of_not_step (relMatrix_zero_of_ne exSmallKMatrix hij) ?_
      intro hstep
      obtain ⟨b, hjb, hab⟩ := hstep j (by simp [hij])
      obtain rfl : j = b := relMatrix_zero_pos_iff.mp hab
      simp at hjb
  exact relMatrix_eq_of_succ_eq h1 n (Nat.zero_le n)

/-- Line 984: for every `k ≥ 1`, `exSmallKMatrix` has no relations of degree `1`. -/
theorem exSmallKMatrix_not_hasDegree_one {k : ℕ} (hk : 1 ≤ k) (i j : Fin 4) :
    ¬ HasDegree exSmallKMatrix k 1 i j := by
  rw [hasDegree_one_iff_isZeroOne isZeroOne_exSmallKMatrix hk]
  rintro ⟨hne, hle⟩
  have h := hle j
  simp [hne] at h

/-- For `k = 2`, `CanReplaceAt exSmallKMatrix 2 1 i j ↔ i = j`. -/
theorem canReplaceAt_exSmallKMatrix_two_one_iff (i j : Fin 4) :
    CanReplaceAt exSmallKMatrix 2 1 i j ↔ i = j := by
  rw [canReplaceAt_one_iff_of_pos (by decide)]
  refine ⟨fun h ↦ ?_, fun h c hc ↦ h ▸ hc⟩
  by_contra hne
  have hc := h j (by simp [hne])
  simp at hc

/-- Line 215 (`\label{ex:nopositive row}`) & line 985: `exSmallKMatrix ∈ P^*(2, 2)`, hence
`exSmallKMatrix ∈ P(2, 2)`. -/
theorem isComplete_exSmallKMatrix_two_two : IsComplete exSmallKMatrix 2 2 := by
  intro i
  ext xi
  simp only [mem_arrivalSet_iff, mem_univ, iff_true]
  have hex : ∀ g : Fin 2, ∃ y : Fin 4,
      y ≠ i ∧ y ≠ xi ⟨[g, 0], rfl⟩ ∧ y ≠ xi ⟨[g, 1], rfl⟩ := by
    intro g
    let forb : Finset (Fin 4) := {i, xi ⟨[g, 0], rfl⟩, xi ⟨[g, 1], rfl⟩}
    have hcard : forb.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    have hne : (Finset.univ \ forb).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega)
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_sdiff] at hy
    refine ⟨y, ?_, ?_, ?_⟩ <;> intro h <;> apply hy.2 <;> simp [forb, h]
  choose mid hmid_i hmid_0 hmid_1 using hex
  let lam : List (Fin 2) → Fin 4 := fun x ↦
    match x with
    | [] => i
    | [g] => mid g
    | g₀ :: g₁ :: rest =>
        if rest.length % 2 = 0 then xi ⟨[g₀, g₁], rfl⟩ else xi ⟨[g₀, g₁], rfl⟩ + 1
  refine ⟨lam, fun x g ↦ ?_, rfl, ?_⟩
  · rcases x with _ | ⟨g₀, _ | ⟨g₁, rest⟩⟩
    · simp only [lam, List.nil_append, exSmallKMatrix_apply]
      rw [ite_eq_right (hmid_i g).symm]
      exact Nat.zero_lt_one
    · fin_cases g
      · change 0 < exSmallKMatrix (mid g₀) (xi ⟨[g₀, 0], rfl⟩)
        rw [exSmallKMatrix_apply, ite_eq_right (hmid_0 g₀)]
        exact Nat.zero_lt_one
      · change 0 < exSmallKMatrix (mid g₀) (xi ⟨[g₀, 1], rfl⟩)
        rw [exSmallKMatrix_apply, ite_eq_right (hmid_1 g₀)]
        exact Nat.zero_lt_one
    · dsimp only [lam, List.cons_append]
      rw [exSmallKMatrix_apply]
      by_cases hpar : rest.length % 2 = 0
      · have hpar' : ¬ (rest ++ [g]).length % 2 = 0 := by simp; omega
        rw [ite_eq_left hpar, ite_eq_right hpar', ite_eq_right (fun heq ↦ by
          have h1 : (0 : Fin 4) = 1 := by
            simpa using congrArg (· - xi ⟨[g₀, g₁], rfl⟩) heq
          exact absurd h1 (by decide))]
        exact Nat.zero_lt_one
      · have hpar' : (rest ++ [g]).length % 2 = 0 := by simp; omega
        rw [ite_eq_right hpar, ite_eq_left hpar', ite_eq_right (fun heq ↦ by
          have h1 : (1 : Fin 4) = 0 := by
            simpa using congrArg (· - xi ⟨[g₀, g₁], rfl⟩) heq
          exact absurd h1 (by decide))]
        exact Nat.zero_lt_one
  · ext ⟨x, hx⟩
    rcases x with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, xs⟩⟩⟩ <;> simp [mem_treeLevel_iff] at hx
    simp [lam]

/-- Line 985: `CanReplaceAt exSmallKMatrix 2 2 i j` holds for all `i, j : Fin 4`. -/
theorem canReplaceAt_exSmallKMatrix_two_two (i j : Fin 4) :
    CanReplaceAt exSmallKMatrix 2 2 i j :=
  (isFair_iff_forall_canReplaceAt_of_essential essential_exSmallKMatrix).mp
    (isFair_of_isComplete isComplete_exSmallKMatrix_two_two) i j

/-- Lines 977–985 (`\label{ex:smallk}`): when `k = 2 < s_A = 3`, `0 ⇒_2 1` holds and `1 ∈ S(0)`,
yet no `b ∈ S(1)` satisfies `1 ⇒_1 b`, showing necessity of `k ≥ s_A` in `\label{prop:n}` (1)
and `\label{thm:disc}`. -/
theorem exSmallKMatrix_round_skip_witness :
    0 < exSmallKMatrix 0 1 ∧
    CanReplaceAt exSmallKMatrix 2 2 0 1 ∧
    ∀ b : Fin 4, 0 < exSmallKMatrix 1 b → ¬ CanReplaceAt exSmallKMatrix 2 1 1 b := by
  refine ⟨by simp, canReplaceAt_exSmallKMatrix_two_two 0 1, fun b hb hrep ↦ ?_⟩
  rw [canReplaceAt_exSmallKMatrix_two_one_iff] at hrep
  subst hrep
  simp at hb

/-- Line 986: when `k ≥ 3`, `exSmallKMatrix ∉ P(k)`. -/
theorem exSmallKMatrix_not_isEventuallyFair {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsEventuallyFair exSmallKMatrix k := by
  intro hev
  have hpos :=
    (isEventuallyFair_iff_forall_stabilized_pos isZeroOne_exSmallKMatrix essential_exSmallKMatrix
      (by rw [maxRowSum_exSmallKMatrix]; exact hk)).mp hev 0 1
  rw [exSmallKMatrix_relMatrix_eq_zero, relMatrix_zero_of_ne exSmallKMatrix (by decide)] at hpos
  exact lt_irrefl 0 hpos

end SmallK

end Papers.«arxiv_2406_13033»
