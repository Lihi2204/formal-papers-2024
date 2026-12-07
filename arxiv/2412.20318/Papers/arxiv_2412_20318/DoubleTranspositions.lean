module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A note on the Cuntz algebra
   automorphisms", arXiv:2412.20318v2, https://arxiv.org/abs/2412.20318v2, DOI:
   https://doi.org/10.1007/s11856-025-2851-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.DoubleTransposition.Basic
public import PaperLib.GroupTheory.Perm.Tensor.Basic
public import PaperLib.GroupTheory.Perm.Tensor.Stability
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Necessary Conditions for Rank-1 Stability of Fibered Double Transpositions (`arXiv:2412.20318v2`)

This module formalizes Section 2 up to Lemma 2.3 (`\label{pan2-0}`, and
`\label{pan2-2}`) of Junyao Pan, *"A note on the Cuntz algebra automorphisms"*
(`arXiv:2412.20318v2`), working over any alphabet `α` with decidable equality (and hence
specializing directly to `[n] = Set.Icc 1 n` and `Fin n`).

Given four distinct ordered pairs `(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)` in `α²` with `a₁ ≠ a₂`,
we construct the fibered double transposition
`u = ((a₁, b₁), (a₁, b₂)) ((a₂, b₃), (a₂, b₄))` in both `Equiv.Perm (Fin 2 → α)` (`panInvolution`)
and `Equiv.Perm (α × α)` (`panProdInvolution`), establish its involution, double-transposition,
symmetry, and fiberwise evaluation properties, re-export the $t = 1$ rank-$1$ stability fact and
the pair rank-$1$ commutation criterion (Lemma 2.1), and prove the two
obstruction lemmas by contradiction via Pan's explicit triples in `Fin 3 → α`:

* **Lemma 2.2**: if `({a₁, a₂} ∩ {b₁, b₂, b₃, b₄}).card = 1`, then `u` is not
  stable of rank $1$.
* **Lemma 2.3**: if `{a₁, a₂} ⊂ {b₁, b₂, b₃, b₄}` (proper subset), then `u` is
  not stable of rank $1$.

## Main declarations

* `Papers.arxiv_2412_20318.nodup_four_pairs_iff`,
  `Papers.arxiv_2412_20318.nodup_four_prod_pairs_iff`: four-pair distinctness characterizations
  on `Fin 2 → α` and `α × α`.
* `Papers.arxiv_2412_20318.panFiberMap`, `Papers.arxiv_2412_20318.panInvolution`,
  `Papers.arxiv_2412_20318.panProdInvolution`,
  `Papers.arxiv_2412_20318.permCongr_panInvolution`: fiberwise permutation family and the double
  transposition `((a₁, b₁), (a₁, b₂)) ((a₂, b₃), (a₂, b₄))` on `Fin 2 → α` and `α × α`.
* `Papers.arxiv_2412_20318.panInvolution_eq_fiberPerm`,
  `Papers.arxiv_2412_20318.isDoubleTransposition_panInvolution`,
  `Papers.arxiv_2412_20318.involutive_panInvolution`: identification with
  `Equiv.Perm.fiberPerm`, proof that `panInvolution` is a double transposition
  (`Equiv.Perm.IsDoubleTransposition`) and an involution, and symmetry laws under swapping
  `(a₁, b₁, b₂) ↔ (a₂, b₃, b₄)`, `b₁ ↔ b₂`, and `b₃ ↔ b₄`.
* `Papers.arxiv_2412_20318.isStableOfRank_one_length_one`: universal rank-$1$ stability for
  $t = 1$ (Section 1, line 170).
* `Papers.arxiv_2412_20318.isStableOfRank_one_iff_commute_pan`: Lemma 2.1.
* `Papers.arxiv_2412_20318.exists_vecThree_ne_of_card_inter_eq_one`,
  `Papers.arxiv_2412_20318.not_isStableOfRank_one_of_card_inter_eq_one`,
  `Papers.arxiv_2412_20318.not_isStableOfRank_one_of_nodup_card_inter_eq_one`: Lemma 2.2.
* `Papers.arxiv_2412_20318.exists_vecThree_ne_of_ssubset`,
  `Papers.arxiv_2412_20318.not_isStableOfRank_one_of_ssubset`,
  `Papers.arxiv_2412_20318.not_isStableOfRank_one_of_nodup_ssubset`: Lemma 2.3.

## Source correspondence

* Section 1, line 170 ($t = 1$ stability): `isStableOfRank_one_length_one`.
* Section 2 preliminaries (cycles, disjoint transpositions, involutions, symmetry): lines 196–205.
* `\label{pan2-0}` (lines 199–201): `isStableOfRank_one_iff_commute_pan`.
* `\label{pan2-1}` (lines 210–224): `not_isStableOfRank_one_of_card_inter_eq_one`,
  `not_isStableOfRank_one_of_nodup_card_inter_eq_one`.
* `\label{pan2-2}` (lines 227–253): `not_isStableOfRank_one_of_ssubset`,
  `not_isStableOfRank_one_of_nodup_ssubset`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_20318

open Finset

section Preliminaries

variable {α : Type*}

/-- Equivalence between pairwise distinctness of `![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]` with
`a₁ ≠ a₂` and the concise condition `a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₃ ≠ b₄`. -/
theorem nodup_four_pairs_iff {a₁ b₁ b₂ a₂ b₃ b₄ : α} :
    ([![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]] : List (Fin 2 → α)).Nodup ∧ a₁ ≠ a₂ ↔
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₃ ≠ b₄ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    Matrix.vecCons_inj, and_true, not_or, not_and]
  tauto

/-- Equivalence between pairwise distinctness of the four ordered pairs `(a₁, b₁), (a₁, b₂),
(a₂, b₃), (a₂, b₄) : α × α` with `a₁ ≠ a₂` and `a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₃ ≠ b₄`. -/
theorem nodup_four_prod_pairs_iff {a₁ b₁ b₂ a₂ b₃ b₄ : α} :
    ([(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)] : List (α × α)).Nodup ∧ a₁ ≠ a₂ ↔
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₃ ≠ b₄ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    Prod.mk.injEq, not_or, not_and]
  tauto

section Decidable

variable [DecidableEq α]

/-- Fiberwise permutation family `f : α → Equiv.Perm α` associated to `(a₁, b₁, b₂)` and
`(a₂, b₃, b₄)`: sends `a₁ ↦ swap b₁ b₂`, `a₂ ↦ swap b₃ b₄` (when `a₂ ≠ a₁`), and every other
element of `α` to `1`. -/
def panFiberMap (a₁ b₁ b₂ a₂ b₃ b₄ : α) (x : α) : Equiv.Perm α :=
  if x = a₁ then Equiv.swap b₁ b₂
  else if x = a₂ then Equiv.swap b₃ b₄
  else 1

/-- Definitional unfolding of `Papers.arxiv_2412_20318.panFiberMap`. -/
theorem panFiberMap_def (a₁ b₁ b₂ a₂ b₃ b₄ x : α) :
    panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ x =
      if x = a₁ then Equiv.swap b₁ b₂
      else if x = a₂ then Equiv.swap b₃ b₄
      else 1 := by
  rfl

/-- Evaluating `panFiberMap` at `a₁` yields `Equiv.swap b₁ b₂`. -/
@[simp, grind =]
theorem panFiberMap_first (a₁ b₁ b₂ a₂ b₃ b₄ : α) :
    panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ a₁ = Equiv.swap b₁ b₂ := by
  simp [panFiberMap]

/-- When `a₁ ≠ a₂`, `panFiberMap` evaluates at `a₂` to `Equiv.swap b₃ b₄`. -/
theorem panFiberMap_second {a₁ b₁ b₂ a₂ b₃ b₄ : α} (ha : a₁ ≠ a₂) :
    panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ a₂ = Equiv.swap b₃ b₄ := by
  simp [panFiberMap, ha.symm]

/-- At any coordinate `x` distinct from `a₁` and `a₂`, `panFiberMap` evaluates to `1`. -/
theorem panFiberMap_other {a₁ b₁ b₂ a₂ b₃ b₄ x : α} (hx₁ : x ≠ a₁) (hx₂ : x ≠ a₂) :
    panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ x = 1 := by
  simp [panFiberMap, hx₁, hx₂]

/-- Fibered double transposition
`u := ((a₁, b₁), (a₁, b₂)) ((a₂, b₃), (a₂, b₄)) ∈ S(α²)` modeled on `Fin 2 → α`. -/
def panInvolution (a₁ b₁ b₂ a₂ b₃ b₄ : α) : Equiv.Perm (Fin 2 → α) :=
  Equiv.swap ![a₁, b₁] ![a₁, b₂] * Equiv.swap ![a₂, b₃] ![a₂, b₄]

/-- Definitional unfolding of `Papers.arxiv_2412_20318.panInvolution`. -/
theorem panInvolution_def (a₁ b₁ b₂ a₂ b₃ b₄ : α) :
    panInvolution a₁ b₁ b₂ a₂ b₃ b₄ =
      Equiv.swap ![a₁, b₁] ![a₁, b₂] * Equiv.swap ![a₂, b₃] ![a₂, b₄] := by
  rfl

/-- Fibered double transposition
`((a₁, b₁), (a₁, b₂)) ((a₂, b₃), (a₂, b₄))` written directly on `α × α`. -/
def panProdInvolution (a₁ b₁ b₂ a₂ b₃ b₄ : α) : Equiv.Perm (α × α) :=
  Equiv.swap (a₁, b₁) (a₁, b₂) * Equiv.swap (a₂, b₃) (a₂, b₄)

/-- Definitional unfolding of `Papers.arxiv_2412_20318.panProdInvolution`. -/
theorem panProdInvolution_def (a₁ b₁ b₂ a₂ b₃ b₄ : α) :
    panProdInvolution a₁ b₁ b₂ a₂ b₃ b₄ =
      Equiv.swap (a₁, b₁) (a₁, b₂) * Equiv.swap (a₂, b₃) (a₂, b₄) := by
  rfl

/-- Transporting `panInvolution` along `finTwoArrowEquiv α` produces `panProdInvolution`. -/
theorem permCongr_panInvolution (a₁ b₁ b₂ a₂ b₃ b₄ : α) :
    (finTwoArrowEquiv α).permCongr (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) =
      panProdInvolution a₁ b₁ b₂ a₂ b₃ b₄ := by
  have hswap : ∀ x₁ y₁ x₂ y₂ : α,
      (finTwoArrowEquiv α).permCongr (Equiv.swap ![x₁, y₁] ![x₂, y₂]) =
        Equiv.swap (x₁, y₁) (x₂, y₂) := by
    intro x₁ y₁ x₂ y₂
    ext ⟨u, v⟩ <;> simp [Equiv.permCongr_apply, Equiv.swap_apply_def] <;> split_ifs <;> simp_all
  change (finTwoArrowEquiv α).permCongrHom (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) = _
  rw [panInvolution_def, map_mul]
  change (finTwoArrowEquiv α).permCongr _ * (finTwoArrowEquiv α).permCongr _ = _
  rw [hswap, hswap, panProdInvolution_def]

/-- When `a₁ ≠ a₂`, `panInvolution a₁ b₁ b₂ a₂ b₃ b₄` coincides with the fiberwise permutation
`Equiv.Perm.fiberPerm (panFiberMap a₁ b₁ b₂ a₂ b₃ b₄)`. -/
theorem panInvolution_eq_fiberPerm {a₁ b₁ b₂ a₂ b₃ b₄ : α} (ha : a₁ ≠ a₂) :
    panInvolution a₁ b₁ b₂ a₂ b₃ b₄ =
      Equiv.Perm.fiberPerm (panFiberMap a₁ b₁ b₂ a₂ b₃ b₄) := by
  ext p ⟨i, hi⟩
  have hp : p = ![p 0, p 1] := by
    funext ⟨j, hj⟩
    match j with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega
  rw [panInvolution_def, Equiv.Perm.mul_apply, hp]
  by_cases hp1 : p 0 = a₁
  · have hp2 : p 0 ≠ a₂ := hp1 ▸ ha
    have hsw2 : Equiv.swap ![a₂, b₃] ![a₂, b₄] ![p 0, p 1] = ![p 0, p 1] :=
      Equiv.swap_apply_of_ne_of_ne (by simp [hp2]) (by simp [hp2])
    rw [hsw2, hp1]
    have hsw1 : Equiv.swap ![a₁, b₁] ![a₁, b₂] ![a₁, p 1] =
        ![a₁, Equiv.swap b₁ b₂ (p 1)] := by
      by_cases hb1 : p 1 = b₁
      · subst hb1; simp
      · by_cases hb2 : p 1 = b₂
        · subst hb2; simp
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hb1]) (by simp [hb2]),
            Equiv.swap_apply_of_ne_of_ne hb1 hb2]
    rw [hsw1]
    match i with
    | 0 => change ![a₁, Equiv.swap b₁ b₂ (p 1)] 0 = _; simp
    | 1 => simp [panFiberMap_first]
    | n + 2 => omega
  · by_cases hp2 : p 0 = a₂
    · rw [hp2]
      have hsw2 : Equiv.swap ![a₂, b₃] ![a₂, b₄] ![a₂, p 1] =
          ![a₂, Equiv.swap b₃ b₄ (p 1)] := by
        by_cases hb3 : p 1 = b₃
        · subst hb3; simp
        · by_cases hb4 : p 1 = b₄
          · subst hb4; simp
          · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hb3]) (by simp [hb4]),
              Equiv.swap_apply_of_ne_of_ne hb3 hb4]
      have hsw1 : Equiv.swap ![a₁, b₁] ![a₁, b₂] ![a₂, Equiv.swap b₃ b₄ (p 1)] =
          ![a₂, Equiv.swap b₃ b₄ (p 1)] :=
        Equiv.swap_apply_of_ne_of_ne (by simp [ha.symm]) (by simp [ha.symm])
      rw [hsw2, hsw1]
      match i with
      | 0 => change ![a₂, Equiv.swap b₃ b₄ (p 1)] 0 = _; simp
      | 1 => simp [panFiberMap_second ha]
      | n + 2 => omega
    · have hsw2 : Equiv.swap ![a₂, b₃] ![a₂, b₄] ![p 0, p 1] = ![p 0, p 1] :=
        Equiv.swap_apply_of_ne_of_ne (by simp [hp2]) (by simp [hp2])
      have hsw1 : Equiv.swap ![a₁, b₁] ![a₁, b₂] ![p 0, p 1] = ![p 0, p 1] :=
        Equiv.swap_apply_of_ne_of_ne (by simp [hp1]) (by simp [hp1])
      rw [hsw2, hsw1]
      match i with
      | 0 => exact (Equiv.Perm.fiberPerm_apply_zero _ _).symm
      | 1 => simp [panFiberMap_other hp1 hp2]
      | n + 2 => omega

/-- Symmetry of `panInvolution` under swapping `b₁ ↔ b₂`. -/
theorem panInvolution_swap_left (a₁ b₁ b₂ a₂ b₃ b₄ : α) :
    panInvolution a₁ b₂ b₁ a₂ b₃ b₄ = panInvolution a₁ b₁ b₂ a₂ b₃ b₄ := by
  rw [panInvolution_def, panInvolution_def, Equiv.swap_comm ![a₁, b₂] ![a₁, b₁]]

/-- Symmetry of `panInvolution` under swapping `b₃ ↔ b₄`. -/
theorem panInvolution_swap_right (a₁ b₁ b₂ a₂ b₃ b₄ : α) :
    panInvolution a₁ b₁ b₂ a₂ b₄ b₃ = panInvolution a₁ b₁ b₂ a₂ b₃ b₄ := by
  rw [panInvolution_def, panInvolution_def, Equiv.swap_comm ![a₂, b₄] ![a₂, b₃]]

/-- Symmetry of `panInvolution` under exchanging the two disjoint transpositions `(a₁, b₁, b₂)` and
`(a₂, b₃, b₄)` when `a₁ ≠ a₂`. -/
theorem panInvolution_comm {a₁ b₁ b₂ a₂ b₃ b₄ : α} (ha : a₁ ≠ a₂) :
    panInvolution a₂ b₃ b₄ a₁ b₁ b₂ = panInvolution a₁ b₁ b₂ a₂ b₃ b₄ := by
  rw [panInvolution_def, panInvolution_def]
  exact (Equiv.Perm.disjoint_swap_of_ne
    (by simp [ha.symm]) (by simp [ha.symm])
    (by simp [ha.symm]) (by simp [ha.symm])).commute.eq

/-- When the four pairs `(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)` are distinct (equivalently
`a₁ ≠ a₂`, `b₁ ≠ b₂`, and `b₃ ≠ b₄`), `panInvolution` is a genuine double transposition
(`Equiv.Perm.IsDoubleTransposition`). -/
theorem isDoubleTransposition_panInvolution {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₃₄ : b₃ ≠ b₄) :
    (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsDoubleTransposition :=
  ⟨![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄],
    by simp [hb₁₂], by simp [ha], by simp [ha],
    by simp [ha], by simp [ha], by simp [hb₃₄], rfl⟩

/-- When `a₁ ≠ a₂`, `panInvolution` is an involution (`u (u p) = p`). -/
theorem involutive_panInvolution {a₁ b₁ b₂ a₂ b₃ b₄ : α} (ha : a₁ ≠ a₂) :
    Function.Involutive (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) := by
  intro p
  rw [panInvolution_eq_fiberPerm ha]
  ext ⟨i, hi⟩
  match i with
  | 0 =>
    change Equiv.Perm.fiberPerm (panFiberMap a₁ b₁ b₂ a₂ b₃ b₄)
      (Equiv.Perm.fiberPerm (panFiberMap a₁ b₁ b₂ a₂ b₃ b₄) p) 0 = p 0
    rw [Equiv.Perm.fiberPerm_apply_zero, Equiv.Perm.fiberPerm_apply_zero]
  | 1 =>
    change Equiv.Perm.fiberPerm (panFiberMap a₁ b₁ b₂ a₂ b₃ b₄)
      (Equiv.Perm.fiberPerm (panFiberMap a₁ b₁ b₂ a₂ b₃ b₄) p) 1 = p 1
    rw [Equiv.Perm.fiberPerm_apply_one, Equiv.Perm.fiberPerm_apply_zero,
      Equiv.Perm.fiberPerm_apply_one, panFiberMap_def]
    split_ifs
    · exact Equiv.swap_apply_self b₁ b₂ (p 1)
    · exact Equiv.swap_apply_self b₃ b₄ (p 1)
    · rfl
  | n + 2 => omega

end Decidable

end Preliminaries

/-! ### Section 1 ($t = 1$) and Lemma 2.1 -/

section Lemma21

variable {α : Type*}

/-- Every permutation of `Fin 1 → α` (i.e. $t = 1$) is stable of rank `1`
(Section 1, line 170). -/
theorem isStableOfRank_one_length_one (u : Equiv.Perm (Fin 1 → α)) :
    u.IsStableOfRank 1 :=
  Equiv.Perm.isStableOfRank_one_fin_one u

/-- Let `v ∈ S(α²)`. Then `v` is stable of rank `1` if and only if
`(v ⊗ 1) * (1 ⊗ v) = (1 ⊗ v) * (v ⊗ 1)` in `S(α²⁺¹)` (Brenti–Conti). -/
theorem isStableOfRank_one_iff_commute_pan (v : Equiv.Perm (Fin 2 → α)) :
    v.IsStableOfRank 1 ↔
      v.tensor (1 : Equiv.Perm (Fin 1 → α)) * (1 : Equiv.Perm (Fin 1 → α)).tensor v =
        (1 : Equiv.Perm (Fin 1 → α)).tensor v * v.tensor (1 : Equiv.Perm (Fin 1 → α)) :=
  Equiv.Perm.isStableOfRank_one_iff_commute v

end Lemma21

/-! ### Fiber-commutation obstruction infrastructure -/

section ObstructionLemmas

variable {α : Type*} [DecidableEq α]

/-- Exact fiberwise characterization of rank-1 stability for `panInvolution` (`a₁ ≠ a₂`):
`panInvolution a₁ b₁ b₂ a₂ b₃ b₄` is stable of rank `1` iff its fiber map `f` satisfies
`f (f x y) = f y` for all `x, y : α`. -/
theorem isStableOfRank_one_panInvolution_iff_fiber {a₁ b₁ b₂ a₂ b₃ b₄ : α} (ha : a₁ ≠ a₂) :
    (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 ↔
      ∀ x y : α,
        panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ (panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ x y) =
          panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ y := by
  rw [panInvolution_eq_fiberPerm ha, Equiv.Perm.isStableOfRank_one_fiberPerm_iff]

/-- Explicit non-commutation witness formula: whenever
`panFiberMap ... (panFiberMap ... x y) z ≠ panFiberMap ... y z`, the triple `![x, y, z] ∈ α³`
satisfies `(u ⊗ 1)(1 ⊗ u)(![x, y, z]) ≠ (1 ⊗ u)(u ⊗ 1)(![x, y, z])`. -/
theorem ne_commute_vecThree_of_panFiberMap_ne {a₁ b₁ b₂ a₂ b₃ b₄ x y z : α}
    (ha : a₁ ≠ a₂)
    (hne : panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ (panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ x y) z ≠
      panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ y z) :
    ((panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄)) ![x, y, z] ≠
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) *
        (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)))
        ![x, y, z] := by
  intro heq
  have hval := congrFun heq 2
  set f := panFiberMap a₁ b₁ b₂ a₂ b₃ b₄
  have hu : panInvolution a₁ b₁ b₂ a₂ b₃ b₄ = Equiv.Perm.fiberPerm f :=
    panInvolution_eq_fiberPerm ha
  rw [hu] at hval
  have hlhs :
      ((Equiv.Perm.fiberPerm f).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (Equiv.Perm.fiberPerm f)) ![x, y, z] 2 =
        f y z := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_tensor_vecThree]
    simp only [Equiv.Perm.fiberPerm_apply_zero, Equiv.Perm.fiberPerm_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Equiv.Perm.tensor_one_vecThree]
    simp only [Equiv.Perm.fiberPerm_apply_one, Matrix.cons_val_one]
    rfl
  have hrhs :
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (Equiv.Perm.fiberPerm f) *
        (Equiv.Perm.fiberPerm f).tensor (1 : Equiv.Perm (Fin 1 → α))) ![x, y, z] 2 =
        f (f x y) z := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.tensor_one_vecThree]
    simp only [Equiv.Perm.fiberPerm_apply_zero, Equiv.Perm.fiberPerm_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Equiv.Perm.one_tensor_vecThree]
    simp only [Equiv.Perm.fiberPerm_apply_one, Matrix.cons_val_one]
    rfl
  rw [hlhs, hrhs] at hval
  exact hne hval.symm

private lemma noncomm_of_b1_eq_a1_b2_not_mem {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁ : b₁ = a₁) (hb₂_a₁ : b₂ ≠ a₁) (hb₂_a₂ : b₂ ≠ a₂) :
    ∃ w : Fin 3 → α,
      ((panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄)) w ≠
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) *
        (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α))) w := by
  refine ⟨![a₁, b₁, b₂], ne_commute_vecThree_of_panFiberMap_ne ha ?_⟩
  rw [panFiberMap_first, Equiv.swap_apply_left, panFiberMap_other hb₂_a₁ hb₂_a₂,
    hb₁, panFiberMap_first, Equiv.swap_apply_right]
  exact hb₂_a₁

private lemma noncomm_of_b3_eq_a1_b4_not_mem {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₃ : b₃ = a₁) (hb₄_a₁ : b₄ ≠ a₁) (hb₄_a₂ : b₄ ≠ a₂) :
    ∃ w : Fin 3 → α,
      ((panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄)) w ≠
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) *
        (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α))) w := by
  refine ⟨![a₂, a₁, b₁], ne_commute_vecThree_of_panFiberMap_ne ha ?_⟩
  have h1 : panFiberMap a₁ b₁ b₂ a₂ b₃ b₄ a₂ a₁ = b₄ := by
    rw [panFiberMap_second ha, ← hb₃, Equiv.swap_apply_left]
  rw [h1, panFiberMap_other hb₄_a₁ hb₄_a₂, panFiberMap_first, Equiv.swap_apply_left]
  exact hb₁₂

private lemma noncomm_of_b1_a1_b2_a2_b4_not_mem {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₃₄ : b₃ ≠ b₄) (hb₁ : b₁ = a₁) (hb₂ : b₂ = a₂)
    (hb₄_a₁ : b₄ ≠ a₁) (hb₄_a₂ : b₄ ≠ a₂) :
    ∃ w : Fin 3 → α,
      ((panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄)) w ≠
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) *
        (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α))) w := by
  refine ⟨![a₁, b₂, b₃], ne_commute_vecThree_of_panFiberMap_ne ha ?_⟩
  rw [panFiberMap_first, Equiv.swap_apply_right, hb₁, panFiberMap_first, hb₂,
    panFiberMap_second ha, Equiv.swap_apply_left]
  by_cases hb₃_a₁ : b₃ = a₁
  · rw [hb₃_a₁, Equiv.swap_apply_left]
    exact hb₄_a₂.symm
  · by_cases hb₃_a₂ : b₃ = a₂
    · rw [hb₃_a₂, Equiv.swap_apply_right]
      exact hb₄_a₁.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hb₃_a₁ hb₃_a₂]
      exact hb₃₄

private lemma noncomm_of_b1_a2_b3_a1 {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₃₄ : b₃ ≠ b₄) (hb₁ : b₁ = a₂)
    (hb₂_a₁ : b₂ ≠ a₁) (hb₂_a₂ : b₂ ≠ a₂) :
    ∃ w : Fin 3 → α,
      ((panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄)) w ≠
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) *
        (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α))) w := by
  refine ⟨![a₁, b₁, b₃], ne_commute_vecThree_of_panFiberMap_ne ha ?_⟩
  rw [panFiberMap_first, Equiv.swap_apply_left, panFiberMap_other hb₂_a₁ hb₂_a₂,
    hb₁, panFiberMap_second ha, Equiv.swap_apply_left]
  exact hb₃₄

/-! ### Singleton-intersection obstruction -/

private lemma exists_vecThree_ne_of_inter_eq_singleton {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₃₄ : b₃ ≠ b₄)
    (hinter : ({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄} = {a₁}) :
    ∃ w : Fin 3 → α,
      ((panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄)) w ≠
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) *
        (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α))) w := by
  have ha₁_mem : a₁ ∈ ({b₁, b₂, b₃, b₄} : Finset α) := by
    have hmem : a₁ ∈ ({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄} := by rw [hinter]; simp
    exact (mem_inter.mp hmem).2
  have ha₂_not : a₂ ∉ ({b₁, b₂, b₃, b₄} : Finset α) := by
    intro hm
    have hmem : a₂ ∈ ({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄} :=
      mem_inter.mpr ⟨by simp, hm⟩
    rw [hinter, mem_singleton] at hmem
    exact ha hmem.symm
  simp only [mem_insert, mem_singleton, not_or] at ha₁_mem ha₂_not
  rcases ha₂_not with ⟨ha₂_b₁, ha₂_b₂, ha₂_b₃, ha₂_b₄⟩
  by_cases ha₁_12 : a₁ = b₁ ∨ a₁ = b₂
  · rcases ha₁_12 with hb₁ | hb₂
    · exact noncomm_of_b1_eq_a1_b2_not_mem ha hb₁.symm
        (fun h ↦ hb₁₂ (hb₁.symm.trans h.symm)) (Ne.symm ha₂_b₂)
    · rw [← panInvolution_swap_left a₁ b₁ b₂ a₂ b₃ b₄]
      exact noncomm_of_b1_eq_a1_b2_not_mem ha hb₂.symm
        (fun h ↦ hb₁₂ (h.trans hb₂)) (Ne.symm ha₂_b₁)
  · push Not at ha₁_12
    have ha₁_34 : a₁ = b₃ ∨ a₁ = b₄ := by
      rcases ha₁_mem with h1 | h2 | h3 | h4
      · exact False.elim (ha₁_12.1 h1)
      · exact False.elim (ha₁_12.2 h2)
      · exact Or.inl h3
      · exact Or.inr h4
    rcases ha₁_34 with hb₃ | hb₄
    · exact noncomm_of_b3_eq_a1_b4_not_mem ha hb₁₂ hb₃.symm
        (fun h ↦ hb₃₄ (hb₃.symm.trans h.symm)) (Ne.symm ha₂_b₄)
    · rw [← panInvolution_swap_right a₁ b₁ b₂ a₂ b₃ b₄]
      exact noncomm_of_b3_eq_a1_b4_not_mem ha hb₁₂ hb₄.symm
        (fun h ↦ hb₃₄ (h.trans hb₄)) (Ne.symm ha₂_b₃)

/-- Non-commutation triple witness under singleton intersection: when `a₁ ≠ a₂`, `b₁ ≠ b₂`,
`b₃ ≠ b₄`, and `({a₁, a₂} ∩ {b₁, b₂, b₃, b₄}).card = 1`, there exists `w ∈ α³` such that
`(u ⊗ 1)(1 ⊗ u)(w) ≠ (1 ⊗ u)(u ⊗ 1)(w)`. -/
theorem exists_vecThree_ne_of_card_inter_eq_one {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₃₄ : b₃ ≠ b₄)
    (hcard : (({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄}).card = 1) :
    ∃ w : Fin 3 → α,
      ((panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄)) w ≠
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) *
        (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α))) w := by
  obtain ⟨x, hx⟩ := card_eq_one.mp hcard
  have hx_mem : x ∈ ({a₁, a₂} : Finset α) := by
    have hm : x ∈ ({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄} := by rw [hx]; simp
    exact (mem_inter.mp hm).1
  simp only [mem_insert, mem_singleton] at hx_mem
  rcases hx_mem with rfl | rfl
  · exact exists_vecThree_ne_of_inter_eq_singleton ha hb₁₂ hb₃₄ hx
  · rw [← panInvolution_comm ha]
    have hx' : ({x, a₁} : Finset α) ∩ {b₃, b₄, b₁, b₂} = {x} := by
      have hp1 : ({x, a₁} : Finset α) = {a₁, x} := by ext z; simp [or_comm]
      have hp2 : ({b₃, b₄, b₁, b₂} : Finset α) = {b₁, b₂, b₃, b₄} := by
        ext z; simp only [mem_insert, mem_singleton]; tauto
      rw [hp1, hp2, hx]
    exact exists_vecThree_ne_of_inter_eq_singleton ha.symm hb₃₄ hb₁₂ hx'

/-- Suppose `(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)` are four distinct elements in `α²` with
`a₁ ≠ a₂` and `|({a₁, a₂} ∩ {b₁, b₂, b₃, b₄})| = 1`. Then
`u := ((a₁, b₁), (a₁, b₂)) ((a₂, b₃), (a₂, b₄))` is not stable of rank `1`. -/
theorem not_isStableOfRank_one_of_card_inter_eq_one {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₃₄ : b₃ ≠ b₄)
    (hcard : (({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄}).card = 1) :
    ¬ (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 := by
  rw [isStableOfRank_one_iff_commute_pan]
  intro hcomm
  obtain ⟨w, hw⟩ := exists_vecThree_ne_of_card_inter_eq_one ha hb₁₂ hb₃₄ hcard
  exact hw (congrArg (fun σ : Equiv.Perm (Fin 3 → α) ↦ σ w) hcomm)

/-- Four-distinct-pairs binder formulation of the singleton-intersection obstruction:
given `[![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]].Nodup`, `a₁ ≠ a₂`, and
`({a₁, a₂} ∩ {b₁, b₂, b₃, b₄}).card = 1`, `panInvolution a₁ b₁ b₂ a₂ b₃ b₄` is not stable of
rank `1`. -/
theorem not_isStableOfRank_one_of_nodup_card_inter_eq_one {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (hdist : ([![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]] : List (Fin 2 → α)).Nodup)
    (ha : a₁ ≠ a₂)
    (hcard : (({a₁, a₂} : Finset α) ∩ {b₁, b₂, b₃, b₄}).card = 1) :
    ¬ (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 := by
  rcases nodup_four_pairs_iff.mp ⟨hdist, ha⟩ with ⟨_, hb₁₂, hb₃₄⟩
  exact not_isStableOfRank_one_of_card_inter_eq_one ha hb₁₂ hb₃₄ hcard

/-! ### Proper-subset obstruction -/

private lemma exists_vecThree_ne_of_eq_left_ne_right {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₃₄ : b₃ ≠ b₄)
    (hpair : (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁))
    (hout : (b₃ ≠ a₁ ∧ b₃ ≠ a₂) ∨ (b₄ ≠ a₁ ∧ b₄ ≠ a₂)) :
    ∃ w : Fin 3 → α,
      ((panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄)) w ≠
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) *
        (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α))) w := by
  rcases hpair with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
  · rcases hout with ⟨hb₃_1, hb₃_2⟩ | ⟨hb₄_1, hb₄_2⟩
    · rw [← panInvolution_swap_right a₁ b₁ b₂ a₂ b₃ b₄]
      exact noncomm_of_b1_a1_b2_a2_b4_not_mem ha hb₃₄.symm hb₁ hb₂ hb₃_1 hb₃_2
    · exact noncomm_of_b1_a1_b2_a2_b4_not_mem ha hb₃₄ hb₁ hb₂ hb₄_1 hb₄_2
  · rw [← panInvolution_swap_left a₁ b₁ b₂ a₂ b₃ b₄]
    rcases hout with ⟨hb₃_1, hb₃_2⟩ | ⟨hb₄_1, hb₄_2⟩
    · rw [← panInvolution_swap_right a₁ b₂ b₁ a₂ b₃ b₄]
      exact noncomm_of_b1_a1_b2_a2_b4_not_mem ha hb₃₄.symm hb₂ hb₁ hb₃_1 hb₃_2
    · exact noncomm_of_b1_a1_b2_a2_b4_not_mem ha hb₃₄ hb₂ hb₁ hb₄_1 hb₄_2

/-- Non-commutation triple witness under proper inclusion: when `a₁ ≠ a₂`, `b₁ ≠ b₂`, `b₃ ≠ b₄`,
and `{a₁, a₂} ⊂ {b₁, b₂, b₃, b₄}` (proper subset), there exists `w ∈ α³` such that
`(u ⊗ 1)(1 ⊗ u)(w) ≠ (1 ⊗ u)(u ⊗ 1)(w)`. -/
theorem exists_vecThree_ne_of_ssubset {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₃₄ : b₃ ≠ b₄)
    (hssub : ({a₁, a₂} : Finset α) ⊂ {b₁, b₂, b₃, b₄}) :
    ∃ w : Fin 3 → α,
      ((panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α)) *
        (1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄)) w ≠
      ((1 : Equiv.Perm (Fin 1 → α)).tensor (panInvolution a₁ b₁ b₂ a₂ b₃ b₄) *
        (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).tensor (1 : Equiv.Perm (Fin 1 → α))) w := by
  obtain ⟨z, hz_b, hz_not⟩ := not_subset.mp hssub.2
  have ha₁_all : a₁ = b₁ ∨ a₁ = b₂ ∨ a₁ = b₃ ∨ a₁ = b₄ := by
    have hm := hssub.1 (mem_insert_self a₁ {a₂})
    simpa only [mem_insert, mem_singleton] using hm
  have ha₂_all : a₂ = b₁ ∨ a₂ = b₂ ∨ a₂ = b₃ ∨ a₂ = b₄ := by
    have hm := hssub.1 (mem_insert_of_mem (mem_singleton_self a₂))
    simpa only [mem_insert, mem_singleton] using hm
  have hz_out :
      (b₁ ≠ a₁ ∧ b₁ ≠ a₂) ∨ (b₂ ≠ a₁ ∧ b₂ ≠ a₂) ∨
        (b₃ ≠ a₁ ∧ b₃ ≠ a₂) ∨ (b₄ ≠ a₁ ∧ b₄ ≠ a₂) := by
    simp only [mem_insert, mem_singleton] at hz_b hz_not
    push Not at hz_not
    rcases hz_b with rfl | rfl | rfl | rfl
    · exact Or.inl hz_not
    · exact Or.inr (Or.inl hz_not)
    · exact Or.inr (Or.inr (Or.inl hz_not))
    · exact Or.inr (Or.inr (Or.inr hz_not))
  by_cases hboth12 : (a₁ = b₁ ∨ a₁ = b₂) ∧ (a₂ = b₁ ∨ a₂ = b₂)
  · have hpair12 : (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁) := by
      rcases hboth12 with ⟨rfl | rfl, h2 | h2⟩
      · exact False.elim (ha h2.symm)
      · exact Or.inl ⟨rfl, h2.symm⟩
      · exact Or.inr ⟨h2.symm, rfl⟩
      · exact False.elim (ha h2.symm)
    have hout34 : (b₃ ≠ a₁ ∧ b₃ ≠ a₂) ∨ (b₄ ≠ a₁ ∧ b₄ ≠ a₂) := by
      rcases hz_out with h1 | h2 | h3 | h4
      · rcases hpair12 with ⟨hb₁, _⟩ | ⟨hb₁, _⟩
        · exact False.elim (h1.1 hb₁)
        · exact False.elim (h1.2 hb₁)
      · rcases hpair12 with ⟨_, hb₂⟩ | ⟨_, hb₂⟩
        · exact False.elim (h2.2 hb₂)
        · exact False.elim (h2.1 hb₂)
      · exact Or.inl h3
      · exact Or.inr h4
    exact exists_vecThree_ne_of_eq_left_ne_right ha hb₃₄ hpair12 hout34
  · by_cases hboth34 : (a₁ = b₃ ∨ a₁ = b₄) ∧ (a₂ = b₃ ∨ a₂ = b₄)
    · have hpair34 : (b₃ = a₂ ∧ b₄ = a₁) ∨ (b₃ = a₁ ∧ b₄ = a₂) := by
        rcases hboth34 with ⟨h1 | h1, h2 | h2⟩
        · exact False.elim (ha (h1.trans h2.symm))
        · exact Or.inr ⟨h1.symm, h2.symm⟩
        · exact Or.inl ⟨h2.symm, h1.symm⟩
        · exact False.elim (ha (h1.trans h2.symm))
      have hout12 : (b₁ ≠ a₂ ∧ b₁ ≠ a₁) ∨ (b₂ ≠ a₂ ∧ b₂ ≠ a₁) := by
        rcases hz_out with h1 | h2 | h3 | h4
        · exact Or.inl ⟨h1.2, h1.1⟩
        · exact Or.inr ⟨h2.2, h2.1⟩
        · rcases hpair34 with ⟨hb₃, _⟩ | ⟨hb₃, _⟩
          · exact False.elim (h3.2 hb₃)
          · exact False.elim (h3.1 hb₃)
        · rcases hpair34 with ⟨_, hb₄⟩ | ⟨_, hb₄⟩
          · exact False.elim (h4.1 hb₄)
          · exact False.elim (h4.2 hb₄)
      rw [← panInvolution_comm ha]
      exact exists_vecThree_ne_of_eq_left_ne_right ha.symm hb₁₂ hpair34 hout12
    · by_cases ha₁_12 : a₁ = b₁ ∨ a₁ = b₂
      · have ha₂_not12 : ¬ (a₂ = b₁ ∨ a₂ = b₂) := fun h ↦ hboth12 ⟨ha₁_12, h⟩
        push Not at ha₂_not12
        rcases ha₁_12 with hb₁ | hb₂
        · exact noncomm_of_b1_eq_a1_b2_not_mem ha hb₁.symm
            (fun h ↦ hb₁₂ (hb₁.symm.trans h.symm)) (Ne.symm ha₂_not12.2)
        · rw [← panInvolution_swap_left a₁ b₁ b₂ a₂ b₃ b₄]
          exact noncomm_of_b1_eq_a1_b2_not_mem ha hb₂.symm
            (fun h ↦ hb₁₂ (h.trans hb₂)) (Ne.symm ha₂_not12.1)
      · have ha₁_34 : a₁ = b₃ ∨ a₁ = b₄ := by
          rcases ha₁_all with h1 | h2 | h3 | h4
          · exact False.elim (ha₁_12 (Or.inl h1))
          · exact False.elim (ha₁_12 (Or.inr h2))
          · exact Or.inl h3
          · exact Or.inr h4
        have ha₂_not34 : ¬ (a₂ = b₃ ∨ a₂ = b₄) := fun h ↦ hboth34 ⟨ha₁_34, h⟩
        have ha₂_12 : a₂ = b₁ ∨ a₂ = b₂ := by
          rcases ha₂_all with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr h2
          · exact False.elim (ha₂_not34 (Or.inl h3))
          · exact False.elim (ha₂_not34 (Or.inr h4))
        push Not at ha₁_12
        rcases ha₂_12 with hb₁ | hb₂
        · exact noncomm_of_b1_a2_b3_a1 ha hb₃₄ hb₁.symm
            (Ne.symm ha₁_12.2) (fun h ↦ hb₁₂ (hb₁.symm.trans h.symm))
        · rw [← panInvolution_swap_left a₁ b₁ b₂ a₂ b₃ b₄]
          exact noncomm_of_b1_a2_b3_a1 ha hb₃₄ hb₂.symm
            (Ne.symm ha₁_12.1) (fun h ↦ hb₁₂ (h.trans hb₂))

/-- Suppose `(a₁, b₁), (a₁, b₂), (a₂, b₃), (a₂, b₄)` are four distinct elements in `α²` with
`a₁ ≠ a₂` and `{a₁, a₂} ⊂ {b₁, b₂, b₃, b₄}` (proper subset). Then
`u := ((a₁, b₁), (a₁, b₂)) ((a₂, b₃), (a₂, b₄))` is not stable of rank `1`. -/
theorem not_isStableOfRank_one_of_ssubset {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (ha : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hb₃₄ : b₃ ≠ b₄)
    (hssub : ({a₁, a₂} : Finset α) ⊂ {b₁, b₂, b₃, b₄}) :
    ¬ (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 := by
  rw [isStableOfRank_one_iff_commute_pan]
  intro hcomm
  obtain ⟨w, hw⟩ := exists_vecThree_ne_of_ssubset ha hb₁₂ hb₃₄ hssub
  exact hw (congrArg (fun σ : Equiv.Perm (Fin 3 → α) ↦ σ w) hcomm)

/-- Four-distinct-pairs binder formulation of the proper-subset obstruction: given
`[![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]].Nodup`, `a₁ ≠ a₂`, and
`{a₁, a₂} ⊂ {b₁, b₂, b₃, b₄}`, `panInvolution a₁ b₁ b₂ a₂ b₃ b₄` is not stable of rank `1`. -/
theorem not_isStableOfRank_one_of_nodup_ssubset {a₁ b₁ b₂ a₂ b₃ b₄ : α}
    (hdist : ([![a₁, b₁], ![a₁, b₂], ![a₂, b₃], ![a₂, b₄]] : List (Fin 2 → α)).Nodup)
    (ha : a₁ ≠ a₂)
    (hssub : ({a₁, a₂} : Finset α) ⊂ {b₁, b₂, b₃, b₄}) :
    ¬ (panInvolution a₁ b₁ b₂ a₂ b₃ b₄).IsStableOfRank 1 := by
  rcases nodup_four_pairs_iff.mp ⟨hdist, ha⟩ with ⟨_, hb₁₂, hb₃₄⟩
  exact not_isStableOfRank_one_of_ssubset ha hb₁₂ hb₃₄ hssub

end ObstructionLemmas

end Papers.arxiv_2412_20318
