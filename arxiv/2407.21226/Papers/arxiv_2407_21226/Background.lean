module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Mitsuki Hanada, Max Hlavacek,
John Lentfer, Andrés R. Vindas-Meléndez, and Katie Waddle, "Polyhedral geometry of refined
q,t-Catalan numbers", arXiv:2407.21226 (v1), https://arxiv.org/abs/2407.21226 (Journal of
Combinatorics 17 (2026), no. 2, 179-221). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2407.21226/README.md.
-/

public import PaperLib.Combinatorics.QtCatalan.Defs
public import PaperLib.Combinatorics.QtCatalan.KDyckPath
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Classical and $\vec{k}$-Dyck Path Background and Three-Part Bounce Formula

This module formalizes the Section 2 background results of Beck, Hanada, Hlavacek, Lentfer,
Vindas-Meléndez, and Waddle (`arXiv:2407.21226v1`) under standard Lean axioms:

* **Classical $q,t$-Catalan symmetry and $n = 3$**: `sum_gridDyckPath_area_bounce_symm`
  establishes Corollary 2.4 conditionally on the Garsia–Haglund $q,t$-Catalan polynomial
  symmetry hypothesis for `qtCatalanPoly n`, and `qtCatalan_three_eq` verifies
  $C_3(q, t) = q^3 + q^2 t + q t + q t^2 + t^3$.
* **Forgetful step-refinement map, all-ones classical bridge, and Remark 2.6**:
  `toGridDyckPathOfSum` maps any $\vec{k}$-Dyck path with $\sum_j k_j = n$ to its underlying
  `GridDyckPath n`. Specializing to $\vec{k} = (1, \dots, 1)$ gives the area- and
  bounce-preserving bijection `kDyckPathOnesEquivGridDyckPath`, yielding
  `refinedQtCatalan_ones_eq_qtCatalan` and `refinedQtCatalanPoly_ones_eq_qtCatalanPoly`, while
  `exists_pos_kDyckPath_ne_same_gridDyckPath` formalizes Remark 2.6 and Figure 2.
* **Xin–Zhang three-part bounce formula (Lemma 2.10)**: `bounceThreePart` defines the piecewise
  bounce formula on $(k_1, k_2, r_2, r_3) \in \mathbb{Z}^4$, and `kDyckPath_bounce_threePart_eq`
  proves `(D.bounce : ℤ) = bounceThreePart k₁ k₂ (D.redRank 1) (D.redRank 2)` from
  `KDyckPath.bounce`.

## Main declarations

* `Papers.«arxiv-2407.21226».sum_gridDyckPath_area_bounce_symm`,
  `Papers.«arxiv-2407.21226».qtCatalan_three_eq`: Corollary 2.4 symmetry and $C_3(q, t)$.
* `Papers.«arxiv-2407.21226».toGridDyckPathOfSum`,
  `Papers.«arxiv-2407.21226».exists_pos_kDyckPath_ne_same_gridDyckPath`: unit-step refinement and
  Remark 2.6 non-recoverability.
* `Papers.«arxiv-2407.21226».kDyckPathOnesEquivGridDyckPath`,
  `Papers.«arxiv-2407.21226».area_kDyckPathOnesEquivGridDyckPath`,
  `Papers.«arxiv-2407.21226».bounce_kDyckPathOnesEquivGridDyckPath`,
  `Papers.«arxiv-2407.21226».refinedQtCatalan_ones_eq_qtCatalan`,
  `Papers.«arxiv-2407.21226».refinedQtCatalanPoly_ones_eq_qtCatalanPoly`: all-ones equivalence
  and $q,t$-Catalan bridge.
* `Papers.«arxiv-2407.21226».bounceThreePart`,
  `Papers.«arxiv-2407.21226».kDyckPath_area_threePart_eq`,
  `Papers.«arxiv-2407.21226».kDyckPath_bounce_threePart_eq`: Lemma 2.10 area and bounce.

## Source correspondence

Corresponds to `paper_v1.tex` (`arXiv:2407.21226v1`, Section 2):

* Corollary 2.4 (lines 265–269) — `sum_gridDyckPath_area_bounce_symm`.
* `\label{fig:C_3(q,t)}` (lines 274–371) — `qtCatalan_three_eq`.
* Remark 2.6 & `\label{fig:C_[2,1](q,t)}` (lines 387–390, 480–606) — `toGridDyckPathOfSum`,
  `exists_pos_kDyckPath_ne_same_gridDyckPath`, `refinedQtCatalan_one_two_eq`,
  `refinedQtCatalan_two_one_eq`, `partitionQtCatalan_two_one_eq`.
* All-ones classical recovery (lines 168, 393, 2086) — `kDyckPathOnesEquivGridDyckPath`,
  `area_kDyckPathOnesEquivGridDyckPath`, `bounce_kDyckPathOnesEquivGridDyckPath`,
  `refinedQtCatalan_ones_eq_qtCatalan`, `refinedQtCatalanPoly_ones_eq_qtCatalanPoly`.
* `\label{eq: bounce for k_1,k_2,k_3}` (Lemma 2.10, lines 443–452) — `bounceThreePart`,
  `bounceThreePart_of_le`, `bounceThreePart_of_lt`, `kDyckPath_area_threePart_eq`,
  `kDyckPath_bounce_threePart_eq`.
-/

public section

namespace Papers.arxiv_2407_21226

open Combinatorics

/-! ### 1. Classical $q,t$-Catalan symmetry and $n = 3$ calculation -/

section ClassicalQtCatalan

/-- Explicit evaluation of $C_3(q, t)$ over the five Dyck paths on a $3 \times 3$ grid. -/
theorem qtCatalan_three_eq {R : Type*} [Semiring R] (q t : R) :
    qtCatalan 3 q t = q ^ 3 + q ^ 2 * t + q * t + q * t ^ 2 + t ^ 3 :=
  qtCatalan_three q t

end ClassicalQtCatalan

/-! ### 2. Unit-step refinement, all-ones classical bridge, and segmentation non-recoverability -/

section ClassicalBridge

private lemma count_D_replicate_U : ∀ n : ℕ, (List.replicate n DyckStep.U).count DyckStep.D = 0
  | 0 => rfl
  | n + 1 => count_D_replicate_U n

private lemma count_U_replicate_D : ∀ n : ℕ, (List.replicate n DyckStep.D).count DyckStep.U = 0
  | 0 => rfl
  | n + 1 => count_U_replicate_D n

private def kDyckWordPrefix {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    ∀ r : ℕ, r ≤ m → List DyckStep
  | 0, _ => []
  | r + 1, hr =>
      kDyckWordPrefix D r (Nat.le_of_lt hr) ++
        List.replicate (k ⟨r, hr⟩) DyckStep.U ++ List.replicate (D.eastRun ⟨r, hr⟩) DyckStep.D

private lemma filter_val_lt_succ {m r : ℕ} (hr : r < m) :
    Finset.univ.filter (fun c : Fin m ↦ c.1 < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun c : Fin m ↦ c.1 < r)) := by
  ext ⟨c, hc⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega

private lemma kDyckWordPrefix_counts {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    ∀ (r : ℕ) (hr : r ≤ m),
      (kDyckWordPrefix D r hr).count DyckStep.D =
        (∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c.1 < r), D.eastRun c) ∧
      (kDyckWordPrefix D r hr).count DyckStep.U =
        (∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c.1 < r), k c) ∧
      (kDyckWordPrefix D r hr).length =
        (∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c.1 < r), k c) +
          (∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c.1 < r), D.eastRun c)
  | 0, _ => by simp [kDyckWordPrefix]
  | r + 1, hr => by
      obtain ⟨hcD, hcU, hlen⟩ := kDyckWordPrefix_counts D r (Nat.le_of_lt hr)
      have hmem : (⟨r, hr⟩ : Fin m) ∉ Finset.univ.filter (fun c : Fin m ↦ c.1 < r) := by simp
      simp only [kDyckWordPrefix, List.count_append, List.length_append, List.length_replicate,
        hcD, hcU, hlen, filter_val_lt_succ hr, Finset.sum_insert hmem,
        count_D_replicate_U, count_U_replicate_D, List.count_replicate_self]
      exact ⟨by omega, by omega, by omega⟩

private lemma kDyckWordPrefix_balanced {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    ∀ (r : ℕ) (hr : r ≤ m) (i : ℕ),
      ((kDyckWordPrefix D r hr).take i).count DyckStep.D ≤
        ((kDyckWordPrefix D r hr).take i).count DyckStep.U
  | 0, _, _ => by simp [kDyckWordPrefix]
  | r + 1, hr, i => by
      let j : Fin m := ⟨r, hr⟩
      let A := kDyckWordPrefix D r (Nat.le_of_lt hr)
      let B := List.replicate (k j) DyckStep.U
      let C := List.replicate (D.eastRun j) DyckStep.D
      change (((A ++ B) ++ C).take i).count DyckStep.D ≤ (((A ++ B) ++ C).take i).count DyckStep.U
      obtain ⟨hcD, hcU, _⟩ := kDyckWordPrefix_counts D r (Nat.le_of_lt hr)
      have hfilt : Finset.univ.filter (fun c : Fin m ↦ c.1 < r) =
          Finset.univ.filter (· < j) := rfl
      have hAD : A.count DyckStep.D = D.startX j := by rw [hcD, hfilt, D.startX_def]
      have hAU : A.count DyckStep.U = KDyckPath.startY k j := by
        rw [hcU, hfilt, KDyckPath.startY_def]
      by_cases hi1 : i ≤ A.length
      · rw [List.append_assoc, List.take_append_of_le_length hi1]
        exact kDyckWordPrefix_balanced D r (Nat.le_of_lt hr) i
      · by_cases hi2 : i ≤ (A ++ B).length
        · rw [List.take_append_of_le_length hi2, List.take_append,
            List.take_of_length_le (Nat.le_of_not_ge hi1), List.count_append, List.count_append,
            hAD, hAU]
          have hBD : (B.take (i - A.length)).count DyckStep.D = 0 := by
            dsimp only [B]; rw [List.take_replicate, count_D_replicate_U]
          have := D.startX_le_startY j; omega
        · rw [List.take_append, List.take_of_length_le (Nat.le_of_not_ge hi2),
            List.count_append, List.count_append, List.count_append, List.count_append, hAD, hAU]
          have hBD : B.count DyckStep.D = 0 := count_D_replicate_U (k j)
          have hBU : B.count DyckStep.U = k j := List.count_replicate_self
          have hCD : (C.take (i - (A ++ B).length)).count DyckStep.D ≤ D.eastRun j := by
            dsimp only [C]; rw [List.take_replicate, List.count_replicate_self]
            exact min_le_right _ _
          have := D.startX_add_eastRun_le_startY_add j; omega

/-- Forgetful unit-step refinement sending any `D : KDyckPath k` with `∑ j, k j = n` to its
underlying `GridDyckPath n` by expanding each north step of length `k j` into `k j` consecutive
unit north steps `(0, 1)` followed by `D.eastRun j` unit east steps `(1, 0)`. -/
def toGridDyckPathOfSum {m n : ℕ} {k : Fin m → ℕ} (D : KDyckPath k)
    (hk : ∑ j : Fin m, k j = n) : GridDyckPath n :=
  (GridDyckPath.equivDyckWord n).symm
    ⟨{ toList := kDyckWordPrefix D m le_rfl
       count_U_eq_count_D := by
         obtain ⟨hcD, hcU, _⟩ := kDyckWordPrefix_counts D m le_rfl
         have huniv : Finset.univ.filter (fun c : Fin m ↦ c.1 < m) = Finset.univ := by ext c; simp
         rw [hcD, hcU, huniv, D.sum_eastRun]
       count_D_le_count_U := kDyckWordPrefix_balanced D m le_rfl },
     by
       change (kDyckWordPrefix D m le_rfl).count DyckStep.U = n
       obtain ⟨_, hcU, _⟩ := kDyckWordPrefix_counts D m le_rfl
       have huniv : Finset.univ.filter (fun c : Fin m ↦ c.1 < m) = Finset.univ := by ext c; simp
       rw [hcU, huniv, hk]⟩

/-- Definitional unfolding of `toGridDyckPathOfSum` via `GridDyckPath.equivDyckWord`. -/
theorem toList_equivDyckWord_toGridDyckPathOfSum {m n : ℕ} {k : Fin m → ℕ} (D : KDyckPath k)
    (hk : ∑ j : Fin m, k j = n) :
    ((GridDyckPath.equivDyckWord n (toGridDyckPathOfSum D hk)).1).toList =
      (List.finRange m).flatMap fun j ↦
        List.replicate (k j) DyckStep.U ++ List.replicate (D.eastRun j) DyckStep.D := by
  have haux : ∀ (r : ℕ) (hr : r ≤ m),
      kDyckWordPrefix D r hr =
        ((List.finRange m).take r).flatMap fun j ↦
          List.replicate (k j) DyckStep.U ++ List.replicate (D.eastRun j) DyckStep.D := by
    intro r
    induction r with
    | zero => intro _; simp [kDyckWordPrefix]
    | succ r ih =>
      intro hr
      have hr_lt : r < m := hr
      have hlen : r < (List.finRange m).length := by rw [List.length_finRange]; exact hr_lt
      rw [kDyckWordPrefix, ih (Nat.le_of_lt hr_lt), List.take_succ_eq_append_getElem hlen,
        List.flatMap_append, show (List.finRange m)[r]'hlen = ⟨r, hr_lt⟩ by simp]
      simp [List.append_assoc]
  rw [toGridDyckPathOfSum, Equiv.apply_symm_apply]
  dsimp only
  rw [haux m le_rfl, show (List.finRange m).take m = List.finRange m by simp]

/-- Step-segmentation non-recoverability: there exist two positive 2-part step vectors `k₁ ≠ k₂`
summing to `3` (`![1, 2]` and `![2, 1]`) and paths `D₁ : KDyckPath k₁`, `D₂ : KDyckPath k₂` whose
refined areas differ (`D₁.area = 1 ≠ 2 = D₂.area`), yet whose underlying `GridDyckPath 3` images
coincide. -/
theorem exists_pos_kDyckPath_ne_same_gridDyckPath :
    ∃ (k₁ k₂ : Fin 2 → ℕ) (hk₁ : ∑ j, k₁ j = 3) (hk₂ : ∑ j, k₂ j = 3)
      (D₁ : KDyckPath k₁) (D₂ : KDyckPath k₂),
      (∀ j, 0 < k₁ j) ∧ (∀ j, 0 < k₂ j) ∧ k₁ ≠ k₂ ∧ D₁.area ≠ D₂.area ∧
        toGridDyckPathOfSum D₁ hk₁ = toGridDyckPathOfSum D₂ hk₂ := by
  let D₁ : KDyckPath ![1, 2] := KDyckPath.ofRedRank ![1, 2] ![0, 1] (by decide)
  let D₂ : KDyckPath ![2, 1] := KDyckPath.ofRedRank ![2, 1] ![0, 2] (by decide)
  refine ⟨![1, 2], ![2, 1], by decide, by decide, D₁, D₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> decide
  · intro j; fin_cases j <;> decide
  · intro h; have := congrFun h 0; norm_num at this
  · have ha₁ : D₁.area = 1 := by
      dsimp only [D₁]; rw [KDyckPath.area_def, KDyckPath.redRank_ofRedRank]; decide
    have ha₂ : D₂.area = 2 := by
      dsimp only [D₂]; rw [KDyckPath.area_def, KDyckPath.redRank_ofRedRank]; decide
    omega
  · apply (GridDyckPath.equivDyckWord 3).injective
    apply Subtype.ext; apply DyckWord.ext
    rw [toList_equivDyckWord_toGridDyckPathOfSum, toList_equivDyckWord_toGridDyckPathOfSum]
    dsimp only [D₁, D₂]; decide

/-- Refined $q,t$-Catalan evaluation $C_{(1, 2)}(q, t) = q + t$. -/
theorem refinedQtCatalan_one_two_eq {R : Type*} [Semiring R] (q t : R) :
    refinedQtCatalan ![1, 2] q t = q + t :=
  refinedQtCatalan_pair_one_two q t

/-- Refined $q,t$-Catalan evaluation $C_{(2, 1)}(q, t) = q^2 + q t + t^2$. -/
theorem refinedQtCatalan_two_one_eq {R : Type*} [Semiring R] (q t : R) :
    refinedQtCatalan ![2, 1] q t = q ^ 2 + q * t + t ^ 2 :=
  refinedQtCatalan_pair_two_one q t

/-- Partition $q,t$-Catalan evaluation $C_{\lambda = (2, 1)}(q, t) = q^2 + q t + t^2 + q + t$. -/
theorem partitionQtCatalan_two_one_eq {R : Type*} [Semiring R] (q t : R) :
    partitionQtCatalan [2, 1] q t = q ^ 2 + q * t + t ^ 2 + q + t :=
  partitionQtCatalan_two_one q t

private lemma kDyckWordPrefix_isPrefix {m : ℕ} {k : Fin m → ℕ} (D : KDyckPath k) :
    ∀ {r s : ℕ} (hr : r ≤ s) (hs : s ≤ m),
      (kDyckWordPrefix D r (hr.trans hs)).IsPrefix (kDyckWordPrefix D s hs)
  | r, 0, hr, _ => by obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; exact List.prefix_rfl
  | r, s + 1, hr, hs => by
      rcases Nat.of_le_succ hr with hle | rfl
      · exact (kDyckWordPrefix_isPrefix D hle (Nat.le_of_lt hs)).trans
          (by simp [kDyckWordPrefix, List.append_assoc])
      · exact List.prefix_rfl

private lemma step_north_vs_east_absurd {n : ℕ} {A B : GridDyckPath n} (h : A.northX = B.northX)
    (i : Fin (2 * n)) (hpt : A.pts i.castSucc = B.pts i.castSucc)
    (hNA : A.pts i.succ - A.pts i.castSucc = (0, 1))
    (hEB : B.pts i.succ - B.pts i.castSucc = (1, 0)) : False := by
  have hy_nonneg := A.snd_pts_nonneg i.castSucc
  have hy_succ := A.snd_pts_le i.succ
  have h2 := congrArg Prod.snd hNA; simp only [Prod.snd_sub] at h2
  let y : Fin n := ⟨(A.pts i.castSucc).2.toNat, by omega⟩
  have hx_nonneg := A.fst_pts_nonneg i.castSucc
  let x : ℕ := (A.pts i.castSucc).1.toNat
  have hptsA : A.pts i.castSucc = ((x : ℤ), (y.1 : ℤ)) :=
    Prod.ext (by dsimp [x]; omega) (by dsimp [y]; omega)
  have hnxB : B.northX y = x := h ▸ (A.northX_eq_iff y x).mpr ⟨i, hNA, hptsA⟩
  obtain ⟨j, hNB, hptsj⟩ := (B.northX_eq_iff y x).mp hnxB
  have hsum_i := B.fst_add_snd_pts i.castSucc
  have hsum_j := B.fst_add_snd_pts j.castSucc
  rw [← hpt, hptsA] at hsum_i; rw [hptsj] at hsum_j
  have hij : j = i := Fin.ext (by dsimp only [Fin.val_castSucc] at hsum_i hsum_j; omega)
  rw [hij, hEB] at hNB; exact absurd hNB (by decide)

private lemma gridDyckPath_ext_northX {n : ℕ} {G₁ G₂ : GridDyckPath n}
    (h : G₁.northX = G₂.northX) : G₁ = G₂ := by
  ext i : 2
  induction i using Fin.induction with
  | zero => rw [G₁.pts_zero, G₂.pts_zero]
  | succ i ih =>
      rcases G₁.step_mem i with hN₁ | hE₁ <;> rcases G₂.step_mem i with hN₂ | hE₂
      · have h1 := congrArg Prod.fst hN₁; have h2 := congrArg Prod.snd hN₁
        have k1 := congrArg Prod.fst hN₂; have k2 := congrArg Prod.snd hN₂
        simp only [Prod.fst_sub, Prod.snd_sub, ih] at h1 h2 k1 k2
        exact Prod.ext (by omega) (by omega)
      · exact False.elim (step_north_vs_east_absurd h i ih hN₁ hE₂)
      · exact False.elim (step_north_vs_east_absurd h.symm i ih.symm hN₂ hE₁)
      · have h1 := congrArg Prod.fst hE₁; have h2 := congrArg Prod.snd hE₁
        have k1 := congrArg Prod.fst hE₂; have k2 := congrArg Prod.snd hE₂
        simp only [Prod.fst_sub, Prod.snd_sub, ih] at h1 h2 k1 k2
        exact Prod.ext (by omega) (by omega)

private lemma card_filter_val_lt {n b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun u : Fin n ↦ u.1 < b)).card = b := by
  have hmap : Finset.univ.filter (fun u : Fin n ↦ u.1 < b) =
      (Finset.range b).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hb⟩,
         fun x₁ x₂ hx ↦ Subtype.ext (Fin.mk.inj hx)⟩ := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨u, h, rfl⟩, fun ⟨v, hv, hvu⟩ ↦ hvu ▸ hv⟩
  rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma startY_ones (n : ℕ) (y : Fin n) : KDyckPath.startY (fun _ : Fin n ↦ 1) y = y.1 := by
  rw [KDyckPath.startY_def]; simpa using card_filter_val_lt (Nat.le_of_lt y.2)

private def toGridDyckPathOnes {n : ℕ} (D : KDyckPath (fun _ : Fin n ↦ 1)) : GridDyckPath n :=
  toGridDyckPathOfSum D (by simp)

private lemma northX_toGridDyckPathOnes {n : ℕ} (D : KDyckPath (fun _ : Fin n ↦ 1)) (y : Fin n) :
    (toGridDyckPathOnes D).northX y = D.startX y := by
  let G := toGridDyckPathOnes D
  let W := kDyckWordPrefix D n le_rfl
  let A := kDyckWordPrefix D y.1 (Nat.le_of_lt y.2)
  obtain ⟨hcD, hcU, hlenA⟩ := kDyckWordPrefix_counts D y.1 (Nat.le_of_lt y.2)
  have hfilt : Finset.univ.filter (fun c : Fin n ↦ c.1 < y.1) =
      Finset.univ.filter (· < y) := rfl
  have hAD : A.count DyckStep.D = D.startX y := by rw [hcD, hfilt, D.startX_def]
  have hAU : A.count DyckStep.U = y.1 := by
    rw [hcU, hfilt, ← KDyckPath.startY_def, startY_ones]
  have hlen_eq : A.length = y.1 + D.startX y := by rw [hlenA, ← hcD, ← hcU, hAD, hAU]
  have hx_le : D.startX y ≤ y.1 := by have h := D.startX_le_startY y; rwa [startY_ones] at h
  let idx : Fin (2 * n) := ⟨A.length, by have := y.2; omega⟩
  have hpref1 : (A ++ [DyckStep.U]).IsPrefix (kDyckWordPrefix D (y.1 + 1) y.2) := by
    change (A ++ List.replicate 1 DyckStep.U).IsPrefix
      (A ++ List.replicate 1 DyckStep.U ++ List.replicate (D.eastRun y) DyckStep.D)
    exact List.prefix_append _ _
  have hprefW : (A ++ [DyckStep.U]).IsPrefix W :=
    hpref1.trans (kDyckWordPrefix_isPrefix D y.2 le_rfl)
  have hprefA : A.IsPrefix W := (List.prefix_append A [DyckStep.U]).trans hprefW
  have htake0 : W.take idx.1 = A := by
    obtain ⟨tl, htl⟩ := hprefA; dsimp only [idx]; rw [← htl, List.take_left]
  have htake1 : W.take (idx.1 + 1) = A ++ [DyckStep.U] := by
    obtain ⟨tl, htl⟩ := hprefW
    rw [show idx.1 + 1 = (A ++ [DyckStep.U]).length by simp [idx], ← htl, List.take_left]
  have hpts0 : G.pts idx.castSucc = ((D.startX y : ℤ), (y.1 : ℤ)) := by
    change (((W.take idx.1).count DyckStep.D : ℤ), ((W.take idx.1).count DyckStep.U : ℤ)) = _
    rw [htake0, hAD, hAU]
  have hpts1 : G.pts idx.succ = ((D.startX y : ℤ), (y.1 + 1 : ℤ)) := by
    change (((W.take (idx.1 + 1)).count DyckStep.D : ℤ),
      ((W.take (idx.1 + 1)).count DyckStep.U : ℤ)) = _
    rw [htake1, List.count_append, List.count_append, hAD, hAU]; simp
  have hstep : G.pts idx.succ - G.pts idx.castSucc = (0, 1) := by
    rw [hpts0, hpts1]; apply Prod.ext <;> simp
  exact (G.northX_eq_iff y (D.startX y)).mpr ⟨idx, hstep, hpts0⟩

private lemma isRedRankSeq_of_gridDyckPath {n : ℕ} (G : GridDyckPath n) :
    IsRedRankSeq (fun _ : Fin n ↦ 1) (fun y : Fin n ↦ y.1 - G.northX y) := by
  rw [isRedRankSeq_iff]
  refine ⟨fun hn ↦ by simp [G.northX_zero hn], fun j hj ↦ ?_⟩
  have hmono : G.northX ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ G.northX ⟨j + 1, hj⟩ :=
    G.monotone_northX (Fin.mk_le_mk.mpr (Nat.le_succ j))
  have hle := G.northX_le ⟨j, Nat.lt_of_succ_lt hj⟩
  dsimp only; omega

/-- Explicit equivalence `KDyckPath (fun _ : Fin n ↦ 1) ≃ GridDyckPath n` identifying
$(1, \dots, 1)$-Dyck paths with classical grid Dyck paths of semilength `n`. -/
def kDyckPathOnesEquivGridDyckPath (n : ℕ) :
    KDyckPath (fun _ : Fin n ↦ 1) ≃ GridDyckPath n where
  toFun := toGridDyckPathOnes
  invFun G := KDyckPath.ofRedRank (fun _ : Fin n ↦ 1)
    (fun y ↦ y.1 - G.northX y) (isRedRankSeq_of_gridDyckPath G)
  left_inv D := by
    have hrr : (fun y : Fin n ↦ y.1 - (toGridDyckPathOnes D).northX y) = D.redRank := by
      ext y; rw [northX_toGridDyckPathOnes D y, D.redRank_def, startY_ones]
    dsimp only
    have hcongr :
        KDyckPath.ofRedRank (fun _ : Fin n ↦ 1)
          (fun y ↦ y.1 - (toGridDyckPathOnes D).northX y)
          (isRedRankSeq_of_gridDyckPath (toGridDyckPathOnes D)) =
        KDyckPath.ofRedRank (fun _ : Fin n ↦ 1) D.redRank D.isRedRankSeq_redRank := by congr 1
    rw [hcongr, D.ofRedRank_redRank]
  right_inv G := by
    apply gridDyckPath_ext_northX; ext y
    let D := KDyckPath.ofRedRank (fun _ : Fin n ↦ 1)
      (fun z ↦ z.1 - G.northX z) (isRedRankSeq_of_gridDyckPath G)
    change (toGridDyckPathOnes D).northX y = G.northX y
    rw [northX_toGridDyckPathOnes D y]
    have hadd := D.startX_add_redRank y
    rw [startY_ones, KDyckPath.redRank_ofRedRank] at hadd
    have := G.northX_le y; omega

/-- North-step abscissa identity `(kDyckPathOnesEquivGridDyckPath n D).northX y = D.startX y`. -/
@[simp, grind =]
theorem northX_kDyckPathOnesEquivGridDyckPath {n : ℕ} (D : KDyckPath (fun _ : Fin n ↦ 1))
    (y : Fin n) :
    (kDyckPathOnesEquivGridDyckPath n D).northX y = D.startX y :=
  northX_toGridDyckPathOnes D y

/-- `kDyckPathOnesEquivGridDyckPath` preserves the `area` statistic. -/
@[simp, grind =]
theorem area_kDyckPathOnesEquivGridDyckPath {n : ℕ} (D : KDyckPath (fun _ : Fin n ↦ 1)) :
    (kDyckPathOnesEquivGridDyckPath n D).area = D.area := by
  rw [(kDyckPathOnesEquivGridDyckPath n D).area_eq_sum_rank, D.area_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [northX_kDyckPathOnesEquivGridDyckPath, D.redRank_def, startY_ones]

private lemma exists_bounceInterval {l : List ℕ} (hne : l ≠ []) (hhead : l.head hne = 0)
    (hpair : l.Pairwise (· < ·)) {y : ℕ} (hy : y < l.getLast hne) :
    ∃ i : ℕ, ∃ hi : i + 1 < l.length, l[i]'(Nat.lt_of_succ_lt hi) ≤ y ∧ y < l[i + 1]'hi := by
  have haux : ∀ (a : ℕ) (rs : List ℕ) (ha_ne : a :: rs ≠ []),
      (a :: rs).Pairwise (· < ·) → a ≤ y → y < (a :: rs).getLast ha_ne →
      ∃ i : ℕ, ∃ hi : i + 1 < (a :: rs).length,
        (a :: rs)[i]'(Nat.lt_of_succ_lt hi) ≤ y ∧ y < (a :: rs)[i + 1]'hi := by
    intro a rs
    induction rs generalizing a with
    | nil => intro ha_ne _ hale hylt; simp only [List.getLast_singleton] at hylt; omega
    | cons b tl ih =>
        intro ha_ne hp hale hylt
        by_cases hyb : y < b
        · exact ⟨0, by simp, hale, hyb⟩
        · obtain ⟨i, hi, h1, h2⟩ := ih b (List.cons_ne_nil b tl)
            (List.pairwise_cons.mp hp).2 (by omega) (by simpa using hylt)
          exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons a rs => simp only [List.head_cons] at hhead; exact haux a rs hne hpair (by omega) hy

private lemma bounceInterval_unique {l : List ℕ} (hpair : l.Pairwise (· < ·)) {y i j : ℕ}
    (hi : i + 1 < l.length) (hj : j + 1 < l.length)
    (hi1 : l[i]'(Nat.lt_of_succ_lt hi) ≤ y) (hi2 : y < l[i + 1]'hi)
    (hj1 : l[j]'(Nat.lt_of_succ_lt hj) ≤ y) (hj2 : y < l[j + 1]'hj) : i = j := by
  have hmono : ∀ {a b : ℕ} (ha : a < l.length) (hb : b < l.length),
      a ≤ b → l[a]'ha ≤ l[b]'hb := fun ha hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hpair _ _ ha hb hlt)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := hmono hi (Nat.lt_of_succ_lt hj) hlt; omega
  · rfl
  · have := hmono hj (Nat.lt_of_succ_lt hi) hgt; omega

private lemma rankTableauTop_eq_bounceIdx_of_northX_eq {n : ℕ}
    (D : KDyckPath (fun _ : Fin n ↦ 1)) (G : GridDyckPath n)
    (hnx : ∀ z : Fin n, G.northX z = D.startX z) :
    ∀ (y : ℕ) (hy : y < n) (i : ℕ) (hi : i + 1 < G.bouncePoints.length),
      G.bouncePoints[i]'(Nat.lt_of_succ_lt hi) ≤ y →
      y < G.bouncePoints[i + 1]'hi → D.rankTableauTop ⟨y, hy⟩ = i := by
  intro y
  refine Nat.strongRecOn y fun y ih hy i hi hlo hhi ↦ ?_
  rcases y with _ | y'
  · have hi0 : i = 0 := by
      by_contra hne0
      have h0lt : 0 < i := Nat.pos_of_ne_zero hne0
      have h0len : 0 < G.bouncePoints.length := Nat.lt_trans h0lt (Nat.lt_of_succ_lt hi)
      have hhead : G.bouncePoints[0]'h0len = 0 := by
        rw [← List.head_eq_getElem_zero G.bouncePoints_ne_nil]; exact G.head_bouncePoints
      have := List.pairwise_iff_getElem.mp G.pairwise_lt_bouncePoints 0 i
        h0len (Nat.lt_of_succ_lt hi) h0lt
      omega
    subst hi0; exact D.rankTableauTop_zero hy
  · obtain ⟨j, hj, hj_lo, hj_hi⟩ :=
      exists_bounceInterval G.bouncePoints_ne_nil G.head_bouncePoints
        G.pairwise_lt_bouncePoints (y := y') (by rw [G.getLast_bouncePoints]; omega)
    have htop_prev : D.rankTableauTop ⟨y', Nat.lt_of_succ_lt hy⟩ = j :=
      ih y' (Nat.lt_succ_self y') (Nat.lt_of_succ_lt hy) j hj hj_lo hj_hi
    have hsum_j :
        (∑ u ∈ Finset.univ.filter (· < (⟨y' + 1, hy⟩ : Fin n)),
          min (j - D.rankTableauTop u) 1) = G.bouncePoints[j]'(Nat.lt_of_succ_lt hj) := by
      have hcongr :
          (∑ u ∈ Finset.univ.filter (· < (⟨y' + 1, hy⟩ : Fin n)),
            min (j - D.rankTableauTop u) 1) =
          ∑ u ∈ Finset.univ.filter (· < (⟨y' + 1, hy⟩ : Fin n)),
            if u.1 < G.bouncePoints[j]'(Nat.lt_of_succ_lt hj) then 1 else 0 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hu
        split_ifs with hub
        · obtain ⟨r, hr, hr_lo, hr_hi⟩ :=
            exists_bounceInterval G.bouncePoints_ne_nil G.head_bouncePoints
              G.pairwise_lt_bouncePoints (y := u.1) (by rw [G.getLast_bouncePoints]; omega)
          have htop_u : D.rankTableauTop u = r := ih u.1 hu u.2 r hr hr_lo hr_hi
          have hrj : r < j := by
            by_contra! hge
            have hle_bp : G.bouncePoints[j]'(Nat.lt_of_succ_lt hj) ≤
                G.bouncePoints[r]'(Nat.lt_of_succ_lt hr) := by
              rcases eq_or_lt_of_le hge with rfl | hgt
              · exact le_rfl
              · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp G.pairwise_lt_bouncePoints j r
                  (Nat.lt_of_succ_lt hj) (Nat.lt_of_succ_lt hr) hgt)
            omega
          rw [htop_u]; omega
        · have htop_u : D.rankTableauTop u = j := by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with heq | hlt
            · rw [show u = ⟨y', Nat.lt_of_succ_lt hy⟩ from Fin.ext heq, htop_prev]
            · exact ih u.1 hu u.2 j hj (Nat.le_of_not_lt hub) (hlt.trans hj_hi)
          rw [htop_u]; simp
      rw [hcongr, Finset.sum_boole, Nat.cast_id]
      have hfeq :
          (Finset.univ.filter (· < (⟨y' + 1, hy⟩ : Fin n))).filter
              (fun u : Fin n ↦ u.1 < G.bouncePoints[j]'(Nat.lt_of_succ_lt hj)) =
            Finset.univ.filter
              (fun u : Fin n ↦ u.1 < G.bouncePoints[j]'(Nat.lt_of_succ_lt hj)) := by
        ext ⟨u, hu⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
      rw [hfeq]; exact card_filter_val_lt (by omega)
    obtain ⟨hlt_bpj, heast⟩ := G.bouncePoints_succ_eq_eastY j hj
    have hreach_iff :
        D.startX ⟨y' + 1, hy⟩ ≤ G.bouncePoints[j]'(Nat.lt_of_succ_lt hj) ↔
          y' + 1 < G.bouncePoints[j + 1]'hj := by
      rw [← hnx ⟨y' + 1, hy⟩]
      change G.northX ⟨y' + 1, hy⟩ ≤
          (⟨G.bouncePoints[j]'(Nat.lt_of_succ_lt hj), hlt_bpj⟩ : Fin n).1 ↔
        (⟨y' + 1, hy⟩ : Fin n).1 < G.bouncePoints[j + 1]'hj
      rw [G.northX_le_iff_lt_eastY, ← heast]
    by_cases hlt_next : y' + 1 < G.bouncePoints[j + 1]'hj
    · have hij :=
        bounceInterval_unique G.pairwise_lt_bouncePoints hi hj hlo hhi (by omega) hlt_next
      subst hij
      rw [D.rankTableauTop_succ_eq_iff hy i, htop_prev, hsum_j]
      exact ⟨le_rfl, hreach_iff.mpr hlt_next, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
    · have heq_next : y' + 1 = G.bouncePoints[j + 1]'hj := by omega
      have hij : i = j + 1 := by
        have hlt_ij : j < i := by
          by_contra! hle_ij
          have hbp_le : G.bouncePoints[i + 1]'hi ≤ G.bouncePoints[j + 1]'hj := by
            rcases eq_or_lt_of_le hle_ij with rfl | hlt'
            · exact le_rfl
            · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp G.pairwise_lt_bouncePoints
                (i + 1) (j + 1) hi hj (Nat.succ_lt_succ hlt'))
          omega
        by_contra hne
        have := List.pairwise_iff_getElem.mp G.pairwise_lt_bouncePoints
          (j + 1) i hj (Nat.lt_of_succ_lt hi) (by omega)
        omega
      subst hij
      rw [D.rankTableauTop_succ_eq_iff hy (j + 1), htop_prev]
      refine ⟨Nat.le_succ j, ?_, fun _ ↦ ?_⟩
      · have hones :
            (∑ u ∈ Finset.univ.filter (· < (⟨y' + 1, hy⟩ : Fin n)),
              min (j + 1 - D.rankTableauTop u) 1) =
            ∑ _ ∈ Finset.univ.filter (· < (⟨y' + 1, hy⟩ : Fin n)), 1 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hu
          have hle_u : D.rankTableauTop u ≤ j :=
            htop_prev ▸ D.rankTableauTop_mono (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hu))
          omega
        rw [hones, ← KDyckPath.startY_def (fun _ : Fin n ↦ 1)]
        exact D.startX_le_startY ⟨y' + 1, hy⟩
      · simp only [Nat.add_sub_cancel]; rw [hsum_j]
        exact Nat.lt_of_not_ge (mt hreach_iff.mp hlt_next)

private lemma bounce_eq_of_northX_eq {n : ℕ} (D : KDyckPath (fun _ : Fin n ↦ 1))
    (G : GridDyckPath n) (hnx : ∀ z : Fin n, G.northX z = D.startX z) :
    G.bounce = D.bounce := by
  let f : ℕ → ℕ := fun y ↦ if hy : y < n then D.rankTableauTop ⟨y, hy⟩ else 0
  have hsum_step : ∀ (k : ℕ) (hk : k < G.bouncePoints.length),
      (∑ y ∈ Finset.range (G.bouncePoints[k]'hk), f y) =
        ∑ i : Fin k,
          i.1 * (G.bouncePoints[i.1 + 1]'(by have := i.2; omega) -
            G.bouncePoints[i.1]'(i.2.trans hk)) := by
    intro k
    induction k with
    | zero =>
        intro hk
        have h0 : G.bouncePoints[0]'hk = 0 := by
          rw [← List.head_eq_getElem_zero G.bouncePoints_ne_nil]; exact G.head_bouncePoints
        simp [h0]
    | succ k ih =>
        intro hk
        have hlt_bp := List.pairwise_iff_getElem.mp G.pairwise_lt_bouncePoints k (k + 1)
          (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
        have hbp_le_n := G.le_of_mem_bouncePoints (List.getElem_mem hk)
        have hsplit : G.bouncePoints[k + 1]'hk =
            G.bouncePoints[k]'(Nat.lt_of_succ_lt hk) +
              (G.bouncePoints[k + 1]'hk - G.bouncePoints[k]'(Nat.lt_of_succ_lt hk)) := by omega
        rw [hsplit, Finset.sum_range_add, ih (Nat.lt_of_succ_lt hk), Fin.sum_univ_castSucc]
        congr 1
        have hconst :
            (∑ d ∈ Finset.range
                (G.bouncePoints[k + 1]'hk - G.bouncePoints[k]'(Nat.lt_of_succ_lt hk)),
              f (G.bouncePoints[k]'(Nat.lt_of_succ_lt hk) + d)) =
            ∑ _ ∈ Finset.range
                (G.bouncePoints[k + 1]'hk - G.bouncePoints[k]'(Nat.lt_of_succ_lt hk)), k := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [Finset.mem_range] at hd
          have hy_lt : G.bouncePoints[k]'(Nat.lt_of_succ_lt hk) + d < n := by omega
          simp only [f, hy_lt, ↓reduceDIte]
          exact rankTableauTop_eq_bounceIdx_of_northX_eq D G hnx _ hy_lt k hk
            (Nat.le_add_right _ _) (by omega)
        rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]; rfl
  have hpos_len : 0 < G.bouncePoints.length := List.length_pos_iff.mpr G.bouncePoints_ne_nil
  have hlast_idx : G.bouncePoints.length - 1 < G.bouncePoints.length :=
    Nat.sub_lt hpos_len Nat.one_pos
  have hlast_eq : G.bouncePoints[G.bouncePoints.length - 1]'hlast_idx = n := by
    rw [← List.getLast_eq_getElem G.bouncePoints_ne_nil]; exact G.getLast_bouncePoints
  have hstep_last := hsum_step (G.bouncePoints.length - 1) hlast_idx
  rw [hlast_eq] at hstep_last
  have hfin_sum : (∑ y : Fin n, D.rankTableauTop y) = ∑ y ∈ Finset.range n, f y := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; simp only [f, y.2, ↓reduceDIte]
  rw [G.bounce_eq_sum_idx_mul_sub, D.bounce_eq_sum_rankTableauTop, hfin_sum, hstep_last]

/-- `kDyckPathOnesEquivGridDyckPath` preserves `bounce`, showing that Xin and Zhang's rank-tableau
bounce algorithm recovers Haglund's diagonal bounce path when $\vec{k} = (1, \dots, 1)$. -/
@[simp, grind =]
theorem bounce_kDyckPathOnesEquivGridDyckPath {n : ℕ} (D : KDyckPath (fun _ : Fin n ↦ 1)) :
    (kDyckPathOnesEquivGridDyckPath n D).bounce = D.bounce :=
  bounce_eq_of_northX_eq D (kDyckPathOnesEquivGridDyckPath n D)
    (northX_kDyckPathOnesEquivGridDyckPath D)

/-- For $\vec{k} = (1, \dots, 1) \in \mathbb{N}^n$, Xin and Zhang's refined $q,t$-Catalan
polynomial $C_{(1, \dots, 1)}(q, t)$ equals the classical $q,t$-Catalan number $C_n(q, t)$ over
any semiring `R`. -/
@[simp, grind =]
theorem refinedQtCatalan_ones_eq_qtCatalan {R : Type*} [Semiring R] (n : ℕ) (q t : R) :
    refinedQtCatalan (fun _ : Fin n ↦ 1) q t = qtCatalan n q t := by
  rw [refinedQtCatalan_def, qtCatalan_def,
    ← Equiv.sum_comp (kDyckPathOnesEquivGridDyckPath n)
      (fun G : GridDyckPath n ↦ q ^ G.area * t ^ G.bounce)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [area_kDyckPathOnesEquivGridDyckPath, bounce_kDyckPathOnesEquivGridDyckPath]

/-- Formal-polynomial counterpart of `refinedQtCatalan_ones_eq_qtCatalan`: casting coefficients
from `ℕ` to `ℤ` maps `refinedQtCatalanPoly (fun _ : Fin n ↦ 1)` to `qtCatalanPoly n`. -/
theorem refinedQtCatalanPoly_ones_eq_qtCatalanPoly (n : ℕ) :
    MvPolynomial.map (Nat.castRingHom ℤ) (refinedQtCatalanPoly (fun _ : Fin n ↦ 1)) =
      qtCatalanPoly n := by
  rw [refinedQtCatalanPoly_def, refinedQtCatalan_def, map_sum]
  have hmap :
      (∑ D : KDyckPath (fun _ : Fin n ↦ 1),
        MvPolynomial.map (Nat.castRingHom ℤ)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) ^ D.area *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ^ D.bounce)) =
      refinedQtCatalan (fun _ : Fin n ↦ 1)
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) := by
    rw [refinedQtCatalan_def]
    refine Finset.sum_congr rfl fun _ _ ↦ by simp [MvPolynomial.map_X]
  rw [hmap, refinedQtCatalan_ones_eq_qtCatalan, qtCatalanPoly_def]

/-- Over any commutative semiring `R`, the area–bounce generating sum over `GridDyckPath n` equals
the bounce–area generating sum, assuming the Garsia–Haglund $q,t$-Catalan polynomial symmetry
hypothesis for `qtCatalanPoly n`. -/
theorem sum_gridDyckPath_area_bounce_symm {R : Type*} [CommSemiring R] (n : ℕ) (q t : R)
    (h_gh : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (qtCatalanPoly n) = qtCatalanPoly n) :
    (∑ D : GridDyckPath n, q ^ D.area * t ^ D.bounce) =
      ∑ D : GridDyckPath n, q ^ D.bounce * t ^ D.area := by
  have h_poly : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
      (refinedQtCatalanPoly (fun _ : Fin n ↦ 1)) =
      refinedQtCatalanPoly (fun _ : Fin n ↦ 1) := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) (fun _ _ ↦ Int.ofNat.inj)
    rw [MvPolynomial.map_rename, refinedQtCatalanPoly_ones_eq_qtCatalanPoly, h_gh]
  have h_symm : qtCatalan n q t = qtCatalan n t q := by
    rw [← refinedQtCatalan_ones_eq_qtCatalan, ← refinedQtCatalan_ones_eq_qtCatalan]
    exact refinedQtCatalan_symm_of_poly_symm h_poly q t
  rw [← qtCatalan_def, h_symm, qtCatalan_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end ClassicalBridge

/-! ### 3. Three-part area and Xin–Zhang bounce formula -/

section ThreePartBounce

/-- First red rank $r_1 = 0$ of any $(k_1, k_2, k_3)$-Dyck path. -/
@[simp, grind =]
theorem redRank_zero_threePart {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃]) :
    D.redRank 0 = 0 := D.redRank_zero (by decide)

/-- Second red rank bound $r_2 \le k_1$ for any $(k_1, k_2, k_3)$-Dyck path. -/
theorem redRank_one_le_threePart {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃]) :
    D.redRank 1 ≤ k₁ := by
  have h := D.redRank_succ_le (j := 0) (by decide)
  change D.redRank 1 ≤ D.redRank 0 + k₁ at h; rw [redRank_zero_threePart] at h; omega

/-- Third red rank bound $r_3 \le r_2 + k_2$ for any $(k_1, k_2, k_3)$-Dyck path. -/
theorem redRank_two_le_threePart {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃]) :
    D.redRank 2 ≤ D.redRank 1 + k₂ := by
  have h := D.redRank_succ_le (j := 1) (by decide); exact h

/-- Area identity $\mathrm{area}(D) = r_2 + r_3$ for any $(k_1, k_2, k_3)$-Dyck path. -/
theorem kDyckPath_area_threePart_eq {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃]) :
    D.area = D.redRank 1 + D.redRank 2 := by
  rw [D.area_def, Fin.sum_univ_three, redRank_zero_threePart, Nat.zero_add]

/-- Xin and Zhang's piecewise closed-form bounce formula on
$(k_1, k_2, r_2, r_3) \in \mathbb{Z}^4$ for three-part Dyck paths. -/
def bounceThreePart (k₁ k₂ r₂ r₃ : ℤ) : ℤ :=
  if 2 * min r₂ k₂ ≤ r₂ + k₂ - r₃ then
    2 * (k₁ - r₂) + r₂ + k₂ - r₃ - min r₂ k₂
  else
    2 * (k₁ - r₂) + ⌈((r₂ + k₂ - r₃ : ℤ) : ℚ) / 2⌉

/-- Definitional unfolding of `bounceThreePart`. -/
theorem bounceThreePart_def (k₁ k₂ r₂ r₃ : ℤ) :
    bounceThreePart k₁ k₂ r₂ r₃ =
      if 2 * min r₂ k₂ ≤ r₂ + k₂ - r₃ then 2 * (k₁ - r₂) + r₂ + k₂ - r₃ - min r₂ k₂
      else 2 * (k₁ - r₂) + ⌈((r₂ + k₂ - r₃ : ℤ) : ℚ) / 2⌉ := by rfl

/-- Linear-branch evaluation of `bounceThreePart` when $2 \min(r_2, k_2) \le r_2 + k_2 - r_3$. -/
theorem bounceThreePart_of_le {k₁ k₂ r₂ r₃ : ℤ} (h : 2 * min r₂ k₂ ≤ r₂ + k₂ - r₃) :
    bounceThreePart k₁ k₂ r₂ r₃ = 2 * (k₁ - r₂) + r₂ + k₂ - r₃ - min r₂ k₂ := by
  simp only [bounceThreePart_def, h, ↓reduceIte]

/-- Ceiling-branch evaluation of `bounceThreePart` when $r_2 + k_2 - r_3 < 2 \min(r_2, k_2)$. -/
theorem bounceThreePart_of_lt {k₁ k₂ r₂ r₃ : ℤ} (h : r₂ + k₂ - r₃ < 2 * min r₂ k₂) :
    bounceThreePart k₁ k₂ r₂ r₃ = 2 * (k₁ - r₂) + ⌈((r₂ + k₂ - r₃ : ℤ) : ℚ) / 2⌉ := by
  simp only [bounceThreePart_def, not_le_of_gt h, ↓reduceIte]

private lemma bounce_threePart_arith (k₁ k₂ r₂ b : ℕ) (hr₂ : r₂ ≤ k₁) (hb : b ≤ r₂ + k₂) :
    let t₂ := if 2 * min r₂ k₂ ≤ b then (k₁ - r₂) + b - min r₂ k₂ else (k₁ - r₂) + (b + 1) / 2
    (k₁ - r₂) ≤ t₂ ∧ (k₁ - r₂) + b ≤ min t₂ k₁ + min (t₂ - (k₁ - r₂)) k₂ ∧
      (k₁ - r₂ < t₂ → min (t₂ - 1) k₁ + min (t₂ - 1 - (k₁ - r₂)) k₂ < (k₁ - r₂) + b) := by
  dsimp only; split_ifs <;> exact ⟨by omega, by omega, fun _ ↦ by omega⟩

/-- For every $(k_1, k_2, k_3)$-Dyck path `D`, Xin and Zhang's rank-tableau bounce statistic
agrees with `bounceThreePart`. -/
theorem kDyckPath_bounce_threePart_eq (k₁ k₂ k₃ : ℕ) (D : KDyckPath ![k₁, k₂, k₃]) :
    (D.bounce : ℤ) =
      bounceThreePart (k₁ : ℤ) (k₂ : ℤ) (D.redRank 1 : ℤ) (D.redRank 2 : ℤ) := by
  have hr₂ : D.redRank 1 ≤ k₁ := redRank_one_le_threePart D
  have hr₃ : D.redRank 2 ≤ D.redRank 1 + k₂ := redRank_two_le_threePart D
  have he₀ : D.eastRun 0 = k₁ - D.redRank 1 := by
    have h := D.eastRun_eq_of_lt (j := 0) (by decide)
    change D.eastRun 0 = D.redRank 0 + k₁ - D.redRank 1 at h
    rw [redRank_zero_threePart, Nat.zero_add] at h; exact h
  have he₁ : D.eastRun 1 = D.redRank 1 + k₂ - D.redRank 2 := by
    have h := D.eastRun_eq_of_lt (j := 1) (by decide); exact h
  have hx₂ : D.startX 2 = D.eastRun 0 + D.eastRun 1 := by
    have h0 : D.startX 0 = 0 := D.startX_zero (by decide)
    have h1 : D.startX 1 = D.startX 0 + D.eastRun 0 := D.startX_succ (j := 0) (by decide)
    have h2 : D.startX 2 = D.startX 1 + D.eastRun 1 := D.startX_succ (j := 1) (by decide)
    rw [h2, h1, h0, Nat.zero_add]
  have ht₀ : D.rankTableauTop 0 = 0 := D.rankTableauTop_zero (by decide)
  have ht₁ : D.rankTableauTop 1 = D.eastRun 0 := D.rankTableauTop_one (by decide)
  let t₂ : ℕ :=
    if 2 * min (D.redRank 1) k₂ ≤ D.redRank 1 + k₂ - D.redRank 2 then
      (k₁ - D.redRank 1) + (D.redRank 1 + k₂ - D.redRank 2) - min (D.redRank 1) k₂
    else
      (k₁ - D.redRank 1) + (D.redRank 1 + k₂ - D.redRank 2 + 1) / 2
  have ht₂ : D.rankTableauTop 2 = t₂ := by
    have hiff := D.rankTableauTop_succ_eq_iff (c := 1) (by decide) t₂
    have hfilt : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
    change D.rankTableauTop 2 = t₂ ↔
      D.rankTableauTop 1 ≤ t₂ ∧
        D.startX 2 ≤
          (∑ u ∈ Finset.univ.filter (· < (2 : Fin 3)),
            min (t₂ - D.rankTableauTop u) (![k₁, k₂, k₃] u)) ∧
        (D.rankTableauTop 1 < t₂ →
          (∑ u ∈ Finset.univ.filter (· < (2 : Fin 3)),
            min (t₂ - 1 - D.rankTableauTop u) (![k₁, k₂, k₃] u)) < D.startX 2) at hiff
    rw [hfilt, hx₂, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      ht₀, ht₁, Nat.sub_zero, he₀, he₁] at hiff
    change D.rankTableauTop 2 = t₂ ↔
      k₁ - D.redRank 1 ≤ t₂ ∧
        (k₁ - D.redRank 1) + (D.redRank 1 + k₂ - D.redRank 2) ≤
          min t₂ k₁ + min (t₂ - (k₁ - D.redRank 1)) k₂ ∧
        (k₁ - D.redRank 1 < t₂ →
          min (t₂ - 1) k₁ + min (t₂ - 1 - (k₁ - D.redRank 1)) k₂ <
            (k₁ - D.redRank 1) + (D.redRank 1 + k₂ - D.redRank 2)) at hiff
    rw [hiff]
    exact bounce_threePart_arith k₁ k₂ (D.redRank 1) (D.redRank 1 + k₂ - D.redRank 2) hr₂
      (Nat.sub_le _ _)
  rw [D.bounce_eq_sum_rankTableauTop, Fin.sum_univ_three, ht₀, ht₁, ht₂, he₀, Nat.zero_add]
  dsimp only [t₂]
  by_cases hcond :
      2 * min (D.redRank 1 : ℤ) (k₂ : ℤ) ≤
        (D.redRank 1 : ℤ) + (k₂ : ℤ) - (D.redRank 2 : ℤ)
  · have hnat : 2 * min (D.redRank 1) k₂ ≤ D.redRank 1 + k₂ - D.redRank 2 := by omega
    simp only [hnat, ↓reduceIte]; rw [bounceThreePart_of_le hcond]; omega
  · have hlt :
        (D.redRank 1 : ℤ) + (k₂ : ℤ) - (D.redRank 2 : ℤ) <
          2 * min (D.redRank 1 : ℤ) (k₂ : ℤ) := not_le.mp hcond
    have hnat : ¬ (2 * min (D.redRank 1) k₂ ≤ D.redRank 1 + k₂ - D.redRank 2) := by omega
    have hceil : ⌈(((D.redRank 1 : ℤ) + (k₂ : ℤ) - (D.redRank 2 : ℤ) : ℤ) : ℚ) / 2⌉ =
        -(-((D.redRank 1 : ℤ) + (k₂ : ℤ) - (D.redRank 2 : ℤ)) / 2) :=
      Rat.ceil_intCast_div_natCast _ 2
    simp only [hnat, ↓reduceIte]; rw [bounceThreePart_of_lt hlt, hceil]; omega

end ThreePartBounce

end Papers.arxiv_2407_21226
