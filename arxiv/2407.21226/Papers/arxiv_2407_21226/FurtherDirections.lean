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

public import Papers.arxiv_2407_21226.Background
public import Papers.arxiv_2407_21226.FourEqualBounce
public import PaperLib.Combinatorics.QtCatalan.Conjectures

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Further Directions: Last-Parameter Invariance, Symmetry Examples, and $(1, 2, 1)$

This module formalizes Section 6 of Beck, Hanada, Hlavacek, Lentfer, Vindas-Meléndez, and Waddle
(`arXiv:2407.21226v1`) under standard Lean axioms:

* **Varying the last parameter (Subsection 6.2)**: `IsPrefixEastSeq` and `kDyckPathAppendLast`
  extend any prefix-admissible east-run tuple $(a_1, \dots, a_j)$ to a valid
  $(k_1, \dots, k_j, l)$-Dyck path for arbitrary $l \in \mathbb{N}$.
  `area_kDyckPathAppendLast_eq`, `bounce_kDyckPathAppendLast_eq`, and
  `area_and_bounce_extend_valid_kDyckPath` prove that `area` and `bounce` are independent of $l$.
  `kDyckPathChangeLastEquiv` establishes an explicit area- and bounce-preserving bijection
  between $(k_1, \dots, k_j, m)$- and $(k_1, \dots, k_j, l)$-Dyck paths, yielding
  `refinedQtCatalan_snoc_eq`, `refinedQtCatalanPoly_snoc_eq`, and the specializations of
  Remark 6.3 (`kDyckPath_area_fourPart_last_eq`, `kDyckPath_bounce_fourPart_last_eq`,
  `refinedQtCatalan_fourPart_last_eq`, `refinedQtCatalan_threePart_last_eq`,
  `refinedQtCatalan_fourPart_pred_eq`, and `beckHookStepSymmetryConjecture_snoc_symm`).
* **Revisiting Xin and Zhang's conjecture (Subsection 6.1, Figures 7–10)**: proves $q,t$-symmetry
  of $C_{(1, 1, 1, 3)}(q, t)$ and $C_{(3, 1, 1, 1)}(q, t)$, non-symmetry of $C_{(1, 1, 3, 1)}$,
  $C_{(1, 3, 1, 1)}$, and $C_{\lambda = (1, 1, 1, 3)}$, $q,t$-symmetry of $C_{(1, 1, 1, 2)}$ and
  $C_{(2, 1, 1, 1)}$, individual non-symmetry of $C_{(1, 1, 2, 1)}$ and $C_{(1, 2, 1, 1)}$, and
  cancellation of asymmetries in $C_{\lambda = (1, 1, 1, 2)}(q, t) = C_{[2, 1, 1, 1]}(q, t)$.
* **Other generalized $q,t$-Catalan numbers (Subsection 6.3)**: proves the explicit evaluation
  $C_{(1, 2, 1)}(q, t) = q^4 + q^3 t + q^2 t^2 + q t^3 + t^4 + q^2 t + q t^2$.

## Main declarations

* `Papers.«arxiv-2407.21226».IsPrefixEastSeq`, `Papers.«arxiv-2407.21226».kDyckPathAppendLast`
* `Papers.«arxiv-2407.21226».area_kDyckPathAppendLast_eq`,
  `Papers.«arxiv-2407.21226».bounce_kDyckPathAppendLast_eq`,
  `Papers.«arxiv-2407.21226».area_and_bounce_extend_valid_kDyckPath`
* `Papers.«arxiv-2407.21226».kDyckPathChangeLastEquiv`,
  `Papers.«arxiv-2407.21226».refinedQtCatalan_snoc_eq`,
  `Papers.«arxiv-2407.21226».refinedQtCatalanPoly_snoc_eq`
* `Papers.«arxiv-2407.21226».kDyckPath_bounce_fourPart_last_eq`,
  `Papers.«arxiv-2407.21226».beckHookStepSymmetryConjecture_snoc_symm`
* `Papers.«arxiv-2407.21226».refinedQtCatalanPoly_1113_symm`,
  `Papers.«arxiv-2407.21226».refinedQtCatalanPoly_3111_symm`,
  `Papers.«arxiv-2407.21226».not_symm_partitionQtCatalanPoly_3111`,
  `Papers.«arxiv-2407.21226».partitionQtCatalanPoly_2111_symm`
* `Papers.«arxiv-2407.21226».refinedQtCatalan_121`

## Source correspondence

* `\label{fig:(1,1,1,3)and(3,1,1,1)}`–`\label{fig:(1,1,2,1)and(1,2,1,1)}` (lines 1953–2015) —
  `refinedQtCatalanPoly_1113_symm`, `refinedQtCatalanPoly_3111_symm`,
  `not_symm_refinedQtCatalan_1131`, `not_symm_refinedQtCatalanPoly_1131`,
  `not_symm_refinedQtCatalan_1311`, `not_symm_refinedQtCatalanPoly_1311`,
  `not_symm_partitionQtCatalanPoly_3111`, `not_symm_partitionQtCatalanPoly_1113`,
  `refinedQtCatalanPoly_1112_symm`, `refinedQtCatalanPoly_2111_symm`,
  `not_symm_refinedQtCatalan_1211`, `not_symm_refinedQtCatalanPoly_1211`,
  `partitionQtCatalanPoly_2111_symm`, `partitionQtCatalanPoly_1112_symm`.
* `\label{prop: last up step}` (lines 2020–2048) — `IsPrefixEastSeq`, `kDyckPathAppendLast`,
  `area_kDyckPathAppendLast_eq`, `bounce_kDyckPathAppendLast_eq`,
  `area_and_bounce_extend_valid_kDyckPath`.
* `\label{cor:last_coordinate}` & Remark 6.3 (lines 2053–2080) — `kDyckPathChangeLastEquiv`,
  `refinedQtCatalan_snoc_eq`, `refinedQtCatalanPoly_snoc_eq`, `kDyckPath_area_fourPart_last_eq`,
  `kDyckPath_bounce_fourPart_last_eq`, `refinedQtCatalan_fourPart_last_eq`,
  `refinedQtCatalan_threePart_last_eq`, `refinedQtCatalan_fourPart_pred_eq`,
  `beckHookStepSymmetryConjecture_snoc_poly_symm`, `beckHookStepSymmetryConjecture_snoc_symm`.
* `\label{sec:terminology}` (lines 2083–2115) — `refinedQtCatalan_121`.
-/

public section

namespace Papers.arxiv_2407_21226

open Combinatorics

section VaryingLastParameter

/-- Prefix admissibility $\sum_{u \le i} a_u \le \sum_{u \le i} k_u$ for the first $j$ east-step
runs $a$ relative to north-step lengths $k$. -/
def IsPrefixEastSeq {j : ℕ} (k a : Fin j → ℕ) : Prop :=
  ∀ i : Fin j,
    (∑ u ∈ Finset.univ.filter (· ≤ i), a u) ≤ ∑ u ∈ Finset.univ.filter (· ≤ i), k u

/-- Definitional unfolding of `IsPrefixEastSeq`. -/
theorem isPrefixEastSeq_def {j : ℕ} (k a : Fin j → ℕ) :
    IsPrefixEastSeq k a =
      ∀ i : Fin j,
        (∑ u ∈ Finset.univ.filter (· ≤ i), a u) ≤ ∑ u ∈ Finset.univ.filter (· ≤ i), k u := by rfl

/-- Membership-style characterization of `IsPrefixEastSeq`. -/
@[simp, grind =]
theorem isPrefixEastSeq_iff {j : ℕ} {k a : Fin j → ℕ} :
    IsPrefixEastSeq k a ↔
      ∀ i : Fin j,
        (∑ u ∈ Finset.univ.filter (· ≤ i), a u) ≤ ∑ u ∈ Finset.univ.filter (· ≤ i), k u := Iff.rfl

private lemma filter_lt_eq_map_castSucc {j i : ℕ} (hi : i < j) :
    Finset.univ.filter (· < (⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (j + 1))) =
      (Finset.univ.filter (· ≤ (⟨i, hi⟩ : Fin j))).map Fin.castSuccEmb := by
  ext ⟨u, hu⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply,
    Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_castSucc]
  exact ⟨fun h ↦ ⟨⟨u, by omega⟩, by simp; omega, rfl⟩, fun ⟨v, hv, hvu⟩ ↦ by omega⟩

/-- Total east steps $\sum_u a_u$ of a prefix-admissible sequence do not exceed $\sum_u k_u$. -/
theorem IsPrefixEastSeq.sum_le {j : ℕ} {k a : Fin j → ℕ} (ha : IsPrefixEastSeq k a) :
    (∑ u : Fin j, a u) ≤ ∑ u : Fin j, k u := by
  cases j with
  | zero => simp
  | succ n =>
    have huniv : Finset.univ.filter (· ≤ Fin.last n) = Finset.univ := by
      ext u; simp [Fin.le_last]
    simpa [huniv] using ha (Fin.last n)

/-- Every valid $\vec{k}$-Dyck path `D₀` has prefix-admissible east runs `D₀.eastRun`. -/
theorem isPrefixEastSeq_eastRun {j : ℕ} {k : Fin j → ℕ} (D₀ : KDyckPath k) :
    IsPrefixEastSeq k D₀.eastRun := fun i ↦ by
  by_cases hlt : i.val + 1 < j
  · have hf : Finset.univ.filter (· ≤ i) =
        Finset.univ.filter (· < (⟨i.val + 1, hlt⟩ : Fin j)) := by
      ext ⟨u, hu⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]; omega
    rw [hf]; exact D₀.prefix_east_le_north ⟨i.val + 1, hlt⟩
  · have huniv : Finset.univ.filter (· ≤ i) = Finset.univ := by
      ext ⟨u, hu⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]; omega
    rw [huniv, D₀.sum_eastRun]

/-- Deleting the final north and east runs of any `Fin.snoc k l`-Dyck path leaves a
prefix-admissible initial east-run tuple. -/
theorem isPrefixEastSeq_init_snoc {j : ℕ} {k : Fin j → ℕ} {l : ℕ}
    (D : KDyckPath (Fin.snoc k l)) :
    IsPrefixEastSeq k (fun u ↦ D.eastRun u.castSucc) := fun i ↦ by
  have h := D.prefix_east_le_north ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  rw [filter_lt_eq_map_castSucc i.isLt, Finset.sum_map, Finset.sum_map] at h
  simpa only [Fin.castSuccEmb_apply, Fin.snoc_castSucc] using h

/-- Appends a final north step of length `l` and completing final east run
`(∑ u, k u + l) - ∑ u, a u` to any prefix-admissible east-run sequence `a`. -/
def kDyckPathAppendLast {j : ℕ} (k : Fin j → ℕ) (l : ℕ) (a : Fin j → ℕ)
    (ha : IsPrefixEastSeq k a) : KDyckPath (Fin.snoc k l) where
  eastRun := Fin.snoc a ((∑ u, k u + l) - ∑ u, a u)
  sum_eastRun := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hle := ha.sum_le; omega
  prefix_east_le_north := by
    rintro ⟨c, hc⟩
    match c, hc with
    | 0, hc => simp
    | i + 1, hc =>
      have hi : i < j := Nat.lt_of_succ_lt_succ hc
      rw [filter_lt_eq_map_castSucc hi, Finset.sum_map, Finset.sum_map]
      simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
      exact ha ⟨i, hi⟩

@[simp, grind =]
theorem eastRun_kDyckPathAppendLast_castSucc {j : ℕ} (k : Fin j → ℕ) (l : ℕ) (a : Fin j → ℕ)
    (ha : IsPrefixEastSeq k a) (u : Fin j) :
    (kDyckPathAppendLast k l a ha).eastRun u.castSucc = a u := by
  simp [kDyckPathAppendLast]

@[simp, grind =]
theorem eastRun_kDyckPathAppendLast_last {j : ℕ} (k : Fin j → ℕ) (l : ℕ) (a : Fin j → ℕ)
    (ha : IsPrefixEastSeq k a) :
    (kDyckPathAppendLast k l a ha).eastRun (Fin.last j) = (∑ u, k u + l) - ∑ u, a u := by
  simp [kDyckPathAppendLast]

private lemma sum_filter_lt_congr_castSucc {j : ℕ} (c : Fin (j + 1))
    (g₁ g₂ : Fin (j + 1) → ℕ) (hg : ∀ v : Fin j, g₁ v.castSucc = g₂ v.castSucc) :
    (∑ u ∈ Finset.univ.filter (· < c), g₁ u) = ∑ u ∈ Finset.univ.filter (· < c), g₂ u := by
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_filter] at hu
  have huj : u.val < j := lt_of_lt_of_le hu.2 (Nat.le_of_lt_succ c.isLt)
  have heq : u = (⟨u.val, huj⟩ : Fin j).castSucc := Fin.ext rfl
  rw [heq, hg]

/-- Starting horizontal coordinates of `kDyckPathAppendLast k l a ha` are independent of `l`. -/
theorem startX_kDyckPathAppendLast_eq {j : ℕ} (k : Fin j → ℕ) (l m : ℕ) (a : Fin j → ℕ)
    (ha : IsPrefixEastSeq k a) (c : Fin (j + 1)) :
    (kDyckPathAppendLast k l a ha).startX c = (kDyckPathAppendLast k m a ha).startX c := by
  rw [KDyckPath.startX_def, KDyckPath.startX_def]
  exact sum_filter_lt_congr_castSucc c _ _ fun v ↦ by simp

/-- Red ranks of `kDyckPathAppendLast k l a ha` are independent of `l`. -/
theorem redRank_kDyckPathAppendLast_eq {j : ℕ} (k : Fin j → ℕ) (l m : ℕ) (a : Fin j → ℕ)
    (ha : IsPrefixEastSeq k a) (c : Fin (j + 1)) :
    (kDyckPathAppendLast k l a ha).redRank c = (kDyckPathAppendLast k m a ha).redRank c := by
  have hy : KDyckPath.startY (Fin.snoc k l) c = KDyckPath.startY (Fin.snoc k m) c := by
    rw [KDyckPath.startY_def, KDyckPath.startY_def]
    exact sum_filter_lt_congr_castSucc c _ _ fun v ↦ by simp
  rw [KDyckPath.redRank_def, KDyckPath.redRank_def, hy,
    startX_kDyckPathAppendLast_eq k l m a ha c]

/-- Top row of the rank tableau of `kDyckPathAppendLast k l a ha` is independent of `l`. -/
theorem rankTableauTop_kDyckPathAppendLast_eq {j : ℕ} (k : Fin j → ℕ) (l m : ℕ) (a : Fin j → ℕ)
    (ha : IsPrefixEastSeq k a) (c : Fin (j + 1)) :
    (kDyckPathAppendLast k l a ha).rankTableauTop c =
      (kDyckPathAppendLast k m a ha).rankTableauTop c := by
  let D₁ := kDyckPathAppendLast k l a ha
  let D₂ := kDyckPathAppendLast k m a ha
  suffices ∀ n (hn : n < j + 1), D₁.rankTableauTop ⟨n, hn⟩ = D₂.rankTableauTop ⟨n, hn⟩ from
    this c.val c.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => rw [D₁.rankTableauTop_zero hn, D₂.rankTableauTop_zero hn]
    | succ d =>
      let t := D₂.rankTableauTop ⟨d + 1, hn⟩
      have ihd : D₁.rankTableauTop ⟨d, Nat.lt_of_succ_lt hn⟩ =
          D₂.rankTableauTop ⟨d, Nat.lt_of_succ_lt hn⟩ := ih d (Nat.lt_succ_self d) _
      obtain ⟨hle, hsum_le, hsum_lt⟩ := (D₂.rankTableauTop_succ_eq_iff hn t).mp rfl
      have hcongr : ∀ s : ℕ,
          (∑ u ∈ Finset.univ.filter (· < (⟨d + 1, hn⟩ : Fin (j + 1))),
              min (s - D₁.rankTableauTop u) (Fin.snoc (α := fun _ ↦ ℕ) k l u)) =
            ∑ u ∈ Finset.univ.filter (· < (⟨d + 1, hn⟩ : Fin (j + 1))),
              min (s - D₂.rankTableauTop u) (Fin.snoc (α := fun _ ↦ ℕ) k m u) := fun s ↦ by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_filter] at hu
        have hud : u.val < d + 1 := hu.2
        have huj : u.val < j := by omega
        have htop : D₁.rankTableauTop u = D₂.rankTableauTop u := ih u.val hud u.isLt
        have hk : Fin.snoc (α := fun _ ↦ ℕ) k l u = Fin.snoc (α := fun _ ↦ ℕ) k m u := by
          have heq : u = (⟨u.val, huj⟩ : Fin j).castSucc := Fin.ext rfl
          rw [heq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [htop, hk]
      refine (D₁.rankTableauTop_succ_eq_iff hn t).mpr ⟨by rw [ihd]; exact hle, ?_, ?_⟩
      · rw [startX_kDyckPathAppendLast_eq k l m a ha ⟨d + 1, hn⟩]; exact (hcongr t).symm ▸ hsum_le
      · intro hlt; rw [ihd] at hlt
        rw [startX_kDyckPathAppendLast_eq k l m a ha ⟨d + 1, hn⟩]
        exact (hcongr (t - 1)).symm ▸ hsum_lt hlt

/-- Area of `kDyckPathAppendLast k l a ha` is independent of the final north-step length `l`. -/
theorem area_kDyckPathAppendLast_eq {j : ℕ} (k : Fin j → ℕ) (l m : ℕ) (a : Fin j → ℕ)
    (ha : IsPrefixEastSeq k a) :
    (kDyckPathAppendLast k l a ha).area = (kDyckPathAppendLast k m a ha).area := by
  rw [KDyckPath.area_def, KDyckPath.area_def]
  exact Finset.sum_congr rfl fun c _ ↦ redRank_kDyckPathAppendLast_eq k l m a ha c

/-- Bounce of `kDyckPathAppendLast k l a ha` is independent of the final north-step length `l`. -/
theorem bounce_kDyckPathAppendLast_eq {j : ℕ} (k : Fin j → ℕ) (l m : ℕ) (a : Fin j → ℕ)
    (ha : IsPrefixEastSeq k a) :
    (kDyckPathAppendLast k l a ha).bounce = (kDyckPathAppendLast k m a ha).bounce := by
  rw [KDyckPath.bounce_eq_sum_rankTableauTop, KDyckPath.bounce_eq_sum_rankTableauTop]
  exact Finset.sum_congr rfl fun c _ ↦ rankTableauTop_kDyckPathAppendLast_eq k l m a ha c

/-- Extending the sequential east runs of a valid $\vec{k}$-Dyck path `D₀` by final north step `l`
versus `m` yields identical `area` and `bounce`. -/
theorem area_and_bounce_extend_valid_kDyckPath {j : ℕ} {k : Fin j → ℕ} (D₀ : KDyckPath k)
    (l m : ℕ) :
    (kDyckPathAppendLast k l D₀.eastRun (isPrefixEastSeq_eastRun D₀)).area =
        (kDyckPathAppendLast k m D₀.eastRun (isPrefixEastSeq_eastRun D₀)).area ∧
      (kDyckPathAppendLast k l D₀.eastRun (isPrefixEastSeq_eastRun D₀)).bounce =
        (kDyckPathAppendLast k m D₀.eastRun (isPrefixEastSeq_eastRun D₀)).bounce :=
  ⟨area_kDyckPathAppendLast_eq k l m _ _, bounce_kDyckPathAppendLast_eq k l m _ _⟩

private lemma kDyckPathAppendLast_init_snoc {j : ℕ} {k : Fin j → ℕ} {l : ℕ}
    (D : KDyckPath (Fin.snoc k l)) :
    kDyckPathAppendLast k l (fun u ↦ D.eastRun u.castSucc) (isPrefixEastSeq_init_snoc D) = D := by
  ext c
  refine Fin.lastCases ?_ (fun u ↦ by simp) c
  have hsum := D.sum_eastRun
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  simp only [eastRun_kDyckPathAppendLast_last]; omega

/-- Explicit bijection between `(k_1, ..., k_j, m)`-Dyck paths and `(k_1, ..., k_j, l)`-Dyck paths
fixing the first `j` east-step runs. -/
def kDyckPathChangeLastEquiv {j : ℕ} (k : Fin j → ℕ) (m l : ℕ) :
    KDyckPath (Fin.snoc k m) ≃ KDyckPath (Fin.snoc k l) where
  toFun D := kDyckPathAppendLast k l (fun u ↦ D.eastRun u.castSucc) (isPrefixEastSeq_init_snoc D)
  invFun D := kDyckPathAppendLast k m (fun u ↦ D.eastRun u.castSucc) (isPrefixEastSeq_init_snoc D)
  left_inv D := by
    have hinit : (fun u : Fin j ↦
        (kDyckPathAppendLast k l (fun v ↦ D.eastRun v.castSucc)
          (isPrefixEastSeq_init_snoc D)).eastRun u.castSucc) = fun u ↦ D.eastRun u.castSucc := by
      ext u; simp
    dsimp only; simp only [hinit]; exact kDyckPathAppendLast_init_snoc D
  right_inv D := by
    have hinit : (fun u : Fin j ↦
        (kDyckPathAppendLast k m (fun v ↦ D.eastRun v.castSucc)
          (isPrefixEastSeq_init_snoc D)).eastRun u.castSucc) = fun u ↦ D.eastRun u.castSucc := by
      ext u; simp
    dsimp only; simp only [hinit]; exact kDyckPathAppendLast_init_snoc D

@[simp, grind =]
theorem eastRun_kDyckPathChangeLastEquiv_castSucc {j : ℕ} (k : Fin j → ℕ) (m l : ℕ)
    (D : KDyckPath (Fin.snoc k m)) (u : Fin j) :
    (kDyckPathChangeLastEquiv k m l D).eastRun u.castSucc = D.eastRun u.castSucc := by
  simp [kDyckPathChangeLastEquiv]

@[simp, grind =]
theorem area_kDyckPathChangeLastEquiv {j : ℕ} (k : Fin j → ℕ) (m l : ℕ)
    (D : KDyckPath (Fin.snoc k m)) :
    (kDyckPathChangeLastEquiv k m l D).area = D.area := by
  change (kDyckPathAppendLast k l (fun u ↦ D.eastRun u.castSucc)
    (isPrefixEastSeq_init_snoc D)).area = D.area
  rw [area_kDyckPathAppendLast_eq k l m, kDyckPathAppendLast_init_snoc]

@[simp, grind =]
theorem bounce_kDyckPathChangeLastEquiv {j : ℕ} (k : Fin j → ℕ) (m l : ℕ)
    (D : KDyckPath (Fin.snoc k m)) :
    (kDyckPathChangeLastEquiv k m l D).bounce = D.bounce := by
  change (kDyckPathAppendLast k l (fun u ↦ D.eastRun u.castSucc)
    (isPrefixEastSeq_init_snoc D)).bounce = D.bounce
  rw [bounce_kDyckPathAppendLast_eq k l m, kDyckPathAppendLast_init_snoc]

/-- Invariance of `refinedQtCatalan (Fin.snoc k m) q t` with respect to the final entry `m`. -/
theorem refinedQtCatalan_snoc_eq {j : ℕ} {R : Type*} [Semiring R] (k : Fin j → ℕ) (m l : ℕ)
    (q t : R) :
    refinedQtCatalan (Fin.snoc k m) q t = refinedQtCatalan (Fin.snoc k l) q t := by
  rw [refinedQtCatalan_def, refinedQtCatalan_def]
  exact Fintype.sum_equiv (kDyckPathChangeLastEquiv k m l) _ _ fun D ↦ by simp

/-- Polynomial-level invariance `refinedQtCatalanPoly (Fin.snoc k m) =
refinedQtCatalanPoly (Fin.snoc k l)`. -/
theorem refinedQtCatalanPoly_snoc_eq {j : ℕ} (k : Fin j → ℕ) (m l : ℕ) :
    refinedQtCatalanPoly (Fin.snoc k m) = refinedQtCatalanPoly (Fin.snoc k l) :=
  refinedQtCatalan_snoc_eq k m l _ _

private lemma area_bounce_cast {n : ℕ} {k₁ k₂ : Fin n → ℕ} (hk : k₁ = k₂) (D : KDyckPath k₁) :
    (hk ▸ D : KDyckPath k₂).area = D.area ∧ (hk ▸ D : KDyckPath k₂).bounce = D.bounce ∧
      ∀ i, (hk ▸ D : KDyckPath k₂).eastRun i = D.eastRun i := by
  subst hk; exact ⟨rfl, rfl, fun _ ↦ rfl⟩

private lemma snoc_two_eq (a b c : ℕ) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma snoc_three_eq (a b c d : ℕ) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma snoc_cons_const_eq (d k a : ℕ) :
    (Fin.snoc (Fin.cons k fun _ : Fin d ↦ a) a : Fin (d + 2) → ℕ) =
      Fin.cons k (fun _ : Fin (d + 1) ↦ a) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl

/-- Every $(k, k, k, m)$-Dyck path has the same area formula $6k - 3e_0 - 2e_1 - e_2$ as a
$(k, k, k, k)$-Dyck path. -/
theorem kDyckPath_area_fourPart_last_eq (k m : ℕ) (D : KDyckPath ![k, k, k, m]) :
    D.area = 6 * k - 3 * D.eastRun 0 - 2 * D.eastRun 1 - D.eastRun 2 := by
  let D₀ : KDyckPath (Fin.snoc ![k, k, k] m) := (snoc_three_eq k k k m).symm ▸ D
  let D₁ : KDyckPath (Fin.snoc ![k, k, k] k) := kDyckPathChangeLastEquiv ![k, k, k] m k D₀
  let D₂ : KDyckPath ![k, k, k, k] := snoc_three_eq k k k k ▸ D₁
  obtain ⟨ha₀, _, he₀⟩ := area_bounce_cast (snoc_three_eq k k k m).symm D
  obtain ⟨ha₂, _, he₂⟩ := area_bounce_cast (snoc_three_eq k k k k) D₁
  have he10 : D₁.eastRun 0 = D₀.eastRun 0 :=
    eastRun_kDyckPathChangeLastEquiv_castSucc ![k, k, k] m k D₀ 0
  have he11 : D₁.eastRun 1 = D₀.eastRun 1 :=
    eastRun_kDyckPathChangeLastEquiv_castSucc ![k, k, k] m k D₀ 1
  have he12 : D₁.eastRun 2 = D₀.eastRun 2 :=
    eastRun_kDyckPathChangeLastEquiv_castSucc ![k, k, k] m k D₀ 2
  have ha1 : D₁.area = D₀.area := area_kDyckPathChangeLastEquiv ![k, k, k] m k D₀
  have h4 := kDyckPath_area_fourEqual_eq k D₂
  rw [ha₂, ha1, ha₀, he₂ 0, he₂ 1, he₂ 2, he10, he11, he12, he₀ 0, he₀ 1, he₀ 2] at h4
  exact h4

/-- Every $(k, k, k, m)$-Dyck path satisfies the same bounce formula `bounceFourEqual` as a
$(k, k, k, k)$-Dyck path. -/
theorem kDyckPath_bounce_fourPart_last_eq (k m : ℕ) (D : KDyckPath ![k, k, k, m]) :
    (D.bounce : ℤ) = bounceFourEqual k (D.eastRun 0) (D.eastRun 1) (D.eastRun 2) := by
  let D₀ : KDyckPath (Fin.snoc ![k, k, k] m) := (snoc_three_eq k k k m).symm ▸ D
  let D₁ : KDyckPath (Fin.snoc ![k, k, k] k) := kDyckPathChangeLastEquiv ![k, k, k] m k D₀
  let D₂ : KDyckPath ![k, k, k, k] := snoc_three_eq k k k k ▸ D₁
  obtain ⟨_, hb₀, he₀⟩ := area_bounce_cast (snoc_three_eq k k k m).symm D
  obtain ⟨_, hb₂, he₂⟩ := area_bounce_cast (snoc_three_eq k k k k) D₁
  have he10 : D₁.eastRun 0 = D₀.eastRun 0 :=
    eastRun_kDyckPathChangeLastEquiv_castSucc ![k, k, k] m k D₀ 0
  have he11 : D₁.eastRun 1 = D₀.eastRun 1 :=
    eastRun_kDyckPathChangeLastEquiv_castSucc ![k, k, k] m k D₀ 1
  have he12 : D₁.eastRun 2 = D₀.eastRun 2 :=
    eastRun_kDyckPathChangeLastEquiv_castSucc ![k, k, k] m k D₀ 2
  have hb1 : D₁.bounce = D₀.bounce := bounce_kDyckPathChangeLastEquiv ![k, k, k] m k D₀
  have h4 := kDyckPath_bounce_fourEqual_eq k D₂
  rw [hb₂, hb1, hb₀, he₂ 0, he₂ 1, he₂ 2, he10, he11, he12, he₀ 0, he₀ 1, he₀ 2] at h4
  exact h4

/-- $C_{(k, k, k, m)}(q, t) = C_{(k, k, k, k)}(q, t)$ for all $k, m \in \mathbb{N}$. -/
theorem refinedQtCatalan_fourPart_last_eq {R : Type*} [Semiring R] (k m : ℕ) (q t : R) :
    refinedQtCatalan ![k, k, k, m] q t = refinedQtCatalan ![k, k, k, k] q t := by
  rw [← snoc_three_eq k k k m, ← snoc_three_eq k k k k]
  exact refinedQtCatalan_snoc_eq ![k, k, k] m k q t

/-- $C_{(k_1, k_2, m)}(q, t) = C_{(k_1, k_2, 1)}(q, t)$ for all $k_1, k_2, m \in \mathbb{N}$. -/
theorem refinedQtCatalan_threePart_last_eq {R : Type*} [Semiring R] (k₁ k₂ m : ℕ) (q t : R) :
    refinedQtCatalan ![k₁, k₂, m] q t = refinedQtCatalan ![k₁, k₂, 1] q t := by
  rw [← snoc_two_eq k₁ k₂ m, ← snoc_two_eq k₁ k₂ 1]
  exact refinedQtCatalan_snoc_eq ![k₁, k₂] m 1 q t

/-- Niu's identity $C_{(k, k, k, k - 1)}(q, t) = C_{(k, k, k, k)}(q, t)$. -/
theorem refinedQtCatalan_fourPart_pred_eq {R : Type*} [Semiring R] (k : ℕ) (q t : R) :
    refinedQtCatalan ![k, k, k, k - 1] q t = refinedQtCatalan ![k, k, k, k] q t :=
  refinedQtCatalan_fourPart_last_eq k (k - 1) q t

/-- Conditional polynomial symmetry of $C_{(k, a, \dots, a, l)}(X_0, X_1)$ under
`BeckHookStepSymmetryConjecture`. -/
theorem beckHookStepSymmetryConjecture_snoc_poly_symm (h : BeckHookStepSymmetryConjecture)
    {d k a : ℕ} (hk : 0 < k) (ha : 0 < a) (l : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (refinedQtCatalanPoly (Fin.snoc (Fin.cons k fun _ : Fin d ↦ a) l)) =
      refinedQtCatalanPoly (Fin.snoc (Fin.cons k fun _ : Fin d ↦ a) l) := by
  rw [refinedQtCatalanPoly_snoc_eq _ l a, snoc_cons_const_eq]
  exact h (d + 1) k a hk ha

/-- Conditional commutative-semiring symmetry $C_{(k, a, \dots, a, l)}(q, t) =
C_{(k, a, \dots, a, l)}(t, q)$ under `BeckHookStepSymmetryConjecture`. -/
theorem beckHookStepSymmetryConjecture_snoc_symm (h : BeckHookStepSymmetryConjecture)
    {d k a : ℕ} (hk : 0 < k) (ha : 0 < a) (l : ℕ) {R : Type*} [CommSemiring R] (q t : R) :
    refinedQtCatalan (Fin.snoc (Fin.cons k fun _ : Fin d ↦ a) l) q t =
      refinedQtCatalan (Fin.snoc (Fin.cons k fun _ : Fin d ↦ a) l) t q :=
  refinedQtCatalan_symm_of_poly_symm (beckHookStepSymmetryConjecture_snoc_poly_symm h hk ha l) q t

end VaryingLastParameter

section XinZhangExamples

private def areaBouncePairs {m : ℕ} (k : Fin m → ℕ) : List (ℕ × ℕ) :=
  (KDyckPath.redRankList k).map fun r ↦
    (((List.finRange m).map r).sum, KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r))

private lemma refinedQtCatalan_eq_pairs_sum {m : ℕ} {R : Type*} [Semiring R] (k : Fin m → ℕ)
    (q t : R) :
    refinedQtCatalan k q t = ((areaBouncePairs k).map fun p ↦ q ^ p.1 * t ^ p.2).sum := by
  rw [refinedQtCatalan_def]
  change ∑ D ∈ (Finset.univ : Finset {r : Fin m → ℕ // IsRedRankSeq k r}).map
    (KDyckPath.redRankEquiv k).symm.toEmbedding, q ^ D.area * t ^ D.bounce = _
  rw [Finset.sum_map]
  have hcongr :
      (∑ r : {r : Fin m → ℕ // IsRedRankSeq k r},
        q ^ ((KDyckPath.redRankEquiv k).symm r).area *
          t ^ ((KDyckPath.redRankEquiv k).symm r).bounce) =
      ∑ r : {r : Fin m → ℕ // IsRedRankSeq k r},
        q ^ ((List.finRange m).map r.1).sum *
          t ^ KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r.1) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [KDyckPath.area_redRankEquiv_symm, Fin.sum_univ_def]; rfl
  dsimp only [Equiv.toEmbedding_apply]; rw [hcongr]
  change (Multiset.map (fun r : {r : Fin m → ℕ // IsRedRankSeq k r} ↦
    q ^ ((List.finRange m).map r.1).sum *
      t ^ KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r.1))
    (Multiset.ofList ((KDyckPath.redRankList k).attach.map fun ⟨r, hr⟩ ↦
      ⟨r, KDyckPath.mem_redRankList_iff.mp hr⟩))).sum = _
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  have h1 :
      List.map
        ((fun r : {r : Fin m → ℕ // IsRedRankSeq k r} ↦
          q ^ ((List.finRange m).map r.1).sum *
            t ^ KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r.1)) ∘
          fun x : {r // r ∈ KDyckPath.redRankList k} ↦
            ⟨x.1, KDyckPath.mem_redRankList_iff.mp x.2⟩)
        (KDyckPath.redRankList k).attach =
      ((KDyckPath.redRankList k).attach.map Subtype.val).map (fun r ↦
        q ^ ((List.finRange m).map r).sum *
          t ^ KDyckPath.bounceOfEastRun k (KDyckPath.eastRunOfRedRank k r)) := by
    rw [List.map_map]; rfl
  rw [h1]
  change (((KDyckPath.redRankList k).attach.unattach).map _).sum = _
  rw [List.unattach_attach, areaBouncePairs, List.map_map]; rfl

private lemma perm_sum_eq {M : Type*} [AddCommMonoid M] {l₁ l₂ : List M} (h : List.Perm l₁ l₂) :
    l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma pairs_sum_symm_of_perm {L : List (ℕ × ℕ)} (hp : List.Perm L (L.map Prod.swap))
    {R : Type*} [CommSemiring R] (q t : R) :
    ((L.map fun p ↦ q ^ p.1 * t ^ p.2).sum) = ((L.map fun p ↦ t ^ p.1 * q ^ p.2).sum) := by
  rw [perm_sum_eq (hp.map fun p : ℕ × ℕ ↦ q ^ p.1 * t ^ p.2), List.map_map]
  have hfn : ((fun p : ℕ × ℕ ↦ q ^ p.1 * t ^ p.2) ∘ Prod.swap) =
      fun p : ℕ × ℕ ↦ t ^ p.1 * q ^ p.2 := funext fun p ↦ mul_comm (q ^ p.2) (t ^ p.1)
  rw [hfn]

private lemma refinedQtCatalanPoly_symm_of_perm {m : ℕ} {k : Fin m → ℕ}
    (hp : List.Perm (areaBouncePairs k) ((areaBouncePairs k).map Prod.swap)) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly k) =
      refinedQtCatalanPoly k := by
  rw [refinedQtCatalanPoly_symm_iff_int, refinedQtCatalan_eq_pairs_sum,
    refinedQtCatalan_eq_pairs_sum]
  exact pairs_sum_symm_of_perm hp _ _

private lemma perm_1a11 (a : ℕ) : ([1, a, 1, 1] : List ℕ).Perm [a, 1, 1, 1] :=
  List.Perm.swap a 1 [1, 1]

private lemma perm_11a1 (a : ℕ) : ([1, 1, a, 1] : List ℕ).Perm [a, 1, 1, 1] :=
  (List.Perm.cons 1 (List.Perm.swap a 1 [1])).trans (perm_1a11 a)

private lemma perm_111a (a : ℕ) : ([1, 1, 1, a] : List ℕ).Perm [a, 1, 1, 1] :=
  (List.Perm.cons 1 (List.Perm.cons 1 (List.Perm.swap a 1 []))).trans (perm_11a1 a)

private lemma partitionVectors_hook4 {a : ℕ} (ha : 1 < a) :
    (partitionVectors [a, 1, 1, 1] : Finset (Fin 4 → ℕ)) =
      {![a, 1, 1, 1], ![1, a, 1, 1], ![1, 1, a, 1], ![1, 1, 1, a]} := by
  ext k
  simp only [mem_partitionVectors_iff, Finset.mem_insert, Finset.mem_singleton]
  have hof : List.ofFn k = [k 0, k 1, k 2, k 3] := by simp [List.ofFn_succ]
  rw [hof]
  constructor
  · intro hp
    have hsum : ([k 0, k 1, k 2, k 3] : List ℕ).sum = ([a, 1, 1, 1] : List ℕ).sum := hp.sum_eq
    have hge : ∀ i : Fin 4, 1 ≤ k i := fun i ↦ by
      have hm : k i ∈ [a, 1, 1, 1] :=
        hp.mem_iff.mp (by rw [← hof]; exact List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    have h0 := hge 0; have h1 := hge 1; have h2 := hge 2; have h3 := hge 3
    have hmema : a ∈ [k 0, k 1, k 2, k 3] := hp.mem_iff.mpr (by simp)
    simp only [List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hsum hmema
    rcases hmema with h | h | h | h
    · left; ext i; fin_cases i <;> simp <;> omega
    · right; left; ext i; fin_cases i <;> simp <;> omega
    · right; right; left; ext i; fin_cases i <;> simp <;> omega
    · right; right; right; ext i; fin_cases i <;> simp <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact List.Perm.refl _
    · exact perm_1a11 a
    · exact perm_11a1 a
    · exact perm_111a a

private lemma partitionQtCatalan_111a_eq {R : Type*} [Semiring R] (a : ℕ) (q t : R) :
    partitionQtCatalan [1, 1, 1, a] q t = partitionQtCatalan [a, 1, 1, 1] q t := by
  have hpv : (partitionVectors [1, 1, 1, a] : Finset (Fin 4 → ℕ)) =
      partitionVectors [a, 1, 1, 1] := by
    ext k; simp only [mem_partitionVectors_iff]
    exact ⟨fun h ↦ h.trans (perm_111a a), fun h ↦ h.trans (perm_111a a).symm⟩
  rw [partitionQtCatalan_def, partitionQtCatalan_def]
  exact congrArg (fun s : Finset (Fin 4 → ℕ) ↦ ∑ k ∈ s, refinedQtCatalan k q t) hpv

private lemma partitionQtCatalan_hook4_four_terms {R : Type*} [Semiring R] {a : ℕ} (ha : 1 < a)
    (q t : R) :
    partitionQtCatalan [a, 1, 1, 1] q t =
      refinedQtCatalan ![a, 1, 1, 1] q t +
        (refinedQtCatalan ![1, a, 1, 1] q t +
          (refinedQtCatalan ![1, 1, a, 1] q t + refinedQtCatalan ![1, 1, 1, a] q t)) := by
  classical
  have h1 : (![a, 1, 1, 1] : Fin 4 → ℕ) ∉
      ({![1, a, 1, 1], ![1, 1, a, 1], ![1, 1, 1, a]} : Finset (Fin 4 → ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congrFun h 0; simp at this; omega,
      fun h ↦ by have := congrFun h 0; simp at this; omega,
      fun h ↦ by have := congrFun h 0; simp at this; omega⟩
  have h2 : (![1, a, 1, 1] : Fin 4 → ℕ) ∉
      ({![1, 1, a, 1], ![1, 1, 1, a]} : Finset (Fin 4 → ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congrFun h 1; simp at this; omega,
      fun h ↦ by have := congrFun h 1; simp at this; omega⟩
  have h3 : (![1, 1, a, 1] : Fin 4 → ℕ) ≠ ![1, 1, 1, a] := fun h ↦ by
    have := congrFun h 2; simp at this; omega
  have hpv := congrArg (fun s : Finset (Fin 4 → ℕ) ↦ ∑ k ∈ s, refinedQtCatalan k q t)
    (partitionVectors_hook4 ha)
  rw [partitionQtCatalan_def]; exact hpv.trans (by
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3])

private lemma partitionQtCatalan_hook4_sum {R : Type*} [Semiring R] {a : ℕ} (ha : 1 < a)
    (q t : R) :
    partitionQtCatalan [a, 1, 1, 1] q t =
      (((areaBouncePairs ![a, 1, 1, 1] ++ areaBouncePairs ![1, a, 1, 1] ++
          areaBouncePairs ![1, 1, a, 1] ++ areaBouncePairs ![1, 1, 1, a]).map
        fun p ↦ q ^ p.1 * t ^ p.2).sum) := by
  rw [partitionQtCatalan_hook4_four_terms ha]
  simp only [refinedQtCatalan_eq_pairs_sum, List.map_append, List.sum_append, add_assoc]

/-- $C_{(1, 1, 1, 3)}(X_0, X_1)$ is symmetric under swapping $X_0$ and $X_1$. -/
theorem refinedQtCatalanPoly_1113_symm :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![1, 1, 1, 3]) =
      refinedQtCatalanPoly ![1, 1, 1, 3] :=
  refinedQtCatalanPoly_symm_of_perm (by decide)

/-- $C_{(3, 1, 1, 1)}(X_0, X_1)$ is symmetric under swapping $X_0$ and $X_1$. -/
theorem refinedQtCatalanPoly_3111_symm :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![3, 1, 1, 1]) =
      refinedQtCatalanPoly ![3, 1, 1, 1] :=
  refinedQtCatalanPoly_symm_of_perm (by decide)

/-- $C_{(1, 1, 3, 1)}(q, t)$ is not $q,t$-symmetric, witnessed at $(q, t) = (2, 3)$ in
$\mathbb{Z}$. -/
theorem not_symm_refinedQtCatalan_1131 :
    refinedQtCatalan ![1, 1, 3, 1] (2 : ℤ) (3 : ℤ) ≠
      refinedQtCatalan ![1, 1, 3, 1] (3 : ℤ) (2 : ℤ) := by
  rw [refinedQtCatalan_eq_pairs_sum, refinedQtCatalan_eq_pairs_sum]; decide

/-- Polynomial-level asymmetry of $C_{(1, 1, 3, 1)}(X_0, X_1)$. -/
theorem not_symm_refinedQtCatalanPoly_1131 :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![1, 1, 3, 1]) ≠
      refinedQtCatalanPoly ![1, 1, 3, 1] :=
  fun h ↦ not_symm_refinedQtCatalan_1131 (refinedQtCatalan_symm_of_poly_symm h (2 : ℤ) (3 : ℤ))

/-- $C_{(1, 3, 1, 1)}(q, t)$ is not $q,t$-symmetric, witnessed at $(q, t) = (2, 3)$ in
$\mathbb{Z}$. -/
theorem not_symm_refinedQtCatalan_1311 :
    refinedQtCatalan ![1, 3, 1, 1] (2 : ℤ) (3 : ℤ) ≠
      refinedQtCatalan ![1, 3, 1, 1] (3 : ℤ) (2 : ℤ) := by
  rw [refinedQtCatalan_eq_pairs_sum, refinedQtCatalan_eq_pairs_sum]; decide

/-- Polynomial-level asymmetry of $C_{(1, 3, 1, 1)}(X_0, X_1)$. -/
theorem not_symm_refinedQtCatalanPoly_1311 :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![1, 3, 1, 1]) ≠
      refinedQtCatalanPoly ![1, 3, 1, 1] :=
  fun h ↦ not_symm_refinedQtCatalan_1311 (refinedQtCatalan_symm_of_poly_symm h (2 : ℤ) (3 : ℤ))

/-- Partition $q,t$-Catalan polynomial $C_{[3, 1, 1, 1]}(q, t)$ is not $q,t$-symmetric, witnessed
at $(q, t) = (2, 3)$ in $\mathbb{Z}$ since the asymmetries of $(1, 3, 1, 1)$ and $(1, 1, 3, 1)$
do not cancel. -/
theorem not_symm_partitionQtCatalan_3111 :
    partitionQtCatalan [3, 1, 1, 1] (2 : ℤ) (3 : ℤ) ≠
      partitionQtCatalan [3, 1, 1, 1] (3 : ℤ) (2 : ℤ) := by
  have hs1 := refinedQtCatalan_symm_of_poly_symm refinedQtCatalanPoly_3111_symm (2 : ℤ) (3 : ℤ)
  have hs2 := refinedQtCatalan_symm_of_poly_symm refinedQtCatalanPoly_1113_symm (2 : ℤ) (3 : ℤ)
  have hmid :
      refinedQtCatalan ![1, 3, 1, 1] (2 : ℤ) (3 : ℤ) +
          refinedQtCatalan ![1, 1, 3, 1] (2 : ℤ) (3 : ℤ) ≠
        refinedQtCatalan ![1, 3, 1, 1] (3 : ℤ) (2 : ℤ) +
          refinedQtCatalan ![1, 1, 3, 1] (3 : ℤ) (2 : ℤ) := by
    rw [refinedQtCatalan_eq_pairs_sum, refinedQtCatalan_eq_pairs_sum,
      refinedQtCatalan_eq_pairs_sum, refinedQtCatalan_eq_pairs_sum]
    decide
  rw [partitionQtCatalan_hook4_four_terms (by decide),
    partitionQtCatalan_hook4_four_terms (by decide)]
  omega

/-- Polynomial-level asymmetry of $C_{[3, 1, 1, 1]}(X_0, X_1)$. -/
theorem not_symm_partitionQtCatalanPoly_3111 :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (partitionQtCatalanPoly [3, 1, 1, 1]) ≠
      partitionQtCatalanPoly [3, 1, 1, 1] := fun h ↦
  not_symm_partitionQtCatalan_3111 (partitionQtCatalan_symm_of_poly_symm h (2 : ℤ) (3 : ℤ))

/-- Polynomial-level asymmetry of $C_{[1, 1, 1, 3]}(X_0, X_1)$. -/
theorem not_symm_partitionQtCatalanPoly_1113 :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (partitionQtCatalanPoly [1, 1, 1, 3]) ≠
      partitionQtCatalanPoly [1, 1, 1, 3] := by
  rw [partitionQtCatalanPoly_def, partitionQtCatalan_111a_eq, ← partitionQtCatalanPoly_def]
  exact not_symm_partitionQtCatalanPoly_3111

/-- $C_{(1, 1, 1, 2)}(X_0, X_1)$ is symmetric under swapping $X_0$ and $X_1$. -/
theorem refinedQtCatalanPoly_1112_symm :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![1, 1, 1, 2]) =
      refinedQtCatalanPoly ![1, 1, 1, 2] :=
  refinedQtCatalanPoly_symm_of_perm (by decide)

/-- $C_{(2, 1, 1, 1)}(X_0, X_1)$ is symmetric under swapping $X_0$ and $X_1$. -/
theorem refinedQtCatalanPoly_2111_symm :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![2, 1, 1, 1]) =
      refinedQtCatalanPoly ![2, 1, 1, 1] :=
  refinedQtCatalanPoly_symm_of_perm (by decide)

/-- $C_{(1, 2, 1, 1)}(q, t)$ is not $q,t$-symmetric, witnessed at $(q, t) = (2, 3)$ in
$\mathbb{Z}$. -/
theorem not_symm_refinedQtCatalan_1211 :
    refinedQtCatalan ![1, 2, 1, 1] (2 : ℤ) (3 : ℤ) ≠
      refinedQtCatalan ![1, 2, 1, 1] (3 : ℤ) (2 : ℤ) := by
  rw [refinedQtCatalan_eq_pairs_sum, refinedQtCatalan_eq_pairs_sum]; decide

/-- Polynomial-level asymmetry of $C_{(1, 2, 1, 1)}(X_0, X_1)$. -/
theorem not_symm_refinedQtCatalanPoly_1211 :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (refinedQtCatalanPoly ![1, 2, 1, 1]) ≠
      refinedQtCatalanPoly ![1, 2, 1, 1] :=
  fun h ↦ not_symm_refinedQtCatalan_1211 (refinedQtCatalan_symm_of_poly_symm h (2 : ℤ) (3 : ℤ))

/-- Partition $q,t$-Catalan polynomial $C_{[2, 1, 1, 1]}(X_0, X_1)$ is symmetric under swapping
$X_0$ and $X_1$, confirming `XinZhangNearRectangularConjecture` at $(n, a, s) = (4, 1, 1)$. -/
theorem partitionQtCatalanPoly_2111_symm :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (partitionQtCatalanPoly [2, 1, 1, 1]) =
      partitionQtCatalanPoly [2, 1, 1, 1] := by
  have heq : ∀ q t : MvPolynomial (Fin 2) ℕ,
      partitionQtCatalan [2, 1, 1, 1] q t = partitionQtCatalan [2, 1, 1, 1] t q := fun q t ↦ by
    rw [partitionQtCatalan_hook4_sum (by decide), partitionQtCatalan_hook4_sum (by decide)]
    exact pairs_sum_symm_of_perm (by decide) q t
  let xVec : Fin 2 → MvPolynomial (Fin 2) ℕ := ![MvPolynomial.X 0, MvPolynomial.X 1]
  have hswap : (xVec ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![MvPolynomial.X 1, MvPolynomial.X 0] := by
    ext i; fin_cases i <;> rfl
  have heta : ∀ p : MvPolynomial (Fin 2) ℕ, MvPolynomial.eval₂ MvPolynomial.C xVec p = p :=
    fun p ↦ by
      have hx : xVec = MvPolynomial.X := by ext i; fin_cases i <;> rfl
      rw [hx, MvPolynomial.eval₂_eta]
  calc MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (partitionQtCatalanPoly [2, 1, 1, 1])
      = MvPolynomial.eval₂ MvPolynomial.C (xVec ∘ ⇑(Equiv.swap (0 : Fin 2) 1))
          (partitionQtCatalanPoly [2, 1, 1, 1]) := by
        rw [← MvPolynomial.eval₂_rename, heta]
    _ = partitionQtCatalan [2, 1, 1, 1] (MvPolynomial.X 1) (MvPolynomial.X 0) := by
        rw [hswap, eval₂_partitionQtCatalanPoly]
    _ = partitionQtCatalanPoly [2, 1, 1, 1] :=
        (heq (MvPolynomial.X 0) (MvPolynomial.X 1)).symm

/-- Polynomial-level symmetry of $C_{[1, 1, 1, 2]}(X_0, X_1)$. -/
theorem partitionQtCatalanPoly_1112_symm :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (partitionQtCatalanPoly [1, 1, 1, 2]) =
      partitionQtCatalanPoly [1, 1, 1, 2] := by
  rw [partitionQtCatalanPoly_def, partitionQtCatalan_111a_eq, ← partitionQtCatalanPoly_def]
  exact partitionQtCatalanPoly_2111_symm

/-- Commutative-semiring symmetry $C_{[2, 1, 1, 1]}(q, t) = C_{[2, 1, 1, 1]}(t, q)$. -/
theorem partitionQtCatalan_2111_symm {R : Type*} [CommSemiring R] (q t : R) :
    partitionQtCatalan [2, 1, 1, 1] q t = partitionQtCatalan [2, 1, 1, 1] t q :=
  partitionQtCatalan_symm_of_poly_symm partitionQtCatalanPoly_2111_symm q t

end XinZhangExamples

section OtherGeneralizations

/-- Explicit evaluation $C_{(1, 2, 1)}(q, t) = q^4 + q^3 t + q^2 t^2 + q t^3 + t^4 + q^2 t +
q t^2$ over any semiring `R`. -/
theorem refinedQtCatalan_121 {R : Type*} [Semiring R] (q t : R) :
    refinedQtCatalan ![1, 2, 1] q t =
      q ^ 4 + q ^ 3 * t + q ^ 2 * t ^ 2 + q * t ^ 3 + t ^ 4 + q ^ 2 * t + q * t ^ 2 := by
  have hp : List.Perm (areaBouncePairs ![1, 2, 1])
      [(0, 4), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (4, 0)] := by decide
  rw [refinedQtCatalan_eq_pairs_sum, perm_sum_eq (hp.map fun p : ℕ × ℕ ↦ q ^ p.1 * t ^ p.2)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero,
    pow_one, one_mul, mul_one]; abel

end OtherGeneralizations

end Papers.arxiv_2407_21226
