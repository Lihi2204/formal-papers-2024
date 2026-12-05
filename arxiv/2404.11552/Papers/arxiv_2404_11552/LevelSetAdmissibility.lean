module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Abhishek, Thilo Strauss, Taufiquar
   Khan, "Simultaneous Estimation of Piecewise Constant Coefficients in Elliptic PDEs via
   Bayesian Level-Set Methods", arXiv:2404.11552 (v1), https://arxiv.org/abs/2404.11552.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Prestability
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2404_11552.LevelSetPrior
public import Papers.arxiv_2404_11552.MeasurementOperator

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Admissible Level-Set Coefficients and Block-Diagonal Observation Covariance Norm

This module establishes two foundational bridges for Section 5 (`ForwardPotential`,
`BayesianPosterior`):
1. Proves that `levelSetMap D S bgVal u` belongs to the admissible parameter space
   $\mathcal{A}(\Omega)$ (`IsAdmissibleParameter D`) for every continuous level-set function
   $u \in C(\overline{\Omega})$ when $0 < \mathrm{bgVal}$ (Section 4).
2. Defines the block-diagonal observation noise covariance $\Gamma = \mathrm{diag}(\Gamma_0, \dots,
   \Gamma_0)$ (Eq. `(2.7)`), the precision inner product
   $\langle \cdot, \cdot \rangle_\Gamma$ and norm $|\cdot|_\Gamma = \|\Gamma^{-1/2} \cdot\|$,
   and proves their quadratic precision identity, Cauchy–Schwarz bound, continuity, and
   equivalence with the standard Euclidean norm.

## Main declarations

* `Papers.«arxiv-2404.11552».isAdmissibleParameter_levelSetMap`: every level-set coefficient map
  `levelSetMap D S bgVal u` lies in $\mathcal{A}(\Omega)$.
* `Papers.«arxiv-2404.11552».blockDiagCov`, `Papers.«arxiv-2404.11552».posDef_blockDiagCov`:
  block-diagonal observation covariance $\Gamma = \mathrm{diag}(\Gamma_0, \dots, \Gamma_0)$.
* `Papers.«arxiv-2404.11552».gammaInner`, `Papers.«arxiv-2404.11552».gammaNorm`,
  `Papers.«arxiv-2404.11552».gammaNorm_equiv`: precision inner product, precision norm, and
  norm equivalence on $\mathbb{R}^{L \times J}$.

## Source correspondence

* `interacttfssample.tex`:
  Section 2 (Eq. `(2.7)`), Section 4, and Section 5 (Eq. `(5.3)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11552

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

section LevelSetAdmissibility

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private inductive LevelSetPieceIdx (M : ℕ) : Type
  | thr (j : Fin (M + 1)) : LevelSetPieceIdx M
  | strip (i : Fin M) : LevelSetPieceIdx M
  | below : LevelSetPieceIdx M
  | above : LevelSetPieceIdx M
  deriving DecidableEq

private def levelSetPieceIdxEquivFin (M : ℕ) : LevelSetPieceIdx M ≃ Fin (M + 1 + (M + 2)) :=
  let e1 : LevelSetPieceIdx M ≃ Fin (M + 1) ⊕ (Fin M ⊕ Fin 2) :=
    { toFun := fun
        | .thr j => Sum.inl j
        | .strip i => Sum.inr (Sum.inl i)
        | .below => Sum.inr (Sum.inr 0)
        | .above => Sum.inr (Sum.inr 1)
      invFun := fun
        | Sum.inl j => .thr j
        | Sum.inr (Sum.inl i) => .strip i
        | Sum.inr (Sum.inr 0) => .below
        | Sum.inr (Sum.inr 1) => .above
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by
        rcases x with j | (i | k)
        · rfl
        · rfl
        · rcases k with ⟨_ | _ | k, hk⟩
          · rfl
          · rfl
          · omega }
  e1.trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

private lemma isOpen_omega_inter_sublevel {L : ℕ} (D : ElectrodeDomain E L)
    (u : C(closure D.omega.carrier, ℝ)) {s : Set ℝ} (hs : IsOpen s) :
    IsOpen {x : Amb E | ∃ hx : x ∈ D.omega.carrier, u ⟨x, subset_closure hx⟩ ∈ s} := by
  have hpre : IsOpen (u ⁻¹' s) := hs.preimage u.continuous
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hpre
  have heq : {x : Amb E | ∃ hx : x ∈ D.omega.carrier, u ⟨x, subset_closure hx⟩ ∈ s} =
      D.omega.carrier ∩ W := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hx, hux⟩
      refine ⟨hx, ?_⟩
      have hsub : (⟨x, subset_closure hx⟩ : closure D.omega.carrier) ∈ Subtype.val ⁻¹' W := by
        rw [hW_eq]
        exact hux
      exact hsub
    · rintro ⟨hx, hxW⟩
      refine ⟨hx, ?_⟩
      have hsub : (⟨x, subset_closure hx⟩ : closure D.omega.carrier) ∈ u ⁻¹' s := by
        rw [← hW_eq]
        exact hxW
      exact hsub
  rw [heq]
  exact D.omega.isOpen.inter hW_open

private def levelSetPiece {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure D.omega.carrier, ℝ)) : LevelSetPieceIdx M → Opens (Amb E)
  | .thr j => Opens.interior
      {x : Amb E | ∃ hx : x ∈ D.omega.carrier, u ⟨x, subset_closure hx⟩ = S.thresholds j}
  | .strip i =>
      ⟨{x : Amb E | ∃ hx : x ∈ D.omega.carrier,
          u ⟨x, subset_closure hx⟩ ∈ Ioo (S.thresholds i.castSucc) (S.thresholds i.succ)},
        isOpen_omega_inter_sublevel D u isOpen_Ioo⟩
  | .below =>
      ⟨{x : Amb E | ∃ hx : x ∈ D.omega.carrier,
          u ⟨x, subset_closure hx⟩ ∈ Iio (S.thresholds 0)},
        isOpen_omega_inter_sublevel D u isOpen_Iio⟩
  | .above =>
      ⟨{x : Amb E | ∃ hx : x ∈ D.omega.carrier,
          u ⟨x, subset_closure hx⟩ ∈ Ioi (S.thresholds (Fin.last M))},
        isOpen_omega_inter_sublevel D u isOpen_Ioi⟩

private lemma levelSetPiece_subset {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure D.omega.carrier, ℝ)) (idx : LevelSetPieceIdx M) :
    (levelSetPiece D S u idx : Set (Amb E)) ⊆ D.omega.carrier := by
  cases idx with
  | thr j =>
    intro x hx
    exact (interior_subset hx).1
  | strip i =>
    intro x hx
    exact hx.1
  | below =>
    intro x hx
    exact hx.1
  | above =>
    intro x hx
    exact hx.1

private lemma levelSetPiece_mem_val {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure D.omega.carrier, ℝ)) {x : Amb E} {idx : LevelSetPieceIdx M}
    (hx : x ∈ (levelSetPiece D S u idx : Set (Amb E))) :
    ∃ hxΩ : x ∈ D.omega.carrier,
      match idx with
      | .thr j => u ⟨x, subset_closure hxΩ⟩ = S.thresholds j
      | .strip i => S.thresholds i.castSucc < u ⟨x, subset_closure hxΩ⟩ ∧
          u ⟨x, subset_closure hxΩ⟩ < S.thresholds i.succ
      | .below => u ⟨x, subset_closure hxΩ⟩ < S.thresholds 0
      | .above => S.thresholds (Fin.last M) < u ⟨x, subset_closure hxΩ⟩ := by
  cases idx with
  | thr j => exact interior_subset hx
  | strip i => exact hx
  | below => exact hx
  | above => exact hx

private lemma levelSetPiece_pairwise_disjoint {L M : ℕ} (D : ElectrodeDomain E L)
    (S : LevelSetSpec M) (u : C(closure D.omega.carrier, ℝ)) :
    Pairwise fun idx₁ idx₂ ↦
      Disjoint (levelSetPiece D S u idx₁ : Set (Amb E))
        (levelSetPiece D S u idx₂ : Set (Amb E)) := by
  intro idx₁ idx₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨hxΩ₁, h₁⟩ := levelSetPiece_mem_val D S u hx₁
  obtain ⟨hxΩ₂, h₂⟩ := levelSetPiece_mem_val D S u hx₂
  cases idx₁ with
  | thr j₁ =>
    cases idx₂ with
    | thr j₂ =>
      have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg LevelSetPieceIdx.thr h)
      exact hj (S.strictMono_thresholds.injective (h₁.symm.trans h₂))
    | strip i₂ =>
      rcases le_or_gt j₁ i₂.castSucc with hle | hlt
      · have := S.strictMono_thresholds.monotone hle
        linarith [h₁, h₂.1]
      · have hle' : i₂.succ ≤ j₁ := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
        have := S.strictMono_thresholds.monotone hle'
        linarith [h₁, h₂.2]
    | below =>
      have := S.strictMono_thresholds.monotone (Fin.zero_le j₁)
      linarith [h₁, h₂]
    | above =>
      have := S.strictMono_thresholds.monotone (Fin.le_last j₁)
      linarith [h₁, h₂]
  | strip i₁ =>
    cases idx₂ with
    | thr j₂ =>
      rcases le_or_gt j₂ i₁.castSucc with hle | hlt
      · have := S.strictMono_thresholds.monotone hle
        linarith [h₁.1, h₂]
      · have hle' : i₁.succ ≤ j₂ := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
        have := S.strictMono_thresholds.monotone hle'
        linarith [h₁.2, h₂]
    | strip i₂ =>
      have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg LevelSetPieceIdx.strip h)
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : i₁.succ ≤ i₂.castSucc :=
          Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
        have := S.strictMono_thresholds.monotone hle
        linarith [h₁.2, h₂.1]
      · have hle : i₂.succ ≤ i₁.castSucc :=
          Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
        have := S.strictMono_thresholds.monotone hle
        linarith [h₁.1, h₂.2]
    | below =>
      have := S.strictMono_thresholds.monotone (Fin.zero_le i₁.castSucc)
      linarith [h₁.1, h₂]
    | above =>
      have := S.strictMono_thresholds.monotone (Fin.le_last i₁.succ)
      linarith [h₁.2, h₂]
  | below =>
    cases idx₂ with
    | thr j₂ =>
      have := S.strictMono_thresholds.monotone (Fin.zero_le j₂)
      linarith [h₁, h₂]
    | strip i₂ =>
      have := S.strictMono_thresholds.monotone (Fin.zero_le i₂.castSucc)
      linarith [h₁, h₂.1]
    | below => exact hne rfl
    | above =>
      have := S.strictMono_thresholds.monotone (Fin.zero_le (Fin.last M))
      linarith [h₁, h₂]
  | above =>
    cases idx₂ with
    | thr j₂ =>
      have := S.strictMono_thresholds.monotone (Fin.le_last j₂)
      linarith [h₁, h₂]
    | strip i₂ =>
      have := S.strictMono_thresholds.monotone (Fin.le_last i₂.succ)
      linarith [h₁, h₂.2]
    | below =>
      have := S.strictMono_thresholds.monotone (Fin.zero_le (Fin.last M))
      linarith [h₁, h₂]
    | above => exact hne rfl

private lemma levelSetPiece_const {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure D.omega.carrier, ℝ)) (idx : LevelSetPieceIdx M) :
    ∃ c : ℝ, ∀ x ∈ (levelSetPiece D S u idx : Set (Amb E)), levelSetMap D S bgVal u x = c := by
  cases idx with
  | thr j =>
    by_cases hj : (j : ℕ) < M
    · refine ⟨S.values ⟨j, hj⟩, fun x hx ↦ ?_⟩
      obtain ⟨hxΩ, hux⟩ := levelSetPiece_mem_val D S u hx
      have hreg : x ∈ levelSetRegion D S u ⟨j, hj⟩ := by
        refine (mem_levelSetRegion_iff D S u ⟨j, hj⟩ x).mpr ⟨hxΩ, ?_, ?_⟩
        · rw [show (⟨j, hj⟩ : Fin M).castSucc = j from Fin.ext rfl]
          exact hux.symm.le
        · rw [hux]
          exact S.strictMono_thresholds
            (Fin.lt_def.mpr (Nat.lt_succ_self j) : j < (⟨j, hj⟩ : Fin M).succ)
      exact levelSetMap_eq_of_mem_region D S bgVal u hreg
    · refine ⟨bgVal, fun x hx ↦ ?_⟩
      obtain ⟨hxΩ, hux⟩ := levelSetPiece_mem_val D S u hx
      have hj_last : j = Fin.last M := Fin.ext (by simp; have := j.isLt; omega)
      have hout : ∀ i : Fin M, x ∉ levelSetRegion D S u i := by
        intro i hi
        obtain ⟨_, _, hhi⟩ := (mem_levelSetRegion_iff D S u i x).mp hi
        have hle := S.strictMono_thresholds.monotone (Fin.le_last i.succ)
        rw [hux, hj_last] at hhi
        linarith
      exact levelSetMap_eq_bgVal D S bgVal u hxΩ hout
  | strip i =>
    refine ⟨S.values i, fun x hx ↦ ?_⟩
    obtain ⟨hxΩ, hlo, hhi⟩ := levelSetPiece_mem_val D S u hx
    exact levelSetMap_eq_of_mem_region D S bgVal u
      ((mem_levelSetRegion_iff D S u i x).mpr ⟨hxΩ, hlo.le, hhi⟩)
  | below =>
    refine ⟨bgVal, fun x hx ↦ ?_⟩
    obtain ⟨hxΩ, hlt⟩ := levelSetPiece_mem_val D S u hx
    have hout : ∀ i : Fin M, x ∉ levelSetRegion D S u i := by
      intro i hi
      obtain ⟨_, hlo, _⟩ := (mem_levelSetRegion_iff D S u i x).mp hi
      have hle := S.strictMono_thresholds.monotone (Fin.zero_le i.castSucc)
      linarith
    exact levelSetMap_eq_bgVal D S bgVal u hxΩ hout
  | above =>
    refine ⟨bgVal, fun x hx ↦ ?_⟩
    obtain ⟨hxΩ, hgt⟩ := levelSetPiece_mem_val D S u hx
    have hout : ∀ i : Fin M, x ∉ levelSetRegion D S u i := by
      intro i hi
      obtain ⟨_, _, hhi⟩ := (mem_levelSetRegion_iff D S u i x).mp hi
      have hle := S.strictMono_thresholds.monotone (Fin.le_last i.succ)
      linarith
    exact levelSetMap_eq_bgVal D S bgVal u hxΩ hout

private lemma mem_levelSetPiece_of_not_mem_range {L M : ℕ} (D : ElectrodeDomain E L)
    (S : LevelSetSpec M) (u : C(closure D.omega.carrier, ℝ)) {y : Amb E}
    (hy : y ∈ D.omega.carrier) (hnot : u ⟨y, subset_closure hy⟩ ∉ Set.range S.thresholds) :
    ∃ idx : LevelSetPieceIdx M, y ∈ (levelSetPiece D S u idx : Set (Amb E)) := by
  let val := u ⟨y, subset_closure hy⟩
  by_cases h0 : val < S.thresholds 0
  · exact ⟨.below, hy, h0⟩
  · push Not at h0
    by_cases hM : S.thresholds (Fin.last M) < val
    · exact ⟨.above, hy, hM⟩
    · push Not at hM
      have h0_lt : S.thresholds 0 < val := lt_of_le_of_ne h0 fun h ↦ hnot ⟨0, h⟩
      have hM_lt : val < S.thresholds (Fin.last M) :=
        lt_of_le_of_ne hM fun h ↦ hnot ⟨Fin.last M, h.symm⟩
      let s : Finset (Fin (M + 1)) := Finset.univ.filter fun j ↦ S.thresholds j ≤ val
      have hs_ne : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩⟩
      let j₀ : Fin (M + 1) := s.max' hs_ne
      have hj₀_le : S.thresholds j₀ ≤ val := (Finset.mem_filter.mp (Finset.max'_mem s hs_ne)).2
      have hj₀_ne : j₀ ≠ Fin.last M := by
        intro heq
        rw [heq] at hj₀_le
        linarith
      have hj₀_lt : (j₀ : ℕ) < M :=
        lt_of_le_of_ne (Nat.le_of_lt_succ j₀.isLt) fun h ↦ hj₀_ne (Fin.ext h)
      let i : Fin M := ⟨j₀, hj₀_lt⟩
      have hi_cast : i.castSucc = j₀ := Fin.ext rfl
      have hi_succ_not : i.succ ∉ s := by
        intro hmem
        have hle := Finset.le_max' s i.succ hmem
        have hlt : j₀ < i.succ := Fin.lt_def.mpr (Nat.lt_succ_self _)
        exact not_lt_of_ge hle hlt
      have hhi : val < S.thresholds i.succ := by
        by_contra hnot_lt
        push Not at hnot_lt
        exact hi_succ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_lt⟩)
      have hlo : S.thresholds i.castSucc < val := by
        rw [hi_cast]
        exact lt_of_le_of_ne hj₀_le fun h ↦ hnot ⟨j₀, h⟩
      exact ⟨.strip i, hy, hlo, hhi⟩

private lemma exists_midpoint_not_mem_range {M : ℕ} (S : LevelSetSpec M)
    {j₀ j₁ : Fin (M + 1)} (hne : j₀ ≠ j₁) :
    ∃ mid : ℝ, mid ∉ Set.range S.thresholds ∧
      ((S.thresholds j₀ < mid ∧ mid < S.thresholds j₁) ∨
        (S.thresholds j₁ < mid ∧ mid < S.thresholds j₀)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let j₀_succ : Fin (M + 1) := ⟨j₀ + 1, by
      have : (j₀ : ℕ) < j₁ := hlt
      have := j₁.isLt
      omega⟩
    let mid := (S.thresholds j₀ + S.thresholds j₀_succ) / 2
    have hlt_succ : j₀ < j₀_succ := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have hle_j1 : j₀_succ ≤ j₁ := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
    have hc0 : S.thresholds j₀ < S.thresholds j₀_succ := S.strictMono_thresholds hlt_succ
    have hc1 : S.thresholds j₀_succ ≤ S.thresholds j₁ := S.strictMono_thresholds.monotone hle_j1
    refine ⟨mid, ?_, Or.inl ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩⟩
    rintro ⟨k, hk⟩
    rcases le_or_gt k j₀ with hkj | hjk
    · have := S.strictMono_thresholds.monotone hkj
      dsimp [mid] at hk; linarith
    · have hle_k : j₀_succ ≤ k := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hjk))
      have := S.strictMono_thresholds.monotone hle_k
      dsimp [mid] at hk; linarith
  · let j₁_succ : Fin (M + 1) := ⟨j₁ + 1, by
      have : (j₁ : ℕ) < j₀ := hgt
      have := j₀.isLt
      omega⟩
    let mid := (S.thresholds j₁ + S.thresholds j₁_succ) / 2
    have hlt_succ : j₁ < j₁_succ := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have hle_j0 : j₁_succ ≤ j₀ := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
    have hc0 : S.thresholds j₁ < S.thresholds j₁_succ := S.strictMono_thresholds hlt_succ
    have hc1 : S.thresholds j₁_succ ≤ S.thresholds j₀ := S.strictMono_thresholds.monotone hle_j0
    refine ⟨mid, ?_, Or.inr ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩⟩
    rintro ⟨k, hk⟩
    rcases le_or_gt k j₁ with hkj | hjk
    · have := S.strictMono_thresholds.monotone hkj
      dsimp [mid] at hk; linarith
    · have hle_k : j₁_succ ≤ k := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hjk))
      have := S.strictMono_thresholds.monotone hle_k
      dsimp [mid] at hk; linarith

private lemma closure_iUnion_levelSetPiece {L M : ℕ} (D : ElectrodeDomain E L)
    (S : LevelSetSpec M) (u : C(closure D.omega.carrier, ℝ)) :
    closure D.omega.carrier =
      ⋃ idx : LevelSetPieceIdx M, closure (levelSetPiece D S u idx : Set (Amb E)) := by
  have : Finite (LevelSetPieceIdx M) :=
    Equiv.finite_iff (levelSetPieceIdxEquivFin M) |>.mpr inferInstance
  apply Subset.antisymm
  · have hclosed : IsClosed
        (⋃ idx : LevelSetPieceIdx M, closure (levelSetPiece D S u idx : Set (Amb E))) :=
      isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
    have h_sub_cl : D.omega.carrier ⊆
        closure (⋃ idx : LevelSetPieceIdx M, (levelSetPiece D S u idx : Set (Amb E))) := by
      intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp D.omega.isOpen x hx
      let r := min ε δ
      have hr : 0 < r := lt_min hε hδ
      have hr_sub : Metric.ball x r ⊆ D.omega.carrier :=
        (Metric.ball_subset_ball (min_le_right ε δ)).trans hδ_sub
      by_cases h_off : ∃ (y : Amb E) (hy : y ∈ Metric.ball x r),
          u ⟨y, subset_closure (hr_sub hy)⟩ ∉ Set.range S.thresholds
      · obtain ⟨y, hy_ball, hy_not⟩ := h_off
        obtain ⟨idx, hidx⟩ := mem_levelSetPiece_of_not_mem_range D S u (hr_sub hy_ball) hy_not
        refine ⟨y, mem_iUnion.mpr ⟨idx, hidx⟩, ?_⟩
        exact (Metric.mem_ball'.mp hy_ball).trans_le (min_le_left ε δ)
      · push Not at h_off
        obtain ⟨j₀, hj₀⟩ := h_off x (Metric.mem_ball_self hr)
        have h_const : ∀ (y : Amb E) (hy : y ∈ Metric.ball x r),
            u ⟨y, subset_closure (hr_sub hy)⟩ = S.thresholds j₀ := by
          intro y hy_ball
          obtain ⟨j₁, hj₁⟩ := h_off y hy_ball
          by_contra hne_val
          have hj_ne : j₀ ≠ j₁ := fun h ↦ hne_val (hj₁.symm.trans (congrArg S.thresholds h.symm))
          obtain ⟨mid, hmid_not, hmid_betw⟩ := exists_midpoint_not_mem_range S hj_ne
          let γ : ℝ → Amb E := fun t ↦ (1 - t) • x + t • y
          have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x r := fun t ht ↦
            (convex_ball x r) (Metric.mem_ball_self hr) hy_ball (sub_nonneg.mpr ht.2) ht.1
              (by ring)
          let γ' : Icc (0 : ℝ) 1 → closure D.omega.carrier :=
            fun t ↦ ⟨γ t.1, subset_closure (hr_sub (hγ_ball t.1 t.2))⟩
          have hγ'_cont : Continuous γ' := by
            refine Continuous.subtype_mk ?_ _
            exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)
          let f : Icc (0 : ℝ) 1 → ℝ := u ∘ γ'
          have hf_cont : Continuous f := u.continuous.comp hγ'_cont
          have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
            Subtype.preconnectedSpace isPreconnected_Icc
          have h_img_pre : IsPreconnected (f '' univ) :=
            isPreconnected_univ.image f hf_cont.continuousOn
          let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
          let t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
          have hf0 : f t₀ = S.thresholds j₀ := by
            have hγ0 : γ 0 = x := by simp [γ]
            change u ⟨γ 0, _⟩ = S.thresholds j₀
            simp only [hγ0]
            exact hj₀.symm
          have hf1 : f t₁ = S.thresholds j₁ := by
            have hγ1 : γ 1 = y := by simp [γ]
            change u ⟨γ 1, _⟩ = S.thresholds j₁
            simp only [hγ1]
            exact hj₁.symm
          have hmid_img : mid ∈ f '' univ := by
            rcases hmid_betw with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact h_img_pre.Icc_subset ⟨t₀, mem_univ _, hf0⟩ ⟨t₁, mem_univ _, hf1⟩ ⟨ha.le, hb.le⟩
            · exact h_img_pre.Icc_subset ⟨t₁, mem_univ _, hf1⟩ ⟨t₀, mem_univ _, hf0⟩ ⟨ha.le, hb.le⟩
          obtain ⟨t, _, ht⟩ := hmid_img
          have hmem_range : f t ∈ Set.range S.thresholds := h_off (γ t.1) (hγ_ball t.1 t.2)
          rw [ht] at hmem_range
          exact hmid_not hmem_range
        have hx_thr : x ∈ (levelSetPiece D S u (.thr j₀) : Set (Amb E)) := by
          change x ∈ interior _
          rw [mem_interior_iff_mem_nhds]
          refine mem_of_superset (Metric.ball_mem_nhds x hr) fun y hy ↦ ⟨hr_sub hy, h_const y hy⟩
        refine ⟨x, mem_iUnion.mpr ⟨.thr j₀, hx_thr⟩, ?_⟩
        simpa [dist_self] using hε
    have h_cl_sub : closure (⋃ idx : LevelSetPieceIdx M, (levelSetPiece D S u idx : Set (Amb E))) ⊆
        ⋃ idx : LevelSetPieceIdx M, closure (levelSetPiece D S u idx : Set (Amb E)) :=
      closure_minimal
        (iUnion_subset fun idx ↦ subset_closure.trans
          (subset_iUnion (fun k ↦ closure (levelSetPiece D S u k : Set (Amb E))) idx))
        hclosed
    exact closure_minimal (h_sub_cl.trans h_cl_sub) hclosed
  · exact iUnion_subset fun idx ↦ closure_mono (levelSetPiece_subset D S u idx)

/-- **Section 4 admissibility**: for any level-set specification `S` with positive background
value `bgVal > 0` and every unconstrained function $u \in C(\overline{\Omega})$, the
piecewise-constant coefficient `levelSetMap D S bgVal u` belongs to the admissible parameter
space $\mathcal{A}(\Omega)$ (`IsAdmissibleParameter D`). -/
theorem isAdmissibleParameter_levelSetMap {L M : ℕ} (D : ElectrodeDomain E L)
    (S : LevelSetSpec M) {bgVal : ℝ} (hbg : 0 < bgVal)
    (u : C(closure D.omega.carrier, ℝ)) :
    IsAdmissibleParameter D (levelSetMap D S bgVal u) where
  measurable := (measurable_levelSetMap D S bgVal u).aestronglyMeasurable
  piecewise_const_partition := by
    let e := levelSetPieceIdxEquivFin M
    refine ⟨M + 1 + (M + 2), fun k ↦ levelSetPiece D S u (e.symm k), ?_, ?_, ?_, ?_⟩
    · intro k
      exact levelSetPiece_subset D S u (e.symm k)
    · intro i j hij
      exact levelSetPiece_pairwise_disjoint D S u (e.symm.injective.ne hij)
    · change closure D.omega.carrier = _
      rw [closure_iUnion_levelSetPiece D S u]
      apply Subset.antisymm
      · refine iUnion_subset fun idx ↦ subset_iUnion_of_subset (e idx) ?_
        simp
      · refine iUnion_subset fun k ↦ subset_iUnion_of_subset (e.symm k) Subset.rfl
    · intro k
      exact levelSetPiece_const D S bgVal u (e.symm k)
  exists_bounds := by
    refine ⟨levelSetLowerBound S bgVal / 2, levelSetUpperBound S bgVal + 1,
      half_pos (levelSetLowerBound_pos S hbg), fun x hx ↦ ?_⟩
    obtain ⟨hlo_pos, hlo, hhi⟩ := levelSetMap_pos_and_le D S hbg u hx
    exact ⟨lt_of_lt_of_le (half_lt_self hlo_pos) hlo, lt_of_le_of_lt hhi (lt_add_one _)⟩

end LevelSetAdmissibility

section BlockCovarianceAndNorm

/-- Block-diagonal observation noise covariance $\Gamma = \mathrm{diag}(\Gamma_0, \dots, \Gamma_0)$
on $\mathbb{R}^{L \times J}$ (Eq. (2.7)). -/
def blockDiagCov (L J : ℕ) (Γ₀ : Matrix (Fin L) (Fin L) ℝ) :
    Matrix (Fin L × Fin J) (Fin L × Fin J) ℝ :=
  Matrix.blockDiagonal (fun _ : Fin J ↦ Γ₀)

/-- Unfolding equation for `blockDiagCov`. -/
theorem blockDiagCov_def (L J : ℕ) (Γ₀ : Matrix (Fin L) (Fin L) ℝ) :
    blockDiagCov L J Γ₀ = Matrix.blockDiagonal (fun _ : Fin J ↦ Γ₀) := by rfl

/-- If $\Gamma_0$ is positive definite, then $\Gamma = \mathrm{diag}(\Gamma_0, \dots, \Gamma_0)$ is
positive definite. -/
theorem posDef_blockDiagCov (L J : ℕ) {Γ₀ : Matrix (Fin L) (Fin L) ℝ} (hΓ₀ : Γ₀.PosDef) :
    (blockDiagCov L J Γ₀).PosDef :=
  Matrix.PosDef.blockDiagonal fun _ ↦ hΓ₀

/-- Covariance-weighted inner product $\langle u, v \rangle_\Gamma =
\langle \Gamma^{-1/2} u, \Gamma^{-1/2} v \rangle$ on $\mathbb{R}^{L \times J}$. -/
def gammaInner {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (u v : EuclideanSpace ℝ (Fin L × Fin J)) : ℝ :=
  ⟪(posDef_blockDiagCov L J hΓ₀).invSqrt.toEuclideanLin u,
    (posDef_blockDiagCov L J hΓ₀).invSqrt.toEuclideanLin v⟫_ℝ

/-- Unfolding equation for `gammaInner`. -/
theorem gammaInner_def {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (u v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaInner Γ₀ hΓ₀ u v =
      ⟪(posDef_blockDiagCov L J hΓ₀).invSqrt.toEuclideanLin u,
        (posDef_blockDiagCov L J hΓ₀).invSqrt.toEuclideanLin v⟫_ℝ := by rfl

/-- Covariance-weighted norm $|v|_\Gamma = \|\Gamma^{-1/2} v\|$ on $\mathbb{R}^{L \times J}$. -/
def gammaNorm {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (v : EuclideanSpace ℝ (Fin L × Fin J)) : ℝ :=
  ‖(posDef_blockDiagCov L J hΓ₀).invSqrt.toEuclideanLin v‖

/-- Unfolding equation for `gammaNorm`. -/
theorem gammaNorm_def {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaNorm Γ₀ hΓ₀ v = ‖(posDef_blockDiagCov L J hΓ₀).invSqrt.toEuclideanLin v‖ := by rfl

/-- Nonnegativity of `gammaNorm`. -/
theorem gammaNorm_nonneg {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (v : EuclideanSpace ℝ (Fin L × Fin J)) :
    0 ≤ gammaNorm Γ₀ hΓ₀ v :=
  norm_nonneg _

/-- Squared `gammaNorm` equals `gammaInner v v`. -/
theorem gammaNorm_sq_eq_gammaInner {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaNorm Γ₀ hΓ₀ v ^ 2 = gammaInner Γ₀ hΓ₀ v v := by
  rw [gammaNorm_def, gammaInner_def, real_inner_self_eq_norm_sq]

/-- Precision representation $\langle u, v \rangle_\Gamma = \langle u, \Gamma^{-1} v \rangle$. -/
theorem gammaInner_eq_inner_inv {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (u v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaInner Γ₀ hΓ₀ u v = ⟪u, (blockDiagCov L J Γ₀)⁻¹.toEuclideanLin v⟫_ℝ := by
  let hΓ := posDef_blockDiagCov L J hΓ₀
  let P := hΓ.invSqrt
  have hP_symm : P.conjTranspose = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.isSymm_invSqrt.eq
  have hP_sq : P * P = (blockDiagCov L J Γ₀)⁻¹ := hΓ.invSqrt_mul_invSqrt
  calc gammaInner Γ₀ hΓ₀ u v
      = ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) P) u,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) P) v⟫_ℝ := by
        rw [gammaInner_def, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
    _ = ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) P).adjoint
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) P) v)⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℝ) P.conjTranspose)
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) P) v)⟫_ℝ := by
        rw [Matrix.adjoint_toEuclideanCLM]
    _ = ⟪u, (P * P).toEuclideanLin v⟫_ℝ := by
        rw [hP_symm]
        congr 1
        ext i
        simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    _ = ⟪u, (blockDiagCov L J Γ₀)⁻¹.toEuclideanLin v⟫_ℝ := by
        rw [hP_sq]

/-- Precision quadratic form $|v|_\Gamma^2 = \langle v, \Gamma^{-1} v \rangle$. -/
theorem gammaNorm_sq_eq_inner_inv {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaNorm Γ₀ hΓ₀ v ^ 2 = ⟪v, (blockDiagCov L J Γ₀)⁻¹.toEuclideanLin v⟫_ℝ := by
  rw [gammaNorm_sq_eq_gammaInner, gammaInner_eq_inner_inv]

/-- Cauchy–Schwarz inequality for `gammaInner` and `gammaNorm`. -/
theorem abs_gammaInner_le {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (u v : EuclideanSpace ℝ (Fin L × Fin J)) :
    |gammaInner Γ₀ hΓ₀ u v| ≤ gammaNorm Γ₀ hΓ₀ u * gammaNorm Γ₀ hΓ₀ v :=
  abs_real_inner_le_norm _ _

/-- Symmetry of `gammaInner`. -/
theorem gammaInner_comm {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (u v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaInner Γ₀ hΓ₀ u v = gammaInner Γ₀ hΓ₀ v u :=
  real_inner_comm _ _

/-- Difference of squared `gammaNorm`s as a `gammaInner` pairing. -/
theorem gammaNorm_sq_sub_gammaNorm_sq {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (u v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaNorm Γ₀ hΓ₀ u ^ 2 - gammaNorm Γ₀ hΓ₀ v ^ 2 = gammaInner Γ₀ hΓ₀ (u + v) (u - v) := by
  simp only [gammaNorm_def, gammaInner_def, map_add, map_sub]
  let a := (posDef_blockDiagCov L J hΓ₀).invSqrt.toEuclideanLin u
  let b := (posDef_blockDiagCov L J hΓ₀).invSqrt.toEuclideanLin v
  change ‖a‖ ^ 2 - ‖b‖ ^ 2 = ⟪a + b, a - b⟫_ℝ
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm b a]
  ring

/-- Triangle inequality for `gammaNorm`. -/
theorem gammaNorm_add_le {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (u v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaNorm Γ₀ hΓ₀ (u + v) ≤ gammaNorm Γ₀ hΓ₀ u + gammaNorm Γ₀ hΓ₀ v := by
  simp only [gammaNorm_def, map_add]
  exact norm_add_le _ _

/-- Subtraction triangle inequality for `gammaNorm`. -/
theorem gammaNorm_sub_le {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (u v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaNorm Γ₀ hΓ₀ (u - v) ≤ gammaNorm Γ₀ hΓ₀ u + gammaNorm Γ₀ hΓ₀ v := by
  simp only [gammaNorm_def, map_sub]
  exact norm_sub_le _ _

/-- Negation invariance of `gammaNorm`. -/
@[simp]
theorem gammaNorm_neg {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef)
    (v : EuclideanSpace ℝ (Fin L × Fin J)) :
    gammaNorm Γ₀ hΓ₀ (-v) = gammaNorm Γ₀ hΓ₀ v := by
  simp [gammaNorm_def, map_neg]

/-- Continuity of `gammaNorm`. -/
theorem continuous_gammaNorm {L : ℕ} (J : ℕ) (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef) :
    Continuous (gammaNorm (J := J) Γ₀ hΓ₀) := by
  have heq : gammaNorm (J := J) Γ₀ hΓ₀ =
      fun v ↦ ‖(posDef_blockDiagCov L J hΓ₀).invSqrt.toEuclideanLin v‖ := by
    ext v; exact gammaNorm_def Γ₀ hΓ₀ v
  rw [heq]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (posDef_blockDiagCov L J hΓ₀).invSqrt).continuous.norm

/-- Equivalence between `gammaNorm Γ₀ hΓ₀` and the standard Euclidean norm on
`EuclideanSpace ℝ (Fin L × Fin J)`. -/
theorem gammaNorm_equiv {L J : ℕ} (Γ₀ : Matrix (Fin L) (Fin L) ℝ) (hΓ₀ : Γ₀.PosDef) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ v : EuclideanSpace ℝ (Fin L × Fin J),
        c_lo * ‖v‖ ≤ gammaNorm Γ₀ hΓ₀ v ∧ gammaNorm Γ₀ hΓ₀ v ≤ c_hi * ‖v‖ := by
  let hΓ := posDef_blockDiagCov L J hΓ₀
  let P := Matrix.toEuclideanCLM (𝕜 := ℝ) hΓ.invSqrt
  let Q := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (blockDiagCov L J Γ₀))
  let c_lo := (max ‖Q‖ 1)⁻¹
  let c_hi := max ‖P‖ 1
  refine ⟨c_lo, c_hi, by positivity, by positivity, fun v ↦ ?_⟩
  have hQP : Q (P v) = v := by
    have hmul := hΓ.sqrt_mul_invSqrt
    ext i
    simp [Q, P, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul]
  have h1 : ‖v‖ ≤ max ‖Q‖ 1 * gammaNorm Γ₀ hΓ₀ v := by
    calc ‖v‖ = ‖Q (P v)‖ := by rw [hQP]
      _ ≤ ‖Q‖ * ‖P v‖ := Q.le_opNorm (P v)
      _ ≤ max ‖Q‖ 1 * gammaNorm Γ₀ hΓ₀ v :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h2 : gammaNorm Γ₀ hΓ₀ v ≤ max ‖P‖ 1 * ‖v‖ := by
    calc gammaNorm Γ₀ hΓ₀ v = ‖P v‖ := rfl
      _ ≤ ‖P‖ * ‖v‖ := P.le_opNorm v
      _ ≤ max ‖P‖ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨?_, h2⟩
  dsimp [c_lo]
  rw [inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
  simpa [mul_comm] using h1

end BlockCovarianceAndNorm

end

end Papers.arxiv_2404_11552

end
