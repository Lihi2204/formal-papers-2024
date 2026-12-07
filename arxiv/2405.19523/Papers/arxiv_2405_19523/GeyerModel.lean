module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v3), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19523.GibbsModels

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geyer Saturation Point Processes: PPL-Weights, Non-Monotonicity, and Stability

This module formalizes Section 4.1.4 and the Geyer proofs of Appendix A.1.4 of Jansson and Cronie
(`arXiv:2405.19523v3`), covering the Geyer saturation conditional intensity, Opitz's indicator-sum
rewrite and PPL-weight expression (Lemma 4, `\label{lem:geyer}`), Marie-Colette van Lieshout's
counterexample to attractiveness/repulsiveness for $\gamma \ne 1$ (Lemma 3, `\label{lem:counter}`),
and explicit local stability bounds on `ℝ` and on general metric spaces when $\gamma \le 1$.

## Main declarations

- `Papers.«arxiv-2405.19523».geyerExponent`,
  `Papers.«arxiv-2405.19523».geyerCondIntensity`: Geyer saturation interaction exponent and
  conditional intensity.
- `Papers.«arxiv-2405.19523».geyerExponent_eq_opitz`,
  `Papers.«arxiv-2405.19523».pplWeight_geyerCondIntensity`,
  `Papers.«arxiv-2405.19523».pplWeight_geyerCondIntensity_opitz`: Lemma 4 (`\label{lem:geyer}`).
- `Papers.«arxiv-2405.19523».not_isAttractiveModel_geyerCondIntensity`,
  `Papers.«arxiv-2405.19523».not_isRepulsiveModel_geyerCondIntensity`: Lemma 3
  (`\label{lem:counter}`) via the van Lieshout three-point witness.
- `Papers.«arxiv-2405.19523».geyerExponent_nonneg`,
  `Papers.«arxiv-2405.19523».geyerCondIntensity_le_on_real`,
  `Papers.«arxiv-2405.19523».geyerCondIntensity_le_of_le_one`: local stability bounds.

## Source correspondence

- `main.tex` (`arXiv:2405.19523v3`), Section 4.1.4
  (`\label{s:Geyer}`), Lemma 3 (`\label{lem:counter}`), Lemma 4 (`\label{lem:geyer}`), and
  Appendix A.1.4 (`\label{sec:lemmas}`).

## Formalization notes

- `main.tex:1070-1072,1080-1082,3545-3550` (Lemma 4): the Opitz sum identity requires an integer
  saturation threshold $s \in \mathbb{N}$ and $u \notin \mathbf{x}$; for non-integer $s$ (such as
  $s = 3/2$) or when $u \in \mathbf{x}$, the difference of minima and the indicator sum disagree
  (see `ModelErrata.lean` and `README.md` under `## Formalization Notes`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

section GeyerSaturation

variable {S : Type*} [MetricSpace S]

/-- **Geyer saturation interaction exponent** (Section 4.1.4):
$\min(s, D_R(u; \mathbf{x})) + \sum_{y \in \mathbf{x}}
(\min(s, D_R(y; \mathbf{x} \cup \{u\})) - \min(s, D_R(y; \mathbf{x})))$. -/
def geyerExponent (R s : ℝ) (u : S) (x : PointConfig S) : ℝ :=
  min s (straussNeighborCount R u x : ℝ) +
    ∑' y : x.pts,
      (min s (straussNeighborCount R y.1 (x.insertPt u) : ℝ) -
        min s (straussNeighborCount R y.1 x : ℝ))

/-- Defining equation for `geyerExponent`. -/
theorem geyerExponent_def (R s : ℝ) (u : S) (x : PointConfig S) :
    geyerExponent R s u x =
      min s (straussNeighborCount R u x : ℝ) +
        ∑' y : x.pts,
          (min s (straussNeighborCount R y.1 (x.insertPt u) : ℝ) -
            min s (straussNeighborCount R y.1 x : ℝ)) := (rfl)

/-- Any point `y ∈ x.pts` outside `Metric.closedBall u R` has $D_R(y; \mathbf{x} \cup \{u\}) =
D_R(y; \mathbf{x})$. -/
theorem straussNeighborCount_insertPt_of_notMem_closedBall {R : ℝ} {u y : S}
    (x : PointConfig S) (hy : y ∉ Metric.closedBall u R) :
    straussNeighborCount R y (x.insertPt u) = straussNeighborCount R y x := by
  rw [straussNeighborCount_def, straussNeighborCount_def]
  congr 1
  ext v
  simp only [PointConfig.pts_insertPt, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨rfl | hvx, hvy⟩, hvb⟩
    · exfalso
      rw [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall] at hvb
      exact hy hvb
    · exact ⟨⟨hvx, hvy⟩, hvb⟩
  · rintro ⟨⟨hvx, hvy⟩, hvb⟩
    exact ⟨⟨Or.inr hvx, hvy⟩, hvb⟩

/-- `geyerExponent` as a finite sum over `x.windowFinset (Metric.isBounded_closedBall)`. -/
theorem geyerExponent_eq_sum_windowFinset (R s : ℝ) (u : S) (x : PointConfig S) :
    geyerExponent R s u x =
      min s (straussNeighborCount R u x : ℝ) +
        ∑ y ∈ x.windowFinset (Metric.isBounded_closedBall (x := u) (r := R)),
          (min s (straussNeighborCount R y (x.insertPt u) : ℝ) -
            min s (straussNeighborCount R y x : ℝ)) := by
  classical
  let w := x.windowFinset (Metric.isBounded_closedBall (x := u) (r := R))
  rw [geyerExponent_def]
  congr 1
  rw [tsum_subtype x.pts (fun y ↦ min s (straussNeighborCount R y (x.insertPt u) : ℝ) -
    min s (straussNeighborCount R y x : ℝ))]
  have hfin : (w : Set S) ⊇
      Function.support (x.pts.indicator fun y ↦
        min s (straussNeighborCount R y (x.insertPt u) : ℝ) -
          min s (straussNeighborCount R y x : ℝ)) := by
    intro y hy
    rw [Function.mem_support] at hy
    have hyx : y ∈ x.pts := by
      by_contra hnot
      simp [Set.indicator_of_notMem hnot] at hy
    have hyb : y ∈ Metric.closedBall u R := by
      by_contra hnot
      rw [Set.indicator_of_mem hyx, straussNeighborCount_insertPt_of_notMem_closedBall x hnot,
        sub_self] at hy
      exact hy rfl
    exact Finset.mem_coe.mpr ((PointConfig.mem_windowFinset x Metric.isBounded_closedBall).mpr
      ⟨hyx, hyb⟩)
  rw [tsum_eq_sum (s := w)]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyx : y ∈ x.pts := ((PointConfig.mem_windowFinset x Metric.isBounded_closedBall).mp hy).1
    exact Set.indicator_of_mem hyx _
  · intro y hy
    by_contra hne
    exact hy (hfin (Function.mem_support.mpr hne))

/-- **Opitz's Geyer-exponent rewrite** (Lemma 4, `\label{lem:geyer}`): for an integer saturation
threshold `s : ℕ` and $u \notin \mathbf{x}$,
$\sum_{y \in \mathbf{x}}(\min(s, D_R(y; \mathbf{x} \cup \{u\})) - \min(s, D_R(y; \mathbf{x}))) =
\sum_{y \in \mathbf{x}} \mathbf{1}\{y \in b(u, R)\} \mathbf{1}\{1 \le D_R(y; \mathbf{x} \cup \{u\})
\le s\}$. -/
theorem geyerExponent_eq_opitz (R : ℝ) (s : ℕ) {u : S} {x : PointConfig S} (hu : u ∉ x.pts) :
    geyerExponent R (s : ℝ) u x =
      min (s : ℝ) (straussNeighborCount R u x : ℝ) +
        ∑' y : x.pts,
          (Metric.closedBall u R).indicator
            (fun z ↦ ({d : ℕ | 1 ≤ d ∧ d ≤ s}).indicator (fun _ ↦ (1 : ℝ))
              (straussNeighborCount R z (x.insertPt u))) y.1 := by
  rw [geyerExponent_def]
  congr 1
  refine tsum_congr fun ⟨y, hy⟩ ↦ ?_
  dsimp only
  by_cases hyb : y ∈ Metric.closedBall u R
  · have huy : u ≠ y := fun h ↦ hu (h ▸ hy)
    have hu_ball : u ∈ Metric.closedBall y R := by
      rwa [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall]
    have hset : ((x.insertPt u).pts \ {y}) ∩ Metric.closedBall y R =
        insert u ((x.pts \ {y}) ∩ Metric.closedBall y R) := by
      ext v
      simp only [PointConfig.pts_insertPt, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨rfl | hvx, hvy⟩, hvb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hvx, hvy⟩, hvb⟩
      · rintro (rfl | ⟨⟨hvx, hvy⟩, hvb⟩)
        · exact ⟨⟨Or.inl rfl, huy⟩, hu_ball⟩
        · exact ⟨⟨Or.inr hvx, hvy⟩, hvb⟩
    have hunot : u ∉ (x.pts \ {y}) ∩ Metric.closedBall y R := fun h ↦ hu h.1.1
    have hfin : ((x.pts \ {y}) ∩ Metric.closedBall y R).Finite :=
      (x.finite_inter Metric.isBounded_closedBall).subset
        (Set.inter_subset_inter_left _ sdiff_subset)
    have hd_succ : straussNeighborCount R y (x.insertPt u) = straussNeighborCount R y x + 1 := by
      rw [straussNeighborCount_def, straussNeighborCount_def, hset,
        Set.ncard_insert_of_notMem hunot hfin]
    have hge1 : 1 ≤ straussNeighborCount R y (x.insertPt u) := by omega
    rw [Set.indicator_of_mem hyb, hd_succ]
    by_cases hs : straussNeighborCount R y x + 1 ≤ s
    · have hs1 : (straussNeighborCount R y x : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hs
      have hs0 : (straussNeighborCount R y x : ℝ) ≤ (s : ℝ) := by linarith
      have hmem : straussNeighborCount R y x + 1 ∈ {d : ℕ | 1 ≤ d ∧ d ≤ s} := ⟨by omega, hs⟩
      rw [Nat.cast_add, Nat.cast_one, min_eq_right hs1, min_eq_right hs0,
        Set.indicator_of_mem hmem]
      ring
    · have hs_gt : s ≤ straussNeighborCount R y x := by omega
      have hs1 : (s : ℝ) ≤ (straussNeighborCount R y x : ℝ) + 1 := by
        exact_mod_cast Nat.le_trans hs_gt (Nat.le_succ _)
      have hs0 : (s : ℝ) ≤ (straussNeighborCount R y x : ℝ) := by exact_mod_cast hs_gt
      have hnot : straussNeighborCount R y x + 1 ∉ {d : ℕ | 1 ≤ d ∧ d ≤ s} := by
        simp [hs]
      rw [Nat.cast_add, Nat.cast_one, min_eq_left hs1, min_eq_left hs0, sub_self,
        Set.indicator_of_notMem hnot]
  · rw [straussNeighborCount_insertPt_of_notMem_closedBall x hyb, sub_self,
      Set.indicator_of_notMem hyb]

/-- **Geyer saturation conditional intensity** (Section 4.1.4):
$\lambda(u \mid \mathbf{x}) = \beta \gamma^{\mathrm{geyerExponent}\ R\ s\ u\ \mathbf{x}}$. -/
def geyerCondIntensity (β R γ s : ℝ) (u : S) (x : PointConfig S) : ℝ :=
  β * γ ^ geyerExponent R s u x

/-- Defining equation for `geyerCondIntensity`. -/
theorem geyerCondIntensity_def (β R γ s : ℝ) (u : S) (x : PointConfig S) :
    geyerCondIntensity β R γ s u x = β * γ ^ geyerExponent R s u x := (rfl)

/-- **Geyer saturation PPL-weight identity** (Lemma 4, `\label{lem:geyer}`): for $\beta \ne 0$
and $\gamma > 0$,
$V_\theta(u, X^T, X^V) = p(u)\mathbb{E}[\mathrm{e}^{\log(\gamma)
(\mathrm{geyerExponent}(u, X) - \mathrm{geyerExponent}(u, X^T))} \mid X^T]$. -/
theorem pplWeight_geyerCondIntensity {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) {β : ℝ} (hβ : β ≠ 0) (R : ℝ) {γ : ℝ} (hγ : 0 < γ) (s : ℝ) (p : S → ℝ)
    (X_T X_V : Ω → PointConfig S) (u : S) :
    pplWeight P (geyerCondIntensity β R γ s) p X_T X_V u =
      fun ω ↦ p u * P[fun ω' ↦
        Real.exp (Real.log γ * geyerExponent R s u ((X_T ω').union (X_V ω')) -
          Real.log γ * geyerExponent R s u (X_T ω')) | trainSigma X_T] ω := by
  ext ω
  rw [pplWeight_def]
  have hfun :
      (fun ω' ↦ geyerCondIntensity β R γ s u ((X_T ω').union (X_V ω')) /
        geyerCondIntensity β R γ s u (X_T ω')) =
      fun ω' ↦ Real.exp (Real.log γ * geyerExponent R s u ((X_T ω').union (X_V ω')) -
        Real.log γ * geyerExponent R s u (X_T ω')) := by
    ext ω'
    rw [geyerCondIntensity_def, geyerCondIntensity_def, mul_div_mul_left _ _ hβ,
      Real.rpow_def_of_pos hγ, Real.rpow_def_of_pos hγ, ← Real.exp_sub]
  rw [hfun]

/-- **Geyer PPL-weight in Opitz sum form** (Lemma 4, `\label{lem:geyer}`): when `s : ℕ` and $u$
almost surely does not lie in $X^T \cup X^V$, both exponents simplify via `geyerExponent_eq_opitz`
and the conditional expectation agrees almost surely. -/
theorem pplWeight_geyerCondIntensity_opitz {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) {β : ℝ} (hβ : β ≠ 0) (R : ℝ) {γ : ℝ} (hγ : 0 < γ) (s : ℕ) (p : S → ℝ)
    (X_T X_V : Ω → PointConfig S) (u : S)
    (hu : ∀ᵐ ω ∂P, u ∉ (X_T ω).pts ∧ u ∉ (X_V ω).pts) :
    pplWeight P (geyerCondIntensity β R γ s) p X_T X_V u =ᵐ[P]
      fun ω ↦ p u * P[fun ω' ↦
        Real.exp (Real.log γ *
          (min (s : ℝ) (straussNeighborCount R u ((X_T ω').union (X_V ω')) : ℝ) +
            ∑' y : ((X_T ω').union (X_V ω')).pts,
              (Metric.closedBall u R).indicator
                (fun z ↦ ({d : ℕ | 1 ≤ d ∧ d ≤ s}).indicator (fun _ ↦ (1 : ℝ))
                  (straussNeighborCount R z (((X_T ω').union (X_V ω')).insertPt u))) y.1) -
          Real.log γ *
          (min (s : ℝ) (straussNeighborCount R u (X_T ω') : ℝ) +
            ∑' y : (X_T ω').pts,
              (Metric.closedBall u R).indicator
                (fun z ↦ ({d : ℕ | 1 ≤ d ∧ d ≤ s}).indicator (fun _ ↦ (1 : ℝ))
                  (straussNeighborCount R z ((X_T ω').insertPt u))) y.1)) |
          trainSigma X_T] ω := by
  rw [pplWeight_geyerCondIntensity P hβ R hγ s p X_T X_V u]
  have hfun :
      (fun ω' ↦ Real.exp (Real.log γ * geyerExponent R s u ((X_T ω').union (X_V ω')) -
        Real.log γ * geyerExponent R s u (X_T ω'))) =ᵐ[P]
      fun ω' ↦ Real.exp (Real.log γ *
        (min (s : ℝ) (straussNeighborCount R u ((X_T ω').union (X_V ω')) : ℝ) +
          ∑' y : ((X_T ω').union (X_V ω')).pts,
            (Metric.closedBall u R).indicator
              (fun z ↦ ({d : ℕ | 1 ≤ d ∧ d ≤ s}).indicator (fun _ ↦ (1 : ℝ))
                (straussNeighborCount R z (((X_T ω').union (X_V ω')).insertPt u))) y.1) -
        Real.log γ *
        (min (s : ℝ) (straussNeighborCount R u (X_T ω') : ℝ) +
          ∑' y : (X_T ω').pts,
            (Metric.closedBall u R).indicator
              (fun z ↦ ({d : ℕ | 1 ≤ d ∧ d ≤ s}).indicator (fun _ ↦ (1 : ℝ))
                (straussNeighborCount R z ((X_T ω').insertPt u))) y.1)) :=
    hu.mono fun ω' hω' ↦ by
      have huU : u ∉ ((X_T ω').union (X_V ω')).pts := by
        rw [PointConfig.pts_union, Set.mem_union]
        exact not_or.mpr hω'
      dsimp only
      rw [geyerExponent_eq_opitz R s huU, geyerExponent_eq_opitz R s hω'.1]
  exact (condExp_congr_ae hfun).mono fun ω hω ↦ congrArg (p u * ·) hω

private lemma geyerExponent_vanLieshout_witness {R : ℝ} (hR : 0 < R) :
    geyerExponent R 1 R (PointConfig.singleton 0) = 2 ∧
      geyerExponent R 1 R ((PointConfig.singleton 0).insertPt (R / 2)) = 1 := by
  let x : PointConfig ℝ := PointConfig.singleton 0
  let y : PointConfig ℝ := x.insertPt (R / 2)
  have hd_xy : ∀ z : ℝ, z ∈ Metric.closedBall R R ↔ |R - z| ≤ R := fun z ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
  have h0R : (0 : ℝ) ∈ Metric.closedBall R R := by
    rw [hd_xy]; simp [abs_of_nonneg hR.le]
  have hhalfR : R / 2 ∈ Metric.closedBall R R := by
    rw [hd_xy, show R - R / 2 = R / 2 by ring, abs_of_nonneg (by positivity)]; linarith
  have hx_fin : x.windowFinset (Metric.isBounded_closedBall (x := R) (r := R)) = {0} := by
    ext v
    simp only [PointConfig.mem_windowFinset, x, PointConfig.pts_singleton, Set.mem_singleton_iff,
      Finset.mem_singleton]
    exact ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, hv ▸ h0R⟩⟩
  have h0_ne_half : (0 : ℝ) ≠ R / 2 := by linarith
  have h0_ne_R : (0 : ℝ) ≠ R := by linarith
  have hhalf_ne_R : R / 2 ≠ R := by linarith
  have hy_fin : y.windowFinset (Metric.isBounded_closedBall (x := R) (r := R)) = {0, R / 2} := by
    ext v
    simp only [PointConfig.mem_windowFinset, y, x, PointConfig.pts_insertPt,
      PointConfig.pts_singleton, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv | hv, _⟩
      · exact Or.inr hv
      · exact Or.inl hv
    · rintro (rfl | rfl)
      · exact ⟨Or.inr rfl, h0R⟩
      · exact ⟨Or.inl rfl, hhalfR⟩
  have hDxR : straussNeighborCount R R x = 1 := by
    rw [straussNeighborCount_def]
    have hset : (x.pts \ {R}) ∩ Metric.closedBall R R = {0} := by
      ext v
      simp only [x, PointConfig.pts_singleton, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨rfl, _⟩, _⟩ ↦ rfl, fun hv ↦ ⟨⟨hv, hv ▸ h0_ne_R⟩, hv ▸ h0R⟩⟩
    rw [hset, Set.ncard_singleton]
  have hDyR : straussNeighborCount R R y = 2 := by
    rw [straussNeighborCount_def]
    have hset : (y.pts \ {R}) ∩ Metric.closedBall R R = {0, R / 2} := by
      ext v
      simp only [y, x, PointConfig.pts_insertPt, PointConfig.pts_singleton, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hv | hv, _⟩, _⟩
        · exact Or.inr hv
        · exact Or.inl hv
      · rintro (rfl | rfl)
        · exact ⟨⟨Or.inr rfl, h0_ne_R⟩, h0R⟩
        · exact ⟨⟨Or.inl rfl, hhalf_ne_R⟩, hhalfR⟩
    rw [hset, Set.ncard_pair h0_ne_half]
  have hDx0 : straussNeighborCount R 0 x = 0 := by
    rw [straussNeighborCount_def]
    have hset : (x.pts \ {0}) ∩ Metric.closedBall 0 R = ∅ := by
      ext v; simp [x, PointConfig.pts_singleton]
    rw [hset, Set.ncard_empty]
  have hDx0R : straussNeighborCount R 0 (x.insertPt R) = 1 := by
    rw [straussNeighborCount_def]
    have hR0 : R ∈ Metric.closedBall (0 : ℝ) R := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hR.le]
    have hset : ((x.insertPt R).pts \ {0}) ∩ Metric.closedBall 0 R = {R} := by
      ext v
      simp only [x, PointConfig.pts_insertPt, PointConfig.pts_singleton, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hv | hv, hv0⟩, _⟩
        · exact hv
        · exact False.elim (hv0 hv)
      · intro hv; exact ⟨⟨Or.inl hv, hv ▸ h0_ne_R.symm⟩, hv ▸ hR0⟩
    rw [hset, Set.ncard_singleton]
  have hDy0 : straussNeighborCount R 0 y = 1 := by
    rw [straussNeighborCount_def]
    have hhalf0 : R / 2 ∈ Metric.closedBall (0 : ℝ) R := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith
    have hset : (y.pts \ {0}) ∩ Metric.closedBall 0 R = {R / 2} := by
      ext v
      simp only [y, x, PointConfig.pts_insertPt, PointConfig.pts_singleton, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hv | hv, hv0⟩, _⟩
        · exact hv
        · exact False.elim (hv0 hv)
      · intro hv; exact ⟨⟨Or.inl hv, hv ▸ h0_ne_half.symm⟩, hv ▸ hhalf0⟩
    rw [hset, Set.ncard_singleton]
  have hDy0R : straussNeighborCount R 0 (y.insertPt R) = 2 := by
    rw [straussNeighborCount_def]
    have hR0 : R ∈ Metric.closedBall (0 : ℝ) R := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hR.le]
    have hhalf0 : R / 2 ∈ Metric.closedBall (0 : ℝ) R := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith
    have hset : ((y.insertPt R).pts \ {0}) ∩ Metric.closedBall 0 R = {R / 2, R} := by
      ext v
      simp only [y, x, PointConfig.pts_insertPt, PointConfig.pts_singleton, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hv | hv | hv, hv0⟩, _⟩
        · exact Or.inr hv
        · exact Or.inl hv
        · exact False.elim (hv0 hv)
      · rintro (rfl | rfl)
        · exact ⟨⟨Or.inr (Or.inl rfl), h0_ne_half.symm⟩, hhalf0⟩
        · exact ⟨⟨Or.inl rfl, h0_ne_R.symm⟩, hR0⟩
    rw [hset, Set.ncard_pair hhalf_ne_R]
  have hDyh : straussNeighborCount R (R / 2) y = 1 := by
    rw [straussNeighborCount_def]
    have h0h : (0 : ℝ) ∈ Metric.closedBall (R / 2) R := by
      rw [Metric.mem_closedBall, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]; linarith
    have hset : (y.pts \ {R / 2}) ∩ Metric.closedBall (R / 2) R = {0} := by
      ext v
      simp only [y, x, PointConfig.pts_insertPt, PointConfig.pts_singleton, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hv | hv, hvh⟩, _⟩
        · exact False.elim (hvh hv)
        · exact hv
      · intro hv; exact ⟨⟨Or.inr hv, hv ▸ h0_ne_half⟩, hv ▸ h0h⟩
    rw [hset, Set.ncard_singleton]
  have hDyhR : straussNeighborCount R (R / 2) (y.insertPt R) = 2 := by
    rw [straussNeighborCount_def]
    have h0h : (0 : ℝ) ∈ Metric.closedBall (R / 2) R := by
      rw [Metric.mem_closedBall, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]; linarith
    have hRh : R ∈ Metric.closedBall (R / 2) R := by
      rw [Metric.mem_closedBall, Real.dist_eq, show R - R / 2 = R / 2 by ring,
        abs_of_nonneg (by positivity)]; linarith
    have hset : ((y.insertPt R).pts \ {R / 2}) ∩ Metric.closedBall (R / 2) R = {0, R} := by
      ext v
      simp only [y, x, PointConfig.pts_insertPt, PointConfig.pts_singleton, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hv | hv | hv, hvh⟩, _⟩
        · exact Or.inr hv
        · exact False.elim (hvh hv)
        · exact Or.inl hv
      · rintro (rfl | rfl)
        · exact ⟨⟨Or.inr (Or.inr rfl), h0_ne_half⟩, h0h⟩
        · exact ⟨⟨Or.inl rfl, hhalf_ne_R.symm⟩, hRh⟩
    rw [hset, Set.ncard_pair h0_ne_R]
  constructor
  · change geyerExponent R 1 R x = 2
    rw [geyerExponent_eq_sum_windowFinset, hx_fin, Finset.sum_singleton, hDxR, hDx0, hDx0R]
    norm_num
  · change geyerExponent R 1 R y = 1
    rw [geyerExponent_eq_sum_windowFinset, hy_fin, Finset.sum_pair h0_ne_half, hDyR, hDy0, hDy0R,
      hDyh, hDyhR]
    norm_num

/-- **Geyer non-monotonicity — $\gamma > 1$ is not in general attractive** (Lemma 3,
`\label{lem:counter}`): for any $\beta > 0$, $R > 0$, $\gamma > 1$, the van Lieshout three-point
witness $\{0\} \subseteq \{0, R/2\}$ with test location $u = R$ gives
$\lambda(R \mid \{0, R/2\}) < \lambda(R \mid \{0\})$. -/
theorem not_isAttractiveModel_geyerCondIntensity {β : ℝ} (hβ : 0 < β)
    {R : ℝ} (hR : 0 < R) {γ : ℝ} (hγ : 1 < γ) :
    ¬ IsAttractiveModel (geyerCondIntensity (S := ℝ) β R γ 1) := by
  intro hAttr
  let x : PointConfig ℝ := PointConfig.singleton 0
  let y : PointConfig ℝ := x.insertPt (R / 2)
  have hsub : x.pts ⊆ y.pts := by
    rw [PointConfig.pts_insertPt]; exact Set.subset_insert _ _
  have hle := isAttractiveModel_iff.mp hAttr R hsub
  obtain ⟨hexp_x, hexp_y⟩ := geyerExponent_vanLieshout_witness hR
  rw [geyerCondIntensity_def, geyerCondIntensity_def, hexp_x, hexp_y] at hle
  have hpow : γ ^ (2 : ℝ) ≤ γ ^ (1 : ℝ) := (mul_le_mul_iff_right₀ hβ).mp hle
  have hlt : γ ^ (1 : ℝ) < γ ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hγ (by norm_num)
  linarith

/-- **Geyer non-monotonicity — $\gamma < 1$ is not in general repulsive** (Lemma 3,
`\label{lem:counter}`): for any $\beta > 0$, $R > 0$, and $0 < \gamma < 1$, the van Lieshout
three-point witness gives $\lambda(R \mid \{0\}) < \lambda(R \mid \{0, R/2\})$. -/
theorem not_isRepulsiveModel_geyerCondIntensity {β : ℝ} (hβ : 0 < β)
    {R : ℝ} (hR : 0 < R) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ IsRepulsiveModel (geyerCondIntensity (S := ℝ) β R γ 1) := by
  intro hRep
  let x : PointConfig ℝ := PointConfig.singleton 0
  let y : PointConfig ℝ := x.insertPt (R / 2)
  have hsub : x.pts ⊆ y.pts := by
    rw [PointConfig.pts_insertPt]; exact Set.subset_insert _ _
  have hle := isRepulsiveModel_iff.mp hRep R hsub
  obtain ⟨hexp_x, hexp_y⟩ := geyerExponent_vanLieshout_witness hR
  rw [geyerCondIntensity_def, geyerCondIntensity_def, hexp_x, hexp_y] at hle
  have hpow : γ ^ (1 : ℝ) ≤ γ ^ (2 : ℝ) := (mul_le_mul_iff_right₀ hβ).mp hle
  have hlt : γ ^ (2 : ℝ) < γ ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt hγ0 hγ1 (by norm_num)
  linarith

/-- Nonnegativity of `geyerExponent R s u x` whenever `0 ≤ s`. -/
theorem geyerExponent_nonneg {R s : ℝ} (hs : 0 ≤ s) (u : S) (x : PointConfig S) :
    0 ≤ geyerExponent R s u x := by
  rw [geyerExponent_eq_sum_windowFinset]
  refine add_nonneg (le_min hs (Nat.cast_nonneg _)) (Finset.sum_nonneg fun y _ ↦ ?_)
  have hle : straussNeighborCount R y x ≤ straussNeighborCount R y (x.insertPt u) :=
    straussNeighborCount_mono (by rw [PointConfig.pts_insertPt]; exact Set.subset_insert _ _)
  exact sub_nonneg.mpr (min_le_min_left s (Nat.cast_le.mpr hle))

/-- **Local stability of Geyer saturation on `ℝ`** (Geyer 1999 Proposition 3.5; `main.tex:1032`):
for `1 ≤ γ`, `geyerCondIntensity β R γ s u x ≤ β * γ ^ (s + 2 * (Nat.ceil s : ℝ))`. -/
theorem geyerCondIntensity_le_on_real {β : ℝ} (hβ : 0 ≤ β) (R : ℝ) {γ : ℝ} (hγ : 1 ≤ γ)
    (s : ℝ) (u : ℝ) (x : PointConfig ℝ) :
    geyerCondIntensity β R γ s u x ≤ β * γ ^ (s + 2 * (Nat.ceil s : ℝ)) := by
  classical
  let w : Finset ℝ := x.windowFinset (Metric.isBounded_closedBall (x := u) (r := R))
  have hterm_le_one : ∀ y : ℝ,
      min s (straussNeighborCount R y (x.insertPt u) : ℝ) -
        min s (straussNeighborCount R y x : ℝ) ≤ 1 := by
    intro y
    have hdiff : straussNeighborCount R y (x.insertPt u) ≤ straussNeighborCount R y x + 1 := by
      have hsub : ((x.insertPt u).pts \ {y}) ∩ Metric.closedBall y R ⊆
          insert u ((x.pts \ {y}) ∩ Metric.closedBall y R) := by
        intro v hv
        rw [Set.mem_inter_iff, Set.mem_sdiff, PointConfig.pts_insertPt,
          Set.mem_insert_iff] at hv
        rcases hv with ⟨⟨rfl | hvx, hvy⟩, hvb⟩
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨⟨hvx, hvy⟩, hvb⟩
      have hfin : (insert u ((x.pts \ {y}) ∩ Metric.closedBall y R)).Finite :=
        ((x.finite_inter Metric.isBounded_closedBall).subset
          (Set.inter_subset_inter_left _ sdiff_subset)).insert u
      rw [straussNeighborCount_def, straussNeighborCount_def]
      exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_insert_le _ _)
    have hmin_add :
        min s ((straussNeighborCount R y x : ℝ) + 1) ≤ min s (straussNeighborCount R y x : ℝ) + 1 :=
      min_le_iff.mpr (by
        rcases le_total s (straussNeighborCount R y x : ℝ) with h | h
        · left; simp [min_eq_left h]
        · right; simp [min_eq_right h])
    calc min s (straussNeighborCount R y (x.insertPt u) : ℝ) -
          min s (straussNeighborCount R y x : ℝ)
        ≤ min s ((straussNeighborCount R y x : ℝ) + 1) -
            min s (straussNeighborCount R y x : ℝ) := by
          gcongr
          exact_mod_cast hdiff
      _ ≤ 1 := by linarith
  let wL : Finset ℝ := w.filter (· ≤ u)
  let wR : Finset ℝ := w.filter (u < ·)
  have hw_part : w = wL ∪ wR := by
    ext y
    simp only [wL, wR, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hy ↦ (le_or_gt y u).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩),
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hw_disj : Disjoint wL wR := by
    rw [Finset.disjoint_left]
    intro y hyL hyR
    simp only [wL, wR, Finset.mem_filter] at hyL hyR
    linarith
  have hsum_half : ∀ (f : Finset ℝ),
      (∀ y ∈ f, ∀ z ∈ f, dist y z ≤ R) → f ⊆ w →
      ∑ y ∈ f, (min s (straussNeighborCount R y (x.insertPt u) : ℝ) -
        min s (straussNeighborCount R y x : ℝ)) ≤ (Nat.ceil s : ℝ) := by
    intro f hf_diam hf_sub
    by_cases hcard : f.card ≤ Nat.ceil s
    · calc ∑ y ∈ f, _ ≤ ∑ _y ∈ f, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ hterm_le_one y
        _ = (f.card : ℝ) := by simp
        _ ≤ (Nat.ceil s : ℝ) := by exact_mod_cast hcard
    · have hgt : Nat.ceil s + 1 ≤ f.card := Nat.succ_le_of_lt (not_le.mp hcard)
      have hzero : ∀ y ∈ f,
          min s (straussNeighborCount R y (x.insertPt u) : ℝ) -
            min s (straussNeighborCount R y x : ℝ) = 0 := by
        intro y hy
        have hsub_y :
            ((f.erase y : Finset ℝ) : Set ℝ) ⊆ (x.pts \ {y}) ∩ Metric.closedBall y R := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_erase] at hz
          have hzw := hf_sub hz.2
          have hzx := ((PointConfig.mem_windowFinset x Metric.isBounded_closedBall).mp hzw).1
          exact ⟨⟨hzx, hz.1⟩,
            Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hf_diam y hy z hz.2)⟩
        have hfin_y : ((x.pts \ {y}) ∩ Metric.closedBall y R).Finite :=
          (x.finite_inter Metric.isBounded_closedBall).subset
            (Set.inter_subset_inter_left _ sdiff_subset)
        have hd_ge : Nat.ceil s ≤ straussNeighborCount R y x := by
          have hcard_erase : Nat.ceil s ≤ (f.erase y).card := by
            rw [Finset.card_erase_of_mem hy]; omega
          rw [straussNeighborCount_def]
          calc Nat.ceil s ≤ (f.erase y).card := hcard_erase
            _ = ((f.erase y : Finset ℝ) : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
            _ ≤ ((x.pts \ {y}) ∩ Metric.closedBall y R).ncard := Set.ncard_le_ncard hsub_y hfin_y
        have hs_le : s ≤ (straussNeighborCount R y x : ℝ) :=
          (Nat.le_ceil s).trans (Nat.cast_le.mpr hd_ge)
        have hle_ins : straussNeighborCount R y x ≤ straussNeighborCount R y (x.insertPt u) :=
          straussNeighborCount_mono (by rw [PointConfig.pts_insertPt]; exact Set.subset_insert _ _)
        have hs_le_ins : s ≤ (straussNeighborCount R y (x.insertPt u) : ℝ) :=
          hs_le.trans (Nat.cast_le.mpr hle_ins)
        rw [min_eq_left hs_le_ins, min_eq_left hs_le, sub_self]
      rw [Finset.sum_eq_zero hzero]
      exact Nat.cast_nonneg _
  have hdiamL : ∀ y ∈ wL, ∀ z ∈ wL, dist y z ≤ R := by
    intro y hy z hz
    simp only [wL, w, Finset.mem_filter, PointConfig.mem_windowFinset,
      Metric.mem_closedBall, Real.dist_eq] at hy hz
    have hy0 := abs_le.mp hy.1.2
    have hz0 := abs_le.mp hz.1.2
    exact abs_le.mpr ⟨by linarith [hy0.1, hz.2], by linarith [hy.2, hz0.1]⟩
  have hdiamR : ∀ y ∈ wR, ∀ z ∈ wR, dist y z ≤ R := by
    intro y hy z hz
    simp only [wR, w, Finset.mem_filter, PointConfig.mem_windowFinset,
      Metric.mem_closedBall, Real.dist_eq] at hy hz
    have hy0 := abs_le.mp hy.1.2
    have hz0 := abs_le.mp hz.1.2
    exact abs_le.mpr ⟨by linarith [hy.2, hz0.2], by linarith [hy0.2, hz.2]⟩
  have hexp_le : geyerExponent R s u x ≤ s + 2 * (Nat.ceil s : ℝ) := by
    rw [geyerExponent_eq_sum_windowFinset]
    change min s (straussNeighborCount R u x : ℝ) + ∑ y ∈ w, _ ≤ s + 2 * (Nat.ceil s : ℝ)
    rw [hw_part, Finset.sum_union hw_disj]
    have hL := hsum_half wL hdiamL (Finset.filter_subset _ _)
    have hR := hsum_half wR hdiamR (Finset.filter_subset _ _)
    linarith [min_le_left s (straussNeighborCount R u x : ℝ)]
  rw [geyerCondIntensity_def]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hγ hexp_le) hβ

/-- When $0 < \gamma \le 1$ and $s \ge 0$, `geyerCondIntensity β R γ s u x ≤ β` on any metric
space. -/
theorem geyerCondIntensity_le_of_le_one {β : ℝ} (hβ : 0 ≤ β) (R : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {s : ℝ} (hs : 0 ≤ s) (u : S) (x : PointConfig S) :
    geyerCondIntensity β R γ s u x ≤ β := by
  rw [geyerCondIntensity_def]
  exact mul_le_of_le_one_right hβ (Real.rpow_le_one hγ0.le hγ1 (geyerExponent_nonneg hs u x))

/-- For saturation threshold $s = 0$, a Geyer saturation process reduces to a homogeneous Poisson
process with conditional intensity $\beta$ (`main.tex:1032`). -/
theorem geyerCondIntensity_zero_sat (β R γ : ℝ) (u : S) (x : PointConfig S) :
    geyerCondIntensity β R γ 0 u x = β := by
  have hexp : geyerExponent R 0 u x = 0 := by
    rw [geyerExponent_eq_sum_windowFinset,
      min_eq_left (Nat.cast_nonneg (straussNeighborCount R u x)), zero_add]
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [min_eq_left (Nat.cast_nonneg _), min_eq_left (Nat.cast_nonneg _), sub_self]
  rw [geyerCondIntensity_def, hexp, Real.rpow_zero, mul_one]

/-- When $s \in \mathbb{N}$ exceeds all $R$-neighbour counts around $u \notin \mathbf{x}$, a Geyer
saturation process with parameter $\gamma \ge 0$ agrees with a Strauss process with interaction
parameter $\gamma^2$ (`main.tex:1032`). -/
theorem geyerCondIntensity_eq_strauss_sq_of_large_sat (β R : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (s : ℕ)
    {u : S} {x : PointConfig S} (hu : u ∉ x.pts)
    (hsu : straussNeighborCount R u x ≤ s)
    (hsy : ∀ y ∈ x.pts, y ∈ Metric.closedBall u R →
      straussNeighborCount R y (x.insertPt u) ≤ s) :
    geyerCondIntensity β R γ (s : ℝ) u x = straussCondIntensity β R (γ ^ 2) u x := by
  classical
  have hop := geyerExponent_eq_opitz R s hu
  have hmin : min (s : ℝ) (straussNeighborCount R u x : ℝ) = (straussNeighborCount R u x : ℝ) :=
    min_eq_right (Nat.cast_le.mpr hsu)
  let w := x.windowFinset (Metric.isBounded_closedBall (x := u) (r := R))
  have hsum_eq :
      (∑' y : x.pts,
        (Metric.closedBall u R).indicator
          (fun z ↦ ({d : ℕ | 1 ≤ d ∧ d ≤ s}).indicator (fun _ ↦ (1 : ℝ))
            (straussNeighborCount R z (x.insertPt u))) y.1) =
        (straussNeighborCount R u x : ℝ) := by
    rw [tsum_subtype x.pts,
      tsum_eq_sum (s := w) fun y hy ↦ by
        by_cases hyx : y ∈ x.pts
        · rw [Set.indicator_of_mem hyx]
          exact Set.indicator_of_notMem
            (fun hyB ↦ hy ((PointConfig.mem_windowFinset x _).mpr ⟨hyx, hyB⟩)) _
        · exact Set.indicator_of_notMem hyx _]
    have hterm : ∑ y ∈ w,
        x.pts.indicator (fun z ↦ (Metric.closedBall u R).indicator
          (fun v ↦ ({d : ℕ | 1 ≤ d ∧ d ≤ s}).indicator (fun _ ↦ (1 : ℝ))
            (straussNeighborCount R v (x.insertPt u))) z) y = ∑ _y ∈ w, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨hyx, hyB⟩ := (PointConfig.mem_windowFinset x _).mp hy
      have huy : u ≠ y := fun h ↦ hu (h ▸ hyx)
      have hu_mem : u ∈ ((x.insertPt u).pts \ {y}) ∩ Metric.closedBall y R := by
        refine ⟨⟨by simp [PointConfig.pts_insertPt], huy⟩, ?_⟩
        rwa [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall]
      have hpos : 1 ≤ straussNeighborCount R y (x.insertPt u) := by
        rw [straussNeighborCount_def, Nat.one_le_iff_ne_zero]
        exact Set.ncard_ne_zero_of_mem hu_mem
          (((x.insertPt u).finite_inter Metric.isBounded_closedBall).subset
            (Set.inter_subset_inter_left _ Set.sdiff_subset))
      rw [Set.indicator_of_mem hyx, Set.indicator_of_mem hyB,
        Set.indicator_of_mem (show straussNeighborCount R y (x.insertPt u) ∈
          {d : ℕ | 1 ≤ d ∧ d ≤ s} from ⟨hpos, hsy y hyx hyB⟩)]
    rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one, PointConfig.card_windowFinset_eq_ncard,
      straussNeighborCount_def]
    congr 2
    ext v
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hv, hvB⟩ ↦ ⟨⟨hv, fun hvu ↦ hu (hvu ▸ hv)⟩, hvB⟩,
      fun ⟨⟨hv, _⟩, hvB⟩ ↦ ⟨hv, hvB⟩⟩
  rw [geyerCondIntensity_def, straussCondIntensity_def, hop, hmin, hsum_eq,
    ← two_mul, mul_comm (2 : ℝ), Real.rpow_mul hγ, Real.rpow_two, Real.rpow_natCast,
    ← pow_mul, mul_comm _ 2, pow_mul]

end GeyerSaturation

end Papers.arxiv_2405_19523
