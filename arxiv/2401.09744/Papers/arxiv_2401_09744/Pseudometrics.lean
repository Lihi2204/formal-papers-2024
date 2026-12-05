module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Weak Banach Mean and Weak Mean Pseudometrics

This module defines the Banach-interval filter and the finite-window permutation-matching
pseudometrics and equicontinuity predicates from Section 1 of Yang and Huang, *A note on weak
Banach mean equicontinuity* (`arXiv:2401.09744`, v1):

1. **Banach-interval filter (`banachIntervalFilter`)**: the filter on `ℕ × ℕ` along which the
   window length `n - m → +∞` with `m < n`.
2. **Finite-window matching and weak (Banach) mean pseudometrics**:
   - `permMatchSum`, `permMatchAvg`, `orbitMatchAvg` over `Equiv.Perm (Finset.Ico m n)` ($S_{n,m}$).
   - `upperBF`, `lowerBF`, `HasBF`, `bfDist`, `zeroUpperBFLocus`, `zeroLowerBFLocus`,
     `zeroBFLocus`, `zeroBFFiber`, `zeroLowerBFFiber`.
   - `upperF`, `lowerF`, `HasF`, `fDist`.
3. **Weak (Banach) mean equicontinuity (Definitions 1.1–1.4)**:
   - `IsUpperFContinuousAt`, `IsUpperFContinuous` (Definition 1.1).
   - `IsFContinuousAt`, `IsFContinuous` (Definition 1.2).
   - `IsUpperBFContinuousAt`, `IsUpperBFContinuous` (Definition 1.3).
   - `IsBFContinuousAt`, `IsBFContinuous` (Definition 1.4).

## Main declarations

- `Papers.arxiv_2401_09744.banachIntervalFilter`, `Papers.arxiv_2401_09744.permMatchSum`,
  `Papers.arxiv_2401_09744.permMatchAvg`, `Papers.arxiv_2401_09744.orbitMatchAvg`,
  `Papers.arxiv_2401_09744.upperBF`, `Papers.arxiv_2401_09744.lowerBF`,
  `Papers.arxiv_2401_09744.HasBF`, `Papers.arxiv_2401_09744.bfDist`,
  `Papers.arxiv_2401_09744.zeroUpperBFLocus`, `Papers.arxiv_2401_09744.zeroLowerBFLocus`,
  `Papers.arxiv_2401_09744.zeroBFLocus`, `Papers.arxiv_2401_09744.zeroBFFiber`,
  `Papers.arxiv_2401_09744.zeroLowerBFFiber`.
- `Papers.arxiv_2401_09744.IsUpperBFContinuousAt`,
  `Papers.arxiv_2401_09744.IsUpperBFContinuous`,
  `Papers.arxiv_2401_09744.IsBFContinuousAt`, `Papers.arxiv_2401_09744.IsBFContinuous`,
  `Papers.arxiv_2401_09744.upperF`, `Papers.arxiv_2401_09744.lowerF`,
  `Papers.arxiv_2401_09744.HasF`, `Papers.arxiv_2401_09744.fDist`,
  `Papers.arxiv_2401_09744.IsUpperFContinuousAt`, `Papers.arxiv_2401_09744.IsUpperFContinuous`,
  `Papers.arxiv_2401_09744.IsFContinuousAt`, `Papers.arxiv_2401_09744.IsFContinuous`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 1:
- Definition 1.1 (`main.tex:148-149`): `IsUpperFContinuousAt`, `IsUpperFContinuous`.
- Definition 1.2 (`main.tex:151-153`): `IsFContinuousAt`, `IsFContinuous`.
- Definition 1.3 (`main.tex:181-182`): `IsUpperBFContinuousAt`, `IsUpperBFContinuous`.
- Definition 1.4 (`main.tex:184`): `IsBFContinuousAt`, `IsBFContinuous`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2401_09744

/-! ### 1. Banach-interval filter -/

section BanachFilter

/-- The filter on `ℕ × ℕ` corresponding to `n - m → +∞`, formalizing `limsup_{n - m → +∞}`,
`liminf_{n - m → +∞}`, and `lim_{n - m → +∞}` over integer windows `[m, n - 1]`. -/
def banachIntervalFilter : Filter (ℕ × ℕ) :=
  Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) atTop

/-- Definitional equality for `banachIntervalFilter`. -/
lemma banachIntervalFilter_def :
    banachIntervalFilter = Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) atTop := by
  rfl

/-- Characterization of eventual membership in `banachIntervalFilter`. -/
lemma eventually_banachIntervalFilter {P : ℕ × ℕ → Prop} :
    (∀ᶠ p in banachIntervalFilter, P p) ↔ ∃ L : ℕ, ∀ m n : ℕ, L ≤ n - m → P (m, n) := by
  simp only [banachIntervalFilter, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m n h ↦ hL (n - m) h (m, n) rfl⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun b hb p hp ↦ hL p.1 p.2 (hp.symm ▸ hb)⟩

/-- Characterization of frequent membership in `banachIntervalFilter`. -/
lemma frequently_banachIntervalFilter {P : ℕ × ℕ → Prop} :
    (∃ᶠ p in banachIntervalFilter, P p) ↔ ∀ L : ℕ, ∃ m n : ℕ, L ≤ n - m ∧ P (m, n) := by
  simp only [Filter.Frequently, eventually_banachIntervalFilter]
  push Not
  rfl

/-- `banachIntervalFilter` is nontrivial (`NeBot`). -/
instance instNeBotBanachIntervalFilter : NeBot banachIntervalFilter := by
  rw [banachIntervalFilter]
  refine comap_neBot_iff.mpr fun s hs ↦ ?_
  obtain ⟨L, hL⟩ := eventually_atTop.mp hs
  exact ⟨(0, L), hL L le_rfl⟩

/-- Eventually along `banachIntervalFilter`, `m < n` (equivalently `0 < n - m`). -/
lemma eventually_fst_lt_snd_banachIntervalFilter :
    ∀ᶠ p : ℕ × ℕ in banachIntervalFilter, p.1 < p.2 := by
  rw [eventually_banachIntervalFilter]
  exact ⟨1, fun m n h ↦ by omega⟩

/-- The map `p ↦ p.2 - p.1` tends to `atTop` along `banachIntervalFilter`. -/
lemma tendsto_sub_banachIntervalFilter :
    Tendsto (fun p : ℕ × ℕ ↦ p.2 - p.1) banachIntervalFilter atTop := by
  exact tendsto_comap

/-- The map `n ↦ (0, n)` tends to `banachIntervalFilter` as `n → ∞`. -/
lemma tendsto_zero_pair_banachIntervalFilter :
    Tendsto (fun n : ℕ ↦ (0, n)) atTop banachIntervalFilter := by
  rw [banachIntervalFilter, tendsto_comap_iff]
  exact tendsto_id.congr fun _ ↦ rfl

/-- The map `n ↦ (1, n + 1)` tends to `banachIntervalFilter` as `n → ∞`. -/
lemma tendsto_one_pair_banachIntervalFilter :
    Tendsto (fun n : ℕ ↦ (1, n + 1)) atTop banachIntervalFilter := by
  rw [banachIntervalFilter, tendsto_comap_iff]
  exact tendsto_id.congr fun n ↦ (Nat.add_sub_cancel n 1).symm

/-- For any sequence of intervals `[m_r, n_r)` with `n_r - m_r → +∞`, `r ↦ (m_r, n_r)` tends to
`banachIntervalFilter`. -/
lemma tendsto_pair_banachIntervalFilter {m n : ℕ → ℕ}
    (h : Tendsto (fun r ↦ n r - m r) atTop atTop) :
    Tendsto (fun r ↦ (m r, n r)) atTop banachIntervalFilter := by
  rw [banachIntervalFilter, tendsto_comap_iff]
  exact h

/-- `banachIntervalFilter` is countably generated. -/
instance instIsCountablyGeneratedBanachIntervalFilter :
    IsCountablyGenerated banachIntervalFilter := by
  rw [banachIntervalFilter]
  infer_instance

end BanachFilter

/-! ### 2. Permutation matching averages and weak (Banach) mean pseudometrics -/

section Pseudometrics

variable {X : Type*} [PseudoMetricSpace X]

/-- Finite-window optimal permutation matching sum
$\inf_{\sigma \in S_{n,m}} \sum_{k=m}^{n-1} d(x_k, y_{\sigma(k)})$,
where $S_{n,m} = \mathrm{Perm}(\mathrm{Ico}\ m\ n)$. -/
noncomputable def permMatchSum (m n : ℕ) (x y : ℕ → X) : ℝ :=
  ⨅ σ : Equiv.Perm (Finset.Ico m n), ∑ k : Finset.Ico m n, dist (x k.1) (y (σ k).1)

/-- Definitional equality for `permMatchSum`. -/
lemma permMatchSum_def (m n : ℕ) (x y : ℕ → X) :
    permMatchSum m n x y =
      ⨅ σ : Equiv.Perm (Finset.Ico m n), ∑ k : Finset.Ico m n, dist (x k.1) (y (σ k).1) := by
  rfl

/-- `permMatchSum` is attained by some permutation in `Equiv.Perm (Finset.Ico m n)`. -/
lemma exists_perm_eq_permMatchSum (m n : ℕ) (x y : ℕ → X) :
    ∃ σ : Equiv.Perm (Finset.Ico m n),
      ∑ k : Finset.Ico m n, dist (x k.1) (y (σ k).1) = permMatchSum m n x y := by
  classical
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Finset.Ico m n) ↦ ∑ k : Finset.Ico m n, dist (x k.1) (y (σ k).1))
    Finset.univ_nonempty
  refine ⟨σ, le_antisymm ?_ ?_⟩
  · exact le_ciInf fun τ ↦ hσ τ (Finset.mem_univ τ)
  · exact ciInf_le (Set.finite_range _).bddBelow σ

/-- `permMatchSum` is at most the matching sum for any specific permutation `σ`. -/
lemma permMatchSum_le (m n : ℕ) (x y : ℕ → X) (σ : Equiv.Perm (Finset.Ico m n)) :
    permMatchSum m n x y ≤ ∑ k : Finset.Ico m n, dist (x k.1) (y (σ k).1) := by
  exact ciInf_le (Set.finite_range _).bddBelow σ

/-- `permMatchSum` is always nonnegative. -/
lemma permMatchSum_nonneg (m n : ℕ) (x y : ℕ → X) : 0 ≤ permMatchSum m n x y := by
  exact le_ciInf fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- `permMatchSum` is bounded above by `(n - m) * diam(X)` on a compact space. -/
lemma permMatchSum_le_mul_diam [CompactSpace X] (m n : ℕ) (x y : ℕ → X) :
    permMatchSum m n x y ≤ (n - m : ℕ) * Metric.diam (Set.univ : Set X) := by
  refine (permMatchSum_le m n x y 1).trans ?_
  calc
    ∑ k : Finset.Ico m n, dist (x k.1) (y ((1 : Equiv.Perm (Finset.Ico m n)) k).1)
      ≤ ∑ _k : Finset.Ico m n, Metric.diam (Set.univ : Set X) :=
        Finset.sum_le_sum fun k _ ↦
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    _ = (n - m : ℕ) * Metric.diam (Set.univ : Set X) := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]

/-- Normalized finite-window optimal permutation matching average
$\inf_{\sigma \in S_{n,m}} \frac{1}{n - m} \sum_{k=m}^{n-1} d(x_k, y_{\sigma(k)})$. -/
noncomputable def permMatchAvg (m n : ℕ) (x y : ℕ → X) : ℝ :=
  permMatchSum m n x y / (n - m : ℕ)

/-- Definitional equality for `permMatchAvg`. -/
lemma permMatchAvg_def (m n : ℕ) (x y : ℕ → X) :
    permMatchAvg m n x y = permMatchSum m n x y / (n - m : ℕ) := by
  rfl

/-- `permMatchAvg` equals the infimum of normalized sums over `Equiv.Perm (Finset.Ico m n)`. -/
lemma permMatchAvg_eq_ciInf (m n : ℕ) (x y : ℕ → X) :
    permMatchAvg m n x y =
      ⨅ σ : Equiv.Perm (Finset.Ico m n),
        (∑ k : Finset.Ico m n, dist (x k.1) (y (σ k).1)) / (n - m : ℕ) := by
  obtain ⟨σ, hσ⟩ := exists_perm_eq_permMatchSum m n x y
  rw [permMatchAvg, ← hσ]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun τ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [hσ]
    exact permMatchSum_le m n x y τ
  · exact ciInf_le (Set.finite_range _).bddBelow σ

/-- `permMatchAvg` is always nonnegative. -/
lemma permMatchAvg_nonneg (m n : ℕ) (x y : ℕ → X) : 0 ≤ permMatchAvg m n x y := by
  exact div_nonneg (permMatchSum_nonneg m n x y) (Nat.cast_nonneg _)

/-- `permMatchAvg` is bounded above by `diam(X)` on a compact space. -/
lemma permMatchAvg_le_diam [CompactSpace X] (m n : ℕ) (x y : ℕ → X) :
    permMatchAvg m n x y ≤ Metric.diam (Set.univ : Set X) := by
  by_cases h : n - m = 0
  · simp [permMatchAvg, h, Metric.diam_nonneg]
  · rw [permMatchAvg, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    simpa [mul_comm] using permMatchSum_le_mul_diam m n x y

/-- Orbit permutation matching average for a transformation `T : X → X` on window `[m, n - 1]`:
$\inf_{\sigma \in S_{n,m}} \frac{1}{n - m} \sum_{k=m}^{n-1} d(T^k x, T^{\sigma(k)} y)$. -/
noncomputable def orbitMatchAvg (T : X → X) (m n : ℕ) (x y : X) : ℝ :=
  permMatchAvg m n (fun k ↦ T^[k] x) (fun k ↦ T^[k] y)

/-- Definitional equality for `orbitMatchAvg`. -/
lemma orbitMatchAvg_def (T : X → X) (m n : ℕ) (x y : X) :
    orbitMatchAvg T m n x y = permMatchAvg m n (fun k ↦ T^[k] x) (fun k ↦ T^[k] y) := by
  rfl

/-- `orbitMatchAvg` is always nonnegative. -/
lemma orbitMatchAvg_nonneg (T : X → X) (m n : ℕ) (x y : X) : 0 ≤ orbitMatchAvg T m n x y := by
  exact permMatchAvg_nonneg m n _ _

/-- `orbitMatchAvg` is bounded above by `diam(X)` on a compact space. -/
lemma orbitMatchAvg_le_diam [CompactSpace X] (T : X → X) (m n : ℕ) (x y : X) :
    orbitMatchAvg T m n x y ≤ Metric.diam (Set.univ : Set X) := by
  exact permMatchAvg_le_diam m n _ _

/-- On a compact space, `orbitMatchAvg T p.1 p.2 x y` is bounded and cobounded along any nontrivial
filter `F : Filter (ℕ × ℕ)`. -/
lemma isBoundedUnder_orbitMatchAvg_filter [CompactSpace X] (F : Filter (ℕ × ℕ)) [NeBot F]
    (T : X → X) (x y : X) :
    IsBoundedUnder (· ≤ ·) F (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) ∧
    IsBoundedUnder (· ≥ ·) F (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) ∧
    IsCoboundedUnder (· ≤ ·) F (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) ∧
    IsCoboundedUnder (· ≥ ·) F (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) := by
  have hle : IsBoundedUnder (· ≤ ·) F (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) :=
    isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun p ↦ orbitMatchAvg_le_diam T p.1 p.2 x y⟩
  have hge : IsBoundedUnder (· ≥ ·) F (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) :=
    isBoundedUnder_of ⟨0, fun p ↦ orbitMatchAvg_nonneg T p.1 p.2 x y⟩
  exact ⟨hle, hge, hge.isCoboundedUnder_le, hle.isCoboundedUnder_ge⟩

/-- On a compact space, `orbitMatchAvg T p.1 p.2 x y` is cobounded under `banachIntervalFilter`. -/
lemma isBoundedUnder_orbitMatchAvg [CompactSpace X] (T : X → X) (x y : X) :
    IsBoundedUnder (· ≤ ·) banachIntervalFilter
      (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) ∧
    IsBoundedUnder (· ≥ ·) banachIntervalFilter
      (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) ∧
    IsCoboundedUnder (· ≤ ·) banachIntervalFilter
      (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) ∧
    IsCoboundedUnder (· ≥ ·) banachIntervalFilter
      (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) :=
  isBoundedUnder_orbitMatchAvg_filter banachIntervalFilter T x y

/-- Upper weak Banach mean pseudometric
$\overline{BF}(x, y) = \limsup_{n - m \to +\infty}
\inf_{\sigma \in S_{n,m}} \frac{1}{n - m} \sum_{k=m}^{n-1} d(T^k x, T^{\sigma(k)} y)$. -/
noncomputable def upperBF (T : X → X) (x y : X) : ℝ :=
  limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) banachIntervalFilter

/-- Definitional equality for `upperBF`. -/
lemma upperBF_def (T : X → X) (x y : X) :
    upperBF T x y =
      limsup (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) banachIntervalFilter := by
  rfl

/-- Lower weak Banach mean pseudometric
$\underline{BF}(x, y) = \liminf_{n - m \to +\infty}
\inf_{\sigma \in S_{n,m}} \frac{1}{n - m} \sum_{k=m}^{n-1} d(T^k x, T^{\sigma(k)} y)$. -/
noncomputable def lowerBF (T : X → X) (x y : X) : ℝ :=
  liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) banachIntervalFilter

/-- Definitional equality for `lowerBF`. -/
lemma lowerBF_def (T : X → X) (x y : X) :
    lowerBF T x y =
      liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) banachIntervalFilter := by
  rfl

/-- Existence of the weak Banach mean limit $BF(x, y)$, defined by
$\overline{BF}(x, y) = \underline{BF}(x, y)$. -/
def HasBF (T : X → X) (x y : X) : Prop :=
  upperBF T x y = lowerBF T x y

/-- Definitional equality for `HasBF`. -/
lemma hasBF_def (T : X → X) (x y : X) :
    HasBF T x y = (upperBF T x y = lowerBF T x y) := by
  rfl

/-- Logical characterization of `HasBF`. -/
@[simp, grind =]
lemma hasBF_iff (T : X → X) (x y : X) :
    HasBF T x y ↔ upperBF T x y = lowerBF T x y := by
  rfl

/-- The weak Banach mean distance $BF(x, y)$ (coinciding with `upperBF T x y` and `lowerBF T x y`
when `HasBF T x y` holds). -/
noncomputable def bfDist (T : X → X) (x y : X) : ℝ :=
  upperBF T x y

/-- Definitional equality for `bfDist`. -/
lemma bfDist_def (T : X → X) (x y : X) : bfDist T x y = upperBF T x y := by
  rfl

/-- On a compact space, `lowerBF T x y` is nonnegative. -/
lemma lowerBF_nonneg [CompactSpace X] (T : X → X) (x y : X) : 0 ≤ lowerBF T x y := by
  exact le_liminf_of_le (isBoundedUnder_orbitMatchAvg T x y).2.2.2
    (Eventually.of_forall fun p ↦ orbitMatchAvg_nonneg T p.1 p.2 x y)

/-- On a compact space, `lowerBF T x y ≤ upperBF T x y`. -/
lemma lowerBF_le_upperBF [CompactSpace X] (T : X → X) (x y : X) :
    lowerBF T x y ≤ upperBF T x y := by
  exact liminf_le_limsup (isBoundedUnder_orbitMatchAvg T x y).1
    (isBoundedUnder_orbitMatchAvg T x y).2.1

/-- On a compact space, `upperBF T x y` is nonnegative. -/
lemma upperBF_nonneg [CompactSpace X] (T : X → X) (x y : X) : 0 ≤ upperBF T x y :=
  (lowerBF_nonneg T x y).trans (lowerBF_le_upperBF T x y)

/-- On a compact space, `upperBF T x y ≤ diam(X)`. -/
lemma upperBF_le_diam [CompactSpace X] (T : X → X) (x y : X) :
    upperBF T x y ≤ Metric.diam (Set.univ : Set X) := by
  exact limsup_le_of_le (isBoundedUnder_orbitMatchAvg T x y).2.2.1
    (Eventually.of_forall fun p ↦ orbitMatchAvg_le_diam T p.1 p.2 x y)

/-- On a compact space, `HasBF T x y` holds if and only if `orbitMatchAvg T p.1 p.2 x y` converges
along `banachIntervalFilter` to `bfDist T x y`. -/
lemma hasBF_iff_tendsto [CompactSpace X] (T : X → X) (x y : X) :
    HasBF T x y ↔
      Tendsto (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y) banachIntervalFilter
        (𝓝 (bfDist T x y)) := by
  have hb := isBoundedUnder_orbitMatchAvg T x y
  constructor
  · intro h
    have hlo : bfDist T x y ≤ liminf (fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y)
        banachIntervalFilter := le_of_eq h
    exact tendsto_of_le_liminf_of_limsup_le hlo le_rfl hb.1 hb.2.1
  · intro h
    rw [hasBF_iff, upperBF, lowerBF, h.limsup_eq, h.liminf_eq]

/-- On a compact space, `upperBF T x y = 0` implies `HasBF T x y`. -/
lemma hasBF_of_upperBF_eq_zero [CompactSpace X] {T : X → X} {x y : X}
    (h : upperBF T x y = 0) : HasBF T x y := by
  have hlo : lowerBF T x y = 0 :=
    le_antisymm ((lowerBF_le_upperBF T x y).trans_eq h) (lowerBF_nonneg T x y)
  exact h.trans hlo.symm

/-- On a compact space, `upperBF T x x = 0`. -/
@[simp]
lemma upperBF_self [CompactSpace X] (T : X → X) (x : X) : upperBF T x x = 0 := by
  refine le_antisymm ?_ (upperBF_nonneg T x x)
  refine limsup_le_of_le (isBoundedUnder_orbitMatchAvg T x x).2.2.1
    (Eventually.of_forall fun p ↦ ?_)
  have h0 : permMatchSum p.1 p.2 (fun k ↦ T^[k] x) (fun k ↦ T^[k] x) ≤ 0 := by
    refine (permMatchSum_le p.1 p.2 _ _ 1).trans_eq ?_
    simp
  exact div_nonpos_of_nonpos_of_nonneg h0 (Nat.cast_nonneg _)

/-- On a compact space, `lowerBF T x x = 0`. -/
@[simp]
lemma lowerBF_self [CompactSpace X] (T : X → X) (x : X) : lowerBF T x x = 0 :=
  le_antisymm ((lowerBF_le_upperBF T x x).trans_eq (upperBF_self T x)) (lowerBF_nonneg T x x)

/-- The set $N(\overline{BF}) = \{(x, y) \in X \times X \mid \overline{BF}(x, y) = 0\}$. -/
def zeroUpperBFLocus (T : X → X) : Set (X × X) :=
  {p | upperBF T p.1 p.2 = 0}

/-- Definitional equality for `zeroUpperBFLocus`. -/
lemma zeroUpperBFLocus_def (T : X → X) :
    zeroUpperBFLocus T = {p | upperBF T p.1 p.2 = 0} := by
  rfl

/-- Membership in `zeroUpperBFLocus`. -/
@[simp, grind =]
lemma mem_zeroUpperBFLocus_iff {T : X → X} {p : X × X} :
    p ∈ zeroUpperBFLocus T ↔ upperBF T p.1 p.2 = 0 := by
  rfl

/-- The set $N(\underline{BF}) = \{(x, y) \in X \times X \mid \underline{BF}(x, y) = 0\}$. -/
def zeroLowerBFLocus (T : X → X) : Set (X × X) :=
  {p | lowerBF T p.1 p.2 = 0}

/-- Definitional equality for `zeroLowerBFLocus`. -/
lemma zeroLowerBFLocus_def (T : X → X) :
    zeroLowerBFLocus T = {p | lowerBF T p.1 p.2 = 0} := by
  rfl

/-- Membership in `zeroLowerBFLocus`. -/
@[simp, grind =]
lemma mem_zeroLowerBFLocus_iff {T : X → X} {p : X × X} :
    p ∈ zeroLowerBFLocus T ↔ lowerBF T p.1 p.2 = 0 := by
  rfl

/-- The set $N(BF) = \{(x, y) \in X \times X \mid BF(x, y) \text{ exists and } BF(x, y) = 0\}$. -/
def zeroBFLocus (T : X → X) : Set (X × X) :=
  {p | HasBF T p.1 p.2 ∧ bfDist T p.1 p.2 = 0}

/-- Definitional equality for `zeroBFLocus`. -/
lemma zeroBFLocus_def (T : X → X) :
    zeroBFLocus T = {p | HasBF T p.1 p.2 ∧ bfDist T p.1 p.2 = 0} := by
  rfl

/-- Membership in `zeroBFLocus`. -/
@[simp, grind =]
lemma mem_zeroBFLocus_iff {T : X → X} {p : X × X} :
    p ∈ zeroBFLocus T ↔ HasBF T p.1 p.2 ∧ bfDist T p.1 p.2 = 0 := by
  rfl

/-- On a compact space, $N(\overline{BF}) = N(BF)$. -/
theorem zeroUpperBFLocus_eq_zeroBFLocus [CompactSpace X] (T : X → X) :
    zeroUpperBFLocus T = zeroBFLocus T := by
  ext p
  simp only [mem_zeroUpperBFLocus_iff, mem_zeroBFLocus_iff, bfDist_def]
  exact ⟨fun h ↦ ⟨hasBF_of_upperBF_eq_zero h, h⟩, fun h ↦ h.2⟩

/-- Inclusion $N(BF) \subseteq N(\underline{BF})$. -/
theorem zeroBFLocus_subset_zeroLowerBFLocus (T : X → X) :
    zeroBFLocus T ⊆ zeroLowerBFLocus T := fun p hp ↦ by
  rw [mem_zeroLowerBFLocus_iff]
  exact hp.1.symm.trans hp.2

/-- The fiber $N(BF, x) = \{y \in X \mid (x, y) \in N(BF)\}$. -/
def zeroBFFiber (T : X → X) (x : X) : Set X :=
  {y | (x, y) ∈ zeroBFLocus T}

/-- Definitional equality for `zeroBFFiber`. -/
lemma zeroBFFiber_def (T : X → X) (x : X) :
    zeroBFFiber T x = {y | (x, y) ∈ zeroBFLocus T} := by
  rfl

/-- Membership in `zeroBFFiber`. -/
@[simp, grind =]
lemma mem_zeroBFFiber_iff {T : X → X} {x y : X} :
    y ∈ zeroBFFiber T x ↔ HasBF T x y ∧ bfDist T x y = 0 := by
  rfl

/-- The fiber $N(\underline{BF}, x) = \{y \in X \mid (x, y) \in N(\underline{BF})\}$. -/
def zeroLowerBFFiber (T : X → X) (x : X) : Set X :=
  {y | (x, y) ∈ zeroLowerBFLocus T}

/-- Definitional equality for `zeroLowerBFFiber`. -/
lemma zeroLowerBFFiber_def (T : X → X) (x : X) :
    zeroLowerBFFiber T x = {y | (x, y) ∈ zeroLowerBFLocus T} := by
  rfl

/-- Membership in `zeroLowerBFFiber`. -/
@[simp, grind =]
lemma mem_zeroLowerBFFiber_iff {T : X → X} {x y : X} :
    y ∈ zeroLowerBFFiber T x ↔ lowerBF T x y = 0 := by
  rfl

/-- Definition 1.3 (pointwise): `(X, T)` is $\overline{BF}$-continuous at `x ∈ X` if for every
`ε > 0` there is `δ > 0` such that `dist x y < δ` implies `upperBF T x y < ε`. -/
def IsUpperBFContinuousAt (T : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → upperBF T x y < ε

/-- Definitional equality for `IsUpperBFContinuousAt`. -/
lemma isUpperBFContinuousAt_def (T : X → X) (x : X) :
    IsUpperBFContinuousAt T x =
      (∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → upperBF T x y < ε) := by
  rfl

/-- Logical characterization of `IsUpperBFContinuousAt`. -/
@[simp, grind =]
lemma isUpperBFContinuousAt_iff (T : X → X) (x : X) :
    IsUpperBFContinuousAt T x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → upperBF T x y < ε := by
  rfl

/-- Definition 1.3 (global): `(X, T)` is $\overline{BF}$-continuous (weak Banach mean
equicontinuous) if it is $\overline{BF}$-continuous at every `x ∈ X`. -/
def IsUpperBFContinuous (T : X → X) : Prop :=
  ∀ x : X, IsUpperBFContinuousAt T x

/-- Definitional equality for `IsUpperBFContinuous`. -/
lemma isUpperBFContinuous_def (T : X → X) :
    IsUpperBFContinuous T = (∀ x : X, IsUpperBFContinuousAt T x) := by
  rfl

/-- Logical characterization of `IsUpperBFContinuous`. -/
@[simp, grind =]
lemma isUpperBFContinuous_iff (T : X → X) :
    IsUpperBFContinuous T ↔ ∀ x : X, IsUpperBFContinuousAt T x := by
  rfl

/-- Definition 1.4 (pointwise): `(X, T)` is $BF$-continuous at `x ∈ X` if for every `ε > 0` there
is `δ > 0` such that `dist x y < δ` implies `HasBF T x y` and `bfDist T x y < ε`. -/
def IsBFContinuousAt (T : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → HasBF T x y ∧ bfDist T x y < ε

/-- Definitional equality for `IsBFContinuousAt`. -/
lemma isBFContinuousAt_def (T : X → X) (x : X) :
    IsBFContinuousAt T x =
      (∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → HasBF T x y ∧ bfDist T x y < ε) := by
  rfl

/-- Logical characterization of `IsBFContinuousAt`. -/
@[simp, grind =]
lemma isBFContinuousAt_iff (T : X → X) (x : X) :
    IsBFContinuousAt T x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → HasBF T x y ∧ bfDist T x y < ε := by
  rfl

/-- Definition 1.4 (global): `(X, T)` is $BF$-continuous if it is $BF$-continuous at every
`x ∈ X`. -/
def IsBFContinuous (T : X → X) : Prop :=
  ∀ x : X, IsBFContinuousAt T x

/-- Definitional equality for `IsBFContinuous`. -/
lemma isBFContinuous_def (T : X → X) :
    IsBFContinuous T = (∀ x : X, IsBFContinuousAt T x) := by
  rfl

/-- Logical characterization of `IsBFContinuous`. -/
@[simp, grind =]
lemma isBFContinuous_iff (T : X → X) :
    IsBFContinuous T ↔ ∀ x : X, IsBFContinuousAt T x := by
  rfl

/-- Every $BF$-continuous system is $\overline{BF}$-continuous. -/
theorem IsBFContinuous.isUpperBFContinuous {T : X → X} (h : IsBFContinuous T) :
    IsUpperBFContinuous T := by
  intro x ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h x ε hε
  exact ⟨δ, hδ, fun y hy ↦ by simpa [bfDist_def] using (hδ' y hy).2⟩

/-- Upper weak-mean pseudometric of Zheng and Zheng:
$\overline{F}(x, y) = \limsup_{n \to +\infty}
\inf_{\sigma \in S_n} \frac{1}{n} \sum_{k=1}^{n} d(T^k x, T^{\sigma(k)} y)$. -/
noncomputable def upperF (T : X → X) (x y : X) : ℝ :=
  limsup (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) atTop

/-- Definitional equality for `upperF`. -/
lemma upperF_def (T : X → X) (x y : X) :
    upperF T x y = limsup (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) atTop := by
  rfl

/-- Lower weak-mean pseudometric of Zheng and Zheng:
$\underline{F}(x, y) = \liminf_{n \to +\infty}
\inf_{\sigma \in S_n} \frac{1}{n} \sum_{k=1}^{n} d(T^k x, T^{\sigma(k)} y)$. -/
noncomputable def lowerF (T : X → X) (x y : X) : ℝ :=
  liminf (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) atTop

/-- Definitional equality for `lowerF`. -/
lemma lowerF_def (T : X → X) (x y : X) :
    lowerF T x y = liminf (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) atTop := by
  rfl

/-- Existence of the weak-mean limit $F(x, y)$, defined by
$\overline{F}(x, y) = \underline{F}(x, y)$. -/
def HasF (T : X → X) (x y : X) : Prop :=
  upperF T x y = lowerF T x y

/-- Definitional equality for `HasF`. -/
lemma hasF_def (T : X → X) (x y : X) :
    HasF T x y = (upperF T x y = lowerF T x y) := by
  rfl

/-- Logical characterization of `HasF`. -/
@[simp, grind =]
lemma hasF_iff (T : X → X) (x y : X) :
    HasF T x y ↔ upperF T x y = lowerF T x y := by
  rfl

/-- The weak-mean limit $F(x, y)$. -/
noncomputable def fDist (T : X → X) (x y : X) : ℝ :=
  upperF T x y

/-- Definitional equality for `fDist`. -/
lemma fDist_def (T : X → X) (x y : X) : fDist T x y = upperF T x y := by
  rfl

/-- On a compact space, `orbitMatchAvg T 1 (n + 1) x y` is bounded and cobounded under `atTop`. -/
lemma isBoundedUnder_orbitMatchAvg_one [CompactSpace X] (T : X → X) (x y : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) ∧
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) ∧
    IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) := by
  have hle : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) :=
    isBoundedUnder_of
      ⟨Metric.diam (Set.univ : Set X), fun n ↦ orbitMatchAvg_le_diam T 1 (n + 1) x y⟩
  have hge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ orbitMatchAvg T 1 (n + 1) x y) :=
    isBoundedUnder_of ⟨0, fun n ↦ orbitMatchAvg_nonneg T 1 (n + 1) x y⟩
  exact ⟨hle, hge, hge.isCoboundedUnder_le, hle.isCoboundedUnder_ge⟩

/-- On a compact space, `lowerBF T x y ≤ lowerF T x y`. -/
lemma lowerBF_le_lowerF [CompactSpace X] (T : X → X) (x y : X) :
    lowerBF T x y ≤ lowerF T x y := by
  exact tendsto_one_pair_banachIntervalFilter.liminf_le_liminf_comp
    (u := fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y)
    (isBoundedUnder_orbitMatchAvg_one T x y).2.2.2
    (isBoundedUnder_orbitMatchAvg T x y).2.1

/-- On a compact space, `lowerF T x y ≤ upperF T x y`. -/
lemma lowerF_le_upperF [CompactSpace X] (T : X → X) (x y : X) :
    lowerF T x y ≤ upperF T x y := by
  exact liminf_le_limsup (isBoundedUnder_orbitMatchAvg_one T x y).1
    (isBoundedUnder_orbitMatchAvg_one T x y).2.1

/-- On a compact space, `upperF T x y ≤ upperBF T x y`. -/
lemma upperF_le_upperBF [CompactSpace X] (T : X → X) (x y : X) :
    upperF T x y ≤ upperBF T x y := by
  exact tendsto_one_pair_banachIntervalFilter.limsup_comp_le_limsup
    (u := fun p : ℕ × ℕ ↦ orbitMatchAvg T p.1 p.2 x y)
    (isBoundedUnder_orbitMatchAvg_one T x y).2.2.1
    (isBoundedUnder_orbitMatchAvg T x y).1

/-- On a compact space, `upperF T x y` is nonnegative. -/
lemma upperF_nonneg [CompactSpace X] (T : X → X) (x y : X) : 0 ≤ upperF T x y :=
  (lowerBF_nonneg T x y).trans ((lowerBF_le_lowerF T x y).trans (lowerF_le_upperF T x y))

/-- On a compact space, `upperF T x x = 0`. -/
@[simp]
lemma upperF_self [CompactSpace X] (T : X → X) (x : X) : upperF T x x = 0 :=
  le_antisymm ((upperF_le_upperBF T x x).trans_eq (upperBF_self T x)) (upperF_nonneg T x x)

/-- On a compact space, `HasBF T x y` implies `HasF T x y` and `fDist T x y = bfDist T x y`. -/
lemma hasF_of_hasBF [CompactSpace X] {T : X → X} {x y : X} (h : HasBF T x y) :
    HasF T x y ∧ fDist T x y = bfDist T x y := by
  have h1 := lowerBF_le_lowerF T x y
  have h2 := lowerF_le_upperF T x y
  have h3 := upperF_le_upperBF T x y
  have heq : upperBF T x y = lowerBF T x y := h
  exact ⟨by rw [hasF_iff]; linarith, by simp only [fDist_def, bfDist_def]; linarith⟩

/-- Definition 1.1 (pointwise): `(X, T)` is $\overline{F}$-continuous at `x ∈ X`. -/
def IsUpperFContinuousAt (T : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → upperF T x y < ε

/-- Definitional equality for `IsUpperFContinuousAt`. -/
lemma isUpperFContinuousAt_def (T : X → X) (x : X) :
    IsUpperFContinuousAt T x =
      (∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → upperF T x y < ε) := by
  rfl

/-- Logical characterization of `IsUpperFContinuousAt`. -/
@[simp, grind =]
lemma isUpperFContinuousAt_iff (T : X → X) (x : X) :
    IsUpperFContinuousAt T x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → upperF T x y < ε := by
  rfl

/-- Definition 1.1 (global): `(X, T)` is $\overline{F}$-continuous (weak mean equicontinuous). -/
def IsUpperFContinuous (T : X → X) : Prop :=
  ∀ x : X, IsUpperFContinuousAt T x

/-- Definitional equality for `IsUpperFContinuous`. -/
lemma isUpperFContinuous_def (T : X → X) :
    IsUpperFContinuous T = (∀ x : X, IsUpperFContinuousAt T x) := by
  rfl

/-- Logical characterization of `IsUpperFContinuous`. -/
@[simp, grind =]
lemma isUpperFContinuous_iff (T : X → X) :
    IsUpperFContinuous T ↔ ∀ x : X, IsUpperFContinuousAt T x := by
  rfl

/-- Definition 1.2 (pointwise): `(X, T)` is $F$-continuous at `x ∈ X`. -/
def IsFContinuousAt (T : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → HasF T x y ∧ fDist T x y < ε

/-- Definitional equality for `IsFContinuousAt`. -/
lemma isFContinuousAt_def (T : X → X) (x : X) :
    IsFContinuousAt T x =
      (∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → HasF T x y ∧ fDist T x y < ε) := by
  rfl

/-- Logical characterization of `IsFContinuousAt`. -/
@[simp, grind =]
lemma isFContinuousAt_iff (T : X → X) (x : X) :
    IsFContinuousAt T x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist x y < δ → HasF T x y ∧ fDist T x y < ε := by
  rfl

/-- Definition 1.2 (global): `(X, T)` is $F$-continuous. -/
def IsFContinuous (T : X → X) : Prop :=
  ∀ x : X, IsFContinuousAt T x

/-- Definitional equality for `IsFContinuous`. -/
lemma isFContinuous_def (T : X → X) :
    IsFContinuous T = (∀ x : X, IsFContinuousAt T x) := by
  rfl

/-- Logical characterization of `IsFContinuous`. -/
@[simp, grind =]
lemma isFContinuous_iff (T : X → X) :
    IsFContinuous T ↔ ∀ x : X, IsFContinuousAt T x := by
  rfl

/-- Every $F$-continuous system is $\overline{F}$-continuous. -/
theorem IsFContinuous.isUpperFContinuous {T : X → X} (h : IsFContinuous T) :
    IsUpperFContinuous T := by
  intro x ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h x ε hε
  exact ⟨δ, hδ, fun y hy ↦ by simpa [fDist_def] using (hδ' y hy).2⟩

/-- Weak Banach mean equicontinuity implies weak mean equicontinuity on a compact metric space. -/
theorem isUpperFContinuous_of_isUpperBFContinuous [CompactSpace X] {T : X → X}
    (h : IsUpperBFContinuous T) : IsUpperFContinuous T := by
  intro x ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h x ε hε
  exact ⟨δ, hδ, fun y hy ↦ (upperF_le_upperBF T x y).trans_lt (hδ' y hy)⟩

end Pseudometrics

end Papers.arxiv_2401_09744
