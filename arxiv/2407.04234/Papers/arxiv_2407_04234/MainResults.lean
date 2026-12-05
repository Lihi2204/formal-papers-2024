module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Subinvariant metric functionals for nonexpansive mappings", arXiv:2407.04234 (v1),
   https://arxiv.org/abs/2407.04234, DOI: https://doi.org/10.1080/01630563.2025.2528908.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KohlbergNeyman
public import Papers.arxiv_2407_04234.ConvexityAndDelta
public import Papers.arxiv_2407_04234.Foundations
public import Papers.arxiv_2407_04234.LpAndDirectSums

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Main Theorems: Subinvariant Metric Functionals and Common Fixed Points

This module formalizes Section 3 and the proofs in Section 5 of Armando W. Gutiérrez and Olavi
Nevanlinna, *"Subinvariant metric functionals for nonexpansive mappings"* (`arXiv:2407.04234v1`):

1. **Minimal displacement and Kohlberg--Neyman asymptotic escape rate** (`minimalDisplacement`,
   `kohlbergNeyman_escapeRate`, `minimalDisplacement_eq_zero_of_tendsto_div_zero`,
   `minimalDisplacement_eq_zero_of_isBounded`): for any nonexpansive self-map $T : X \to X$ on a
   nonempty convex subset $X$ of a real Banach space $E$,
   $\lim_{n \to \infty} \|T^n y\| / n = \inf_{x \in X} \|x - Tx\|$, which vanishes whenever $X$ is
   bounded or some orbit has sublinear growth.
2. **Existence of subinvariant metric functionals for commuting affine nonexpansive families**
   (`exists_subinvariant_of_commuting_affine`, `exists_subinvariant_of_commuting_affine_zero`):
   if $\mathcal{F}$ is a commuting family of affine nonexpansive maps $E \to E$ leaving a
   nonempty convex set $X \subseteq E$ invariant with $m(T, X) = 0$ for all $T \in \mathcal{F}$,
   then there exists $\mathbf{h} \in X^\diamondsuit$ subinvariant for every $T \in \mathcal{F}$.
3. **Existence of subinvariant metric functionals for general commuting nonexpansive families**
   (`exists_subinvariant_of_commuting_nonexpansive`,
   `exists_subinvariant_of_commuting_nonexpansive_zero`): without convexity of $X$ or affinity of
   the maps, if $\mathcal{F}$ is a commuting family of nonexpansive maps $E \to E$ leaving
   $X \subseteq E$ invariant and admitting $x_0 \in X$ with
   $\|T^n x_0 - T^{n+1} x_0\| \to 0$ for all $T \in \mathcal{F}$, then some
   $\mathbf{h} \in X^\diamondsuit$ is subinvariant for all $T \in \mathcal{F}$.
4. **Common fixed points in $\ell_p$ ($1 \le p < \infty$)**
   (`exists_common_fixedPt_lp_of_bounded`, `exists_common_fixedPt_lp_ofReal_of_bounded`): every
   commuting family of affine nonexpansive mappings on $\ell_p(\mathbb{N})$ preserving a nonempty
   bounded set $B \subseteq \ell_p(\mathbb{N})$ admits a common fixed point
   $z \in \ell_p(\mathbb{N})$.
5. **Fixed points on weakly compact subsets of Opial normed spaces**
   (`exists_fixedPt_of_subinvariant_metricFunctional`,
   `exists_mem_fixedPt_of_subinvariant_subsetMetricFunctional`): any mapping $T : X \to X$ on a
   nonempty weakly compact subset $X$ of a normed space with Opial's property admitting a
   subinvariant metric functional has a fixed point in $X$.

## Main declarations

- `minimalDisplacement`, `minimalDisplacement_def`, `minimalDisplacement_nonneg`,
  `minimalDisplacement_le`.
- `exists_subinvariant_of_commuting_affine`, `exists_subinvariant_of_commuting_affine_zero`.
- `kohlbergNeyman_escapeRate`, `minimalDisplacement_eq_zero_of_tendsto_div_zero`,
  `minimalDisplacement_eq_zero_of_isBounded`.
- `exists_subinvariant_of_commuting_nonexpansive`,
  `exists_subinvariant_of_commuting_nonexpansive_zero`.
- `exists_common_fixedPt_lp_of_bounded`, `exists_common_fixedPt_lp_ofReal_of_bounded`.
- `exists_fixedPt_of_subinvariant_metricFunctional`,
  `exists_mem_fixedPt_of_subinvariant_subsetMetricFunctional`.
- `mainResults_joint_intended_witness`: simultaneous verification of the main theorems on the
  infinite-dimensional spaces $\ell^2(\mathbb{N})$ and $\ell^1(\mathbb{N})$.

## Source correspondence

- Section 3, minimal displacement: `minimalDisplacement`.
- Section 3 & Section 5, Theorem 3.1 (`\label{thm:1}`): `exists_subinvariant_of_commuting_affine`,
  `exists_subinvariant_of_commuting_affine_zero`.
- Section 3, Remark 3.2 (`\label{rem:1}`): `kohlbergNeyman_escapeRate`,
  `minimalDisplacement_eq_zero_of_tendsto_div_zero`, `minimalDisplacement_eq_zero_of_isBounded`.
- Section 3 & Section 5, Theorem 3.3 (`\label{thm:2}`):
  `exists_subinvariant_of_commuting_nonexpansive`,
  `exists_subinvariant_of_commuting_nonexpansive_zero`.
- Section 3 & Section 5, Corollary 3.4 (`\label{cor:1}`): `exists_common_fixedPt_lp_of_bounded`,
  `exists_common_fixedPt_lp_ofReal_of_bounded`.
- Section 3 & Section 5, Theorem 3.5 (`\label{thm:3}`):
  `exists_fixedPt_of_subinvariant_metricFunctional`,
  `exists_mem_fixedPt_of_subinvariant_subsetMetricFunctional`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2407_04234

/-! ### Minimal displacement and Kohlberg--Neyman escape rate -/

section MinimalDisplacementAndKohlbergNeyman

/-- The minimal displacement $m(T, X) = \inf_{x \in X} \|x - Tx\|$ of a mapping $T : E \to E$ on
a subset $X \subseteq E$. -/
noncomputable abbrev minimalDisplacement {E : Type*} [SeminormedAddCommGroup E] (T : E → E)
    (X : Set E) : ℝ :=
  Metric.minimalDisplacement T X

/-- Definitional unfolding of `minimalDisplacement`. -/
theorem minimalDisplacement_def {E : Type*} [SeminormedAddCommGroup E] (T : E → E) (X : Set E) :
    minimalDisplacement T X = sInf ((fun x : E ↦ ‖x - T x‖) '' X) :=
  Metric.minimalDisplacement_def T X

/-- Minimal displacement is always nonnegative. -/
theorem minimalDisplacement_nonneg {E : Type*} [SeminormedAddCommGroup E] (T : E → E) (X : Set E) :
    0 ≤ minimalDisplacement T X :=
  Metric.minimalDisplacement_nonneg T X

/-- Every point $x \in X$ upper-bounds `minimalDisplacement T X` by $\|x - Tx\|$. -/
theorem minimalDisplacement_le {E : Type*} [SeminormedAddCommGroup E] (T : E → E) {X : Set E}
    {x : E} (hx : x ∈ X) :
    minimalDisplacement T X ≤ ‖x - T x‖ :=
  Metric.minimalDisplacement_le T hx

/-- **Kohlberg--Neyman asymptotic escape rate**: for every nonexpansive self-map $T$ of a
nonempty convex subset $X$ of a real Banach space $E$ and every $y \in X$,
$\lim_{n \to \infty} \|T^n y\| / n = m(T, X)$. -/
theorem kohlbergNeyman_escapeRate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : Set E} (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    {T : E → E} (hT : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ ‖x - y‖)
    (hmaps : Set.MapsTo T X X) {y : E} (hy : y ∈ X) :
    Tendsto (fun n : ℕ ↦ ‖T^[n] y‖ / (n : ℝ)) atTop (𝓝 (minimalDisplacement T X)) :=
  Metric.kohlbergNeyman_tendsto hX_ne hX_conv hT hmaps hy

/-- If some $y \in X$ satisfies $\lim_{n \to \infty} \|T^n y\| / n = 0$ for a nonexpansive
self-map $T$ of a convex subset $X$ of a Banach space, then $m(T, X) = 0$. -/
theorem minimalDisplacement_eq_zero_of_tendsto_div_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : Set E} (hX_conv : Convex ℝ X)
    {T : E → E} (hT : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ ‖x - y‖)
    (hmaps : Set.MapsTo T X X) {y : E} (hy : y ∈ X)
    (hlim : Tendsto (fun n : ℕ ↦ ‖T^[n] y‖ / (n : ℝ)) atTop (𝓝 0)) :
    minimalDisplacement T X = 0 :=
  tendsto_nhds_unique (kohlbergNeyman_escapeRate ⟨y, hy⟩ hX_conv hT hmaps hy) hlim

/-- If $X$ is a nonempty bounded convex subset of a real Banach space $E$ and $T : E \to E$ is
nonexpansive on $X$ with $T(X) \subseteq X$, then $m(T, X) = 0$. -/
theorem minimalDisplacement_eq_zero_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : Set E} (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X)
    {T : E → E} (hT : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ ‖x - y‖)
    (hmaps : Set.MapsTo T X X) :
    minimalDisplacement T X = 0 :=
  Metric.minimalDisplacement_eq_zero_of_isBounded hX_ne hX_conv hX_bdd hT hmaps

end MinimalDisplacementAndKohlbergNeyman

/-! ### Private helpers for finite-subfamily compactness, Cesàro averages, and orbits -/

section PrivateHelpers

private noncomputable def cesaroAvg {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (U : E → E) (n : ℕ) (y : E) : E :=
  ((1 : ℝ) / ((n : ℝ) + 1)) • ∑ i ∈ Finset.range (n + 1), U^[i] y

private lemma cesaroAvg_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX_conv : Convex ℝ X) {U : E → E} (hU : Set.MapsTo U X X)
    {y : E} (hy : y ∈ X) (n : ℕ) :
    cesaroAvg U n y ∈ X := by
  let s : Finset ℕ := Finset.range (n + 1)
  let w : ℕ → ℝ := fun _ ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hw0 : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i ∈ s, w i = 1 := by
    simp only [s, w, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
  have hw_pos : 0 < ∑ i ∈ s, w i := hw1 ▸ zero_lt_one
  have hz : ∀ i ∈ s, U^[i] y ∈ X := fun i _ ↦ hU.iterate i hy
  simpa only [cesaroAvg, Finset.centerMass, hw1, inv_one, one_smul, w, ← Finset.smul_sum] using
    hX_conv.centerMass_mem hw0 hw_pos hz

private lemma affine_map_cesaroAvg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E → E} (hA : ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, A x = L x + c)
    (U : E → E) (n : ℕ) (y : E) :
    A (cesaroAvg U n y) =
      ((1 : ℝ) / ((n : ℝ) + 1)) • ∑ i ∈ Finset.range (n + 1), A (U^[i] y) := by
  rcases hA with ⟨L, c, hA_eq⟩
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [cesaroAvg, hA_eq, map_smul, map_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_add]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ (n + 1) c, smul_smul, Nat.cast_add, Nat.cast_one]
  have hmul : ((1 : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 := by field_simp [hpos]
  rw [hmul, one_smul]

private lemma norm_commute_affine_nonexpansive_cesaroAvg_sub
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A U : E → E} (hcomm : A ∘ U = U ∘ A)
    (hA_aff : ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, A x = L x + c)
    (hU_lip : LipschitzWith 1 U) (y : E) (n : ℕ) :
    ‖A (cesaroAvg U n y) - cesaroAvg U n y‖ ≤ ‖A y - y‖ := by
  rw [affine_map_cesaroAvg hA_aff U n y, cesaroAvg, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have hcomm_fn : Function.Commute A U := fun x ↦ congrFun hcomm x
  have hterm : ∀ i : ℕ, ‖A (U^[i] y) - U^[i] y‖ ≤ ‖A y - y‖ := by
    intro i
    rw [(hcomm_fn.iterate_right i).eq y, ← dist_eq_norm, ← dist_eq_norm]
    simpa only [one_pow, NNReal.coe_one, one_mul] using
      (LipschitzWith.iterate hU_lip i).dist_le_mul (A y) y
  calc ((1 : ℝ) / ((n : ℝ) + 1)) * ‖∑ i ∈ Finset.range (n + 1), (A (U^[i] y) - U^[i] y)‖
      ≤ ((1 : ℝ) / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), ‖A (U^[i] y) - U^[i] y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((1 : ℝ) / ((n : ℝ) + 1)) * ∑ _i ∈ Finset.range (n + 1), ‖A y - y‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = ‖A y - y‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, Nat.cast_add,
          Nat.cast_one]
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        have hmul : ((1 : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 := by field_simp [hpos]
        rw [hmul, one_mul]

private lemma norm_affine_cesaroAvg_sub_self
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → E} (hU_aff : ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, U x = L x + c)
    (y : E) (n : ℕ) :
    ‖U (cesaroAvg U n y) - cesaroAvg U n y‖ ≤ ‖U^[n + 1] y - y‖ / ((n : ℝ) + 1) := by
  rw [affine_map_cesaroAvg hU_aff U n y, cesaroAvg, ← smul_sub, ← Finset.sum_sub_distrib]
  have htel : ∑ i ∈ Finset.range (n + 1), (U (U^[i] y) - U^[i] y) = U^[n + 1] y - y := by
    have h := Finset.sum_range_sub (fun i ↦ U^[i] y) (n + 1)
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h
  rw [htel, norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_comm, ← div_eq_mul_inv]

private noncomputable def iterCesaroTuple {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {k : ℕ} (T : Fin k → (E → E)) (w : E) (n : ℕ) : ℕ → E
  | 0 => w
  | j + 1 =>
      if hj : j < k then cesaroAvg (T ⟨j, hj⟩) n (iterCesaroTuple T w n j)
      else iterCesaroTuple T w n j

private lemma iterCesaroTuple_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX_conv : Convex ℝ X) {k : ℕ} {T : Fin k → (E → E)}
    (hmaps : ∀ i : Fin k, Set.MapsTo (T i) X X) {w : E} (hw : w ∈ X) (n j : ℕ) :
    iterCesaroTuple T w n j ∈ X := by
  induction j with
  | zero => exact hw
  | succ j ih =>
      dsimp only [iterCesaroTuple]
      split_ifs with hj
      · exact cesaroAvg_mem_convex hX_conv (hmaps ⟨j, hj⟩) ih n
      · exact ih

private lemma affine_iterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U : E → E} (hU : ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, U x = L x + c) (m : ℕ) :
    ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, U^[m] x = L x + c := by
  rcases hU with ⟨L, c, hL⟩
  induction m with
  | zero => exact ⟨LinearMap.id, 0, fun x ↦ by simp⟩
  | succ t iht =>
      rcases iht with ⟨Lt, ct, hLt⟩
      refine ⟨L.comp Lt, L ct + c, fun x ↦ ?_⟩
      simp only [Function.iterate_succ_apply', hL, hLt, LinearMap.comp_apply, map_add]
      abel

private lemma norm_iterate_iterCesaroTuple_sub_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {T : Fin k → (E → E)} (hcomm : ∀ i j : Fin k, T i ∘ T j = T j ∘ T i)
    (haff : ∀ i : Fin k, ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, T i x = L x + c)
    (hlip : ∀ i : Fin k, LipschitzWith 1 (T i)) (i : Fin k) (w : E) (n j : ℕ) (hj : j ≤ k) :
    ‖(T i)^[n + 1] (iterCesaroTuple T w n j) - iterCesaroTuple T w n j‖ ≤
      ‖(T i)^[n + 1] w - w‖ := by
  induction j with
  | zero => rfl
  | succ m ihm =>
      have hmk : m < k := hj
      have hstep_m : iterCesaroTuple T w n (m + 1) =
          cesaroAvg (T ⟨m, hmk⟩) n (iterCesaroTuple T w n m) := by
        simp only [iterCesaroTuple, hmk, ↓reduceDIte]
      rw [hstep_m]
      have hcomm_iter : (T i)^[n + 1] ∘ T ⟨m, hmk⟩ = T ⟨m, hmk⟩ ∘ (T i)^[n + 1] := by
        ext z
        exact ((Function.Commute.iterate_left
          (fun y ↦ congrFun (hcomm i ⟨m, hmk⟩) y) (n + 1)).eq z)
      have haff_iter : ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, (T i)^[n + 1] x = L x + c :=
        affine_iterate (haff i) (n + 1)
      exact (norm_commute_affine_nonexpansive_cesaroAvg_sub hcomm_iter haff_iter
        (hlip ⟨m, hmk⟩) _ n).trans (ihm hmk.le)

private lemma norm_iterCesaroTuple_sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {T : Fin k → (E → E)} (hcomm : ∀ i j : Fin k, T i ∘ T j = T j ∘ T i)
    (haff : ∀ i : Fin k, ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, T i x = L x + c)
    (hlip : ∀ i : Fin k, LipschitzWith 1 (T i)) (w : E) (n j : ℕ) (hj : j ≤ k)
    (i : Fin k) (hi : i.1 < j) :
    ‖T i (iterCesaroTuple T w n j) - iterCesaroTuple T w n j‖ ≤
      ‖(T i)^[n + 1] w - w‖ / ((n : ℝ) + 1) := by
  induction j with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ j ih =>
      have hjk : j < k := hj
      have hstep : iterCesaroTuple T w n (j + 1) =
          cesaroAvg (T ⟨j, hjk⟩) n (iterCesaroTuple T w n j) := by
        simp only [iterCesaroTuple, hjk, ↓reduceDIte]
      rw [hstep]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hij | hij
      · exact (norm_commute_affine_nonexpansive_cesaroAvg_sub (hcomm i ⟨j, hjk⟩) (haff i)
          (hlip ⟨j, hjk⟩) _ n).trans (ih hjk.le hij)
      · have hieq : i = ⟨j, hjk⟩ := Fin.ext hij
        rw [hieq]
        refine (norm_affine_cesaroAvg_sub_self (haff ⟨j, hjk⟩) _ n).trans ?_
        exact div_le_div_of_nonneg_right
          (norm_iterate_iterCesaroTuple_sub_le hcomm haff hlip ⟨j, hjk⟩ w n j hjk.le)
          (by positivity)

private noncomputable def orbitProdTuple {E : Type*} {k : ℕ} (T : Fin k → (E → E))
    (x₀ : E) (n : ℕ) : ℕ → E
  | 0 => x₀
  | j + 1 =>
      if hj : j < k then (T ⟨j, hj⟩)^[n] (orbitProdTuple T x₀ n j)
      else orbitProdTuple T x₀ n j

private lemma orbitProdTuple_mem {E : Type*} {X : Set E} {k : ℕ} {T : Fin k → (E → E)}
    (hmaps : ∀ i : Fin k, Set.MapsTo (T i) X X) {x₀ : E} (hx₀ : x₀ ∈ X) (n j : ℕ) :
    orbitProdTuple T x₀ n j ∈ X := by
  induction j with
  | zero => exact hx₀
  | succ j ih =>
      dsimp only [orbitProdTuple]
      split_ifs with hj
      · exact (hmaps ⟨j, hj⟩).iterate n ih
      · exact ih

private lemma norm_iterate_succ_sub_iterate_orbitProdTuple
    {E : Type*} [SeminormedAddCommGroup E]
    {k : ℕ} {T : Fin k → (E → E)} (hcomm : ∀ i j : Fin k, T i ∘ T j = T j ∘ T i)
    (hlip : ∀ i : Fin k, LipschitzWith 1 (T i)) (i : Fin k) (x₀ : E) (n j : ℕ) (hj : j ≤ k) :
    ‖(T i)^[n + 1] (orbitProdTuple T x₀ n j) - (T i)^[n] (orbitProdTuple T x₀ n j)‖ ≤
      ‖(T i)^[n] x₀ - (T i)^[n + 1] x₀‖ := by
  induction j with
  | zero => exact (norm_sub_rev ((T i)^[n + 1] x₀) ((T i)^[n] x₀)).le
  | succ m ihm =>
      have hmk : m < k := hj
      have hstep_m : orbitProdTuple T x₀ n (m + 1) =
          (T ⟨m, hmk⟩)^[n] (orbitProdTuple T x₀ n m) := by
        simp only [orbitProdTuple, hmk, ↓reduceDIte]
      rw [hstep_m]
      have hcomm_fn : Function.Commute (T i) (T ⟨m, hmk⟩) :=
        fun y ↦ congrFun (hcomm i ⟨m, hmk⟩) y
      have h1 : (T i)^[n + 1] ((T ⟨m, hmk⟩)^[n] (orbitProdTuple T x₀ n m)) =
          (T ⟨m, hmk⟩)^[n] ((T i)^[n + 1] (orbitProdTuple T x₀ n m)) :=
        ((hcomm_fn.iterate_left (n + 1)).iterate_right n).eq _
      have h2 : (T i)^[n] ((T ⟨m, hmk⟩)^[n] (orbitProdTuple T x₀ n m)) =
          (T ⟨m, hmk⟩)^[n] ((T i)^[n] (orbitProdTuple T x₀ n m)) :=
        ((hcomm_fn.iterate_left n).iterate_right n).eq _
      rw [h1, h2, ← dist_eq_norm, ← dist_eq_norm]
      have hle : dist ((T ⟨m, hmk⟩)^[n] ((T i)^[n + 1] (orbitProdTuple T x₀ n m)))
          ((T ⟨m, hmk⟩)^[n] ((T i)^[n] (orbitProdTuple T x₀ n m))) ≤
          dist ((T i)^[n + 1] (orbitProdTuple T x₀ n m))
            ((T i)^[n] (orbitProdTuple T x₀ n m)) := by
        simpa only [one_pow, NNReal.coe_one, one_mul] using
          (LipschitzWith.iterate (hlip ⟨m, hmk⟩) n).dist_le_mul _ _
      rw [dist_eq_norm, dist_eq_norm] at hle ⊢
      exact hle.trans (ihm hmk.le)

private lemma norm_orbitProdTuple_sub {E : Type*} [SeminormedAddCommGroup E]
    {k : ℕ} {T : Fin k → (E → E)} (hcomm : ∀ i j : Fin k, T i ∘ T j = T j ∘ T i)
    (hlip : ∀ i : Fin k, LipschitzWith 1 (T i)) (x₀ : E) (n j : ℕ) (hj : j ≤ k)
    (i : Fin k) (hi : i.1 < j) :
    ‖T i (orbitProdTuple T x₀ n j) - orbitProdTuple T x₀ n j‖ ≤
      ‖(T i)^[n] x₀ - (T i)^[n + 1] x₀‖ := by
  induction j with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ j ih =>
      have hjk : j < k := hj
      have hstep : orbitProdTuple T x₀ n (j + 1) =
          (T ⟨j, hjk⟩)^[n] (orbitProdTuple T x₀ n j) := by
        simp only [orbitProdTuple, hjk, ↓reduceDIte]
      rw [hstep]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hij | hij
      · have hcomm_fn : Function.Commute (T i) (T ⟨j, hjk⟩) :=
          fun y ↦ congrFun (hcomm i ⟨j, hjk⟩) y
        rw [(hcomm_fn.iterate_right n).eq (orbitProdTuple T x₀ n j), ← dist_eq_norm, ← dist_eq_norm]
        have hle : dist ((T ⟨j, hjk⟩)^[n] (T i (orbitProdTuple T x₀ n j)))
            ((T ⟨j, hjk⟩)^[n] (orbitProdTuple T x₀ n j)) ≤
            dist (T i (orbitProdTuple T x₀ n j)) (orbitProdTuple T x₀ n j) := by
          simpa only [one_pow, NNReal.coe_one, one_mul] using
            (LipschitzWith.iterate (hlip ⟨j, hjk⟩) n).dist_le_mul _ _
        rw [dist_eq_norm, dist_eq_norm] at hle ⊢
        exact hle.trans (ih hjk.le hij)
      · have hieq : i = ⟨j, hjk⟩ := Fin.ext hij
        rw [hieq, ← Function.iterate_succ_apply' (T ⟨j, hjk⟩) n (orbitProdTuple T x₀ n j)]
        exact norm_iterate_succ_sub_iterate_orbitProdTuple hcomm hlip ⟨j, hjk⟩ x₀ n j hjk.le

private lemma exists_subinvariant_of_approx_finset {E : Type*} [SeminormedAddCommGroup E]
    (o : E) {F : Set (E → E)} (hnonexp : ∀ T ∈ F, LipschitzWith 1 T)
    {X : Set E}
    (hfin : ∀ G : Finset (E → E), (G : Set (E → E)) ⊆ F →
      ∃ b : ℕ → E, (∀ n, b n ∈ X) ∧ ∀ T ∈ G, Tendsto (fun n ↦ ‖T (b n) - b n‖) atTop (𝓝 0)) :
    ∃ h ∈ subsetMetricFunctionalSpace o X, ∀ T ∈ F, IsSubinvariant T h := by
  classical
  have hfinite_sub : ∀ G : Finset (E → E), (G : Set (E → E)) ⊆ F →
      ∃ h ∈ subsetMetricFunctionalSpace o X, ∀ T ∈ G, IsSubinvariant T h := by
    intro G hGF
    obtain ⟨b, hbX, hblim⟩ := hfin G hGF
    have hcomp : IsCompact (subsetMetricFunctionalSpace o X) :=
      Metric.isCompact_subsetMetricFunctionalSpace o X
    have hmem_fn : ∀ n : ℕ, internalMetricFunctional o (b n) ∈ subsetMetricFunctionalSpace o X :=
      fun n ↦ Metric.metricFunctional_mem_subsetMetricFunctionalSpace o (hbX n)
    have hmap : Filter.map (fun n : ℕ ↦ internalMetricFunctional o (b n)) atTop ≤
        Filter.principal (subsetMetricFunctionalSpace o X) :=
      Filter.tendsto_principal.mpr (Eventually.of_forall hmem_fn)
    obtain ⟨h, hh_mem, hh_cl⟩ := hcomp.exists_clusterPt hmap
    refine ⟨h, hh_mem, fun T hTG ↦ ?_⟩
    rw [isSubinvariant_iff]
    intro x
    have hTlip : LipschitzWith 1 T := hnonexp T (hGF hTG)
    have hdiff_le : ∀ n : ℕ,
        internalMetricFunctional o (b n) (T x) - internalMetricFunctional o (b n) x ≤
          ‖T (b n) - b n‖ := by
      intro n
      rw [internalMetricFunctional_apply, internalMetricFunctional_apply, dist_eq_norm (T x),
        dist_eq_norm x]
      have htri : ‖T x - b n‖ ≤ ‖T x - T (b n)‖ + ‖T (b n) - b n‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hnon : ‖T x - T (b n)‖ ≤ ‖x - b n‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        simpa only [NNReal.coe_one, one_mul] using hTlip.dist_le_mul x (b n)
      linarith
    have hle_eps : ∀ ε : ℝ, 0 < ε → h (T x) - h x ≤ ε := by
      intro ε hε
      let U : Set (E → ℝ) := {g : E → ℝ | |g (T x) - h (T x)| < ε / 3 ∧ |g x - h x| < ε / 3}
      have hU_open : IsOpen U :=
        (isOpen_lt (continuous_abs.comp ((continuous_apply (T x)).sub continuous_const))
          continuous_const).inter
          (isOpen_lt (continuous_abs.comp ((continuous_apply x).sub continuous_const))
            continuous_const)
      have hhU : h ∈ U := by
        simp only [U, mem_ofPred_eq, sub_self, abs_zero]
        exact ⟨by positivity, by positivity⟩
      have hfreqU : ∃ᶠ n in atTop, internalMetricFunctional o (b n) ∈ U :=
        hh_cl.frequently (hU_open.mem_nhds hhU)
      have hev_norm : ∀ᶠ n in atTop, ‖T (b n) - b n‖ < ε / 3 :=
        (hblim T hTG).eventually (gt_mem_nhds (by positivity))
      obtain ⟨n, hnU, hnnorm⟩ := (hfreqU.and_eventually hev_norm).exists
      dsimp only [U, mem_ofPred_eq] at hnU
      have h1 : h (T x) - internalMetricFunctional o (b n) (T x) < ε / 3 := by
        rw [abs_sub_comm] at hnU
        exact (abs_lt.mp hnU.1).2
      have h2 : internalMetricFunctional o (b n) x - h x < ε / 3 :=
        (abs_lt.mp hnU.2).2
      linarith [hdiff_le n]
    have hsub_le : h (T x) - h x ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have h1 := hle_eps ((h (T x) - h x) / 2) (half_pos hgt)
      linarith
    linarith
  let M : F → Set (E → ℝ) := fun T ↦ subsetMetricFunctionalSpace o X ∩ {h | IsSubinvariant T.1 h}
  have hM_closed : ∀ T : F, IsClosed (M T) := fun T ↦
    (Metric.isClosed_subsetMetricFunctionalSpace o X).inter
      (Metric.isClosed_setOf_isSubinvariant T.1)
  have hM_fip : ∀ s : Finset F, (subsetMetricFunctionalSpace o X ∩ ⋂ T ∈ s, M T).Nonempty := by
    intro s
    obtain ⟨h, hh_mem, hh_sub⟩ := hfinite_sub (s.image Subtype.val) (by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨T', _, rfl⟩
      exact T'.2)
    refine ⟨h, hh_mem, ?_⟩
    simp only [M, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    intro T hTs
    exact ⟨hh_mem, hh_sub T.1 (Finset.mem_image_of_mem Subtype.val hTs)⟩
  obtain ⟨h, hh_mem, hh_all⟩ :=
    (Metric.isCompact_subsetMetricFunctionalSpace o X).inter_iInter_nonempty M hM_closed hM_fip
  refine ⟨h, hh_mem, fun T hTF ↦ ?_⟩
  have hh_M := mem_iInter.mp hh_all ⟨T, hTF⟩
  exact hh_M.2

end PrivateHelpers

/-! ### Common subinvariant metric functionals and fixed-point theorems -/

section MainTheorems

/-- **Existence of common subinvariant metric functionals for commuting affine families**: let $E$
be a real seminormed space, $\mathcal{F}$ a commuting family of affine nonexpansive self-maps of
$E$, and $X \subseteq E$ a nonempty convex set such that $T(X) \subseteq X$ and $m(T, X) = 0$
for all $T \in \mathcal{F}$. Then for any basepoint $o \in E$, there exists
$\mathbf{h} \in X^\diamondsuit_o$ that is subinvariant for every $T \in \mathcal{F}$. -/
theorem exists_subinvariant_of_commuting_affine {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (o : E) {F : Set (E → E)}
    (hcomm : ∀ T ∈ F, ∀ U ∈ F, T ∘ U = U ∘ T)
    (haff : ∀ T ∈ F, ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, T x = L x + c)
    (hnonexp : ∀ T ∈ F, LipschitzWith 1 T)
    {X : Set E} (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hmaps : ∀ T ∈ F, Set.MapsTo T X X)
    (hdisp : ∀ T ∈ F, minimalDisplacement T X = 0) :
    ∃ h ∈ subsetMetricFunctionalSpace o X, ∀ T ∈ F, IsSubinvariant T h := by
  classical
  refine exists_subinvariant_of_approx_finset o hnonexp fun G hGF ↦ ?_
  obtain ⟨w, hwX⟩ := hX_ne
  let e : G ≃ Fin G.card := G.equivFin
  let Tfam : Fin G.card → (E → E) := fun i ↦ (e.symm i).1
  have hTfam_mem : ∀ i : Fin G.card, Tfam i ∈ F := fun i ↦ hGF (e.symm i).2
  let b : ℕ → E := fun n ↦ iterCesaroTuple Tfam w n G.card
  refine ⟨b, fun n ↦ iterCesaroTuple_mem hX_conv (fun i ↦ hmaps _ (hTfam_mem i)) hwX n G.card,
    fun T hTG ↦ ?_⟩
  let i : Fin G.card := e ⟨T, hTG⟩
  have hTi : Tfam i = T := congrArg Subtype.val (e.symm_apply_apply ⟨T, hTG⟩)
  have hbound : ∀ n : ℕ, ‖T (b n) - b n‖ ≤ ‖T^[n + 1] w - w‖ / ((n : ℝ) + 1) := by
    intro n
    have hle := norm_iterCesaroTuple_sub (fun a c ↦ hcomm _ (hTfam_mem a) _ (hTfam_mem c))
      (fun a ↦ haff _ (hTfam_mem a)) (fun a ↦ hnonexp _ (hTfam_mem a)) w n G.card le_rfl i i.2
    simpa only [b, hTi] using hle
  have hlim_zero : Tendsto (fun n : ℕ ↦ ‖T^[n + 1] w - w‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hkn := Metric.tendsto_norm_iterate_sub_div_zero_of_minimalDisplacement_eq_zero
      (hnonexp T (hGF hTG)) (hmaps T (hGF hTG)) (hdisp T (hGF hTG)) hwX
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).mpr hkn
  exact squeeze_zero (fun n ↦ norm_nonneg _) hbound hlim_zero

/-- Origin-based specialization ($o = 0$) of `exists_subinvariant_of_commuting_affine`. -/
theorem exists_subinvariant_of_commuting_affine_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Set (E → E)}
    (hcomm : ∀ T ∈ F, ∀ U ∈ F, T ∘ U = U ∘ T)
    (haff : ∀ T ∈ F, ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, T x = L x + c)
    (hnonexp : ∀ T ∈ F, LipschitzWith 1 T)
    {X : Set E} (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hmaps : ∀ T ∈ F, Set.MapsTo T X X)
    (hdisp : ∀ T ∈ F, minimalDisplacement T X = 0) :
    ∃ h ∈ subsetMetricFunctionalSpace (0 : E) X, ∀ T ∈ F, IsSubinvariant T h :=
  exists_subinvariant_of_commuting_affine 0 hcomm haff hnonexp hX_ne hX_conv hmaps hdisp

/-- **Existence of common subinvariant metric functionals without convexity or affinity**: let $E$
be a real seminormed space, $\mathcal{F}$ a commuting family of nonexpansive self-maps of $E$,
and $X \subseteq E$ a subset such that $T(X) \subseteq X$ for all $T \in \mathcal{F}$. If there
exists $x_0 \in X$ such that $\lim_{n \to \infty} \|T^n x_0 - T^{n+1} x_0\| = 0$ for every
$T \in \mathcal{F}$, then for any basepoint $o \in E$, there exists
$\mathbf{h} \in X^\diamondsuit_o$ that is subinvariant for all $T \in \mathcal{F}$. -/
theorem exists_subinvariant_of_commuting_nonexpansive {E : Type*} [SeminormedAddCommGroup E]
    (o : E) {F : Set (E → E)}
    (hcomm : ∀ T ∈ F, ∀ U ∈ F, T ∘ U = U ∘ T)
    (hnonexp : ∀ T ∈ F, LipschitzWith 1 T)
    {X : Set E} (hmaps : ∀ T ∈ F, Set.MapsTo T X X)
    {x₀ : E} (hx₀ : x₀ ∈ X)
    (horbit : ∀ T ∈ F, Tendsto (fun n : ℕ ↦ ‖T^[n] x₀ - T^[n + 1] x₀‖) atTop (𝓝 0)) :
    ∃ h ∈ subsetMetricFunctionalSpace o X, ∀ T ∈ F, IsSubinvariant T h := by
  classical
  refine exists_subinvariant_of_approx_finset o hnonexp fun G hGF ↦ ?_
  let e : G ≃ Fin G.card := G.equivFin
  let Tfam : Fin G.card → (E → E) := fun i ↦ (e.symm i).1
  have hTfam_mem : ∀ i : Fin G.card, Tfam i ∈ F := fun i ↦ hGF (e.symm i).2
  let b : ℕ → E := fun n ↦ orbitProdTuple Tfam x₀ n G.card
  refine ⟨b, fun n ↦ orbitProdTuple_mem (fun i ↦ hmaps _ (hTfam_mem i)) hx₀ n G.card,
    fun T hTG ↦ ?_⟩
  let i : Fin G.card := e ⟨T, hTG⟩
  have hTi : Tfam i = T := congrArg Subtype.val (e.symm_apply_apply ⟨T, hTG⟩)
  have hbound : ∀ n : ℕ, ‖T (b n) - b n‖ ≤ ‖T^[n] x₀ - T^[n + 1] x₀‖ := by
    intro n
    have hle := norm_orbitProdTuple_sub (fun a c ↦ hcomm _ (hTfam_mem a) _ (hTfam_mem c))
      (fun a ↦ hnonexp _ (hTfam_mem a)) x₀ n G.card le_rfl i i.2
    simpa only [b, hTi] using hle
  exact squeeze_zero (fun n ↦ norm_nonneg _) hbound (horbit T (hGF hTG))

/-- Origin-based specialization ($o = 0$) of `exists_subinvariant_of_commuting_nonexpansive`. -/
theorem exists_subinvariant_of_commuting_nonexpansive_zero {E : Type*} [SeminormedAddCommGroup E]
    {F : Set (E → E)}
    (hcomm : ∀ T ∈ F, ∀ U ∈ F, T ∘ U = U ∘ T)
    (hnonexp : ∀ T ∈ F, LipschitzWith 1 T)
    {X : Set E} (hmaps : ∀ T ∈ F, Set.MapsTo T X X)
    {x₀ : E} (hx₀ : x₀ ∈ X)
    (horbit : ∀ T ∈ F, Tendsto (fun n : ℕ ↦ ‖T^[n] x₀ - T^[n + 1] x₀‖) atTop (𝓝 0)) :
    ∃ h ∈ subsetMetricFunctionalSpace (0 : E) X, ∀ T ∈ F, IsSubinvariant T h :=
  exists_subinvariant_of_commuting_nonexpansive 0 hcomm hnonexp hmaps hx₀ horbit

private lemma mapsTo_convexHull_of_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : E → E} (hT : ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, T x = L x + c)
    {B : Set E} (hmaps : Set.MapsTo T B B) :
    Set.MapsTo T (convexHull ℝ B) (convexHull ℝ B) := by
  rcases hT with ⟨L, c, hTeq⟩
  let A : E →ᵃ[ℝ] E :=
    { toFun := T
      linear := L
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, hTeq, map_add]
        abel }
  intro x hx
  have hx' : A x ∈ A '' convexHull ℝ B := Set.mem_image_of_mem A hx
  rw [AffineMap.image_convexHull] at hx'
  exact convexHull_mono hmaps.image_subset hx'

/-- **Common fixed points for commuting affine nonexpansive families on $\ell_p(\mathbb{N})$**:
for $1 \le p < \infty$, if $\mathcal{F}$ is a commuting family of affine nonexpansive mappings
from $\ell_p(\mathbb{N})$ to itself and there exists a nonempty bounded subset
$B \subseteq \ell_p(\mathbb{N})$ such that $T(B) \subseteq B$ for all $T \in \mathcal{F}$, then
there exists $z \in \ell_p(\mathbb{N})$ such that $Tz = z$ for all $T \in \mathcal{F}$. -/
theorem exists_common_fixedPt_lp_of_bounded {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {F : Set (lp (fun _ : ℕ ↦ ℝ) p → lp (fun _ : ℕ ↦ ℝ) p)}
    (hcomm : ∀ T ∈ F, ∀ U ∈ F, T ∘ U = U ∘ T)
    (haff : ∀ T ∈ F, ∃ L : lp (fun _ : ℕ ↦ ℝ) p →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) p,
      ∃ c : lp (fun _ : ℕ ↦ ℝ) p, ∀ x, T x = L x + c)
    (hnonexp : ∀ T ∈ F, LipschitzWith 1 T)
    {B : Set (lp (fun _ : ℕ ↦ ℝ) p)} (hB_ne : B.Nonempty) (hB_bdd : Bornology.IsBounded B)
    (hmaps : ∀ T ∈ F, Set.MapsTo T B B) :
    ∃ z : lp (fun _ : ℕ ↦ ℝ) p, ∀ T ∈ F, T z = z := by
  let X : Set (lp (fun _ : ℕ ↦ ℝ) p) := convexHull ℝ B
  have hX_ne : X.Nonempty := hB_ne.convexHull
  have hX_conv : Convex ℝ X := convex_convexHull ℝ B
  have hX_bdd : Bornology.IsBounded X := isBounded_convexHull.mpr hB_bdd
  have hX_maps : ∀ T ∈ F, Set.MapsTo T X X :=
    fun T hTF ↦ mapsTo_convexHull_of_affine (haff T hTF) (hmaps T hTF)
  have hX_disp : ∀ T ∈ F, minimalDisplacement T X = 0 := by
    intro T hTF
    refine minimalDisplacement_eq_zero_of_isBounded hX_ne hX_conv hX_bdd (fun x _ y _ ↦ ?_)
      (hX_maps T hTF)
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa only [NNReal.coe_one, one_mul] using (hnonexp T hTF).dist_le_mul x y
  obtain ⟨h, hh_mem, hh_sub⟩ :=
    exists_subinvariant_of_commuting_affine_zero hcomm haff hnonexp hX_ne hX_conv hX_maps hX_disp
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
  · obtain ⟨z, rfl⟩ := l1SubsetMetricFunctional_of_isBounded hX_bdd hh_mem
    exact ⟨z, fun T hTF ↦ isFixedPt_of_isSubinvariant_internal (hh_sub T hTF)⟩
  · obtain ⟨z, c, hzc, rfl⟩ := lpSubsetMetricFunctional_of_isBounded hp1 hp_top hX_bdd hh_mem
    refine ⟨z, fun T hTF ↦ ?_⟩
    have hnorm_le : ∀ x : lp (fun _ : ℕ ↦ ℝ) p, ‖T x - z‖ ≤ ‖x - z‖ :=
      (lp.isSubinvariant_lpRadialMetricFunctional_iff hp1 hp_top hzc T).mp (hh_sub T hTF)
    have hz0 : ‖T z - z‖ ≤ 0 := by simpa only [sub_self, norm_zero] using hnorm_le z
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz0)

/-- Real-exponent variant of `exists_common_fixedPt_lp_of_bounded` for $1 \le p < \infty$. -/
theorem exists_common_fixedPt_lp_ofReal_of_bounded (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {F : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))}
    (hcomm : ∀ T ∈ F, ∀ U ∈ F, T ∘ U = U ∘ T)
    (haff : ∀ T ∈ F, ∃ L : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) →ₗ[ℝ]
        lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
      ∃ c : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p), ∀ x, T x = L x + c)
    (hnonexp : ∀ T ∈ F, LipschitzWith 1 T)
    {B : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))} (hB_ne : B.Nonempty)
    (hB_bdd : Bornology.IsBounded B) (hmaps : ∀ T ∈ F, Set.MapsTo T B B) :
    ∃ z : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p), ∀ T ∈ F, T z = z :=
  exists_common_fixedPt_lp_of_bounded ENNReal.ofReal_ne_top hcomm haff hnonexp
    hB_ne hB_bdd hmaps

/-- **Fixed-point theorem for subinvariant metric functionals on weakly compact sets**: let $X$ be
a nonempty weakly compact subset of a real normed space $E$ with the Opial property, and let
$T : X \to X$ admit a subinvariant metric functional $\mathbf{h} \in X^\diamondsuit$. Then $T$
has a fixed point in $X$. -/
theorem exists_fixedPt_of_subinvariant_metricFunctional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace.HasOpial ℝ E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_wcomp : IsCompact (toWeakSpace ℝ E '' X))
    (o : X) (T : X → X) {h : X → ℝ} (hh_mem : h ∈ metricFunctionalSpace o)
    (hh_sub : IsSubinvariant T h) :
    ∃ a : X, T a = a := by
  have hump : HasUniqueMinimizerProperty X :=
    weaklyCompact_hasUniqueMinimizerProperty hX_ne hX_wcomp
  obtain ⟨a, ha_min⟩ := hump o h hh_mem
  refine ⟨a, ?_⟩
  by_contra hne
  have hlt : h a < h (T a) := ha_min (T a) hne
  have hle : h (T a) ≤ h a := hh_sub a
  linarith

/-- Ambient-space variant of `exists_fixedPt_of_subinvariant_metricFunctional` for a self-map
$T : E \to E$ preserving $X$. -/
theorem exists_mem_fixedPt_of_subinvariant_subsetMetricFunctional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.HasOpial ℝ E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_wcomp : IsCompact (toWeakSpace ℝ E '' X))
    (o₀ : E) {T : E → E} (hmaps : Set.MapsTo T X X)
    {h : E → ℝ} (hh_mem : h ∈ subsetMetricFunctionalSpace o₀ X)
    (hh_sub : ∀ x ∈ X, h (T x) ≤ h x) :
    ∃ a ∈ X, T a = a := by
  obtain ⟨o, hoX⟩ := hX_ne
  let T_sub : X → X := fun x ↦ ⟨T x.1, hmaps x.2⟩
  let h_sub : X → ℝ := fun x ↦ h x.1 - h o
  have hh_sub_mem : h_sub ∈ metricFunctionalSpace (⟨o, hoX⟩ : X) := by
    have hcont : Continuous (fun (f : E → ℝ) (x : X) ↦ f x.1 - f o) :=
      continuous_pi fun x ↦ (continuous_apply x.1).sub (continuous_apply o)
    have himg : (fun (f : E → ℝ) (x : X) ↦ f x.1 - f o) ''
        (Metric.metricFunctional o₀ '' X) ⊆
        Set.range (Metric.metricFunctional (⟨o, hoX⟩ : X)) := by
      rintro _ ⟨_, ⟨w, hwX, rfl⟩, rfl⟩
      refine ⟨⟨w, hwX⟩, funext fun x ↦ ?_⟩
      simp only [Metric.metricFunctional_apply, Subtype.dist_eq]
      ring
    exact (closure_mono himg)
      (image_closure_subset_closure_image hcont
        ⟨h, Metric.mem_subsetMetricFunctionalSpace_iff.mp hh_mem, rfl⟩)
  obtain ⟨⟨a, haX⟩, ha_eq⟩ := exists_fixedPt_of_subinvariant_metricFunctional ⟨o, hoX⟩ hX_wcomp
    ⟨o, hoX⟩ T_sub hh_sub_mem (fun x ↦ sub_le_sub_right (hh_sub x.1 x.2) (h o))
  exact ⟨a, haX, Subtype.ext_iff.mp ha_eq⟩

end MainTheorems

/-! ### Joint Intended-Domain Non-Vacuity Verification -/

section JointNonVacuity

/-- **Joint intended-domain non-vacuity check**: on the infinite-dimensional real Hilbert space
$E = \ell^2(\mathbb{N})$ with closed unit ball $X = \overline{B}(0, 1)$, all hypotheses of
the minimal displacement, commuting affine, commuting nonexpansive, $\ell_p$ common fixed-point,
and Opial fixed-point theorems are simultaneously satisfied by concrete commuting affine
isometries and produce an explicit common fixed point and subinvariant metric functional. -/
theorem mainResults_joint_intended_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let X : Set E := Metric.closedBall (0 : E) 1
    let T : E → E := fun x ↦ (-1 : ℝ) • x
    let F : Set (E → E) := {T}
    ¬ FiniteDimensional ℝ E ∧
      X.Nonempty ∧
      Convex ℝ X ∧
      Bornology.IsBounded X ∧
      IsCompact (toWeakSpace ℝ E '' X) ∧
      (∀ U ∈ F, ∀ V ∈ F, U ∘ V = V ∘ U) ∧
      (∀ U ∈ F, ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, U x = L x + c) ∧
      (∀ U ∈ F, LipschitzWith 1 U) ∧
      (∀ U ∈ F, Set.MapsTo U X X) ∧
      (∀ U ∈ F, minimalDisplacement U X = 0) ∧
      (∃ h ∈ subsetMetricFunctionalSpace (0 : E) X, ∀ U ∈ F, IsSubinvariant U h) ∧
      (∃ z : E, ∀ U ∈ F, U z = z) := by
  intro E X T F
  rcases lp_two_joint_intended_witness with
    ⟨_, _, _, _, _, _, h_inf, _, h_ne, h_conv, h_bdd, h_wcomp, _⟩
  have h_comm : ∀ U ∈ F, ∀ V ∈ F, U ∘ V = V ∘ U := by
    intro U hU V hV
    rcases mem_singleton_iff.mp hU with rfl
    rcases mem_singleton_iff.mp hV with rfl
    rfl
  have h_aff : ∀ U ∈ F, ∃ L : E →ₗ[ℝ] E, ∃ c : E, ∀ x : E, U x = L x + c := by
    intro U hU
    rcases mem_singleton_iff.mp hU with rfl
    exact ⟨(-1 : ℝ) • LinearMap.id, 0, fun x ↦ by simp [T]⟩
  have h_lip : ∀ U ∈ F, LipschitzWith 1 U := by
    intro U hU
    rcases mem_singleton_iff.mp hU with rfl
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    dsimp only [T]
    rw [dist_eq_norm, ← smul_sub, norm_smul, norm_neg, norm_one, one_mul, NNReal.coe_one,
      dist_eq_norm, one_mul]
  have h_maps : ∀ U ∈ F, Set.MapsTo U X X := by
    intro U hU x hx
    rcases mem_singleton_iff.mp hU with rfl
    dsimp only [X, T] at hx ⊢
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, norm_neg, norm_one, one_mul]
    exact hx
  have h_disp : ∀ U ∈ F, minimalDisplacement U X = 0 :=
    fun U hU ↦ minimalDisplacement_eq_zero_of_isBounded h_ne h_conv h_bdd
      (fun x _ y _ ↦ by simpa [dist_eq_norm] using (h_lip U hU).dist_le_mul x y) (h_maps U hU)
  obtain ⟨h, hh_mem, hh_sub⟩ :=
    exists_subinvariant_of_commuting_affine_zero h_comm h_aff h_lip h_ne h_conv h_maps h_disp
  obtain ⟨z, hz⟩ := exists_common_fixedPt_lp_of_bounded (p := 2) (by norm_num)
    h_comm h_aff h_lip h_ne h_bdd h_maps
  exact ⟨h_inf, h_ne, h_conv, h_bdd, h_wcomp, h_comm, h_aff, h_lip, h_maps, h_disp,
    ⟨h, hh_mem, hh_sub⟩, ⟨z, hz⟩⟩

end JointNonVacuity

end Papers.arxiv_2407_04234
