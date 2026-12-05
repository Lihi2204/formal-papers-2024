module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Tachi, "A Proper Definition of
   Higher Order Rigidity", arXiv:2410.15541, https://arxiv.org/abs/2410.15541. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2410_15541.OrderRigidity

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# First and Second Order Characterizations and Third-Order Divergence

Core mathematical results for Tomohiro Tachi's *A Proper Definition of Higher Order Rigidity*
(`arXiv:2410.15541`, `v1`), Section 3:

* **Non-flat and real-analytic first/second-order characterization (Section 3, Theorem *First
  and Second Order*, lines 189--217)**:
  - Every real-analytic admissible pinned path has finite vanishing order `HasFiniteOrderAt X m`
    for some `m ≥ 1` (`AnalyticAt.hasFiniteOrderAt_of_isAdmissiblePinnedPath`).
  - Any classic `n`-th order flex (`1 ≤ n`) with `ξ 1 ≠ 0` yields a real-analytic admissible
    pinned path achieving `n`-th order flexibility
    (`isPinnedAnalyticOrderFlexible_of_isClassicOrderFlex`).
  - On both non-flat `C^∞` admissible paths and real-analytic admissible paths, proposed `1`-st
    and `2`-nd order flexibility are equivalent to the existence of a classic `1`-st or `2`-nd
    order flex with `ξ 1 ≠ 0` (`isPinnedNonflatOrderFlexible_one_iff`,
    `isPinnedNonflatOrderFlexible_two_iff`, `isPinnedAnalyticOrderFlexible_one_iff`,
    `isPinnedAnalyticOrderFlexible_two_iff`).
* **Third-order `t^{3m}` equation (Section 3, Eq. (5), lines 219--230)**:
  - Explicit expansion of the `t^{3m}` coefficient (`thirdOrder_three_mul_coeff_eq_zero`),
    exhibiting the intermediate terms `m + 1, ..., 2m - 1` absent from classic `3`-rd order flexes.

## Main declarations

* `Papers.arxiv_2410_15541.IsNonflatAdmissiblePinnedPath`,
  `Papers.arxiv_2410_15541.IsAnalyticAdmissiblePinnedPath`,
  `Papers.arxiv_2410_15541.IsPinnedNonflatOrderFlexible`,
  `Papers.arxiv_2410_15541.IsPinnedAnalyticOrderFlexible`
* `Papers.arxiv_2410_15541.AnalyticAt.hasFiniteOrderAt_of_isAdmissiblePinnedPath`
* `Papers.arxiv_2410_15541.isPinnedAnalyticOrderFlexible_of_isClassicOrderFlex`
* `Papers.arxiv_2410_15541.isPinnedNonflatOrderFlexible_one_iff`,
  `Papers.arxiv_2410_15541.isPinnedNonflatOrderFlexible_two_iff`,
  `Papers.arxiv_2410_15541.isPinnedAnalyticOrderFlexible_one_iff`,
  `Papers.arxiv_2410_15541.isPinnedAnalyticOrderFlexible_two_iff`
* `Papers.arxiv_2410_15541.thirdOrder_three_mul_coeff_eq_zero`

## Source correspondence

* Section 3 (`high-order-flexibility.tex` lines 189--230):
  - Theorem `First and Second Order`: `isPinnedNonflatOrderFlexible_one_iff`,
    `isPinnedNonflatOrderFlexible_two_iff`, `isPinnedAnalyticOrderFlexible_one_iff`,
    `isPinnedAnalyticOrderFlexible_two_iff`.
  - Eq. (5) (`3n`-term equation): `thirdOrder_three_mul_coeff_eq_zero`.

## Mathematical remarks

For general smooth (`C^∞`) admissible paths, the necessity direction of Theorem *First and Second
Order* fails along flat spiraling curves whose derivatives at `0` all vanish; restricting to
non-flat or real-analytic paths recovers the full equivalence. Matching Eq. (4) with the classic
second-order bar equation uses the derivative rescaling factor `2 / choose(2m, m)` rather than
`(1 / 2) * choose(2m, m)`. Explicit counterexamples are formalized in
`Papers/arxiv_2410_15541/RigidityErrata.lean`.
-/

@[expose] public section

open scoped ContDiff EuclideanGeometry InnerProductSpace Topology
open Asymptotics Filter

namespace Papers.arxiv_2410_15541

section NonflatAndAnalytic

variable {V : Type*} [Fintype V] {d : ℕ}

/-- An admissible pinned path `X` is non-flat at `0` if it has finite vanishing order `m ≥ 1`
at `t = 0`. -/
def IsNonflatAdmissiblePinnedPath (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V)
    (X : ℝ → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAdmissiblePinnedPath x₀ P X ∧ ∃ m : ℕ, HasFiniteOrderAt X m

/-- Definitional unfolding of `IsNonflatAdmissiblePinnedPath`. -/
theorem isNonflatAdmissiblePinnedPath_def (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V)
    (X : ℝ → V → EuclideanSpace ℝ (Fin d)) :
    IsNonflatAdmissiblePinnedPath x₀ P X =
      (IsAdmissiblePinnedPath x₀ P X ∧ ∃ m : ℕ, HasFiniteOrderAt X m) := rfl

/-- Unfolding characterization of `IsNonflatAdmissiblePinnedPath`. -/
@[simp, grind =]
theorem isNonflatAdmissiblePinnedPath_iff {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} :
    IsNonflatAdmissiblePinnedPath x₀ P X ↔
      IsAdmissiblePinnedPath x₀ P X ∧ ∃ m : ℕ, HasFiniteOrderAt X m := Iff.rfl

/-- An admissible pinned path `X` is real-analytic at `0` when `AnalyticAt ℝ X 0`. -/
def IsAnalyticAdmissiblePinnedPath (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V)
    (X : ℝ → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsAdmissiblePinnedPath x₀ P X ∧ AnalyticAt ℝ X 0

/-- Definitional unfolding of `IsAnalyticAdmissiblePinnedPath`. -/
theorem isAnalyticAdmissiblePinnedPath_def (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V)
    (X : ℝ → V → EuclideanSpace ℝ (Fin d)) :
    IsAnalyticAdmissiblePinnedPath x₀ P X =
      (IsAdmissiblePinnedPath x₀ P X ∧ AnalyticAt ℝ X 0) := rfl

/-- Unfolding characterization of `IsAnalyticAdmissiblePinnedPath`. -/
@[simp, grind =]
theorem isAnalyticAdmissiblePinnedPath_iff {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} :
    IsAnalyticAdmissiblePinnedPath x₀ P X ↔
      IsAdmissiblePinnedPath x₀ P X ∧ AnalyticAt ℝ X 0 := Iff.rfl

/-- Proposed `n`-th order flexibility restricted to non-flat admissible pinned paths. -/
def IsPinnedNonflatOrderFlexible (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (n : ℕ) : Prop :=
  ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
    IsNonflatAdmissiblePinnedPath x₀ P X ∧
      ∀ ⦃u v : V⦄, G.Adj u v →
        (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n

/-- Definitional unfolding of `IsPinnedNonflatOrderFlexible`. -/
theorem isPinnedNonflatOrderFlexible_def (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (n : ℕ) :
    IsPinnedNonflatOrderFlexible G x₀ P n =
      (∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsNonflatAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n) :=
  rfl

/-- Unfolding characterization of `IsPinnedNonflatOrderFlexible`. -/
@[simp, grind =]
theorem isPinnedNonflatOrderFlexible_iff {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {P : Set V} {n : ℕ} :
    IsPinnedNonflatOrderFlexible G x₀ P n ↔
      ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsNonflatAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n :=
  Iff.rfl

/-- Proposed `n`-th order flexibility restricted to real-analytic admissible pinned paths. -/
def IsPinnedAnalyticOrderFlexible (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (n : ℕ) : Prop :=
  ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
    IsAnalyticAdmissiblePinnedPath x₀ P X ∧
      ∀ ⦃u v : V⦄, G.Adj u v →
        (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n

/-- Definitional unfolding of `IsPinnedAnalyticOrderFlexible`. -/
theorem isPinnedAnalyticOrderFlexible_def (G : SimpleGraph V)
    (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V) (n : ℕ) :
    IsPinnedAnalyticOrderFlexible G x₀ P n =
      (∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsAnalyticAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n) :=
  rfl

/-- Unfolding characterization of `IsPinnedAnalyticOrderFlexible`. -/
@[simp, grind =]
theorem isPinnedAnalyticOrderFlexible_iff {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {P : Set V} {n : ℕ} :
    IsPinnedAnalyticOrderFlexible G x₀ P n ↔
      ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsAnalyticAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n :=
  Iff.rfl

private lemma continuousLinearMap_iteratedDeriv_char {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ L (f t)) x = L (iteratedDeriv k f x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun t ↦ L (f t)) = fun t ↦ L (iteratedDeriv k f t) := funext ih
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (hf.differentiable_iteratedDeriv k
        (by exact_mod_cast ENat.natCast_lt_top k)).differentiableAt
    exact (L.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv

/-- Every real-analytic admissible pinned path has finite vanishing order `HasFiniteOrderAt X m`
for some `m ≥ 1`. -/
theorem AnalyticAt.hasFiniteOrderAt_of_isAdmissiblePinnedPath
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : IsAdmissiblePinnedPath x₀ P X)
    (han : AnalyticAt ℝ X 0) :
    ∃ m : ℕ, HasFiniteOrderAt X m := by
  let g : ℝ → V → EuclideanSpace ℝ (Fin d) := fun t ↦ X t - x₀
  have hgan : AnalyticAt ℝ g 0 := han.sub analyticAt_const
  have hnot : ¬ ∀ᶠ t in 𝓝 0, g t = 0 := by
    intro hev
    have h1 := hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 : ∀ᶠ t in 𝓝[>] 0, g t ≠ 0 := hX.2.2.2.mono fun t ht ↦ sub_ne_zero.mpr ht
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    exact ht2 ht1
  obtain ⟨m, h, hhan, hh0, heq⟩ :=
    (hgan.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hnot
  have hm_ne : m ≠ 0 := by
    rintro rfl
    have h0 := heq.self_of_nhds
    simp [g, hX.2.1] at h0
    exact hh0 h0.symm
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  have heq' : g =ᶠ[𝓝 0] fun t ↦ t ^ m • h t := heq.mono fun t ht ↦ by simpa using ht
  have hderiv_eval : ∀ k ≤ m,
      iteratedDeriv k g 0 = if k = m then (Nat.factorial m : ℝ) • h 0 else 0 := fun k hk ↦ by
    have hfun : (fun t : ℝ ↦ t ^ m • h t) = (fun t : ℝ ↦ t ^ m) • h := rfl
    rw [heq'.iteratedDeriv_eq k, ← iteratedDerivWithin_univ, hfun]
    have hpow : ContDiffWithinAt ℝ k (fun t : ℝ ↦ t ^ m) Set.univ 0 :=
      (contDiffWithinAt_univ.mpr (contDiff_id.pow m).contDiffAt).of_le le_top
    have hh_cd : ContDiffWithinAt ℝ k h Set.univ 0 :=
      contDiffWithinAt_univ.mpr (hhan.contDiffAt.of_le le_top)
    rw [iteratedDerivWithin_smul (Set.mem_univ 0) uniqueDiffOn_univ hpow hh_cd]
    simp_rw [iteratedDerivWithin_univ, iteratedDeriv_fun_pow_zero]
    by_cases hkm : k = m
    · rw [hkm]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro a ha hne
        simp [hne]
      · intro hnot'
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot'
    · simp only [hkm, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hne : a ≠ m := by omega
      simp [hne]
  have hgx : ∀ k : ℕ, 1 ≤ k → iteratedDeriv k g 0 = iteratedDeriv k X 0 := fun k hk ↦ by
    have hg_eq : g = X - fun _ ↦ x₀ := rfl
    have hXk : ContDiffAt ℝ k X 0 := (hX.1.of_le (by simp)).contDiffAt
    rw [hg_eq, iteratedDeriv_sub hXk contDiffAt_const, iteratedDeriv_const]
    simp [show k ≠ 0 by omega]
  refine ⟨m, hm_pos, fun k hk ↦ ?_, ?_⟩
  · have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_lt : k < m := (Finset.mem_Ico.mp hk).2
    rw [← hgx k hk1, hderiv_eval k hk_lt.le]
    simp [hk_lt.ne]
  · rw [← hgx m hm_pos, hderiv_eval m le_rfl]
    simp [Nat.factorial_ne_zero m, hh0]

/-- Any real-analytic admissible pinned path is non-flat. -/
theorem IsAnalyticAdmissiblePinnedPath.isNonflat {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : IsAnalyticAdmissiblePinnedPath x₀ P X) :
    IsNonflatAdmissiblePinnedPath x₀ P X :=
  ⟨hX.1, AnalyticAt.hasFiniteOrderAt_of_isAdmissiblePinnedPath hX.1 hX.2⟩

/-- Any framework flexible along real-analytic admissible pinned paths is also flexible along
non-flat admissible pinned paths. -/
theorem isPinnedNonflatOrderFlexible_of_isPinnedAnalyticOrderFlexible {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {n : ℕ}
    (hflex : IsPinnedAnalyticOrderFlexible G x₀ P n) :
    IsPinnedNonflatOrderFlexible G x₀ P n :=
  let ⟨X, hX, he⟩ := hflex
  ⟨X, hX.isNonflat, he⟩

/-- If a sum `∑ k ∈ Icc 1 m, c k * t ^ k` is `o(t ^ m)` as `t → 0⁺`, then every coefficient
`c k` (`1 ≤ k ≤ m`) vanishes. -/
private lemma eq_zero_of_sum_Icc_pow_isLittleO {c : ℕ → ℝ} {m : ℕ}
    (h : (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 m, c k * t ^ k) =o[𝓝[>] 0] fun t ↦ t ^ m) :
    ∀ k ∈ Finset.Icc 1 m, c k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have h_o_k : (fun t : ℝ ↦ ∑ i ∈ Finset.Icc 1 m, c i * t ^ i) =o[𝓝[>] 0] fun t ↦ t ^ k := by
      refine h.trans_isBigO (IsBigO.of_bound 1 ?_)
      have hle1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
        Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ h ↦ h.2
      filter_upwards [hle1, self_mem_nhdsWithin] with t ht1 ht_pos
      rw [Real.norm_of_nonneg (pow_nonneg ht_pos.le m),
        Real.norm_of_nonneg (pow_nonneg ht_pos.le k), one_mul]
      exact pow_le_pow_of_le_one ht_pos.le ht1 hkm
    have h_split : ∀ t : ℝ, ∑ i ∈ Finset.Icc 1 m, c i * t ^ i =
        c k * t ^ k + ∑ i ∈ Finset.Icc (k + 1) m, c i * t ^ i := fun t ↦ by
      have hpre : ∑ i ∈ Finset.Ico 1 k, c i * t ^ i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt : i < k := (Finset.mem_Ico.mp hi).2
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        rw [ih i hi_lt (Finset.mem_Icc.mpr ⟨hi1, hi_lt.le.trans hkm⟩), zero_mul]
      have hunion : Finset.Icc 1 m = insert k (Finset.Ico 1 k ∪ Finset.Icc (k + 1) m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
        omega
      have hnot : k ∉ Finset.Ico 1 k ∪ Finset.Icc (k + 1) m := by
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Icc (k + 1) m) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hi1 hi2
        omega
      rw [hunion, Finset.sum_insert hnot, Finset.sum_union hdisj, hpre, zero_add]
    have h_tail : (fun t : ℝ ↦ ∑ i ∈ Finset.Icc (k + 1) m, c i * t ^ i) =o[𝓝[>] 0]
        fun t ↦ t ^ k := by
      have hsum_fun : (fun t : ℝ ↦ ∑ i ∈ Finset.Icc (k + 1) m, c i * t ^ i) =
          ∑ i ∈ Finset.Icc (k + 1) m, fun t : ℝ ↦ c i * t ^ i := by
        funext t; simp [Finset.sum_apply]
      rw [hsum_fun]
      refine Finset.sum_induction (fun i (t : ℝ) ↦ c i * t ^ i)
        (fun s : ℝ → ℝ ↦ s =o[𝓝[>] 0] fun t ↦ t ^ k) (fun _ _ hf hg ↦ hf.add hg)
        (Asymptotics.isLittleO_zero _ _) fun i hi ↦ ?_
      · have hik : k < i := (Finset.mem_Icc.mp hi).1
        have hlim : Tendsto (fun t : ℝ ↦ c i * t ^ (i - k)) (𝓝[>] 0) (𝓝 0) := by
          have hpow : Tendsto (fun t : ℝ ↦ t ^ (i - k)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (i - k))) :=
            ((continuous_pow (i - k)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          rw [zero_pow (by omega)] at hpow
          simpa using tendsto_const_nhds.mul hpow
        have h1 : (fun t : ℝ ↦ c i * t ^ (i - k)) =o[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
          rw [Asymptotics.isLittleO_iff_tendsto' (by simp)]
          simpa using hlim
        refine (h1.mul_isBigO (isBigO_refl (fun t : ℝ ↦ t ^ k) (𝓝[>] 0))).congr' ?_
          (EventuallyEq.of_eq (funext fun t ↦ by simp))
        filter_upwards with t
        simp only [mul_assoc, ← pow_add, Nat.sub_add_cancel hik.le]
    have h_lead : (fun t : ℝ ↦ c k * t ^ k) =o[𝓝[>] 0] fun t ↦ t ^ k := by
      have := h_o_k.congr' (EventuallyEq.of_eq (funext h_split)) EventuallyEq.rfl
      simpa using this.sub h_tail
    by_contra hck
    have hpos : 0 < |c k| / 2 := half_pos (abs_pos.mpr hck)
    have hbd := h_lead.bound hpos
    obtain ⟨t, ht_bd, ht_pos⟩ := (hbd.and self_mem_nhdsWithin).exists
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le k),
      Real.norm_of_nonneg (pow_nonneg ht_pos.le k)] at ht_bd
    have htk : 0 < t ^ k := pow_pos ht_pos k
    have hle : |c k| ≤ |c k| / 2 := le_of_mul_le_mul_right ht_bd htk
    linarith

/-- If a smooth path has finite vanishing order `m ≥ 1`, starts at `x₀`, and satisfies
`D_e(X(t)) = o(t ^ N)`, then every Taylor coefficient `k ∈ [1, N]` of `D_e(X(t))` vanishes. -/
private lemma elongation_deriv_eq_zero_of_isLittleO_pow {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀)
    {u v : V} {N : ℕ}
    (ho : (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ t ^ N) :
    ∀ k ∈ Finset.Icc 1 N,
      ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
        ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
          iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ = 0 := by
  let c : ℕ → ℝ := fun k ↦
    (Nat.factorial k : ℝ)⁻¹ *
      ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
        ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
          iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ
  have ht := (edgeSqElongation_taylor_isLittleO hX h0 u v N).mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hsum_o : (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 N, c k * t ^ k) =o[𝓝[>] 0] fun t ↦ t ^ N := by
    have := ho.sub ht
    simpa [c] using this
  intro k hk
  have hck := eq_zero_of_sum_Icc_pow_isLittleO hsum_o k hk
  have hfac : (Nat.factorial k : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  exact (mul_eq_zero.mp hck).resolve_left hfac

/-- Derivative evaluation for any pinned smooth path `∀ u ∈ P, ∀ t, X t u = x₀ u`. -/
private lemma iteratedDeriv_eq_zero_of_pinned {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X)
    (hP : ∀ u ∈ P, ∀ t : ℝ, X t u = x₀ u) {k : ℕ} (hk : 1 ≤ k) {u : V} (hu : u ∈ P) :
    iteratedDeriv k X 0 u = 0 := by
  let evalU : (V → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d)) u
  change evalU (iteratedDeriv k X 0) = 0
  rw [← continuousLinearMap_iteratedDeriv_char evalU hX k 0]
  have hconst : (fun t : ℝ ↦ evalU (X t)) = fun _ ↦ x₀ u := funext fun t ↦ hP u hu t
  rw [hconst, iteratedDeriv_const]
  simp [show k ≠ 0 by omega]

/-- Helper for evaluating `∑ a ∈ range (k + 1), (k.choose a) * ⟪Δ a, Δ (k - a)⟫` at `k = m` when
derivatives `1 ≤ a < m` vanish. -/
private lemma sum_choose_inner_at_m {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Δ : ℕ → E} {m : ℕ} (hm : 1 ≤ m) (hzero : ∀ a ∈ Finset.Ico 1 m, Δ a = 0) :
    ∑ a ∈ Finset.range (m + 1),
      (m.choose a : ℝ) * ⟪Δ a, Δ (m - a)⟫_ℝ = 2 * ⟪Δ 0, Δ m⟫_ℝ := by
  rw [Finset.sum_range_succ, ← Finset.add_sum_erase (Finset.range m) _ (Finset.mem_range.mpr hm)]
  have hrest : ∑ a ∈ (Finset.range m).erase 0, (m.choose a : ℝ) * ⟪Δ a, Δ (m - a)⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_erase, Finset.mem_range] at ha
    rw [hzero a (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ha.1, ha.2⟩), inner_zero_left, mul_zero]
  rw [hrest, add_zero]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
    real_inner_comm (Δ m)]
  ring

/-- Helper for evaluating the `(2 * m)`-th derivative sum when derivatives `1 ≤ a < m` vanish. -/
private lemma sum_choose_inner_at_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Δ : ℕ → E} {m : ℕ} (hm : 1 ≤ m) (hzero : ∀ a ∈ Finset.Ico 1 m, Δ a = 0) :
    ∑ a ∈ Finset.range (2 * m + 1),
      ((2 * m).choose a : ℝ) * ⟪Δ a, Δ (2 * m - a)⟫_ℝ =
      2 * ⟪Δ 0, Δ (2 * m)⟫_ℝ + ((2 * m).choose m : ℝ) * ⟪Δ m, Δ m⟫_ℝ := by
  have hsplit : Finset.range (2 * m + 1) =
      {0, m, 2 * m} ∪ ((Finset.Ico 1 m) ∪ (Finset.Ioo m (2 * m))) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico, Finset.mem_Ioo]
    omega
  have hdisj1 : Disjoint ({0, m, 2 * m} : Finset ℕ) (Finset.Ico 1 m ∪ Finset.Ioo m (2 * m)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioo] at ha1 ha2; omega
  have hdisj2 : Disjoint (Finset.Ico 1 m) (Finset.Ioo m (2 * m)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_Ico, Finset.mem_Ioo] at ha1 ha2; omega
  have hvan1 : ∑ a ∈ Finset.Ico 1 m, ((2 * m).choose a : ℝ) * ⟪Δ a, Δ (2 * m - a)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by rw [hzero a ha, inner_zero_left, mul_zero]
  have hvan2 : ∑ a ∈ Finset.Ioo m (2 * m), ((2 * m).choose a : ℝ) * ⟪Δ a, Δ (2 * m - a)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [Finset.mem_Ioo] at ha
      rw [hzero (2 * m - a) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), inner_zero_right, mul_zero]
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hvan1, hvan2, add_zero, add_zero]
  have h0m : (0 : ℕ) ∉ ({m, 2 * m} : Finset ℕ) := by
    simp [show 0 ≠ m by omega, show 0 ≠ 2 * m by omega]
  have hm2 : m ∉ ({2 * m} : Finset ℕ) := by simp [show m ≠ 2 * m by omega]
  rw [Finset.sum_insert h0m, Finset.sum_insert hm2, Finset.sum_singleton]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
    show 2 * m - m = m by omega, real_inner_comm (Δ (2 * m))]
  ring

/-- Helper for evaluating the `(3 * m)`-th derivative sum when derivatives `1 ≤ a < m` vanish
(Equation (5), `high-order-flexibility.tex` lines 223--226). -/
private lemma sum_choose_inner_at_three_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Δ : ℕ → E} {m : ℕ} (hm : 1 ≤ m)
    (hzero : ∀ a ∈ Finset.Ico 1 m, Δ a = 0) :
    ∑ a ∈ Finset.range (3 * m + 1),
      ((3 * m).choose a : ℝ) * ⟪Δ a, Δ (3 * m - a)⟫_ℝ =
      2 * ⟪Δ 0, Δ (3 * m)⟫_ℝ +
        2 * ((3 * m).choose m : ℝ) * ⟪Δ m, Δ (2 * m)⟫_ℝ +
        ∑ k ∈ Finset.Ico 1 m,
          ((3 * m).choose (m + k) : ℝ) * ⟪Δ (m + k), Δ (2 * m - k)⟫_ℝ := by
  have hsplit : Finset.range (3 * m + 1) =
      {0, m, 2 * m, 3 * m} ∪
        ((Finset.Ico 1 m ∪ Finset.Ioo (2 * m) (3 * m)) ∪ Finset.Ioo m (2 * m)) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico, Finset.mem_Ioo]
    omega
  have hdisj1 : Disjoint ({0, m, 2 * m, 3 * m} : Finset ℕ)
      ((Finset.Ico 1 m ∪ Finset.Ioo (2 * m) (3 * m)) ∪ Finset.Ioo m (2 * m)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioo] at ha1 ha2; omega
  have hdisj2 : Disjoint (Finset.Ico 1 m ∪ Finset.Ioo (2 * m) (3 * m)) (Finset.Ioo m (2 * m)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioo] at ha1 ha2; omega
  have hdisj3 : Disjoint (Finset.Ico 1 m) (Finset.Ioo (2 * m) (3 * m)) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_Ico, Finset.mem_Ioo] at ha1 ha2; omega
  have hvan1 : ∑ a ∈ Finset.Ico 1 m, ((3 * m).choose a : ℝ) * ⟪Δ a, Δ (3 * m - a)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by rw [hzero a ha, inner_zero_left, mul_zero]
  have hvan2 : ∑ a ∈ Finset.Ioo (2 * m) (3 * m),
      ((3 * m).choose a : ℝ) * ⟪Δ a, Δ (3 * m - a)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [Finset.mem_Ioo] at ha
      rw [hzero (3 * m - a) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), inner_zero_right, mul_zero]
  have hmid : ∑ a ∈ Finset.Ioo m (2 * m), ((3 * m).choose a : ℝ) * ⟪Δ a, Δ (3 * m - a)⟫_ℝ =
      ∑ k ∈ Finset.Ico 1 m, ((3 * m).choose (m + k) : ℝ) * ⟪Δ (m + k), Δ (2 * m - k)⟫_ℝ := by
    refine Finset.sum_bij (fun a _ ↦ a - m) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_Ioo] at ha; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_Ioo] at ha₁ ha₂; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨m + k, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha; rw [Finset.mem_Ioo] at ha
      rw [show m + (a - m) = a by omega, show 2 * m - (a - m) = 3 * m - a by omega]
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_union hdisj3,
    hvan1, hvan2, zero_add, zero_add, hmid]
  have h0_not : (0 : ℕ) ∉ ({m, 2 * m, 3 * m} : Finset ℕ) := by simp; omega
  have hm_not : m ∉ ({2 * m, 3 * m} : Finset ℕ) := by simp; omega
  have h2m_not : 2 * m ∉ ({3 * m} : Finset ℕ) := by simp; omega
  rw [Finset.sum_insert h0_not, Finset.sum_insert hm_not, Finset.sum_insert h2m_not,
    Finset.sum_singleton]
  have hch : (3 * m).choose (2 * m) = (3 * m).choose m := by
    rw [← Nat.choose_symm (show m ≤ 3 * m by omega), show 3 * m - m = 2 * m by omega]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
    show 3 * m - m = 2 * m by omega, show 3 * m - 2 * m = m by omega, hch,
    real_inner_comm (Δ (3 * m)), real_inner_comm (Δ (2 * m))]
  ring

private lemma classicFlex_one_bar_eq
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {X : ℝ → V → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀) {m : ℕ} (hm : HasFiniteOrderAt X m)
    {u v : V} (ho : (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ t ^ m) :
    ⟪x₀ u - x₀ v, iteratedDeriv m X 0 u - iteratedDeriv m X 0 v⟫_ℝ +
      ⟪iteratedDeriv m X 0 u - iteratedDeriv m X 0 v, x₀ u - x₀ v⟫_ℝ = 0 := by
  have hcoeff := elongation_deriv_eq_zero_of_isLittleO_pow hX h0 ho m
    (Finset.mem_Icc.mpr ⟨hm.1, le_rfl⟩)
  let Δ : ℕ → EuclideanSpace ℝ (Fin d) := fun a ↦ iteratedDeriv a X 0 u - iteratedDeriv a X 0 v
  have hΔ0 : Δ 0 = x₀ u - x₀ v := by simp [Δ, iteratedDeriv_zero, h0]
  have hΔzero : ∀ a ∈ Finset.Ico 1 m, Δ a = 0 := fun a ha ↦ by simp [Δ, hm.2.1 a ha]
  have hcoeff' : ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) * ⟪Δ a, Δ (m - a)⟫_ℝ = 0 := hcoeff
  rw [sum_choose_inner_at_m hm.1 hΔzero, hΔ0] at hcoeff'
  rw [real_inner_comm (x₀ u - x₀ v)]
  change ⟪x₀ u - x₀ v, Δ m⟫_ℝ + ⟪x₀ u - x₀ v, Δ m⟫_ℝ = 0
  linarith [hcoeff']

/-- Necessity for `n = 1` on paths with finite vanishing order `m ≥ 1`: extracting a classic
`1`-st order flex `ξ` with `ξ 1 = iteratedDeriv m X 0 ≠ 0`. -/
theorem HasFiniteOrderAt.isClassicOrderFlex_one_of_isLittleO {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀)
    (hP : ∀ u ∈ P, ∀ t : ℝ, X t u = x₀ u) {m : ℕ} (hm : HasFiniteOrderAt X m)
    (he : ∀ ⦃u v : V⦄, G.Adj u v →
      (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ 1) :
    ∃ ξ : ℕ → V → EuclideanSpace ℝ (Fin d), IsClassicOrderFlex G x₀ P 1 ξ ∧ ξ 1 ≠ 0 := by
  let ξ : ℕ → V → EuclideanSpace ℝ (Fin d) := fun k ↦ if k = 0 then x₀ else iteratedDeriv m X 0
  refine ⟨ξ, ⟨rfl, fun k hk u hu ↦ ?_, fun k hk u v huv ↦ ?_⟩, ?_⟩
  · have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
    subst hk1; simp only [ξ, one_ne_zero, ↓reduceIte]
    exact iteratedDeriv_eq_zero_of_pinned hX hP hm.1 hu
  · have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
    subst hk1
    have ho : (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ t ^ m := by
      have he' := he huv
      simp only [pow_one] at he'
      exact he'.trans_isBigO (hm.arcLength_isTheta_pow hX).1
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
      ξ, one_ne_zero, ↓reduceIte]
    exact classicFlex_one_bar_eq hX h0 hm ho
  · simp [ξ, hm.2.2]

/-- Necessity for `n = 2` on paths with finite vanishing order `m ≥ 1`: extracting a classic
`2`-nd order flex `ξ` with `ξ 1 = iteratedDeriv m X 0 ≠ 0` and
`ξ 2 = (2 / (2 * m).choose m) • iteratedDeriv (2 * m) X 0` (correcting the rescaling factor at
line 216 of `high-order-flexibility.tex`). -/
theorem HasFiniteOrderAt.isClassicOrderFlex_two_of_isLittleO {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀)
    (hP : ∀ u ∈ P, ∀ t : ℝ, X t u = x₀ u) {m : ℕ} (hm : HasFiniteOrderAt X m)
    (he : ∀ ⦃u v : V⦄, G.Adj u v →
      (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ 2) :
    ∃ ξ : ℕ → V → EuclideanSpace ℝ (Fin d), IsClassicOrderFlex G x₀ P 2 ξ ∧ ξ 1 ≠ 0 := by
  let scale : ℝ := 2 / ((2 * m).choose m : ℝ)
  let ξ : ℕ → V → EuclideanSpace ℝ (Fin d) := fun k ↦
    if k = 0 then x₀ else if k = 1 then iteratedDeriv m X 0 else scale • iteratedDeriv (2 * m) X 0
  have hchoose_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine ⟨ξ, ⟨rfl, fun k hk u hu ↦ ?_, fun k hk u v huv ↦ ?_⟩, ?_⟩
  · have hmem := Finset.mem_Icc.mp hk
    rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
    · simp only [ξ, one_ne_zero, ↓reduceIte]
      exact iteratedDeriv_eq_zero_of_pinned hX hP hm.1 hu
    · simp only [ξ, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      rw [Pi.smul_apply, iteratedDeriv_eq_zero_of_pinned hX hP (by have := hm.1; omega) hu,
        smul_zero]
  · have ho2 : (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ t ^ (2 * m) := by
      have harc := (hm.arcLength_isTheta_pow hX).1.pow 2
      have hsq : (fun t : ℝ ↦ (t ^ m) ^ 2) = fun t ↦ t ^ (2 * m) := by
        ext t; rw [← pow_mul, mul_comm m 2]
      exact (he huv).trans_isBigO (hsq ▸ harc)
    have hmem := Finset.mem_Icc.mp hk
    rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
    · have ho1 : (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ t ^ m := by
        refine ho2.trans_isBigO (IsBigO.of_bound 1 ?_)
        have hle1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
          Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ h ↦ h.2
        filter_upwards [hle1, self_mem_nhdsWithin] with t ht1 ht_pos
        rw [Real.norm_of_nonneg (pow_nonneg ht_pos.le (2 * m)),
          Real.norm_of_nonneg (pow_nonneg ht_pos.le m), one_mul]
        exact pow_le_pow_of_le_one ht_pos.le ht1 (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero,
        tsub_self, ξ, one_ne_zero, ↓reduceIte]
      exact classicFlex_one_bar_eq hX h0 hm ho1
    · let Δ : ℕ → EuclideanSpace ℝ (Fin d) := fun a ↦ iteratedDeriv a X 0 u - iteratedDeriv a X 0 v
      have hΔ0 : Δ 0 = x₀ u - x₀ v := by simp [Δ, iteratedDeriv_zero, h0]
      have hΔzero : ∀ a ∈ Finset.Ico 1 m, Δ a = 0 := fun a ha ↦ by simp [Δ, hm.2.1 a ha]
      have hcoeff :
          ∑ a ∈ Finset.range (2 * m + 1), ((2 * m).choose a : ℝ) * ⟪Δ a, Δ (2 * m - a)⟫_ℝ = 0 :=
        elongation_deriv_eq_zero_of_isLittleO_pow hX h0 ho2 (2 * m)
          (Finset.mem_Icc.mpr ⟨by have := hm.1; omega, le_rfl⟩)
      rw [sum_choose_inner_at_two_mul hm.1 hΔzero, hΔ0] at hcoeff
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero,
        tsub_self, Nat.reduceSub, show Nat.choose 2 1 = 2 by decide, Nat.cast_ofNat, ξ,
        one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Pi.smul_apply,
        ← smul_sub, inner_smul_right, real_inner_comm (x₀ u - x₀ v)]
      have hmul : scale * ((2 * m).choose m : ℝ) = 2 := by
        simp only [scale]; field_simp [hchoose_pos.ne']
      calc scale * ⟪x₀ u - x₀ v, Δ (2 * m)⟫_ℝ + 2 * ⟪Δ m, Δ m⟫_ℝ +
            scale * ⟪x₀ u - x₀ v, Δ (2 * m)⟫_ℝ
          = scale * (2 * ⟪x₀ u - x₀ v, Δ (2 * m)⟫_ℝ) +
              (scale * ((2 * m).choose m : ℝ)) * ⟪Δ m, Δ m⟫_ℝ := by rw [hmul]; ring
        _ = scale * (2 * ⟪x₀ u - x₀ v, Δ (2 * m)⟫_ℝ +
              ((2 * m).choose m : ℝ) * ⟪Δ m, Δ m⟫_ℝ) := by ring
        _ = 0 := by rw [hcoeff, mul_zero]
  · simp [ξ, hm.2.2]

/-- Any classic `n`-th order flex (`1 ≤ n`) with nontrivial first-order flex `ξ 1 ≠ 0` induces
a real-analytic admissible pinned path achieving `n`-th order flexibility. -/
theorem isPinnedAnalyticOrderFlexible_of_isClassicOrderFlex {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℕ → V → EuclideanSpace ℝ (Fin d)} (hflex : IsClassicOrderFlex G x₀ P n ξ)
    (h1 : ξ 1 ≠ 0) :
    IsPinnedAnalyticOrderFlexible G x₀ P n := by
  let X : ℝ → V → EuclideanSpace ℝ (Fin d) := fun t u ↦
    x₀ u + ∑ k ∈ Finset.Icc 1 n, (t ^ k / (Nat.factorial k : ℝ)) • ξ k u
  have han : AnalyticAt ℝ X 0 := by
    have hEq : X = fun t : ℝ ↦
        x₀ + ∑ k ∈ Finset.Icc 1 n, (t ^ k * (Nat.factorial k : ℝ)⁻¹) • ξ k := by
      funext t u; simp [X, Finset.sum_apply, div_eq_mul_inv]
    have hsum_an : AnalyticAt ℝ
        (∑ k ∈ Finset.Icc 1 n, fun t : ℝ ↦ (t ^ k * (Nat.factorial k : ℝ)⁻¹) • ξ k) 0 :=
      Finset.sum_induction (fun k (t : ℝ) ↦ (t ^ k * (Nat.factorial k : ℝ)⁻¹) • ξ k)
        (fun f ↦ AnalyticAt ℝ f 0) (fun _ _ ha hb ↦ ha.add hb) analyticAt_const fun k _ ↦
          ((analyticAt_id.pow k).mul analyticAt_const).smul analyticAt_const
    exact hEq ▸ analyticAt_const.add (hsum_an.congr (EventuallyEq.of_eq (by
      funext t; simp [Finset.sum_apply])))
  have hX_smooth : ContDiff ℝ ∞ X := by
    rw [contDiff_pi]; intro u
    exact contDiff_const.add (ContDiff.sum fun k _ ↦
      ((contDiff_id.pow k).div_const (Nat.factorial k : ℝ)).smul contDiff_const)
  have hX_0 : X 0 = x₀ := by
    ext u; simp only [X]; rw [Finset.sum_eq_zero, add_zero]
    intro k hk; have hk1 := (Finset.mem_Icc.mp hk).1; simp [zero_pow (by omega : k ≠ 0)]
  have hX_P : ∀ u ∈ P, ∀ t : ℝ, X t u = x₀ u := by
    intro u hu t; simp only [X]; rw [Finset.sum_eq_zero, add_zero]
    intro k hk; rw [hflex.2.1 k hk u hu, smul_zero]
  have hX_deriv : ∀ m : ℕ, m ≤ n → iteratedDeriv m X 0 = ξ m := by
    intro m hm; funext u
    let evalU : (V → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d)) u
    change evalU (iteratedDeriv m X 0) = ξ m u
    rw [← continuousLinearMap_iteratedDeriv_char evalU hX_smooth m 0]
    let g : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun k t ↦
      (t ^ k / (Nat.factorial k : ℝ)) • ξ k u
    have hg : ∀ k : ℕ, ContDiffAt ℝ m (g k) 0 := fun k ↦
      (((contDiffAt_id (𝕜 := ℝ)).pow k).div_const (Nat.factorial k : ℝ)).smul contDiffAt_const
    have hsum_cd : ContDiffAt ℝ m (∑ k ∈ Finset.Icc 1 n, g k) 0 := by
      have h1' := ContDiffAt.sum (s := Finset.Icc 1 n) (f := g) fun k _ ↦ hg k
      rwa [show (fun x ↦ ∑ k ∈ Finset.Icc 1 n, g k x) = ∑ k ∈ Finset.Icc 1 n, g k from by
        funext t; simp [Finset.sum_apply]] at h1'
    have hfun_u : (fun t ↦ evalU (X t)) = (fun _ ↦ x₀ u) + ∑ k ∈ Finset.Icc 1 n, g k := by
      funext t; simp [X, evalU, g, Finset.sum_apply]
    rw [hfun_u, iteratedDeriv_add contDiffAt_const hsum_cd, iteratedDeriv_sum fun k _ ↦ hg k]
    have hterm : ∀ k : ℕ, iteratedDeriv m (g k) 0 = if m = k then ξ k u else 0 := fun k ↦ by
      have hsmul : g k = (Nat.factorial k : ℝ)⁻¹ • fun t : ℝ ↦ t ^ k • ξ k u := by
        funext t; simp only [g, div_eq_mul_inv, mul_smul]; rw [smul_comm]; rfl
      rw [hsmul, iteratedDeriv_const_smul
        ((contDiffAt_id.pow k).smul contDiffAt_const) (Nat.factorial k : ℝ)⁻¹,
        show (fun t : ℝ ↦ t ^ k • ξ k u) = fun t : ℝ ↦ (fun s : ℝ ↦ s ^ k) t • ξ k u from rfl,
        iteratedDeriv_smul_const (contDiffAt_id.pow k) (ξ k u), iteratedDeriv_fun_pow_zero]
      split_ifs with hmk
      · subst hmk
        rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]
      · simp
    simp_rw [hterm]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [iteratedDeriv_zero, hflex.1]; rw [Finset.sum_eq_zero, add_zero]
      intro k hk; have hk1 := (Finset.mem_Icc.mp hk).1; simp [show 0 ≠ k by omega]
    · have h0m : iteratedDeriv m (fun _ : ℝ ↦ x₀ u) 0 = 0 := by
        simp [iteratedDeriv_const, hm_pos.ne']
      have hm1 : 1 ≤ m := hm_pos
      rw [h0m, zero_add, Finset.sum_ite_eq]; simp [hm1, hm]
  have hfin : HasFiniteOrderAt X 1 :=
    ⟨le_rfl, fun k hk ↦ absurd (Finset.mem_Ico.mp hk) (by omega),
      by rw [hX_deriv 1 hn]; exact h1⟩
  have hne : ∀ᶠ t in 𝓝[>] 0, X t ≠ x₀ := by
    have hdx : deriv X 0 = ξ 1 := by rw [← iteratedDeriv_one, hX_deriv 1 hn]
    have htay := taylor_isLittleO_univ (f := X) (x₀ := 0) (n := 1) (hX_smooth.of_le (by simp))
    have htay1 : ∀ t : ℝ, taylorWithinEval X 1 Set.univ 0 t = x₀ + t • ξ 1 := fun t ↦ by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, hX_0,
        iteratedDerivWithin_univ, iteratedDeriv_one, hdx]
      simp
    simp_rw [htay1] at htay
    have hpos_norm : 0 < ‖ξ 1‖ := norm_pos_iff.mpr h1
    have hev : ∀ᶠ t in 𝓝[>] 0, ‖X t - (x₀ + t • ξ 1)‖ ≤ ‖ξ 1‖ / 2 * ‖(t - 0) ^ 1‖ :=
      (htay.bound (half_pos hpos_norm)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht_pos heq
    rw [heq, sub_zero, pow_one, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg,
      Real.norm_of_nonneg ht_pos.le, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_comm (‖ξ 1‖ / 2) t] at ht
    have hle_xi : ‖ξ 1‖ ≤ ‖ξ 1‖ / 2 := le_of_mul_le_mul_left ht ht_pos
    linarith
  refine ⟨X, ⟨⟨hX_smooth, hX_0, hX_P, hne⟩, han⟩, fun u v huv ↦ ?_⟩
  have he_t : (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ t ^ n := by
    have ht := (edgeSqElongation_taylor_isLittleO hX_smooth hX_0 u v n).mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hzero : ∀ k ∈ Finset.Icc 1 n,
        ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
          ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
            iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ = 0 := by
      intro k hk
      have hk_le := (Finset.mem_Icc.mp hk).2
      have hterm : ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
          ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
            iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ =
          ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
            ⟪ξ a u - ξ a v, ξ (k - a) u - ξ (k - a) v⟫_ℝ := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [hX_deriv a (ha_le.trans hk_le), hX_deriv (k - a) ((Nat.sub_le k a).trans hk_le)]
      rw [hterm]
      exact hflex.2.2 k hk huv
    have hsum_zero : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 n,
        (((Nat.factorial k : ℝ)⁻¹ *
          ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
            ⟪iteratedDeriv a X 0 u - iteratedDeriv a X 0 v,
              iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v⟫_ℝ)) * t ^ k = 0 :=
      fun t ↦ Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, mul_zero, zero_mul]
    simpa [hsum_zero] using ht
  have harc : (fun t ↦ t ^ n) =O[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n := by
    have := hfin.arcLength_isTheta_pow hX_smooth
    simpa only [pow_one] using this.2.pow n
  exact he_t.trans_isBigO harc

/-- Theorem *First and Second Order* (`n = 1`, non-flat `C^∞` paths): a pinned bar-and-joint
framework admits a non-flat `1`-st order flexible path if and only if it admits a nontrivial
classic `1`-st order flex (`ξ 1 ≠ 0`). -/
theorem isPinnedNonflatOrderFlexible_one_iff {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} :
    IsPinnedNonflatOrderFlexible G x₀ P 1 ↔
      ∃ ξ : ℕ → V → EuclideanSpace ℝ (Fin d), IsClassicOrderFlex G x₀ P 1 ξ ∧ ξ 1 ≠ 0 :=
  ⟨fun ⟨_, ⟨⟨hX, h0, hP, _⟩, _, hm⟩, he⟩ ↦ hm.isClassicOrderFlex_one_of_isLittleO hX h0 hP he,
   fun ⟨_, hflex, h1⟩ ↦ isPinnedNonflatOrderFlexible_of_isPinnedAnalyticOrderFlexible
     (isPinnedAnalyticOrderFlexible_of_isClassicOrderFlex le_rfl hflex h1)⟩

/-- Theorem *First and Second Order* (`n = 2`, non-flat `C^∞` paths): a pinned bar-and-joint
framework admits a non-flat `2`-nd order flexible path if and only if it admits a classic
`2`-nd order flex with nontrivial first-order flex `ξ 1 ≠ 0`. -/
theorem isPinnedNonflatOrderFlexible_two_iff {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} :
    IsPinnedNonflatOrderFlexible G x₀ P 2 ↔
      ∃ ξ : ℕ → V → EuclideanSpace ℝ (Fin d), IsClassicOrderFlex G x₀ P 2 ξ ∧ ξ 1 ≠ 0 :=
  ⟨fun ⟨_, ⟨⟨hX, h0, hP, _⟩, _, hm⟩, he⟩ ↦ hm.isClassicOrderFlex_two_of_isLittleO hX h0 hP he,
   fun ⟨_, hflex, h1⟩ ↦ isPinnedNonflatOrderFlexible_of_isPinnedAnalyticOrderFlexible
     (isPinnedAnalyticOrderFlexible_of_isClassicOrderFlex (by decide) hflex h1)⟩

/-- Theorem *First and Second Order* (`n = 1`, real-analytic paths): a pinned bar-and-joint
framework admits a real-analytic `1`-st order flexible path if and only if it admits a nontrivial
classic `1`-st order flex (`ξ 1 ≠ 0`). -/
theorem isPinnedAnalyticOrderFlexible_one_iff {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} :
    IsPinnedAnalyticOrderFlexible G x₀ P 1 ↔
      ∃ ξ : ℕ → V → EuclideanSpace ℝ (Fin d), IsClassicOrderFlex G x₀ P 1 ξ ∧ ξ 1 ≠ 0 :=
  ⟨fun h ↦ isPinnedNonflatOrderFlexible_one_iff.mp
      (isPinnedNonflatOrderFlexible_of_isPinnedAnalyticOrderFlexible h),
   fun ⟨_, hflex, h1⟩ ↦ isPinnedAnalyticOrderFlexible_of_isClassicOrderFlex le_rfl hflex h1⟩

/-- Theorem *First and Second Order* (`n = 2`, real-analytic paths): a pinned bar-and-joint
framework admits a real-analytic `2`-nd order flexible path if and only if it admits a classic
`2`-nd order flex with nontrivial first-order flex `ξ 1 ≠ 0`. -/
theorem isPinnedAnalyticOrderFlexible_two_iff {G : SimpleGraph V}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} :
    IsPinnedAnalyticOrderFlexible G x₀ P 2 ↔
      ∃ ξ : ℕ → V → EuclideanSpace ℝ (Fin d), IsClassicOrderFlex G x₀ P 2 ξ ∧ ξ 1 ≠ 0 :=
  ⟨fun h ↦ isPinnedNonflatOrderFlexible_two_iff.mp
      (isPinnedNonflatOrderFlexible_of_isPinnedAnalyticOrderFlexible h),
   fun ⟨_, hflex, h1⟩ ↦ isPinnedAnalyticOrderFlexible_of_isClassicOrderFlex (by decide) hflex h1⟩

/-- Equation (5) (`high-order-flexibility.tex` lines 220--228): when `X` has finite vanishing order
`m ≥ 1` (`s = Θ(t^m)`) and `D_e(X(t)) = o(s(t)^3)`, the coefficient of `t^{3m}` vanishes, yielding
the two classic third-order terms plus the intermediate cross terms `m + 1, ..., 2m - 1`. -/
theorem thirdOrder_three_mul_coeff_eq_zero {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀)
    {m : ℕ} (hm : HasFiniteOrderAt X m) {u v : V}
    (he : (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ 3) :
    2 * ⟪x₀ u - x₀ v, iteratedDeriv (3 * m) X 0 u - iteratedDeriv (3 * m) X 0 v⟫_ℝ +
      2 * ((3 * m).choose m : ℝ) *
        ⟪iteratedDeriv m X 0 u - iteratedDeriv m X 0 v,
          iteratedDeriv (2 * m) X 0 u - iteratedDeriv (2 * m) X 0 v⟫_ℝ +
      ∑ k ∈ Finset.Ico 1 m, ((3 * m).choose (m + k) : ℝ) *
        ⟪iteratedDeriv (m + k) X 0 u - iteratedDeriv (m + k) X 0 v,
          iteratedDeriv (2 * m - k) X 0 u - iteratedDeriv (2 * m - k) X 0 v⟫_ℝ = 0 := by
  have ho : (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ t ^ (3 * m) := by
    have harc := (hm.arcLength_isTheta_pow hX).1.pow 3
    have hpow : (fun t : ℝ ↦ (t ^ m) ^ 3) = fun t ↦ t ^ (3 * m) := by
      ext t; rw [← pow_mul, mul_comm m 3]
    exact he.trans_isBigO (hpow ▸ harc)
  have hcoeff := elongation_deriv_eq_zero_of_isLittleO_pow hX h0 ho (3 * m)
    (Finset.mem_Icc.mpr ⟨by have := hm.1; omega, le_rfl⟩)
  let Δ : ℕ → EuclideanSpace ℝ (Fin d) := fun a ↦
    iteratedDeriv a X 0 u - iteratedDeriv a X 0 v
  have hΔ0 : Δ 0 = x₀ u - x₀ v := by simp [Δ, iteratedDeriv_zero, h0]
  have hΔzero : ∀ a ∈ Finset.Ico 1 m, Δ a = 0 := fun a ha ↦ by simp [Δ, hm.2.1 a ha]
  have hcoeff' :
      ∑ a ∈ Finset.range (3 * m + 1), ((3 * m).choose a : ℝ) * ⟪Δ a, Δ (3 * m - a)⟫_ℝ = 0 :=
    hcoeff
  rw [sum_choose_inner_at_three_mul hm.1 hΔzero, hΔ0] at hcoeff'
  simpa [Δ] using hcoeff'

end NonflatAndAnalytic

end Papers.arxiv_2410_15541
