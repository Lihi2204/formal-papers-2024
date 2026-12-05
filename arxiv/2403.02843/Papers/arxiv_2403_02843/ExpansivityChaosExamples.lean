module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Dynamics.LinearDynamics.Expansivity.Obstructions
public import Papers.arxiv_2403_02843.Expansivity
public import Papers.arxiv_2403_02843.KotheWeightedShifts

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Li-Yorke Chaos Obstructions for Uniform Expansivity and Step-Shift Examples on $s(\mathbb{Z})$

This module formalizes the second half of Section 4 (`\label{ExpSection}`, L1840–1949) and
Examples 47–48 of Section 5 (`\label{TEWS}`, L2256–2314) of Nilson C. Bernardes, Blas M. Caraballo,
Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris, *Generalized hyperbolicity, stability and
expansivity for operators on locally convex spaces* (`arXiv:2403.02843v2`), proved under standard
Lean axioms.

## Main declarations

- **Li-Yorke chaos, semi-irregular vectors, Theorem 38, and Remark 39**:
  `IsSemiIrregularVector`, `IsSeqSemiIrregularVector`, `IsIrregularVector`,
  `SatisfiesWeakTransLY`, `SatisfiesWeakTransLY.of_isTopologicallyTransitive`,
  `SatisfiesWeakTransLY.of_isSemiIrregularVector`,
  `SatisfiesWeakTransLY.of_isLiYorkeChaotic`,
  `isUniformlyExpansiveCLM_not_satisfiesWeakTransLY`,
  `isUniformlyExpansiveCLM_not_isLiYorkeChaotic`,
  `isUniformlyExpansiveCLM_not_isTopologicallyTransitive`,
  `isUniformlyExpansiveCLM_not_isLiYorkeChaotic_and_not_isTopologicallyTransitive`,
  `satisfiesWeakTransLY_smul_id_of_norm_eq_one`,
  `not_isLiYorkeChaotic_smul_id_of_norm_eq_one`,
  `not_isTopologicallyTransitive_smul_id_of_norm_eq_one`.
- **Examples 47 and 48 on $s(\mathbb{Z})$** (L2256–2314):
  `stepWeight`, `stepShiftCLE`, `nonnegCoordsSubmodule`, `negCoordsSubmodule`,
  `stepShiftCLE_isUniformlyExpansiveCLM_of_one_lt`,
  `stepShiftCLE_pow_tendsto_atTop_of_one_lt`,
  `stepShiftCLE_symm_pow_tendsto_atTop_of_one_lt`,
  `stepShiftCLE_not_isGenHyperbolic_of_one_lt`,
  `stepShiftCLE_not_isHyperbolic_of_one_lt`,
  `stepShiftCLE_isGenHyperbolic_of_lt_one`,
  `stepShiftCLE_not_isExpansiveCLM_of_lt_one`,
  `stepShiftCLE_not_isHyperbolic_of_lt_one`.

## Source correspondence

Corresponds to `Manuscript.tex`:
- Section 4 (`\label{ExpSection}`, L1840–1949): Li-Yorke chaos, semi-irregular and irregular
  vectors, Step 1, Theorem 38, and Remark 39.
- Section 5 (`\label{TEWS}`, L2256–2314): Examples 47 and 48 on $s(\mathbb{Z})$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2403_02843

section SharedShiftHelpers

private lemma cle_one_apply' {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

private lemma cle_mul_apply' {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (U V : X ≃L[𝕜] X) (x : X) : (U * V) x = U (V x) := rfl

private lemma clm_mul_apply' {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (U V : X →L[𝕜] X) (x : X) : (U * V) x = U (V x) := rfl

private lemma coe_cle_pow_eq_clm_pow' {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) x = ((T : X →L[𝕜] X) ^ n) x :=
  Dynamics.cle_pow_apply_eq_clm_pow_apply T n x

private lemma coe_cle_symm_pow_eq_clm_pow' {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T.symm ^ n) x = ((T.symm : X →L[𝕜] X) ^ n) x :=
  Dynamics.cle_pow_apply_eq_clm_pow_apply T.symm n x

private lemma coe_cle_zpow_natCast' {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ (n : ℤ)) x = (T ^ n) x := by
  rw [zpow_natCast]

private lemma cle_pow_symm_pow' {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) ((T.symm ^ n) x) = x := by
  have hinv : T.symm = T⁻¹ := rfl
  rw [hinv, inv_pow, ← cle_mul_apply', mul_inv_cancel, cle_one_apply']

private lemma cle_symm_pow_pow' {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T.symm ^ n) ((T ^ n) x) = x :=
  cle_pow_symm_pow' T.symm n x

end SharedShiftHelpers

/-! ### Section 1: Li-Yorke Chaos, Semi-Irregular Vectors, Theorem 38,
and Remark 39 -/

section LiYorkeAndWeakTransLY

/-- Semi-irregular vector for a continuous linear map `T : X →L[𝕜] X`: the forward orbit
`(T^n x)_{n ∈ ℕ}` does not converge to `0`, yet visits every neighborhood of `0` frequently as
`n → ∞`. -/
def IsSemiIrregularVector {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (x : X) : Prop :=
  (¬ Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0)) ∧
    ∀ V ∈ 𝓝 (0 : X), ∃ᶠ n : ℕ in atTop, (T ^ n) x ∈ V

/-- Definitional unfolding of `IsSemiIrregularVector`. -/
lemma isSemiIrregularVector_def {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (x : X) :
    IsSemiIrregularVector T x ↔
      (¬ Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0)) ∧
        ∀ V ∈ 𝓝 (0 : X), ∃ᶠ n : ℕ in atTop, (T ^ n) x ∈ V :=
  Iff.rfl

/-- Sequential semi-irregular vector for `T : X →L[𝕜] X`: `(T^n x)` does not converge to `0` while
admitting a subsequence converging to `0`. -/
def IsSeqSemiIrregularVector {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (x : X) : Prop :=
  (¬ Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0)) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ (T ^ φ k) x) atTop (𝓝 0)

lemma IsSeqSemiIrregularVector.isSemiIrregularVector {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {x : X}
    (hx : IsSeqSemiIrregularVector T x) : IsSemiIrregularVector T x := by
  refine ⟨hx.1, fun V hV ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hx.2
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hφ_lim.eventually hV)
  let k : ℕ := max k₀ N
  exact ⟨φ k, le_trans (le_max_right _ _) (hφ_mono.id_le k), hk₀ k (le_max_left _ _)⟩

/-- Irregular vector for a continuous linear map `T : X →L[𝕜] X`: the forward orbit `(T^n x)` is
not von Neumann bounded while visiting every neighborhood of `0` frequently. -/
def IsIrregularVector {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (x : X) : Prop :=
  (¬ Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x)) ∧
    ∀ V ∈ 𝓝 (0 : X), ∃ᶠ n : ℕ in atTop, (T ^ n) x ∈ V

/-- Weak transitivity / Li-Yorke return-excursion property for a continuous linear map
`T : X →L[𝕜] X` relative to a seminorm family `p : SeminormFamily 𝕜 X ι`: there exists `α₀ : ι`
such that for every `β : ι` there exists `ε > 0` such that for every `k : ℕ`, there exist
`m n : ℕ` and `x : X` with `k < m`, `m + k < n`, `p β x < 1`, `p β ((T ^ n) x) < 1`, and
`ε < p α₀ ((T ^ m) x)`. -/
def SatisfiesWeakTransLY {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X) : Prop :=
  ∃ α₀ : ι, ∀ β : ι, ∃ ε > 0, ∀ k : ℕ, ∃ m n : ℕ, ∃ x : X,
    k < m ∧ m + k < n ∧ p β x < 1 ∧ p β ((T ^ n) x) < 1 ∧ ε < p α₀ ((T ^ m) x)

/-- Definitional unfolding of `SatisfiesWeakTransLY`. -/
lemma satisfiesWeakTransLY_def {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (p : SeminormFamily 𝕜 X ι) (T : X →L[𝕜] X) :
    SatisfiesWeakTransLY p T ↔
      ∃ α₀ : ι, ∀ β : ι, ∃ ε > 0, ∀ k : ℕ, ∃ m n : ℕ, ∃ x : X,
        k < m ∧ m + k < n ∧ p β x < 1 ∧ p β ((T ^ n) x) < 1 ∧ ε < p α₀ ((T ^ m) x) :=
  Iff.rfl

/-- On a nontrivial `T1` topological module `X` whose topology is generated by a seminorm family
`p`, every topologically transitive continuous linear map `T : X →L[𝕜] X` satisfies
`SatisfiesWeakTransLY p T`. -/
theorem SatisfiesWeakTransLY.of_isTopologicallyTransitive {𝕜 X ι : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [Nontrivial X] {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p)
    {T : X →L[𝕜] X} (htrans : Dynamics.IsTopologicallyTransitive (⇑T)) :
    SatisfiesWeakTransLY p T := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : X)
  obtain ⟨α₀, hα₀⟩ := hp.separating_of_T1 u₀ hu₀
  have hα₀_pos : 0 < p α₀ u₀ := lt_of_le_of_ne (apply_nonneg (p α₀) u₀) (Ne.symm hα₀)
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (1 / p α₀ u₀)
  let v₀ : X := c • u₀
  have hv₀_gt : 1 < p α₀ v₀ := by
    rw [map_smul_eq_mul]
    exact (div_lt_iff₀ hα₀_pos).mp hc
  rw [Dynamics.isTopologicallyTransitive_clm_iff_preimage] at htrans
  refine ⟨α₀, fun β ↦ ⟨1, zero_lt_one, fun k ↦ ?_⟩⟩
  let A : Set X := (p β).ball 0 1
  let B : Set X := {v : X | 1 < p α₀ v}
  have hA_open : IsOpen A := by
    have hpre : A = ⇑(p β) ⁻¹' Set.Iio 1 := by ext z; simp [A]
    rw [hpre]
    exact (hp.continuous_seminorm β).isOpen_preimage _ isOpen_Iio
  have hB_open : IsOpen B := (hp.continuous_seminorm α₀).isOpen_preimage _ isOpen_Ioi
  have hA_ne : A.Nonempty := ⟨0, by simp [A]⟩
  have hB_ne : B.Nonempty := ⟨v₀, hv₀_gt⟩
  have hball_α₀_open : IsOpen ((p α₀).ball 0 1) := by
    have hpre : (p α₀).ball 0 1 = ⇑(p α₀) ⁻¹' Set.Iio 1 := by ext z; simp
    rw [hpre]
    exact (hp.continuous_seminorm α₀).isOpen_preimage _ isOpen_Iio
  let U : Set X := ⋂ j ∈ Finset.range (k + 1), (⇑(T ^ j)) ⁻¹' (p α₀).ball 0 1
  have hU_open : IsOpen U :=
    (Finset.finite_toSet _).isOpen_biInter fun j _ ↦ hball_α₀_open.preimage (T ^ j).continuous
  have hU_ne : U.Nonempty := ⟨0, Set.mem_iInter₂.mpr fun j _ ↦ by simp⟩
  obtain ⟨n₀, u, hu_U, hu_B⟩ := htrans U B hU_open hU_ne hB_open hB_ne
  have hk_le : k + 1 ≤ n₀ := by
    by_contra hlt
    have hmem : u ∈ (⇑(T ^ n₀)) ⁻¹' (p α₀).ball 0 1 :=
      Set.mem_iInter₂.mp hu_U n₀ (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
    have hlt1 : p α₀ ((T ^ n₀) u) < 1 := by simpa [Seminorm.mem_ball_zero] using hmem
    have hgt1 : 1 < p α₀ ((T ^ n₀) u) := hu_B
    linarith
  let B' : Set X := (⇑(T ^ (k + 1))) ⁻¹' B
  have hB'_open : IsOpen B' := hB_open.preimage (T ^ (k + 1)).continuous
  have hB'_ne : B'.Nonempty := ⟨(T ^ (n₀ - (k + 1))) u, by
    change 1 < p α₀ ((T ^ (k + 1)) ((T ^ (n₀ - (k + 1))) u))
    rw [← clm_mul_apply', ← pow_add, Nat.add_sub_of_le hk_le]
    exact hu_B⟩
  obtain ⟨m₁, x₁, hx₁_A, hx₁_B'⟩ := htrans A B' hA_open hA_ne hB'_open hB'_ne
  let m : ℕ := m₁ + (k + 1)
  let C : Set X := A ∩ (⇑(T ^ m)) ⁻¹' B
  have hC_open : IsOpen C := hA_open.inter (hB_open.preimage (T ^ m).continuous)
  have hC_ne : C.Nonempty := ⟨x₁, hx₁_A, by
    change 1 < p α₀ ((T ^ (m₁ + (k + 1))) x₁)
    rw [add_comm m₁ (k + 1), pow_add, clm_mul_apply']
    exact hx₁_B'⟩
  let A' : Set X := (⇑(T ^ (m + k + 1))) ⁻¹' A
  have hA'_open : IsOpen A' := hA_open.preimage (T ^ (m + k + 1)).continuous
  have hA'_ne : A'.Nonempty := ⟨0, by simp [A', A]⟩
  obtain ⟨n₁, x, hx_C, hx_A'⟩ := htrans C A' hC_open hC_ne hA'_open hA'_ne
  let n : ℕ := n₁ + (m + k + 1)
  have hx_lt : p β x < 1 := by simpa [A, Seminorm.mem_ball_zero] using hx_C.1
  refine ⟨m, n, x, by omega, by omega, hx_lt, ?_, hx_C.2⟩
  change p β ((T ^ (n₁ + (m + k + 1))) x) < 1
  rw [add_comm n₁ (m + k + 1), pow_add, clm_mul_apply']
  simpa [A', A, Seminorm.mem_ball_zero] using hx_A'

/-- If `T : X →L[𝕜] X` admits a semi-irregular vector `u : X` on a topological module whose
topology is generated by a seminorm family `p`, then `T` satisfies `SatisfiesWeakTransLY p T`. -/
theorem SatisfiesWeakTransLY.of_isSemiIrregularVector {𝕜 X ι : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p)
    {T : X →L[𝕜] X} {u : X} (hu : IsSemiIrregularVector T u) :
    SatisfiesWeakTransLY p T := by
  classical
  have hnot : ¬ Tendsto (fun n : ℕ ↦ (T ^ n) u) atTop (𝓝 0) := hu.1
  have hnot' : ∃ α₀ : ι, ∃ δ₀ > 0, ∃ᶠ n : ℕ in atTop, δ₀ ≤ p α₀ ((T ^ n) u) := by
    by_contra! hall
    apply hnot
    rw [tendsto_nhds]
    intro U hU h0U
    obtain ⟨⟨s, ε⟩, hε_pos, hball⟩ := hp.hasBasis_zero_ball.mem_iff.mp (hU.mem_nhds h0U)
    have hev : ∀ α ∈ s, ∀ᶠ n : ℕ in atTop, p α ((T ^ n) u) < ε := fun α _ ↦ by
      have h1 := hall α ε hε_pos
      simpa only [not_frequently, not_le] using h1
    have hall_ev : ∀ᶠ n : ℕ in atTop, ∀ α ∈ s, p α ((T ^ n) u) < ε :=
      (Filter.eventually_all_finset s).mpr hev
    refine hall_ev.mono fun n hn ↦ hball ?_
    change (s.sup p) ((T ^ n) u - 0) < ε
    rw [sub_zero]
    exact Seminorm.finset_sup_apply_lt hε_pos fun α hα ↦ hn α hα
  obtain ⟨α₀, δ₀, hδ₀, hfreq₀⟩ := hnot'
  let δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hfreq_gt : ∃ᶠ n : ℕ in atTop, δ < p α₀ ((T ^ n) u) :=
    hfreq₀.mono fun n hn ↦
      lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)) hn
  refine ⟨α₀, fun β ↦ ?_⟩
  have hV_mem : (p β).ball 0 1 ∈ 𝓝 (0 : X) := by
    have hpre : (p β).ball 0 1 = ⇑(p β) ⁻¹' Set.Iio 1 := by ext z; simp
    rw [hpre]
    exact ((hp.continuous_seminorm β).isOpen_preimage _ isOpen_Iio).mem_nhds
      (by simp)
  have hfreq_beta : ∃ᶠ n : ℕ in atTop, p β ((T ^ n) u) < 1 :=
    (hu.2 _ hV_mem).mono fun n hn ↦ by simpa only [Seminorm.mem_ball_zero] using hn
  have hlam : ∃ s : 𝕜, s ≠ 0 ∧ ‖s‖ < 1 ∧ p β (s • u) < 1 := by
    have hlim : Tendsto (fun s : 𝕜 ↦ (‖s‖, p β (s • u))) (𝓝 0) (𝓝 (0, 0)) := by
      refine Tendsto.prodMk_nhds tendsto_norm_zero ?_
      have heq : (fun s : 𝕜 ↦ p β (s • u)) = fun s : 𝕜 ↦ ‖s‖ * p β u :=
        funext fun s ↦ map_smul_eq_mul (p β) s u
      rw [heq]
      simpa only [zero_mul] using tendsto_norm_zero.mul_const (p β u)
    have hmem : {q : ℝ × ℝ | q.1 < 1 ∧ q.2 < 1} ∈ 𝓝 (0 : ℝ × ℝ) := by
      have h1 : {q : ℝ × ℝ | q.1 < 1} ∈ 𝓝 (0 : ℝ × ℝ) :=
        (isOpen_Iio.preimage continuous_fst).mem_nhds (by simp)
      have h2 : {q : ℝ × ℝ | q.2 < 1} ∈ 𝓝 (0 : ℝ × ℝ) :=
        (isOpen_Iio.preimage continuous_snd).mem_nhds (by simp)
      exact Filter.inter_mem h1 h2
    have hnhds : {s : 𝕜 | ‖s‖ < 1 ∧ p β (s • u) < 1} ∈ 𝓝 (0 : 𝕜) := hlim.eventually hmem
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨s, hs0, hs_lt⟩ := NormedField.exists_norm_lt 𝕜 hr
    have hsb := hball (by simpa [Metric.mem_ball, dist_zero_right] using hs_lt)
    exact ⟨s, norm_ne_zero_iff.mp hs0.ne', hsb.1, hsb.2⟩
  obtain ⟨s, hs0, hs_lt1, hsu_lt⟩ := hlam
  let x : X := s • u
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  let ε : ℝ := δ * ‖s‖
  refine ⟨ε, mul_pos hδ_pos hs_pos, fun k ↦ ?_⟩
  rw [Filter.frequently_atTop] at hfreq_gt hfreq_beta
  obtain ⟨m, hm_gt, hm_val⟩ := hfreq_gt (k + 1)
  obtain ⟨n, hn_gt, hn_val⟩ := hfreq_beta (m + k + 1)
  refine ⟨m, n, x, by omega, by omega, hsu_lt, ?_, ?_⟩
  · dsimp [x]
    rw [map_smul, map_smul_eq_mul]
    calc ‖s‖ * p β ((T ^ n) u) ≤ 1 * p β ((T ^ n) u) :=
          mul_le_mul_of_nonneg_right hs_lt1.le (apply_nonneg (p β) _)
      _ = p β ((T ^ n) u) := one_mul _
      _ < 1 := hn_val
  · dsimp [x, ε]
    rw [map_smul, map_smul_eq_mul, mul_comm δ ‖s‖]
    exact mul_lt_mul_of_pos_left hm_val hs_pos

/-- Every Li-Yorke chaotic continuous linear map `T : X →L[𝕜] X` on a `T1` topological module whose
topology is generated by a seminorm family `p` satisfies `SatisfiesWeakTransLY p T`. -/
theorem SatisfiesWeakTransLY.of_isLiYorkeChaotic {𝕜 X ι : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p)
    {T : X →L[𝕜] X} (hly : Dynamics.IsLiYorkeChaotic T) :
    SatisfiesWeakTransLY p T := by
  rw [Dynamics.isLiYorkeChaotic_iff] at hly
  obtain ⟨S, hS_unc, hS_pair⟩ := hly
  have hS_nt : S.Nontrivial := by
    by_contra hnot
    exact hS_unc (Set.not_nontrivial_iff.mp hnot).countable
  obtain ⟨x, hx, y, hy, hxy⟩ := hS_nt
  have hpair := hS_pair hx hy hxy
  rw [Dynamics.isLiYorkePair_iff_sub_zero] at hpair
  obtain ⟨hprox, U, hU, hfreq⟩ := hpair
  have hsemi : IsSemiIrregularVector T (x - y) := by
    refine ⟨fun hlim ↦ ?_, fun V hV ↦ ?_⟩
    · obtain ⟨n, hn⟩ := ((hlim.eventually hU).and_frequently hfreq).exists
      have hn1 : (T ^ n) (x - y) ∈ U := hn.1
      exact hn.2 (by simpa only [map_zero, sub_zero] using hn1)
    · have hfreq' :=
        (Dynamics.forall_nhds_exists_one_le_clm_pow_sub_mem_iff_frequently T (x - y) 0).mp
          hprox V hV
      exact hfreq'.mono fun n hn ↦ by simpa only [map_zero, sub_zero] using hn
  exact SatisfiesWeakTransLY.of_isSemiIrregularVector hp hsemi

/-- No uniformly topologically expansive operator `T : X ≃L[𝕜] X` on a locally convex space whose
topology is generated by a directed seminorm family `p` satisfies
`SatisfiesWeakTransLY p (T : X →L[𝕜] X)`. -/
theorem isUniformlyExpansiveCLM_not_satisfiesWeakTransLY {𝕜 X ι : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (hdir : Dynamics.IsDirectedSeminormFamily p) {T : X ≃L[𝕜] X}
    (hue : Dynamics.IsUniformlyExpansiveCLM T) :
    ¬ SatisfiesWeakTransLY p (T : X →L[𝕜] X) := by
  rintro ⟨α₀, hweak⟩
  have : Nonempty ι := ⟨α₀⟩
  obtain ⟨r, hr_cont, Spos, Sneg, hcov, hpos, hneg⟩ :=
    Dynamics.isUniformlyExpansiveCLM_iff.mp hue (p α₀) (hp.continuous_seminorm α₀)
  obtain ⟨s, C, hC_pos, hsr⟩ := Seminorm.bound_of_continuous hp r hr_cont
  have hC_ge : 0 < max (C : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨β, hβ_bound⟩ := hdir.exists_finset_sup_le s
  have hr_le : ∀ z : X, r z ≤ max (C : ℝ) 1 * p β z := fun z ↦ by
    calc r z ≤ (C : ℝ) * (s.sup p) z := hsr z
      _ ≤ max (C : ℝ) 1 * (s.sup p) z :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _)
      _ ≤ max (C : ℝ) 1 * p β z := mul_le_mul_of_nonneg_left (hβ_bound z) hC_ge.le
  obtain ⟨ε, hε_pos, hk_exists⟩ := hweak β
  let M : ℝ := max (C : ℝ) 1 / ε
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp (hpos M)
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp (hneg M)
  let k : ℕ := max k₁ k₂
  obtain ⟨m, n, x, hkm, hmkn, hbx, hbnx, hax⟩ := hk_exists k
  have hax_pos : 0 < p α₀ (((T : X →L[𝕜] X) ^ m) x) := lt_trans hε_pos hax
  let w : X := (T ^ m) x
  have hw_pos : 0 < p α₀ w := by
    dsimp [w]; rwa [coe_cle_pow_eq_clm_pow']
  let y : X := ((p α₀ w : 𝕜))⁻¹ • w
  have hy_sph : y ∈ (p α₀).unitSphere := Seminorm.inv_cast_smul_mem_unitSphere hw_pos.ne'
  rw [hcov] at hy_sph
  rcases hy_sph with hy_pos | hy_neg
  · have hnm_ge : k₁ ≤ n - m := by omega
    have hstep := hk₁ (n - m) hnm_ge y hy_pos
    have hpow_eq : (T ^ (n - m)) y = ((p α₀ w : 𝕜))⁻¹ • (T ^ n) x := by
      dsimp [y, w]
      rw [map_smul, ← cle_mul_apply', ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow_eq, map_smul_eq_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_nonneg hw_pos.le] at hstep
    have hle_M : M * p α₀ w ≤ r ((T ^ n) x) := by
      calc M * p α₀ w ≤ ((p α₀ w)⁻¹ * r ((T ^ n) x)) * p α₀ w :=
            mul_le_mul_of_nonneg_right hstep hw_pos.le
        _ = r ((T ^ n) x) := by
            rw [mul_comm (p α₀ w)⁻¹, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
    have hr_lt : r ((T ^ n) x) < max (C : ℝ) 1 := by
      calc r ((T ^ n) x) ≤ max (C : ℝ) 1 * p β ((T ^ n) x) := hr_le _
        _ < max (C : ℝ) 1 * 1 := by
            rw [← coe_cle_pow_eq_clm_pow'] at hbnx
            exact mul_lt_mul_of_pos_left hbnx hC_ge
        _ = max (C : ℝ) 1 := mul_one _
    have hM_gt : max (C : ℝ) 1 < M * p α₀ w := by
      dsimp [M]
      calc max (C : ℝ) 1 = (max (C : ℝ) 1 / ε) * ε := (div_mul_cancel₀ _ hε_pos.ne').symm
        _ < (max (C : ℝ) 1 / ε) * p α₀ w := by
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            dsimp [w]; rwa [coe_cle_pow_eq_clm_pow']
    linarith
  · have hm_ge : k₂ ≤ m := by omega
    have hstep := hk₂ m hm_ge y hy_neg
    have hpow_eq : (T.symm ^ m) y = ((p α₀ w : 𝕜))⁻¹ • x := by
      dsimp [y, w]; rw [map_smul, cle_symm_pow_pow']
    rw [hpow_eq, map_smul_eq_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_nonneg hw_pos.le] at hstep
    have hle_M : M * p α₀ w ≤ r x := by
      calc M * p α₀ w ≤ ((p α₀ w)⁻¹ * r x) * p α₀ w :=
            mul_le_mul_of_nonneg_right hstep hw_pos.le
        _ = r x := by
            rw [mul_comm (p α₀ w)⁻¹, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
    have hr_lt : r x < max (C : ℝ) 1 := by
      calc r x ≤ max (C : ℝ) 1 * p β x := hr_le x
        _ < max (C : ℝ) 1 * 1 := mul_lt_mul_of_pos_left hbx hC_ge
        _ = max (C : ℝ) 1 := mul_one _
    have hM_gt : max (C : ℝ) 1 < M * p α₀ w := by
      dsimp [M]
      calc max (C : ℝ) 1 = (max (C : ℝ) 1 / ε) * ε := (div_mul_cancel₀ _ hε_pos.ne').symm
        _ < (max (C : ℝ) 1 / ε) * p α₀ w := by
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            dsimp [w]; rwa [coe_cle_pow_eq_clm_pow']
    linarith

/-- No uniformly topologically expansive operator on a Hausdorff polynormable space is Li-Yorke
chaotic. -/
theorem isUniformlyExpansiveCLM_not_isLiYorkeChaotic
    {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [PolynormableSpace 𝕜 X] [T2Space X] {T : X ≃L[𝕜] X}
    (hue : Dynamics.IsUniformlyExpansiveCLM T) :
    ¬ Dynamics.IsLiYorkeChaotic (T : X →L[𝕜] X) := by
  let p : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have hp : WithSeminorms p := PolynormableSpace.withSeminorms 𝕜 X
  have hdir : Dynamics.IsDirectedSeminormFamily p := fun q₁ q₂ ↦
    ⟨⟨q₁.1 ⊔ q₂.1, q₁.2.max q₂.2⟩, le_sup_left, le_sup_right⟩
  exact fun hly ↦ isUniformlyExpansiveCLM_not_satisfiesWeakTransLY hp hdir hue
    (SatisfiesWeakTransLY.of_isLiYorkeChaotic hp hly)

/-- No uniformly topologically expansive operator on a nontrivial Hausdorff polynormable space is
topologically transitive. -/
theorem isUniformlyExpansiveCLM_not_isTopologicallyTransitive
    {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [PolynormableSpace 𝕜 X] [T2Space X] [Nontrivial X] {T : X ≃L[𝕜] X}
    (hue : Dynamics.IsUniformlyExpansiveCLM T) :
    ¬ Dynamics.IsTopologicallyTransitive (⇑(T : X →L[𝕜] X)) := by
  let p : SeminormFamily 𝕜 X {q : Seminorm 𝕜 X // Continuous q} := fun q ↦ q.1
  have hp : WithSeminorms p := PolynormableSpace.withSeminorms 𝕜 X
  have hdir : Dynamics.IsDirectedSeminormFamily p := fun q₁ q₂ ↦
    ⟨⟨q₁.1 ⊔ q₂.1, q₁.2.max q₂.2⟩, le_sup_left, le_sup_right⟩
  exact fun htrans ↦ isUniformlyExpansiveCLM_not_satisfiesWeakTransLY hp hdir hue
    (SatisfiesWeakTransLY.of_isTopologicallyTransitive (T := (T : X →L[𝕜] X)) hp htrans)

/-- On a nontrivial Hausdorff polynormable space, a uniformly topologically expansive operator is
neither Li-Yorke chaotic nor topologically transitive. -/
theorem isUniformlyExpansiveCLM_not_isLiYorkeChaotic_and_not_isTopologicallyTransitive
    {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [PolynormableSpace 𝕜 X] [T2Space X] [Nontrivial X] {T : X ≃L[𝕜] X}
    (hue : Dynamics.IsUniformlyExpansiveCLM T) :
    ¬ Dynamics.IsLiYorkeChaotic (T : X →L[𝕜] X) ∧
      ¬ Dynamics.IsTopologicallyTransitive (⇑(T : X →L[𝕜] X)) :=
  ⟨isUniformlyExpansiveCLM_not_isLiYorkeChaotic hue,
    isUniformlyExpansiveCLM_not_isTopologicallyTransitive hue⟩

private lemma smul_id_pow_apply {𝕜 X : Type*} [CommSemiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousConstSMul 𝕜 X] (c : 𝕜) (n : ℕ) (z : X) :
    ((c • ContinuousLinearMap.id 𝕜 X) ^ n) z = c ^ n • z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply', ih, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      pow_succ']

/-- On a nontrivial `T1` topological module whose topology is generated by a seminorm family `p`,
every unimodular scalar multiple `c • 1` (`‖c‖ = 1`) satisfies `SatisfiesWeakTransLY p`. -/
theorem satisfiesWeakTransLY_smul_id_of_norm_eq_one {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [ContinuousConstSMul 𝕜 X] [Nontrivial X]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) {c : 𝕜} (hc : ‖c‖ = 1) :
    SatisfiesWeakTransLY p (c • ContinuousLinearMap.id 𝕜 X) := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : X)
  obtain ⟨α₀, hα₀⟩ := hp.separating_of_T1 u₀ hu₀
  have hα₀_pos : 0 < p α₀ u₀ := lt_of_le_of_ne (apply_nonneg (p α₀) u₀) (Ne.symm hα₀)
  refine ⟨α₀, fun β ↦ ?_⟩
  let r : ℝ := 1 / (2 * (p β u₀ + 1))
  have hr_pos : 0 < r := by positivity
  let s : 𝕜 := algebraMap ℝ 𝕜 r
  let x : X := s • u₀
  have hbx : p β x < 1 := by
    dsimp [x, s, r]
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hr_pos]
    have hle : p β u₀ < 2 * (p β u₀ + 1) := by linarith [apply_nonneg (p β) u₀]
    calc 1 / (2 * (p β u₀ + 1)) * p β u₀
        < 1 / (2 * (p β u₀ + 1)) * (2 * (p β u₀ + 1)) :=
          mul_lt_mul_of_pos_left hle hr_pos
      _ = 1 := one_div_mul_cancel (by positivity)
  have hnorm_pow : ∀ n : ℕ, p β (((c • ContinuousLinearMap.id 𝕜 X) ^ n) x) = p β x := fun n ↦ by
    rw [smul_id_pow_apply, map_smul_eq_mul, norm_pow, hc, one_pow, one_mul]
  have hax_pos : 0 < p α₀ x := by
    dsimp [x, s]
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hr_pos]
    exact mul_pos hr_pos hα₀_pos
  refine ⟨p α₀ x / 2, half_pos hax_pos, fun k ↦ ⟨k + 1, 2 * k + 2, x, by omega, by omega,
    hbx, by rw [hnorm_pow]; exact hbx, ?_⟩⟩
  have hax : p α₀ (((c • ContinuousLinearMap.id 𝕜 X) ^ (k + 1)) x) = p α₀ x := by
    rw [smul_id_pow_apply, map_smul_eq_mul, norm_pow, hc, one_pow, one_mul]
  rw [hax]
  exact half_lt_self hax_pos

/-- A unimodular scalar multiple `c • 1` (`‖c‖ = 1`) is not Li-Yorke chaotic on any Hausdorff
topological module with continuous scalar multiplication. -/
theorem not_isLiYorkeChaotic_smul_id_of_norm_eq_one {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [T2Space X] [ContinuousSMul 𝕜 X]
    {c : 𝕜} (hc : ‖c‖ = 1) :
    ¬ Dynamics.IsLiYorkeChaotic (c • ContinuousLinearMap.id 𝕜 X) := by
  rw [Dynamics.isLiYorkeChaotic_iff]
  rintro ⟨S, hunc, hpair⟩
  have hnt : S.Nontrivial := by
    by_contra hnot
    exact hunc (Set.not_nontrivial_iff.mp hnot).countable
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  have hp := hpair hx hy hxy
  rw [Dynamics.isLiYorkePair_iff_sub_zero] at hp
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hK_compact : IsCompact ((fun z : 𝕜 ↦ z • (x - y)) '' Metric.sphere (0 : 𝕜) 1) :=
    (isCompact_sphere (0 : 𝕜) 1).image (continuous_id.smul continuous_const)
  have h0_notMem : (0 : X) ∉ (fun z : 𝕜 ↦ z • (x - y)) '' Metric.sphere (0 : 𝕜) 1 := by
    rintro ⟨z, hz_sph, hz_eq⟩
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_sph
    exact hz ((smul_eq_zero.mp hz_eq).resolve_left hz0)
  have hV_nhds : ((fun z : 𝕜 ↦ z • (x - y)) '' Metric.sphere (0 : 𝕜) 1)ᶜ ∈ 𝓝 (0 : X) :=
    hK_compact.isClosed.isOpen_compl.mem_nhds h0_notMem
  obtain ⟨n, _, hnV⟩ := hp.1 _ hV_nhds
  rw [map_zero, sub_zero, smul_id_pow_apply] at hnV
  apply hnV
  exact ⟨c ^ n, by simp [hc], rfl⟩

/-- A unimodular scalar multiple `c • 1` (`‖c‖ = 1`) is not topologically transitive on any
nontrivial `T1` locally convex space whose topology is generated by a seminorm family `p`. -/
theorem not_isTopologicallyTransitive_smul_id_of_norm_eq_one {𝕜 X ι : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T1Space X] [ContinuousConstSMul 𝕜 X]
    [Nontrivial X] {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) {c : 𝕜} (hc : ‖c‖ = 1) :
    ¬ Dynamics.IsTopologicallyTransitive (⇑(c • ContinuousLinearMap.id 𝕜 X)) := by
  intro htrans
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : X)
  obtain ⟨α, hα⟩ := hp.separating_of_T1 u₀ hu₀
  have hα_pos : 0 < p α u₀ := lt_of_le_of_ne (apply_nonneg (p α) u₀) (Ne.symm hα)
  let U : Set X := (p α).ball 0 (p α u₀ / 2)
  let V : Set X := {z : X | p α u₀ < p α z}
  have hU_open : IsOpen U := by
    have hpre : U = ⇑(p α) ⁻¹' Set.Iio (p α u₀ / 2) := by ext z; simp [U]
    rw [hpre]
    exact (hp.continuous_seminorm α).isOpen_preimage _ isOpen_Iio
  have hV_open : IsOpen V := (hp.continuous_seminorm α).isOpen_preimage _ isOpen_Ioi
  have hU_ne : U.Nonempty := ⟨0, by simp [U]; linarith⟩
  obtain ⟨s, hs⟩ := NormedField.exists_lt_norm 𝕜 1
  have hV_ne : V.Nonempty := ⟨s • u₀, by
    change p α u₀ < p α (s • u₀)
    rw [map_smul_eq_mul]
    exact lt_mul_of_one_lt_left hα_pos hs⟩
  rw [Dynamics.isTopologicallyTransitive_clm_iff] at htrans
  obtain ⟨n, y, ⟨x, hxU, rfl⟩, hyV⟩ := htrans U V hU_open hU_ne hV_open hV_ne
  change p α u₀ < p α (((c • ContinuousLinearMap.id 𝕜 X) ^ n) x) at hyV
  rw [smul_id_pow_apply, map_smul_eq_mul, norm_pow, hc, one_pow, one_mul] at hyV
  have hxU' : p α x < p α u₀ / 2 := by simpa [U, Seminorm.mem_ball_zero] using hxU
  linarith

end LiYorkeAndWeakTransLY

/-! ### Section 2: Examples 47 and 48 on $s(\mathbb{Z})$ (L2256–2314) -/

section RapidlyDecreasingStepShiftExamples

attribute [local instance] KotheSeqSpace.isFrechetSequenceSpace

/-- Step weight sequence $w : \mathbb{Z} \to \mathbb{K}$ given by $w_j = a$ for $j \ge 0$ and
$w_j = a^{-1}$ for $j < 0$. -/
def stepWeight {𝕜 : Type*} [RCLike 𝕜] (a : ℝ) (j : ℤ) : 𝕜 :=
  if 0 ≤ j then algebraMap ℝ 𝕜 a else algebraMap ℝ 𝕜 a⁻¹

lemma stepWeight_of_nonneg {𝕜 : Type*} [RCLike 𝕜] (a : ℝ) {j : ℤ} (hj : 0 ≤ j) :
    stepWeight (𝕜 := 𝕜) a j = algebraMap ℝ 𝕜 a := by
  simp [stepWeight, ite_eq_left hj]

lemma stepWeight_of_neg {𝕜 : Type*} [RCLike 𝕜] (a : ℝ) {j : ℤ} (hj : j < 0) :
    stepWeight (𝕜 := 𝕜) a j = algebraMap ℝ 𝕜 a⁻¹ := by
  simp [stepWeight, ite_eq_right (not_le.mpr hj)]

lemma stepWeight_ne_zero {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : a ≠ 0) (j : ℤ) :
    stepWeight (𝕜 := 𝕜) a j ≠ 0 := by
  by_cases hj : 0 ≤ j
  · rw [stepWeight_of_nonneg a hj]
    exact RCLike.ofReal_ne_zero.mpr ha
  · rw [stepWeight_of_neg a (lt_of_not_ge hj)]
    exact RCLike.ofReal_ne_zero.mpr (inv_ne_zero ha)

lemma stepWeight_norm_of_nonneg {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a) {j : ℤ}
    (hj : 0 ≤ j) : ‖stepWeight (𝕜 := 𝕜) a j‖ = a := by
  rw [stepWeight_of_nonneg a hj, RCLike.norm_ofReal, abs_of_pos ha]

lemma stepWeight_norm_of_neg {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a) {j : ℤ}
    (hj : j < 0) : ‖stepWeight (𝕜 := 𝕜) a j‖ = a⁻¹ := by
  rw [stepWeight_of_neg a hj, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr ha)]

lemma fwDefined_rapidlyDecreasing_stepWeight {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a) :
    KotheSeqSpace.FwDefined KotheSeqSpace.rapidlyDecreasingMatrix (stepWeight (𝕜 := 𝕜) a) :=
  fwDefined_rapidlyDecreasing_of_bdd (stepWeight_ne_zero ha.ne')
    (le_max_of_le_left ha.le : 0 ≤ max a a⁻¹) fun j ↦ by
    by_cases hj : 0 ≤ j
    · rw [stepWeight_norm_of_nonneg ha hj]; exact le_max_left _ _
    · rw [stepWeight_norm_of_neg ha (lt_of_not_ge hj)]; exact le_max_right _ _

lemma fwInvertible_rapidlyDecreasing_stepWeight {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a) :
    KotheSeqSpace.FwInvertible KotheSeqSpace.rapidlyDecreasingMatrix (stepWeight (𝕜 := 𝕜) a) :=
  fwInvertible_rapidlyDecreasing_of_pos_lower (stepWeight_ne_zero ha.ne')
    (lt_min ha (inv_pos.mpr ha)) fun j ↦ by
      by_cases hj : 0 ≤ j
      · rw [stepWeight_norm_of_nonneg ha hj]; exact min_le_left _ _
      · rw [stepWeight_norm_of_neg ha (lt_of_not_ge hj)]; exact min_le_right _ _

/-- The invertible bilateral weighted forward shift $F_w$ for `stepWeight a` on
$s(\mathbb{Z}) = \lambda_1(\mathrm{rapidlyDecreasingMatrix}, \mathbb{Z})$. -/
noncomputable def stepShiftCLE {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a) :
    KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 ≃L[𝕜]
      KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 :=
  KotheSeqSpace.biWeightedForwardShiftCLE (stepWeight a) (stepWeight_ne_zero ha.ne')
    (fwDefined_rapidlyDecreasing_stepWeight ha) (fwInvertible_rapidlyDecreasing_stepWeight ha)

private lemma stepShiftCLE_pow_apply {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a) (n : ℕ)
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) (j : ℤ) :
    ((stepShiftCLE (𝕜 := 𝕜) ha ^ n) x) j =
      (∏ i ∈ Finset.range n, stepWeight (𝕜 := 𝕜) a (j - (n : ℤ) + (i : ℤ))) *
        x (j - (n : ℤ)) := by
  rw [coe_cle_pow_eq_clm_pow']
  exact KotheSeqSpace.biWeightedForwardShiftCLM_pow_apply (stepWeight a)
    (fwDefined_rapidlyDecreasing_stepWeight ha) n x j

private lemma stepShiftCLE_symm_pow_apply {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a) (n : ℕ)
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) (j : ℤ) :
    (((stepShiftCLE (𝕜 := 𝕜) ha).symm ^ n) x) j =
      (∏ i ∈ Finset.range n, (stepWeight (𝕜 := 𝕜) a (j + (i : ℤ)))⁻¹) * x (j + (n : ℤ)) := by
  rw [coe_cle_symm_pow_eq_clm_pow']
  exact KotheSeqSpace.biWeightedForwardShiftCLE_symm_pow_apply (stepWeight a)
    (stepWeight_ne_zero ha.ne') (fwDefined_rapidlyDecreasing_stepWeight ha)
    (fwInvertible_rapidlyDecreasing_stepWeight ha) n x j

/-- Subspace $M = \{x \in s(\mathbb{Z}) : x_j = 0 \text{ for all } j < 0\}$ of sequences in
$s(\mathbb{Z})$ vanishing on negative coordinates. -/
def nonnegCoordsSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 (KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) where
  carrier := {x | ∀ j : ℤ, j < 0 → x j = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  smul_mem' c x hx j hj := by simp [hx j hj]

/-- Subspace $N = \{x \in s(\mathbb{Z}) : x_j = 0 \text{ for all } j \ge 0\}$ of sequences in
$s(\mathbb{Z})$ vanishing on nonnegative coordinates. -/
def negCoordsSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 (KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) where
  carrier := {x | ∀ j : ℤ, 0 ≤ j → x j = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  smul_mem' c x hx j hj := by simp [hx j hj]

private lemma seminorm_rapidlyDecreasing_one_eq_tsum {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
    KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k x =
      ∑' j : ℤ, ‖x j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k := by
  rw [KotheSeqSpace.seminorm_eq_tsum le_rfl]
  norm_num

private noncomputable def projNonnegCLM (𝕜 : Type*) [RCLike 𝕜] :
    KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →L[𝕜]
      nonnegCoordsSubmodule 𝕜 :=
  let g := KotheSeqSpace.restrict (𝕜 := 𝕜) (A := KotheSeqSpace.rapidlyDecreasingMatrix)
    (p := 1) {j : ℤ | 0 ≤ j}
  { toLinearMap :=
      { toFun := fun x ↦ ⟨g x, fun j hj ↦ by
          dsimp [g]; rw [KotheSeqSpace.restrict_apply]; simp [not_le.mpr hj]⟩
        map_add' := fun x y ↦ Subtype.ext (g.map_add x y)
        map_smul' := fun c x ↦ Subtype.ext (g.map_smul c x) }
    cont := g.continuous.subtype_mk _ }

private noncomputable def projNegCLM (𝕜 : Type*) [RCLike 𝕜] :
    KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →L[𝕜]
      negCoordsSubmodule 𝕜 :=
  let g := KotheSeqSpace.restrict (𝕜 := 𝕜) (A := KotheSeqSpace.rapidlyDecreasingMatrix)
    (p := 1) {j : ℤ | j < 0}
  { toLinearMap :=
      { toFun := fun x ↦ ⟨g x, fun j hj ↦ by
          dsimp [g]; rw [KotheSeqSpace.restrict_apply]; simp [not_lt.mpr hj]⟩
        map_add' := fun x y ↦ Subtype.ext (g.map_add x y)
        map_smul' := fun c x ↦ Subtype.ext (g.map_smul c x) }
    cont := g.continuous.subtype_mk _ }

private lemma projNonnegCLM_apply_coord {𝕜 : Type*} [RCLike 𝕜]
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) (j : ℤ) :
    ((projNonnegCLM 𝕜 x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1)) j =
      if 0 ≤ j then x j else 0 := by
  change KotheSeqSpace.restrict _ x j = _
  rw [KotheSeqSpace.restrict_apply]
  simp

private lemma projNegCLM_apply_coord {𝕜 : Type*} [RCLike 𝕜]
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) (j : ℤ) :
    ((projNegCLM 𝕜 x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1)) j =
      if j < 0 then x j else 0 := by
  change KotheSeqSpace.restrict _ x j = _
  rw [KotheSeqSpace.restrict_apply]
  simp

private lemma projNonneg_add_projNeg {𝕜 : Type*} [RCLike 𝕜]
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
    (projNonnegCLM 𝕜 x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) +
      (projNegCLM 𝕜 x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) = x := by
  refine KotheSeqSpace.ext_of_forall fun j ↦ ?_
  change (projNonnegCLM 𝕜 x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) j +
      (projNegCLM 𝕜 x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) j = x j
  rw [projNonnegCLM_apply_coord, projNegCLM_apply_coord]
  by_cases hj : 0 ≤ j
  · simp [hj, not_lt.mpr hj]
  · simp [hj, lt_of_not_ge hj]

private lemma nonneg_neg_isTopDirectSum2 (𝕜 : Type*) [RCLike 𝕜] :
    IsTopDirectSum2 (nonnegCoordsSubmodule 𝕜) (negCoordsSubmodule 𝕜) := by
  refine IsTopDirectSum2.of_projections (projNonnegCLM 𝕜) (projNegCLM 𝕜)
    (fun x ↦ projNonneg_add_projNeg x)
    (fun y ↦ Subtype.ext (KotheSeqSpace.ext_of_forall fun j ↦ by
      rw [projNonnegCLM_apply_coord]
      by_cases hj : 0 ≤ j
      · simp [hj]
      · simp [hj, (y.2 j (lt_of_not_ge hj)).symm]))
    (fun z ↦ Subtype.ext (KotheSeqSpace.ext_of_forall fun j ↦ by
      rw [projNegCLM_apply_coord]
      by_cases hj : j < 0
      · simp [hj]
      · simp [hj, (z.2 j (not_lt.mp hj)).symm]))
    (fun y ↦ Subtype.ext (KotheSeqSpace.ext_of_forall fun j ↦ by
      rw [projNegCLM_apply_coord]
      by_cases hj : j < 0
      · simp [hj, y.2 j hj]
      · simp [hj]))
    (fun z ↦ Subtype.ext (KotheSeqSpace.ext_of_forall fun j ↦ by
      rw [projNonnegCLM_apply_coord]
      by_cases hj : 0 ≤ j
      · simp [hj, z.2 j hj]
      · simp [hj]))

private lemma summable_rapidlyDecreasing_one {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :
    Summable fun j : ℤ ↦ ‖x j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k := by
  have h := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp x.mem k
  simpa only [Real.rpow_one] using h

private lemma seminorm_stepShiftCLE_pow_nonneg_eq {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a)
    (k n : ℕ) (y : nonnegCoordsSubmodule 𝕜) :
    KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
        ((stepShiftCLE (𝕜 := 𝕜) ha ^ n) y.1) =
      a ^ n * ∑' j : ℤ, (if 0 ≤ j then
        ‖y.1 j‖ * KotheSeqSpace.rapidlyDecreasingMatrix (j + (n : ℤ)) k else 0) := by
  rw [seminorm_rapidlyDecreasing_one_eq_tsum, ← (Equiv.addRight (n : ℤ)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  change ‖((stepShiftCLE (𝕜 := 𝕜) ha ^ n) y.1) (j + (n : ℤ))‖ *
      KotheSeqSpace.rapidlyDecreasingMatrix (j + (n : ℤ)) k = _
  rw [stepShiftCLE_pow_apply, add_sub_cancel_right]
  by_cases hj : 0 ≤ j
  · have hprod : ‖∏ i ∈ Finset.range n, stepWeight (𝕜 := 𝕜) a (j + (i : ℤ))‖ = a ^ n := by
      rw [norm_prod]
      calc ∏ i ∈ Finset.range n, ‖stepWeight (𝕜 := 𝕜) a (j + (i : ℤ))‖
          = ∏ _i ∈ Finset.range n, a := Finset.prod_congr rfl fun i _ ↦
              stepWeight_norm_of_nonneg ha (by omega)
        _ = a ^ n := by simp
    simp only [hj, ↓reduceIte, norm_mul, hprod]; ring
  · simp [hj, y.2 j (lt_of_not_ge hj)]

private lemma seminorm_stepShiftCLE_symm_pow_neg_eq {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a)
    (k n : ℕ) (z : negCoordsSubmodule 𝕜) :
    KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
        (((stepShiftCLE (𝕜 := 𝕜) ha).symm ^ n) z.1) =
      a ^ n * ∑' j : ℤ, (if j < 0 then
        ‖z.1 j‖ * KotheSeqSpace.rapidlyDecreasingMatrix (j - (n : ℤ)) k else 0) := by
  rw [seminorm_rapidlyDecreasing_one_eq_tsum, ← (Equiv.subRight (n : ℤ)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  change ‖(((stepShiftCLE (𝕜 := 𝕜) ha).symm ^ n) z.1) (j - (n : ℤ))‖ *
      KotheSeqSpace.rapidlyDecreasingMatrix (j - (n : ℤ)) k = _
  rw [stepShiftCLE_symm_pow_apply, sub_add_cancel]
  by_cases hj : j < 0
  · have hprod : ‖∏ i ∈ Finset.range n, (stepWeight (𝕜 := 𝕜) a (j - (n : ℤ) + (i : ℤ)))⁻¹‖ =
        a ^ n := by
      rw [norm_prod]
      calc ∏ i ∈ Finset.range n, ‖(stepWeight (𝕜 := 𝕜) a (j - (n : ℤ) + (i : ℤ)))⁻¹‖
          = ∏ _i ∈ Finset.range n, a := Finset.prod_congr rfl fun i hi ↦ by
              have hi_lt : i < n := Finset.mem_range.mp hi
              rw [norm_inv, stepWeight_norm_of_neg ha (by omega), inv_inv]
        _ = a ^ n := by simp
    simp only [hj, ↓reduceIte, norm_mul, hprod]; ring
  · simp [hj, z.2 j (not_lt.mp hj)]

private lemma summable_shift_nonneg {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a) (k n : ℕ)
    (y : nonnegCoordsSubmodule 𝕜) :
    Summable fun j : ℤ ↦ if 0 ≤ j then
      ‖y.1 j‖ * KotheSeqSpace.rapidlyDecreasingMatrix (j + (n : ℤ)) k else 0 := by
  have h1 := summable_rapidlyDecreasing_one k ((stepShiftCLE (𝕜 := 𝕜) ha ^ n) y.1)
  have h2 := (Equiv.addRight (n : ℤ)).summable_iff.mpr h1
  have ha_ne : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
  refine (h2.mul_left (a ^ n)⁻¹).congr fun j ↦ ?_
  change (a ^ n)⁻¹ * (‖((stepShiftCLE (𝕜 := 𝕜) ha ^ n) y.1) (j + (n : ℤ))‖ *
      KotheSeqSpace.rapidlyDecreasingMatrix (j + (n : ℤ)) k) = _
  rw [stepShiftCLE_pow_apply, add_sub_cancel_right]
  by_cases hj : 0 ≤ j
  · have hprod : ‖∏ i ∈ Finset.range n, stepWeight (𝕜 := 𝕜) a (j + (i : ℤ))‖ = a ^ n := by
      rw [norm_prod]
      calc ∏ i ∈ Finset.range n, ‖stepWeight (𝕜 := 𝕜) a (j + (i : ℤ))‖
          = ∏ _i ∈ Finset.range n, a := Finset.prod_congr rfl fun i _ ↦
              stepWeight_norm_of_nonneg ha (by omega)
        _ = a ^ n := by simp
    simp only [hj, ↓reduceIte, norm_mul, hprod]; field_simp [ha_ne]
  · simp [hj, y.2 j (lt_of_not_ge hj)]

private lemma summable_shift_neg {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a) (k n : ℕ)
    (z : negCoordsSubmodule 𝕜) :
    Summable fun j : ℤ ↦ if j < 0 then
      ‖z.1 j‖ * KotheSeqSpace.rapidlyDecreasingMatrix (j - (n : ℤ)) k else 0 := by
  have h1 := summable_rapidlyDecreasing_one k (((stepShiftCLE (𝕜 := 𝕜) ha).symm ^ n) z.1)
  have h2 := (Equiv.subRight (n : ℤ)).summable_iff.mpr h1
  have ha_ne : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
  refine (h2.mul_left (a ^ n)⁻¹).congr fun j ↦ ?_
  change (a ^ n)⁻¹ * (‖(((stepShiftCLE (𝕜 := 𝕜) ha).symm ^ n) z.1) (j - (n : ℤ))‖ *
      KotheSeqSpace.rapidlyDecreasingMatrix (j - (n : ℤ)) k) = _
  rw [stepShiftCLE_symm_pow_apply, sub_add_cancel]
  by_cases hj : j < 0
  · have hprod : ‖∏ i ∈ Finset.range n, (stepWeight (𝕜 := 𝕜) a (j - (n : ℤ) + (i : ℤ)))⁻¹‖ =
        a ^ n := by
      rw [norm_prod]
      calc ∏ i ∈ Finset.range n, ‖(stepWeight (𝕜 := 𝕜) a (j - (n : ℤ) + (i : ℤ)))⁻¹‖
          = ∏ _i ∈ Finset.range n, a := Finset.prod_congr rfl fun i hi ↦ by
              have hi_lt : i < n := Finset.mem_range.mp hi
              rw [norm_inv, stepWeight_norm_of_neg ha (by omega), inv_inv]
        _ = a ^ n := by simp
    simp only [hj, ↓reduceIte, norm_mul, hprod]; field_simp [ha_ne]
  · simp [hj, z.2 j (not_lt.mp hj)]

private lemma seminorm_stepShiftCLE_pow_nonneg_ge {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a)
    (k n : ℕ) (y : nonnegCoordsSubmodule 𝕜) :
    a ^ n * KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k y.1 ≤
      KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
        ((stepShiftCLE (𝕜 := 𝕜) ha ^ n) y.1) := by
  rw [seminorm_stepShiftCLE_pow_nonneg_eq ha k n y, seminorm_rapidlyDecreasing_one_eq_tsum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha.le n)
  refine (summable_rapidlyDecreasing_one k y.1).tsum_le_tsum (fun j ↦ ?_)
    (summable_shift_nonneg ha k n y)
  by_cases hj : 0 ≤ j
  · simp only [hj, ↓reduceIte, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ (k + 1)) (norm_nonneg _)
    have hj_abs : |(j : ℝ)| ≤ |((j + (n : ℤ) : ℤ) : ℝ)| := by
      have h1 : (0 : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (0 : ℝ) ≤ ((j + (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ j + n)
      rw [abs_of_nonneg h1, abs_of_nonneg h2]; push_cast; linarith [show (0 : ℝ) ≤ n by positivity]
    linarith
  · simp [hj, y.2 j (lt_of_not_ge hj)]

private lemma seminorm_stepShiftCLE_symm_pow_neg_ge {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a)
    (k n : ℕ) (z : negCoordsSubmodule 𝕜) :
    a ^ n * KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k z.1 ≤
      KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
        (((stepShiftCLE (𝕜 := 𝕜) ha).symm ^ n) z.1) := by
  rw [seminorm_stepShiftCLE_symm_pow_neg_eq ha k n z, seminorm_rapidlyDecreasing_one_eq_tsum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha.le n)
  refine (summable_rapidlyDecreasing_one k z.1).tsum_le_tsum (fun j ↦ ?_)
    (summable_shift_neg ha k n z)
  by_cases hj : j < 0
  · simp only [hj, ↓reduceIte, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ (k + 1)) (norm_nonneg _)
    have hj_abs : |(j : ℝ)| ≤ |((j - (n : ℤ) : ℤ) : ℝ)| := by
      have h1 : (j : ℝ) < 0 := by exact_mod_cast hj
      have h2 : ((j - (n : ℤ) : ℤ) : ℝ) < 0 := by exact_mod_cast (by omega : j - (n : ℤ) < 0)
      rw [abs_of_neg h1, abs_of_neg h2]; push_cast; linarith [show (0 : ℝ) ≤ n by positivity]
    linarith
  · simp [hj, z.2 j (not_lt.mp hj)]

private lemma stepShiftCLE_nonneg_invariant {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a)
    (y : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1)
    (hy : y ∈ nonnegCoordsSubmodule 𝕜) :
    stepShiftCLE (𝕜 := 𝕜) ha y ∈ nonnegCoordsSubmodule 𝕜 := fun j hj ↦ by
  change KotheSeqSpace.biWeightedForwardShiftCLE (stepWeight a) _ _ _ y j = 0
  rw [KotheSeqSpace.biWeightedForwardShiftCLE_apply, hy (j - 1) (by omega), mul_zero]

private lemma stepShiftCLE_symm_neg_invariant {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 < a)
    (z : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1)
    (hz : z ∈ negCoordsSubmodule 𝕜) :
    (stepShiftCLE (𝕜 := 𝕜) ha).symm z ∈ negCoordsSubmodule 𝕜 := fun j hj ↦ by
  change (KotheSeqSpace.biWeightedForwardShiftCLE (stepWeight a) _ _ _).symm z j = 0
  rw [KotheSeqSpace.biWeightedForwardShiftCLE_symm_apply, hz (j + 1) (by omega), mul_zero]

/-- For $a > 1$, the bilateral weighted forward shift `stepShiftCLE ha` on $s(\mathbb{Z})$ is
uniformly topologically expansive (`Dynamics.IsUniformlyExpansiveCLM`). -/
theorem stepShiftCLE_isUniformlyExpansiveCLM_of_one_lt {𝕜 : Type*} [RCLike 𝕜] {a : ℝ}
    (ha : 1 < a) :
    Dynamics.IsUniformlyExpansiveCLM (stepShiftCLE (𝕜 := 𝕜) (lt_trans zero_lt_one ha)) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  let T := stepShiftCLE (𝕜 := 𝕜) ha0
  let p := KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1
  have hp : WithSeminorms p := KotheSeqSpace.withSeminorms 𝕜 _ 1
  have hdir : Dynamics.IsDirectedSeminormFamily p :=
    KotheSeqSpace.isDirectedSeminormFamily
  rw [hp.isUniformlyExpansiveCLM_iff hdir]
  intro k
  let A_k : Set (KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :=
    {x ∈ (p k).unitSphere | 1 / 2 ≤ p k (projNonnegCLM 𝕜 x : KotheSeqSpace _ _ _)}
  let B_k : Set (KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :=
    {x ∈ (p k).unitSphere | 1 / 2 ≤ p k (projNegCLM 𝕜 x : KotheSeqSpace _ _ _)}
  have hcov : (p k).unitSphere = A_k ∪ B_k := by
    ext x
    simp only [A_k, B_k, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_contra! hboth
    have hsum := projNonneg_add_projNeg x
    have htri : p k x ≤ p k (projNonnegCLM 𝕜 x : KotheSeqSpace _ _ _) +
        p k (projNegCLM 𝕜 x : KotheSeqSpace _ _ _) := by
      conv_lhs => rw [← hsum]
      exact map_add_le_add (p k) _ _
    have hx1 : p k x = 1 := Seminorm.mem_unitSphere_iff.mp hx
    linarith [hboth.1 hx, hboth.2 hx]
  refine ⟨k, A_k, B_k, hcov, fun M ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (((tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop M)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
    have hdisj : p k ((T ^ n) (projNonnegCLM 𝕜 x : KotheSeqSpace _ _ _)) ≤ p k ((T ^ n) x) := by
      dsimp [p]
      rw [seminorm_rapidlyDecreasing_one_eq_tsum, seminorm_rapidlyDecreasing_one_eq_tsum]
      refine (summable_rapidlyDecreasing_one k _).tsum_le_tsum
        (fun j ↦ ?_) (summable_rapidlyDecreasing_one k _)
      rw [stepShiftCLE_pow_apply, stepShiftCLE_pow_apply, projNonnegCLM_apply_coord]
      by_cases hj : 0 ≤ j - (n : ℤ)
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj, mul_zero, norm_zero, zero_mul]
        exact mul_nonneg (norm_nonneg _)
          ((KotheSeqSpace.isKotheMatrix_rapidlyDecreasing).nonneg j k)
    have hge := seminorm_stepShiftCLE_pow_nonneg_ge ha0 k n (projNonnegCLM 𝕜 x)
    have hhalf : a ^ n * (1 / 2) ≤ a ^ n * p k (projNonnegCLM 𝕜 x : KotheSeqSpace _ _ _) :=
      mul_le_mul_of_nonneg_left hx.2 (pow_nonneg ha0.le n)
    have hN' : M ≤ 1 / 2 * a ^ n := hN n hn
    linarith
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (((tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop M)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
    have hdisj : p k ((T.symm ^ n) (projNegCLM 𝕜 x : KotheSeqSpace _ _ _)) ≤
        p k ((T.symm ^ n) x) := by
      dsimp [p]
      rw [seminorm_rapidlyDecreasing_one_eq_tsum, seminorm_rapidlyDecreasing_one_eq_tsum]
      refine (summable_rapidlyDecreasing_one k _).tsum_le_tsum
        (fun j ↦ ?_) (summable_rapidlyDecreasing_one k _)
      rw [stepShiftCLE_symm_pow_apply, stepShiftCLE_symm_pow_apply, projNegCLM_apply_coord]
      by_cases hj : j + (n : ℤ) < 0
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj, mul_zero, norm_zero, zero_mul]
        exact mul_nonneg (norm_nonneg _)
          ((KotheSeqSpace.isKotheMatrix_rapidlyDecreasing).nonneg j k)
    have hge := seminorm_stepShiftCLE_symm_pow_neg_ge ha0 k n (projNegCLM 𝕜 x)
    have hhalf : a ^ n * (1 / 2) ≤ a ^ n * p k (projNegCLM 𝕜 x : KotheSeqSpace _ _ _) :=
      mul_le_mul_of_nonneg_left hx.2 (pow_nonneg ha0.le n)
    have hN' : M ≤ 1 / 2 * a ^ n := hN n hn
    linarith

/-- For $a > 1$, every seminorm index $k \in \mathbb{N}$, and every nonzero sequence
$x \in s(\mathbb{Z})$, the forward iterates $\|F_w^n x\|_k$ of `stepShiftCLE` diverge to $+\infty$
as $n \to \infty$. -/
theorem stepShiftCLE_pow_tendsto_atTop_of_one_lt {𝕜 : Type*} [RCLike 𝕜] {a : ℝ}
    (ha : 1 < a) {x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1} (hx : x ≠ 0)
    (k : ℕ) :
    Tendsto (fun n : ℕ ↦ KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
      ((stepShiftCLE (𝕜 := 𝕜) (lt_trans zero_lt_one ha) ^ n) x)) atTop atTop := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hx_coord : ∃ j₀ : ℤ, x j₀ ≠ 0 := by
    by_contra! h0
    exact hx (KotheSeqSpace.ext_of_forall h0)
  obtain ⟨j₀, hj₀⟩ := hx_coord
  have hx_pos : 0 < ‖x j₀‖ := norm_pos_iff.mpr hj₀
  have hlower : ∀ᶠ n : ℕ in atTop,
      a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs * ‖x j₀‖ ≤
        KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
          ((stepShiftCLE (𝕜 := 𝕜) ha0 ^ n) x) := by
    refine Filter.eventually_atTop.mpr ⟨j₀.natAbs, fun n hn ↦ ?_⟩
    have hge_term : ‖((stepShiftCLE (𝕜 := 𝕜) ha0 ^ n) x) (j₀ + (n : ℤ))‖ *
        KotheSeqSpace.rapidlyDecreasingMatrix (j₀ + (n : ℤ)) k ≤
        KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
          ((stepShiftCLE (𝕜 := 𝕜) ha0 ^ n) x) := by
      rw [seminorm_rapidlyDecreasing_one_eq_tsum]
      exact (summable_rapidlyDecreasing_one k _).le_tsum (j₀ + (n : ℤ)) fun j _ ↦
        mul_nonneg (norm_nonneg _) ((KotheSeqSpace.isKotheMatrix_rapidlyDecreasing).nonneg j k)
    rw [stepShiftCLE_pow_apply, add_sub_cancel_right] at hge_term
    have hprod_ge : a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs ≤
        ‖∏ i ∈ Finset.range n, stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))‖ := by
      rw [norm_prod]
      let Sneg := Finset.filter (fun i : ℕ ↦ j₀ + (i : ℤ) < 0) (Finset.range n)
      let Snon := Finset.filter (fun i : ℕ ↦ ¬ (j₀ + (i : ℤ) < 0)) (Finset.range n)
      have hcard_neg : Sneg.card ≤ j₀.natAbs := by
        have hsub : Sneg ⊆ Finset.range j₀.natAbs := fun i hi ↦ by
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]
          omega
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range j₀.natAbs)
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) (fun i ↦ j₀ + (i : ℤ) < 0)]
      have h1 : ∏ i ∈ Sneg, ‖stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))‖ = a⁻¹ ^ Sneg.card := by
        calc ∏ i ∈ Sneg, ‖stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))‖
            = ∏ _i ∈ Sneg, a⁻¹ := Finset.prod_congr rfl fun i hi ↦
                stepWeight_norm_of_neg ha0 (Finset.mem_filter.mp hi).2
          _ = a⁻¹ ^ Sneg.card := by simp
      have h2 : ∏ i ∈ Snon, ‖stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))‖ = a ^ Snon.card := by
        calc ∏ i ∈ Snon, ‖stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))‖
            = ∏ _i ∈ Snon, a := Finset.prod_congr rfl fun i hi ↦
                stepWeight_norm_of_nonneg ha0 (not_lt.mp (Finset.mem_filter.mp hi).2)
          _ = a ^ Snon.card := by simp
      have hcard_eq : Sneg.card + Snon.card = n := by
        simpa [Sneg, Snon] using Finset.card_filter_add_card_filter_not (s := Finset.range n)
          (p := fun i : ℕ ↦ j₀ + (i : ℤ) < 0)
      have ha_inv_le : a⁻¹ ^ j₀.natAbs ≤ a⁻¹ ^ Sneg.card :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ha.le) hcard_neg
      have ha_pow_ge : a ^ (n - j₀.natAbs) ≤ a ^ Snon.card :=
        pow_le_pow_right₀ ha.le (by omega)
      change a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs ≤
        (∏ i ∈ Sneg, ‖stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))‖) *
          (∏ i ∈ Snon, ‖stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))‖)
      rw [h1, h2]
      calc a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs
          ≤ a ^ Snon.card * a⁻¹ ^ Sneg.card := mul_le_mul ha_pow_ge ha_inv_le
            (by positivity) (by positivity)
        _ = a⁻¹ ^ Sneg.card * a ^ Snon.card := mul_comm _ _
    have hmat_ge : 1 ≤ KotheSeqSpace.rapidlyDecreasingMatrix (j₀ + (n : ℤ)) k := by
      simp only [KotheSeqSpace.rapidlyDecreasingMatrix_apply]
      have hbase : (1 : ℝ) ≤ |(j₀ + (n : ℤ) : ℝ)| + 1 := by
        linarith [abs_nonneg (j₀ + (n : ℤ) : ℝ)]
      exact one_le_pow₀ (by push_cast at hbase ⊢; exact hbase)
    calc a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs * ‖x j₀‖
        ≤ ‖∏ i ∈ Finset.range n, stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))‖ * ‖x j₀‖ * 1 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)
      _ ≤ ‖∏ i ∈ Finset.range n, stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))‖ * ‖x j₀‖ *
            KotheSeqSpace.rapidlyDecreasingMatrix (j₀ + (n : ℤ)) k :=
          mul_le_mul_of_nonneg_left hmat_ge (by positivity)
      _ = ‖(∏ i ∈ Finset.range n, stepWeight (𝕜 := 𝕜) a (j₀ + (i : ℤ))) * x j₀‖ *
            KotheSeqSpace.rapidlyDecreasingMatrix (j₀ + (n : ℤ)) k := by
          rw [norm_mul]
      _ ≤ KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
            ((stepShiftCLE (𝕜 := 𝕜) ha0 ^ n) x) := hge_term
  have htend_rhs : Tendsto (fun n : ℕ ↦ a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs * ‖x j₀‖)
      atTop atTop := by
    have hsub_tend : Tendsto (fun n : ℕ ↦ a ^ (n - j₀.natAbs)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ha).comp (tendsto_sub_atTop_nat j₀.natAbs)
    have hpos_c : 0 < a⁻¹ ^ j₀.natAbs * ‖x j₀‖ := mul_pos (pow_pos (inv_pos.mpr ha0) _) hx_pos
    simpa only [mul_assoc] using hsub_tend.atTop_mul_const hpos_c
  exact tendsto_atTop_mono' atTop hlower htend_rhs

/-- For $a > 1$, every seminorm index $k \in \mathbb{N}$, and every nonzero sequence
$x \in s(\mathbb{Z})$, the backward iterates $\|F_w^{-n} x\|_k$ of `stepShiftCLE` diverge to
$+\infty$ as $n \to \infty$. -/
theorem stepShiftCLE_symm_pow_tendsto_atTop_of_one_lt {𝕜 : Type*} [RCLike 𝕜] {a : ℝ}
    (ha : 1 < a) {x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1} (hx : x ≠ 0)
    (k : ℕ) :
    Tendsto (fun n : ℕ ↦ KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
      (((stepShiftCLE (𝕜 := 𝕜) (lt_trans zero_lt_one ha)).symm ^ n) x)) atTop atTop := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  let T := stepShiftCLE (𝕜 := 𝕜) ha0
  have hx_coord : ∃ j₀ : ℤ, x j₀ ≠ 0 := by
    by_contra! h0
    exact hx (KotheSeqSpace.ext_of_forall h0)
  obtain ⟨j₀, hj₀⟩ := hx_coord
  have hx_pos : 0 < ‖x j₀‖ := norm_pos_iff.mpr hj₀
  have hlower : ∀ᶠ n : ℕ in atTop,
      a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs * ‖x j₀‖ ≤
        KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
          ((T.symm ^ n) x) := by
    refine Filter.eventually_atTop.mpr ⟨j₀.natAbs, fun n hn ↦ ?_⟩
    have hge_term : ‖((T.symm ^ n) x) (j₀ - (n : ℤ))‖ *
        KotheSeqSpace.rapidlyDecreasingMatrix (j₀ - (n : ℤ)) k ≤
        KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
          ((T.symm ^ n) x) := by
      rw [seminorm_rapidlyDecreasing_one_eq_tsum]
      exact (summable_rapidlyDecreasing_one k _).le_tsum (j₀ - (n : ℤ)) fun j _ ↦
        mul_nonneg (norm_nonneg _) ((KotheSeqSpace.isKotheMatrix_rapidlyDecreasing).nonneg j k)
    rw [stepShiftCLE_symm_pow_apply, sub_add_cancel] at hge_term
    have hprod_ge : a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs ≤
        ‖∏ i ∈ Finset.range n, (stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹‖ := by
      rw [norm_prod]
      let Spos := Finset.filter (fun i : ℕ ↦ 0 ≤ j₀ - (n : ℤ) + (i : ℤ)) (Finset.range n)
      let Sneg := Finset.filter (fun i : ℕ ↦ ¬ (0 ≤ j₀ - (n : ℤ) + (i : ℤ))) (Finset.range n)
      have hcard_pos : Spos.card ≤ j₀.natAbs := by
        have hsub : Spos ⊆ Finset.Ico (n - j₀.natAbs) n := fun i hi ↦ by
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_Ico]
          exact ⟨by omega, Finset.mem_range.mp hi.1⟩
        exact (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Ico]; omega)
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
        (fun i ↦ 0 ≤ j₀ - (n : ℤ) + (i : ℤ))]
      have h1 : ∏ i ∈ Spos, ‖(stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹‖ =
          a⁻¹ ^ Spos.card := by
        calc ∏ i ∈ Spos, ‖(stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹‖
            = ∏ _i ∈ Spos, a⁻¹ := Finset.prod_congr rfl fun i hi ↦ by
                rw [norm_inv, stepWeight_norm_of_nonneg ha0 (Finset.mem_filter.mp hi).2]
          _ = a⁻¹ ^ Spos.card := by simp
      have h2 : ∏ i ∈ Sneg, ‖(stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹‖ =
          a ^ Sneg.card := by
        calc ∏ i ∈ Sneg, ‖(stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹‖
            = ∏ _i ∈ Sneg, a := Finset.prod_congr rfl fun i hi ↦ by
                rw [norm_inv, stepWeight_norm_of_neg ha0 (not_le.mp (Finset.mem_filter.mp hi).2),
                  inv_inv]
          _ = a ^ Sneg.card := by simp
      have hcard_eq : Spos.card + Sneg.card = n := by
        simpa [Spos, Sneg] using Finset.card_filter_add_card_filter_not (s := Finset.range n)
          (p := fun i : ℕ ↦ 0 ≤ j₀ - (n : ℤ) + (i : ℤ))
      have ha_inv_le : a⁻¹ ^ j₀.natAbs ≤ a⁻¹ ^ Spos.card :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ha.le) hcard_pos
      have ha_pow_ge : a ^ (n - j₀.natAbs) ≤ a ^ Sneg.card :=
        pow_le_pow_right₀ ha.le (by omega)
      change a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs ≤
        (∏ i ∈ Spos, ‖(stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹‖) *
          (∏ i ∈ Sneg, ‖(stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹‖)
      rw [h1, h2]
      calc a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs
          ≤ a ^ Sneg.card * a⁻¹ ^ Spos.card := mul_le_mul ha_pow_ge ha_inv_le
            (by positivity) (by positivity)
        _ = a⁻¹ ^ Spos.card * a ^ Sneg.card := mul_comm _ _
    have hmat_ge : 1 ≤ KotheSeqSpace.rapidlyDecreasingMatrix (j₀ - (n : ℤ)) k := by
      simp only [KotheSeqSpace.rapidlyDecreasingMatrix_apply]
      have hbase : (1 : ℝ) ≤ |(j₀ - (n : ℤ) : ℝ)| + 1 := by
        linarith [abs_nonneg (j₀ - (n : ℤ) : ℝ)]
      exact one_le_pow₀ (by push_cast at hbase ⊢; exact hbase)
    calc a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs * ‖x j₀‖
        ≤ ‖∏ i ∈ Finset.range n, (stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹‖ *
            ‖x j₀‖ * 1 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)
      _ ≤ ‖∏ i ∈ Finset.range n, (stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹‖ *
            ‖x j₀‖ * KotheSeqSpace.rapidlyDecreasingMatrix (j₀ - (n : ℤ)) k :=
          mul_le_mul_of_nonneg_left hmat_ge (by positivity)
      _ = ‖(∏ i ∈ Finset.range n, (stepWeight (𝕜 := 𝕜) a (j₀ - (n : ℤ) + (i : ℤ)))⁻¹) *
            x j₀‖ * KotheSeqSpace.rapidlyDecreasingMatrix (j₀ - (n : ℤ)) k := by
          rw [norm_mul]
      _ ≤ KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 k
            ((T.symm ^ n) x) := hge_term
  have htend_rhs : Tendsto (fun n : ℕ ↦ a ^ (n - j₀.natAbs) * a⁻¹ ^ j₀.natAbs * ‖x j₀‖)
      atTop atTop := by
    have hsub_tend : Tendsto (fun n : ℕ ↦ a ^ (n - j₀.natAbs)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ha).comp (tendsto_sub_atTop_nat j₀.natAbs)
    have hpos_c : 0 < a⁻¹ ^ j₀.natAbs * ‖x j₀‖ := mul_pos (pow_pos (inv_pos.mpr ha0) _) hx_pos
    simpa only [mul_assoc] using hsub_tend.atTop_mul_const hpos_c
  exact tendsto_atTop_mono' atTop hlower htend_rhs

/-- For $a > 1$, the bilateral weighted forward shift `stepShiftCLE` is **not** generalized
hyperbolic on $s(\mathbb{Z})$. -/
theorem stepShiftCLE_not_isGenHyperbolic_of_one_lt {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 1 < a) :
    ¬ IsGenHyperbolic (stepShiftCLE (𝕜 := 𝕜) (lt_trans zero_lt_one ha) :
      KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →L[𝕜]
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  let T := stepShiftCLE (𝕜 := 𝕜) ha0
  rintro ⟨M, N, hgh⟩
  obtain ⟨hsum, _, _, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp hgh
  have hM_bot : M = ⊥ := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [Submodule.mem_bot] at hx; rw [hx]; exact M.zero_mem⟩
    rw [Submodule.mem_bot]
    by_contra hx0
    have hq := (KotheSeqSpace.withSeminorms 𝕜
      KotheSeqSpace.rapidlyDecreasingMatrix 1).continuous_seminorm 0
    obtain ⟨r, _, c, hc_pos, t, ht, hbound⟩ := hdec _ hq
    have htend := stepShiftCLE_pow_tendsto_atTop_of_one_lt ha hx0 0
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (c * r x)).exists
    have hbd : KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 0 ((T ^ n) x) ≤
        c * r x := by
      have ht_le : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      exact ((hbound n).1 ⟨x, hx⟩).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht_le hc_pos.le) (apply_nonneg r x))
    linarith
  have hN_bot : N = ⊥ := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [Submodule.mem_bot] at hx; rw [hx]; exact N.zero_mem⟩
    rw [Submodule.mem_bot]
    by_contra hx0
    have hq := (KotheSeqSpace.withSeminorms 𝕜
      KotheSeqSpace.rapidlyDecreasingMatrix 1).continuous_seminorm 0
    obtain ⟨r, _, c, hc_pos, t, ht, hbound⟩ := hdec _ hq
    have htend := stepShiftCLE_symm_pow_tendsto_atTop_of_one_lt ha hx0 0
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (c * r x)).exists
    have hbd : KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 0
        ((T.symm ^ n) x) ≤ c * r x := by
      have ht_le : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      exact ((hbound n).2 ⟨x, hx⟩).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht_le hc_pos.le) (apply_nonneg r x))
    linarith
  let e0 := KotheSeqSpace.single (𝕜 := 𝕜) (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1)
    (0 : ℤ) 1
  have he0_eq : e0 = 0 := by
    conv_lhs => rw [← hsum.pM_add_pN e0]
    have h1 : hsum.pM e0 = 0 := by rw [← Submodule.mem_bot 𝕜, ← hM_bot]; exact hsum.pM_mem e0
    have h2 : hsum.pN e0 = 0 := by rw [← Submodule.mem_bot 𝕜, ← hN_bot]; exact hsum.pN_mem e0
    rw [h1, h2, add_zero]
  have h01 := congrArg (fun z : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 ↦ z 0)
    he0_eq
  simp [e0] at h01

/-- For $a > 1$, the bilateral weighted forward shift `stepShiftCLE` is **not** hyperbolic on
$s(\mathbb{Z})$. -/
theorem stepShiftCLE_not_isHyperbolic_of_one_lt {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 1 < a) :
    ¬ IsHyperbolic (stepShiftCLE (𝕜 := 𝕜) (lt_trans zero_lt_one ha) :
      KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →L[𝕜]
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :=
  fun hhyp ↦ stepShiftCLE_not_isGenHyperbolic_of_one_lt ha hhyp.isGenHyperbolic

private lemma exists_bound_poly_mul_pow_of_lt_one (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ d * r ^ n ≤ M₀ := by
  have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * r ^ n) atTop (𝓝 0) := by
    have ht_shift := (tendsto_pow_const_mul_const_pow_of_lt_one d hr0 hr1).comp
      (tendsto_add_atTop_nat 1)
    have hconst := ht_shift.mul_const (r⁻¹)
    rw [zero_mul] at hconst
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      simp [zero_pow (by omega : n ≠ 0)]
    · refine hconst.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hr_pos.ne']
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht1.eventually (Iio_mem_nhds zero_lt_one))
  let M₀ := max 1 ((Finset.range (N + 1)).sup' ⟨0, by simp⟩
    fun n ↦ ((n : ℝ) + 1) ^ d * r ^ n)
  refine ⟨M₀, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact (Finset.le_sup' (s := Finset.range (N + 1)) (fun m ↦ ((m : ℝ) + 1) ^ d * r ^ m)
      (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · exact (hN n (by omega)).le.trans (le_max_left _ _)

/-- For $a \in (0, 1)$, the bilateral weighted forward shift `stepShiftCLE ha0` is generalized
hyperbolic on $s(\mathbb{Z})$. -/
theorem stepShiftCLE_isGenHyperbolic_of_lt_one {𝕜 : Type*} [RCLike 𝕜] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    IsGenHyperbolic (stepShiftCLE (𝕜 := 𝕜) ha0 :
      KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →L[𝕜]
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) := by
  let T := stepShiftCLE (𝕜 := 𝕜) ha0
  refine ⟨nonnegCoordsSubmodule 𝕜, negCoordsSubmodule 𝕜, ?_⟩
  rw [isGenHyperbolicSplitting_cle_iff]
  refine ⟨nonneg_neg_isTopDirectSum2 𝕜,
    fun y hy ↦ stepShiftCLE_nonneg_invariant ha0 y hy,
    fun z hz ↦ stepShiftCLE_symm_neg_invariant ha0 z hz,
    fun q hq ↦ ?_⟩
  let p := KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1
  have hp : WithSeminorms p := KotheSeqSpace.withSeminorms 𝕜 _ 1
  obtain ⟨s, C, _, hsq⟩ := Seminorm.bound_of_continuous hp q hq
  let C' : ℝ := max (C : ℝ) 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let k : ℕ := s.sup id
  have hs_le : s.sup p ≤ p k := Finset.sup_le fun i hi ↦
    KotheSeqSpace.monotone_seminorm (Finset.le_sup (f := id) hi)
  have hq_le : ∀ x : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1,
      q x ≤ C' * p k x := fun x ↦
    (hsq x).trans ((mul_le_mul_of_nonneg_left (hs_le x) (NNReal.coe_nonneg C)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _)))
  let t : ℝ := Real.sqrt a
  have ht_pos : 0 < t := Real.sqrt_pos.mpr ha0
  have ht_lt1 : t < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa only [one_pow] using ha1
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_bound_poly_mul_pow_of_lt_one (k + 1) ht_pos.le ht_lt1
  refine ⟨p k, hp.continuous_seminorm k, C' * M₀, mul_pos hC'_pos hM₀_pos,
    t, ⟨ht_pos, ht_lt1⟩, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
  · have h1 := hq_le ((T ^ n) y.1)
    have h2 : p k ((T ^ n) y.1) ≤ M₀ * t ^ n * p k y.1 := by
      dsimp [p]
      rw [seminorm_stepShiftCLE_pow_nonneg_eq ha0 k n y, seminorm_rapidlyDecreasing_one_eq_tsum]
      have ha_sq : a ^ n = t ^ n * t ^ n := by
        dsimp [t]; rw [← mul_pow, Real.mul_self_sqrt ha0.le]
      rw [ha_sq, mul_assoc (t ^ n) (t ^ n)]
      have htsum : ∑' j : ℤ, (if 0 ≤ j then ‖y.1 j‖ *
            KotheSeqSpace.rapidlyDecreasingMatrix (j + (n : ℤ)) k else 0) ≤
          ((n : ℝ) + 1) ^ (k + 1) * ∑' j : ℤ, ‖y.1 j‖ *
            KotheSeqSpace.rapidlyDecreasingMatrix j k := by
        rw [← tsum_mul_left]
        refine (summable_shift_nonneg ha0 k n y).tsum_le_tsum (fun j ↦ ?_)
          ((summable_rapidlyDecreasing_one k y.1).mul_left _)
        by_cases hj : 0 ≤ j
        · simp only [hj, ↓reduceIte, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
          have hj0 : (0 : ℝ) ≤ j := by exact_mod_cast hj
          have hn0 : (0 : ℝ) ≤ n := by positivity
          have hadd_le : |((j + (n : ℤ) : ℤ) : ℝ)| + 1 ≤ ((n : ℝ) + 1) * (|(j : ℝ)| + 1) := by
            have hnn : (0 : ℝ) ≤ (j : ℝ) + (n : ℝ) := by linarith
            rw [abs_of_nonneg hj0]; push_cast; rw [abs_of_nonneg hnn]; nlinarith
          have hpow_le : (|((j + (n : ℤ) : ℤ) : ℝ)| + 1) ^ (k + 1) ≤
              ((n : ℝ) + 1) ^ (k + 1) * (|(j : ℝ)| + 1) ^ (k + 1) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hadd_le (k + 1)
          calc ‖y.1 j‖ * (|((j + (n : ℤ) : ℤ) : ℝ)| + 1) ^ (k + 1)
              ≤ ‖y.1 j‖ * (((n : ℝ) + 1) ^ (k + 1) * (|(j : ℝ)| + 1) ^ (k + 1)) :=
                mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
            _ = ((n : ℝ) + 1) ^ (k + 1) * (‖y.1 j‖ * (|(j : ℝ)| + 1) ^ (k + 1)) := by ring
        · simp only [hj, ↓reduceIte, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
          exact mul_nonneg (pow_nonneg (by positivity) _) (by positivity)
      have hmul1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htsum (pow_nonneg ht_pos.le n)) (pow_nonneg ht_pos.le n)
      calc t ^ n * (t ^ n * ∑' j : ℤ, (if 0 ≤ j then ‖y.1 j‖ *
              KotheSeqSpace.rapidlyDecreasingMatrix (j + (n : ℤ)) k else 0))
          ≤ t ^ n * (t ^ n * (((n : ℝ) + 1) ^ (k + 1) * ∑' j : ℤ, ‖y.1 j‖ *
                KotheSeqSpace.rapidlyDecreasingMatrix j k)) := hmul1
        _ = (((n : ℝ) + 1) ^ (k + 1) * t ^ n) * t ^ n *
              ∑' j : ℤ, ‖y.1 j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k := by ring
        _ ≤ M₀ * t ^ n * ∑' j : ℤ, ‖y.1 j‖ *
              KotheSeqSpace.rapidlyDecreasingMatrix j k := by
            gcongr
            · exact tsum_nonneg fun j ↦ by
                rw [KotheSeqSpace.rapidlyDecreasingMatrix_apply]; positivity
            · exact hM₀ n
    calc q ((T ^ n) y.1) ≤ C' * (M₀ * t ^ n * p k y.1) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hC'_pos.le)
      _ = C' * M₀ * t ^ n * p k y.1 := by ring
  · have h1 := hq_le ((T.symm ^ n) z.1)
    have h2 : p k ((T.symm ^ n) z.1) ≤ M₀ * t ^ n * p k z.1 := by
      dsimp [p]
      rw [seminorm_stepShiftCLE_symm_pow_neg_eq ha0 k n z, seminorm_rapidlyDecreasing_one_eq_tsum]
      have ha_sq : a ^ n = t ^ n * t ^ n := by
        dsimp [t]; rw [← mul_pow, Real.mul_self_sqrt ha0.le]
      rw [ha_sq, mul_assoc (t ^ n) (t ^ n)]
      have htsum : ∑' j : ℤ, (if j < 0 then ‖z.1 j‖ *
            KotheSeqSpace.rapidlyDecreasingMatrix (j - (n : ℤ)) k else 0) ≤
          ((n : ℝ) + 1) ^ (k + 1) * ∑' j : ℤ, ‖z.1 j‖ *
            KotheSeqSpace.rapidlyDecreasingMatrix j k := by
        rw [← tsum_mul_left]
        refine (summable_shift_neg ha0 k n z).tsum_le_tsum (fun j ↦ ?_)
          ((summable_rapidlyDecreasing_one k z.1).mul_left _)
        by_cases hj : j < 0
        · simp only [hj, ↓reduceIte, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
          have hj0 : (j : ℝ) < 0 := by exact_mod_cast hj
          have hn0 : (0 : ℝ) ≤ n := by positivity
          have hadd_le : |((j - (n : ℤ) : ℤ) : ℝ)| + 1 ≤ ((n : ℝ) + 1) * (|(j : ℝ)| + 1) := by
            have hneg : (j : ℝ) - (n : ℝ) < 0 := by linarith
            rw [abs_of_neg hj0]; push_cast; rw [abs_of_neg hneg]; nlinarith
          have hpow_le : (|((j - (n : ℤ) : ℤ) : ℝ)| + 1) ^ (k + 1) ≤
              ((n : ℝ) + 1) ^ (k + 1) * (|(j : ℝ)| + 1) ^ (k + 1) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hadd_le (k + 1)
          calc ‖z.1 j‖ * (|((j - (n : ℤ) : ℤ) : ℝ)| + 1) ^ (k + 1)
              ≤ ‖z.1 j‖ * (((n : ℝ) + 1) ^ (k + 1) * (|(j : ℝ)| + 1) ^ (k + 1)) :=
                mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
            _ = ((n : ℝ) + 1) ^ (k + 1) * (‖z.1 j‖ * (|(j : ℝ)| + 1) ^ (k + 1)) := by ring
        · simp only [hj, ↓reduceIte, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
          exact mul_nonneg (pow_nonneg (by positivity) _) (by positivity)
      have hmul1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htsum (pow_nonneg ht_pos.le n)) (pow_nonneg ht_pos.le n)
      calc t ^ n * (t ^ n * ∑' j : ℤ, (if j < 0 then ‖z.1 j‖ *
              KotheSeqSpace.rapidlyDecreasingMatrix (j - (n : ℤ)) k else 0))
          ≤ t ^ n * (t ^ n * (((n : ℝ) + 1) ^ (k + 1) * ∑' j : ℤ, ‖z.1 j‖ *
                KotheSeqSpace.rapidlyDecreasingMatrix j k)) := hmul1
        _ = (((n : ℝ) + 1) ^ (k + 1) * t ^ n) * t ^ n *
              ∑' j : ℤ, ‖z.1 j‖ * KotheSeqSpace.rapidlyDecreasingMatrix j k := by ring
        _ ≤ M₀ * t ^ n * ∑' j : ℤ, ‖z.1 j‖ *
              KotheSeqSpace.rapidlyDecreasingMatrix j k := by
            gcongr
            · exact tsum_nonneg fun j ↦ by
                rw [KotheSeqSpace.rapidlyDecreasingMatrix_apply]; positivity
            · exact hM₀ n
    calc q ((T.symm ^ n) z.1) ≤ C' * (M₀ * t ^ n * p k z.1) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hC'_pos.le)
      _ = C' * M₀ * t ^ n * p k z.1 := by ring

/-- For $a \in (0, 1)$, the bilateral weighted forward shift `stepShiftCLE ha0` is **not**
topologically expansive on $s(\mathbb{Z})$, since $\sup_{n \in \mathbb{Z}} \|F_w^n e_0\|_k < \infty$
for every $k \in \mathbb{N}$. -/
theorem stepShiftCLE_not_isExpansiveCLM_of_lt_one {𝕜 : Type*} [RCLike 𝕜] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ Dynamics.IsExpansiveCLM (stepShiftCLE (𝕜 := 𝕜) ha0) := by
  let T := stepShiftCLE (𝕜 := 𝕜) ha0
  let p := KotheSeqSpace.seminorm 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1
  have hp : WithSeminorms p := KotheSeqSpace.withSeminorms 𝕜 _ 1
  rw [hp.isExpansiveCLM_iff, Dynamics.isExpansiveWithSeminorms_iff]
  push Not
  let e0 := KotheSeqSpace.single (𝕜 := 𝕜) (A := KotheSeqSpace.rapidlyDecreasingMatrix) (p := 1)
    (0 : ℤ) 1
  refine ⟨e0, fun h0 ↦ ?_, fun k ↦ ?_⟩
  · have h1 := congrArg (fun z : KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 ↦ z 0) h0
    simp [e0] at h1
  · obtain ⟨M, _, hM⟩ := exists_bound_poly_mul_pow_of_lt_one (k + 1) ha0.le ha1
    refine ⟨M, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, coe_cle_zpow_natCast']
      change p k ((T ^ n) e0) ≤ M
      have heq : p k ((T ^ n) e0) = ((n : ℝ) + 1) ^ (k + 1) * a ^ n := by
        have hpow_e0 : (T ^ n) e0 = KotheSeqSpace.single (n : ℤ) (algebraMap ℝ 𝕜 (a ^ n)) := by
          ext j
          rw [stepShiftCLE_pow_apply, KotheSeqSpace.single_apply, KotheSeqSpace.single_apply]
          by_cases hj : j = n
          · subst hj
            simp only [sub_self, ↓reduceIte, mul_one]
            calc ∏ i ∈ Finset.range n, stepWeight (𝕜 := 𝕜) a (0 + (i : ℤ))
                = ∏ _i ∈ Finset.range n, algebraMap ℝ 𝕜 a := Finset.prod_congr rfl fun i _ ↦
                    stepWeight_of_nonneg a (by omega)
              _ = algebraMap ℝ 𝕜 (a ^ n) := by simp [map_pow]
          · have hsub : j - (n : ℤ) ≠ 0 := by omega
            simp [hj, hsub]
        dsimp [p]
        rw [hpow_e0, KotheSeqSpace.seminorm_single, RCLike.norm_ofReal,
          abs_of_nonneg (pow_nonneg ha0.le n), KotheSeqSpace.rapidlyDecreasingMatrix_apply]
        have hcast : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (by positivity)
        rw [Int.cast_natCast, hcast, mul_comm]
      rw [heq]
      exact hM n
    | negSucc n =>
      change p k ((T ^ Int.negSucc n) e0) ≤ M
      have hpow_eq : (T ^ Int.negSucc n) e0 = (T.symm ^ (n + 1)) e0 := by
        rw [zpow_negSucc, ← inv_pow]; rfl
      rw [hpow_eq]
      have heq : p k ((T.symm ^ (n + 1)) e0) = (((n + 1 : ℕ) : ℝ) + 1) ^ (k + 1) * a ^ (n + 1) := by
        have hpow_e0 : (T.symm ^ (n + 1)) e0 =
            KotheSeqSpace.single (-((n + 1 : ℕ) : ℤ)) (algebraMap ℝ 𝕜 (a ^ (n + 1))) := by
          ext j
          rw [stepShiftCLE_symm_pow_apply, KotheSeqSpace.single_apply, KotheSeqSpace.single_apply]
          by_cases hj : j = -((n + 1 : ℕ) : ℤ)
          · subst hj
            simp only [neg_add_cancel, ↓reduceIte, mul_one]
            calc ∏ i ∈ Finset.range (n + 1),
                  (stepWeight (𝕜 := 𝕜) a (-((n + 1 : ℕ) : ℤ) + (i : ℤ)))⁻¹
                = ∏ _i ∈ Finset.range (n + 1), algebraMap ℝ 𝕜 a :=
                    Finset.prod_congr rfl fun i hi ↦ by
                      have hi_lt : i < n + 1 := Finset.mem_range.mp hi
                      rw [stepWeight_of_neg a (by omega), ← map_inv₀, inv_inv]
              _ = algebraMap ℝ 𝕜 (a ^ (n + 1)) := by simp [map_pow]
          · have hadd : j + ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
            simp only [hj, ↓reduceIte, hadd, mul_zero]
        dsimp [p]
        rw [hpow_e0, KotheSeqSpace.seminorm_single, RCLike.norm_ofReal,
          abs_of_nonneg (pow_nonneg ha0.le _), KotheSeqSpace.rapidlyDecreasingMatrix_apply]
        have hcast : |((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
          push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
        rw [hcast, mul_comm]
      rw [heq]
      exact hM (n + 1)

/-- For $a \in (0, 1)$, the bilateral weighted forward shift `stepShiftCLE ha0` is **not**
hyperbolic on $s(\mathbb{Z})$. -/
theorem stepShiftCLE_not_isHyperbolic_of_lt_one {𝕜 : Type*} [RCLike 𝕜] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ IsHyperbolic (stepShiftCLE (𝕜 := 𝕜) ha0 :
      KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1 →L[𝕜]
        KotheSeqSpace 𝕜 KotheSeqSpace.rapidlyDecreasingMatrix 1) :=
  fun hhyp ↦ stepShiftCLE_not_isExpansiveCLM_of_lt_one ha0 ha1
    ((hhyp.isUniformlyExpansiveCLM).isExpansiveCLM (KotheSeqSpace.withSeminorms 𝕜 _ 1))

end RapidlyDecreasingStepShiftExamples

end Papers.arxiv_2403_02843
