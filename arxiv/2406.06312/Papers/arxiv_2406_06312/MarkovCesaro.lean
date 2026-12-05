module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.Defs

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Sequences
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Markov Chain Cesàro Limits and Carathéodory Linear Matching

Helper lemmas on finite-state stochastic matrices, closed communicating classes, transient decay,
Cesàro cluster points, and Carathéodory sparse linear matching on the finite probability simplex,
supporting the self-contained proof of the uniformity testing memory lower bound in
`Papers/arxiv_2406_06312/UniformityTesting.lean`.

## Main declarations

- `lim_le_limsup_of_bdd`: Cesàro limit is at most `Filter.limsup` for upper-bounded sequences.
- `ReachableUnder`, `IsClosedRec`: reachability and closed-communicating-class predicates.
- `exists_cesaro_cluster_stationary_subseq`: existence of stationary Cesàro cluster points.
- `transient_finset_summable`: geometric decay, summability, and `(I - P|_T)` injectivity on the
  transient finset `T`.
- `closedClass_stationary_and_mass_tendsto`: unique stationary distribution on a closed class `C`,
  projection of global stationary laws onto `C`, and Cesàro absorption-mass limit.
- `exists_sparse_pmf_linear_eq`: Carathéodory sparse PMF matching any finite linear map.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06312

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset Matrix ProbabilityTheory

/-- If a sequence `u : ℕ → ℝ` is bounded above by `1` and its Cesàro averages converge to `l`,
then `l ≤ Filter.limsup u atTop`. -/
lemma lim_le_limsup_of_bdd {u : ℕ → ℝ} {l : ℝ} (hu1 : ∀ t, u t ≤ 1)
    (hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, u t) atTop (𝓝 l)) :
    l ≤ Filter.limsup u atTop := by
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) u :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall hu1)⟩
  by_contra! hlt
  set L := (Filter.limsup u atTop + l) / 2 with hL_def
  have hL1 : Filter.limsup u atTop < L := by linarith [hL_def]
  have hL2 : L < l := by linarith [hL_def]
  have hev : ∀ᶠ t in atTop, u t < L := Filter.eventually_lt_of_limsup_lt hL1 hbdd
  rw [Filter.eventually_atTop] at hev
  obtain ⟨t₀, ht₀⟩ := hev
  set C : ℝ := ∑ t ∈ Finset.range t₀, |u t - L|
  have hces_le : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, u t ≤ L + C * (N : ℝ)⁻¹ := by
    filter_upwards [Filter.Ici_mem_atTop (max t₀ 1)] with N hN
    have hN0 : t₀ ≤ N := (le_max_left t₀ 1).trans hN
    have hN1 : 1 ≤ N := (le_max_right t₀ 1).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsum : ∑ t ∈ Finset.range N, u t ≤ (N : ℝ) * L + C := by
      rw [← Finset.sum_range_add_sum_Ico _ hN0]
      have h1 : ∑ t ∈ Finset.range t₀, u t ≤ (t₀ : ℝ) * L + C := by
        have hsub : ∑ t ∈ Finset.range t₀, (u t - L) ≤ C :=
          Finset.sum_le_sum fun t _ ↦ le_abs_self (u t - L)
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsub
        linarith
      have h2 : ∑ t ∈ Finset.Ico t₀ N, u t ≤ ((N - t₀ : ℕ) : ℝ) * L := by
        calc ∑ t ∈ Finset.Ico t₀ N, u t
            ≤ ∑ _t ∈ Finset.Ico t₀ N, L :=
              Finset.sum_le_sum fun t ht ↦ (ht₀ t (Finset.mem_Ico.mp ht).1).le
          _ = ((N - t₀ : ℕ) : ℝ) * L := by simp [Nat.card_Ico]
      have hcast : (t₀ : ℝ) + ((N - t₀ : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hN0
      linarith [show (t₀ : ℝ) * L + ((N - t₀ : ℕ) : ℝ) * L = (N : ℝ) * L by
        rw [← add_mul, hcast]]
    calc (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, u t
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * L + C) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ = L + C * (N : ℝ)⁻¹ := by
          rw [mul_add, inv_mul_cancel_left₀ hNpos.ne', mul_comm C]
  have hrhs : Tendsto (fun N : ℕ ↦ L + C * (N : ℝ)⁻¹) atTop (𝓝 L) := by
    have h0 : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h0
    simpa only [add_zero] using (tendsto_const_nhds (x := L)).add h0
  exact not_le.mpr hL2 (le_of_tendsto_of_tendsto hlim hrhs hces_le)

/-- Powers of an entrywise nonnegative matrix remain entrywise nonnegative. -/
lemma matrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : ∀ x y, 0 ≤ P x y) :
    ∀ (k : ℕ) (x y : V), 0 ≤ (P ^ k) x y
  | 0, x, y => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (matrix_pow_nonneg hP k x z) (hP z y)

/-- Powers of a nonnegative substochastic matrix remain substochastic. -/
lemma matrix_pow_row_sum_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : ∀ x y, 0 ≤ P x y) (hsub : ∀ x, ∑ y, P x y ≤ 1) :
    ∀ (k : ℕ) (x : V), ∑ y, (P ^ k) x y ≤ 1
  | 0, x => by simp [Matrix.one_apply]
  | k + 1, x => by
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ z, ∑ y, (P ^ k) x z * P z y
        = ∑ z, (P ^ k) x z * ∑ y, P z y :=
          Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ z, (P ^ k) x z * 1 :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hsub z)
            (matrix_pow_nonneg hP k x z)
      _ = ∑ z, (P ^ k) x z := by simp
      _ ≤ 1 := matrix_pow_row_sum_le_one hP hsub k x

/-- State `y` is reachable from `x` under nonnegative matrix `P` iff `(P ^ k) x y > 0` for some
`k : ℕ`. -/
def ReachableUnder {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (x y : V) : Prop :=
  ∃ k : ℕ, 0 < (P ^ k) x y

/-- Definitional unfolding of `ReachableUnder`. -/
lemma reachableUnder_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (x y : V) :
    ReachableUnder P x y = ∃ k : ℕ, 0 < (P ^ k) x y := by
  rfl

/-- Equivalence characterization of `ReachableUnder`. -/
lemma reachableUnder_iff {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (x y : V) :
    ReachableUnder P x y ↔ ∃ k : ℕ, 0 < (P ^ k) x y := by
  exact Iff.rfl

/-- Reachability is reflexive (`k = 0`). -/
lemma reachableUnder_refl {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (x : V) : ReachableUnder P x x :=
  ⟨0, by simp⟩

/-- Reachability under a nonnegative matrix is transitive. -/
lemma reachableUnder_trans {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : ∀ x y, 0 ≤ P x y) {x y z : V}
    (hxy : ReachableUnder P x y) (hyz : ReachableUnder P y z) :
    ReachableUnder P x z := by
  obtain ⟨k₁, hk₁⟩ := hxy
  obtain ⟨k₂, hk₂⟩ := hyz
  refine ⟨k₁ + k₂, ?_⟩
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (matrix_pow_nonneg hP k₁ x w)
      (matrix_pow_nonneg hP k₂ w z))
    ⟨y, Finset.mem_univ y, mul_pos hk₁ hk₂⟩

/-- Extending a reachable state by a single positive transition step. -/
lemma reachableUnder_step {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : ∀ x y, 0 ≤ P x y) {x y z : V}
    (hxy : ReachableUnder P x y) (hyz : 0 < P y z) :
    ReachableUnder P x z :=
  reachableUnder_trans hP hxy ⟨1, by simpa using hyz⟩

private lemma mul_pos_iff_of_nonneg' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h ↦ ⟨by by_contra hle; rw [le_antisymm (not_lt.mp hle) ha, zero_mul] at h; linarith,
    by by_contra hle; rw [le_antisymm (not_lt.mp hle) hb, mul_zero] at h; linarith⟩,
    fun ⟨ha', hb'⟩ ↦ mul_pos ha' hb'⟩

/-- Two nonnegative matrices with the same positive support have identical reachability
relations. -/
lemma reachableUnder_iff_of_same_pos {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Matrix V V ℝ} (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y)
    (hiff : ∀ x y, 0 < P x y ↔ 0 < Q x y) (x y : V) :
    ReachableUnder P x y ↔ ReachableUnder Q x y := by
  have hpow : ∀ k x y, 0 < (P ^ k) x y ↔ 0 < (Q ^ k) x y := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      rw [Finset.sum_pos_iff_of_nonneg (fun c _ ↦
        mul_nonneg (matrix_pow_nonneg hP k a c) (hP c b)),
        Finset.sum_pos_iff_of_nonneg (fun c _ ↦
          mul_nonneg (matrix_pow_nonneg hQ k a c) (hQ c b))]
      refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
      rw [mul_pos_iff_of_nonneg' (matrix_pow_nonneg hP k a c) (hP c b),
        mul_pos_iff_of_nonneg' (matrix_pow_nonneg hQ k a c) (hQ c b), ih a c, hiff c b]
  exact exists_congr fun k ↦ hpow k x y

/-- Uniqueness of stationary probability distributions on a closed communicating class. -/
private lemma eq_of_stationary_on_communicating {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {Q : Matrix C C ℝ} (hQ : IsStochasticMatrix Q)
    (hcomm : ∀ x y : C, ReachableUnder Q x y)
    {π₁ π₂ : C → ℝ} (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂)
    (hs₁ : π₁ ᵥ* Q = π₁) (hs₂ : π₂ ᵥ* Q = π₂) :
    π₁ = π₂ := by
  have hpos_of_stat : ∀ {ρ : C → ℝ}, (∀ x, 0 ≤ ρ x) → (∃ x, 0 < ρ x) → ρ ᵥ* Q = ρ →
      ∀ y, 0 < ρ y := by
    intro ρ hnn ⟨x₀, hx₀⟩ hstat y
    have hpow : ∀ m : ℕ, ρ ᵥ* (Q ^ m) = ρ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hstat]
    obtain ⟨k, hk⟩ := hcomm x₀ y
    rw [← congrFun (hpow k) y, Matrix.vecMul, dotProduct]
    exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (hnn z) (matrix_pow_nonneg hQ.nonneg k z y))
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ hk⟩
  have hπ₂_pos : ∀ y, 0 < π₂ y := hpos_of_stat hπ₂.nonneg hπ₂.exists_pos hs₂
  obtain ⟨y₀, -, hy₀⟩ := Finset.exists_min_image Finset.univ (fun y ↦ π₁ y / π₂ y)
    Finset.univ_nonempty
  set c := π₁ y₀ / π₂ y₀
  set ρ : C → ℝ := fun y ↦ π₁ y - c * π₂ y
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y ↦ by
    have hle := hy₀ y (Finset.mem_univ y)
    have h1 : c * π₂ y ≤ π₁ y := by
      calc c * π₂ y ≤ (π₁ y / π₂ y) * π₂ y :=
            mul_le_mul_of_nonneg_right hle (hπ₂_pos y).le
        _ = π₁ y := div_mul_cancel₀ _ (hπ₂_pos y).ne'
    exact sub_nonneg.mpr h1
  have hρ_stat : ρ ᵥ* Q = ρ := by
    ext y
    simp only [ρ, Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
    have h1 := congrFun hs₁ y
    have h2 := congrFun hs₂ y
    simp only [Matrix.vecMul, dotProduct] at h1 h2
    rw [h1, h2]
  have hρ_y₀ : ρ y₀ = 0 := by
    simp only [ρ, c, div_mul_cancel₀ _ (hπ₂_pos y₀).ne', sub_self]
  have hρ_zero : ∀ y, ρ y = 0 := by
    intro y
    by_contra hne
    have hpos : 0 < ρ y := lt_of_le_of_ne (hρ_nn y) (Ne.symm hne)
    have hy₀_pos := hpos_of_stat hρ_nn ⟨y, hpos⟩ hρ_stat y₀
    linarith
  have hc1 : c = 1 := by
    have hsum : ∑ y : C, π₁ y = c * ∑ y : C, π₂ y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ sub_eq_zero.mp (hρ_zero y)
    rw [hπ₁.sum_eq_one, hπ₂.sum_eq_one, mul_one] at hsum
    exact hsum.symm
  ext y
  have := sub_eq_zero.mp (hρ_zero y)
  rwa [hc1, one_mul] at this

/-- Finite sum of convergent real-valued functions converges to the sum of their limits. -/
lemma tendsto_sum_finset {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Along any subsequence `ns` tending to `atTop`, the Cesàro averages of `μ ᵥ* P ^ t` admit a
further subsequence converging to a stationary probability distribution of `P`. -/
lemma exists_cesaro_cluster_stationary_subseq {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P) {μ : V → ℝ} (hμ : IsProbDist μ)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ (π : V → ℝ) (ms : ℕ → ℕ), StrictMono (ns ∘ ms) ∧ IsProbDist π ∧ π ᵥ* P = π ∧
      Tendsto (fun k : ℕ ↦ fun s : V ↦
        ((ns (ms k) + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (ns (ms k) + 1), (μ ᵥ* (P ^ t)) s)
        atTop (𝓝 π) := by
  let ν : ℕ → V → ℝ := fun N s ↦
    ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), (μ ᵥ* (P ^ t)) s
  have hν_prob : ∀ N, IsProbDist (ν N) := fun N ↦ by
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    refine ⟨fun s ↦ mul_nonneg (inv_nonneg.mpr hpos.le)
      (Finset.sum_nonneg fun t _ ↦ ((hP.pow t).vecMul_isProbDist hμ).nonneg s), ?_⟩
    simp only [ν, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∑ t ∈ Finset.range (N + 1), ∑ s : V, (μ ᵥ* (P ^ t)) s = ((N + 1 : ℕ) : ℝ) := by
      calc ∑ t ∈ Finset.range (N + 1), ∑ s : V, (μ ᵥ* (P ^ t)) s
          = ∑ _t ∈ Finset.range (N + 1), (1 : ℝ) :=
            Finset.sum_congr rfl fun t _ ↦ ((hP.pow t).vecMul_isProbDist hμ).sum_eq_one
        _ = ((N + 1 : ℕ) : ℝ) := by simp
    rw [hsum, inv_mul_cancel₀ hpos.ne']
  have hcpt : IsCompact {x : V → ℝ | ∀ s, x s ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  obtain ⟨ψ, -, hnsψ_mono⟩ := strictMono_subseq_of_tendsto_atTop hns
  have hmem : ∀ k, ν (ns (ψ k)) ∈ {x : V → ℝ | ∀ s, x s ∈ Set.Icc (0 : ℝ) 1} :=
    fun k s ↦ (hν_prob (ns (ψ k))).mem_Icc s
  obtain ⟨π, -, θ, hθ_mono, hlim⟩ := hcpt.tendsto_subseq hmem
  let χ : ℕ → ℕ := ns ∘ (ψ ∘ θ)
  have hχ_mono : StrictMono χ := hnsψ_mono.comp hθ_mono
  have hlim_coord : ∀ s, Tendsto (fun k ↦ ν (χ k) s) atTop (𝓝 (π s)) :=
    fun s ↦ (continuous_apply s).continuousAt.tendsto.comp hlim
  have hπ_prob : IsProbDist π := by
    refine ⟨fun s ↦ ge_of_tendsto (hlim_coord s)
      (Eventually.of_forall fun k ↦ (hν_prob (χ k)).nonneg s), ?_⟩
    have hsum_lim : Tendsto (fun k ↦ ∑ s : V, ν (χ k) s) atTop (𝓝 (∑ s : V, π s)) :=
      tendsto_sum_finset fun s _ ↦ hlim_coord s
    have hconst : (fun k ↦ ∑ s : V, ν (χ k) s) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ (hν_prob (χ k)).sum_eq_one
    rw [hconst] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  have hstat : π ᵥ* P = π := by
    ext y
    have hlhs : Tendsto (fun k ↦ (ν (χ k) ᵥ* P) y) atTop (𝓝 ((π ᵥ* P) y)) := by
      simp only [Matrix.vecMul, dotProduct]
      exact tendsto_sum_finset fun x _ ↦ (hlim_coord x).mul_const (P x y)
    have hdiff : Tendsto (fun k ↦ (ν (χ k) ᵥ* P) y - ν (χ k) y) atTop (𝓝 0) := by
      have htel : ∀ N : ℕ, (ν N ᵥ* P) y - ν N y =
          ((N + 1 : ℕ) : ℝ)⁻¹ * ((μ ᵥ* (P ^ (N + 1))) y - μ y) := fun N ↦ by
        have h1 : (ν N ᵥ* P) y =
            ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), (μ ᵥ* (P ^ (t + 1))) y := by
          calc (ν N ᵥ* P) y
              = ∑ x : V, (((N + 1 : ℕ) : ℝ)⁻¹ *
                  (∑ t ∈ Finset.range (N + 1), (μ ᵥ* (P ^ t)) x)) * P x y := rfl
            _ = ((N + 1 : ℕ) : ℝ)⁻¹ *
                ∑ x : V, (∑ t ∈ Finset.range (N + 1), (μ ᵥ* (P ^ t)) x) * P x y := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
            _ = ((N + 1 : ℕ) : ℝ)⁻¹ *
                ∑ t ∈ Finset.range (N + 1), (μ ᵥ* (P ^ (t + 1))) y := by
              congr 1
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [pow_succ, ← Matrix.vecMul_vecMul]
              rfl
        have hνy : ν N y =
            ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), (μ ᵥ* (P ^ t)) y := rfl
        rw [h1, hνy, ← mul_sub]
        congr 1
        have h3 := Finset.sum_range_succ' (fun t ↦ (μ ᵥ* (P ^ t)) y) (N + 1)
        rw [Finset.sum_range_succ (fun t ↦ (μ ᵥ* (P ^ t)) y) (N + 1)] at h3
        simp only [pow_zero, Matrix.vecMul_one] at h3
        linarith
      have hbnd : ∀ k, |(ν (χ k) ᵥ* P) y - ν (χ k) y| ≤ ((χ k + 1 : ℕ) : ℝ)⁻¹ := fun k ↦ by
        rw [htel (χ k), abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((χ k + 1 : ℕ) : ℝ)))]
        have ha := ((hP.pow (χ k + 1)).vecMul_isProbDist hμ).mem_Icc y
        have hb := hμ.mem_Icc y
        have habs : |(μ ᵥ* (P ^ (χ k + 1))) y - μ y| ≤ 1 :=
          abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
        exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) habs
      have hχ1 : StrictMono (fun k ↦ χ k + 1) :=
        fun _ _ hab ↦ Nat.add_lt_add_right (hχ_mono hab) 1
      have hzero : Tendsto (fun k ↦ ((χ k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hχ1.tendsto_atTop)
      exact squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hbnd k) hzero
    have hrhs := hdiff.add (hlim_coord y)
    simp only [sub_add_cancel, zero_add] at hrhs
    exact tendsto_nhds_unique hlhs hrhs
  exact ⟨π, ψ ∘ θ, hχ_mono, hπ_prob, hstat, hlim⟩

/-- Geometric contraction and summability on transient states: if a nonnegative substochastic
matrix `Q` on `T` has every state escaping (row sum `< 1` at some power `≤ |T|`), then `(Q ^ k)`
tends to `0` and is summable, and `v ↦ v - v ᵥ* Q` is injective on `T → ℝ`. -/
private lemma transient_submatrix_summable {T : Type*} [Fintype T] [DecidableEq T]
    {Q : Matrix T T ℝ} (hQ_nn : ∀ x y, 0 ≤ Q x y) (hQ_sub : ∀ x, ∑ y, Q x y ≤ 1)
    (hesc : ∀ x : T, ∃ k ≤ Fintype.card T, ∑ y : T, (Q ^ k) x y < 1) :
    (∀ x y : T, Summable (fun k : ℕ ↦ (Q ^ k) x y)) ∧
      (∀ x y : T, Tendsto (fun k : ℕ ↦ (Q ^ k) x y) atTop (𝓝 0)) ∧
      (∀ u₁ u₂ : T → ℝ, u₁ - (u₁ ᵥ* Q) = u₂ - (u₂ ᵥ* Q) → u₁ = u₂) := by
  rcases isEmpty_or_nonempty T with hEmpty | hNe
  · refine ⟨fun x ↦ IsEmpty.elim hEmpty x, fun x ↦ IsEmpty.elim hEmpty x, fun u₁ u₂ _ ↦ ?_⟩
    ext x; exact IsEmpty.elim hEmpty x
  · set m := Fintype.card T
    have hm_pos : 0 < m := Fintype.card_pos
    have hrow_lt : ∀ x : T, ∑ y : T, (Q ^ m) x y < 1 := fun x ↦ by
      obtain ⟨k, hk, hlt⟩ := hesc x
      have hrem : m = k + (m - k) := (Nat.add_sub_of_le hk).symm
      rw [hrem, pow_add]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ z, ∑ y, (Q ^ k) x z * (Q ^ (m - k)) z y
          = ∑ z, (Q ^ k) x z * ∑ y, (Q ^ (m - k)) z y :=
            Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ z, (Q ^ k) x z * 1 :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
              (matrix_pow_row_sum_le_one hQ_nn hQ_sub (m - k) z)
              (matrix_pow_nonneg hQ_nn k x z)
        _ = ∑ z, (Q ^ k) x z := by simp
        _ < 1 := hlt
    set r : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : T ↦ ∑ y : T, (Q ^ m) x y)
    have hr_nn : 0 ≤ r := by
      obtain ⟨x₀⟩ := hNe
      exact (Finset.sum_nonneg fun y _ ↦ matrix_pow_nonneg hQ_nn m x₀ y).trans
        (Finset.le_sup' (fun x : T ↦ ∑ y : T, (Q ^ m) x y) (Finset.mem_univ x₀))
    have hr_lt : r < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun x _ ↦ hrow_lt x
    have hpow_m : ∀ (q : ℕ) (x : T), ∑ y : T, (Q ^ (q * m)) x y ≤ r ^ q := by
      intro q
      induction q with
      | zero => intro x; simp [Matrix.one_apply]
      | succ q ih =>
        intro x
        rw [Nat.succ_mul, pow_add, pow_succ]
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        calc ∑ z, ∑ y, (Q ^ (q * m)) x z * (Q ^ m) z y
            = ∑ z, (Q ^ (q * m)) x z * ∑ y, (Q ^ m) z y :=
              Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ z, (Q ^ (q * m)) x z * r :=
              Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun w : T ↦ ∑ y : T, (Q ^ m) w y) (Finset.mem_univ z))
                (matrix_pow_nonneg hQ_nn (q * m) x z)
          _ = (∑ z, (Q ^ (q * m)) x z) * r := (Finset.sum_mul _ _ _).symm
          _ ≤ r ^ q * r := mul_le_mul_of_nonneg_right (ih x) hr_nn
    have hentry_le : ∀ (k : ℕ) (x y : T), (Q ^ k) x y ≤ r ^ (k / m) := fun k x y ↦ by
      set q := k / m
      set rem := k % m
      have hdiv : k = q * m + rem := (Nat.div_add_mod' k m).symm
      have hsingle : (Q ^ k) x y ≤ ∑ w : T, (Q ^ k) x w :=
        Finset.single_le_sum (fun w _ ↦ matrix_pow_nonneg hQ_nn k x w) (Finset.mem_univ y)
      refine hsingle.trans ?_
      rw [hdiv, pow_add]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ z, ∑ w, (Q ^ (q * m)) x z * (Q ^ rem) z w
          = ∑ z, (Q ^ (q * m)) x z * ∑ w, (Q ^ rem) z w :=
            Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ z, (Q ^ (q * m)) x z * 1 :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
              (matrix_pow_row_sum_le_one hQ_nn hQ_sub rem z)
              (matrix_pow_nonneg hQ_nn (q * m) x z)
        _ = ∑ z, (Q ^ (q * m)) x z := by simp
        _ ≤ r ^ q := hpow_m q x
    have hdiv_tendsto : Tendsto (fun k : ℕ ↦ k / m) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      filter_upwards [Filter.Ici_mem_atTop (b * m)] with k hk
      exact (Nat.le_div_iff_mul_le hm_pos).mpr hk
    have htend : ∀ x y : T, Tendsto (fun k : ℕ ↦ (Q ^ k) x y) atTop (𝓝 0) := fun x y ↦
      squeeze_zero (fun k ↦ matrix_pow_nonneg hQ_nn k x y) (fun k ↦ hentry_le k x y)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp hdiv_tendsto)
    have hsum : ∀ x y : T, Summable (fun k : ℕ ↦ (Q ^ k) x y) := fun x y ↦ by
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (Q ^ k) x y ≤ (m : ℝ) * (1 - r)⁻¹ := fun N ↦ by
        have hN_le : N ≤ (N / m + 1) * m := by
          have h1 : N = (N / m) * m + N % m := (Nat.div_add_mod' N m).symm
          have h2 : N % m < m := Nat.mod_lt N hm_pos
          rw [Nat.add_mul, one_mul]
          omega
        calc ∑ k ∈ Finset.range N, (Q ^ k) x y
            ≤ ∑ k ∈ Finset.range ((N / m + 1) * m), r ^ (k / m) := by
              refine (Finset.sum_le_sum fun k _ ↦ hentry_le k x y).trans ?_
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le)
                (fun k _ _ ↦ pow_nonneg hr_nn _)
          _ = ∑ q ∈ Finset.range (N / m + 1), (m : ℝ) * r ^ q := by
              have hsplit : ∀ K : ℕ, ∑ k ∈ Finset.range (K * m), r ^ (k / m) =
                  ∑ q ∈ Finset.range K, (m : ℝ) * r ^ q := by
                intro K
                induction K with
                | zero => simp
                | succ K ih =>
                  rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
                  congr 1
                  calc ∑ i ∈ Finset.range m, r ^ ((K * m + i) / m)
                      = ∑ _i ∈ Finset.range m, r ^ K :=
                        Finset.sum_congr rfl fun i hi ↦ by
                          rw [Nat.add_div_of_dvd_right ⟨K, (mul_comm K m)⟩,
                            Nat.mul_div_cancel _ hm_pos,
                            Nat.div_eq_of_lt (Finset.mem_range.mp hi), add_zero]
                    _ = (m : ℝ) * r ^ K := by simp
              exact hsplit (N / m + 1)
          _ = (m : ℝ) * ∑ q ∈ Finset.range (N / m + 1), r ^ q := (Finset.mul_sum _ _ _).symm
          _ ≤ (m : ℝ) * (1 - r)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
              calc ∑ q ∈ Finset.range (N / m + 1), r ^ q
                  ≤ ∑' q : ℕ, r ^ q :=
                    (summable_geometric_of_lt_one hr_nn hr_lt).sum_le_tsum _
                      (fun q _ ↦ pow_nonneg hr_nn q)
                _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_nn hr_lt
      exact summable_of_sum_range_le (fun k ↦ matrix_pow_nonneg hQ_nn k x y) hpart
    have hinj : ∀ u₁ u₂ : T → ℝ, u₁ - (u₁ ᵥ* Q) = u₂ - (u₂ ᵥ* Q) → u₁ = u₂ := by
      intro u₁ u₂ heq
      set d : T → ℝ := u₁ - u₂
      have hd : d = d ᵥ* Q := by
        ext y
        have hy := congrFun heq y
        simp only [d, Pi.sub_apply, Matrix.vecMul, dotProduct, sub_mul,
          Finset.sum_sub_distrib] at hy ⊢
        linarith
      have hpow_d : ∀ k : ℕ, d = d ᵥ* (Q ^ k) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ← ih, ← hd]
      have hd0 : ∀ y : T, d y = 0 := fun y ↦ by
        have ht : Tendsto (fun k : ℕ ↦ (d ᵥ* (Q ^ k)) y) atTop (𝓝 0) := by
          simp only [Matrix.vecMul, dotProduct]
          simpa using tendsto_sum_finset fun x _ ↦
            tendsto_const_nhds.mul (htend x y)
        have hc : (fun k : ℕ ↦ (d ᵥ* (Q ^ k)) y) = fun _ ↦ d y :=
          funext fun k ↦ (congrFun (hpow_d k) y).symm
        rw [hc] at ht
        exact tendsto_nhds_unique tendsto_const_nhds ht
      ext y
      exact sub_eq_zero.mp (hd0 y)
    exact ⟨hsum, htend, hinj⟩

/-- Carathéodory linear matching on the finite probability simplex: for any linear map
`L : (Fin n → ℝ) →ₗ[ℝ] (I → ℝ)` into a finite coordinate space `I`, every `p₀ : PMF (Fin n)`
admits `q : PMF (Fin n)` with `L q.toProbDist = L p₀.toProbDist` and
`#{x | q x ≠ 0} ≤ Fintype.card I + 1`. -/
lemma exists_sparse_pmf_linear_eq {n : ℕ} {I : Type*} [Fintype I]
    (L : (Fin n → ℝ) →ₗ[ℝ] (I → ℝ)) (p₀ : PMF (Fin n)) :
    ∃ q : PMF (Fin n), L q.toProbDist = L p₀.toProbDist ∧
      (Finset.univ.filter fun x : Fin n ↦ q x ≠ 0).card ≤ Fintype.card I + 1 := by
  classical
  set s : Set (I → ℝ) := Set.range (fun x : Fin n ↦ L (Pi.single x 1))
  have hp₀_hull : L p₀.toProbDist ∈ convexHull ℝ s := by
    have hsum1 : ∑ x : Fin n, p₀.toProbDist x = 1 := p₀.isProbDist_toProbDist.sum_eq_one
    have hdecomp : p₀.toProbDist = ∑ x : Fin n, p₀.toProbDist x • Pi.single x (1 : ℝ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    have hLp₀ : L p₀.toProbDist =
        Finset.univ.centerMass p₀.toProbDist (fun x : Fin n ↦ L (Pi.single x 1)) := by
      rw [Finset.univ.centerMass_eq_of_sum_1 (fun x : Fin n ↦ L (Pi.single x 1)) hsum1]
      conv_lhs => rw [hdecomp, map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ map_smul L _ _
    rw [hLp₀]
    exact Finset.univ.centerMass_mem_convexHull
      (fun x _ ↦ p₀.toProbDist_nonneg x)
      (by rw [hsum1]; exact zero_lt_one)
      (fun x _ ↦ Set.mem_range_self x)
  rw [convexHull_eq_union] at hp₀_hull
  simp only [Set.mem_iUnion, exists_prop] at hp₀_hull
  obtain ⟨t, hts, haff, hxt⟩ := hp₀_hull
  have ht_ne : t.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    simp at hxt
  have ht_card : #t ≤ Fintype.card I + 1 := by
    have hne_coe : Nonempty t := ht_ne.coe_sort
    have hfr1 := haff.finrank_vectorSpan_add_one
    rw [Fintype.card_coe] at hfr1
    have hfr2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → I → ℝ))) ≤ Fintype.card I :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_pi (R := ℝ))
    omega
  rw [Finset.convexHull_eq, Set.mem_ofPred_eq] at hxt
  obtain ⟨w, hw0, hw1, hcm⟩ := hxt
  rw [t.centerMass_eq_of_sum_1 id hw1] at hcm
  choose idx hidx using fun y : t ↦ hts y.2
  let q_vec : Fin n → ℝ := fun x ↦ ∑ y : t, if idx y = x then w y.1 else 0
  have hq_prob : IsProbDist q_vec := by
    refine ⟨fun x ↦ Finset.sum_nonneg fun y _ ↦ ?_, ?_⟩
    · split_ifs <;> [exact hw0 y.1 y.2; exact le_rfl]
    · simp only [q_vec]
      rw [Finset.sum_comm]
      calc ∑ y : t, ∑ x : Fin n, (if idx y = x then w y.1 else 0)
          = ∑ y : t, w y.1 := Finset.sum_congr rfl fun y _ ↦ by simp
        _ = ∑ e ∈ t, w e := Finset.sum_coe_sort t w
        _ = 1 := hw1
  let q : PMF (Fin n) := hq_prob.toPMF
  have hq_toProb : q.toProbDist = q_vec := hq_prob.toProbDist_toPMF
  refine ⟨q, ?_, ?_⟩
  · rw [hq_toProb]
    have hq_decomp : q_vec = ∑ y : t, w y.1 • Pi.single (idx y) (1 : ℝ) := by
      ext x
      simp [q_vec, Finset.sum_apply, Pi.single_apply, eq_comm]
    rw [hq_decomp, map_sum]
    calc ∑ y : t, L (w y.1 • Pi.single (idx y) 1)
        = ∑ y : t, w y.1 • y.1 := Finset.sum_congr rfl fun y _ ↦ by
            rw [map_smul]
            exact congrArg (w y.1 • ·) (hidx y)
      _ = ∑ e ∈ t, w e • e := Finset.sum_coe_sort t (fun e ↦ w e • e)
      _ = L p₀.toProbDist := hcm
  · have hsub : Finset.univ.filter (fun x : Fin n ↦ q x ≠ 0) ⊆ Finset.univ.image idx := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hne : q_vec x ≠ 0 := by
        intro hz
        apply hx.2
        rw [IsProbDist.toPMF_apply, hz, ENNReal.ofReal_zero]
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      split_ifs at hy with hix
      · exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hix⟩
      · exact absurd rfl hy
    calc (Finset.univ.filter fun x : Fin n ↦ q x ≠ 0).card
        ≤ #(Finset.univ.image idx) := Finset.card_le_card hsub
      _ ≤ #(Finset.univ : Finset t) := Finset.card_image_le
      _ = #t := by simp
      _ ≤ Fintype.card I + 1 := ht_card

/-- A state `x` in a finite nonnegative Markov chain `P` belongs to a closed communicating class:
`IsClosedRec P x` holds iff every `y` reachable from `x` can reach `x` back. -/
def IsClosedRec {R : Type*} [Fintype R] [DecidableEq R] (P : Matrix R R ℝ) (x : R) : Prop :=
  ∀ y : R, ReachableUnder P x y → ReachableUnder P y x

/-- Equivalence characterization of `IsClosedRec`. -/
lemma isClosedRec_iff {R : Type*} [Fintype R] [DecidableEq R] (P : Matrix R R ℝ) (x : R) :
    IsClosedRec P x ↔ ∀ y : R, ReachableUnder P x y → ReachableUnder P y x :=
  Iff.rfl

/-- Every state in a finite nonnegative chain can reach some closed-recurrent state. -/
lemma exists_reachable_closedRec {R : Type*} [Fintype R] [DecidableEq R]
    {P : Matrix R R ℝ} (hP : ∀ x y, 0 ≤ P x y) (x : R) :
    ∃ z : R, ReachableUnder P x z ∧ IsClosedRec P z := by
  classical
  let reachSet : R → Finset R := fun w ↦ Finset.univ.filter (fun y ↦ ReachableUnder P w y)
  have hne : (Finset.univ.filter (fun w : R ↦ ReachableUnder P x w)).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, reachableUnder_refl P x⟩⟩
  obtain ⟨z, hz_mem, hz_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun w : R ↦ ReachableUnder P x w))
      (fun w ↦ (reachSet w).card) hne
  have hxz : ReachableUnder P x z := (Finset.mem_filter.mp hz_mem).2
  refine ⟨z, hxz, fun y hzy ↦ ?_⟩
  have hxy : ReachableUnder P x y := reachableUnder_trans hP hxz hzy
  have hy_sub : reachSet y ⊆ reachSet z := fun w hw ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      reachableUnder_trans hP hzy (Finset.mem_filter.mp hw).2⟩
  have hcard_le : (reachSet z).card ≤ (reachSet y).card :=
    hz_min y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩)
  have heq : reachSet y = reachSet z := Finset.eq_of_subset_of_card_le hy_sub hcard_le
  have hz_in : z ∈ reachSet z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, reachableUnder_refl P z⟩
  rw [← heq] at hz_in
  exact (Finset.mem_filter.mp hz_in).2

/-- A closed-recurrent state cannot transition in one step to a transient state. -/
lemma closedRec_no_exit_to_transient {R : Type*} [Fintype R] [DecidableEq R]
    {P : Matrix R R ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {z y : R} (hz : IsClosedRec P z) (hy : ¬ IsClosedRec P y) : P z y = 0 := by
  by_contra hne
  have hpos : 0 < P z y := lt_of_le_of_ne (hP z y) (Ne.symm hne)
  have hzy : ReachableUnder P z y := ⟨1, by simpa using hpos⟩
  have hyz : ReachableUnder P y z := hz y hzy
  apply hy
  intro w hyw
  exact reachableUnder_trans hP (hz w (reachableUnder_trans hP hzy hyw)) hzy

/-- A state reachable from `z` cannot transition in one step to a state unreachable from `z`. -/
lemma closedRec_no_exit_class {R : Type*} [Fintype R] [DecidableEq R]
    {P : Matrix R R ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {z x y : R} (hx : ReachableUnder P z x) (hy : ¬ ReachableUnder P z y) : P x y = 0 := by
  by_contra hne
  have hpos : 0 < P x y := lt_of_le_of_ne (hP x y) (Ne.symm hne)
  exact hy (reachableUnder_step hP hx hpos)

/-- Closed recurrence propagates along reachability. -/
lemma closedRec_of_reachable {R : Type*} [Fintype R] [DecidableEq R]
    {P : Matrix R R ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {z x : R} (hz : IsClosedRec P z) (hzx : ReachableUnder P z x) : IsClosedRec P x :=
  fun y hxy ↦ reachableUnder_trans hP (hz y (reachableUnder_trans hP hzx hxy)) hzx

/-- Summability, decay, and `(I - P|_T)` injectivity on the transient finset `T ⊆ R`. -/
lemma transient_finset_summable {R : Type*} [Fintype R] [DecidableEq R]
    {P : Matrix R R ℝ} (hP : IsStochasticMatrix P) (T : Finset R)
    (hT : ∀ x : R, x ∈ T ↔ ¬ IsClosedRec P x) :
    let Q_T : Matrix T T ℝ := Matrix.of fun x y ↦ P x.1 y.1
    (∀ (k : ℕ) (x y : T), (Q_T ^ k) x y = (P ^ k) x.1 y.1) ∧
    (∀ x : R, ∀ y ∈ T, Summable (fun k : ℕ ↦ (P ^ k) x y)) ∧
    (∀ x : R, ∀ y ∈ T, Tendsto (fun k : ℕ ↦ (P ^ k) x y) atTop (𝓝 0)) ∧
    (∀ u₁ u₂ : T → ℝ, u₁ - (u₁ ᵥ* Q_T) = u₂ - (u₂ ᵥ* Q_T) → u₁ = u₂) := by
  intro Q_T
  have hQT_nn : ∀ x y : T, 0 ≤ Q_T x y := fun x y ↦ hP.nonneg x.1 y.1
  have hQT_sub : ∀ x : T, ∑ y : T, Q_T x y ≤ 1 := fun x ↦ by
    calc ∑ y : T, P x.1 y.1
        = ∑ y ∈ T, P x.1 y := Finset.sum_coe_sort T (fun y ↦ P x.1 y)
      _ ≤ ∑ y : R, P x.1 y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ ↦ hP.nonneg x.1 y)
      _ = 1 := hP.row_sum x.1
  have hClosed_pow_no_T : ∀ (k : ℕ) (z : R), IsClosedRec P z → ∀ y ∈ T, (P ^ k) z y = 0 := by
    intro k
    induction k with
    | zero =>
      intro z hz y hy
      simp only [pow_zero, Matrix.one_apply]
      split_ifs with h
      · subst h; exact absurd hz ((hT z).mp hy)
      · rfl
    | succ k ih =>
      intro z hz y hy
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : w ∈ T
      · rw [ih z hz w hw, zero_mul]
      · rw [closedRec_no_exit_to_transient hP.nonneg (not_not.mp ((hT w).not.mp hw))
          ((hT y).mp hy), mul_zero]
  have hQT_pow_eq : ∀ (k : ℕ) (x y : T), (Q_T ^ k) x y = (P ^ k) x.1 y.1 := by
    intro k
    induction k with
    | zero =>
      intro x y
      simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
    | succ k ih =>
      intro x y
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      calc ∑ w : T, (Q_T ^ k) x w * Q_T w y
          = ∑ w : T, (P ^ k) x.1 w.1 * P w.1 y.1 :=
            Finset.sum_congr rfl fun w _ ↦ by rw [ih x w]; rfl
        _ = ∑ w ∈ T, (P ^ k) x.1 w * P w y.1 :=
            Finset.sum_coe_sort T (fun w ↦ (P ^ k) x.1 w * P w y.1)
        _ = ∑ w : R, (P ^ k) x.1 w * P w y.1 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
            rw [closedRec_no_exit_to_transient hP.nonneg (not_not.mp ((hT w).not.mp hw))
              ((hT y.1).mp y.2), mul_zero]
  have hesc : ∀ x : T, ∃ k ≤ Fintype.card T, ∑ y : T, (Q_T ^ k) x y < 1 := by
    classical
    intro x
    have hex_rec : ∃ k : ℕ, ∃ z : R, IsClosedRec P z ∧ 0 < (P ^ k) x.1 z := by
      obtain ⟨z, ⟨k, hk⟩, hz⟩ := exists_reachable_closedRec hP.nonneg x.1
      exact ⟨k, z, hz, hk⟩
    set k₀ := Nat.find hex_rec with hk₀_def
    obtain ⟨z, hz, hk₀⟩ := Nat.find_spec hex_rec
    rw [← hk₀_def] at hk₀
    have hk₀_min : ∀ m < k₀, ¬ ∃ w : R, IsClosedRec P w ∧ 0 < (P ^ m) x.1 w :=
      fun m hm ↦ Nat.find_min hex_rec hm
    have hk₀_le : k₀ ≤ Fintype.card T := by
      have hwalk : ∀ m : ℕ, ∀ a b : R, 0 < (P ^ m) a b →
          ∃ f : Fin (m + 1) → R, f 0 = a ∧ f (Fin.last m) = b ∧
            ∀ i : Fin m, 0 < P (f i.castSucc) (f i.succ) := by
        intro m
        induction m with
        | zero =>
          intro a b hab
          simp only [pow_zero, Matrix.one_apply] at hab
          split_ifs at hab with h
          · exact ⟨fun _ ↦ a, rfl, h, fun i ↦ Fin.elim0 i⟩
          · linarith
        | succ m ih =>
          intro a b hab
          rw [pow_succ, Matrix.mul_apply] at hab
          obtain ⟨c, -, hpos⟩ :=
            (Finset.sum_pos_iff_of_nonneg fun c _ ↦
              mul_nonneg (matrix_pow_nonneg hP.nonneg m a c) (hP.nonneg c b)).mp hab
          obtain ⟨h1, h2⟩ :=
            (mul_pos_iff_of_nonneg' (matrix_pow_nonneg hP.nonneg m a c) (hP.nonneg c b)).mp hpos
          obtain ⟨g, hg0, hgl, hstep⟩ := ih a c h1
          refine ⟨Fin.snoc g b, by simpa using hg0, by simp, fun i ↦ ?_⟩
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa [Fin.snoc_castSucc, hgl] using h2
          · have hs : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
            rw [Fin.snoc_castSucc, ← hs, Fin.snoc_castSucc]
            exact hstep j
      obtain ⟨f, hf0, hfl, hstep⟩ := hwalk k₀ x.1 z hk₀
      have hpow_pos : ∀ (i j : Fin (k₀ + 1)), i ≤ j →
          0 < (P ^ (j.val - i.val)) (f i) (f j) := by
        intro i j hij
        obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := Nat.exists_eq_add_of_le hij
        have hsub : j.val - i.val = d := by omega
        rw [hsub]
        induction d generalizing j with
        | zero =>
          have hij_eq : j = i := Fin.ext (by omega)
          subst hij_eq; simp
        | succ d ih =>
          let j' : Fin (k₀ + 1) := ⟨j.val - 1, by omega⟩
          have hj'_le : i ≤ j' := Fin.le_def.mpr (by simp [j']; omega)
          have hj'_eq : j'.val = i.val + d := by simp [j']; omega
          have h1 := ih j' hj'_le hj'_eq (by omega)
          let idx : Fin k₀ := ⟨j.val - 1, by omega⟩
          have hcast : idx.castSucc = j' := Fin.ext (by simp [idx, j'])
          have hsucc : idx.succ = j := Fin.ext (by simp [idx]; omega)
          have h2 : 0 < P (f j') (f j) := by simpa [hcast, hsucc] using hstep idx
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_pos'
            (fun w _ ↦ mul_nonneg (matrix_pow_nonneg hP.nonneg d (f i) w) (hP.nonneg w (f j)))
            ⟨f j', Finset.mem_univ _, mul_pos h1 h2⟩
      have hf_in_T : ∀ i : Fin k₀, f i.castSucc ∈ T := fun i ↦ by
        rw [hT]
        intro hc
        have h1 : 0 < (P ^ i.val) x.1 (f i.castSucc) := by
          simpa [← hf0] using hpow_pos 0 i.castSucc (Fin.zero_le _)
        exact hk₀_min i.val i.isLt ⟨f i.castSucc, hc, h1⟩
      let g : Fin k₀ → T := fun i ↦ ⟨f i.castSucc, hf_in_T i⟩
      have hg_inj : Function.Injective g := by
        intro i j hij_eq
        by_contra hij_ne
        have hfeq : f i.castSucc = f j.castSucc := congrArg Subtype.val hij_eq
        have hshort : ∀ a b : Fin k₀, a < b → f a.castSucc = f b.castSucc → False := by
          intro a b hab heq_ab
          have h1 : 0 < (P ^ a.val) x.1 (f a.castSucc) := by
            simpa [← hf0] using hpow_pos 0 a.castSucc (Fin.zero_le _)
          have h2 : 0 < (P ^ (k₀ - b.val)) (f b.castSucc) z := by
            simpa [hfl] using hpow_pos b.castSucc (Fin.last k₀) (Fin.le_last _)
          rw [← heq_ab] at h2
          have hcomb : 0 < (P ^ (a.val + (k₀ - b.val))) x.1 z := by
            rw [pow_add, Matrix.mul_apply]
            exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (matrix_pow_nonneg hP.nonneg a.val x.1 w)
                (matrix_pow_nonneg hP.nonneg (k₀ - b.val) w z))
              ⟨f a.castSucc, Finset.mem_univ _, mul_pos h1 h2⟩
          have hm_lt : a.val + (k₀ - b.val) < k₀ := by
            have hb_lt : b.val < k₀ := b.isLt
            have hab_val : a.val < b.val := hab
            omega
          exact hk₀_min _ hm_lt ⟨z, hz, hcomb⟩
        rcases lt_or_gt_of_ne hij_ne with hij | hji
        · exact hshort i j hij hfeq
        · exact hshort j i hji hfeq.symm
      simpa using Fintype.card_le_of_injective g hg_inj
    refine ⟨k₀, hk₀_le, ?_⟩
    have hsum_eq : ∑ y : T, (Q_T ^ k₀) x y = ∑ y ∈ T, (P ^ k₀) x.1 y := by
      calc ∑ y : T, (Q_T ^ k₀) x y
          = ∑ y : T, (P ^ k₀) x.1 y.1 := Finset.sum_congr rfl fun y _ ↦ hQT_pow_eq k₀ x y
        _ = ∑ y ∈ T, (P ^ k₀) x.1 y := Finset.sum_coe_sort T (fun y ↦ (P ^ k₀) x.1 y)
    rw [hsum_eq]
    have hnot : z ∉ T := fun hzT ↦ ((hT z).mp hzT) hz
    have hle : ∑ y ∈ T, (P ^ k₀) x.1 y + (P ^ k₀) x.1 z ≤ ∑ y : R, (P ^ k₀) x.1 y := by
      rw [add_comm, ← Finset.sum_insert (f := fun y ↦ (P ^ k₀) x.1 y) hnot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ ↦ matrix_pow_nonneg hP.nonneg k₀ x.1 y)
    have hrow1 : ∑ y : R, (P ^ k₀) x.1 y = 1 := (hP.pow k₀).row_sum x.1
    linarith
  obtain ⟨hsum_T, htend_T, hinj_T⟩ := transient_submatrix_summable hQT_nn hQT_sub hesc
  refine ⟨hQT_pow_eq, fun x y hy ↦ ?_, fun x y hy ↦ ?_, hinj_T⟩
  · by_cases hx : x ∈ T
    · have hs := hsum_T ⟨x, hx⟩ ⟨y, hy⟩
      simp_rw [hQT_pow_eq] at hs
      exact hs
    · have hzero : (fun k : ℕ ↦ (P ^ k) x y) = fun _ ↦ 0 :=
        funext fun k ↦ hClosed_pow_no_T k x (not_not.mp ((hT x).not.mp hx)) y hy
      rw [hzero]; exact summable_zero
  · by_cases hx : x ∈ T
    · have ht := htend_T ⟨x, hx⟩ ⟨y, hy⟩
      simp_rw [hQT_pow_eq] at ht
      exact ht
    · have hzero : (fun k : ℕ ↦ (P ^ k) x y) = fun _ ↦ 0 :=
        funext fun k ↦ hClosed_pow_no_T k x (not_not.mp ((hT x).not.mp hx)) y hy
      rw [hzero]; exact tendsto_const_nhds

/-- For a closed communicating class `C = {y | ReachableUnder P z y}` of a stochastic matrix `P`
on `R`, `P|_C` is stochastic with a unique stationary distribution `π_C`, every global stationary
vector `π` of `P` vanishing on `T` satisfies `π|_C = (∑_{y ∈ C} π y) • π_C`, and the total mass in
`C` at step `t` from `s₀` converges in Cesàro mean to
`(if s₀ ∈ C then 1 else 0) + ∑_{x ∈ T} (∑' k, (P ^ k) s₀ x) * (∑_{y ∈ C} P x y)`. -/
lemma closedClass_stationary_and_mass_tendsto {R : Type*} [Fintype R] [DecidableEq R]
    {P : Matrix R R ℝ} (hP : IsStochasticMatrix P)
    (T : Finset R) (hT : ∀ x : R, x ∈ T ↔ ¬ IsClosedRec P x)
    (hsumP : ∀ x : R, ∀ y ∈ T, Summable (fun k : ℕ ↦ (P ^ k) x y))
    {z : R} (hz : IsClosedRec P z)
    (C : Finset R) (hC : ∀ y : R, y ∈ C ↔ ReachableUnder P z y) :
    let Q_C : Matrix C C ℝ := Matrix.of fun x y ↦ P x.1 y.1
    IsStochasticMatrix Q_C ∧
    (∃ π_C : C → ℝ, IsProbDist π_C ∧ π_C ᵥ* Q_C = π_C ∧
      ∀ (π : R → ℝ), (∀ x, 0 ≤ π x) → π ᵥ* P = π → (∀ x ∈ T, π x = 0) →
        ∀ y : C, π y.1 = (∑ w ∈ C, π w) * π_C y) ∧
    (∀ s₀ : R, Tendsto (fun N : ℕ ↦
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), ∑ y ∈ C, (P ^ t) s₀ y)
      atTop (𝓝 ((if s₀ ∈ C then (1 : ℝ) else 0) +
        ∑ x ∈ T, (∑' k : ℕ, (P ^ k) s₀ x) * ∑ y ∈ C, P x y))) := by
  intro Q_C
  have hz_mem : z ∈ C := (hC z).mpr (reachableUnder_refl P z)
  have _hneC : Nonempty C := ⟨⟨z, hz_mem⟩⟩
  have hC_disj_T : ∀ x ∈ C, x ∉ T := fun x hx hxT ↦
    ((hT x).mp hxT) (closedRec_of_reachable hP.nonneg hz ((hC x).mp hx))
  have hno_exit : ∀ x ∈ C, ∀ y ∉ C, P x y = 0 := fun x hx y hy ↦
    closedRec_no_exit_class hP.nonneg ((hC x).mp hx) (fun hzy ↦ hy ((hC y).mpr hzy))
  have hother_no_enter : ∀ x ∉ T, x ∉ C → ∀ y ∈ C, P x y = 0 := by
    intro x hxT hxC y hyC
    have hxc : IsClosedRec P x := not_not.mp ((hT x).not.mp hxT)
    by_contra hne
    have hpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hne)
    have hxy : ReachableUnder P x y := ⟨1, by simpa using hpos⟩
    have hyx : ReachableUnder P y x := hxc y hxy
    exact hxC ((hC x).mpr (reachableUnder_trans hP.nonneg ((hC y).mp hyC) hyx))
  have hQC_stoch : IsStochasticMatrix Q_C := by
    refine ⟨fun x y ↦ hP.nonneg x.1 y.1, fun x ↦ ?_⟩
    calc ∑ y : C, P x.1 y.1
        = ∑ y ∈ C, P x.1 y := Finset.sum_coe_sort C (fun y ↦ P x.1 y)
      _ = ∑ y : R, P x.1 y :=
          Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ hno_exit x.1 x.2 y hy
      _ = 1 := hP.row_sum x.1
  have hQC_pow_eq : ∀ (k : ℕ) (x y : C), (Q_C ^ k) x y = (P ^ k) x.1 y.1 := by
    intro k
    induction k with
    | zero => intro x y; simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
    | succ k ih =>
      intro x y
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      calc ∑ w : C, (Q_C ^ k) x w * Q_C w y
          = ∑ w : C, (P ^ k) x.1 w.1 * P w.1 y.1 :=
            Finset.sum_congr rfl fun w _ ↦ by rw [ih x w]; rfl
        _ = ∑ w ∈ C, (P ^ k) x.1 w * P w y.1 :=
            Finset.sum_coe_sort C (fun w ↦ (P ^ k) x.1 w * P w y.1)
        _ = ∑ w : R, (P ^ k) x.1 w * P w y.1 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
            have h0 : (P ^ k) x.1 w = 0 := by
              by_contra hne
              have hpos : 0 < (P ^ k) x.1 w :=
                lt_of_le_of_ne (matrix_pow_nonneg hP.nonneg k x.1 w) (Ne.symm hne)
              exact hw ((hC w).mpr (reachableUnder_trans hP.nonneg ((hC x.1).mp x.2) ⟨k, hpos⟩))
            rw [h0, zero_mul]
  have hcomm_C : ∀ x y : C, ReachableUnder Q_C x y := by
    intro x y
    have hxz : ReachableUnder P x.1 z := hz x.1 ((hC x.1).mp x.2)
    have hzy : ReachableUnder P z y.1 := (hC y.1).mp y.2
    obtain ⟨k, hk⟩ := reachableUnder_trans hP.nonneg hxz hzy
    exact ⟨k, by rwa [hQC_pow_eq k x y]⟩
  obtain ⟨π_C, -, -, hπC_prob, hπC_stat, -⟩ :=
    exists_cesaro_cluster_stationary_subseq hQC_stoch (isProbDist_pi_single ⟨z, hz_mem⟩) tendsto_id
  refine ⟨hQC_stoch, ⟨π_C, hπC_prob, hπC_stat, fun π hπ_nn hπ_stat hπ_T y ↦ ?_⟩, fun s₀ ↦ ?_⟩
  · have hrest_stat : (fun w : C ↦ π w.1) ᵥ* Q_C = (fun w : C ↦ π w.1) := by
      ext w
      calc ((fun u : C ↦ π u.1) ᵥ* Q_C) w
          = ∑ u : C, π u.1 * P u.1 w.1 := rfl
        _ = ∑ u ∈ C, π u * P u w.1 := Finset.sum_coe_sort C (fun u ↦ π u * P u w.1)
        _ = ∑ u : R, π u * P u w.1 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun u _ huC ↦ ?_
            by_cases huT : u ∈ T
            · rw [hπ_T u huT, zero_mul]
            · rw [hother_no_enter u huT huC w.1 w.2, mul_zero]
        _ = (π ᵥ* P) w.1 := rfl
        _ = π w.1 := congrFun hπ_stat w.1
    set α := ∑ w ∈ C, π w
    by_cases hα0 : α = 0
    · have hall0 : ∀ w ∈ C, π w = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hπ_nn w).mp hα0
      rw [hall0 y.1 y.2, hα0, zero_mul]
    · have hα_pos : 0 < α := lt_of_le_of_ne (Finset.sum_nonneg fun w _ ↦ hπ_nn w) (Ne.symm hα0)
      let ρ : C → ℝ := fun w ↦ α⁻¹ * π w.1
      have hρ_prob : IsProbDist ρ := by
        refine ⟨fun w ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) (hπ_nn w.1), ?_⟩
        simp only [ρ, ← Finset.mul_sum, Finset.sum_coe_sort C π]
        exact inv_mul_cancel₀ hα_pos.ne'
      have hρ_stat : ρ ᵥ* Q_C = ρ := by
        ext w
        simp only [ρ, Matrix.vecMul, dotProduct, mul_assoc, ← Finset.mul_sum]
        exact congrArg (α⁻¹ * ·) (congrFun hrest_stat w)
      have hρ_eq : ρ = π_C :=
        eq_of_stationary_on_communicating hQC_stoch hcomm_C hρ_prob hπC_prob hρ_stat hπC_stat
      have hy := congrFun hρ_eq y
      simp only [ρ] at hy
      calc π y.1 = α * (α⁻¹ * π y.1) := by rw [mul_inv_cancel_left₀ hα_pos.ne']
        _ = α * π_C y := by rw [hy]
  · have hstep_mass : ∀ t : ℕ,
        ∑ y ∈ C, (P ^ (t + 1)) s₀ y =
          ∑ y ∈ C, (P ^ t) s₀ y + ∑ x ∈ T, (P ^ t) s₀ x * ∑ y ∈ C, P x y := fun t ↦ by
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hterm : ∀ x : R, ∑ y ∈ C, (P ^ t) s₀ x * P x y =
          (P ^ t) s₀ x * ∑ y ∈ C, P x y := fun x ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hterm]
      have hdisj : Disjoint C T := Finset.disjoint_left.mpr hC_disj_T
      have hsub : ∑ x : R, (P ^ t) s₀ x * ∑ y ∈ C, P x y =
          ∑ x ∈ C ∪ T, (P ^ t) s₀ x * ∑ y ∈ C, P x y := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
        rw [Finset.mem_union, not_or] at hx
        have h0 : ∑ y ∈ C, P x y = 0 :=
          Finset.sum_eq_zero fun y hy ↦ hother_no_enter x hx.2 hx.1 y hy
        rw [h0, mul_zero]
      rw [hsub, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have h1 : ∑ y ∈ C, P x y = 1 := by
        calc ∑ y ∈ C, P x y = ∑ y : R, P x y :=
              Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ hno_exit x hx y hy
          _ = 1 := hP.row_sum x
      rw [h1, mul_one]
    have hmass_eq : ∀ t : ℕ,
        ∑ y ∈ C, (P ^ t) s₀ y =
          (if s₀ ∈ C then (1 : ℝ) else 0) +
            ∑ x ∈ T, (∑ k ∈ Finset.range t, (P ^ k) s₀ x) * ∑ y ∈ C, P x y := by
      intro t
      induction t with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, Matrix.one_apply]
        by_cases hs₀ : s₀ ∈ C <;> simp [hs₀]
      | succ t ih =>
        rw [hstep_mass t, ih, add_assoc]
        congr 1
        simp_rw [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]
    have htend_mass : Tendsto (fun t : ℕ ↦ ∑ y ∈ C, (P ^ t) s₀ y) atTop
        (𝓝 ((if s₀ ∈ C then (1 : ℝ) else 0) +
          ∑ x ∈ T, (∑' k : ℕ, (P ^ k) s₀ x) * ∑ y ∈ C, P x y)) := by
      simp_rw [hmass_eq]
      refine tendsto_const_nhds.add (tendsto_sum_finset fun x hx ↦ ?_)
      exact ((hsumP s₀ x hx).hasSum.tendsto_sum_nat).mul_const _
    have hces := htend_mass.cesaro
    have hsucc : Tendsto (fun N : ℕ ↦ N + 1) atTop atTop :=
      StrictMono.tendsto_atTop fun _ _ h ↦ Nat.add_lt_add_right h 1
    exact hces.comp hsucc

end Papers.arxiv_2406_06312

end
