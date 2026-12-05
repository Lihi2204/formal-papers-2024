module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muideen Adegoke, Lateef O. Jolaoso,
   Mardiyyah Oduwole, "A robust regularized extreme learning machine for regression problems
   based on self-adaptive accelerated extra-gradient algorithm", arXiv:2401.15425 (v1),
   https://arxiv.org/abs/2401.15425. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Mathematical Tools for the General Adaptive Accelerated Extra-Gradient Method

Supporting real inner-product identities, Hilbert metric projection characterizations, the
Alvarez–Attouch inertial sequence convergence lemma, Minty's variational inequality lemma, Q-linear
and R-linear convergence bridges, and strongly pseudomonotone operator uniqueness used in the
convergence analysis of the general adaptive accelerated extra-gradient method.

## Main declarations

- `Papers.«arxiv-2401.15425».norm_add_sq_le_add_two_inner`,
  `Papers.«arxiv-2401.15425».norm_sub_sq_eq`,
  `Papers.«arxiv-2401.15425».norm_affine_comb_sq`,
  `Papers.«arxiv-2401.15425».norm_convex_comb_sq`,
  `Papers.«arxiv-2401.15425».norm_sub_sq_le_two_mul_add`: real inner-product, affine/convex
  combination, and squared triangle inequalities.
- `Papers.«arxiv-2401.15425».hilbertProjection_dist_le`,
  `Papers.«arxiv-2401.15425».lipschitzWith_hilbertProjection`,
  `Papers.«arxiv-2401.15425».eq_hilbertProjection_iff_ge`,
  `Papers.«arxiv-2401.15425».norm_hilbertProjection_sub_sq_le`: metric projection optimality,
  non-expansiveness, obtuse-angle characterization, and squared-distance contraction.
- `Papers.«arxiv-2401.15425».alvarez_attouch_tendsto`: Alvarez–Attouch inertial convergence lemma
  for nonnegative real sequences.
- `Papers.«arxiv-2401.15425».isVariationalInequalitySol_iff_minty`: Minty's variational
  inequality equivalence for continuous monotone operators on convex sets.
- `Papers.«arxiv-2401.15425».ConvergesQLinearlyToPaper`,
  `Papers.«arxiv-2401.15425».convergesQLinearlyToPaper_def`,
  `Papers.«arxiv-2401.15425».convergesQLinearlyToPaper_iff`,
  `Papers.«arxiv-2401.15425».ConvergesRLinearlyToPaper`,
  `Papers.«arxiv-2401.15425».convergesRLinearlyToPaper_def`,
  `Papers.«arxiv-2401.15425».convergesRLinearlyToPaper_iff`,
  `Papers.«arxiv-2401.15425».convergesQLinearlyToPaper_iff_exists_optimization`,
  `Papers.«arxiv-2401.15425».convergesRLinearlyToPaper_iff_optimization`,
  `Papers.«arxiv-2401.15425».ConvergesQLinearlyToPaper.convergesRLinearlyToPaper`,
  `Papers.«arxiv-2401.15425».ConvergesRLinearlyToPaper.tendsto`: Q-linear and R-linear
  convergence definitions and equivalences with `Optimization.ConvergesQLinearlyTo` and
  `Optimization.ConvergesRLinearlyTo`.
- `Papers.«arxiv-2401.15425».IsStronglyPseudomonotoneOn`,
  `Papers.«arxiv-2401.15425».isStronglyPseudomonotoneOn_def`,
  `Papers.«arxiv-2401.15425».isStronglyPseudomonotoneOn_iff`,
  `Papers.«arxiv-2401.15425».isStronglyPseudomonotoneOn_of_isStronglyMonotoneOperatorOn`,
  `Papers.«arxiv-2401.15425».eq_of_isVariationalInequalitySol_of_isStronglyPseudomonotoneOn`:
  `κ`-strongly pseudomonotone operators, bridge from strong monotonicity, and uniqueness of
  variational inequality solutions.

## Source correspondence

Anchored to `New_article.tex` (`arXiv:2401.15425v1`):

- Section 2.3 (Subsection "Mathematical tools", lines 207–253): inner-product and convex
  combination identities (`norm_add_sq_le_add_two_inner`, `norm_sub_sq_eq`,
  `norm_convex_comb_sq`, `norm_affine_comb_sq`, `norm_sub_sq_le_two_mul_add`), metric projection
  properties and `\label{proj}` (`hilbertProjection_dist_le`, `lipschitzWith_hilbertProjection`,
  `eq_hilbertProjection_iff_ge`, `norm_hilbertProjection_sub_sq_le`), Alvarez–Attouch lemma
  (`alvarez_attouch_tendsto`), Minty's lemma `\label{viplemma}`
  (`isVariationalInequalitySol_iff_minty`), and Q-linear / R-linear convergence definitions
  (`ConvergesQLinearlyToPaper`, `ConvergesRLinearlyToPaper`).
- Section 3.3 (Subsection "Linear convergence result", line 457): `κ`-strongly pseudomonotone
  operators (`IsStronglyPseudomonotoneOn`,
  `isStronglyPseudomonotoneOn_of_isStronglyMonotoneOperatorOn`,
  `eq_of_isVariationalInequalitySol_of_isStronglyPseudomonotoneOn`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2401_15425

/-! ### Inner-product and convex-combination identities -/

section NormedGroupIdentities

variable {E : Type*} [NormedAddCommGroup E]

/-- In any normed additive commutative group `E`, the squared norm of `x - z` satisfies
`‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2`. -/
theorem norm_sub_sq_le_two_mul_add (x y z : E) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
  have hsq : ‖x - z‖ ^ 2 ≤ (‖x - y‖ + ‖y - z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  linarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]

end NormedGroupIdentities

section InnerProductIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space `E`, `‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * inner ℝ y (x + y)`. -/
theorem norm_add_sq_le_add_two_inner (x y : E) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * inner ℝ y (x + y) := by
  have hsub : ‖x‖ ^ 2 = ‖(x + y) - y‖ ^ 2 := by rw [add_sub_cancel_right]
  rw [norm_sub_sq_real, real_inner_comm y (x + y)] at hsub
  linarith [sq_nonneg ‖y‖]

/-- Squared norm expansion for differences in a real inner product space `E`:
`‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2`. -/
theorem norm_sub_sq_eq (x y : E) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 :=
  norm_sub_sq_real x y

/-- Affine combination squared-norm identity in a real inner product space `E`: for every `t : ℝ`,
`‖t • x + (1 - t) • y‖ ^ 2 = t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2`. -/
theorem norm_affine_comb_sq (t : ℝ) (x y : E) :
    ‖t • x + (1 - t) • y‖ ^ 2 =
      t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, norm_sub_sq_eq]
  rw [mul_pow, mul_pow, sq_abs t, sq_abs (1 - t)]
  ring

/-- Convex combination squared-norm identity in a real inner product space `E` for
`t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem norm_convex_comb_sq (t : Set.Icc (0 : ℝ) 1) (x y : E) :
    ‖(t : ℝ) • x + (1 - (t : ℝ)) • y‖ ^ 2 =
      (t : ℝ) * ‖x‖ ^ 2 + (1 - (t : ℝ)) * ‖y‖ ^ 2 - (t : ℝ) * (1 - (t : ℝ)) * ‖x - y‖ ^ 2 :=
  norm_affine_comb_sq t x y

end InnerProductIdentities

/-! ### Metric projection properties -/

section MetricProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nearest-point distance optimality of `GameTheory.hilbertProjection` onto a nonempty complete
convex subset `K` of a real inner product space `E`. -/
theorem hilbertProjection_dist_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : E) {y : E} (hy : y ∈ K) :
    ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ ≤ ‖x - y‖ := by
  rw [GameTheory.norm_sub_hilbertProjection_eq_iInf]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨y, hy⟩ : ↥K)

/-- Non-expansiveness (`1`-Lipschitz continuity) of `GameTheory.hilbertProjection`. -/
theorem lipschitzWith_hilbertProjection (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) :
    LipschitzWith 1 (GameTheory.hilbertProjection K hne hcomp hconv) :=
  GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv

/-- Variational characterization of `GameTheory.hilbertProjection`: `u` equals the projection of
`x` onto `K` if and only if `u ∈ K` and `0 ≤ inner ℝ (x - u) (u - w)` for all `w ∈ K`. -/
theorem eq_hilbertProjection_iff_ge {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {x u : E} :
    u = GameTheory.hilbertProjection K hne hcomp hconv x ↔
      u ∈ K ∧ ∀ w ∈ K, 0 ≤ inner ℝ (x - u) (u - w) := by
  rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  have hneg : u - w = -(w - u) := by abel
  rw [hneg, inner_neg_right, neg_nonneg]

/-- Squared-distance contraction inequality for `GameTheory.hilbertProjection`: for every
`u ∈ K`, `‖P x - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - ‖x - P x‖ ^ 2`. -/
theorem norm_hilbertProjection_sub_sq_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : E) {u : E} (hu : u ∈ K) :
    ‖GameTheory.hilbertProjection K hne hcomp hconv x - u‖ ^ 2 ≤
      ‖x - u‖ ^ 2 - ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ ^ 2 := by
  set p := GameTheory.hilbertProjection K hne hcomp hconv x
  have hchar : 0 ≤ inner ℝ (x - p) (p - u) :=
    ((eq_hilbertProjection_iff_ge hne hcomp hconv).mp rfl).2 u hu
  have hsplit : x - u = (x - p) + (p - u) := by abel
  have hexp : ‖x - u‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * inner ℝ (x - p) (p - u) + ‖p - u‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  linarith

end MetricProjection

/-! ### Alvarez–Attouch inertial convergence lemma -/

section AlvarezAttouch

/-- **Alvarez–Attouch inertial convergence lemma**: if nonnegative sequences `φ, α, ψ : ℕ → ℝ`
satisfy `0 ≤ α n ≤ αBar < 1` for `n ≥ 1`, `Summable ψ`, and
`φ (n + 1) ≤ φ n + α n * (φ n - φ (n - 1)) + ψ n` for all `n ≥ 1`, then `φ` converges to a finite
real limit. -/
theorem alvarez_attouch_tendsto {φ α ψ : ℕ → ℝ} {αBar : ℝ}
    (hφ : ∀ n, 0 ≤ φ n)
    (hα : ∀ n ≥ 1, 0 ≤ α n ∧ α n ≤ αBar)
    (hαBar : αBar < 1)
    (hψ_nn : ∀ n, 0 ≤ ψ n)
    (hψ_sum : Summable ψ)
    (hrec : ∀ n ≥ 1, φ (n + 1) ≤ φ n + α n * (φ n - φ (n - 1)) + ψ n) :
    ∃ l : ℝ, Filter.Tendsto φ Filter.atTop (𝓝 l) := by
  let δ : ℕ → ℝ := fun n ↦ max 0 (φ n - φ (n - 1))
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ le_max_left 0 _
  have hαBar_nn : 0 ≤ αBar := le_trans (hα 1 le_rfl).1 (hα 1 le_rfl).2
  have h1αBar : 0 < 1 - αBar := sub_pos.mpr hαBar
  have hδ_step : ∀ k : ℕ, δ (k + 2) ≤ αBar * δ (k + 1) + ψ (k + 1) := by
    intro k
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hα_k := hα (k + 1) hk1
    have hrec_k := hrec (k + 1) hk1
    simp only [Nat.add_sub_cancel] at hrec_k
    have hdiff : φ (k + 1) - φ k ≤ δ (k + 1) := le_max_right 0 _
    have hmul : α (k + 1) * (φ (k + 1) - φ k) ≤ αBar * δ (k + 1) :=
      calc α (k + 1) * (φ (k + 1) - φ k)
          ≤ α (k + 1) * δ (k + 1) := mul_le_mul_of_nonneg_left hdiff hα_k.1
        _ ≤ αBar * δ (k + 1) := mul_le_mul_of_nonneg_right hα_k.2 (hδ_nn (k + 1))
    have hpos : 0 ≤ αBar * δ (k + 1) + ψ (k + 1) :=
      add_nonneg (mul_nonneg hαBar_nn (hδ_nn (k + 1))) (hψ_nn (k + 1))
    refine max_le hpos ?_
    simpa [Nat.add_assoc] using
      (by linarith : φ (k + 1 + 1) - φ (k + 1) ≤ αBar * δ (k + 1) + ψ (k + 1))
  have hψ1_sum : Summable (fun k ↦ ψ (k + 1)) := (summable_nat_add_iff 1).mpr hψ_sum
  have hδ1_bdd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, δ (k + 1) ≤ (δ 1 + ∑' k, ψ (k + 1)) / (1 - αBar) := by
    intro N
    have hsum_step : ∑ k ∈ Finset.range N, δ (k + 2) ≤
        αBar * (∑ k ∈ Finset.range N, δ (k + 1)) + ∑ k ∈ Finset.range N, ψ (k + 1) := by
      calc ∑ k ∈ Finset.range N, δ (k + 2)
          ≤ ∑ k ∈ Finset.range N, (αBar * δ (k + 1) + ψ (k + 1)) :=
              Finset.sum_le_sum fun k _ ↦ hδ_step k
        _ = αBar * (∑ k ∈ Finset.range N, δ (k + 1)) + ∑ k ∈ Finset.range N, ψ (k + 1) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hshift : δ 1 + ∑ k ∈ Finset.range N, δ (k + 2) =
        (∑ k ∈ Finset.range N, δ (k + 1)) + δ (N + 1) := by
      have h1 : ∑ k ∈ Finset.range (N + 1), δ (k + 1) =
          δ 1 + ∑ k ∈ Finset.range N, δ (k + 2) := by
        rw [Finset.sum_range_succ']
        ring
      rw [← h1, Finset.sum_range_succ]
    have hψ_le : ∑ k ∈ Finset.range N, ψ (k + 1) ≤ ∑' k, ψ (k + 1) :=
      hψ1_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hψ_nn (k + 1)
    have hdn : 0 ≤ δ (N + 1) := hδ_nn (N + 1)
    rw [le_div_iff₀ h1αBar]
    linarith
  have hδ1_sum : Summable (fun k ↦ δ (k + 1)) :=
    summable_of_sum_range_le (fun k ↦ hδ_nn (k + 1)) hδ1_bdd
  have hδ2_sum : Summable (fun k ↦ δ (k + 2)) := (summable_nat_add_iff 1).mpr hδ1_sum
  let v : ℕ → ℝ := fun k ↦ φ (k + 1) - ∑ j ∈ Finset.range k, δ (j + 2)
  have hv_anti : Antitone v := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    dsimp only [v]
    rw [Finset.sum_range_succ]
    have hle : φ (k + 2) - φ (k + 1) ≤ δ (k + 2) := le_max_right 0 _
    linarith
  have hv_bdd : BddBelow (Set.range v) := by
    refine ⟨-(∑' j, δ (j + 2)), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [v]
    have hsum_le : ∑ j ∈ Finset.range k, δ (j + 2) ≤ ∑' j, δ (j + 2) :=
      hδ2_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hδ_nn (j + 2)
    linarith [hφ (k + 1)]
  have hv_lim : Filter.Tendsto v Filter.atTop (𝓝 (⨅ k, v k)) :=
    tendsto_atTop_ciInf hv_anti hv_bdd
  have hsum_lim : Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.range k, δ (j + 2)) Filter.atTop
      (𝓝 (∑' j, δ (j + 2))) :=
    hδ2_sum.hasSum.tendsto_sum_nat
  have hφ1_lim : Filter.Tendsto (fun k ↦ φ (k + 1)) Filter.atTop
      (𝓝 ((⨅ k, v k) + ∑' j, δ (j + 2))) := by
    have hadd := hv_lim.add hsum_lim
    simpa [v] using hadd
  exact ⟨(⨅ k, v k) + ∑' j, δ (j + 2), (Filter.tendsto_add_atTop_iff_nat 1).mp hφ1_lim⟩

end AlvarezAttouch

/-! ### Minty's variational inequality lemma -/

section Minty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Minty's variational inequality lemma**: if `K` is convex, `F` is monotone and continuous on
`K`, and `p ∈ K`, then `p` solves the variational inequality for `F` on `K` if and only if
`0 ≤ inner ℝ (F x) (x - p)` for all `x ∈ K`. -/
theorem isVariationalInequalitySol_iff_minty {K : Set E} (hconv : Convex ℝ K) {F : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn K F) (hcont : ContinuousOn F K)
    {p : E} (hp : p ∈ K) :
    GameTheory.IsVariationalInequalitySol K F p ↔ ∀ x ∈ K, 0 ≤ inner ℝ (F x) (x - p) := by
  rw [GameTheory.isVariationalInequalitySol_iff_minty hconv hmono hcont]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp, h⟩⟩

end Minty

/-! ### Q-linear and R-linear convergence -/

section LinearConvergence

variable {E : Type*} [NormedAddCommGroup E]

/-- A sequence `s : ℕ → E` converges Q-linearly to `sStar` if there exist `α ∈ (0, 1)`, `ρ > 0`,
and `n₀ > 0` such that `‖s (n + 1) - sStar‖ ≤ α * ‖s n - sStar‖` for all `n ≥ n₀`. -/
def ConvergesQLinearlyToPaper (s : ℕ → E) (sStar : E) : Prop :=
  ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ > 0, ∃ n₀ : ℕ,
    0 < n₀ ∧ ∀ n ≥ n₀, ‖s (n + 1) - sStar‖ ≤ α * ‖s n - sStar‖

/-- Definitional unfolding of `ConvergesQLinearlyToPaper`. -/
lemma convergesQLinearlyToPaper_def (s : ℕ → E) (sStar : E) :
    ConvergesQLinearlyToPaper s sStar =
      (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ > 0, ∃ n₀ : ℕ,
        0 < n₀ ∧ ∀ n ≥ n₀, ‖s (n + 1) - sStar‖ ≤ α * ‖s n - sStar‖) :=
  rfl

/-- Logical equivalence unfolding `ConvergesQLinearlyToPaper`. -/
@[simp, grind =]
lemma convergesQLinearlyToPaper_iff {s : ℕ → E} {sStar : E} :
    ConvergesQLinearlyToPaper s sStar ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ > 0, ∃ n₀ : ℕ,
        0 < n₀ ∧ ∀ n ≥ n₀, ‖s (n + 1) - sStar‖ ≤ α * ‖s n - sStar‖ :=
  Iff.rfl

/-- A sequence `s : ℕ → E` converges R-linearly to `sStar` if there exist `α ∈ (0, 1)`, `ρ > 0`,
and `n₀ > 0` such that `‖s n - sStar‖ ≤ ρ * α ^ n` for all `n ≥ n₀`. -/
def ConvergesRLinearlyToPaper (s : ℕ → E) (sStar : E) : Prop :=
  ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ > 0, ∃ n₀ : ℕ,
    0 < n₀ ∧ ∀ n ≥ n₀, ‖s n - sStar‖ ≤ ρ * α ^ n

/-- Definitional unfolding of `ConvergesRLinearlyToPaper`. -/
lemma convergesRLinearlyToPaper_def (s : ℕ → E) (sStar : E) :
    ConvergesRLinearlyToPaper s sStar =
      (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ > 0, ∃ n₀ : ℕ,
        0 < n₀ ∧ ∀ n ≥ n₀, ‖s n - sStar‖ ≤ ρ * α ^ n) :=
  rfl

/-- Logical equivalence unfolding `ConvergesRLinearlyToPaper`. -/
@[simp, grind =]
lemma convergesRLinearlyToPaper_iff {s : ℕ → E} {sStar : E} :
    ConvergesRLinearlyToPaper s sStar ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ > 0, ∃ n₀ : ℕ,
        0 < n₀ ∧ ∀ n ≥ n₀, ‖s n - sStar‖ ≤ ρ * α ^ n :=
  Iff.rfl

/-- `ConvergesQLinearlyToPaper s sStar` holds if and only if there exists `α : ℝ` such that
`Optimization.ConvergesQLinearlyTo s sStar α`. -/
theorem convergesQLinearlyToPaper_iff_exists_optimization {s : ℕ → E} {sStar : E} :
    ConvergesQLinearlyToPaper s sStar ↔ ∃ α, Optimization.ConvergesQLinearlyTo s sStar α := by
  simp only [convergesQLinearlyToPaper_iff, Optimization.convergesQLinearlyTo_iff,
    Filter.eventually_atTop, dist_eq_norm]
  constructor
  · rintro ⟨α, hα, _, _, n₀, _, h⟩
    exact ⟨α, hα.1, hα.2, n₀, h⟩
  · rintro ⟨α, hα0, hα1, N, hN⟩
    exact ⟨α, ⟨hα0, hα1⟩, 1, one_pos, max N 1, lt_of_lt_of_le zero_lt_one (le_max_right N 1),
      fun n hn ↦ hN n ((le_max_left N 1).trans hn)⟩

/-- `ConvergesRLinearlyToPaper s sStar` holds if and only if
`Optimization.ConvergesRLinearlyTo s sStar`. -/
theorem convergesRLinearlyToPaper_iff_optimization {s : ℕ → E} {sStar : E} :
    ConvergesRLinearlyToPaper s sStar ↔ Optimization.ConvergesRLinearlyTo s sStar := by
  rw [convergesRLinearlyToPaper_iff, Optimization.convergesRLinearlyTo_iff_exists_norm_le]
  constructor
  · rintro ⟨α, hα, ρ, hρ, n₀, _, h⟩
    exact ⟨α, hα, ρ, hρ, n₀, h⟩
  · rintro ⟨α, hα, ρ, hρ, n₀, h⟩
    exact ⟨α, hα, ρ, hρ, max n₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right n₀ 1),
      fun n hn ↦ h n ((le_max_left n₀ 1).trans hn)⟩

/-- Every Q-linearly convergent sequence in the sense of `ConvergesQLinearlyToPaper` converges
R-linearly in the sense of `ConvergesRLinearlyToPaper`. -/
theorem ConvergesQLinearlyToPaper.convergesRLinearlyToPaper {s : ℕ → E} {sStar : E}
    (hs : ConvergesQLinearlyToPaper s sStar) : ConvergesRLinearlyToPaper s sStar := by
  obtain ⟨α, hq⟩ := convergesQLinearlyToPaper_iff_exists_optimization.mp hs
  exact convergesRLinearlyToPaper_iff_optimization.mpr hq.convergesRLinearlyTo

/-- Every R-linearly convergent sequence in the sense of `ConvergesRLinearlyToPaper` converges
strongly to its limit `sStar`. -/
theorem ConvergesRLinearlyToPaper.tendsto {s : ℕ → E} {sStar : E}
    (hs : ConvergesRLinearlyToPaper s sStar) :
    Filter.Tendsto s Filter.atTop (𝓝 sStar) :=
  (convergesRLinearlyToPaper_iff_optimization.mp hs).tendsto

end LinearConvergence

/-! ### Strongly pseudomonotone operators -/

section StronglyPseudomonotone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `F : E → E` is `κ`-strongly pseudomonotone on `S : Set E` if `0 < κ` and for all
`x, y ∈ S`, `0 ≤ inner ℝ (F x) (y - x)` implies `κ * ‖x - y‖ ^ 2 ≤ inner ℝ (F y) (y - x)`. -/
def IsStronglyPseudomonotoneOn (S : Set E) (κ : ℝ) (F : E → E) : Prop :=
  0 < κ ∧ ∀ x ∈ S, ∀ y ∈ S, 0 ≤ inner ℝ (F x) (y - x) → κ * ‖x - y‖ ^ 2 ≤ inner ℝ (F y) (y - x)

/-- Definitional unfolding of `IsStronglyPseudomonotoneOn`. -/
lemma isStronglyPseudomonotoneOn_def (S : Set E) (κ : ℝ) (F : E → E) :
    IsStronglyPseudomonotoneOn S κ F =
      (0 < κ ∧ ∀ x ∈ S, ∀ y ∈ S,
        0 ≤ inner ℝ (F x) (y - x) → κ * ‖x - y‖ ^ 2 ≤ inner ℝ (F y) (y - x)) :=
  rfl

/-- Logical equivalence unfolding `IsStronglyPseudomonotoneOn`. -/
@[simp, grind =]
lemma isStronglyPseudomonotoneOn_iff {S : Set E} {κ : ℝ} {F : E → E} :
    IsStronglyPseudomonotoneOn S κ F ↔
      0 < κ ∧ ∀ x ∈ S, ∀ y ∈ S,
        0 ≤ inner ℝ (F x) (y - x) → κ * ‖x - y‖ ^ 2 ≤ inner ℝ (F y) (y - x) :=
  Iff.rfl

/-- Every `κ`-strongly monotone operator on `S` with `0 < κ` is `κ`-strongly pseudomonotone on
`S`. -/
theorem isStronglyPseudomonotoneOn_of_isStronglyMonotoneOperatorOn {S : Set E} {κ : ℝ}
    {F : E → E} (hκ : 0 < κ) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn S κ F) :
    IsStronglyPseudomonotoneOn S κ F := by
  refine ⟨hκ, fun x hx y hy hfx ↦ ?_⟩
  have hm := GameTheory.isStronglyMonotoneOperatorOn_iff.mp hstrong y hy x hx
  rw [norm_sub_rev, inner_sub_left] at hm
  linarith

/-- Uniqueness of variational inequality solutions for `κ`-strongly pseudomonotone operators: if
`F` is `κ`-strongly pseudomonotone on `K`, any two solutions `x₁, x₂` of `VI(K, F)` are equal. -/
theorem eq_of_isVariationalInequalitySol_of_isStronglyPseudomonotoneOn {K : Set E} {κ : ℝ}
    {F : E → E} (hsp : IsStronglyPseudomonotoneOn K κ F) {x₁ x₂ : E}
    (hx₁ : GameTheory.IsVariationalInequalitySol K F x₁)
    (hx₂ : GameTheory.IsVariationalInequalitySol K F x₂) :
    x₁ = x₂ := by
  by_contra hne
  have h1 : κ * ‖x₁ - x₂‖ ^ 2 ≤ inner ℝ (F x₂) (x₂ - x₁) :=
    hsp.2 x₁ hx₁.mem x₂ hx₂.mem (hx₁.inner_nonneg hx₂.mem)
  have h2 : 0 ≤ inner ℝ (F x₂) (x₁ - x₂) := hx₂.inner_nonneg hx₁.mem
  have hneg : x₂ - x₁ = -(x₁ - x₂) := by abel
  rw [hneg, inner_neg_right] at h1
  have hpos : 0 < κ * ‖x₁ - x₂‖ ^ 2 :=
    mul_pos hsp.1 (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  linarith

end StronglyPseudomonotone

end Papers.arxiv_2401_15425
