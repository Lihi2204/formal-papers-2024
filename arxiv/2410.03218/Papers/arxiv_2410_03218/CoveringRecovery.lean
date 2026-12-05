module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Javad Lavaei, "Prevailing
   against Adversarial Noncentral Disturbances: Exact Recovery of Linear Systems with the
   $l_1$-norm Estimator", arXiv:2410.03218 (v1), https://arxiv.org/abs/2410.03218, DOI:
   https://doi.org/10.23919/ACC63710.2025.11107807. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2410_03218.SignedSumBound

/-!
# Sphere Covering Number (`Lemma 5`) and Exact Recovery under Sign-Restricted Attacks (`Theorem 2`)

This module proves the volumetric upper bound on the $\epsilon$-covering number of the Euclidean
unit sphere $\mathbb{S}^{d-1}$ (`Lemma 5`, `covering`), the Lipschitz perturbation estimate for
$\sum_{t=0}^{T-1} z_t^i(y)$ (`eq. againsub`), the exponential trajectory-norm tail bound, and
finite-time exact recovery of the $l_1$-norm estimator under sign-restricted adversarial
disturbances (`Theorem 2`, `time`, `eq. timeeq`).

## Main declarations

* `Papers.arxiv_2410_03218.sphere_covering_number_le`: covering number bound
  $\mathcal{N}_\epsilon(\mathbb{S}^{d-1}) \le (1 + 2/\epsilon)^d$ (`Lemma 5`, `covering`).
* `Papers.arxiv_2410_03218.zVar_sum_sub_ge_of_dist_le`: Lipschitz perturbation inequality for
  $\sum_{t < T} z_t^i(y)$ (`eq. againsub`).
* `Papers.arxiv_2410_03218.sum_norm_stateSeq_le`: deterministic $\ell^1$ trajectory bound under
  $\|A^*\|_2 < 1$.
* `Papers.arxiv_2410_03218.norm_sum_tail_bound`: exponential upper tail bound on
  $\|x_0\|_2 + \sum_{k < T} \|w_k\|_2$.
* `Papers.arxiv_2410_03218.exactRecovery_signRestricted`: high-probability finite-time exact
  recovery under Assumptions 1–5 (`Theorem 2`, `time`, `eq. timeeq`).
* `Papers.arxiv_2410_03218.achievesFiniteTimeExactRecovery_signRestricted`:
  `AchievesFiniteTimeExactRecovery` formulation of `Theorem 2` (`Definition 4`, `fer`).

## Source correspondence

* Lemma 5 (`covering`) and Theorem 2 (`time`, `eqs. timeeq`, `againsub`, `imbound`,
  `maybefinal`, `please`) in `ACC.tex` (arXiv:2410.03218v1).

## Formalization Notes

* `exactRecovery_signRestricted` retains explicit `p`-dependence
  (`not_inv_p_signRestricted_exactRecovery` in `ErrataCounterexample.lean`), tracks the `√d`
  Euclidean-norm sub-Gaussian factor in `norm_sum_tail_bound` (`ACC.tex:652`), and keeps explicit
  `max(1, ·)` guards on `τ = σ_w / λ` (`ACC.tex:669–673`), while preserving linear scaling in `d`
  and `log(1 / δ)` (`README.md#formalization-notes` §§2, 4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Metric
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section SphereCovering

/-- **Lemma 5** (`covering`): for `d ≥ 1` and `ε > 0`, the `ε`-covering number of the unit
sphere `𝕊^{d-1}` in `EuclideanSpace ℝ (Fin d)` is bounded above by `(1 + 2 / ε)^d`. -/
theorem sphere_covering_number_le (d : ℕ) [NeZero d] {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ⌊(1 + 2 / (ε : ℝ)) ^ d⌋₊ := by
  have hd_pos : 0 < d := NeZero.pos d
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε
  have hfin_rank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
    finrank_euclideanSpace_fin
  have hGamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  set c_vol : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hc_pos : 0 < c_vol := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) hGamma_pos
  have hfin_card : ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
      (C : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 →
      Metric.IsSeparated ε (C : Set (EuclideanSpace ℝ (Fin d))) →
      (C.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ d := by
    intro C hC_sub hC_sep
    have hdisj : (C : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
        (fun c ↦ Metric.ball c ((ε : ℝ) / 2)) := by
      intro c₁ hc₁ c₂ hc₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [Metric.mem_ball] at hx₁ hx₂
      have hdist : dist c₁ c₂ < (ε : ℝ) := by
        calc
          dist c₁ c₂ ≤ dist c₁ x + dist x c₂ := dist_triangle c₁ x c₂
          _ = dist x c₁ + dist x c₂ := by rw [dist_comm c₁ x]
          _ < (ε : ℝ) / 2 + (ε : ℝ) / 2 := add_lt_add hx₁ hx₂
          _ = (ε : ℝ) := add_halves _
      have hed : edist c₁ c₂ < (ε : ℝ≥0∞) := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr hdist
      exact not_lt_of_ge hed.le (hC_sep hc₁ hc₂ hne)
    have hsub_ball : (⋃ c ∈ C, Metric.ball c ((ε : ℝ) / 2)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 + (ε : ℝ) / 2) := by
      intro x hx
      simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hx ⊢
      obtain ⟨c, hc, hxc⟩ := hx
      have hc1 : dist c 0 = 1 := by
        have hmem := hC_sub hc
        simpa [Metric.mem_sphere] using hmem
      have htri := dist_triangle x c 0
      linarith
    have hvol_eq : volume (⋃ c ∈ C, Metric.ball c ((ε : ℝ) / 2)) =
        ∑ c ∈ C, volume (Metric.ball c ((ε : ℝ) / 2)) :=
      measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)
    have hvol_le : ∑ c ∈ C, volume (Metric.ball c ((ε : ℝ) / 2)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 + (ε : ℝ) / 2)) := by
      rw [← hvol_eq]
      exact measure_mono hsub_ball
    have hball_c : ∀ c : EuclideanSpace ℝ (Fin d),
        volume (Metric.ball c ((ε : ℝ) / 2)) =
          ENNReal.ofReal (((ε : ℝ) / 2) ^ d * c_vol) := by
      intro c
      rw [InnerProductSpace.volume_ball c ((ε : ℝ) / 2), hfin_rank,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hball_0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 + (ε : ℝ) / 2)) =
        ENNReal.ofReal ((1 + (ε : ℝ) / 2) ^ d * c_vol) := by
      rw [InnerProductSpace.volume_ball 0 (1 + (ε : ℝ) / 2), hfin_rank,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [hball_c] at hvol_le
    rw [hball_0, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
    have hmul_le : (C.card : ℝ) * ((ε : ℝ) / 2) ^ d ≤ (1 + (ε : ℝ) / 2) ^ d := by
      nlinarith [hc_pos]
    have hdiv_eq : (1 + (ε : ℝ) / 2) ^ d / ((ε : ℝ) / 2) ^ d = (1 + 2 / (ε : ℝ)) ^ d := by
      rw [← div_pow]
      congr 1
      field_simp [hε_pos.ne']
      ring
    rw [← hdiv_eq, le_div_iff₀ (by positivity)]
    exact hmul_le
  have hpack_le : Metric.packingNumber ε (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ⌊(1 + 2 / (ε : ℝ)) ^ d⌋₊ := by
    simp only [Metric.packingNumber, iSup_le_iff]
    intro S hS_sub hS_sep
    have hS_fin : S.Finite := by
      by_contra hinf
      obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 / (ε : ℝ)) ^ d)
      obtain ⟨C, hCS, hC_card⟩ := Set.Infinite.exists_subset_card_eq hinf n
      have hC_bound := hfin_card C (hCS.trans hS_sub) (hS_sep.mono hCS)
      rw [hC_card] at hC_bound
      linarith
    lift S to Finset (EuclideanSpace ℝ (Fin d)) using hS_fin
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (Nat.le_floor (hfin_card S hS_sub hS_sep))
  exact (Metric.coveringNumber_le_packingNumber ε _).trans hpack_le

/-- Existence of a finite internal `ε`-net `N` on the unit sphere `𝕊^{d-1}` (`d ≥ 1`, `ε > 0`)
with cardinality `|N| ≤ (1 + 2 / ε)^d` (`Lemma 5`, `covering`). -/
lemma exists_sphere_net (d : ℕ) [NeZero d] {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ y ∈ N, y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      (∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∃ y' ∈ N, dist y y' ≤ (ε : ℝ)) ∧
      (N.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ d := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hcov_le := sphere_covering_number_le d hε
  have hcov_ne_top : Metric.coveringNumber ε S ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hcov_le
  let M := Metric.minimalCover ε S
  have hM_fin : M.Finite := Metric.finite_minimalCover
  refine ⟨hM_fin.toFinset, ?_, ?_, ?_⟩
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    exact Metric.minimalCover_subset hy
  · intro y hy
    obtain ⟨y', hy'M, hdist⟩ := Metric.isCover_minimalCover hcov_ne_top hy
    refine ⟨y', hM_fin.mem_toFinset.mpr hy'M, ?_⟩
    simp only [Set.mem_ofPred_eq, edist_dist, ← ENNReal.ofReal_coe_nnreal] at hdist
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hdist
  · have henc : (hM_fin.toFinset.card : ℕ∞) ≤ (⌊(1 + 2 / (ε : ℝ)) ^ d⌋₊ : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset,
        Metric.encard_minimalCover hcov_ne_top]
      exact hcov_le
    exact (Nat.cast_le.mpr (Nat.cast_le.mp henc)).trans (Nat.floor_le (by positivity))

end SphereCovering

section LipschitzAndNormTail

variable {Ω : Type*} {d : ℕ}

/-- Deterministic Lipschitz perturbation bound for `∑_{t < T} z_t^i(y)` (`eq. againsub`). -/
lemma zVar_sum_sub_ge_of_dist_le (A_star : Matrix (Fin d) (Fin d) ℝ)
    (x0 : Ω → EuclideanSpace ℝ (Fin d)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ω : Ω) (i : Fin d) (y y' : EuclideanSpace ℝ (Fin d)) :
    -‖y - y'‖ * ∑ t ∈ Finset.range T, ‖stateSeq A_star x0 w t ω‖ ≤
      ∑ t ∈ Finset.range T,
        zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y -
      ∑ t ∈ Finset.range T,
        zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y' := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  set xt := stateSeq A_star x0 w t ω
  have hinner_diff : |inner ℝ (y - y') xt| ≤ ‖y - y'‖ * ‖xt‖ :=
    abs_real_inner_le_norm (y - y') xt
  by_cases hw0 : w t ω i = 0
  · rw [zVar_of_eq_zero hw0, zVar_of_eq_zero hw0]
    have hrev : -|inner ℝ (y - y') xt| ≤ |inner ℝ y xt| - |inner ℝ y' xt| := by
      have h1 : |inner ℝ y' xt| - |inner ℝ y xt| ≤ |inner ℝ (y - y') xt| := by
        rw [inner_sub_left, abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      linarith
    linarith
  · rw [zVar_of_ne_zero hw0, zVar_of_ne_zero hw0]
    have hsign_le : |Real.sign (w t ω i)| ≤ 1 := by
      rcases lt_trichotomy (w t ω i) 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    have hprod : |inner ℝ (y - y') xt * Real.sign (w t ω i)| ≤ |inner ℝ (y - y') xt| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hsign_le
    have hsub : inner ℝ y xt * Real.sign (w t ω i) - inner ℝ y' xt * Real.sign (w t ω i) =
        inner ℝ (y - y') xt * Real.sign (w t ω i) := by
      rw [inner_sub_left, sub_mul]
    rw [hsub]
    have hneg : -|inner ℝ (y - y') xt * Real.sign (w t ω i)| ≤
        inner ℝ (y - y') xt * Real.sign (w t ω i) := neg_abs_le _
    linarith

/-- Deterministic $\ell^1$ trajectory-norm bound under `‖A*‖ < 1` (`eq. againsub`). -/
lemma sum_norm_stateSeq_le (A_star : Matrix (Fin d) (Fin d) ℝ) (hA : IsStableMatrix A_star)
    (x0 : Ω → EuclideanSpace ℝ (Fin d)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range T, ‖stateSeq A_star x0 w t ω‖ ≤
      (1 - ‖A_star‖)⁻¹ * (‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖) := by
  set ρ : ℝ := ‖A_star‖
  have hρ0 : 0 ≤ ρ := norm_nonneg A_star
  have hρ1 : ρ < 1 := hA
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hgeom : ∀ n : ℕ, ∑ m ∈ Finset.range n, ρ ^ m ≤ (1 - ρ)⁻¹ := by
    intro n
    induction n with
    | zero => simp [h1ρ.le]
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have hid : ρ * (1 - ρ)⁻¹ + 1 = (1 - ρ)⁻¹ := by
        field_simp [h1ρ.ne']
        ring
      have hmul : ∑ k ∈ Finset.range n, ρ ^ (k + 1) = ρ * ∑ k ∈ Finset.range n, ρ ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, pow_zero]
      have : ρ * ∑ k ∈ Finset.range n, ρ ^ k ≤ ρ * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left ih hρ0
      linarith
  have hstep : ∀ t : ℕ, ‖stateSeq A_star x0 w t ω‖ ≤
      ρ ^ t * ‖x0 ω‖ + ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * ‖w k ω‖ := by
    intro t
    rw [stateSeq_eq_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc
        ‖Matrix.toEuclideanLin (A_star ^ t) (x0 ω)‖
          ≤ ‖(Matrix.toEuclideanLin (A_star ^ t)).toContinuousLinearMap‖ * ‖x0 ω‖ :=
            (Matrix.toEuclideanLin (A_star ^ t)).toContinuousLinearMap.le_opNorm _
        _ ≤ ρ ^ t * ‖x0 ω‖ :=
            mul_le_mul_of_nonneg_right (norm_toEuclideanLin_pow_le A_star t) (norm_nonneg _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      calc
        ‖Matrix.toEuclideanLin (A_star ^ (t - 1 - k)) (w k ω)‖
          ≤ ‖(Matrix.toEuclideanLin (A_star ^ (t - 1 - k))).toContinuousLinearMap‖ * ‖w k ω‖ :=
            (Matrix.toEuclideanLin (A_star ^ (t - 1 - k))).toContinuousLinearMap.le_opNorm _
        _ ≤ ρ ^ (t - 1 - k) * ‖w k ω‖ :=
            mul_le_mul_of_nonneg_right (norm_toEuclideanLin_pow_le A_star _) (norm_nonneg _)
  calc
    ∑ t ∈ Finset.range T, ‖stateSeq A_star x0 w t ω‖
      ≤ ∑ t ∈ Finset.range T,
          (ρ ^ t * ‖x0 ω‖ + ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * ‖w k ω‖) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = (∑ t ∈ Finset.range T, ρ ^ t) * ‖x0 ω‖ +
          ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * ‖w k ω‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (1 - ρ)⁻¹ * ‖x0 ω‖ +
          ∑ k ∈ Finset.range T, (∑ m ∈ Finset.range (T - 1 - k), ρ ^ m) * ‖w k ω‖ := by
        refine add_le_add (mul_le_mul_of_nonneg_right (hgeom T) (norm_nonneg _)) ?_
        have hswap : (∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, ρ ^ (t - 1 - k) * ‖w k ω‖) =
            ∑ k ∈ Finset.range T, (∑ m ∈ Finset.range (T - 1 - k), ρ ^ m) * ‖w k ω‖ := by
          rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ ↦ ρ ^ (p.1 - 1 - p.2) * ‖w p.2 ω‖)]
          have hright : (∑ k ∈ Finset.range T,
              (∑ m ∈ Finset.range (T - 1 - k), ρ ^ m) * ‖w k ω‖) =
              ∑ p ∈ (Finset.range T).sigma (fun k ↦ Finset.range (T - 1 - k)),
                ρ ^ p.2 * ‖w p.1 ω‖ := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
          rw [hright]
          refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - 1 - p.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨t, k⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
            omega
          · intro ⟨t₁, k₁⟩ hp₁ ⟨t₂, k₂⟩ hp₂ heq
            simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
            have hk : k₁ = k₂ := congr_arg Sigma.fst heq
            subst hk
            have hm : t₁ - 1 - k₁ = t₂ - 1 - k₁ := by
              simpa using congr_arg Sigma.snd heq
            have ht : t₁ = t₂ := by omega
            subst ht
            rfl
          · intro ⟨k, m⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            refine ⟨⟨k + 1 + m, k⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range]
              omega
            · have hsnd : k + 1 + m - 1 - k = m := by omega
              exact Sigma.ext rfl (heq_of_eq hsnd)
          · intro ⟨t, k⟩ _
            rfl
        rw [hswap]
    _ ≤ (1 - ρ)⁻¹ * ‖x0 ω‖ + ∑ k ∈ Finset.range T, (1 - ρ)⁻¹ * ‖w k ω‖ := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
        exact mul_le_mul_of_nonneg_right (hgeom _) (norm_nonneg _)
    _ = (1 - ρ)⁻¹ * (‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖) := by
        rw [← Finset.mul_sum, mul_add]

private lemma norm_exp_mgf_le_of_subgVec [MeasurableSpace Ω] [NeZero d]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V : Ω → EuclideanSpace ℝ (Fin d)} (hV_meas : Measurable V)
    (hV_subg : IsSubgaussianVec V ν) {σ_w : ℝ} (hσ : 0 < σ_w) (hV_norm : vecPsi2Norm V ν ≤ σ_w)
    (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * ‖V ω‖)) ν ∧
      ∫ ω, Real.exp (θ * ‖V ω‖) ∂ν ≤ 2 * Real.exp (θ ^ 2 * (d : ℝ) * σ_w ^ 2) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  set c : ℝ := 2 * Real.sqrt (d : ℝ) * σ_w
  have hc_pos : 0 < c := by positivity
  have hnorm_sq : ∀ ω, ‖V ω‖ ^ 2 = ∑ j : Fin d, (V ω j) ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hcoord_subg : ∀ j : Fin d,
      Integrable (fun ω ↦ Real.exp ((V ω j / (2 * σ_w)) ^ 2)) ν ∧
        ∫ ω, Real.exp ((V ω j / (2 * σ_w)) ^ 2) ∂ν ≤ 2 := by
    intro j
    let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have heq : (fun ω ↦ V ω j) = fun ω ↦ inner ℝ (V ω) ej := by
      ext ω
      simp [ej, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hsub_j : IsSubgaussian (fun ω ↦ V ω j) ν := by
      rw [heq]; exact hV_subg ej
    have hpsi_j : psi2Norm (fun ω ↦ V ω j) ν ≤ σ_w := by
      rw [heq]
      have h1 : ‖ej‖ ≤ 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [ej, Pi.single_apply]
      exact (psi2Norm_inner_le_vecPsi2Norm hV_subg h1).trans hV_norm
    have hc_j := mem_subgaussianSet_of_gt (c := 2 * σ_w) hsub_j (by linarith)
    exact ⟨hc_j.2.2.1, hc_j.2.2.2⟩
  let Φ : Ω → ℝ := fun ω ↦ Real.exp ((‖V ω‖ / c) ^ 2)
  have hΦ_pt : ∀ ω, Φ ω ≤
      ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * Real.exp ((V ω j / (2 * σ_w)) ^ 2) := by
    intro ω
    have hdiv_eq : (‖V ω‖ / c) ^ 2 =
        ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * (V ω j / (2 * σ_w)) ^ 2 := by
      rw [div_pow, hnorm_sq ω, Finset.sum_div]
      simp only [c, mul_pow, Real.sq_sqrt hd_pos.le]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hσ.ne', hd_pos.ne']
    have hconv := ConvexOn.map_sum_le convexOn_exp
      (t := (Finset.univ : Finset (Fin d)))
      (w := fun _ ↦ (1 : ℝ) / (d : ℝ))
      (p := fun j ↦ (V ω j / (2 * σ_w)) ^ 2)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Fintype.card_fin, hd_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    simpa [Φ, hdiv_eq] using hconv
  have hΦ_meas : Measurable Φ :=
    Real.continuous_exp.measurable.comp ((hV_meas.norm.div_const c).pow_const 2)
  have hsum_int : Integrable (fun ω ↦
      ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * Real.exp ((V ω j / (2 * σ_w)) ^ 2)) ν := by
    classical
    suffices h : ∀ s' : Finset (Fin d),
        Integrable (fun ω ↦ ∑ j ∈ s', ((1 : ℝ) / (d : ℝ)) * Real.exp ((V ω j / (2 * σ_w)) ^ 2)) ν
      from h Finset.univ
    intro s'
    induction s' using Finset.induction_on with
    | empty => simp
    | @insert j s'' hnot ih =>
      simp only [Finset.sum_insert hnot]
      exact ((hcoord_subg j).1.const_mul _).add ih
  have hΦ_int : Integrable Φ ν :=
    hsum_int.mono' hΦ_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hΦ_pt ω)
  have hΦ_mean : ∫ ω, Φ ω ∂ν ≤ 2 := by
    have hint_sum : ∫ ω, ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * Real.exp ((V ω j / (2 * σ_w)) ^ 2) ∂ν =
        ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * ∫ ω, Real.exp ((V ω j / (2 * σ_w)) ^ 2) ∂ν := by
      classical
      suffices h : ∀ s' : Finset (Fin d),
          ∫ ω, ∑ j ∈ s', ((1 : ℝ) / (d : ℝ)) * Real.exp ((V ω j / (2 * σ_w)) ^ 2) ∂ν =
            ∑ j ∈ s', ((1 : ℝ) / (d : ℝ)) * ∫ ω, Real.exp ((V ω j / (2 * σ_w)) ^ 2) ∂ν
        from h Finset.univ
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert j s'' hnot ih =>
        have hint_rest : Integrable
            (fun ω ↦ ∑ k ∈ s'', ((1 : ℝ) / (d : ℝ)) * Real.exp ((V ω k / (2 * σ_w)) ^ 2)) ν := by
          clear ih hnot
          induction s'' using Finset.induction_on with
          | empty => simp
          | @insert k s''' hnot' ih' =>
            simp only [Finset.sum_insert hnot']
            exact ((hcoord_subg k).1.const_mul _).add ih'
        simp only [Finset.sum_insert hnot]
        rw [integral_add ((hcoord_subg j).1.const_mul _) hint_rest, integral_const_mul, ih]
    calc
      ∫ ω, Φ ω ∂ν
        ≤ ∫ ω, ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * Real.exp ((V ω j / (2 * σ_w)) ^ 2) ∂ν :=
          integral_mono hΦ_int hsum_int hΦ_pt
      _ = ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * ∫ ω, Real.exp ((V ω j / (2 * σ_w)) ^ 2) ∂ν :=
          hint_sum
      _ ≤ ∑ _ : Fin d, ((1 : ℝ) / (d : ℝ)) * 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoord_subg j).2 (by positivity)
      _ = 2 := by
          simp [Finset.sum_const, Fintype.card_fin, hd_pos.ne']
  have hsq_comp : ∀ ω, Real.exp (θ * ‖V ω‖) ≤
      Real.exp (θ ^ 2 * (d : ℝ) * σ_w ^ 2) * Φ ω := by
    intro ω
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hc_eq : θ ^ 2 * (d : ℝ) * σ_w ^ 2 = (θ * c / 2) ^ 2 := by
      simp only [c]
      calc
        θ ^ 2 * (d : ℝ) * σ_w ^ 2 = θ ^ 2 * Real.sqrt (d : ℝ) ^ 2 * σ_w ^ 2 := by
          rw [Real.sq_sqrt hd_pos.le]
        _ = (θ * (2 * Real.sqrt (d : ℝ) * σ_w) / 2) ^ 2 := by ring
    rw [hc_eq]
    have hquad : θ * ‖V ω‖ ≤ (θ * c / 2) ^ 2 + (‖V ω‖ / c) ^ 2 := by
      have hid : (‖V ω‖ / c) * (θ * c / 2) * 2 = θ * ‖V ω‖ := by
        field_simp [hc_pos.ne']
      linarith only [sq_nonneg (‖V ω‖ / c - θ * c / 2), hid,
        show (‖V ω‖ / c - θ * c / 2) ^ 2 =
          (‖V ω‖ / c) ^ 2 - (‖V ω‖ / c) * (θ * c / 2) * 2 + (θ * c / 2) ^ 2 by ring]
    exact hquad
  have hint_main : Integrable (fun ω ↦ Real.exp (θ * ‖V ω‖)) ν :=
    (hΦ_int.const_mul _).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hV_meas.norm)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hsq_comp ω)
  refine ⟨hint_main, ?_⟩
  calc
    ∫ ω, Real.exp (θ * ‖V ω‖) ∂ν
      ≤ ∫ ω, Real.exp (θ ^ 2 * (d : ℝ) * σ_w ^ 2) * Φ ω ∂ν :=
        integral_mono hint_main (hΦ_int.const_mul _) hsq_comp
    _ = Real.exp (θ ^ 2 * (d : ℝ) * σ_w ^ 2) * ∫ ω, Φ ω ∂ν := integral_const_mul _ _
    _ ≤ Real.exp (θ ^ 2 * (d : ℝ) * σ_w ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left hΦ_mean (Real.exp_nonneg _)
    _ = 2 * Real.exp (θ ^ 2 * (d : ℝ) * σ_w ^ 2) := mul_comm _ _

/-- Exponential tail bound on `‖x_0‖ + ∑_{k < T} ‖w_k‖` under Assumption 2 (`d ≥ 1`). -/
theorem norm_sum_tail_bound [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [NeZero d]
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {σ_w : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (T : ℕ) :
    μ.real {ω | 4 * ((T : ℝ) + 1) * Real.sqrt (d : ℝ) * σ_w ≤
      ‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖} ≤
      Real.exp (-3 * ((T : ℝ) + 1)) := by
  let ℱ := canonicalFiltration hx0 hw
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hσ : 0 < σ_w := hpsi2.1
  set R : ℝ := 4 * ((T : ℝ) + 1) * Real.sqrt (d : ℝ) * σ_w
  set θ : ℝ := R / (2 * ((T : ℝ) + 1) * (d : ℝ) * σ_w ^ 2)
  have hθ_nonneg : 0 ≤ θ := by positivity
  set C_step : ℝ := 2 * Real.exp (θ ^ 2 * (d : ℝ) * σ_w ^ 2)
  have hC_pos : 0 < C_step := by positivity
  have hmgf_prod : ∀ m : ℕ,
      Integrable (fun ω ↦ Real.exp (θ * (‖x0 ω‖ + ∑ k ∈ Finset.range m, ‖w k ω‖))) μ ∧
        ∫ ω, Real.exp (θ * (‖x0 ω‖ + ∑ k ∈ Finset.range m, ‖w k ω‖)) ∂μ ≤ C_step ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, pow_one]
      exact norm_exp_mgf_le_of_subgVec hx0 hpsi2.2.1 hσ hpsi2.2.2.1 θ
    | succ m ih =>
      set f : Ω → ℝ := fun ω ↦ Real.exp (θ * (‖x0 ω‖ + ∑ k ∈ Finset.range m, ‖w k ω‖))
      set g : Ω → ℝ := fun ω ↦ Real.exp (θ * ‖w m ω‖)
      have hf_sm : StronglyMeasurable[ℱ m] f := by
        have hx0_le : MeasurableSpace.comap x0 inferInstance ≤ ℱ m :=
          le_trans le_sup_left (ℱ.mono (Nat.zero_le m))
        have hx0_m : Measurable[ℱ m] (fun ω ↦ ‖x0 ω‖) :=
          continuous_norm.measurable.comp ((comap_measurable x0).mono hx0_le le_rfl)
        have hsum_m : Measurable[ℱ m] (fun ω ↦ ∑ k ∈ Finset.range m, ‖w k ω‖) := by
          refine Finset.measurable_sum (Finset.range m) fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hwk_le : MeasurableSpace.comap (w k) inferInstance ≤ ℱ m :=
            le_trans (le_sup_of_le_right (le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl))
              (ℱ.mono (Nat.succ_le_of_lt hk))
          exact continuous_norm.measurable.comp ((comap_measurable (w k)).mono hwk_le le_rfl)
        exact (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hx0_m.add hsum_m))).stronglyMeasurable
      have hg_meas : Measurable g :=
        Real.continuous_exp.measurable.comp (measurable_const.mul (hw m).norm)
      have hfg_meas : Measurable (f * g) :=
        ((hf_sm.mono (ℱ.le m)).measurable).mul hg_meas
      have hfg_eq : (fun ω ↦ Real.exp (θ * (‖x0 ω‖ + ∑ k ∈ Finset.range (m + 1), ‖w k ω‖))) =
          f * g := by
        ext ω
        simp only [f, g, Pi.mul_apply, Finset.sum_range_succ, mul_add, Real.exp_add]
        ring
      let gN : ℕ → Ω → ℝ := fun N ω ↦ min (g ω) (N : ℝ)
      have hgN_meas : ∀ N : ℕ, Measurable (gN N) := fun N ↦ hg_meas.min measurable_const
      have hgN_nonneg : ∀ N ω, 0 ≤ gN N ω :=
        fun N _ ↦ le_min (Real.exp_nonneg _) (Nat.cast_nonneg N)
      have hfgN_int : ∀ N : ℕ, Integrable (f * gN N) μ := by
        intro N
        have hb := ih.1.bdd_mul (hgN_meas N).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (hgN_nonneg N ω)]
            exact min_le_right _ _)
        exact hb.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
      have hgN_int : ∀ N : ℕ, Integrable (gN N) μ := fun N ↦
        Integrable.of_bound (hgN_meas N).aestronglyMeasurable (N : ℝ)
          (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hgN_nonneg N ω)]; exact min_le_right _ _)
      have hfgN_mean : ∀ N : ℕ, ∫ ω, (f * gN N) ω ∂μ ≤ C_step ^ (m + 1 + 1) := by
        intro N
        have hpull := condExp_mul_of_stronglyMeasurable_left hf_sm (hfgN_int N) (hgN_int N)
        have hkern := condExp_ae_eq_integral_condExpKernel (ℱ.le m) (hgN_int N)
        have hae_g : ∀ᵐ ω₀ ∂μ, ∫ ω, gN N ω ∂(condExpKernel μ (ℱ m) ω₀) ≤ C_step := by
          filter_upwards [ae_of_ae_trim (ℱ.le m) (hpsi2.2.2.2 m)] with ω₀ ⟨hsub, hnorm⟩
          have hmgf := norm_exp_mgf_le_of_subgVec (hw m) hsub hσ hnorm θ
          have hgN_kern : Integrable (gN N) (condExpKernel μ (ℱ m) ω₀) :=
            Integrable.of_bound (hgN_meas N).aestronglyMeasurable (N : ℝ)
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (hgN_nonneg N ω)]; exact min_le_right _ _)
          calc
            ∫ ω, gN N ω ∂(condExpKernel μ (ℱ m) ω₀)
              ≤ ∫ ω, g ω ∂(condExpKernel μ (ℱ m) ω₀) :=
                integral_mono hgN_kern hmgf.1 (fun _ ↦ min_le_left _ _)
            _ ≤ C_step := hmgf.2
        have hce_le : μ[f * gN N | ℱ m] ≤ᵐ[μ] fun ω₀ ↦ f ω₀ * C_step := by
          filter_upwards [hpull, hkern, hae_g] with ω₀ h1 h2 h3
          rw [h1, Pi.mul_apply, h2]
          exact mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
        calc
          ∫ ω, (f * gN N) ω ∂μ
            = ∫ ω, μ[f * gN N | ℱ m] ω ∂μ := (integral_condExp (ℱ.le m)).symm
          _ ≤ ∫ ω, f ω * C_step ∂μ :=
              integral_mono_ae integrable_condExp (ih.1.mul_const _) hce_le
          _ = (∫ ω, f ω ∂μ) * C_step := integral_mul_const _ _
          _ ≤ C_step ^ (m + 1) * C_step := mul_le_mul_of_nonneg_right ih.2 hC_pos.le
          _ = C_step ^ (m + 1 + 1) := (pow_succ C_step (m + 1)).symm
      have hsup_eq : (fun ω ↦ ENNReal.ofReal ((f * g) ω)) =
          fun ω ↦ ⨆ N : ℕ, ENNReal.ofReal ((f * gN N) ω) := by
        ext ω
        simp only [Pi.mul_apply, gN]
        apply le_antisymm
        · obtain ⟨N, hN⟩ := exists_nat_ge (g ω)
          refine le_iSup_of_le N ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (le_min le_rfl hN) (Real.exp_nonneg _))
        · exact iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_nonneg _))
      have hlint_le : ∫⁻ ω, ENNReal.ofReal ((f * g) ω) ∂μ ≤
          ENNReal.ofReal (C_step ^ (m + 1 + 1)) := by
        rw [hsup_eq, lintegral_iSup
          (fun N ↦ (((hf_sm.mono (ℱ.le m)).measurable).mul (hgN_meas N)).ennreal_ofReal)
          (fun _ _ hmn ω ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (min_le_min le_rfl (Nat.cast_le.mpr hmn)) (Real.exp_nonneg _)))]
        refine iSup_le fun N ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hfgN_int N)
          (ae_of_all _ fun ω ↦ mul_nonneg (Real.exp_nonneg _) (hgN_nonneg N ω))]
        exact ENNReal.ofReal_le_ofReal (hfgN_mean N)
      have hfg_int : Integrable (f * g) μ := by
        refine ⟨hfg_meas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun ω ↦ by
            rw [Pi.mul_apply]
            exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
        exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
      rw [hfg_eq]
      refine ⟨hfg_int, ?_⟩
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ofReal_integral_eq_lintegral_ofReal hfg_int
          (ae_of_all _ fun ω ↦ by
            rw [Pi.mul_apply]
            exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      exact hlint_le
  have hprod_bound : ∫ ω, Real.exp (θ * (‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖)) ∂μ ≤
      C_step ^ (T + 1) :=
    (hmgf_prod T).2
  have hint_T : Integrable (fun ω ↦ Real.exp (θ * (‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖))) μ :=
    (hmgf_prod T).1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hint_T (Real.exp (θ * R))
  have hsub : {ω | R ≤ ‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖} ⊆
      {ω | Real.exp (θ * R) ≤ Real.exp (θ * (‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ_nonneg)
  have hC_pow : C_step ^ (T + 1) =
      2 ^ (T + 1) * Real.exp (θ ^ 2 * ((T : ℝ) + 1) * (d : ℝ) * σ_w ^ 2) := by
    simp only [C_step, mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have h2_le_exp : (2 : ℝ) ^ (T + 1) ≤ Real.exp ((T : ℝ) + 1) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (2 : ℝ) ^ (T + 1) ≤ (Real.exp 1) ^ (T + 1) := pow_le_pow_left₀ zero_le_two h2e _
      _ = Real.exp ((T + 1 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 (T + 1)).symm
      _ = Real.exp ((T : ℝ) + 1) := by push_cast; rw [mul_one]
  have hexp_ident : θ ^ 2 * ((T : ℝ) + 1) * (d : ℝ) * σ_w ^ 2 - θ * R = -4 * ((T : ℝ) + 1) := by
    simp only [θ, R]
    have hT1_ne : ((T : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hT1_ne, hd_pos.ne', hσ.ne']
    rw [Real.sq_sqrt hd_pos.le]
    ring
  calc
    μ.real {ω | R ≤ ‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖}
      = Real.exp (-(θ * R)) * (Real.exp (θ * R) *
          μ.real {ω | R ≤ ‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(θ * R)) * C_step ^ (T + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        calc
          Real.exp (θ * R) * μ.real {ω | R ≤ ‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖}
            ≤ Real.exp (θ * R) *
                μ.real {ω | Real.exp (θ * R) ≤
                  Real.exp (θ * (‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖))} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
          _ ≤ ∫ ω, Real.exp (θ * (‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖)) ∂μ := hmarkov
          _ ≤ C_step ^ (T + 1) := hprod_bound
    _ = 2 ^ (T + 1) * Real.exp (θ ^ 2 * ((T : ℝ) + 1) * (d : ℝ) * σ_w ^ 2 - θ * R) := by
        rw [hC_pow, sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ Real.exp ((T : ℝ) + 1) * Real.exp (-4 * ((T : ℝ) + 1)) := by
        rw [hexp_ident]
        exact mul_le_mul_of_nonneg_right h2_le_exp (Real.exp_nonneg _)
    _ = Real.exp (-3 * ((T : ℝ) + 1)) := by
        rw [← Real.exp_add]
        ring_nf

end LipschitzAndNormTail

section SignRestrictedRecovery

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {d : ℕ}

/-- Uniform lower bound on `∑_{t < T} z_t^i(y)` over all coordinates `i` and unit vectors
`y ∈ 𝕊^{d-1}` under Assumptions 1–5 (`Theorem 2` covering argument). -/
theorem forall_sphere_zVar_sum_ge_of_signRestricted [NeZero d] (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w α β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (hw_adapt : ∀ t, Measurable[(canonicalFiltration hx0 hw) (t + 1)] (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsStableMatrix A_star)
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    (hsign : IsSignRestrictedAttack (canonicalFiltration hx0 hw) w α β μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {T : ℕ}
    (hT_ge : 2 ^ 85 * (d : ℝ) * (max 1 ((σ_w / lam) ^ 12) /
      (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
      max 1 (Real.log ((d : ℝ) * max 1 (σ_w / lam) /
        (δ * p * (1 - p) * (1 - ‖A_star‖)))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      p ^ 4 * (1 - p) * lam ^ 4 / (2 * 2240000 * σ_w ^ 3) * (T : ℝ) <
        ∑ t ∈ Finset.range T,
          zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y} := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.pos d)
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hσ : 0 < σ_w := hpsi2.1
  have hlam : 0 < lam := hnd.1
  have h1A : 0 < 1 - ‖A_star‖ := sub_pos.mpr hA
  set τ : ℝ := σ_w / lam
  have hτ_pos : 0 < τ := div_pos hσ hlam
  have hτ_max_ge : 1 ≤ max 1 τ := le_max_left _ _
  have hτ12_ge : 1 ≤ max 1 (τ ^ 12) := le_max_left _ _
  have h1A_le : 1 - ‖A_star‖ ≤ 1 := by linarith [norm_nonneg A_star]
  have hp14_le : p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2 ≤ 1 := by
    have h1 : p ^ 14 ≤ 1 := pow_le_one₀ hp0.le hp1.le
    have h2 : (1 - p) ^ 2 ≤ 1 := pow_le_one₀ h1p.le (by linarith)
    have h3 : (1 - ‖A_star‖) ^ 2 ≤ 1 := pow_le_one₀ h1A.le h1A_le
    calc
      p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2
        ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one) h3 (sq_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hlog_arg_ge : 1 ≤ (d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖)) := by
    rw [le_div_iff₀ (by positivity)]
    have hden_le : δ * p * (1 - p) * (1 - ‖A_star‖) ≤ 1 := by
      calc
        δ * p * (1 - p) * (1 - ‖A_star‖)
          ≤ 1 * 1 * 1 * 1 :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hδ1 hp1.le hp0.le zero_le_one)
                (by linarith) h1p.le (by norm_num))
              h1A_le h1A.le (by norm_num)
        _ = 1 := by norm_num
    have hnum_ge : 1 ≤ (d : ℝ) * max 1 τ := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (d : ℝ) * max 1 τ := mul_le_mul hd_ge_one hτ_max_ge zero_le_one hd_pos.le
    linarith
  have hT_ge_85 : 2 ^ 85 ≤ (T : ℝ) := by
    calc
      (2 : ℝ) ^ 85 = 2 ^ 85 * 1 * (1 / 1) * 1 := by ring
      _ ≤ 2 ^ 85 * (d : ℝ) * (max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
            max 1 (Real.log ((d : ℝ) * max 1 τ /
              (δ * p * (1 - p) * (1 - ‖A_star‖)))) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            hd_ge_one (by positivity))
            (div_le_div₀ (by positivity) hτ12_ge (by positivity) hp14_le)
            (by positivity) (by positivity))
            (le_max_left _ _) zero_le_one (by positivity)
      _ ≤ (T : ℝ) := hT_ge
  have hT4 : 4 ≤ T := by
    have : (4 : ℝ) ≤ (T : ℝ) := by linarith [show (4 : ℝ) ≤ 2 ^ 85 by norm_num]
    exact_mod_cast this
  have hT_pos : 0 < (T : ℝ) := by linarith [show (0 : ℝ) < 2 ^ 85 by norm_num]
  set ε_real : ℝ :=
    p ^ 4 * (1 - p) * (1 - ‖A_star‖) * lam ^ 4 / (16 * 2240000 * Real.sqrt (d : ℝ) * σ_w ^ 4)
  have hε_pos : 0 < ε_real := by positivity
  let ε : ℝ≥0 := ⟨ε_real, hε_pos.le⟩
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_sphere_net d (ε := ε) hε_pos
  have hN_nonempty : N.Nonempty := by
    let y0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    have hy0 : y0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right]
      rw [EuclideanSpace.norm_eq]
      simp [y0, Pi.single_apply]
    obtain ⟨y', hy'N, _⟩ := hN_cov y0 hy0
    exact ⟨y', hy'N⟩
  have hN_card_ge : (1 : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hN_nonempty.card_pos
  set δ' : ℝ := δ / (2 * (d : ℝ) * (N.card : ℝ) + 2)
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_le : δ' ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hprod_ge : 2 ≤ 2 * (d : ℝ) * (N.card : ℝ) := by
      calc
        (2 : ℝ) = 2 * 1 * 1 := by ring
        _ ≤ 2 * (d : ℝ) * (N.card : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_ge_one (by norm_num))
            hN_card_ge zero_le_one (by positivity)
    linarith
  have h3δ'_eq : 3 / δ' = (6 * (d : ℝ) * (N.card : ℝ) + 6) / δ := by
    simp only [δ']
    field_simp [hδ0.ne']
    norm_num
  have hlog_3δ' : Real.log (3 / δ') ≤
      2 ^ 10 * (d : ℝ) * max 1 (Real.log ((d : ℝ) * max 1 τ /
        (δ * p * (1 - p) * (1 - ‖A_star‖)))) := by
    set L : ℝ := Real.log ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖)))
    have hL_ge : 1 ≤ max 1 L := le_max_left _ _
    have hL_le : L ≤ max 1 L := le_max_right _ _
    have h6_bound : 6 * (d : ℝ) * (N.card : ℝ) + 6 ≤
        (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d := by
      have hbase : 1 + 2 / ε_real ≤
          2 ^ 28 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4 := by
        have hε_inv : 2 / ε_real =
            32 * 2240000 * Real.sqrt (d : ℝ) * τ ^ 4 / (p ^ 4 * (1 - p) * (1 - ‖A_star‖)) := by
          simp only [ε_real, τ]
          field_simp [hp0.ne', h1p.ne', h1A.ne', hlam.ne', hσ.ne']
          ring
        have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
          have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
            calc
              (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
              _ ≤ (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd_ge_one hd_pos.le
              _ = (d : ℝ) ^ 2 := by ring
          calc
            Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt hd_le_sq
            _ = (d : ℝ) := Real.sqrt_sq hd_pos.le
        have hτ4_le : τ ^ 4 ≤ (max 1 τ) ^ 4 :=
          pow_le_pow_left₀ hτ_pos.le (le_max_right _ _) 4
        have hpow_le : (d : ℝ) * τ ^ 4 / (p ^ 4 * (1 - p) * (1 - ‖A_star‖)) ≤
            ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4 := by
          have hd_pow : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
            calc
              (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
              _ ≤ (d : ℝ) * (d : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ hd_ge_one) hd_pos.le
              _ = (d : ℝ) ^ 4 := by ring
          have hden_pow : (δ * p * (1 - p) * (1 - ‖A_star‖)) ^ 4 ≤
              p ^ 4 * (1 - p) * (1 - ‖A_star‖) := by
            have hδ4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1
            have h1p3 : (1 - p) ^ 4 ≤ 1 - p := by
              calc
                (1 - p) ^ 4 ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one h1p.le (by linarith) (by norm_num)
                _ = 1 - p := pow_one _
            have h1A3 : (1 - ‖A_star‖) ^ 4 ≤ 1 - ‖A_star‖ := by
              calc
                (1 - ‖A_star‖) ^ 4 ≤ (1 - ‖A_star‖) ^ 1 :=
                  pow_le_pow_of_le_one h1A.le h1A_le (by norm_num)
                _ = 1 - ‖A_star‖ := pow_one _
            calc
              (δ * p * (1 - p) * (1 - ‖A_star‖)) ^ 4
                = δ ^ 4 * (p ^ 4 * ((1 - p) ^ 4 * (1 - ‖A_star‖) ^ 4)) := by ring
              _ ≤ 1 * (p ^ 4 * ((1 - p) * (1 - ‖A_star‖))) := by
                  refine mul_le_mul hδ4 (mul_le_mul_of_nonneg_left
                    (mul_le_mul h1p3 h1A3 (by positivity) h1p.le) (by positivity))
                    (by positivity) zero_le_one
              _ = p ^ 4 * (1 - p) * (1 - ‖A_star‖) := by ring
          calc
            (d : ℝ) * τ ^ 4 / (p ^ 4 * (1 - p) * (1 - ‖A_star‖))
              ≤ (d : ℝ) ^ 4 * (max 1 τ) ^ 4 / (δ * p * (1 - p) * (1 - ‖A_star‖)) ^ 4 :=
                div_le_div₀ (by positivity)
                  (mul_le_mul hd_pow hτ4_le (by positivity) (by positivity))
                  (by positivity) hden_pow
            _ = ((d : ℝ) * max 1 τ) ^ 4 / (δ * p * (1 - p) * (1 - ‖A_star‖)) ^ 4 := by
                rw [mul_pow (d : ℝ) (max 1 τ) 4]
            _ = ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4 :=
                (div_pow _ _ 4).symm
        have hnum_le : Real.sqrt (d : ℝ) * τ ^ 4 / (p ^ 4 * (1 - p) * (1 - ‖A_star‖)) ≤
            ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4 :=
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsqrt_le (by positivity)) (by positivity)).trans hpow_le
        have hconst_le : (32 * 2240000 + 1 : ℝ) ≤ 2 ^ 28 := by norm_num
        rw [hε_inv]
        have hprod_eq : 32 * 2240000 * Real.sqrt (d : ℝ) * τ ^ 4 /
            (p ^ 4 * (1 - p) * (1 - ‖A_star‖)) =
            (32 * 2240000) * (Real.sqrt (d : ℝ) * τ ^ 4 / (p ^ 4 * (1 - p) * (1 - ‖A_star‖))) := by
          ring
        rw [hprod_eq]
        have h1_le : (1 : ℝ) ≤ ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4 :=
          one_le_pow₀ hlog_arg_ge
        have h32_le := mul_le_mul_of_nonneg_left hnum_le (by norm_num : (0 : ℝ) ≤ 32 * 2240000)
        linarith
      have hd_pow_le : 6 * (d : ℝ) ≤ (2 ^ 3 : ℝ) ^ d := by
        have hd_pos_nat : 1 ≤ d := NeZero.pos d
        rcases eq_or_lt_of_le hd_pos_nat with rfl | hd2
        · norm_num
        · have hd_2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
            exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
          have h6_le : (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
          have h23 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (2 * d) :=
            pow_le_pow_right₀ one_le_two (by omega)
          calc
            6 * (d : ℝ) ≤ 2 ^ 3 * (2 : ℝ) ^ d := mul_le_mul h6_le hd_2 hd_pos.le (by positivity)
            _ ≤ 2 ^ (2 * d) * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_right h23 (by positivity)
            _ = (2 : ℝ) ^ (3 * d) := by rw [← pow_add]; congr 1; omega
            _ = ((2 ^ 3 : ℝ)) ^ d := by rw [pow_mul]
      have hN_pow : (N.card : ℝ) ≤
          (2 ^ 28 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d :=
        hN_card.trans (pow_le_pow_left₀ (by positivity) hbase d)
      have harg4 : 1 ≤ ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4 :=
        one_le_pow₀ hlog_arg_ge
      have hbig_ge : 12 ≤ (2 ^ 32 *
          ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d := by
        have h1 : (12 : ℝ) ≤ 2 ^ 32 * 1 := by norm_num
        have h2 : 2 ^ 32 * 1 ≤ 2 ^ 32 *
            ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4 :=
          mul_le_mul_of_nonneg_left harg4 (by positivity)
        exact (h1.trans h2).trans (le_self_pow₀ (by linarith) (NeZero.ne d))
      have hhalf_pow : ((2 ^ 3 : ℝ) ^ d) *
          (2 ^ 28 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d ≤
          (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d / 2 := by
        rw [← mul_pow]
        have hbase_eq : (2 ^ 3 : ℝ) *
            (2 ^ 28 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) =
            (1 / 2 : ℝ) * (2 ^ 32 *
              ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) := by ring
        rw [hbase_eq, mul_pow]
        have hpow_half : ((1 / 2 : ℝ)) ^ d ≤ 1 / 2 :=
          pow_le_of_le_one (by norm_num) (by norm_num) (NeZero.ne d)
        have hY_nonneg : 0 ≤ (2 ^ 32 *
            ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d := by positivity
        calc
          ((1 / 2 : ℝ)) ^ d * (2 ^ 32 *
              ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d
            ≤ (1 / 2 : ℝ) * (2 ^ 32 *
                ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d :=
              mul_le_mul_of_nonneg_right hpow_half hY_nonneg
          _ = (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d / 2 := by
              ring
      calc
        6 * (d : ℝ) * (N.card : ℝ) + 6
          ≤ (6 * (d : ℝ)) * (N.card : ℝ) +
              (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d / 2 := by
            linarith
        _ ≤ ((2 ^ 3 : ℝ) ^ d) *
              (2 ^ 28 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d +
              (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d / 2 := by
            gcongr
        _ ≤ (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d / 2 +
              (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d / 2 := by
            linarith
        _ = (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d :=
            add_halves _
    have hδ_inv : 1 / δ ≤ (d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖)) := by
      rw [div_le_div_iff₀ hδ0 (by positivity)]
      have h1 : p * (1 - p) * (1 - ‖A_star‖) ≤ 1 := by
        calc
          p * (1 - p) * (1 - ‖A_star‖)
            ≤ 1 * 1 * 1 :=
              mul_le_mul (mul_le_mul hp1.le (by linarith) h1p.le zero_le_one)
                h1A_le h1A.le (by norm_num)
          _ = 1 := by norm_num
      have h2 : 1 ≤ (d : ℝ) * max 1 τ := by
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (d : ℝ) * max 1 τ := mul_le_mul hd_ge_one hτ_max_ge zero_le_one hd_pos.le
      calc
        1 * (δ * p * (1 - p) * (1 - ‖A_star‖))
          = δ * (p * (1 - p) * (1 - ‖A_star‖)) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left h1 hδ0.le
        _ ≤ δ * ((d : ℝ) * max 1 τ) := mul_le_mul_of_nonneg_left h2 hδ0.le
        _ = (d : ℝ) * max 1 τ * δ := by ring
    have hprod_bound : 3 / δ' ≤
        (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 5) ^ d := by
      rw [h3δ'_eq, div_eq_mul_one_div]
      calc
        (6 * (d : ℝ) * (N.card : ℝ) + 6) * (1 / δ)
          ≤ (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d *
              ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) :=
            mul_le_mul h6_bound hδ_inv (by positivity) (by positivity)
        _ ≤ (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 4) ^ d *
              ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ d :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ hlog_arg_ge (NeZero.ne d)) (by positivity)
        _ = (2 ^ 32 * ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 5) ^ d := by
            rw [← mul_pow]
            congr 1
            ring
    calc
      Real.log (3 / δ')
        ≤ Real.log ((2 ^ 32 *
            ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 5) ^ d) :=
          Real.log_le_log (by positivity) hprod_bound
      _ = (d : ℝ) * Real.log (2 ^ 32 *
            ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))) ^ 5) :=
          Real.log_pow _ d
      _ = (d : ℝ) * (32 * Real.log 2 + 5 * L) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          simp only [L, Nat.cast_ofNat]
      _ ≤ (d : ℝ) * (32 * 1 + 5 * max 1 L) := by
          have hlog2 : Real.log 2 ≤ 1 := by
            rw [← Real.log_exp 1]
            exact Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
          gcongr
      _ ≤ 2 ^ 10 * (d : ℝ) * max 1 L := by
          have : (32 : ℝ) + 5 * max 1 L ≤ 2 ^ 10 * max 1 L := by linarith
          nlinarith
  have hT_for_net : 2 ^ 75 * (max 1 (τ ^ 12) /
      (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) * Real.log (3 / δ') ≤ (T : ℝ) := by
    calc
      2 ^ 75 * (max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
          Real.log (3 / δ')
        ≤ 2 ^ 75 * (max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
            (2 ^ 10 * (d : ℝ) * max 1 (Real.log ((d : ℝ) * max 1 τ /
              (δ * p * (1 - p) * (1 - ‖A_star‖))))) :=
          mul_le_mul_of_nonneg_left hlog_3δ' (by positivity)
      _ = 2 ^ 85 * (d : ℝ) * (max 1 (τ ^ 12) /
            (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
            max 1 (Real.log ((d : ℝ) * max 1 τ /
              (δ * p * (1 - p) * (1 - ‖A_star‖)))) := by ring
      _ ≤ (T : ℝ) := hT_ge
  let E_norm : Set Ω := {ω | 4 * ((T : ℝ) + 1) * Real.sqrt (d : ℝ) * σ_w ≤
    ‖x0 ω‖ + ∑ k ∈ Finset.range T, ‖w k ω‖}
  let E_net : Fin d × EuclideanSpace ℝ (Fin d) → Set Ω := fun q ↦
    {ω | ∑ t ∈ Finset.range T,
        zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t q.1 q.2 ≤
      p ^ 4 * (1 - p) * lam ^ 4 / (2240000 * σ_w ^ 3) * (T : ℝ)}
  let idxSet : Finset (Fin d × EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ : Finset (Fin d)).product N
  let E_bad : Set Ω := E_norm ∪ ⋃ q ∈ idxSet, E_net q
  have hE_norm_le : μ.real E_norm ≤ δ / 2 := by
    refine (norm_sum_tail_bound hx0 hw hpsi2 T).trans ?_
    have hlog2δ : Real.log (2 / δ) ≤ 3 * ((T : ℝ) + 1) := by
      have h23 : 2 / δ ≤ 3 / δ' := by
        rw [h3δ'_eq]
        have hnonneg : 0 ≤ 6 * (d : ℝ) * (N.card : ℝ) :=
          mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) (Nat.cast_nonneg N.card)
        exact div_le_div_of_nonneg_right (by linarith) hδ0.le
      calc
        Real.log (2 / δ) ≤ Real.log (3 / δ') := Real.log_le_log (by positivity) h23
        _ ≤ 2 ^ 10 * (d : ℝ) * max 1 (Real.log ((d : ℝ) * max 1 τ /
              (δ * p * (1 - p) * (1 - ‖A_star‖)))) := hlog_3δ'
        _ ≤ (T : ℝ) := by
            have hdiv : (1 : ℝ) ≤ max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2) :=
              (one_div_one (G := ℝ)).symm.trans_le
                (div_le_div₀ (by positivity) hτ12_ge (by positivity) hp14_le)
            have h1d : (2 : ℝ) ^ 10 * (d : ℝ) ≤ 2 ^ 85 * (d : ℝ) *
                (max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) := by
              calc
                (2 : ℝ) ^ 10 * (d : ℝ)
                  ≤ (2 ^ 85 * (max 1 (τ ^ 12) /
                      (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2))) * (d : ℝ) := by
                    refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
                    calc
                      (2 : ℝ) ^ 10 ≤ 2 ^ 85 * 1 := by norm_num
                      _ ≤ 2 ^ 85 * (max 1 (τ ^ 12) /
                            (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) :=
                          mul_le_mul_of_nonneg_left hdiv (by positivity)
                _ = 2 ^ 85 * (d : ℝ) * (max 1 (τ ^ 12) /
                      (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) := by ring
            calc
              2 ^ 10 * (d : ℝ) *
                  max 1 (Real.log ((d : ℝ) * max 1 τ / (δ * p * (1 - p) * (1 - ‖A_star‖))))
                ≤ (2 ^ 85 * (d : ℝ) *
                    (max 1 (τ ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2))) *
                    max 1 (Real.log ((d : ℝ) * max 1 τ /
                      (δ * p * (1 - p) * (1 - ‖A_star‖)))) :=
                  mul_le_mul_of_nonneg_right h1d (by positivity)
              _ ≤ (T : ℝ) := hT_ge
        _ ≤ 3 * ((T : ℝ) + 1) := by linarith
    calc
      Real.exp (-3 * ((T : ℝ) + 1))
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hE_net_le : ∀ q ∈ idxSet, μ.real (E_net q) ≤ δ' := by
    intro q hq
    obtain ⟨i, y'⟩ := q
    have hy'N : y' ∈ N := (Finset.mem_product.mp hq).2
    exact fixed_y_zVar_sum_pos A_star hx0 hw hw_adapt hA hpsi2 hp hnd hsign
      y' (hN_sub y' hy'N) i hδ'_pos hδ'_le hT4 hT_for_net
  have hE_bad_le : μ.real E_bad ≤ δ := by
    have hunion := measureReal_biUnion_finset_le (μ := μ) idxSet E_net
    have hcard_eq : (idxSet.card : ℝ) = (d : ℝ) * (N.card : ℝ) := by
      simp [idxSet, Finset.card_product]
    have hsum_le : ∑ q ∈ idxSet, μ.real (E_net q) ≤ δ / 2 := by
      calc
        ∑ q ∈ idxSet, μ.real (E_net q)
          ≤ ∑ _ ∈ idxSet, δ' := Finset.sum_le_sum hE_net_le
        _ = ((d : ℝ) * (N.card : ℝ)) * δ' := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
        _ ≤ δ / 2 := by
            simp only [δ']
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
            linarith [show (0 : ℝ) ≤ δ * 2 by positivity]
    calc
      μ.real E_bad
        ≤ μ.real E_norm + μ.real (⋃ q ∈ idxSet, E_net q) := measureReal_union_le _ _
      _ ≤ δ / 2 + ∑ q ∈ idxSet, μ.real (E_net q) := add_le_add hE_norm_le hunion
      _ ≤ δ / 2 + δ / 2 := add_le_add le_rfl hsum_le
      _ = δ := add_halves δ
  have hgood_sub : E_badᶜ ⊆
      {ω | ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
        y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        p ^ 4 * (1 - p) * lam ^ 4 / (2 * 2240000 * σ_w ^ 3) * (T : ℝ) <
          ∑ t ∈ Finset.range T,
            zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y} := by
    intro ω hω
    simp only [E_bad, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, exists_prop,
      not_or, not_exists, not_and] at hω
    obtain ⟨hnot_norm, hnot_net⟩ := hω
    simp only [E_norm, Set.mem_ofPred_eq, not_le] at hnot_norm
    intro i y hy
    obtain ⟨y', hy'N, hdist⟩ := hN_cov y hy
    have hq_mem : (i, y') ∈ idxSet := Finset.mem_product.mpr ⟨Finset.mem_univ i, hy'N⟩
    have hy'_pos := hnot_net (i, y') hq_mem
    simp only [E_net, Set.mem_ofPred_eq, not_le] at hy'_pos
    have hlip := zVar_sum_sub_ge_of_dist_le A_star x0 w T ω i y y'
    have htraj := sum_norm_stateSeq_le A_star hA x0 w T ω
    have hnorm_y : ‖y - y'‖ ≤ ε_real := by
      rw [← dist_eq_norm]
      exact hdist
    have hprod_le : ‖y - y'‖ * ∑ t ∈ Finset.range T, ‖stateSeq A_star x0 w t ω‖ ≤
        ε_real * ((1 - ‖A_star‖)⁻¹ * (4 * ((T : ℝ) + 1) * Real.sqrt (d : ℝ) * σ_w)) := by
      refine mul_le_mul hnorm_y
        (htraj.trans (mul_le_mul_of_nonneg_left hnot_norm.le (by positivity)))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hε_pos.le
    have hpert_eq : ε_real * ((1 - ‖A_star‖)⁻¹ * (4 * ((T : ℝ) + 1) * Real.sqrt (d : ℝ) * σ_w)) =
        p ^ 4 * (1 - p) * lam ^ 4 / (4 * 2240000 * σ_w ^ 3) * ((T : ℝ) + 1) := by
      simp only [ε_real]
      field_simp [h1A.ne', hσ.ne']
      ring
    have hT1_le_2T : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by linarith
    have hpert_half : p ^ 4 * (1 - p) * lam ^ 4 / (4 * 2240000 * σ_w ^ 3) * ((T : ℝ) + 1) ≤
        p ^ 4 * (1 - p) * lam ^ 4 / (2 * 2240000 * σ_w ^ 3) * (T : ℝ) := by
      have hc_pos : 0 < p ^ 4 * (1 - p) * lam ^ 4 / (4 * 2240000 * σ_w ^ 3) := by positivity
      calc
        p ^ 4 * (1 - p) * lam ^ 4 / (4 * 2240000 * σ_w ^ 3) * ((T : ℝ) + 1)
          ≤ p ^ 4 * (1 - p) * lam ^ 4 / (4 * 2240000 * σ_w ^ 3) * (2 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hT1_le_2T hc_pos.le
        _ = p ^ 4 * (1 - p) * lam ^ 4 / (2 * 2240000 * σ_w ^ 3) * (T : ℝ) := by ring
    have hhalf_eq : p ^ 4 * (1 - p) * lam ^ 4 / (2240000 * σ_w ^ 3) * (T : ℝ) =
        2 * (p ^ 4 * (1 - p) * lam ^ 4 / (2 * 2240000 * σ_w ^ 3) * (T : ℝ)) := by ring
    have hneg_le : -(p ^ 4 * (1 - p) * lam ^ 4 / (2 * 2240000 * σ_w ^ 3) * (T : ℝ)) ≤
        -‖y - y'‖ * ∑ t ∈ Finset.range T, ‖stateSeq A_star x0 w t ω‖ := by
      linarith
    have hy'_pos' : 2 * (p ^ 4 * (1 - p) * lam ^ 4 / (2 * 2240000 * σ_w ^ 3) * (T : ℝ)) <
        ∑ t ∈ Finset.range T,
          zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y' :=
      hhalf_eq ▸ hy'_pos
    linarith
  have hE_bad_meas : MeasurableSet E_bad := by
    refine MeasurableSet.union ?_ (Finset.measurableSet_biUnion idxSet fun q _ ↦ ?_)
    · exact measurableSet_Ici.preimage (hx0.norm.add
        (Finset.measurable_sum (Finset.range T) fun k _ ↦ (hw k).norm))
    · change MeasurableSet ((fun ω ↦ ∑ t ∈ Finset.range T,
        zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t q.1 q.2) ⁻¹'
          Set.Iic (p ^ 4 * (1 - p) * lam ^ 4 / (2240000 * σ_w ^ 3) * (T : ℝ)))
      refine measurableSet_Iic.preimage (Finset.measurable_sum (Finset.range T) fun t _ ↦ ?_)
      have hxt : Measurable (fun ω ↦ stateSeq A_star x0 w t ω) :=
        (stateSeq_measurable A_star hx0 hw t).mono ((canonicalFiltration hx0 hw).le t) le_rfl
      have hwi : Measurable (fun ω ↦ w t ω q.1) :=
        ((EuclideanSpace.proj q.1).continuous.measurable).comp (hw t)
      have hinner_m : Measurable (fun ω ↦ inner ℝ q.2 (stateSeq A_star x0 w t ω)) :=
        ((continuous_const (y := q.2)).inner continuous_id).measurable.comp hxt
      have hsign_m : Measurable (fun ω ↦ Real.sign (w t ω q.1)) := by
        have heq : (fun ω ↦ Real.sign (w t ω q.1)) =
            fun ω ↦ if 0 < w t ω q.1 then (1 : ℝ) else if w t ω q.1 < 0 then -1 else 0 := by
          ext ω
          split_ifs with h1 h2
          · exact Real.sign_of_pos h1
          · exact Real.sign_of_neg h2
          · have h0 : w t ω q.1 = 0 := by linarith
            rw [h0, Real.sign_zero]
        rw [heq]
        exact Measurable.ite (measurableSet_Ioi.preimage hwi) measurable_const
          (Measurable.ite (measurableSet_Iio.preimage hwi) measurable_const measurable_const)
      exact Measurable.ite
        ((measurableSet_singleton (0 : ℝ)).preimage hwi)
        hinner_m.norm
        (hinner_m.mul hsign_m)
  have hcompl := measureReal_add_measureReal_compl (μ := μ) hE_bad_meas
  rw [probReal_univ] at hcompl
  have hmono := measureReal_mono (μ := μ) hgood_sub
  linarith

/-- **Theorem 2** (`time`, `eq. timeeq`): under Assumptions 1–5 (`d ≥ 1`), for any `δ ∈ (0, 1]`,
when `T` exceeds the stated polynomial-logarithmic sample complexity bound in `d`, `τ = σ_w / λ`,
`p`, `1 - p`, `1 - ‖A*‖`, and `1 / δ`, the `l₁`-norm estimator recovers `A*` uniquely at time `T`
with probability at least `1 - δ`. -/
theorem exactRecovery_signRestricted [NeZero d] (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w α β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (hw_adapt : ∀ t, Measurable[(canonicalFiltration hx0 hw) (t + 1)] (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsStableMatrix A_star)
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    (hsign : IsSignRestrictedAttack (canonicalFiltration hx0 hw) w α β μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {T : ℕ}
    (hT_ge : 2 ^ 85 * (d : ℝ) * (max 1 ((σ_w / lam) ^ 12) /
      (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
      max 1 (Real.log ((d : ℝ) * max 1 (σ_w / lam) /
        (δ * p * (1 - p) * (1 - ‖A_star‖)))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | l1EstimatorSolutions (fun t ↦ stateSeq A_star x0 w t ω) T = {A_star}} := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hσ : 0 < σ_w := hpsi2.1
  have hlam : 0 < lam := hnd.1
  have h1A : 0 < 1 - ‖A_star‖ := sub_pos.mpr hA
  have hT_pos : 0 < (T : ℝ) := by
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.pos d)
    have hτ_ge : 1 ≤ max 1 ((σ_w / lam) ^ 12) := le_max_left _ _
    have h1A_le : 1 - ‖A_star‖ ≤ 1 := by linarith [norm_nonneg A_star]
    have hp14_le : p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2 ≤ 1 := by
      have h1 : p ^ 14 ≤ 1 := pow_le_one₀ hp0.le hp1.le
      have h2 : (1 - p) ^ 2 ≤ 1 := pow_le_one₀ h1p.le (by linarith)
      have h3 : (1 - ‖A_star‖) ^ 2 ≤ 1 := pow_le_one₀ h1A.le h1A_le
      calc
        p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2
          ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one) h3 (sq_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have h85 : (2 : ℝ) ^ 85 ≤ (T : ℝ) := by
      calc
        (2 : ℝ) ^ 85 = 2 ^ 85 * 1 * (1 / 1) * 1 := by ring
        _ ≤ 2 ^ 85 * (d : ℝ) *
              (max 1 ((σ_w / lam) ^ 12) / (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
              max 1 (Real.log ((d : ℝ) * max 1 (σ_w / lam) /
                (δ * p * (1 - p) * (1 - ‖A_star‖)))) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
              hd_ge (by positivity))
              (div_le_div₀ (by positivity) hτ_ge (by positivity) hp14_le)
              (by positivity) (by positivity))
              (le_max_left _ _) zero_le_one (by positivity)
        _ ≤ (T : ℝ) := hT_ge
    linarith [show (0 : ℝ) < 2 ^ 85 by norm_num]
  have hs_pos : 0 < p ^ 4 * (1 - p) * lam ^ 4 / (2 * 2240000 * σ_w ^ 3) * (T : ℝ) := by
    positivity
  refine (forall_sphere_zVar_sum_ge_of_signRestricted A_star hx0 hw hw_adapt
    hA hpsi2 hp hnd hsign hδ0 hδ1 hT_ge).trans (measureReal_mono fun ω hω ↦ ?_)
  exact exactRecovery_of_forall_sphere_pos A_star (fun t ↦ stateSeq A_star x0 w t ω)
    (fun t ↦ w t ω) T (fun t _ ↦ stateSeq_succ A_star x0 w t ω) fun i y hy ↦
    hs_pos.trans (hω i y hy)

/-- Finite-time exact recovery (`Definition 4`, `fer`) under Assumptions 1–5 (`Theorem 2`). -/
theorem achievesFiniteTimeExactRecovery_signRestricted [NeZero d]
    (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w α β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (hw_adapt : ∀ t, Measurable[(canonicalFiltration hx0 hw) (t + 1)] (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsStableMatrix A_star)
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    (hsign : IsSignRestrictedAttack (canonicalFiltration hx0 hw) w α β μ) :
    AchievesFiniteTimeExactRecovery A_star (stateSeq A_star x0 w) μ := by
  intro δ hδ0 _
  set δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ0 zero_lt_one
  have hδ₀_le : δ₀ ≤ 1 := min_le_right _ _
  set B : ℝ := 2 ^ 85 * (d : ℝ) * (max 1 ((σ_w / lam) ^ 12) /
    (p ^ 14 * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
    max 1 (Real.log ((d : ℝ) * max 1 (σ_w / lam) /
      (δ₀ * p * (1 - p) * (1 - ‖A_star‖))))
  refine ⟨⌊B⌋₊ + 1, Nat.succ_pos _, fun T hT ↦ ?_⟩
  have hT_ge : B ≤ (T : ℝ) := by
    have h1 : B < (⌊B⌋₊ + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one B
    have h2 : (⌊B⌋₊ + 1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hrec := exactRecovery_signRestricted A_star hx0 hw hw_adapt hA hpsi2 hp hnd hsign
    hδ₀_pos hδ₀_le hT_ge
  have hδ₀_le_δ : δ₀ ≤ δ := min_le_left _ _
  linarith

end SignRestrictedRecovery

end Papers.arxiv_2410_03218
