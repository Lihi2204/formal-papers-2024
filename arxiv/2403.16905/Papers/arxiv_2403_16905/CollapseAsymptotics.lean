module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Properties of some dynamical systems for three collapsing inelastic particles",
   arXiv:2403.16905, https://arxiv.org/abs/2403.16905, DOI:
   https://doi.org/10.1016/j.physd.2024.134477. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_16905.NearlyLinearCollapse
public import Papers.arxiv_2403_16905.PlanarCollapseWitness
public import Papers.arxiv_2403_16905.ReducedMappings

/-!
# Normal-Velocity Decay, Zhou–Kadanoff Angle Bounds, and Collapse Asymptotics

Completes Proposition 1(3)–(4), proves the Zhou–Kadanoff contact-angle and critical restitution
bounds of Section 2.3.2, and establishes Proposition 2 and Remark 2 of Section 2.4 together with
their instantiation on `planarNonVanishingCollapseFlow` (`arXiv:2403.16905v1`), proved under
standard Lean axioms.

## Main declarations
* `Papers.arxiv_2403_16905.nearlyLinearCollapse_normalVel_decay`,
  `Papers.arxiv_2403_16905.nearlyLinearCollapse_vel_tendsto`.
* `Papers.arxiv_2403_16905.zkCriticalExist`, `Papers.arxiv_2403_16905.zkCriticalStab`,
  `Papers.arxiv_2403_16905.zk_existence_reducedAlpha_sq`,
  `Papers.arxiv_2403_16905.zk_existence_cos_bound`,
  `Papers.arxiv_2403_16905.r_le_zkCriticalExist`,
  `Papers.arxiv_2403_16905.zk_stability_iff_reducedAlpha`,
  `Papers.arxiv_2403_16905.zk_stability_threshold_lt_one_iff`.
* `Papers.arxiv_2403_16905.prop2_asymptotic_comparisons`,
  `Papers.arxiv_2403_16905.remark2_asymptotic_comparisons`,
  `Papers.arxiv_2403_16905.planarNonVanishingCollapseFlow_limTangentialVel_ne_zero`.

## Source correspondence
* Section 2.3.1 (`Article_formel.tex:342-354`): `nearlyLinearCollapse_normalVel_decay`,
  `nearlyLinearCollapse_vel_tendsto`.
* Section 2.3.2 (`Article_formel.tex:365-385`): `zkCriticalExist`, `zkCriticalStab`,
  `zk_existence_reducedAlpha_sq`, `zk_existence_cos_bound`, `r_le_zkCriticalExist`,
  `zk_stability_iff_reducedAlpha`, `zk_stability_threshold_lt_one_iff`.
* Section 2.4 (`Article_formel.tex:386-462`): `StepAsymptoticComparisons`,
  `prop2_asymptotic_comparisons`, `remark2_asymptotic_comparisons`,
  `planarNonVanishingCollapseFlow_limTangentialVel_ne_zero`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_16905

section PropositionOneDecayAndVelocities

variable {dim : ℕ} {r τ_star : ℝ}

/-- Every nearly-linear collapse has restitution coefficient `r ∈ (0, 1)`. -/
theorem IsNearlyLinearCollapse.r_mem {F : InelasticThreeSphereFlow dim r τ_star}
    (hF : IsNearlyLinearCollapse F) : r ∈ Set.Ioo 0 1 := ((isNearlyLinearCollapse_iff F).mp hF).2.1
/-- Asymptotic per-collision normal-velocity contraction rate of a nearly-linear collapse. -/
noncomputable def InelasticThreeSphereFlow.collapseContractionRate
    (F : InelasticThreeSphereFlow dim r τ_star) : ℝ :=
  max ((1 + r) / 2 * |inner ℝ (F.limDir 1) (F.limDir 2)|) r
theorem InelasticThreeSphereFlow.collapseContractionRate_def
    (F : InelasticThreeSphereFlow dim r τ_star) :
    F.collapseContractionRate =
      max ((1 + r) / 2 * |inner ℝ (F.limDir 1) (F.limDir 2)|) r := by rfl
/-- Limiting velocity `v̄_i` of sphere `i` at collapse time `τ_star` (`0` if non-convergent). -/
noncomputable def InelasticThreeSphereFlow.limVel
    (F : InelasticThreeSphereFlow dim r τ_star) (i : Fin 3) : EuclideanSpace ℝ (Fin dim) := by
  classical exact if h : ∃ w, Filter.Tendsto (fun n ↦ F.v i (F.t n)) Filter.atTop (nhds w)
    then Classical.choose h else 0
/-- Limiting relative velocity `W̄_i = v̄_i - v̄_0` of sphere `i` relative to sphere `0`. -/
noncomputable def InelasticThreeSphereFlow.limRelVel
    (F : InelasticThreeSphereFlow dim r τ_star) (i : Fin 3) : EuclideanSpace ℝ (Fin dim) :=
  F.limVel i - F.limVel 0
theorem InelasticThreeSphereFlow.limRelVel_def
    (F : InelasticThreeSphereFlow dim r τ_star) (i : Fin 3) :
    F.limRelVel i = F.limVel i - F.limVel 0 := by rfl
/-- Limiting tangential relative velocity `W̄_i^⊥ = tangentialPart W̄_i ω̄_i`. -/
noncomputable def InelasticThreeSphereFlow.limTangentialVel
    (F : InelasticThreeSphereFlow dim r τ_star) (i : Fin 3) : EuclideanSpace ℝ (Fin dim) :=
  tangentialPart (F.limRelVel i) (F.limDir i)
theorem InelasticThreeSphereFlow.limTangentialVel_def
    (F : InelasticThreeSphereFlow dim r τ_star) (i : Fin 3) :
    F.limTangentialVel i = tangentialPart (F.limRelVel i) (F.limDir i) := by rfl

/-- Identifies `reducedAlpha r F.limAngle` with `((1 + r) / 2) * (-⟪ω̄₁, ω̄₂⟫)`. -/
theorem reducedAlpha_limAngle_eq {F : InelasticThreeSphereFlow dim r τ_star}
    (hF : IsNearlyLinearCollapse F) :
    reducedAlpha r F.limAngle = (1 + r) / 2 * (-inner ℝ (F.limDir 1) (F.limDir 2)) ∧
      reducedAlpha r F.limAngle = (1 + r) / 2 * |inner ℝ (F.limDir 1) (F.limDir 2)| := by
  rcases tendsto_pos_and_limDir hF with ⟨_, _, hn1, hn2, _, _, hle0, _⟩
  have hcs := abs_real_inner_le_norm (F.limDir 1) (F.limDir 2); rw [hn1, hn2, mul_one] at hcs
  rw [reducedAlpha_eq, F.limAngle_def, Real.cos_arccos (abs_le.mp hcs).1 (abs_le.mp hcs).2,
    abs_of_nonpos hle0]; exact ⟨rfl, rfl⟩

/-- The asymptotic contraction rate `F.collapseContractionRate` is strictly less than `1`, and the
normal relative velocities `η₁`, `η₂` decay exponentially at every rate
`ρ ∈ (F.collapseContractionRate, 1)`, converge to `0`, and are absolutely summable. -/
theorem nearlyLinearCollapse_normalVel_decay {F : InelasticThreeSphereFlow dim r τ_star}
    (hF : IsNearlyLinearCollapse F) :
    F.collapseContractionRate < 1 ∧
      (∀ ρ ∈ Set.Ioo F.collapseContractionRate 1, ∃ C > 0, ∀ n : ℕ,
        |F.normalVel 1 n| ≤ C * ρ ^ n ∧ |F.normalVel 2 n| ≤ C * ρ ^ n) ∧
      (∃ C > 0, ∃ ρ ∈ Set.Ioo 0 1, ∀ n : ℕ,
        |F.normalVel 1 n| ≤ C * ρ ^ n ∧ |F.normalVel 2 n| ≤ C * ρ ^ n) ∧
      Filter.Tendsto (F.normalVel 1) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (F.normalVel 2) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ inner ℝ (F.relVel 1 n) (F.relPos 1 n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ inner ℝ (F.relVel 2 n) (F.relPos 2 n)) Filter.atTop (nhds 0) ∧
      Summable (fun n ↦ |F.normalVel 1 n|) ∧ Summable (fun n ↦ |F.normalVel 2 n|) := by
  rcases (isNearlyLinearCollapse_iff F).mp hF with ⟨_, hr, _, N₀, halt⟩
  rcases tendsto_pos_and_limDir hF with ⟨_, hrel, hn1, hn2, hu1, hu2, _, _⟩
  have hcs := abs_real_inner_le_norm (F.limDir 1) (F.limDir 2); rw [hn1, hn2, mul_one] at hcs
  have hrate_lt : F.collapseContractionRate < 1 := by
    rw [F.collapseContractionRate_def]
    exact max_lt
      ((mul_le_mul_of_nonneg_left hcs (by linarith [hr.1])).trans_lt (by linarith [hr.2])) hr.2
  have hrate_pos : 0 < F.collapseContractionRate :=
    hr.1.trans_le (by rw [F.collapseContractionRate_def]; exact le_max_right _ _)
  have hexp : ∀ ρ ∈ Set.Ioo F.collapseContractionRate 1, ∃ C > 0, ∀ n : ℕ,
      |F.normalVel 1 n| ≤ C * ρ ^ n ∧ |F.normalVel 2 n| ≤ C * ρ ^ n := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := lt_trans hrate_pos hρ.1
    let μ := fun m ↦ max ((1 + r) / 2 * |inner ℝ (F.unitDir 1 (m + 1)) (F.unitDir 2 (m + 1))|) r
    have hμ_tend : Filter.Tendsto μ Filter.atTop (nhds F.collapseContractionRate) := by
      rw [F.collapseContractionRate_def]; exact ((((hu1.comp (Filter.tendsto_add_atTop_nat 1)).inner
        (hu2.comp (Filter.tendsto_add_atTop_nat 1))).abs.const_mul ((1 + r) / 2)).max
        tendsto_const_nhds)
    rcases Filter.eventually_atTop.mp (hμ_tend.eventually (Iio_mem_nhds hρ.1)) with ⟨M₁, hM₁⟩
    let M := max M₁ (N₀ + 1); let g := fun n ↦ max |F.normalVel 1 n| |F.normalVel 2 n| / ρ ^ n
    have hg_nn : ∀ n, 0 ≤ g n := fun _ ↦
      div_nonneg (le_max_of_le_left (abs_nonneg _)) (by positivity)
    have hg_step : ∀ m ≥ M, g (m + 1) ≤ g m := fun m hm ↦ by
      have hcontr := normalVel_step_contraction hr halt m (le_trans (le_max_right _ _) hm)
      dsimp only [g]; rw [pow_succ', div_le_iff₀ (by positivity)]
      exact (hcontr.trans (mul_le_mul_of_nonneg_right (hM₁ m (le_trans (le_max_left _ _) hm)).le
        (le_max_of_le_left (abs_nonneg _)))).trans_eq (by field_simp [hρ_pos.ne'])
    have hg_tail : ∀ k, g (M + k) ≤ g M := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => exact (hg_step _ (Nat.le_add_right M k)).trans ih
    let C := 1 + (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩ g
    refine ⟨C, by dsimp [C]; linarith [hg_nn 0,
      Finset.le_sup' g (Finset.mem_range.mpr (Nat.zero_lt_succ M))], fun n ↦ ?_⟩
    have hgn_le : g n ≤ C := by
      dsimp only [C]; rcases le_or_gt n M with hn | hn
      · linarith [Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))]
      · obtain ⟨k, rfl⟩ : ∃ k, n = M + k := ⟨n - M, by omega⟩
        linarith [hg_tail k, Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_self M))]
    have hmax_le := (div_le_iff₀ (by positivity : 0 < ρ ^ n)).mp hgn_le
    exact ⟨(le_max_left _ _).trans hmax_le, (le_max_right _ _).trans hmax_le⟩
  let ρ₀ := (F.collapseContractionRate + 1) / 2
  have hρ₀_mem : ρ₀ ∈ Set.Ioo F.collapseContractionRate 1 :=
    ⟨by dsimp [ρ₀]; linarith, by dsimp [ρ₀]; linarith⟩
  have hρ₀_01 : ρ₀ ∈ Set.Ioo 0 1 := ⟨lt_trans hrate_pos hρ₀_mem.1, hρ₀_mem.2⟩
  rcases hexp ρ₀ hρ₀_mem with ⟨C₀, hC₀_pos, hC₀_b⟩
  have hsum_geom := (summable_geometric_of_lt_one hρ₀_01.1.le hρ₀_01.2).mul_left C₀
  have hsum1 := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ (hC₀_b n).1) hsum_geom
  have hsum2 := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ (hC₀_b n).2) hsum_geom
  have htend1 : Filter.Tendsto (F.normalVel 1) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hsum1.tendsto_atTop_zero)
  have htend2 : Filter.Tendsto (F.normalVel 2) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hsum2.tendsto_atTop_zero)
  have hrel_in : ∀ (i : Fin 3), (0 : Fin 3) < i →
      Filter.Tendsto (F.normalVel i) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n ↦ inner ℝ (F.relVel i n) (F.relPos i n)) Filter.atTop (nhds 0) := by
    intro i _ hni
    have heq : (fun n ↦ inner ℝ (F.relVel i n) (F.relPos i n)) =
        fun n ↦ ‖F.relPos i n‖ * F.normalVel i n := by
      ext n; conv_lhs => rw [F.relPos_eq_smul_unitDir ‹_› n]
      rw [inner_smul_right, F.normalVel_def]
    rw [heq, show (0 : ℝ) = ‖F.limDir i‖ * 0 by simp]; exact (hrel i).norm.mul hni
  exact ⟨hrate_lt, hexp, ⟨C₀, hC₀_pos, ρ₀, hρ₀_01, hC₀_b⟩, htend1, htend2,
    hrel_in 1 (by decide) htend1, hrel_in 2 (by decide) htend2, hsum1, hsum2⟩

/-- Particle velocities `F.v i (F.t n)`, relative velocities `F.relVel i n`, and tangential
relative velocities `tangentialPart (F.relVel i n) (F.unitDir i n)` (`i = 1, 2`) all converge. -/
theorem nearlyLinearCollapse_vel_tendsto {F : InelasticThreeSphereFlow dim r τ_star}
    (hF : IsNearlyLinearCollapse F) :
    (∀ i : Fin 3, Filter.Tendsto (fun n ↦ F.v i (F.t n)) Filter.atTop (nhds (F.limVel i))) ∧
      (∀ i : Fin 3, Filter.Tendsto (F.relVel i) Filter.atTop (nhds (F.limRelVel i))) ∧
      Filter.Tendsto (fun n ↦ tangentialPart (F.relVel 1 n) (F.unitDir 1 n)) Filter.atTop
        (nhds (F.limTangentialVel 1)) ∧
      Filter.Tendsto (fun n ↦ tangentialPart (F.relVel 2 n) (F.unitDir 2 n)) Filter.atTop
        (nhds (F.limTangentialVel 2)) := by
  classical
  rcases nearlyLinearCollapse_normalVel_decay hF with ⟨_, _, _, _, _, _, _, hsum1, hsum2⟩
  rcases tendsto_pos_and_limDir hF with ⟨_, _, _, _, hu1, hu2, _, _⟩
  rcases (isNearlyLinearCollapse_iff F).mp hF with ⟨_, hr, _, N₀, halt⟩
  have hv_conv : ∀ i : Fin 3,
      Filter.Tendsto (fun n ↦ F.v i (F.t n)) Filter.atTop (nhds (F.limVel i)) := fun i ↦ by
    let v_sh := fun k ↦ F.v i (F.t (k + (N₀ + 1)))
    have hsum_sh := (_root_.summable_nat_add_iff (N₀ + 1)).mpr
      ((hsum1.add hsum2).mul_left ((1 + r) / 2))
    have hdist_le : ∀ k, dist (v_sh k) (v_sh (k + 1)) ≤
        (1 + r) / 2 * (|F.normalVel 1 (k + (N₀ + 1))| + |F.normalVel 2 (k + (N₀ + 1))|) := by
      intro k; dsimp only [v_sh]
      rw [dist_comm, dist_eq_norm, show k + 1 + (N₀ + 1) = k + (N₀ + 1) + 1 by omega]
      exact vel_step_norm_le hr.1.le halt (k + (N₀ + 1)) (Nat.le_add_left _ _) i
    rcases cauchySeq_tendsto_of_complete
      (cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hdist_le hsum_sh))
      with ⟨w, hw⟩
    have hex : ∃ q, Filter.Tendsto (fun n ↦ F.v i (F.t n)) Filter.atTop (nhds q) :=
      ⟨w, (Filter.tendsto_add_atTop_iff_nat (N₀ + 1)).mp hw⟩
    simp only [InelasticThreeSphereFlow.limVel, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hrel_conv : ∀ i : Fin 3, Filter.Tendsto (F.relVel i) Filter.atTop (nhds (F.limRelVel i)) :=
    fun i ↦ by rw [funext (F.relVel_def i), F.limRelVel_def]; exact (hv_conv i).sub (hv_conv 0)
  have htan : ∀ (i : Fin 3), Filter.Tendsto (F.unitDir i) Filter.atTop (nhds (F.limDir i)) →
      Filter.Tendsto (fun n ↦ tangentialPart (F.relVel i n) (F.unitDir i n)) Filter.atTop
        (nhds (F.limTangentialVel i)) := fun i hui ↦ by
    rw [show (fun n ↦ tangentialPart (F.relVel i n) (F.unitDir i n)) =
      fun n ↦ F.relVel i n - inner ℝ (F.relVel i n) (F.unitDir i n) • F.unitDir i n from
        funext fun _ ↦ tangentialPart_def _ _, F.limTangentialVel_def, tangentialPart_def]
    exact (hrel_conv i).sub (((hrel_conv i).inner hui).smul hui)
  exact ⟨hv_conv, hrel_conv, htan 1 hu1, htan 2 hu2⟩

end PropositionOneDecayAndVelocities

section ZhouKadanoffBounds

/-- Critical restitution threshold `7 - 4√3` above which no nearly-linear collapse can exist. -/
noncomputable def zkCriticalExist : ℝ := 7 - 4 * Real.sqrt 3
theorem zkCriticalExist_def : zkCriticalExist = 7 - 4 * Real.sqrt 3 := by rfl
/-- Critical restitution threshold `9 - 4√5` for linear stability of collinear collapse. -/
noncomputable def zkCriticalStab : ℝ := 9 - 4 * Real.sqrt 5
theorem zkCriticalStab_def : zkCriticalStab = 9 - 4 * Real.sqrt 5 := by rfl

private lemma tailState_d_and_cos_tendsto {dim : ℕ} {r τ_star : ℝ}
    {F : InelasticThreeSphereFlow dim r τ_star} (hF : IsNearlyLinearCollapse F) (N₀ : ℕ)
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2)) :
    let c := fun k ↦ completeCollisionMap r (F.tailState N₀ k)
      (isAdmissibleCollisionState_tailState hF.r_mem halt k).isWeaklyAdmissible
    Filter.Tendsto (fun k ↦ (F.tailState N₀ k).d) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ -inner ℝ (c k).ω₁.1 (c k).ω₂.1)
        Filter.atTop (nhds (-inner ℝ (F.limDir 1) (F.limDir 2))) := by
  intro c; rcases tendsto_pos_and_limDir hF with ⟨_, hrel, hn1, hn2, hu1, hu2, _, _⟩
  have hd_nn : ∀ k, 0 ≤ (F.tailState N₀ k).d :=
    fun k ↦ (isAdmissibleCollisionState_tailState hF.r_mem halt k).d_pos.le
  have hd_ub : ∀ k, (F.tailState N₀ k).d ≤
      (‖F.relPos 1 (k + (N₀ + 2))‖ - 1) + (‖F.relPos 2 (k + (N₀ + 2))‖ - 1) := fun k ↦ by
    have h1 := sub_nonneg.mpr (F.one_le_norm_relPos (i := 1) (by decide) (k + (N₀ + 2)))
    have h2 := sub_nonneg.mpr (F.one_le_norm_relPos (i := 2) (by decide) (k + (N₀ + 2)))
    rw [F.tailState_def, F.frameState_d, tailNextSphere_apply,
      show N₀ + 2 + k = k + (N₀ + 2) by omega]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
      simp only [hk, ↓reduceIte, one_ne_zero] <;> linarith
  have h1 := ((hrel 1).norm.comp (Filter.tendsto_add_atTop_nat (N₀ + 2))).sub
    (tendsto_const_nhds (x := (1 : ℝ)))
  have h2 := ((hrel 2).norm.comp (Filter.tendsto_add_atTop_nat (N₀ + 2))).sub
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [hn1, sub_self] at h1; rw [hn2, sub_self] at h2
  refine ⟨squeeze_zero hd_nn hd_ub (by simpa using h1.add h2), ?_⟩
  have hcos_eq : (fun k ↦ -inner ℝ (c k).ω₁.1 (c k).ω₂.1) =
      fun k ↦ -inner ℝ (F.unitDir 1 (k + (N₀ + 3))) (F.unitDir 2 (k + (N₀ + 3))) := by
    ext k; have hstep := (tailState_succ_eq_swapParticles_completeCollisionMap hF.r_mem halt k).2
    have hω₁ : (c k).ω₁.1 = (F.tailState N₀ (k + 1)).ω₂.1 := by
      dsimp [c]; rw [hstep, swapParticles_ω₂]
    have hω₂ : (c k).ω₂.1 = (F.tailState N₀ (k + 1)).ω₁.1 := by
      dsimp [c]; rw [hstep, swapParticles_ω₁]
    rw [hω₁, hω₂, F.tailState_def, F.frameState_coe_ω₁, F.frameState_coe_ω₂,
      tailActiveSphere_apply, tailNextSphere_apply, show N₀ + 2 + (k + 1) = k + (N₀ + 3) by omega]
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with hk | hk <;> simp [hk, real_inner_comm]
  rw [hcos_eq]; exact ((hu1.comp (Filter.tendsto_add_atTop_nat (N₀ + 3))).inner
    (hu2.comp (Filter.tendsto_add_atTop_nat (N₀ + 3)))).neg

/-- For every nearly-linear inelastic collapse `F`, `4 * r ≤ reducedAlpha r F.limAngle ^ 2`. -/
theorem zk_existence_reducedAlpha_sq {dim : ℕ} {r τ_star : ℝ}
    {F : InelasticThreeSphereFlow dim r τ_star} (hF : IsNearlyLinearCollapse F) :
    4 * r ≤ reducedAlpha r F.limAngle ^ 2 := by
  rcases (isNearlyLinearCollapse_iff F).mp hF with ⟨_, hr, _, N₀, halt⟩
  rcases tailState_d_and_cos_tendsto hF N₀ halt with ⟨hd_tend, hcos_tend⟩
  rcases tendsto_pos_and_limDir hF with ⟨_, _, hn1, hn2, _, _, hle0, hθ_mem⟩
  let α := reducedAlpha r F.limAngle; have hα_eq := (reducedAlpha_limAngle_eq hF).1
  have hα_nn : 0 ≤ α := reducedAlpha_nonneg hr.1.le hθ_mem
  have hα_le1 : α ≤ 1 := by
    have hcs := abs_real_inner_le_norm (F.limDir 1) (F.limDir 2)
    rw [hn1, hn2, mul_one, abs_of_nonpos hle0] at hcs
    exact (hα_eq ▸ mul_le_mul_of_nonneg_left hcs (by linarith [hr.1])).trans (by linarith [hr.2])
  by_contra hlt; push Not at hlt
  let s := fun k ↦ F.tailState N₀ k
  have hadm := fun k ↦ isAdmissibleCollisionState_tailState hr halt k
  let s' := fun k ↦ completeCollisionMap r (s k) (hadm k).isWeaklyAdmissible
  let ψ := fun k ↦ inner ℝ (s k).W₁ (s k).ω₁.1 / (-inner ℝ (s k).W₂ (s k).ω₂.1)
  let r_seq := fun k ↦ r * (1 + (s k).d) * (1 + (s (k + 1)).d)
  let α_seq := fun k ↦
    (1 + r) / 2 * (-inner ℝ (s' k).ω₁.1 (s' k).ω₂.1) * (1 + (s k).d) * (1 + (s (k + 1)).d)
  have hrec : ∀ k, 0 < ψ k ∧ ψ k < α_seq k ∧ r_seq k / (α_seq k - ψ k) ≤ ψ (k + 1) := fun k ↦ by
    have hη₁_pos := (hadm k).inner_one_pos; have hu_pos := neg_pos.mpr (hadm k).inner_two_neg
    have hstep := (tailState_succ_eq_swapParticles_completeCollisionMap hr halt k).2
    let sqζ := Real.sqrt (1 - zkParam (s k).d (s k).ω₂.1 (s k).W₂)
    have hsq_pos : 0 < sqζ := Real.sqrt_pos.mpr (sub_pos.mpr (hadm k).zkParam_lt_one)
    have hsq_le1 : sqζ ≤ 1 := Real.sqrt_le_one.mpr
      (by linarith [zkParam_nonneg (hadm k).d_pos.le (s k).ω₂.1 (s k).W₂])
    have hη₁_next : inner ℝ (s (k + 1)).W₁ (s (k + 1)).ω₁.1 =
        r * (1 + (s k).d) * (-inner ℝ (s k).W₂ (s k).ω₂.1) * sqζ := by
      dsimp only [s, sqζ]; rw [hstep, swapParticles_W₁, swapParticles_ω₁]
      exact inner_completeCollisionMap_W₂_ω₂_eq_mul_sqrt r (s k) (hadm k).isWeaklyAdmissible
    have hu_next_pos := neg_pos.mpr (hadm (k + 1)).inner_two_neg
    have hu_next_eq : -inner ℝ (s (k + 1)).W₂ (s (k + 1)).ω₂.1 =
        (1 + r) / 2 * (-inner ℝ (s' k).ω₁.1 (s' k).ω₂.1) * (1 + (s k).d) *
          (-inner ℝ (s k).W₂ (s k).ω₂.1) * sqζ - 1 / (1 + (s (k + 1)).d) *
          (inner ℝ (s k).W₁ (s k).ω₁.1 +
            collisionTime (s k).d (s k).ω₂.1 (s k).W₂ * ‖(s k).W₁‖ ^ 2) := by
      have hff := (inner_freeFlight_dir (s k).d (s k).ω₂.1 (s k).W₂).symm.trans
        (inner_freeFlight_dir_eq_mul_sqrt (s k).d (s k).ω₂.1 (s k).W₂)
      dsimp only [s, s', sqζ]
      rw [hstep, swapParticles_W₂, swapParticles_ω₂, swapParticles_d,
        inner_completeCollisionMap_W₁_ω₁, hff]; ring
    let usq := (-inner ℝ (s k).W₂ (s k).ω₂.1) * sqζ
    have husq_pos : 0 < usq := mul_pos hu_pos hsq_pos
    have hψ_le_div : ψ k ≤ inner ℝ (s k).W₁ (s k).ω₁.1 / usq :=
      div_le_div_of_nonneg_left hη₁_pos.le husq_pos (mul_le_of_le_one_right hu_pos.le hsq_le1)
    have hτ_pos := collisionTime_pos (hadm k).d_pos (hadm k).inner_two_neg
      (hadm k).isWeaklyAdmissible.zkParam_le_one
    have hτW_nn : 0 ≤ collisionTime (s k).d (s k).ω₂.1 (s k).W₂ * ‖(s k).W₁‖ ^ 2 := by positivity
    have hd1_pos : 0 < 1 + (s (k + 1)).d := by linarith [(hadm (k + 1)).d_pos]
    have hden_ub : (-inner ℝ (s (k + 1)).W₂ (s (k + 1)).ω₂.1) / usq ≤
        (α_seq k - ψ k) / (1 + (s (k + 1)).d) := by
      rw [hu_next_eq, sub_div]
      have hmain : (1 + r) / 2 * (-inner ℝ (s' k).ω₁.1 (s' k).ω₂.1) * (1 + (s k).d) *
          (-inner ℝ (s k).W₂ (s k).ω₂.1) * sqζ / usq =
          (1 + r) / 2 * (-inner ℝ (s' k).ω₁.1 (s' k).ω₂.1) * (1 + (s k).d) := by
        dsimp only [usq]
        rw [mul_assoc _ (-inner ℝ (s k).W₂ (s k).ω₂.1) sqζ,
          mul_div_cancel_right₀ _ (mul_pos hu_pos hsq_pos).ne']
      have hsum_le : inner ℝ (s k).W₁ (s k).ω₁.1 ≤
          inner ℝ (s k).W₁ (s k).ω₁.1 +
            collisionTime (s k).d (s k).ω₂.1 (s k).W₂ * ‖(s k).W₁‖ ^ 2 := by linarith
      have hsub := mul_le_mul_of_nonneg_left
        (hψ_le_div.trans (div_le_div_of_nonneg_right hsum_le husq_pos.le))
        (by positivity : 0 ≤ 1 / (1 + (s (k + 1)).d))
      rw [← mul_div_assoc (1 / (1 + (s (k + 1)).d)) _ usq] at hsub
      have hα_eq' : (1 + r) / 2 * (-inner ℝ (s' k).ω₁.1 (s' k).ω₂.1) * (1 + (s k).d) -
          1 / (1 + (s (k + 1)).d) * ψ k = (α_seq k - ψ k) / (1 + (s (k + 1)).d) := by
        dsimp only [α_seq]; field_simp [hd1_pos.ne']
      dsimp only [ψ] at hsub hα_eq' ⊢; linarith [hmain, hsub, hα_eq']
    have hquot_pos := div_pos hu_next_pos husq_pos
    have hα_sub_pos : 0 < α_seq k - ψ k :=
      (div_pos_iff_of_pos_right hd1_pos).mp (lt_of_lt_of_le hquot_pos hden_ub)
    refine ⟨div_pos hη₁_pos hu_pos, sub_pos.mp hα_sub_pos, ?_⟩
    have hd0_pos : 0 < 1 + (s k).d := by linarith [(hadm k).d_pos]
    have hr0 : 0 < r := hr.1
    have hlhs_eq : inner ℝ (s (k + 1)).W₁ (s (k + 1)).ω₁.1 / usq = r * (1 + (s k).d) := by
      rw [hη₁_next]; dsimp only [usq]; rw [mul_assoc (r * (1 + (s k).d)), mul_div_cancel_right₀ _
        (mul_pos hu_pos hsq_pos).ne']
    have hψ_next_eq : ψ (k + 1) = (inner ℝ (s (k + 1)).W₁ (s (k + 1)).ω₁.1 / usq) /
        ((-inner ℝ (s (k + 1)).W₂ (s (k + 1)).ω₂.1) / usq) := by
      dsimp only [ψ]; rw [div_div_div_cancel_right₀ husq_pos.ne']
    have hr_seq_eq : r_seq k / (α_seq k - ψ k) =
        (r * (1 + (s k).d)) / ((α_seq k - ψ k) / (1 + (s (k + 1)).d)) := by
      dsimp only [r_seq]; field_simp [hd1_pos.ne', hα_sub_pos.ne']
    rw [hψ_next_eq, hlhs_eq, hr_seq_eq]
    exact div_le_div_of_nonneg_left (by positivity) hquot_pos hden_ub
  have h1d_tend : Filter.Tendsto (fun k ↦ 1 + (s k).d) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hd_tend
  have h1d_succ := h1d_tend.comp (Filter.tendsto_add_atTop_nat 1)
  have hr_tend : Filter.Tendsto r_seq Filter.atTop (nhds r) := by
    simpa [r_seq] using (tendsto_const_nhds.mul h1d_tend).mul h1d_succ
  have hα_tend : Filter.Tendsto α_seq Filter.atTop (nhds α) := by
    dsimp only [α, α_seq, s', s]; rw [hα_eq]
    simpa only [mul_one, Function.comp_apply] using
      ((hcos_tend.const_mul ((1 + r) / 2)).mul h1d_tend).mul h1d_succ
  let gap := 4 * r - α ^ 2; have hgap_pos : 0 < gap := sub_pos.mpr hlt
  let ε := min (r / 2) (min 1 (gap / 14))
  have hε_pos : 0 < ε := lt_min (by linarith [hr.1]) (lt_min zero_lt_one (by positivity))
  have hε_r : ε ≤ r / 2 := min_le_left _ _
  have hε_1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_gap : ε ≤ gap / 14 := (min_le_right _ _).trans (min_le_right _ _)
  let R := r - ε; let A := α + ε
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hdisc_pos : 0 < 4 * R - A ^ 2 := by
    linarith [show 4 * R - A ^ 2 = gap - ε * (4 + 2 * α + ε) by dsimp only [R, A, gap]; ring,
      mul_le_mul hε_gap (by linarith : 4 + 2 * α + ε ≤ 7) (by positivity) (by positivity)]
  rcases Filter.eventually_atTop.mp
    ((hr_tend.eventually (Ioi_mem_nhds (show R < r by dsimp [R]; linarith))).and
      (hα_tend.eventually (Iio_mem_nhds (show α < A by dsimp [A]; linarith)))) with ⟨K, hK⟩
  let δ := (4 * R - A ^ 2) / (4 * A); have hδ_pos : 0 < δ := div_pos hdisc_pos (by positivity)
  have hstep_δ : ∀ k ≥ K, ψ k < A ∧ ψ k + δ ≤ ψ (k + 1) := fun k hk ↦ by
    rcases hK k hk with ⟨hRk, hAk⟩; rcases hrec k with ⟨_, hψα, hψ_ge⟩
    have hψA : ψ k < A := lt_trans hψα hAk; have hA_sub_pos : 0 < A - ψ k := sub_pos.mpr hψA
    have hα_sub_pos : 0 < α_seq k - ψ k := sub_pos.mpr hψα
    have h1 : R / (A - ψ k) ≤ r_seq k / (α_seq k - ψ k) :=
      (div_le_div_of_nonneg_left hR_pos.le hα_sub_pos (by linarith)).trans
        (div_le_div_of_nonneg_right hRk.le hα_sub_pos.le)
    have h2 : R / (A - ψ k) - ψ k = ((4 * R - A ^ 2) / 4 + (ψ k - A / 2) ^ 2) / (A - ψ k) := by
      field_simp [hA_sub_pos.ne']; ring
    have h3 : δ ≤ ((4 * R - A ^ 2) / 4 + (ψ k - A / 2) ^ 2) / (A - ψ k) := by
      rw [show δ = ((4 * R - A ^ 2) / 4) / A by dsimp only [δ]; rw [div_div]]
      exact (div_le_div_of_nonneg_left (by positivity) hA_sub_pos (by linarith)).trans
        (div_le_div_of_nonneg_right (by linarith [sq_nonneg (ψ k - A / 2)]) hA_sub_pos.le)
    exact ⟨hψA, by linarith⟩
  have hind : ∀ m : ℕ, ψ K + m * δ ≤ ψ (K + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc]
      linarith [(hstep_δ (K + m) (Nat.le_add_right K m)).2]
  rcases exists_nat_gt (A / δ) with ⟨m, hm⟩
  linarith [hind m, (div_lt_iff₀ hδ_pos).mp hm,
    (hstep_δ (K + m) (Nat.le_add_right K m)).1, (hrec K).1]
/-- Cosine form of the limiting contact-angle existence bound:
`4 * √r / (1 + r) ≤ -⟪F.limDir 1, F.limDir 2⟫`. -/
theorem zk_existence_cos_bound {dim : ℕ} {r τ_star : ℝ}
    {F : InelasticThreeSphereFlow dim r τ_star} (hF : IsNearlyLinearCollapse F) :
    4 * Real.sqrt r / (1 + r) ≤ -inner ℝ (F.limDir 1) (F.limDir 2) := by
  have hsq := zk_existence_reducedAlpha_sq hF
  have hα_nn := reducedAlpha_nonneg hF.r_mem.1.le (tendsto_pos_and_limDir hF).2.2.2.2.2.2.2
  have h4 : (2 * Real.sqrt r) ^ 2 ≤ reducedAlpha r F.limAngle ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hF.r_mem.1.le]; linarith
  have hle : 2 * Real.sqrt r ≤ reducedAlpha r F.limAngle := by nlinarith [Real.sqrt_nonneg r]
  rw [(reducedAlpha_limAngle_eq hF).1] at hle
  rw [div_le_iff₀ (by linarith [hF.r_mem.1] : 0 < 1 + r)]; linarith
/-- Every nearly-linear inelastic collapse satisfies `r ≤ zkCriticalExist` (`7 - 4√3`). -/
theorem r_le_zkCriticalExist {dim : ℕ} {r τ_star : ℝ}
    {F : InelasticThreeSphereFlow dim r τ_star} (hF : IsNearlyLinearCollapse F) :
    r ≤ zkCriticalExist := by
  rcases tendsto_pos_and_limDir hF with ⟨_, _, hn1, hn2, _, _, hle0, _⟩
  have hcs := abs_real_inner_le_norm (F.limDir 1) (F.limDir 2)
  rw [hn1, hn2, mul_one, abs_of_nonpos hle0] at hcs
  have h1 : 4 * Real.sqrt r ≤ 1 + r :=
    (div_le_one (by linarith [hF.r_mem.1])).mp ((zk_existence_cos_bound hF).trans hcs)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, Real.sq_sqrt hF.r_mem.1.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at h2
  have h3 : (4 * Real.sqrt 3) ^ 2 ≤ (7 - r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  rw [zkCriticalExist_def]; nlinarith [Real.sqrt_nonneg 3, hF.r_mem.2]
/-- Equivalence between cosine and `reducedAlpha` forms of the collinear stability condition. -/
theorem zk_stability_iff_reducedAlpha {r θ : ℝ} (hr : 0 ≤ r) :
    2 * r ^ ((1 : ℝ) / 3) * (1 + r ^ ((1 : ℝ) / 3)) / (1 + r) < -Real.cos θ ↔
      r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ := by
  have h23 : r ^ ((2 : ℝ) / 3) = (r ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [show (2 : ℝ) / 3 = (1 / 3 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_mul hr, Real.rpow_natCast]
  rw [reducedAlpha_eq, div_lt_iff₀ (by linarith : 0 < 1 + r), h23]
  constructor <;> intro h <;> linarith
/-- For `r ∈ (0, 1)`, the collinear stability angle threshold is `< 1` iff `r < zkCriticalStab`. -/
theorem zk_stability_threshold_lt_one_iff {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    2 * r ^ ((1 : ℝ) / 3) * (1 + r ^ ((1 : ℝ) / 3)) / (1 + r) < 1 ↔ r < zkCriticalStab := by
  let x := r ^ ((1 : ℝ) / 3); have hx_pos : 0 < x := Real.rpow_pos_of_pos hr.1 _
  have hx_lt1 : x < 1 := Real.rpow_lt_one hr.1.le hr.2 (by norm_num)
  have hx_cube : x ^ 3 = r := by
    dsimp only [x]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr.1.le]; norm_num
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  let x_crit := (3 - Real.sqrt 5) / 2; have hxc_pos : 0 < x_crit := by dsimp [x_crit]; nlinarith
  have hxc_cube : x_crit ^ 3 = zkCriticalStab := by
    dsimp only [x_crit]; rw [zkCriticalStab_def]; linear_combination (9 - Real.sqrt 5) / 8 * hs5_sq
  rw [div_lt_one (by linarith [hr.1] : 0 < 1 + r)]
  change 2 * x * (1 + x) < 1 + r ↔ r < zkCriticalStab; rw [← hx_cube, ← hxc_cube]
  have hpoly : 1 + x ^ 3 - 2 * x * (1 + x) = (1 + x) * ((3 / 2 - x) ^ 2 - (Real.sqrt 5 / 2) ^ 2) :=
    by linear_combination (1 + x) / 4 * hs5_sq
  have h1 : 2 * x * (1 + x) < 1 + x ^ 3 ↔ x < x_crit := ⟨fun h ↦ by
      have hsq : (Real.sqrt 5 / 2) ^ 2 < (3 / 2 - x) ^ 2 := by
        by_contra hle; push Not at hle
        linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + x) (sub_nonpos.mpr hle)]
      have hlt : Real.sqrt 5 / 2 < 3 / 2 - x := by nlinarith
      dsimp only [x_crit]; linarith,
    fun h ↦ by
      have hlt : Real.sqrt 5 / 2 < 3 / 2 - x := by dsimp only [x_crit] at h; linarith
      linarith [mul_pos (by linarith : 0 < 1 + x) (sub_pos.mpr (by nlinarith :
        (Real.sqrt 5 / 2) ^ 2 < (3 / 2 - x) ^ 2))]⟩
  have hcm : ∀ {a b : ℝ}, 0 < a → a < b → a ^ 3 < b ^ 3 := fun {a b} ha hab ↦ by
    have hb := lt_trans ha hab; have hpos : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
    nlinarith [show b ^ 3 - a ^ 3 = (b - a) * (a ^ 2 + a * b + b ^ 2) by ring]
  exact h1.trans ⟨hcm hx_pos, fun h ↦ not_le.mp fun hle ↦ not_le_of_gt h
    ((eq_or_lt_of_le hle).elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (hcm hxc_pos hlt).le)⟩
end ZhouKadanoffBounds
section AsymptoticComparisons
variable {dim : ℕ} {r τ_star : ℝ}
private lemma isBigO_of_ev_norm_le {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {g : ℕ → ℝ} (c : ℝ) (h : ∀ᶠ n in Filter.atTop, ‖f n‖ ≤ c * |g n|) :
    f =O[Filter.atTop] g :=
  Asymptotics.IsBigO.of_bound c (h.mono fun _ hn ↦ by simpa only [Real.norm_eq_abs] using hn)
private lemma norm_proj_diff_le {W ω ω' : EuclideanSpace ℝ (Fin dim)}
    (hω : ‖ω‖ = 1) (hω' : ‖ω'‖ = 1) :
    ‖inner ℝ W ω • ω - inner ℝ W ω' • ω'‖ ≤ 2 * ‖W‖ * ‖ω' - ω‖ := by
  have hid : inner ℝ W ω • ω - inner ℝ W ω' • ω' =
      inner ℝ W (ω - ω') • ω + inner ℝ W ω' • (ω - ω') := by
    rw [inner_sub_right, sub_smul, smul_sub]; abel
  have h1 : ‖inner ℝ W (ω - ω') • ω‖ ≤ ‖W‖ * ‖ω' - ω‖ := by
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, norm_sub_rev ω' ω]
    exact abs_real_inner_le_norm W (ω - ω')
  have h2 : ‖inner ℝ W ω' • (ω - ω')‖ ≤ ‖W‖ * ‖ω' - ω‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_sub_rev ω ω']
    have hcs := abs_real_inner_le_norm W ω'; rw [hω', mul_one] at hcs
    exact mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
  rw [hid]; linarith [norm_add_le (inner ℝ W (ω - ω') • ω) (inner ℝ W ω' • (ω - ω'))]
/-- Non-vanishing limiting tangential relative velocity `F.limTangentialVel i ≠ 0` (`i = 1` or `2`)
implies a uniform eventual positive lower bound on `‖F.relVel i m‖`. -/
theorem eventually_norm_relVel_ge_of_limTangentialVel_ne_zero
    {F : InelasticThreeSphereFlow dim r τ_star} (hF : IsNearlyLinearCollapse F)
    {i : Fin 3} (hi : i = 1 ∨ i = 2) (hne : F.limTangentialVel i ≠ 0) :
    ∃ w_bar > 0, ∀ᶠ m in Filter.atTop, w_bar ≤ ‖F.relVel i m‖ := by
  have htend : Filter.Tendsto (fun m ↦ tangentialPart (F.relVel i m) (F.unitDir i m))
      Filter.atTop (nhds (F.limTangentialVel i)) :=
    hi.elim (fun h ↦ h ▸ (nearlyLinearCollapse_vel_tendsto hF).2.2.1)
      (fun h ↦ h ▸ (nearlyLinearCollapse_vel_tendsto hF).2.2.2)
  have hpos : 0 < ‖F.limTangentialVel i‖ := norm_pos_iff.mpr hne
  refine ⟨‖F.limTangentialVel i‖ / 2, half_pos hpos, ?_⟩
  filter_upwards [htend.norm.eventually (Ici_mem_nhds (half_lt_self hpos))] with m hm
  exact hm.trans (norm_tangentialPart_le (F.relVel i m)
    (F.norm_unitDir (by rcases hi with rfl | rfl <;> decide) m))
/-- The 11 asymptotic comparison estimates of Proposition 2 / Remark 2 along a pair of
pre- and post-collision frame sequences `(s n, s' n)`. -/
def StepAsymptoticComparisons (s s' : ℕ → CollisionFrameState dim) : Prop :=
  let τ := fun n ↦ collisionTime (s n).d (s n).ω₂.1 (s n).W₂
  let η₁ := fun n ↦ inner ℝ (s n).W₁ (s n).ω₁.1; let η₂ := fun n ↦ inner ℝ (s n).W₂ (s n).ω₂.1
  (fun n ↦ zkParam (s n).d (s n).ω₂.1 (s n).W₂) =Θ[Filter.atTop] (fun n ↦ (s n).d / η₂ n ^ 2) ∧
    τ =O[Filter.atTop] η₂ ∧ (fun n ↦ (s n).d) =O[Filter.atTop] (fun n ↦ η₂ n ^ 2) ∧
    (fun n ↦ (s' n).d) =O[Filter.atTop] (fun n ↦ η₁ n * τ n) ∧
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop,
      |inner ℝ (s' n).W₁ (s' n).ω₁.1| ≤ C₁ * |η₁ n| + C₂ * |η₂ n|) ∧
    (fun n ↦ inner ℝ (s' n).W₁ (s' n).ω₁.1) =O[Filter.atTop] η₂ ∧
    (fun n ↦ inner ℝ (s' n).W₂ (s' n).ω₂.1) =O[Filter.atTop] η₂ ∧
    (fun n ↦ (s' n).ω₁.1 - (s n).ω₁.1) =O[Filter.atTop] τ ∧
    (fun n ↦ (s' n).ω₂.1 - (s n).ω₂.1) =O[Filter.atTop] τ ∧
    (fun n ↦ tangentialPart (s' n).W₁ (s' n).ω₁.1 -
      tangentialPart (s n).W₁ (s n).ω₁.1) =O[Filter.atTop] η₂ ∧
    (fun n ↦ tangentialPart (s' n).W₂ (s' n).ω₂.1 -
      tangentialPart (s n).W₂ (s n).ω₂.1) =O[Filter.atTop] τ
@[simp, grind =]
theorem stepAsymptoticComparisons_iff (s s' : ℕ → CollisionFrameState dim) :
    StepAsymptoticComparisons s s' ↔
      (let τ := fun n ↦ collisionTime (s n).d (s n).ω₂.1 (s n).W₂
       let η₁ := fun n ↦ inner ℝ (s n).W₁ (s n).ω₁.1
       let η₂ := fun n ↦ inner ℝ (s n).W₂ (s n).ω₂.1
       (fun n ↦ zkParam (s n).d (s n).ω₂.1 (s n).W₂) =Θ[Filter.atTop]
         (fun n ↦ (s n).d / η₂ n ^ 2) ∧
         τ =O[Filter.atTop] η₂ ∧ (fun n ↦ (s n).d) =O[Filter.atTop] (fun n ↦ η₂ n ^ 2) ∧
         (fun n ↦ (s' n).d) =O[Filter.atTop] (fun n ↦ η₁ n * τ n) ∧
         (∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop,
           |inner ℝ (s' n).W₁ (s' n).ω₁.1| ≤ C₁ * |η₁ n| + C₂ * |η₂ n|) ∧
         (fun n ↦ inner ℝ (s' n).W₁ (s' n).ω₁.1) =O[Filter.atTop] η₂ ∧
         (fun n ↦ inner ℝ (s' n).W₂ (s' n).ω₂.1) =O[Filter.atTop] η₂ ∧
         (fun n ↦ (s' n).ω₁.1 - (s n).ω₁.1) =O[Filter.atTop] τ ∧
         (fun n ↦ (s' n).ω₂.1 - (s n).ω₂.1) =O[Filter.atTop] τ ∧
         (fun n ↦ tangentialPart (s' n).W₁ (s' n).ω₁.1 -
           tangentialPart (s n).W₁ (s n).ω₁.1) =O[Filter.atTop] η₂ ∧
         (fun n ↦ tangentialPart (s' n).W₂ (s' n).ω₂.1 -
           tangentialPart (s n).W₂ (s n).ω₂.1) =O[Filter.atTop] τ) := Iff.rfl
private lemma tailSubseq_asymptotic_comparisons {F : InelasticThreeSphereFlow dim r τ_star}
    (hF : IsNearlyLinearCollapse F) {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2))
    {idx : ℕ → ℕ} (hidx : Filter.Tendsto idx Filter.atTop Filter.atTop)
    (hw : ∃ w_bar > 0, ∀ᶠ n in Filter.atTop, w_bar ≤ ‖(F.tailState N₀ (idx n)).W₂‖) :
    StepAsymptoticComparisons (fun n ↦ F.tailState N₀ (idx n))
      (fun n ↦ completeCollisionMap r (F.tailState N₀ (idx n))
        (isAdmissibleCollisionState_tailState hF.r_mem halt (idx n)).isWeaklyAdmissible) := by
  rw [stepAsymptoticComparisons_iff]
  let s := fun n ↦ F.tailState N₀ (idx n)
  let s' := fun n ↦ completeCollisionMap r (s n)
    (isAdmissibleCollisionState_tailState hF.r_mem halt (idx n)).isWeaklyAdmissible
  let τ := fun n ↦ collisionTime (s n).d (s n).ω₂.1 (s n).W₂
  let η₁ := fun n ↦ inner ℝ (s n).W₁ (s n).ω₁.1
  let η₂ := fun n ↦ inner ℝ (s n).W₂ (s n).ω₂.1
  change (fun n ↦ zkParam (s n).d (s n).ω₂.1 (s n).W₂) =Θ[Filter.atTop]
      (fun n ↦ (s n).d / η₂ n ^ 2) ∧
    τ =O[Filter.atTop] η₂ ∧ (fun n ↦ (s n).d) =O[Filter.atTop] (fun n ↦ η₂ n ^ 2) ∧
    (fun n ↦ (s' n).d) =O[Filter.atTop] (fun n ↦ η₁ n * τ n) ∧
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop,
      |inner ℝ (s' n).W₁ (s' n).ω₁.1| ≤ C₁ * |η₁ n| + C₂ * |η₂ n|) ∧
    (fun n ↦ inner ℝ (s' n).W₁ (s' n).ω₁.1) =O[Filter.atTop] η₂ ∧
    (fun n ↦ inner ℝ (s' n).W₂ (s' n).ω₂.1) =O[Filter.atTop] η₂ ∧
    (fun n ↦ (s' n).ω₁.1 - (s n).ω₁.1) =O[Filter.atTop] τ ∧
    (fun n ↦ (s' n).ω₂.1 - (s n).ω₂.1) =O[Filter.atTop] τ ∧
    (fun n ↦ tangentialPart (s' n).W₁ (s' n).ω₁.1 -
      tangentialPart (s n).W₁ (s n).ω₁.1) =O[Filter.atTop] η₂ ∧
    (fun n ↦ tangentialPart (s' n).W₂ (s' n).ω₂.1 -
      tangentialPart (s n).W₂ (s n).ω₂.1) =O[Filter.atTop] τ
  have hr := hF.r_mem; rcases hw with ⟨w_bar, hw_pos, hw_ev⟩
  have hadm := fun n ↦ isAdmissibleCollisionState_tailState hr halt (idx n)
  have hτ_pos := fun n ↦ collisionTime_pos (hadm n).d_pos (hadm n).inner_two_neg
    (hadm n).isWeaklyAdmissible.zkParam_le_one
  have hd'_pos := fun n ↦ completeCollisionMap_d_pos r (s n) (hadm n).isWeaklyAdmissible
  let V := max 1 (2 * Real.sqrt (∑ j : Fin 3, ‖F.v j 0‖ ^ 2))
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrel_le_V : ∀ (i : Fin 3) (m : ℕ), ‖F.relVel i m‖ ≤ V := fun i m ↦ by
    rw [F.relVel_def]; linarith [norm_sub_le (F.v i (F.t m)) (F.v 0 (F.t m)),
      F.norm_vel_at_le hr.1.le hr.2.le i m, F.norm_vel_at_le hr.1.le hr.2.le 0 m,
      le_max_right 1 (2 * Real.sqrt (∑ j : Fin 3, ‖F.v j 0‖ ^ 2))]
  have hW_le_V : ∀ n, ‖(s n).W₁‖ ≤ V ∧ ‖(s n).W₂‖ ≤ V := fun n ↦ by
    dsimp only [s]; rw [F.tailState_def, F.frameState_W₁, F.frameState_W₂]
    exact ⟨hrel_le_V _ _, hrel_le_V _ _⟩
  have hd_ev1 : ∀ᶠ n in Filter.atTop, (s n).d ≤ 1 :=
    (((tailState_d_and_cos_tendsto hF N₀ halt).1.comp hidx).eventually
      (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  rcases nearlyLinearCollapse_normalVel_decay hF with ⟨_, _, _, ht1, ht2, _, _, _, _⟩
  have hη₂_tend : Filter.Tendsto (fun n ↦ |η₂ n|) Filter.atTop (nhds 0) := by
    have hsh : Filter.Tendsto (fun n ↦ N₀ + 2 + idx n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ (Filter.tendsto_atTop.mp hidx b).mono fun _ hn ↦ by omega
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa using (ht1.abs.comp hsh).add (ht2.abs.comp hsh))
    dsimp only [η₂, s]
    rw [F.tailState_def, F.frameState_W₂, F.frameState_coe_ω₂, ← F.normalVel_def,
      tailNextSphere_apply]
    rcases Nat.mod_two_eq_zero_or_one (idx n) with h | h <;>
      simp only [h, one_ne_zero, ↓reduceIte] <;>
      linarith [abs_nonneg (F.normalVel 1 (N₀ + 2 + idx n)),
        abs_nonneg (F.normalVel 2 (N₀ + 2 + idx n))]
  have hη₂_ev1 : ∀ᶠ n in Filter.atTop, -η₂ n ≤ 1 :=
    (hη₂_tend.eventually (Iio_mem_nhds zero_lt_one)).mono fun n h ↦ by
      rw [abs_of_neg (hadm n).inner_two_neg] at h; exact h.le
  have hζ_ub : (fun n ↦ zkParam (s n).d (s n).ω₂.1 (s n).W₂) =O[Filter.atTop]
      (fun n ↦ (s n).d / η₂ n ^ 2) :=
    isBigO_of_ev_norm_le (3 * V ^ 2) (hd_ev1.mono fun n hdn ↦ by
      have hd0 := (hadm n).d_pos; have hη0 := sq_pos_of_ne_zero (hadm n).inner_two_neg.ne
      rw [Real.norm_eq_abs, abs_of_nonneg (zkParam_nonneg hd0.le (s n).ω₂.1 (s n).W₂),
        abs_of_pos (div_pos hd0 hη0), zkParam_def, div_le_iff₀ (mul_pos (by positivity) hη0)]
      have hnum : (s n).d * (2 + (s n).d) * ‖(s n).W₂‖ ^ 2 ≤ 3 * V ^ 2 * (s n).d := by
        linarith [mul_le_mul (mul_le_mul_of_nonneg_left (show 2 + (s n).d ≤ 3 by linarith) hd0.le)
          (pow_le_pow_left₀ (norm_nonneg _) (hW_le_V n).2 2) (sq_nonneg _) (by positivity)]
      have hη_ne : η₂ n ≠ 0 := (hadm n).inner_two_neg.ne
      exact hnum.trans ((by field_simp [hη_ne] :
        3 * V ^ 2 * (s n).d = 3 * V ^ 2 * ((s n).d / η₂ n ^ 2) * η₂ n ^ 2).trans_le
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hη0.le (by nlinarith)) (by positivity))))
  have hζ_lb_ev : ∀ᶠ n in Filter.atTop,
      (s n).d / η₂ n ^ 2 ≤ 2 / w_bar ^ 2 * zkParam (s n).d (s n).ω₂.1 (s n).W₂ := by
    filter_upwards [hd_ev1, hw_ev] with n hdn hwn
    have hd0 := (hadm n).d_pos; have hη0 := sq_pos_of_ne_zero (hadm n).inner_two_neg.ne
    rw [zkParam_def]
    have h1 : 2 * w_bar ^ 2 * (s n).d ≤ (s n).d * (2 + (s n).d) * ‖(s n).W₂‖ ^ 2 := by
      linarith [mul_le_mul (show 2 * (s n).d ≤ (s n).d * (2 + (s n).d) by nlinarith)
        (pow_le_pow_left₀ hw_pos.le hwn 2) (by positivity) (by positivity)]
    rw [show (s n).d / η₂ n ^ 2 = 2 / w_bar ^ 2 * ((2 * w_bar ^ 2 * (s n).d) / (4 * η₂ n ^ 2)) by
      field_simp [hw_pos.ne', hη0.ne']; ring]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h1 (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) hη0)
        (mul_le_mul_of_nonneg_right (by nlinarith) hη0.le))) (by positivity)
  have hζ_lb : (fun n ↦ (s n).d / η₂ n ^ 2) =O[Filter.atTop]
      (fun n ↦ zkParam (s n).d (s n).ω₂.1 (s n).W₂) :=
    isBigO_of_ev_norm_le (2 / w_bar ^ 2) (hζ_lb_ev.mono fun n hn ↦ by
      have hd0 := (hadm n).d_pos; have hη0 := sq_pos_of_ne_zero (hadm n).inner_two_neg.ne
      rwa [Real.norm_eq_abs, abs_of_pos (div_pos hd0 hη0),
        abs_of_nonneg (zkParam_nonneg hd0.le (s n).ω₂.1 (s n).W₂)])
  have hd_ev_sq : ∀ᶠ n in Filter.atTop, (s n).d ≤ 2 / w_bar ^ 2 * η₂ n ^ 2 :=
    hζ_lb_ev.mono fun n hn ↦ (div_le_iff₀ (sq_pos_of_ne_zero (hadm n).inner_two_neg.ne)).mp
      (hn.trans (mul_le_of_le_one_right (by positivity) (hadm n).isWeaklyAdmissible.zkParam_le_one))
  have hd_bigO : (fun n ↦ (s n).d) =O[Filter.atTop] (fun n ↦ η₂ n ^ 2) :=
    isBigO_of_ev_norm_le (2 / w_bar ^ 2) (hd_ev_sq.mono fun n hn ↦ by
      rwa [Real.norm_eq_abs, abs_of_pos (hadm n).d_pos, abs_of_nonneg (sq_nonneg _)])
  have hτ_ev : ∀ᶠ n in Filter.atTop, τ n ≤ 4 / w_bar ^ 2 * (-η₂ n) :=
    hd_ev_sq.mono fun n hn ↦ by
      have hu_pos := neg_pos.mpr (hadm n).inner_two_neg
      exact (collisionTime_le_two_mul_d_div (hadm n).d_pos (hadm n).inner_two_neg
        (hadm n).isWeaklyAdmissible.zkParam_le_one).trans
        ((div_le_div_of_nonneg_right (by linarith) hu_pos.le).trans_eq
          (by field_simp [hu_pos.ne']; ring : 2 * (2 / w_bar ^ 2 * η₂ n ^ 2) / (-η₂ n) = _))
  have hτ_bigO : τ =O[Filter.atTop] η₂ :=
    isBigO_of_ev_norm_le (4 / w_bar ^ 2) (hτ_ev.mono fun n hn ↦ by
      rwa [Real.norm_eq_abs, abs_of_pos (hτ_pos n), abs_of_neg (hadm n).inner_two_neg])
  let C_τ := 4 / w_bar ^ 2 * ((1 + r) / (2 * r))
  have hC_τ_pos : 0 < C_τ :=
    mul_pos (by positivity) (div_pos (by linarith [hr.1]) (by linarith [hr.1]))
  have hd'_ev : ∀ᶠ n in Filter.atTop, (s' n).d ≤ (1 + 1 / 2 * V ^ 2 * C_τ) * (η₁ n * τ n) := by
    filter_upwards [hτ_ev] with n hτn
    have hratio := tailState_inner_two_abs_le hr halt (idx n)
    change |η₂ n| ≤ (1 + r) / (2 * r) * η₁ n at hratio
    rw [abs_of_neg (hadm n).inner_two_neg] at hratio
    have hτ_η₁ : τ n ≤ C_τ * η₁ n := hτn.trans
      ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (by dsimp only [C_τ]; ring))
    have hquad : (s' n).d ≤ η₁ n * τ n + 1 / 2 * ‖(s n).W₁‖ ^ 2 * τ n ^ 2 := by
      dsimp only [s', τ, η₁]; rw [completeCollisionMap_d]
      exact nextGap_le (hadm n).d_pos (hadm n).inner_one_pos.le (hadm n).inner_two_neg
        (hadm n).isWeaklyAdmissible.zkParam_le_one
    have hτ_sq : τ n ^ 2 ≤ C_τ * (η₁ n * τ n) := by
      rw [sq]; exact (mul_le_mul_of_nonneg_right hτ_η₁ (hτ_pos n).le).trans_eq (by ring)
    linarith [mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hW_le_V n).1 2) hτ_sq
      (sq_nonneg _) (by positivity)]
  have hd'_bigO : (fun n ↦ (s' n).d) =O[Filter.atTop] (fun n ↦ η₁ n * τ n) :=
    isBigO_of_ev_norm_le (1 + 1 / 2 * V ^ 2 * C_τ) (hd'_ev.mono fun n hn ↦ by
      rwa [Real.norm_eq_abs, abs_of_pos (hd'_pos n),
        abs_of_pos (mul_pos (hadm n).inner_one_pos (hτ_pos n))])
  have hη₂'_ev : ∀ᶠ n in Filter.atTop,
      0 < inner ℝ (s' n).W₂ (s' n).ω₂.1 ∧ inner ℝ (s' n).W₂ (s' n).ω₂.1 ≤ 2 * r * |η₂ n| := by
    filter_upwards [hd_ev1] with n hdn
    have hpos := inner_completeCollisionMap_W₂_ω₂_pos hr.1 (s n) (hadm n)
    have heq := inner_completeCollisionMap_W₂_ω₂_eq_mul_sqrt r (s n) (hadm n).isWeaklyAdmissible
    have hsq1 : Real.sqrt (1 - zkParam (s n).d (s n).ω₂.1 (s n).W₂) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [zkParam_nonneg (hadm n).d_pos.le (s n).ω₂.1 (s n).W₂])
    have hu_pos := neg_pos.mpr (hadm n).inner_two_neg
    have hd1 : 0 < 1 + (s n).d := by linarith [(hadm n).d_pos]
    have h1 := (mul_le_of_le_one_right (by positivity : 0 ≤ (1 + (s n).d) * (-η₂ n)) hsq1).trans
      (mul_le_mul_of_nonneg_right (by linarith : 1 + (s n).d ≤ 2) hu_pos.le)
    refine ⟨hpos, ?_⟩; dsimp only [s']; rw [heq, abs_of_neg (hadm n).inner_two_neg]
    linarith [mul_le_mul_of_nonneg_left h1 hr.1.le]
  have hη₂'_bigO : (fun n ↦ inner ℝ (s' n).W₂ (s' n).ω₂.1) =O[Filter.atTop] η₂ :=
    isBigO_of_ev_norm_le (2 * r) (hη₂'_ev.mono fun n hn ↦ by
      rw [Real.norm_eq_abs, abs_of_pos hn.1]; exact hn.2)
  have hη₁'_ev : ∀ᶠ n in Filter.atTop, |inner ℝ (s' n).W₁ (s' n).ω₁.1| ≤ (1 + r) * |η₂ n| := by
    filter_upwards [hη₂'_ev] with n h2n
    have hstep := (tailState_succ_eq_swapParticles_completeCollisionMap hr halt (idx n)).2
    have hrat := tailState_inner_two_abs_le hr halt (idx n + 1)
    rw [hstep, swapParticles_W₂, swapParticles_ω₂, swapParticles_W₁, swapParticles_ω₁] at hrat
    exact hrat.trans ((mul_le_mul_of_nonneg_left h2n.2
      (div_nonneg (by linarith [hr.1]) (by linarith [hr.1]))).trans_eq (by field_simp [hr.1.ne']))
  have hη₁'_lin : ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop,
      |inner ℝ (s' n).W₁ (s' n).ω₁.1| ≤ C₁ * |η₁ n| + C₂ * |η₂ n| :=
    ⟨1, zero_lt_one, 1 + r, by linarith [hr.1],
      hη₁'_ev.mono fun n _ ↦ by linarith [abs_nonneg (η₁ n)]⟩
  have hη₁'_bigO : (fun n ↦ inner ℝ (s' n).W₁ (s' n).ω₁.1) =O[Filter.atTop] η₂ :=
    isBigO_of_ev_norm_le (1 + r) (hη₁'_ev.mono fun _ hn ↦ by rwa [Real.norm_eq_abs])
  have hd_le_2τ : ∀ᶠ n in Filter.atTop, (s n).d ≤ 2 * τ n :=
    hη₂_ev1.mono fun n hηn ↦ (d_le_two_mul_neg_inner_mul_collisionTime (hadm n).d_pos
      (hadm n).inner_two_neg (hadm n).isWeaklyAdmissible.zkParam_le_one).trans
      ((mul_le_mul_of_nonneg_right (show 2 * -inner ℝ (s n).W₂ (s n).ω₂.1 ≤ 2 * 1 by
        linarith [show -inner ℝ (s n).W₂ (s n).ω₂.1 ≤ 1 from hηn])
        (hτ_pos n).le).trans_eq (by ring))
  have hω₂_diff_ev : ∀ᶠ n in Filter.atTop, ‖(s' n).ω₂.1 - (s n).ω₂.1‖ ≤ (2 + V) * τ n := by
    filter_upwards [hd_le_2τ] with n hdn
    rw [show (s' n).ω₂.1 - (s n).ω₂.1 = (s n).d • (s n).ω₂.1 + τ n • (s n).W₂ by
      dsimp only [s', τ]; rw [completeCollisionMap_ω₂_eq, add_smul, one_smul]; abel]
    have h1 := norm_add_le ((s n).d • (s n).ω₂.1) (τ n • (s n).W₂)
    rw [norm_smul, (s n).norm_ω₂, mul_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hadm n).d_pos, Real.norm_eq_abs, abs_of_pos (hτ_pos n)] at h1
    linarith [mul_le_mul_of_nonneg_left (hW_le_V n).2 (hτ_pos n).le]
  have hω₂_bigO := isBigO_of_ev_norm_le (2 + V)
    (hω₂_diff_ev.mono fun n hn ↦ by rwa [abs_of_pos (hτ_pos n)])
  let C_ω₁ := V + (1 + 1 / 2 * V ^ 2 * C_τ) * V
  have hω₁_diff_ev : ∀ᶠ n in Filter.atTop, ‖(s' n).ω₁.1 - (s n).ω₁.1‖ ≤ C_ω₁ * τ n := by
    filter_upwards [hd'_ev] with n hd'n
    have hd'0 := hd'_pos n; have hd1_pos : 0 < 1 + (s' n).d := by linarith
    have heq : (s' n).ω₁.1 - (s n).ω₁.1 =
        (1 / (1 + (s' n).d)) • (τ n • (s n).W₁ - (s' n).d • (s n).ω₁.1) := by
      dsimp only [s', τ] at hd1_pos ⊢; rw [completeCollisionMap_ω₁_eq]
      ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hd1_pos.ne']; ring
    have hraw : ‖(s' n).ω₁.1 - (s n).ω₁.1‖ ≤ τ n * ‖(s n).W₁‖ + (s' n).d := by
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by rw [div_le_one hd1_pos]; linarith)).trans
        ((norm_sub_le _ _).trans ?_)
      rw [norm_smul, norm_smul, (s n).norm_ω₁, mul_one, Real.norm_eq_abs,
        abs_of_pos (hτ_pos n), Real.norm_eq_abs, abs_of_pos hd'0]
    have hcs := real_inner_le_norm (s n).W₁ (s n).ω₁.1; rw [(s n).norm_ω₁, mul_one] at hcs
    have hd'_τ := hd'n.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hcs.trans (hW_le_V n).1) (hτ_pos n).le) (by positivity))
    dsimp only [C_ω₁]; linarith [mul_le_mul_of_nonneg_left (hW_le_V n).1 (hτ_pos n).le]
  have hω₁_bigO := isBigO_of_ev_norm_le C_ω₁
    (hω₁_diff_ev.mono fun n hn ↦ by rwa [abs_of_pos (hτ_pos n)])
  have hW₂t_bigO : (fun n ↦ tangentialPart (s' n).W₂ (s' n).ω₂.1 -
      tangentialPart (s n).W₂ (s n).ω₂.1) =O[Filter.atTop] τ := by
    refine isBigO_of_ev_norm_le (2 * V * (2 + V)) (hω₂_diff_ev.mono fun n hn ↦ ?_)
    rw [show tangentialPart (s' n).W₂ (s' n).ω₂.1 - tangentialPart (s n).W₂ (s n).ω₂.1 =
        inner ℝ (s n).W₂ (s n).ω₂.1 • (s n).ω₂.1 - inner ℝ (s n).W₂ (s' n).ω₂.1 • (s' n).ω₂.1 by
      dsimp only [s']; rw [tangentialPart_completeCollisionMap_W₂_eq_first, tangentialPart_def]
      abel, abs_of_pos (hτ_pos n)]
    exact (norm_proj_diff_le (s n).norm_ω₂ (s' n).norm_ω₂).trans
      ((mul_le_mul (by linarith [(hW_le_V n).2] : 2 * ‖(s n).W₂‖ ≤ 2 * V) hn
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hW₁t_bigO : (fun n ↦ tangentialPart (s' n).W₁ (s' n).ω₁.1 -
      tangentialPart (s n).W₁ (s n).ω₁.1) =O[Filter.atTop] η₂ := by
    have h1_bigO := isBigO_of_ev_norm_le (2 * V * C_ω₁) (hω₁_diff_ev.mono fun n hn ↦ by
      rw [abs_of_pos (hτ_pos n)]
      exact (norm_proj_diff_le (s n).norm_ω₁ (s' n).norm_ω₁).trans
        ((mul_le_mul (by linarith [(hW_le_V n).1] : 2 * ‖(s n).W₁‖ ≤ 2 * V) hn
          (norm_nonneg _) (by positivity)).trans_eq (by ring)))
    have h2_bigO : (fun n ↦ ((1 + r) / 2 * inner ℝ (s n).W₂ (s' n).ω₂.1) •
        (inner ℝ (s' n).ω₁.1 (s' n).ω₂.1 • (s' n).ω₁.1 - (s' n).ω₂.1)) =O[Filter.atTop] η₂ :=
      isBigO_of_ev_norm_le (1 + r) (Filter.Eventually.of_forall fun n ↦ by
        have hin2 : |inner ℝ (s n).W₂ (s' n).ω₂.1| ≤ |η₂ n| := by
          dsimp only [s', η₂]; rw [completeCollisionMap_ω₂_eq]
          exact abs_inner_freeFlight_dir_le (hadm n).d_pos (s n).norm_ω₂ (hadm n).inner_two_neg
            (hadm n).isWeaklyAdmissible.zkParam_le_one
        have hcs := abs_real_inner_le_norm (s' n).ω₁.1 (s' n).ω₂.1
        rw [(s' n).norm_ω₁, (s' n).norm_ω₂, mul_one] at hcs
        have hvec : ‖inner ℝ (s' n).ω₁.1 (s' n).ω₂.1 • (s' n).ω₁.1 - (s' n).ω₂.1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by
            rw [norm_smul, (s' n).norm_ω₁, mul_one, (s' n).norm_ω₂, Real.norm_eq_abs]; linarith)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [hr.1] : 0 < (1 + r) / 2)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hin2 (by linarith [hr.1])) hvec
          (norm_nonneg _) (mul_nonneg (by linarith [hr.1]) (abs_nonneg _))).trans_eq (by ring))
    rw [show (fun n ↦ tangentialPart (s' n).W₁ (s' n).ω₁.1 - tangentialPart (s n).W₁ (s n).ω₁.1) =
        fun n ↦ (inner ℝ (s n).W₁ (s n).ω₁.1 • (s n).ω₁.1 -
          inner ℝ (s n).W₁ (s' n).ω₁.1 • (s' n).ω₁.1) +
          ((1 + r) / 2 * inner ℝ (s n).W₂ (s' n).ω₂.1) •
            (inner ℝ (s' n).ω₁.1 (s' n).ω₂.1 • (s' n).ω₁.1 - (s' n).ω₂.1) by
      ext n; dsimp only [s']
      rw [tangentialPart_completeCollisionMap_W₁_eq_first, tangentialPart_def]; abel]
    exact (h1_bigO.trans hτ_bigO).add h2_bigO
  exact ⟨⟨hζ_ub, hζ_lb⟩, hτ_bigO, hd_bigO, hd'_bigO, hη₁'_lin, hη₁'_bigO, hη₂'_bigO,
    hω₁_bigO, hω₂_bigO, hW₁t_bigO, hW₂t_bigO⟩
/-- Asymptotic comparison estimates along the `0`–`1` collisions `t (N₀ + 2 + 2 * n)` immediately
followed by `0`–`2` collisions under an eventual positive lower bound on `‖F.relVel 2‖`. -/
theorem prop2_asymptotic_comparisons {F : InelasticThreeSphereFlow dim r τ_star}
    (hF : IsNearlyLinearCollapse F) {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2))
    (hw : ∃ w_bar > 0, ∀ᶠ n in Filter.atTop, w_bar ≤ ‖F.relVel 2 (N₀ + 2 + 2 * n)‖) :
    StepAsymptoticComparisons (fun n ↦ F.tailState N₀ (2 * n))
      (fun n ↦ completeCollisionMap r (F.tailState N₀ (2 * n))
        (isAdmissibleCollisionState_tailState hF.r_mem halt (2 * n)).isWeaklyAdmissible) := by
  rcases hw with ⟨w_bar, hw_pos, hwev⟩
  exact tailSubseq_asymptotic_comparisons hF halt
    (Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun _ hn ↦ by omega⟩)
    ⟨w_bar, hw_pos, hwev.mono fun n hn ↦ by
      simpa [F.tailState_def, tailNextSphere_apply, Nat.mul_mod_right] using hn⟩
/-- Symmetric asymptotic comparison estimates along the `0`–`2` collisions
`t (N₀ + 2 + (2 * n + 1))` immediately followed by `0`–`1` collisions. -/
theorem remark2_asymptotic_comparisons {F : InelasticThreeSphereFlow dim r τ_star}
    (hF : IsNearlyLinearCollapse F) {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2))
    (hw : ∃ w_bar > 0, ∀ᶠ n in Filter.atTop, w_bar ≤ ‖F.relVel 1 (N₀ + 2 + (2 * n + 1))‖) :
    StepAsymptoticComparisons (fun n ↦ F.tailState N₀ (2 * n + 1))
      (fun n ↦ completeCollisionMap r (F.tailState N₀ (2 * n + 1))
        (isAdmissibleCollisionState_tailState hF.r_mem halt (2 * n + 1)).isWeaklyAdmissible) := by
  rcases hw with ⟨w_bar, hw_pos, hwev⟩
  exact tailSubseq_asymptotic_comparisons hF halt
    (Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun _ hn ↦ by omega⟩)
    ⟨w_bar, hw_pos, hwev.mono fun n hn ↦ by
      simpa [F.tailState_def, tailNextSphere_apply, show (2 * n + 1) % 2 = 1 by omega] using hn⟩
/-- `planarNonVanishingCollapseFlow` is a genuine planar nearly-linear collapse with non-vanishing
limiting tangential velocities `limTangentialVel 1 ≠ 0` and `limTangentialVel 2 ≠ 0`. -/
theorem planarNonVanishingCollapseFlow_limTangentialVel_ne_zero :
    let F := planarNonVanishingCollapseFlow
    IsNearlyLinearCollapse F ∧ F.limTangentialVel 1 ≠ 0 ∧ F.limTangentialVel 2 ≠ 0 ∧
      (∃ w_bar > 0, ∀ n, w_bar ≤ ‖F.relVel 1 n‖ ∧ w_bar ≤ ‖F.relVel 2 n‖) ∧
      ((fun n ↦ collisionTime (F.tailState 0 (2 * n)).d (F.tailState 0 (2 * n)).ω₂.1
        (F.tailState 0 (2 * n)).W₂) =O[Filter.atTop]
        (fun n ↦ inner ℝ (F.tailState 0 (2 * n)).W₂ (F.tailState 0 (2 * n)).ω₂.1)) := by
  intro F; rcases isNearlyLinearCollapse_planarNonVanishingCollapseFlow with ⟨hF, hpairs⟩
  have hw_all := norm_relVel_planarNonVanishingCollapseFlow_ge
  rcases nearlyLinearCollapse_normalVel_decay hF with ⟨_, _, _, ht1, ht2, _, _, _, _⟩
  rcases nearlyLinearCollapse_vel_tendsto hF with ⟨_, hrv, htan1, htan2⟩
  have htan_ne : ∀ (i : Fin 3), (0 : Fin 3) < i →
      Filter.Tendsto (F.normalVel i) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n ↦ tangentialPart (F.relVel i n) (F.unitDir i n))
        Filter.atTop (nhds (F.limTangentialVel i)) →
      (∀ n, (9 / 10 : ℝ) ≤ ‖F.relVel i n‖) → F.limTangentialVel i ≠ 0 :=
    fun i hi0 hni htani hge h0 ↦ by
      have hlim_ge := ge_of_tendsto (hrv i).norm (Filter.Eventually.of_forall hge)
      have heq : (fun n ↦ ‖F.relVel i n‖ ^ 2) =
          fun n ↦ F.normalVel i n ^ 2 + ‖tangentialPart (F.relVel i n) (F.unitDir i n)‖ ^ 2 :=
        funext fun n ↦ by
          rw [F.normalVel_def]
          exact norm_sq_eq_inner_sq_add_norm_sq_tangentialPart (F.relVel i n) (F.norm_unitDir hi0 n)
      have hsq_eq :=
        tendsto_nhds_unique ((hrv i).norm.pow 2) (heq ▸ (hni.pow 2).add (htani.norm.pow 2))
      rw [h0, norm_zero] at hsq_eq; nlinarith
  have hp2 := (stepAsymptoticComparisons_iff _ _).mp
    (prop2_asymptotic_comparisons hF (N₀ := 0) (fun j ↦ by simpa using hpairs j)
      ⟨9 / 10, by norm_num, Filter.Eventually.of_forall fun _ ↦ (hw_all _).2⟩)
  exact ⟨hF, htan_ne 1 (by decide) ht1 htan1 (fun n ↦ (hw_all n).1),
    htan_ne 2 (by decide) ht2 htan2 (fun n ↦ (hw_all n).2),
    ⟨9 / 10, by norm_num, hw_all⟩, hp2.2.1⟩
end AsymptoticComparisons
end Papers.arxiv_2403_16905
