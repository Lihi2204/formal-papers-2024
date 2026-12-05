module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06744.PoissonLLN
public import Papers.arxiv_2402_06744.SectorBoundary
public import Papers.arxiv_2402_06744.TubularNeighborhood

import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Asymptotically Stable Twisted Equilibria on Circle and Tubular Random Geometric Graphs

High-probability existence and nonlinear asymptotic stability of Kuramoto twisted equilibria of
every integer winding number `q : ℤ` (and growing winding numbers
`|(q n : ℝ)| < 1 / (2 * √n * ε n)`), unsorted-sample and arbitrary positive coupling-scale
transports, tubular-neighborhood random geometric graph extension in `ℝ^d` (`2 ≤ d`), compiling
sign-bound counterexample for `q_n = -n`, and intended-domain joint non-vacuity witness for
De Vita, Fernández Bonder, and Groisman, *The energy landscape of the Kuramoto model in random
geometric graphs in a circle* (`arXiv:2402.06744`), under standard Lean axioms.

## Main declarations

- `HasLocalMinTwistedEq`, `HasAsymptoticallyStableTwistedEq`, `sectorSeparationEvent`.
- `integral_sampleKuramotoEnergy_twisted_le`,
  `tendsto_measureReal_sectorSeparationEvent`,
  `tendsto_measureReal_sectorSeparationEvent_le`,
  `tendsto_measureReal_hasLocalMinTwistedEq`.
- `tendsto_measureReal_hasAsymptoticallyStableTwistedEq_seq`,
  `tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_seq_succ`,
  `not_tendsto_twistedEq_neg_natCast`.
- `tendsto_measureReal_hasAsymptoticallyStableTwistedEq`,
  `tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_succ`,
  `tendsto_measureReal_unsorted_asymptoticallyStableTwistedEq_succ`,
  `tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_scale_succ`.
- `tendsto_tubularSampleMeasure_hasAsymptoticallyStableTwistedEq`,
  `tendsto_tubularSampleMeasure_exists_asymptoticallyStableKuramotoEq_succ`,
  `exists_powerLaw_twisted_landscape_witness`.

## Source correspondence

- `main_arxiv.tex`:
  - Lines 296–301 and lines 611–659:
    `HasLocalMinTwistedEq`, `HasAsymptoticallyStableTwistedEq`, `sectorSeparationEvent`,
    `tendsto_measureReal_sectorSeparationEvent`, `tendsto_measureReal_hasLocalMinTwistedEq`,
    `tendsto_measureReal_hasAsymptoticallyStableTwistedEq`,
    `tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_succ`,
    `tendsto_measureReal_unsorted_asymptoticallyStableTwistedEq_succ`.
  - Lines 713–723 (tubular neighborhood random geometric graphs in `ℝ^d`, `2 ≤ d`):
    `tendsto_tubularSampleMeasure_hasAsymptoticallyStableTwistedEq`,
    `tendsto_tubularSampleMeasure_exists_asymptoticallyStableKuramotoEq_succ`.
  - Lines 724–736 (growing winding numbers `|q_n| < 1 / (2 * √n * ε_n)`):
    `integral_sampleKuramotoEnergy_twisted_le`,
    `tendsto_measureReal_hasAsymptoticallyStableTwistedEq_seq`,
    `tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_seq_succ`.
  - Lines 738–739 (positive coupling-scale invariance):
    `tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_scale_succ`.

## Formalization Notes

- Sign bound in growing winding-number discussion at line 732 vs. line 728: line 728 derives the
  two-sided condition `|q| < 1 / (2 * √n * ε_n)`, whereas line 732 writes `q_n < 1 / (2 * √n * ε_n)`
  without absolute values. Taking `q_n = -n` with `ε_n = n ^ (-3 / 4)` satisfies
  `q_n < 1 / (2 * √n * ε_n)` for all `n ≥ 1` while `torusSector n (-n) = ∅`, giving probability `0`
  for every `n` (`not_tendsto_twistedEq_neg_natCast`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06744

open Filter MeasureTheory ProbabilityTheory Set Finset ODE
open scoped ENNReal NNReal Topology ProbabilityTheory

local notation "Circle2Pi" => AddCircle (2 * Real.pi)

/-! ### 1. Twisted-equilibrium event predicates and sector separation events -/

/-- Existence of a zero-sum local-minimum Kuramoto equilibrium of winding number `q` on the
counterclockwise-sorted circle geometric graph `sortedOpenGeometricGraph ω r` at coupling scale
`kuramotoScale n r` (`False` when `n = 0`). -/
def HasLocalMinTwistedEq (n : ℕ) (r : ℝ) (q : ℤ)
    (ω : Fin n → AddCircle (2 * Real.pi)) : Prop :=
  ∃ hn : NeZero n, ∃ uStar : EuclideanSpace ℝ (Fin n),
    @IsLocalMinKuramotoEq n hn (sortedOpenGeometricGraph ω r) (kuramotoScale n r) q uStar

/-- Definitional unfolding of `HasLocalMinTwistedEq`. -/
theorem hasLocalMinTwistedEq_def (n : ℕ) (r : ℝ) (q : ℤ)
    (ω : Fin n → AddCircle (2 * Real.pi)) :
    HasLocalMinTwistedEq n r q ω =
      (∃ hn : NeZero n, ∃ uStar : EuclideanSpace ℝ (Fin n),
        @IsLocalMinKuramotoEq n hn (sortedOpenGeometricGraph ω r) (kuramotoScale n r) q uStar) := by
  rfl

@[simp]
theorem not_hasLocalMinTwistedEq_zero (r : ℝ) (q : ℤ)
    (ω : Fin 0 → AddCircle (2 * Real.pi)) : ¬ HasLocalMinTwistedEq 0 r q ω := by
  rintro ⟨⟨h0⟩, _⟩; exact h0 rfl

@[simp, grind =]
theorem hasLocalMinTwistedEq_iff {n : ℕ} [NeZero n] {r : ℝ} {q : ℤ}
    {ω : Fin n → AddCircle (2 * Real.pi)} :
    HasLocalMinTwistedEq n r q ω ↔
      ∃ uStar : EuclideanSpace ℝ (Fin n),
        IsLocalMinKuramotoEq (sortedOpenGeometricGraph ω r) (kuramotoScale n r) q uStar :=
  ⟨fun ⟨_, uStar, h⟩ ↦ ⟨uStar, h⟩, fun ⟨uStar, h⟩ ↦ ⟨‹_›, uStar, h⟩⟩

/-- Existence of a zero-sum nonlinearly Lyapunov and asymptotically stable Kuramoto equilibrium of
winding number `q` on `sortedOpenGeometricGraph ω r` at coupling scale `kuramotoScale n r`
(`False` when `n = 0`). -/
def HasAsymptoticallyStableTwistedEq (n : ℕ) (r : ℝ) (q : ℤ)
    (ω : Fin n → AddCircle (2 * Real.pi)) : Prop :=
  ∃ hn : NeZero n, ∃ uStar : EuclideanSpace ℝ (Fin n),
    @IsAsymptoticallyStableKuramotoEq n hn (sortedOpenGeometricGraph ω r)
      (kuramotoScale n r) q uStar

/-- Definitional unfolding of `HasAsymptoticallyStableTwistedEq`. -/
theorem hasAsymptoticallyStableTwistedEq_def (n : ℕ) (r : ℝ) (q : ℤ)
    (ω : Fin n → AddCircle (2 * Real.pi)) :
    HasAsymptoticallyStableTwistedEq n r q ω =
      (∃ hn : NeZero n, ∃ uStar : EuclideanSpace ℝ (Fin n),
        @IsAsymptoticallyStableKuramotoEq n hn (sortedOpenGeometricGraph ω r)
          (kuramotoScale n r) q uStar) := by
  rfl

@[simp]
theorem not_hasAsymptoticallyStableTwistedEq_zero (r : ℝ) (q : ℤ)
    (ω : Fin 0 → AddCircle (2 * Real.pi)) : ¬ HasAsymptoticallyStableTwistedEq 0 r q ω := by
  rintro ⟨⟨h0⟩, _⟩; exact h0 rfl

@[simp, grind =]
theorem hasAsymptoticallyStableTwistedEq_iff {n : ℕ} [NeZero n] {r : ℝ} {q : ℤ}
    {ω : Fin n → AddCircle (2 * Real.pi)} :
    HasAsymptoticallyStableTwistedEq n r q ω ↔
      ∃ uStar : EuclideanSpace ℝ (Fin n),
        IsAsymptoticallyStableKuramotoEq (sortedOpenGeometricGraph ω r)
          (kuramotoScale n r) q uStar :=
  ⟨fun ⟨_, uStar, h⟩ ↦ ⟨uStar, h⟩, fun ⟨uStar, h⟩ ↦ ⟨‹_›, uStar, h⟩⟩

/-- High-probability energy separation event comparing the sector-boundary infimum against
`q ^ 2 / 4` and the sampled linear twisted state `x ↦ q * x` against `q ^ 2 / 5`. -/
def sectorSeparationEvent (n : ℕ) (r : ℝ) (q : ℤ) : Set (Fin n → AddCircle (2 * Real.pi)) :=
  {ω | (q : ℝ) ^ 2 / 4 < sectorBoundaryInfEnergy n r q ω ∧
    sampleKuramotoEnergy n r (fun x : ℝ ↦ (q : ℝ) * x) ω < (q : ℝ) ^ 2 / 5}

/-- Definitional unfolding of `sectorSeparationEvent`. -/
theorem sectorSeparationEvent_def (n : ℕ) (r : ℝ) (q : ℤ) :
    sectorSeparationEvent n r q =
      {ω | (q : ℝ) ^ 2 / 4 < sectorBoundaryInfEnergy n r q ω ∧
        sampleKuramotoEnergy n r (fun x : ℝ ↦ (q : ℝ) * x) ω < (q : ℝ) ^ 2 / 5} := by
  rfl

@[simp, grind =]
theorem mem_sectorSeparationEvent_iff {n : ℕ} {r : ℝ} {q : ℤ}
    {ω : Fin n → AddCircle (2 * Real.pi)} :
    ω ∈ sectorSeparationEvent n r q ↔
      (q : ℝ) ^ 2 / 4 < sectorBoundaryInfEnergy n r q ω ∧
        sampleKuramotoEnergy n r (fun x : ℝ ↦ (q : ℝ) * x) ω < (q : ℝ) ^ 2 / 5 := by
  rfl

/-! ### 2. Measurability helpers and finite-`n` expectation bound for linear twisted states -/

private lemma one_sub_measureReal_le_of_compl_subset {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {B S : Set Ω} (hB : MeasurableSet B)
    (hsub : Bᶜ ⊆ S) : 1 - μ.real B ≤ μ.real S ∧ μ.real S ≤ 1 := by
  have hcompl : μ.real Bᶜ = 1 - μ.real B := by
    rw [measureReal_def, measureReal_def, measure_compl hB (measure_ne_top μ B), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one (μ := μ)) ENNReal.one_ne_top, ENNReal.toReal_one]
  exact ⟨hcompl ▸ measureReal_mono hsub,
    (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ⟩

private lemma tendsto_measureReal_one_of_compl_subset {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {B S : ∀ n, Set (Ω n)} (hB_meas : ∀ᶠ n in atTop, MeasurableSet (B n))
    (hsub : ∀ᶠ n in atTop, (B n)ᶜ ⊆ S n)
    (hB0 : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real (S n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n ↦ 1 - (μ n).real (B n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hB0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hB_meas, hsub] with n hm hs
    exact (one_sub_measureReal_le_of_compl_subset (μ n) hm hs).1
  · exact Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ (S n))).trans_eq probReal_univ

private lemma measurableSet_circleSortPerm_eq' {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {ω : Fin n → Circle2Pi | circleSortPerm ω = σ} := by
  have heq : {ω : Fin n → Circle2Pi | circleSortPerm ω = σ} =
      (⋂ i : Fin n, ⋂ j : Fin n, {ω | i ≤ j → angleRep (ω (σ i)) ≤ angleRep (ω (σ j))}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n,
        {ω | angleRep (ω i) = angleRep (ω j) → (i ≤ j ↔ σ⁻¹ i ≤ σ⁻¹ j)}) := by
    ext ω; simp only [Set.mem_ofPred_eq, circleSortPerm_def, eq_comm (a := Tuple.sort _),
      Tuple.eq_sort_iff, Tuple.isStable_iff, Monotone, Function.comp_apply, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [heq]
  have hm : ∀ k : Fin n, Measurable (fun ω : Fin n → Circle2Pi ↦ angleRep (ω k)) :=
    fun k ↦ measurable_angleRep.comp (measurable_pi_apply k)
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  · by_cases hij : i ≤ j
    · convert measurableSet_le (hm (σ i)) (hm (σ j)) using 1; ext ω; simp [hij]
    · convert MeasurableSet.univ using 1; ext ω; simp [hij]
  · by_cases hp : (i ≤ j ↔ σ⁻¹ i ≤ σ⁻¹ j)
    · convert MeasurableSet.univ using 1; ext ω; exact iff_of_true (fun _ ↦ hp) trivial
    · convert (measurableSet_eq_fun (hm i) (hm j)).compl using 1
      ext ω; exact ⟨fun h heq' ↦ hp (h heq'), fun hne heq' ↦ absurd heq' hne⟩

private lemma measurable_of_circleSortPerm {n : ℕ} {β : Type*} [MeasurableSpace β]
    {g : Equiv.Perm (Fin n) → (Fin n → Circle2Pi) → β} (hg : ∀ σ, Measurable (g σ)) :
    Measurable (fun ω : Fin n → Circle2Pi ↦ g (circleSortPerm ω) ω) := fun s hs ↦ by
  rw [show (fun ω : Fin n → Circle2Pi ↦ g (circleSortPerm ω) ω) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin n), {ω | circleSortPerm ω = σ} ∩ (g σ ⁻¹' s) by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨circleSortPerm ω, rfl, h⟩, fun ⟨_, hσ, h⟩ ↦ hσ ▸ h⟩]
  exact MeasurableSet.iUnion fun σ ↦ (measurableSet_circleSortPerm_eq' σ).inter (hg σ hs)

private lemma measurable_sortedCircleSample_apply {n : ℕ} (j : Fin n) :
    Measurable (fun ω : Fin n → Circle2Pi ↦ sortedCircleSample ω j) := by
  simp_rw [sortedCircleSample_apply]
  exact measurable_of_circleSortPerm fun σ ↦
    (measurable_pi_apply (σ j) : Measurable fun ω : Fin n → Circle2Pi ↦ ω (σ j))

private lemma measurable_sortedAngleSample_apply {n : ℕ} (j : Fin n) :
    Measurable (fun ω : Fin n → Circle2Pi ↦ sortedAngleSample ω j) := by
  have heq : (fun ω : Fin n → Circle2Pi ↦ sortedAngleSample ω j) =
      fun ω ↦ angleRep (sortedCircleSample ω j) := by
    ext ω; rw [sortedAngleSample_apply, sortedCircleSample_apply]
  rw [heq]; exact measurable_angleRep.comp (measurable_sortedCircleSample_apply j)

private lemma measurable_cyclicAngleGap {n : ℕ} [NeZero n] (j : Fin n) :
    Measurable (fun ω : Fin n → Circle2Pi ↦ cyclicAngleGap ω j) := by
  simp_rw [cyclicAngleGap_def]
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte]
    exact (measurable_const.add (measurable_sortedAngleSample_apply j)).sub
      (measurable_sortedAngleSample_apply (ODE.cyclicPrev j))
  · simp only [hj, ↓reduceIte]
    exact (measurable_sortedAngleSample_apply j).sub
      (measurable_sortedAngleSample_apply (ODE.cyclicPrev j))

private lemma connected_of_forall_adj_cyclicPrev' {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hadj : ∀ j : Fin n, G.Adj j (ODE.cyclicPrev j)) : G.Connected := by
  let v0 : Fin n := ⟨0, NeZero.pos n⟩
  have hreach : ∀ (k : ℕ) (hk : k < n), G.Reachable v0 ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl v0
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hprev : ODE.cyclicPrev ⟨k + 1, hk⟩ = ⟨k, hk'⟩ := by
        ext; rw [ODE.cyclicPrev_val, show k + 1 + n - 1 = k + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk']
      have hstep : G.Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by simpa [hprev] using (hadj ⟨k + 1, hk⟩).symm
      exact (ih hk').trans hstep.reachable
  exact G.connected_iff_exists_forall_reachable.mpr ⟨v0, fun j ↦ hreach j.val j.isLt⟩

/-- Non-asymptotic expectation upper bound for the sampled `q`-twisted state `x ↦ q * x`:
for every `n : ℕ`, `r ∈ Set.Ioc 0 Real.pi`, and `q : ℤ`, the expected Kuramoto energy under
`circleSampleMeasure n` is at most `(q : ℝ) ^ 2 / 12`. -/
theorem integral_sampleKuramotoEnergy_twisted_le (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi)
    (q : ℤ) :
    ∫ ω, sampleKuramotoEnergy n r (fun x : ℝ ↦ (q : ℝ) * x) ω ∂circleSampleMeasure n ≤
      (q : ℝ) ^ 2 / 12 := by
  let u : ℝ → ℝ := fun x ↦ (q : ℝ) * x
  have hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)) := by fun_prop
  have hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0) := by
    dsimp only [u]; rw [Circle.exp_int_mul_two_pi, mul_zero, Circle.exp_zero]
  have hslice : ∀ x : Circle2Pi,
      ∫ y : Circle2Pi, edgeTerm r u x y ∂(AddCircle.haarAddCircle : Measure Circle2Pi) ≤
        (q : ℝ) ^ 2 * r ^ 3 / (6 * Real.pi) := fun x ↦ by
    let φ : ℝ → Circle2Pi := fun θ ↦ x + (θ : Circle2Pi)
    have hadd_meas : Measurable (fun z : Circle2Pi ↦ x + z) := by fun_prop
    have hφ_meas : Measurable φ := hadd_meas.comp AddCircle.measurable_mk'
    have hmap_φ : (TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi).map φ =
        (AddCircle.haarAddCircle : Measure Circle2Pi) := by
      have h1 := TauCeti.Probability.map_coe_uniformMeasure (T := 2 * Real.pi) (-Real.pi)
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
      rw [show φ = (fun z : Circle2Pi ↦ x + z) ∘ ((↑) : ℝ → Circle2Pi) from rfl,
        ← Measure.map_map hadd_meas AddCircle.measurable_mk', h1,
        (measurePreserving_add_left AddCircle.haarAddCircle x).map_eq]
    have hm_f := measurable_edgeTerm_comp r hu.continuousOn (measurable_const (a := x))
      measurable_id
    have hint_unif : ∫ y, edgeTerm r u x y ∂AddCircle.haarAddCircle =
        (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, edgeTerm r u x (φ θ) := by
      rw [← hmap_φ, integral_map hφ_meas.aemeasurable
        (by rw [hmap_φ]; exact hm_f.aestronglyMeasurable),
        TauCeti.Probability.integral_uniformMeasure (by linarith [Real.pi_pos]),
        show Real.pi - -Real.pi = 2 * Real.pi by ring, smul_eq_mul]
    let g : ℝ → ℝ := fun θ ↦
      @ite ℝ (|θ| < r) (Classical.propDecidable _) ((1 / 2) * (q : ℝ) ^ 2 * θ ^ 2) 0
    have hg_meas : Measurable g := Measurable.ite
      (measurableSet_lt continuous_abs.measurable measurable_const) (by fun_prop) measurable_const
    have h_ii_f : IntervalIntegrable (fun θ ↦ edgeTerm r u x (φ θ)) volume (-Real.pi) Real.pi := by
      rw [intervalIntegrable_iff]
      exact (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (hm_f.comp hφ_meas).aestronglyMeasurable (ae_of_all _ fun θ ↦ by
          rw [Real.norm_of_nonneg (edgeTerm_nonneg r u _ _)]; exact edgeTerm_le_two r u _ _)
    have h_ii_g : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ by
      rw [intervalIntegrable_iff]
      refine (integrableOn_const (C := (1 / 2) * (q : ℝ) ^ 2 * r ^ 2)
        (hs := measure_Ioc_lt_top.ne)).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
      dsimp only [g]; split_ifs with hlt
      · rw [Real.norm_of_nonneg (by positivity), ← sq_abs θ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg θ) hlt.le 2) (by positivity)
      · rw [norm_zero]; positivity
    have hae_le : ∀ᵐ θ ∂volume, θ ∈ Set.Ioc (-Real.pi) Real.pi →
        edgeTerm r u x (φ θ) ≤ g θ := by
      have hae_pi : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by rw [ae_iff]; simp
      refine hae_pi.mono fun θ hne hmem ↦ ?_
      have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
      have hdist_θ : dist x (φ θ) = |θ| := by
        rw [dist_comm, dist_eq_norm, show φ θ - x = (θ : Circle2Pi) by dsimp only [φ]; abel,
          (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
        rw [abs_of_pos Real.two_pi_pos, abs_le]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      dsimp only [g]; rw [edgeTerm_def, hdist_θ]; split_ifs with hlt
      · have hcos := one_sub_cos_sub_angleRep_le hu hper x (φ θ)
        rwa [derivSqSup_mul_id, hdist_θ, sq_abs] at hcos
      · exact le_rfl
    have hint_le : (∫ θ in (-Real.pi)..Real.pi, edgeTerm r u x (φ θ)) ≤
        ∫ θ in (-Real.pi)..Real.pi, g θ := by
      have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      rw [intervalIntegral.integral_of_le hle_pi, intervalIntegral.integral_of_le hle_pi]
      exact integral_mono_ae h_ii_f.1 (h_ii_g (-Real.pi) Real.pi).1
        ((ae_restrict_iff' measurableSet_Ioc).mpr hae_le)
    have hg_left : (∫ θ in (-Real.pi)..(-r), g θ) = 0 := by
      refine (intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hmem ↦ ?_)).trans
        intervalIntegral.integral_zero
      rw [Set.uIoc_of_le (by linarith [hr.2])] at hmem
      have hge : r ≤ |θ| := by rw [abs_of_neg (by linarith [hr.1, hmem.2])]; linarith [hmem.2]
      dsimp only [g]; simp [not_lt.mpr hge]
    have hg_right : (∫ θ in r..Real.pi, g θ) = 0 := by
      refine (intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hmem ↦ ?_)).trans
        intervalIntegral.integral_zero
      rw [Set.uIoc_of_le hr.2] at hmem
      have hge : r ≤ |θ| := by rw [abs_of_pos (hr.1.trans hmem.1)]; exact hmem.1.le
      dsimp only [g]; simp [not_lt.mpr hge]
    have hg_mid : (∫ θ in (-r)..r, g θ) = (1 / 3) * (q : ℝ) ^ 2 * r ^ 3 := by
      have hae_r : ∀ᵐ θ ∂volume, θ ≠ r := by rw [ae_iff]; simp
      have hcongr : (∫ θ in (-r)..r, g θ) = ∫ θ in (-r)..r, (1 / 2) * (q : ℝ) ^ 2 * θ ^ 2 := by
        refine intervalIntegral.integral_congr_ae (hae_r.mono fun θ hne hmem ↦ ?_)
        rw [Set.uIoc_of_le (by linarith [hr.1])] at hmem
        have hlt : |θ| < r := abs_lt.mpr ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
        dsimp only [g]; simp [hlt]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; ring
    have hg_eval : (∫ θ in (-Real.pi)..Real.pi, g θ) = (1 / 3) * (q : ℝ) ^ 2 * r ^ 3 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (h_ii_g (-Real.pi) (-r))
        (h_ii_g (-r) Real.pi),
        ← intervalIntegral.integral_add_adjacent_intervals (h_ii_g (-r) r) (h_ii_g r Real.pi),
        hg_left, hg_right, zero_add, add_zero, hg_mid]
    rw [hint_unif]
    calc (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, edgeTerm r u x (φ θ)
        ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g θ :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (q : ℝ) ^ 2 * r ^ 3 / (6 * Real.pi) := by
          rw [hg_eval]; field_simp [Real.pi_ne_zero]; ring
  have hprod_le : ∫ p : Circle2Pi × Circle2Pi, edgeTerm r u p.1 p.2
      ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) ≤
      (q : ℝ) ^ 2 * r ^ 3 / (6 * Real.pi) := by
    have hm := measurable_edgeTerm_comp r hu.continuousOn measurable_fst measurable_snd
    have hint : Integrable (fun p : Circle2Pi × Circle2Pi ↦ edgeTerm r u p.1 p.2)
        ((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) :=
      (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (edgeTerm_nonneg r u p.1 p.2)]; exact edgeTerm_le_two r u p.1 p.2)
    rw [integral_prod _ hint]
    exact (integral_mono hint.integral_prod_left (integrable_const _) hslice).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [integral_sampleKuramotoEnergy 0 r hu.continuousOn, Nat.cast_zero, zero_mul, mul_zero,
      zero_mul]; positivity
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hle_n2 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hI_nn : 0 ≤ ∫ p : Circle2Pi × Circle2Pi, edgeTerm r u p.1 p.2
        ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) :=
      integral_nonneg fun p ↦ edgeTerm_nonneg r u p.1 p.2
    rw [integral_sampleKuramotoEnergy n r hu.continuousOn]
    simp_rw [← edgeTerm_def]
    calc (kuramotoScale n r / 2) * ((n : ℝ) * ((n : ℝ) - 1)) *
            (∫ p : Circle2Pi × Circle2Pi, edgeTerm r u p.1 p.2
              ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle))
        ≤ (kuramotoScale n r / 2) * (n : ℝ) ^ 2 * ((q : ℝ) ^ 2 * r ^ 3 / (6 * Real.pi)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hle_n2 ?_) hprod_le hI_nn ?_
          · exact div_nonneg (kuramotoScale_nonneg n hr.1.le) zero_le_two
          · exact mul_nonneg (div_nonneg (kuramotoScale_nonneg n hr.1.le) zero_le_two) (sq_nonneg _)
      _ = (q : ℝ) ^ 2 / 12 := by
          rw [kuramotoScale_def]; field_simp [hn_ne, hr.1.ne', Real.pi_ne_zero]; ring

/-! ### 3. Measurable bad events and growing winding-number landscape theorem -/

private def badCommonNeighborsEvent (n : ℕ) (r : ℝ) : Set (Fin n → Circle2Pi) :=
  {ω | ∃ i j : Fin n, (openGeometricGraph ω r).Adj i j ∧
    (#((openGeometricGraph ω r).neighborFinset i ∩
      (openGeometricGraph ω r).neighborFinset j) : ℝ) < (n : ℝ) * r / (4 * Real.pi)}

private def badSortedCyclicEvent {n : ℕ} [NeZero n] (r : ℝ) : Set (Fin n → Circle2Pi) :=
  {ω | (∃ j : Fin n, cyclicAngleGap ω j ∉ Set.Ioo 0 r) ∨
    (∃ j : Fin n, ¬ (sortedOpenGeometricGraph ω r).Adj j (ODE.cyclicPrev j))}

private def badTwistedEnergyEvent (n : ℕ) (r : ℝ) (q : ℤ) : Set (Fin n → Circle2Pi) :=
  {ω | (2 - Real.sqrt 2) / (4 * (n : ℝ) * r ^ 2) ≤
    sampleKuramotoEnergy n r (fun x : ℝ ↦ (q : ℝ) * x) ω}

private def badTwistedTotalEvent (n : ℕ) (r : ℝ) (q : ℤ) : Set (Fin n → Circle2Pi) :=
  if hn : n = 0 then Set.univ else
    badCommonNeighborsEvent n r ∪ @badSortedCyclicEvent n ⟨hn⟩ r ∪ badTwistedEnergyEvent n r q

private def badGraphPairEvent (n : ℕ) (r : ℝ) : Set (Fin n → Circle2Pi) :=
  if hn : 8 ≤ n ∧ r ∈ Set.Ioc 0 Real.pi then
    badCommonNeighborsEvent n r ∪ @badSortedCyclicEvent n ⟨by omega⟩ r
  else Set.univ

private lemma measurableSet_badCommonNeighborsEvent (n : ℕ) (r : ℝ) :
    MeasurableSet (badCommonNeighborsEvent n r) := by
  classical
  have hm_c : ∀ k : Fin n, Measurable (fun ω : Fin n → Circle2Pi ↦ ω k) := measurable_pi_apply
  have hm_adj : ∀ i j : Fin n, MeasurableSet {ω : Fin n → Circle2Pi |
      (openGeometricGraph ω r).Adj i j} := fun i j ↦ by
    by_cases hij : i = j
    · convert MeasurableSet.empty using 1; ext ω; simp [hij]
    · convert measurableSet_lt ((hm_c i).dist (hm_c j)) (measurable_const (a := r)) using 1
      ext ω; simp [openGeometricGraph_adj, hij]
  have hm_inter : ∀ i j : Fin n, Measurable (fun ω : Fin n → Circle2Pi ↦
      (#((openGeometricGraph ω r).neighborFinset i ∩
        (openGeometricGraph ω r).neighborFinset j) : ℝ)) := fun i j ↦ by
    have heq : (fun ω : Fin n → Circle2Pi ↦ (#((openGeometricGraph ω r).neighborFinset i ∩
        (openGeometricGraph ω r).neighborFinset j) : ℝ)) = fun ω ↦ ∑ k : Fin n,
        if (openGeometricGraph ω r).Adj i k ∧ (openGeometricGraph ω r).Adj j k then (1 : ℝ)
        else 0 := by
      ext ω
      rw [show (openGeometricGraph ω r).neighborFinset i ∩
          (openGeometricGraph ω r).neighborFinset j = Finset.univ.filter
            (fun k : Fin n ↦ (openGeometricGraph ω r).Adj i k ∧
              (openGeometricGraph ω r).Adj j k) by ext k; simp [SimpleGraph.mem_neighborFinset],
        Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq]; exact Finset.measurable_sum _ fun k _ ↦
      Measurable.ite ((hm_adj i k).inter (hm_adj j k)) measurable_const measurable_const
  dsimp only [badCommonNeighborsEvent]
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    (hm_adj i j).inter (measurableSet_lt (hm_inter i j) measurable_const)

private lemma measurableSet_badSortedCyclicEvent {n : ℕ} [NeZero n] (r : ℝ) :
    MeasurableSet (badSortedCyclicEvent (n := n) r) := by
  have hm_gap : MeasurableSet {ω : Fin n → Circle2Pi |
      ∃ j : Fin n, cyclicAngleGap ω j ∉ Set.Ioo 0 r} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j ↦
      (measurableSet_Ioo.preimage (measurable_cyclicAngleGap j)).compl
  have hm_adj : MeasurableSet {ω : Fin n → Circle2Pi |
      ∃ j : Fin n, ¬ (sortedOpenGeometricGraph ω r).Adj j (ODE.cyclicPrev j)} := by
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun j ↦ ?_
    by_cases hj : j = ODE.cyclicPrev j
    · convert MeasurableSet.univ using 1
      ext ω
      exact iff_of_true
        (fun h ↦ ((sortedOpenGeometricGraph_adj ω r j (ODE.cyclicPrev j)).mp h).1 hj) trivial
    · convert (measurableSet_lt ((measurable_sortedCircleSample_apply j).dist
        (measurable_sortedCircleSample_apply (ODE.cyclicPrev j)))
          (measurable_const (a := r))).compl using 1
      ext ω; simp [sortedOpenGeometricGraph_adj, hj]
  exact hm_gap.union hm_adj

private lemma measurableSet_badTwistedEnergyEvent (n : ℕ) (r : ℝ) (q : ℤ) :
    MeasurableSet (badTwistedEnergyEvent n r q) :=
  measurableSet_le measurable_const (measurable_sampleKuramotoEnergy n r (by fun_prop))

private lemma measurableSet_badTwistedTotalEvent (n : ℕ) (r : ℝ) (q : ℤ) :
    MeasurableSet (badTwistedTotalEvent n r q) := by
  dsimp only [badTwistedTotalEvent]; split_ifs with hn
  · exact MeasurableSet.univ
  · let : NeZero n := ⟨hn⟩
    exact ((measurableSet_badCommonNeighborsEvent n r).union
      (measurableSet_badSortedCyclicEvent r)).union (measurableSet_badTwistedEnergyEvent n r q)

private lemma measurableSet_badGraphPairEvent (n : ℕ) (r : ℝ) :
    MeasurableSet (badGraphPairEvent n r) := by
  dsimp only [badGraphPairEvent]; split_ifs with hn
  · let : NeZero n := ⟨by omega⟩
    exact (measurableSet_badCommonNeighborsEvent n r).union
      (measurableSet_badSortedCyclicEvent r)
  · exact MeasurableSet.univ

private lemma measureReal_badSortedCyclicEvent_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) :
    (circleSampleMeasure n).real (badSortedCyclicEvent (n := n) r) ≤
      (n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1) := by
  have hsub : badSortedCyclicEvent (n := n) r ⊆
      {ω : Fin n → Circle2Pi |
        ¬ (StrictMono (sortedAngleSample ω) ∧
          (∀ j : Fin n,
            (if j.val = 0 then
              2 * Real.pi + sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)
            else
              sortedAngleSample ω j - sortedAngleSample ω (ODE.cyclicPrev j)) ∈ Set.Ioo 0 r) ∧
          (∀ j : Fin n,
            (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j)) ∧
          (openGeometricGraph (sortedCircleSample ω) r).Connected ∧
          (openGeometricGraph ω r).Connected)} := fun ω hbad hgood ↦ by
    rcases hbad with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hj (by simpa only [← cyclicAngleGap_def] using hgood.2.1 j)
    · exact hj (by simpa only [← sortedOpenGeometricGraph_def] using hgood.2.2.1 j)
  exact (measureReal_mono hsub).trans
    (measureReal_compl_sortedAngleSample_gap_and_connected_le hn hr)

private lemma measureReal_badCommonNeighbors_add_badSortedCyclic_le {n : ℕ} [NeZero n]
    (hn8 : 8 ≤ n) {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) :
    (circleSampleMeasure n).real (badCommonNeighborsEvent n r) +
      (circleSampleMeasure n).real (badSortedCyclicEvent (n := n) r) ≤
      (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r) +
        (n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1) := by
  have hnn : 0 ≤ (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r) := by positivity
  have hb1 : (circleSampleMeasure n).real (badCommonNeighborsEvent n r) ≤
      (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r) :=
    (measureReal_exists_adj_and_commonNeighbors_lt_le hn8 hr).trans
      (mul_le_of_le_one_right hnn ((div_le_one Real.pi_pos).mpr hr.2))
  exact add_le_add hb1 (measureReal_badSortedCyclicEvent_le (by omega : 2 ≤ n) hr)

private lemma tendsto_measureReal_badGraphPairEvent_zero {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real (badGraphPairEvent n (ε n)))
      atTop (𝓝 0) := by
  have hg1 : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * ε n)) atTop (𝓝 0) :=
    (summable_pow_mul_exp_neg_mul_of_regime hε_log (by positivity) 2).tendsto_atTop_zero
  have hg2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - ε n / (2 * Real.pi)) ^ (n - 1)) atTop (𝓝 0) :=
    (summable_mul_one_sub_div_two_pi_pow_of_regime hε_sq hε_log).tendsto_atTop_zero
  have hub := hg1.add hg2; rw [add_zero] at hub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (8 : ℕ), eventually_pos_of_regime hε_log,
    (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos)] with n hn8 hpos hlt_pi
  have hr : ε n ∈ Set.Ioc 0 Real.pi := ⟨hpos, hlt_pi.le⟩
  let : NeZero n := ⟨by omega⟩
  dsimp only [badGraphPairEvent]; simp only [hn8, hr, and_self, ↓reduceDIte]
  exact (measureReal_union_le _ _).trans
    (measureReal_badCommonNeighbors_add_badSortedCyclic_le hn8 hr)

private lemma sectorBoundaryInfEnergy_ge_of_notMem_badGraphPairEvent {n : ℕ} {r : ℝ} {q : ℤ}
    (hn8 : 8 ≤ n) (hn_q : 2 * q.natAbs + 2 ≤ n) (hr : r ∈ Set.Ioc 0 Real.pi)
    {ω : Fin n → Circle2Pi} (hnot : ω ∉ badGraphPairEvent n r) :
    1 / (2 * (n : ℝ) * r ^ 2) ≤ sectorBoundaryInfEnergy n r q ω := by
  let : NeZero n := ⟨by omega⟩
  dsimp only [badGraphPairEvent] at hnot
  simp only [hn8, hr, and_self, ↓reduceDIte] at hnot
  rcases not_or.mp hnot with ⟨hcn_raw, hcyc_raw⟩
  simp only [badCommonNeighborsEvent, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcn_raw
  simp only [badSortedCyclicEvent, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hcyc_raw
  have hcn := (forall_adj_commonNeighbors_sortedOpenGeometricGraph_iff ω r _).mpr hcn_raw
  have hne_fr : (frontier (torusSector n q)).Nonempty := by
    have habs : |q| = (q.natAbs : ℤ) := Int.abs_eq_natAbs q
    exact frontier_torusSector_nonempty (by omega) (by omega)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := (isCompact_frontier_torusSector n q).exists_isMinOn hne_fr
    (continuous_kuramotoTorusEnergy _ _).continuousOn
  have hleast : IsLeast (kuramotoTorusEnergy (sortedOpenGeometricGraph ω r)
      (kuramotoScale n r) '' frontier (torusSector n q))
      (kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z₀) :=
    ⟨Set.mem_image_of_mem _ hz₀_mem, by rintro _ ⟨z, hz, rfl⟩; exact hz₀_min hz⟩
  rw [sectorBoundaryInfEnergy_of_neZero, hleast.csInf_eq]
  exact frontier_kuramotoTorusEnergy_ge_of_good hr.1 hcyc_raw.2 hcn hz₀_mem

private lemma measureReal_badTwistedEnergyEvent_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) {q : ℤ}
    (hq : |(q : ℝ)| < 1 / (2 * Real.sqrt (n : ℝ) * r)) :
    (circleSampleMeasure n).real (badTwistedEnergyEvent n r q) ≤
      (25 / 4) * (Real.pi / (8 * (n : ℝ) ^ 2 * r) + 1 / (4 * (n : ℝ))) := by
  let u : ℝ → ℝ := fun x ↦ (q : ℝ) * x
  have hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)) := by fun_prop
  have hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0) := by
    dsimp only [u]; rw [Circle.exp_int_mul_two_pi, mul_zero, Circle.exp_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : 0 < r := hr.1
  have hq_sq_le : (q : ℝ) ^ 2 ≤ 1 / (4 * (n : ℝ) * r ^ 2) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg (q : ℝ)) hq.le 2
    rw [sq_abs, div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at hpow
    exact hpow.trans_eq (by field_simp [hn_pos.ne', hr_pos.ne']; ring)
  have hmean_le : (circleSampleMeasure n)[sampleKuramotoEnergy n r u] ≤
      1 / (48 * (n : ℝ) * r ^ 2) := by
    refine (integral_sampleKuramotoEnergy_twisted_le n hr q).trans ?_
    calc (q : ℝ) ^ 2 / 12 ≤ (1 / (4 * (n : ℝ) * r ^ 2)) / 12 :=
          div_le_div_of_nonneg_right hq_sq_le (by norm_num)
      _ = 1 / (48 * (n : ℝ) * r ^ 2) := by field_simp [hn_pos.ne', hr_pos.ne']; ring
  let Δ : ℝ := 1 / (10 * (n : ℝ) * r ^ 2)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hsqrt2_le : Real.sqrt 2 ≤ 91 / 60 := by rw [Real.sqrt_le_iff]; norm_num
  have hconst_gap : 1 / 48 + 1 / 10 ≤ (2 - Real.sqrt 2) / 4 := by linarith
  have hgap : 1 / (48 * (n : ℝ) * r ^ 2) + Δ ≤ (2 - Real.sqrt 2) / (4 * (n : ℝ) * r ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hconst_gap
      (by positivity : 0 ≤ 1 / ((n : ℝ) * r ^ 2))
    dsimp only [Δ]; linarith [show (1 / 48 + 1 / 10) * (1 / ((n : ℝ) * r ^ 2)) =
      1 / (48 * (n : ℝ) * r ^ 2) + 1 / (10 * (n : ℝ) * r ^ 2) by
        field_simp [hn_pos.ne', hr_pos.ne'],
      show (2 - Real.sqrt 2) / 4 * (1 / ((n : ℝ) * r ^ 2)) =
        (2 - Real.sqrt 2) / (4 * (n : ℝ) * r ^ 2) by
        field_simp [hn_pos.ne', hr_pos.ne']]
  have hsub : badTwistedEnergyEvent n r q ⊆
      {ω | Δ ≤ |sampleKuramotoEnergy n r u ω -
        (circleSampleMeasure n)[sampleKuramotoEnergy n r u]|} := fun ω hω ↦ by
    change (2 - Real.sqrt 2) / (4 * (n : ℝ) * r ^ 2) ≤ sampleKuramotoEnergy n r u ω at hω
    change Δ ≤ _
    exact (by linarith : Δ ≤ sampleKuramotoEnergy n r u ω -
      (circleSampleMeasure n)[sampleKuramotoEnergy n r u]).trans (le_abs_self _)
  have hcheb : (circleSampleMeasure n).real (badTwistedEnergyEvent n r q) ≤
      Var[sampleKuramotoEnergy n r u; circleSampleMeasure n] / Δ ^ 2 := by
    refine (measureReal_mono hsub).trans ?_; rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (meas_ge_le_variance_div_sq (memLp_sampleKuramotoEnergy n r hu.continuousOn) hΔ_pos)
  have hvar := variance_sampleKuramotoEnergy_le hn hr hu hper
  rw [derivSqSup_mul_id] at hvar
  have hq4_le : ((q : ℝ) ^ 2) ^ 2 ≤ 1 / (16 * (n : ℝ) ^ 2 * r ^ 4) :=
    (pow_le_pow_left₀ (sq_nonneg _) hq_sq_le 2).trans_eq
      (by field_simp [hn_pos.ne', hr_pos.ne']; ring)
  calc (circleSampleMeasure n).real (badTwistedEnergyEvent n r q)
      ≤ Var[sampleKuramotoEnergy n r u; circleSampleMeasure n] / Δ ^ 2 := hcheb
    _ ≤ (((q : ℝ) ^ 2) ^ 2 * (Real.pi / (8 * (n : ℝ) ^ 2 * r) + 1 / (4 * (n : ℝ)))) / Δ ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg Δ)
    _ ≤ ((1 / (16 * (n : ℝ) ^ 2 * r ^ 4)) *
          (Real.pi / (8 * (n : ℝ) ^ 2 * r) + 1 / (4 * (n : ℝ)))) / Δ ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq4_le (by positivity))
          (sq_nonneg Δ)
    _ = (25 / 4) * (Real.pi / (8 * (n : ℝ) ^ 2 * r) + 1 / (4 * (n : ℝ))) := by
        dsimp only [Δ]; field_simp [hn_pos.ne', hr_pos.ne']; ring

private lemma good_implies_localMin_and_asymptoticallyStable {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) {q : ℤ} (hq : |(q : ℝ)| < 1 / (2 * Real.sqrt (n : ℝ) * r))
    {ω : Fin n → Circle2Pi} (hgood : ω ∉ badTwistedTotalEvent n r q) :
    HasLocalMinTwistedEq n r q ω ∧ HasAsymptoticallyStableTwistedEq n r q ω := by
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  dsimp only [badTwistedTotalEvent] at hgood
  simp only [hn0, ↓reduceDIte] at hgood
  rcases not_or.mp hgood with ⟨h12_not, henergy_raw⟩
  rcases not_or.mp h12_not with ⟨hcn_raw, hcyc_raw⟩
  simp only [badCommonNeighborsEvent, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcn_raw
  simp only [badSortedCyclicEvent, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hcyc_raw
  simp only [badTwistedEnergyEvent, Set.mem_ofPred_eq, not_le] at henergy_raw
  have hcn : ∀ i j : Fin n, (sortedOpenGeometricGraph ω r).Adj i j →
      (n : ℝ) * r / (4 * Real.pi) ≤
        (((sortedOpenGeometricGraph ω r).commonNeighbors i j).ncard : ℝ) :=
    (forall_adj_commonNeighbors_sortedOpenGeometricGraph_iff ω r _).mpr hcn_raw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
  have hqr : |(q : ℝ)| * r < Real.pi := by
    have hmul := mul_lt_mul_of_pos_right hq hr
    have hr_cancel : 1 / (2 * Real.sqrt (n : ℝ) * r) * r = 1 / (2 * Real.sqrt (n : ℝ)) := by
      field_simp [hr.ne', hsqrt_pos.ne']
    rw [hr_cancel] at hmul
    have hle_half : 1 / (2 * Real.sqrt (n : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by linarith)
    linarith [Real.two_le_pi]
  have hconn : (sortedOpenGeometricGraph ω r).Connected :=
    connected_of_forall_adj_cyclicPrev' hcyc_raw.2
  obtain ⟨uStar, hstab, _⟩ := exists_asymptoticallyStableKuramotoEq_sorted_of_good hr hqr
    hcyc_raw.1 hcyc_raw.2 hconn hcn henergy_raw
  let z₀ : Fin n → Circle := fun j ↦ Circle.exp ((q : ℝ) * sortedAngleSample ω j)
  have hz₀_sec : z₀ ∈ torusSector n q := by
    refine twistedExp_mem_torusSector fun j ↦ ?_
    rcases hcyc_raw.1 j with ⟨hpos, hlt⟩
    rw [torusCyclicGap_sortedAngleSample, abs_mul, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)).trans_lt hqr
  have hz₀_phase : z₀ =
      phaseToTorus (sampledPhaseVec (fun x : ℝ ↦ (q : ℝ) * x) (sortedCircleSample ω)) := by
    ext j; simp [z₀, phaseToTorus_apply, sampledPhaseVec_apply, sortedAngleSample_apply]
  have hz₀_energy :
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z₀ =
        sampleKuramotoEnergy n r (fun x : ℝ ↦ (q : ℝ) * x) ω := by
    rw [hz₀_phase, kuramotoTorusEnergy_phaseToTorus, sortedOpenGeometricGraph_def,
      ← sampleKuramotoEnergy_def, sampleKuramotoEnergy_sortedCircleSample]
  have hfront : ∀ z ∈ frontier (torusSector n q),
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z₀ <
        kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z := fun z hz ↦ by
    have hge := frontier_kuramotoTorusEnergy_ge_of_good hr hcyc_raw.2 hcn hz
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hnr2_pos : 0 < (n : ℝ) * r ^ 2 := mul_pos hn_pos (sq_pos_of_pos hr)
    have hcmp : (2 - Real.sqrt 2) / (4 * (n : ℝ) * r ^ 2) < 1 / (2 * (n : ℝ) * r ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact (hz₀_energy.trans_lt (henergy_raw.trans hcmp)).trans_le hge
  obtain ⟨uLoc, hloc, _, _⟩ :=
    exists_localMinKuramotoEq_of_lt_frontier (sortedOpenGeometricGraph ω r) (kuramotoScale n r)
      hz₀_sec hfront
  exact ⟨hasLocalMinTwistedEq_iff.mpr ⟨uLoc, hloc⟩,
    hasAsymptoticallyStableTwistedEq_iff.mpr ⟨uStar, hstab⟩⟩

private lemma tendsto_measureReal_badTwistedTotalEvent_zero {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {q : ℕ → ℤ}
    (hq : ∀ᶠ n : ℕ in atTop, |(q n : ℝ)| < 1 / (2 * Real.sqrt (n : ℝ) * ε n)) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real (badTwistedTotalEvent n (ε n) (q n)))
      atTop (𝓝 0) := by
  have hg_pair := tendsto_measureReal_badGraphPairEvent_zero hε_sq hε_log
  have h10 : Tendsto (fun n : ℕ ↦ Real.pi / (8 * (n : ℝ) ^ 2 * ε n)) atTop (𝓝 0) := by
    have ht := ((tendsto_sq_mul_atTop_of_regime hε_log).const_mul_atTop (by norm_num : (0 : ℝ) < 8))
    have hi := (tendsto_inv_atTop_zero.comp ht).const_mul Real.pi
    rw [mul_zero] at hi
    exact hi.congr fun n ↦ by dsimp only [Function.comp_def]; rw [← mul_assoc, ← div_eq_mul_inv]
  have h20 : Tendsto (fun n : ℕ ↦ 1 / (4 * (n : ℝ))) atTop (𝓝 0) := by
    have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    exact (tendsto_inv_atTop_zero.comp ht).congr fun n ↦ (one_div _).symm
  have hg3 : Tendsto (fun n : ℕ ↦
      (25 / 4) * (Real.pi / (8 * (n : ℝ) ^ 2 * ε n) + 1 / (4 * (n : ℝ)))) atTop (𝓝 0) := by
    have hs := (h10.add h20).const_mul (25 / 4 : ℝ)
    rwa [add_zero, mul_zero] at hs
  have hub := hg_pair.add hg3; rw [add_zero] at hub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (8 : ℕ), eventually_pos_of_regime hε_log,
    (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos), hq] with
    n hn8 hpos hlt_pi hqn
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  have hr : ε n ∈ Set.Ioc 0 Real.pi := ⟨hpos, hlt_pi.le⟩
  dsimp only [badTwistedTotalEvent, badGraphPairEvent]
  simp only [hn0, hn8, hr, and_self, ↓reduceDIte]
  exact (measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_badTwistedEnergyEvent_le (by omega : 1 ≤ n) hr hqn))

/-- High-probability existence of asymptotically stable twisted equilibria for growing winding
numbers `q : ℕ → ℤ` satisfying `|(q n : ℝ)| < 1 / (2 * √n * ε n)` eventually under
`n * ε n ^ 2 → 0` and `n * ε n / log n → +∞`. -/
theorem tendsto_measureReal_hasAsymptoticallyStableTwistedEq_seq {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {q : ℕ → ℤ}
    (hq : ∀ᶠ n : ℕ in atTop, |(q n : ℝ)| < 1 / (2 * Real.sqrt (n : ℝ) * ε n)) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | HasAsymptoticallyStableTwistedEq n (ε n) (q n) ω}) atTop (𝓝 1) := by
  refine tendsto_measureReal_one_of_compl_subset circleSampleMeasure
    (Eventually.of_forall fun n ↦ measurableSet_badTwistedTotalEvent n (ε n) (q n)) ?_
    (tendsto_measureReal_badTwistedTotalEvent_zero hε_sq hε_log hq)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log, hq] with
    n hn1 hpos hqn ω hgood
  exact (good_implies_localMin_and_asymptoticallyStable hn1 hpos hqn hgood).2

/-- `(n + 1)`-indexed growing winding-number theorem stating asymptotic stability directly in terms
of `IsAsymptoticallyStableKuramotoEq` without wrapper predicates. -/
theorem tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_seq_succ {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {q : ℕ → ℤ}
    (hq : ∀ᶠ n : ℕ in atTop, |(q n : ℝ)| < 1 / (2 * Real.sqrt (n : ℝ) * ε n)) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure (n + 1)).real
      {ω | ∃ uStar : EuclideanSpace ℝ (Fin (n + 1)),
        IsAsymptoticallyStableKuramotoEq (sortedOpenGeometricGraph ω (ε (n + 1)))
          (kuramotoScale (n + 1) (ε (n + 1))) (q (n + 1)) uStar}) atTop (𝓝 1) := by
  refine ((tendsto_measureReal_hasAsymptoticallyStableTwistedEq_seq hε_sq hε_log hq).comp
    (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  dsimp only [Function.comp_def]; simp only [hasAsymptoticallyStableTwistedEq_iff]

/-- Counterexample when the absolute value on `q_n` is omitted: for `ε_n = n ^ (-3 / 4)` and
`q_n = -n`, both scaling conditions and `(q_n : ℝ) < 1 / (2 * √n * ε_n)` hold eventually, yet
the event `HasAsymptoticallyStableTwistedEq n (ε_n) q_n` has probability `0` for every `n : ℕ`
and therefore fails to converge to `1`. -/
theorem not_tendsto_twistedEq_neg_natCast :
    let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(3 / 4 : ℝ))
    let q : ℕ → ℤ := fun n ↦ -(n : ℤ)
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, (q n : ℝ) < 1 / (2 * Real.sqrt (n : ℝ) * ε n)) ∧
      (∀ n : ℕ, (circleSampleMeasure n).real
        {ω | HasAsymptoticallyStableTwistedEq n (ε n) (q n) ω} = 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
        {ω | HasAsymptoticallyStableTwistedEq n (ε n) (q n) ω}) atTop (𝓝 1) := by
  dsimp only
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(3 / 4 : ℝ))
  let q : ℕ → ℤ := fun n ↦ -(n : ℤ)
  have hprob0 : ∀ n : ℕ, (circleSampleMeasure n).real
      {ω | HasAsymptoticallyStableTwistedEq n (ε n) (q n) ω} = 0 := fun n ↦ by
    have hemp : {ω : Fin n → Circle2Pi | HasAsymptoticallyStableTwistedEq n (ε n) (q n) ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hn, uStar, hstab⟩
      let : NeZero n := hn
      have hn_pos : 1 ≤ n := NeZero.pos n
      have hsec : (torusSector n (q n)).Nonempty :=
        ⟨phaseToTorus uStar, (isAsymptoticallyStableKuramotoEq_iff.mp hstab).2.1⟩
      have hbound := torusSector_nonempty_iff.mp hsec
      dsimp only [q] at hbound; rw [abs_neg, abs_of_nonneg (by positivity)] at hbound
      omega
    rw [hemp, measureReal_empty]
  refine ⟨tendsto_mul_rpow_neg_three_quarters_sq_zero,
    tendsto_mul_rpow_neg_three_quarters_div_log_atTop, ?_, hprob0, fun htend ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hε_pos : 0 < ε n := Real.rpow_pos_of_pos hn_pos _
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hneg : (q n : ℝ) < 0 := by
      dsimp only [q]; rw [Int.cast_neg, Int.cast_natCast]; linarith
    exact hneg.trans (by positivity)
  · rw [funext hprob0] at htend
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend)

/-! ### 4. Fixed winding-number theorems, separation event, unsorted and scale-invariant forms -/

private lemma eventually_const_abs_lt_one_div_two_mul_sqrt {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    ∀ᶠ n : ℕ in atTop, |(q : ℝ)| < 1 / (2 * Real.sqrt (n : ℝ) * ε n) := by
  let B : ℝ := |(q : ℝ)| + 1
  have hB_pos : 0 < B := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log,
    hε_sq.eventually (gt_mem_nhds (by positivity : 0 < 1 / (4 * B ^ 2)))] with n hn hpos hsq_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hden_pos : 0 < 2 * Real.sqrt (n : ℝ) * ε n := by positivity
  have hprod_sq : (2 * Real.sqrt (n : ℝ) * ε n) ^ 2 < (1 / B) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, one_div_pow]
    have hmul := mul_lt_mul_of_pos_left hsq_lt (by norm_num : (0 : ℝ) < 4)
    linarith [show 4 * (1 / (4 * B ^ 2)) = 1 / B ^ 2 by field_simp [hB_pos.ne']]
  have hprod_lt : 2 * Real.sqrt (n : ℝ) * ε n < 1 / B := by
    have habs := sq_lt_sq.mp hprod_sq
    rwa [abs_of_pos hden_pos, abs_of_pos (by positivity)] at habs
  have hB_lt : B < 1 / (2 * Real.sqrt (n : ℝ) * ε n) := by
    rw [lt_div_iff₀ hden_pos]
    have hmul := mul_lt_mul_of_pos_left hprod_lt hB_pos
    rwa [mul_one_div_cancel hB_pos.ne'] at hmul
  dsimp only [B] at hB_lt; linarith

/-- For every nonzero integer winding number `q ≠ 0`, the high-probability energy-separation event
`sectorSeparationEvent n (ε n) q` has probability tending to `1` as `n → ∞`. -/
theorem tendsto_measureReal_sectorSeparationEvent {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {q : ℤ} (hq : q ≠ 0) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real (sectorSeparationEvent n (ε n) q))
      atTop (𝓝 1) := by
  have hq_pos : 0 < (q : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hq)
  let δ : ℝ := 7 * (q : ℝ) ^ 2 / 60
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let B₂ : ∀ n, Set (Fin n → Circle2Pi) := fun n ↦
    {ω | δ ≤ |sampleKuramotoEnergy n (ε n) (fun x : ℝ ↦ (q : ℝ) * x) ω - (q : ℝ) ^ 2 / 12|}
  have hB₂_meas : ∀ n, MeasurableSet (B₂ n) := fun n ↦
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_sampleKuramotoEnergy n (ε n) (by fun_prop)).sub measurable_const))
  have hBf0 := tendsto_measureReal_badGraphPairEvent_zero hε_sq hε_log
  have hB₂0 := tendsto_measureReal_abs_sampleKuramotoEnergy_twisted_sub hε_sq hε_log q hδ_pos
  have hunion0 : Tendsto (fun n ↦
      (circleSampleMeasure n).real (badGraphPairEvent n (ε n) ∪ B₂ n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hBf0.add hB₂0) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun _ ↦ measureReal_union_le _ _)
  have hdiv_top : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ) * ε n ^ 2)) atTop atTop := by
    rw [tendsto_atTop]; intro b
    let M : ℝ := max b 1
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log,
      hε_sq.eventually (gt_mem_nhds (by positivity : 0 < 1 / (2 * M)))] with n _ hpos hlt
    have hden_pos : 0 < 2 * (n : ℝ) * ε n ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 * M)
    rw [one_div_mul_cancel (by positivity)] at hmul
    exact (le_max_left b 1).trans ((le_div_iff₀' hden_pos).mpr (by linarith))
  refine tendsto_measureReal_one_of_compl_subset circleSampleMeasure
    (Eventually.of_forall fun n ↦ (measurableSet_badGraphPairEvent n (ε n)).union (hB₂_meas n))
    ?_ hunion0
  filter_upwards [eventually_ge_atTop (max 8 (2 * q.natAbs + 2)),
    eventually_pos_of_regime hε_log,
    (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos),
    hdiv_top.eventually_gt_atTop ((q : ℝ) ^ 2 / 4)] with n hn_max hpos hlt_pi hgt ω hnot
  rcases not_or.mp hnot with ⟨hnBf, hnB₂⟩
  have hinf_ge := sectorBoundaryInfEnergy_ge_of_notMem_badGraphPairEvent (q := q)
    ((le_max_left _ _).trans hn_max) ((le_max_right _ _).trans hn_max) ⟨hpos, hlt_pi.le⟩ hnBf
  change ¬ δ ≤ _ at hnB₂
  have habs_lt := abs_lt.mp (not_le.mp hnB₂)
  exact ⟨hgt.trans_le hinf_ge, by dsimp only [δ] at habs_lt; linarith⟩

/-- Non-strict `q ^ 2 / 5` form of `tendsto_measureReal_sectorSeparationEvent` valid for every
`q : ℤ` (including the synchronous sector `q = 0`, where `E_n(0) = 0 = q ^ 2 / 5`). -/
theorem tendsto_measureReal_sectorSeparationEvent_le {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | (q : ℝ) ^ 2 / 4 < sectorBoundaryInfEnergy n (ε n) q ω ∧
        sampleKuramotoEnergy n (ε n) (fun x : ℝ ↦ (q : ℝ) * x) ω ≤ (q : ℝ) ^ 2 / 5})
      atTop (𝓝 1) := by
  by_cases hq : q = 0
  · subst hq
    refine tendsto_measureReal_one_of_compl_subset circleSampleMeasure
      (Eventually.of_forall fun n ↦ measurableSet_badGraphPairEvent n (ε n)) ?_
      (tendsto_measureReal_badGraphPairEvent_zero hε_sq hε_log)
    filter_upwards [eventually_ge_atTop (8 : ℕ), eventually_pos_of_regime hε_log,
      (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos)] with
      n hn8 hpos hlt_pi ω hnBf
    have hinf_ge := sectorBoundaryInfEnergy_ge_of_notMem_badGraphPairEvent (q := 0)
      hn8 (by simp; omega) ⟨hpos, hlt_pi.le⟩ hnBf
    have hinf_pos : 0 < sectorBoundaryInfEnergy n (ε n) 0 ω :=
      (by positivity : 0 < 1 / (2 * (n : ℝ) * ε n ^ 2)).trans_le hinf_ge
    have hE0 : sampleKuramotoEnergy n (ε n) (fun x : ℝ ↦ ((0 : ℤ) : ℝ) * x) ω = 0 := by
      simp [sampleKuramotoEnergy_def, kuramotoEnergy_def, sampledPhaseVec_apply]
    exact ⟨by simpa using hinf_pos, by rw [hE0]; norm_num⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_measureReal_sectorSeparationEvent hε_sq hε_log hq) tendsto_const_nhds
      (Eventually.of_forall fun n ↦ measureReal_mono fun _ h ↦ ⟨h.1, h.2.le⟩)
      (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- High-probability existence of a local-minimum Kuramoto equilibrium in sector `q` under
`n * ε n ^ 2 → 0` and `n * ε n / log n → +∞`. -/
theorem tendsto_measureReal_hasLocalMinTwistedEq {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | HasLocalMinTwistedEq n (ε n) q ω}) atTop (𝓝 1) := by
  have hq := eventually_const_abs_lt_one_div_two_mul_sqrt hε_sq hε_log q
  refine tendsto_measureReal_one_of_compl_subset circleSampleMeasure
    (Eventually.of_forall fun n ↦ measurableSet_badTwistedTotalEvent n (ε n) q) ?_
    (tendsto_measureReal_badTwistedTotalEvent_zero hε_sq hε_log (q := fun _ ↦ q) hq)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log, hq] with
    n hn1 hpos hqn ω hgood
  exact (good_implies_localMin_and_asymptoticallyStable hn1 hpos hqn hgood).1

/-- Main twisted-state landscape theorem: for every integer winding number `q : ℤ`, under
`n * ε n ^ 2 → 0` and `n * ε n / log n → +∞`, the probability under `circleSampleMeasure n` that
`sortedOpenGeometricGraph ω (ε n)` admits an asymptotically stable Kuramoto equilibrium of winding
index `q` converges to `1` as `n → ∞`. -/
theorem tendsto_measureReal_hasAsymptoticallyStableTwistedEq {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure n).real
      {ω | HasAsymptoticallyStableTwistedEq n (ε n) q ω}) atTop (𝓝 1) :=
  tendsto_measureReal_hasAsymptoticallyStableTwistedEq_seq hε_sq hε_log
    (eventually_const_abs_lt_one_div_two_mul_sqrt hε_sq hε_log q)

/-- `(n + 1)`-indexed main twisted-state theorem stated directly via
`IsAsymptoticallyStableKuramotoEq` without wrapper predicates. -/
theorem tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_succ {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure (n + 1)).real
      {ω | ∃ uStar : EuclideanSpace ℝ (Fin (n + 1)),
        IsAsymptoticallyStableKuramotoEq (sortedOpenGeometricGraph ω (ε (n + 1)))
          (kuramotoScale (n + 1) (ε (n + 1))) q uStar}) atTop (𝓝 1) :=
  tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_seq_succ hε_sq hε_log
    (eventually_const_abs_lt_one_div_two_mul_sqrt hε_sq hε_log q)

/-- Unsorted-graph form of the main twisted-state theorem (`n + 1`-indexed): with probability
tending to `1`, the unsorted circle random geometric graph `openGeometricGraph ω (ε (n + 1))`
admits a zero-sum equilibrium `uUnsorted` whose counterclockwise-sorted torus projection lies in
`torusSector (n + 1) q` and which is both Lyapunov stable and locally asymptotically stable on
`kuramotoZeroSumSubspace (n + 1)`. -/
theorem tendsto_measureReal_unsorted_asymptoticallyStableTwistedEq_succ {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure (n + 1)).real
      {ω | ∃ uUnsorted : EuclideanSpace ℝ (Fin (n + 1)),
        uUnsorted ∈ kuramotoZeroSumSubspace (n + 1) ∧
        (phaseToTorus uUnsorted) ∘ circleSortPerm ω ∈ torusSector (n + 1) q ∧
        kuramotoVectorField (openGeometricGraph ω (ε (n + 1)))
          (kuramotoScale (n + 1) (ε (n + 1))) uUnsorted = 0 ∧
        (∀ η > 0, ∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace (n + 1), ‖u₀ - uUnsorted‖ < δ →
          ∀ u : ℝ → EuclideanSpace ℝ (Fin (n + 1)), u 0 = u₀ →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt u
                (kuramotoVectorField (openGeometricGraph ω (ε (n + 1)))
                  (kuramotoScale (n + 1) (ε (n + 1))) (u t))
                (Set.Ici 0) t) → ∀ t ∈ Set.Ici (0 : ℝ), ‖u t - uUnsorted‖ < η) ∧
        (∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace (n + 1), ‖u₀ - uUnsorted‖ < δ →
          (∃ u : ℝ → EuclideanSpace ℝ (Fin (n + 1)), u 0 = u₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ),
            u t ∈ kuramotoZeroSumSubspace (n + 1) ∧
              HasDerivAt u
                (kuramotoVectorField (openGeometricGraph ω (ε (n + 1)))
                  (kuramotoScale (n + 1) (ε (n + 1))) (u t)) t) ∧
          ∀ u : ℝ → EuclideanSpace ℝ (Fin (n + 1)), u 0 = u₀ →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt u
                (kuramotoVectorField (openGeometricGraph ω (ε (n + 1)))
                  (kuramotoScale (n + 1) (ε (n + 1))) (u t))
                (Set.Ici 0) t) → Tendsto u atTop (𝓝 uUnsorted))}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_succ hε_sq hε_log q)
    tendsto_const_nhds (Eventually.of_forall fun n ↦ measureReal_mono fun ω ⟨uStar, hstab⟩ ↦ ?_)
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have htr := asymptoticallyStableKuramotoEq_unsorted_of_sorted ω (ε (n + 1))
    (kuramotoScale (n + 1) (ε (n + 1))) q hstab
  dsimp only at htr
  exact ⟨WithLp.toLp 2 (fun i ↦ uStar ((circleSortPerm ω).symm i)),
    htr.1, htr.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1, htr.2.2.2.2.2.2⟩

/-- Positive coupling-scale invariance of the main twisted-state theorem: for any sequence
`κ : ℕ → ℝ` that is eventually strictly positive, replacing `kuramotoScale (n + 1) (ε (n + 1))` by
`κ (n + 1)` leaves the asymptotic-stability probability limit equal to `1`. -/
theorem tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_scale_succ {ε κ : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    (hκ : ∀ᶠ n : ℕ in atTop, 0 < κ n) (q : ℤ) :
    Tendsto (fun n : ℕ ↦ (circleSampleMeasure (n + 1)).real
      {ω | ∃ uStar : EuclideanSpace ℝ (Fin (n + 1)),
        IsAsymptoticallyStableKuramotoEq (sortedOpenGeometricGraph ω (ε (n + 1)))
          (κ (n + 1)) q uStar}) atTop (𝓝 1) := by
  refine (tendsto_measureReal_exists_asymptoticallyStableKuramotoEq_succ hε_sq hε_log q).congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_pos_of_regime hε_log),
    (tendsto_add_atTop_nat 1).eventually hκ] with n hε_pos hκ_pos
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun uStar ↦ isAsymptoticallyStableKuramotoEq_iff_of_pos
    (sortedOpenGeometricGraph ω (ε (n + 1)))
    (kuramotoScale_pos (Nat.succ_ne_zero n) hε_pos) hκ_pos q uStar

/-! ### 5. Tubular-neighborhood random geometric graphs and intended-domain non-vacuity witness -/

/-- Tubular-neighborhood twisted-state theorem in `ℝ^d` (`2 ≤ d`): for `n` i.i.d. uniform vertices
drawn from `tubularSampleMeasure d n (ε n)` on `circleTubularNeighborhood d (ε n)` under
`n * ε n ^ 2 → 0` and `n * ε n / log n → +∞`, the angularly projected circle random geometric
graph admits an asymptotically stable equilibrium of winding index `q` with probability tending to
`1` as `n → ∞`. -/
theorem tendsto_tubularSampleMeasure_hasAsymptoticallyStableTwistedEq {d : ℕ} (hd : 2 ≤ d)
    {ε : ℕ → ℝ} (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    Tendsto (fun n : ℕ ↦ (tubularSampleMeasure d n (ε n)).real
      {ω : Fin n → EuclideanSpace ℝ (Fin d) |
        HasAsymptoticallyStableTwistedEq n (ε n) q (fun i ↦ circleTubularProj d (ω i))})
      atTop (𝓝 1) := by
  have hq := eventually_const_abs_lt_one_div_two_mul_sqrt hε_sq hε_log q
  have hB0 := tendsto_measureReal_badTwistedTotalEvent_zero hε_sq hε_log (q := fun _ ↦ q) hq
  have h1 : Tendsto (fun n : ℕ ↦
      1 - (circleSampleMeasure n).real (badTwistedTotalEvent n (ε n) q)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hB0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log,
      (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds zero_lt_one), hq] with
      n hn1 hpos hlt1 hqn
    let μT := tubularSampleMeasure d n (ε n)
    have : IsProbabilityMeasure μT := isProbabilityMeasure_tubularSampleMeasure hd n hpos
    let F : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Circle2Pi) :=
      fun ω i ↦ circleTubularProj d (ω i)
    have hmp := measurePreserving_circleTubularProj_tubularSampleMeasure hd n ⟨hpos, hlt1⟩
    let B := F ⁻¹' badTwistedTotalEvent n (ε n) q
    have hB_meas : MeasurableSet B :=
      hmp.measurable (measurableSet_badTwistedTotalEvent n (ε n) q)
    have hB_eq : μT.real B = (circleSampleMeasure n).real (badTwistedTotalEvent n (ε n) q) := by
      rw [measureReal_def, measureReal_def, hmp.measure_preimage
        (measurableSet_badTwistedTotalEvent n (ε n) q).nullMeasurableSet]
    have hsub : Bᶜ ⊆ {ω | HasAsymptoticallyStableTwistedEq n (ε n) q (F ω)} := fun ω hω ↦
      (good_implies_localMin_and_asymptoticallyStable hn1 hpos hqn hω).2
    rw [← hB_eq]; exact (one_sub_measureReal_le_of_compl_subset μT hB_meas hsub).1
  · filter_upwards [eventually_pos_of_regime hε_log] with n hpos
    have : IsProbabilityMeasure (tubularSampleMeasure d n (ε n)) :=
      isProbabilityMeasure_tubularSampleMeasure hd n hpos
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- `(n + 1)`-indexed tubular-neighborhood twisted-state theorem in `ℝ^d` (`2 ≤ d`) bundling both
ambient `3 * ε (n + 1)` Euclidean ball-graph inclusion and existence of an asymptotically stable
equilibrium of winding index `q`. -/
theorem tendsto_tubularSampleMeasure_exists_asymptoticallyStableKuramotoEq_succ {d : ℕ}
    (hd : 2 ≤ d) {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    Tendsto (fun n : ℕ ↦ (tubularSampleMeasure d (n + 1) (ε (n + 1))).real
      {ω : Fin (n + 1) → EuclideanSpace ℝ (Fin d) |
        (∀ i : Fin (n + 1), ω i ∈ circleTubularNeighborhood d (ε (n + 1))) ∧
        openGeometricGraph (fun i ↦ circleTubularProj d (ω i)) (ε (n + 1)) ≤
          openGeometricGraph ω (3 * ε (n + 1)) ∧
        ∃ uStar : EuclideanSpace ℝ (Fin (n + 1)),
          IsAsymptoticallyStableKuramotoEq
            (sortedOpenGeometricGraph (fun i ↦ circleTubularProj d (ω i)) (ε (n + 1)))
            (kuramotoScale (n + 1) (ε (n + 1))) q uStar}) atTop (𝓝 1) := by
  have hq0 := eventually_const_abs_lt_one_div_two_mul_sqrt hε_sq hε_log q
  have hq := (tendsto_add_atTop_nat 1).eventually hq0
  have hB0 := (tendsto_measureReal_badTwistedTotalEvent_zero hε_sq hε_log
    (q := fun _ ↦ q) hq0).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n : ℕ ↦
      1 - (circleSampleMeasure (n + 1)).real (badTwistedTotalEvent (n + 1) (ε (n + 1)) q))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using tendsto_const_nhds.sub hB0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_pos_of_regime hε_log),
      (tendsto_add_atTop_nat 1).eventually
        ((tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds zero_lt_one)), hq] with
      n hpos hlt1 hqn
    let μT := tubularSampleMeasure d (n + 1) (ε (n + 1))
    have : IsProbabilityMeasure μT := isProbabilityMeasure_tubularSampleMeasure hd (n + 1) hpos
    let F : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → (Fin (n + 1) → Circle2Pi) :=
      fun ω i ↦ circleTubularProj d (ω i)
    have hmp := measurePreserving_circleTubularProj_tubularSampleMeasure hd (n + 1) ⟨hpos, hlt1⟩
    let B₁ := F ⁻¹' badTwistedTotalEvent (n + 1) (ε (n + 1)) q
    let B₂ : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :=
      {ω | ¬ ∀ i : Fin (n + 1), ω i ∈ circleTubularNeighborhood d (ε (n + 1))}
    have hB₁_meas : MeasurableSet B₁ :=
      hmp.measurable (measurableSet_badTwistedTotalEvent (n + 1) (ε (n + 1)) q)
    have hB₂_meas : MeasurableSet B₂ := by
      rw [show B₂ = (⋂ i : Fin (n + 1),
          (fun ω : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦ ω i) ⁻¹'
            circleTubularNeighborhood d (ε (n + 1)))ᶜ by ext ω; simp [B₂]]
      exact (MeasurableSet.iInter fun i ↦ (measurableSet_circleTubularNeighborhood d _).preimage
        (measurable_pi_apply i)).compl
    have hB₂_zero : μT B₂ = 0 := ae_iff.mp (ae_forall_mem_circleTubularNeighborhood hd (n + 1) hpos)
    have hunion_eq : μT.real (B₁ ∪ B₂) =
        (circleSampleMeasure (n + 1)).real (badTwistedTotalEvent (n + 1) (ε (n + 1)) q) := by
      have hle1 : μT (B₁ ∪ B₂) ≤ μT B₁ :=
        (measure_union_le B₁ B₂).trans_eq (by rw [hB₂_zero, add_zero])
      have h_eq : μT (B₁ ∪ B₂) = μT B₁ := le_antisymm hle1 (measure_mono Set.subset_union_left)
      rw [measureReal_def, h_eq, measureReal_def, hmp.measure_preimage
        (measurableSet_badTwistedTotalEvent (n + 1) (ε (n + 1)) q).nullMeasurableSet]
    have hsub : (B₁ ∪ B₂)ᶜ ⊆ {ω | (∀ i, ω i ∈ circleTubularNeighborhood d (ε (n + 1))) ∧
        openGeometricGraph (F ω) (ε (n + 1)) ≤ openGeometricGraph ω (3 * ε (n + 1)) ∧
        ∃ uStar, IsAsymptoticallyStableKuramotoEq
          (sortedOpenGeometricGraph (F ω) (ε (n + 1)))
          (kuramotoScale (n + 1) (ε (n + 1))) q uStar} := fun ω hω ↦ by
      rcases not_or.mp hω with ⟨hn1_bad, hn2_bad⟩
      have hmem : ∀ i, ω i ∈ circleTubularNeighborhood d (ε (n + 1)) := not_not.mp hn2_bad
      have hstab := (good_implies_localMin_and_asymptoticallyStable (Nat.succ_pos n) hpos hqn
        hn1_bad).2
      exact ⟨hmem, openGeometricGraph_circleTubularProj_le hd hmem,
        hasAsymptoticallyStableTwistedEq_iff.mp hstab⟩
    rw [← hunion_eq]
    exact (one_sub_measureReal_le_of_compl_subset μT (hB₁_meas.union hB₂_meas) hsub).1
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_pos_of_regime hε_log)] with
      n hpos
    have : IsProbabilityMeasure (tubularSampleMeasure d (n + 1) (ε (n + 1))) :=
      isProbabilityMeasure_tubularSampleMeasure hd (n + 1) hpos
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Concrete intended-domain joint non-vacuity witness for the power-law scaling sequence
`ε_n = n ^ (-3 / 4)`: `ε` satisfies both scaling regime limits, and for every finite winding bound
`M : ℕ` there exist `n ≥ 8` and a circle configuration `ω : Fin n → AddCircle (2 * Real.pi)` of
pairwise distinct vertices whose geometric graph `openGeometricGraph ω (ε n)` is connected and
whose counterclockwise-sorted graph simultaneously admits an asymptotically stable Kuramoto
equilibrium in `torusSector n q` (strictly non-zero whenever `q ≠ 0`) for every integer `q` with
`|q| ≤ M`. -/
theorem exists_powerLaw_twisted_landscape_witness (M : ℕ) :
    let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(3 / 4 : ℝ))
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop ∧
      ∃ (n : ℕ) (hn : NeZero n) (ω : Fin n → AddCircle (2 * Real.pi)),
        8 ≤ n ∧ ε n ∈ Set.Ioc 0 Real.pi ∧
        Pairwise (fun i j : Fin n ↦ ω i ≠ ω j) ∧
        (openGeometricGraph ω (ε n)).Connected ∧
        ∀ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∃ uStar : EuclideanSpace ℝ (Fin n),
            @IsAsymptoticallyStableKuramotoEq n hn (sortedOpenGeometricGraph ω (ε n))
              (kuramotoScale n (ε n)) q uStar ∧
            (q ≠ 0 → uStar ≠ 0) := by
  dsimp only
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(3 / 4 : ℝ))
  have hε_sq := tendsto_mul_rpow_neg_three_quarters_sq_zero
  have hε_log := tendsto_mul_rpow_neg_three_quarters_div_log_atTop
  refine ⟨hε_sq, hε_log, ?_⟩
  let Q : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsum0 : Tendsto (fun n : ℕ ↦
      ∑ q ∈ Q, (circleSampleMeasure n).real (badTwistedTotalEvent n (ε n) q)) atTop (𝓝 0) := by
    classical
    refine Finset.induction_on Q (by simp) fun q s hq_not ih ↦ ?_
    simp_rw [Finset.sum_insert hq_not]
    have hq0 := tendsto_measureReal_badTwistedTotalEvent_zero hε_sq hε_log (q := fun _ ↦ q)
      (eventually_const_abs_lt_one_div_two_mul_sqrt hε_sq hε_log q)
    simpa using hq0.add ih
  have hq_all : ∀ᶠ n : ℕ in atTop, ∀ q ∈ Q,
      |(q : ℝ)| < 1 / (2 * Real.sqrt (n : ℝ) * ε n) :=
    (Filter.eventually_all_finset Q).mpr fun q _ ↦
      eventually_const_abs_lt_one_div_two_mul_sqrt hε_sq hε_log q
  obtain ⟨n, ⟨hn8, ⟨hpos, ⟨hlt_pi, ⟨hsum_lt, hq_n⟩⟩⟩⟩⟩ :=
    ((eventually_ge_atTop (8 : ℕ)).and ((eventually_pos_of_regime hε_log).and
      (((tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos)).and
        ((hsum0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and hq_all)))).exists
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  let Bdist : Set (Fin n → Circle2Pi) := {ω | ¬ Pairwise (fun i j : Fin n ↦ ω i ≠ ω j)}
  let Ball : Set (Fin n → Circle2Pi) :=
    Bdist ∪ ⋃ q ∈ Q, badTwistedTotalEvent n (ε n) q
  have hBdist0 : (circleSampleMeasure n).real Bdist = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp (ae_pairwise_ne_circleSampleMeasure n)
  have hBall_lt : (circleSampleMeasure n).real Ball < 1 := by
    calc (circleSampleMeasure n).real Ball
        ≤ (circleSampleMeasure n).real Bdist +
            (circleSampleMeasure n).real (⋃ q ∈ Q, badTwistedTotalEvent n (ε n) q) :=
          measureReal_union_le _ _
      _ ≤ 0 + ∑ q ∈ Q, (circleSampleMeasure n).real (badTwistedTotalEvent n (ε n) q) := by
          rw [hBdist0]; gcongr; exact measureReal_biUnion_finset_le _ _
      _ < 1 := by linarith
  have hne_compl : Ballᶜ.Nonempty := by
    by_contra hemp
    have huniv : Ball = Set.univ := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hemp)
    rw [huniv, probReal_univ] at hBall_lt; exact lt_irrefl 1 hBall_lt
  obtain ⟨ω, hω⟩ := hne_compl
  simp only [Ball, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
  rcases hω with ⟨hpair_nn, hnot_bad⟩
  have hpair : Pairwise (fun i j : Fin n ↦ ω i ≠ ω j) := by
    simpa only [Bdist, Set.mem_ofPred_eq, not_not] using hpair_nn
  have h0_mem : (0 : ℤ) ∈ Q := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnot0 := hnot_bad 0 h0_mem
  dsimp only [badTwistedTotalEvent] at hnot0
  simp only [hn0, ↓reduceDIte] at hnot0
  have hcyc0 : ∀ j : Fin n, (sortedOpenGeometricGraph ω (ε n)).Adj j (ODE.cyclicPrev j) := by
    have hc := (not_or.mp (not_or.mp hnot0).1).2
    simp only [badSortedCyclicEvent, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hc
    exact hc.2
  have hconn_sorted : (sortedOpenGeometricGraph ω (ε n)).Connected :=
    connected_of_forall_adj_cyclicPrev' hcyc0
  rw [sortedOpenGeometricGraph_def] at hconn_sorted
  have hconn_unsorted : (openGeometricGraph ω (ε n)).Connected :=
    (openGeometricGraphSortedIso ω (ε n)).connected_iff.mp hconn_sorted
  refine ⟨n, ⟨hn0⟩, ω, hn8, ⟨hpos, hlt_pi.le⟩, hpair, hconn_unsorted, fun q hqQ ↦ ?_⟩
  have hstab := (good_implies_localMin_and_asymptoticallyStable (by omega) hpos (hq_n q hqQ)
    (hnot_bad q hqQ)).2
  obtain ⟨uStar, huStar⟩ := hasAsymptoticallyStableTwistedEq_iff.mp hstab
  refine ⟨uStar, huStar, fun hq_ne hu0 ↦ ?_⟩
  subst hu0
  have hsec0 : phaseToTorus (0 : EuclideanSpace ℝ (Fin n)) ∈ torusSector n q :=
    (isAsymptoticallyStableKuramotoEq_iff.mp huStar).2.1
  rw [phaseToTorus_zero, mem_torusSector_iff, torusIndex_const n 1] at hsec0
  exact hq_ne hsec0.2.symm

end Papers.arxiv_2402_06744

end
