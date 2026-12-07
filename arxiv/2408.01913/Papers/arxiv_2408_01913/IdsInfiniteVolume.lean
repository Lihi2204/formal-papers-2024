module

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2408_01913.IdsInterlacing
public import Papers.arxiv_2408_01913.IdsTraceAsymptotics

/-!
# Infinite-Volume Integrated Density of States and `(1/2 - μ)`-Hölder Continuity

This module defines the infinite-volume integrated density of states `integratedDensityOfStates`
(`\mathscr{N}(E)`, `\eqref{ids}`) and proves its existence, phase independence, and global
`(1/2 - μ)`-Hölder continuity (`HolderWith`) from the uniform finite-volume oscillation estimate
via the Weyl–Weierstrass sandwich bridge (`arXiv:2408.01913v2`).

## Main declarations

- `integratedDensityOfStates`, `integratedDensityOfStates_def`:
  infinite-volume IDS `lim_{N → ∞} \mathscr{N}_{\Lambda_N}(E; 0)`.
- `tendsto_finiteVolumeIDS_atTop`:
  uniform-in-`θ` convergence of `finiteVolumeIDS (latticeBoxFinset N) v ω φ ε θ E` to the
  `θ`-independent limit `integratedDensityOfStates v ω φ ε E`.
- `integratedDensityOfStates_holderWith`:
  boundedness in `[0, 1]`, monotonicity, local `|E₁ - E₂|^{1/2 - μ}` bound, and global
  `HolderWith` regularity of `integratedDensityOfStates`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 1.1.2 (`\eqref{ids}`,
Theorem `\ref{tids}`, lines 304–327) and Section 7.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Infinite-Volume IDS Existence, `θ`-Independence, and `(1/2 - μ)`-Hölder Continuity -/

section InfiniteVolumeIDS

/-- The infinite-volume integrated density of states `mathscr{N}(E)`, defined as the `N → ∞`
limit of the finite-volume IDS at phase `θ = 0` over `latticeBoxFinset N`. -/
def integratedDensityOfStates {d : ℕ} (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (E : ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε 0 E

theorem integratedDensityOfStates_def {d : ℕ} (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (E : ℝ) :
    integratedDensityOfStates (d := d) v ω φ ε E =
      limUnder atTop fun N : ℕ ↦ finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε 0 E := by
  rw [integratedDensityOfStates]

private noncomputable def rampLower (E η x : ℝ) : ℝ := max 0 (min 1 ((E - x) / η))

private noncomputable def rampUpper (E η x : ℝ) : ℝ := max 0 (min 1 ((E + η - x) / η))

private lemma rampLower_continuous (E η : ℝ) : Continuous (rampLower E η) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const η))

private lemma rampUpper_continuous (E η : ℝ) : Continuous (rampUpper E η) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const η))

private lemma rampLower_le_indicator {E η x : ℝ} (hη : 0 < η) :
    rampLower E η x ≤ if x ≤ E then (1 : ℝ) else 0 := by
  dsimp only [rampLower]
  split_ifs with hx
  · exact max_le zero_le_one (min_le_left _ _)
  · push Not at hx
    have hle0 : (E - x) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

private lemma indicator_le_rampUpper {E η x : ℝ} (hη : 0 < η) :
    (if x ≤ E then (1 : ℝ) else 0) ≤ rampUpper E η x := by
  dsimp only [rampUpper]
  split_ifs with hx
  · have h1 : 1 ≤ (E + η - x) / η := (one_le_div hη).2 (by linarith)
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · exact le_max_left _ _

private lemma rampUpper_sub_rampLower_le {E η x : ℝ} (hη : 0 < η) :
    rampUpper E η x - rampLower E η x ≤ if E - η < x ∧ x ≤ E + η then (1 : ℝ) else 0 := by
  have hL0 : 0 ≤ rampLower E η x := le_max_left _ _
  have hL1 : rampLower E η x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hU0 : 0 ≤ rampUpper E η x := le_max_left _ _
  have hU1 : rampUpper E η x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  split_ifs with hx
  · linarith
  · rw [not_and_or, not_lt, not_le] at hx
    rcases hx with hx_le | hx_gt
    · have h1 : 1 ≤ (E - x) / η := (one_le_div hη).2 (by linarith)
      have h2 : 1 ≤ (E + η - x) / η := (one_le_div hη).2 (by linarith)
      have hL : rampLower E η x = 1 := by
        dsimp only [rampLower]; rw [min_eq_left h1, max_eq_right zero_le_one]
      have hU : rampUpper E η x = 1 := by
        dsimp only [rampUpper]; rw [min_eq_left h2, max_eq_right zero_le_one]
      linarith
    · have h1 : (E - x) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      have h2 : (E + η - x) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      have hL : rampLower E η x = 0 := by
        dsimp only [rampLower]; rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
      have hU : rampUpper E η x = 0 := by
        dsimp only [rampUpper]; rw [min_eq_right (h2.trans zero_le_one), max_eq_left h2]
      linarith

/-- Existence and `θ`-independence of the infinite-volume IDS: under the Diophantine (`1 ≤ d`,
`0 < γ`), periodic-continuous potential, `ℓ¹`-hopping, self-adjointness, and uniform
finite-volume `(1/2 - μ)`-oscillation hypotheses, `finiteVolumeIDS (latticeBoxFinset N) v ω φ ε
θ E` converges as `N → ∞`, uniformly in `θ : ℝ`, to the `θ`-independent limit
`integratedDensityOfStates v ω φ ε E`. -/
theorem tendsto_finiteVolumeIDS_atTop {d : ℕ} (hd : 1 ≤ d) {τ γ μ η₀ : ℝ} (hγ : 0 < γ)
    (hμ_half : μ < 1 / 2) (hη₀ : 0 < η₀)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {v : ℂ → ℂ}
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0))
    {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤) {ε : ℂ}
    (hSA : ∀ θ : ℝ, IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ)))
    (hOsc : ∀ η ∈ Set.Ioo (0 : ℝ) η₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ E : ℝ,
      finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E + η) -
        finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E - η) ≤
        η ^ ((1 : ℝ) / 2 - μ)) (E : ℝ) :
    (∀ θ : ℝ, Tendsto (fun N : ℕ ↦ finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E)
      atTop (nhds (integratedDensityOfStates (d := d) v ω φ ε E))) ∧
    (∀ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ : ℝ,
      |finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E -
        integratedDensityOfStates (d := d) v ω φ ε E| < δ) := by
  have hUnifCauchy : ∀ δ > 0, ∃ N₀ : ℕ, ∀ N₁ ≥ N₀, ∀ N₂ ≥ N₀, ∀ θ₁ θ₂ : ℝ,
      |finiteVolumeIDS (latticeBoxFinset (d := d) N₁) v ω φ ε θ₁ E -
        finiteVolumeIDS (latticeBoxFinset (d := d) N₂) v ω φ ε θ₂ E| < δ := by
    intro δ hδ
    have hexp : 0 < 1 / 2 - μ := by linarith
    have htend_eta :
        Tendsto (fun η : ℝ ↦ η ^ (1 / 2 - μ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        have hcont_rpow := (Real.continuous_rpow_const (q := 1 / 2 - μ) hexp.le).tendsto 0
        rwa [Real.zero_rpow hexp.ne'] at hcont_rpow)
    have hlt_ev : {η : ℝ | η ^ (1 / 2 - μ) < δ / 3} ∈ nhdsWithin 0 (Set.Ioi 0) :=
      htend_eta (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
    rw [Metric.mem_nhdsWithin_iff] at hlt_ev
    obtain ⟨r, hr, hr_mem⟩ := hlt_ev
    let η : ℝ := min (η₀ / 2) (r / 2)
    have hη_pos : 0 < η := lt_min (half_pos hη₀) (half_pos hr)
    have hη_mem : η ∈ Set.Ioo (0 : ℝ) η₀ :=
      ⟨hη_pos, (min_le_left _ _).trans_lt (half_lt_self hη₀)⟩
    have hη_pow : η ^ (1 / 2 - μ) < δ / 3 := by
      apply hr_mem
      refine ⟨Metric.mem_ball.2 ?_, hη_pos⟩
      have hη_lt_r : η < r := (min_le_right (η₀ / 2) (r / 2)).trans_lt (half_lt_self hr)
      rwa [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    obtain ⟨N_osc, hN_osc⟩ := hOsc η hη_mem
    obtain ⟨N_low, hN_low⟩ := uniform_functional_trace_cauchy hd hγ hω hper hcont hφ hSA
      (rampLower_continuous E η) (by positivity : 0 < δ / 3)
    obtain ⟨N_upp, hN_upp⟩ := uniform_functional_trace_cauchy hd hγ hω hper hcont hφ hSA
      (rampUpper_continuous E η) (by positivity : 0 < δ / 3)
    refine ⟨max N_osc (max N_low N_upp), fun N₁ hN₁ N₂ hN₂ θ₁ θ₂ ↦ ?_⟩
    have hsandwich (N : ℕ) (hN : N_osc ≤ N) (θ : ℝ) :
        ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ i : latticeBoxFinset (d := d) N,
            rampLower E η ((isHermitian_toSubMatrix (hSA θ)
              (latticeBoxFinset (d := d) N)).eigenvalues i) ≤
          finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E ∧
        finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E ≤
          ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
            ∑ i : latticeBoxFinset (d := d) N,
              rampUpper E η ((isHermitian_toSubMatrix (hSA θ)
                (latticeBoxFinset (d := d) N)).eigenvalues i) ∧
        ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
          ∑ i : latticeBoxFinset (d := d) N,
            rampUpper E η ((isHermitian_toSubMatrix (hSA θ)
              (latticeBoxFinset (d := d) N)).eigenvalues i) -
          ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
            ∑ i : latticeBoxFinset (d := d) N,
              rampLower E η ((isHermitian_toSubMatrix (hSA θ)
                (latticeBoxFinset (d := d) N)).eigenvalues i) ≤
          η ^ ((1 : ℝ) / 2 - μ) := by
      have hΛne : (latticeBoxFinset (d := d) N).Nonempty := by
        rw [← Finset.card_pos, card_latticeBoxFinset]; positivity
      have hcard_pos : (0 : ℝ) < ((latticeBoxFinset (d := d) N).card : ℝ) := by
        rw [card_latticeBoxFinset]; positivity
      let hHN := isHermitian_toSubMatrix (hSA θ) (latticeBoxFinset (d := d) N)
      have hIDS_sum (E' : ℝ) :
          finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E' =
            ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
              ∑ i : latticeBoxFinset (d := d) N,
                if hHN.eigenvalues i ≤ E' then (1 : ℝ) else 0 := by
        rw [finiteVolumeIDS_eq_of_isSelfAdjoint hΛne (hSA θ) E', eigenvalueCountLe_def,
          div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      refine ⟨?_, ?_, ?_⟩
      · rw [hIDS_sum E]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.2 hcard_pos.le)
        exact rampLower_le_indicator hη_pos
      · rw [hIDS_sum E]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (inv_nonneg.2 hcard_pos.le)
        exact indicator_le_rampUpper hη_pos
      · have hdiff_le :
            ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
              ∑ i : latticeBoxFinset (d := d) N, rampUpper E η (hHN.eigenvalues i) -
            ((latticeBoxFinset (d := d) N).card : ℝ)⁻¹ *
              ∑ i : latticeBoxFinset (d := d) N, rampLower E η (hHN.eigenvalues i) ≤
            finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E + η) -
              finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E - η) := by
          rw [hIDS_sum (E + η), hIDS_sum (E - η), ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
            ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.2 hcard_pos.le)
          have h1 :=
            rampUpper_sub_rampLower_le (E := E) (η := η) (x := hHN.eigenvalues i) hη_pos
          have h2 :
              (if E - η < hHN.eigenvalues i ∧ hHN.eigenvalues i ≤ E + η then (1 : ℝ) else 0) =
                (if hHN.eigenvalues i ≤ E + η then (1 : ℝ) else 0) -
                  (if hHN.eigenvalues i ≤ E - η then (1 : ℝ) else 0) := by
            by_cases hhi : hHN.eigenvalues i ≤ E + η <;>
              by_cases hlo : hHN.eigenvalues i ≤ E - η
            · have hnot : ¬(E - η < hHN.eigenvalues i ∧ hHN.eigenvalues i ≤ E + η) := by
                intro h; linarith [h.1]
              rw [ite_eq_right hnot, ite_eq_left hhi, ite_eq_left hlo, sub_self]
            · have hboth : E - η < hHN.eigenvalues i ∧ hHN.eigenvalues i ≤ E + η :=
                ⟨lt_of_not_ge hlo, hhi⟩
              rw [ite_eq_left hboth, ite_eq_left hhi, ite_eq_right hlo, sub_zero]
            · have hnot : ¬(E - η < hHN.eigenvalues i ∧ hHN.eigenvalues i ≤ E + η) := by
                intro h; exact hhi h.2
              rw [ite_eq_right hnot, ite_eq_right hhi, ite_eq_left hlo]; linarith
            · have hnot : ¬(E - η < hHN.eigenvalues i ∧ hHN.eigenvalues i ≤ E + η) := by
                intro h; exact hhi h.2
              rw [ite_eq_right hnot, ite_eq_right hhi, ite_eq_right hlo, sub_zero]
          exact h1.trans_eq h2
        exact hdiff_le.trans (hN_osc N hN θ E)
    obtain ⟨hL1, hU1, hD1⟩ := hsandwich N₁ (le_trans (le_max_left _ _) hN₁) θ₁
    obtain ⟨hL2, hU2, hD2⟩ := hsandwich N₂ (le_trans (le_max_left _ _) hN₂) θ₂
    have hlow := hN_low N₁ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN₁)
      N₂ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN₂) θ₁ θ₂
    have hupp := hN_upp N₁ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN₁)
      N₂ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN₂) θ₁ θ₂
    rw [abs_lt] at hlow hupp ⊢
    constructor <;> linarith
  have hCauchy0 :
      CauchySeq fun N : ℕ ↦ finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε 0 E := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := hUnifCauchy δ hδ
    exact ⟨N₀, fun N₁ hN₁ N₂ hN₂ ↦ by simpa [Real.dist_eq] using hN₀ N₁ hN₁ N₂ hN₂ 0 0⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy0
  have hL_eq : integratedDensityOfStates (d := d) v ω φ ε E = L := by
    rw [integratedDensityOfStates_def]
    exact hL.limUnder_eq
  rw [hL_eq]
  have hUnif : ∀ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ : ℝ,
      |finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E - L| < δ := by
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := hUnifCauchy (δ / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hL (δ / 2) (by positivity)
    let N₀ := max N₁ N₂
    refine ⟨N₀, fun N hN θ ↦ ?_⟩
    have h1 := hN₁ N (le_trans (le_max_left _ _) hN) N₀ (le_max_left _ _) θ 0
    have h2 : |finiteVolumeIDS (latticeBoxFinset (d := d) N₀) v ω φ ε 0 E - L| < δ / 2 := by
      simpa [Real.dist_eq] using hN₂ N₀ (le_max_right _ _)
    calc |finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E - L|
        ≤ |finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E -
            finiteVolumeIDS (latticeBoxFinset (d := d) N₀) v ω φ ε 0 E| +
          |finiteVolumeIDS (latticeBoxFinset (d := d) N₀) v ω φ ε 0 E - L| := abs_sub_le _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  refine ⟨fun θ ↦ ?_, hUnif⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := hUnif δ hδ
  exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN θ⟩

/-- Global `(1/2 - μ)`-Hölder continuity of the infinite-volume IDS: under the assumptions of
`tendsto_finiteVolumeIDS_atTop`, `integratedDensityOfStates v ω φ ε` is monotone, bounded in
`[0, 1]`, and `HolderWith C ⟨1 / 2 - μ, ...⟩` with explicit constant
`C := max 1 (η₀ ^ -(1 / 2 - μ))`, and satisfies
`|mathscr{N}(E₁) - mathscr{N}(E₂)| ≤ |E₁ - E₂| ^ (1/2 - μ)` whenever `|E₁ - E₂| < 2 * η₀`. -/
theorem integratedDensityOfStates_holderWith {d : ℕ} (hd : 1 ≤ d) {τ γ μ η₀ : ℝ} (hγ : 0 < γ)
    (hμ_half : μ < 1 / 2) (hη₀ : 0 < η₀)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {v : ℂ → ℂ}
    (hper : ∀ z : ℂ, v (z + 1) = v z) (hcont : ContinuousOn v (complexStrip 0))
    {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤) {ε : ℂ}
    (hSA : ∀ θ : ℝ, IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ)))
    (hOsc : ∀ η ∈ Set.Ioo (0 : ℝ) η₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ E : ℝ,
      finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E + η) -
        finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E - η) ≤
        η ^ ((1 : ℝ) / 2 - μ)) :
    (∀ E : ℝ, 0 ≤ integratedDensityOfStates (d := d) v ω φ ε E ∧
      integratedDensityOfStates (d := d) v ω φ ε E ≤ 1) ∧
    Monotone (integratedDensityOfStates (d := d) v ω φ ε) ∧
    (∀ E₁ E₂ : ℝ, |E₁ - E₂| < 2 * η₀ →
      |integratedDensityOfStates (d := d) v ω φ ε E₁ -
        integratedDensityOfStates (d := d) v ω φ ε E₂| ≤
        |E₁ - E₂| ^ ((1 : ℝ) / 2 - μ)) ∧
    HolderWith (⟨max 1 (η₀ ^ (-((1 : ℝ) / 2 - μ))), by positivity⟩ : ℝ≥0)
      (⟨(1 : ℝ) / 2 - μ, by linarith⟩ : ℝ≥0)
      (integratedDensityOfStates (d := d) v ω φ ε) := by
  have htend (E : ℝ) := (tendsto_finiteVolumeIDS_atTop hd hγ hμ_half hη₀ hω hper hcont hφ hSA
    hOsc E).1 0
  have hbd (E : ℝ) : 0 ≤ integratedDensityOfStates (d := d) v ω φ ε E ∧
      integratedDensityOfStates (d := d) v ω φ ε E ≤ 1 :=
    ⟨ge_of_tendsto (htend E)
        (Eventually.of_forall fun N ↦ finiteVolumeIDS_nonneg _ v ω φ ε 0 E),
      le_of_tendsto (htend E)
        (Eventually.of_forall fun N ↦ finiteVolumeIDS_le_one _ v ω φ ε 0 E)⟩
  have hmono : Monotone (integratedDensityOfStates (d := d) v ω φ ε) := fun E₁ E₂ hE ↦
    le_of_tendsto_of_tendsto (htend E₁) (htend E₂)
      (Eventually.of_forall fun N ↦ finiteVolumeIDS_mono _ _ _ _ _ _ hE)
  have hlocal : ∀ E₁ E₂ : ℝ, |E₁ - E₂| < 2 * η₀ →
      |integratedDensityOfStates (d := d) v ω φ ε E₁ -
        integratedDensityOfStates (d := d) v ω φ ε E₂| ≤
        |E₁ - E₂| ^ ((1 : ℝ) / 2 - μ) := by
    intro E₁ E₂ hdist
    rcases eq_or_ne E₁ E₂ with rfl | hne
    · simp only [sub_self, abs_zero]
      exact Real.rpow_nonneg le_rfl _
    have hE_pos : 0 < |E₁ - E₂| := abs_pos.2 (sub_ne_zero.2 hne)
    let η : ℝ := |E₁ - E₂| / 2
    have hη_lt : η < η₀ := by
      dsimp only [η]; linarith
    have hη_mem : η ∈ Set.Ioo (0 : ℝ) η₀ := ⟨by positivity, hη_lt⟩
    obtain ⟨N₀, hN₀⟩ := hOsc η hη_mem
    let E_mid : ℝ := (E₁ + E₂) / 2
    have hle_diff :
        integratedDensityOfStates (d := d) v ω φ ε (E_mid + η) -
          integratedDensityOfStates (d := d) v ω φ ε (E_mid - η) ≤ η ^ ((1 : ℝ) / 2 - μ) := by
      refine le_of_tendsto ((htend (E_mid + η)).sub (htend (E_mid - η))) ?_
      rw [eventually_atTop]
      exact ⟨N₀, fun N hN ↦ hN₀ N hN 0 E_mid⟩
    have hpow_le : η ^ ((1 : ℝ) / 2 - μ) ≤ |E₁ - E₂| ^ ((1 : ℝ) / 2 - μ) :=
      Real.rpow_le_rpow (by positivity) (by dsimp only [η]; linarith) (by linarith)
    rcases le_total E₁ E₂ with h12 | h21
    · have hleft : E_mid - η = E₁ := by
        dsimp only [E_mid, η]; rw [abs_of_nonpos (sub_nonpos.2 h12)]; ring
      have hright : E_mid + η = E₂ := by
        dsimp only [E_mid, η]; rw [abs_of_nonpos (sub_nonpos.2 h12)]; ring
      rw [hleft, hright] at hle_diff
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono h12))]
      exact hle_diff.trans hpow_le
    · have hleft : E_mid - η = E₂ := by
        dsimp only [E_mid, η]; rw [abs_of_nonneg (sub_nonneg.2 h21)]; ring
      have hright : E_mid + η = E₁ := by
        dsimp only [E_mid, η]; rw [abs_of_nonneg (sub_nonneg.2 h21)]; ring
      rw [hleft, hright] at hle_diff
      rw [abs_of_nonneg (sub_nonneg.2 (hmono h21))]
      exact hle_diff.trans hpow_le
  refine ⟨hbd, hmono, hlocal, fun E₁ E₂ ↦ ?_⟩
  let Cnn : ℝ≥0 := ⟨max 1 (η₀ ^ (-((1 : ℝ) / 2 - μ))), by positivity⟩
  let rnn : ℝ≥0 := ⟨(1 : ℝ) / 2 - μ, by linarith⟩
  change edist (integratedDensityOfStates (d := d) v ω φ ε E₁)
      (integratedDensityOfStates (d := d) v ω φ ε E₂) ≤
    (Cnn : ℝ≥0∞) * edist E₁ E₂ ^ (rnn : ℝ)
  rw [edist_dist, edist_dist]
  have hpow_coe : ENNReal.ofReal (dist E₁ E₂) ^ (rnn : ℝ) =
      ENNReal.ofReal (dist E₁ E₂ ^ (rnn : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg rnn)]
  rw [hpow_coe, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg Cnn)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Real.dist_eq]
  by_cases hlt : |E₁ - E₂| < η₀
  · have h1 : |integratedDensityOfStates (d := d) v ω φ ε E₁ -
        integratedDensityOfStates (d := d) v ω φ ε E₂| ≤ |E₁ - E₂| ^ ((1 : ℝ) / 2 - μ) :=
      hlocal E₁ E₂ (by linarith)
    exact h1.trans <| le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (le_max_left _ _)
  · push Not at hlt
    have hdiff1 : |integratedDensityOfStates (d := d) v ω φ ε E₁ -
        integratedDensityOfStates (d := d) v ω φ ε E₂| ≤ 1 := by
      have ⟨ha1, hb1⟩ := hbd E₁
      have ⟨ha2, hb2⟩ := hbd E₂
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hpow_ge : η₀ ^ ((1 : ℝ) / 2 - μ) ≤ |E₁ - E₂| ^ ((1 : ℝ) / 2 - μ) :=
      Real.rpow_le_rpow hη₀.le hlt (by linarith)
    have h1_le : 1 ≤ η₀ ^ (-((1 : ℝ) / 2 - μ)) * |E₁ - E₂| ^ ((1 : ℝ) / 2 - μ) := by
      calc (1 : ℝ) = η₀ ^ (-((1 : ℝ) / 2 - μ)) * η₀ ^ ((1 : ℝ) / 2 - μ) := by
            rw [← Real.rpow_add hη₀, neg_add_cancel, Real.rpow_zero]
        _ ≤ η₀ ^ (-((1 : ℝ) / 2 - μ)) * |E₁ - E₂| ^ ((1 : ℝ) / 2 - μ) :=
            mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg hη₀.le _)
    exact hdiff1.trans (h1_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (abs_nonneg _) _)))

end InfiniteVolumeIDS

end Papers.arxiv_2408_01913
