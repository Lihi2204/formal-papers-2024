module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Gołębiowski, "Remetrizing
   dynamical systems to control distances of points in time", arXiv:2412.03711,
   https://arxiv.org/abs/2412.03711. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03711.LipschitzEquicontinuity

/-!
# Main Remetrization Theorem for Moduli of Continuity and Quasiconcave Liminf Characterization

Four-way equivalence characterizing sequences of moduli of continuity `(ω_n)_{n ≥ 1}` for which
every finitely equicontinuous family `𝓕 ⊆ X^X` on any metrizable space `X` admits a compatible
metric making `𝓕^n` admit `ω_n` for all `n > 0`, together with quasiconcavity of pointwise `liminf`
and the characterization via non-membership of `liminf_{n → ∞} ω_n` in the class of moduli of
continuity, for Krzysztof Gołębiowski, *Remetrizing dynamical systems to control distances of
points in time* (`arXiv:2412.03711`, 2025-03-19), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03711.ModulusOfContinuity.IsSimple.tendsto_derivAtZero_top_iff_toReal`:
  for simple moduli of continuity, `(φ n).derivAtZero → ⊤` iff `(φ n).derivAtZero.toReal → +∞`.
* `Papers.arxiv_2412_03711.tfae_admitsModulus_tentMap_simpleModulus_liminf`:
  universe-polymorphic four-way `List.TFAE` characterizing universal remetrizability for `(ω_n)`.
* `Papers.arxiv_2412_03711.exists_compatible_familyAdmitsModulus_of_liminf`:
  direct remetrization theorem deducing `(i)` from `(iv)` on any metrizable space `X`.
* `Papers.arxiv_2412_03711.exists_compatible_tentMapIcc_admitsModulus_iff`:
  characterization of sequences `(ω_n)` admitted by iterates of the tent map on `[0, 1]`.
* `Papers.arxiv_2412_03711.isQuasiconcave_toNNReal_liminf_of_ne_top`:
  pointwise `liminf` of quasiconcave functions (when finite) is quasiconcave.
* `Papers.arxiv_2412_03711.exists_lt_liminf_iff_not_exists_modulusOfContinuity`:
  uniform positive lower bound on `liminf_{n → ∞} ω_n` on `(0, +∞)` iff it is not a modulus.

## Source correspondence

* `\label{glowne_twierdzenie}` (`main.tex`, lines 182–260):
  `ModulusOfContinuity.IsSimple.tendsto_derivAtZero_top_iff_toReal`,
  `tfae_admitsModulus_tentMap_simpleModulus_liminf`,
  `exists_compatible_familyAdmitsModulus_of_liminf`,
  `exists_compatible_tentMapIcc_admitsModulus_iff`.
* Quasiconcave `liminf` remark (`main.tex`, lines 266–268):
  `isQuasiconcave_toNNReal_liminf_of_ne_top`,
  `exists_lt_liminf_iff_not_exists_modulusOfContinuity`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_03711

open Filter Set Topology
open scoped NNReal ENNReal

/-! ### Real-limit characterization of derivatives at zero for simple moduli -/

/-- For a sequence `φ` of moduli of continuity that are simple for all `n > 0`, convergence
`(φ n).derivAtZero → ⊤` in `ℝ≥0∞` is equivalent to `(φ n).derivAtZero.toReal → +∞` in `ℝ`. -/
theorem ModulusOfContinuity.IsSimple.tendsto_derivAtZero_top_iff_toReal
    {φ : ℕ → ModulusOfContinuity} (hφ : ∀ n > 0, (φ n).IsSimple) :
    Tendsto (fun n ↦ (φ n).derivAtZero) atTop (𝓝 ⊤) ↔
      Tendsto (fun n ↦ (φ n).derivAtZero.toReal) atTop atTop := by
  constructor
  · intro htop
    rw [tendsto_atTop]
    intro B
    let B₀ : ℝ≥0 := Real.toNNReal B
    filter_upwards [htop.eventually (Ioi_mem_nhds (ENNReal.coe_lt_top (r := B₀))),
      eventually_gt_atTop 0] with n hn_gt hn_pos
    have hle : (B₀ : ℝ) ≤ (φ n).derivAtZero.toReal := by
      simpa using ENNReal.toReal_mono (hφ n hn_pos).derivAtZero_ne_top hn_gt.le
    exact (Real.le_coe_toNNReal B).trans hle
  · intro hreal
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun _ hb ↦ False.elim (not_top_lt hb)⟩
    lift a to ℝ≥0 using ha.ne
    filter_upwards [(tendsto_atTop.mp hreal) ((a : ℝ) + 1), eventually_gt_atTop 0]
      with n hn_ge hn_pos
    have hlt_real : (a : ℝ) < (φ n).derivAtZero.toReal := by linarith
    have hpos_real : 0 < (φ n).derivAtZero.toReal := (NNReal.coe_nonneg a).trans_lt hlt_real
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal (hφ n hn_pos).derivAtZero_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_real).mpr hlt_real

/-! ### Cycle steps for the main remetrization theorem -/

private lemma continuous_tentMapIcc : Continuous Dynamics.tentMapIcc :=
  continuous_induced_rng.mpr (Dynamics.lipschitzWith_tentMap.continuous.comp continuous_subtype_val)

private lemma equicontinuous_singleton_of_continuous {X : Type*} [TopologicalSpace X]
    {d : MetricSpace X} (hd : IsCompatibleMetric d) {g : X → X} (hg : Continuous g) :
    @Set.Equicontinuous X X ‹TopologicalSpace X› d.toUniformSpace {g} := by
  rw [equicontinuous_iff_ediam d {g}]
  intro x ε hε
  have hopen_ball : IsOpen {z : X | d.dist z (g x) < ε / 2} := (hd.isOpen_iff _).mpr
    fun z (hz : d.dist z (g x) < ε / 2) ↦ ⟨ε / 2 - d.dist z (g x), sub_pos.mpr hz, fun y hy ↦ by
      change d.dist y (g x) < ε / 2
      linarith [@dist_triangle X d.toPseudoMetricSpace y z (g x)]⟩
  let U : Set X := g ⁻¹' {z : X | d.dist z (g x) < ε / 2}
  have hxU : x ∈ U := by
    change d.dist (g x) (g x) < ε / 2; rw [@dist_self X d.toPseudoMetricSpace]; exact half_pos hε
  refine ⟨U, (hg.isOpen_preimage _ hopen_ball).mem_nhds hxU, fun f hf ↦ ?_⟩
  rw [mem_singleton_iff] at hf; subst hf
  refine @Metric.ediam_le X (f '' U) d.toUniformSpace.toTopologicalSpace
    d.toPseudoEMetricSpace.toWeakPseudoEMetricSpace _ ?_
  rintro _ ⟨a, ha : d.dist (f a) (f x) < ε / 2, rfl⟩ _ ⟨b, hb : d.dist (f b) (f x) < ε / 2, rfl⟩
  rw [@edist_dist X d.toPseudoMetricSpace]
  exact ENNReal.ofReal_le_ofReal
    (by linarith [@dist_triangle_right X d.toPseudoMetricSpace (f a) (f b) (f x)])

/-- Step `(ii) ⇒ (iv)`: dyadic preimages `1 / 2^(n - 1)` and `1 / 2^n` force a uniform positive
lower bound on `liminf_{n → ∞} ω_n(t)`, while non-`1`-Lipschitzness of `T^[n]` forces
`1 < (ω n).derivAtZero`. -/
private lemma main_step_two_imp_four {ω : ℕ → ModulusOfContinuity}
    (h2 : ∃ d : MetricSpace (Set.Icc (0 : ℝ) 1), IsCompatibleMetric d ∧
      ∀ n > 0, AdmitsModulus d d (Dynamics.tentMapIcc^[n]) (ω n)) :
    (∃ c : ℝ≥0, 0 < c ∧
        ∀ t : ℝ≥0, 0 < t →
          (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop) ∧
      ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero := by
  rcases h2 with ⟨d, hd, hadm⟩
  refine ⟨?_, fun n hn ↦ ?_⟩
  · let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    have hdyadic_mem : ∀ k : ℕ, (1 / (2 : ℝ) ^ k) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩
    let u : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨1 / (2 : ℝ) ^ (n - 1), hdyadic_mem (n - 1)⟩
    let v : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨1 / (2 : ℝ) ^ n, hdyadic_mem n⟩
    let t_seq : ℕ → ℝ≥0 := fun n ↦ @nndist _ d.toNNDist (u n) (v n)
    let D : ℝ≥0 := @nndist _ d.toNNDist p₀ p₁
    have hD_pos : 0 < D := NNReal.coe_pos.mp <|
      (@dist_pos _ d p₀ p₁).mpr fun h ↦ zero_ne_one (congrArg Subtype.val h)
    have hD_le : ∀ n > 0, D ≤ ω n (t_seq n) := fun n hn ↦ by
      have hv_iter : Dynamics.tentMapIcc^[n] (v n) = p₁ := Subtype.ext <| by
        rw [Dynamics.coe_tentMapIcc_iterate]
        change Dynamics.tentMap^[n] (1 / (2 : ℝ) ^ n) = 1
        rw [show (1 : ℝ) / (2 : ℝ) ^ n = (((0 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ n by ring,
          Dynamics.tentMap_iterate_dyadic hn (by positivity) (Set.right_mem_Icc.mpr zero_le_one)]
        simp
      have hu_iter : Dynamics.tentMapIcc^[n] (u n) = p₀ := Subtype.ext <| by
        rw [Dynamics.coe_tentMapIcc_iterate]
        change Dynamics.tentMap^[n] (1 / (2 : ℝ) ^ (n - 1)) = 0
        have hpow_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        have harg : (1 : ℝ) / (2 : ℝ) ^ (n - 1) = (((1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ n := by
          rw [hpow_eq, Nat.cast_one]; field_simp; ring
        have h1_lt : 1 < 2 ^ n :=
          (by norm_num : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right two_pos hn)
        rw [harg, Dynamics.tentMap_iterate_dyadic hn h1_lt (Set.right_mem_Icc.mpr zero_le_one)]
        simp
      have hstep := admitsModulus_iff.mp (hadm n hn) (u n) (v n)
      rwa [hu_iter, hv_iter] at hstep
    have hpow_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [one_div_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hu_tendsto : Tendsto u atTop (𝓝 p₀) :=
      tendsto_subtype_rng.mpr (hpow_zero.comp (tendsto_sub_atTop_nat 1))
    have hv_tendsto : Tendsto v atTop (𝓝 p₀) := tendsto_subtype_rng.mpr hpow_zero
    have ht_zero : Tendsto t_seq atTop (𝓝 0) := NNReal.tendsto_coe.mp <| by
      have hsum : Tendsto (fun n ↦ d.dist (u n) p₀ + d.dist (v n) p₀) atTop (𝓝 0) := by
        simpa using (hd.tendsto_nhds_iff.mp hu_tendsto).add (hd.tendsto_nhds_iff.mp hv_tendsto)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun n ↦ (t_seq n).coe_nonneg)
        fun n ↦ @dist_triangle_right _ d.toPseudoMetricSpace (u n) (v n) p₀
    refine ⟨D / 2, half_pos hD_pos, fun t ht ↦ ?_⟩
    have hev : ∀ᶠ n in atTop, (D : ℝ≥0∞) ≤ ((ω n t : ℝ≥0) : ℝ≥0∞) := by
      filter_upwards [ht_zero.eventually (Iio_mem_nhds ht), eventually_gt_atTop 0] with n htn hn
      exact ENNReal.coe_le_coe.mpr ((hD_le n hn).trans ((ω n).monotone htn.le))
    exact (ENNReal.coe_lt_coe.mpr (NNReal.half_lt_self hD_pos.ne')).trans_le
      (Filter.le_liminf_of_le (h := hev))
  · by_contra hle_not
    have hω_le : ω n ≤ ModulusOfContinuity.linearModulus 1 :=
      ModulusOfContinuity.le_iff.mpr fun t ↦ by
        rw [ModulusOfContinuity.linearModulus_apply, one_mul, ← ENNReal.coe_le_coe]
        exact ((ω n).coe_apply_le_derivAtZero_mul t).trans
          ((mul_le_mul_of_nonneg_right (not_lt.mp hle_not) bot_le).trans_eq (one_mul _))
    exact not_lipschitzWith_one_tentMapIcc_iterate hn d hd
      ((admitsModulus_linearModulus_iff_lipschitzWith d d _ 1).mp ((hadm n hn).mono hω_le))

/-- Step `(iv) ⇒ (iii)`: construct simple moduli of continuity `φ_n ≤ ω_n` on blocks
`N_m ≤ n < N_{m+1}` using `min(ω_n(c / m) · (m / c) · t, c)`, and handle `1 ≤ n < N_1` via
`1 < (ω n).derivAtZero`. -/
private lemma main_step_four_imp_three {ω : ℕ → ModulusOfContinuity}
    (h4 : (∃ c : ℝ≥0, 0 < c ∧
        ∀ t : ℝ≥0, 0 < t →
          (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop) ∧
      ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero) :
    ∃ φ : ℕ → ModulusOfContinuity,
      (∀ n > 0, (φ n).IsSimple) ∧
      (∀ n > 0, (1 : ℝ≥0∞) < (φ n).derivAtZero) ∧
      Tendsto (fun n ↦ (φ n).derivAtZero) atTop (𝓝 ⊤) ∧
      (∃ c : ℝ≥0, 0 < c ∧ ∀ n > 0, (c : ℝ≥0∞) < (φ n).supVal) ∧
      (∀ n > 0, φ n ≤ ω n) := by
  rcases h4 with ⟨⟨c, hc, hlim⟩, hderiv⟩
  have hex : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, c < ω n (c / (k + 1 : ℝ≥0)) := fun k ↦ by
    have hlt := hlim (c / (k + 1 : ℝ≥0)) (div_pos hc (by positivity))
    rcases eventually_atTop.mp
      (eventually_lt_of_lt_liminf hlt ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩) with ⟨M, hM⟩
    exact ⟨M, fun n hn ↦ ENNReal.coe_lt_coe.mp (hM n hn)⟩
  let idx : ℕ → ℕ := Nat.rec (max 1 (hex 0).choose)
    (fun k prev ↦ max (prev + 1) (hex (k + 1)).choose)
  have hidx_zero_pos : 0 < idx 0 := zero_lt_one.trans_le (le_max_left _ _)
  have hidx_strictMono : StrictMono idx :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left (idx k + 1) _)
  have hidx_spec : ∀ k n : ℕ, idx k ≤ n → c < ω n (c / (k + 1 : ℝ≥0)) := fun k n hle ↦ by
    cases k with
    | zero => exact (hex 0).choose_spec n ((le_max_right 1 _).trans hle)
    | succ k => exact (hex (k + 1)).choose_spec n ((le_max_right (idx k + 1) _).trans hle)
  let s : ℕ → Finset ℕ := fun n ↦
    @Finset.filter ℕ (idx · ≤ n) (fun k ↦ (idx k).decLe n) (Finset.range (n + 1))
  let lvl : ℕ → ℕ := fun n ↦ (s n).sup id
  have hlvl_iff : ∀ {n : ℕ}, idx 0 ≤ n → ∀ k : ℕ, idx k ≤ n ↔ k ≤ lvl n := fun {n} hn0 k ↦ by
    have h0s : 0 ∈ s n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn0⟩
    obtain ⟨k₀, hk₀s, hsup⟩ := Finset.exists_mem_eq_sup (s n) ⟨0, h0s⟩ id
    have hidx_lvl : idx (lvl n) ≤ n := by
      change idx ((s n).sup id) ≤ n; rw [hsup]; exact (Finset.mem_filter.mp hk₀s).2
    exact ⟨fun hle ↦ Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((hidx_strictMono.id_le k).trans hle)), hle⟩),
      fun hle ↦ (hidx_strictMono.monotone hle).trans hidx_lvl⟩
  have hex_init : ∀ n > 0, ∃ t₀ : ℝ≥0, 0 < t₀ ∧ 1 < ω n t₀ / t₀ := fun n hn ↦ by
    rcases lt_iSup_iff.mp ((ModulusOfContinuity.derivAtZero_def (ω n)).symm ▸ hderiv n hn) with
      ⟨⟨t₀, ht₀⟩, h1lt⟩
    exact ⟨t₀, ht₀, ENNReal.coe_lt_coe.mp h1lt⟩
  let tInit : ℕ → ℝ≥0 := fun n ↦ if hn : 0 < n then (hex_init n hn).choose else 1
  have htInit_eq : ∀ {n : ℕ} (hn : 0 < n), tInit n = (hex_init n hn).choose :=
    fun hn ↦ by simp [tInit, hn]
  have htInit_pos : ∀ {n : ℕ}, 0 < n → 0 < tInit n :=
    fun hn ↦ htInit_eq hn ▸ (hex_init _ hn).choose_spec.1
  have htInit_gt : ∀ {n : ℕ}, 0 < n → 1 < ω n (tInit n) / tInit n :=
    fun hn ↦ htInit_eq hn ▸ (hex_init _ hn).choose_spec.2
  have hωInit_pos : ∀ {n : ℕ}, 0 < n → 0 < ω n (tInit n) := fun hn ↦ by
    have h1 := (lt_div_iff₀ (htInit_pos hn)).mp (htInit_gt hn)
    rw [one_mul] at h1; exact (htInit_pos hn).trans h1
  let φInit : ℕ → ModulusOfContinuity := fun n ↦
    ModulusOfContinuity.simpleModulus (ω n (tInit n) / tInit n) ((ω n (tInit n) : ℝ≥0) : ℝ≥0∞)
  let αTail : ℕ → ℝ≥0 := fun n ↦ ω n (c / (lvl n + 1 : ℝ≥0)) * ((lvl n + 1 : ℝ≥0) / c)
  let φTail : ℕ → ModulusOfContinuity := fun n ↦
    ModulusOfContinuity.simpleModulus (αTail n) (c : ℝ≥0∞)
  let φ : ℕ → ModulusOfContinuity := fun n : ℕ ↦
    @ite _ (n = 0) (Nat.decEq n 0) 0
      (@ite _ (n < idx 0) (Nat.decLt n (idx 0)) (φInit n) (φTail n))
  have hφ_lt : ∀ {n : ℕ}, 0 < n → n < idx 0 → φ n = φInit n := fun hn hlt ↦ by
    simp [φ, hn.ne', hlt]
  have hφ_ge : ∀ {n : ℕ}, 0 < n → idx 0 ≤ n → φ n = φTail n := fun hn hge ↦ by
    simp [φ, hn.ne', not_lt.mpr hge]
  have hαTail_gt : ∀ {n : ℕ}, idx 0 ≤ n → (lvl n + 1 : ℝ≥0) < αTail n := fun {n} hn0 ↦ by
    have hc_lt := hidx_spec (lvl n) n ((hlvl_iff hn0 (lvl n)).mpr le_rfl)
    calc
      (lvl n + 1 : ℝ≥0) = c * ((lvl n + 1 : ℝ≥0) / c) := (mul_div_cancel₀ _ hc.ne').symm
      _ < ω n (c / (lvl n + 1 : ℝ≥0)) * ((lvl n + 1 : ℝ≥0) / c) :=
        mul_lt_mul_of_pos_right hc_lt (div_pos (by positivity) hc)
  have hφ_simple : ∀ n > 0, (φ n).IsSimple := fun n hn ↦ by
    rcases lt_or_ge n (idx 0) with hlt | hn0
    · rw [hφ_lt hn hlt]; exact ModulusOfContinuity.isSimple_simpleModulus _ _
    · rw [hφ_ge hn hn0]; exact ModulusOfContinuity.isSimple_simpleModulus _ _
  refine ⟨φ, hφ_simple, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases lt_or_ge n (idx 0) with hlt | hn0
    · rw [hφ_lt hn hlt, ModulusOfContinuity.derivAtZero_simpleModulus_of_pos _
        (ENNReal.coe_pos.mpr (hωInit_pos hn))]
      exact ENNReal.coe_lt_coe.mpr (htInit_gt hn)
    · rw [hφ_ge hn hn0, ModulusOfContinuity.derivAtZero_simpleModulus_of_pos _
        (ENNReal.coe_pos.mpr hc)]
      exact ENNReal.coe_lt_coe.mpr ((le_add_of_nonneg_left bot_le).trans_lt (hαTail_gt hn0))
  · rw [ModulusOfContinuity.IsSimple.tendsto_derivAtZero_top_iff_toReal hφ_simple, tendsto_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt B
    refine eventually_atTop.mpr ⟨idx K, fun n hnK ↦ ?_⟩
    have hn0 : idx 0 ≤ n := (hidx_strictMono.monotone (Nat.zero_le K)).trans hnK
    rw [hφ_ge (hidx_zero_pos.trans_le hn0) hn0,
      ModulusOfContinuity.derivAtZero_simpleModulus_of_pos _ (ENNReal.coe_pos.mpr hc),
      ENNReal.coe_toReal]
    have hle_nn : (K + 1 : ℝ≥0) ≤ (lvl n + 1 : ℝ≥0) := by
      exact_mod_cast Nat.add_le_add_right ((hlvl_iff hn0 K).mp hnK) 1
    have hlt_real : (K : ℝ) + 1 < (αTail n : ℝ) := by
      exact_mod_cast hle_nn.trans_lt (hαTail_gt hn0)
    linarith
  · let bSup : ℕ → ℝ≥0 := fun k : ℕ ↦
      @ite _ (k = 0) (Nat.decEq k 0) c
        (@ite _ (k < idx 0) (Nat.decLt k (idx 0)) (ω k (tInit k)) c)
    have hbSup_pos : ∀ k : ℕ, 0 < bSup k := fun k ↦ by
      rcases eq_zero_or_pos k with rfl | hk
      · simp [bSup, hc]
      · rcases lt_or_ge k (idx 0) with hlt | hge
        · simp [bSup, hk.ne', hlt, hωInit_pos hk]
        · simp [bSup, hk.ne', not_lt.mpr hge, hc]
    have h0mem : 0 ∈ Finset.range (idx 0) := Finset.mem_range.mpr hidx_zero_pos
    let m₀ : ℝ≥0 := (Finset.range (idx 0)).inf' ⟨0, h0mem⟩ bSup
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff ⟨0, h0mem⟩).mpr fun k _ ↦ hbSup_pos k
    refine ⟨m₀ / 2, half_pos hm₀_pos, fun n hn ↦
      (ENNReal.coe_lt_coe.mpr (NNReal.half_lt_self hm₀_pos.ne')).trans_le ?_⟩
    rcases lt_or_ge n (idx 0) with hlt | hn0
    · rw [hφ_lt hn hlt,
        ModulusOfContinuity.supVal_simpleModulus_of_pos (zero_lt_one.trans (htInit_gt hn)),
        ENNReal.coe_le_coe]
      exact (show bSup n = ω n (tInit n) by simp [bSup, hn.ne', hlt]) ▸
        Finset.inf'_le bSup (Finset.mem_range.mpr hlt)
    · have hα_pos : 0 < αTail n := (by positivity : (0 : ℝ≥0) < lvl n + 1).trans (hαTail_gt hn0)
      rw [hφ_ge hn hn0, ModulusOfContinuity.supVal_simpleModulus_of_pos hα_pos, ENNReal.coe_le_coe]
      exact (show bSup 0 = c by simp [bSup]) ▸ Finset.inf'_le bSup h0mem
  · intro n hn
    rw [ModulusOfContinuity.le_iff]
    intro t
    rcases lt_or_ge n (idx 0) with hlt | hn0
    · rw [hφ_lt hn hlt, ModulusOfContinuity.simpleModulus_apply_of_coe]
      rcases le_total t (tInit n) with hle | hge
      · rcases eq_zero_or_pos t with rfl | ht
        · simp
        · exact (min_le_left _ _).trans ((le_div_iff₀ ht).mp ((ω n).div_antitone ht hle))
      · exact (min_le_right _ _).trans ((ω n).monotone hge)
    · rw [hφ_ge hn hn0, ModulusOfContinuity.simpleModulus_apply_of_coe]
      set m : ℝ≥0 := (lvl n + 1 : ℝ≥0)
      rcases le_total t (c / m) with hle | hge
      · rcases eq_zero_or_pos t with rfl | ht
        · simp
        · have hα_eq : αTail n = ω n (c / m) / (c / m) := by
            change ω n (c / m) * (m / c) = ω n (c / m) / (c / m)
            rw [div_div_eq_mul_div, mul_div_assoc]
          exact (min_le_left _ _).trans (hα_eq ▸ (le_div_iff₀ ht).mp ((ω n).div_antitone ht hle))
      · exact (min_le_right _ _).trans
          ((hidx_spec (lvl n) n ((hlvl_iff hn0 (lvl n)).mpr le_rfl)).le.trans ((ω n).monotone hge))

section WeightedSupMetric

private noncomputable def weightedOrbitEDist {X : Type*} (d₁ : MetricSpace X)
    (F : Set (X → X)) (bn : ℕ → ℝ≥0) (x y : X) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (f ∈ familyPow F n), ((@nndist X d₁.toNNDist (f x) (f y) / bn n : ℝ≥0) : ℝ≥0∞)

private lemma weightedOrbitEDist_self {X : Type*} (d₁ : MetricSpace X)
    (F : Set (X → X)) (bn : ℕ → ℝ≥0) (x : X) : weightedOrbitEDist d₁ F bn x x = 0 := by
  let _ := d₁; simp [weightedOrbitEDist]

private lemma weightedOrbitEDist_comm {X : Type*} (d₁ : MetricSpace X)
    (F : Set (X → X)) (bn : ℕ → ℝ≥0) (x y : X) :
    weightedOrbitEDist d₁ F bn x y = weightedOrbitEDist d₁ F bn y x := by
  let _ := d₁; simp only [weightedOrbitEDist, nndist_comm]

private lemma coe_nndist_le_weightedOrbitEDist {X : Type*} (d₁ : MetricSpace X)
    (F : Set (X → X)) {bn : ℕ → ℝ≥0} (hb0 : bn 0 = 1) (x y : X) :
    ((@nndist X d₁.toNNDist x y : ℝ≥0) : ℝ≥0∞) ≤ weightedOrbitEDist d₁ F bn x y := by
  calc
    ((@nndist X d₁.toNNDist x y : ℝ≥0) : ℝ≥0∞) =
        ((@nndist X d₁.toNNDist (id x) (id y) / bn 0 : ℝ≥0) : ℝ≥0∞) := by simp [hb0]
    _ ≤ weightedOrbitEDist d₁ F bn x y :=
      le_iSup₂_of_le 0 id (by rw [iSup_pos (by simp : id ∈ familyPow F 0)])

private lemma weightedOrbitEDist_le_of_nndist_le {X : Type*} (d₁ : MetricSpace X)
    (F : Set (X → X)) {bn : ℕ → ℝ≥0} (hb1 : ∀ n, 1 ≤ bn n) {B : ℝ≥0}
    (hd₁_le : ∀ a b : X, @nndist X d₁.toNNDist a b ≤ B) (x y : X) :
    weightedOrbitEDist d₁ F bn x y ≤ (B : ℝ≥0∞) := by
  refine iSup_le fun n ↦ iSup₂_le fun f _ ↦ ENNReal.coe_le_coe.mpr ?_
  rw [div_le_iff₀ (zero_lt_one.trans_le (hb1 n))]
  have hle : B ≤ B * bn n := by simpa using mul_le_mul_of_nonneg_left (hb1 n) (bot_le : 0 ≤ B)
  exact (hd₁_le (f x) (f y)).trans hle

private lemma weightedOrbitEDist_triangle {X : Type*} (d₁ : MetricSpace X)
    (F : Set (X → X)) (bn : ℕ → ℝ≥0) (x y z : X) :
    weightedOrbitEDist d₁ F bn x z ≤
      weightedOrbitEDist d₁ F bn x y + weightedOrbitEDist d₁ F bn y z := by
  let _ := d₁
  refine iSup_le fun n ↦ iSup₂_le fun f hf ↦ ?_
  have htri : nndist (f x) (f z) / bn n ≤
      nndist (f x) (f y) / bn n + nndist (f y) (f z) / bn n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (nndist_triangle (f x) (f y) (f z)) (by positivity)
  exact (show ((nndist (f x) (f z) / bn n : ℝ≥0) : ℝ≥0∞) ≤ _ by exact_mod_cast htri).trans
    (add_le_add (le_iSup_of_le n (le_iSup₂_of_le f hf le_rfl))
      (le_iSup_of_le n (le_iSup₂_of_le f hf le_rfl)))

end WeightedSupMetric

/-- Step `(iii) ⇒ (i)`: choose a submultiplicative minorant `b_n ≤ φ_n'(0)` with `b_n → +∞`,
truncate the compatible metric below `c / 2`, and remetrize via
`d̂(x, y) = sup_{n ≥ 0, f ∈ 𝓕^n} d(f(x), f(y)) / b_n`. -/
private lemma main_step_three_imp_one.{u} {ω : ℕ → ModulusOfContinuity}
    (h3 : ∃ φ : ℕ → ModulusOfContinuity,
      (∀ n > 0, (φ n).IsSimple) ∧
      (∀ n > 0, (1 : ℝ≥0∞) < (φ n).derivAtZero) ∧
      Tendsto (fun n ↦ (φ n).derivAtZero) atTop (𝓝 ⊤) ∧
      (∃ c : ℝ≥0, 0 < c ∧ ∀ n > 0, (c : ℝ≥0∞) < (φ n).supVal) ∧
      (∀ n > 0, φ n ≤ ω n)) :
    ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
      (F : Set (X → X)),
      (∃ d₀ : MetricSpace X, IsCompatibleMetric d₀ ∧ IsFinitelyEquicontinuous d₀ F) →
      ∃ d : MetricSpace X, IsCompatibleMetric d ∧
        ∀ n > 0, FamilyAdmitsModulus d d (familyPow F n) (ω n) := by
  rcases h3 with ⟨φ, hφ_simple, hφ_deriv_gt, hφ_deriv_top, ⟨c, hc, hφ_sup⟩, hφ_le⟩
  have ha_gt : ∀ n > 0, 1 < (φ n).derivAtZero.toReal := fun n hn ↦ by
    simpa using ENNReal.toReal_strict_mono (hφ_simple n hn).derivAtZero_ne_top (hφ_deriv_gt n hn)
  have ha_top : Tendsto (fun n ↦ (φ n).derivAtZero.toReal) atTop atTop :=
    (ModulusOfContinuity.IsSimple.tendsto_derivAtZero_top_iff_toReal hφ_simple).mp hφ_deriv_top
  obtain ⟨b, hb0, hb_gt_le, hb_top, hb_sub⟩ :=
    exists_submultiplicative_lt_le_tendsto_atTop ha_gt ha_top
  let bn : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (b n)
  have hbn0 : bn 0 = 1 := by simp [bn, hb0]
  have hb_ge1 : ∀ n : ℕ, 1 ≤ b n := fun n ↦
    (eq_zero_or_pos n).elim (fun h ↦ by simp [h, hb0]) (fun hn ↦ (hb_gt_le n hn).1.le)
  have hbn_coe : ∀ n : ℕ, (bn n : ℝ) = b n :=
    fun n ↦ Real.coe_toNNReal (b n) (zero_le_one.trans (hb_ge1 n))
  have hbn_ge1 : ∀ n : ℕ, 1 ≤ bn n := fun n ↦ by
    rw [← NNReal.coe_le_coe, hbn_coe n, NNReal.coe_one]; exact hb_ge1 n
  have hbn_sub : ∀ m n : ℕ, bn (m + n) ≤ bn m * bn n := fun m n ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, hbn_coe, hbn_coe, hbn_coe]; exact hb_sub m n
  have hbn_le_deriv : ∀ n > 0, (bn n : ℝ≥0∞) ≤ (φ n).derivAtZero := fun n hn ↦ by
    rw [← ENNReal.ofReal_coe_nnreal, hbn_coe n,
      ← ENNReal.ofReal_toReal (hφ_simple n hn).derivAtZero_ne_top]
    exact ENNReal.ofReal_le_ofReal (hb_gt_le n hn).2
  intro X _ _ F ⟨d₀, hd₀, hFEq⟩
  let ψ : ModulusOfContinuity := ModulusOfContinuity.simpleModulus 1 ((c / 2 : ℝ≥0) : ℝ≥0∞)
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have hval : ψ (c / 2) = c / 2 := by
      rw [ModulusOfContinuity.simpleModulus_apply_of_coe, one_mul, min_self]
    rw [h0, ModulusOfContinuity.zero_apply] at hval; exact (half_pos hc).ne' hval.symm
  let d₁ : MetricSpace X := ψ.compMetricSpace hψ_ne d₀
  have hd₁ : IsCompatibleMetric d₁ := ψ.isCompatibleMetric_compMetricSpace hψ_ne hd₀
  have hFEq₁ : ∀ n > 0, @Set.Equicontinuous X X ‹TopologicalSpace X› d₁.toUniformSpace
      (familyPow F n) :=
    fun n hn ↦ equicontinuous_compMetricSpace hψ_ne d₀ (isFinitelyEquicontinuous_iff.mp hFEq n hn)
  have hd₁_le : ∀ a b : X, @nndist X d₁.toNNDist a b ≤ c / 2 := fun a b ↦ by
    rw [← NNReal.coe_le_coe]
    change d₁.dist a b ≤ (c / 2 : ℝ)
    rw [ModulusOfContinuity.compMetricSpace_dist, ModulusOfContinuity.simpleModulus_apply_of_coe]
    exact_mod_cast min_le_right _ _
  have hhat_le : ∀ x y : X, weightedOrbitEDist d₁ F bn x y ≤ ((c / 2 : ℝ≥0) : ℝ≥0∞) :=
    weightedOrbitEDist_le_of_nndist_le d₁ F hbn_ge1 hd₁_le
  have hhat_ne_top : ∀ x y : X, weightedOrbitEDist d₁ F bn x y ≠ ⊤ :=
    fun x y ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hhat_le x y)
  let dHat : MetricSpace X :=
    MetricSpace.ofDistTopology
      (fun x y ↦ (weightedOrbitEDist d₁ F bn x y).toReal)
      (fun x ↦ by simp [weightedOrbitEDist_self])
      (fun x y ↦ by rw [weightedOrbitEDist_comm])
      (fun x y z ↦ by
        rw [← ENNReal.toReal_add (hhat_ne_top x y) (hhat_ne_top y z)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hhat_ne_top x y, hhat_ne_top y z⟩)
          (weightedOrbitEDist_triangle d₁ F bn x y z))
      (fun s ↦ by
        rw [hd₁.isOpen_iff]
        refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
        · rcases hs x hx with ⟨ε, hε, hball⟩
          refine ⟨ε, hε, fun y hy ↦ ?_⟩
          have hle := ENNReal.toReal_mono (hhat_ne_top x y)
            ((coe_nndist_le_weightedOrbitEDist d₁ F hbn0 y x).trans_eq
              (weightedOrbitEDist_comm d₁ F bn y x))
          rw [ENNReal.coe_toReal, @coe_nndist X d₁.toPseudoMetricSpace y x] at hle
          exact hball y (hle.trans_lt hy)
        · rcases hs x hx with ⟨ε, hε, hball⟩
          let ε' : ℝ≥0 := Real.toNNReal (ε / 2)
          have hε'_pos : 0 < ε' := Real.toNNReal_pos.mpr (half_pos hε)
          have hε'_coe : (ε' : ℝ) = ε / 2 := Real.coe_toNNReal (ε / 2) (half_pos hε).le
          obtain ⟨N, hN⟩ := eventually_atTop.mp
            ((tendsto_atTop.mp hb_top) ((c / 2 : ℝ) / (ε' : ℝ)))
          let G : Set (X → X) := ⋃ n ∈ Finset.Ioo 0 N, familyPow F n
          have hEqG : @Set.Equicontinuous X X ‹TopologicalSpace X› d₁.toUniformSpace G :=
            equicontinuous_biUnion_finset (Finset.Ioo 0 N) fun n hn ↦
              hFEq₁ n (Finset.mem_Ioo.mp hn).1
          rcases (equicontinuous_iff_ediam d₁ G).mp hEqG x (ε' : ℝ)
            (NNReal.coe_pos.mpr hε'_pos) with ⟨U, hU, hdiam⟩
          rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
          rcases (hd₁.isOpen_iff V).mp hVopen x hxV with ⟨δ₁, hδ₁, hVball⟩
          refine ⟨min δ₁ (ε' : ℝ), lt_min hδ₁ (NNReal.coe_pos.mpr hε'_pos), fun y hy ↦ ?_⟩
          have hyU : y ∈ U := hVU (hVball y (hy.trans_le (min_le_left _ _)))
          have hxU : x ∈ U := hVU hxV
          have hsup_le : weightedOrbitEDist d₁ F bn y x ≤ (ε' : ℝ≥0∞) := by
            refine iSup_le fun n ↦ iSup₂_le fun f hf ↦ ENNReal.coe_le_coe.mpr ?_
            rcases eq_zero_or_pos n with rfl | hn_pos
            · rw [familyPow_zero, mem_singleton_iff] at hf; subst hf; dsimp only [id]
              rw [hbn0, div_one, ← NNReal.coe_le_coe, @coe_nndist X d₁.toPseudoMetricSpace y x]
              exact (hy.trans_le (min_le_right _ _)).le
            · rcases lt_or_ge n N with hn_lt | hn_ge
              · have hfG : f ∈ G := mem_biUnion (Finset.mem_Ioo.mpr ⟨hn_pos, hn_lt⟩) hf
                have hnnd_le : @nndist X d₁.toNNDist (f y) (f x) ≤ ε' := by
                  have hed : @edist X d₁.toEDist (f y) (f x) ≤ ENNReal.ofReal (ε' : ℝ) :=
                    (@Metric.edist_le_ediam_of_mem X (f '' U) (f y) (f x)
                      d₁.toUniformSpace.toTopologicalSpace
                      d₁.toPseudoEMetricSpace.toWeakPseudoEMetricSpace
                      ⟨y, hyU, rfl⟩ ⟨x, hxU, rfl⟩).trans (hdiam f hfG)
                  rwa [@edist_nndist X d₁.toPseudoMetricSpace, ENNReal.ofReal_coe_nnreal,
                    ENNReal.coe_le_coe] at hed
                rw [div_le_iff₀ (zero_lt_one.trans_le (hbn_ge1 n))]
                have hle : ε' ≤ ε' * bn n := by
                  simpa using mul_le_mul_of_nonneg_left (hbn_ge1 n) (bot_le : 0 ≤ ε')
                exact hnnd_le.trans hle
              · rw [div_le_iff₀ (zero_lt_one.trans_le (hbn_ge1 n)), ← NNReal.coe_le_coe,
                  NNReal.coe_mul, hbn_coe n]
                have hN_le := (div_le_iff₀ (NNReal.coe_pos.mpr hε'_pos)).mp (hN n hn_ge)
                have hd_real : (@nndist X d₁.toNNDist (f y) (f x) : ℝ) ≤ (c / 2 : ℝ) := by
                  simpa using NNReal.coe_le_coe.mpr (hd₁_le (f y) (f x))
                linarith [mul_comm (b n) (ε' : ℝ)]
          have hreal_le : (weightedOrbitEDist d₁ F bn x y).toReal ≤ (ε' : ℝ) := by
            rw [weightedOrbitEDist_comm, ← ENNReal.coe_toReal]
            exact ENNReal.toReal_mono ENNReal.coe_ne_top hsup_le
          exact hball y (by linarith [hε'_coe]))
      (fun x y hxy ↦ by
        have h0 : weightedOrbitEDist d₁ F bn x y = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hxy |>.resolve_right (hhat_ne_top x y)
        have hn0 : ((@nndist X d₁.toNNDist x y : ℝ≥0) : ℝ≥0∞) = 0 :=
          le_antisymm ((coe_nndist_le_weightedOrbitEDist d₁ F hbn0 x y).trans h0.le) bot_le
        exact @eq_of_nndist_eq_zero X d₁ x y (ENNReal.coe_eq_zero.mp hn0))
  have hdHat_compat : IsCompatibleMetric dHat := by rw [isCompatibleMetric_iff dHat]; rfl
  have hdHat_nndist : ∀ x y : X,
      ((@nndist X dHat.toNNDist x y : ℝ≥0) : ℝ≥0∞) = weightedOrbitEDist d₁ F bn x y := fun x y ↦ by
    rw [← @edist_nndist X dHat.toPseudoMetricSpace, @edist_dist X dHat.toPseudoMetricSpace]
    exact ENNReal.ofReal_toReal (hhat_ne_top x y)
  refine ⟨dHat, hdHat_compat, fun m hm ↦ familyAdmitsModulus_iff.mpr fun f hf ↦
    admitsModulus_iff.mpr fun x y ↦ ?_⟩
  rw [← ENNReal.coe_le_coe, hdHat_nndist (f x) (f y)]
  have hmul_le : weightedOrbitEDist d₁ F bn (f x) (f y) ≤
      (bn m : ℝ≥0∞) * weightedOrbitEDist d₁ F bn x y := by
    refine iSup_le fun n ↦ iSup₂_le fun g hg ↦ ?_
    have hgf : g ∘ f ∈ familyPow F (n + m) := comp_mem_familyPow_add hg hf
    have hstep_nn : @nndist X d₁.toNNDist (g (f x)) (g (f y)) / bn n ≤
        bn m * (@nndist X d₁.toNNDist ((g ∘ f) x) ((g ∘ f) y) / bn (n + m)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (zero_lt_one.trans_le (hbn_ge1 n))
        (zero_lt_one.trans_le (hbn_ge1 (n + m)))]
      calc
        @nndist X d₁.toNNDist (g (f x)) (g (f y)) * bn (n + m) ≤
            @nndist X d₁.toNNDist (g (f x)) (g (f y)) * (bn n * bn m) :=
          mul_le_mul_of_nonneg_left (hbn_sub n m) (by positivity)
        _ = bn m * @nndist X d₁.toNNDist ((g ∘ f) x) ((g ∘ f) y) * bn n := by
          simp only [Function.comp_apply]; ring
    exact (show ((@nndist X d₁.toNNDist (g (f x)) (g (f y)) / bn n : ℝ≥0) : ℝ≥0∞) ≤ _ by
        exact_mod_cast hstep_nn).trans
      (mul_le_mul_of_nonneg_left
        (le_iSup_of_le (n + m) (le_iSup₂_of_le (g ∘ f) hgf le_rfl)) bot_le)
  have hle_deriv_mul : weightedOrbitEDist d₁ F bn (f x) (f y) ≤
      (φ m).derivAtZero * ((@nndist X dHat.toNNDist x y : ℝ≥0) : ℝ≥0∞) :=
    hdHat_nndist x y ▸ hmul_le.trans (mul_le_mul_of_nonneg_right (hbn_le_deriv m hm) bot_le)
  have hle_sup : weightedOrbitEDist d₁ F bn (f x) (f y) ≤ (φ m).supVal :=
    (hhat_le (f x) (f y)).trans
      ((ENNReal.coe_le_coe.mpr (NNReal.half_le_self c)).trans (hφ_sup m hm).le)
  exact (le_min hle_deriv_mul hle_sup).trans <|
    ((hφ_simple m hm).coe_apply_eq_min _).symm ▸
      ENNReal.coe_le_coe.mpr (ModulusOfContinuity.le_iff.mp (hφ_le m hm) _)

/-! ### Main four-way equivalence and direct corollaries -/

/-- Main remetrization equivalence for sequences of moduli of continuity `(ω_n)_{n ≥ 1}`:
remetrizability of all finitely equicontinuous families on metrizable spaces, remetrizability of
iterates of the tent map on `[0, 1]`, minorization by simple moduli of continuity with
`φ_n'(0) > 1`, `φ_n'(0) → +∞`, and uniformly positive suprema, and uniform positivity of
`liminf_{n → ∞} ω_n(t)` on `(0, +∞)` together with `1 < ω_n'(0)` for all `n > 0` are all
equivalent. -/
theorem tfae_admitsModulus_tentMap_simpleModulus_liminf.{u}
    (ω : ℕ → ModulusOfContinuity) :
    List.TFAE
      [ ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
          (F : Set (X → X)),
          (∃ d₀ : MetricSpace X, IsCompatibleMetric d₀ ∧ IsFinitelyEquicontinuous d₀ F) →
          ∃ d : MetricSpace X, IsCompatibleMetric d ∧
            ∀ n > 0, FamilyAdmitsModulus d d (familyPow F n) (ω n),
        ∃ d : MetricSpace (Set.Icc (0 : ℝ) 1), IsCompatibleMetric d ∧
          ∀ n > 0, AdmitsModulus d d (Dynamics.tentMapIcc^[n]) (ω n),
        ∃ φ : ℕ → ModulusOfContinuity,
          (∀ n > 0, (φ n).IsSimple) ∧
          (∀ n > 0, (1 : ℝ≥0∞) < (φ n).derivAtZero) ∧
          Tendsto (fun n ↦ (φ n).derivAtZero) atTop (𝓝 ⊤) ∧
          (∃ c : ℝ≥0, 0 < c ∧ ∀ n > 0, (c : ℝ≥0∞) < (φ n).supVal) ∧
          (∀ n > 0, φ n ≤ ω n),
        (∃ c : ℝ≥0, 0 < c ∧
          ∀ t : ℝ≥0, 0 < t →
            (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop) ∧
          ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero ] := by
  tfae_have 1 → 2 := fun h1 ↦ by
    let X : Type u := ULift.{u} (Set.Icc (0 : ℝ) 1)
    have _ : TopologicalSpace.MetrizableSpace X := Homeomorph.ulift.isEmbedding.metrizableSpace
    let Tu : X → X := ULift.up ∘ Dynamics.tentMapIcc ∘ ULift.down
    have hTu_cont : Continuous Tu :=
      continuous_uliftUp.comp (continuous_tentMapIcc.comp continuous_uliftDown)
    let d₀ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    have hd₀ : IsCompatibleMetric d₀ := isCompatibleMetric_metrizableSpaceMetric X
    have hFEq : IsFinitelyEquicontinuous d₀ {Tu} := isFinitelyEquicontinuous_iff.mpr fun n _ ↦ by
      rw [familyPow_singleton]
      exact equicontinuous_singleton_of_continuous hd₀ (hTu_cont.iterate n)
    obtain ⟨du, hdu, hadm_u⟩ := h1 X {Tu} ⟨d₀, hd₀, hFEq⟩
    let d : MetricSpace (Set.Icc (0 : ℝ) 1) :=
      @MetricSpace.induced (Set.Icc (0 : ℝ) 1) X ULift.up ULift.up_injective du
    have hd : IsCompatibleMetric d := (isCompatibleMetric_iff d).mpr <| by
      change TopologicalSpace.induced ULift.up du.toUniformSpace.toTopologicalSpace = _
      rw [(isCompatibleMetric_iff du).mp hdu]
      exact Homeomorph.ulift.symm.isInducing.eq_induced.symm
    have hsemiconj : ∀ (n : ℕ) (x : Set.Icc (0 : ℝ) 1),
        Tu^[n] (ULift.up x) = ULift.up (Dynamics.tentMapIcc^[n] x) := fun n x ↦ by
      induction n generalizing x with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply, Tu, Function.comp_apply, ih]
    refine ⟨d, hd, fun n hn ↦ admitsModulus_iff.mpr fun x y ↦ ?_⟩
    have hfam := (familyAdmitsModulus_iff.mp (hadm_u n hn)) (Tu^[n])
    rw [familyPow_singleton] at hfam
    have hstep := admitsModulus_iff.mp (hfam (mem_singleton _)) (ULift.up x) (ULift.up y)
    rwa [hsemiconj n x, hsemiconj n y] at hstep
  tfae_have 2 → 4 := main_step_two_imp_four
  tfae_have 4 → 3 := main_step_four_imp_three
  tfae_have 3 → 1 := main_step_three_imp_one
  tfae_finish

/-- If `(ω_n)_{n ≥ 1}` satisfies `1 < ω_n'(0)` for all `n > 0` and `c < liminf_{n → ∞} ω_n(t)`
for some `c > 0` and all `t > 0`, then for any metrizable space `X` and any family `𝓕 ⊆ X^X`
finitely equicontinuous with respect to some compatible metric on `X`, there exists a compatible
metric `d` on `X` such that `𝓕^n` admits `ω_n` for all `n > 0`. -/
theorem exists_compatible_familyAdmitsModulus_of_liminf
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {F : Set (X → X)}
    (hF : ∃ d₀ : MetricSpace X, IsCompatibleMetric d₀ ∧ IsFinitelyEquicontinuous d₀ F)
    {ω : ℕ → ModulusOfContinuity}
    (hlim : ∃ c : ℝ≥0, 0 < c ∧
      ∀ t : ℝ≥0, 0 < t →
        (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop)
    (hderiv : ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero) :
    ∃ d : MetricSpace X, IsCompatibleMetric d ∧
      ∀ n > 0, FamilyAdmitsModulus d d (familyPow F n) (ω n) :=
  main_step_three_imp_one (main_step_four_imp_three ⟨hlim, hderiv⟩) X F hF

/-- There exists a compatible metric on `[0, 1]` under which `T^[n]` admits `ω_n` for every
`n > 0` if and only if `liminf_{n → ∞} ω_n(t)` is bounded below on `(0, +∞)` by a positive
constant and `1 < ω_n'(0)` for every `n > 0`. -/
theorem exists_compatible_tentMapIcc_admitsModulus_iff (ω : ℕ → ModulusOfContinuity) :
    (∃ d : MetricSpace (Set.Icc (0 : ℝ) 1), IsCompatibleMetric d ∧
        ∀ n > 0, AdmitsModulus d d (Dynamics.tentMapIcc^[n]) (ω n)) ↔
      (∃ c : ℝ≥0, 0 < c ∧
          ∀ t : ℝ≥0, 0 < t →
            (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop) ∧
        ∀ n > 0, (1 : ℝ≥0∞) < (ω n).derivAtZero :=
  (tfae_admitsModulus_tentMap_simpleModulus_liminf.{0} ω).out 2 4

/-! ### Quasiconcavity of pointwise `liminf` and non-modulus characterization -/

private lemma liminf_mul_le_liminf_mul {u v : ℕ → ℝ≥0} {x y : ℝ≥0}
    (hx : 0 < x) (hy : 0 < y) (huv : ∀ᶠ n in atTop, u n * x ≤ v n * y) :
    Filter.liminf (fun n ↦ ((u n : ℝ≥0) : ℝ≥0∞)) atTop * (x : ℝ≥0∞) ≤
      Filter.liminf (fun n ↦ ((v n : ℝ≥0) : ℝ≥0∞)) atTop * (y : ℝ≥0∞) := by
  have hx0 : (x : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hx.ne'
  have hx_top : (x : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hy0 : (y : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hy.ne'
  have hy_top : (y : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have ha_div_lt : a / (x : ℝ≥0∞) < Filter.liminf (fun n ↦ ((u n : ℝ≥0) : ℝ≥0∞)) atTop :=
    (ENNReal.div_lt_iff (Or.inl hx0) (Or.inl hx_top)).mpr ha
  have hev_lt := eventually_lt_of_lt_liminf ha_div_lt
    ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
  have hev_le : ∀ᶠ n in atTop, a / (y : ℝ≥0∞) ≤ ((v n : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [hev_lt, huv] with n hn_lt hn_le
    rw [ENNReal.div_le_iff_le_mul (Or.inl hy0) (Or.inl hy_top)]
    refine (((ENNReal.div_lt_iff (Or.inl hx0) (Or.inl hx_top)).mp hn_lt).le).trans ?_
    exact_mod_cast hn_le
  exact (ENNReal.div_le_iff_le_mul (Or.inl hy0) (Or.inl hy_top)).mp
    (Filter.le_liminf_of_le (h := hev_le))

/-- Pointwise `liminf` of a sequence `(q_n)_{n ≥ 1}` of quasiconcave functions on `ℝ≥0` (whenever
finite at every point) is again quasiconcave. -/
theorem isQuasiconcave_toNNReal_liminf_of_ne_top
    {q : ℕ → ℝ≥0 → ℝ≥0} (hq : ∀ n > 0, IsQuasiconcave (q n))
    (hfin : ∀ t : ℝ≥0, Filter.liminf (fun n ↦ ((q n t : ℝ≥0) : ℝ≥0∞)) atTop ≠ ⊤) :
    IsQuasiconcave (fun t ↦ (Filter.liminf (fun n ↦ ((q n t : ℝ≥0) : ℝ≥0∞)) atTop).toNNReal) := by
  let L : ℝ≥0 → ℝ≥0∞ := fun t ↦ Filter.liminf (fun n ↦ ((q n t : ℝ≥0) : ℝ≥0∞)) atTop
  have hcoe : ∀ t : ℝ≥0, (((L t).toNNReal : ℝ≥0) : ℝ≥0∞) = L t :=
    fun t ↦ ENNReal.coe_toNNReal (hfin t)
  rw [isQuasiconcave_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hev0 : (fun n ↦ ((q n 0 : ℝ≥0) : ℝ≥0∞)) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [(isQuasiconcave_iff.mp (hq n hn)).1]
    have hL0 : L 0 = 0 := (Filter.liminf_congr hev0).trans (Filter.liminf_const (0 : ℝ≥0∞))
    exact ENNReal.coe_eq_zero.mp ((hcoe 0).trans hL0)
  · intro x y hxy
    rw [← ENNReal.coe_le_coe, hcoe x, hcoe y]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ENNReal.coe_le_coe.mpr ((isQuasiconcave_iff.mp (hq n hn)).2.1 hxy)
  · intro x y hx hxy
    have hy : 0 < y := hx.trans_le hxy
    rw [div_le_div_iff₀ hy hx, ← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_mul,
      hcoe y, hcoe x]
    refine liminf_mul_le_liminf_mul hx hy ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_div_iff₀ hy hx).mp ((isQuasiconcave_iff.mp (hq n hn)).2.2 hx hxy)

/-- For any sequence `ω` of moduli of continuity, the existence of a constant `c > 0` such that
`c < liminf_{n → ∞} ω_n(t)` for every `t > 0` is equivalent to the statement that
`t ↦ liminf_{n → ∞} ω_n(t)` is not a modulus of continuity. -/
theorem exists_lt_liminf_iff_not_exists_modulusOfContinuity
    (ω : ℕ → ModulusOfContinuity) :
    (∃ c : ℝ≥0, 0 < c ∧
        ∀ t : ℝ≥0, 0 < t →
          (c : ℝ≥0∞) < Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop) ↔
      ¬ ∃ μ : ModulusOfContinuity,
          ∀ t : ℝ≥0, (μ t : ℝ≥0∞) = Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop := by
  let L : ℝ≥0 → ℝ≥0∞ := fun t ↦ Filter.liminf (fun n ↦ ((ω n t : ℝ≥0) : ℝ≥0∞)) atTop
  constructor
  · rintro ⟨c, hc, hlim⟩ ⟨μ, hμ⟩
    rcases Metric.mem_nhds_iff.mp (μ.tendsto_zero.eventually (Iio_mem_nhds hc)) with
      ⟨δ, hδ, hball⟩
    let t₀ : ℝ≥0 := Real.toNNReal (δ / 2)
    have ht₀_pos : 0 < t₀ := Real.toNNReal_pos.mpr (half_pos hδ)
    have ht₀_mem : t₀ ∈ Metric.ball (0 : ℝ≥0) δ := by
      rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
        abs_of_nonneg t₀.coe_nonneg, Real.coe_toNNReal (δ / 2) (half_pos hδ).le]
      exact half_lt_self hδ
    have hlt_c : μ t₀ < c := hball ht₀_mem
    have hgt_c : c < μ t₀ := ENNReal.coe_lt_coe.mp (by rw [hμ t₀]; exact hlim t₀ ht₀_pos)
    exact lt_irrefl _ (hlt_c.trans hgt_c)
  · intro hnot
    by_cases htop : ∃ t₀ : ℝ≥0, L t₀ = ⊤
    · rcases htop with ⟨t₀, ht₀_top⟩
      have ht₀_pos : 0 < t₀ := by
        rcases eq_zero_or_pos t₀ with rfl | hpos
        · exact False.elim (ENNReal.zero_ne_top ((show L 0 = 0 by simp [L]).symm.trans ht₀_top))
        · exact hpos
      refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
      have hLt_top : L t = ⊤ := by
        rcases le_total t₀ t with hle | hle
        · refine top_unique (ht₀_top ▸ Filter.liminf_le_liminf ?_)
          exact Filter.Eventually.of_forall fun n ↦ ENNReal.coe_le_coe.mpr ((ω n).monotone hle)
        · have hmul : L t₀ * (t : ℝ≥0∞) ≤ L t * (t₀ : ℝ≥0∞) :=
            liminf_mul_le_liminf_mul ht ht₀_pos
              (Filter.Eventually.of_forall fun n ↦ (ω n).mul_le_mul_of_le hle)
          rw [ht₀_top, ENNReal.top_mul (ENNReal.coe_ne_zero.mpr ht.ne')] at hmul
          by_contra hne
          exact ENNReal.mul_ne_top hne ENNReal.coe_ne_top (top_unique hmul)
      change (1 : ℝ≥0∞) < L t
      rw [hLt_top]
      exact ENNReal.coe_lt_top
    · push Not at htop
      have hqc : IsQuasiconcave (fun t ↦ (L t).toNNReal) :=
        isQuasiconcave_toNNReal_liminf_of_ne_top (fun n _ ↦ (ω n).isQuasiconcave) htop
      rcases isQuasiconcave_iff.mp hqc with ⟨hg0, hg_mono, hg_div⟩
      have hnot_tendsto : ¬ Tendsto (fun t ↦ (L t).toNNReal) (𝓝 0) (𝓝 0) := fun htend ↦
        hnot ⟨⟨fun t ↦ (L t).toNNReal, hg0, htend, hg_mono, hg_div⟩,
          fun t ↦ ENNReal.coe_toNNReal (htop t)⟩
      have hex_eps : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ t : ℝ≥0, 0 < t → ε ≤ (L t).toNNReal := by
        by_contra hall
        push Not at hall
        apply hnot_tendsto
        rw [tendsto_order]
        refine ⟨fun _ ha ↦ False.elim (not_lt_of_ge bot_le ha), fun b hb ↦ ?_⟩
        rcases hall (b / 2) (half_pos hb) with ⟨t₁, ht₁_pos, ht₁_lt⟩
        filter_upwards [Iio_mem_nhds ht₁_pos] with t ht
        exact (hg_mono ht.le).trans_lt (ht₁_lt.trans (NNReal.half_lt_self hb.ne'))
      rcases hex_eps with ⟨ε, hε, hge⟩
      refine ⟨ε / 2, half_pos hε, fun t ht ↦ ?_⟩
      change ((ε / 2 : ℝ≥0) : ℝ≥0∞) < L t
      rw [← ENNReal.coe_toNNReal (htop t), ENNReal.coe_lt_coe]
      exact (NNReal.half_lt_self hε.ne').trans_le (hge t ht)

end Papers.arxiv_2412_03711
